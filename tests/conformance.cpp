// pftlib spec-conformance driver (SPEC.md section 6). Copyright Keven Crick. Apache-2.0.
// Emits two vector files with identical tags and order: one from the literal Lean mirror (tests/lean_mirror.hpp),
// one from the library fast paths. PASS iff the files are byte-identical, every gated Lean spot fact holds,
// and every independent brute-force / round-trip / API-guard count is clean. Prints a one-line JSON summary.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>

#include "lean_mirror.hpp"
#include "pft/pft.hpp"

using namespace pft;
using leanm::i128;
using leanm::u128;

namespace {

struct Args {
  unsigned max_circle_n = 9, max_dense_n = 9, max_rt_n = 16, max_bb_m = 3, max_gold_k = 12, max_brute_k = 12;
  std::string out_mirror = "vec_mirror.txt", out_lib = "vec_lib.txt";
};

std::map<std::string, long long> bad;  // check name -> mismatch count
std::map<std::string, long long> cnt;  // check name -> comparisons
void tally(const std::string& k, bool ok) { ++cnt[k]; if (!ok) ++bad[k]; }

// Spec input generator (SPEC.md 6.2): in(seed, i) = (1103515245 i^2 + 12345 i + seed) mod p.
u64 inp(u64 seed, u64 i, u128 p) { return static_cast<u64>((u128{1103515245} * i * i + u128{12345} * i + seed) % p); }

struct Vec {
  std::string s;
  void line(const char* tag, std::initializer_list<u64> idx, u64 v) {
    s += tag;
    for (u64 x : idx) { s += ' '; s += std::to_string(x); }
    s += ' '; s += std::to_string(v); s += '\n';
  }
};

u64 U(i128 x) { return static_cast<u64>(x); }
u64 U(u128 x) { return static_cast<u64>(x); }

void lean_facts() {
  using namespace leanm;
  // Each is a kernel-checked Lean statement in the staged kits; the mirror must reproduce it.
  tally("fact.zv_spot", Zv(0, -1) == 2147483646 && Zv(1, 3) == 17 && Zv(2, 3) == 577);
  tally("fact.dexp_spot", dExp(7, 0) == 4194304 && dExp(7, 5) == 46137344 && dExp(7, 255) + dExp(7, 0) == 2147483648ull);
  tally("fact.rootP_one", rootP(1) == zetaM31);
  tally("fact.inv2_ok", emod(2 * inv2(), pM31Int) == 1);
  tally("fact.g_order", gP(u64{1} << 30) == C{pM31Int - 1, 0} && gP(u64{1} << 31) == C{1, 0});
  tally("fact.gBB_sq27", sqB(27, gBB()) == 1);
  tally("fact.invBB_ok2", emod(i128{256} * invBB(2), pBBInt) == 1);
  tally("fact.gold_seed_half", gold::tower(31, gold::seed) == gold::m);
  tally("fact.gold_seed_from_seven", gold::pw(7, (u64{1} << 32) - 1) == gold::seed);
  // Library constants equal the Lean definitions.
  for (unsigned m = 0; m <= 6; ++m) tally("const.bb_root", two_adic_root<BabyBear>(4 * m) == U(rootBB(m)));
  for (unsigned k = 0; k <= 32; ++k) tally("const.gold_root", two_adic_root<Goldilocks>(k) == U(gold::root(k)));
  tally("const.inv2", circle::INV2 == U(inv2()));
  tally("const.gM31", circle::G_M31.x == U(gM31.a) && circle::G_M31.y == U(gM31.b));
}

void circle_section(const Args& a, Vec& M, Vec& L) {
  using namespace leanm;
  for (unsigned n = 0; n <= a.max_circle_n; ++n) {
    const std::size_t N = std::size_t{1} << (n + 1);
    std::vector<C> D(N);
    for (std::size_t k = 0; k < N; ++k) D[k] = Dstd(n, k);
    const circle::Plan P(n);
    const auto dom = circle::domain(n);
    for (std::size_t k = 0; k < N; ++k) { M.line("DOM", {n, k, 0}, U(D[k].a)); M.line("DOM", {n, k, 1}, U(D[k].b)); }
    for (std::size_t k = 0; k < N; ++k) { L.line("DOM", {n, k, 0}, dom[k].x); L.line("DOM", {n, k, 1}, dom[k].y); }
    // interpolation (cFFT / cFFTU) on fixed values
    V f(N); std::vector<u32> lf(N);
    for (std::size_t k = 0; k < N; ++k) { f[k] = inp(1000 + n, k, M31::P); lf[k] = static_cast<u32>(f[k]); }
    const V mc = cFFT<false>(n, D, f), mcu = cFFT<true>(n, D, f);
    const auto lc = circle::interpolate(P, lf), lcu = circle::interpolate_unscaled(P, lf);
    for (std::size_t j = 0; j < N; ++j) M.line("CFFT", {n, j}, U(mc[j]));
    for (std::size_t j = 0; j < N; ++j) L.line("CFFT", {n, j}, lc[j]);
    for (std::size_t j = 0; j < N; ++j) M.line("CFFTU", {n, j}, U(mcu[j]));
    for (std::size_t j = 0; j < N; ++j) L.line("CFFTU", {n, j}, lcu[j]);
    // evaluation (dense evalC) on fixed coefficients
    V c(N); std::vector<u32> lcoef(N);
    for (std::size_t j = 0; j < N; ++j) { c[j] = inp(2000 + n, j, M31::P); lcoef[j] = static_cast<u32>(c[j]); }
    const auto lev = circle::evaluate(P, lcoef);
    if (n <= a.max_dense_n) {
      for (std::size_t k = 0; k < N; ++k) M.line("EVAL", {n, k}, U(evalC(n, c, D[k])));
      for (std::size_t k = 0; k < N; ++k) L.line("EVAL", {n, k}, lev[k]);
    }
    // vanishing on its own coset
    for (std::size_t k = 0; k < N; ++k) M.line("ZV0", {n, k}, U(Zv(n, D[k].a)));
    for (std::size_t k = 0; k < N; ++k) L.line("ZV0", {n, k}, circle::zv(n, dom[k].x));
    // extension and vanishing on the disjoint 2^b-larger coset
    for (unsigned b = 1; b <= 3 && n + b <= a.max_dense_n; ++b) {
      const std::size_t NB = N << b;
      std::vector<C> DB(NB);
      for (std::size_t k = 0; k < NB; ++k) DB[k] = Dstd(n + b, k);
      const circle::Plan PB(n + b);
      const auto lde = circle::lde(P, PB, lev);
      for (std::size_t k = 0; k < NB; ++k) M.line("LDE", {n, b, k}, U(evalC(n, c, DB[k])));
      for (std::size_t k = 0; k < NB; ++k) L.line("LDE", {n, b, k}, lde[k]);
      const V pc = padN(b, c);
      const auto lrt = circle::interpolate(PB, lde);
      for (std::size_t j = 0; j < NB; ++j) M.line("LDERT", {n, b, j}, U(pc[j]));
      for (std::size_t j = 0; j < NB; ++j) L.line("LDERT", {n, b, j}, lrt[j]);
      const auto ze = circle::zv_on_extension(n, b);
      for (std::size_t k = 0; k < NB; ++k) M.line("ZV", {n, b, k}, U(Zv(n, DB[k].a)));
      for (std::size_t k = 0; k < NB; ++k) L.line("ZV", {n, b, k}, ze.value[k]);
      for (std::size_t k = 0; k < NB; ++k) tally("zv.inverse", M31::mul(ze.value[k], ze.inverse[k]) == 1);
    }
  }
}

void bb_section(const Args& a, Vec& M, Vec& L) {
  using namespace leanm;
  for (unsigned m = 0; m <= a.max_bb_m; ++m) {
    const std::size_t N = std::size_t{1} << (4 * m);
    V x(N); std::vector<u32> lx(N);
    for (std::size_t c = 0; c < N; ++c) { x[c] = inp(3000 + m, c, BabyBear::P); lx[c] = static_cast<u32>(x[c]); }
    const V my = dftB(m, x), mx = idftB(m, my);
    const NttPlan<BabyBear> P(4 * m);
    std::vector<u32> ly = lx; ntt_forward(P, ly.data());
    std::vector<u32> lb = ly; ntt_inverse(P, lb.data());
    for (std::size_t r = 0; r < N; ++r) M.line("BNTT", {m, r}, U(my[r]));
    for (std::size_t r = 0; r < N; ++r) L.line("BNTT", {m, r}, ly[r]);
    for (std::size_t r = 0; r < N; ++r) M.line("BINTT", {m, r}, U(mx[r]));
    for (std::size_t r = 0; r < N; ++r) L.line("BINTT", {m, r}, lb[r]);
  }
}

void gold_section(const Args& a, Vec& M, Vec& L) {
  using namespace leanm;
  for (unsigned k = 0; k <= a.max_gold_k; ++k) {
    const std::size_t N = std::size_t{1} << k;
    gold::GV x(N); std::vector<u64> lx(N);
    for (std::size_t i = 0; i < N; ++i) { x[i] = inp(4000 + k, i, gold::p); lx[i] = static_cast<u64>(x[i]); }
    const gold::GV my = gold::ntt(k, gold::root(k), x);   // spectrum layout: code q holds frequency high(q)
    const gold::GV mx = gold::intt(k, gold::root(k), my);
    const NttPlan<Goldilocks> P(k);
    std::vector<u64> ly = lx; ntt_forward(P, ly.data());
    std::vector<u64> lb = ly; ntt_inverse(P, lb.data());
    for (std::size_t t = 0; t < N; ++t) M.line("GNTT", {k, t}, U(my[gold::high(k, t)]));
    for (std::size_t t = 0; t < N; ++t) L.line("GNTT", {k, t}, ly[t]);
    for (std::size_t j = 0; j < N; ++j) M.line("GINTT", {k, j}, U(mx[j]));
    for (std::size_t j = 0; j < N; ++j) L.line("GINTT", {k, j}, lb[j]);
  }
}

// Independent brute-force O(N^2) DFT, own arithmetic (u128 %), library root only (root tied in lean_facts).
template <class F> void brute(const Args& a, const char* name) {
  for (unsigned k = 0; k <= a.max_brute_k; ++k) {
    const std::size_t N = std::size_t{1} << k;
    const u128 p = F::P, w = two_adic_root<F>(k);
    std::vector<typename F::T> x(N);
    for (std::size_t i = 0; i < N; ++i) x[i] = static_cast<typename F::T>(inp(5000 + k, i, p));
    const NttPlan<F> P(k);
    auto y = x; ntt_forward(P, y.data());
    u128 wt = 1;  // w^t
    for (std::size_t t = 0; t < N; ++t) {
      u128 s = 0, wjt = 1;
      for (std::size_t j = 0; j < N; ++j) { s = (s + wjt * x[j]) % p; wjt = (wjt * wt) % p; }
      tally(std::string("brute.") + name, static_cast<u64>(s) == static_cast<u64>(y[t]));
      wt = (wt * w) % p;
    }
  }
}

template <class F> void ntt_roundtrips(const Args& a, const char* name) {
  for (unsigned k = 0; k <= a.max_rt_n + 1; ++k) {
    const std::size_t N = std::size_t{1} << k;
    const NttPlan<F> P(k);
    std::vector<typename F::T> x(N);
    for (std::size_t i = 0; i < N; ++i) x[i] = static_cast<typename F::T>(inp(6000 + k, i, F::P));
    auto y = x; ntt_forward(P, y.data()); ntt_inverse(P, y.data());
    tally(std::string("rt.") + name, y == x);
    // batch / multi-thread == single
    const std::size_t cols = 4;
    std::vector<typename F::T> bt(cols * N), st(cols * N);
    for (std::size_t i = 0; i < cols * N; ++i) bt[i] = st[i] = static_cast<typename F::T>(inp(7000 + k, i, F::P));
    ntt_forward_batch(P, bt.data(), cols, 3);
    for (std::size_t c = 0; c < cols; ++c) ntt_forward(P, st.data() + c * N);
    tally(std::string("batch.") + name, bt == st);
  }
}

void circle_roundtrips(const Args& a) {
  for (unsigned n = 0; n <= a.max_rt_n; ++n) {
    const circle::Plan P(n);
    std::vector<u32> c(P.N), f(P.N);
    for (std::size_t j = 0; j < P.N; ++j) { c[j] = static_cast<u32>(inp(8000 + n, j, M31::P)); f[j] = static_cast<u32>(inp(9000 + n, j, M31::P)); }
    // interpolate o evaluate = id  (with cFFT tied at n <= max_circle_n, this pins evaluate(c) = evalC(c) by injectivity)
    tally("rt.circle_ie", circle::interpolate(P, circle::evaluate(P, c)) == c);
    tally("rt.circle_ei", circle::evaluate(P, circle::interpolate(P, f)) == f);
    const auto s = circle::interpolate(P, f), u = circle::interpolate_unscaled(P, f);
    const u32 scale = pow<M31>(2, n + 1);
    bool ok = true;
    for (std::size_t j = 0; j < P.N; ++j) ok = ok && (u[j] == M31::mul(scale, s[j]));
    tally("rt.circle_unscaled", ok);
  }
}

void api_guards() {
  bool threw = false;
  try { (void)circle::zv_on_extension(3, 0); } catch (const std::invalid_argument&) { threw = true; }
  tally("guard.zv_b0", threw);
  threw = false;
  try { const circle::Plan p(3); (void)circle::lde(p, p, std::vector<u32>(p.N, 0)); } catch (const std::invalid_argument&) { threw = true; }
  tally("guard.lde_b0", threw);
  threw = false;
  try { (void)circle::domain(30); } catch (const std::invalid_argument&) { threw = true; }
  tally("guard.n30", threw);
}

bool write_file(const std::string& path, const std::string& s) {
  FILE* fp = std::fopen(path.c_str(), "wb");
  if (!fp) return false;
  const bool ok = std::fwrite(s.data(), 1, s.size(), fp) == s.size();
  return std::fclose(fp) == 0 && ok;
}

}  // namespace

int main(int argc, char** argv) {
  Args a;
  for (int i = 1; i < argc; ++i) {
    const char* s = argv[i];
    const char* eq = std::strchr(s, '=');
    if (!eq) { std::fprintf(stderr, "bad arg %s (want key=value)\n", s); return 2; }
    const std::string k(s, eq), v(eq + 1);
    auto num = [&](unsigned& dst, unsigned hi) {
      char* end = nullptr; unsigned long x = std::strtoul(v.c_str(), &end, 10);
      if (!end || *end || x > hi) { std::fprintf(stderr, "bad value %s\n", s); std::exit(2); }
      dst = static_cast<unsigned>(x);
    };
    if (k == "max_circle_n") num(a.max_circle_n, 12);
    else if (k == "max_dense_n") num(a.max_dense_n, 10);
    else if (k == "max_rt_n") num(a.max_rt_n, 22);
    else if (k == "max_bb_m") num(a.max_bb_m, 3);
    else if (k == "max_gold_k") num(a.max_gold_k, 14);
    else if (k == "max_brute_k") num(a.max_brute_k, 13);
    else if (k == "out_mirror") a.out_mirror = v;
    else if (k == "out_lib") a.out_lib = v;
    else { std::fprintf(stderr, "unknown key %s\n", k.c_str()); return 2; }
  }
  if (a.max_dense_n > a.max_circle_n) a.max_dense_n = a.max_circle_n;

  Vec M, L;
  lean_facts();
  circle_section(a, M, L);
  bb_section(a, M, L);
  gold_section(a, M, L);
  brute<BabyBear>(a, "babybear");
  brute<Goldilocks>(a, "goldilocks");
  ntt_roundtrips<BabyBear>(a, "babybear");
  ntt_roundtrips<Goldilocks>(a, "goldilocks");
  circle_roundtrips(a);
  api_guards();

  // line-level diff count between the two vector streams
  long long diff_lines = 0, nlines = 0;
  {
    std::size_t i = 0, j = 0;
    while (i < M.s.size() || j < L.s.size()) {
      const std::size_t ei = M.s.find('\n', i), ej = L.s.find('\n', j);
      const std::string lm = i < M.s.size() ? M.s.substr(i, ei - i) : "", ll = j < L.s.size() ? L.s.substr(j, ej - j) : "";
      ++nlines; if (lm != ll) ++diff_lines;
      i = (i < M.s.size()) ? ei + 1 : i; j = (j < L.s.size()) ? ej + 1 : j;
    }
  }
  const bool files_ok = write_file(a.out_mirror, M.s) && write_file(a.out_lib, L.s);
  long long total_bad = 0;
  for (const auto& [name, n] : bad) total_bad += n;
  const bool pass = files_ok && diff_lines == 0 && total_bad == 0 && M.s == L.s;

  std::printf("{\"tool\":\"pft_conformance\",\"version\":\"%s\",\"vector_lines\":%lld,\"vector_line_mismatches\":%lld,\"checks\":{",
              pft::version, nlines, diff_lines);
  bool lead_item = true;
  for (const auto& [name, n] : cnt) {
    std::printf("%s\"%s\":[%lld,%lld]", lead_item ? "" : ",", name.c_str(), n, bad.count(name) ? bad[name] : 0LL);
    lead_item = false;
  }
  std::printf("},\"pass\":%s}\n", pass ? "true" : "false");
  return pass ? 0 : 1;
}
