// pftlib throughput harness (BENCH-PROTOCOL.md). Copyright Keven Crick. Apache-2.0.
// One JSON line per configuration: field, op, log_n, cols, threads, reps, median / min / max ns per batch,
// elements per second at the median. Inputs from the spec generator; a checksum of the output keeps the work live.
// Usage: pftbench field=babybear|goldilocks|m31 op=fwd|inv|interp|eval|lde log_n=K [cols=C] [threads=T] [reps=R] [warmup=W] [blowup=B]
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include "pft/pft.hpp"

using namespace pft;

namespace {
u64 inp(u64 seed, u64 i, u128 p) { return static_cast<u64>((u128{1103515245} * i * i + u128{12345} * i + seed) % p); }

struct Cfg { std::string field = "babybear", op = "fwd"; unsigned log_n = 16, threads = 1, reps = 15, warmup = 3, blowup = 1; std::size_t cols = 1; };

template <class Fn> void run(const Cfg& c, std::size_t elems, Fn&& once, const char* extra) {
  for (unsigned i = 0; i < c.warmup; ++i) once();
  std::vector<double> ns;
  u64 chk = 0;
  for (unsigned r = 0; r < c.reps; ++r) {
    const auto t0 = std::chrono::steady_clock::now();
    chk ^= once();
    const auto t1 = std::chrono::steady_clock::now();
    ns.push_back(std::chrono::duration<double, std::nano>(t1 - t0).count());
  }
  std::sort(ns.begin(), ns.end());
  const double med = ns[ns.size() / 2];
  std::printf("{\"lib\":\"pftlib\",\"version\":\"%s\",\"field\":\"%s\",\"op\":\"%s\",\"log_n\":%u,\"cols\":%zu,\"threads\":%u,"
              "\"reps\":%u,\"median_ns\":%.0f,\"min_ns\":%.0f,\"max_ns\":%.0f,\"elems_per_s\":%.6g,\"checksum\":%llu%s}\n",
              pft::version, c.field.c_str(), c.op.c_str(), c.log_n, c.cols, c.threads, c.reps, med, ns.front(), ns.back(),
              static_cast<double>(elems) / (med * 1e-9), static_cast<unsigned long long>(chk), extra);
}

template <class F> int ntt_bench(const Cfg& c) {
  const NttPlan<F> P(c.log_n);
  std::vector<typename F::T> a(P.N * c.cols);
  for (std::size_t i = 0; i < a.size(); ++i) a[i] = static_cast<typename F::T>(inp(1, i, F::P));
  const bool fwd = c.op == "fwd";
  if (!fwd && c.op != "inv") return 2;
  run(c, a.size(), [&] {
    if (fwd) ntt_forward_batch(P, a.data(), c.cols, c.threads); else ntt_inverse_batch(P, a.data(), c.cols, c.threads);
    return static_cast<u64>(a[a.size() / 3]);
  }, "");
  return 0;
}

int circle_bench(const Cfg& c) {
  // circle log_n = n + 1 (size 2^(n+1)); column-parallel over cols with std::thread
  if (c.log_n < 1 || c.log_n > 27) return 2;
  const unsigned n = c.log_n - 1;
  const circle::Plan P(n);
  const circle::Plan PB(std::min(29u, n + c.blowup));
  std::vector<std::vector<u32>> cols(c.cols, std::vector<u32>(P.N));
  for (std::size_t k = 0; k < c.cols; ++k) for (std::size_t i = 0; i < P.N; ++i) cols[k][i] = static_cast<u32>(inp(k, i, M31::P));
  std::vector<std::vector<u32>> outs(c.cols);
  auto body = [&](std::size_t k) {
    if (c.op == "interp") outs[k] = circle::interpolate(P, cols[k]);
    else if (c.op == "eval") outs[k] = circle::evaluate(P, cols[k]);
    else outs[k] = circle::lde(P, PB, cols[k]);
  };
  if (c.op != "interp" && c.op != "eval" && c.op != "lde") return 2;
  char extra[64];
  std::snprintf(extra, sizeof extra, ",\"blowup_log\":%u", c.op == "lde" ? PB.n - n : 0u);
  run(c, P.N * c.cols, [&] { detail::parallel_cols(c.cols, c.threads, body); return static_cast<u64>(outs[0][P.N / 3]); }, extra);
  return 0;
}
}  // namespace

int main(int argc, char** argv) {
  Cfg c;
  for (int i = 1; i < argc; ++i) {
    const char* s = argv[i];
    const char* eq = std::strchr(s, '=');
    if (!eq) return 2;
    const std::string k(s, eq), v(eq + 1);
    const unsigned long x = std::strtoul(v.c_str(), nullptr, 10);
    if (k == "field") c.field = v; else if (k == "op") c.op = v;
    else if (k == "log_n") c.log_n = static_cast<unsigned>(x); else if (k == "cols") c.cols = x;
    else if (k == "threads") c.threads = static_cast<unsigned>(x); else if (k == "reps") c.reps = static_cast<unsigned>(std::max(1ul, x));
    else if (k == "warmup") c.warmup = static_cast<unsigned>(x); else if (k == "blowup") c.blowup = static_cast<unsigned>(std::max(1ul, x));
    else return 2;
  }
  if (c.field == "babybear") return c.log_n <= 27 ? ntt_bench<BabyBear>(c) : 2;
  if (c.field == "goldilocks") return c.log_n <= 32 ? ntt_bench<Goldilocks>(c) : 2;
  if (c.field == "m31") return circle_bench(c);
  return 2;
}
