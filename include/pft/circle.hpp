// pftlib: M31 circle FFT, low-degree extension and vanishing polynomial (internal, unreleased).
// Copyright Keven Crick. Apache-2.0. Conventions: SPEC.md section 3 (lab-defined, tied to
// doi:10.5281/zenodo.25440585).
//
//   domain     Dstd n k = gP(2^(29-n) (2k+1)),  k < N = 2^(n+1),  gP e = gM31^e,  n <= 29
//   basis      b_j(x,y) = y^(j&1) * prod_{t>=1} v_t(x)^(bit t of j),  v_1 = x, v_(t+1) = 2 v_t^2 - 1
//   evaluate   f_k = sum_j c_j b_j(Dstd n k)                 (Lean evalC; fast path conformance-tested)
//   interpolate c = cFFT n (Dstd n) f                        (Lean cFFT; per-layer 1/2; proved inverse)
//   interpolate_unscaled = 2^(n+1) * interpolate             (Lean cFFTU, fftUStd_eq)
//   lde(n,b)   values on Dstd n -> values on the DISJOINT coset Dstd (n+b), b >= 1, n + b <= 29
//   Zv n x     = v2M^n(x),  zero on Dstd n, invertible on Dstd (n+b) for b >= 1 (b = 0 rejected)
// No claim about the Circle-STARK protocol, FRI, Stwo, Plonky3 or any other library.
#pragma once
#include <utility>
#include <vector>

#include "field.hpp"
#include "ntt.hpp"  // bitrev

namespace pft::circle {

using F = M31;
using T = M31::T;
struct Point { T x, y; };

constexpr Point G_M31{429496730u, 858993458u};  // Lean gM31, order 2^31 on x^2 + y^2 = 1
constexpr unsigned MAX_LOG = 29;                  // n <= 29 (circle group order 2^31)

constexpr Point cmul(Point a, Point b) {  // Lean cMulM31 on (x, y) = (Re, Im)
  return {F::sub(F::mul(a.x, b.x), F::mul(a.y, b.y)), F::add(F::mul(a.x, b.y), F::mul(a.y, b.x))};
}
constexpr Point gpow(Point g, u64 e) {
  Point r{1, 0};
  while (e) { if (e & 1) r = cmul(r, g); g = cmul(g, g); e >>= 1; }
  return r;
}
constexpr Point gP(u64 e) { return gpow(G_M31, e); }
constexpr u64 dexp(unsigned n, u64 k) { return (u64{1} << (29 - n)) * (2 * k + 1); }
constexpr T v2m(T x) { return F::sub(F::mul(2, F::mul(x, x)), 1); }  // Lean v2M: (2x^2 - 1) mod p

inline void check_n(unsigned n) { if (n > MAX_LOG) throw std::invalid_argument("pft::circle: n > 29"); }

// All 2^(n+1) points of Dstd n in natural order k (k-th point = gP(dexp n k)).
inline std::vector<Point> domain(unsigned n) {
  check_n(n);
  const std::size_t N = std::size_t{1} << (n + 1);
  std::vector<Point> d(N);
  const Point step = gP(u64{1} << (30 - n));
  d[0] = gP(dexp(n, 0));
  for (std::size_t k = 1; k < N; ++k) d[k] = cmul(d[k - 1], step);
  return d;
}

// Per-layer twiddles. Layer L (0 = y-split, 1..n = x-folds) acts on blocks of size S_L = N >> L,
// pairing position i with S_L - 1 - i (Lean lo2 / rev2), i < S_L / 2.
struct Plan {
  unsigned n = 0;
  std::size_t N = 2;
  std::vector<std::vector<T>> coord;   // y_i (L = 0) or folded x_i (L >= 1)
  std::vector<std::vector<T>> itw2;    // fInv(2 * coord)  (scaled, Lean oddP / oddPC)
  std::vector<std::vector<T>> itw1;    // fInv(coord)      (unscaled, Lean oddPU / oddPCU)
  explicit Plan(unsigned n_) : n(n_), N(std::size_t{1} << (n_ + 1)) {
    check_n(n);
    const auto d = domain(n);
    const std::size_t H = N / 2;
    coord.resize(n + 1); itw2.resize(n + 1); itw1.resize(n + 1);
    coord[0].resize(H);
    for (std::size_t i = 0; i < H; ++i) coord[0][i] = d[i].y;
    // xsC = x of D[i], i < 2^n (block size H at layer 1). foldX: xs'[i] = v2M(xs[i]), i < half.
    std::vector<T> xs(H);
    for (std::size_t i = 0; i < H; ++i) xs[i] = d[i].x;
    for (unsigned L = 1; L <= n; ++L) {
      const std::size_t S = N >> L;  // == xs.size()
      coord[L].assign(xs.begin(), xs.begin() + static_cast<std::ptrdiff_t>(S / 2));
      std::vector<T> nx(S / 2);
      for (std::size_t i = 0; i < S / 2; ++i) nx[i] = v2m(xs[i]);
      xs.swap(nx);
    }
    for (unsigned L = 0; L <= n; ++L) {
      itw1[L] = coord[L]; batch_inv<F>(itw1[L]);  // nonzero by goodC_std (y_nz / x_nz)
      itw2[L].resize(coord[L].size());
      for (std::size_t i = 0; i < coord[L].size(); ++i) itw2[L][i] = F::mul(F::P / 2 + 1, itw1[L][i]);  // 1/(2c)
    }
  }
};

constexpr T INV2 = F::P / 2 + 1;  // 1073741824 = Lean inv2

namespace detail {
template <bool Scaled> std::vector<T> interp(const Plan& p, std::vector<T> cur) {
  std::vector<T> nxt(p.N);
  for (unsigned L = 0; L <= p.n; ++L) {
    const std::size_t S = p.N >> L, h = S / 2;
    const auto& tw = Scaled ? p.itw2[L] : p.itw1[L];
    for (std::size_t s = 0; s < p.N; s += S)
      for (std::size_t i = 0; i < h; ++i) {
        const T a = cur[s + i], b = cur[s + S - 1 - i];
        const T e = F::add(a, b), o = F::sub(a, b);
        nxt[s + i] = Scaled ? F::mul(e, INV2) : e;
        nxt[s + h + i] = F::mul(o, tw[i]);
      }
    cur.swap(nxt);
  }
  std::vector<T> out(p.N);
  for (std::size_t j = 0; j < p.N; ++j) out[j] = cur[bitrev(j, p.n + 1)];
  return out;
}
}  // namespace detail

// values on Dstd n (natural k) -> coefficients (natural j). Lean: cFFT n (Dstd n).
inline std::vector<T> interpolate(const Plan& p, const std::vector<T>& f) { return detail::interp<true>(p, f); }
// Lean: cFFTU n (Dstd n) = 2^(n+1) * cFFT.
inline std::vector<T> interpolate_unscaled(const Plan& p, const std::vector<T>& f) { return detail::interp<false>(p, f); }

// coefficients -> values on Dstd n. Spec = Lean evalC (dense); this fast path is the layer-by-layer
// inverse of interpolate (a = e + c*o, b = e - c*o) and is conformance-tested, not Lean-proved.
inline std::vector<T> evaluate(const Plan& p, const std::vector<T>& c) {
  std::vector<T> cur(p.N), nxt(p.N);
  for (std::size_t j = 0; j < p.N; ++j) cur[bitrev(j, p.n + 1)] = c[j];
  for (unsigned L = p.n + 1; L-- > 0;) {
    const std::size_t S = p.N >> L, h = S / 2;
    const auto& cw = p.coord[L];
    for (std::size_t s = 0; s < p.N; s += S)
      for (std::size_t i = 0; i < h; ++i) {
        const T e = cur[s + i], t = F::mul(cur[s + h + i], cw[i]);
        nxt[s + i] = F::add(e, t);
        nxt[s + S - 1 - i] = F::sub(e, t);
      }
    cur.swap(nxt);
  }
  return cur;
}

// Lean padN b n: zero padding of the high coefficient indices.
inline std::vector<T> pad(const std::vector<T>& c, std::size_t to) {
  std::vector<T> r(to, 0);
  std::copy(c.begin(), c.end(), r.begin());
  return r;
}

// Low-degree extension: values on Dstd n -> values on the disjoint coset Dstd (n+b).
inline std::vector<T> lde(const Plan& small, const Plan& big, const std::vector<T>& f) {
  if (big.n <= small.n) throw std::invalid_argument("pft::circle::lde: need b >= 1");
  return evaluate(big, pad(interpolate(small, f), big.N));
}

// Lean Zv: Zv 0 x = x mod p; Zv (t+1) x = v2M (Zv t x).
constexpr T zv(unsigned n, T x) { for (unsigned t = 0; t < n; ++t) x = v2m(x); return x; }

// Zv n at every point of Dstd (n+b), plus inverses. b = 0 is rejected (false: Lean van_spot).
struct ZvExt { std::vector<T> value, inverse; };
inline ZvExt zv_on_extension(unsigned n, unsigned b) {
  if (b == 0) throw std::invalid_argument("pft::circle::zv_on_extension: b = 0 not allowed (Zv vanishes)");
  check_n(n + b);
  const auto d = domain(n + b);
  ZvExt r;
  r.value.resize(d.size());
  for (std::size_t k = 0; k < d.size(); ++k) r.value[k] = zv(n, d[k].x);
  r.inverse = r.value;
  batch_inv<F>(r.inverse);  // nonzero by zv_nonzero
  return r;
}

}  // namespace pft::circle
