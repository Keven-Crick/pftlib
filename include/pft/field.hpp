// pftlib: prime-field transform library (internal, unreleased).
// Copyright Keven Crick. Apache-2.0 (internal release candidate; not published).
//
// Field arithmetic for M31 (2^31 - 1), BabyBear (15 * 2^27 + 1) and Goldilocks (2^64 - 2^32 + 1).
// Representation: canonical residues in [0, P), matching the Lean model's Int `%` / Nat `%` (Euclidean)
// convention, so every value the library returns is exactly the Lean value (see SPEC.md section 2).
#pragma once
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace pft {

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = unsigned __int128;  // GCC / Clang (documented requirement)

// ---------------------------------------------------------------- M31
struct M31 {
  using T = u32;
  static constexpr T P = 0x7fffffffu;  // pM31Int = 2147483647
  static constexpr const char* name = "M31";
  static constexpr T reduce64(u64 x) {
    u64 r = (x & P) + (x >> 31);  // < 2^31 + 2^33
    r = (r & P) + (r >> 31);      // < 2^31 + 8
    return static_cast<T>(r >= P ? r - P : r);
  }
  static constexpr T from_u64(u64 x) { return reduce64(x); }
  static constexpr T add(T a, T b) { T s = a + b; return s >= P ? s - P : s; }
  static constexpr T sub(T a, T b) { return a >= b ? a - b : a + (P - b); }
  static constexpr T mul(T a, T b) { return reduce64(static_cast<u64>(a) * b); }
};

// ---------------------------------------------------------------- BabyBear
struct BabyBear {
  using T = u32;
  static constexpr T P = 2013265921u;  // pBBInt = 2^31 - 2^27 + 1
  static constexpr const char* name = "BabyBear";
  static constexpr unsigned TWO_ADICITY = 27;
  static constexpr T from_u64(u64 x) { return static_cast<T>(x % P); }
  static constexpr T add(T a, T b) { T s = a + b; return s >= P ? s - P : s; }
  static constexpr T sub(T a, T b) { return a >= b ? a - b : a + (P - b); }
  static constexpr T mul(T a, T b) { return static_cast<T>((static_cast<u64>(a) * b) % P); }
  // Lean: gBB = bPow 31 15 (order 2^27); rootBB m = sqB (27 - 4m) gBB.  Here: root(k) = sqB (27 - k) gBB.
  static constexpr T GEN_2ADIC_BASE = 31, GEN_2ADIC_EXP = 15;
};

// ---------------------------------------------------------------- Goldilocks
struct Goldilocks {
  using T = u64;
  static constexpr T P = 0xFFFFFFFF00000001ull;  // 18446744069414584321
  static constexpr T EPS = 0xFFFFFFFFull;        // 2^64 mod P (Lean Fold.fold64)
  static constexpr const char* name = "Goldilocks";
  static constexpr unsigned TWO_ADICITY = 32;
  // Lean Roots.seed = res 1753635133440165772 = 7^(2^32 - 1) (seed_from_seven); root k = tower (32 - k) seed.
  static constexpr T SEED = 1753635133440165772ull;
  static constexpr T reduce128(u128 x) {
    const u64 lo = static_cast<u64>(x), hi = static_cast<u64>(x >> 64);
    const u64 hh = hi >> 32, hl = hi & EPS;
    u64 t0 = lo - hh;
    if (lo < hh) t0 -= EPS;  // borrow: 2^64 == EPS (mod P)
    const u64 t1 = hl * EPS;  // 2^96 == -1, 2^64 == EPS
    u64 t2 = t0 + t1;
    if (t2 < t0) t2 += EPS;  // carry
    return t2 >= P ? t2 - P : t2;
  }
  static constexpr T from_u64(u64 x) { return x >= P ? x - P : x; }
  static constexpr T add(T a, T b) { u64 s = a + b; return (s < a || s >= P) ? s - P : s; }
  static constexpr T sub(T a, T b) { return a >= b ? a - b : a + (P - b); }
  static constexpr T mul(T a, T b) { return reduce128(static_cast<u128>(a) * b); }
};

// ---------------------------------------------------------------- generic helpers
template <class F> constexpr typename F::T pow(typename F::T a, u64 e) {
  typename F::T r = 1;
  while (e) { if (e & 1) r = F::mul(r, a); a = F::mul(a, a); e >>= 1; }
  return r;
}
// Fermat inverse; inv(0) = 0, matching the Lean fInv convention (0^(p-2) = 0).
template <class F> constexpr typename F::T inv(typename F::T a) { return pow<F>(a, F::P - 2); }

// Montgomery batch inversion; every input must be nonzero.
template <class F> void batch_inv(std::vector<typename F::T>& v) {
  using T = typename F::T;
  const std::size_t n = v.size();
  if (n == 0) return;
  std::vector<T> pre(n);
  T acc = 1;
  for (std::size_t i = 0; i < n; ++i) {
    if (v[i] == 0) throw std::domain_error("pft::batch_inv: zero element");
    pre[i] = acc; acc = F::mul(acc, v[i]);
  }
  T ia = inv<F>(acc);
  for (std::size_t i = n; i-- > 0;) { T vi = v[i]; v[i] = F::mul(ia, pre[i]); ia = F::mul(ia, vi); }
}

// Root of exact order 2^k for the NTT fields, by repeated squaring of the order-2^ADICITY generator.
template <class F> typename F::T two_adic_root(unsigned k) {
  if (k > F::TWO_ADICITY) throw std::invalid_argument("pft::two_adic_root: k exceeds two-adicity");
  typename F::T g;
  if constexpr (requires { F::SEED; }) g = F::SEED;
  else g = pow<F>(F::GEN_2ADIC_BASE, F::GEN_2ADIC_EXP);
  for (unsigned i = 0; i < F::TWO_ADICITY - k; ++i) g = F::mul(g, g);
  return g;
}

}  // namespace pft
