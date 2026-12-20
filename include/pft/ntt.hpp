// pftlib: radix-2 NTT for BabyBear and Goldilocks (internal, unreleased). Copyright Keven Crick. Apache-2.0.
//
// Convention (SPEC.md section 4): natural order in, natural order out,
//   forward  y_t = sum_j x_j * w^(j t),         w = two_adic_root<F>(k), N = 2^k
//   inverse  x_j = N^-1 * sum_t y_t * w^(-j t)
// Lean ties: BabyBear N = 16^m (m <= 6): dftB / idftB (doi:10.5281/zenodo.25440585);
// Goldilocks k <= 32: Gold.ntt / Gold.intt via ntt_spec + roundtrip (pure-Init Lean 4.37.0).
// The butterfly network below is NOT itself Lean-proved; it is conformance-tested (SPEC.md section 6).
#pragma once
#include <algorithm>
#include <thread>
#include <vector>

#include "field.hpp"

namespace pft {

inline std::size_t bitrev(std::size_t x, unsigned bits) {
  std::size_t r = 0;
  for (unsigned i = 0; i < bits; ++i) { r = (r << 1) | (x & 1); x >>= 1; }
  return r;
}

template <class F> struct NttPlan {
  using T = typename F::T;
  unsigned k = 0;
  std::size_t N = 1;
  std::vector<T> tw, itw;  // w^j and w^-j, j < N/2
  T ninv = 1;
  explicit NttPlan(unsigned k_) : k(k_), N(std::size_t{1} << k_) {
    const T w = two_adic_root<F>(k), wi = inv<F>(w);
    tw.resize(N / 2 ? N / 2 : 1); itw.resize(tw.size());
    tw[0] = itw[0] = 1;
    for (std::size_t j = 1; j < N / 2; ++j) { tw[j] = F::mul(tw[j - 1], w); itw[j] = F::mul(itw[j - 1], wi); }
    ninv = inv<F>(F::from_u64(N % F::P));
  }
};

namespace detail {
template <class F> void ntt_core(const NttPlan<F>& p, typename F::T* a, const std::vector<typename F::T>& tw) {
  const std::size_t N = p.N;
  for (std::size_t i = 0; i < N; ++i) { std::size_t r = bitrev(i, p.k); if (i < r) std::swap(a[i], a[r]); }
  for (std::size_t len = 2; len <= N; len <<= 1) {
    const std::size_t half = len / 2, step = N / len;
    for (std::size_t s = 0; s < N; s += len)
      for (std::size_t j = 0; j < half; ++j) {
        const auto u = a[s + j], v = F::mul(a[s + j + half], tw[j * step]);
        a[s + j] = F::add(u, v); a[s + j + half] = F::sub(u, v);
      }
  }
}
template <class Fn> void parallel_cols(std::size_t cols, unsigned threads, Fn&& fn) {
  threads = std::max(1u, std::min<unsigned>(threads, static_cast<unsigned>(cols ? cols : 1)));
  if (threads == 1) { for (std::size_t c = 0; c < cols; ++c) fn(c); return; }
  std::vector<std::thread> pool;
  for (unsigned t = 0; t < threads; ++t)
    pool.emplace_back([&, t] { for (std::size_t c = t; c < cols; c += threads) fn(c); });
  for (auto& th : pool) th.join();
}
}  // namespace detail

// In place, one column of length N (canonical inputs required).
template <class F> void ntt_forward(const NttPlan<F>& p, typename F::T* a) { detail::ntt_core(p, a, p.tw); }
template <class F> void ntt_inverse(const NttPlan<F>& p, typename F::T* a) {
  detail::ntt_core(p, a, p.itw);
  for (std::size_t i = 0; i < p.N; ++i) a[i] = F::mul(a[i], p.ninv);
}
// Batch: `cols` contiguous columns of length N; columns split across `threads` std::threads.
template <class F> void ntt_forward_batch(const NttPlan<F>& p, typename F::T* a, std::size_t cols, unsigned threads) {
  detail::parallel_cols(cols, threads, [&](std::size_t c) { ntt_forward(p, a + c * p.N); });
}
template <class F> void ntt_inverse_batch(const NttPlan<F>& p, typename F::T* a, std::size_t cols, unsigned threads) {
  detail::parallel_cols(cols, threads, [&](std::size_t c) { ntt_inverse(p, a + c * p.N); });
}

}  // namespace pft
