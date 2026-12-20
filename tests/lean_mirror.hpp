// Literal C++ transcription of the gated Lean DEFINITIONS (not the library code paths), used to
// emit spec-conformance vectors. Each function names its Lean source; the runner checks that the
// quoted Lean definition lines are present verbatim in the staged kits (smoke runner, LEAN_LINES).
// Deliberate, value-preserving deviations (stated in SPEC.md section 6):
//  (d1) cPowM31 / bPow / Gold.pw are linear recursions in Lean; here binary exponentiation (same value).
//  (d2) Lean pointwise recursions over Fin-functions are evaluated as whole vectors (same values).
//  (d3) Int / Nat sums are accumulated with a per-step Euclidean reduction (same residue).
// Copyright Keven Crick. Apache-2.0.
#pragma once
#include <cstdint>
#include <vector>

namespace leanm {

using i128 = __int128;
using u128 = unsigned __int128;
using I = long long;
inline i128 emod(i128 a, i128 p) { i128 r = a % p; return r < 0 ? r + p : r; }  // Lean Int.emod

// ---------------------------------------------------------------- ZKFieldOMMA.PrimeFields / Radix16NTT
constexpr i128 pM31Int = 2147483647;       // def pM31Int : Int := 2147483647
constexpr i128 pBBInt = 2013265921;        // def pBBInt : Int := 2013265921
struct C { i128 a, b; };
inline bool operator==(C u, C v) { return u.a == v.a && u.b == v.b; }
// def cMulM31 (a b : Int × Int) : Int × Int := ((a.1 * b.1 - a.2 * b.2) % pM31Int, (a.1 * b.2 + a.2 * b.1) % pM31Int)
inline C cMulM31(C a, C b) { return {emod(a.a * b.a - a.b * b.b, pM31Int), emod(a.a * b.b + a.b * b.a, pM31Int)}; }
// def cPowM31 (z) : Nat → _ | 0 => (1, 0) | n + 1 => cMulM31 z (cPowM31 z n)      [d1]
inline C cPowM31(C z, std::uint64_t n) {
  C r{1, 0};
  while (n) { if (n & 1) r = cMulM31(r, z); z = cMulM31(z, z); n >>= 1; }
  return r;
}
constexpr C zetaM31{1556715293, 978592373};  // def zetaM31 : Int × Int := (1556715293, 978592373)

// ---------------------------------------------------------------- ZKFieldOMMAM31ParamRoots
constexpr C gM31{429496730, 858993458};       // def gM31 : Int × Int := (429496730, 858993458)
// def sqAux : Nat → Int × Int → Int × Int   (n squarings, accumulator form)
inline C sqAux(unsigned n, C z) { for (unsigned i = 0; i < n; ++i) z = cMulM31(z, z); return z; }
inline C zTop() { return sqAux(3, gM31); }                      // def zTop := sqAux 3 gM31
inline C rootP(unsigned m) { return sqAux(28 - 4 * m, zTop()); }  // def rootP m := sqAux (28 - 4 * m) zTop

// ---------------------------------------------------------------- ZKFieldOMMAM31CircleDefs
// def fpAux : Nat → Int → Nat → Int → Int | 0,_,_,acc => acc
//   | fuel+1, b, e, acc => if e = 0 then acc else fpAux fuel ((b*b) % p) (e/2) (if e % 2 = 1 then (acc*b) % p else acc)
inline i128 fpAux(unsigned fuel, i128 b, std::uint64_t e, i128 acc) {
  for (; fuel > 0; --fuel) {
    if (e == 0) return acc;
    i128 nb = emod(b * b, pM31Int);
    acc = (e % 2 == 1) ? emod(acc * b, pM31Int) : acc;
    b = nb; e /= 2;
  }
  return acc;
}
inline i128 fInv(i128 a) { return fpAux(32, emod(a, pM31Int), 2147483647 - 2, 1); }  // def fInv
inline i128 inv2() { return fInv(2); }                                              // def inv2
inline i128 v2M(i128 x) { return emod(2 * x * x - 1, pM31Int); }                     // def v2M

// ---------------------------------------------------------------- ZKFieldOMMAM31CircleGen1
// def bxP : Nat → Nat → Int → Int | 0,_,_ => 1 | m+1, j, x => ((if j % 2 = 1 then x else 1) * bxP m (j / 2) (v2M x)) % p
inline i128 bxP(unsigned m, std::uint64_t j, i128 x) {
  if (m == 0) return 1;
  return emod(((j % 2 == 1) ? x : i128{1}) * bxP(m - 1, j / 2, v2M(x)), pM31Int);
}
// def bcP (n j) (pt) := ((if j % 2 = 1 then pt.2 else 1) * bxP n (j / 2) pt.1) % p
inline i128 bcP(unsigned n, std::uint64_t j, C pt) { return emod(((j % 2 == 1) ? pt.b : i128{1}) * bxP(n, j / 2, pt.a), pM31Int); }
// def evalC (n) (c : Fin (2^(n+1)) → Int) (pt) := (sum2P (n+1) (fun j => c j * bcP n j.val pt)) % p      [d3]
inline i128 evalC(unsigned n, const std::vector<i128>& c, C pt) {
  i128 s = 0;
  for (std::uint64_t j = 0; j < c.size(); ++j) s = emod(s + c[j] * bcP(n, j, pt), pM31Int);
  return s;
}

// ---------------------------------------------------------------- ZKFieldOMMAM31CircleGroup / Domain
inline C gP(std::uint64_t e) { return cPowM31(gM31, e); }                                     // def gP e := cPowM31 gM31 e
inline std::uint64_t dExp(unsigned n, std::uint64_t i) { return (std::uint64_t{1} << (29 - n)) * (2 * i + 1); }  // def dExp
inline C Dstd(unsigned n, std::uint64_t k) { return gP(dExp(n, k)); }                         // def Dstd n k := gP (dExp n k.val)

// ---------------------------------------------------------------- ZKFieldOMMAM31CircleGen3 (scaled) / Gen5 (unscaled)
using V = std::vector<i128>;
// def foldX m xs := fun i => v2M (xs (lo2 m i))
inline V foldX(const V& xs) { V r(xs.size() / 2); for (std::size_t i = 0; i < r.size(); ++i) r[i] = v2M(xs[i]); return r; }
// evenP: ((g lo + g rev) * inv2) % p ;  oddP: ((g lo - g rev) * fInv (2 * xs lo)) % p ; rev2 m i = 2^(m+1) - 1 - i
// evenPU: (g lo + g rev) % p ;          oddPU: ((g lo - g rev) * fInv (xs lo)) % p
template <bool U> V evenP(const V& g) {
  const std::size_t h = g.size() / 2; V r(h);
  for (std::size_t i = 0; i < h; ++i) r[i] = U ? emod(g[i] + g[g.size() - 1 - i], pM31Int) : emod((g[i] + g[g.size() - 1 - i]) * inv2(), pM31Int);
  return r;
}
template <bool U> V oddP(const V& xs, const V& g) {
  const std::size_t h = g.size() / 2; V r(h);
  for (std::size_t i = 0; i < h; ++i) r[i] = emod((g[i] - g[g.size() - 1 - i]) * (U ? fInv(xs[i]) : fInv(2 * xs[i])), pM31Int);
  return r;
}
// def xFFT : (m) → xs → g → j | 0,_,g,_ => g 0 % p
//   | m+1, xs, g, j => if j % 2 = 0 then xFFT m (foldX m xs) (evenP m g) (hi2 m j) else xFFT m (foldX m xs) (oddP m xs g) (hi2 m j)   [d2]
template <bool U> V xFFT(unsigned m, const V& xs, const V& g) {
  if (m == 0) return V{emod(g[0], pM31Int)};
  const V fx = foldX(xs);
  const V E = xFFT<U>(m - 1, fx, evenP<U>(g)), O = xFFT<U>(m - 1, fx, oddP<U>(xs, g));
  V r(g.size());
  for (std::size_t j = 0; j < r.size(); ++j) r[j] = (j % 2 == 0) ? E[j / 2] : O[j / 2];
  return r;
}
// def cFFT n D f j := if j % 2 = 0 then xFFT n (xsC n D) (evenP n f) (hi2 n j) else xFFT n (xsC n D) (oddPC n D f) (hi2 n j)
// xsC n D := fun i => (D (lo2 n i)).1 ; oddPC: ((f lo - f rev) * fInv (2 * (D lo).2)) % p ; oddPCU: * fInv (D lo).2
template <bool U> V cFFT(unsigned n, const std::vector<C>& D, const V& f) {
  const std::size_t H = f.size() / 2;
  V xs(H), ys(H);
  for (std::size_t i = 0; i < H; ++i) { xs[i] = D[i].a; ys[i] = D[i].b; }
  const V E = xFFT<U>(n, xs, evenP<U>(f)), O = xFFT<U>(n, xs, oddP<U>(ys, f));
  V r(f.size());
  for (std::size_t j = 0; j < r.size(); ++j) r[j] = (j % 2 == 0) ? E[j / 2] : O[j / 2];
  return r;
}

// ---------------------------------------------------------------- ZKFieldOMMAM31CircleExt / Van
// def padN : (b n) → c → _ | 0,_,c => c | b+1, n, c => padC (n + b) (padN b n c) ; padC: if j < 2^(n+1) then c j else 0
inline V padN(unsigned b, const V& c) { V r(c.size() << b, 0); for (std::size_t j = 0; j < c.size(); ++j) r[j] = c[j]; return r; }
// def Zv : Nat → Int → Int | 0, x => x % p | t+1, x => v2M (Zv t x)
inline i128 Zv(unsigned t, i128 x) { return t == 0 ? emod(x, pM31Int) : v2M(Zv(t - 1, x)); }

// ---------------------------------------------------------------- ZKFieldOMMABBParamRoots / Net / Inv
inline i128 bMul(i128 a, i128 b) { return emod(a * b, pBBInt); }            // def bMul a b := (a * b) % pBBInt
inline i128 bPow(i128 z, std::uint64_t n) {                                // def bPow  [d1]
  i128 r = 1; while (n) { if (n & 1) r = bMul(r, z); z = bMul(z, z); n >>= 1; } return r;  // bPow z 0 = 1 (unreduced 1)
}
inline i128 sqB(unsigned n, i128 z) { for (unsigned i = 0; i < n; ++i) z = bMul(z, z); return z; }  // def sqB
inline i128 gBB() { return bPow(31, 15); }                                  // def gBB : Int := bPow 31 15
inline i128 rootBB(unsigned m) { return sqB(27 - 4 * m, gBB()); }           // def rootBB m := sqB (27 - 4 * m) gBB
constexpr i128 inv16BB = 1887436801;                                        // def inv16BB : Int := 1887436801
inline i128 invBB(unsigned m) { i128 r = 1; for (unsigned i = 0; i < m; ++i) r = bMul(inv16BB, r); return r; }  // def invBB
inline std::uint64_t p16(unsigned m) { return std::uint64_t{1} << (4 * m); }
// def nttB m r c := bPow (rootBB m) ((r.val * c.val) % 16 ^ m) ; def dftB m x r := (sumP m (fun c => nttB m r c * x c)) % pBBInt
inline V dftB(unsigned m, const V& x) {
  const std::uint64_t N = p16(m); const i128 w = rootBB(m); V y(N);
  for (std::uint64_t r = 0; r < N; ++r) { i128 s = 0; for (std::uint64_t c = 0; c < N; ++c) s = emod(s + bPow(w, (r * c) % N) * x[c], pBBInt); y[r] = s; }
  return y;
}
// def inttB m r c := (invBB m * bPow (rootBB m) (((16 ^ m - r.val) * c.val) % 16 ^ m)) % pBBInt ; idftB analogous to dftB
inline V idftB(unsigned m, const V& y) {
  const std::uint64_t N = p16(m); const i128 w = rootBB(m), s0 = invBB(m); V x(N);
  for (std::uint64_t r = 0; r < N; ++r) {
    i128 s = 0;
    for (std::uint64_t c = 0; c < N; ++c) s = emod(s + emod(s0 * bPow(w, ((N - r) * c) % N), pBBInt) * y[c], pBBInt);
    x[r] = s;
  }
  return x;
}

// ---------------------------------------------------------------- Gold (Fold / Ring64 / Roots / Transform; Nat semantics)
namespace gold {
constexpr u128 p = 18446744069414584321ull;            // def p : Nat := 18446744069414584321
inline u128 res(u128 x) { return x % p; }               // def res x := ⟨x % p, _⟩
inline u128 add(u128 a, u128 b) { return res(a + b); }  // def add a b := res (a.val + b.val)
inline u128 mul(u128 a, u128 b) { return res(a * b); }  // def mul a b := res (a.val * b.val)   (a, b < p < 2^64)
constexpr u128 m = p - 1;                                // def m := res (p-1)
inline u128 neg(u128 a) { return mul(m, a); }            // def neg a := mul m a
inline u128 sub(u128 a, u128 b) { return add(a, neg(b)); }
constexpr u128 half = 9223372034707292161ull;            // def half := res 9223372034707292161
inline u128 pw(u128 w, std::uint64_t n) { u128 r = 1; while (n) { if (n & 1) r = mul(r, w); w = mul(w, w); n >>= 1; } return r; }  // [d1]
inline u128 sq(u128 a) { return mul(a, a); }
inline u128 tower(unsigned k, u128 w) { for (unsigned i = 0; i < k; ++i) w = sq(w); return w; }
constexpr u128 seed = 1753635133440165772ull;            // def seed := res 1753635133440165772
inline u128 root(unsigned k) { return tower(32 - k, seed); }  // def root k := tower (32-k) seed
// Ix k encoded as an integer with the leading Bool at bit 0: low(code) = code, high(code) = bitrev_k(code).
inline std::uint64_t high(unsigned k, std::uint64_t q) { std::uint64_t r = 0; for (unsigned i = 0; i < k; ++i) { r = (r << 1) | (q & 1); q >>= 1; } return r; }
using GV = std::vector<u128>;
// def ntt : k → w → v | 0,_,v => v | k+1, w, v => merge k w (fun b => ntt k (sq w) (side k v b))
// merge k w z q := let t := mul (pw w (high k q.2)) (z true q.2); if q.1 then sub (z false q.2) t else add (z false q.2) t
inline GV ntt(unsigned k, u128 w, const GV& v) {
  if (k == 0) return v;
  const std::size_t H = v.size() / 2;
  GV s0(H), s1(H);
  for (std::size_t i = 0; i < H; ++i) { s0[i] = v[2 * i]; s1[i] = v[2 * i + 1]; }  // side k v b
  const GV z0 = ntt(k - 1, sq(w), s0), z1 = ntt(k - 1, sq(w), s1);
  GV r(v.size());
  for (std::size_t q2 = 0; q2 < H; ++q2) {
    const u128 t = mul(pw(w, high(k - 1, q2)), z1[q2]);
    r[2 * q2] = add(z0[q2], t); r[2 * q2 + 1] = sub(z0[q2], t);
  }
  return r;
}
// def intt : k → w → v | 0,_,v => v | k+1, w, v => fun q => intt k (sq w) (separate k w v q.1) q.2
// separate k w v b i := a = v(false,i), c = v(true,i); if b then unscale (k+1) w (high k i) (mul half (sub a c)) else mul half (add a c)
// unscale k w j x := mul (pw w ((2^k-1)*j)) x
inline GV intt(unsigned k, u128 w, const GV& v) {
  if (k == 0) return v;
  const std::size_t H = v.size() / 2;
  GV out(v.size());
  for (int b = 0; b < 2; ++b) {
    GV s(H);
    for (std::size_t i = 0; i < H; ++i) {
      const u128 a = v[2 * i], c = v[2 * i + 1];
      s[i] = b ? mul(pw(w, ((std::uint64_t{1} << k) - 1) * high(k - 1, i)), mul(half, sub(a, c))) : mul(half, add(a, c));
    }
    const GV R = intt(k - 1, sq(w), s);
    for (std::size_t q2 = 0; q2 < H; ++q2) out[b + 2 * q2] = R[q2];
  }
  return out;
}
}  // namespace gold

}  // namespace leanm
