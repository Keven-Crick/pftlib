# `pftlib`: Header-Only C++20 Prime-Field Transform Library with Lean 4 Vector Conformance

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25442513.svg)](https://doi.org/10.5281/zenodo.25442513)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25442513`](https://doi.org/10.5281/zenodo.25442513) (Concept DOI: [`10.5281/zenodo.25442512`](https://doi.org/10.5281/zenodo.25442512))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Companion Lean Proofs:** [`parametric-circle-ntt-fft-lean4`](https://doi.org/10.5281/zenodo.25440585)  
**Scope & Non-Claims:** Portable header-only ISO C++20 library (`include/pft/{field,ntt,circle,pft}.hpp`) implementing lab-defined Mersenne-31 circle FFT/LDE/vanishing polynomial, BabyBear radix-16 NTT/INTT, and Goldilocks NTT/INTT directly from gated pure-`Init` Lean `4.37.0` definitions. **No claim is made about Plonky3, ICICLE, Stwo, or any external library, and no throughput claim is made in this v1.0.0 conformance release.** **Priority is unassessed.**

---

## Verified Dual-ISA Conformance (`x86_64 == aarch64`)

- **Lean `#eval` vs. C++ mirror:** `4,544` lines, `0` mismatches, SHA-256 `e8e23acc…` identical on `x86_64` and `aarch64` (circle $n \le 6$, BabyBear $m \le 2$, Goldilocks $k \le 6$).
- **Portable `-O2` mirror vs. library:** `55,744` lines, `0` mismatches, SHA-256 `88b38773…` identical on `x86_64` and `aarch64` (circle $n \le 9$ + LDE/Zv, BabyBear $m \le 3$, Goldilocks $k \le 12$).
- **Sanitizer (`ASan+UBSan`) mirror vs. library:** `12,224` lines, `0` mismatches, `0` sanitizer errors, SHA-256 `fdd22938…` identical on `x86_64` and `aarch64`.

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
```
