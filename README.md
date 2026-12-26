# The q-Mellin transform and Beurling algebras on q^ℤ

A Lean 4 formalization of the paper *The q-Mellin Transform and Beurling Algebras on the Geometric Lattice
q^ℤ* by Trần Kim Hương and Nguyễn Xuân Thảo (Hanoi University of Science and Technology).

All theorems, propositions, lemmas and corollaries of the paper are proved. The proofs contain no `sorry`
and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The speech-recognition
experiment of Section 6.2 is empirical and is not part of the formalization.

## Main results

| Result | Paper | Lean |
|---|---|---|
| Inversion and Plancherel | Theorems 2.3, 2.4 | `mellin_inversion`, `mellin_plancherel`, `mellin_unitary` |
| Young's inequality, constant 1 | Theorem 3.3 | `young`, `young_sharp` |
| Hausdorff–Young inequality, constant K_q^{1/p'} | Theorem 3.4 | `hausdorffYoung`, `hausdorffYoung_sharp` |
| Gelfand spectrum is a closed annulus | Theorem 4.3 | `gelfandHomeo`, `gelfand_eq_mellin` |
| Wiener and Wiener–Lévy theorems | Corollaries 4.4, 4.5 | `wiener`, `wienerLevy` |
| No zero divisors if and only if c₁ < c₂ | Corollary 4.6 | `no_zero_divisors_iff` |
| Coefficient formula for arbitrary functions | Proposition 5.2 | `coef_bgConv_succ` |
| Unique maximal ideal, local ring | Theorem 5.4 | `strictIdeal_unique`, `oneSided_isLocalRing` |
| Heat equation and exact operator norms | Theorem 6.1 | `heat_existence_uniqueness`, `heat_opNorm` |

To read the results in the order of the paper, open [`QMellin/PaperIndex.lean`](QMellin/PaperIndex.lean),
where each one appears under its number, for example `QMellin.Paper.theorem_2_3`. The full table, the
modelling choices and the places where a formal proof differs from the written one are in
[`docs/paper-correspondence.md`](docs/paper-correspondence.md).

## Building

Install [elan](https://github.com/leanprover/elan), then run

```
lake exe cache get              # download compiled Mathlib
lake build                      # check the library
lake test                       # axiom audit and statement checks
```

The project uses Lean 4.33.0 and Mathlib v4.33.0; `lake-manifest.json` fixes all dependencies. Two further
checks need only Python 3:

```
python3 scripts/check_style.py      # headers, line length, forbidden words
python3 scripts/check_section5.py   # Section 5 in exact rational arithmetic, independent of Lean
```

## Structure

```
QMellin/
  Basic, DeltaIntegral, WeightedNorm     definitions, Haar measure, weighted norms (Section 1)
  Fourier/                               Fourier series, Hausdorff–Young inequality on ℤ
  Transform/                             inversion, Plancherel, operator rules (Section 2)
  Convolution/                           convolution algebra, sharp inequalities (Section 3)
  Beurling/                              spectrum, Wiener theorems, zero divisors (Section 4)
  BohnerGuseinov/                        time-scale convolution, local ring, Laplace transform (Section 5)
  Heat/                                  heat kernel, heat equation, operator norms (Section 6.1)
  Features/                              q-Mellin jet features (Section 6.2)
  PaperIndex                             all results under their numbers in the paper
QMellinTest/                             axiom audit, statement checks
docs/                                    correspondence with the paper
scripts/                                 style check, numerical cross-check
```

## Notation

| Paper | Lean |
|---|---|
| f(qⁿ) | `f n`, with `f : ℤ → ℂ` |
| L^p_c(q^ℤ), its norm (1.3) | `MemL q p c`, `nrm q p c` |
| W_c | `W q c` |
| M_q f(s), M_q f(c + iω) | `mellin q f s`, `line q c f ω` |
| f ⋆_q g | `conv q f g` |
| e_k, K_q | `e q k`, `K q` |
| L¹_I(q^ℤ), I = [c₁, c₂] | `BeurlingAlg q c₁ c₂` |
| f *_BG g, a_k(f), h_k(qⁿ, 1) | `bgConv q f g`, `coef q k f`, `h q k n` |
| 𝒜, 𝒮₀, 𝒮, 𝒯 | `ExpType q`, `OneSided q`, `strictIdeal q`, `T q` |
| 𝒢_τ, ℋ_τ, λ_q | `heatKernel q τ`, `heatKernelInv q τ`, `heatSymbol q` |

## Use of AI

The Lean code was written with Claude (Anthropic) at the direction of the authors. Every proof is checked by
the Lean kernel.

## Citation and license

Citation data are in [`CITATION.cff`](CITATION.cff). The code is released under the
[Apache License 2.0](LICENSE).
