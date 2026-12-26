# Correspondence with the paper

Every entry of the second column is in the namespace `QMellin.Paper` (file `QMellin/PaperIndex.lean`)
and is an alias of the declaration in the third column. Section 5 follows the revised text
(Lemma 5.1, Proposition 5.2, Remark 5.3, Theorem 5.4).

## Section 1: Integration and norms

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Proposition 1.1 | `proposition_1_1` | `deltaInt_haar` | `DeltaIntegral.lean` | `Δt/t` is a Haar measure of `q^ℤ`; every point has mass `q - 1`. |
| Proposition 1.2(i) | `proposition_1_2_i` | `deltaInt_eq_jackson` | `DeltaIntegral.lean` | the delta integral is `q` times the Jackson integral. |
| Proposition 1.2(ii) | `proposition_1_2_ii` | `deltaInt_div_eq_jackson` | `DeltaIntegral.lean` | the same relation for the measures `Δt/t` and `dx/x`. |
| Proposition 1.3(i) | `proposition_1_3_i` | `weight_isometry` | `WeightedNorm.lean` | `W_c : L^p_c → L^p_0` is a bijective isometry with inverse `W_{-c}`. |
| Proposition 1.3(ii) | `proposition_1_3_ii` | `nrmT_eq` | `WeightedNorm.lean` | comparison of the norms on `q^ℤ` and `ℓℤ`. |

## Section 2: The `q`-Mellin transform

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Lemma 2.2 | `lemma_2_2` | `laurent_regularity` | `Transform/Basic.lean` | uniform convergence, continuity and holomorphy on the annulus. |
| Equation (2.2) | `equation_2_2` | `mellin_periodic` | `Transform/Basic.lean` | the transform has period `2πi/ln q`. |
| Theorem 2.3 | `theorem_2_3` | `mellin_inversion` | `Transform/Basic.lean` | the inversion formula. |
| Theorem 2.3 | `theorem_2_3_injective` | `mellin_injective` | `Transform/Basic.lean` | the transform is injective. |
| Theorem 2.4 | `theorem_2_4` | `mellin_plancherel` | `Transform/Plancherel.lean` | the Plancherel identity on `L¹_c`. |
| Theorem 2.4 | `theorem_2_4_unitary` | `mellin_unitary` | `Convolution/Extension.lean` | the unique extension to a unitary operator on `L²_c`. |
| Proposition 2.5(i) | `proposition_2_5_i` | `mellin_shift` | `Transform/Operators.lean` | translations. |
| Proposition 2.5(ii) | `proposition_2_5_ii` | `mellin_euler` | `Transform/Operators.lean` | the Euler operator. |
| Proposition 2.5(iii) | `proposition_2_5_iii` | `mellin_Lq` | `Transform/Operators.lean` | the symmetric second-order Euler operator. |
| Proposition 2.5(iv) | `proposition_2_5_iv` | `mellin_Dq` | `Transform/Operators.lean` | the delta derivative. |
| Remark 2.6 | `remark_2_6` | `mellin_Dq_Dq` | `Transform/Operators.lean` | the second delta derivative. |

## Section 3: Mellin convolution and sharp constants

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Theorem 3.2(i) | `theorem_3_2_i` | `conv_memL_one` | `Convolution/Algebra.lean` | `L¹_c` is closed under convolution, and the transform is multiplicative. |
| Theorem 3.2(ii) | `theorem_3_2_ii` | `beurlingAlg_diag` | `Convolution/Algebra.lean` | `L¹_c` is the Banach algebra `BeurlingAlg q c c`. |
| Theorem 3.2(iii) | `theorem_3_2_iii` | `W_multiplicative` | `Convolution/Algebra.lean` | `W_c` is an isomorphism of algebras. |
| Theorem 3.3 | `theorem_3_3` | `young` | `Convolution/Young.lean` | Young's inequality with constant one. |
| Theorem 3.3 | `theorem_3_3_sharp` | `young_sharp` | `Convolution/Young.lean` | equality for delta sequences. |
| Theorem 3.4 | `theorem_3_4` | `hausdorffYoung` | `Convolution/HausdorffYoung.lean` | the Hausdorff–Young inequality on `L¹_c`. |
| Theorem 3.4 | `theorem_3_4_extension` | `hausdorffYoung_extension` | `Convolution/Extension.lean` | the unique extension to `L^p_c`. |
| Theorem 3.4 | `theorem_3_4_sharp` | `hausdorffYoung_sharp` | `Convolution/HausdorffYoung.lean` | equality for delta sequences. |

## Section 4: Beurling algebras

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Lemma 4.2(i) | `lemma_4_2_i` | `wI_add_le` | `Convolution/Weights.lean` | the weight is submultiplicative. |
| Lemma 4.2(ii) | `lemma_4_2_ii` | `summable_wI_iff` | `Convolution/Weights.lean` | `L¹_I` is the intersection of the spaces `L¹_c`, `c ∈ I`. |
| Lemma 4.2(iii) | `lemma_4_2_iii` | `wI_eq_wt` | `Convolution/Weights.lean` | the two branches of the weight. |
| Theorem 4.3 | `theorem_4_3` | `gelfandHomeo` | `Beurling/Spectrum.lean` | the character space is homeomorphic to the closed annulus. |
| Theorem 4.3 | `theorem_4_3_gelfand` | `gelfand_eq_mellin` | `Beurling/Spectrum.lean` | the Gelfand transform is the `q`-Mellin transform. |
| Theorem 4.3 | `theorem_4_3_strip` | `strip_isQuotientMap` | `Beurling/Spectrum.lean` | the annulus is a quotient of the strip `S_I`. |
| Corollary 4.4 | `corollary_4_4` | `wiener` | `Beurling/Spectrum.lean` | Wiener's theorem. |
| Corollary 4.4 | `corollary_4_4_inverse` | `wiener_inverse` | `Beurling/Spectrum.lean` | uniqueness and transform of the inverse. |
| Corollary 4.5 | `corollary_4_5` | `wienerLevy` | `Beurling/Spectrum.lean` | the Wiener–Lévy theorem. |
| Corollary 4.6(i) | `corollary_4_6_i` | `no_zero_divisors` | `Beurling/ZeroDivisors.lean` | no zero divisors for `c₁ < c₂`. |
| Corollary 4.6(ii) | `corollary_4_6_ii` | `exists_zero_divisors` | `Beurling/ZeroDivisors.lean` | zero divisors for a single exponent. |
| Section 1.3 | `section_1_3` | `no_zero_divisors_iff` | `Beurling/ZeroDivisors.lean` | `L¹_I` has no zero divisors if and only if `c₁ < c₂`. |
| Figure 2 | `figure_2` | `exampleFn_invertible` | `Beurling/Example.lean` | `e₀ - a e₁` is invertible if and only if `a < 1/2` or `a > 2`. |

## Section 5: Bohner–Guseinov convolution

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Lemma 5.1 | `lemma_5_1_exists` | `shift_isShift` | `BohnerGuseinov/Shift.lean` | the recursion solves the shifting problem. |
| Lemma 5.1 | `lemma_5_1_unique` | `shift_unique` | `BohnerGuseinov/Shift.lean` | the solution is unique. |
| Proposition 5.2(i) | `proposition_5_2_i` | `taylor_expansion` | `BohnerGuseinov/Taylor.lean` | Taylor expansion of an arbitrary function on `q^{ℕ₀}`. |
| Proposition 5.2(ii) | `proposition_5_2_ii` | `D_bgConv` | `BohnerGuseinov/Shift.lean` | the derivative of a convolution. |
| Proposition 5.2(iii) | `proposition_5_2_iii` | `coef_bgConv_succ` | `BohnerGuseinov/Shift.lean` | the coefficient formula (5.2), without a growth condition. |
| Proposition 5.2(iv) | `proposition_5_2_iv` | `expType_bgConv` | `BohnerGuseinov/Transfer.lean` | `𝒜` is closed under convolution. |
| Theorem 5.4(i) | `theorem_5_4_i` | `T_bgConv` | `BohnerGuseinov/Transfer.lean` | the transfer map is multiplicative. |
| Theorem 5.4(i) | `theorem_5_4_i_bijective` | `T_bijOn` | `BohnerGuseinov/Transfer.lean` | the transfer map is a bijection from `𝒜` onto `𝒮`. |
| Theorem 5.4(ii) | `theorem_5_4_ii_equiv` | `oneSidedRingEquiv` | `BohnerGuseinov/OneSided.lean` | `𝒮₀` is isomorphic to the ring of convergent power series. |
| Theorem 5.4(ii) | `theorem_5_4_ii_isUnit` | `oneSided_isUnit_iff` | `BohnerGuseinov/OneSided.lean` | `F` is invertible if and only if `F(1) ≠ 0`. |
| Theorem 5.4(ii) | `theorem_5_4_ii_maximal` | `strictIdeal_isMaximal` | `BohnerGuseinov/OneSided.lean` | `𝒮` is a maximal ideal of `𝒮₀`. |
| Theorem 5.4(ii) | `theorem_5_4_ii_unique` | `strictIdeal_unique` | `BohnerGuseinov/OneSided.lean` | `𝒮` is the only maximal ideal of `𝒮₀`. |
| Theorem 5.4(iii) | `theorem_5_4_iii` | `bgConv_no_identity` | `BohnerGuseinov/Transfer.lean` | `𝒜` has no identity. |
| Theorem 5.4(iii) | `theorem_5_4_iii_not_iso` | `bgConv_not_iso` | `BohnerGuseinov/Transfer.lean` | `𝒜` is not isomorphic to `𝒮₀`. |
| Theorem 5.4(iv) | `theorem_5_4_iv` | `laplace_eq` | `BohnerGuseinov/Laplace.lean` | the Laplace transform as a power series. |
| Theorem 5.4(iv) | `theorem_5_4_iv_mellin` | `laplace_eq_mellin` | `BohnerGuseinov/Laplace.lean` | the Laplace transform as a `q`-Mellin transform. |

## Section 6: Applications

| Paper | Index entry | Declaration | File | Content |
|---|---|---|---|---|
| Theorem 6.1(i) | `theorem_6_1_i` | `mellin_heatKernel` | `Heat/Kernel.lean` | transforms of the two kernels. |
| Theorem 6.1(i) | `theorem_6_1_i_mem` | `heatKernel_mem` | `Heat/Kernel.lean` | both kernels belong to `L¹_I` for every `I`. |
| Theorem 6.1(i) | `theorem_6_1_i_semigroup` | `heatKernel_semigroup` | `Heat/Kernel.lean` | the semigroup property and the inverse kernel. |
| Theorem 6.1(ii) | `theorem_6_1_ii` | `heat_existence_uniqueness` | `Heat/Solution.lean` | existence and uniqueness in `L^p_c`, `1 ≤ p ≤ ∞`. |
| Theorem 6.1(iii) | `theorem_6_1_iii` | `heat_opNorm` | `Heat/OperatorNorm.lean` | the exact operator norms (6.7). |
| Theorem 6.1(iii) | `theorem_6_1_iii_inverse` | `heat_inverse` | `Heat/OperatorNorm.lean` | the inverse operator. |
| Theorem 6.1(iii) | `theorem_6_1_iii_contraction` | `heat_contraction` | `Heat/OperatorNorm.lean` | the contraction property on `L^p_0`. |
| Proposition 6.3(i) | `proposition_6_3_i` | `jet_shift_invariant` | `Features/Stability.lean` | invariance under non-circular shifts. |
| Proposition 6.3(ii) | `proposition_6_3_ii` | `jet_bounds` | `Features/Stability.lean` | the bounds (6.13). |
| Proposition 6.3(iii) | `proposition_6_3_iii` | `jet_lipschitz` | `Features/Stability.lean` | the Lipschitz estimate (6.14). |

## Supporting formulas

| Paper | Declaration | File |
|---|---|---|
| (2.4) | `line_eq_synth` | `Transform/Basic.lean` |
| λ_q and its values on the imaginary axis | `heatSymbol_eq_sinh`, `heatSymbol_I` | `Transform/Operators.lean` |
| Limits as q → 1⁺ (Remark 2.6) | `qnum_tendsto`, `heatSymbol_tendsto` | `Transform/Operators.lean` |
| (4.2) | `norm_comparison` | `Beurling/Spectrum.lean` |
| (4.21) | `spectrum_eq` | `Beurling/Spectrum.lean` |
| (5.8) | `oneSided_inverse_bound` | `BohnerGuseinov/OneSided.lean` |
| (6.5), (6.6) | `heat_formula`, `heat_spectral` | `Heat/Solution.lean` |
| (6.8) | `bessel_generating` | `Heat/Bessel.lean` |
| (6.9) | `nrm_heatKernel`, `nrm_heatKernelInv` | `Heat/Kernel.lean` |
| (6.11) | `Fc_eq_mellin`, `Jc_eq_deriv`, `heatMult_eq` | `Features/Basic.lean` |

## Differences between the formal and the written proofs

The statements agree with the paper. The following proofs take a different route.

- **Hausdorff–Young inequality (Theorem 3.4).** Mathlib has no Riesz–Thorin theorem. The inequality is
  deduced from the Hadamard three-lines theorem.
- **Wiener–Lévy theorem (Corollary 4.5).** The contour integral is replaced by D. J. Newman's
  Taylor-series argument.
- **Zero divisors (Corollary 4.6(ii)).** The two functions are built from the Bernoulli polynomial B₂
  instead of tent functions.

## Modelling choices

- A function on `q^ℤ` is a map `ℤ → ℂ`, with `f n = f(q^n)`; a function on `q^ℕ₀` is a map `ℕ → ℂ`.
- The operators in Theorems 2.4, 3.4 and 6.1(ii) act on `ℓ^p(ℤ)`, identified with `L^p_c` through `W_c`.
- A solution of the heat equation is a differentiable path in `L^p_c`. Its derivative is continuous because
  the operator is bounded; this last remark is not a separate lemma.
- The ring of convergent power series is the ring of formal power series with geometrically bounded
  coefficients.

## Not formalized

The speech-recognition experiment of Section 6.2 (Table 1 and the accuracy figures quoted in the text) is
empirical. Figures 1 and 3 are illustrations.
