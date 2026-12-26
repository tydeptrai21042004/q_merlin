/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.Example
import QMellin.Beurling.Spectrum
import QMellin.Beurling.ZeroDivisors
import QMellin.BohnerGuseinov.Laplace
import QMellin.BohnerGuseinov.OneSided
import QMellin.BohnerGuseinov.Shift
import QMellin.BohnerGuseinov.Taylor
import QMellin.BohnerGuseinov.Transfer
import QMellin.Convolution.Algebra
import QMellin.Convolution.Extension
import QMellin.Convolution.HausdorffYoung
import QMellin.Convolution.Weights
import QMellin.Convolution.Young
import QMellin.DeltaIntegral
import QMellin.Features.Stability
import QMellin.Heat.Kernel
import QMellin.Heat.OperatorNorm
import QMellin.Heat.Solution
import QMellin.Transform.Basic
import QMellin.Transform.Operators
import QMellin.Transform.Plancherel
import QMellin.WeightedNorm

/-!
# Index of the results of the paper

Every numbered result of the paper is available here under its number, in the namespace
`QMellin.Paper`. Each entry is an alias of a theorem with a descriptive name, so that hovering over
an entry, or `#check QMellin.Paper.theorem_2_3`, shows the formal statement.
-/

namespace QMellin.Paper

/-! ### Section 1: Integration and norms -/

/-- Proposition 1.1: `Δt/t` is a Haar measure of `q^ℤ`; every point has mass `q - 1`. -/
alias proposition_1_1 := deltaInt_haar

/-- Proposition 1.2(i): the delta integral is `q` times the Jackson integral. -/
alias proposition_1_2_i := deltaInt_eq_jackson

/-- Proposition 1.2(ii): the same relation for the measures `Δt/t` and `dx/x`. -/
alias proposition_1_2_ii := deltaInt_div_eq_jackson

/-- Proposition 1.3(i): `W_c : L^p_c → L^p_0` is a bijective isometry with inverse `W_{-c}`. -/
alias proposition_1_3_i := weight_isometry

/-- Proposition 1.3(ii): comparison of the norms on `q^ℤ` and `ℓℤ`. -/
alias proposition_1_3_ii := nrmT_eq

/-! ### Section 2: The `q`-Mellin transform -/

/-- Lemma 2.2: uniform convergence, continuity and holomorphy on the annulus. -/
alias lemma_2_2 := laurent_regularity

/-- Equation (2.2): the transform has period `2πi/ln q`. -/
alias equation_2_2 := mellin_periodic

/-- Theorem 2.3: the inversion formula. -/
alias theorem_2_3 := mellin_inversion

/-- Theorem 2.3: the transform is injective. -/
alias theorem_2_3_injective := mellin_injective

/-- Theorem 2.4: the Plancherel identity on `L¹_c`. -/
alias theorem_2_4 := mellin_plancherel

/-- Theorem 2.4: the unique extension to a unitary operator on `L²_c`. -/
alias theorem_2_4_unitary := mellin_unitary

/-- Proposition 2.5(i): translations. -/
alias proposition_2_5_i := mellin_shift

/-- Proposition 2.5(ii): the Euler operator. -/
alias proposition_2_5_ii := mellin_euler

/-- Proposition 2.5(iii): the symmetric second-order Euler operator. -/
alias proposition_2_5_iii := mellin_Lq

/-- Proposition 2.5(iv): the delta derivative. -/
alias proposition_2_5_iv := mellin_Dq

/-- Remark 2.6: the second delta derivative. -/
alias remark_2_6 := mellin_Dq_Dq

/-! ### Section 3: Mellin convolution and sharp constants -/

/-- Theorem 3.2(i): `L¹_c` is closed under convolution, and the transform is multiplicative. -/
alias theorem_3_2_i := conv_memL_one

/-- Theorem 3.2(ii): `L¹_c` is the Banach algebra `BeurlingAlg q c c`. -/
alias theorem_3_2_ii := beurlingAlg_diag

/-- Theorem 3.2(iii): `W_c` is an isomorphism of algebras. -/
alias theorem_3_2_iii := W_multiplicative

/-- Theorem 3.3: Young's inequality with constant one. -/
alias theorem_3_3 := young

/-- Theorem 3.3: equality for delta sequences. -/
alias theorem_3_3_sharp := young_sharp

/-- Theorem 3.4: the Hausdorff–Young inequality on `L¹_c`. -/
alias theorem_3_4 := hausdorffYoung

/-- Theorem 3.4: the unique extension to `L^p_c`. -/
alias theorem_3_4_extension := hausdorffYoung_extension

/-- Theorem 3.4: equality for delta sequences. -/
alias theorem_3_4_sharp := hausdorffYoung_sharp

/-! ### Section 4: Beurling algebras -/

/-- Lemma 4.2(i): the weight is submultiplicative. -/
alias lemma_4_2_i := wI_add_le

/-- Lemma 4.2(ii): `L¹_I` is the intersection of the spaces `L¹_c`, `c ∈ I`. -/
alias lemma_4_2_ii := summable_wI_iff

/-- Lemma 4.2(iii): the two branches of the weight. -/
alias lemma_4_2_iii := wI_eq_wt

/-- Theorem 4.3: the character space is homeomorphic to the closed annulus. -/
alias theorem_4_3 := gelfandHomeo

/-- Theorem 4.3: the Gelfand transform is the `q`-Mellin transform. -/
alias theorem_4_3_gelfand := gelfand_eq_mellin

/-- Theorem 4.3: the annulus is a quotient of the strip `S_I`. -/
alias theorem_4_3_strip := strip_isQuotientMap

/-- Corollary 4.4: Wiener's theorem. -/
alias corollary_4_4 := wiener

/-- Corollary 4.4: uniqueness and transform of the inverse. -/
alias corollary_4_4_inverse := wiener_inverse

/-- Corollary 4.5: the Wiener–Lévy theorem. -/
alias corollary_4_5 := wienerLevy

/-- Corollary 4.6(i): no zero divisors for `c₁ < c₂`. -/
alias corollary_4_6_i := no_zero_divisors

/-- Corollary 4.6(ii): zero divisors for a single exponent. -/
alias corollary_4_6_ii := exists_zero_divisors

/-- Section 1.3: `L¹_I` has no zero divisors if and only if `c₁ < c₂`. -/
alias section_1_3 := no_zero_divisors_iff

/-- Figure 2: `e₀ - a e₁` is invertible if and only if `a < 1/2` or `a > 2`. -/
alias figure_2 := exampleFn_invertible

/-! ### Section 5: Bohner–Guseinov convolution -/

/-- Lemma 5.1: the recursion solves the shifting problem. -/
alias lemma_5_1_exists := shift_isShift

/-- Lemma 5.1: the solution is unique. -/
alias lemma_5_1_unique := shift_unique

/-- Proposition 5.2(i): Taylor expansion of an arbitrary function on `q^{ℕ₀}`. -/
alias proposition_5_2_i := taylor_expansion

/-- Proposition 5.2(ii): the derivative of a convolution. -/
alias proposition_5_2_ii := D_bgConv

/-- Proposition 5.2(iii): the coefficient formula (5.2), without a growth condition. -/
alias proposition_5_2_iii := coef_bgConv_succ

/-- Proposition 5.2(iv): `𝒜` is closed under convolution. -/
alias proposition_5_2_iv := expType_bgConv

/-- Theorem 5.4(i): the transfer map is multiplicative. -/
alias theorem_5_4_i := T_bgConv

/-- Theorem 5.4(i): the transfer map is a bijection from `𝒜` onto `𝒮`. -/
alias theorem_5_4_i_bijective := T_bijOn

/-- Theorem 5.4(ii): `𝒮₀` is isomorphic to the ring of convergent power series. -/
alias theorem_5_4_ii_equiv := oneSidedRingEquiv

/-- Theorem 5.4(ii): `F` is invertible if and only if `F(1) ≠ 0`. -/
alias theorem_5_4_ii_isUnit := oneSided_isUnit_iff

/-- Theorem 5.4(ii): `𝒮` is a maximal ideal of `𝒮₀`. -/
alias theorem_5_4_ii_maximal := strictIdeal_isMaximal

/-- Theorem 5.4(ii): `𝒮` is the only maximal ideal of `𝒮₀`. -/
alias theorem_5_4_ii_unique := strictIdeal_unique

/-- Theorem 5.4(iii): `𝒜` has no identity. -/
alias theorem_5_4_iii := bgConv_no_identity

/-- Theorem 5.4(iii): `𝒜` is not isomorphic to `𝒮₀`. -/
alias theorem_5_4_iii_not_iso := bgConv_not_iso

/-- Theorem 5.4(iv): the Laplace transform as a power series. -/
alias theorem_5_4_iv := laplace_eq

/-- Theorem 5.4(iv): the Laplace transform as a `q`-Mellin transform. -/
alias theorem_5_4_iv_mellin := laplace_eq_mellin

/-! ### Section 6: Applications -/

/-- Theorem 6.1(i): transforms of the two kernels. -/
alias theorem_6_1_i := mellin_heatKernel

/-- Theorem 6.1(i): both kernels belong to `L¹_I` for every `I`. -/
alias theorem_6_1_i_mem := heatKernel_mem

/-- Theorem 6.1(i): the semigroup property and the inverse kernel. -/
alias theorem_6_1_i_semigroup := heatKernel_semigroup

/-- Theorem 6.1(ii): existence and uniqueness in `L^p_c`, `1 ≤ p ≤ ∞`. -/
alias theorem_6_1_ii := heat_existence_uniqueness

/-- Theorem 6.1(iii): the exact operator norms (6.7). -/
alias theorem_6_1_iii := heat_opNorm

/-- Theorem 6.1(iii): the inverse operator. -/
alias theorem_6_1_iii_inverse := heat_inverse

/-- Theorem 6.1(iii): the contraction property on `L^p_0`. -/
alias theorem_6_1_iii_contraction := heat_contraction

/-- Proposition 6.3(i): invariance under non-circular shifts. -/
alias proposition_6_3_i := jet_shift_invariant

/-- Proposition 6.3(ii): the bounds (6.13). -/
alias proposition_6_3_ii := jet_bounds

/-- Proposition 6.3(iii): the Lipschitz estimate (6.14). -/
alias proposition_6_3_iii := jet_lipschitz

end QMellin.Paper
