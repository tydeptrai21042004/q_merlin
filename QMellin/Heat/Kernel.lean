/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Heat.Bessel
import QMellin.Transform.Operators
import QMellin.Beurling.Algebra

/-!
# The heat kernel on `q^ℤ` and its inverse

Theorem 6.1(i) of the paper, and the norms (6.9).
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-- `x_τ = 2τ/ℓ²`. -/
def heatTime (q τ : ℝ) : ℝ := 2 * τ / Real.log q ^ 2

/-- (6.2): the heat kernel `𝒢_τ`. -/
def heatKernel (q τ : ℝ) (n : ℤ) : ℂ :=
  ((Real.exp (-heatTime q τ) * besselI n (heatTime q τ) : ℝ) : ℂ) / ((q : ℂ) - 1)

/-- (6.2): the inverse kernel `𝓗_τ`. -/
def heatKernelInv (q τ : ℝ) (n : ℤ) : ℂ :=
  ((Real.exp (heatTime q τ) * besselI n (heatTime q τ) : ℝ) : ℂ) * (-1) ^ n / ((q : ℂ) - 1)

section
variable {q : ℝ} (hq : 1 < q)
include hq

omit hq in
lemma heatTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ heatTime q τ := by unfold heatTime; positivity

lemma cosh_log (c : ℝ) : q ^ c + (q ^ c)⁻¹ = 2 * Real.cosh (c * Real.log q) := by
  have hq0 : 0 < q := by linarith
  rw [Real.cosh_eq, Real.rpow_def_of_pos hq0, ← Real.exp_neg, mul_comm (Real.log q) c]; ring

/-- (6.9), first formula, with membership in every `L¹_c`. -/
theorem nrm_heatKernel {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) : MemL q 1 c (heatKernel q τ) ∧
    nrm q 1 c (heatKernel q τ) = Real.exp (heatTime q τ * (Real.cosh (c * Real.log q) - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hx := heatTime_nonneg (q := q) hτ
  have h1 := (summable_bessel hx (Real.rpow_pos_of_pos hq0 c)).mul_left
    ((q - 1)⁻¹ * Real.exp (-heatTime q τ))
  have h2 : ∀ n : ℤ, wt q c n * ‖heatKernel q τ n‖ =
      (q - 1)⁻¹ * Real.exp (-heatTime q τ) * (besselI n (heatTime q τ) * (q ^ c) ^ n) := fun n => by
    unfold heatKernel
    rw [norm_div, norm_q_sub_one hq, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (besselI_nonneg n hx)), wt_eq_zpow hq]
    field_simp
  refine ⟨(memL_one_iff hq c _).2 (by simp_rw [h2]; exact h1.summable), ?_⟩
  rw [nrm_one]
  simp_rw [h2]
  rw [h1.tsum_eq, cosh_log hq, mul_assoc, mul_inv_cancel_left₀ hq1.ne', ← Real.exp_add]
  congr 1; ring

/-- (6.9), second formula, with membership in every `L¹_c`. -/
theorem nrm_heatKernelInv {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) : MemL q 1 c (heatKernelInv q τ) ∧
    nrm q 1 c (heatKernelInv q τ) = Real.exp (heatTime q τ * (Real.cosh (c * Real.log q) + 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hx := heatTime_nonneg (q := q) hτ
  have h1 := (summable_bessel hx (Real.rpow_pos_of_pos hq0 c)).mul_left
    ((q - 1)⁻¹ * Real.exp (heatTime q τ))
  have h2 : ∀ n : ℤ, wt q c n * ‖heatKernelInv q τ n‖ =
      (q - 1)⁻¹ * Real.exp (heatTime q τ) * (besselI n (heatTime q τ) * (q ^ c) ^ n) := fun n => by
    unfold heatKernelInv
    rw [norm_div, norm_mul, norm_q_sub_one hq, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (besselI_nonneg n hx)), wt_eq_zpow hq, norm_zpow, norm_neg,
      norm_one, one_zpow]
    field_simp
  refine ⟨(memL_one_iff hq c _).2 (by simp_rw [h2]; exact h1.summable), ?_⟩
  rw [nrm_one]
  simp_rw [h2]
  rw [h1.tsum_eq, cosh_log hq, mul_assoc, mul_inv_cancel_left₀ hq1.ne', ← Real.exp_add]
  congr 1; ring

/-- `Λ(z) = (z - 2 + z⁻¹)/ℓ²`, so that `λ_q(s) = Λ(q^s)`. -/
def heatSymbolZ (q : ℝ) (z : ℂ) : ℂ := (z - 2 + z⁻¹) / (Real.log q : ℂ) ^ 2

omit hq in
lemma heatSymbol_eq_heatSymbolZ (s : ℂ) : heatSymbol q s = heatSymbolZ q ((q : ℂ) ^ s) := by
  unfold heatSymbol heatSymbolZ; rw [Complex.cpow_neg]

lemma laurent_heatKernel (τ : ℝ) {z : ℂ} (hz : z ≠ 0) : laurent q (heatKernel q τ) z =
    cexp (τ * heatSymbolZ q z) := by
  have hq1 := q_sub_one_ne hq
  have h1 := (bessel_generating (heatTime q τ) hz).mul_left (cexp (-heatTime q τ) / ((q : ℂ) - 1))
  unfold laurent
  have h2 : ∀ n : ℤ, heatKernel q τ n * z ^ n =
      cexp (-heatTime q τ) / ((q : ℂ) - 1) * ((besselI n (heatTime q τ) : ℂ) * z ^ n) := fun n => by
    unfold heatKernel; push_cast; ring
  simp_rw [h2]
  rw [h1.tsum_eq, ← mul_assoc, mul_div_cancel₀ _ hq1, ← Complex.exp_add]
  congr 1
  have := log_ne hq
  unfold heatSymbolZ heatTime
  push_cast; field_simp; ring

lemma laurent_heatKernelInv (τ : ℝ) {z : ℂ} (hz : z ≠ 0) : laurent q (heatKernelInv q τ) z =
    cexp (-(τ * heatSymbolZ q z)) := by
  have hq1 := q_sub_one_ne hq
  have h1 := (bessel_generating (heatTime q τ) (neg_ne_zero.2 hz)).mul_left
      (cexp (heatTime q τ) / ((q : ℂ) - 1))
  unfold laurent
  have h2 : ∀ n : ℤ, heatKernelInv q τ n * z ^ n =
      cexp (heatTime q τ) / ((q : ℂ) - 1) * ((besselI n (heatTime q τ) : ℂ) *
          (-z) ^ n) := fun n => by
    unfold heatKernelInv; rw [neg_eq_neg_one_mul z, mul_zpow]; push_cast; ring
  simp_rw [h2]
  rw [h1.tsum_eq, ← mul_assoc, mul_div_cancel₀ _ hq1, ← Complex.exp_add]
  congr 1
  have := log_ne hq
  unfold heatSymbolZ heatTime
  push_cast; field_simp; ring

/-- Theorem 6.1(i), (6.3): `M_q 𝒢_τ = e^{τλ_q}` and `M_q 𝓗_τ = e^{-τλ_q}` on all of `ℂ`. -/
theorem mellin_heatKernel (τ : ℝ) (s : ℂ) :
    mellin q (heatKernel q τ) s = cexp (τ * heatSymbol q s) ∧ mellin q (heatKernelInv q τ) s =
    cexp (-(τ * heatSymbol q s)) := by
  have hz : (q : ℂ) ^ s ≠ 0 := by rw [cpow_q hq]; exact Complex.exp_ne_zero _
  rw [mellin_eq_laurent, mellin_eq_laurent, heatSymbol_eq_heatSymbolZ, laurent_heatKernel hq τ hz,
      laurent_heatKernelInv hq τ hz]
  exact ⟨rfl, rfl⟩

/-- Theorem 6.1(i): both kernels belong to `L¹_I(q^ℤ)` for every `I = [c₁,c₂]`. -/
theorem heatKernel_mem {τ : ℝ} (hτ : 0 ≤ τ) (c₁ c₂ : ℝ) :
    (Summable fun n => wI q c₁ c₂ n * ‖heatKernel q τ n‖) ∧ Summable fun n =>
    wI q c₁ c₂ n * ‖heatKernelInv q τ n‖ :=
  ⟨summable_wI hq (nrm_heatKernel hq hτ c₁).1 (nrm_heatKernel hq hτ c₂).1,
    summable_wI hq (nrm_heatKernelInv hq hτ c₁).1 (nrm_heatKernelInv hq hτ c₂).1⟩

/-- Theorem 6.1(i), (6.4): `𝒢_τ ⋆ 𝒢_σ = 𝒢_{τ+σ}` and `𝒢_τ ⋆ 𝓗_τ = e₀`. -/
theorem heatKernel_semigroup {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    conv q (heatKernel q τ) (heatKernel q σ) = heatKernel q (τ + σ) ∧
    conv q (heatKernel q τ) (heatKernelInv q τ) = e q 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  let G : ∀ τ : ℝ, 0 ≤ τ → BeurlingAlg q 0 0 := fun τ h =>
      BeurlingAlg.mk (heatKernel q τ) (heatKernel_mem hq h 0 0).1
  let H : BeurlingAlg q 0 0 := BeurlingAlg.mk (heatKernelInv q τ) (heatKernel_mem hq hτ 0 0).2
  have h1 : G τ hτ * G σ hσ = G (τ + σ) (add_nonneg hτ hσ) := ev_injective fun z hz => by
    have hz0 := annulus_ne_zero hq hz
    rw [ev_mul hz]
    change laurent q (heatKernel q τ) z * laurent q (heatKernel q σ) z =
        laurent q (heatKernel q (τ + σ)) z
    rw [laurent_heatKernel hq _ hz0, laurent_heatKernel hq _ hz0, laurent_heatKernel hq _ hz0,
        ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : G τ hτ * H = 1 := ev_injective fun z hz => by
    have hz0 := annulus_ne_zero hq hz
    rw [ev_mul hz, ev_one]
    change laurent q (heatKernel q τ) z * laurent q (heatKernelInv q τ) z = 1
    rw [laurent_heatKernel hq _ hz0, laurent_heatKernelInv hq _ hz0, ← Complex.exp_add]; simp
  exact ⟨congrArg BeurlingAlg.val h1, congrArg BeurlingAlg.val h2⟩

end

end QMellin
