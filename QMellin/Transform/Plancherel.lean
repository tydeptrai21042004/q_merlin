/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Transform.Basic

/-!
# The Plancherel identity

Theorem 2.4 of the paper on `L¹_c`. The unitary extension to `L²_c` is in
`QMellin.Convolution.Extension`.
-/

open MeasureTheory Complex Finset AddCircle
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- Lebesgue measure on `Ω_q = [-π/ℓ, π/ℓ]`. -/
def omegaMeasure (q : ℝ) : Measure ℝ := volume.restrict
    (Set.Icc (-(π / Real.log q)) (π / Real.log q))

omit hq in
lemma omegaMeasure_eq : omegaMeasure q = volume.restrict
    (Set.Ioc (-(π / Real.log q)) (-(π / Real.log q) + period q)) := by
  rw [period_half, omegaMeasure, Measure.restrict_congr_set Ioc_ae_eq_Icc]

instance : IsFiniteMeasure (omegaMeasure q) := by unfold omegaMeasure; infer_instance

lemma integral_omegaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ ω, g ω ∂(omegaMeasure q) = ∫ ω in (-(π / Real.log q))..(π / Real.log q), g ω := by
  have h1 : -(π / Real.log q) ≤ π / Real.log q := by
    have := Real.log_pos hq
    have : 0 < π / Real.log q := by positivity
    linarith
  rw [intervalIntegral.integral_of_le h1, omegaMeasure, integral_Icc_eq_integral_Ioc]

lemma K_pos : 0 < K q := by
  have := Real.log_pos hq
  have h1 : 0 < q - 1 := by linarith
  unfold K; positivity

lemma integral_line_rpow {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) (r : ℝ) :
    haveI : Fact (0 < period q) := ⟨period_pos hq⟩
    ∫ ω, ‖line q c f ω‖ ^ r ∂(omegaMeasure q) =
      period q * ∫ x, ‖synth (period q) (lineCoeff q c f) x‖ ^ r ∂haarAddCircle := by
  have : Fact (0 < period q) := ⟨period_pos hq⟩
  rw [integral_omegaMeasure hq, haar_eq_interval (fun x =>
      ‖synth (period q) (lineCoeff q c f) x‖ ^ r),
    smul_eq_mul, mul_inv_cancel_left₀ (period_pos hq).ne']
  simp_rw [line_eq_synth hq hf]

/-- Theorem 2.4, identity (2.6):
`∫ |t^c f(t)|² Δt/t = K_q⁻¹ ∫_{Ω_q} |M_q f(c+iω)|² dω`, and `L¹_c ⊂ L²_c`. -/
theorem mellin_plancherel {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) :
    MemL q 2 c f ∧ (q - 1) * ∑' n, (wt q c n * ‖f n‖) ^ 2 =
      (K q)⁻¹ * ∫ ω, ‖line q c f ω‖ ^ 2 ∂(omegaMeasure q) := by
  have : Fact (0 < period q) := ⟨period_pos hq⟩
  refine ⟨Memℓp.of_exponent_ge hf (by norm_num), ?_⟩
  have h1 := (parseval_synth (T := period q) (summable_lineCoeff hq hf)).tsum_eq
  have h2 := integral_line_rpow hq hf 2
  simp_rw [Real.rpow_two] at h2
  rw [h2, ← h1]
  simp_rw [norm_lineCoeff hq, mul_pow (q - 1)]
  rw [tsum_mul_left]
  have h3 : 0 < q - 1 := by linarith
  have h4 := Real.log_pos hq
  have h5 := Real.pi_pos
  unfold K period
  field_simp

lemma nrm_two_sq (c : ℝ) (f : ℤ → ℂ) :
    nrm q 2 c f ^ 2 = (q - 1) * ∑' n, (wt q c n * ‖f n‖) ^ 2 := by
  have h3 : 0 < q - 1 := by linarith
  unfold nrm
  rw [if_neg (by norm_num)]
  have h0 : 0 ≤ (q - 1) * ∑' n, (wt q c n * ‖f n‖) ^ (2 : ℝ≥0∞).toReal :=
    mul_nonneg h3.le (tsum_nonneg fun n =>
      Real.rpow_nonneg (mul_nonneg (wt_pos hq c n).le (norm_nonneg _)) _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp

end

end QMellin
