/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.WeightedNorm
import QMellin.Fourier.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The `q`-Mellin transform

Sections 2.1 and 2.2 of the paper.

## Main results

* `laurent_regularity`: Lemma 2.2, convergence and holomorphy on an annulus.
* `mellin_periodic`: periodicity (2.2).
* `mellin_inversion`: Theorem 2.3, the inversion formula.
* `mellin_injective`: Theorem 2.3, injectivity.
-/

open MeasureTheory Complex Finset AddCircle
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-- The closed annulus `q^{c₁} ≤ |z| ≤ q^{c₂}`. -/
def annulus (q c₁ c₂ : ℝ) : Set ℂ := {z | q ^ c₁ ≤ ‖z‖ ∧ ‖z‖ ≤ q ^ c₂}

/-- The strip `S_I = {c₁ ≤ Re s ≤ c₂}`. -/
def strip (c₁ c₂ : ℝ) : Set ℂ := {s | c₁ ≤ s.re ∧ s.re ≤ c₂}

/-- The Beurling weight `w_I(n) = max(q^{nc₁}, q^{nc₂})`. -/
def wI (q c₁ c₂ : ℝ) (n : ℤ) : ℝ := max (wt q c₁ n) (wt q c₂ n)

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma annulus_ne_zero {c₁ c₂ : ℝ} {z : ℂ} (hz : z ∈ annulus q c₁ c₂) : z ≠ 0 := by
  have : 0 < q ^ c₁ := Real.rpow_pos_of_pos (by linarith) _
  exact norm_pos_iff.1 (this.trans_le hz.1)

lemma wI_pos (c₁ c₂ : ℝ) (n : ℤ) : 0 < wI q c₁ c₂ n := lt_max_of_lt_left (wt_pos hq _ _)

lemma norm_zpow_le_wI {c₁ c₂ : ℝ} {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (n : ℤ) :
    ‖z ^ n‖ ≤ wI q c₁ c₂ n := by
  have h0 : 0 < q ^ c₁ := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 < ‖z‖ := h0.trans_le hz.1
  rw [norm_zpow]
  unfold wI
  rw [wt_eq_zpow hq, wt_eq_zpow hq]
  rcases le_total 0 n with h | h
  · exact le_max_of_le_right (zpow_le_zpow_left₀ h hz0.le hz.2)
  · refine le_max_of_le_left ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by simp⟩
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (zpow_pos h0 _) (zpow_le_zpow_left₀ (by omega) h0.le hz.1)

lemma cpow_mem_annulus {c₁ c₂ : ℝ} {s : ℂ} (hs : s ∈ strip c₁ c₂) :
    (q : ℂ) ^ s ∈ annulus q c₁ c₂ := by
  unfold annulus
  rw [Set.mem_ofPred_eq, norm_cpow_q hq]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hq.le hs.1, Real.rpow_le_rpow_of_exponent_le hq.le hs.2⟩

lemma summable_wI {c₁ c₂ : ℝ} {f : ℤ → ℂ} (h1 : MemL q 1 c₁ f) (h2 : MemL q 1 c₂ f) :
    Summable fun n => wI q c₁ c₂ n * ‖f n‖ := by
  rw [memL_one_iff hq] at h1 h2
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (wI_pos hq _ _ n).le (norm_nonneg _))
    (fun n => ?_) (h1.add h2)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact max_le (le_add_of_nonneg_right (wt_pos hq _ _).le)
      (le_add_of_nonneg_left (wt_pos hq _ _).le)

lemma norm_term_le {c₁ c₂ : ℝ} (f : ℤ → ℂ) {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (n : ℤ) :
    ‖f n * z ^ n‖ ≤ wI q c₁ c₂ n * ‖f n‖ := by
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_zpow_le_wI hq hz n) (norm_nonneg _)

/-- Lemma 2.2: absolute and uniform convergence on the closed annulus, continuity there, and
holomorphy in the interior. -/
theorem laurent_regularity {c₁ c₂ : ℝ} {f : ℤ → ℂ} (h1 : MemL q 1 c₁ f) (h2 : MemL q 1 c₂ f) :
    (∀ z ∈ annulus q c₁ c₂, Summable fun n => ‖f n * z ^ n‖) ∧
    TendstoUniformlyOn (fun (s : Finset ℤ) z => ∑ n ∈ s, f n * z ^ n)
      (fun z => ∑' n : ℤ, f n * z ^ n) Filter.atTop (annulus q c₁ c₂) ∧
    ContinuousOn (laurent q f) (annulus q c₁ c₂) ∧
    DifferentiableOn ℂ (laurent q f) (interior (annulus q c₁ c₂)) := by
  have hs := summable_wI hq h1 h2
  have hc : ∀ n : ℤ, ContinuousOn (fun z : ℂ => f n * z ^ n) (annulus q c₁ c₂) := fun n z hz =>
    ((continuousAt_zpow₀ z n (Or.inl (annulus_ne_zero hq hz))).const_mul _).continuousWithinAt
  refine ⟨fun z hz => .of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_term_le hq f hz) hs, ?_, ?_, ?_⟩
  · exact tendstoUniformlyOn_tsum hs fun n z hz => norm_term_le hq f hz n
  · exact continuousOn_const.mul (continuousOn_tsum hc hs fun n z hz => norm_term_le hq f hz n)
  · refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_tsum_of_summable_norm hs (fun n z hz => ?_) isOpen_interior
      fun n z hz => norm_term_le hq f (interior_subset hz) n
    exact ((differentiableAt_zpow.2 (Or.inl (annulus_ne_zero hq (interior_subset hz)))).const_mul
      _).differentiableWithinAt

lemma log_ne : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'

lemma cpow_q (s : ℂ) : (q : ℂ) ^ s = cexp (Real.log q * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)),
    Complex.ofReal_log (by linarith)]

/-- (2.2): `M_q f(s) = (q-1) F(q^s) = M_q f(s + 2πi/ℓ)`. -/
theorem mellin_periodic (f : ℤ → ℂ) (s : ℂ) :
    mellin q f (s + 2 * π * I / Real.log q) = mellin q f s := by
  rw [mellin_eq_laurent, mellin_eq_laurent]
  congr 1
  rw [cpow_q hq, cpow_q hq, mul_add, Complex.exp_add]
  have : (Real.log q : ℂ) * (2 * π * I / Real.log q) = 2 * π * I := by
    field_simp [log_ne hq]
  rw [this, Complex.exp_two_pi_mul_I, mul_one]

/-! ### The transform on a vertical line as a Fourier series -/

/-- The period `2π/ℓ`. -/
def period (q : ℝ) : ℝ := 2 * π / Real.log q

lemma period_pos : 0 < period q := div_pos (by positivity) (Real.log_pos hq)

/-- `ω ↦ M_q f(c + iω)`. -/
def line (q c : ℝ) (f : ℤ → ℂ) (ω : ℝ) : ℂ := mellin q f (c + ω * I)

lemma kernel_eq (c ω : ℝ) (n : ℤ) :
    (q : ℂ) ^ ((n : ℂ) * (c + ω * I)) = (wt q c n : ℂ) *
    (fourier n (ω : AddCircle (period q))) := by
  rw [cpow_q hq, fourier_coe_apply, wt, Real.rpow_def_of_pos (by linarith), Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  unfold period
  have := log_ne hq
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The Fourier coefficients `(q-1) q^{nc} f_n` of `ω ↦ M_q f(c+iω)`. -/
def lineCoeff (q c : ℝ) (f : ℤ → ℂ) (n : ℤ) : ℂ := ((q : ℂ) - 1) * W q c f n

lemma norm_q_sub_one : ‖(q : ℂ) - 1‖ = q - 1 := by
  rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

lemma norm_lineCoeff (c : ℝ) (f : ℤ → ℂ) (n : ℤ) : ‖lineCoeff q c f n‖ =
    (q - 1) * (wt q c n * ‖f n‖) := by
  rw [lineCoeff, norm_mul, norm_q_sub_one hq, norm_W hq]

lemma summable_lineCoeff {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) : Summable fun n =>
    ‖lineCoeff q c f n‖ := by
  simp_rw [norm_lineCoeff hq]
  exact ((memL_one_iff hq c f).1 hf).mul_left _

/-- (2.4) -/
lemma line_eq_synth {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) (ω : ℝ) :
    haveI : Fact (0 < period q) := ⟨period_pos hq⟩
    line q c f ω = synth (period q) (lineCoeff q c f) (ω : AddCircle (period q)) := by
  have : Fact (0 < period q) := ⟨period_pos hq⟩
  rw [← (hasSum_synth_apply (T := period q) (summable_lineCoeff hq hf)
      (ω : AddCircle (period q))).tsum_eq]
  unfold line mellin
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [kernel_eq hq, lineCoeff, W]; ring

omit hq in
lemma period_half : -(π / Real.log q) + period q = π / Real.log q := by unfold period; ring

omit hq in
lemma haar_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (0 < period q)] (g : AddCircle (period q) → E) :
    ∫ x, g x ∂haarAddCircle =
      (period q)⁻¹ • ∫ ω in (-(π / Real.log q))..(π / Real.log q),
      g (ω : AddCircle (period q)) := by
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (period q) (-(π / Real.log q))
      g,
    period_half]

/-- Theorem 2.3 (inversion): `ω ↦ M_q f(c+iω)` is continuous, `2π/ℓ`-periodic, and
`f_n = K_q⁻¹ ∫_{Ω_q} M_q f(c+iω) q^{-n(c+iω)} dω`. -/
theorem mellin_inversion {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) :
    Continuous (line q c f) ∧ Function.Periodic (line q c f) (2 * π / Real.log q) ∧
    ∀ n : ℤ, f n = ((K q)⁻¹ : ℝ) * ∫ ω in (-(π / Real.log q))..(π / Real.log q),
      line q c f ω * (q : ℂ) ^ (-(n : ℂ) * (c + ω * I)) := by
  have : Fact (0 < period q) := ⟨period_pos hq⟩
  have hline : line q c f = fun ω : ℝ => synth (period q) (lineCoeff q c f)
      (ω : AddCircle (period q)) :=
    funext (line_eq_synth hq hf)
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [hline]; exact (synth (period q) (lineCoeff q c f)).continuous.comp
      (AddCircle.continuous_mk' _)
  · intro ω
    have h1 := mellin_periodic hq f (c + ω * I)
    unfold line
    rw [← h1]; congr 1; push_cast; ring
  · have h1 := fourierCoeff_synth (T := period q) (summable_lineCoeff hq hf) n
    rw [fourierCoeff_eq_intervalIntegral _ n (-(π / Real.log q)), period_half] at h1
    have hw : (wt q c n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos hq c n).ne'
    have h2 : ∀ ω : ℝ, line q c f ω * (q : ℂ) ^ (-(n : ℂ) * (c + ω * I)) =
        (wt q c n : ℂ)⁻¹ * (fourier (-n) (ω : AddCircle (period q)) •
          synth (period q) (lineCoeff q c f) (ω : AddCircle (period q))) := fun ω => by
      have h3 := kernel_eq hq c ω (-n)
      push_cast at h3
      have h4 : (wt q c (-n) : ℂ) = (wt q c n : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, wt_eq_zpow hq, wt_eq_zpow hq, zpow_neg]
      rw [h3, line_eq_synth hq hf, h4, smul_eq_mul]; ring
    simp_rw [h2]
    rw [intervalIntegral.integral_const_mul]
    set J := ∫ ω in (-(π / Real.log q))..(π / Real.log q), fourier (-n) (ω : AddCircle (period q)) •
          synth (period q) (lineCoeff q c f) (ω : AddCircle (period q)) with hJ
    rw [Complex.real_smul] at h1
    have h5 := q_sub_one_ne hq
    have h6 := log_ne hq
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h7 : J = (period q : ℂ) * (((q : ℂ) - 1) * ((wt q c n : ℂ) * f n)) := by
      have hp : (period q : ℂ) ≠ 0 := by exact_mod_cast (period_pos hq).ne'
      rw [show ((q : ℂ) - 1) * ((wt q c n : ℂ) * f n) = lineCoeff q c f n from rfl, ← h1]
      push_cast; field_simp
    rw [h7]
    unfold K period
    push_cast
    field_simp

/-- Theorem 2.3, uniqueness. -/
theorem mellin_injective {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f)
    (h0 : ∀ ω ∈ Set.Icc (-(π / Real.log q)) (π / Real.log q), line q c f ω = 0) : f = 0 := by
  funext n
  rw [(mellin_inversion hq hf).2.2 n, intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
  · simp
  · intro ω hω
    have h1 : -(π / Real.log q) ≤ π / Real.log q := by
      have := Real.log_pos hq
      have : 0 < π / Real.log q := by positivity
      linarith
    rw [Set.uIcc_of_le h1] at hω
    simp [h0 ω hω]

end

end QMellin
