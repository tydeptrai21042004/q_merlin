/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Convolution.Young
import QMellin.Transform.Plancherel
import QMellin.Transform.Operators
import QMellin.Fourier.HausdorffYoung

/-!
# The sharp Hausdorff–Young inequality for the `q`-Mellin transform

Theorem 3.4 of the paper on `L¹_c`, with the constant `K_q^{1/p'}`, and equality for delta
sequences.
-/

open MeasureTheory Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma continuous_line {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) : Continuous (line q c f) :=
  (mellin_inversion hq hf).1

lemma norm_line_le {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) (ω : ℝ) :
    ‖line q c f ω‖ ≤ nrm q 1 c f := by
  have h1 : Summable fun n : ℤ => ‖(q : ℂ) ^ ((n : ℂ) * (c + ω * I)) * f n‖ :=
    (summable_mellin hq hf (by simp)).norm
  have h2 : ∀ n : ℤ, ‖(q : ℂ) ^ ((n : ℂ) * (c + ω * I)) * f n‖ = wt q c n * ‖f n‖ := fun n => by
    rw [norm_mul, norm_cpow_q hq, wt]; simp
  unfold line mellin
  rw [norm_mul, norm_q_sub_one hq, nrm_one, ← tsum_congr h2]
  have : 0 < q - 1 := by linarith
  gcongr
  exact norm_tsum_le_tsum_norm h1

lemma memLp_line {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) (r : ℝ≥0∞) :
    MemLp (line q c f) r (omegaMeasure q) :=
  MemLp.of_bound (continuous_line hq hf).aestronglyMeasurable (nrm q 1 c f)
    (Filter.Eventually.of_forall (norm_line_le hq hf))

omit hq in
lemma K_eq : K q = period q * (q - 1) := by unfold K period; ring

/-- Theorem 3.4 on `L¹_c`:
`‖M_q f(c+i·)‖_{L^{p'}(Ω_q)} ≤ K_q^{1/p'} ‖f‖_{p,c}`, `1 ≤ p ≤ 2`. -/
theorem hausdorffYoung {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpp : p⁻¹ + p'⁻¹ = 1) {c : ℝ}
    {f : ℤ → ℂ} (hf : MemL q 1 c f) :
    (eLpNorm (line q c f) p' (omegaMeasure q)).toReal ≤ K q ^ (1 / p'.toReal) * nrm q p c f := by
  have h1 : 0 < q - 1 := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpt : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hper := period_pos hq
  rcases hp.eq_or_lt with h | h
  · subst h
    have hp't : p' = ∞ := by
      rw [inv_one] at hpp
      have : p'⁻¹ = 0 := by
        by_contra hne
        exact absurd hpp (ne_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top hne))
      exact ENNReal.inv_eq_zero.1 this
    subst hp't
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul]
    rw [eLpNorm_exponent_top]
    refine ENNReal.toReal_le_of_le_ofReal (nrm_nonneg hq _ _ _) ?_
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (norm_line_le hq hf))
  · have : Fact (0 < period q) := ⟨hper⟩
    have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hp'0 : p' ≠ 0 := fun h0 => by simp [h0] at hpp
    have hp't : p' ≠ ∞ := fun h0 => by
      rw [h0, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpp
      exact h.ne hpp.symm
    have hP' : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp't
    have hsum : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
      have := congrArg ENNReal.toReal hpp
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hp'0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hc : p.toReal.HolderConjugate p'.toReal := by
      refine Real.holderConjugate_iff.2 ⟨?_, hsum⟩
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 h
      simpa using this
    have hP2 : p.toReal ≤ 2 := by
      have := ENNReal.toReal_mono (by norm_num) hp2
      simpa using this
    have hsp : Summable fun n => (wt q c n * ‖f n‖) ^ p.toReal := by
      have := (Memℓp.of_exponent_ge hf hp).summable hP
      simpa only [norm_W hq] using this
    have hcf : ∀ n, ‖lineCoeff q c f n‖ ^ p.toReal =
        (q - 1) ^ p.toReal * (wt q c n * ‖f n‖) ^ p.toReal :=
      fun n => by
        rw [norm_lineCoeff hq, Real.mul_rpow h1.le (mul_nonneg (wt_pos hq c n).le (norm_nonneg _))]
    have hY := hy_synth (T := period q) (summable_lineCoeff hq hf) hc hP2
      (by simp_rw [hcf]; exact hsp.mul_left _)
    simp_rw [hcf] at hY
    rw [tsum_mul_left] at hY
    have hS0 : 0 ≤ ∑' n, (wt q c n * ‖f n‖) ^ p.toReal := tsum_nonneg fun n =>
      Real.rpow_nonneg (mul_nonneg (wt_pos hq c n).le (norm_nonneg _)) _
    have hI0 : 0 ≤ ∫ x, ‖synth (period q) (lineCoeff q c f) x‖ ^ p'.toReal
        ∂AddCircle.haarAddCircle :=
      integral_nonneg fun x => by positivity
    rw [(memLp_line hq hf p').eLpNorm_eq_integral_rpow_norm hp'0 hp't,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _),
      integral_line_rpow hq hf, Real.mul_rpow hper.le hI0, ← one_div]
    unfold nrm
    rw [if_neg hpt]
    rw [Real.mul_rpow (by positivity) hS0, ← Real.rpow_mul h1.le, mul_one_div_cancel hP.ne',
      Real.rpow_one] at hY
    calc _ ≤ period q ^ (1 / p'.toReal) *
          ((q - 1) * (∑' n, (wt q c n * ‖f n‖) ^ p.toReal) ^ (1 / p.toReal)) := by gcongr
      _ = _ := by
        rw [K_eq, Real.mul_rpow hper.le h1.le, Real.mul_rpow h1.le hS0]
        have : (q - 1) = (q - 1) ^ (1 / p'.toReal) * (q - 1) ^ (1 / p.toReal) := by
          rw [← Real.rpow_add h1, one_div, one_div, add_comm, hsum, Real.rpow_one]
        nth_rewrite 1 [this]; ring

/-- Theorem 3.4, sharpness: equality holds for every `e_k`. -/
theorem hausdorffYoung_sharp {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hpp : p⁻¹ + p'⁻¹ = 1) (c : ℝ) (k : ℤ) :
    (eLpNorm (line q c (e q k)) p' (omegaMeasure q)).toReal =
    K q ^ (1 / p'.toReal) * nrm q p c (e q k) ∧
      0 < nrm q p c (e q k) := by
  have h1 : 0 < q - 1 := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp'0 : p' ≠ 0 := fun h0 => by simp [h0] at hpp
  have hper := period_pos hq
  have hw := wt_pos hq c k
  have hn : ∀ ω, ‖line q c (e q k) ω‖ = ‖(wt q c k : ℂ)‖ := fun ω => by
    have : Fact (1 < q) := ⟨hq⟩
    unfold line
    rw [mellin_eq_laurent, laurent_e, norm_zpow, norm_cpow_q hq, Complex.norm_real,
      Real.norm_of_nonneg hw.le, wt_eq_zpow hq]
    simp
  have hμ : (omegaMeasure q) Set.univ = ENNReal.ofReal (period q) := by
    rw [omegaMeasure_eq, Measure.restrict_apply_univ, Real.volume_Ioc]; congr 1; ring
  have hμ0 : omegaMeasure q ≠ 0 := fun h0 => by
    rw [h0] at hμ
    exact (ENNReal.ofReal_pos.2 hper).ne' (by rw [← hμ]; rfl)
  have hsum : 1 / p.toReal + 1 / p'.toReal = 1 := by
    have := congrArg ENNReal.toReal hpp
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hp'0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one, ← one_div, ← one_div] at this
  rw [eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hn), eLpNorm_const _ hp'0 hμ0, hμ,
    ENNReal.toReal_mul, nrm_e hq hp0, toReal_enorm, Complex.norm_real, Real.norm_of_nonneg hw.le,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hper.le]
  refine ⟨?_, by positivity⟩
  rw [K_eq, Real.mul_rpow hper.le h1.le]
  have : (q - 1) ^ (1 / p'.toReal) * (q - 1) ^ (1 / p.toReal - 1) = 1 := by
    rw [← Real.rpow_add h1, show 1 / p'.toReal + (1 / p.toReal - 1) = 0 by linarith, Real.rpow_zero]
  linear_combination (-(period q ^ (1 / p'.toReal) * wt q c k)) * this

end

end QMellin
