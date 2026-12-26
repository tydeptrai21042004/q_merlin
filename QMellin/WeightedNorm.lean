/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Basic

/-!
# Weighted norms

Proposition 1.3 of the paper: multiplication by `t^c` is an isometry `L^p_c → L^p_0`, and the
logarithm transports `L^p_0(q^ℤ)` to `L^p(ℓℤ)`. The norm (1.3) is also compared with Mathlib's
`ℓ^p` norm.
-/

open scoped ENNReal

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma nrm_W (p : ℝ≥0∞) (c : ℝ) (f : ℤ → ℂ) : nrm q p 0 (W q c f) = nrm q p c f := by
  unfold nrm
  simp only [wt_zero_right, one_mul, norm_W hq]

omit hq in
lemma W_zero (f : ℤ → ℂ) : W q 0 f = f := by funext n; simp [W]

lemma W_neg_W (c : ℝ) (f : ℤ → ℂ) : W q (-c) (W q c f) = f := by
  funext n
  simp only [W, ← mul_assoc, ← Complex.ofReal_mul, wt_mul_neg hq, Complex.ofReal_one, one_mul]

lemma W_W_neg (c : ℝ) (f : ℤ → ℂ) : W q c (W q (-c) f) = f := by
  simpa using W_neg_W hq (-c) f

omit hq in
lemma memL_W (p : ℝ≥0∞) (c : ℝ) (f : ℤ → ℂ) : MemL q p 0 (W q c f) ↔ MemL q p c f := by
  unfold MemL; rw [W_zero]

omit hq in
lemma memL_zero_iff (p : ℝ≥0∞) (u : ℤ → ℂ) : MemL q p 0 u ↔ Memℓp u p := by
  unfold MemL; rw [W_zero]

/-- Proposition 1.3 i): `W_c : L^p_c → L^p_0` is a bijective isometry with inverse `W_{-c}`. -/
theorem weight_isometry (p : ℝ≥0∞) (c : ℝ) :
    Set.BijOn (W q c) {f | MemL q p c f} {f | MemL q p 0 f} ∧
    (∀ f, nrm q p 0 (W q c f) = nrm q p c f) ∧
    (∀ f, W q (-c) (W q c f) = f) ∧ (∀ f, W q c (W q (-c) f) = f) := by
  refine ⟨⟨fun f hf => (memL_W p c f).2 hf, fun f _ g _ h => ?_, fun g hg => ?_⟩,
    nrm_W hq p c, W_neg_W hq c, W_W_neg hq c⟩
  · rw [← W_neg_W hq c f, ← W_neg_W hq c g, h]
  · refine ⟨W q (-c) g, ?_, W_W_neg hq c g⟩
    have h1 : MemL q p 0 (W q c (W q (-c) g)) := by rw [W_W_neg hq]; exact hg
    exact (memL_W p c _).1 h1

/-- The norm of `L^p(𝕋_ℓ)`, `𝕋_ℓ = ℓℤ`; `F n` stands for `F(nℓ)`. -/
def nrmT (l : ℝ) (p : ℝ≥0∞) (F : ℤ → ℂ) : ℝ :=
  if p = ∞ then ⨆ n, ‖F n‖ else (l * ∑' n, ‖F n‖ ^ p.toReal) ^ (1 / p.toReal)

/-- Proposition 1.3 ii): with `(J_q f)(nℓ) = f(q^n)` (the identity on the level of sequences),
`‖J_q f‖ = (ℓ/(q-1))^{1/p} ‖f‖_{p,0}`, the factor being `1` for `p = ∞`. -/
theorem nrmT_eq (p : ℝ≥0∞) (f : ℤ → ℂ) :
    nrmT (Real.log q) p f = (Real.log q / (q - 1)) ^ (1 / p.toReal) * nrm q p 0 f := by
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < Real.log q := Real.log_pos hq
  unfold nrmT nrm
  simp only [wt_zero_right, one_mul]
  split_ifs with hp
  · simp [hp]
  · rw [← Real.mul_rpow (by positivity)
      (mul_nonneg h1.le (tsum_nonneg fun n => by positivity))]
    congr 1; field_simp

/-- Relation between the norm (1.3) and Mathlib's `ℓ^p` norm. -/
lemma nrm_eq_lp {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) {f : ℤ → ℂ} (hf : MemL q p c f) :
    nrm q p c f = (q - 1) ^ (1 / p.toReal) * ‖(⟨W q c f, hf⟩ : lp (fun _ : ℤ => ℂ) p)‖ := by
  have h1 : 0 < q - 1 := by linarith
  unfold nrm
  split_ifs with h
  · subst h
    rw [lp.norm_eq_ciSup]
    simp [norm_W hq]
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp h
    rw [lp.norm_eq_tsum_rpow hp0, ← Real.mul_rpow h1.le (tsum_nonneg fun n => by positivity)]
    simp only [norm_W hq]

lemma memL_one_iff (c : ℝ) (f : ℤ → ℂ) : MemL q 1 c f ↔ Summable fun n => wt q c n * ‖f n‖ := by
  unfold MemL
  rw [memℓp_gen_iff (by simp)]
  simp [norm_W hq]

omit hq in
lemma nrm_one (c : ℝ) (f : ℤ → ℂ) : nrm q 1 c f = (q - 1) * ∑' n, wt q c n * ‖f n‖ := by
  simp [nrm]

lemma nrm_nonneg (p : ℝ≥0∞) (c : ℝ) (f : ℤ → ℂ) : 0 ≤ nrm q p c f := by
  have h1 : 0 < q - 1 := by linarith
  unfold nrm
  split_ifs
  · exact Real.iSup_nonneg fun n => mul_nonneg (wt_pos hq c n).le (norm_nonneg _)
  · refine Real.rpow_nonneg (mul_nonneg h1.le (tsum_nonneg fun n => ?_)) _
    exact Real.rpow_nonneg (mul_nonneg (wt_pos hq c n).le (norm_nonneg _)) _

end

end QMellin
