/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Convolution.Algebra
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Young's inequality with constant one

Theorem 3.3 of the paper. Mathlib does not contain Young's convolution inequality; it is proved
here on `ℤ` from Hölder's inequality for three functions (`young_enn`).
-/

open MeasureTheory Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-- `ℓ^p` norm in `[0,∞]`. -/
def eNormSeq (p : ℝ≥0∞) (α : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ n, α n else (∑' n, α n ^ p.toReal) ^ (1 / p.toReal)

lemma eNormSeq_eq_lp {p : ℝ≥0∞} (hp : p ≠ 0) {g : ℤ → ℂ} (hg : Memℓp g p) :
    eNormSeq p (fun n => ‖g n‖ₑ) = ENNReal.ofReal ‖(⟨g, hg⟩ : lp (fun _ : ℤ => ℂ) p)‖ := by
  unfold eNormSeq
  split_ifs with h
  · subst h
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · change ‖g n‖ₑ ≤ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (lp.norm_apply_le_norm (by simp) (⟨g, hg⟩ : lp (fun _ : ℤ => ℂ) ∞) n)
    · have hfin : (⨆ n, ‖g n‖ₑ) ≠ ∞ := by
        refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => ?_ :
          _ ≤ ENNReal.ofReal ‖(⟨g, hg⟩ : lp (fun _ : ℤ => ℂ) ∞)‖)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (lp.norm_apply_le_norm (by simp) (⟨g, hg⟩ : lp (fun _ : ℤ => ℂ) ∞) n)
      rw [ENNReal.ofReal_le_iff_le_toReal hfin]
      refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun n => ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
      exact le_iSup (fun n => ‖g n‖ₑ) n
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp h
    rw [lp.norm_eq_tsum_rpow hp0, ← ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun n => by positivity) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hg.summable hp0)]
    congr 1
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

lemma memlp_of_eNormSeq {p : ℝ≥0∞} (hp : p ≠ 0) {g : ℤ → ℂ} (h : eNormSeq p (fun n => ‖g n‖ₑ) ≠ ∞) :
    Memℓp g p := by
  unfold eNormSeq at h
  split_ifs at h with hp'
  · subst hp'
    refine memℓp_infty ⟨(⨆ n, ‖g n‖ₑ).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖g n‖ ≤ _
    rw [← ENNReal.ofReal_le_iff_le_toReal h, ofReal_norm]
    exact le_iSup (fun n => ‖g n‖ₑ) n
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    refine memℓp_gen ?_
    have h1 : ∑' n, ‖g n‖ₑ ^ p.toReal ≠ ∞ := fun h2 => h (by
      rw [h2, ENNReal.top_rpow_of_pos (by positivity)])
    refine (ENNReal.summable_toReal h1).congr fun n => ?_
    rw [← ENNReal.toReal_rpow, toReal_enorm]

lemma eNormSeq_mono {p : ℝ≥0∞} {α β : ℤ → ℝ≥0∞} (h : ∀ n, α n ≤ β n) : eNormSeq p α ≤
    eNormSeq p β := by
  unfold eNormSeq
  split_ifs
  · exact iSup_mono h
  · exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n =>
      ENNReal.rpow_le_rpow (h n) ENNReal.toReal_nonneg) (by positivity)

lemma eNormSeq_const_mul {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ≥0∞) (α : ℤ → ℝ≥0∞) :
    eNormSeq p (fun n => c * α n) = c * eNormSeq p α := by
  unfold eNormSeq
  split_ifs with h
  · rw [ENNReal.mul_iSup]
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp h
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

lemma tsum_reflect (β : ℤ → ℝ≥0∞) (n : ℤ) : ∑' m, β (n - m) = ∑' m, β m :=
  (Equiv.subLeft n).tsum_eq β

/-- Young's inequality on `ℤ` for nonnegative functions. -/
lemma young_enn {p s r : ℝ≥0∞} (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : p⁻¹ + s⁻¹ = 1 + r⁻¹) (α β : ℤ → ℝ≥0∞) :
    eNormSeq r (fun n => ∑' m, α m * β (n - m)) ≤ eNormSeq p α * eNormSeq s β := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpi : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
  have hsi : s⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hs
  have hsn : s⁻¹ ≠ ∞ := (hsi.trans_lt ENNReal.one_lt_top).ne
  have hpn : p⁻¹ ≠ ∞ := (hpi.trans_lt ENNReal.one_lt_top).ne
  by_cases hrt : r = ∞
  · subst hrt
    rw [ENNReal.inv_top, add_zero] at h
    conv_lhs => rw [eNormSeq, if_pos rfl]
    refine iSup_le fun n => ?_
    by_cases hpt : p = ∞
    · have hs1 : s = 1 := by
        rw [hpt, ENNReal.inv_top, zero_add] at h
        exact ENNReal.inv_eq_one.1 h
      rw [hpt, hs1]
      simp only [eNormSeq, if_true, ENNReal.one_ne_top, if_false, ENNReal.toReal_one,
          ENNReal.rpow_one,
        div_one]
      rw [← tsum_reflect β n, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun m => mul_le_mul_left (le_iSup α m) _
    by_cases hst : s = ∞
    · have hp1 : p = 1 := by
        rw [hst, ENNReal.inv_top, add_zero] at h
        exact ENNReal.inv_eq_one.1 h
      rw [hst, hp1]
      simp only [eNormSeq, if_true, ENNReal.one_ne_top, if_false, ENNReal.toReal_one,
          ENNReal.rpow_one,
        div_one]
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun m => mul_le_mul_right (le_iSup β (n - m)) _
    have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hS : 0 < s.toReal := ENNReal.toReal_pos hs0 hst
    have h1 : p.toReal⁻¹ + s.toReal⁻¹ = 1 := by
      have := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_add hpn hsn, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_one] at this
    have hc : p.toReal.HolderConjugate s.toReal := by
      refine Real.holderConjugate_iff.2 ⟨?_, h1⟩
      have : 0 < s.toReal⁻¹ := by positivity
      exact (inv_lt_one₀ hP).1 (by linarith)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count (α := ℤ)) hc
      (f := α) (g := fun m => β (n - m)) (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable
    simp only [lintegral_count, Pi.mul_apply] at h2
    rw [tsum_reflect (fun m => β m ^ s.toReal) n] at h2
    simpa only [eNormSeq, hpt, hst, if_false] using h2
  · have hri : r⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hrt
    have hrn : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr0
    have hgt : 1 < 1 + r⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top hri
    have hpt : p ≠ ∞ := fun hh => by
      rw [hh, ENNReal.inv_top, zero_add] at h; exact absurd (h ▸ hsi) (not_le.2 hgt)
    have hst : s ≠ ∞ := fun hh => by
      rw [hh, ENNReal.inv_top, add_zero] at h; exact absurd (h ▸ hpi) (not_le.2 hgt)
    set P := p.toReal with hPd
    set S := s.toReal with hSd
    set R := r.toReal with hRd
    have hP : 0 < P := ENNReal.toReal_pos hp0 hpt
    have hS : 0 < S := ENNReal.toReal_pos hs0 hst
    have hR : 0 < R := ENNReal.toReal_pos hr0 hrt
    have h1 : P⁻¹ + S⁻¹ = 1 + R⁻¹ := by
      have := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_add hpn hsn, ENNReal.toReal_add ENNReal.one_ne_top hrn,
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hP1 : P⁻¹ ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hpi
      rwa [ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hS1 : S⁻¹ ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hsi
      rwa [ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hRi : 0 < R⁻¹ := by positivity
    set A := ∑' m, α m ^ P with hA
    set B := ∑' m, β m ^ S with hB
    have key : ∀ n, ∑' m, α m * β (n - m) ≤
        (∑' m, α m ^ P * β (n - m) ^ S) ^ R⁻¹ * (A ^ (1 - S⁻¹) * B ^ (1 - P⁻¹)) := fun n => by
      let F : Fin 3 → ℤ → ℝ≥0∞ := ![fun m => α m ^ P * β (n - m) ^ S, fun m => α m ^ P,
        fun m => β (n - m) ^ S]
      let w : Fin 3 → ℝ := ![R⁻¹, 1 - S⁻¹, 1 - P⁻¹]
      have h2 := ENNReal.lintegral_prod_norm_pow_le (μ := Measure.count (α := ℤ)) Finset.univ
        (f := F) (fun i _ => (measurable_of_countable _).aemeasurable) (p := w)
        (by simp [Fin.sum_univ_three, w]; linarith)
        (by intro i _; fin_cases i <;> simp [w] <;> first | exact hR.le | exact hS1 | exact hP1)
      simp only [lintegral_count, Fin.prod_univ_three, F, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      rw [tsum_reflect (fun m => β m ^ S) n, mul_assoc] at h2
      refine le_trans (le_of_eq (tsum_congr fun m => ?_)) h2
      rw [ENNReal.mul_rpow_of_nonneg _ _ hRi.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have e1 : P * R⁻¹ + P * (1 - S⁻¹) = 1 := by
        rw [← mul_add, show R⁻¹ + (1 - S⁻¹) = P⁻¹ by linarith, mul_inv_cancel₀ hP.ne']
      have e2 : S * R⁻¹ + S * (1 - P⁻¹) = 1 := by
        rw [← mul_add, show R⁻¹ + (1 - P⁻¹) = S⁻¹ by linarith, mul_inv_cancel₀ hS.ne']
      have a1 : α m = α m ^ (P * R⁻¹) * α m ^ (P * (1 - S⁻¹)) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
          (mul_nonneg hP.le (by linarith)), e1, ENNReal.rpow_one]
      have a2 : β (n - m) = β (n - m) ^ (S * R⁻¹) * β (n - m) ^ (S * (1 - P⁻¹)) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
          (mul_nonneg hS.le (by linarith)), e2, ENNReal.rpow_one]
      conv_lhs => rw [a1, a2]
      ring
    have hdouble : ∑' n, ∑' m, α m ^ P * β (n - m) ^ S = A * B := by
      rw [ENNReal.tsum_comm, hA, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun m => ?_
      rw [ENNReal.tsum_mul_left, hB]
      congr 1
      exact (Equiv.subRight m).tsum_eq fun k => β k ^ S
    have hAB : A * B * (A ^ (1 - S⁻¹) * B ^ (1 - P⁻¹)) ^ R = (A ^ P⁻¹ * B ^ S⁻¹) ^ R := by
      have x1 : 0 ≤ (1 - S⁻¹) * R := mul_nonneg (by linarith) hR.le
      have x2 : 0 ≤ (1 - P⁻¹) * R := mul_nonneg (by linarith) hR.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le, ENNReal.mul_rpow_of_nonneg _ _ hR.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have y1 : P⁻¹ * R = 1 + (1 - S⁻¹) * R := by
        have : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
        linear_combination R * h1 + this
      have y2 : S⁻¹ * R = 1 + (1 - P⁻¹) * R := by
        have : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
        linear_combination R * h1 + this
      rw [y1, y2, ENNReal.rpow_add_of_nonneg _ _ zero_le_one x1,
        ENNReal.rpow_add_of_nonneg _ _ zero_le_one x2, ENNReal.rpow_one, ENNReal.rpow_one]
      ring
    simp only [eNormSeq, hrt, hpt, hst, if_false, one_div]
    rw [ENNReal.rpow_inv_le_iff hR]
    calc _ ≤ ∑' n, (∑' m, α m ^ P * β (n - m) ^ S) * (A ^ (1 - S⁻¹) * B ^ (1 - P⁻¹)) ^ R := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          refine (ENNReal.rpow_le_rpow (key n) hR.le).trans (le_of_eq ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hR.ne',
            ENNReal.rpow_one]
      _ = _ := by rw [ENNReal.tsum_mul_right, hdouble, hAB]

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma ofReal_nrm {p : ℝ≥0∞} (hp : p ≠ 0) {c : ℝ} {f : ℤ → ℂ} (hf : MemL q p c f) :
    ENNReal.ofReal (nrm q p c f) =
      ENNReal.ofReal (q - 1) ^ (p⁻¹).toReal * eNormSeq p (fun n => ‖W q c f n‖ₑ) := by
  have h1 : 0 < q - 1 := by linarith
  rw [nrm_eq_lp hq hp c hf, ENNReal.ofReal_mul (by positivity), eNormSeq_eq_lp hp hf, one_div,
    ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_pos h1]

/-- Theorem 3.3 (Young's inequality for `⋆` with constant `1`). -/
theorem young {p s r : ℝ≥0∞} (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : p⁻¹ + s⁻¹ = 1 + r⁻¹) (c : ℝ) {f g : ℤ → ℂ} (hf : MemL q p c f) (hg : MemL q s c g) :
    (∀ n, Summable fun m => ‖f m * g (n - m)‖) ∧ MemL q r c (conv q f g) ∧
      nrm q r c (conv q f g) ≤ nrm q p c f * nrm q s c g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have h1 : 0 < q - 1 := by linarith
  set α : ℤ → ℝ≥0∞ := fun n => ‖W q c f n‖ₑ with hα
  set β : ℤ → ℝ≥0∞ := fun n => ‖W q c g n‖ₑ with hβ
  have hAfin : eNormSeq p α ≠ ∞ := by rw [hα, eNormSeq_eq_lp hp0 hf]; exact ENNReal.ofReal_ne_top
  have hBfin : eNormSeq s β ≠ ∞ := by rw [hβ, eNormSeq_eq_lp hs0 hg]; exact ENNReal.ofReal_ne_top
  have hABfin : eNormSeq p α * eNormSeq s β ≠ ∞ := ENNReal.mul_ne_top hAfin hBfin
  -- the case `r = ∞` of Hölder/Young gives absolute convergence
  have hY := young_enn hp hs hr h α β
  have hpt : ∀ n, ∑' m, α m * β (n - m) ≠ ∞ := fun n hn => by
    have h2 : eNormSeq r (fun n => ∑' m, α m * β (n - m)) = ∞ := by
      unfold eNormSeq
      split_ifs with hrt
      · exact iSup_eq_top.2 fun b hb => ⟨n, by
          change b < ∑' m, α m * β (n - m); rw [hn]; exact hb⟩
      · have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
        have : ∑' k, (∑' m, α m * β (k - m)) ^ r.toReal = ∞ :=
          top_unique ((by rw [hn, ENNReal.top_rpow_of_pos hR] :
            ∞ = (∑' m, α m * β (n - m)) ^ r.toReal).le.trans (ENNReal.le_tsum n))
        rw [this, ENNReal.top_rpow_of_pos (by positivity)]
    rw [h2] at hY; exact hABfin (top_unique hY)
  have hterm : ∀ n m, α m * β (n - m) = ENNReal.ofReal (wt q c n) * ‖f m * g (n - m)‖ₑ :=
    fun n m => by
      have h2 := wt_add hq c m (n - m)
      rw [add_sub_cancel] at h2
      simp only [hα, hβ]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (wt_pos hq c n).le,
        norm_W hq, norm_W hq, h2, norm_mul]
      congr 1; ring
  have hsum : ∀ n, Summable fun m => ‖f m * g (n - m)‖ := fun n => by
    have h2 := hpt n
    simp_rw [hterm] at h2
    rw [ENNReal.tsum_mul_left] at h2
    have h3 : ∑' m, ‖f m * g (n - m)‖ₑ ≠ ∞ := fun h4 => h2 (by
      rw [h4]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (wt_pos hq c n)).ne')
    refine (ENNReal.summable_toReal h3).congr fun m => ?_
    rw [toReal_enorm]
  have hbd : ∀ n, ‖W q c (conv q f g) n‖ₑ ≤ ENNReal.ofReal (q - 1) * ∑' m, α m * β (n - m) :=
    fun n => by
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ← ofReal_norm, norm_W hq]
      unfold conv
      rw [norm_mul, norm_q_sub_one hq]
      calc _ ≤ ENNReal.ofReal (wt q c n * ((q - 1) * ∑' m, ‖f m * g (n - m)‖)) := by
            have := wt_pos hq c n
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr; exact norm_tsum_le_tsum_norm (hsum n)
        _ = _ := by
            rw [ENNReal.ofReal_mul (wt_pos hq c n).le, ENNReal.ofReal_mul h1.le,
              ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum n)]
            simp_rw [ofReal_norm]; ring
  have hbd2 : eNormSeq r (fun n => ‖W q c (conv q f g) n‖ₑ) ≤
      ENNReal.ofReal (q - 1) * (eNormSeq p α * eNormSeq s β) := by
    refine (eNormSeq_mono hbd).trans ?_
    rw [eNormSeq_const_mul hr0]
    gcongr
  have hmem : MemL q r c (conv q f g) :=
    memlp_of_eNormSeq hr0 (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hABfin)
        hbd2)
  refine ⟨hsum, hmem, ?_⟩
  have hnn := mul_nonneg (nrm_nonneg hq p c f) (nrm_nonneg hq s c g)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn, ENNReal.ofReal_mul (nrm_nonneg hq p c f),
    ofReal_nrm hq hp0 hf, ofReal_nrm hq hs0 hg, ofReal_nrm hq hr0 hmem]
  have hexp : (r⁻¹).toReal + 1 = (p⁻¹).toReal + (s⁻¹).toReal := by
    have hpn : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp0
    have hsn : s⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs0
    have hrn : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr0
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hpn hsn, ENNReal.toReal_add ENNReal.one_ne_top hrn,
      ENNReal.toReal_one] at this
    linarith
  have hQ0 : ENNReal.ofReal (q - 1) ≠ 0 := (ENNReal.ofReal_pos.2 h1).ne'
  have hQt : ENNReal.ofReal (q - 1) ≠ ∞ := ENNReal.ofReal_ne_top
  calc _ ≤ ENNReal.ofReal (q - 1) ^ (r⁻¹).toReal * (ENNReal.ofReal (q - 1) *
      (eNormSeq p α * eNormSeq s β)) := by
        gcongr
    _ = ENNReal.ofReal (q - 1) ^ ((r⁻¹).toReal + 1) * (eNormSeq p α * eNormSeq s β) := by
        rw [ENNReal.rpow_add _ _ hQ0 hQt, ENNReal.rpow_one]; ring
    _ = _ := by rw [hexp, ENNReal.rpow_add _ _ hQ0 hQt]; ring

omit hq in
lemma memL_e (p : ℝ≥0∞) (c : ℝ) (k : ℤ) : MemL q p c (e q k) := by
  refine Memℓp.of_exponent_ge (memℓp_zero ((Set.finite_singleton k).subset fun n hn => ?_)) zero_le
  by_contra h
  exact hn (by have : n ≠ k := h; simp [W, e, this])

/-- `‖e_j‖_{t,c} = q^{jc} (q-1)^{1/t - 1}`. -/
theorem nrm_e {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (k : ℤ) :
    nrm q p c (e q k) = wt q c k * (q - 1) ^ (1 / p.toReal - 1) := by
  have h1 : 0 < q - 1 := by linarith
  have hw := wt_pos hq c k
  have h2 : ∀ n, wt q c n * ‖e q k n‖ = if n = k then wt q c k * (q - 1)⁻¹ else 0 := fun n => by
    by_cases h : n = k
    · subst h; simp [e, norm_q_sub_one hq]
    · simp [e, h]
  unfold nrm
  simp_rw [h2]
  split_ifs with h
  · subst h
    simp only [ENNReal.toReal_top, div_zero, zero_sub, Real.rpow_neg_one]
    refine le_antisymm (Real.iSup_le (fun n => ?_) (by positivity)) ?_
    · split_ifs <;> [exact le_rfl; positivity]
    · refine le_ciSup_of_le ⟨wt q c k * (q - 1)⁻¹, ?_⟩ k (by simp)
      rintro _ ⟨n, rfl⟩
      change (if n = k then _ else _) ≤ _
      split_ifs <;> [exact le_rfl; positivity]
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp h
    rw [tsum_eq_single k fun n hn => by simp [hn, Real.zero_rpow hp0.ne']]
    simp only [if_true]
    rw [Real.mul_rpow h1.le (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_sub h1, Real.rpow_one]
    ring

/-- Theorem 3.3, sharpness: equality holds for `f = e_k`, `g = e_m`. -/
theorem young_sharp {p s r : ℝ≥0∞} (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : p⁻¹ + s⁻¹ = 1 + r⁻¹) (c : ℝ) (k m : ℤ) :
    nrm q r c (conv q (e q k) (e q m)) = nrm q p c (e q k) * nrm q s c (e q m) ∧
      0 < nrm q p c (e q k) * nrm q s c (e q m) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have h1 : 0 < q - 1 := by linarith
  have w1 := wt_pos hq c k
  have w2 := wt_pos hq c m
  rw [conv_e hq, nrm_e hq hp0, nrm_e hq hs0, nrm_e hq hr0, wt_add hq]
  refine ⟨?_, by positivity⟩
  have hexp : 1 / r.toReal - 1 = (1 / p.toReal - 1) + (1 / s.toReal - 1) := by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hs0),
      ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.2 hr0),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at this
    simp only [one_div]; linarith
  rw [hexp, Real.rpow_add h1]; ring

end

end QMellin
