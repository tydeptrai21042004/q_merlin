/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Transform.Basic

/-!
# Convolution in weighted `ℓ¹` spaces

Absolute convergence and submultiplicativity for convolution with the Beurling weight
`w_I(n) = max(q^{nc₁}, q^{nc₂})`; Lemma 4.2 of the paper.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-! ### Convolution families -/

section ConvFamily
variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- `(n, m) ↦ (m, n - m)`. -/
def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma summable_conv {a b : ℤ → R} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    Summable fun p : ℤ × ℤ => a p.2 * b (p.1 - p.2) :=
  shear.summable_iff.2 (summable_mul_of_summable_norm ha hb)

lemma tsum_conv {a b : ℤ → R} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    ∑' n, ∑' m, a m * b (n - m) = (∑' n, a n) * ∑' n, b n := by
  rw [tsum_mul_tsum_of_summable_norm ha hb, ← shear.tsum_eq]
  exact ((summable_conv ha hb).tsum_prod).symm

end ConvFamily

section
variable {q : ℝ} (hq : 1 < q)
include hq

omit hq in
/-- Lemma 4.2(i): `w_I(0) = 1`. -/
lemma wI_zero (c₁ c₂ : ℝ) : wI q c₁ c₂ 0 = 1 := by simp [wI]

/-- Lemma 4.2(i): `w_I` is submultiplicative. -/
lemma wI_add_le (c₁ c₂ : ℝ) (m n : ℤ) :
    wI q c₁ c₂ (m + n) ≤ wI q c₁ c₂ m * wI q c₁ c₂ n := by
  have h1 := wt_pos hq c₁
  have h2 := wt_pos hq c₂
  have h3 := wI_pos hq c₁ c₂ m
  refine max_le ?_ ?_
  · rw [wt_add hq]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (h1 n).le h3.le
  · rw [wt_add hq]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (h2 n).le h3.le

/-- Lemma 4.2(ii): `L¹_I = L¹_{c₁} ∩ L¹_{c₂} = ⋂_{c ∈ I} L¹_c`. -/
theorem summable_wI_iff {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (f : ℤ → ℂ) :
    ((Summable fun n => wI q c₁ c₂ n * ‖f n‖) ↔ MemL q 1 c₁ f ∧ MemL q 1 c₂ f) ∧
    ((Summable fun n => wI q c₁ c₂ n * ‖f n‖) ↔ ∀ c ∈ Set.Icc c₁ c₂, MemL q 1 c f) := by
  have key : (Summable fun n => wI q c₁ c₂ n * ‖f n‖) → ∀ c ∈ Set.Icc c₁ c₂, MemL q 1 c f := by
    intro h c hcI
    rw [memL_one_iff hq]
    refine .of_nonneg_of_le (fun n => mul_nonneg (wt_pos hq c n).le (norm_nonneg _)) (fun n => ?_) h
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold wI wt
    rcases le_total 0 n with hn | hn
    · refine le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
      exact mul_le_mul_of_nonneg_left hcI.2 (by exact_mod_cast hn)
    · refine le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
      exact mul_le_mul_of_nonpos_left hcI.1 (by exact_mod_cast hn)
  refine ⟨⟨fun h => ⟨key h _ ⟨le_rfl, hc⟩, key h _ ⟨hc, le_rfl⟩⟩, fun h => summable_wI hq h.1 h.2⟩,
    key, fun h => summable_wI hq (h _ ⟨le_rfl, hc⟩) (h _ ⟨hc, le_rfl⟩)⟩

/-- Lemma 4.2(iii), formula (4.1). -/
theorem wI_eq_wt {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (n : ℤ) :
    (0 ≤ n → wI q c₁ c₂ n = wt q c₂ n) ∧ (n ≤ 0 → wI q c₁ c₂ n = wt q c₁ n) := by
  unfold wI wt
  refine ⟨fun hn => max_eq_right ?_, fun hn => max_eq_left ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_left hc (by exact_mod_cast hn))
  · exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonpos_left hc (by exact_mod_cast hn))

omit hq in
/-- The factorization identity on Laurent series. -/
lemma laurent_conv {f g : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : Summable fun n => ‖f n * z ^ n‖)
    (hg : Summable fun n => ‖g n * z ^ n‖) :
    laurent q (conv q f g) z = laurent q f z * laurent q g z := by
  have h1 := tsum_conv hf hg
  unfold laurent
  calc _ = ((q : ℂ) - 1) * (((q : ℂ) - 1) * ∑' n : ℤ, ∑' m : ℤ,
      f m * z ^ m * (g (n - m) * z ^ (n - m))) := by
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        unfold conv
        rw [mul_assoc, ← tsum_mul_right]
        congr 1
        refine tsum_congr fun m => ?_
        rw [zpow_sub₀ hz]; field_simp
    _ = _ := by rw [h1]; ring

lemma wI_conv_le {c₁ c₂ : ℝ} {f g : ℤ → ℂ} (hf : Summable fun n => wI q c₁ c₂ n * ‖f n‖)
    (hg : Summable fun n => wI q c₁ c₂ n * ‖g n‖) :
    (∀ n, Summable fun m => ‖f m * g (n - m)‖) ∧
    (Summable fun n => wI q c₁ c₂ n * ‖conv q f g n‖) ∧
    (q - 1) * ∑' n, wI q c₁ c₂ n * ‖conv q f g n‖ ≤
      ((q - 1) * ∑' n, wI q c₁ c₂ n * ‖f n‖) * ((q - 1) * ∑' n, wI q c₁ c₂ n * ‖g n‖) := by
  have h1 : 0 < q - 1 := by linarith
  have hw := wI_pos hq c₁ c₂
  have hf' : Summable fun n => ‖wI q c₁ c₂ n * ‖f n‖‖ := hf.norm
  have hg' : Summable fun n => ‖wI q c₁ c₂ n * ‖g n‖‖ := hg.norm
  have hs := summable_conv hf' hg'
  have hin : ∀ n, Summable fun m => (wI q c₁ c₂ m * ‖f m‖) * (wI q c₁ c₂ (n - m) * ‖g (n - m)‖) :=
    fun n => hs.prod_factor n
  have hle : ∀ n m, wI q c₁ c₂ n * ‖f m * g (n - m)‖ ≤
      (wI q c₁ c₂ m * ‖f m‖) * (wI q c₁ c₂ (n - m) * ‖g (n - m)‖) := fun n m => by
    have h2 := wI_add_le hq c₁ c₂ m (n - m)
    rw [add_sub_cancel] at h2
    rw [norm_mul]
    calc _ ≤ (wI q c₁ c₂ m * wI q c₁ c₂ (n - m)) * (‖f m‖ * ‖g (n - m)‖) := by gcongr
      _ = _ := by ring
  have hw_s : ∀ n, Summable fun m => wI q c₁ c₂ n * ‖f m * g (n - m)‖ := fun n =>
    .of_nonneg_of_le (fun m => mul_nonneg (hw n).le (norm_nonneg _)) (hle n) (hin n)
  have hfg : ∀ n, Summable fun m => ‖f m * g (n - m)‖ := fun n => by
    have := (hw_s n).mul_left (wI q c₁ c₂ n)⁻¹
    refine this.congr fun m => ?_
    rw [inv_mul_cancel_left₀ (hw n).ne']
  have hbd : ∀ n, wI q c₁ c₂ n * ‖conv q f g n‖ ≤
      (q - 1) * ∑' m, (wI q c₁ c₂ m * ‖f m‖) * (wI q c₁ c₂ (n - m) * ‖g (n - m)‖) := fun n => by
    unfold conv
    rw [norm_mul, norm_q_sub_one hq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h1.le
    calc _ ≤ wI q c₁ c₂ n * ∑' m, ‖f m * g (n - m)‖ := by
          have := hw n
          gcongr; exact norm_tsum_le_tsum_norm (hfg n)
      _ = ∑' m, wI q c₁ c₂ n * ‖f m * g (n - m)‖ := by rw [tsum_mul_left]
      _ ≤ _ := (hw_s n).tsum_le_tsum (hle n) (hin n)
  have hout : Summable fun n => (q - 1) * ∑' m, (wI q c₁ c₂ m * ‖f m‖) *
      (wI q c₁ c₂ (n - m) * ‖g (n - m)‖) := (hs.prod).mul_left _
  have hc : Summable fun n => wI q c₁ c₂ n * ‖conv q f g n‖ :=
    .of_nonneg_of_le (fun n => mul_nonneg (hw n).le (norm_nonneg _)) hbd hout
  refine ⟨hfg, hc, ?_⟩
  calc _ ≤ (q - 1) * ∑' n, ((q - 1) * ∑' m, (wI q c₁ c₂ m * ‖f m‖) *
        (wI q c₁ c₂ (n - m) * ‖g (n - m)‖)) := by
        exact mul_le_mul_of_nonneg_left (hc.tsum_le_tsum hbd hout) h1.le
    _ = _ := by rw [tsum_mul_left, tsum_conv hf' hg']; ring

end

end QMellin
