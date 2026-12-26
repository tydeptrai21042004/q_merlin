/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# An example of the Wiener criterion

The claims of Figure 2 of the paper: `q = 2`, `I = [-1,1]` and `f_a = e₀ - a e₁`.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

instance factTwo : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
instance factNegOne : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩

/-- `f_a = e₀ - a e₁` in `L¹_{[-1,1]}(2^ℤ)`. -/
def exampleFn (a : ℝ) : BeurlingAlg 2 (-1) 1 := eB 0 - (a : ℂ) • eB 1

lemma mellin_exampleFn (a : ℝ) {s : ℂ} (hs : s ∈ strip (-1) 1) :
    mellin 2 (exampleFn a).val s = 1 - a * (2 : ℂ) ^ s := by
  have hz := cpow_mem_annulus (q := 2) (by norm_num) hs
  have hE : ∀ F : BeurlingAlg 2 (-1) 1, mellin 2 F.val s = evHom ⟨_, hz⟩ F := fun F => by
    rw [mellin_eq_laurent]; rfl
  rw [hE, exampleFn, map_sub, map_smul, evHom_apply, evHom_apply, ev_eB, ev_eB]
  simp

/-- Figure 2: `d_a(c) = min_ω |M_2 f_a(c+iω)| = |1 - a 2^c|`, attained at `ω = 0`. -/
theorem exampleFn_min {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    IsLeast (Set.range fun ω : ℝ => ‖line 2 c (exampleFn a).val ω‖) |1 - a * 2 ^ c| := by
  have hs : ∀ ω : ℝ, (c : ℂ) + ω * I ∈ strip (-1) 1 := fun ω => by simpa [strip] using hc
  have h2 : ∀ ω : ℝ, line 2 c (exampleFn a).val ω =
      1 - a * (2 : ℂ) ^ ((c : ℂ) + ω * I) := fun ω => by
    unfold line; exact mellin_exampleFn a (hs ω)
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simp only [h2]
    have : (1 : ℂ) - a * (2 : ℂ) ^ ((c : ℂ) + (0 : ℝ) * I) = ((1 - a * 2 ^ c : ℝ) : ℂ) := by
      push_cast; rw [Complex.ofReal_cpow (by norm_num)]; simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  · rintro _ ⟨ω, rfl⟩
    simp only [h2]
    have h3 : ‖(a : ℂ) * (2 : ℂ) ^ ((c : ℂ) + ω * I)‖ = a * 2 ^ c := by
      have := norm_cpow_q (q := 2) (by norm_num) ((c : ℂ) + ω * I)
      push_cast at this
      rw [norm_mul, this, Complex.norm_real, Real.norm_of_nonneg ha.le]; simp
    have h4 := abs_norm_sub_norm_le (1 : ℂ) ((a : ℂ) * (2 : ℂ) ^ ((c : ℂ) + ω * I))
    rwa [h3, norm_one] at h4

/-- Figure 2: for `a > 0`, `f_a` is invertible iff `a ∈ (0,1/2) ∪ (2,∞)`. -/
theorem exampleFn_invertible {a : ℝ} (ha : 0 < a) :
    (∃ g : BeurlingAlg 2 (-1) 1, conv 2 (exampleFn a).val g.val = e 2 0) ↔ a < 1 / 2 ∨ 2 < a := by
  rw [wiener]
  constructor
  · intro H
    by_contra hne
    rw [not_or, not_lt, not_lt] at hne
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hla : a = 2 ^ (Real.logb 2 a) := (Real.rpow_logb (by norm_num) (by norm_num) ha).symm
    have hs : ((-Real.logb 2 a : ℝ) : ℂ) ∈ strip (-1) 1 := by
      have h3 : Real.logb 2 a ≤ 1 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) ha]; simpa using hne.2
      have h4 : -1 ≤ Real.logb 2 a := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) ha, Real.rpow_neg_one]; linarith [hne.1]
      simp only [strip, Set.mem_ofPred_eq, Complex.ofReal_re]
      constructor <;> linarith
    refine H _ hs ?_
    rw [mellin_exampleFn a hs]
    have : (2 : ℂ) ^ ((-Real.logb 2 a : ℝ) : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
      have h5 : (2 : ℝ) ^ (-Real.logb 2 a) = a⁻¹ := by
        rw [Real.rpow_neg (by norm_num), ← hla]
      rw [← h5, Complex.ofReal_cpow (by norm_num)]; norm_num
    rw [this, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']; simp
  · intro H s hs h0
    rw [mellin_exampleFn a hs] at h0
    have h1 : (1 : ℝ) = a * 2 ^ s.re := by
      have h2 := congrArg norm (sub_eq_zero.1 h0)
      have h3 := norm_cpow_q (q := 2) (by norm_num) s
      push_cast at h3
      rwa [norm_one, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg ha.le] at h2
    have h2 : (2 : ℝ) ^ s.re ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hs.2
      simpa using this
    have h3 : (1 / 2 : ℝ) ≤ 2 ^ s.re := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hs.1
      rw [Real.rpow_neg_one] at this; linarith
    rcases H with h | h <;> nlinarith

end QMellin
