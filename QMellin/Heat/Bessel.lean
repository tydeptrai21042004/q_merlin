/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Modified Bessel functions of integer order

The functions `I_n` are defined by their power series, and the generating function (6.8) is
proved.
-/

open Complex Finset
open scoped Real

noncomputable section

namespace QMellin

/-- `I_n(x) = ∑_k (x/2)^{2k+|n|} / (k! (k+|n|)!)`. -/
def besselI (n : ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + n.natAbs) / (k.factorial * (k + n.natAbs).factorial)

lemma besselI_neg (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by simp [besselI]

lemma besselI_nonneg (n : ℤ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI n x :=
  tsum_nonneg fun k => by positivity

/-- `(n, k) ↦ (n⁺ + k, n⁻ + k)`, a bijection `ℤ × ℕ ≃ ℕ × ℕ`. -/
def diagEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv p := by (ext <;> simp); omega
  right_inv p := by (ext <;> simp); omega

lemma expTerm_diag (x : ℝ) {z : ℂ} (hz : z ≠ 0) (n : ℤ) (k : ℕ) :
    ((x / 2 : ℂ) * z) ^ (diagEquiv (n, k)).1 / ((diagEquiv (n, k)).1.factorial : ℂ) *
      (((x / 2 : ℂ) * z⁻¹) ^ (diagEquiv (n, k)).2 / ((diagEquiv (n, k)).2.factorial : ℂ)) =
    (((x / 2) ^ (2 * k + n.natAbs) / (k.factorial * (k + n.natAbs).factorial) : ℝ) : ℂ) *
    z ^ n := by
  have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz
  simp only [diagEquiv, Equiv.coe_fn_mk]
  rcases le_total 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have e1 : (-(m : ℤ)).toNat = 0 := by omega
    simp only [e1, Int.toNat_natCast, Int.natAbs_natCast, zero_add, zpow_natCast]
    push_cast
    rw [mul_pow, mul_pow, inv_pow, pow_add z, Nat.add_comm m k]
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    have e1 : (-(m : ℤ)).toNat = 0 := by omega
    have hzm : z ^ m ≠ 0 := pow_ne_zero _ hz
    simp only [e1, neg_neg, Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast, zero_add,
      zpow_neg, zpow_natCast]
    push_cast
    rw [mul_pow, mul_pow, inv_pow, pow_add z, Nat.add_comm m k]
    field_simp
    ring

lemma summable_expTerm (x : ℝ) (z : ℂ) : Summable fun p : ℕ × ℕ =>
    ‖((x / 2 : ℂ) * z) ^ p.1 / (p.1.factorial : ℂ) *
      (((x / 2 : ℂ) * z⁻¹) ^ p.2 / (p.2.factorial : ℂ))‖ :=
  Summable.mul_norm (f := fun n : ℕ => ((x / 2 : ℂ) * z) ^ n / (n.factorial : ℂ))
    (g := fun n : ℕ => ((x / 2 : ℂ) * z⁻¹) ^ n / (n.factorial : ℂ))
    (NormedSpace.norm_expSeries_div_summable ((x / 2 : ℂ) * z))
    (NormedSpace.norm_expSeries_div_summable ((x / 2 : ℂ) * z⁻¹))

/-- (6.8), the generating function `∑ I_n(x) z^n = exp((x/2)(z + z⁻¹))`, with absolute
convergence. -/
theorem bessel_generating (x : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => (besselI n x : ℂ) * z ^ n) (cexp ((x / 2 : ℂ) * (z + z⁻¹))) := by
  have h1 := summable_expTerm x z
  have h2 : HasSum (fun p : ℕ × ℕ => ((x / 2 : ℂ) * z) ^ p.1 / (p.1.factorial : ℂ) *
      (((x / 2 : ℂ) * z⁻¹) ^ p.2 / (p.2.factorial : ℂ))) (cexp ((x / 2 : ℂ) * (z + z⁻¹))) := by
    have h3 := h1.of_norm.hasSum
    rw [← tsum_mul_tsum_of_summable_norm
      (NormedSpace.norm_expSeries_div_summable ((x / 2 : ℂ) * z))
      (NormedSpace.norm_expSeries_div_summable ((x / 2 : ℂ) * z⁻¹))] at h3
    have h4 : ∀ w : ℂ, ∑' n : ℕ, w ^ n / (n.factorial : ℂ) = cexp w := fun w => by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [h4, h4, ← Complex.exp_add, ← mul_add] at h3
    exact h3
  have h5 := diagEquiv.hasSum_iff.2 h2
  have h6 := h5.prod_fiberwise fun n => (diagEquiv.summable_iff.2 h1.of_norm).prod_factor n
      |>.hasSum
  convert h6 using 2 with n
  simp only [Function.comp_apply, expTerm_diag x hz]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl

lemma summable_bessel {x : ℝ} (_hx : 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℤ => besselI n x * r ^ n) (Real.exp ((x / 2) * (r + r⁻¹))) := by
  have h1 := bessel_generating x (z := (r : ℂ)) (by exact_mod_cast hr.ne')
  rw [← Complex.hasSum_ofReal]
  convert h1 using 1
  · funext n; push_cast; rfl
  · push_cast; rfl

end QMellin
