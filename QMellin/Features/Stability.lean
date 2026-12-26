/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Features.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Invariance, bounds and stability of the features

Proposition 6.3 of the paper.

## Main results

* `jet_shift_invariant`: invariance under non-circular shifts.
* `jet_bounds`: the bounds (6.13).
* `jet_lipschitz`: the Lipschitz estimate (6.14).
-/

open Complex Finset
open scoped Real

noncomputable section

namespace QMellin

lemma norm_expI (n : ℕ) (θ : ℝ) : ‖cexp (I * n * θ)‖ = 1 := by
  rw [show (I * n * θ : ℂ) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

lemma heatMult_pos (α : ℝ) (M k : ℕ) : 0 < heatMult α M k := Real.exp_pos _

lemma heatMult_le_one {α : ℝ} (hα : 0 ≤ α) (M k : ℕ) : heatMult α M k ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  have := mul_nonneg hα (sq_nonneg (Real.sin (ang M k / 2)))
  linarith

/-- `D_c` as a double sum. -/
lemma Dc_eq (α : ℝ) (M N : ℕ) (z : ℕ → ℝ) (k : ℕ) : Dc α M N z k =
    (heatMult α M k * heatMult α M (k + 1) : ℝ) * ((∑ n ∈ range N, ∑ m ∈ range N, ((n : ℂ) - m) *
      ((z n * z m : ℝ) : ℂ) * (cexp (I * n * ang M k) * cexp (I * m * ang M (k + 1)))) /
        ((N : ℂ) - 1)) := by
  have h1 : ∑ n ∈ range N, ∑ m ∈ range N, ((n : ℂ) - m) * ((z n * z m : ℝ) : ℂ) *
      (cexp (I * n * ang M k) * cexp (I * m * ang M (k + 1))) =
      Jc N z (ang M k) * Fc N z (ang M (k + 1)) - Fc N z (ang M k) * Jc N z (ang M (k + 1)) := by
    unfold Jc Fc
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    push_cast; ring
  rw [h1]
  unfold Dc Hc Tc
  push_cast; ring

/-- Normalized profile: nonnegative with sum one. -/
structure Profile (N : ℕ) (z : ℕ → ℝ) : Prop where
  nonneg : ∀ n ∈ range N, 0 ≤ z n
  sum_one : ∑ n ∈ range N, z n = 1

lemma expWeight_pos {q : ℝ} (hq : 1 < q) (c : ℝ) (n : ℕ) : 0 < expWeight q c n :=
  Real.rpow_pos_of_pos (by linarith) _

/-- For `x ≥ 0` with `‖x‖₂ = 1`: `∑ x_n ≥ 1`. -/
lemma one_le_sum {N : ℕ} {x : ℕ → ℝ} (hx : ∀ n ∈ range N, 0 ≤ x n)
    (h2 : ∑ n ∈ range N, x n ^ 2 = 1) : 1 ≤ ∑ n ∈ range N, x n := by
  have h1 : ∀ n ∈ range N, x n ≤ 1 := fun n hn => by
    have h3 := single_le_sum (f := fun n => x n ^ 2) (fun i _ => sq_nonneg (x i)) hn
    rw [h2] at h3
    nlinarith [hx n hn, h3]
  rw [← h2]
  refine sum_le_sum fun n hn => ?_
  nlinarith [hx n hn, h1 n hn]

lemma sum_expWeight_pos {q : ℝ} (hq : 1 < q) (c : ℝ) {N : ℕ} {x : ℕ → ℝ} (hx : ∀ n ∈ range N, 0 ≤
    x n)
    (h2 : ∑ n ∈ range N, x n ^ 2 = 1) : 0 < ∑ n ∈ range N, expWeight q c n * x n := by
  have h1 := one_le_sum hx h2
  obtain ⟨n, hn, hpos⟩ : ∃ n ∈ range N, 0 < x n := by
    by_contra hne
    push Not at hne
    linarith [sum_nonpos hne]
  exact sum_pos' (fun i hi => mul_nonneg (expWeight_pos hq c i).le (hx i hi))
    ⟨n, hn, mul_pos (expWeight_pos hq c n) hpos⟩

lemma profile_zc {q : ℝ} (hq : 1 < q) (c : ℝ) {N : ℕ} {x : ℕ → ℝ} (hx : ∀ n ∈ range N, 0 ≤ x n)
    (h2 : ∑ n ∈ range N, x n ^ 2 = 1) : Profile N (zc q c N x) := by
  have h := sum_expWeight_pos hq c hx h2
  refine ⟨fun n hn => div_nonneg (mul_nonneg (expWeight_pos hq c n).le (hx n hn)) h.le, ?_⟩
  unfold zc
  rw [← sum_div, div_self h.ne']

/-- Proposition 6.3(ii), first bound: `|H_c(k)| ≤ m_α(k)`. -/
lemma norm_Hc_le {N : ℕ} {z : ℕ → ℝ} (hz : Profile N z) (α : ℝ) (M k : ℕ) :
    ‖Hc α M N z k‖ ≤ heatMult α M k := by
  unfold Hc
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMult_pos α M k).le]
  refine mul_le_of_le_one_right (heatMult_pos α M k).le ?_
  unfold Fc
  rw [← hz.sum_one]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [norm_mul, norm_expI, mul_one, Complex.norm_real, Real.norm_of_nonneg (hz.nonneg n hn)]

lemma abs_sub_le_pred {N n m : ℕ} (hn : n ∈ range N) (hm : m ∈ range N) :
    ‖(n : ℂ) - m‖ ≤ (N : ℝ) - 1 := by
  have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hn
  have h2 : (m : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hm
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show (n : ℂ) - m = ((n - m : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith

lemma norm_pred (N : ℕ) (hN : 1 ≤ N) : ‖(N : ℂ) - 1‖ = (N : ℝ) - 1 := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [show (N : ℂ) - 1 = ((N - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- Bound for the double sums occurring in `D_c`. -/
lemma double_sum_le {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ → ℝ) {S : ℝ} (hS : 0 ≤ S)
    (ha : ∑ n ∈ range N, ∑ m ∈ range N, |a n m| ≤ S) (θ θ' : ℝ) :
    ‖(∑ n ∈ range N, ∑ m ∈ range N, ((n : ℂ) - m) * ((a n m : ℝ) : ℂ) *
      (cexp (I * n * θ) * cexp (I * m * θ'))) / ((N : ℂ) - 1)‖ ≤ S := by
  have hN' : (0 : ℝ) ≤ N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [norm_div, norm_pred N hN]
  refine div_le_of_le_mul₀ hN' hS ?_
  calc _ ≤ ∑ n ∈ range N, ∑ m ∈ range N, ((N : ℝ) - 1) * |a n m| := by
        refine norm_sum_le_of_le _ fun n hn => norm_sum_le_of_le _ fun m hm => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_expI, norm_expI, mul_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_pred hn hm) (abs_nonneg _)
    _ = ((N : ℝ) - 1) * ∑ n ∈ range N, ∑ m ∈ range N, |a n m| := by simp_rw [mul_sum]
    _ ≤ ((N : ℝ) - 1) * S := by gcongr
    _ = _ := by ring

/-- Proposition 6.3(ii), second bound: `|D_c(k)| ≤ m_α(k) m_α(k+1)`. -/
lemma norm_Dc_le {N : ℕ} (hN : 1 ≤ N) {z : ℕ → ℝ} (hz : Profile N z) (α : ℝ) (M k : ℕ) :
    ‖Dc α M N z k‖ ≤ heatMult α M k * heatMult α M (k + 1) := by
  have hm := mul_pos (heatMult_pos α M k) (heatMult_pos α M (k + 1))
  rw [Dc_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
  refine mul_le_of_le_one_right hm.le
    (double_sum_le hN (fun n m => z n * z m) zero_le_one (le_of_eq ?_) _ _)
  calc _ = ∑ n ∈ range N, ∑ m ∈ range N, z n * z m :=
        sum_congr rfl fun n hn => sum_congr rfl fun m hm => by
          rw [abs_of_nonneg (mul_nonneg (hz.nonneg n hn) (hz.nonneg m hm))]
    _ = 1 := by rw [← sum_mul_sum, hz.sum_one, one_mul]

/-- Proposition 6.3(ii). -/
theorem jet_bounds {q : ℝ} (hq : 1 < q) (c α : ℝ) (M : ℕ) {N : ℕ} {x : ℕ → ℝ}
    (hx : ∀ n ∈ range N, 0 ≤ x n) (h2 : ∑ n ∈ range N, x n ^ 2 = 1) (k : ℕ) :
    ‖Hc α M N (zc q c N x) k‖ ≤ heatMult α M k ∧
    ‖Dc α M N (zc q c N x) k‖ ≤ heatMult α M k * heatMult α M (k + 1) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at h2
    · exact h
  exact ⟨norm_Hc_le (profile_zc hq c hx h2) α M k, norm_Dc_le hN (profile_zc hq c hx h2) α M k⟩

/-- The non-circular shift `x_n ↦ x_{n-j}`. -/
def shiftSeq (j : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ := if j ≤ n then x (n - j) else 0

/-- Sums over a shifted sequence whose support stays in `{0,…,N-1}`. -/
lemma sum_shift {β : Type*} [AddCommGroup β] {N j : ℕ} {x : ℕ → ℝ}
    (hs : ∀ n, N ≤ n + j → x n = 0) (g : ℕ → ℝ → β) (hg : ∀ n, g n 0 = 0) :
    ∑ n ∈ range N, g n (shiftSeq j x n) = ∑ n ∈ range N, g (n + j) (x n) := by
  have h1 : ∑ n ∈ range (N + j), g n (shiftSeq j x n) = ∑ n ∈ range N, g n (shiftSeq j x n) := by
    rw [sum_range_add, add_eq_left]
    refine sum_eq_zero fun i _ => ?_
    have : shiftSeq j x (N + i) = 0 := by
      unfold shiftSeq
      split_ifs with h
      · exact hs _ (by omega)
      · rfl
    rw [this, hg]
  rw [← h1, Nat.add_comm N j, sum_range_add]
  have h2 : ∑ n ∈ range j, g n (shiftSeq j x n) = 0 := sum_eq_zero fun i hi => by
    have : ¬ j ≤ i := not_le.2 (mem_range.1 hi)
    simp [shiftSeq, this, hg]
  rw [h2, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm j i]
  simp [shiftSeq]

/-- Proposition 6.3(i): `|H_c(k)|` and `|D_c(k)|` are invariant under non-circular shifts that keep
the
support in `{0,…,N-1}`. -/
theorem jet_shift_invariant {q : ℝ} (hq : 1 < q) (c α : ℝ) (M N j : ℕ) {x : ℕ → ℝ}
    (hs : ∀ n, N ≤ n + j → x n = 0) (k : ℕ) :
    ‖Hc α M N (zc q c N (shiftSeq j x)) k‖ = ‖Hc α M N (zc q c N x) k‖ ∧
    ‖Dc α M N (zc q c N (shiftSeq j x)) k‖ = ‖Dc α M N (zc q c N x) k‖ := by
  have hw : ∀ n, expWeight q c (n + j) = expWeight q c j * expWeight q c n := fun n => by
    unfold expWeight; rw [← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
  have hj := (expWeight_pos hq c j).ne'
  have hS : ∑ n ∈ range N, expWeight q c n * shiftSeq j x n = expWeight q c j * ∑ n ∈ range N,
      expWeight q c n * x n := by
    rw [sum_shift hs (fun n t => expWeight q c n * t) (by simp), mul_sum]
    exact sum_congr rfl fun n _ => by rw [hw]; ring
  set S := ∑ n ∈ range N, expWeight q c n * x n with hSd
  have hz : ∀ n, expWeight q c (n + j) * x n / (expWeight q c j * S) = zc q c N x n := fun n => by
    rw [hw, mul_assoc, mul_div_mul_left _ _ hj]; rfl
  have hz' : ∀ n, zc q c N (shiftSeq j x) n = expWeight q c n *
      shiftSeq j x n / (expWeight q c j * S) :=
    fun n => by rw [zc, hS]
  clear_value S
  have hE : ∀ (n : ℕ) (θ : ℝ), cexp (I * ((n + j : ℕ) : ℂ) * θ) =
      cexp (I * j * θ) * cexp (I * n * θ) := fun n θ => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hF : ∀ θ, Fc N (zc q c N (shiftSeq j x)) θ = cexp (I * j * θ) * Fc N (zc q c N x) θ :=
    fun θ => by
      unfold Fc
      simp_rw [hz']
      rw [sum_shift (β := ℂ) hs (fun n t => ((expWeight q c n * t / (expWeight q c j * S) : ℝ) : ℂ)
          * cexp (I * n * θ))
        (by simp), mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [hz, hE]; ring
  have hJ : ∀ θ, Jc N (zc q c N (shiftSeq j x)) θ =
      cexp (I * j * θ) * (Jc N (zc q c N x) θ + j * Fc N (zc q c N x) θ) := fun θ => by
    unfold Jc Fc
    simp_rw [hz']
    rw [sum_shift (β := ℂ) hs (fun n t => (n : ℂ) *
        ((expWeight q c n * t / (expWeight q c j * S) : ℝ) : ℂ) *
      cexp (I * n * θ)) (by simp), mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [hz, hE]; push_cast; ring
  constructor
  · unfold Hc
    rw [hF, norm_mul, norm_mul, norm_mul, norm_expI, one_mul]
  · have h1 : Dc α M N (zc q c N (shiftSeq j x)) k =
        (cexp (I * j * ang M k) * cexp (I * j * ang M (k + 1))) * Dc α M N (zc q c N x) k := by
      unfold Dc Hc Tc
      rw [hF, hF, hJ, hJ]; ring
    rw [h1, norm_mul, norm_mul, norm_expI, norm_expI, one_mul, one_mul]

/-- `ℓ¹` Lipschitz bound for the normalized profiles. -/
lemma zc_lipschitz {q : ℝ} (hq : 1 < q) (c : ℝ) {N : ℕ} {x y : ℕ → ℝ}
    (hx : ∀ n ∈ range N, 0 ≤ x n) (hx2 : ∑ n ∈ range N, x n ^ 2 = 1)
    (hy : ∀ n ∈ range N, 0 ≤ y n) (hy2 : ∑ n ∈ range N, y n ^ 2 = 1) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ n ∈ range N, a ≤ expWeight q c n ∧ expWeight q c n ≤ b) :
    ∑ n ∈ range N, |zc q c N x n - zc q c N y n| ≤
      2 * (b / a) * √N * √(∑ n ∈ range N, (x n - y n) ^ 2) := by
  set A := ∑ n ∈ range N, expWeight q c n * x n with hA
  set B := ∑ n ∈ range N, expWeight q c n * y n with hB
  have hA0 : 0 < A := sum_expWeight_pos hq c hx hx2
  have hB0 : 0 < B := sum_expWeight_pos hq c hy hy2
  have hAa : a ≤ A := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * ∑ n ∈ range N, x n := by gcongr; exact one_le_sum hx hx2
      _ = ∑ n ∈ range N, a * x n := mul_sum _ _ _
      _ ≤ A := sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hab n hn).1 (hx n hn)
  set E := ∑ n ∈ range N, expWeight q c n * |x n - y n| with hE
  have hAB : |B - A| ≤ E := by
    rw [hA, hB, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (expWeight_pos hq c n), abs_sub_comm]
  have hpt : ∀ n ∈ range N, |zc q c N x n - zc q c N y n| ≤
      expWeight q c n * |x n - y n| / A + expWeight q c n * y n / B *
          (|B - A| / A) := fun n hn => by
    have h1 : zc q c N x n - zc q c N y n =
        expWeight q c n * (x n - y n) / A + expWeight q c n * y n / B * ((B - A) / A) := by
      unfold zc; rw [← hA, ← hB]; field_simp; ring
    rw [h1]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    have hw := expWeight_pos hq c n
    rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos hA0, abs_mul, abs_div (B - A), abs_of_pos hA0,
      abs_of_nonneg (div_nonneg (mul_nonneg hw.le (hy n hn)) hB0.le)]
  have h1 : ∑ n ∈ range N, |zc q c N x n - zc q c N y n| ≤ 2 * E / A := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_div, ← sum_mul, ← sum_div, ← hB, ← hE, div_self hB0.ne', one_mul,
      ← add_div]
    gcongr; linarith
  have hE0 : 0 ≤ E := sum_nonneg fun n _ => mul_nonneg (expWeight_pos hq c n).le (abs_nonneg _)
  have hN0 : (range N).Nonempty := by
    rw [nonempty_range_iff]; rintro rfl; simp at hx2
  obtain ⟨n0, hn0⟩ := hN0
  have hb0 : 0 < b := ha.trans_le ((hab n0 hn0).1.trans (hab n0 hn0).2)
  have h2 : E ≤ b * (√N * √(∑ n ∈ range N, (x n - y n) ^ 2)) := by
    have h3 : ∑ n ∈ range N, |x n - y n| ≤ √N * √(∑ n ∈ range N, (x n - y n) ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      refine Real.le_sqrt_of_sq_le ?_
      have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => |x n - y n|)
      simpa [sq_abs] using this
    calc E ≤ ∑ n ∈ range N, b * |x n - y n| :=
          sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hab n hn).2 (abs_nonneg _)
      _ = b * ∑ n ∈ range N, |x n - y n| := (mul_sum _ _ _).symm
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * E / A := h1
    _ ≤ 2 * E / a := by gcongr
    _ ≤ 2 * (b * (√N * √(∑ n ∈ range N, (x n - y n) ^ 2))) / a := by gcongr
    _ = _ := by ring

lemma norm_Hc_sub_le {α : ℝ} (hα : 0 ≤ α) (M N : ℕ) (z z' : ℕ → ℝ) (k : ℕ) :
    ‖Hc α M N z k - Hc α M N z' k‖ ≤ ∑ n ∈ range N, |z n - z' n| := by
  unfold Hc
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMult_pos α M k).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (heatMult_le_one hα M k)).trans ?_
  unfold Fc
  rw [← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [← sub_mul, norm_mul, norm_expI, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

lemma norm_Dc_sub_le {α : ℝ} (hα : 0 ≤ α) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {z z' : ℕ → ℝ}
    (hz : Profile N z) (hz' : Profile N z') (k : ℕ) :
    ‖Dc α M N z k - Dc α M N z' k‖ ≤ 2 * ∑ n ∈ range N, |z n - z' n| := by
  set δ := ∑ n ∈ range N, |z n - z' n| with hδ
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => abs_nonneg _
  have hm := mul_pos (heatMult_pos α M k) (heatMult_pos α M (k + 1))
  have hm1 : heatMult α M k * heatMult α M (k + 1) ≤ 1 :=
    mul_le_one₀ (heatMult_le_one hα M k) (heatMult_pos _ _ _).le (heatMult_le_one hα M (k + 1))
  rw [Dc_eq, Dc_eq, ← mul_sub, ← sub_div, ← sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hm.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) hm1).trans ?_
  have h1 : ∑ n ∈ range N, ∑ m ∈ range N, |z n * z m - z' n * z' m| ≤ 2 * δ := by
    have h2 : ∀ n ∈ range N, ∀ m ∈ range N, |z n * z m - z' n * z' m| ≤
        z n * |z m - z' m| + |z n - z' n| * z' m := fun n hn m hm => by
      rw [show z n * z m - z' n * z' m = z n * (z m - z' m) + (z n - z' n) * z' m by ring]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hz.nonneg n hn), abs_of_nonneg (hz'.nonneg m hm)]
    refine (sum_le_sum fun n hn => sum_le_sum (h2 n hn)).trans (le_of_eq ?_)
    simp_rw [sum_add_distrib]
    rw [← sum_mul_sum, ← sum_mul_sum, hz.sum_one, hz'.sum_one]; ring
  have h3 := double_sum_le hN (fun n m => z n * z m - z' n * z' m) (by positivity) h1
    (ang M k) (ang M (k + 1))
  refine le_trans (le_of_eq ?_) h3
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  push_cast; ring

lemma log_lipschitz {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.log (1 + 10 * s) - Real.log (1 + 10 * t)| ≤ 10 * |s - t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]; exact this ht hs (le_of_not_ge h)
  have h1 : 0 < 1 + 10 * t := by linarith
  have h2 : 0 < 1 + 10 * s := by linarith
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h1 (by linarith))),
    abs_of_nonneg (sub_nonneg.2 h), ← Real.log_div h2.ne' h1.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one h1.ne', div_le_iff₀ h1]
  nlinarith [mul_nonneg ht (sub_nonneg.2 h)]

/-- The squared Euclidean distance `‖φ_c(x) - φ_c(y)‖₂²` of the feature vectors of
Proposition 6.3(iii): `K+1` entries `log(1+10|H_c(k)|)` and `K` entries `log(1+10|D_c(k)|)`. -/
def featDistSq (α : ℝ) (M N K : ℕ) (z z' : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (K + 1), (Real.log (1 + 10 * ‖Hc α M N z k‖) - Real.log (1 + 10 * ‖Hc α M N z' k‖)) ^
      2 +
  ∑ k ∈ range K, (Real.log (1 + 10 * ‖Dc α M N z k‖) - Real.log (1 + 10 * ‖Dc α M N z' k‖)) ^ 2

/-- Proposition 6.3(iii), (6.14):
`‖φ_c(x) - φ_c(y)‖₂ ≤ 20 √(N(5K+1)) R_c ‖x - y‖₂`, where `R_c = b/a` for any bounds
`0 < a ≤ q^{cn} ≤ b` on `0 ≤ n < N` (the paper takes `a = min`, `b = max`). -/
theorem jet_lipschitz_of_bounds {q : ℝ} (hq : 1 < q) (c : ℝ) {α : ℝ} (hα : 0 ≤ α) (M K : ℕ) {N : ℕ}
    {x y : ℕ → ℝ} (hx : ∀ n ∈ range N, 0 ≤ x n) (hx2 : ∑ n ∈ range N, x n ^ 2 = 1)
    (hy : ∀ n ∈ range N, 0 ≤ y n) (hy2 : ∑ n ∈ range N, y n ^ 2 = 1) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ n ∈ range N, a ≤ expWeight q c n ∧ expWeight q c n ≤ b) :
    √(featDistSq α M N K (zc q c N x) (zc q c N y)) ≤
      20 * √(N * (5 * K + 1)) * (b / a) * √(∑ n ∈ range N, (x n - y n) ^ 2) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hx2
    · exact h
  have hzx := profile_zc hq c hx hx2
  have hzy := profile_zc hq c hy hy2
  set δ := ∑ n ∈ range N, |zc q c N x n - zc q c N y n| with hδ
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => abs_nonneg _
  have hδle := zc_lipschitz hq c hx hx2 hy hy2 ha hab
  have hH : ∀ k, (Real.log (1 + 10 * ‖Hc α M N (zc q c N x) k‖) -
      Real.log (1 + 10 * ‖Hc α M N (zc q c N y) k‖)) ^ 2 ≤ (10 * δ) ^ 2 := fun k => by
    refine sq_le_sq' ?_ ?_ <;>
    · have h1 := (log_lipschitz (norm_nonneg (Hc α M N (zc q c N x) k))
        (norm_nonneg (Hc α M N (zc q c N y) k))).trans (mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le _ _).trans (norm_Hc_sub_le hα M N _ _ k)) (by norm_num))
      have := abs_le.1 h1
      linarith [this.1, this.2]
  have hD : ∀ k, (Real.log (1 + 10 * ‖Dc α M N (zc q c N x) k‖) -
      Real.log (1 + 10 * ‖Dc α M N (zc q c N y) k‖)) ^ 2 ≤ (10 * (2 * δ)) ^ 2 := fun k => by
    refine sq_le_sq' ?_ ?_ <;>
    · have h1 := (log_lipschitz (norm_nonneg (Dc α M N (zc q c N x) k))
        (norm_nonneg (Dc α M N (zc q c N y) k))).trans (mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le _ _).trans (norm_Dc_sub_le hα M hN hzx hzy k)) (by norm_num))
      have := abs_le.1 h1
      linarith [this.1, this.2]
  have h1 : featDistSq α M N K (zc q c N x) (zc q c N y) ≤ (10 * δ) ^ 2 * (5 * K + 1) := by
    unfold featDistSq
    refine (add_le_add (sum_le_sum fun k _ => hH k) (sum_le_sum fun k _ => hD k)).trans
      (le_of_eq ?_)
    rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  calc _ ≤ √((10 * δ) ^ 2 * (5 * K + 1)) := Real.sqrt_le_sqrt h1
    _ = 10 * δ * √(5 * K + 1) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ 10 * (2 * (b / a) * √N * √(∑ n ∈ range N, (x n - y n) ^ 2)) * √(5 * K + 1) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg N)]; ring

/-- Proposition 6.3(iii) exactly as in (6.14), with
`R_c = max_{0≤n<N} q^{cn} / min_{0≤n<N} q^{cn}`. -/
theorem jet_lipschitz {q : ℝ} (hq : 1 < q) (c : ℝ) {α : ℝ} (hα : 0 ≤ α) (M K : ℕ) {N : ℕ}
    (hN : (range N).Nonempty) {x y : ℕ → ℝ} (hx : ∀ n ∈ range N, 0 ≤ x n)
    (hx2 : ∑ n ∈ range N, x n ^ 2 = 1) (hy : ∀ n ∈ range N, 0 ≤ y n)
    (hy2 : ∑ n ∈ range N, y n ^ 2 = 1) :
    √(featDistSq α M N K (zc q c N x) (zc q c N y)) ≤
      20 * √(N * (5 * K + 1)) * ((range N).sup' hN (expWeight q c) / (range N).inf' hN
      (expWeight q c)) *
        √(∑ n ∈ range N, (x n - y n) ^ 2) :=
  jet_lipschitz_of_bounds hq c hα M K hx hx2 hy hy2
    ((Finset.lt_inf'_iff hN).2 fun n _ => expWeight_pos hq c n)
    fun _ hn => ⟨Finset.inf'_le _ hn, Finset.le_sup' _ hn⟩

end QMellin
