/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination

/-!
# The shifting problem and the Bohner–Guseinov convolution

Functions on `𝕋₊ = q^{ℕ₀}` are encoded as maps `ℕ → ℂ`, `f n = f(q^n)`.

This file proves Lemma 5.1 and Proposition 5.2(ii)–(iii) of the paper. Bohner and Guseinov prove
the coefficient formula (5.2) on general time scales for series with `|a_k| ≤ M R^k` (*The
convolution on time scales*, Theorem 5.3). On `q^{ℕ₀}` it is proved here for arbitrary functions,
starting from the shifting problem that defines the convolution.

## Main results

* `shift_isShift`, `shift_unique`: existence and uniqueness of the shift.
* `D_bgConv`: `(f * g)^Δ = f^Δ * g + f(1) g`.
* `coef_bgConv_zero`, `coef_bgConv_succ`: the coefficient formula (5.2).
-/

open Finset

noncomputable section

namespace QMellin

/-- Graininess `μ(q^n) = (q-1) q^n`. -/
def mu (q : ℝ) (n : ℕ) : ℝ := (q - 1) * q ^ n

lemma mu_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < mu q n :=
  mul_pos (by linarith) (pow_pos (by linarith) _)

lemma mu_ne {q : ℝ} (hq : 1 < q) (n : ℕ) : (mu q n : ℂ) ≠ 0 := by
  exact_mod_cast (mu_pos hq n).ne'

/-- Delta derivative on `q^{ℕ₀}`. -/
def D (q : ℝ) (f : ℕ → ℂ) : ℕ → ℂ := fun n => (f (n + 1) - f n) / (mu q n : ℂ)

/-- Taylor coefficients `a_k(f) = f^{Δ^k}(1)`. -/
def coef (q : ℝ) (k : ℕ) (f : ℕ → ℂ) : ℂ := ((D q)^[k] f) 0

/-- `u` solves the Bohner–Guseinov shifting problem for `f`:
`u^{Δ_t}(t, σ(s)) = - u^{Δ_s}(t, s)` for `t ≥ s`, and `u(t, 1) = f(t)`. -/
def IsShift (q : ℝ) (f : ℕ → ℂ) (u : ℕ → ℕ → ℂ) : Prop :=
  (∀ m, u m 0 = f m) ∧ ∀ m n, n ≤ m →
    (u (m + 1) (n + 1) - u m (n + 1)) / (mu q m : ℂ) = -((u m (n + 1) - u m n) / (mu q n : ℂ))

/-- The shift `f̂(q^m, q^n)`. Values with `m < n` lie outside the domain `t ≥ s` and play no
role. -/
def shift (q : ℝ) (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | m, 0 => f m
  | 0, _ + 1 => 0
  | m + 1, n + 1 => (1 - (q : ℂ) ^ ((m : ℤ) - n)) * shift q f m (n + 1)
      + (q : ℂ) ^ ((m : ℤ) - n) * shift q f m n

lemma shift_zero (q : ℝ) (f : ℕ → ℂ) (m : ℕ) : shift q f m 0 = f m := by
  cases m <;> rfl

lemma shift_succ (q : ℝ) (f : ℕ → ℂ) (m n : ℕ) : shift q f (m + 1) (n + 1) =
    (1 - (q : ℂ) ^ ((m : ℤ) - n)) * shift q f m (n + 1) + (q : ℂ) ^ ((m : ℤ) - n) * shift q f m n :=
  rfl

/-- Bohner–Guseinov convolution `(f * g)(t) = ∫_1^t f̂(t, σ(s)) g(s) Δs`. -/
def bgConv (q : ℝ) (f g : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ∑ j ∈ range n, (mu q j : ℂ) * (shift q f n (j + 1) * g j)

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma mu_ratio (m n : ℕ) : (mu q m : ℂ) = (q : ℂ) ^ ((m : ℤ) - n) * mu q n := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  unfold mu
  push_cast
  rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  field_simp

/-- Lemma 5.1: the recursion (5.1) solves the shifting problem … -/
theorem shift_isShift (f : ℕ → ℂ) : IsShift q f (shift q f) := by
  refine ⟨shift_zero q f, fun m n _ => ?_⟩
  rw [shift_succ, div_eq_iff (mu_ne hq m), mu_ratio hq m n]
  field_simp [mu_ne hq n]
  ring

/-- Lemma 5.1: … and it is the only solution on the domain `t ≥ s`. -/
theorem shift_unique {f : ℕ → ℂ} {u : ℕ → ℕ → ℂ} (hu : IsShift q f u) :
    ∀ m n, n ≤ m → u m n = shift q f m n := by
  intro m
  induction m with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            rw [hu.1, shift_zero]
  | succ m ih =>
    rintro (_ | n) hn
    · rw [hu.1, shift_zero]
    · have hnm : n ≤ m := by omega
      have h1 := hu.2 m n hnm
      rw [div_eq_iff (mu_ne hq m), mu_ratio hq m n] at h1
      have h2 : u (m + 1) (n + 1) = (1 - (q : ℂ) ^ ((m : ℤ) - n)) * u m (n + 1)
          + (q : ℂ) ^ ((m : ℤ) - n) * u m n := by
        field_simp [mu_ne hq n] at h1
        linear_combination h1
      rw [h2, shift_succ, ih n hnm]
      rcases Nat.lt_or_ge n m with h | h
      · rw [ih (n + 1) h]
      · obtain rfl : n = m := by omega
        simp

omit hq in
/-- Lemma 5.1: `f̂(t,t) = f(1)`. -/
lemma shift_diag (f : ℕ → ℂ) (n : ℕ) : shift q f n n = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift_succ, ih]; simp

/-- Lemma 5.1: the shift commutes with the delta derivative in `t`. -/
lemma shift_D (f : ℕ → ℂ) : ∀ m n, n ≤ m →
    shift q (D q f) m n = (shift q f (m + 1) n - shift q f m n) / (mu q m : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  intro m
  induction m with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            simp [shift_zero, D]
  | succ m ih =>
    rintro (_ | n) hn
    · simp [shift_zero, D]
    · have hnm : n ≤ m := by omega
      have key : shift q (D q f) (m + 1) (n + 1) =
          ((1 - (q : ℂ) ^ ((m : ℤ) - n)) * (shift q f (m + 1) (n + 1) - shift q f m (n + 1))
          + (q : ℂ) ^ ((m : ℤ) - n) * (shift q f (m + 1) n - shift q f m n)) / (mu q m : ℂ) := by
        rw [shift_succ, ih n hnm]
        rcases Nat.lt_or_ge n m with h | h
        · rw [ih (n + 1) h]; ring
        · obtain rfl : n = m := by omega
          simp
      have hmu : (mu q (m + 1) : ℂ) = q * mu q m := by unfold mu; push_cast; ring
      have hz : (q : ℂ) ^ (((m + 1 : ℕ) : ℤ) - n) = q * (q : ℂ) ^ ((m : ℤ) - n) := by
        rw [show ((m + 1 : ℕ) : ℤ) - n = 1 + ((m : ℤ) - n) by push_cast; ring, zpow_add₀ hq0,
            zpow_one]
      have hrec := shift_succ q f m n
      rw [key, shift_succ q f (m + 1) n, hz, hmu]
      have := mu_ne hq m
      field_simp
      linear_combination (q : ℂ) * hrec

/-- Proposition 5.2(ii): `(f * g)^Δ = f^Δ * g + f(1) g`. -/
lemma D_bgConv (f g : ℕ → ℂ) (n : ℕ) : D q (bgConv q f g) n = bgConv q (D q f) g n + f 0 * g n := by
  have hmu := mu_ne hq n
  unfold D
  rw [div_eq_iff hmu]
  unfold bgConv
  rw [sum_range_succ, shift_diag, add_sub_right_comm, ← sum_sub_distrib, add_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ n := by simpa using hj
    have := shift_D hq f n (j + 1) hj'
    unfold D at this
    rw [this]
    field_simp
  · ring

omit hq in
lemma coef_succ (k : ℕ) (f : ℕ → ℂ) : coef q (k + 1) f = coef q k (D q f) := rfl

omit hq in
lemma D_add_mul (f g : ℕ → ℂ) (c : ℂ) :
    D q (fun n => f n + c * g n) = fun n => D q f n + c * D q g n := by
  funext n; unfold D; ring

omit hq in
lemma coef_add_mul (k : ℕ) (f g : ℕ → ℂ) (c : ℂ) :
    coef q k (fun n => f n + c * g n) = coef q k f + c * coef q k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [coef_succ, D_add_mul, ih]; rfl

omit hq in
/-- Proposition 5.2(iii), (5.2), first part; no growth condition. -/
theorem coef_bgConv_zero (f g : ℕ → ℂ) : coef q 0 (bgConv q f g) = 0 := by
  simp [coef, bgConv]

/-- Proposition 5.2(iii), (5.2), second part; no growth condition:
`a_{n+1}(f * g) = ∑_{k ≤ n} a_k(f) a_{n-k}(g)`. -/
theorem coef_bgConv_succ (n : ℕ) (f g : ℕ → ℂ) : coef q (n + 1) (bgConv q f g) =
    ∑ k ∈ range (n + 1), coef q k f * coef q (n - k) g := by
  induction n generalizing f with
  | zero =>
    rw [coef_succ]
    simp [coef, D_bgConv hq, bgConv]
  | succ n ih =>
    have h1 : D q (bgConv q f g) = fun n => bgConv q (D q f) g n + f 0 * g n :=
        funext (D_bgConv hq f g)
    rw [coef_succ, h1, coef_add_mul, ih, sum_range_succ' _ (n + 1)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [coef_succ, Nat.add_sub_add_right]

end

end QMellin
