/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.BohnerGuseinov.Shift
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Taylor expansion on `q^{ℕ₀}`

Proposition 5.2(i) of the paper: every function on `q^{ℕ₀}` is a pointwise finite sum of
generalized monomials, and is determined by its Taylor coefficients.
-/

open Finset

noncomputable section

namespace QMellin

/-- Generalized monomials `h_k(·,1)`: `h_0 = 1`, `h_{k+1}(t,1) = ∫_1^t h_k(τ,1) Δτ`. -/
def h (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, n => ∑ j ∈ range n, mu q j * h q k j

/-- The class `𝒜`: `f = ∑ a_k h_k(·,1)` with `|a_k| ≤ M R^k`. -/
def ExpType (q : ℝ) (f : ℕ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∃ M > 0, ∃ R > 0, ∀ k, ‖a k‖ ≤ M * R ^ k) ∧
    ∀ n, HasSum (fun k => a k * (h q k n : ℂ)) (f n)

section
variable {q : ℝ} (hq : 1 < q)
include hq

omit hq in
lemma h_succ_succ (k n : ℕ) : h q (k + 1) (n + 1) = h q (k + 1) n + mu q n * h q k n := by
  simp only [h]; rw [sum_range_succ]

omit hq in
lemma h_eq_zero : ∀ k n, n < k → h q k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    simp only [h]
    exact sum_eq_zero fun j hj => by rw [ih j (by have := mem_range.1 hj; omega), mul_zero]

lemma h_nonneg : ∀ k n, 0 ≤ h q k n := by
  intro k
  induction k with
  | zero => intro n; simp [h]
  | succ k ih =>
    intro n
    simp only [h]
    exact sum_nonneg fun j _ => mul_nonneg (mu_pos hq j).le (ih j)

/-- A function on `q^{ℕ₀}` is determined by its Taylor coefficients. -/
lemma ext_coef {f g : ℕ → ℂ} (H : ∀ k, coef q k f = coef q k g) : f = g := by
  have key : ∀ n (f g : ℕ → ℂ), (∀ k, coef q k f = coef q k g) → f n = g n := by
    intro n
    induction n with
    | zero => intro f g H; exact H 0
    | succ n ih =>
      intro f g H
      have h1 := ih f g H
      have h2 := ih (D q f) (D q g) (fun k => H (k + 1))
      unfold D at h2
      rw [div_left_inj' (mu_ne hq n), h1] at h2
      linear_combination h2
  exact funext fun n => key n f g H

/-- The (pointwise finite) sum `∑ a_k h_k(·,1)`. -/
def taylor (q : ℝ) (a : ℕ → ℂ) : ℕ → ℂ := fun n => ∑ k ∈ range (n + 1), a k * (h q k n : ℂ)

omit hq in
lemma hasSum_taylor (a : ℕ → ℂ) (n : ℕ) :
    HasSum (fun k => a k * (h q k n : ℂ)) (taylor q a n) := by
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [h_eq_zero k n (by simpa using hk)]; simp

lemma D_taylor (a : ℕ → ℂ) : D q (taylor q a) = taylor q (fun k => a (k + 1)) := by
  funext n
  unfold D
  rw [div_eq_iff (mu_ne hq n)]
  have h1 : taylor q a n = ∑ k ∈ range (n + 1 + 1), a k * (h q k n : ℂ) := by
    unfold taylor
    rw [sum_range_succ _ (n + 1), h_eq_zero (n + 1) n (by omega)]; simp
  rw [h1]
  unfold taylor
  rw [← sum_sub_distrib, sum_range_succ', sum_mul]
  have h0 : a 0 * (h q 0 (n + 1) : ℂ) - a 0 * (h q 0 n : ℂ) = 0 := by simp [h]
  rw [h0, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [h_succ_succ]; push_cast; ring

lemma coef_taylor (k : ℕ) (a : ℕ → ℂ) : coef q k (taylor q a) = a k := by
  induction k generalizing a with
  | zero => simp [coef, taylor, h]
  | succ k ih => rw [coef_succ, D_taylor hq, ih]

lemma taylor_coef (f : ℕ → ℂ) : taylor q (fun k => coef q k f) = f :=
  ext_coef hq fun k => coef_taylor hq k _

/-- Proposition 5.2(i): every function on `q^{ℕ₀}` is the pointwise finite sum `∑ a_k(f) h_k(·,1)`,
and
every coefficient sequence occurs. -/
theorem taylor_expansion : (∀ (f : ℕ → ℂ) (n : ℕ), HasSum (fun k => coef q k f * (h q k n : ℂ))
    (f n)) ∧
    (∀ k n, n < k → h q k n = 0) ∧ ∀ (a : ℕ → ℂ) (k : ℕ), coef q k (taylor q a) = a k := by
  refine ⟨fun f n => ?_, h_eq_zero, fun a k => coef_taylor hq k a⟩
  have h1 := hasSum_taylor (q := q) (fun k => coef q k f) n
  rwa [taylor_coef hq] at h1

/-- The coefficients in the definition of `𝒜` are the Taylor coefficients `a_k(f)`. -/
theorem coef_unique {f : ℕ → ℂ} {a : ℕ → ℂ} (H : ∀ n, HasSum (fun k => a k * (h q k n : ℂ)) (f n))
    (k : ℕ) : coef q k f = a k := by
  have : f = taylor q a := funext fun n => (H n).unique (hasSum_taylor a n)
  rw [this, coef_taylor hq]

theorem expType_iff (f : ℕ → ℂ) :
    ExpType q f ↔ ∃ M > 0, ∃ R > 0, ∀ k, ‖coef q k f‖ ≤ M * R ^ k := by
  constructor
  · rintro ⟨a, ⟨M, hM, R, hR, hb⟩, hs⟩
    exact ⟨M, hM, R, hR, fun k => by rw [coef_unique hq hs k]; exact hb k⟩
  · rintro ⟨M, hM, R, hR, hb⟩
    refine ⟨fun k => coef q k f, ⟨M, hM, R, hR, hb⟩, fun n => ?_⟩
    have := hasSum_taylor (q := q) (fun k => coef q k f) n
    rwa [taylor_coef hq] at this

end

end QMellin
