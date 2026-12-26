/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.BohnerGuseinov.Transfer
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The time-scale Laplace transform

Theorem 5.4(iv) of the paper: the Laplace transform on `q^{ℕ₀}` and its relation with the
`q`-Mellin transform.
-/

open Finset PowerSeries

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- The time-scale exponential `e_z(q^n, 1) = ∏_{j<n} (1 + (q-1) q^j z)`. -/
def ez (q z : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 + mu q j * z)

/-- The time-scale Laplace transform `∫_1^∞ x(t) e_{⊖z}(σ(t),1) Δt`,
where `e_{⊖z}(σ(t),1) = 1/e_z(σ(t),1)`. -/
def laplace (q : ℝ) (x : ℕ → ℂ) (z : ℝ) : ℂ :=
  ∑' n : ℕ, (mu q n : ℂ) * (x n * ((ez q z (n + 1))⁻¹ : ℝ))

lemma ez_pos {z : ℝ} (hz : 0 < z) (n : ℕ) : 0 < ez q z n :=
  prod_pos fun j _ => by have := mu_pos hq j; positivity

omit hq in
lemma ez_succ (z : ℝ) (n : ℕ) : ez q z (n + 1) = ez q z n * (1 + mu q n * z) := prod_range_succ _ _

lemma h_le (k n : ℕ) : h q k n ≤ q ^ (k * n) := by
  have hq0 : 0 < q := by linarith
  induction k generalizing n with
  | zero => simp [h]
  | succ k ih =>
    simp only [h]
    calc ∑ j ∈ range n, mu q j * h q k j ≤ ∑ j ∈ range n, (q ^ (k * n) * (q - 1)) * q ^ j := by
          refine sum_le_sum fun j hj => ?_
          have h1 : h q k j ≤ q ^ (k * n) := (ih j).trans
            (pow_le_pow_right₀ hq.le (Nat.mul_le_mul_left k (mem_range.1 hj).le))
          have h2 := (mu_pos hq j).le
          calc _ ≤ mu q j * q ^ (k * n) := mul_le_mul_of_nonneg_left h1 h2
            _ = _ := by unfold mu; ring
      _ = q ^ (k * n) * (q ^ n - 1) := by rw [← mul_sum, mul_assoc, mul_geom_sum]
      _ ≤ q ^ (k * n) * q ^ n := by gcongr; linarith
      _ = q ^ ((k + 1) * n) := by rw [← pow_add]; congr 1; ring

lemma tendsto_h_div_ez {z : ℝ} (hz : 0 < z) (k : ℕ) :
    Filter.Tendsto (fun n => h q k n / ez q z n) Filter.atTop (nhds 0) := by
  have hq0 : 0 < q := by linarith
  have hs : Summable fun n => (q ^ k) ^ n / ez q z n := by
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) one_pos
      (Filter.Eventually.of_forall fun n => (div_pos (by positivity) (ez_pos hq hz n)).ne') ?_
    have h1 : ∀ n, ‖(q ^ k) ^ (n + 1) / ez q z (n + 1)‖ / ‖(q ^ k) ^ n / ez q z n‖
        = q ^ k / (1 + mu q n * z) := fun n => by
      have e1 := ez_pos hq hz n
      have e2 : 0 < 1 + mu q n * z := by have := mu_pos hq n; positivity
      rw [ez_succ, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    simp_rw [h1]
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    refine Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.atTop_mul_const hz ?_)
    exact Filter.Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop_atTop_of_one_lt hq)
  refine squeeze_zero (fun n => div_nonneg (h_nonneg hq k n) (ez_pos hq hz n).le) (fun n => ?_)
    hs.tendsto_atTop_zero
  have := ez_pos hq hz n
  gcongr
  rw [← pow_mul]; exact h_le hq k n

/-- `𝔏{h_k(·,1)}(z) = z^{-k-1}` for `z > 0`. -/
lemma laplace_h {z : ℝ} (hz : 0 < z) (k : ℕ) :
    HasSum (fun n => mu q n * (h q k n * (ez q z (n + 1))⁻¹)) (z⁻¹ ^ (k + 1)) := by
  have hnn : ∀ k n, 0 ≤ mu q n * (h q k n * (ez q z (n + 1))⁻¹) := fun k n =>
    mul_nonneg (mu_pos hq n).le (mul_nonneg (h_nonneg hq k n) (inv_nonneg.2 (ez_pos hq hz _).le))
  rw [hasSum_iff_tendsto_nat_of_nonneg (hnn k)]
  induction k with
  | zero =>
    have h1 : ∀ N, ∑ n ∈ range N, mu q n * (h q 0 n * (ez q z (n + 1))⁻¹)
        = z⁻¹ * (1 - h q 0 N / ez q z N) := fun N => by
      induction N with
      | zero => simp [h, ez]
      | succ N ih =>
        have e1 := ez_pos hq hz N
        have e2 : 0 < 1 + mu q N * z := by have := mu_pos hq N; positivity
        rw [sum_range_succ, ih, ez_succ]
        simp only [h]
        obtain ⟨d, hd⟩ : ∃ d, d = 1 + mu q N * z := ⟨_, rfl⟩
        have hm : mu q N = (d - 1) / z := by rw [hd]; field_simp; ring
        rw [← hd] at e2 ⊢
        rw [hm]
        field_simp
        ring
    simp_rw [h1]
    simpa using ((tendsto_h_div_ez hq hz 0).const_sub 1).const_mul z⁻¹
  | succ k ih =>
    have h1 : ∀ N, ∑ n ∈ range N, mu q n * (h q (k + 1) n * (ez q z (n + 1))⁻¹)
        = z⁻¹ * (∑ n ∈ range N, mu q n * (h q k n * (ez q z (n + 1))⁻¹)
          - h q (k + 1) N / ez q z N) := fun N => by
      induction N with
      | zero => simp [h]
      | succ N ih =>
        have e1 := ez_pos hq hz N
        have e2 : 0 < 1 + mu q N * z := by have := mu_pos hq N; positivity
        rw [sum_range_succ, ih, sum_range_succ, ez_succ, h_succ_succ]
        obtain ⟨d, hd⟩ : ∃ d, d = 1 + mu q N * z := ⟨_, rfl⟩
        have hm : mu q N = (d - 1) / z := by rw [hd]; field_simp; ring
        rw [← hd] at e2 ⊢
        generalize ∑ n ∈ range N, mu q n * (h q k n * (ez q z (n + 1))⁻¹) = P
        rw [hm]
        field_simp
        ring
    simp_rw [h1]
    have := (ih.sub (tendsto_h_div_ez hq hz (k + 1))).const_mul z⁻¹
    simpa [pow_succ, mul_comm] using this

/-- Theorem 5.4(iv), first formula: `𝔏{f}(z) = ∑ a_k(f) z^{-k-1}` for `z > R`. -/
theorem laplace_eq {f : ℕ → ℂ} {M R : ℝ} (hR : 0 < R)
    (hb : ∀ k, ‖coef q k f‖ ≤ M * R ^ k) {z : ℝ} (hz : R < z) :
    laplace q f z = ∑' k : ℕ, coef q k f * ((z⁻¹ : ℝ) : ℂ) ^ (k + 1) := by
  have hz0 : 0 < z := hR.trans hz
  let G : ℕ × ℕ → ℂ := fun p =>
    coef q p.1 f * ((mu q p.2 * (h q p.1 p.2 * (ez q z (p.2 + 1))⁻¹) : ℝ) : ℂ)
  have hin : ∀ k, HasSum (fun n => G (k, n)) (coef q k f * ((z⁻¹ : ℝ) : ℂ) ^ (k + 1)) := fun k => by
    have := (Complex.hasSum_ofReal.2 (laplace_h hq hz0 k)).mul_left (coef q k f)
    simpa [G] using this
  have hnorm : ∀ k n, ‖G (k, n)‖ = ‖coef q k f‖ * (mu q n * (h q k n * (ez q z (n + 1))⁻¹)) :=
    fun k n => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (mu_pos hq n).le (mul_nonneg (h_nonneg hq k n)
        (inv_nonneg.2 (ez_pos hq hz0 _).le))
  have hG : Summable G := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun k => ?_, ?_⟩)
    · simp_rw [hnorm]; exact ((laplace_h hq hz0 k).summable).mul_left _
    · simp_rw [hnorm, tsum_mul_left, (laplace_h hq hz0 _).tsum_eq]
      have hr : Summable fun k : ℕ => M * z⁻¹ * (R * z⁻¹) ^ k := by
        refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
        rwa [← div_eq_mul_inv, div_lt_one hz0]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hr
      calc _ ≤ (M * R ^ k) * z⁻¹ ^ (k + 1) := by gcongr; exact hb k
        _ = _ := by rw [mul_pow]; ring
  have h1 : ∀ n, ∑' k, G (k, n) = (mu q n : ℂ) * (f n * ((ez q z (n + 1))⁻¹ : ℝ)) := fun n => by
    have h2 := (hasSum_taylor (q := q) (fun k => coef q k f) n).mul_right
      ((mu q n : ℂ) * ((ez q z (n + 1))⁻¹ : ℝ))
    rw [taylor_coef hq] at h2
    have h3 : (mu q n : ℂ) * (f n * ((ez q z (n + 1))⁻¹ : ℝ)) =
        f n * ((mu q n : ℂ) * ((ez q z (n + 1))⁻¹ : ℝ)) := by ring
    rw [h3, ← h2.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [G]; push_cast; ring
  unfold laplace
  simp_rw [← h1, ← (hin _).tsum_eq]
  exact Summable.tsum_comm (f := fun k n => G (k, n)) hG

/-- Theorem 5.4(iv), identity (5.6): `𝔏{f}(q^{-s}) = M_q(𝒯f)(s)` for real `s < -log_q R`. -/
theorem laplace_eq_mellin {f : ℕ → ℂ} {M R : ℝ} (hR : 0 < R)
    (hb : ∀ k, ‖coef q k f‖ ≤ M * R ^ k) {s : ℝ} (hs : s < -Real.logb q R) :
    laplace q f (q ^ (-s)) = mellin q (T q f) s := by
  have hq0 : 0 < q := by linarith
  have hz : R < q ^ (-s) := by
    rw [← Real.logb_lt_iff_lt_rpow hq hR]; linarith
  rw [laplace_eq hq hR hb hz, mellin, ← tsum_mul_left]
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b hab => by
    simpa using hab
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    have h1 := T_succ hq f k
    have h2 : (((q ^ (-s))⁻¹ : ℝ) : ℂ) ^ (k + 1) = (q : ℂ) ^
        ((((k : ℤ) + 1 : ℤ) : ℂ) * (s : ℂ)) := by
      rw [Complex.cpow_int_mul, Real.rpow_neg hq0.le, inv_inv, Complex.ofReal_cpow hq0.le]
      norm_cast
    rw [h2, ← h1]; ring
  · intro n hn
    by_contra hne
    apply hn
    rcases lt_or_ge n 1 with h | h
    · beta_reduce; rw [T_lt_one q f n h, mul_zero, mul_zero]
    · exact absurd ⟨(n - 1).toNat, by simp; omega⟩ hne

end

end QMellin
