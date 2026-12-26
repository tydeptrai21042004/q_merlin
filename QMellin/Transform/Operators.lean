/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Transform.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Operator rules

Proposition 2.5 and Remark 2.6 of the paper: translations, the Euler operator, the symmetric
second-order Euler operator and the delta derivative under the `q`-Mellin transform, and the
limits as `q → 1⁺`.
-/

open MeasureTheory Complex Finset AddCircle
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- `[a]_q = (q^a - 1)/(q-1)`. -/
def qnum (q : ℝ) (a : ℂ) : ℂ := ((q : ℂ) ^ a - 1) / ((q : ℂ) - 1)

/-- Delta derivative on `q^ℤ`. -/
def Dq (q : ℝ) (f : ℤ → ℂ) : ℤ → ℂ := fun n => (f (n + 1) - f n) / (((q : ℂ) - 1) * (q : ℂ) ^ n)

/-- The Euler operator `ϑ_q f(t) = t D_q f(t)`. -/
def euler (q : ℝ) (f : ℤ → ℂ) : ℤ → ℂ := fun n => (q : ℂ) ^ n * Dq q f n

/-- The symmetric second-order Euler operator `𝓛_q`. -/
def Lq (q : ℝ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun n => (f (n + 1) - 2 * f n + f (n - 1)) / (Real.log q : ℂ) ^ 2

/-- `λ_q(s) = (q^s - 2 + q^{-s})/ℓ²`. -/
def heatSymbol (q : ℝ) (s : ℂ) : ℂ := ((q : ℂ) ^ s - 2 + (q : ℂ) ^ (-s)) / (Real.log q : ℂ) ^ 2

lemma euler_eq (f : ℤ → ℂ) (n : ℤ) : euler q f n = (f (n + 1) - f n) / ((q : ℂ) - 1) := by
  have h1 := q_sub_one_ne hq
  have h2 := zpow_ne_zero n (q_ne hq)
  unfold euler Dq
  field_simp

lemma summable_mellin {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) {s : ℂ} (hs : s.re = c) :
    Summable fun n : ℤ => (q : ℂ) ^ ((n : ℂ) * s) * f n := by
  refine .of_norm ?_
  have h1 : ∀ n : ℤ, ‖(q : ℂ) ^ ((n : ℂ) * s) * f n‖ = wt q c n * ‖f n‖ := fun n => by
    rw [norm_mul, norm_cpow_q hq, wt]; simp [hs]
  simp_rw [h1]
  exact (memL_one_iff hq c f).1 hf

lemma memL_shift {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) (k : ℤ) :
    MemL q 1 c (fun n => f (n + k)) := by
  rw [memL_one_iff hq] at hf ⊢
  have h1 := ((Equiv.addRight k).summable_iff.2 hf).mul_left (wt q c k)⁻¹
  refine h1.congr fun n => ?_
  have := (wt_pos hq c k).ne'
  simp only [Function.comp_apply, Equiv.coe_addRight, wt_add hq]
  field_simp

omit hq in
lemma memL_add_mul {p : ℝ≥0∞} {c : ℝ} {f g : ℤ → ℂ} (hf : MemL q p c f) (hg : MemL q p c g)
    (a b : ℂ) : MemL q p c (fun n => a * f n + b * g n) := by
  have h1 := (Memℓp.const_mul hf a).add (Memℓp.const_mul hg b)
  have h2 : W q c (fun n => a * f n + b * g n) =
      (fun n => a * W q c f n) + fun n => b * W q c g n := by
    funext n; simp only [W, Pi.add_apply]; ring
  unfold MemL; rw [h2]; exact h1

/-- Proposition 2.5(i): `M_q[f(q^k ·)](s) = q^{-ks} M_q f(s)`. -/
theorem mellin_shift (f : ℤ → ℂ) (s : ℂ) (k : ℤ) :
    mellin q (fun n => f (n + k)) s = (q : ℂ) ^ (-(k : ℂ) * s) * mellin q f s := by
  have h : ∑' n : ℤ, (q : ℂ) ^ ((n : ℂ) * s) * f (n + k) =
      (q : ℂ) ^ (-(k : ℂ) * s) * ∑' n : ℤ, (q : ℂ) ^ ((n : ℂ) * s) * f n := by
    rw [← tsum_mul_left, ← (Equiv.addRight k).tsum_eq (fun n : ℤ => (q : ℂ) ^ (-(k : ℂ) * s) *
      ((q : ℂ) ^ ((n : ℂ) * s) * f n))]
    refine tsum_congr fun n => ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← Complex.cpow_add _ _ (q_ne hq)]
    congr 2; push_cast; ring
  unfold mellin
  rw [h]; ring

lemma mellin_add_mul {c : ℝ} {f g : ℤ → ℂ} (hf : MemL q 1 c f) (hg : MemL q 1 c g) {s : ℂ}
    (hs : s.re = c) (a b : ℂ) :
    mellin q (fun n => a * f n + b * g n) s = a * mellin q f s + b * mellin q g s := by
  have h1 := summable_mellin hq hf hs
  have h2 := summable_mellin hq hg hs
  unfold mellin
  have h3 : ∀ n : ℤ, (q : ℂ) ^ ((n : ℂ) * s) * (a * f n + b * g n) =
      a * ((q : ℂ) ^ ((n : ℂ) * s) * f n) + b * ((q : ℂ) ^ ((n : ℂ) * s) * g n) := fun n => by ring
  simp_rw [h3]
  rw [(h1.mul_left a).tsum_add (h2.mul_left b), tsum_mul_left, tsum_mul_left]; ring

/-- Proposition 2.5(ii): `M_q[ϑ_q f](s) = [-s]_q M_q f(s)`. -/
theorem mellin_euler {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) {s : ℂ} (hs : s.re = c) :
    mellin q (euler q f) s = qnum q (-s) * mellin q f s := by
  have h1 : euler q f = fun n => ((q : ℂ) - 1)⁻¹ * f (n + 1) + (-((q : ℂ) - 1)⁻¹) * f n := by
    funext n; rw [euler_eq hq]; ring
  rw [h1, mellin_add_mul hq (memL_shift hq hf 1) hf hs, mellin_shift hq]
  unfold qnum
  simp only [Int.cast_one, neg_mul, one_mul]; ring

/-- Proposition 2.5(iii): `M_q[𝓛_q f](s) = λ_q(s) M_q f(s)`. -/
theorem mellin_Lq {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 c f) {s : ℂ} (hs : s.re = c) :
    mellin q (Lq q f) s = heatSymbol q s * mellin q f s := by
  have h1 : Lq q f = fun n => (1 : ℂ) * (((Real.log q : ℂ) ^ 2)⁻¹ * f (n + 1) +
      (-2 * ((Real.log q : ℂ) ^ 2)⁻¹) * f n) + ((Real.log q : ℂ) ^ 2)⁻¹ * f (n + (-1)) := by
    funext n; unfold Lq; rw [← sub_eq_add_neg]; ring
  have h2 : MemL q 1 c (fun n => ((Real.log q : ℂ) ^ 2)⁻¹ * f (n + 1) +
      (-2 * ((Real.log q : ℂ) ^ 2)⁻¹) * f n) := by
    exact memL_add_mul (memL_shift hq hf 1) hf _ _
  rw [h1, mellin_add_mul hq h2 (memL_shift hq hf (-1)) hs,
    mellin_add_mul hq (memL_shift hq hf 1) hf hs, mellin_shift hq, mellin_shift hq]
  unfold heatSymbol
  simp only [Int.cast_one, neg_mul, one_mul, Int.cast_neg, neg_neg]; ring

/-- `λ_q(s) = 4 sinh²(sℓ/2)/ℓ²`. -/
theorem heatSymbol_eq_sinh (s : ℂ) :
    heatSymbol q s = 4 * Complex.sinh (s * Real.log q / 2) ^ 2 / (Real.log q : ℂ) ^ 2 := by
  unfold heatSymbol
  congr 1
  rw [cpow_q hq, cpow_q hq, Complex.sinh]
  have h1 : cexp (Real.log q * s) = cexp (s * Real.log q / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : cexp (Real.log q * -s) = cexp (-(s * Real.log q / 2)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : cexp (s * Real.log q / 2) * cexp (-(s * Real.log q / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1, h2]
  linear_combination (2 : ℂ) * h3

/-- `λ_q(iω) = -4 sin²(ωℓ/2)/ℓ² ≤ 0`. -/
theorem heatSymbol_I (ω : ℝ) :
    heatSymbol q (ω * I) = ((-(4 * Real.sin (ω * Real.log q / 2) ^ 2 / Real.log q ^ 2) : ℝ) : ℂ) ∧
    -(4 * Real.sin (ω * Real.log q / 2) ^ 2 / Real.log q ^ 2) ≤ 0 := by
  refine ⟨?_, by rw [neg_nonpos]; positivity⟩
  rw [heatSymbol_eq_sinh hq]
  have h1 : (ω : ℂ) * I * Real.log q / 2 = ((ω * Real.log q / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Complex.sinh_mul_I]
  push_cast
  rw [mul_pow, Complex.I_sq]; ring

/-- Proposition 2.5(iv): if `f ∈ L¹_{c-1}` then `D_q f ∈ L¹_c`,
`M_q[D_q f](s) = [1-s]_q M_q f(s-1) = -q^{1-s} [s-1]_q M_q f(s-1)`. -/
theorem mellin_Dq {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 (c - 1) f) {s : ℂ} (hs : s.re = c) :
    MemL q 1 c (Dq q f) ∧
    mellin q (Dq q f) s = qnum q (1 - s) * mellin q f (s - 1) ∧
    qnum q (1 - s) = -(q : ℂ) ^ (1 - s) * qnum q (s - 1) := by
  have hq0 : 0 < q := by linarith
  have hs1 : (s - 1).re = c - 1 := by simp [hs]
  have he : ∀ n : ℤ, Dq q f n = (q : ℂ) ^ (-n) * euler q f n := fun n => by
    unfold euler; rw [← mul_assoc, ← zpow_add₀ (q_ne hq)]; simp
  have hm : MemL q 1 (c - 1) (euler q f) := by
    have a1 := memL_add_mul (memL_shift hq hf 1) hf ((q : ℂ) - 1)⁻¹ (-((q : ℂ) - 1)⁻¹)
    have a2 : euler q f = fun n => ((q : ℂ) - 1)⁻¹ * f (n + 1) + -((q : ℂ) - 1)⁻¹ * f n := by
      funext n; rw [euler_eq hq]; ring
    rw [a2]; exact a1
  refine ⟨?_, ?_, ?_⟩
  · rw [memL_one_iff hq] at hm ⊢
    refine hm.congr fun n => ?_
    rw [he, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← mul_assoc]
    congr 1
    unfold wt
    rw [← Real.rpow_intCast, ← Real.rpow_add hq0]
    congr 1; push_cast; ring
  · rw [show qnum q (1 - s) = qnum q (-(s - 1)) by congr 1; ring, ← mellin_euler hq hf hs1]
    unfold mellin
    congr 1
    refine tsum_congr fun n => ?_
    rw [he, ← mul_assoc]
    congr 1
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ (q_ne hq)]
    congr 1; push_cast; ring
  · unfold qnum
    have h1 : (q : ℂ) ^ (1 - s) * (q : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ (q_ne hq)]; simp
    have := q_sub_one_ne hq
    field_simp
    linear_combination h1

/-- Remark 2.6: `M_q[D_q² f](s) = [1-s]_q [2-s]_q M_q f(s-2)`. -/
theorem mellin_Dq_Dq {c : ℝ} {f : ℤ → ℂ} (hf : MemL q 1 (c - 2) f) {s : ℂ} (hs : s.re = c) :
    mellin q (Dq q (Dq q f)) s = qnum q (1 - s) * qnum q (2 - s) * mellin q f (s - 2) := by
  have hf' : MemL q 1 (c - 1 - 1) f := by convert hf using 1; ring
  have h1 := mellin_Dq hq hf' (s := s - 1) (by simp [hs])
  have h2 := mellin_Dq hq h1.1 hs
  rw [h2.2.1, h1.2.1, mul_assoc]
  congr 2
  · congr 1; ring
  · congr 1; ring

end

/-- Remark 2.6: `[-s]_q → -s` as `q → 1⁺`. -/
theorem qnum_tendsto (s : ℂ) :
    Filter.Tendsto (fun q : ℝ => qnum q (-s)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-s)) := by
  have h1 : HasDerivAt (fun q : ℝ => (q : ℂ) ^ (-s)) (-s) 1 := by
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (1 : ℂ) ^ (-s - 1)) ((1 : ℝ) : ℂ) := by
      have := (hasDerivAt_id (1 : ℂ)).cpow_const (c := -s) (by simp)
      simpa using this
    simpa using h2.comp_ofReal
  have h3 := h1.tendsto_slope.mono_left
    (nhdsWithin_mono (1 : ℝ) (fun x (hx : 1 < x) => ne_of_gt hx))
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q _
  rw [slope_def_module]
  unfold qnum
  rw [Complex.real_smul]
  push_cast
  rw [Complex.one_cpow]; ring

/-- Remark 2.6: `λ_q(iω) → -ω²` as `q → 1⁺`. -/
theorem heatSymbol_tendsto (ω : ℝ) :
    Filter.Tendsto (fun q : ℝ => heatSymbol q (ω * I)) (nhdsWithin 1 (Set.Ioi 1))
    (nhds (-(ω : ℂ) ^ 2)) := by
  have hsin : Filter.Tendsto (fun l : ℝ => Real.sin (ω * l / 2) / l) (nhdsWithin 0 {0}ᶜ)
      (nhds (ω / 2)) := by
    have h1 : HasDerivAt (fun l : ℝ => Real.sin (ω * l / 2)) (ω / 2) 0 := by
      have h2 : HasDerivAt (fun l : ℝ => ω * l / 2) (ω / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).div_const 2
      simpa using h2.sin
    refine h1.tendsto_slope.congr' ?_
    filter_upwards with l
    rw [slope_def_field]; simp
  have hlog : Filter.Tendsto Real.log (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuousAt_log (one_ne_zero)).tendsto
      rw [Real.log_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (Real.log_pos hq).ne'
  have h3 := ((hsin.comp hlog).pow 2).const_mul (-4)
  have h4 : Filter.Tendsto (fun q : ℝ => ((-4 * (Real.sin (ω * Real.log q / 2) / Real.log q) ^ 2 :
      ℝ)
      : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds ((-4 * (ω / 2) ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp h3
  have h5 : ((-4 * (ω / 2) ^ 2 : ℝ) : ℂ) = -(ω : ℂ) ^ 2 := by push_cast; ring
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [(heatSymbol_I hq ω).1]; congr 1; rw [div_pow]; ring

end QMellin
