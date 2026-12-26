/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier series with summable coefficients

For `a ∈ ℓ¹(ℤ)` the series `∑ a_n e_n` defines a continuous function `synth T a` on `ℝ/Tℤ`. Its
Fourier coefficients are the `a_n`, and Parseval's identity holds.
-/

open MeasureTheory Complex Finset AddCircle
open scoped ENNReal

noncomputable section

namespace QMellin

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The `n`-th Fourier coefficient as a continuous linear functional on `C(ℝ/Tℤ)`. -/
def coeffL (T : ℝ) [Fact (0 < T)] (n : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (fourierLp (T := T) 2 n)).comp (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ)

lemma coeffL_apply (n : ℤ) (f : C(AddCircle T, ℂ)) : coeffL T n f = fourierCoeff f n := by
  rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rfl

lemma coeffL_fourier (n m : ℤ) : coeffL T n (fourier m) = if n = m then 1 else 0 :=
  (orthonormal_iff_ite.1 (orthonormal_fourier (T := T))) n m

lemma coeffL_zero (f : C(AddCircle T, ℂ)) : coeffL T 0 f = ∫ x, f x ∂haarAddCircle := by
  rw [coeffL_apply]; unfold fourierCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp

omit hT in
lemma norm_fourier_apply (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- The Fourier series `∑ a_n e_n` as a continuous function. -/
def synth (T : ℝ) (a : ℤ → ℂ) : C(AddCircle T, ℂ) := ∑' n, a n • fourier n

lemma summable_synth {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Summable fun n => a n • (fourier n : C(AddCircle T, ℂ)) := by
  refine .of_norm ?_
  simpa only [norm_smul, fourier_norm, mul_one] using ha

lemma hasSum_synth_apply {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) (x : AddCircle T) :
    HasSum (fun n => a n * fourier n x) (synth T a x) :=
  (summable_synth ha).hasSum.mapL (ContinuousMap.evalCLM ℂ x)

lemma fourierCoeff_synth {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) (n : ℤ) :
    fourierCoeff (synth T a) n = a n := by
  have h1 := (summable_synth (T := T) ha).hasSum.mapL (coeffL T n)
  rw [← coeffL_apply]
  refine h1.unique ?_
  have h2 := hasSum_ite_eq n (a n)
  convert h2 using 2 with m
  rw [map_smul, coeffL_fourier]
  by_cases h : n = m
  · simp [h]
  · simp [h, Ne.symm h]

lemma hasSum_sq_continuous (f : C(AddCircle T, ℂ)) :
    HasSum (fun n => ‖fourierCoeff f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
  have h1 := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp] at h1
  convert h1 using 1
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) haarAddCircle f] with x hx
  rw [hx]

/-- Parseval for summable coefficients. -/
lemma parseval_synth {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) :
    HasSum (fun n => ‖a n‖ ^ 2) (∫ x, ‖synth T a x‖ ^ 2 ∂haarAddCircle) := by
  simpa only [fourierCoeff_synth ha] using hasSum_sq_continuous (synth T a)

lemma parseval_finset (s : Finset ℤ) (b : ℤ → ℂ) :
    ∫ x, ‖∑ n ∈ s, b n * fourier n (x : AddCircle T)‖ ^ 2 ∂haarAddCircle = ∑ n ∈ s, ‖b n‖ ^ 2 := by
  classical
  let F : C(AddCircle T, ℂ) := ∑ n ∈ s, b n • fourier n
  have h1 : ∀ n, fourierCoeff F n = if n ∈ s then b n else 0 := fun n => by
    rw [← coeffL_apply, map_sum]
    simp [map_smul, coeffL_fourier]
  have h2 := hasSum_sq_continuous F
  have h3 : HasSum (fun n => ‖fourierCoeff F n‖ ^ 2) (∑ n ∈ s, ‖b n‖ ^ 2) := by
    rw [← sum_congr rfl (fun n hn => by rw [h1, if_pos hn] :
      ∀ n ∈ s, ‖fourierCoeff F n‖ ^ 2 = ‖b n‖ ^ 2)]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [h1, if_neg hn]; simp
  rw [← h2.unique h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [F, ContinuousMap.sum_apply]

end QMellin
