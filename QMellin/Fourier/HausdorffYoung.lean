/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Fourier.Summable
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The sharp Hausdorff–Young inequality on `ℤ`

Mathlib does not contain the Riesz–Thorin theorem. The Hausdorff–Young inequality with constant
one, `‖∑ a_n e_n‖_{p'} ≤ ‖a‖_p` for `1 < p ≤ 2`, is therefore deduced from the Hadamard
three-lines theorem.

## Main results

* `hy_finset`: the inequality for trigonometric polynomials.
* `hy_synth`: the inequality for absolutely summable sequences.
-/

open MeasureTheory Complex Finset AddCircle
open scoped ENNReal ComplexConjugate

noncomputable section

namespace QMellin

variable {T : ℝ} [hT : Fact (0 < T)]

lemma integrable_cont {g : AddCircle T → ℝ} (hg : Continuous g) :
    Integrable g haarAddCircle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- The regularized interpolation inequality behind Hausdorff–Young. -/
lemma hy_reg (s : Finset ℤ) (a : ℤ → ℂ) (h0 : ∀ n ∈ s, a n ≠ 0) {p p' : ℝ}
    (hpp : p.HolderConjugate p') (hp2 : p ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖∑ n ∈ s, a n * fourier n (x : AddCircle T)‖ ^ p' ∂haarAddCircle ≤
      ((∑ n ∈ s, ‖a n‖ ^ p) *
        ∫ x, (‖∑ n ∈ s, a n * fourier n (x : AddCircle T)‖ ^ 2 + ε) ^ (p' / 2)
          ∂haarAddCircle) ^ (1 / p) := by
  have hp1 : 1 < p := hpp.lt
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := hpp.symm.pos
  have hsum : 1 / p + 1 / p' = 1 := by simpa using hpp.inv_add_inv_eq_one
  have hp'2 : 2 ≤ p' := by
    have h1 : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
    have h2 : 1 / p' ≤ 1 / 2 := by linarith
    exact (one_div_le_one_div hp'0 (by norm_num)).1 h2
  -- the trigonometric polynomial and the regularized modulus
  let F : C(AddCircle T, ℂ) := ∑ n ∈ s, a n • fourier n
  have hF : ∀ x, F x = ∑ n ∈ s, a n * fourier n x := fun x => by
    simp [F, ContinuousMap.sum_apply]
  simp_rw [← hF]
  let G : AddCircle T → ℝ := fun x => ‖F x‖ ^ 2 + ε
  have hG0 : ∀ x, 0 < G x := fun x => by positivity
  have hGc : Continuous G := by fun_prop
  let lG : C(AddCircle T, ℂ) :=
    ⟨fun x => ((Real.log (G x) / 2 : ℝ) : ℂ), by
      exact Complex.continuous_ofReal.comp ((hGc.log fun x => (hG0 x).ne').div_const 2)⟩
  let u : C(AddCircle T, ℂ) :=
    ⟨fun x => conj (F x) * ((G x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), by
      have : Continuous fun x => G x ^ (-(1 / 2 : ℝ)) :=
        hGc.rpow_const fun x => Or.inl (hG0 x).ne'
      exact (Complex.continuous_conj.comp F.continuous).mul (Complex.continuous_ofReal.comp this)⟩
  let b : ℂ → ℤ → ℂ := fun z n =>
    (a n / (‖a n‖ : ℂ)) * cexp ((p : ℂ) * (1 - z / 2) * (Real.log ‖a n‖ : ℂ))
  let w : ℂ → ℂ := fun z => (p' : ℂ) * (1 - z / 2)
  let S : ℂ → C(AddCircle T, ℂ) := fun z => ∑ n ∈ s, b z n • fourier n
  let Φ : ℂ → ℂ := fun z => coeffL T 0 (S z * (u * NormedSpace.exp (w z • lG)))
  -- pointwise descriptions
  have hSx : ∀ z x, S z x = ∑ n ∈ s, b z n * fourier n x := fun z x => by
    simp [S, ContinuousMap.sum_apply]
  have hEx : ∀ z x, (NormedSpace.exp (w z • lG)) x = cexp (w z * lG x) := fun z x => by
    have h1 := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous (w z • lG)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    simpa using h1
  have hΦ : ∀ z, Φ z = ∫ x, S z x * (u x * cexp (w z * lG x)) ∂haarAddCircle := fun z => by
    simp only [Φ]; rw [coeffL_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ContinuousMap.mul_apply, hEx]
  have hbn : ∀ z, ∀ n ∈ s, ‖b z n‖ = ‖a n‖ ^ (p * (1 - z.re / 2)) := fun z n hn => by
    have han : 0 < ‖a n‖ := norm_pos_iff.2 (h0 n hn)
    simp only [b]
    rw [norm_mul, norm_div, Complex.norm_real, norm_norm, div_self han.ne', one_mul,
      Complex.norm_exp, Real.rpow_def_of_pos han]
    congr 1
    rw [Complex.re_mul_ofReal]
    simp [Complex.mul_re, mul_comm]
  have hen : ∀ z x, ‖cexp (w z * lG x)‖ = G x ^ (p' * (1 - z.re / 2) / 2) := fun z x => by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (hG0 x)]
    congr 1
    simp only [lG, w, ContinuousMap.coe_mk]
    rw [Complex.re_mul_ofReal]
    simp [Complex.mul_re]; ring
  have hun : ∀ x, ‖u x‖ ≤ 1 := fun x => by
    simp only [u, ContinuousMap.coe_mk]
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hG0 x).le _), Real.rpow_neg (hG0 x).le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 (hG0 x))]
    exact Real.le_sqrt_of_sq_le (by simp only [G]; linarith)
  have hint : ∀ z x, ‖S z x * (u x * cexp (w z * lG x))‖ ≤
      ‖S z x‖ * G x ^ (p' * (1 - z.re / 2) / 2) := fun z x => by
    rw [norm_mul, norm_mul, hen]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hG0 x).le _) (hun x)
  have hGr : ∀ r : ℝ, Continuous fun x => G x ^ r := fun r =>
    hGc.rpow_const fun x => Or.inl (hG0 x).ne'
  set A := ∑ n ∈ s, ‖a n‖ ^ p with hA
  set B := ∫ x, G x ^ (p' / 2) ∂haarAddCircle with hB
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => by positivity
  have hB0 : 0 ≤ B := integral_nonneg fun x => Real.rpow_nonneg (hG0 x).le _
  -- bound on `Re z = 0`
  have hl : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ A * B := fun z hz => by
    have hz : z.re = 0 := hz
    rw [hΦ, hB, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_cont (hGr _)).const_mul A)
      (Filter.Eventually.of_forall fun x => (hint z x).trans ?_)
    rw [hz]
    have h1 : ‖S z x‖ ≤ A := by
      rw [hSx, hA]
      refine norm_sum_le_of_le _ fun n hn => ?_
      rw [norm_mul, hbn z n hn, hz]
      have : ‖fourier n x‖ = 1 := norm_fourier_apply n x
      rw [this]; simp
    have h2 : p' * (1 - 0 / 2) / 2 = p' / 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hG0 x).le _)
  -- bound on `Re z = 1`
  have hr : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (A * B) ^ (1 / 2 : ℝ) := fun z hz => by
    have hz : z.re = 1 := hz
    have h2 : p' * (1 - z.re / 2) / 2 = p' / 4 := by rw [hz]; ring
    have hc1 : Continuous fun x => ‖S z x‖ := by fun_prop
    have h3 : ‖Φ z‖ ≤ ∫ x, ‖S z x‖ * G x ^ (p' / 4) ∂haarAddCircle := by
      rw [hΦ]
      refine norm_integral_le_of_norm_le (integrable_cont (hc1.mul (hGr _)))
        (Filter.Eventually.of_forall fun x => (hint z x).trans ?_)
      rw [h2]
    have mem : ∀ {g : AddCircle T → ℝ}, Continuous g →
        MemLp g (ENNReal.ofReal 2) haarAddCircle := fun hg =>
      hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h4 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := haarAddCircle (T := T))
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun x => norm_nonneg (S z x))
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hG0 x).le (p' / 4))
      (mem hc1) (mem (hGr _))
    refine (h3.trans h4).trans (le_of_eq ?_)
    rw [Real.mul_rpow hA0 hB0]
    congr 2
    · have h5 := parseval_finset (T := T) s (b z)
      simp_rw [← hSx] at h5
      simp_rw [Real.rpow_two]
      rw [h5, hA]
      refine sum_congr rfl fun n hn => ?_
      rw [hbn z n hn, hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← Real.rpow_mul (hG0 x).le]; congr 1; ring
  -- regularity of `Φ`
  have hd : Differentiable ℂ Φ := by
    have h1 : Differentiable ℂ S := by
      refine Differentiable.fun_sum fun n _ => ?_
      refine Differentiable.smul_const ?_ _
      simp only [b]; fun_prop
    have h2 : Differentiable ℂ fun z => NormedSpace.exp (w z • lG) := fun z =>
      ((hasDerivAt_exp_smul_const (𝕂 := ℂ) lG (w z)).differentiableAt).comp z
        (by simp only [w]; fun_prop : DifferentiableAt ℂ w z)
    exact (coeffL T 0).differentiable.comp (h1.mul ((differentiable_const u).mul h2))
  obtain ⟨CG, hCG⟩ : ∃ C, ∀ x, |Real.log (G x)| ≤ C := by
    have h1 : Continuous fun x => |Real.log (G x)| := (hGc.log fun x => (hG0 x).ne').abs
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    exact ⟨C, fun x => by simpa using hC x (Set.mem_univ x)⟩
  have hbd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨(∑ n ∈ s, Real.exp (p * |Real.log ‖a n‖|)) * Real.exp (p' * CG), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    have hθ0 : 0 ≤ 1 - z.re / 2 := by linarith [hz.2]
    have hθ1 : 1 - z.re / 2 ≤ 1 := by linarith [hz.1]
    simp only [Function.comp_apply]
    rw [hΦ]
    have hcst : ∀ x, ‖S z x * (u x * cexp (w z * lG x))‖ ≤
        (∑ n ∈ s, Real.exp (p * |Real.log ‖a n‖|)) * Real.exp (p' * CG) := fun x => by
      refine (hint z x).trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (hG0 x).le _)
        (sum_nonneg fun n _ => (Real.exp_pos _).le))
      · rw [hSx]
        refine norm_sum_le_of_le _ fun n hn => ?_
        have : ‖fourier n x‖ = 1 := norm_fourier_apply n x
        rw [norm_mul, hbn z n hn, this, mul_one, Real.rpow_def_of_pos (norm_pos_iff.2 (h0 n hn))]
        refine Real.exp_le_exp.2 ?_
        calc Real.log ‖a n‖ * (p * (1 - z.re / 2)) ≤ |Real.log ‖a n‖| * (p * (1 - z.re / 2)) := by
              gcongr; exact le_abs_self _
          _ ≤ |Real.log ‖a n‖| * (p * 1) := by gcongr
          _ = _ := by ring
      · rw [Real.rpow_def_of_pos (hG0 x)]
        refine Real.exp_le_exp.2 ?_
        calc Real.log (G x) * (p' * (1 - z.re / 2) / 2)
            ≤ |Real.log (G x)| * (p' * (1 - z.re / 2) / 2) := by gcongr; exact le_abs_self _
          _ ≤ CG * (p' * 1 / 1) := by
              have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG x)
              gcongr
              · exact hCG x
              · norm_num
          _ = _ := by ring
    have := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := T))
      (Filter.Eventually.of_forall hcst)
    simpa using this
  -- interpolation at `ν = 2/p'`
  set ν : ℝ := 2 / p' with hν
  have hν0 : 0 ≤ ν := by positivity
  have hν1 : ν ≤ 1 := by rw [hν, div_le_one hp'0]; exact hp'2
  have h1ν : 1 - ν / 2 = 1 / p := by
    have : ν / 2 = 1 / p' := by rw [hν]; ring
    linarith
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := (ν : ℂ))
    zero_lt_one (show (ν : ℂ).re ∈ Set.Icc (0 : ℝ) 1 by simpa using ⟨hν0, hν1⟩)
    hd.diffContOnCl hbd hl hr
  simp only [Complex.ofReal_re, sub_zero, div_one] at key
  have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
  have h5 : (A * B) ^ (1 - ν) * ((A * B) ^ (1 / 2 : ℝ)) ^ ν = (A * B) ^ (1 / p) := by
    rw [← Real.rpow_mul hAB]
    rcases hAB.eq_or_lt with h | h
    · rw [← h]
      rcases hν0.eq_or_lt with h' | h'
      · exact absurd h' (by positivity : (0 : ℝ) < ν).ne
      · rw [Real.zero_rpow (by positivity : (1 / 2 : ℝ) * ν ≠ 0), mul_zero,
          Real.zero_rpow (by positivity)]
    · rw [← Real.rpow_add h]; congr 1; linarith
  rw [h5] at key
  refine le_trans ?_ key
  -- evaluation of `Φ ν`
  have hbν : ∀ n ∈ s, b ν n = a n := fun n hn => by
    have han : 0 < ‖a n‖ := norm_pos_iff.2 (h0 n hn)
    have h6 : (p : ℂ) * (1 - (ν : ℂ) / 2) = 1 := by
      have : p * (1 - ν / 2) = 1 := by rw [h1ν]; field_simp
      exact_mod_cast this
    simp only [b]
    rw [h6, one_mul, ← Complex.ofReal_exp, Real.exp_log han]
    exact div_mul_cancel₀ _ (by exact_mod_cast han.ne')
  have hSν : ∀ x, S ν x = F x := fun x => by
    rw [hSx, hF]; exact sum_congr rfl fun n hn => by rw [hbν n hn]
  have hval : ∀ x, S ν x * (u x * cexp (w ν * lG x)) =
      ((‖F x‖ ^ 2 * G x ^ (p' / 2 - 1) : ℝ) : ℂ) := fun x => by
    have h7 : cexp (w ν * lG x) = ((G x ^ (p' / 2 / p) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos (hG0 x), Complex.ofReal_exp]
      congr 1
      simp only [w, lG, ContinuousMap.coe_mk]
      have : (1 - (ν : ℂ) / 2) = ((1 / p : ℝ) : ℂ) := by rw [← h1ν]; push_cast; ring
      rw [this]; push_cast; ring
    rw [hSν, h7]
    simp only [u, ContinuousMap.coe_mk]
    have h8 : F x * conj (F x) = ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h9 : G x ^ (-(1 / 2 : ℝ)) * G x ^ (p' / 2 / p) = G x ^ (p' / 2 - 1) := by
      rw [← Real.rpow_add (hG0 x)]
      congr 1
      have : p' / p = p' - 1 := by field_simp at hsum ⊢; linarith
      calc -(1 / 2 : ℝ) + p' / 2 / p = -(1 / 2) + (p' / p) / 2 := by ring
        _ = _ := by rw [this]; ring
    rw [← h9]
    push_cast at h8 ⊢
    linear_combination (((G x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((G x ^ (p' / 2 / p) : ℝ) : ℂ)) * h8
  rw [hΦ]
  simp_rw [hval]
  rw [integral_complex_ofReal, Complex.norm_real]
  refine le_trans ?_ (Real.le_norm_self _)
  have hc2 : Continuous fun x => ‖F x‖ := by fun_prop
  refine integral_mono (integrable_cont (hc2.rpow_const fun _ => Or.inr hp'0.le))
    (integrable_cont ((hc2.pow 2).mul (hGr _))) fun x => ?_
  simp only
  rcases (norm_nonneg (F x)).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp'0.ne']; simp
  · have h10 : ‖F x‖ ^ p' = ‖F x‖ ^ 2 * (‖F x‖ ^ 2) ^ (p' / 2 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_add h]
      congr 1; push_cast; ring
    rw [h10]
    have : ‖F x‖ ^ 2 ≤ G x := by simp only [G]; linarith
    gcongr
    linarith

/-- Hausdorff–Young for trigonometric polynomials (power form). -/
lemma hy_finset (s : Finset ℤ) (a : ℤ → ℂ) {p p' : ℝ}
    (hpp : p.HolderConjugate p') (hp2 : p ≤ 2) :
    (∫ x, ‖∑ n ∈ s, a n * fourier n (x : AddCircle T)‖ ^ p' ∂haarAddCircle) ^ (1 / p') ≤
      (∑ n ∈ s, ‖a n‖ ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := hpp.pos
  have hp'0 : 0 < p' := hpp.symm.pos
  have hsum : 1 / p + 1 / p' = 1 := by simpa using hpp.inv_add_inv_eq_one
  -- remove zero coefficients
  let s' := s.filter fun n => a n ≠ 0
  have e1 : ∀ x : AddCircle T, ∑ n ∈ s, a n * fourier n x = ∑ n ∈ s',
      a n * fourier n x := fun x => by
    refine (sum_filter_of_ne (p := fun n => a n ≠ 0) fun n _ hne h =>
        hne (by rw [h, zero_mul])).symm
  have e2 : ∑ n ∈ s, ‖a n‖ ^ p = ∑ n ∈ s', ‖a n‖ ^ p := by
    refine (sum_filter_of_ne (p := fun n => a n ≠ 0) fun n _ hne h => hne (by
      rw [h, norm_zero, Real.zero_rpow hp0.ne'])).symm
  simp_rw [e1, e2]
  have hc : Continuous fun x : AddCircle T => ‖∑ n ∈ s', a n * fourier n x‖ := by fun_prop
  set A := ∑ n ∈ s', ‖a n‖ ^ p with hA
  set B := ∫ x, ‖∑ n ∈ s', a n * fourier n (x : AddCircle T)‖ ^ p' ∂haarAddCircle with hB
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => by positivity
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  have hlim : Filter.Tendsto (fun ε : ℝ => (A * ∫ x,
      (‖∑ n ∈ s', a n * fourier n (x : AddCircle T)‖ ^ 2
      + |ε|) ^ (p' / 2) ∂haarAddCircle) ^ (1 / p)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((A * B) ^ (1 / p))) := by
    have h1 : Continuous fun ε : ℝ => ∫ x in Set.univ,
        (‖∑ n ∈ s', a n * fourier n (x : AddCircle T)‖ ^ 2 + |ε|) ^ (p' / 2) ∂haarAddCircle := by
      refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
      refine Continuous.rpow_const ?_ fun _ => Or.inr (by positivity)
      exact ((hc.comp continuous_snd).pow 2).add continuous_fst.abs
    simp only [Measure.restrict_univ] at h1
    have h2 : Continuous fun ε : ℝ => (A * ∫ x, (‖∑ n ∈ s', a n * fourier n (x : AddCircle T)‖ ^ 2
      + |ε|) ^ (p' / 2) ∂haarAddCircle) ^ (1 / p) :=
      (continuous_const.mul h1).rpow_const fun _ => Or.inr (by positivity)
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert h3 using 4
    rw [hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [abs_zero, add_zero]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have key : B ≤ (A * B) ^ (1 / p) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    rw [abs_of_pos hε]
    exact hy_reg s' a (fun n hn => (mem_filter.1 hn).2) hpp hp2 hε
  rcases hB0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by positivity)]; positivity
  · rw [Real.mul_rpow hA0 hB0] at key
    have h1 : B = B ^ (1 / p') * B ^ (1 / p) := by
      rw [← Real.rpow_add h, add_comm, hsum, Real.rpow_one]
    have h2 : 0 < B ^ (1 / p) := Real.rpow_pos_of_pos h _
    exact le_of_mul_le_mul_right (h1.symm.le.trans key) h2

/-- Hausdorff–Young on `ℤ` for absolutely summable sequences. -/
lemma hy_synth {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) {p p' : ℝ}
    (hpp : p.HolderConjugate p') (hp2 : p ≤ 2) (hap : Summable fun n => ‖a n‖ ^ p) :
    (∫ x, ‖synth T a x‖ ^ p' ∂haarAddCircle) ^ (1 / p') ≤ (∑' n, ‖a n‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := hpp.pos
  have hp'0 : 0 < p' := hpp.symm.pos
  have h1 : Filter.Tendsto (fun s : Finset ℤ =>
      ∫ x, ‖∑ n ∈ s, a n * fourier n (x : AddCircle T)‖ ^ p' ∂haarAddCircle) Filter.atTop
      (nhds (∫ x, ‖synth T a x‖ ^ p' ∂haarAddCircle)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' n, ‖a n‖) ^ p')
      (Filter.Eventually.of_forall fun s => ?_) (Filter.Eventually.of_forall fun s =>
        Filter.Eventually.of_forall fun x => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun x => ?_)
    · have hc : Continuous fun x : AddCircle T => ‖∑ n ∈ s, a n * fourier n x‖ := by fun_prop
      exact (hc.rpow_const fun _ => Or.inr hp'0.le).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp'0.le
      refine (norm_sum_le_of_le s fun n _ => ?_).trans (ha.sum_le_tsum s fun n _ => norm_nonneg _)
      rw [norm_mul, norm_fourier_apply, mul_one]
    · exact ((hasSum_synth_apply ha x).norm).rpow_const (Or.inr hp'0.le)
  have h2 := h1.rpow_const (p := 1 / p') (Or.inr (by positivity))
  refine le_of_tendsto h2 (Filter.Eventually.of_forall fun s => ?_)
  have h3 := hy_finset (T := T) s a hpp hp2
  refine h3.trans ?_
  gcongr
  exact hap.sum_le_tsum s fun n _ => by positivity

end QMellin
