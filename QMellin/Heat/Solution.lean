/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Heat.Action
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Euler-type heat equation

Theorem 6.1(ii) of the paper: existence, uniqueness and formulas for the solution.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

attribute [local instance] ratAlg

section
variable {q : ℝ} [hq : Fact (1 < q)] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- `u : [0,∞) → L^p_c(q^ℤ)` is a (strongly differentiable) solution of (6.1) with initial value
`u⁰`.
The Banach space `L^p_c` is identified with `ℓ^p(ℤ)` through `W_c`. Since `𝓛_q` is bounded on
`L^p_c`,
such a solution is automatically of class `C¹`. -/
structure IsSolution (q : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (u0 : ℤ → ℂ) (u : ℝ → ℤ → ℂ) : Prop
    where
  mem : ∀ τ, MemL q p c (u τ)
  memL : ∀ τ, MemL q p c (Lq q (u τ))
  init : u 0 = u0
  deriv : ∀ τ ≥ 0, HasDerivWithinAt (fun s => (⟨W q c (u s), mem s⟩ : lp (fun _ : ℤ => ℂ) p))
    ⟨W q c (Lq q (u τ)), memL τ⟩ (Set.Ici 0) τ

/-- `𝓛_q` is bounded on `L^p_c`, in particular it maps `L^p_c` into itself. -/
lemma memL_Lq (c : ℝ) {u : ℤ → ℂ} (hu : MemL q p c u) : MemL q p c (Lq q u) := by
  have := lp.memℓp (convAction q p (eulerKernel q c) ⟨W q c u, hu⟩)
  rwa [convAction_eulerKernel c hu] at this

/-- The flow `τ ↦ exp(τ A) v`, `A = W_c 𝓛_q W_{-c}`. -/
lemma hasDerivAt_flow (A : lp (fun _ : ℤ => ℂ) p →L[ℂ] lp (fun _ : ℤ => ℂ) p)
    (v : lp (fun _ : ℤ => ℂ) p) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A) v)
      (A (NormedSpace.exp ((τ : ℂ) • A) v)) τ := by
  have h2 := hasDeriv_apply (hasDerivAt_exp_real A τ).hasDerivWithinAt
    (hasDerivWithinAt_const τ Set.univ v)
  have hc : NormedSpace.exp ((τ : ℂ) • A) * A = A * NormedSpace.exp ((τ : ℂ) • A) :=
    (((Commute.refl A).smul_left (τ : ℂ)).exp_left).eq
  rw [hc] at h2
  exact (hasDerivWithinAt_univ.1 h2).congr_deriv (by simp)

/-- Theorem 6.1(ii): `u(·,τ) = 𝒢_τ ⋆ u⁰` solves the heat equation (6.1) in `L^p_c`, `1 ≤ p ≤ ∞`,
and it is the only solution. (For `τ < 0`, which is irrelevant, the solution is frozen at `u⁰`.) -/
theorem heat_existence_uniqueness (c : ℝ) {u0 : ℤ → ℂ} (hu0 : MemL q p c u0) :
    IsSolution q p c u0 (fun τ => conv q (heatKernel q (max τ 0)) u0) ∧
    ∀ u, IsSolution q p c u0 u → ∀ τ ≥ 0, u τ = conv q (heatKernel q τ) u0 := by
  set A := convAction q p (eulerKernel q c) with hA
  set v0 : lp (fun _ : ℤ => ℂ) p := ⟨W q c u0, hu0⟩ with hv0
  have hflow : ∀ τ : ℝ, 0 ≤ τ →
      (NormedSpace.exp ((τ : ℂ) • A) v0 : ℤ → ℂ) = W q c (conv q (heatKernel q τ) u0) := fun τ
          hτ => by
    have h1 : NormedSpace.exp ((τ : ℂ) • A) = convAction q p
        (toBeurling c (heatKernel q τ) (nrm_heatKernel hq.out hτ c).1) := by
      rw [toBeurling_heatKernel hτ c, convAction_exp, map_smul]
    rw [h1]; exact convAction_toBeurling c _ hu0
  have hmem : ∀ τ : ℝ, MemL q p c (conv q (heatKernel q (max τ 0)) u0) := fun τ => by
    have := lp.memℓp (NormedSpace.exp (((max τ 0 : ℝ) : ℂ) • A) v0)
    rwa [hflow _ (le_max_right _ _)] at this
  constructor
  · refine ⟨hmem, fun τ => memL_Lq c (hmem τ), ?_, fun τ hτ => ?_⟩
    · have h1 := hflow 0 le_rfl
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] at h1
      have h2 : W q c u0 = W q c (conv q (heatKernel q 0) u0) := h1
      simp only [max_self]
      rw [← W_neg_W hq.out c (conv q (heatKernel q 0) u0), ← h2, W_neg_W hq.out]
    · have h1 := (hasDerivAt_flow A v0 τ).hasDerivWithinAt (s := Set.Ici 0)
      have h2 : ∀ s ∈ Set.Ici (0 : ℝ), (⟨W q c (conv q (heatKernel q (max s 0)) u0), hmem s⟩ :
          lp (fun _ : ℤ => ℂ) p) = NormedSpace.exp ((s : ℂ) • A) v0 := fun s hs =>
        lp.ext (by rw [hflow s hs]; simp only [max_eq_left (show (0 : ℝ) ≤ s from hs)])
      refine (h1.congr h2 (h2 τ hτ)).congr_deriv ?_
      rw [← h2 τ hτ]
      exact lp.ext (convAction_eulerKernel c (hmem τ))
  · intro u hu τ hτ
    -- `s ↦ exp(-sA) u(s)` is constant
    let U : ℝ → lp (fun _ : ℤ => ℂ) p := fun s => ⟨W q c (u s), hu.mem s⟩
    have hU : ∀ s ≥ 0, HasDerivWithinAt U (A (U s)) (Set.Ici 0) s := fun s hs =>
      (hu.deriv s hs).congr_deriv (lp.ext (convAction_eulerKernel c (hu.mem s)).symm)
    let g : ℝ → lp (fun _ : ℤ => ℂ) p := fun s => NormedSpace.exp ((s : ℂ) • (-A)) (U s)
    have hcomm : ∀ s : ℂ, Commute (NormedSpace.exp (s • (-A))) A := fun s =>
      (((Commute.refl A).neg_left).smul_left s).exp_left
    have hg : ∀ s ≥ 0, HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs => by
      have h1 := (hasDerivAt_exp_real (-A) s).hasDerivWithinAt (s := Set.Ici 0)
      have h2 := hasDeriv_apply h1 (hU s hs)
      refine h2.congr_deriv ?_
      simp only [mul_apply_eq_comp, neg_apply, map_neg]
      exact neg_add_cancel _
    have hconst : g τ = g 0 := by
      refine constant_of_has_deriv_right_zero (a := 0) (b := τ) (f := g) (fun s hs => ?_)
        (fun s hs => ?_) τ ⟨hτ, le_rfl⟩
      · exact ((hg s hs.1).continuousWithinAt).mono fun r hr => hr.1
      · exact (hg s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)
    have h3 : NormedSpace.exp ((τ : ℂ) • A) (g τ) = U τ := by
      have h4 : NormedSpace.exp ((τ : ℂ) • A) * NormedSpace.exp ((τ : ℂ) • (-A)) = 1 := by
        rw [smul_neg]
        exact exp_mul_exp_neg ((τ : ℂ) • A)
      change (NormedSpace.exp ((τ : ℂ) • A) * NormedSpace.exp ((τ : ℂ) • (-A))) (U τ) = U τ
      rw [h4]; rfl
    have h5 : g 0 = v0 := by
      simp only [g, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      exact lp.ext (by change W q c (u 0) = W q c u0; rw [hu.init])
    rw [hconst, h5] at h3
    have h6 : W q c (u τ) = W q c (conv q (heatKernel q τ) u0) := by
      rw [← hflow τ hτ, h3]
    rw [← W_neg_W hq.out c (u τ), h6, W_neg_W hq.out]

end

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- (6.5), second formula: `u(q^n, τ) = ∑_k e^{-x_τ} I_k(x_τ) u⁰(q^{n-k})`. -/
theorem heat_formula (τ : ℝ) (u0 : ℤ → ℂ) (n : ℤ) : conv q (heatKernel q τ) u0 n =
    ∑' k : ℤ, ((Real.exp (-heatTime q τ) * besselI k (heatTime q τ) : ℝ) : ℂ) * u0 (n - k) := by
  unfold conv heatKernel
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have := q_sub_one_ne hq
  field_simp

/-- (6.6): `M_q u(·,τ)(s) = e^{τλ_q(s)} M_q u⁰(s)` on `Re s = c`. -/
theorem heat_spectral {τ : ℝ} (hτ : 0 ≤ τ) {c : ℝ} {u0 : ℤ → ℂ} (hu0 : MemL q 1 c u0) {s : ℂ}
    (hs : s.re = c) : mellin q (conv q (heatKernel q τ) u0) s =
    cexp (τ * heatSymbol q s) * mellin q u0 s := by
  rw [(conv_memL_one hq (nrm_heatKernel hq hτ c).1 hu0).2.2.2 s hs, (mellin_heatKernel hq τ s).1]

end

end QMellin
