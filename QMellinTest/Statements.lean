/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin

/-!
# Statement checks

Some of the main results are restated here in full. The build of this file fails if a statement in
the library is changed or weakened.
-/

open Finset
open scoped ENNReal

namespace QMellin.Test

variable {q : ℝ} (hq : 1 < q)
include hq

/-- Theorem 3.3: Young's inequality with constant one. -/
example {p s r : ℝ≥0∞} (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (h : p⁻¹ + s⁻¹ = 1 + r⁻¹) (c : ℝ)
    {f g : ℤ → ℂ} (hf : MemL q p c f) (hg : MemL q s c g) :
    nrm q r c (conv q f g) ≤ nrm q p c f * nrm q s c g :=
  (Paper.theorem_3_3 hq hp hs hr h c hf hg).2.2

/-- Theorem 3.4: the Hausdorff–Young inequality. -/
example {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpp : p⁻¹ + p'⁻¹ = 1) {c : ℝ} {f : ℤ → ℂ}
    (hf : MemL q 1 c f) :
    (MeasureTheory.eLpNorm (line q c f) p' (omegaMeasure q)).toReal ≤
      K q ^ (1 / p'.toReal) * nrm q p c f :=
  Paper.theorem_3_4 hq hp hp2 hpp hf

/-- Section 1.3: `L¹_I` has no zero divisors if and only if `c₁ < c₂`. -/
example {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    (∀ f g : ℤ → ℂ, (MemL q 1 c₁ f ∧ MemL q 1 c₂ f) → (MemL q 1 c₁ g ∧ MemL q 1 c₂ g) →
      conv q f g = 0 → f = 0 ∨ g = 0) ↔ c₁ < c₂ :=
  have : Fact (1 < q) := ⟨hq⟩
  Paper.section_1_3 hc

/-- Proposition 5.2(iii): the coefficient formula holds for arbitrary functions. -/
example (n : ℕ) (f g : ℕ → ℂ) :
    coef q (n + 1) (bgConv q f g) = ∑ k ∈ range (n + 1), coef q k f * coef q (n - k) g :=
  Paper.proposition_5_2_iii hq n f g

/-- Theorem 5.4(ii): `𝒮₀` has exactly one maximal ideal, namely the set of `F` with `F(1) = 0`. -/
example [Fact (1 < q)] :
    (∃! J : Ideal (OneSided q), J.IsMaximal) ∧
      ∀ F : OneSided q, F ∈ strictIdeal q ↔ F.1 0 = 0 :=
  ⟨⟨strictIdeal q, Paper.theorem_5_4_ii_maximal q, Paper.theorem_5_4_ii_unique q⟩, fun F => by
    rw [mem_strictIdeal, memStrict_iff]; simp [F.2]⟩

/-- Theorem 6.1(iii): the norm of the heat operator on `L^p_c`, for every `1 ≤ p ≤ ∞`. -/
example {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsLeast {C : ℝ | 0 ≤ C ∧
      ∀ u, MemL q p c u → nrm q p c (conv q (heatKernel q τ) u) ≤ C * nrm q p c u}
      (Real.exp (2 * τ / Real.log q ^ 2 * (Real.cosh (c * Real.log q) - 1))) :=
  (Paper.theorem_6_1_iii hq hp c hτ).1

end QMellin.Test
