/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Basic

/-!
# The delta integral and the Jackson integral

Section 1.4 of the paper: the measure `Δt/t` is a Haar measure of `(q^ℤ, ·)`, and the delta
integral is `q` times the Jackson integral with base `q⁻¹`.
-/

noncomputable section

namespace QMellin

/-- The lattice `q^ℤ ⊂ ℝ`. -/
def lattice (q : ℝ) : Set ℝ := Set.range fun n : ℤ => q ^ n

/-- For `q > 1`, `n ↦ q^n` is a bijection of `ℤ` onto `q^ℤ`; this justifies the encoding of
functions
on the lattice as sequences. -/
def latticeEquiv {q : ℝ} (hq : 1 < q) : ℤ ≃ lattice q :=
  Equiv.ofInjective _ (zpow_right_injective₀ (by linarith) hq.ne')

/-- The delta integral (1.1): `∫_0^∞ f(t) Δt = (q-1) ∑ q^n f(q^n)`. -/
def deltaInt (q : ℝ) (f : ℝ → ℂ) : ℂ := ((q : ℂ) - 1) * ∑' n : ℤ, ((q ^ n : ℝ) : ℂ) * f (q ^ n)

/-- The Jackson integral with base `a`: `(1-a) ∑ a^n f(a^n)`. -/
def jackson (a : ℝ) (f : ℝ → ℂ) : ℂ := (1 - (a : ℂ)) * ∑' n : ℤ, ((a ^ n : ℝ) : ℂ) * f (a ^ n)

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- `∫ f(t) Δt/t = (q-1) ∑ f(q^n)`. -/
lemma deltaInt_div (f : ℝ → ℂ) :
    deltaInt q (fun t => f t / t) = ((q : ℂ) - 1) * ∑' n : ℤ, f (q ^ n) := by
  unfold deltaInt
  congr 1
  refine tsum_congr fun n => ?_
  have : ((q ^ n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (zpow_pos (by linarith : (0 : ℝ) < q) n).ne'
  field_simp

/-- Proposition 1.1: `Δt/t` is invariant under `t ↦ q^k t`, i.e. it is a Haar measure of `(q^ℤ, ·)`,
and every point has mass `q-1`. -/
theorem deltaInt_haar (f : ℝ → ℂ) (k : ℤ) :
    deltaInt q (fun t => f (q ^ k * t) / t) = deltaInt q (fun t => f t / t) ∧
    deltaInt q (fun t => f t / t) = ((q : ℂ) - 1) * ∑' n : ℤ, f (q ^ n) := by
  refine ⟨?_, deltaInt_div hq f⟩
  rw [deltaInt_div hq (fun t => f (q ^ k * t)), deltaInt_div hq f]
  congr 1
  rw [← (Equiv.addLeft k).tsum_eq (fun n : ℤ => f (q ^ n))]
  refine tsum_congr fun n => ?_
  simp [zpow_add₀ (by linarith : q ≠ 0)]

/-- Proposition 1.2 i): `∫ f Δt = q ∫ f d_{q̄}x` with `q̄ = 1/q`. -/
theorem deltaInt_eq_jackson (f : ℝ → ℂ) : deltaInt q f = q * jackson q⁻¹ f := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  unfold deltaInt jackson
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => ((q ^ n : ℝ) : ℂ) * f (q ^ n)), ← mul_assoc]
  congr 1
  · push_cast; field_simp
  · refine tsum_congr fun n => ?_
    simp [zpow_neg]

/-- Proposition 1.2 ii): `∫ f Δt/t = q ∫ f d_{q̄}x/x`. -/
theorem deltaInt_div_eq_jackson (f : ℝ → ℂ) :
    deltaInt q (fun t => f t / t) = q * jackson q⁻¹ (fun t => f t / t) :=
  deltaInt_eq_jackson hq _

end

end QMellin
