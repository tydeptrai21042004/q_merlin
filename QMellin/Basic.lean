/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Basic definitions

A function on the lattice `q^ℤ = {q^n : n ∈ ℤ}` is encoded by its sequence of values
`f n = f(q^n)`, that is, as a map `ℤ → ℂ`. For `q > 1` the map `n ↦ q^n` is a bijection of `ℤ`
onto the lattice; see `QMellin.latticeEquiv` in `QMellin.DeltaIntegral`.

## Main definitions

* `MemL q p c`, `nrm q p c`: the space `L^p_c(q^ℤ)` and its norm (1.3).
* `W q c`: multiplication by `t^c`.
* `mellin q f s`: the `q`-Mellin transform (2.1).
* `laurent q f z`: the same transform in the variable `z = q^s`.
* `conv q f g`: Mellin convolution.
* `e q k`: the normalized delta sequence.
* `K q`: the constant `2π(q-1)/ln q`.
-/

open scoped ENNReal

noncomputable section

namespace QMellin

/-- The weight `t^c` at the lattice point `t = q^n`, that is `q^{nc}`. -/
def wt (q c : ℝ) (n : ℤ) : ℝ := q ^ ((n : ℝ) * c)

/-- The multiplication operator `W_c f (t) = t^c f(t)`. -/
def W (q c : ℝ) (f : ℤ → ℂ) : ℤ → ℂ := fun n => (wt q c n : ℂ) * f n

/-- Membership in `L^p_c(q^ℤ)`. -/
def MemL (q : ℝ) (p : ℝ≥0∞) (c : ℝ) (f : ℤ → ℂ) : Prop := Memℓp (W q c f) p

/-- The norm (1.3) of `L^p_c(q^ℤ)`. -/
def nrm (q : ℝ) (p : ℝ≥0∞) (c : ℝ) (f : ℤ → ℂ) : ℝ :=
  if p = ∞ then ⨆ n, wt q c n * ‖f n‖
  else ((q - 1) * ∑' n, (wt q c n * ‖f n‖) ^ p.toReal) ^ (1 / p.toReal)

/-- The Laurent series `(q-1) ∑ f_n z^n`. -/
def laurent (q : ℝ) (f : ℤ → ℂ) (z : ℂ) : ℂ := ((q : ℂ) - 1) * ∑' n : ℤ, f n * z ^ n

/-- The `q`-Mellin transform (2.1): `M_q f(s) = (q-1) ∑ q^{ns} f_n`. -/
def mellin (q : ℝ) (f : ℤ → ℂ) (s : ℂ) : ℂ :=
  ((q : ℂ) - 1) * ∑' n : ℤ, (q : ℂ) ^ ((n : ℂ) * s) * f n

/-- Mellin convolution (Definition 3.1): `(f ⋆ g)_n = (q-1) ∑ₘ f_m g_{n-m}`. -/
def conv (q : ℝ) (f g : ℤ → ℂ) : ℤ → ℂ :=
  fun n => ((q : ℂ) - 1) * ∑' m : ℤ, f m * g (n - m)

/-- The normalized Kronecker delta `e_k(q^n) = δ_{nk}/(q-1)`. -/
def e (q : ℝ) (k : ℤ) : ℤ → ℂ := fun n => if n = k then ((q : ℂ) - 1)⁻¹ else 0

/-- The constant `K_q = 2π(q-1)/ln q`. -/
def K (q : ℝ) : ℝ := 2 * Real.pi * (q - 1) / Real.log q

lemma wt_pos {q : ℝ} (hq : 1 < q) (c : ℝ) (n : ℤ) : 0 < wt q c n :=
  Real.rpow_pos_of_pos (by linarith) _

lemma wt_add {q : ℝ} (hq : 1 < q) (c : ℝ) (m n : ℤ) : wt q c (m + n) = wt q c m * wt q c n := by
  unfold wt
  rw [← Real.rpow_add (by linarith)]
  congr 1; push_cast; ring

@[simp] lemma wt_zero_right (q : ℝ) (n : ℤ) : wt q 0 n = 1 := by simp [wt]
@[simp] lemma wt_zero_left (q c : ℝ) : wt q c 0 = 1 := by simp [wt]

lemma wt_eq_zpow {q : ℝ} (hq : 1 < q) (c : ℝ) (n : ℤ) : wt q c n = (q ^ c) ^ n := by
  unfold wt
  rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_intCast]

lemma wt_mul_neg {q : ℝ} (hq : 1 < q) (c : ℝ) (n : ℤ) : wt q (-c) n * wt q c n = 1 := by
  unfold wt
  rw [← Real.rpow_add (by linarith)]
  simp

lemma norm_W {q : ℝ} (hq : 1 < q) (c : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    ‖W q c f n‖ = wt q c n * ‖f n‖ := by
  simp [W, abs_of_pos (wt_pos hq c n)]

lemma q_ne {q : ℝ} (hq : 1 < q) : (q : ℂ) ≠ 0 := by
  exact_mod_cast (by linarith : q ≠ 0)

lemma q_sub_one_ne {q : ℝ} (hq : 1 < q) : (q : ℂ) - 1 ≠ 0 := by
  have : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne'
  exact sub_ne_zero.mpr this

lemma mellin_eq_laurent (q : ℝ) (f : ℤ → ℂ) (s : ℂ) :
    mellin q f s = laurent q f ((q : ℂ) ^ s) := by
  unfold mellin laurent
  congr 1
  refine tsum_congr fun n => ?_
  rw [Complex.cpow_int_mul, mul_comm]

lemma norm_cpow_q {q : ℝ} (hq : 1 < q) (s : ℂ) : ‖(q : ℂ) ^ s‖ = q ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by linarith) s

end QMellin
