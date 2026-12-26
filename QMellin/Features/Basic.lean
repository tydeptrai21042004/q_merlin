/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Transform.Operators

/-!
# The weighted `q`-Mellin jet features

Definitions (6.10)–(6.12) of the paper and their relation with the `q`-Mellin transform and with
the heat multiplier. The recognition experiment itself is empirical and has no formal counterpart.
-/

open Complex Finset
open scoped Real

noncomputable section

namespace QMellin

/-- The weight `q^{cn}`. -/
def expWeight (q c : ℝ) (n : ℕ) : ℝ := q ^ (c * n)

/-- (6.10): `z_{c,n} = q^{cn} x_n / ∑_{j<N} q^{cj} x_j`. -/
def zc (q c : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  expWeight q c n * x n / ∑ j ∈ range N, expWeight q c j * x j

/-- `F_c` at the angle `θ`, (6.11) (the zero-padded terms `N ≤ n < M` vanish). -/
def Fc (N : ℕ) (z : ℕ → ℝ) (θ : ℝ) : ℂ := ∑ n ∈ range N, (z n : ℂ) * cexp (I * n * θ)

/-- `J_c` at the angle `θ`, (6.11). -/
def Jc (N : ℕ) (z : ℕ → ℝ) (θ : ℝ) : ℂ := ∑ n ∈ range N, (n : ℂ) * (z n : ℂ) * cexp (I * n * θ)

/-- `θ_k = 2πk/M`. -/
def ang (M k : ℕ) : ℝ := 2 * π * k / M

/-- The heat multiplier `m_α(k) = exp(-4α sin²(θ_k/2))`. -/
def heatMult (α : ℝ) (M k : ℕ) : ℝ := Real.exp (-4 * α * Real.sin (ang M k / 2) ^ 2)

/-- `H_c(k) = m_α(k) F_c(k)`. -/
def Hc (α : ℝ) (M N : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℂ := heatMult α M k * Fc N z (ang M k)

/-- `T_c(k) = m_α(k) J_c(k)`. -/
def Tc (α : ℝ) (M N : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℂ := heatMult α M k * Jc N z (ang M k)

/-- `D_c(k) = (T_c(k) H_c(k+1) - H_c(k) T_c(k+1))/(N-1)`, (6.12). -/
def Dc (α : ℝ) (M N : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℂ :=
  (Tc α M N z k * Hc α M N z (k + 1) - Hc α M N z k * Tc α M N z (k + 1)) / ((N : ℂ) - 1)

/-! ### Agreement with the `q`-Mellin transform and the heat multiplier -/

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- Extension by zero of a finite profile to a function on `q^ℤ`. -/
def extZ (N : ℕ) (x : ℕ → ℝ) (n : ℤ) : ℂ := if 0 ≤ n ∧ n < N then (x n.toNat : ℂ) else 0

omit hq in
lemma mellin_extZ (N : ℕ) (x : ℕ → ℝ) (s : ℂ) : mellin q (extZ N x) s =
    ((q : ℂ) - 1) * ∑ n ∈ range N, (q : ℂ) ^ ((n : ℂ) * s) * x n := by
  unfold mellin
  congr 1
  rw [tsum_eq_sum (s := (range N).map Nat.castEmbedding), sum_map]
  · refine sum_congr rfl fun n hn => ?_
    have : n < N := mem_range.1 hn
    simp [extZ, this]
  · intro n hn
    have : ¬ (0 ≤ n ∧ n < N) := fun ⟨h1, h2⟩ => hn (by
      refine mem_map.2 ⟨n.toNat, mem_range.2 (by omega), ?_⟩
      simp [Int.toNat_of_nonneg h1])
    simp [extZ, this]

lemma kernel_nat (c ω : ℝ) (n : ℕ) :
    (q : ℂ) ^ ((n : ℂ) * (c + ω * I)) = (expWeight q c n : ℂ) *
    cexp (I * n * ((ω * Real.log q : ℝ) : ℂ)) := by
  rw [cpow_q hq, expWeight, Real.rpow_def_of_pos (by linarith), Complex.ofReal_exp,
      ← Complex.exp_add]
  congr 1; push_cast; ring

/-- (6.11): `F_c(k) = M_q f(c+iω_k)/M_q f(c)`, with `θ = ωℓ`. -/
theorem Fc_eq_mellin (N : ℕ) (x : ℕ → ℝ) (c ω : ℝ) :
    Fc N (zc q c N x) (ω * Real.log q) =
      mellin q (extZ N x) (c + ω * I) / mellin q (extZ N x) c := by
  have h0 : ∀ n : ℕ, (q : ℂ) ^ ((n : ℂ) * (c : ℂ)) = (expWeight q c n : ℂ) := fun n => by
    have := kernel_nat hq c 0 n; simpa using this
  rw [mellin_extZ, mellin_extZ, mul_div_mul_left _ _ (q_sub_one_ne hq)]
  unfold Fc zc
  simp_rw [h0, kernel_nat hq]
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

/-- (6.11): `J_c(k) = ∂_s M_q f(s)|_{s = c+iω_k} / (ℓ M_q f(c))`. -/
theorem Jc_eq_deriv (N : ℕ) (x : ℕ → ℝ) (c ω : ℝ) :
    Jc N (zc q c N x) (ω * Real.log q) =
      deriv (mellin q (extZ N x)) (c + ω * I) / (Real.log q * mellin q (extZ N x) c) := by
  have h0 : ∀ n : ℕ, (q : ℂ) ^ ((n : ℂ) * (c : ℂ)) = (expWeight q c n : ℂ) := fun n => by
    have := kernel_nat hq c 0 n; simpa using this
  have hd : HasDerivAt (mellin q (extZ N x)) (((q : ℂ) - 1) * ∑ n ∈ range N,
      ((q : ℂ) ^ ((n : ℂ) * (c + ω * I)) * (Real.log q * n)) * x n) (c + ω * I) := by
    rw [show mellin q (extZ N x) = fun s => ((q : ℂ) - 1) * ∑ n ∈ range N,
      (q : ℂ) ^ ((n : ℂ) * s) * x n from funext (mellin_extZ N x)]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun n _ => HasDerivAt.mul_const ?_ _)
    simp_rw [cpow_q hq]
    have h1 : HasDerivAt (fun s : ℂ => (Real.log q : ℂ) * ((n : ℂ) * s)) (Real.log q * n)
        (c + ω * I) := by
      have := ((hasDerivAt_id ((c : ℂ) + ω * I)).const_mul (n : ℂ)).const_mul (Real.log q : ℂ)
      simpa using this
    exact h1.cexp
  rw [hd.deriv, mellin_extZ]
  have hl := log_ne hq
  have hq1 := q_sub_one_ne hq
  unfold Jc zc
  simp_rw [h0, kernel_nat hq]
  rw [show (Real.log q : ℂ) * (((q : ℂ) - 1) * ∑ n ∈ range N, (expWeight q c n : ℂ) * x n) =
    ((q : ℂ) - 1) * (Real.log q * ∑ n ∈ range N, (expWeight q c n : ℂ) * x n) by ring,
    mul_div_mul_left _ _ hq1, sum_div]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  rw [mul_comm (Real.log q : ℂ) (∑ _ ∈ _, _), ← div_div, eq_div_iff hl]
  ring

/-- With `τ = αℓ²` and `ω_k = θ_k/ℓ` the heat multiplier `e^{τ λ_q(iω_k)}` equals `m_α(k)`. -/
theorem heatMult_eq (α : ℝ) (M k : ℕ) :
    cexp ((α * Real.log q ^ 2 : ℝ) * heatSymbol q ((ang M k / Real.log q : ℝ) * I)) =
    heatMult α M k := by
  have hl : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  rw [(heatSymbol_I hq _).1, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  unfold heatMult
  congr 2
  rw [div_mul_cancel₀ _ hl]
  field_simp

end

end QMellin
