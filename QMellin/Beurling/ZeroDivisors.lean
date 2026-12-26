/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Zero divisors

Corollary 4.6 of the paper: `L¹_I(q^ℤ)` has no zero divisors if and only if `c₁ < c₂`.

For a single exponent the paper uses two disjointly supported tents. Here the two functions come
from the absolutely convergent Fourier series of the Bernoulli polynomial `B₂`.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q c₁ c₂ : ℝ} [hq : Fact (1 < q)] [hc : Fact (c₁ ≤ c₂)]

/-- Corollary 4.6(i): for `c₁ < c₂`, `L¹_I(q^ℤ)` has no zero divisors. -/
theorem no_zero_divisors (hlt : c₁ < c₂) (f g : BeurlingAlg q c₁ c₂) (h : conv q f.val g.val = 0) :
    f = 0 ∨ g = 0 := by
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  -- the open annulus, parametrized by the open strip, on which `mellin` is holomorphic
  let S : Set ℂ := {s | c₁ < s.re ∧ s.re < c₂}
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hSc : IsPreconnected S := by
    have : S = re ⁻¹' Set.Ioo c₁ c₂ := rfl
    rw [this]
    exact ((convex_Ioo c₁ c₂).linear_preimage Complex.reLm).isPreconnected
  have hSs : S ⊆ strip c₁ c₂ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  let O : Set ℂ := {z | q ^ c₁ < ‖z‖ ∧ ‖z‖ < q ^ c₂}
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOi : O ⊆ interior (annulus q c₁ c₂) :=
    interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) hOo
  have hmaps : ∀ s ∈ S, (q : ℂ) ^ s ∈ O := fun s hs => by
    change q ^ c₁ < ‖(q : ℂ) ^ s‖ ∧ ‖(q : ℂ) ^ s‖ < q ^ c₂
    rw [norm_cpow_q hq.out]
    exact ⟨Real.rpow_lt_rpow_of_exponent_lt hq.out hs.1,
      Real.rpow_lt_rpow_of_exponent_lt hq.out hs.2⟩
  have hhol : ∀ k : BeurlingAlg q c₁ c₂, AnalyticOnNhd ℂ (mellin q k.val) S := fun k => by
    refine DifferentiableOn.analyticOnNhd ?_ hSo
    have h1 := (laurent_regularity hq.out k.memL_left k.memL_right).2.2.2
    have h2 : mellin q k.val = laurent q k.val ∘ fun s => (q : ℂ) ^ s :=
      funext fun s => mellin_eq_laurent q _ s
    rw [h2]
    refine h1.comp (fun s _ => ?_) fun s hs => hOi (hmaps s hs)
    exact ((hasStrictDerivAt_const_cpow (Or.inl (q_ne hq.out))).hasDerivAt
      ).differentiableAt.differentiableWithinAt
  have hprod : ∀ s ∈ S, mellin q f.val s * mellin q g.val s = 0 := fun s hs => by
    rw [← mellin_mul f g (hSs hs), h]; simp [mellin]
  have hzero : ∀ k : BeurlingAlg q c₁ c₂, Set.EqOn (mellin q k.val) 0 S → k = 0 := fun k hk => by
    have hm : (c₁ + c₂) / 2 ∈ Set.Icc c₁ c₂ := ⟨by linarith, by linarith⟩
    have hmem := (summable_wI_iff hq.out hlt.le k.val).2.1 k.summable _ hm
    refine BeurlingAlg.ext (mellin_injective hq.out hmem fun ω _ => hk ?_)
    change c₁ < _ ∧ _ < c₂
    simp; constructor <;> linarith
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hhol f) (hhol g) hprod hSc with h1 | h1
  · exact Or.inl (hzero f h1)
  · exact Or.inr (hzero g h1)

end

/-- The periodic parabola `u(x) = x(1-x)`, `0 ≤ x ≤ 1`. -/
def para (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

/-- Fourier coefficients of `para`. -/
def pcoef (n : ℤ) : ℂ := (if n = 0 then (1 / 6 : ℂ) else 0) - 1 / (2 * π ^ 2 * n ^ 2)

lemma summable_pcoef : Summable fun n => ‖pcoef n‖ := by
  have h1 : Summable fun n : ℤ => ‖(if n = 0 then (1 / 6 : ℂ) else 0)‖ :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      have : n ≠ 0 := by simpa using hn
      simp [this]
  have h2 : Summable fun n : ℤ => ‖(1 : ℂ) / (2 * π ^ 2 * n ^ 2)‖ := by
    have h3 : Summable fun n : ℤ => (2 * π ^ 2)⁻¹ * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).mul_left _
    refine h3.congr fun n => ?_
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]; ring
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) (h1.add h2)

lemma hasSum_para (x : ℝ) : HasSum (fun n : ℤ => pcoef n * cexp (2 * π * I * n * x)) (para x) := by
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h1 := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl hx
  have h2 : ∀ n : ℤ, fourier n ((Int.fract x : ℝ) : UnitAddCircle) = cexp (2 * π * I * n * x) := by
    intro n
    have h3 : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [← Int.self_sub_floor, AddCircle.coe_sub]
      have : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 := by
        exact (AddCircle.coe_eq_zero_iff _).2 ⟨⌊x⌋, by simp⟩
      rw [this, sub_zero]
    rw [h3, fourier_coe_apply]; simp
  simp_rw [h2] at h1
  have h4 : HasSum (fun n : ℤ => (if n = 0 then (1 / 6 : ℂ) else 0) * cexp (2 * π * I * n * x))
      (1 / 6) := by
    have := hasSum_ite_eq (0 : ℤ) (1 / 6 : ℂ)
    refine this.congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [hn]
  have h5 := h4.sub (h1.mul_left (1 / (2 * π ^ 2) : ℂ))
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : (fun n : ℤ => pcoef n * cexp (2 * π * I * n * x)) = fun n : ℤ =>
      (if n = 0 then (1 / 6 : ℂ) else 0) * cexp (2 * π * I * n * x) -
        1 / (2 * π ^ 2) * (1 / (n : ℂ) ^ 2 * cexp (2 * π * I * n * x)) := by
    funext n
    unfold pcoef
    by_cases hn : n = 0
    · simp [hn]
    · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [hn, if_false]; field_simp
  have hv : ((para x : ℝ) : ℂ) = 1 / 6 - 1 / (2 * π ^ 2) *
      (-(2 * π * I) ^ 2 / (Nat.factorial 2) * (bernoulliFun 2 (Int.fract x) : ℝ)) := by
    rw [bernoulliFun_two]
    unfold para
    push_cast
    have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    rw [mul_pow, mul_pow, hI]
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [hf, hv]; exact h5

/-- The triangle wave `4u(x) - u(2x)`, equal to `2x` on `[0,1/2]` and `2-2x` on `[1/2,1]`. -/
def tri (x : ℝ) : ℝ := 4 * para x - para (2 * x)

lemma tri_eq (x : ℝ) : tri x = if Int.fract x ≤ 1 / 2 then 2 * Int.fract x else 2 - 2 *
    Int.fract x := by
  set y := Int.fract x with hy
  have h0 : 0 ≤ y := Int.fract_nonneg x
  have h1 : y < 1 := Int.fract_lt_one x
  have h2 : Int.fract (2 * x) = Int.fract (2 * y) := by
    have : 2 * x = 2 * y + ((2 * ⌊x⌋ : ℤ) : ℝ) := by
      rw [hy, ← Int.self_sub_floor]; push_cast; ring
    rw [this, Int.fract_add_intCast]
  unfold tri para
  rw [h2, ← hy]
  split_ifs with h
  · rcases h.eq_or_lt with h3 | h3
    · rw [h3]; norm_num
    · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; ring
  · have h3 : Int.fract (2 * y) = 2 * y - 1 := by
      rw [show 2 * y = (2 * y - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      push_cast; ring
    rw [h3]; ring

/-- `tri x - tri(2x)/2` and `1 - tri x - tri(2x)/2` have disjoint supports. -/
lemma tri_disjoint (x : ℝ) : (tri x - tri (2 * x) / 2) * (1 - tri x - tri (2 * x) / 2) = 0 := by
  have h2 : Int.fract (2 * x) = Int.fract (2 * Int.fract x) := by
    have : 2 * x = 2 * Int.fract x + ((2 * ⌊x⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]; push_cast; ring
    conv_lhs => rw [this, Int.fract_add_intCast]
  rw [tri_eq x, tri_eq (2 * x), h2]
  set y := Int.fract x with hy
  have h0 : 0 ≤ y := Int.fract_nonneg x
  have h1 : y < 1 := Int.fract_lt_one x
  rcases lt_or_ge y (1 / 2) with h | h
  · rw [Int.fract_eq_self.2 (⟨by linarith, by linarith⟩ : 0 ≤ 2 * y ∧ 2 * y < 1)]
    split_ifs <;> first | (exfalso; linarith) | (apply mul_eq_zero_of_left; ring; done) |
      (apply mul_eq_zero_of_right; ring)
  · have h3 : Int.fract (2 * y) = 2 * y - 1 := by
      rw [show 2 * y = (2 * y - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      push_cast; ring
    rw [h3]
    split_ifs <;> first | (exfalso; linarith) | (apply mul_eq_zero_of_left; linarith) |
      (apply mul_eq_zero_of_right; linarith)

section
variable {q : ℝ} [hq : Fact (1 < q)] (c : ℝ)

/-- An element of `L¹_c` whose transform is `x ↦ para(j x)` in the coordinate `z = q^c e^{2πix}`. -/
def paraB (j : ℤ) (hj : j ≠ 0) : BeurlingAlg q c c :=
  BeurlingAlg.mk (fun n => ((q : ℂ) - 1)⁻¹ * ((wt q c n : ℂ)⁻¹ *
    Function.extend (fun m : ℤ => j * m) pcoef 0 n)) (by
      have hinj : Function.Injective fun m : ℤ => j * m := mul_right_injective₀ hj
      have h1 : Summable fun n => ‖Function.extend (fun m : ℤ => j * m) pcoef 0 n‖ := by
        rw [← hinj.summable_iff]
        · refine summable_pcoef.congr fun m => ?_
          simp only [Function.comp_apply]; rw [hinj.extend_apply]
        · intro n hn
          rw [Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => hn ⟨m, hm⟩)]; simp
      refine (h1.mul_left (q - 1)⁻¹).congr fun n => ?_
      have hw := wt_pos hq.out c n
      rw [wI, max_self, norm_mul, norm_inv, norm_q_sub_one hq.out, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hw.le]
      field_simp)

lemma ev_paraB (j : ℤ) (hj : j ≠ 0) (x : ℝ) :
    ev ((q ^ c : ℝ) * cexp (2 * π * I * x)) (paraB (q := q) c j hj) = para (j * x) := by
  have hinj : Function.Injective fun m : ℤ => j * m := mul_right_injective₀ hj
  have h1 := hasSum_para (j * x)
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  unfold ev laurent paraB
  simp only [BeurlingAlg.val_mk]
  have h2 : ∀ n : ℤ, ((q : ℂ) - 1)⁻¹ * ((wt q c n : ℂ)⁻¹ *
      Function.extend (fun m : ℤ => j * m) pcoef 0 n) * ((q ^ c : ℝ) * cexp (2 * π * I * x)) ^ n =
      ((q : ℂ) - 1)⁻¹ * (Function.extend (fun m : ℤ => j * m) pcoef 0 n *
        cexp (2 * π * I * n * x)) := fun n => by
    have hw : (wt q c n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos hq.out c n).ne'
    have h3 : (((q ^ c : ℝ) : ℂ)) ^ n = wt q c n := by rw [wt_eq_zpow hq.out]; push_cast; rfl
    rw [mul_zpow, h3, ← Complex.exp_int_mul]
    field_simp
  simp_rw [h2]
  rw [tsum_mul_left, mul_inv_cancel_left₀ (q_sub_one_ne hq.out)]
  rw [← hinj.tsum_eq]
  · rw [← h1.tsum_eq]
    refine tsum_congr fun m => ?_

    rw [hinj.extend_apply]
    push_cast; congr 2; ring
  · intro n hn
    by_contra hne
    apply hn
    beta_reduce
    rw [Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => hne ⟨m, hm⟩)]; simp

/-- Corollary 4.6(ii): for a single exponent `c`, `L¹_c(q^ℤ)` has zero divisors. -/
theorem exists_zero_divisors : ∃ f g : ℤ → ℂ, MemL q 1 c f ∧ MemL q 1 c g ∧ f ≠ 0 ∧ g ≠ 0 ∧
    conv q f g = 0 := by
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  have hr : 0 < q ^ c := Real.rpow_pos_of_pos hq0 _
  let u₁ : BeurlingAlg q c c := paraB c 1 one_ne_zero
  let u₂ : BeurlingAlg q c c := paraB c 2 two_ne_zero
  let u₄ : BeurlingAlg q c c := paraB c 4 (by norm_num)
  let A : BeurlingAlg q c c := ((4 : ℂ) • u₁ - u₂) - (1 / 2 : ℂ) • ((4 : ℂ) • u₂ - u₄)
  let B : BeurlingAlg q c c := 1 - ((4 : ℂ) • u₁ - u₂) - (1 / 2 : ℂ) • ((4 : ℂ) • u₂ - u₄)
  have hpt : ∀ x : ℝ, ((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x) ∈ annulus q c c := fun x => by
    have : ‖((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)‖ = q ^ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        show (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨this.ge, this.le⟩
  have hT : ∀ x : ℝ, ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) A =
      ((tri x - tri (2 * x) / 2 : ℝ) : ℂ) ∧
      ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) B =
      ((1 - tri x - tri (2 * x) / 2 : ℝ) : ℂ) := fun x => by
    have e1 : ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) u₁ = para x := by
      have := ev_paraB (q := q) c 1 one_ne_zero x; simpa using this
    have e2 : ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) u₂ = para (2 * x) := by
      have := ev_paraB (q := q) c 2 two_ne_zero x; simpa using this
    have e4 : ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) u₄ = para (2 * (2 * x)) := by
      have := ev_paraB (q := q) c 4 (by norm_num) x
      rw [show (2 : ℝ) * (2 * x) = ((4 : ℤ) : ℝ) * x by push_cast; ring]; exact this
    have hE : ∀ F : BeurlingAlg q c c, ev (((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x)) F =
        evHom ⟨_, hpt x⟩ F := fun F => rfl
    rw [hE] at e1 e2 e4
    constructor
    · rw [hE]
      simp only [A, map_sub, map_smul, smul_eq_mul]
      rw [e1, e2, e4]; unfold tri; push_cast; ring
    · rw [hE]
      simp only [B, map_sub, map_smul, map_one, smul_eq_mul]
      rw [e1, e2, e4]; unfold tri; push_cast; ring
  have hsurj : ∀ z ∈ annulus q c c, ∃ x : ℝ, z = ((q ^ c : ℝ) : ℂ) * cexp (2 * π * I * x) :=
    fun z hz => by
      have hn : ‖z‖ = q ^ c := le_antisymm hz.2 hz.1
      refine ⟨arg z / (2 * π), ?_⟩
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h1 := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hn] at h1
      nth_rewrite 1 [h1]
      congr 2; push_cast; field_simp
  have hprod : A * B = 0 := ev_injective fun z hz => by
    obtain ⟨x, rfl⟩ := hsurj z hz
    rw [ev_mul hz, (hT x).1, (hT x).2, ev_zero, ← Complex.ofReal_mul, tri_disjoint,
      Complex.ofReal_zero]
  refine ⟨A.val, B.val, A.memL_left, B.memL_left, fun h => ?_, fun h => ?_, ?_⟩
  · have h1 := (hT (1 / 2)).1
    rw [show A = 0 from BeurlingAlg.ext h, ev_zero, tri_eq, tri_eq] at h1
    norm_num at h1
  · have h1 := (hT 0).2
    rw [show B = 0 from BeurlingAlg.ext h, ev_zero, tri_eq, tri_eq] at h1
    norm_num at h1
  · exact congrArg BeurlingAlg.val hprod

end

/-- The equivalence stated in Section 1.3: `L¹_I(q^ℤ)` has no zero divisors iff `c₁ < c₂`. -/
theorem no_zero_divisors_iff {q c₁ c₂ : ℝ} [hq : Fact (1 < q)] (hc : c₁ ≤ c₂) :
    (∀ f g : ℤ → ℂ, (MemL q 1 c₁ f ∧ MemL q 1 c₂ f) → (MemL q 1 c₁ g ∧ MemL q 1 c₂ g) →
      conv q f g = 0 → f = 0 ∨ g = 0) ↔ c₁ < c₂ := by
  constructor
  · intro H
    by_contra hlt
    obtain rfl : c₁ = c₂ := le_antisymm hc (not_lt.1 hlt)
    obtain ⟨f, g, hf, hg, hf0, hg0, h⟩ := exists_zero_divisors (q := q) c₁
    rcases H f g ⟨hf, hf⟩ ⟨hg, hg⟩ h with h1 | h1
    · exact hf0 h1
    · exact hg0 h1
  · intro hlt f g hf hg h
    have : Fact (c₁ ≤ c₂) := ⟨hc⟩
    have hF := summable_wI hq.out hf.1 hf.2
    have hG := summable_wI hq.out hg.1 hg.2
    rcases no_zero_divisors hlt (BeurlingAlg.mk f hF) (BeurlingAlg.mk g hG) h with h1 | h1
    · exact Or.inl (congrArg BeurlingAlg.val h1)
    · exact Or.inr (congrArg BeurlingAlg.val h1)

end QMellin
