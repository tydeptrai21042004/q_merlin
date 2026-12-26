/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Convolution.Weights
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# The Beurling algebra `L¹_I(q^ℤ)`

For `I = [c₁, c₂]`, `BeurlingAlg q c₁ c₂` is a commutative unital complex Banach algebra whose
product is Mellin convolution. The case `c₁ = c₂ = c` is the algebra `L¹_c(q^ℤ)` of Theorem 3.2.

## Main definitions and results

* `BeurlingAlg`: the algebra, with instances `NormedCommRing`, `NormedAlgebra ℂ`, `CompleteSpace`
  and `NormOneClass`.
* `ev z`: evaluation of the transform at a point `z` of the annulus.
* `ev_injective`: the transform is injective.
* `hasSum_eB`: every element is the sum of its delta expansion.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-- `L¹_I(q^ℤ)` as a linear subspace. -/
def beurlingSubmodule (q c₁ c₂ : ℝ) [hq : Fact (1 < q)] : Submodule ℂ (ℤ → ℂ) where
  carrier := {f | Summable fun n => wI q c₁ c₂ n * ‖f n‖}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine .of_nonneg_of_le (fun n => mul_nonneg (wI_pos hq.out _ _ n).le (norm_nonneg _))
      (fun n => ?_) (hf.add hg)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (wI_pos hq.out _ _ n).le
  smul_mem' c f hf := by
    refine (hf.mul_left ‖c‖).congr fun n => ?_
    simp only [Pi.smul_apply, norm_smul]; ring

/-- The Beurling algebra `L¹_I(q^ℤ)` of Definition 4.1. -/
def BeurlingAlg (q c₁ c₂ : ℝ) [Fact (1 < q)] : Type := beurlingSubmodule q c₁ c₂

instance factLeRefl (c : ℝ) : Fact (c ≤ c) := ⟨le_rfl⟩

section
variable {q c₁ c₂ : ℝ} [hq : Fact (1 < q)]

instance : AddCommGroup (BeurlingAlg q c₁ c₂) := inferInstanceAs
    (AddCommGroup (beurlingSubmodule q c₁ c₂))
instance : Module ℂ (BeurlingAlg q c₁ c₂) := inferInstanceAs (Module ℂ (beurlingSubmodule q c₁ c₂))

/-- The underlying function. -/
def BeurlingAlg.val (f : BeurlingAlg q c₁ c₂) : ℤ → ℂ := (f : beurlingSubmodule q c₁ c₂).1

/-- Constructor. -/
def BeurlingAlg.mk (f : ℤ → ℂ) (hf : Summable fun n => wI q c₁ c₂ n * ‖f n‖) : BeurlingAlg q c₁
    c₂ :=
  (⟨f, hf⟩ : beurlingSubmodule q c₁ c₂)

@[simp] lemma BeurlingAlg.val_mk (f : ℤ → ℂ) (hf) : (BeurlingAlg.mk f hf : BeurlingAlg q c₁ c₂).val
    = f := rfl
lemma BeurlingAlg.ext {f g : BeurlingAlg q c₁ c₂} (h : f.val = g.val) : f = g := Subtype.ext h
lemma BeurlingAlg.summable (f : BeurlingAlg q c₁ c₂) : Summable fun n => wI q c₁ c₂ n * ‖f.val n‖ :=
  (f : beurlingSubmodule q c₁ c₂).2
@[simp] lemma BeurlingAlg.val_add (f g : BeurlingAlg q c₁ c₂) : (f + g).val = f.val + g.val := rfl
@[simp] lemma BeurlingAlg.val_smul (a : ℂ) (f : BeurlingAlg q c₁ c₂) : (a • f).val = a • f.val :=
    rfl
@[simp] lemma BeurlingAlg.val_zero : (0 : BeurlingAlg q c₁ c₂).val = 0 := rfl

/-- The weighted linear map onto `ℓ¹(ℤ)`: `f ↦ ((q-1) w_I(n) f_n)`. -/
def toL1 : BeurlingAlg q c₁ c₂ →ₗ[ℂ] lp (fun _ : ℤ => ℂ) 1 where
  toFun f := ⟨fun n => (((q - 1) * wI q c₁ c₂ n : ℝ) : ℂ) * f.val n, by
    refine memℓp_gen ?_
    refine (f.summable.mul_left (q - 1)).congr fun n => ?_
    have h1 : 0 < q - 1 := by linarith [hq.out]
    have h2 := wI_pos hq.out c₁ c₂ n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp; ring⟩
  map_add' f g := by
    refine lp.ext (funext fun n => ?_)
    change _ * (f.val n + g.val n) = _ * f.val n + _ * g.val n
    ring
  map_smul' a f := by
    refine lp.ext (funext fun n => ?_)
    change _ * (a * f.val n) = a * (_ * f.val n)
    ring

lemma toL1_apply (f : BeurlingAlg q c₁ c₂) (n : ℤ) :
    toL1 f n = (((q - 1) * wI q c₁ c₂ n : ℝ) : ℂ) * f.val n := rfl

lemma weight_ne (n : ℤ) : (((q - 1) * wI q c₁ c₂ n : ℝ) : ℂ) ≠ 0 := by
  have h1 : 0 < q - 1 := by linarith [hq.out]
  have h2 := wI_pos hq.out c₁ c₂ n
  exact_mod_cast (by positivity : (q - 1) * wI q c₁ c₂ n ≠ 0)

lemma toL1_injective : Function.Injective (toL1 : BeurlingAlg q c₁ c₂ →ₗ[ℂ] _) := fun f g h => by
  refine BeurlingAlg.ext (funext fun n => ?_)
  have h1 := congrArg (fun u : lp (fun _ : ℤ => ℂ) 1 => u n) h
  simp only [toL1_apply] at h1
  exact mul_left_cancel₀ (weight_ne n) h1

lemma toL1_surjective : Function.Surjective (toL1 : BeurlingAlg q c₁ c₂ →ₗ[ℂ] _) := fun u => by
  have hu : Summable fun n => ‖u n‖ := by simpa using (lp.memℓp u).summable (by simp)
  have h1 : 0 < q - 1 := by linarith [hq.out]
  refine ⟨BeurlingAlg.mk (fun n => (((q - 1) * wI q c₁ c₂ n : ℝ) : ℂ)⁻¹ * u n) ?_, ?_⟩
  · refine (hu.mul_left (q - 1)⁻¹).congr fun n => ?_
    have h2 := wI_pos hq.out c₁ c₂ n
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  · ext n
    rw [toL1_apply, BeurlingAlg.val_mk, mul_inv_cancel_left₀ (weight_ne n)]

instance : NormedAddCommGroup (BeurlingAlg q c₁ c₂) :=
  NormedAddCommGroup.induced _ _ (toL1 : BeurlingAlg q c₁ c₂ →ₗ[ℂ] _) toL1_injective

instance : NormedSpace ℂ (BeurlingAlg q c₁ c₂) := NormedSpace.induced ℂ _ _ toL1

lemma norm_toL1 (f : BeurlingAlg q c₁ c₂) : ‖toL1 f‖ = ‖f‖ := rfl

/-- The norm of Definition 4.1: `‖f‖_I = (q-1) ∑ w_I(n) |f_n|`. -/
theorem BeurlingAlg.norm_def (f : BeurlingAlg q c₁ c₂) : ‖f‖ = (q - 1) * ∑' n,
    wI q c₁ c₂ n * ‖f.val n‖ := by
  have h1 : 0 < q - 1 := by linarith [hq.out]
  rw [← norm_toL1, lp.norm_eq_tsum_rpow (by simp), ← tsum_mul_left]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  refine tsum_congr fun n => ?_
  have h2 := wI_pos hq.out c₁ c₂ n
  rw [toL1_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring

/-- `L¹_I` is isometric to `ℓ¹(ℤ)`. -/
def toL1Equiv : BeurlingAlg q c₁ c₂ ≃ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 1 where
  toLinearEquiv := LinearEquiv.ofBijective toL1 ⟨toL1_injective, toL1_surjective⟩
  norm_map' := norm_toL1

instance : CompleteSpace (BeurlingAlg q c₁ c₂) :=
  (toL1Equiv (q := q) (c₁ := c₁) (c₂ := c₂)).toIsometryEquiv.completeSpace

/-- Evaluation of the Laurent series: the `q`-Mellin transform in the variable `z = q^s`. -/
def ev (z : ℂ) (f : BeurlingAlg q c₁ c₂) : ℂ := laurent q f.val z

lemma summable_ev {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) :
    Summable fun n => ‖f.val n * z ^ n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hq.out _ hz) f.summable

lemma BeurlingAlg.memL_left (f : BeurlingAlg q c₁ c₂) : MemL q 1 c₁ f.val := by
  rw [memL_one_iff hq.out]
  exact .of_nonneg_of_le (fun n => mul_nonneg (wt_pos hq.out _ n).le (norm_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) f.summable

lemma BeurlingAlg.memL_right (f : BeurlingAlg q c₁ c₂) : MemL q 1 c₂ f.val := by
  rw [memL_one_iff hq.out]
  exact .of_nonneg_of_le (fun n => mul_nonneg (wt_pos hq.out _ n).le (norm_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) f.summable

variable [hc : Fact (c₁ ≤ c₂)]

/-- The transform is injective on `L¹_I`. -/
lemma ev_injective {f g : BeurlingAlg q c₁ c₂} (h : ∀ z ∈ annulus q c₁ c₂, ev z f = ev z g) : f =
    g := by
  have hs : MemL q 1 c₁ (f - g).val := (f - g).memL_left
  have h1 : ∀ z ∈ annulus q c₁ c₂, laurent q (f - g).val z = 0 := fun z hz => by
    have h2 := h z hz
    unfold ev laurent at h2
    unfold laurent
    have h3 := mul_left_cancel₀ (q_sub_one_ne hq.out) h2
    have h4 : ∀ n : ℤ, (f - g).val n * z ^ n = f.val n * z ^ n - g.val n * z ^ n := fun n => by
      change (f.val n - g.val n) * z ^ n = _; ring
    simp_rw [h4]
    rw [(summable_ev hz f).of_norm.tsum_sub (summable_ev hz g).of_norm, h3, sub_self, mul_zero]
  have h5 : (f - g).val = 0 := mellin_injective hq.out hs fun ω _ => by
    unfold line
    rw [mellin_eq_laurent]
    exact h1 _ (cpow_mem_annulus hq.out ⟨by simp, by simpa using hc.out⟩)
  exact sub_eq_zero.1 (BeurlingAlg.ext h5)

instance : Mul (BeurlingAlg q c₁ c₂) :=
  ⟨fun f g => BeurlingAlg.mk (conv q f.val g.val) (wI_conv_le hq.out f.summable g.summable).2.1⟩

omit hc in
/-- The product of `BeurlingAlg` is Mellin convolution. -/
@[simp] lemma BeurlingAlg.val_mul (f g : BeurlingAlg q c₁ c₂) : (f * g).val = conv q f.val g.val :=
    rfl

omit hq hc in
lemma summable_e (k : ℤ) : Summable fun n => wI q c₁ c₂ n * ‖e q k n‖ :=
  summable_of_ne_finset_zero (s := {k}) fun n hn => by
    have : n ≠ k := by simpa using hn
    simp [e, this]

/-- The normalized delta sequence `e_k` as an element of `L¹_I`. -/
def eB (k : ℤ) : BeurlingAlg q c₁ c₂ := BeurlingAlg.mk (e q k) (summable_e k)

instance : One (BeurlingAlg q c₁ c₂) := ⟨eB 0⟩

omit hc in
/-- The identity element is `e₀`, (4.3). -/
@[simp] lemma BeurlingAlg.val_one : (1 : BeurlingAlg q c₁ c₂).val = e q 0 := rfl

omit hc in
lemma laurent_e (k : ℤ) (z : ℂ) : laurent q (e q k) z = z ^ k := by
  unfold laurent
  rw [tsum_eq_single k fun n hn => by simp [e, hn]]
  simp [e, ← mul_assoc, mul_inv_cancel₀ (q_sub_one_ne hq.out)]

omit hc in
lemma ev_eB (k : ℤ) (z : ℂ) : ev z (eB k : BeurlingAlg q c₁ c₂) = z ^ k := laurent_e k z

omit hc in
lemma ev_one (z : ℂ) : ev z (1 : BeurlingAlg q c₁ c₂) = 1 := by
  change ev z (eB 0 : BeurlingAlg q c₁ c₂) = 1
  rw [ev_eB, zpow_zero]

omit hc in
/-- Factorization (4.6) in the variable `z`. -/
lemma ev_mul {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (f g : BeurlingAlg q c₁ c₂) :
    ev z (f * g) = ev z f * ev z g :=
  laurent_conv (annulus_ne_zero hq.out hz) (summable_ev hz f) (summable_ev hz g)

omit hc in
lemma ev_add {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (f g : BeurlingAlg q c₁ c₂) :
    ev z (f + g) = ev z f + ev z g := by
  unfold ev laurent
  have h4 : ∀ n : ℤ, (f + g).val n * z ^ n = f.val n * z ^ n + g.val n * z ^ n := fun n => by
    change (f.val n + g.val n) * z ^ n = _; ring
  simp_rw [h4]
  rw [(summable_ev hz f).of_norm.tsum_add (summable_ev hz g).of_norm]; ring

omit hc in
lemma ev_smul (z a : ℂ) (f : BeurlingAlg q c₁ c₂) : ev z (a • f) = a * ev z f := by
  unfold ev laurent
  have h4 : ∀ n : ℤ, (a • f).val n * z ^ n = a * (f.val n * z ^ n) := fun n => by
    change (a * f.val n) * z ^ n = _; ring
  simp_rw [h4]
  rw [tsum_mul_left]; ring

omit hc in
lemma ev_zero (z : ℂ) : ev z (0 : BeurlingAlg q c₁ c₂) = 0 := by simp [ev, laurent]

/-- Commutative ring structure; as in the paper, every law is read off from the factorization
identity and the injectivity of the transform. -/
instance : CommRing (BeurlingAlg q c₁ c₂) :=
  { (inferInstance : AddCommGroup (BeurlingAlg q c₁ c₂)) with
    mul_assoc := fun f g k => ev_injective fun z hz => by simp only [ev_mul hz, mul_assoc]
    mul_comm := fun f g => ev_injective fun z hz => by simp only [ev_mul hz, mul_comm]
    one_mul := fun f => ev_injective fun z hz => by rw [ev_mul hz, ev_one, one_mul]
    mul_one := fun f => ev_injective fun z hz => by rw [ev_mul hz, ev_one, mul_one]
    left_distrib := fun f g k => ev_injective fun z hz => by
      simp only [ev_mul hz, ev_add hz, mul_add]
    right_distrib := fun f g k => ev_injective fun z hz => by
      simp only [ev_mul hz, ev_add hz, add_mul]
    zero_mul := fun f => ev_injective fun z hz => by rw [ev_mul hz, ev_zero, zero_mul]
    mul_zero := fun f => ev_injective fun z hz => by rw [ev_mul hz, ev_zero, mul_zero] }

omit hc in
/-- (4.5): `‖f ⋆ g‖_I ≤ ‖f‖_I ‖g‖_I`. -/
theorem BeurlingAlg.norm_mul_le' (f g : BeurlingAlg q c₁ c₂) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [BeurlingAlg.norm_def, BeurlingAlg.norm_def, BeurlingAlg.norm_def]
  exact (wI_conv_le hq.out f.summable g.summable).2.2

instance : NormedCommRing (BeurlingAlg q c₁ c₂) :=
  { (inferInstance : NormedAddCommGroup (BeurlingAlg q c₁ c₂)),
    (inferInstance : CommRing (BeurlingAlg q c₁ c₂)) with
    norm_mul_le := BeurlingAlg.norm_mul_le' }

instance : Algebra ℂ (BeurlingAlg q c₁ c₂) :=
  Algebra.ofModule
    (fun a f g => ev_injective fun z hz => by simp only [ev_mul hz, ev_smul]; ring)
    (fun a f g => ev_injective fun z hz => by simp only [ev_mul hz, ev_smul]; ring)

instance : NormedAlgebra ℂ (BeurlingAlg q c₁ c₂) :=
  { (inferInstance : Algebra ℂ (BeurlingAlg q c₁ c₂)) with
    norm_smul_le := fun a f => (norm_smul_le a f) }

/-- `‖e_k‖_I = w_I(k)`. -/
theorem norm_eB (k : ℤ) : ‖(eB k : BeurlingAlg q c₁ c₂)‖ = wI q c₁ c₂ k := by
  have h1 : 0 < q - 1 := by linarith [hq.out]
  rw [BeurlingAlg.norm_def, tsum_eq_single k fun n hn => by simp [eB, e, hn]]
  simp only [eB, BeurlingAlg.val_mk, e, if_true, norm_inv, norm_q_sub_one hq.out]
  field_simp

instance : NormOneClass (BeurlingAlg q c₁ c₂) := ⟨by
  change ‖(eB 0 : BeurlingAlg q c₁ c₂)‖ = 1
  rw [norm_eB, wI_zero]⟩

/-- `e_m ⋆ e_k = e_{m+k}`. -/
theorem eB_mul (m k : ℤ) : (eB m * eB k : BeurlingAlg q c₁ c₂) = eB (m + k) :=
  ev_injective fun z hz => by
    rw [ev_mul hz, ev_eB, ev_eB, ev_eB, zpow_add₀ (annulus_ne_zero hq.out hz)]

/-- `f = ∑ (q-1) f_n e_n` in `L¹_I`. -/
theorem hasSum_eB (f : BeurlingAlg q c₁ c₂) :
    HasSum (fun n => (((q : ℂ) - 1) * f.val n) • (eB n : BeurlingAlg q c₁ c₂)) f := by
  have h1 := (lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 1) (by simp) (toL1Equiv f)).mapL
    (toL1Equiv (q := q) (c₁ := c₁) (c₂ := c₂)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h2 : ∀ n, (toL1Equiv (q := q) (c₁ := c₁) (c₂ := c₂)).symm (lp.single 1 n (toL1Equiv f n)) =
      (((q : ℂ) - 1) * f.val n) • (eB n : BeurlingAlg q c₁ c₂) := fun n => by
    rw [LinearIsometryEquiv.symm_apply_eq]
    refine lp.ext (funext fun m => ?_)
    change _ = toL1 _ m
    rw [toL1_apply, lp.single_apply]
    change _ = _ * ((((q : ℂ) - 1) * f.val n) * e q n m)
    by_cases h : m = n
    · subst h
      simp only [Pi.single_eq_same, e, if_true]
      change toL1 f m = _
      rw [toL1_apply]
      have := q_sub_one_ne hq.out
      field_simp
    · simp [e, h]
  simpa [h2] using h1

/-- Evaluation at a point of the annulus as an algebra homomorphism. -/
def evHom (z : annulus q c₁ c₂) : BeurlingAlg q c₁ c₂ →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap
    { toFun := ev z.1
      map_add' := ev_add z.2
      map_smul' := fun a f => ev_smul z.1 a f }
    (ev_one z.1) (ev_mul z.2)

lemma evHom_apply (z : annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) : evHom z f = ev z.1 f := rfl

lemma norm_ev_le {z : ℂ} (hz : z ∈ annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) : ‖ev z f‖ ≤ ‖f‖ :=
  AlgHom.norm_apply_le_self (evHom ⟨z, hz⟩) f

/-- Evaluation as a continuous linear functional. -/
def evL (z : annulus q c₁ c₂) : BeurlingAlg q c₁ c₂ →L[ℂ] ℂ :=
  (evHom z).toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]; exact norm_ev_le z.2 f

lemma evHom_eq_evL (z : annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) : evHom z f = evL z f := rfl

lemma evL_apply (z : annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) : evL z f = ev z.1 f := rfl

omit hc in
lemma continuousOn_ev (f : BeurlingAlg q c₁ c₂) : ContinuousOn (fun z => ev z f)
    (annulus q c₁ c₂) :=
  (laurent_regularity hq.out f.memL_left f.memL_right).2.2.1

omit hq hc in
lemma isCompact_annulus : IsCompact (annulus q c₁ c₂) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := q ^ c₂)).subset fun z hz => ?_
    simpa using hz.2

omit hc in
/-- Every point of the annulus is `q^s` with `s` in the strip `S_I`. -/
lemma exists_strip {z : ℂ} (hz : z ∈ annulus q c₁ c₂) : ∃ s ∈ strip c₁ c₂, (q : ℂ) ^ s = z := by
  have hz0 := annulus_ne_zero hq.out hz
  have hl := Real.log_pos hq.out
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  refine ⟨Complex.log z / Real.log q, ?_, ?_⟩
  · have h1 : (Complex.log z / Real.log q).re = Real.log ‖z‖ / Real.log q := by
      rw [Complex.div_ofReal_re, Complex.log_re]
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    unfold strip
    rw [Set.mem_ofPred_eq, h1, le_div_iff₀ hl, div_le_iff₀ hl, ← Real.log_rpow hq0,
      ← Real.log_rpow hq0]
    exact ⟨Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hz.1, Real.log_le_log hz0' hz.2⟩
  · rw [cpow_q hq.out, mul_div_cancel₀ _ (log_ne hq.out), Complex.exp_log hz0]

end

end QMellin
