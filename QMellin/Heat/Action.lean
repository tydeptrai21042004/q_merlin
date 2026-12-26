/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Heat.Kernel
import QMellin.Convolution.Young

/-!
# The action of `ℓ¹(ℤ)` on `ℓ^p(ℤ)` by convolution

Convolution makes `ℓ^p(ℤ)` a module over the Banach algebra `L¹_0(q^ℤ)`. Under this action the
heat kernel acts as the exponential of the operator `𝓛_q`.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} [hq : Fact (1 < q)] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

lemma conv_mem (a : BeurlingAlg q 0 0) (v : lp (fun _ : ℤ => ℂ) p) :
    (∀ n, Summable fun m => ‖a.val m * v (n - m)‖) ∧ Memℓp (conv q a.val v) p ∧
    ∀ h : Memℓp (conv q a.val v) p, ‖(⟨conv q a.val v, h⟩ : lp (fun _ : ℤ => ℂ) p)‖ ≤
    ‖a‖ * ‖v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hv : MemL q p 0 v := (memL_zero_iff p v).2 (lp.memℓp v)
  have h1 := young hq.out le_rfl hp.out hp.out (by rw [inv_one]) 0 a.memL_left hv
  have hq1 : 0 < q - 1 := by linarith [hq.out]
  refine ⟨h1.1, (memL_zero_iff p _).1 h1.2.1, fun h => ?_⟩
  have h2 := h1.2.2
  have e1 : (⟨W q 0 (conv q a.val v), h1.2.1⟩ : lp (fun _ : ℤ => ℂ) p) = ⟨conv q a.val v, h⟩ :=
    lp.ext (W_zero _)
  have e2 : (⟨W q 0 v, hv⟩ : lp (fun _ : ℤ => ℂ) p) = v := lp.ext (W_zero _)
  have n1 := (nrm_eq_lp hq.out hp0 0 h1.2.1).trans
    (congrArg (fun w => (q - 1) ^ (1 / p.toReal) * ‖w‖) e1)
  have n2 := (nrm_eq_lp hq.out hp0 0 hv).trans
    (congrArg (fun w => (q - 1) ^ (1 / p.toReal) * ‖w‖) e2)
  have h4 : nrm q 1 0 a.val = ‖a‖ := ((beurlingAlg_diag hq.out 0).2.1 a).symm
  rw [n1, n2, h4, mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hq1 _)

/-- Convolution `ℓ¹ × ℓ^p → ℓ^p` as a bounded bilinear map. -/
def convAction (q : ℝ) [Fact (1 < q)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p →L[ℂ] lp (fun _ : ℤ => ℂ) p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun a v => (⟨conv q a.val v, (conv_mem a v).2.1⟩ : lp (fun _ : ℤ => ℂ) p))
      (fun a b v => lp.ext (funext fun n => by
        change conv q (a.val + b.val) v n = conv q a.val v n + conv q b.val v n
        unfold conv
        rw [← mul_add, ← ((conv_mem a v).1 n).of_norm.tsum_add ((conv_mem b v).1 n).of_norm]
        congr 1; exact tsum_congr fun m => add_mul _ _ _))
      (fun t a v => lp.ext (funext fun n => by
        change conv q (fun m => t * a.val m) v n = t * conv q a.val v n
        unfold conv
        simp_rw [mul_assoc t]
        rw [tsum_mul_left]; ring))
      (fun a v w => lp.ext (funext fun n => by
        change conv q a.val (⇑v + ⇑w) n = conv q a.val v n + conv q a.val w n
        unfold conv
        rw [← mul_add, ← ((conv_mem a v).1 n).of_norm.tsum_add ((conv_mem a w).1 n).of_norm]
        congr 1; exact tsum_congr fun m => mul_add _ _ _))
      (fun t a v => lp.ext (funext fun n => by
        change conv q a.val (fun m => t * v m) n = t * conv q a.val v n
        unfold conv
        simp_rw [mul_left_comm _ t]
        rw [tsum_mul_left]; ring)))
    1 (fun a v => by rw [one_mul]; exact (conv_mem a v).2.2 _)

lemma convAction_apply (a : BeurlingAlg q 0 0) (v : lp (fun _ : ℤ => ℂ) p) (n : ℤ) :
    convAction q p a v n = conv q a.val v n := rfl

lemma conv_e_left (k : ℤ) (v : ℤ → ℂ) (n : ℤ) : conv q (e q k) v n = v (n - k) := by
  unfold conv
  rw [tsum_eq_single k fun m hm => by simp [e, hm]]
  simp [e, ← mul_assoc, mul_inv_cancel₀ (q_sub_one_ne hq.out)]

lemma beurlingAlg_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L L' : BeurlingAlg q 0 0 →L[ℂ] E}
    (h : ∀ n, L (eB n) = L' (eB n)) : L = L' := by
  refine ContinuousLinearMap.ext fun a => ?_
  refine ((hasSum_eB a).mapL L).unique ?_
  convert (hasSum_eB a).mapL L' using 2 with n
  rw [map_smul, map_smul, h]

lemma convAction_mul (a b : BeurlingAlg q 0 0) (v : lp (fun _ : ℤ => ℂ) p) :
    convAction q p (a * b) v = convAction q p a (convAction q p b v) := by
  -- first for delta sequences, then by linearity and continuity
  have h0 : ∀ m n : ℤ, convAction q p (eB m * eB n) v =
      convAction q p (eB m) (convAction q p (eB n) v) := fun m n => by
    refine lp.ext (funext fun k => ?_)
    rw [eB_mul, convAction_apply, convAction_apply]
    change conv q (e q (m + n)) v k = conv q (e q m) (convAction q p (eB n) v) k
    rw [conv_e_left, conv_e_left, convAction_apply]
    change _ = conv q (e q n) v (k - m)
    rw [conv_e_left, sub_sub]
  have h1 : ∀ (m : ℤ) (b : BeurlingAlg q 0 0), convAction q p (eB m * b) v =
      convAction q p (eB m) (convAction q p b v) :=
    fun m b => by
      let L : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p :=
        ((convAction q p).flip v).comp (ContinuousLinearMap.mul ℂ (BeurlingAlg q 0 0) (eB m))
      let L' : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p :=
          (convAction q p (eB m)).comp ((convAction q p).flip v)
      have : L = L' := beurlingAlg_clm_ext fun n => h0 m n
      exact congrArg (fun T : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p => T b) this
  let L : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p :=
    ((convAction q p).flip v).comp ((ContinuousLinearMap.mul ℂ (BeurlingAlg q 0 0)).flip b)
  let L' : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p :=
      (convAction q p).flip (convAction q p b v)
  have : L = L' := beurlingAlg_clm_ext fun m => h1 m b
  exact congrArg (fun T : BeurlingAlg q 0 0 →L[ℂ] lp (fun _ : ℤ => ℂ) p => T a) this

lemma convAction_one (v : lp (fun _ : ℤ => ℂ) p) : convAction q p 1 v = v := by
  refine lp.ext (funext fun n => ?_)
  rw [convAction_apply]
  change conv q (e q 0) v n = v n
  rw [conv_e_left, sub_zero]

/-- Every complex Banach algebra is a rational one (needed for the exponential). -/
@[reducible] def ratAlg (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℂ A

attribute [local instance] ratAlg

/-- The action as an algebra homomorphism. -/
def convActionHom (q : ℝ) [Fact (1 < q)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BeurlingAlg q 0 0 →ₐ[ℂ] (lp (fun _ : ℤ => ℂ) p →L[ℂ] lp (fun _ : ℤ => ℂ) p) :=
  AlgHom.ofLinearMap (convAction q p).toLinearMap (ContinuousLinearMap.ext fun v =>
      convAction_one v)
    fun a b => ContinuousLinearMap.ext fun v => convAction_mul a b v

lemma convActionHom_apply (a : BeurlingAlg q 0 0) : convActionHom q p a = convAction q p a := rfl

lemma convAction_exp (a : BeurlingAlg q 0 0) : convAction q p (NormedSpace.exp a) =
    NormedSpace.exp (convAction q p a) :=
  NormedSpace.map_exp (convActionHom q p) (convAction q p).continuous a

lemma ev_exp {z : ℂ} (hz : z ∈ annulus q 0 0) (a : BeurlingAlg q 0 0) :
    ev z (NormedSpace.exp a) = cexp (ev z a) := by
  have := NormedSpace.map_exp (evHom ⟨z, hz⟩) (evL ⟨z, hz⟩).continuous a
  rw [← Complex.exp_eq_exp_ℂ] at this
  exact this

/-- `W_c 𝓛_q W_{-c}` is convolution by this element of `ℓ¹`. -/
def eulerKernel (q c : ℝ) [Fact (1 < q)] : BeurlingAlg q 0 0 :=
  ((Real.log q : ℂ) ^ 2)⁻¹ • ((wt q c (-1) : ℂ) • eB (-1) - (2 : ℂ) • eB 0 + (wt q c 1 : ℂ) • eB 1)

lemma ev_eulerKernel (c : ℝ) {z : ℂ} (hz : z ∈ annulus q 0 0) : ev z (eulerKernel q c) =
    heatSymbolZ q ((q ^ c : ℝ) * z) := by
  have hE : ∀ F : BeurlingAlg q 0 0, ev z F = evHom ⟨z, hz⟩ F := fun F => rfl
  have h1 : ∀ n, evHom ⟨z, hz⟩ (eB n : BeurlingAlg q 0 0) = z ^ n := fun n => ev_eB n z
  rw [hE, eulerKernel]
  simp only [map_smul, map_add, map_sub, h1, smul_eq_mul]
  rw [wt_eq_zpow hq.out, wt_eq_zpow hq.out, heatSymbolZ, mul_inv]
  push_cast
  simp only [zpow_neg_one, zpow_one, zpow_zero]
  ring

lemma laurent_W (c : ℝ) (f : ℤ → ℂ) (z : ℂ) :
    laurent q (W q c f) z = laurent q f ((q ^ c : ℝ) * z) := by
  unfold laurent W
  congr 1
  refine tsum_congr fun n => ?_
  rw [mul_zpow, wt_eq_zpow hq.out]; push_cast; ring

/-- A sequence of `L¹_c` transported to `ℓ¹` by `W_c`. -/
def toBeurling (c : ℝ) (f : ℤ → ℂ) (hf : MemL q 1 c f) : BeurlingAlg q 0 0 :=
  BeurlingAlg.mk (W q c f) (by
    refine ((memL_one_iff hq.out c f).1 hf).congr fun n => ?_
    simp [wI, norm_W hq.out])

lemma toBeurling_heatKernel {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    toBeurling c (heatKernel q τ) (nrm_heatKernel hq.out hτ c).1 =
    NormedSpace.exp ((τ : ℂ) • eulerKernel q c) :=
  ev_injective fun z hz => by
    have hz0 := annulus_ne_zero hq.out hz
    have hr : ((q ^ c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith [hq.out]) c).ne'
    rw [ev_exp hz, ev_smul, ev_eulerKernel c hz]
    change laurent q (W q c (heatKernel q τ)) z = _
    rw [laurent_W, laurent_heatKernel hq.out _ (mul_ne_zero hr hz0)]

lemma toBeurling_heatKernelInv {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    toBeurling c (heatKernelInv q τ) (nrm_heatKernelInv hq.out hτ c).1 =
    NormedSpace.exp (-((τ : ℂ) • eulerKernel q c)) :=
  ev_injective fun z hz => by
    have hz0 := annulus_ne_zero hq.out hz
    have hr : ((q ^ c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith [hq.out]) c).ne'
    rw [ev_exp hz, ← neg_one_smul ℂ, ev_smul, ev_smul, ev_eulerKernel c hz, neg_one_mul]
    change laurent q (W q c (heatKernelInv q τ)) z = _
    rw [laurent_W, laurent_heatKernelInv hq.out _ (mul_ne_zero hr hz0)]

lemma convAction_toBeurling (c : ℝ) {f : ℤ → ℂ} (hf : MemL q 1 c f) {u : ℤ → ℂ}
    (hu : MemL q p c u) :
    (convAction q p (toBeurling c f hf) ⟨W q c u, hu⟩ : ℤ → ℂ) = W q c (conv q f u) :=
  (W_conv hq.out c f u).symm

lemma convAction_eulerKernel (c : ℝ) {u : ℤ → ℂ} (hu : MemL q p c u) :
    (convAction q p (eulerKernel q c) ⟨W q c u, hu⟩ : ℤ → ℂ) = W q c (Lq q u) := by
  funext n
  have h1 : ∀ k, convAction q p (eB k) ⟨W q c u, hu⟩ n = W q c u (n - k) := fun k =>
    conv_e_left k (W q c u) n
  have h2 : convAction q p (eulerKernel q c) ⟨W q c u, hu⟩ n = ((Real.log q : ℂ) ^ 2)⁻¹ *
      ((wt q c (-1) : ℂ) * convAction q p (eB (-1)) ⟨W q c u, hu⟩ n - 2 *
          convAction q p (eB 0) ⟨W q c u, hu⟩ n +
        (wt q c 1 : ℂ) * convAction q p (eB 1) ⟨W q c u, hu⟩ n) := by
    unfold eulerKernel
    simp only [map_smul, map_add, map_sub]
    rfl
  rw [h2, h1, h1, h1]
  unfold W Lq
  have e1 : (wt q c (-1) : ℂ) * wt q c (n + 1) = wt q c n := by
    rw [← Complex.ofReal_mul, ← wt_add hq.out]; congr 2; ring
  have e2 : (wt q c 1 : ℂ) * wt q c (n - 1) = wt q c n := by
    rw [← Complex.ofReal_mul, ← wt_add hq.out]; congr 2; ring
  rw [sub_neg_eq_add, sub_zero]
  linear_combination ((Real.log q : ℂ) ^ 2)⁻¹ * u (n + 1) * e1 + ((Real.log q : ℂ) ^ 2)⁻¹ *
      u (n - 1) * e2

lemma exp_mul_exp_neg {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

lemma hasDerivAt_exp_real {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A)
    (τ : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • a))
      (NormedSpace.exp ((τ : ℂ) • a) * a) τ := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) a (τ : ℂ)).scomp τ Complex.ofRealCLM.hasDerivAt
  exact h1.congr_deriv (by simp)

/-- Product rule for `t ↦ Φ(t) u(t)` with complex-linear `Φ(t)` and a real variable `t`. -/
lemma hasDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : ℝ → E →L[ℂ] E}
    {Φ' : E →L[ℂ] E} {u : ℝ → E} {u' : E} {s : Set ℝ} {τ : ℝ} (h1 : HasDerivWithinAt Φ Φ' s τ)
    (h2 : HasDerivWithinAt u u' s τ) :
    HasDerivWithinAt (fun t => Φ t (u t)) (Φ' (u τ) + Φ τ u') s τ := by
  have h3 := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ h1
  exact h3.clm_apply h2

end

end QMellin
