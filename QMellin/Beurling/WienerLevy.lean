/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.Algebra
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# The Wiener–Lévy theorem in the variable `z`

The paper integrates the resolvent over a contour around the spectrum. Mathlib does not provide
such contours for arbitrary compact sets. The same statement is proved here by D. J. Newman's
argument: approximate `f` by a Laurent polynomial `p` and sum the Taylor series
`∑ F⁽ⁿ⁾(p)/n! ⋆ (f - p)ⁿ` in the Banach algebra.
-/

open Complex Finset Metric
open scoped ENNReal Real

noncomputable section

namespace QMellin

/-! ### Laurent coefficients of a function holomorphic near an annulus -/

/-- Laurent coefficient `(2πi)⁻¹ ∮_{|z|=ρ} z^{-n-1} H(z) dz`. -/
def laurentCoeff (H : ℂ → ℂ) (ρ : ℝ) (n : ℤ) : ℂ := (2 * π * I)⁻¹ * ∮ z in C(0, ρ),
    z ^ (-n - 1) * H z

/-- The open annulus `r₁ < |z| < r₂`. -/
def openAnn (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

lemma isOpen_openAnn (r₁ r₂ : ℝ) : IsOpen (openAnn r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma laurentCoeff_indep {H : ℂ → ℂ} {r₁ r₂ ρ₁ ρ₂ : ℝ} (h0 : 0 < r₁) (h1 : r₁ < ρ₁) (h12 : ρ₁ ≤ ρ₂)
    (h2 : ρ₂ < r₂) (hH : DifferentiableOn ℂ H (openAnn r₁ r₂)) (n : ℤ) :
    laurentCoeff H ρ₂ n = laurentCoeff H ρ₁ n := by
  have hd : DifferentiableOn ℂ (fun z => z ^ (-n - 1) * H z) (openAnn r₁ r₂) := by
    refine DifferentiableOn.mul (fun z hz => ?_) hH
    have : z ≠ 0 := norm_pos_iff.1 (h0.trans hz.1)
    exact (differentiableAt_zpow.2 (Or.inl this)).differentiableWithinAt
  unfold laurentCoeff
  congr 1
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (h0.trans h1) h12
    Set.countable_empty (hd.continuousOn.mono fun z hz => ?_) fun z hz => ?_
  · simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨h1.trans_le hz.2, hz.1.trans_lt h2⟩
  · simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le,
      Set.mem_empty_iff_false, not_false_iff, and_true] at hz
    exact hd.differentiableAt ((isOpen_openAnn r₁ r₂).mem_nhds ⟨h1.trans hz.2, hz.1.trans h2⟩)

lemma norm_laurentCoeff_le {H : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : ∀ z, ‖z‖ = ρ → ‖H z‖ ≤ M)
    (n : ℤ) :
    ‖laurentCoeff H ρ n‖ ≤ M * ρ ^ (-n) := by
  have h1 : ‖∮ z in C(0, ρ), z ^ (-n - 1) * H z‖ ≤ 2 * π * ρ * (ρ ^ (-n - 1) * M) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_mul, norm_zpow, hz']
    exact mul_le_mul_of_nonneg_left (hM z hz') (zpow_nonneg hρ.le _)
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp
  unfold laurentCoeff
  rw [norm_mul, h2]
  calc _ ≤ (2 * π)⁻¹ * (2 * π * ρ * (ρ ^ (-n - 1) * M)) := by gcongr
    _ = M * (ρ * ρ ^ (-n - 1)) := by have := Real.pi_pos; field_simp
    _ = _ := by rw [← zpow_one_add₀ hρ.ne']; congr 2; ring

lemma laurentCoeff_hasSum {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hH : ContinuousOn H (sphere 0 ρ))
    (hs : Summable fun n => ‖laurentCoeff H ρ n * (ρ : ℂ) ^ n‖) {z : ℂ} (hz : ‖z‖ = ρ) :
    HasSum (fun n => laurentCoeff H ρ n * z ^ n) (H z) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hf1 : ∀ x : AddCircle (2 * π), ‖fourier 1 x‖ = 1 := norm_fourier_apply 1
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hsph : ∀ x : AddCircle (2 * π), (ρ : ℂ) * fourier 1 x ∈ sphere (0 : ℂ) ρ := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hf1, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      mul_one]
  let g : C(AddCircle (2 * π), ℂ) := ⟨fun x => H (ρ * fourier 1 x),
    hH.comp_continuous (continuous_const.mul (fourier 1).continuous) hsph⟩
  have hfr : ∀ (n : ℤ) (θ : ℝ), fourier n (θ : AddCircle (2 * π)) =
      cexp (θ * I) ^ n := fun n θ => by
    rw [fourier_coe_apply, ← Complex.exp_int_mul]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hco : ∀ n, fourierCoeff g n = laurentCoeff H ρ n * (ρ : ℂ) ^ n := fun n => by
    rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add]
    have h1 : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ •
        ((circleMap 0 ρ θ) ^ (-n - 1) * H (circleMap 0 ρ θ)) =
        (I * (ρ : ℂ) ^ (-n)) * (fourier (-n) (θ : AddCircle (2 * π)) • g θ) := fun θ => by
      have hc : circleMap 0 ρ θ = ρ * cexp (θ * I) := by simp [circleMap]
      have he : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
      have hg : g (θ : AddCircle (2 * π)) = H (ρ * cexp (θ * I)) := by
        change H (ρ * fourier 1 (θ : AddCircle (2 * π))) = _
        rw [hfr, zpow_one]
      rw [deriv_circleMap, hc, hg, hfr, smul_eq_mul, smul_eq_mul,
          zpow_sub_one₀ (mul_ne_zero hρ' he),
        mul_zpow]
      field_simp
    unfold laurentCoeff circleIntegral
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, Complex.real_smul]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (ρ : ℂ) ^ (-n) * (ρ : ℂ) ^ n = 1 := by rw [← zpow_add₀ hρ']; simp
    set J := ∫ θ in (0 : ℝ)..2 * π, fourier (-n) (θ : AddCircle (2 * π)) • g θ
    push_cast
    calc _ = (1 / (2 * π)) * J * 1 := by ring
      _ = (1 / (2 * π)) * J * ((ρ : ℂ) ^ (-n) * (ρ : ℂ) ^ n) := by rw [h2]
      _ = _ := by field_simp
  have hsum : Summable (fourierCoeff g) := by
    refine .of_norm ?_
    simp_rw [hco]; exact hs
  -- the angle of `z`
  let θ : ℝ := arg z
  have hzθ : z = ρ * cexp (θ * I) := by rw [← hz]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have h3 := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * π))
  have h4 : g (θ : AddCircle (2 * π)) = H z := by
    change H (ρ * fourier 1 (θ : AddCircle (2 * π))) = _
    rw [hfr, zpow_one, ← hzθ]
  rw [h4] at h3
  convert h3 using 2 with n
  rw [hco, hfr, smul_eq_mul, hzθ, mul_zpow]
  ring

section
variable {q c₁ c₂ : ℝ} [hq : Fact (1 < q)] [hc : Fact (c₁ ≤ c₂)]

/-- A function holomorphic on a neighbourhood of the annulus belongs to `L¹_I`, with a norm bound
that
is linear in its supremum. -/
lemma exists_beurlingAlg_of_holo {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h1 : r₁ < q ^ c₁) (h2 : q ^ c₂ < r₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ H (openAnn r₁ r₂) →
      (∀ z ∈ openAnn r₁ r₂, ‖H z‖ ≤ M) →
      ∃ g : BeurlingAlg q c₁ c₂, (∀ z ∈ annulus q c₁ c₂, ev z g = H z) ∧ ‖g‖ ≤ C * M := by
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  have hq1 : 0 < q - 1 := by linarith [hq.out]
  have hp1 : 0 < q ^ c₁ := Real.rpow_pos_of_pos hq0 _
  have hp2 : 0 < q ^ c₂ := Real.rpow_pos_of_pos hq0 _
  have h12 : q ^ c₁ ≤ q ^ c₂ := Real.rpow_le_rpow_of_exponent_le hq.out.le hc.out
  obtain ⟨ρ₁, hρ1, hρ1'⟩ := exists_between h1
  obtain ⟨ρ₂, hρ2, hρ2'⟩ := exists_between h2
  have hρ10 : 0 < ρ₁ := h0.trans hρ1
  have hρ20 : 0 < ρ₂ := hp2.trans hρ2
  set t : ℝ := max (ρ₁ / q ^ c₁) (q ^ c₂ / ρ₂) with ht
  have ht0 : 0 < t := lt_max_of_lt_left (by positivity)
  have ht1 : t < 1 := max_lt ((div_lt_one hp1).2 hρ1') ((div_lt_one hρ20).2 hρ2)
  have hts : Summable fun n : ℤ => t ^ n.natAbs := by
    refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩ <;>
      simpa using summable_geometric_of_lt_one ht0.le ht1
  refine ⟨(q - 1) * ((q - 1)⁻¹ * ∑' n : ℤ, t ^ n.natAbs), by positivity, fun H M hH hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (((ρ₁ : ℝ) : ℂ)) (by
    unfold openAnn
    rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hρ10.le]
    exact ⟨hρ1, by linarith⟩))
  have hin : ∀ ρ, ρ₁ ≤ ρ → ρ ≤ ρ₂ → ∀ z : ℂ, ‖z‖ = ρ → z ∈ openAnn r₁ r₂ := fun ρ a b z hz => by
    change r₁ < ‖z‖ ∧ ‖z‖ < r₂; rw [hz]; constructor <;> linarith
  set a : ℤ → ℂ := laurentCoeff H ρ₁ with ha
  have hindep : ∀ ρ, ρ₁ ≤ ρ → ρ ≤ ρ₂ → ∀ n, laurentCoeff H ρ n = a n := fun ρ h3 h4 n =>
    laurentCoeff_indep h0 hρ1 h3 (by linarith) hH n
  have hwb : ∀ n, wI q c₁ c₂ n * ‖a n‖ ≤ M * t ^ n.natAbs := fun n => by
    rcases le_total 0 n with hn | hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [(wI_eq_wt hq.out hc.out _).1 hn, wt_eq_zpow hq.out, ← hindep ρ₂ (by linarith) le_rfl]
      have h5 := norm_laurentCoeff_le hρ20 (fun z hz => hM z (hin ρ₂ (by linarith) le_rfl z hz))
          (m : ℤ)
      rw [zpow_neg, zpow_natCast] at h5
      rw [zpow_natCast, Int.natAbs_natCast]
      calc _ ≤ (q ^ c₂) ^ m * (M * (ρ₂ ^ m)⁻¹) := by gcongr
        _ = M * (q ^ c₂ / ρ₂) ^ m := by rw [div_pow]; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      rw [(wI_eq_wt hq.out hc.out _).2 hn, wt_eq_zpow hq.out]
      have h5 := norm_laurentCoeff_le hρ10 (fun z hz => hM z (hin ρ₁ le_rfl (by linarith) z hz))
          (-(m : ℤ))
      rw [neg_neg, zpow_natCast] at h5
      rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      calc _ ≤ ((q ^ c₁) ^ m)⁻¹ * (M * ρ₁ ^ m) := by gcongr
        _ = M * (ρ₁ / q ^ c₁) ^ m := by rw [div_pow]; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
  have hsa : Summable fun n => wI q c₁ c₂ n * ‖a n‖ :=
    .of_nonneg_of_le (fun n => mul_nonneg (wI_pos hq.out _ _ n).le (norm_nonneg _)) hwb
      (hts.mul_left M)
  have hq1' := q_sub_one_ne hq.out
  have hn1 : ∀ n, wI q c₁ c₂ n * ‖((q : ℂ) - 1)⁻¹ * a n‖ = (q - 1)⁻¹ * (wI q c₁ c₂ n * ‖a n‖) :=
    fun n => by rw [norm_mul, norm_inv, norm_q_sub_one hq.out]; ring
  let g : BeurlingAlg q c₁ c₂ := BeurlingAlg.mk (fun n => ((q : ℂ) - 1)⁻¹ * a n) (by
    simp_rw [hn1]; exact hsa.mul_left _)
  refine ⟨g, fun z hz => ?_, ?_⟩
  · have hz1 : ρ₁ ≤ ‖z‖ := hρ1'.le.trans hz.1
    have hz2 : ‖z‖ ≤ ρ₂ := hz.2.trans hρ2.le
    have hz0 : 0 < ‖z‖ := hρ10.trans_le hz1
    have h6 : HasSum (fun n => a n * z ^ n) (H z) := by
      have h7 := laurentCoeff_hasSum (H := H) hz0
        (hH.continuousOn.mono fun w hw => hin ‖z‖ hz1 hz2 w (by simpa using hw)) ?_ (rfl : ‖z‖ =
            ‖z‖)
      · simpa only [hindep _ hz1 hz2] using h7
      · simp_rw [hindep _ hz1 hz2]
        refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsa
        rw [norm_mul, norm_zpow, Complex.norm_real, norm_norm, ← norm_zpow, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_zpow_le_wI hq.out hz n) (norm_nonneg _)
    unfold ev laurent
    simp only [g, BeurlingAlg.val_mk]
    simp_rw [mul_assoc]
    rw [tsum_mul_left, h6.tsum_eq, mul_inv_cancel_left₀ hq1']
  · rw [BeurlingAlg.norm_def]
    simp only [g, BeurlingAlg.val_mk]
    simp_rw [hn1]
    rw [tsum_mul_left]
    calc _ ≤ (q - 1) * ((q - 1)⁻¹ * ∑' n : ℤ, M * t ^ n.natAbs) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hsa.tsum_le_tsum hwb (hts.mul_left M)) (by positivity)) hq1.le
      _ = _ := by rw [tsum_mul_left]; ring

/-- A neighbourhood of the closed annulus contains a larger open annulus. -/
lemma exists_openAnn {V : Set ℂ} (hV : IsOpen V) (hsub : annulus q c₁ c₂ ⊆ V) :
    ∃ r₁ r₂, 0 < r₁ ∧ r₁ < q ^ c₁ ∧ q ^ c₂ < r₂ ∧ openAnn r₁ r₂ ⊆ V := by
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  have hp1 : 0 < q ^ c₁ := Real.rpow_pos_of_pos hq0 _
  have hp2 : 0 < q ^ c₂ := Real.rpow_pos_of_pos hq0 _
  have h12 : q ^ c₁ ≤ q ^ c₂ := Real.rpow_le_rpow_of_exponent_le hq.out.le hc.out
  obtain ⟨δ, hδ, hδV⟩ := isCompact_annulus.exists_cthickening_subset_open hV hsub
  refine ⟨max (q ^ c₁ - δ) (q ^ c₁ / 2), q ^ c₂ + δ, lt_max_of_lt_right (by positivity),
    max_lt (by linarith) (by linarith), by linarith, fun z hz => hδV ?_⟩
  have hz1 : q ^ c₁ - δ < ‖z‖ := (le_max_left _ _).trans_lt hz.1
  have hz2 : ‖z‖ < q ^ c₂ + δ := hz.2
  have hz0 : 0 < ‖z‖ := lt_trans (by positivity) ((le_max_right _ _).trans_lt hz.1)
  have hz0' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  -- radial projection
  have proj : ∀ r : ℝ, 0 < r → q ^ c₁ ≤ r → r ≤ q ^ c₂ → |‖z‖ - r| ≤ δ →
      z ∈ cthickening δ (annulus q c₁ c₂) := fun r hr h3 h4 h5 => by
    refine mem_cthickening_of_dist_le z ((r / ‖z‖ : ℝ) * z) δ _ ?_ ?_
    · have : ‖((r / ‖z‖ : ℝ) : ℂ) * z‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
      exact ⟨by rw [this]; exact h3, by rw [this]; exact h4⟩
    · rw [dist_eq_norm]
      have : z - ((r / ‖z‖ : ℝ) : ℂ) * z = (((‖z‖ - r) / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast; field_simp
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz0,
        div_mul_cancel₀ _ hz0.ne']
      exact h5
  rcases lt_or_ge ‖z‖ (q ^ c₁) with h | h
  · exact proj _ hp1 le_rfl h12 (by rw [abs_le]; constructor <;> linarith)
  · rcases lt_or_ge (q ^ c₂) ‖z‖ with h' | h'
    · exact proj _ hp2 h12 le_rfl (by rw [abs_le]; constructor <;> linarith)
    · exact self_subset_cthickening _ ⟨h, h'⟩

set_option maxHeartbeats 1600000 in
/-- Wiener–Lévy, in the variable `z`. -/
theorem wienerLevy_annulus (f : BeurlingAlg q c₁ c₂) {U : Set ℂ} (hU : IsOpen U)
    (hK : (fun z => ev z f) '' annulus q c₁ c₂ ⊆ U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    ∃ g : BeurlingAlg q c₁ c₂, ∀ z ∈ annulus q c₁ c₂, ev z g = F (ev z f) := by
  classical
  set Kf := (fun z => ev z f) '' annulus q c₁ c₂ with hKf
  have hKc : IsCompact Kf := isCompact_annulus.image_of_continuousOn (continuousOn_ev f)
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hK
  set r := δ / 4 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨M, hM⟩ := hKc.cthickening (r := δ) |>.exists_bound_of_continuousOn
    (hF.continuousOn.mono hδU)
  -- a Laurent polynomial close to `f`
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ‖f - ∑ n ∈ s, (((q : ℂ) - 1) * f.val n) •
      (eB n : BeurlingAlg q c₁ c₂)‖ < r := by
    have h1 := (hasSum_eB f).eventually (Metric.ball_mem_nhds f hr0)
    obtain ⟨s, hs⟩ := h1.exists
    refine ⟨s, ?_⟩
    rw [← dist_eq_norm, dist_comm]; exact hs
  set p : BeurlingAlg q c₁ c₂ := ∑ n ∈ s, (((q : ℂ) - 1) * f.val n) •
      (eB n : BeurlingAlg q c₁ c₂) with hp
  let P : ℂ → ℂ := fun z => ∑ n ∈ s, (((q : ℂ) - 1) * f.val n) * z ^ n
  have hPp : ∀ z ∈ annulus q c₁ c₂, ev z p = P z := fun z hz => by
    rw [← evL_apply ⟨z, hz⟩, hp, map_sum]
    exact sum_congr rfl fun n _ => by rw [map_smul, evL_apply, ev_eB]; rfl
  have hPd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ P z := fun z hz =>
    DifferentiableAt.fun_sum fun n _ => (differentiableAt_zpow.2 (Or.inl hz)).const_mul _
  have hclose : ∀ z ∈ annulus q c₁ c₂, ‖ev z f - P z‖ < r := fun z hz => by
    rw [← hPp z hz]
    have : ev z f - ev z p = ev z (f - p) := by
      rw [← evL_apply ⟨z, hz⟩, ← evL_apply ⟨z, hz⟩, ← evL_apply ⟨z, hz⟩, map_sub]
    rw [this]; exact (norm_ev_le hz _).trans_lt hs
  -- a larger annulus mapped near `K_f`
  have hVo : IsOpen ({0}ᶜ ∩ P ⁻¹' thickening r Kf) := by
    refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) isOpen_compl_singleton
      isOpen_thickening
    exact (hPd z hz).continuousAt.continuousWithinAt
  obtain ⟨r₁, r₂, h0, h1, h2, hsub⟩ := exists_openAnn (q := q) (c₁ := c₁) (c₂ := c₂) hVo
    fun z hz => ⟨annulus_ne_zero hq.out hz, mem_thickening_iff.2
      ⟨ev z f, ⟨z, hz, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hclose z hz⟩⟩
  obtain ⟨C, hC0, hC⟩ := exists_beurlingAlg_of_holo (q := q) (c₁ := c₁) (c₂ := c₂) h0 h1 h2
  have hball : ∀ z ∈ openAnn r₁ r₂, closedBall (P z) (2 * r) ⊆ cthickening δ Kf := fun z hz w
      hw => by
    obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 (hsub hz).2
    refine mem_cthickening_of_dist_le w k δ _ hk ?_
    have h3 : dist w (P z) ≤ 2 * r := hw
    linarith [dist_triangle w (P z) k]
  have hana : AnalyticOnNhd ℂ F U := hF.analyticOnNhd hU
  -- the Taylor coefficients along `P`
  have hH : ∀ n : ℕ, ∃ G : BeurlingAlg q c₁ c₂,
      (∀ z ∈ annulus q c₁ c₂, ev z G = (n.factorial : ℂ)⁻¹ * iteratedDeriv n F (P z)) ∧
      ‖G‖ ≤ C * (M / (2 * r) ^ n) := fun n => by
    refine hC (fun z => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F (P z)) _ ?_ fun z hz => ?_
    · refine DifferentiableOn.const_mul (fun z hz => ?_) _
      have hz0 : z ≠ 0 := (hsub hz).1
      have hPU : P z ∈ U := hδU (hball z hz (mem_closedBall_self (by positivity)))
      have h3 : DifferentiableAt ℂ (iteratedDeriv n F) (P z) := by
        rw [iteratedDeriv_eq_iterate]
        exact (hana.iterated_deriv n _ hPU).differentiableAt
      exact (h3.comp z (hPd z hz0)).differentiableWithinAt
    · have hb := hball z hz
      have h3 : DiffContOnCl ℂ F (ball (P z) (2 * r)) :=
        (hF.mono (by
          rw [closure_ball _ (by positivity)]; exact hb.trans hδU)).diffContOnCl
      have h4 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) h3
        fun w hw => hM w (hb (sphere_subset_closedBall hw))
      have h5 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * M / (2 * r) ^ n) := by gcongr
        _ = _ := by field_simp
  choose G hG1 hG2 using hH
  have hsumm : Summable fun n => G n * (f - p) ^ n := by
    have h3 : Summable fun n : ℕ => C * M * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine .of_norm_bounded h3 fun n => ?_
    calc ‖G n * (f - p) ^ n‖ ≤ ‖G n‖ * ‖f - p‖ ^ n :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
      _ ≤ (C * (M / (2 * r) ^ n)) * r ^ n := by
          refine mul_le_mul (hG2 n) (pow_le_pow_left₀ (norm_nonneg _) hs.le n) (by positivity) ?_
          exact (norm_nonneg _).trans (hG2 n)
      _ = _ := by
          have e1 : (2 * r) ^ n = 2 ^ n * r ^ n := mul_pow 2 r n
          have e2 : r ^ n ≠ 0 := (pow_pos hr0 n).ne'
          rw [e1, one_div, inv_pow]
          generalize r ^ n = R at e2 ⊢
          field_simp
  refine ⟨∑' n, G n * (f - p) ^ n, fun z hz => ?_⟩
  have h3 := hsumm.hasSum.mapL (evL ⟨z, hz⟩)
  have hzo : z ∈ openAnn r₁ r₂ := ⟨h1.trans_le hz.1, hz.2.trans_lt h2⟩
  have h4 := Complex.hasSum_taylorSeries_on_ball (f := F) (c := P z) (r := 2 * r)
    (hF.mono (ball_subset_closedBall.trans ((hball z hzo).trans hδU))) (z := ev z f)
    (by rw [mem_ball, dist_eq_norm]; linarith [hclose z hz])
  have h5 : (fun n : ℕ => evL ⟨z, hz⟩ (G n * (f - p) ^ n)) = fun n : ℕ =>
      (n.factorial : ℂ)⁻¹ • (ev z f - P z) ^ n • iteratedDeriv n F (P z) := by
    funext n
    change evHom ⟨z, hz⟩ (G n * (f - p) ^ n) = _
    rw [map_mul, map_pow, map_sub, evHom_apply, evHom_apply, evHom_apply, hG1 n z hz, hPp z hz,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [← h5] at h4
  exact h3.unique h4

end

end QMellin
