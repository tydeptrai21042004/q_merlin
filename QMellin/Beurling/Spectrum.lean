/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.WienerLevy

/-!
# Gelfand spectrum, Wiener and Wiener–Lévy theorems

Theorem 4.3 and Corollaries 4.4 and 4.5 of the paper.

## Main results

* `gelfandHomeo`: the character space of `L¹_I(q^ℤ)` is homeomorphic to a closed annulus.
* `gelfand_eq_mellin`: the Gelfand transform is the `q`-Mellin transform.
* `wiener`: invertibility criterion.
* `spectrum_eq`: the spectrum of `f` is `M_q f(S_I)`.
* `wienerLevy`: holomorphic functions act on the algebra.
-/

open Complex Finset WeakDual
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q c₁ c₂ : ℝ} [hq : Fact (1 < q)] [hc : Fact (c₁ ≤ c₂)]

/-- The character `χ_z(f) = (q-1) ∑ f_n z^n`, (4.12). -/
def chi (z : annulus q c₁ c₂) : characterSpace ℂ (BeurlingAlg q c₁ c₂) :=
  CharacterSpace.equivAlgHom.symm (evHom z)

lemma chi_apply (z : annulus q c₁ c₂) (f : BeurlingAlg q c₁ c₂) : chi z f = ev z.1 f := rfl

lemma chi_injective : Function.Injective (chi : annulus q c₁ c₂ → _) := fun z w h => by
  have h1 := congrArg (fun φ : characterSpace ℂ (BeurlingAlg q c₁ c₂) => φ (eB 1)) h
  simp only [chi_apply, ev_eB, zpow_one] at h1
  exact Subtype.ext h1

lemma chi_surjective : Function.Surjective (chi : annulus q c₁ c₂ → _) := fun φ => by
  have hle : ∀ f : BeurlingAlg q c₁ c₂, ‖φ f‖ ≤ ‖f‖ := fun f =>
    AlgHom.norm_apply_le_self (CharacterSpace.equivAlgHom φ) f
  have h0 : φ (eB 0 : BeurlingAlg q c₁ c₂) = 1 := map_one φ
  have hadd : ∀ m n : ℤ, φ (eB (m + n) : BeurlingAlg q c₁ c₂) = φ (eB m) * φ (eB n) := fun m n => by
    rw [← eB_mul, map_mul]
  set z := φ (eB 1 : BeurlingAlg q c₁ c₂) with hz
  have hzinv : φ (eB (-1) : BeurlingAlg q c₁ c₂) * z = 1 := by rw [hz, ← hadd, ← h0]; rfl
  have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hzinv; exact zero_ne_one hzinv
  have hpow : ∀ n : ℤ, φ (eB n : BeurlingAlg q c₁ c₂) = z ^ n := fun n => by
    induction n using Int.induction_on with
    | zero => rw [h0, zpow_zero]
    | succ n ih => rw [hadd, ih, zpow_add₀ hz0, zpow_one]
    | pred n ih =>
      rw [sub_eq_add_neg, hadd, ih, zpow_add₀ hz0, zpow_neg_one, eq_inv_of_mul_eq_one_left hzinv]
  have hq0 : (0 : ℝ) < q := by linarith [hq.out]
  have hmem : z ∈ annulus q c₁ c₂ := by
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    constructor
    · have h1 := hle (eB (-1))
      rw [hpow, norm_eB, (wI_eq_wt hq.out hc.out (-1)).2 (by norm_num), wt_eq_zpow hq.out,
        zpow_neg_one, zpow_neg_one, norm_inv] at h1
      exact (inv_le_inv₀ hz0' (Real.rpow_pos_of_pos hq0 _)).1 h1
    · have h1 := hle (eB 1)
      rwa [hpow, norm_eB, (wI_eq_wt hq.out hc.out 1).1 (by norm_num), wt_eq_zpow hq.out,
        zpow_one, zpow_one] at h1
  refine ⟨⟨z, hmem⟩, CharacterSpace.ext fun f => ?_⟩
  have h1 := (hasSum_eB f).mapL (evL ⟨z, hmem⟩)
  have h2 := (hasSum_eB f).mapL (CharacterSpace.toCLM φ)
  have h3 : (fun n : ℤ => evL ⟨z, hmem⟩ ((((q : ℂ) - 1) * f.val n) • (eB n : BeurlingAlg q c₁ c₂)))
      =
      fun n : ℤ => CharacterSpace.toCLM φ ((((q : ℂ) - 1) * f.val n) •
          (eB n : BeurlingAlg q c₁ c₂)) := by
    funext n
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, evL_apply, ev_eB,
      CharacterSpace.coe_toCLM, hpow]
  rw [h3] at h1
  exact h1.unique h2

lemma chi_continuous : Continuous (chi : annulus q c₁ c₂ → _) := by
  refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun f => ?_) _
  exact continuousOn_iff_continuous_domRestrict.1 (continuousOn_ev f)

/-- Theorem 4.3: the character (maximal ideal) space of `L¹_I(q^ℤ)` is homeomorphic to the closed
annulus `A_I`, through `z ↦ χ_z`. -/
def gelfandHomeo : annulus q c₁ c₂ ≃ₜ characterSpace ℂ (BeurlingAlg q c₁ c₂) :=
  haveI : CompactSpace (annulus q c₁ c₂) := isCompact_iff_compactSpace.1 isCompact_annulus
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective chi ⟨chi_injective, chi_surjective⟩)
    chi_continuous

/-- Theorem 4.3: the Gelfand transform of `f` is `s ↦ M_q f(s)`, for `z = q^s`, `s ∈ S_I`. -/
theorem gelfand_eq_mellin (f : BeurlingAlg q c₁ c₂) {s : ℂ} (hs : s ∈ strip c₁ c₂) :
    gelfandTransform ℂ (BeurlingAlg q c₁ c₂) f (gelfandHomeo ⟨(q : ℂ) ^ s,
    cpow_mem_annulus hq.out hs⟩) =
      mellin q f.val s := by
  rw [mellin_eq_laurent]; rfl

omit hc in
/-- Theorem 4.3: `s ↦ q^s` maps `S_I` onto `A_I`, and `q^s = q^{s'}` iff `s - s' ∈ (2πi/ℓ)ℤ`. -/
theorem strip_quotient : (fun s : ℂ => (q : ℂ) ^ s) '' strip c₁ c₂ = annulus q c₁ c₂ ∧
    ∀ s s' : ℂ, (q : ℂ) ^ s = (q : ℂ) ^ s' ↔ ∃ n : ℤ, s = s' + n * (2 * π * I / Real.log q) := by
  refine ⟨Set.Subset.antisymm ?_ fun z hz => ?_, fun s s' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact cpow_mem_annulus hq.out hs
  · obtain ⟨s, hs, h⟩ := exists_strip hz; exact ⟨s, hs, h⟩
  · rw [cpow_q hq.out, cpow_q hq.out, Complex.exp_eq_exp_iff_exists_int]
    have hl := log_ne hq.out
    refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · field_simp; linear_combination h
    · rw [h]; field_simp

omit hc in
/-- Theorem 4.3: `s ↦ q^s` is a topological quotient map `S_I → A_I`. Together with `strip_quotient`
this says that `S_I / (2πi/ℓ)ℤ` is homeomorphic to `A_I`. -/
theorem strip_isQuotientMap : Topology.IsQuotientMap
    (fun s : strip c₁ c₂ => (⟨(q : ℂ) ^ s.1, cpow_mem_annulus hq.out s.2⟩ : annulus q c₁ c₂)) := by
  have hl := Real.log_pos hq.out
  have hcont : Continuous fun s : ℂ => (q : ℂ) ^ s := by
    simp_rw [cpow_q hq.out]; fun_prop
  let Q : Set ℂ := Set.Icc c₁ c₂ ×ℂ Set.Icc (-(π / Real.log q)) (π / Real.log q)
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hQs : ∀ s ∈ Q, s ∈ strip c₁ c₂ := fun s hs => ⟨hs.1.1, hs.1.2⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  let i : Q → strip c₁ c₂ := fun s => ⟨s.1, hQs s.1 s.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hg : Continuous fun s : strip c₁ c₂ =>
      (⟨(q : ℂ) ^ s.1, cpow_mem_annulus hq.out s.2⟩ : annulus q c₁ c₂) :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  refine Topology.IsQuotientMap.of_comp hi hg ?_
  refine (hg.comp hi).isClosedMap.isQuotientMap (hg.comp hi) fun z => ?_
  have hz0 := annulus_ne_zero hq.out z.2
  obtain ⟨s, hs, hsz⟩ := exists_strip z.2
  -- the representative `log z / ℓ` has imaginary part in `[-π/ℓ, π/ℓ]`
  have h1 : (q : ℂ) ^ (Complex.log z.1 / Real.log q) = z.1 := by
    rw [cpow_q hq.out, mul_div_cancel₀ _ (log_ne hq.out), Complex.exp_log hz0]
  have hre : (Complex.log z.1 / Real.log q).re = s.re := by
    have h2 := congrArg norm (h1.trans hsz.symm)
    rw [norm_cpow_q hq.out, norm_cpow_q hq.out] at h2
    exact (Real.strictMono_rpow_of_base_gt_one hq.out).injective h2
  have him : (Complex.log z.1 / Real.log q).im = Complex.arg z.1 / Real.log q := by
    rw [Complex.div_ofReal_im, Complex.log_im]
  refine ⟨⟨Complex.log z.1 / Real.log q, ?_, ?_⟩, Subtype.ext h1⟩
  · change _ ∈ Set.Icc c₁ c₂; rw [hre]; exact hs
  · change _ ∈ Set.Icc _ _
    rw [him, ← neg_div]
    exact ⟨div_le_div_of_nonneg_right (Complex.neg_pi_lt_arg z.1).le hl.le,
      div_le_div_of_nonneg_right (Complex.arg_le_pi z.1) hl.le⟩

/-- (4.2): `max(‖f‖_{1,c₁}, ‖f‖_{1,c₂}) ≤ ‖f‖_I ≤ ‖f‖_{1,c₁} + ‖f‖_{1,c₂}`. -/
theorem norm_comparison (f : BeurlingAlg q c₁ c₂) :
    max (nrm q 1 c₁ f.val) (nrm q 1 c₂ f.val) ≤ ‖f‖ ∧
      ‖f‖ ≤ nrm q 1 c₁ f.val + nrm q 1 c₂ f.val := by
  have hq1 : 0 < q - 1 := by linarith [hq.out]
  have h1 := (memL_one_iff hq.out c₁ f.val).1 f.memL_left
  have h2 := (memL_one_iff hq.out c₂ f.val).1 f.memL_right
  rw [BeurlingAlg.norm_def, nrm_one, nrm_one, ← mul_add, ← h1.tsum_add h2]
  refine ⟨max_le ?_ ?_, mul_le_mul_of_nonneg_left (f.summable.tsum_le_tsum (fun n => ?_)
    (h1.add h2)) hq1.le⟩
  · exact mul_le_mul_of_nonneg_left (h1.tsum_le_tsum (fun n =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) f.summable) hq1.le
  · exact mul_le_mul_of_nonneg_left (h2.tsum_le_tsum (fun n =>
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) f.summable) hq1.le
  · rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (norm_nonneg _)
    · exact le_add_of_nonneg_right (wt_pos hq.out _ _).le
    · exact le_add_of_nonneg_left (wt_pos hq.out _ _).le

omit hc in
/-- `M_q(f ⋆ g) = M_q f · M_q g` on `S_I`, (4.6). -/
theorem mellin_mul (f g : BeurlingAlg q c₁ c₂) {s : ℂ} (hs : s ∈ strip c₁ c₂) :
    mellin q (conv q f.val g.val) s = mellin q f.val s * mellin q g.val s := by
  simp only [mellin_eq_laurent]
  exact ev_mul (cpow_mem_annulus hq.out hs) f g

/-- Corollary 4.4 (Wiener's theorem): `f` has a convolution inverse in `L¹_I` iff
`M_q f(s) ≠ 0` for all `s ∈ S_I`. -/
theorem wiener (f : BeurlingAlg q c₁ c₂) :
    (∃ g : BeurlingAlg q c₁ c₂, conv q f.val g.val = e q 0) ↔ ∀ s ∈ strip c₁ c₂,
    mellin q f.val s ≠ 0 := by
  constructor
  · rintro ⟨g, hg⟩ s hs h0
    have h1 := mellin_mul f g hs
    rw [hg, h0, zero_mul, mellin_eq_laurent, laurent_e, zpow_zero] at h1
    exact one_ne_zero h1
  · intro h
    by_contra hne
    have hu : ¬ IsUnit f := fun hu => by
      obtain ⟨g, hg⟩ := hu.exists_right_inv
      exact hne ⟨g, by rw [← BeurlingAlg.val_mul, hg]; rfl⟩
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hu
    obtain ⟨z, rfl⟩ := chi_surjective φ
    obtain ⟨s, hs, hsz⟩ := exists_strip z.2
    refine h s hs ?_
    rw [mellin_eq_laurent, hsz]; exact hφ

/-- Corollary 4.4: uniqueness of the inverse and `M_q g = 1/M_q f`. -/
theorem wiener_inverse (f g : BeurlingAlg q c₁ c₂) (hg : conv q f.val g.val = e q 0) :
    (∀ g' : BeurlingAlg q c₁ c₂, conv q f.val g'.val = e q 0 → g' = g) ∧
    ∀ s ∈ strip c₁ c₂, mellin q g.val s = 1 / mellin q f.val s := by
  have h1 : f * g = 1 := BeurlingAlg.ext hg
  refine ⟨fun g' hg' => ?_, fun s hs => ?_⟩
  · have h2 : f * g' = 1 := BeurlingAlg.ext hg'
    calc g' = (f * g) * g' := by rw [h1, one_mul]
      _ = g * (f * g') := by ring
      _ = g := by rw [h2, mul_one]
  · have h2 := mellin_mul f g hs
    rw [hg, mellin_eq_laurent, laurent_e, zpow_zero] at h2
    have h3 : mellin q f.val s ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact one_ne_zero h2
    rw [eq_div_iff h3, h2, mul_comm]

/-- (4.21): the spectrum of `f` in `L¹_I` is `M_q f(S_I)`. -/
theorem spectrum_eq (f : BeurlingAlg q c₁ c₂) : spectrum ℂ f = mellin q f.val '' strip c₁ c₂ := by
  ext w
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨z, rfl⟩ := chi_surjective φ
    obtain ⟨s, hs, hsz⟩ := exists_strip z.2
    exact ⟨s, hs, by rw [mellin_eq_laurent, hsz]; exact hφ⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨chi ⟨_, cpow_mem_annulus hq.out hs⟩, by rw [mellin_eq_laurent]; rfl⟩

/-- Corollary 4.5 (Wiener–Lévy): for `F` holomorphic on an open neighbourhood `U` of
`K_f = M_q f(S_I)` there is a unique `g ∈ L¹_I` with `M_q g = F ∘ M_q f` on `S_I`. -/
theorem wienerLevy (f : BeurlingAlg q c₁ c₂) {U : Set ℂ} (hU : IsOpen U)
    (hK : mellin q f.val '' strip c₁ c₂ ⊆ U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    IsCompact (mellin q f.val '' strip c₁ c₂) ∧
    ∃! g : BeurlingAlg q c₁ c₂, ∀ s ∈ strip c₁ c₂, mellin q g.val s = F (mellin q f.val s) := by
  have himg : mellin q f.val '' strip c₁ c₂ = (fun z => ev z f) '' annulus q c₁ c₂ := by
    ext w; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, cpow_mem_annulus hq.out hs, (mellin_eq_laurent q f.val s).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hsz⟩ := exists_strip hz
      exact ⟨s, hs, by rw [mellin_eq_laurent, hsz]; rfl⟩
  rw [himg] at hK ⊢
  refine ⟨isCompact_annulus.image_of_continuousOn (continuousOn_ev f), ?_⟩
  obtain ⟨g, hg⟩ := wienerLevy_annulus f hU hK hF
  refine ⟨g, fun s hs => ?_, fun g' hg' => ev_injective fun z hz => ?_⟩
  · rw [mellin_eq_laurent, mellin_eq_laurent]; exact hg _ (cpow_mem_annulus hq.out hs)
  · obtain ⟨s, hs, hsz⟩ := exists_strip hz
    have h1 := hg' s hs
    rw [mellin_eq_laurent, mellin_eq_laurent, hsz] at h1
    rw [hg z hz]; exact h1

end

end QMellin
