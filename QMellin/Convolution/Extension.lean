/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Convolution.HausdorffYoung
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extension by density

The extensions of the `q`-Mellin transform from `L¹_c` to `L^p_c` for `1 ≤ p ≤ 2` (Theorem 3.4)
and to a unitary operator on `L²_c` (Theorem 2.4). The space `L^p_c` is identified with `ℓ^p(ℤ)`
through `W_c`.
-/

open MeasureTheory Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma line_W (c : ℝ) (f : ℤ → ℂ) (ω : ℝ) : line q 0 (W q c f) ω = line q c f ω := by
  unfold line
  rw [(W_multiplicative hq c).2.2]; congr 1; push_cast; ring

/-- `u ↦ M_q u(i·)` as a linear map `ℓ¹(ℤ) → L^r(Ω_q)`. -/
def lineL (r : ℝ≥0∞) : lp (fun _ : ℤ => ℂ) 1 →ₗ[ℂ] Lp ℂ r (omegaMeasure q) where
  toFun u := (memLp_line hq ((memL_zero_iff (q := q) 1 u).2 (lp.memℓp u)) r).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    congr 1
    funext ω
    have h1 := mellin_add_mul hq ((memL_zero_iff (q := q) 1 u).2 (lp.memℓp u))
      ((memL_zero_iff (q := q) 1 v).2 (lp.memℓp v)) (s := ((0 : ℝ) : ℂ) + ω * I) (by simp) 1 1
    simp only [one_mul] at h1
    exact h1
  map_smul' a u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext ω
    have h1 := mellin_add_mul hq ((memL_zero_iff (q := q) 1 u).2 (lp.memℓp u))
      ((memL_zero_iff (q := q) 1 u).2 (lp.memℓp u)) (s := ((0 : ℝ) : ℂ) + ω * I) (by simp) a 0
    simp only [zero_mul, add_zero] at h1
    exact h1

omit hq in
/-- `ℓ¹(ℤ)` is dense in `ℓ^p(ℤ)` for `1 ≤ p < ∞`. -/
lemma denseRange_incl {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p)) := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single hp v) (Filter.Eventually.of_forall fun s => ?_)
  refine ⟨∑ i ∈ s, lp.single 1 i (v i), ?_⟩
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  refine lp.ext (funext fun m => ?_)
  rfl

/-- Extension of `f ↦ M_q f(c+i·)` from `L¹_c` to `L^p_c`, given a norm bound. -/
lemma exists_ext {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : p ≠ ∞) (C : ℝ)
    (H : ∀ u : lp (fun _ : ℤ => ℂ) 1, ‖lineL hq r u‖ ≤
      C * ‖lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u‖) (c : ℝ) :
    ∃ 𝓣 : lp (fun _ : ℤ => ℂ) p →L[ℂ] Lp ℂ r (omegaMeasure q),
      (∀ v, ‖𝓣 v‖ ≤ C * ‖v‖) ∧
      (∀ u, 𝓣 (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u) = lineL hq r u) ∧
      (∀ f (hf : MemL q p c f), MemL q 1 c f → 𝓣 ⟨W q c f, hf⟩ =ᵐ[omegaMeasure q] line q c f) := by
  have hd := denseRange_incl (p := p) hp
  have he : ∀ u, (lineL hq r).extendOfNorm (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ)
      (Fact.out : 1 ≤ p)) (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u) =
      lineL hq r u := LinearMap.extendOfNorm_eq hd ⟨C, H⟩
  refine ⟨(lineL hq r).extendOfNorm (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p)),
    fun v => LinearMap.norm_extendOfNorm_apply_le hd C H v, he, fun f hf hf1 => ?_⟩
  have h1 := he ⟨W q c f, hf1⟩
  have h2 : lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) ⟨W q c f, hf1⟩ =
      ⟨W q c f, hf⟩ := lp.ext rfl
  rw [h2] at h1
  rw [h1]
  refine (memLp_line hq ((memL_zero_iff (q := q) 1 (W q c f)).2 hf1) r).coeFn_toLp.trans
    (Filter.Eventually.of_forall fun ω => ?_)
  exact line_W hq c f ω

lemma ext_unique {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : p ≠ ∞) (c : ℝ)
    {𝓣 𝓣' : lp (fun _ : ℤ => ℂ) p →L[ℂ] Lp ℂ r (omegaMeasure q)}
    (h : ∀ f (hf : MemL q p c f), MemL q 1 c f → 𝓣 ⟨W q c f, hf⟩ = 𝓣' ⟨W q c f, hf⟩) :
    𝓣 = 𝓣' := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine congrFun ((denseRange_incl (p := p) hp).equalizer 𝓣.continuous 𝓣'.continuous
    (funext fun u => ?_)) v
  have hu1 : MemL q 1 c (W q (-c) u) := by
    unfold MemL; rw [W_W_neg hq]; exact lp.memℓp u
  have hup : MemL q p c (W q (-c) u) := Memℓp.of_exponent_ge hu1 Fact.out
  have h1 := h _ hup hu1
  have h2 : (⟨W q c (W q (-c) u), hup⟩ : lp (fun _ : ℤ => ℂ) p) =
      lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u := lp.ext (W_W_neg hq c u)
  rw [h2] at h1; exact h1

/-- Theorem 3.4, extension: for `1 ≤ p ≤ 2` the map `f ↦ M_q f(c+i·)` on `L¹_c` extends uniquely to
a
bounded operator `L^p_c → L^{p'}(Ω_q)`, of norm at most `K_q^{1/p'}` for the norms (1.3).
(`L^p_c` is identified with `ℓ^p(ℤ)` through `W_c`.) -/
theorem hausdorffYoung_extension {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hp2 : p ≤ 2)
    (hpp : p⁻¹ + p'⁻¹ = 1) (c : ℝ) :
    ∃! 𝓣 : lp (fun _ : ℤ => ℂ) p →L[ℂ] Lp ℂ p' (omegaMeasure q),
      (∀ f (hf : MemL q p c f), MemL q 1 c f → 𝓣 ⟨W q c f, hf⟩ =ᵐ[omegaMeasure q] line q c f) ∧
      ∀ f (hf : MemL q p c f), ‖𝓣 ⟨W q c f, hf⟩‖ ≤ K q ^ (1 / p'.toReal) * nrm q p c f := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpt : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have H : ∀ u : lp (fun _ : ℤ => ℂ) 1, ‖lineL hq p' u‖ ≤
      (K q ^ (1 / p'.toReal) * (q - 1) ^ (1 / p.toReal)) *
        ‖lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u‖ := fun u => by
    have hu := (memL_zero_iff (q := q) 1 u).2 (lp.memℓp u)
    have h1 := hausdorffYoung hq hp1 hp2 hpp hu
    have hup : MemL q p 0 u := Memℓp.of_exponent_ge hu hp1
    rw [nrm_eq_lp hq hp0 0 hup, ← mul_assoc] at h1
    have h2 : (⟨W q 0 u, hup⟩ : lp (fun _ : ℤ => ℂ) p) =
        lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : 1 ≤ p) u := lp.ext (W_zero _)
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Lp.norm_toLp _ (memLp_line hq hu p')
  obtain ⟨𝓣, h1, _, h3⟩ := exists_ext hq hpt _ H c
  refine ⟨𝓣, ⟨h3, fun f hf => ?_⟩, fun 𝓣' h' => ext_unique hq hpt c fun f hf hf1 => ?_⟩
  · refine (h1 _).trans (le_of_eq ?_)
    rw [nrm_eq_lp hq hp0 c hf, mul_assoc]
  · exact Lp.ext ((h'.1 f hf hf1).trans (h3 f hf hf1).symm)

/-- Theorem 2.4 (unitary extension): `f ↦ K_q^{-1/2} M_q f(c+i·)` extends uniquely from `L¹_c` to a
bounded operator `𝓤_c : L²_c → L²(Ω_q)`, and `𝓤_c` is isometric and surjective. -/
theorem mellin_unitary (c : ℝ) :
    ∃! 𝓤 : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] Lp ℂ 2 (omegaMeasure q),
      (∀ f (hf : MemL q 2 c f), MemL q 1 c f →
        𝓤 ⟨W q c f, hf⟩ =ᵐ[omegaMeasure q] fun ω => ((K q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * line q c f ω)
        ∧
      (∀ f (hf : MemL q 2 c f), ‖𝓤 ⟨W q c f, hf⟩‖ = nrm q 2 c f) ∧
      Function.Bijective 𝓤 := by
  have hq1 : 0 < q - 1 := by linarith
  have hK := K_pos hq
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let ι := lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (Fact.out : (1 : ℝ≥0∞) ≤ 2)
  -- Plancherel on `ℓ¹`
  have hP : ∀ u : lp (fun _ : ℤ => ℂ) 1, ‖lineL hq 2 u‖ = (K q * (q - 1)) ^ (1 / 2 : ℝ) * ‖ι u‖ :=
    fun u => by
      have hu := (memL_zero_iff (q := q) 1 u).2 (lp.memℓp u)
      have h1 := (mellin_plancherel hq hu).2
      have hn : ‖ι u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
        have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (ι u)
        have h' : ‖ι u‖ ^ 2 = ∑' n, ‖(ι u) n‖ ^ 2 := by simpa using this
        exact h'
      have h3 : ‖lineL hq 2 u‖ = (∫ ω, ‖line q 0 u ω‖ ^ 2 ∂(omegaMeasure q)) ^ (1 / 2 : ℝ) := by
        change ‖(memLp_line hq hu 2).toLp _‖ = _
        rw [Lp.norm_toLp _ (memLp_line hq hu 2), (memLp_line hq hu 2).eLpNorm_eq_integral_rpow_norm
            h20 h2t,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
        simp
      simp only [wt_zero_right, one_mul] at h1
      rw [← hn] at h1
      have h4 : ∫ ω, ‖line q 0 u ω‖ ^ 2 ∂(omegaMeasure q) = (K q * (q - 1)) * ‖ι u‖ ^ 2 := by
        rw [mul_assoc, h1, mul_inv_cancel_left₀ hK.ne']
      rw [h3, h4, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
  obtain ⟨𝓣, h1, h2, h3⟩ := exists_ext hq (p := 2) (r := 2) h2t _ (fun u => (hP u).le) c
  -- isometry by density
  have hiso : ∀ v, ‖𝓣 v‖ = (K q * (q - 1)) ^ (1 / 2 : ℝ) * ‖v‖ := by
    have := (denseRange_incl (p := 2) h2t).equalizer (𝓣.continuous.norm)
      (continuous_const.mul continuous_norm : Continuous fun v : lp (fun _ : ℤ => ℂ) 2 =>
        (K q * (q - 1)) ^ (1 / 2 : ℝ) * ‖v‖) (funext fun u => by
          simp only [Function.comp_apply]; rw [h2]; exact hP u)
    exact fun v => congrFun this v
  have hc0 : (0 : ℝ) < (K q * (q - 1)) ^ (1 / 2 : ℝ) := by positivity
  have hinj : Function.Injective 𝓣 := (injective_iff_map_eq_zero 𝓣).2 fun v hv => by
    have := hiso v
    rw [hv, norm_zero] at this
    exact norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hc0.ne')
  -- surjectivity: the range is closed with trivial orthogonal complement
  have hanti : AntilipschitzWith (Real.toNNReal ((K q * (q - 1)) ^ (1 / 2 : ℝ))⁻¹) 𝓣 := by
    refine AddMonoidHomClass.antilipschitz_of_bound 𝓣 fun v => ?_
    rw [hiso, Real.coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ hc0.ne']
  have hsurj : Function.Surjective 𝓣 := by
    let Rg : Submodule ℂ (Lp ℂ 2 (omegaMeasure q)) := LinearMap.range 𝓣.toLinearMap
    have hcl : IsClosed (Rg : Set (Lp ℂ 2 (omegaMeasure q))) := by
      have := hanti.isClosed_range 𝓣.uniformContinuous
      have h : (Rg : Set (Lp ℂ 2 (omegaMeasure q))) = Set.range 𝓣 := by ext; simp [Rg]
      rw [h]; exact this
    have : CompleteSpace Rg := hcl.completeSpace_coe
    suffices hR : Rg = ⊤ from LinearMap.range_eq_top.1 hR
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have hl : -(π / Real.log q) < π / Real.log q := by
      have := Real.log_pos hq
      have : 0 < π / Real.log q := by positivity
      linarith
    have hxm : MemLp x 2 (volume.restrict (Set.Ioc (-(π / Real.log q)) (π / Real.log q))) := by
      refine (Lp.memLp x).mono_measure (le_of_eq ?_)
      rw [omegaMeasure_eq, period_half]
    -- all Fourier coefficients of `x` vanish
    have hcoef : ∀ n : ℤ, fourierCoeffOn hl x n = 0 := fun n => by
      have hmem : MemL q 1 0 (e q n) := memL_e 1 0 n
      have hin := (Submodule.mem_orthogonal _ x).1 hx (𝓣 (ι ⟨e q n, (memL_zero_iff _ _).1 hmem⟩))
        ⟨_, rfl⟩
      rw [h2, L2.inner_def] at hin
      have hae : ∀ᵐ ω ∂(omegaMeasure q), inner ℂ ((lineL hq 2 ⟨e q n, (memL_zero_iff _ _).1 hmem⟩ :
          Lp ℂ 2 (omegaMeasure q)) ω) (x ω) = fourier (-n) (ω : AddCircle (period q)) • x ω := by
        filter_upwards [MemLp.coeFn_toLp (memLp_line hq hmem 2)] with ω hω
        have h5 : (lineL hq 2 ⟨e q n, (memL_zero_iff _ _).1 hmem⟩ : Lp ℂ 2 (omegaMeasure q)) ω =
            line q 0 (e q n) ω := hω
        have h6 : line q 0 (e q n) ω = fourier n (ω : AddCircle (period q)) := by
          have : Fact (1 < q) := ⟨hq⟩
          have h7 := kernel_eq hq 0 ω n
          unfold line
          rw [mellin_eq_laurent, laurent_e, ← Complex.cpow_int_mul, h7]; simp
        rw [h5, h6, RCLike.inner_apply, ← fourier_neg, smul_eq_mul, mul_comm]
      rw [integral_congr_ae hae, integral_omegaMeasure hq] at hin
      rw [fourierCoeffOn_eq_integral]
      have h8 : π / Real.log q - -(π / Real.log q) = period q := by unfold period; ring
      rw [h8, hin, smul_zero]
    have hP2 := hasSum_sq_fourierCoeffOn hl hxm
    simp_rw [hcoef] at hP2
    have h9 : (0 : ℝ) = (π / Real.log q - -(π / Real.log q))⁻¹ •
        ∫ ω in (-(π / Real.log q))..(π / Real.log q), ‖x ω‖ ^ 2 := by
      refine HasSum.unique ?_ hP2
      simp
    have h10 : ∫ ω, ‖x ω‖ ^ 2 ∂(omegaMeasure q) = 0 := by
      rw [integral_omegaMeasure hq]
      rcases smul_eq_zero.1 h9.symm with h | h
      · exact absurd h (inv_ne_zero (by linarith))
      · exact h
    have h11 : ‖x‖ ^ 2 = 0 := by
      have h12 := (Lp.memLp x).eLpNorm_eq_integral_rpow_norm h20 h2t
      rw [Lp.norm_def, h12, ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [h10]; norm_num
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h11)
  set a : ℂ := ((K q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]; exact_mod_cast (Real.rpow_pos_of_pos hK _).ne'
  have hU : ∀ f (hf : MemL q 2 c f), MemL q 1 c f →
      (a • 𝓣) ⟨W q c f, hf⟩ =ᵐ[omegaMeasure q] fun ω => a * line q c f ω := fun f hf hf1 => by
    rw [smul_apply]
    filter_upwards [Lp.coeFn_smul a (𝓣 ⟨W q c f, hf⟩), h3 f hf hf1] with ω h4 h5
    rw [h4, Pi.smul_apply, h5, smul_eq_mul]
  refine ⟨a • 𝓣, ⟨hU, fun f hf => ?_, ?_, ?_⟩, fun 𝓤' h' => ?_⟩
  · rw [smul_apply, norm_smul, hiso, nrm_eq_lp hq h20 c hf, ha,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hK.le _), ← mul_assoc,
      Real.mul_rpow hK.le hq1.le, ← mul_assoc, ← Real.rpow_add hK]
    simp
  · intro v w hvw
    simp only [smul_apply] at hvw
    exact hinj (smul_right_injective _ ha0 hvw)
  · intro y
    obtain ⟨v, hv⟩ := hsurj (a⁻¹ • y)
    exact ⟨v, by rw [smul_apply, hv, smul_inv_smul₀ ha0]⟩
  · refine ext_unique hq h2t c fun f hf hf1 => ?_
    exact Lp.ext ((h'.1 f hf hf1).trans (hU f hf hf1).symm)

end

end QMellin
