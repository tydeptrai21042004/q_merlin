/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Heat.Solution

/-!
# Exact operator norms of the heat semigroup

Theorem 6.1(iii) of the paper: the exact norms (6.7) on every `L^p_c`, `1 ≤ p ≤ ∞`, the inverse
operator and the contraction property.
-/

open Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- Lower bound for the norm of `L^p_0` from a finite set of points. -/
lemma nrm_ge {p : ℝ≥0∞} (hp : p ≠ 0) {w : ℤ → ℂ} (hw : MemL q p 0 w) {s : Finset ℤ}
    (hs : s.Nonempty) {a : ℝ} (ha : 0 ≤ a) (h : ∀ n ∈ s, a ≤ ‖w n‖) :
    a * ((q - 1) * s.card) ^ (1 / p.toReal) ≤ nrm q p 0 w := by
  have hq1 : 0 < q - 1 := by linarith
  have hw' : Memℓp w p := (memL_zero_iff p w).1 hw
  unfold nrm
  simp only [wt_zero_right, one_mul]
  split_ifs with hpt
  · subst hpt
    obtain ⟨n, hn⟩ := hs
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one]
    exact (h n hn).trans (le_ciSup (memℓp_infty_iff.1 hw') n)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    have h1 : a ^ p.toReal * s.card ≤ ∑' n, ‖w n‖ ^ p.toReal := by
      refine le_trans ?_ ((hw'.summable hp0).sum_le_tsum s fun n _ => by positivity)
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun n hn => Real.rpow_le_rpow ha (h n hn) hp0.le
    calc _ = (a ^ p.toReal) ^ (1 / p.toReal) * ((q - 1) * s.card) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = ((q - 1) * (a ^ p.toReal * s.card)) ^ (1 / p.toReal) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      _ ≤ _ := by gcongr

/-- Modulated indicator function of `{0,…,N-1}`. -/
def ind (ε : ℂ) (N : ℕ) (n : ℤ) : ℂ := if 0 ≤ n ∧ n < N then ε ^ n else 0

lemma ind_facts {p : ℝ≥0∞} (hp : p ≠ 0) {ε : ℂ} (hε : ‖ε‖ = 1) {N : ℕ} (hN : 0 < N) :
    MemL q p 0 (ind ε N) ∧ nrm q p 0 (ind ε N) = ((q - 1) * N) ^ (1 / p.toReal) := by
  have hq1 : 0 < q - 1 := by linarith
  have hnorm : ∀ n, ‖ind ε N n‖ = if 0 ≤ n ∧ n < N then 1 else 0 := fun n => by
    unfold ind; split_ifs <;> simp [norm_zpow, hε]
  have hfin : Set.Finite {n | ind ε N n ≠ 0} :=
    (Set.finite_Ico (0 : ℤ) N).subset fun n hn => by
      by_contra h
      exact hn (by unfold ind; rw [if_neg]; exact fun h' => h ⟨h'.1, h'.2⟩)
  have hmem : MemL q p 0 (ind ε N) :=
    (memL_zero_iff p _).2 (Memℓp.of_exponent_ge (memℓp_zero hfin) zero_le)
  refine ⟨hmem, ?_⟩
  unfold nrm
  simp only [wt_zero_right, one_mul, hnorm]
  split_ifs with hpt
  · subst hpt
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero]
    refine le_antisymm (Real.iSup_le (fun n => by split_ifs <;> norm_num) zero_le_one) ?_
    refine le_ciSup_of_le ⟨1, ?_⟩ 0 (by simp [hN])
    rintro _ ⟨n, rfl⟩
    change (if _ then _ else _) ≤ _
    split_ifs <;> norm_num
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    congr 2
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) N)]
    · rw [sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Ico.1 hn), Real.one_rpow]]
      simp
    · intro n hn
      rw [if_neg (fun h => hn (Finset.mem_Ico.2 h)), Real.zero_rpow hp0.ne']

/-- For a kernel `a_m = ε^m b_m` with `b ≥ 0`, `|ε| = 1`, the norm of convolution on every `L^p_0`
is
at least `‖a‖_{1,0}`. -/
lemma conv_norm_lower {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℂ} (hε : ‖ε‖ = 1) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hbs : Summable b) {C : ℝ}
    (hC : ∀ v, MemL q p 0 v → nrm q p 0 (conv q (fun n => ε ^ n * (b n : ℂ)) v) ≤ C * nrm q p 0 v) :
    (q - 1) * ∑' n, b n ≤ C := by
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have ha : MemL q 1 0 (fun n => ε ^ n * (b n : ℂ)) := by
    rw [memL_one_iff hq]
    refine hbs.congr fun n => ?_
    rw [wt_zero_right, one_mul, norm_mul, norm_zpow, hε, one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hb n)]
  -- values of the convolution at interior points
  have hval : ∀ (m N : ℕ) (n : ℤ), (m : ℤ) ≤ n → n + m < N →
      (q - 1) * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, b k ≤
        ‖conv q (fun n => ε ^ n * (b n : ℂ)) (ind ε N) n‖ := fun m N n h1 h2 => by
    have h3 : ∀ k : ℤ, ε ^ k * (b k : ℂ) * ind ε N (n - k) =
        ε ^ n * ((if 0 ≤ n - k ∧ n - k < N then b k else 0 : ℝ) : ℂ) := fun k => by
      unfold ind
      split_ifs
      · rw [mul_right_comm, ← zpow_add₀ hε0]; congr 2; ring
      · simp
    unfold conv
    simp_rw [h3]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, norm_mul, norm_q_sub_one hq, norm_mul, norm_zpow, hε,
      one_zpow, one_mul, Complex.norm_real]
    have h4 : ∀ k : ℤ, 0 ≤ (if 0 ≤ n - k ∧ n - k < N then b k else 0 : ℝ) := fun k => by
      split_ifs <;> [exact hb k; exact le_rfl]
    have h5 : Summable fun k : ℤ => (if 0 ≤ n - k ∧ n - k < N then b k else 0 : ℝ) :=
      .of_nonneg_of_le h4 (fun k => by split_ifs <;> [exact le_rfl; exact hb k]) hbs
    rw [Real.norm_of_nonneg (tsum_nonneg h4)]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
        (h5.sum_le_tsum (Finset.Icc (-(m : ℤ)) m) fun k _ => h4 k)) hq1.le
    refine sum_congr rfl fun k hk => ?_
    have := Finset.mem_Icc.1 hk
    rw [if_pos ⟨by omega, by omega⟩]
  -- the inequality for truncated sums
  have htr : ∀ m : ℕ, (q - 1) * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, b k ≤ C := fun m => by
    set S := (q - 1) * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, b k with hS
    have hS0 : 0 ≤ S := mul_nonneg hq1.le (sum_nonneg fun k _ => hb k)
    have hN : ∀ L : ℕ, 0 < L → S * ((L : ℝ) / (L + 2 * m : ℕ)) ^ (1 / p.toReal) ≤
        C := fun L hL => by
      set N := L + 2 * m with hNd
      have hN0 : 0 < N := by omega
      obtain ⟨hv, hvn⟩ := ind_facts hq hp0 hε hN0 (ε := ε) (p := p)
      have h1 := hC _ hv
      have hcm := (young hq le_rfl hp hp (by rw [inv_one]) 0 ha hv).2.1
      have h2 := nrm_ge hq hp0 hcm (s := Finset.Ico (m : ℤ) (m + L))
        (Finset.nonempty_Ico.2 (by omega)) hS0 fun n hn => hval m N n (Finset.mem_Ico.1 hn).1 (by
          have := (Finset.mem_Ico.1 hn).2; push_cast [hNd]; omega)
      have hcard : (Finset.Ico (m : ℤ) (m + L)).card = L := by simp
      rw [hcard] at h2
      rw [hvn] at h1
      have h3 := h2.trans h1
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      have h4 : ((q - 1) * L) ^ (1 / p.toReal) =
          ((L : ℝ) / N) ^ (1 / p.toReal) * ((q - 1) * N) ^ (1 / p.toReal) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      rw [h4, ← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos (by positivity) _)
    have hlim : Filter.Tendsto (fun L : ℕ => S * ((L : ℝ) / (L + 2 * m : ℕ)) ^ (1 / p.toReal))
        Filter.atTop (nhds (S * 1 ^ (1 / p.toReal))) := by
      refine Filter.Tendsto.const_mul _ (Filter.Tendsto.rpow_const ?_ (Or.inl one_ne_zero))
      have := tendsto_natCast_div_add_atTop (2 * m : ℝ)
      refine this.congr fun L => ?_
      push_cast; rfl
    rw [Real.one_rpow, mul_one] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL using hN L hL
  rw [← le_div_iff₀' hq1]
  refine hbs.tsum_le_of_sum_le fun s => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s ⊆ Finset.Icc (-(m : ℤ)) m := by
    refine ⟨s.sup Int.natAbs, fun k hk => ?_⟩
    have := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hm fun k _ _ => hb k).trans ?_
  rw [le_div_iff₀' hq1]; exact htr m

/-- Reduction of the operator norm on `L^p_c` to `L^p_0`. -/
lemma op_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) {f : ℤ → ℂ} (hf : MemL q 1 c f) {ε : ℂ}
    (hε : ‖ε‖ = 1) {b : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) (hfb : W q c f = fun n => ε ^ n * (b n : ℂ)) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u, MemL q p c u → nrm q p c (conv q f u) ≤ C * nrm q p c u}
      (nrm q 1 c f) := by
  refine ⟨⟨nrm_nonneg hq _ _ _, fun u hu =>
    (young hq le_rfl hp hp (by rw [inv_one]) c hf hu).2.2⟩, fun C hC => ?_⟩
  have h1 : ∀ n, wt q c n * ‖f n‖ = b n := fun n => by
    rw [← norm_W hq, hfb]
    simp only [norm_mul, norm_zpow, hε, one_zpow, one_mul, Complex.norm_real]
    exact Real.norm_of_nonneg (hb n)
  have hbs : Summable b := by
    have := (memL_one_iff hq c f).1 hf
    simpa only [h1] using this
  rw [nrm_one]; simp_rw [h1]
  refine conv_norm_lower hq hp hε hb hbs fun v hv => ?_
  have hu : MemL q p c (W q (-c) v) := by
    rw [← memL_W p c, W_W_neg hq]; exact hv
  have h2 := hC.2 _ hu
  rwa [← nrm_W hq p c, W_conv hq, W_W_neg hq, hfb, ← nrm_W hq p c (W q (-c) v), W_W_neg hq] at h2

/-- Theorem 6.1(iii), (6.7): the exact norms of `P_τ = 𝒢_τ ⋆ ·` and of `𝓗_τ ⋆ ·` on every `L^p_c`,
`1 ≤ p ≤ ∞`. -/
theorem heat_opNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u, MemL q p c u → nrm q p c (conv q (heatKernel q τ) u) ≤
    C * nrm q p c u}
      (Real.exp (2 * τ / Real.log q ^ 2 * (Real.cosh (c * Real.log q) - 1))) ∧
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u, MemL q p c u → nrm q p c (conv q (heatKernelInv q τ) u) ≤
    C * nrm q p c u}
      (Real.exp (2 * τ / Real.log q ^ 2 * (Real.cosh (c * Real.log q) + 1))) := by
  have hq1 : 0 < q - 1 := by linarith
  have hx := heatTime_nonneg (q := q) hτ
  obtain ⟨hG, hGn⟩ := nrm_heatKernel hq hτ c
  obtain ⟨hH, hHn⟩ := nrm_heatKernelInv hq hτ c
  change IsLeast _ (Real.exp (heatTime q τ * _)) ∧ IsLeast _ (Real.exp (heatTime q τ * _))
  rw [← hGn, ← hHn]
  constructor
  · refine op_norm hq hp c hG (ε := 1) (by simp)
      (b := fun n => wt q c n * (Real.exp (-heatTime q τ) * besselI n (heatTime q τ) / (q - 1)))
          (fun n => ?_) ?_
    · have := wt_pos hq c n
      have := besselI_nonneg n hx
      positivity
    · funext n; unfold W heatKernel; rw [one_zpow]; push_cast; ring
  · refine op_norm hq hp c hH (ε := -1) (by simp)
      (b := fun n => wt q c n * (Real.exp (heatTime q τ) * besselI n (heatTime q τ) / (q - 1)))
          (fun n => ?_) ?_
    · have := wt_pos hq c n
      have := besselI_nonneg n hx
      positivity
    · funext n; unfold W heatKernelInv; push_cast; ring

/-- Theorem 6.1(iii): `P_τ` is invertible on every `L^p_c` with `P_τ⁻¹ u = 𝓗_τ ⋆ u`. -/
theorem heat_inverse {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {u : ℤ → ℂ}
    (hu : MemL q p c u) : MemL q p c (conv q (heatKernel q τ) u) ∧
    MemL q p c (conv q (heatKernelInv q τ) u) ∧
    conv q (heatKernelInv q τ) (conv q (heatKernel q τ) u) = u ∧
    conv q (heatKernel q τ) (conv q (heatKernelInv q τ) u) = u := by
  have : Fact (1 < q) := ⟨hq⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hG := (nrm_heatKernel hq hτ c).1
  have hH := (nrm_heatKernelInv hq hτ c).1
  have hGu := (young hq le_rfl hp hp (by rw [inv_one]) c hG hu).2.1
  have hHu := (young hq le_rfl hp hp (by rw [inv_one]) c hH hu).2.1
  have key : ∀ {f g : ℤ → ℂ} (hf : MemL q 1 c f) (hg : MemL q 1 c g)
      (hgu : MemL q p c (conv q g u)), toBeurling c f hf * toBeurling c g hg = 1 →
          conv q f (conv q g u) = u :=
    fun {f g} hf hg hgu h1 => by
      have h2 := convAction_mul (p := p) (toBeurling c f hf) (toBeurling c g hg) ⟨W q c u, hu⟩
      rw [h1, convAction_one] at h2
      have h3 : convAction q p (toBeurling c g hg) ⟨W q c u, hu⟩ = ⟨W q c (conv q g u), hgu⟩ :=
        lp.ext (convAction_toBeurling c hg hu)
      rw [h3] at h2
      have h4 := congrArg (fun w : lp (fun _ : ℤ => ℂ) p => (w : ℤ → ℂ)) h2
      simp only [convAction_toBeurling c hf hgu] at h4
      rw [← W_neg_W hq c (conv q f (conv q g u)), ← h4]
      exact W_neg_W hq c u
  have h1 : toBeurling c (heatKernel q τ) hG * toBeurling c (heatKernelInv q τ) hH = 1 := by
    rw [toBeurling_heatKernel hτ c, toBeurling_heatKernelInv hτ c]
    exact exp_mul_exp_neg _
  exact ⟨hGu, hHu, key hH hG hGu (by rw [mul_comm]; exact h1), key hG hH hHu h1⟩

/-- Theorem 6.1(iii): on `L^p_0`, `P_τ` is a positive contraction, its kernel has total mass one,
and
`‖P_τ⁻¹‖ = e^{4τ/ℓ²}`. -/
theorem heat_contraction {p : ℝ≥0∞} (hp : 1 ≤ p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ u, MemL q p 0 u → nrm q p 0 (conv q (heatKernel q τ) u) ≤ nrm q p 0 u) ∧
    (∀ v : ℤ → ℝ, (∀ n, 0 ≤ v n) → ∀ n, ∃ r : ℝ, 0 ≤ r ∧
    conv q (heatKernel q τ) (fun n => (v n : ℂ)) n = r) ∧
    ((q : ℂ) - 1) * ∑' n, heatKernel q τ n = 1 ∧
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ u, MemL q p 0 u → nrm q p 0 (conv q (heatKernelInv q τ) u) ≤
    C * nrm q p 0 u}
      (Real.exp (4 * τ / Real.log q ^ 2)) := by
  obtain ⟨h1, h2⟩ := heat_opNorm hq hp 0 hτ
  refine ⟨fun u hu => ?_, fun v hv n => ?_, ?_, ?_⟩
  · have := h1.1.2 u hu; simpa using this
  · refine ⟨∑' k : ℤ, Real.exp (-heatTime q τ) * besselI k (heatTime q τ) * v (n - k),
      tsum_nonneg fun k => mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (besselI_nonneg k (heatTime_nonneg hτ))) (hv _), ?_⟩
    rw [heat_formula hq, Complex.ofReal_tsum]
    exact tsum_congr fun k => by push_cast; ring
  · have := laurent_heatKernel hq τ (z := 1) one_ne_zero
    unfold laurent heatSymbolZ at this
    simp only [one_zpow, mul_one, inv_one] at this
    rw [this]; norm_num
  · convert h2 using 2
    simp; ring

end

end QMellin
