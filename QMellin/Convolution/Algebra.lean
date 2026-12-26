/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Beurling.Algebra

/-!
# The convolution algebra `L¹_c(q^ℤ)`

Theorem 3.2 of the paper, together with `e_m ⋆ e_k = e_{m+k}` and `W_c(f ⋆ g) = W_c f ⋆ W_c g`.
-/

open MeasureTheory Complex Finset
open scoped ENNReal Real

noncomputable section

namespace QMellin

section
variable {q : ℝ} (hq : 1 < q)
include hq

/-- `e_m ⋆ e_k = e_{m+k}` (Definition 3.1). -/
theorem conv_e (m k : ℤ) : conv q (e q m) (e q k) = e q (m + k) := by
  have : Fact (1 < q) := ⟨hq⟩
  exact congrArg BeurlingAlg.val (eB_mul (q := q) (c₁ := 0) (c₂ := 0) m k)

/-- `W_c(f ⋆ g) = W_c f ⋆ W_c g` (Definition 3.1). -/
theorem W_conv (c : ℝ) (f g : ℤ → ℂ) : W q c (conv q f g) = conv q (W q c f) (W q c g) := by
  funext n
  unfold W conv
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => ?_
  have h1 := wt_add hq c m (n - m)
  rw [add_sub_cancel] at h1
  rw [h1]; push_cast; ring

omit hq in
lemma wI_self (c : ℝ) (n : ℤ) : wI q c c n = wt q c n := max_self _

/-- Theorem 3.2(i). -/
theorem conv_memL_one {c : ℝ} {f g : ℤ → ℂ} (hf : MemL q 1 c f) (hg : MemL q 1 c g) :
    (∀ n, Summable fun m => ‖f m * g (n - m)‖) ∧ MemL q 1 c (conv q f g) ∧
    nrm q 1 c (conv q f g) ≤ nrm q 1 c f * nrm q 1 c g ∧
    ∀ s : ℂ, s.re = c → mellin q (conv q f g) s = mellin q f s * mellin q g s := by
  have hf' := (memL_one_iff hq c f).1 hf
  have hg' := (memL_one_iff hq c g).1 hg
  have h1 := wI_conv_le hq (c₁ := c) (c₂ := c) (f := f) (g := g)
    (by simpa only [wI_self] using hf') (by simpa only [wI_self] using hg')
  simp only [wI_self] at h1
  refine ⟨h1.1, (memL_one_iff hq c _).2 h1.2.1, by simpa only [nrm_one] using h1.2.2, fun s hs =>
      ?_⟩
  have hz : (q : ℂ) ^ s ∈ annulus q c c := cpow_mem_annulus hq ⟨hs.ge, hs.le⟩
  simp only [mellin_eq_laurent]
  exact laurent_conv (annulus_ne_zero hq hz) ((laurent_regularity hq hf hf).1 _ hz)
    ((laurent_regularity hq hg hg).1 _ hz)

/-- Theorem 3.2(ii): `L¹_c(q^ℤ)` with `⋆` is a commutative unital Banach algebra.  The algebra is
`BeurlingAlg q c c`; its norm is `‖·‖_{1,c}`, its product is `⋆` and its unit is `e₀`. The instances
`NormedCommRing`, `NormedAlgebra ℂ`, `CompleteSpace`, `NormOneClass` are in `Beurling.lean`. -/
theorem beurlingAlg_diag (c : ℝ) :
    haveI : Fact (1 < q) := ⟨hq⟩
    (∀ f : ℤ → ℂ, MemL q 1 c f ↔ ∃ F : BeurlingAlg q c c, F.val = f) ∧
    (∀ F : BeurlingAlg q c c, ‖F‖ = nrm q 1 c F.val) ∧
    (∀ F G : BeurlingAlg q c c, (F * G).val = conv q F.val G.val) ∧
    (1 : BeurlingAlg q c c).val = e q 0 ∧ ‖(1 : BeurlingAlg q c c)‖ = 1 := by
  have : Fact (1 < q) := ⟨hq⟩
  refine ⟨fun f => ⟨fun hf => ⟨BeurlingAlg.mk f ?_, rfl⟩, ?_⟩, fun F => ?_, fun F G => rfl, rfl,
      norm_one⟩
  · simpa only [wI_self] using (memL_one_iff hq c f).1 hf
  · rintro ⟨F, rfl⟩; exact F.memL_left
  · rw [BeurlingAlg.norm_def, nrm_one]; simp only [wI_self]

/-- Theorem 3.2(iii): `W_c` is multiplicative, fixes `e₀`, and `M_q(W_c f)(s) = M_q f(s+c)`.
(It is a bijective isometry by Proposition 1.3.) -/
theorem W_multiplicative (c : ℝ) :
    (∀ f g, W q c (conv q f g) = conv q (W q c f) (W q c g)) ∧ W q c (e q 0) = e q 0 ∧
    ∀ (f : ℤ → ℂ) (s : ℂ), mellin q (W q c f) s = mellin q f (s + c) := by
  refine ⟨W_conv hq c, ?_, fun f s => ?_⟩
  · funext n
    by_cases h : n = 0
    · simp [W, h]
    · simp [W, e, h]
  · unfold mellin W
    congr 1
    refine tsum_congr fun n => ?_
    rw [← mul_assoc]
    congr 1
    have : (wt q c n : ℂ) = (q : ℂ) ^ ((n : ℂ) * c) := by
      unfold wt; rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
    rw [this, ← Complex.cpow_add _ _ (q_ne hq)]
    congr 1; ring

end

end QMellin
