/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Ring.TransferInstance

/-!
# The one-sided convolution algebra is a local ring

Theorem 5.4(ii) of the paper.

## Main results

* `oneSidedRingEquiv`: `𝒮₀` is isomorphic to the ring of convergent power series.
* `oneSided_isUnit_iff`: `F` is invertible if and only if `F(1) ≠ 0`.
* `oneSided_inverse_bound`: an explicit bound for the inverse.
* `strictIdeal_isMaximal`, `strictIdeal_unique`: `𝒮` is the unique maximal ideal of `𝒮₀`.
* `oneSided_isLocalRing`: `𝒮₀` is a local ring.
-/

open Finset PowerSeries

noncomputable section

namespace QMellin

/-- `𝒮₀`: supported in `{q^n : n ≥ 0}` with `|F(q^n)| ≤ M R^n`. -/
def MemOneSided (F : ℤ → ℂ) : Prop :=
  (∀ n < 0, F n = 0) ∧ ∃ M > 0, ∃ R > 0, ∀ n : ℕ, ‖F n‖ ≤ M * R ^ n

/-- `𝒮`: supported in `{q^n : n ≥ 1}` with `|F(q^n)| ≤ M R^n`. -/
def MemStrict (F : ℤ → ℂ) : Prop :=
  (∀ n < 1, F n = 0) ∧ ∃ M > 0, ∃ R > 0, ∀ n : ℕ, 1 ≤ n → ‖F n‖ ≤ M * R ^ n

lemma memStrict_iff (F : ℤ → ℂ) : MemStrict F ↔ MemOneSided F ∧ F 0 = 0 := by
  constructor
  · rintro ⟨h1, M, hM, R, hR, hb⟩
    refine ⟨⟨fun n hn => h1 n (by omega), M, hM, R, hR, fun n => ?_⟩, h1 0 (by norm_num)⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : F ((0 : ℕ) : ℤ) = 0 := h1 0 (by norm_num)
      rw [this]; simpa using hM.le
    · exact hb n hn
  · rintro ⟨⟨h1, M, hM, R, hR, hb⟩, h0⟩
    refine ⟨fun n hn => ?_, M, hM, R, hR, fun n _ => hb n⟩
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
    · exact h1 n h
    · exact h0

/-- The subring of formal power series with geometrically bounded coefficients
(i.e. the convergent power series). -/
def convergentSeries : Subring ℂ⟦X⟧ where
  carrier := {φ | ∃ M > 0, ∃ R > 0, ∀ n, ‖PowerSeries.coeff n φ‖ ≤ M * R ^ n}
  zero_mem' := ⟨1, one_pos, 1, one_pos, fun n => by simp⟩
  one_mem' := ⟨1, one_pos, 1, one_pos, fun n => by
    rw [PowerSeries.coeff_one]; split_ifs <;> simp⟩
  neg_mem' := by
    rintro φ ⟨M, hM, R, hR, hb⟩
    exact ⟨M, hM, R, hR, fun n => by simpa using hb n⟩
  add_mem' := by
    rintro φ ψ ⟨M, hM, R, hR, hb⟩ ⟨M', hM', R', hR', hb'⟩
    refine ⟨M + M', by positivity, max R R', lt_max_of_lt_left hR, fun n => ?_⟩
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hb n).trans ?_) ((hb' n).trans ?_))
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  mul_mem' := by
    rintro φ ψ ⟨M, hM, R, hR, hb⟩ ⟨M', hM', R', hR', hb'⟩
    refine ⟨M * M', by positivity, 2 * max R R', by positivity, fun n => ?_⟩
    rw [PowerSeries.coeff_mul]
    have h1 : ∀ ij ∈ antidiagonal n, ‖PowerSeries.coeff ij.1 φ * PowerSeries.coeff ij.2 ψ‖
        ≤ M * M' * (max R R') ^ n := by
      intro ij hij
      rw [norm_mul, ← mem_antidiagonal.1 hij, pow_add]
      calc _ ≤ (M * R ^ ij.1) * (M' * R' ^ ij.2) :=
            mul_le_mul (hb _) (hb' _) (norm_nonneg _) (by positivity)
        _ ≤ (M * (max R R') ^ ij.1) * (M' * (max R R') ^ ij.2) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = _ := by ring
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, mul_pow]
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    calc _ ≤ 2 ^ n * (M * M' * max R R' ^ n) := by gcongr
      _ = _ := by ring

/-- Generating series `∑ (q-1) F(q^n) X^n` of a one-sided function. -/
def genSeries (q : ℝ) (F : ℤ → ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => ((q : ℂ) - 1) * F n

lemma coeff_genSeries (q : ℝ) (F : ℤ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (genSeries q F) = ((q : ℂ) - 1) * F n := PowerSeries.coeff_mk _ _

/-- `Φ` is `ℂ`-linear. -/
lemma genSeries_add_smul (q : ℝ) (F G : ℤ → ℂ) (c : ℂ) :
    genSeries q (fun n => F n + c * G n) = genSeries q F + c • genSeries q G := by
  ext n; simp only [map_add, map_smul, coeff_genSeries, smul_eq_mul]; ring

/-- One-sided convolution is a finite sum. -/
lemma conv_one_sided (q : ℝ) {F G : ℤ → ℂ} (hF : ∀ n < 0, F n = 0) (hG : ∀ n < 0, G n = 0) (n : ℕ) :
    conv q F G n = ((q : ℂ) - 1) * ∑ m ∈ range (n + 1), F m * G ((n - m : ℕ) : ℤ) := by
  unfold conv
  congr 1
  rw [tsum_eq_sum (s := (range (n + 1)).map Nat.castEmbedding), sum_map]
  · refine sum_congr rfl fun m hm => ?_
    have : m ≤ n := by have := mem_range.1 hm; omega
    simp [Nat.cast_sub this]
  · intro m hm
    rcases lt_or_ge m 0 with h | h
    · rw [hF m h, zero_mul]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have hk : ¬ k < n + 1 := fun hk => hm (mem_map.2 ⟨k, mem_range.2 hk, rfl⟩)
      rw [hG _ (by omega), mul_zero]

lemma conv_neg_eq_zero (q : ℝ) {F G : ℤ → ℂ} (hF : ∀ n < 0, F n = 0) (hG : ∀ n < 0, G n = 0)
    {n : ℤ} (hn : n < 0) : conv q F G n = 0 := by
  unfold conv
  have : ∀ m, F m * G (n - m) = 0 := fun m => by
    rcases lt_or_ge m 0 with h | h
    · rw [hF m h, zero_mul]
    · rw [hG _ (by omega), mul_zero]
  simp [this]

lemma genSeries_conv (q : ℝ) {F G : ℤ → ℂ} (hF : ∀ n < 0, F n = 0) (hG : ∀ n < 0, G n = 0) :
    genSeries q (conv q F G) = genSeries q F * genSeries q G := by
  ext n
  rw [coeff_genSeries, PowerSeries.coeff_mul, conv_one_sided q hF hG,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (genSeries q F) * PowerSeries.coeff j (genSeries q G)) n,
          mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_genSeries, coeff_genSeries]; ring

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma genSeries_inj {F G : ℤ → ℂ} (hF : ∀ n < 0, F n = 0) (hG : ∀ n < 0, G n = 0)
    (H : genSeries q F = genSeries q G) : F = G := by
  funext n
  rcases lt_or_ge n 0 with h | h
  · rw [hF n h, hG n h]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have := congrArg (PowerSeries.coeff k) H
    rw [coeff_genSeries, coeff_genSeries] at this
    exact mul_left_cancel₀ (q_sub_one_ne hq) this

lemma genSeries_mem_convergentSeries {F : ℤ → ℂ} (hF : MemOneSided F) : genSeries q F ∈
    convergentSeries := by
  obtain ⟨_, M, hM, R, hR, hb⟩ := hF
  refine ⟨(q - 1) * M, mul_pos (by linarith) hM, R, hR, fun n => ?_⟩
  have h1 : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [coeff_genSeries, norm_mul, h1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb n) (by linarith)

/-- One-sided function with a given generating series. -/
def ofSeries (q : ℝ) (φ : ℂ⟦X⟧) : ℤ → ℂ :=
  fun n => if 0 ≤ n then PowerSeries.coeff n.toNat φ / ((q : ℂ) - 1) else 0

omit hq in
lemma ofSeries_neg (φ : ℂ⟦X⟧) : ∀ n < 0, ofSeries q φ n = 0 := fun n hn => by
  simp [ofSeries, not_le.2 hn]

lemma genSeries_ofSeries (φ : ℂ⟦X⟧) : genSeries q (ofSeries q φ) = φ := by
  ext n
  rw [coeff_genSeries]
  simp only [ofSeries, Int.natCast_nonneg, if_true, Int.toNat_natCast]
  field_simp [q_sub_one_ne hq]

lemma memOneSided_of_genSeries {F : ℤ → ℂ} (hF : ∀ n < 0, F n = 0)
    (H : genSeries q F ∈ convergentSeries) : MemOneSided F := by
  obtain ⟨M, hM, R, hR, hb⟩ := H
  have hq1 : 0 < q - 1 := by linarith
  refine ⟨hF, M / (q - 1), by positivity, R, hR, fun n => ?_⟩
  have h1 : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have := hb n
  rw [coeff_genSeries, norm_mul, h1] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hq1]; linarith

lemma ofSeries_memOneSided {φ : ℂ⟦X⟧} (H : φ ∈ convergentSeries) : MemOneSided (ofSeries q φ) :=
  memOneSided_of_genSeries hq (ofSeries_neg φ) (by rwa [genSeries_ofSeries hq])

/-- `𝒮₀` is closed under convolution. -/
theorem conv_memOneSided {F G : ℤ → ℂ} (hF : MemOneSided F) (hG : MemOneSided G) : MemOneSided
    (conv q F G) :=
  memOneSided_of_genSeries hq (fun _ hn => conv_neg_eq_zero q hF.1 hG.1 hn) (by
    rw [genSeries_conv q hF.1 hG.1]; exact convergentSeries.mul_mem
        (genSeries_mem_convergentSeries hq hF) (genSeries_mem_convergentSeries hq hG))

end

/-- The type of elements of `𝒮₀` (for a fixed base `q > 1`). -/
def OneSided (q : ℝ) [Fact (1 < q)] : Type := {F : ℤ → ℂ // MemOneSided F}

section
variable (q : ℝ) [hq : Fact (1 < q)]

/-- `𝒮₀` corresponds to the convergent power series. -/
def oneSidedEquiv : OneSided q ≃ convergentSeries where
  toFun F := ⟨genSeries q F.1, genSeries_mem_convergentSeries hq.out F.2⟩
  invFun φ := ⟨ofSeries q φ.1, ofSeries_memOneSided hq.out φ.2⟩
  left_inv F := Subtype.ext (genSeries_inj hq.out (ofSeries_neg _) F.2.1
      (genSeries_ofSeries hq.out _))
  right_inv _φ := Subtype.ext (genSeries_ofSeries hq.out _)

/-- Theorem 5.4(ii): `(𝒮₀, +, ⋆)` is a commutative ring with identity. The next lemmas identify its
operations with pointwise addition, `⋆` and `e₀`. -/
instance : CommRing (OneSided q) := (oneSidedEquiv q).commRing

/-- Theorem 5.4(ii), (5.5): `Φ(F) = (q-1) ∑ F(q^n) X^n` is an isomorphism of `𝒮₀` onto the
convergent
power series. It is `ℂ`-linear by `genSeries_add_smul`. -/
def oneSidedRingEquiv : OneSided q ≃+* convergentSeries := (oneSidedEquiv q).ringEquiv

lemma oneSided_genSeries (F : OneSided q) : ((oneSidedRingEquiv q F : convergentSeries) : ℂ⟦X⟧) =
    genSeries q F.1 := rfl

theorem oneSided_mul (F G : OneSided q) : (F * G).1 = conv q F.1 G.1 := by
  refine genSeries_inj hq.out (F * G).2.1 (conv_memOneSided hq.out F.2 G.2).1 ?_
  rw [genSeries_conv q F.2.1 G.2.1, ← oneSided_genSeries, map_mul]; rfl

theorem oneSided_add (F G : OneSided q) : (F + G).1 = F.1 + G.1 := by
  refine genSeries_inj hq.out (F + G).2.1 (fun n hn => by simp [F.2.1 n hn, G.2.1 n hn]) ?_
  rw [← oneSided_genSeries, map_add]
  change genSeries q F.1 + genSeries q G.1 = _
  ext n; simp only [map_add, coeff_genSeries, Pi.add_apply]; ring

lemma genSeries_e0 : genSeries q (e q 0) = 1 := by
  ext n
  rw [coeff_genSeries, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e, mul_inv_cancel₀ (q_sub_one_ne hq.out)]
  · have : (n : ℤ) ≠ 0 := by omega
    simp [e, hn.ne']

theorem oneSided_one : (1 : OneSided q).1 = e q 0 := by
  refine genSeries_inj hq.out (1 : OneSided q).2.1 (fun n hn => by simp [e, hn.ne]) ?_
  rw [genSeries_e0, ← oneSided_genSeries, map_one]; rfl

/-- The character `φ(F) = (q-1) F(1)` of `𝒮₀`. -/
def evalOne : OneSided q →+* ℂ :=
  (PowerSeries.constantCoeff (R := ℂ)).comp (convergentSeries.subtype.comp
      (oneSidedRingEquiv q).toRingHom)

lemma evalOne_apply (F : OneSided q) : evalOne q F = ((q : ℂ) - 1) * F.1 0 := by
  change PowerSeries.constantCoeff (genSeries q F.1) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genSeries]; rfl

/-- `𝒮` as an ideal of `𝒮₀`. -/
def strictIdeal : Ideal (OneSided q) := RingHom.ker (evalOne q)

/-- Theorem 5.4(ii): `𝒮 = {F ∈ 𝒮₀ : F(1) = 0}`. -/
theorem mem_strictIdeal (F : OneSided q) : F ∈ strictIdeal q ↔ MemStrict F.1 := by
  rw [strictIdeal, RingHom.mem_ker, evalOne_apply, memStrict_iff, mul_eq_zero]
  simp [q_sub_one_ne hq.out, F.2]

lemma convergentSeries_C (z : ℂ) : PowerSeries.C z ∈ convergentSeries := by
  refine ⟨‖z‖ + 1, by positivity, 1, one_pos, fun n => ?_⟩
  rw [PowerSeries.coeff_C]
  split_ifs
  · simp
  · simp; positivity

/-- Theorem 5.4(ii): `𝒮` is a maximal ideal of `𝒮₀`. -/
theorem strictIdeal_isMaximal : (strictIdeal q).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective _ fun z => ?_
  refine ⟨(oneSidedRingEquiv q).symm ⟨PowerSeries.C z, convergentSeries_C z⟩, ?_⟩
  simp [evalOne]

/-- Explicit bound for the inverse of a convergent power series: if `|φ_n| ≤ M R^n` and
`a = 1/|φ_0|`, then `|(φ⁻¹)_n| ≤ a (R(1+aM))^n`. -/
lemma convergentSeries_inv_bound {φ : ℂ⟦X⟧} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hb : ∀ n, ‖PowerSeries.coeff n φ‖ ≤ M * R ^ n) (h0 : PowerSeries.constantCoeff φ ≠ 0) (n : ℕ) :
    ‖PowerSeries.coeff n φ⁻¹‖ ≤ ‖(PowerSeries.constantCoeff φ)⁻¹‖ *
      (R * (1 + ‖(PowerSeries.constantCoeff φ)⁻¹‖ * M)) ^ n := by
  set a := ‖(PowerSeries.constantCoeff φ)⁻¹‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (inv_ne_zero h0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv]
    split_ifs with hn
    · subst hn; simp [ha]
    · rw [neg_mul, norm_neg, norm_mul, ← ha]
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      have h1 : ∀ ij ∈ antidiagonal n, ‖if ij.2 < n then
          PowerSeries.coeff ij.1 φ * PowerSeries.coeff ij.2 φ⁻¹ else 0‖ ≤
          (if ij.2 < n then R ^ n * (a * M * (1 + a * M) ^ ij.2) else 0) := by
        intro ij hij
        split_ifs with hlt
        · rw [norm_mul]
          calc _ ≤ (M * R ^ ij.1) * (a * (R * (1 + a * M)) ^ ij.2) :=
                mul_le_mul (hb _) (ih _ hlt) (norm_nonneg _) (by positivity)
            _ = R ^ (ij.1 + ij.2) * (a * M * (1 + a * M) ^ ij.2) := by rw [mul_pow, pow_add]; ring
            _ = _ := by rw [mem_antidiagonal.1 hij]
        · simp
      refine (norm_sum_le_of_le _ h1).trans ?_
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i _ => if i < n then R ^ n * (a * M * (1 + a * M) ^ i) else 0) n, sum_range_succ]
      simp only [lt_irrefl, if_false, add_zero]
      rw [sum_congr rfl (fun i hi => if_pos (mem_range.1 hi)), ← mul_sum, ← mul_sum, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_geom_sum (1 + a * M) n
      rw [add_sub_cancel_left] at this
      rw [this]; linarith

/-- The inverse of a convergent power series with nonzero constant term converges. -/
lemma convergentSeries_inv {φ : ℂ⟦X⟧} (hφ : φ ∈ convergentSeries)
    (h0 : PowerSeries.constantCoeff φ ≠ 0) : φ⁻¹ ∈ convergentSeries := by
  obtain ⟨M, hM, R, hR, hb⟩ := hφ
  exact ⟨_, norm_pos_iff.2 (inv_ne_zero h0), _, by positivity,
      convergentSeries_inv_bound hM hR hb h0⟩

/-- Theorem 5.4(ii): `F ∈ 𝒮₀` is invertible if and only if `F(1) ≠ 0`. -/
theorem oneSided_isUnit_iff (F : OneSided q) : IsUnit F ↔ F.1 0 ≠ 0 := by
  have hq1 := q_sub_one_ne hq.out
  constructor
  · intro h
    have h1 := (h.map (evalOne q)).ne_zero
    rw [evalOne_apply] at h1
    exact right_ne_zero_of_mul h1
  · intro h
    have h0 : PowerSeries.constantCoeff (genSeries q F.1) ≠ 0 := by
      change evalOne q F ≠ 0
      rw [evalOne_apply]; exact mul_ne_zero hq1 h
    refine IsUnit.of_mul_eq_one
      ((oneSidedRingEquiv q).symm ⟨(genSeries q F.1)⁻¹,
          convergentSeries_inv (genSeries_mem_convergentSeries hq.out F.2) h0⟩) ?_
    apply (oneSidedRingEquiv q).injective
    rw [map_mul, map_one, RingEquiv.apply_symm_apply]
    exact Subtype.ext (PowerSeries.mul_inv_cancel _ h0)

/-- Theorem 5.4(ii), the estimate (5.8) in the proof: if `|F(q^n)| ≤ M R^n` and `F(1) ≠ 0`, the
inverse
`G` satisfies `|G(q^n)| ≤ a/(q-1) · (R(1 + a(q-1)M))^n` with `a = 1/|(q-1)F(1)|`. -/
theorem oneSided_inverse_bound {F : ℤ → ℂ} (hF : ∀ n < 0, F n = 0) {M R : ℝ} (hM : 0 < M)
    (hR : 0 < R)
    (hb : ∀ n : ℕ, ‖F n‖ ≤ M * R ^ n) (h : F 0 ≠ 0) :
    ∃ G : ℤ → ℂ, MemOneSided G ∧ conv q F G = e q 0 ∧ ∀ n : ℕ, ‖G n‖ ≤
      ‖((q : ℂ) - 1) * F 0‖⁻¹ / (q - 1) *
        (R * (1 + ‖((q : ℂ) - 1) * F 0‖⁻¹ * ((q - 1) * M))) ^ n := by
  have hq1 := q_sub_one_ne hq.out
  have hq0 : 0 < q - 1 := by linarith [hq.out]
  have hnq : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hq0.le]
  have hFS : MemOneSided F := ⟨hF, M, hM, R, hR, hb⟩
  have hc : PowerSeries.constantCoeff (genSeries q F) = ((q : ℂ) - 1) * F 0 :=
    evalOne_apply q ⟨F, hFS⟩
  have h0 : PowerSeries.constantCoeff (genSeries q F) ≠ 0 := by rw [hc]; exact mul_ne_zero hq1 h
  have hb' : ∀ n, ‖PowerSeries.coeff n (genSeries q F)‖ ≤ (q - 1) * M * R ^ n := fun n => by
    rw [coeff_genSeries, norm_mul, hnq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n) hq0.le
  have hG := ofSeries_memOneSided hq.out (convergentSeries_inv
      (genSeries_mem_convergentSeries hq.out hFS) h0)
  refine ⟨ofSeries q (genSeries q F)⁻¹, hG, ?_, fun n => ?_⟩
  · refine genSeries_inj hq.out (conv_memOneSided hq.out hFS hG).1 (fun n hn => by simp [e, hn.ne])
      ?_
    rw [genSeries_conv q hF hG.1, genSeries_ofSeries hq.out, genSeries_e0,
        PowerSeries.mul_inv_cancel _ h0]
  · have h1 := convergentSeries_inv_bound (mul_pos hq0 hM) hR hb' h0 n
    rw [hc, norm_inv] at h1
    have h2 : ofSeries q (genSeries q F)⁻¹ (n : ℤ) =
        PowerSeries.coeff n (genSeries q F)⁻¹ / ((q : ℂ) - 1) := by
      simp [ofSeries]
    rw [h2, norm_div, hnq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hq0.le

/-- Theorem 5.4(ii): every proper ideal of `𝒮₀` is contained in `𝒮`. -/
theorem proper_le_strictIdeal (J : Ideal (OneSided q)) (hJ : J ≠ ⊤) : J ≤
    strictIdeal q := fun F hF => by
  by_contra hne
  refine hJ (Ideal.eq_top_of_isUnit_mem J hF ((oneSided_isUnit_iff q F).2 fun h0 => hne ?_))
  rw [strictIdeal, RingHom.mem_ker, evalOne_apply, h0, mul_zero]

/-- Theorem 5.4(ii): `𝒮` is the *unique* maximal ideal of `𝒮₀`. -/
theorem strictIdeal_unique (J : Ideal (OneSided q)) (hJ : J.IsMaximal) : J = strictIdeal q :=
  hJ.eq_of_le (strictIdeal_isMaximal q).ne_top (proper_le_strictIdeal q J hJ.ne_top)

/-- Theorem 5.4(ii): `𝒮₀` is a local ring. -/
instance oneSided_isLocalRing : IsLocalRing (OneSided q) :=
  IsLocalRing.of_unique_max_ideal ⟨strictIdeal q, strictIdeal_isMaximal q, strictIdeal_unique q⟩

/-- The maximal ideal of the local ring `𝒮₀`, in Mathlib's sense, is `𝒮`. -/
theorem maximalIdeal_oneSided : IsLocalRing.maximalIdeal (OneSided q) = strictIdeal q :=
  strictIdeal_unique q _ (IsLocalRing.maximalIdeal.isMaximal _)

end

end QMellin
