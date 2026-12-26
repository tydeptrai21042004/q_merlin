/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin.BohnerGuseinov.Taylor
import QMellin.BohnerGuseinov.OneSided

/-!
# From Bohner–Guseinov convolution to Mellin convolution

Theorem 5.4(i) and (iii) of the paper, and Proposition 5.2(iv).

## Main results

* `T_bgConv`: `𝒯(f * g) = 𝒯f ⋆ 𝒯g`.
* `T_bijOn`: `𝒯` is a bijection from `𝒜` onto `𝒮`.
* `bgConv_no_identity`, `bgConv_not_iso`: `𝒜` has no identity and is not isomorphic to `𝒮₀`.
-/

open Finset PowerSeries

noncomputable section

namespace QMellin

/-- `(𝒯f)(q^n) = a_{n-1}(f)/(q-1)` for `n ≥ 1`, and `0` for `n ≤ 0`. -/
def T (q : ℝ) (f : ℕ → ℂ) : ℤ → ℂ :=
  fun n => if 1 ≤ n then coef q (n - 1).toNat f / ((q : ℂ) - 1) else 0

lemma T_lt_one (q : ℝ) (f : ℕ → ℂ) : ∀ n < 1, T q f n = 0 := fun n hn => by
  simp [T, not_le.2 hn]

section
variable {q : ℝ} (hq : 1 < q)
include hq

lemma T_succ (f : ℕ → ℂ) (k : ℕ) : ((q : ℂ) - 1) * T q f ((k : ℤ) + 1) = coef q k f := by
  have : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
  simp only [T, this, if_true, add_sub_cancel_right, Int.toNat_natCast]
  field_simp [q_sub_one_ne hq]

lemma genSeries_T (f : ℕ → ℂ) : genSeries q (T q f) =
    PowerSeries.X * PowerSeries.mk (fun k => coef q k f) := by
  ext n
  rw [coeff_genSeries]
  cases n with
  | zero => simp [T]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    push_cast
    exact T_succ hq f k

lemma mk_coef_bgConv (f g : ℕ → ℂ) : PowerSeries.mk (fun k => coef q k (bgConv q f g)) =
    PowerSeries.X * (PowerSeries.mk (fun k => coef q k f) *
    PowerSeries.mk (fun k => coef q k g)) := by
  ext n
  cases n with
  | zero => simp [coef_bgConv_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, coef_bgConv_succ hq,
        PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk fun k => coef q k f) *
          PowerSeries.coeff j (PowerSeries.mk fun k => coef q k g)) k]
    simp

/-- Theorem 5.4(i), identity (5.4): `𝒯(f *_{BG} g) = 𝒯f ⋆ 𝒯g`. -/
theorem T_bgConv (f g : ℕ → ℂ) : T q (bgConv q f g) = conv q (T q f) (T q g) := by
  have hn : ∀ f, ∀ n < 0, T q f n = 0 := fun f n hn => T_lt_one q f n (by omega)
  refine genSeries_inj hq (hn _) (fun n h => conv_neg_eq_zero q (hn f) (hn g) h) ?_
  rw [genSeries_conv q (hn f) (hn g), genSeries_T hq, genSeries_T hq, genSeries_T hq,
      mk_coef_bgConv hq]
  ring

omit hq in
/-- Theorem 5.4(i): `𝒯` is linear. -/
theorem T_add_mul (f g : ℕ → ℂ) (c : ℂ) :
    T q (fun n => f n + c * g n) = fun n => T q f n + c * T q g n := by
  funext n
  unfold T
  split_ifs
  · rw [coef_add_mul]; ring
  · simp

/-- Theorem 5.4(i): `𝒯` is a bijection from `𝒜` onto `𝒮`. -/
theorem T_bijOn : Set.BijOn (T q) {f | ExpType q f} {F | MemStrict F} := by
  have hq1 : 0 < q - 1 := by linarith
  have hnq : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨M, hM, R, hR, hb⟩ := (expType_iff hq f).1 hf
    refine ⟨T_lt_one q f, M / ((q - 1) * R), by positivity, R, hR, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := T_succ hq f k
    have h2 := hb k
    rw [← h1, norm_mul, hnq] at h2
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_succ]
    nlinarith
  · intro f _ g _ H
    refine ext_coef hq fun k => ?_
    rw [← T_succ hq f k, ← T_succ hq g k]
    exact congrArg (fun F : ℤ → ℂ => ((q : ℂ) - 1) * F ((k : ℤ) + 1)) H
  · rintro F ⟨h1, M, hM, R, hR, hb⟩
    refine ⟨taylor q (fun k => ((q : ℂ) - 1) * F ((k : ℤ) + 1)), (expType_iff hq _).2
      ⟨(q - 1) * M * R, by positivity, R, hR, fun k => ?_⟩, ?_⟩
    · rw [coef_taylor hq, norm_mul, hnq]
      have := hb (k + 1) (by omega)
      push_cast at this
      calc _ ≤ (q - 1) * (M * R ^ (k + 1)) := by gcongr
        _ = _ := by ring
    · funext n
      rcases lt_or_ge n 1 with h | h
      · rw [T_lt_one q _ n h, h1 n h]
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
        obtain rfl : n = (k : ℤ) + 1 := by omega
        apply mul_left_cancel₀ (q_sub_one_ne hq)
        rw [T_succ hq, coef_taylor hq]

/-- Proposition 5.2(iv): `𝒜` is closed under Bohner–Guseinov convolution. -/
theorem expType_bgConv {f g : ℕ → ℂ} (hf : ExpType q f) (hg : ExpType q g) : ExpType q
    (bgConv q f g) := by
  have toG : ∀ f, ExpType q f → PowerSeries.mk (fun k => coef q k f) ∈ convergentSeries := fun f
      hf => by
    obtain ⟨M, hM, R, hR, hb⟩ := (expType_iff hq f).1 hf
    exact ⟨M, hM, R, hR, fun n => by rw [PowerSeries.coeff_mk]; exact hb n⟩
  have hX : (PowerSeries.X : ℂ⟦X⟧) ∈ convergentSeries := ⟨1, one_pos, 1, one_pos, fun n => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  have := convergentSeries.mul_mem hX (convergentSeries.mul_mem (toG f hf) (toG g hg))
  rw [← mk_coef_bgConv hq] at this
  obtain ⟨M, hM, R, hR, hb⟩ := this
  exact (expType_iff hq _).2 ⟨M, hM, R, hR, fun k => by simpa using hb k⟩

omit hq in
lemma expType_one : ExpType q (fun _ => 1) := by
  refine ⟨fun k => if k = 0 then 1 else 0, ⟨1, one_pos, 1, one_pos, fun k => ?_⟩, fun n => ?_⟩
  · by_cases hk : k = 0 <;> simp [hk]
  · have := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    refine this.congr_fun fun k => ?_
    by_cases hk : k = 0 <;> simp [hk, h]

omit hq in
/-- Theorem 5.4(iii): `(𝒜, *_{BG})` has no (left) identity. -/
theorem bgConv_no_identity : ¬ ∃ u, ExpType q u ∧ ∀ g, ExpType q g → bgConv q u g = g := by
  rintro ⟨u, _, hu⟩
  have := congrFun (hu _ (expType_one)) 0
  simp [bgConv] at this

/-- Theorem 5.4(iii): there is no bijection `𝒜 → 𝒮₀` turning `*_{BG}` into `⋆`; in particular the
two algebras are not isomorphic. -/
theorem bgConv_not_iso : ¬ ∃ φ : (ℕ → ℂ) → (ℤ → ℂ),
    Set.BijOn φ {f | ExpType q f} {F | MemOneSided F} ∧
    ∀ f g, ExpType q f → ExpType q g → φ (bgConv q f g) = conv q (φ f) (φ g) := by
  have : Fact (1 < q) := ⟨hq⟩
  rintro ⟨φ, hφ, hmul⟩
  have he : MemOneSided (e q 0) := by rw [← oneSided_one q]; exact (1 : OneSided q).2
  obtain ⟨u, hu, hue⟩ := hφ.surjOn he
  refine bgConv_no_identity ⟨u, hu, fun g hg => hφ.injOn (expType_bgConv hq hu hg) hg ?_⟩
  rw [hmul u g hu hg, hue]
  let G : OneSided q := ⟨φ g, hφ.mapsTo hg⟩
  have h0 : (1 : OneSided q) * G = G := one_mul G
  have h1 := oneSided_mul q 1 G
  rw [h0, oneSided_one] at h1
  exact h1.symm

end

end QMellin
