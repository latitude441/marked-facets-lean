/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
P is a real polynomial of degree at most d, d >= 1, e_k is 1 or -1. `Tm P e d`: the z with e_k P^(k)(z) > 0 for k = 1, .., d.

A polynomial of one variable, signs of all derivatives, and a barrier.
Convex: go down from k = d; on the set for k + 1, .., d the function P^(k) is strictly monotone. Increasing: on Tm the function e_(k+1) P^(k) increases and P^(k) keeps its sign, so -e_(k+1) / P^(k) increases. Zero: go from a point z0 of Tm to the right. If all points to the right are in Tm, the term z makes Br positive, and the other terms do not decrease. Else let b be the first point not in Tm; some P^(k)(b) = 0 with k < d, so the term of k is not bounded, and it is at least its value at z0, so it goes to + infinity. The same to the left. Then the intermediate value theorem.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Tm, tm_conv, Br, br_mono, br_root : A polynomial of one variable, signs of all derivatives, and a barrier. P is a real polynomial of degree at most d, d >= 1, e_k is 1 or -1. `Tm P e d`: the z with e_k P^(k)(z) > 0 for k = 1, .., d.
* br_up : To the right of a point of Tm there is a point with a positive value
-/

/-! # Marked facets exact: derivative signs

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Polynomial

set_option linter.unusedSectionVars false

namespace PT4.Cx

/-- the k-th derivative -/
noncomputable abbrev dv (P : ℝ[X]) (k : ℕ) : ℝ[X] := derivative^[k] P

theorem dv_succ (P : ℝ[X]) (k : ℕ) : derivative (dv P k) = dv P (k + 1) := (Function.iterate_succ_apply' _ _ _).symm

/-- the points where all derivatives k = 1, .., d have the signs e_k -/
def Tm (P : ℝ[X]) (e : ℕ → ℝ) (d : ℕ) : Set ℝ := {z | ∀ k, 1 ≤ k → k ≤ d → 0 < e k * (dv P k).eval z}

variable {P : ℝ[X]} {e : ℕ → ℝ} {d : ℕ}

theorem mono_of {Q : ℝ[X]} {c a b : ℝ} (ab : a < b) (h : ∀ z ∈ Set.Icc a b, 0 < c * (derivative Q).eval z) : c * Q.eval a < c * Q.eval b := by
  have hc : ContinuousOn (fun z => c * Q.eval z) (Set.Icc a b) := (continuous_const.mul Q.continuous).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hc (fun z hz => ?_) (Set.left_mem_Icc.2 ab.le) (Set.right_mem_Icc.2 ab.le) ab
  rw [interior_Icc] at hz
  have : deriv (fun z => c * Q.eval z) z = c * (derivative Q).eval z := by
    rw [deriv_const_mul _ Q.differentiableAt, Polynomial.deriv]
  rw [this]; exact h z (Set.Ioo_subset_Icc_self hz)

/-- between two points of the set all points are in the set -/
theorem tm_conv (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) {a b z : ℝ} (ha : a ∈ Tm P e d) (hb : b ∈ Tm P e d) (az : a ≤ z) (zb : z ≤ b) : z ∈ Tm P e d := by
  have key : ∀ m k, k + m = d → 1 ≤ k → ∀ z ∈ Set.Icc a b, 0 < e k * (dv P k).eval z := by
    intro m
    induction m with
    | zero =>
      intro k hk k1 z _
      obtain rfl : k = d := by omega
      have h0 : (dv P (k + 1)) = 0 := Polynomial.iterate_derivative_eq_zero (by omega)
      have h1 : (dv P k).natDegree = 0 := Polynomial.derivative_eq_zero.1 (by rw [dv_succ]; exact h0)
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h1
      have := ha k k1 le_rfl
      rw [← hc, eval_C] at this ⊢; exact this
    | succ m ih =>
      intro k hk k1 z hz
      have ih' := ih (k + 1) (by omega) (by omega)
      rcases eq_or_lt_of_le hz.1 with r | r
      · rw [← r]; exact ha k k1 (by omega)
      rcases eq_or_lt_of_le hz.2 with r' | r'
      · rw [r']; exact hb k k1 (by omega)
      have pa := ha k k1 (by omega)
      have pb := hb k k1 (by omega)
      have m1 : e (k + 1) * (dv P k).eval a < e (k + 1) * (dv P k).eval z := mono_of r fun w hw => by rw [dv_succ]; exact ih' w ⟨hw.1, hw.2.trans hz.2⟩
      have m2 : e (k + 1) * (dv P k).eval z < e (k + 1) * (dv P k).eval b := mono_of r' fun w hw => by rw [dv_succ]; exact ih' w ⟨hz.1.trans hw.1, hw.2⟩
      rcases he k with h | h <;> rcases he (k + 1) with h' | h' <;> rw [h] at pa pb ⊢ <;> rw [h'] at m1 m2 <;> linarith
  exact fun k k1 kd => key (d - k) k (by omega) k1 z ⟨az, zb⟩

theorem dv_mono (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) {a b : ℝ} (ha : a ∈ Tm P e d) (hb : b ∈ Tm P e d) (ab : a < b) {k : ℕ} (kd : k + 1 ≤ d) : e (k + 1) * (dv P k).eval a < e (k + 1) * (dv P k).eval b :=
  mono_of ab fun z hz => by rw [dv_succ]; exact tm_conv he hd ha hb hz.1 hz.2 (k + 1) (by omega) kd

/-- one term of the barrier -/
noncomputable def tr (P : ℝ[X]) (e : ℕ → ℝ) (k : ℕ) (z : ℝ) : ℝ := -(e (k + 1) * ((dv P k).eval z)⁻¹)

theorem tr_mono (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) {a b : ℝ} (ha : a ∈ Tm P e d) (hb : b ∈ Tm P e d) (ab : a < b) {k : ℕ} (k1 : 1 ≤ k) (kd : k + 1 ≤ d) : tr P e k a < tr P e k b := by
  have m := dv_mono he hd ha hb ab kd
  have pa := ha k k1 (by omega)
  have pb := hb k k1 (by omega)
  unfold tr
  set p := (dv P k).eval a
  set q := (dv P k).eval b
  have pq : 0 < p * q := by
    have := mul_pos pa pb
    rcases he k with h | h <;> rw [h] at this <;> nlinarith
  have p0 : p ≠ 0 := left_ne_zero_of_mul pq.ne'
  have q0 : q ≠ 0 := right_ne_zero_of_mul pq.ne'
  have : -(e (k + 1) * q⁻¹) - -(e (k + 1) * p⁻¹) = (e (k + 1) * q - e (k + 1) * p) / (p * q) := by field_simp; ring
  have h2 : 0 < (e (k + 1) * q - e (k + 1) * p) / (p * q) := div_pos (by linarith) pq
  linarith

/-- the barrier function -/
noncomputable def Br (P : ℝ[X]) (e : ℕ → ℝ) (d : ℕ) (z : ℝ) : ℝ := e 1 * P.eval z + z + ∑ k ∈ Finset.Ico 1 d, tr P e k z

theorem br_parts (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) (d1 : 1 ≤ d) {a b : ℝ} (ha : a ∈ Tm P e d) (hb : b ∈ Tm P e d) (ab : a < b) :
    e 1 * P.eval a < e 1 * P.eval b ∧ ∀ k ∈ Finset.Ico 1 d, tr P e k a < tr P e k b :=
  ⟨dv_mono (k := 0) he hd ha hb ab d1, fun k hk => tr_mono he hd ha hb ab (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2⟩

theorem br_mono (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) (d1 : 1 ≤ d) {a b : ℝ} (ha : a ∈ Tm P e d) (hb : b ∈ Tm P e d) (ab : a < b) : Br P e d a < Br P e d b := by
  obtain ⟨h1, h2⟩ := br_parts he hd d1 ha hb ab
  have := Finset.sum_le_sum fun k hk => (h2 k hk).le
  unfold Br; linarith

theorem tm_open (P : ℝ[X]) (e : ℕ → ℝ) (d : ℕ) : IsOpen (Tm P e d) := by
  have : Tm P e d = ⋂ k ∈ Finset.Icc 1 d, {z | 0 < e k * (dv P k).eval z} := by
    ext z; simp only [Tm, Set.mem_iInter, Finset.mem_Icc]
    exact ⟨fun h k hk => h k hk.1 hk.2, fun h k h1 h2 => h k ⟨h1, h2⟩⟩
  rw [this]
  exact isOpen_biInter_finset fun k _ => isOpen_lt continuous_const (continuous_const.mul (dv P k).continuous)

theorem tr_cont {k : ℕ} (k1 : 1 ≤ k) (kd : k ≤ d) : ContinuousOn (tr P e k) (Tm P e d) := by
  unfold tr
  exact (continuousOn_const.mul ((dv P k).continuous.continuousOn.inv₀ fun z hz h => by have := hz k k1 kd; rw [h, mul_zero] at this; exact lt_irrefl _ this)).neg

theorem br_cont : ContinuousOn (Br P e d) (Tm P e d) := by
  unfold Br
  refine ((continuousOn_const.mul P.continuous.continuousOn).add continuousOn_id).add (continuousOn_finsetSum _ fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  exact tr_cont hk.1 hk.2.le

/-- to the right of a point of Tm there is a point with a positive value -/
theorem br_up (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) (d1 : 1 ≤ d) {a : ℝ} (ha : a ∈ Tm P e d) : ∃ b ∈ Tm P e d, a ≤ b ∧ 0 ≤ Br P e d b := by
  by_contra H
  push Not at H
  -- K bounds the part of the sum at a
  let K : ℝ := |e 1 * P.eval a| + |a| + ∑ k ∈ Finset.Ico 1 d, |tr P e k a|
  have K0 : 0 ≤ K := by positivity
  have T0 : ∀ k ∈ Finset.Ico 1 d, |tr P e k a| ≤ ∑ k ∈ Finset.Ico 1 d, |tr P e k a| := fun _ hk => Finset.single_le_sum (f := fun k => |tr P e k a|) (fun _ _ => abs_nonneg _) hk
  -- the bound of the points
  have bd : ∀ b ∈ Tm P e d, a ≤ b → b < K + 1 := fun b hb ab => by
    rcases eq_or_lt_of_le ab with r | r
    · have := le_abs_self a
      have h1 : 0 ≤ ∑ k ∈ Finset.Ico 1 d, |tr P e k a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 := abs_nonneg (e 1 * P.eval a)
      simp only [K]; linarith
    · have h := H b hb ab
      obtain ⟨h1, h2⟩ := br_parts he hd d1 ha hb r
      have h3 := Finset.sum_le_sum fun k hk => (h2 k hk).le
      have h4 : -(∑ k ∈ Finset.Ico 1 d, |tr P e k a|) ≤ ∑ k ∈ Finset.Ico 1 d, tr P e k a := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => neg_abs_le _
      have h5 := neg_abs_le (e 1 * P.eval a)
      have h6 := abs_nonneg a
      unfold Br at h; simp only [K]; linarith
  -- each term is bounded on the points of Tm to the right
  have tb : ∀ b ∈ Tm P e d, a < b → ∀ k ∈ Finset.Ico 1 d, |tr P e k b| ≤ 3 * K := fun b hb r k hk => by
    have h := H b hb r.le
    obtain ⟨h1, h2⟩ := br_parts he hd d1 ha hb r
    have h3 := Finset.sum_le_sum (s := (Finset.Ico 1 d).erase k) fun k hk => (h2 k (Finset.mem_of_mem_erase hk)).le
    have h4 : -(∑ k ∈ Finset.Ico 1 d, |tr P e k a|) ≤ ∑ j ∈ (Finset.Ico 1 d).erase k, tr P e j a := by
      refine le_trans (neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _) fun _ _ _ => abs_nonneg _)) ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => neg_abs_le _
    have h5 := neg_abs_le (e 1 * P.eval a)
    have h6 := neg_abs_le a
    have h7 := Finset.add_sum_erase _ (fun k => tr P e k b) hk
    have h8 := h2 k hk
    have h9 := T0 k hk
    have h10 := neg_abs_le (tr P e k a)
    have h11 := abs_nonneg (e 1 * P.eval a)
    have h12 := abs_nonneg a
    unfold Br at h
    rw [abs_le]; constructor <;> simp only [K] <;> linarith
  -- all points to the right are in Tm
  have all : ∀ b, a ≤ b → b ∈ Tm P e d := by
    by_contra q
    push Not at q
    obtain ⟨b0, ab0, hb0⟩ := q
    let X : Set ℝ := {b | a ≤ b ∧ b ∉ Tm P e d}
    have Xc : IsClosed X := (isClosed_Ici (a := a)).inter (tm_open P e d).isClosed_compl
    have Xb : BddBelow X := ⟨a, fun b hb => hb.1⟩
    obtain ⟨c1, c2⟩ : sInf X ∈ X := Xc.csInf_mem ⟨b0, ab0, hb0⟩ Xb
    set c := sInf X
    have ac : a < c := lt_of_le_of_ne c1 fun h => c2 (h ▸ ha)
    have inT : ∀ z, a ≤ z → z < c → z ∈ Tm P e d := fun z h1 h2 => by
      by_contra q; exact absurd (csInf_le Xb (show z ∈ X from ⟨h1, q⟩)) (not_le.2 h2)
    -- limits from the left
    have cl : ∀ k, 1 ≤ k → k ≤ d → 0 ≤ e k * (dv P k).eval c := fun k k1 kd => by
      have hc : Continuous fun z => e k * (dv P k).eval z := continuous_const.mul (dv P k).continuous
      refine ge_of_tendsto ((hc.tendsto c).mono_left (nhdsWithin_le_nhds (s := Set.Iio c))) ?_
      filter_upwards [Ioo_mem_nhdsLT ac] with z hz
      exact (inT z hz.1.le hz.2 k k1 kd).le
    obtain ⟨k, k1, kd, hk⟩ : ∃ k, 1 ≤ k ∧ k ≤ d ∧ (dv P k).eval c = 0 := by
      by_contra q; push Not at q
      refine c2 fun k k1 kd => lt_of_le_of_ne (cl k k1 kd) fun h => ?_
      rcases mul_eq_zero.1 h.symm with r | r
      · rcases he k with r' | r' <;> rw [r'] at r <;> norm_num at r
      · exact q k k1 kd r
    -- k < d
    have kd' : k < d := lt_of_le_of_ne kd fun h => by
      subst h
      have h0 : dv P (k + 1) = 0 := Polynomial.iterate_derivative_eq_zero (by omega)
      have h1 : (dv P k).natDegree = 0 := Polynomial.derivative_eq_zero.1 (by rw [dv_succ]; exact h0)
      obtain ⟨w, hw⟩ := Polynomial.natDegree_eq_zero.1 h1
      have h2 := ha k k1 le_rfl
      rw [← hw, eval_C] at h2 hk; rw [hk, mul_zero] at h2; exact lt_irrefl _ h2
    -- near c the term is large
    have hc : Filter.Tendsto (fun z => |(dv P k).eval z| * (3 * K + 1)) (nhdsWithin c (Set.Iio c)) (nhds 0) := by
      have : Continuous fun z => |(dv P k).eval z| * (3 * K + 1) := ((dv P k).continuous.abs).mul continuous_const
      have h := (this.tendsto c).mono_left (nhdsWithin_le_nhds (s := Set.Iio c))
      simpa [hk] using h
    obtain ⟨z, hz1, hz2⟩ := ((hc.eventually (gt_mem_nhds (zero_lt_one))).and (Ioo_mem_nhdsLT ac)).exists
    have zT := inT z hz2.1.le hz2.2
    have h1 := tb z zT hz2.1 k (Finset.mem_Ico.2 ⟨k1, kd'⟩)
    have p0 : (dv P k).eval z ≠ 0 := fun h => by have := zT k k1 kd; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have h2 : |tr P e k z| * |(dv P k).eval z| = 1 := by
      unfold tr; rw [abs_neg, abs_mul, abs_inv, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 p0), mul_one]
      rcases he (k + 1) with r | r <;> rw [r] <;> simp
    have h3 : 0 < |(dv P k).eval z| := abs_pos.2 p0
    nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]
  have := bd (K + 1 + |a|) (all _ (by have := le_abs_self a; linarith)) (by have := le_abs_self a; linarith)
  have h := abs_nonneg a
  linarith

/-! ## The reflection z -> -z -/
/-- the reflected polynomial -/
noncomputable def rf (P : ℝ[X]) : ℝ[X] := -(P.comp (-X))

theorem rf_eval (P : ℝ[X]) (z : ℝ) : (rf P).eval z = -P.eval (-z) := by simp [rf]

/-- the reflected signs -/
def re (e : ℕ → ℝ) (k : ℕ) : ℝ := -((-1) ^ k * e k)

theorem rf_dv (P : ℝ[X]) (k : ℕ) (z : ℝ) : (dv (rf P) k).eval z = -((-1) ^ k * (dv P k).eval (-z)) := by
  have : dv (rf P) k = -(C ((-1 : ℝ) ^ k) * (dv P k).comp (-X)) := by
    induction k with
    | zero => simp [rf, dv]
    | succ k ih =>
      rw [← dv_succ, ih, ← dv_succ P k, derivative_neg, derivative_C_mul, derivative_comp, pow_succ]
      simp only [derivative_X, map_mul, map_neg, map_one]; ring
  rw [this]; simp

theorem rf_tm {z : ℝ} : z ∈ Tm (rf P) (re e) d ↔ -z ∈ Tm P e d := by
  refine forall_congr' fun k => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  rw [rf_dv]
  have : re e k * -((-1) ^ k * (dv P k).eval (-z)) = e k * (dv P k).eval (-z) := by
    unfold re
    have h : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (e k * (dv P k).eval (-z)) * h
  rw [this]

theorem rf_br (z : ℝ) : Br (rf P) (re e) d z = -Br P e d (-z) := by
  have ht : ∀ k, tr (rf P) (re e) k z = -tr P e k (-z) := fun k => by
    unfold tr; rw [rf_dv]; unfold re
    have h : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h' : ((-1 : ℝ) ^ k)⁻¹ = (-1) ^ k := (eq_inv_of_mul_eq_one_left h).symm
    rw [inv_neg, mul_inv, h', pow_succ]
    linear_combination (e (k + 1) * ((dv P k).eval (-z))⁻¹) * h
  unfold Br
  rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_neg_distrib, rf_eval]
  unfold re; ring

theorem br_down (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) (d1 : 1 ≤ d) {a : ℝ} (ha : a ∈ Tm P e d) : ∃ b ∈ Tm P e d, b ≤ a ∧ Br P e d b ≤ 0 := by
  have he' : ∀ k, re e k = 1 ∨ re e k = -1 := fun k => by
    unfold re; rcases neg_one_pow_eq_or ℝ k with h | h <;> rcases he k with h' | h' <;> rw [h, h'] <;> norm_num
  have hd' : (rf P).natDegree ≤ d := by
    unfold rf; rw [natDegree_neg]
    refine natDegree_comp_le.trans ?_
    rw [natDegree_neg, natDegree_X, mul_one]; exact hd
  obtain ⟨b, h1, h2, h3⟩ := br_up he' hd' d1 (a := -a) (rf_tm.2 (by rwa [neg_neg]))
  exact ⟨-b, rf_tm.1 h1, by linarith, by rw [rf_br] at h3; linarith⟩

/-- **THE BARRIER HAS EXACTLY ONE ZERO IN THE SIGN SET** -/
theorem br_root (he : ∀ k, e k = 1 ∨ e k = -1) (hd : P.natDegree ≤ d) (d1 : 1 ≤ d) (h : (Tm P e d).Nonempty) : ∃! z, z ∈ Tm P e d ∧ Br P e d z = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb, ab, vb⟩ := br_up he hd d1 ha
  obtain ⟨c, hc, ca, vc⟩ := br_down he hd d1 ha
  have cb : c ≤ b := ca.trans ab
  have sub : Set.Icc c b ⊆ Tm P e d := fun z hz => tm_conv he hd hc hb hz.1 hz.2
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc cb (br_cont.mono sub) ⟨vc, vb⟩
  refine ⟨z, ⟨sub hz, hz0⟩, fun w hw => ?_⟩
  rcases lt_trichotomy w z with r | r | r
  · have := br_mono he hd d1 hw.1 (sub hz) r; rw [hw.2, hz0] at this; exact absurd this (lt_irrefl _)
  · exact r
  · have := br_mono he hd d1 (sub hz) hw.1 r; rw [hw.2, hz0] at this; exact absurd this (lt_irrefl _)

end PT4.Cx
