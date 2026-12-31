/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.ImplicitFunction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A polynomial with given signs of all derivatives, and the barrier of a sum.
q0: e_k Q^(k)(z) = r^k (1 + sum_(i >= 1) e_k e_(k+i) (r z)^i / i!) >= r^k (1 - 1/2 - 1/4 - ..) > 0; by induction on d the value is at least r^k 2^-(d-k). near: e_1 P is strictly increasing between f and x, so e_1 P(x) = |P(x)| for x > f and -|P(x)| for x < f; and |t P^(k)(x) + Q^(k)(x)| >= |Q^(k)(x)|, because the signs are equal.

Notes on the statements. No cited theorem.

=== STATEMENTS
* q0, near : A polynomial with given signs of all derivatives, and the barrier of a sum.
* add_tm : The signs of t P + Q
-/

/-! # Marked facets exact: signed polynomial

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Polynomial

set_option linter.unusedSectionVars false

namespace PT4.Cx

theorem sgn_sq {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) (k : ℕ) : e k * e k = 1 := by rcases he k with h | h <;> rw [h] <;> norm_num

theorem sgn_abs {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) (k : ℕ) : |e k| = 1 := by rcases he k with h | h <;> rw [h] <;> simp

/-- the coefficients of Q -/
noncomputable def bq (e : ℕ → ℝ) (r : ℝ) (j : ℕ) : ℝ := e j * r ^ j * ((j.factorial : ℚ) : ℝ)⁻¹

theorem q0 {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {r z : ℝ} (r0 : 0 < r) (h : |r * z| ≤ 1 / 2) {d k : ℕ} (kd : k ≤ d) : 0 < e k * pe (bq e r) d k z := by
  have key : ∀ m, r ^ k * (1 / 2) ^ m ≤ e k * pe (bq e r) (k + m) k z := by
    intro m
    induction m with
    | zero =>
      have : pe (bq e r) (k + 0) k z = e k * r ^ k := by
        unfold pe
        rw [add_zero, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_]
        · have h0 : ((k.factorial : ℚ) : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
          unfold bq; rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, zero_add, mul_assoc, inv_mul_cancel₀ h0, mul_one]
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hj)]; simp
      rw [this, ← mul_assoc, sgn_sq he]; simp
    | succ m ih =>
      have st : pe (bq e r) (k + (m + 1)) k z = pe (bq e r) (k + m) k z + bq e r (k + m + 1) * (((k + m + 1).descFactorial k : ℚ) : ℝ) * z ^ (k + m + 1 - k) := by
        unfold pe; rw [← add_assoc, Finset.sum_range_succ _ (k + m + 1)]
      have fr : (((k + m + 1).factorial : ℚ) : ℝ)⁻¹ * (((k + m + 1).descFactorial k : ℚ) : ℝ) ≤ 1 := by
        have h1 : ((k + m + 1).descFactorial k : ℝ) ≤ ((k + m + 1).factorial : ℝ) := by
          have h2 := Nat.factorial_mul_descFactorial (show k ≤ k + m + 1 by omega)
          have h3 := Nat.factorial_pos (k + m + 1 - k)
          exact_mod_cast (by nlinarith : (k + m + 1).descFactorial k ≤ (k + m + 1).factorial)
        have h4 : (0 : ℝ) < ((k + m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        rw [Rat.cast_natCast, Rat.cast_natCast, inv_mul_le_iff₀ h4, mul_one]; exact h1
      have fr0 : 0 ≤ (((k + m + 1).factorial : ℚ) : ℝ)⁻¹ * (((k + m + 1).descFactorial k : ℚ) : ℝ) := by
        rw [Rat.cast_natCast, Rat.cast_natCast]; positivity
      have e1 : k + m + 1 - k = m + 1 := by omega
      have bd : |bq e r (k + m + 1) * (((k + m + 1).descFactorial k : ℚ) : ℝ) * z ^ (k + m + 1 - k)| ≤ r ^ k * (1 / 2) ^ (m + 1) := by
        have e2 : bq e r (k + m + 1) * (((k + m + 1).descFactorial k : ℚ) : ℝ) * z ^ (k + m + 1 - k) = e (k + m + 1) * ((((k + m + 1).factorial : ℚ) : ℝ)⁻¹ * (((k + m + 1).descFactorial k : ℚ) : ℝ)) * (r ^ k * (r * z) ^ (m + 1)) := by
          rw [e1]; unfold bq; rw [mul_pow, show k + m + 1 = k + (m + 1) by omega, pow_add]; ring
        rw [e2, abs_mul, abs_mul, sgn_abs he, one_mul, abs_of_nonneg fr0, abs_mul, abs_of_pos (pow_pos r0 k), abs_pow]
        have h5 : |r * z| ^ (m + 1) ≤ (1 / 2) ^ (m + 1) := pow_le_pow_left₀ (abs_nonneg _) h _
        have h6 : 0 ≤ r ^ k * |r * z| ^ (m + 1) := by positivity
        exact (mul_le_of_le_one_left h6 fr).trans (mul_le_mul_of_nonneg_left h5 (pow_pos r0 k).le)
      have bd' : -(r ^ k * (1 / 2) ^ (m + 1)) ≤ e k * (bq e r (k + m + 1) * (((k + m + 1).descFactorial k : ℚ) : ℝ) * z ^ (k + m + 1 - k)) := by
        refine (neg_le_neg bd).trans ?_
        have := neg_abs_le (e k * (bq e r (k + m + 1) * (((k + m + 1).descFactorial k : ℚ) : ℝ) * z ^ (k + m + 1 - k)))
        rwa [abs_mul, sgn_abs he, one_mul] at this
      rw [st, mul_add]
      have : r ^ k * (1 / 2) ^ m = r ^ k * (1 / 2) ^ (m + 1) + r ^ k * (1 / 2) ^ (m + 1) := by rw [pow_succ]; ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le kd
  exact lt_of_lt_of_le (by positivity) (key m)

theorem pe_lin (a b : ℕ → ℝ) (t : ℝ) (d k : ℕ) (z : ℝ) : pe (fun j => t * a j + b j) d k z = t * pe a d k z + pe b d k z := by
  unfold pe; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- the signs of t P + Q -/
theorem add_tm {e : ℕ → ℝ} {a b : ℕ → ℝ} {t x : ℝ} (t0 : 0 < t) {d : ℕ} (h : x ∈ Tm (pl a d) e d) (h' : x ∈ Tm (pl b d) e d) : x ∈ Tm (pl (fun j => t * a j + b j) d) e d := by
  rw [pl_tm] at *
  intro k k1 kd
  rw [pe_lin]
  have := mul_pos t0 (h k k1 kd)
  have := h' k k1 kd
  linarith

theorem inv_le {p q c : ℝ} (hc : c = 1 ∨ c = -1) (h : 0 < c * p) (h' : 0 ≤ c * q) : |(q + p)⁻¹| ≤ |p⁻¹| := by
  rw [abs_inv, abs_inv]
  have p0 : 0 < |p| := abs_pos.2 fun q => by rw [q, mul_zero] at h; exact lt_irrefl _ h
  refine inv_anti₀ p0 ?_
  rcases hc with r | r <;> rw [r] at h h'
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

/-- **THE BARRIER AWAY FROM THE ROOT** -/
theorem near {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {a b : ℕ → ℝ} {t f x : ℝ} (t0 : 0 < t) {d : ℕ} (d1 : 1 ≤ d) (hf : f ∈ Tm (pl a d) e d) (f0 : pe a d 0 f = 0) (hx : x ∈ Tm (pl a d) e d) (hb : x ∈ Tm (pl b d) e d)
    (big : |pe b d 0 x| + |x| + ∑ k ∈ Finset.Ico 1 d, |(pe b d k x)⁻¹| < t * |pe a d 0 x|) :
    (f < x → 0 < Br (pl (fun j => t * a j + b j) d) e d x) ∧ (x < f → Br (pl (fun j => t * a j + b j) d) e d x < 0) := by
  have hS : |∑ k ∈ Finset.Ico 1 d, -(e (k + 1) * (pe (fun j => t * a j + b j) d k x)⁻¹)| ≤ ∑ k ∈ Finset.Ico 1 d, |(pe b d k x)⁻¹| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [abs_neg, abs_mul, sgn_abs he, one_mul, pe_lin]
    refine inv_le (he k) (pl_tm.1 hb k hk.1 hk.2.le) ?_
    have := mul_pos t0 (pl_tm.1 hx k hk.1 hk.2.le)
    linarith
  have hS' := abs_le.1 hS
  have h1 := abs_le.1 (le_refl |e 1 * pe b d 0 x|)
  rw [abs_mul, sgn_abs he, one_mul] at h1
  have h2 := abs_le.1 (le_refl |x|)
  have dg := pl_deg a d
  constructor
  · intro fx
    have m := dv_mono (k := 0) he dg hf hx fx d1
    rw [pl_dv, pl_dv, f0, mul_zero, zero_add] at m
    have a1 : |pe a d 0 x| = e 1 * pe a d 0 x := by rw [← abs_of_pos m, abs_mul, sgn_abs he, one_mul]
    rw [pl_br, pe_lin]
    rw [a1] at big
    have : e 1 * (t * pe a d 0 x + pe b d 0 x) = t * (e 1 * pe a d 0 x) + e 1 * pe b d 0 x := by ring
    rw [this]; linarith [h1.1, h2.1, hS'.1]
  · intro fx
    have m := dv_mono (k := 0) he dg hx hf fx d1
    rw [pl_dv, pl_dv, f0, mul_zero, zero_add] at m
    have a1 : |pe a d 0 x| = -(e 1 * pe a d 0 x) := by rw [← abs_of_neg m, abs_mul, sgn_abs he, one_mul]
    rw [pl_br, pe_lin]
    rw [a1] at big
    have : e 1 * (t * pe a d 0 x + pe b d 0 x) = t * (e 1 * pe a d 0 x) + e 1 * pe b d 0 x := by ring
    rw [this]; linarith [h1.2, h2.2, hS'.2]

end PT4.Cx
