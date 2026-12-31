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
# Appendix A: the hole and the rim of the cap E

PRINTED (Appendix A, after the table of the caps): "For a column ξ between its neighbours ξ⁻ < ξ < ξ⁺ let E(ξ,j) = (x-ξ⁻)(x-ξ⁺)/((ξ-ξ⁻)(ξ⁺-ξ)) + ½(z-j)(z-j-1). For 1 ≤ j ≤ M-2 its hole is {(ξ,j),(ξ,j+1)} and its rim is {(ξ^±,j),(ξ^±,j+1),(ξ,j-1),(ξ,j+2)}."

HAND PROOF. The first term is -1 at ξ, 0 at ξ⁻ and ξ⁺, and positive at each other column, because all other columns are outside [ξ⁻, ξ⁺]. The second term at an integer z is 0 for z = j, j+1, is 1 for z = j-1, j+2, and is at least 3 for all other z. So the sum is negative only at ξ with z = j, j+1. It is 0 only for ξ^± with z = j, j+1, and for ξ with z = j-1, j+2. It is positive at all other cells. For 1 ≤ j ≤ M-2 all these rows are in 0, …, M.

LEAN. `capE` is the printed function. The columns are c 0 < … < c ℓ, real numbers, with ξ = c t and 1 ≤ t ≤ ℓ-1; the rows are the integers 0, …, M. `capE_hole_rim` says at which cells the value is negative (the hole) and at which it is 0 (the rim). `capE_is_cap` says that the function is a combination of 1, x, x², z, z² with positive coefficients at x² and z².

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `capE_hole_rim` SAME. `capE_is_cap` SAME.
-/

namespace MarkedFacets.Remarks

/-- The value of the cap `E(ξ, j)` at the point with the columns `x` and `z`; `ξ⁻ < ξ < ξ⁺` are neighbouring columns. -/
noncomputable def capE (ξm ξ ξp j x z : ℝ) : ℝ := (x - ξm) * (x - ξp) / ((ξ - ξm) * (ξp - ξ)) + (z - j) * (z - j - 1) / 2

/-- `E(ξ, j)` is the restriction to `X = x²`, `Z = z²` of an affine function of `(x, X, z, Z)` with positive coefficients at `X` and at `Z`: it is a cap. -/
theorem capE_is_cap {ξm ξ ξp : ℝ} (h : ξm < ξ) (h' : ξ < ξp) (j : ℝ) :
    ∃ a b c e f : ℝ, 0 < c ∧ 0 < f ∧ ∀ x z, capE ξm ξ ξp j x z = a + b * x + c * x ^ 2 + e * z + f * z ^ 2 := by
  have p : 0 < (ξ - ξm) * (ξp - ξ) := mul_pos (sub_pos.2 h) (sub_pos.2 h')
  refine ⟨ξm * ξp / ((ξ - ξm) * (ξp - ξ)) + j * (j + 1) / 2, -(ξm + ξp) / ((ξ - ξm) * (ξp - ξ)), 1 / ((ξ - ξm) * (ξp - ξ)), -(2 * j + 1) / 2, 1 / 2, one_div_pos.2 p, by norm_num, fun x z => ?_⟩
  unfold capE; field_simp; ring

/-- The product of two consecutive integers, halved: `0` at `0, 1`, `1` at `-1, 2`, at least `3` elsewhere. -/
theorem half_product (n : ℤ) : (n = 0 ∨ n = 1) ∧ ((n : ℝ) * (n - 1) / 2 = 0) ∨ (n = -1 ∨ n = 2) ∧ ((n : ℝ) * (n - 1) / 2 = 1) ∨ (n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1 ∧ n ≠ 2) ∧ 3 ≤ (n : ℝ) * (n - 1) / 2 := by
  by_cases h0 : n = 0; · subst h0; left; simp
  by_cases h1 : n = 1; · subst h1; left; simp
  by_cases h2 : n = -1; · subst h2; right; left; norm_num
  by_cases h3 : n = 2; · subst h3; right; left; norm_num
  right; right
  refine ⟨⟨h0, h1, h2, h3⟩, ?_⟩
  have : 6 ≤ n * (n - 1) := by
    rcases lt_or_ge n 0 with k | k
    · have : n ≤ -2 := by omega
      nlinarith
    · have : 3 ≤ n := by omega
      nlinarith
  have : (6 : ℝ) ≤ n * (n - 1) := by exact_mod_cast this
  linarith

/-- **The hole and the rim of `E(ξ, j)`.** The columns are `c 0 < … < c ℓ`, the rows are the integers `0, …, M`, `ξ = c t` is not the first or the last column, and `1 ≤ j ≤ M - 2`. -/
theorem capE_hole_rim {l M : ℕ} {c : ℕ → ℝ} (hc : ∀ s s', s < s' → s' ≤ l → c s < c s') {t : ℕ} (ht : 1 ≤ t) (tl : t + 1 ≤ l) {j : ℕ} (hj : 1 ≤ j) (jM : j + 2 ≤ M) :
    (∀ s ≤ l, ∀ i ≤ M, capE (c (t - 1)) (c t) (c (t + 1)) j (c s) i < 0 ↔ s = t ∧ (i = j ∨ i = j + 1)) ∧
    (∀ s ≤ l, ∀ i ≤ M, capE (c (t - 1)) (c t) (c (t + 1)) j (c s) i = 0 ↔
      ((s = t - 1 ∨ s = t + 1) ∧ (i = j ∨ i = j + 1)) ∨ (s = t ∧ (i = j - 1 ∨ i = j + 2))) ∧
    t - 1 ≤ l ∧ j - 1 ≤ M := by
  have m1 := hc (t - 1) t (by omega) (by omega)
  have m2 := hc t (t + 1) (by omega) tl
  have p : 0 < (c t - c (t - 1)) * (c (t + 1) - c t) := mul_pos (sub_pos.2 m1) (sub_pos.2 m2)
  -- the first summand at the columns
  have A : ∀ s ≤ l, (s = t ∧ (c s - c (t - 1)) * (c s - c (t + 1)) / ((c t - c (t - 1)) * (c (t + 1) - c t)) = -1) ∨
      ((s = t - 1 ∨ s = t + 1) ∧ (c s - c (t - 1)) * (c s - c (t + 1)) / ((c t - c (t - 1)) * (c (t + 1) - c t)) = 0) ∨
      ((s ≠ t ∧ s ≠ t - 1 ∧ s ≠ t + 1) ∧ 0 < (c s - c (t - 1)) * (c s - c (t + 1)) / ((c t - c (t - 1)) * (c (t + 1) - c t))) := fun s hs => by
    by_cases a : s = t
    · subst a; left; refine ⟨rfl, ?_⟩
      rw [div_eq_iff p.ne']; ring
    by_cases b : s = t - 1
    · right; left; refine ⟨.inl b, ?_⟩; rw [b]; simp
    by_cases d : s = t + 1
    · right; left; refine ⟨.inr d, ?_⟩; rw [d]; simp
    right; right; refine ⟨⟨a, b, d⟩, div_pos ?_ p⟩
    rcases lt_or_ge s t with k | k
    · have k1 := hc s (t - 1) (by omega) (by omega)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have k1 := hc (t + 1) s (by omega) hs
      exact mul_pos (by linarith) (by linarith)
  -- the second summand at the rows
  have B : ∀ i : ℕ, ((i = j ∨ i = j + 1) ∧ ((i : ℝ) - j) * ((i : ℝ) - j - 1) / 2 = 0) ∨ ((i = j - 1 ∨ i = j + 2) ∧ ((i : ℝ) - j) * ((i : ℝ) - j - 1) / 2 = 1) ∨
      ((i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j - 1 ∧ i ≠ j + 2) ∧ 3 ≤ ((i : ℝ) - j) * ((i : ℝ) - j - 1) / 2) := fun i => by
    have e : (((i : ℤ) - j : ℤ) : ℝ) = (i : ℝ) - j := by push_cast; rfl
    have := half_product ((i : ℤ) - j)
    rw [e] at this
    rcases this with ⟨h, q⟩ | ⟨h, q⟩ | ⟨h, q⟩
    · exact .inl ⟨by omega, q⟩
    · exact .inr (.inl ⟨by omega, q⟩)
    · exact .inr (.inr ⟨by omega, q⟩)
  refine ⟨fun s hs i _ => ?_, fun s hs i _ => ?_, by omega, by omega⟩
  · unfold capE
    rcases A s hs with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases B i with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first
      | exact ⟨fun _ => ⟨a, b⟩, fun _ => by rw [a', b']; norm_num⟩
      | exact ⟨fun q => by exfalso; linarith, fun q => by exfalso; omega⟩
  · unfold capE
    rcases A s hs with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases B i with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first
      | exact ⟨fun _ => .inl ⟨a, b⟩, fun _ => by rw [a', b']; norm_num⟩
      | exact ⟨fun _ => .inr ⟨a, b⟩, fun _ => by rw [a', b']; norm_num⟩
      | exact ⟨fun q => by exfalso; linarith, fun q => by exfalso; omega⟩

end MarkedFacets.Remarks
