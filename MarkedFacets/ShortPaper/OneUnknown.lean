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
# Example 2.1 and Lemma 9.1 of the short paper on realization spaces
-/

namespace MarkedFacets.ShortPaper

/-- the determinant of two vectors of the plane -/
def cr (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- the point of the parabola -/
def pt (x : ℝ) : ℝ × ℝ := (x, x ^ 2)

/-- the value of the cap (4) at the column `x` and the row `z` -/
noncomputable def cap4 (x : ℝ) (z : ℤ) : ℝ := x * (x - 15) / (11 / 2 * (19 / 2)) + (z : ℝ) ^ 2

/-- **Example 2.1 (one unknown number).** Let `q`, `q'` be two points of the plane, and `pt x = (x, x²)`.
1. If the chords `pt 0 q'` and `pt 4 q`, the chords `pt 1 q'` and `pt 5 q`, and the chords `pt 2 q'` and `pt 6 q` are parallel, then `q = pt(5+ξ)` and `q' = pt(9+ξ)` for a number `ξ`; and each `ξ` satisfies these three conditions.
2. If the order of the vertices `pt 5, q, pt 6` is that of the polygon (counterclockwise), then `0 < ξ < 1`.
3. If also the chords `pt 0 pt 15` and `q q'` are parallel, then `q = pt(5+1/2)` and `q' = pt(9+1/2)`.
4. The cap with the value `x(x-15)/(11/2·19/2) + z²` at the column `x` and the row `z` is 0 at a pair of one of the 18 columns `0, ..., 15, 11/2, 19/2` and an integer row exactly at `(0,0), (15,0), (11/2, ±1), (19/2, ±1)`.
HAND PROOF. Move `pt 5` to `pt 0` and write `q = (ξ, ξ²+ε)`, `q' = (ξ', ξ'²+ε')`, `ξ' = ξ+4+δ`. The three determinants are the values at `s = 1, 0, -1` of `-δ(ξ'+4+s)(ξ+s) + ε(ξ'+4+s) - ε'(ξ+s)`. So all coefficients of this polynomial are 0: `δ = 0`, `ε = ε'`, `8ε = 0`. The orientation of `pt 5, q, pt 6` is `-ξ(ξ-1)`. The
fourth condition compares the slopes: `15 = (5+ξ) + (9+ξ)`. For the cap: `209 z² = 4x(15-x)`. For an integer `x` the right side is at most 224, so `z² ≤ 1`; it is even, so it is not 209. So `z = 0` and `x = 0` or `x = 15`. At `11/2` and `19/2` the first summand is `-1`.
FIDELITY. The printed example. "Parallel" is the vanishing of the determinant; this is weaker than the printed hypothesis, as it does not exclude chords of length 0. The convexity of the 18-gon is needed only for `0 < ξ < 1`, and there only the orientation of the triangle `pt 5, q, pt 6` is used. The conclusion of part 3 holds without convexity. -/
theorem example_half :
    (∀ q q' : ℝ × ℝ, (cr (q' - pt 0) (q - pt 4) = 0 ∧ cr (q' - pt 1) (q - pt 5) = 0 ∧ cr (q' - pt 2) (q - pt 6) = 0) ↔ ∃ ξ : ℝ, q = pt (5 + ξ) ∧ q' = pt (9 + ξ)) ∧
    (∀ ξ : ℝ, 0 < cr (pt (5 + ξ) - pt 5) (pt 6 - pt 5) ↔ 0 < ξ ∧ ξ < 1) ∧
    (∀ q q' : ℝ × ℝ, cr (q' - pt 0) (q - pt 4) = 0 → cr (q' - pt 1) (q - pt 5) = 0 → cr (q' - pt 2) (q - pt 6) = 0 → cr (pt 15 - pt 0) (q' - q) = 0 →
      q = pt (5 + 1 / 2) ∧ q' = pt (9 + 1 / 2)) ∧
    (∀ (x : ℝ) (z : ℤ), ((∃ k : ℕ, k ≤ 15 ∧ x = k) ∨ x = 11 / 2 ∨ x = 19 / 2) →
      (cap4 x z = 0 ↔ (x = 0 ∧ z = 0) ∨ (x = 15 ∧ z = 0) ∨ ((x = 11 / 2 ∨ x = 19 / 2) ∧ (z = 1 ∨ z = -1)))) := by
  have h1 : ∀ q q' : ℝ × ℝ, (cr (q' - pt 0) (q - pt 4) = 0 ∧ cr (q' - pt 1) (q - pt 5) = 0 ∧ cr (q' - pt 2) (q - pt 6) = 0) ↔ ∃ ξ : ℝ, q = pt (5 + ξ) ∧ q' = pt (9 + ξ) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩
    constructor
    · rintro ⟨e1, e2, e3⟩
      simp only [cr, pt, Prod.mk_sub_mk] at e1 e2 e3
      -- second difference, first difference, value
      have d : a' = a + 4 := by linear_combination -(e1 - 2 * e2 + e3) / 2
      subst d
      have ε : b' = b - a ^ 2 + (a + 4) ^ 2 := by linear_combination (e3 - e1) / 2
      subst ε
      have hb : b = a ^ 2 := by linear_combination e2 / 8
      subst hb
      exact ⟨a - 5, by simp only [pt]; congr 1 <;> ring, by simp only [pt]; congr 1 <;> ring⟩
    · rintro ⟨ξ, h, h'⟩
      rw [h, h']
      simp only [cr, pt, Prod.mk_sub_mk]
      exact ⟨by ring, by ring, by ring⟩
  refine ⟨h1, fun ξ => ?_, fun q q' e1 e2 e3 e4 => ?_, fun x z hx => ?_⟩
  · have : cr (pt (5 + ξ) - pt 5) (pt 6 - pt 5) = ξ * (1 - ξ) := by simp only [cr, pt, Prod.mk_sub_mk]; ring
    rw [this]
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h, h'⟩; exact mul_pos h (by linarith)
  · obtain ⟨ξ, h, h'⟩ := (h1 q q').mp ⟨e1, e2, e3⟩
    rw [h, h'] at e4
    simp only [cr, pt, Prod.mk_sub_mk] at e4
    have : ξ = 1 / 2 := by linear_combination e4 / 120
    rw [h, h', this]; exact ⟨rfl, rfl⟩
  · unfold cap4
    rcases hx with ⟨k, hk, rfl⟩ | rfl | rfl
    · constructor
      · intro h
        have h2 : 4 * (k : ℝ) * (15 - k) = 209 * (z : ℝ) ^ 2 := by linear_combination -209 * h
        have h3 : 4 * (k : ℤ) * (15 - k) = 209 * z ^ 2 := by exact_mod_cast h2
        have hz : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * (k : ℤ) - 15)]
        have hz1 : z ≤ 1 := by nlinarith
        have hz2 : -1 ≤ z := by nlinarith
        interval_cases z
        · exfalso; interval_cases k <;> norm_num at h3
        · interval_cases k <;> simp at h3 ⊢
        · exfalso; interval_cases k <;> norm_num at h3
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h | h, -⟩)
        · rw [h]; norm_num
        · rw [h]; norm_num
        · have : (2 * k : ℝ) = 11 := by linarith
          have : 2 * k = 11 := by exact_mod_cast this
          omega
        · have : (2 * k : ℝ) = 19 := by linarith
          have : 2 * k = 19 := by exact_mod_cast this
          omega
    all_goals
      constructor
      · intro h
        have h2 : (z : ℝ) ^ 2 = 1 := by linear_combination h
        have h3 : z ^ 2 = 1 := by exact_mod_cast h2
        have h4 : (z - 1) * (z + 1) = 0 := by linear_combination h3
        have h5 : z = 1 ∨ z = -1 := by rcases mul_eq_zero.mp h4 with h | h <;> omega
        exact Or.inr (Or.inr ⟨by norm_num, h5⟩)
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl⟩) <;> norm_num at *

/-- the number `τ = m(v_0, g_z) m(v_1, g_3) / (m(v_1, g_z) m(v_0, g_3))` of display (9.1), for the rows `v_0`, `v_1` and the columns `g`, `g_3` of a matrix `m` -/
noncomputable def tau {V Φ : Type*} (m : V → Φ → ℝ) (v0 v1 : V) (g g3 : Φ) : ℝ := m v0 g * m v1 g3 / (m v1 g * m v0 g3)

/-- **Lemma 9.1 (reading off).** The number `τ` does not change if the rows and the columns of `m` are multiplied by positive factors. Let `M(a, g) = ψ_g(a)`, where `v_0`, `v_1` are the sides with the values `x(x-1)`, `(x-1)(x-2)` at the column `x`, up to positive factors, and `ψ_g`, `ψ_(g_3)` are positive multiples of the evaluations at cells in
the columns `z = P + x_i` and 3 (in the row 0). If `z > 2`, then `3τ(M) - 1 > 0` and `x_i = 6τ(M)/(3τ(M) - 1) - P`.
HAND PROOF. In `τ` each of the rows `v_0`, `v_1` and of the columns `g`, `g_3` occurs once above and once below, so the factors cancel. So `τ(M) = z(z-1)·2 / ((z-1)(z-2)·6) = z/(3(z-2))`, `3τ(M) - 1 = 2/(z-2) > 0`, and `z = 6τ/(3τ-1)`.
FIDELITY. The printed lemma, for one name `i`. The printed columns have `z = P_i + x_i` with `P_i ≥ 15` and `0 < x_i < 1`, so `z > 2` holds. The side `v_0` is 0 at the columns 0, 1 and `v_1` at the columns 1, 2; as affine functions on the plane, at the point `pt x`, they are `x(x-1)` and `(x-1)(x-2)` up to positive factors, and they do not depend on the row. -/
theorem reading_off {V Φ : Type*} (v0 v1 : V) (g g3 : Φ) :
    (∀ (m : V → Φ → ℝ) (r : V → ℝ) (s : Φ → ℝ), (∀ a, 0 < r a) → (∀ b, 0 < s b) → tau (fun a b => r a * m a b * s b) v0 v1 g g3 = tau m v0 v1 g g3) ∧
    ∀ (M : V → Φ → ℝ) (P x r0 r1 s s3 : ℝ), 2 < P + x → 0 < r0 → 0 < r1 → 0 < s → 0 < s3 →
      M v0 g = r0 * ((P + x) * (P + x - 1)) * s → M v1 g = r1 * ((P + x - 1) * (P + x - 2)) * s → M v0 g3 = r0 * (3 * (3 - 1)) * s3 → M v1 g3 = r1 * ((3 - 1) * (3 - 2)) * s3 →
      0 < 3 * tau M v0 v1 g g3 - 1 ∧ x = 6 * tau M v0 v1 g g3 / (3 * tau M v0 v1 g g3 - 1) - P := by
  constructor
  · intro m r s hr hs
    unfold tau
    have h1 := (hr v0).ne'
    have h2 := (hr v1).ne'
    have h3 := (hs g).ne'
    have h4 := (hs g3).ne'
    rw [show r v0 * m v0 g * s g * (r v1 * m v1 g3 * s g3) = (r v0 * r v1 * s g * s g3) * (m v0 g * m v1 g3) by ring,
      show r v1 * m v1 g * s g * (r v0 * m v0 g3 * s g3) = (r v0 * r v1 * s g * s g3) * (m v1 g * m v0 g3) by ring,
      mul_div_mul_left _ _ (by positivity)]
  · intro M P x r0 r1 s s3 hz h0 h1 hs hs3 e1 e2 e3 e4
    obtain ⟨z, hzx⟩ : ∃ z, z = P + x := ⟨_, rfl⟩
    rw [← hzx] at hz e1 e2
    have a1 : z - 1 ≠ 0 := by linarith
    have a2 : 0 < z - 2 := by linarith
    have ht : tau M v0 v1 g g3 = z / (3 * (z - 2)) := by
      unfold tau
      rw [e1, e2, e3, e4]
      have := a2.ne'
      field_simp
      ring
    have h3 : 3 * tau M v0 v1 g g3 - 1 = 2 / (z - 2) := by rw [ht]; field_simp; ring
    refine ⟨by rw [h3]; positivity, ?_⟩
    rw [h3, ht]
    have := a2.ne'
    have : 6 * (z / (3 * (z - 2))) / (2 / (z - 2)) = z := by field_simp; ring
    rw [this]; linarith

end MarkedFacets.ShortPaper
