/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.CyclicIdentity
public import Library.LocalStructure.IntegerPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The integer points over a ring with points

=== SOURCE
Section A.10, proof of (R2), "the integer points": the square caps, the cross caps and the caps with the levels 1, 2, 4 give the integer points (k, k^2) over the ring, as in the author's paper on projectively unique polytopes; the number ρ is 2 because ρ + 1 and ρ + 2 are units.

=== HAND PROOF
Let points a(k) = (X k, Y k), 0 ≤ k ≤ N, and b(k) = (X' k, Y' k), 0 ≤ k ≤ M, over (A, Ω) be given with a(k) = b(k) = (k, k^2) at each point of Ω, and with a(k) = b(k) = (k, k^2) in A for k = 0, 1, 2. A cap is a pair of affine functions f, g with f(a(i)) + g(b(j)) = 0 on its rim; the coefficients of the squares in f and g are units.
(1) A square cap at i gives an affine function with equal values at a(i), a(i+1) and at a(i-1), a(i+2), a cross cap one with equal values at a(i-1), a(i+1) and at a(i-2), a(i+2). So the sides a(i+1) - a(i), a(i+2) - a(i-1) are parallel, and a(k) - a(k-1) + a(k+2) - a(k+1) = κ (a(k+1) - a(k)) with one κ for all k (`one_numberR`).
(2) On the levels of an affine function that is symmetric at c, the differences from the level at c are y, (κ+2) y, κ²(κ+2) y with a unit y (`levelsR`). Two caps with these levels in the same four rows give (κ+2) z y (κ-2)(κ+1) = 0 with units y, z. At the points κ = 2, so κ+2 and κ+1 are units, and κ = 2 in A.
(3) So the third differences of a(k) are 0 and a(k) = (k, k^2) in A, by the values at 0, 1, 2 (`parabolaR`).
(4) One more cap with the levels 60 and 15 in the columns gives the same number 2 for the rows.

=== STATEMENTS
**`integer_pointsR`**.
FIDELITY. The hypotheses are the rim conditions of the caps of the grid, as in the release theorem `integer_pointsA` for one point; here Ω is any set of points. The conclusion holds in A.
-/

open PT4.Red.Int

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed)
open PT4.LocSch (nc3)

section

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- value of the affine function (u, v, w) at the point (x, y) -/
def afR (f : A × A × A) (x y : A) : A := f.1 + f.2.1 * x + f.2.2 * y

/-- the points (X k, Y k), 0 ≤ k ≤ N, are (k, k^2) at each point of Ω, and in A for k = 0, 1, 2 -/
structure RPR (Ω : Set (A →+* ℝ)) (X Y : ℤ → A) (N : ℤ) : Prop where
  at_ : ∀ p ∈ Ω, ∀ k : ℤ, 0 ≤ k → k ≤ N → p (X k) = k ∧ p (Y k) = (k : ℝ) ^ 2
  x0 : X 0 = 0 ∧ Y 0 = 0
  x1 : X 1 = 1 ∧ Y 1 = 1
  x2 : X 2 = 2 ∧ Y 2 = 4

/-- a cap over A whose rim contains the cells of R; the coefficients of the squares are units -/
def CapR (X Y X' Y' : ℤ → A) (R : List (ℤ × ℤ)) : Prop :=
  ∃ f g : A × A × A, (∀ p ∈ R, afR f (X p.1) (Y p.1) + afR g (X' p.2) (Y' p.2) = 0) ∧ IsUnit f.2.2 ∧ IsUnit g.2.2

theorem parR {v w u1 u2 s1 s2 : A} (h1 : v * u1 + w * u2 = 0) (h2 : v * s1 + w * s2 = 0) (h : IsUnit w) : u1 * s2 - u2 * s1 = 0 :=
  h.mul_right_eq_zero.1 (by linear_combination -s1 * h1 + u1 * h2)

theorem parR' {v w u1 u2 s1 s2 : A} (h1 : v * u1 + w * u2 = 0) (h2 : v * s1 + w * s2 = 0) (h : IsUnit v) : u1 * s2 - u2 * s1 = 0 :=
  h.mul_right_eq_zero.1 (by linear_combination s2 * h1 - u2 * h2)

theorem num_unit (H : RealPointed A Ω) (n : ℕ) [n.AtLeastTwo] : IsUnit (OfNat.ofNat n : A) := H.unit _ fun p _ => by rw [map_ofNat]; exact NeZero.ne _

section capsR

variable {X Y X' Y' : ℤ → A} {N M : ℤ}

/-! ## One number -/
theorem one_numberR (H : RealPointed A Ω) (ha : RPR Ω X Y N) (hN : 4 ≤ N)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ v w : A, IsUnit w ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ v w : A, IsUnit w ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2)) :
    ∃ κ : A, (∀ p ∈ Ω, p κ = 2) ∧ ∀ k, 1 ≤ k → k ≤ N - 2 →
      X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k) := by
  let Cr : ℤ → A := fun k => (X k - X (k - 1)) * (Y (k + 1) - Y k) - (Y k - Y (k - 1)) * (X (k + 1) - X k)
  have hC : ∀ k, 1 ≤ k → k + 1 ≤ N → IsUnit (Cr k) := by
    intro k h1 h2
    refine H.unit _ fun p hp => ?_
    have a := ha.at_ p hp
    simp only [Cr, map_sub, map_mul, (a k (by omega) (by omega)).1, (a k (by omega) (by omega)).2, (a (k - 1) (by omega) (by omega)).1, (a (k - 1) (by omega) (by omega)).2, (a (k + 1) (by omega) (by omega)).1, (a (k + 1) (by omega) (by omega)).2]
    push_cast
    intro e
    have : (2 : ℝ) = 0 := by linear_combination e
    norm_num at this
  let Kn : ℤ → A := fun k => ((X k - X (k - 1)) * (Y (k + 2) - Y (k + 1)) - (Y k - Y (k - 1)) * (X (k + 2) - X (k + 1))) * Ring.inverse (Cr k)
  have hKn : ∀ k, 1 ≤ k → k + 1 ≤ N → Kn k * Cr k = (X k - X (k - 1)) * (Y (k + 2) - Y (k + 1)) - (Y k - Y (k - 1)) * (X (k + 2) - X (k + 1)) := fun k h1 h2 => by
    show _ * Ring.inverse (Cr k) * Cr k = _
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hC k h1 h2), mul_one]
  have hK : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = Kn k * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = Kn k * (Y (k + 1) - Y k) := by
    intro k h1 h2
    have u := hC k h1 (by omega)
    have q := hKn k h1 (by omega)
    obtain ⟨v, w, hvw, e1, e2⟩ := hD k h1 h2
    have key := parR (v := v) (w := w) (u1 := X (k + 1) - X k) (u2 := Y (k + 1) - Y k) (s1 := X (k + 2) - X (k - 1)) (s2 := Y (k + 2) - Y (k - 1))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    constructor
    · refine sub_eq_zero.1 (u.mul_left_eq_zero.1 ?_)
      simp only [Cr] at q ⊢
      linear_combination (-(X k - X (k - 1))) * key - (X (k + 1) - X k) * q
    · refine sub_eq_zero.1 (u.mul_left_eq_zero.1 ?_)
      simp only [Cr] at q ⊢
      linear_combination (-(Y k - Y (k - 1))) * key - (Y (k + 1) - Y k) * q
  have step : ∀ k, 2 ≤ k → k ≤ N - 2 → Kn k = Kn (k - 1) := by
    intro k h1 h2
    obtain ⟨v, w, hvw, e1, e2⟩ := hX k h1 h2
    have key := parR (v := v) (w := w) (u1 := X (k + 1) - X (k - 1)) (u2 := Y (k + 1) - Y (k - 1)) (s1 := X (k + 2) - X (k - 2)) (s2 := Y (k + 2) - Y (k - 2))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    obtain ⟨rx, ry⟩ := hK k (by omega) h2
    obtain ⟨sx, sy⟩ := hK (k - 1) (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by ring, show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at sx sy
    refine sub_eq_zero.1 ((hC k (by omega) (by omega)).mul_left_eq_zero.1 ?_)
    simp only [Cr]
    linear_combination key - (X (k + 1) - X (k - 1)) * (ry + sy) + (Y (k + 1) - Y (k - 1)) * (rx + sx)
  have all : ∀ m : ℕ, (m : ℤ) + 1 ≤ N - 2 → Kn ((m : ℤ) + 1) = Kn 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      have e := step ((m : ℤ) + 2) (by omega) (by omega)
      rw [show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring] at e
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, e]
      exact ih (by omega)
  refine ⟨Kn 1, ?_, fun k h1 h2 => ?_⟩
  · intro p hp
    have a := ha.at_ p hp
    have e := congrArg p (hK 1 le_rfl (by omega)).1
    simp only [map_sub, map_mul, map_add, (a 1 (by omega) (by omega)).1, (a (1 - 1) (by omega) (by omega)).1, (a (1 + 1) (by omega) (by omega)).1, (a (1 + 2) (by omega) (by omega)).1] at e
    push_cast at e
    linear_combination -e
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [← all m h2]
    exact hK _ h1 h2

/-! ## Levels -/
theorem levelsR (H : RealPointed A Ω) (ha : RPR Ω X Y N) {κ : A} (hκ : ∀ p ∈ Ω, p κ = 2)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k))
    {c : ℤ} (hc1 : 2 ≤ c) (hc2 : c ≤ N - 4) {v w : A} (hvw : IsUnit w) (hl : v * X (c - 2) + w * Y (c - 2) = v * X (c + 2) + w * Y (c + 2)) :
    IsUnit ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) ∧
    (v * X (c + 2) + w * Y (c + 2)) - (v * X c + w * Y c) = (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) ∧
    (v * X (c + 4) + w * Y (c + 4)) - (v * X c + w * Y c) = κ ^ 2 * (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) := by
  have S : ∀ k, 1 ≤ k → k ≤ N - 2 → (v * X k + w * Y k) - (v * X (k - 1) + w * Y (k - 1)) +
      ((v * X (k + 2) + w * Y (k + 2)) - (v * X (k + 1) + w * Y (k + 1))) = κ * ((v * X (k + 1) + w * Y (k + 1)) - (v * X k + w * Y k)) := by
    intro k h1 h2
    obtain ⟨r1, r2⟩ := rec k h1 h2
    linear_combination v * r1 + w * r2
  have sm := S (c - 1) (by omega) (by omega)
  have s0 := S c (by omega) (by omega)
  have s1 := S (c + 1) (by omega) (by omega)
  have s2 := S (c + 2) (by omega) (by omega)
  rw [show c - 1 - 1 = c - 2 by ring, show c - 1 + 2 = c + 1 by ring, show c - 1 + 1 = c by ring] at sm
  rw [show c + 1 - 1 = c by ring, show c + 1 + 2 = c + 3 by ring, show c + 1 + 1 = c + 2 by ring] at s1
  rw [show c + 2 - 1 = c + 1 by ring, show c + 2 + 2 = c + 4 by ring, show c + 2 + 1 = c + 3 by ring] at s2
  have uκ : IsUnit κ := H.unit _ fun p hp => by rw [hκ p hp]; norm_num
  have e1 : v * X (c + 1) + w * Y (c + 1) - (v * X (c - 1) + w * Y (c - 1)) = 0 := uκ.mul_right_eq_zero.1 (by linear_combination -sm - s0 - hl)
  refine ⟨H.unit _ fun p hp y0 => ?_, by linear_combination s0 - e1, by linear_combination s2 + (1 + κ) * s1 + κ * (1 + κ) * (s0 - e1)⟩
  have a := ha.at_ p hp
  have f1 := congrArg p e1
  simp only [map_sub, map_add, map_mul, map_zero, (a c (by omega) (by omega)).1, (a c (by omega) (by omega)).2, (a (c - 1) (by omega) (by omega)).1, (a (c - 1) (by omega) (by omega)).2,
    (a (c + 1) (by omega) (by omega)).1, (a (c + 1) (by omega) (by omega)).2] at f1 y0
  obtain ⟨-, b⟩ := nc3 (i := c - 1) (j := c) (k := c + 1) (by omega) (by omega) (by omega) (v := p v) (w := p w) (by linear_combination y0 - f1) (by linear_combination -y0)
  exact (hvw.map p).ne_zero b

/-! ## The parabola -/
theorem parabolaR (ha : RPR Ω X Y N)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = 2 * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = 2 * (Y (k + 1) - Y k)) :
    ∀ k : ℤ, 0 ≤ k → k ≤ N → X k = k ∧ Y k = (k : A) ^ 2 := by
  have h0 : X 0 = ((0 : ℤ) : A) ∧ Y 0 = ((0 : ℤ) : A) ^ 2 := by simp [ha.x0]
  have h1 : X 1 = ((1 : ℤ) : A) ∧ Y 1 = ((1 : ℤ) : A) ^ 2 := by simp [ha.x1]
  have h2 : X 2 = ((2 : ℤ) : A) ∧ Y 2 = ((2 : ℤ) : A) ^ 2 := by rw [ha.x2.1, ha.x2.2]; push_cast; norm_num
  have base : ∀ m : ℕ, (m : ℤ) + 2 ≤ N → (X m = ((m : ℤ) : A) ∧ Y m = ((m : ℤ) : A) ^ 2) ∧ (X ((m : ℤ) + 1) = (((m : ℤ) + 1 : ℤ) : A) ∧ Y ((m : ℤ) + 1) = (((m : ℤ) + 1 : ℤ) : A) ^ 2) ∧
      (X ((m : ℤ) + 2) = (((m : ℤ) + 2 : ℤ) : A) ∧ Y ((m : ℤ) + 2) = (((m : ℤ) + 2 : ℤ) : A) ^ 2) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨h0, h1, h2⟩
    | succ m ih =>
      intro hm
      push_cast at hm
      obtain ⟨p0, p1, p2⟩ := ih (by omega)
      obtain ⟨r1, r2⟩ := rec ((m : ℤ) + 1) (by omega) (by omega)
      rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r1 r2
      have p3 : X ((m : ℤ) + 3) = (((m : ℤ) + 3 : ℤ) : A) ∧ Y ((m : ℤ) + 3) = (((m : ℤ) + 3 : ℤ) : A) ^ 2 := by
        push_cast at p0 p1 p2 ⊢
        constructor
        · linear_combination r1 + 3 * p2.1 - 3 * p1.1 + p0.1
        · linear_combination r2 + 3 * p2.2 - 3 * p1.2 + p0.2
      have q1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have q2 : (m : ℤ) + 1 + 1 = (m : ℤ) + 2 := by ring
      have q3 : (m : ℤ) + 1 + 2 = (m : ℤ) + 3 := by ring
      rw [q1, q2, q3]
      exact ⟨p1, p2, p3⟩
  intro k hk0 hkN
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  by_cases hm : (m : ℤ) + 2 ≤ N
  · exact (base m hm).1
  · rcases Nat.lt_or_ge m 3 with hh | hh
    · interval_cases m
      · exact h0
      · exact h1
      · exact h2
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = N - 2 := ⟨(N - 2).toNat, by omega⟩
    have b := base q (by omega)
    rcases (show (m : ℤ) = q + 1 ∨ (m : ℤ) = q + 2 by omega) with e | e
    · rw [e]; exact b.2.1
    · rw [e]; exact b.2.2

/-! ## What the caps give -/
theorem capDR {i j : ℤ} (hc : CapR X Y X' Y' (rimD i j)) :
    ∃ v w : A, IsUnit w ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hu, -⟩ := hc
  have r1 := hr (i, j + 1) (by simp [rimD])
  have r2 := hr (i + 1, j + 1) (by simp [rimD])
  have r5 := hr (i - 1, j) (by simp [rimD])
  have r6 := hr (i + 2, j) (by simp [rimD])
  refine ⟨f.2.1, f.2.2, hu, ?_, ?_⟩ <;> simp only [afR] at r1 r2 r5 r6
  · linear_combination r1 - r2
  · linear_combination r5 - r6

theorem capXR {i j : ℤ} (hc : CapR X Y X' Y' (rimX i j)) :
    ∃ v w : A, IsUnit w ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hu, -⟩ := hc
  have r1 := hr (i - 1, j + 1) (by simp [rimX])
  have r2 := hr (i + 1, j + 1) (by simp [rimX])
  have r5 := hr (i - 2, j) (by simp [rimX])
  have r6 := hr (i + 2, j) (by simp [rimX])
  refine ⟨f.2.1, f.2.2, hu, ?_, ?_⟩ <;> simp only [afR] at r1 r2 r5 r6
  · linear_combination r1 - r2
  · linear_combination r5 - r6

/-- the same cap with the two factors exchanged -/
theorem CapR.swap {R : List (ℤ × ℤ)} (h : CapR X Y X' Y' R) : CapR X' Y' X Y (R.map Prod.swap) := by
  obtain ⟨f, g, hr, h1, h2⟩ := h
  refine ⟨g, f, fun p hp => ?_, h2, h1⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [add_comm]; exact hr q hq

theorem CapR.sub {R R' : List (ℤ × ℤ)} (h : CapR X Y X' Y' R) (s : ∀ p ∈ R', p ∈ R) : CapR X Y X' Y' R' := by
  obtain ⟨f, g, hr, hne⟩ := h
  exact ⟨f, g, fun p hp => hr p (s p hp), hne⟩

theorem capDR' {i j : ℤ} (hc : CapR X Y X' Y' (rimD' i j)) :
    ∃ v w : A, IsUnit w ∧ v * X' j + w * Y' j = v * X' (j + 1) + w * Y' (j + 1) ∧ v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 2) + w * Y' (j + 2) :=
  capDR (hc.swap.sub (R' := rimD j i) fun p hp => by simp only [rimD, rimD', List.map, Prod.swap, List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢; tauto)

theorem capXR' {i j : ℤ} (hc : CapR X Y X' Y' (rimX' i j)) :
    ∃ v w : A, IsUnit w ∧ v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 1) + w * Y' (j + 1) ∧ v * X' (j - 2) + w * Y' (j - 2) = v * X' (j + 2) + w * Y' (j + 2) :=
  capXR (hc.swap.sub (R' := rimX j i) fun p hp => by simp only [rimX, rimX', List.map, Prod.swap, List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢; tauto)

/-! ## The theorem -/
/-- THE INTEGER POINTS OVER THE RING -/
theorem integer_pointsR (H : RealPointed A Ω) (hN : 16 ≤ N) (hM : 16 ≤ M) (ha : RPR Ω X Y N) (hb : RPR Ω X' Y' M)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ j, CapR X Y X' Y' (rimD i j))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ j, CapR X Y X' Y' (rimX i j))
    (hD' : ∀ j, 1 ≤ j → j ≤ M - 2 → ∃ i, CapR X Y X' Y' (rimD' i j))
    (hX' : ∀ j, 2 ≤ j → j ≤ M - 2 → ∃ i, CapR X Y X' Y' (rimX' i j))
    {c d c' c1 c1' : ℤ} (hc : 2 ≤ c ∧ c ≤ N - 4) (hd : 4 ≤ d ∧ d ≤ N - 4) (hc' : 8 ≤ c' ∧ c' ≤ M - 8)
    (hc1 : 8 ≤ c1 ∧ c1 ≤ N - 8) (hc1' : 2 ≤ c1' ∧ c1' ≤ M - 4)
    (L1 : CapR X Y X' Y' (rimL1 c c')) (L2 : CapR X Y X' Y' (rimL2 d c')) (L3 : CapR X Y X' Y' (rimL3 c1 c1')) :
    (∀ k : ℤ, 0 ≤ k → k ≤ N → X k = k ∧ Y k = (k : A) ^ 2) ∧ ∀ k : ℤ, 0 ≤ k → k ≤ M → X' k = k ∧ Y' k = (k : A) ^ 2 := by
  obtain ⟨κ, k0, recA⟩ := one_numberR H ha (by omega) (fun i h1 h2 => by obtain ⟨j, cp⟩ := hD i h1 h2; exact capDR cp) (fun i h1 h2 => by obtain ⟨j, cp⟩ := hX i h1 h2; exact capXR cp)
  obtain ⟨μ, m0, recB⟩ := one_numberR H hb (by omega) (fun j h1 h2 => by obtain ⟨i, cp⟩ := hD' j h1 h2; exact capDR' cp) (fun j h1 h2 => by obtain ⟨i, cp⟩ := hX' j h1 h2; exact capXR' cp)
  -- the caps L1 and L2 with the same rows: κ = 2
  have hκ : κ = 2 := by
    obtain ⟨f, g, r, fne, gu⟩ := L1
    obtain ⟨f', g', r', fne', gu'⟩ := L2
    have a1 := r (c, c' + 8) (by simp [rimL1])
    have a2 := r (c + 1, c' + 7) (by simp [rimL1])
    have a3 := r (c + 2, c' + 2) (by simp [rimL1])
    have a4 := r (c - 2, c' + 2) (by simp [rimL1])
    have a5 := r (c + 2, c' - 2) (by simp [rimL1])
    have b1 := r' (d, c' + 8) (by simp [rimL2])
    have b2 := r' (d + 2, c' + 7) (by simp [rimL2])
    have b3 := r' (d - 2, c' + 7) (by simp [rimL2])
    have b4 := r' (d + 4, c' + 2) (by simp [rimL2])
    have b5 := r' (d + 4, c' - 2) (by simp [rimL2])
    simp only [afR] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    obtain ⟨y0, y2, -⟩ := levelsR H ha k0 recA hc.1 hc.2 (v := f.2.1) fne (by linear_combination a4 - a3)
    obtain ⟨z0, z2, z4⟩ := levelsR H ha k0 recA (c := d) (by omega) hd.2 (v := f'.2.1) fne' (by linear_combination b3 - b2)
    have lg : (X' (c' + 2) - X' (c' - 2)) * g.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g.2.2 = 0 := by linear_combination a3 - a5
    have lg' : (X' (c' + 2) - X' (c' - 2)) * g'.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g'.2.2 = 0 := by linear_combination b4 - b5
    have Δu : IsUnit (X' (c' + 2) - X' (c' - 2)) := H.unit _ fun p hp => by
      rw [map_sub, (hb.at_ p hp _ (by omega) (by omega)).1, (hb.at_ p hp _ (by omega) (by omega)).1]; push_cast
      intro e; have : (4 : ℝ) = 0 := by linear_combination e
      norm_num at this
    have pg := parR' lg lg' Δu
    have cr : (g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8))) =
        (g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8))) := by
      linear_combination (-((X' (c' + 2) - X' (c' + 8)) * (Y' (c' + 7) - Y' (c' + 8)) - (Y' (c' + 2) - Y' (c' + 8)) * (X' (c' + 7) - X' (c' + 8)))) * pg
    have eG2 : g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -((κ + 2) * ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) := by linear_combination a3 - a1 - y2
    have eG7 : g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c)) := by linear_combination a2 - a1
    have eH2 : g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -(κ ^ 2 * (κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b4 - b1 - z4
    have eH7 : g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b2 - b1 - z2
    rw [eG2, eG7, eH2, eH7] at cr
    have key : (κ + 2) * (((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d)) *
        ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) * ((κ - 2) * (κ + 1)) = 0 := by
      linear_combination cr
    have k2 : IsUnit (κ + 2) := H.unit _ fun p hp => by rw [map_add, k0 p hp, map_ofNat]; norm_num
    have k1 : IsUnit (κ + 1) := H.unit _ fun p hp => by rw [map_add, k0 p hp, map_one]; norm_num
    exact sub_eq_zero.1 (k1.mul_left_eq_zero.1 ((k2.mul (z0.mul y0)).mul_right_eq_zero.1 key))
  have hpar := parabolaR ha (fun k h1 h2 => by
    have := recA k h1 h2; rw [hκ] at this; exact this)
  -- the cap L3: μ = 2
  have hμ : μ = 2 := by
    obtain ⟨f, g, r, fu, gne⟩ := L3
    have a1 := r (c1 + 8, c1') (by simp [rimL3])
    have a2 := r (c1 + 7, c1' + 1) (by simp [rimL3])
    have a3 := r (c1 + 2, c1' + 2) (by simp [rimL3])
    have a4 := r (c1 - 2, c1' + 2) (by simp [rimL3])
    have a5 := r (c1 + 2, c1' - 2) (by simp [rimL3])
    simp only [afR] at a1 a2 a3 a4 a5
    obtain ⟨yB0, yB2, -⟩ := levelsR H hb m0 recB hc1'.1 hc1'.2 (v := g.2.1) gne (by linear_combination a5 - a3)
    have p8 := hpar (c1 + 8) (by omega) (by omega)
    have p7 := hpar (c1 + 7) (by omega) (by omega)
    have p2 := hpar (c1 + 2) (by omega) (by omega)
    have pm := hpar (c1 - 2) (by omega) (by omega)
    
    push_cast at p8 p7 p2 pm
    have hb0 : f.2.1 + 2 * (c1 : A) * f.2.2 = 0 := by
      have u4 : IsUnit (4 : A) := num_unit H 4
      apply u4.mul_right_eq_zero.1
      linear_combination a3 - a4 + f.2.1 * pm.1 - f.2.1 * p2.1 + f.2.2 * pm.2 - f.2.2 * p2.2
    have e60 : g.2.1 * (X' (c1' + 2) - X' c1') + g.2.2 * (Y' (c1' + 2) - Y' c1') = 60 * f.2.2 := by
      linear_combination (a3 - a1) - f.2.1 * (p2.1 - p8.1) - f.2.2 * (p2.2 - p8.2) + 6 * hb0
    have e15 : g.2.1 * (X' (c1' + 1) - X' c1') + g.2.2 * (Y' (c1' + 1) - Y' c1') = 15 * f.2.2 := by
      linear_combination (a2 - a1) - f.2.1 * (p7.1 - p8.1) - f.2.2 * (p7.2 - p8.2) + hb0
    have h1 : IsUnit (15 * f.2.2) := by
      rw [← e15]
      convert yB0 using 1; ring
    have h2 : 15 * f.2.2 * (μ - 2) = 0 := by
      linear_combination -yB2 + e60 - (μ + 2) * e15
    exact sub_eq_zero.1 (h1.mul_right_eq_zero.1 h2)
  exact ⟨hpar, parabolaR hb (fun k h1 h2 => by
    have := recB k h1 h2; rw [hμ] at this; exact this)⟩

end capsR

end

end PT4.PrintedJ
