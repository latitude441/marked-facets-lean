/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.BaseHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A.3: the copies are far from their names, and the order of the columns is fixed

PRINTED (A.3): "The integer below a column that is not an integer is its place. […] So each column of the last three kinds is given as p + x_i with its place p and a fixed name x_i. We call it a copy of this x_i. Then p - P_i ≥ 24. The order of all columns does not depend on y."

HAND PROOF. A name has 1 ≤ i ≤ n̄, so P_i = 12i + 3 ≤ 12n̄ + 3. The place of a copy in an equation is P°_j + 3 or more, and P°_j = 12n̄ + 24j ≥ 12n̄ + 24, so p - P_i ≥ 24. The place of the column of a is k₀ + m_a > k₀ - H ≥ 12n̄ + 23H + 3, and k₀ + m_a - P_i is divisible by 12 and more than 12, so it is at least 24.
Order. A column that is not an integer is between its place p and p + 1 for all y, because x_i(y) is in (0,1). So its order to each integer column is fixed. Two columns with different places have the order of their places. Two different columns with the same place both come from 𝓘, and there the order of the numbers m_a + θ_a(y) does not depend on y, by assumption.

FIDELITY. `Base` is the input of the base host (Library): `B.nb` = n̄ names, the equations, the functions θ_a, the integers m_a; `B.Ok` are the printed assumptions on the input. `B.P i` is P_i, `B.pl a` the place, `B.ξ y a` the column with the name `a` at the point `y`, `B.v y i` = x_i(y). The copies are the names `Sum.inr c`, `c : B.K`: the three columns of each equation and the columns of 𝓘; the home columns are not copies. `B.cn c` is the name x_i of the copy. A name of a column is `Sum.inl n` (the integer n) or `Sum.inr a`; `cv (B.ξ y) τ` is the column with the name τ at y. The integer columns of the paper are 0, …, ℓ₀; the theorem allows all integers n ≥ 0.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `column_order` STRONGER: the integer columns and all named columns at once. `copy_place` SAME for "p - P_i ≥ 24". For "the integer below a column that is not an integer is its place" it is WEAKER: the home columns `P_i + x_i` and `P_i + 4 + x_i` are missing. `columns_and_copies` (file `PlacesOfColumns`) has them.
-/

open PT4.Per (cv)

namespace MarkedFacets.Remarks

open PL.M1 PL.M1.Base

/-- **"Then p - P_i ≥ 24."** Each copy `c` is `p + x_i(y)` with a fixed name `i`; `p` is the integer below it for all `y`, and `p - P_i ≥ 24`. -/
theorem copy_place {B : Base} (O : B.Ok) (c : B.K) :
    (∀ y, B.ξ y (.inr c) = (B.pl (.inr c) : ℝ) + B.v y (B.cn c) ∧ ⌊B.ξ y (.inr c)⌋ = (B.pl (.inr c) : ℤ)) ∧ 24 ≤ (B.pl (.inr c) : ℤ) - B.P (B.cn c) := by
  refine ⟨fun y => ⟨by unfold Base.ξ; rw [fr_copy O y c], ?_⟩, ?_⟩
  · have := fr01 O y (.inr c)
    rw [Int.floor_eq_iff]; unfold Base.ξ; push_cast; constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := Δ_bd O c; omega

/-- **"The order of all columns does not depend on y."** Integers and further columns together; different names give different columns. -/
theorem column_order {B : Base} (O : B.Ok) (y y' : B.Y) (τ τ' : ℕ ⊕ B.L) :
    (cv (B.ξ y) τ < cv (B.ξ y) τ' ↔ cv (B.ξ y') τ < cv (B.ξ y') τ') ∧ (cv (B.ξ y) τ = cv (B.ξ y) τ' ↔ τ = τ') := by
  have key : ∀ y y' : B.Y, ∀ τ τ' : ℕ ⊕ B.L, cv (B.ξ y) τ < cv (B.ξ y) τ' → cv (B.ξ y') τ < cv (B.ξ y') τ' := fun y y' τ τ' h => by
    rcases τ with n | a <;> rcases τ' with m | b
    · exact h
    · have h : (n : ℝ) < B.ξ y b := h
      have h1 := ((names O).bd y b).2; have h2 := ((names O).bd y' b).1
      have : n < B.pl b + 1 := by exact_mod_cast h.trans h1
      have : (n : ℝ) ≤ B.pl b := by exact_mod_cast Nat.lt_succ_iff.1 this
      exact this.trans_lt h2
    · have h : B.ξ y a < (m : ℝ) := h
      have h1 := ((names O).bd y a).1; have h2 := ((names O).bd y' a).2
      have : B.pl a < m := by exact_mod_cast h1.trans h
      have : (B.pl a : ℝ) + 1 ≤ m := by exact_mod_cast this
      exact h2.trans_le this
    · exact (names O).ord y y' a b h
  exact ⟨⟨key y y' τ τ', key y' y τ τ'⟩, (names O).cv_inj y, fun h => by rw [h]⟩

end MarkedFacets.Remarks
