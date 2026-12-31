/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ColumnOrder

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A.3: the place of each column, the home columns and the copies

PRINTED (A.3): "The integer below a column that is not an integer is its place. […] So each column of the last three kinds is given as p + x_i with its place p and a fixed name x_i. We call it a copy of this x_i. Then p - P_i ≥ 24. The order of all columns does not depend on y."

HAND PROOF. A column that is not an integer is its place plus a number x_i(y) (or θ_a(y), which is one of the x_i(y)), and all these numbers are in (0,1). So the place is the integer below the column, and the column is no integer. The home columns are P_i + x_i and P_i + 4 + x_i, with the places P_i and P_i + 4. The sentences on the copies and the order are `copy_place` and `column_order` (file `ColumnOrder`).

FIDELITY. `B` has the data of the base host and `O : B.Ok` the printed assumptions on them. `B.ξ y a` is the column with the name a at the point y: the names `Sum.inl (i, 0)` and `Sum.inl (i, 1)` are the home columns, the names `Sum.inr c` the last three kinds. `columns_and_copies` has all printed sentences of this passage in one theorem; new against `ColumnOrder` is the home columns.
Clean: only the three standard axioms. No cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `columns_and_copies` SAME for the copies and the order. That the order of the numbers m_a + θ_a(y) does not depend on y is a hypothesis in the paper also.
* `place_below` WEAKER than the two printed sentences on the places: it does not say that all places are 3 or 7 modulo 12 and lie in [15, k₀+H]. The library theorem `PL.M1.Base.places` says this.
-/

open PT4.Per (cv)

namespace MarkedFacets.Remarks

open PL.M1 PL.M1.Base

/-- **Appendix A.3:** "The integer below a column that is not an integer is its place", for each column with a name. Hand proof: the column is its place plus a number in (0,1). Fidelity: the same; it also says that none of these columns is an integer. -/
theorem place_below {B : Base} (O : B.Ok) (y : B.Y) (a : B.L) : (B.pl a : ℝ) < B.ξ y a ∧ B.ξ y a < B.pl a + 1 ∧ ⌊B.ξ y a⌋ = (B.pl a : ℤ) ∧ ∀ n : ℤ, B.ξ y a ≠ n := by
  have b := (names O).bd y a
  refine ⟨b.1, b.2, by rw [Int.floor_eq_iff]; push_cast; exact ⟨b.1.le, b.2⟩, fun n q => ?_⟩
  rw [q] at b
  have h1 : (B.pl a : ℤ) < n := by exact_mod_cast b.1
  have h2 : n < (B.pl a : ℤ) + 1 := by exact_mod_cast b.2
  omega

/-- **Appendix A.3, the whole passage on the places and the copies.** Printed: "The integer below a column that is not an integer is its place. […] So each column of the last three kinds is given as p + x_i with its place p and a fixed name x_i. We call it a copy of this x_i. Then p - P_i ≥ 24. The order of all columns does not depend on y."
Hand proof: `place_below` for all columns; the home columns by their definition; `copy_place` and `column_order` for the rest.
Fidelity: all four sentences, for all columns, the home columns included. In the last clause a name is an integer n ≥ 0 or the name of a further column. -/
theorem columns_and_copies {B : Base} (O : B.Ok) :
    -- the integer below a column that is not an integer is its place
    (∀ y a, ⌊B.ξ y a⌋ = (B.pl a : ℤ) ∧ ∀ n : ℤ, B.ξ y a ≠ n) ∧
    -- the home columns P_i + x_i and P_i + 4 + x_i, with the places P_i and P_i + 4
    (∀ y i, B.ξ y (.inl (i, 0)) = B.P i + B.v y i ∧ B.ξ y (.inl (i, 1)) = B.P i + 4 + B.v y i ∧ ⌊B.ξ y (.inl (i, 0))⌋ = (B.P i : ℤ) ∧ ⌊B.ξ y (.inl (i, 1))⌋ = (B.P i : ℤ) + 4) ∧
    -- each column of the last three kinds is p + x_i with its place p and a fixed name x_i, and p - P_i ≥ 24
    (∀ c : B.K, (∀ y, B.ξ y (.inr c) = (B.pl (.inr c) : ℝ) + B.v y (B.cn c)) ∧ 24 ≤ (B.pl (.inr c) : ℤ) - B.P (B.cn c)) ∧
    -- the order of all columns does not depend on y
    ∀ (y y' : B.Y) (τ τ' : ℕ ⊕ B.L), cv (B.ξ y) τ < cv (B.ξ y) τ' ↔ cv (B.ξ y') τ < cv (B.ξ y') τ' := by
  refine ⟨fun y a => (place_below O y a).2.2, fun y i => ⟨?_, ?_, ?_, ?_⟩, fun c => ⟨fun y => ((copy_place O c).1 y).1, (copy_place O c).2⟩, fun y y' τ τ' => (column_order O y y' τ τ').1⟩
  · simp [Base.ξ, Base.pl, Base.fr]
  · simp [Base.ξ, Base.pl, Base.fr]
  · rw [(place_below O y _).2.2.1, pl_home]; simp
  · rw [(place_below O y _).2.2.1, pl_home]; simp

end MarkedFacets.Remarks
