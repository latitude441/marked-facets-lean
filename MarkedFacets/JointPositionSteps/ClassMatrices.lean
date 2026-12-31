/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The classes of the realizations of a polytope are the points of one basic set, the slack matrices in normal form. The whole polytope has a chart (`whole`: d facets whose forms, with the sum of all facet forms, are coordinates). The theorem `classes` of `Library/Restrict/Main.lean` for this chart is the claim.

=== STATEMENTS
`classes_are_matrices_points`: for every d-polytope v and every spanning forest T of the graph of the places that are not 0 there is a bijection of the classes and the set `NF v T`, a homeomorphism, regular in both directions; the class of w goes to the only matrix of `NF v T` that is a slack matrix of w.

=== FIDELITY
No published theorem is a hypothesis.
-/

open Module MvPolynomial

namespace PT4.GConv
open PU6 PT4Fin PT4.G

variable {V : Type} {d : ℕ} [Finite V] {v : V → Fin d → ℝ}

/-- **The classes are the matrices in normal form**, for every `d`-polytope `v` and every spanning forest `T` of the graph of the non-zero places. The class of `w` goes to the only matrix in `NF v T` that is a slack
matrix of `w`, and a class is over `L` exactly if its matrix is over `L`. -/
theorem classes_are_matrices_points (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) :
    ∃ Θ : Cls v ≃ NF v T, (∀ (w : Real v) (M : NF v T), Θ (cl w) = M ↔ IsSlack w.1 M.1) ∧ (∀ c L, Over c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ Homeo Θ ∧ Biregular Θ := by
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨Θ, h1, -, h3, h4, h5⟩ := classes hv hT hz
  exact ⟨Θ, h1, h3, h4, h5⟩

end PT4.GConv
