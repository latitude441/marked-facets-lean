/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FullTurn
public import Library.TwoFacetsJoint.FacetNull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The family with one full turn is not realized, no hypothesis.
`turn_sys`, `turn_not_realized` with `facetNull`, `half_realized`.
This part treats two marked facets only; the theorems on more facets (Theorems G and H of the paper) are proved in other files. The statement in Lean differs at one place: for a set S that is not compact the homotopy has entries with semialgebraic graphs; the paper says only "homotopic to one constant map". The Lean proof follows the paper in the large (small steps and slabs for the half "if", flags for the half "only if"), with own proofs of the steps: the number of small steps is bounded without a cell decomposition; three edges at a vertex take the place of a flag of the marked facet; all homotopies in the half "only if" are formulas in regular functions with sums, products, inverses and square roots.

Notes on the statements. No cited theorem.

=== STATEMENTS
* turn_control : For the family tg, tr(u, w) of two tetrahedra: over the circle u^2 + w^2 = 1 each member is a system of two disjoint facets of a 4-polytope, and the family is not realized; over the half circle u > 0 the family with the same formulas is realized.
-/

/-! # Two facets joint: control

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Jf

open PT4.Ari PT4.Jl

theorem turn_control : (∀ y : Basic Eci ∅, IsSys tg (tr (y.1 0) (y.1 1))) ∧ ¬ RealizedF Eci ∅ Set.univ Set.univ (fun _ => tg) (fun y => tr (y.1 0) (y.1 1)) ∧
    RealizedF Eci Hci Set.univ Set.univ (fun _ => tg) fun y => tr (y.1 0) (y.1 1) :=
  ⟨fun y => (turn_sys y).2.2, turn_not_realized PT4.Jk.facetNull, half_realized⟩

end PT4.Jf
