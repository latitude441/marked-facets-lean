/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Pairs
public import Library.FacetsJointOnlyIf.FrameNull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`three_tetrahedra`, no hypothesis: (i) for each u the three lists are, up to one linear bijection of R^5 and positive factors, three pairwise disjoint facets of one 4-polytope (`IsSysM`); (ii) for i < j the family of the pair (F_i, F_j) is realized over the whole sphere (`RealizedF`: one type of 4-polytopes with two marked disjoint facets, its class space is S^2, each realization has the class of its point); (iii) the family of the three facets is not realized (`RealizedM`, the same condition for three marked facets).

Example 5: three tetrahedra over the 2-sphere: each pair is realized, the three together are not.
(i) `ex_sys`: the forms 4 - t, t, 1 - 2<u, x> + t. (ii) `pair_real`: the frame map of each pair is null-homotopic; for (F_1, F_2) it is a product with 1 - 2 u u^T, which the unit quaternions join to -1. (iii) By `onlyIfM` a realized family has a null-homotopic joint frame map; by `not_null` this one has none: a null-homotopy gives one of the identity of S^2, and there is none.

Notes on the statements. The definitions `IsSysM`, `RealizedM` and `RealizedF` are unchanged. The face lists are all subsets of the 4 vertices. No cited theorem, no hypothesis.

=== STATEMENTS
* three_tetrahedra : Example 5: three tetrahedra over the 2-sphere: each pair is realized, the three together are not. `three_tetrahedra`, no hypothesis: (i) for each u the three lists are, up to one linear bijection of R^5 and positive factors, three pairwise disjoint facets of one 4-polytope (`IsSysM`); (ii) for i < j the family of the pair (F_i, F_j) is realized over the whole sphere (`RealizedF`: one type of 4-polytopes with two marked disjoint facets, its class space is S^2, each realization has the class of its point); (iii) the family of the three facets is not realized (`RealizedM`, the same condition for three marked facets).
-/

/-! # Facets joint only if: example

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open PT4.Ari

namespace PT4.Js

open PT4.Jl PT4.Mf

/-- **EXAMPLE 5**: each member occurs, each pair is realized over the whole sphere, the three together are not realized -/
theorem three_tetrahedra :
    (∀ u : Basic Esp ∅, IsSysM (g3 u.1)) ∧
    (∀ i j : Fin 3, i < j → RealizedF Esp ∅ (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun u => g3 u.1 i) fun u => g3 u.1 j) ∧
    ¬ RealizedM Esp ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) fun u => g3 u.1 := example5 PT4.Jk.onlyIfM

end PT4.Js
