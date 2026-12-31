/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LargeLayout.Stars
public import MarkedFacets.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Stars (Definition 4.1)

The definition `IsStar`, with `IsConeOver`, and its comparison `star_iff`, `cone_pol` with the stars of the library are in `Library/LargeLayout/Stars.lean`, with their proofs.
They use the words "polytope" and "facet" as defined in `Library/LargeLayout/Notions.lean`. The two theorems below say that these are the words of `Challenge.lean`:
the definitions have the same text, so there is nothing to prove.

HAND PROOF. The two theorems are true by definition: the definitions of a polytope and of a facet in
the library and in `Challenge.lean` have the same text, so each side of the equivalence unfolds to
the other. The proofs of `star_iff` and `cone_pol` are in `Library/LargeLayout/Stars.lean`.

FIDELITY. This file states no printed result. It shows that the library file, which has Definition
4.1, uses the words of `Challenge.lean`.
-/

namespace MarkedFacets.LargeLayouts

theorem notions_isPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Notions.IsPolytope v ↔ MarkedFacets.Challenge.IsPolytope v := Iff.rfl

theorem notions_isFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Notions.IsFacet v Z ↔ MarkedFacets.Challenge.IsFacet v Z := Iff.rfl

end MarkedFacets.LargeLayouts
