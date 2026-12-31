/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PrintedStar
public import Library.LargeLayout.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hosts of every large size (Definition A.1 and Proposition A.2)

Definition A.1 (`IsLargeLayout` and the words of its text), (H1) to (H3) (`IsHostFamily`) and Proposition A.2 (`proposition_A_2_i`, `proposition_A_2_ii`) are in `Library/LargeLayout/Hosts.lean`, with their proofs.
They use the words "basic set" and "regular function" as defined in `Library/LargeLayout/Notions.lean`. The two theorems below say that these are
the words of `Challenge.lean`: the definitions have the same text, so there is nothing to prove.

This file cannot be imported together with Statements.lean or Solution.lean, because two files of the library use one name. The file Separate.lean imports it.

HAND PROOF. The two theorems are true by definition: the definitions of a basic set and of a regular
function in the library and in `Challenge.lean` have the same text, so each side of the equivalence
unfolds to the other. The proofs of the printed statements are in `Library/LargeLayout/Hosts.lean`.

FIDELITY. This file states no printed result. It shows that the library file, which has Definition
A.1 and Proposition A.2, uses the words of `Challenge.lean`.
-/

namespace MarkedFacets.LargeLayouts

theorem notions_isBasic {ν : Type} (S : Set (ν → ℝ)) : Notions.IsBasic S ↔ MarkedFacets.Challenge.IsBasic S := Iff.rfl

theorem notions_isRegularOn {ν : Type} (S : Set (ν → ℝ)) (f : S → ℝ) : Notions.IsRegularOn S f ↔ MarkedFacets.Challenge.IsRegularOn S f := Iff.rfl

end MarkedFacets.LargeLayouts
