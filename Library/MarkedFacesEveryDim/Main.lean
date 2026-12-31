/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FlagAndSlab
public import Library.MarkedFacesEveryDim.ComplementVectors
public import Library.MarkedFacesEveryDim.FanOfFacets
public import Library.MarkedFacesEveryDim.ExplicitFamily
public import Library.MarkedFacesEveryDim.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Separate marked faces in every dimension d = D + 1 >= 4: the Theorems A, A_every, B, no hypothesis left.
"Only if": the walk of the pairs (point; frame) to one constant list (`FrameCondition.lean`, `OnlyIf.lean`). "If": `fanAll`: over a closed base the marked bodies extend to a family of cones with one table in which the marked lists are facets (`FanOfFacets.lean`), from three inputs: vectors that span the complement of a moving vector (`ComplementVectors.lean`), the simplex of a vertex flag and the slab over R^k (`FlagAndSlab.lean`). Then the regular family, new vertices for small faces, and the polytopes with the class space S (`ExplicitFamily.lean`, `RealizedEnd.lean`). This file only puts the parts together.

Notes on the statements. Each hypothesis of the parts is given here by a theorem. D >= 3 is used by the walk and by the glueing theorem. The halves "if" need `OnlyIfA`: this is `onlyIfA` of `OnlyIf.lean`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `fanAll`: the family of cones over a closed base, every D >= 2
* `theoremA`: **THEOREM A**, every D >= 3
* `theoremAEvery`: the last sentence of Theorem A
-/

/-! # Marked faces every dim: main

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.De

open PT4.Dw

/-- the family of cones over a closed base, every D >= 2 -/
theorem fanAll {D : ℕ} (hD : 2 ≤ D) : PT4.Dg.FanA D := PT4.Dg.fanA hD (moveN (D + 1)) (flagSlab (by omega)) (slabRnN (by omega))

/-- **THEOREM A**, every D >= 3 -/
theorem theoremA {D : ℕ} (hD : 3 ≤ D) : TheoremA D := PT4.Dx.theoremA_fan hD (fanAll (by omega)) (onlyIfA hD)

/-- the last sentence of Theorem A -/
theorem theoremAEvery {D : ℕ} (hD : 3 ≤ D) : TheoremAEvery D := everyA hD

end PT4.De
