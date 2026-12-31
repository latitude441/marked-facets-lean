/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.SlabFromFrames
public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The flag simplex and the slabs over R^s.
`flagSlab`: a corner in the face list gives sets of facets (`crn_flag`), then `flag_slab`. `slabRnN`: n = D + 1 with D >= 2: `slabRnD`. See `Library/MarkedFacesEveryDim/FlagChange.lean` and `Library/MarkedFacesEveryDim/SlabFromFrames.lean`.

Notes on the statements. `FlagSlab D` for D >= 1; `SlabRnN n` for n >= 3 (the fan proof uses n = d >= 4). n = 2 is not included.

=== STATEMENTS
* `flagSlab`
* `slabRnN`
-/

/-! # Marked faces every dim: flag and slab

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

namespace PT4.De

open PT4.Dg

theorem flagSlab {D : ℕ} (hD : 1 ≤ D) : FlagSlab D := by
  intro S _ F hF V Φ _ _ x l Z h v P hh h0 c
  obtain ⟨T, an, hv⟩ := crn_flag (Z := Z) (fun _ hA => hA) c
  exact flag_slab hF (by omega) hh P h0 an hv

theorem slabRnN {n : ℕ} (hn : 3 ≤ n) : SlabRnN n := by
  obtain ⟨D, rfl⟩ : ∃ D, n = D + 1 := ⟨n - 1, by omega⟩
  exact slabRnD (by omega)

end PT4.De
