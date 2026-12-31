/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Host
public import Library.MarkedFacesEveryDim.TruncationInput

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

Let i be a second marked face. It has a vertex, and two marked faces have no common vertex. So this vertex is not in the marked face j.

Notes on the statements. `MFam` is defined in `Library/MarkedFacesEveryDim/TruncationInput.lean`.

=== STATEMENTS
* `MFam.prop_two`: if there are two or more marked faces and none of them is empty, no marked face contains all vertices.
-/

/-! # Marked faces every dim: marked families

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Jq PT4.Dma.C1

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Fac (On Ed US sepV sumT Mp Cl Nb mkd FamT)

open PT4.Noc (Mk1 uq)

variable {J : Type} {V : J → Type}

namespace MFam

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {g : S → ∀ j, V j → EV n} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop} {e : ∀ j, V j → W}

/-- two or more marked faces, none of them empty: no marked face contains all vertices -/
theorem prop_two (hn : 2 ≤ n) (X : MFam F g x l Z e) (y0 : S) [∀ j, Nonempty (V j)] (J2 : ∀ j : J, ∃ i, i ≠ j) (j : J) : ∃ w, ¬ mj e j w := by
  obtain ⟨i, hi⟩ := J2 j
  exact ⟨e i (Classical.arbitrary _), fun ⟨v, h⟩ => dis hn X y0 hi _ _ h⟩

end MFam

end PT4.Dg
