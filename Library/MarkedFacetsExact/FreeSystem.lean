/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.MoveLemma
public import Library.MarkedFacetsExact.Orthants

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The file has one definition, so there is nothing to prove.

=== STATEMENTS
* `Wts C c gamma`: functions gamma_w >= 0 of the class, one for each ray w of a fan with the cells C. They are 0 at the rays of the marked cells c_j, at each y one of them is not 0, and for each y the rays with a weight that is not 0 are in one cell.
-/

/-! # Marked facets exact: free system

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

section

variable {s : Type} [Fintype s] {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)] {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV 4} {C : Finset (Finset W)} {g : Rn s → Finset W → EV 4} {c : J → Finset W}

/-- weights at unmarked rays; for each y the rays with a weight that is not 0 are in one cell -/
structure Wts (C : Finset (Finset W)) (c : J → Finset W) (γ : W → Rn s → ℝ) : Prop where
  g1 : ∀ w, γ w ∈ Cu s
  g2 : ∀ w y, 0 ≤ γ w y
  g3 : ∀ w y, γ w y ≠ 0 → ∀ j, w ∉ c j
  g4 : ∀ y, ∃ w, γ w y ≠ 0
  g5 : ∀ y, ∃ A ∈ C, ∀ w, γ w y ≠ 0 → w ∈ A

end

end PT4.Cbf
