/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The file has one definition, so there is nothing to prove.

Notes on the statements. So phi_0 is the empty face, phi_1 is the vertex v_0, and phi_2 is an edge at v_0.

=== STATEMENTS
* `CrnX L v`: v_0, .., v_d is a corner of a face with the face list L. There are faces phi_0, .., phi_d in the list with v_i not in phi_i, and with phi_i in phi_k and v_i in phi_k for i < k.
-/

/-! # Marked mix compact: defs

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Mx

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf unitInterval

open PT4Fin (Eh hom)

variable {J : Type} {V : J → Type}

/-- a corner of a face with the face list L -/
def CrnX {V : Type} (L : Set (Set V)) {d : ℕ} (v : Fin (d + 1) → V) : Prop :=
  ∃ φ : Fin (d + 1) → Set V, (∀ i, φ i ∈ L) ∧ (∀ i, v i ∉ φ i) ∧ ∀ i k, i < k → φ i ⊆ φ k ∧ v i ∈ φ k

end PT4.Mx
