/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The number 1/n is algebraic, and the class contains the algebraic constants.

=== STATEMENTS
* `inv_nat`: the constant function 1/n is in the class F.
-/

/-! # Marked facets exact: start data

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

open PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Cb

section

variable {S : Type} {F : Set (S → ℝ)} (hF : FunCls F)

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) [nV : ∀ j, Nonempty (V j)]
  (P : ∀ y, PosM (g y) fun j => l j y) (lc : ∀ j, CV F (l j)) (gc : ∀ j v, CV F fun y => g y j v) {a b c d : ∀ j, V j} {j0 : J}

include hF

omit J nV in
theorem inv_nat (n : ℕ) : (fun _ : S => ((n : ℝ))⁻¹) ∈ F := hF.con _ (isAlgebraic_nat n).inv

end

end PT4.Cb
