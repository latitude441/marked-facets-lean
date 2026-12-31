/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.EndSteps
public import Library.FacetsJointCompact.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Bounded families of m facets, without the hypothesis `Weld`.

Notes on the statements. One cited hypothesis, in `bnd_iff` only.

=== STATEMENTS
* extC, ifB, contr_all, arc_all : Bounded families of m facets, without the hypothesis `Weld`.
-/

/-! # Facets joint bounded: no weld

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.Js PT4.JqE unitInterval

theorem extC : ExtC := extC_w weld

theorem ifB : IfB := ifB_w weld

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- **BOUNDED FAMILIES OVER A CONTRACTIBLE S**, S not compact -/
theorem contr_all (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) {c0 : I × Basic E H → Basic E H} (cc : ∀ i, (fun x => (c0 x).1 i) ∈ CDT (Basic E H)) {y0 : Basic E H} (c1 : ∀ y, c0 (0, y) = y0) (c2 : ∀ y, c0 (1, y) = y) :
    RealizedM E H L g := contr_w weld J2 gr fac D cc c1 c2

theorem arc_all : RealizedM Eci Ha L3 fun y : Basic Eci Ha => g3 (eqt y.1) := arc_real extC

end PT4.JqBd
