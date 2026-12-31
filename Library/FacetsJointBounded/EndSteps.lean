/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.EnoughFromWeld
public import Library.FacetsJointBounded.Definition
public import Library.FacetsJointBounded.Examples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

Bounded families of m facets: the end statements from `Weld`.
Put the modules together; the projection (system, forms) -> system takes a compact set to a compact set.

Notes on the statements. `Retract` is a published theorem, cited. `cyl_G` has no hypothesis.

=== STATEMENTS
* contr_w, cyl_G : The theorems contr_w have the proposition Weld as a hypothesis, in view.
-/

/-! # Facets joint bounded: end steps

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.Js unitInterval

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

theorem bndG_of_K (J2 : 2 ≤ Fintype.card J) (D : BndK L g) : BndG L g := by
  obtain ⟨l, P, R, k, K0, -, -, pF, rF, rp, kF, k0, cK, sK, mK⟩ := D
  refine ⟨P, R, k, Prod.fst '' K0, pF, rF, rp, kF, k0, cK.image continuous_fst, ?_, fun y => ⟨_, mK y, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(sysM_iff J2 (sK x hx).2).2 ⟨_, (sK x hx).1⟩, (sK x hx).2⟩

theorem contr_w (hW : Weld) [Fintype s] (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) {c0 : I × Basic E H → Basic E H} (cc : ∀ i, (fun x => (c0 x).1 i) ∈ CDT (Basic E H)) {y0 : Basic E H} (c1 : ∀ y, c0 (0, y) = y0) (c2 : ∀ y, c0 (1, y) = y) :
    RealizedM E H L g := contrG (extC_w hW) J2 gr fac D cc c1 c2

theorem cyl_G : BndG L3 (fun y : Basic Ecy ∅ => g3 (u4 y.1)) ∧ ¬ IsCompact (Basic Ecy ∅) ∧ ¬ RealizedM Ecy ∅ L3 fun y : Basic Ecy ∅ => g3 (u4 y.1) := ⟨bndG_of_K (by simp) cy_bnd, cy_nc, cyl_no⟩

end PT4.JqBd
