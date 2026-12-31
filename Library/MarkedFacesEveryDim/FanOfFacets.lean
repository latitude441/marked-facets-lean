/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.GoodSystem
public import Library.MarkedFacesEveryDim.StartData
public import Library.MarkedFacesEveryDim.FanToPolytopes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`FanA D` for every D >= 2 from three inputs.
Start data (8.1): the bodies q_j in R^(D+1) with forms lam_j. Theorem G (8.2): the system q is good: it is a system of cells of ONE complete fan with strictly convex heights. HEIGHTS (4.1): the heights can be chosen equal to lam_j on the cell j, positive, and with the separation property CSi. (8.3): the fan with these heights gives cones over polytopes with the facets q_j and with (*). The way back of (8.1) gives the lists g_j.

Notes on the statements. The three inputs are hypotheses: they are proved in `ComplementVectors.lean` and `FlagAndSlab.lean`. The result is over the given closed basic set and for the given family: no realization is assumed. `CsF`, `CsG` are the classes of the statement of Theorem A; on a basic set they are the classes `CD`, `CDT` (`csF_eq`, `csG_eq`). The class here is continuous semialgebraic, not regular: the regular family is made in `ExplicitFamily.lean`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `fanA`. D >= 2 (d >= 3; the slabs over R^s are proved for n >= 3 only). If small cones exist in R^(D+1), a body is joined to its flag simplex by a slab and any two bodies over R^s are joined by a slab, then: over a nonempty closed basic set, a continuous semialgebraic family of facet lists with the null-homotopy of Theorem A is the list of marked facets of ONE continuous semialgebraic family of cones over (D+1)-polytopes with one table and the property (*).
* `fanA_of`: the assembly, from the three inputs
-/

/-! # Marked faces every dim: fan of facets

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Ca unitInterval

open PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Dg

open PT4.Cb

open PT4.Dw (NFrMD)

/-- the assembly, from the outputs of the three rows -/
theorem fanA_of {D : ℕ} (hS : StartN D) (hG : ThmGN D) (hH : HeightsN (D + 1)) (hE : FanExtN (D + 1)) : FanA D := by
  intro s _ E H ne cl J _ j0 V _ L g J2 gc fac N
  have : Nonempty (Basic E H) := ne.to_subtype
  have hF : FunCls (CD (Basic E H)) := cd_cls _
  rw [csF_eq (basic_dn E H), csG_eq (basic_dn E H)] at N
  obtain ⟨Φ, _, q, m, Z, lam, A, a, l, Q, a1, a2, lc, P, back⟩ := hS _ _ _ hF J j0 V L g J2 gc fac N
  have PP : ∀ y, Pp (q y) fun j => lam j y := fun y j u => ⟨by rw [Q.one]; exact one_pos, fun i h => by rw [Q.one]; exact Q.lt y i j h u⟩
  obtain ⟨W, _, _, v, C, f, c, T, Pf, G, K, Ls, X, f1, f2⟩ := hH _ _ hF J V q lam (hG s E H ne cl J j0 V Φ q m Z lam A J2 Q) Q.lc PP
  exact ⟨l, lc, P, back (hE _ _ hF J V q lam a W v C f c T Pf G K X Ls f1 f2 Q.one a1 a2)⟩

/-- `FanA D` for every D >= 2, from the small cones, the flag simplex and the slabs over R^s -/
theorem fanA {D : ℕ} (hD : 2 ≤ D) (b : MoveN (D + 1)) (d : FlagSlab D) (e : SlabRnN (D + 1)) : FanA D :=
  fanA_of (startN (by omega)) (thmGN hD b d e) (heightsN (by omega)) (fanExtN (by omega))

end PT4.Dg
