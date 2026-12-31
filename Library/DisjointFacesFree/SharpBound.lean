/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DisjointFacesFree.EdgeLemmas
public import Library.DisjointFacesFree.Onecut
public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.If
public import Library.TwoFacetsJoint.Rigid
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoFacetsJoint.FrameMapDefs
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.Block
public import Library.FacesAnyDim.Glue
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs
public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.WhichLists
public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.FullTurn
public import Library.FacetsJointOnlyIf.Sphere
public import Library.FacetsJointCompact.AllChoices
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointOnlyIf.Pairs
public import Library.MarkedMixCompact.TwoPolygons
public import Library.DisjointFacesFree.FacetLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

Marked simplices in any joint position, the full range sum (a_k + 1) <= d + 1.
`marked2` gives a one-type family of polytopes X_y of dimension N - 1 = d with the simplices as faces, independent facet forms at each vertex, and the marked vertices on one facet in one simplex. A facet has rank D + 1 > a_k + 1, so it has an unmarked vertex. (P1) each vertex is on n - 1 = D + 1 facets (`card_li`). (P2) `con_unm`. (P3) all facets through a marked vertex have an unmarked vertex, so their common zeros are one line. `glueAll` gives d-polytopes Q_y inside X_y with class space S that keep the marked vertices and the faces that have marked vertices only. In every realization the marked vectors stand as in X_y, so as in g y, by `same_rel`. With three or more members, a_k + 1 <= sum - 2 = D.

Notes on the statements. No cited theorem. For two members a_k + 1 = D + 1 can occur (a facet and a point), and (P3) is false then; that case is by `groups_free`.

=== STATEMENTS
* few : Marked simplices in any joint position, the full range sum (a_k + 1) <= d + 1.
-/

/-! # Disjoint faces free: sharp bound

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Noc

open PT4.Ari PT4.Dm PT4.Dma.C1 PT4.Jc

open PT4.Fp (Reg)

open PT4Fin (Eh hom)

open PT4.NocE (card_li)

/-- a facet has a vertex outside of fewer than n - 1 given vertices -/
theorem few {n : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV n} {l : Φ → EV n} (P : Pol x l) (f : Φ) {k : ℕ} (hk : k + 1 < n) (p : Fin k → V) (h : ∀ v, l f ⬝ᵥ x v = 0 → ∃ i, v = p i) : False := by
  let A : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i => x (p i)
  have h3 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h1 : LinearMap.ker A.mulVecLin ≤ Submodule.span ℝ {l f} := fun z hz => by
    obtain ⟨c, hc⟩ := P.kf f z fun v hv => by
      obtain ⟨i, rfl⟩ := h v hv
      rw [dotProduct_comm]; exact congrFun hz i
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have h4 := (Submodule.finrank_mono h1).trans (finrank_span_le_card ({l f} : Set (EV n)))
  rw [Set.toFinset_singleton, Finset.card_singleton] at h4
  have h5 := (Submodule.finrank_le (LinearMap.range A.mulVecLin)).trans (Module.finrank_fintype_fun_eq_card ℝ).le
  rw [Fintype.card_fin] at h5
  rw [Module.finrank_fin_fun] at h3
  omega

variable {D : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {K : Type} [Fintype K] [DecidableEq K] {a : K → ℕ}

end PT4.Noc
