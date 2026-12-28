/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.TwoFacetsJointAnyDim.Definitions
import Library.TwoPolygonsJointAll.CompactSteps
import Library.TwoFacetsJointAnyDim.OnlyIf
import Library.TwoFacetsJoint.NullToSteps
import Library.TwoFacetsJoint.If
import Library.TwoFacetsJoint.Rigid
import Library.TwoPolygonsJointAll.SmallSteps
import Library.TwoPolygonsJointAll.Approximation
import Library.TwoPolygonsJointAll.Models
import Library.TwoFacetsJoint.FrameMapDefs
import Library.FacesAnyDim.FamilySum
import Library.FacesAnyDim.Block
import Library.FacesAnyDim.Glue
import Library.TwoPolygonsJointAll.OnlyIf
import Library.FacetsJointOnlyIf.Defs
import Library.FacetsJointOnlyIf.FrameNull
import Library.FacetsJointOnlyIf.Tokens
import Library.FacetsJointOnlyIf.WhichLists
import Library.TwoFacetsJoint.CornerChange
import Library.TwoFacetsJoint.FullTurn
import Library.FacetsJointOnlyIf.Sphere
import Library.FacetsJointCompact.AllChoices
import Library.TwoPolygonsJoint.RegularVertices
import Library.FacetsJointCompact.Exact
import Library.FacetsJointOnlyIf.Pairs
import Library.MarkedMixCompact.TwoPolygons
import Library.CutLemma.ConstantTables
import Library.FacetsJointCompact.Gauge
import Library.FacetsJointCompact.GrowStep
import Library.FacetsJointCompact.ClosedSet
import Library.FacetsJointCompact.Approximation
import Library.FacetsJointCompact.ExactFromWeld
import Library.TwoFacetsJoint.OnePoint
import Library.FacetsJointCompact.StartChartOver
import Library.TwoFacetsJoint.OnlyIf
import Library.TwoPolygonsJointAll.StepNumber
import Library.MarkedFacetsExact.Approximation
import Library.FacetsJointCompact.CaseTwo
import Library.FacetsJointBounded.Exact
import Library.FacetsJointBounded.Definition
import Library.Restrict.Core
import Library.Restrict.Lin
import Library.TwoFacetsJoint.FacetNull
import Library.FacetsJointBounded.TextForm

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is in `Library/MarkedFacesEveryDim/FirstSegmentGood.lean`.

Full flags, and the first segment.
This file: Section 3.2.

Notes on the statements. One point y of the parameter space. The forms l_j are any forms that are >= 0 on all vertices with zero set the face j.

=== STATEMENTS
* chn, fl_tr : Full flags depend on the face lattice only.
-/

/-! # Marked faces every dim: first segment

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk face_rk_lt vf_univ cover)

open PT4.Au (Fl Adj)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_sub mem_congr cls_one cls_zero)

open PT4.Jk (KCls bc)

section lat

variable {D : ℕ} {U : Type} [Fintype U] {x x' : U → EV (D + 2)}

/-- a chain of faces of full length is a full flag -/
theorem chn {n : ℕ} {f : ℕ → Set U} (h5 : rk x Set.univ = n) (hs : ∀ i < n, Vf x (f i) ∧ f i ⊂ f (i + 1)) (top : ∀ i, n ≤ i → f i = Set.univ) : Fl x n f := by
  have a : ∀ i ≤ n, i ≤ rk x (f i) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih => intro hi; have := ih (by omega); have := face_rk_lt (hs i (by omega)).1 (hs i (by omega)).2; omega
  have b : ∀ m ≤ n, rk x (f (n - m)) + m ≤ n := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, top n le_rfl, h5]; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := face_rk_lt (hs (n - (m + 1)) (by omega)).1 (hs (n - (m + 1)) (by omega)).2
      rw [show n - (m + 1) + 1 = n - m by omega] at h2; omega
  have c : ∀ i ≤ n, rk x (f i) = i := fun i hi => by
    have h1 := a i hi
    have h2 := b (n - i) (by omega)
    rw [show n - (n - i) = i by omega] at h2; omega
  exact ⟨fun i hi => ⟨(hs i hi).1, (hs i hi).2, by rw [c i hi.le, c (i + 1) hi]⟩, top⟩

/-- flags depend on the face lattice only -/
theorem fl_tr {f : ℕ → Set U} (h5 : rk x' Set.univ = D + 2) (hC : ∀ Z, Vf x Z ↔ Vf x' Z) (F : Fl x (D + 2) f) : Fl x' (D + 2) f :=
  chn h5 (fun i hi => ⟨(hC _).1 (F.1 i hi).1, (F.1 i hi).2.1⟩) F.2

end lat

end PT4.Dw
