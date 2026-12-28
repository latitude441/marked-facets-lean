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
import Library.DisjointFacesFree.FacetLists
import Library.TwoFacesMeeting.Forms

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used here, so it is not in the file.

The quotient of a family of polytopes by a face is a family of polytopes, every dimension.
Take a chain of faces R = h_0 < .. < h_(n+2) = all and p_j in h_(j+1), not in h_j. phi_j = the sum of the forms of the facets that contain h_j. The table phi_i(p_j) is triangular with a positive diagonal for each y. pi = (phi_0, .., phi_(n+1)). It is onto; its kernel contains span R and has the same dimension. lb_f = (l_f(p_k))_k times the inverse of the table. If lb_f(z) >= 0 for all f that contain R, z = pi(z0), then z0 + N (sum of R) is >= 0 at all facets, so it is a combination of vertices. So the images of the vertices off R describe the cone; take one for each maximal zero set (`Lst.pol`).

Notes on the statements. No cited theorem. S is any topological space.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two faces meeting: quotient

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq PT4.Coo

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Mk (Cov coatom eq_of_rk)

section

variable {n : ℕ} {V : Type} [Finite V] {x : V → EV n}

theorem chain_up (m : ℕ) : ∀ {A B : Set V}, Vf x A → Vf x B → A ⊆ B → rk x A + m = rk x B → ∃ h : ℕ → Set V, h 0 = A ∧ h m = B ∧ ∀ i < m, Vf x (h i) ∧ h i ⊂ h (i + 1) := by
  induction m with
  | zero => intro A B hA hB h r; have e : A = B := eq_of_rk hA h (by omega)
            exact ⟨fun _ => A, rfl, e, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro A B hA hB h r
    have ss : A ⊂ B := lt_of_le_of_ne h fun q => by rw [q] at r; omega
    obtain ⟨H, h1, h2⟩ := coatom hB _ A rfl hA ss
    have := h2.2.2
    obtain ⟨g, g0, g1, g2⟩ := ih hA h2.1 h1 (by omega)
    refine ⟨fun i => if i ≤ m then g i else B, by simp [g0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i m with k | k
    · simp only [k.le, show i + 1 ≤ m from k, ite_true]; exact g2 i k
    · obtain rfl : i = m := by omega
      simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, g1]; exact ⟨h2.1, h2.2.1⟩

end

variable {D n : ℕ} {S : Type} [TopologicalSpace S] {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV (D + 2)} {l : S → Φ → EV (D + 2)} {T : Φ → V → Prop}

end PT4.Fac
