/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StepTwelve

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12.1: the walk for families that are only continuous

The printed words, the hand proof and the fidelity statement are in the comment of the theorem. No published theorem is a hypothesis.
-/

open Module Matrix unitInterval

namespace MarkedFacets.Marked.StepTwelve

open PT4.Jk (KCls bc)
open MarkedFacets.Challenge (ContinuousFunctions)
open MarkedFacets.Marked.EveryDimension

/-- **The walk of Step 12.b over any topological space.** Printed (after Step 12.b): "The proofs of Steps 12.a and 12.b use only that the data are continuous in y, and no property of S. So they also hold for a family X_y over any topological space whose vertex vectors are only continuous in y, with continuous forms ℓ_j: then the joint frame map is homotopic to one constant." The first two sentences of Section 8.4 say this for d = 4.
Hand proof. The walk of Step 12.b is proved for each class of functions on [0,1] × S that has the operations of `KCls` (`walk_of_class`). The continuous functions are such a class, for any topological space S (`ct_kcls`). For an empty S each map is homotopic to one constant.
Fidelity. `x y` lists the vertex vectors of `X_y` in ℝ^(d+1), continuous in `y`, with one face list `P` for all `y`; `e j` names the vertices of the facet `j`, and the facets are pairwise disjoint. The vectors of the marked facets are `F y j v`, continuous positive multiples of the vertex vectors. The conclusion holds for each choice of continuous forms and of vertex flags. The homotopy is in the space W_m of `d × d` matrices. -/
theorem walk_continuous {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (d : ℕ) [NeZero d] (hd : 4 ≤ d) {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U}
    {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, Continuous fun y => x y u a) (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, Continuous fun y => F y j v a)
    {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v)) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (ch : IsChoice (ContinuousFunctions S) (fun j => facesOf P (e j)) F l v)
    {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A := by
  obtain ⟨hG, q⟩ := ct_kcls S
  rcases isEmpty_or_nonempty S with h | h
  · obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    exact null_empty hG.cls _
  · have q' : bc {f : I × S → ℝ | Continuous f} = ContinuousFunctions S := q
    have tx' : ∀ u a, (fun y => x y u a) ∈ ContinuousFunctions S := tx
    have tF' : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S := tF
    rw [← q'] at tx' tF' ch
    exact walk_of_class d hd hG J2 tx' hx he tF' hF ch hA

end MarkedFacets.Marked.StepTwelve
