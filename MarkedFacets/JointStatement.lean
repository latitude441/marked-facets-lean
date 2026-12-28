/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MarkedFacets.Challenge

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file has definitions only, so there is nothing to prove. They are the definitions of `Challenge.lean` for systems of facets, with `ℝ^(d+1)` in the place of `ℝ^5`, `(d-1)`-polytopes in the place of
3-polytopes, `d`-polytopes in the place of 4-polytopes, `d × d` matrices in the place of 4 x 4 matrices, and a vertex flag in the place of a corner.

=== FIDELITY
Printed: the definitions before Theorem H (Section 1.5), Section 12.1, and Definitions 1.5 and 8.1 of the paper.
* `IsFacetList d L g`: g has one vector on each edge of the cone over a (d-1)-polytope that it spans in ℝ^(d+1); L is its face list.
* `ArePositionForms`: (1.3): `l j = 0` on the facet j and `l j > 0` on the other facets. `IsSystem`, `IsRegularFamily`: a system; a family with regular coordinates and fixed face lists.
* `IsRealized d F`: Definition 1.5 with a d-polytope.
* `IsVertexFlag L v`: faces φ_0 < ... < φ_(d-1) with φ_(d-1) the whole facet, v_i in φ_i for all i, and v_i not in φ_(i-1) for i ≥ 1. As φ_0 is not empty and there are d faces of a (d-1)-polytope, one of each dimension 0, ..., d-1,
the flag is complete. `Fin d` is the index set 0, ..., d-1; the hypothesis `NeZero d` (d is not 0) gives the index 0.
* `frame`: M_j = (c_j - p, v_1 - v_0, ..., v_(d-1) - v_0), all vectors scaled to σ = 1; c_j is the mean of the facet j and p the mean of the c_j.
* `IsFrameMap F l v j0 A`: M_j = M_(j0) A_j at each point; j0 is the first facet.
* `InW j0 B`: the list B is in the space W_m. `HomotopicToOneConstant`: a homotopy in W_m from one constant list to A, with entries in the class C.
Reader: `family_four` SAME and `realized_four` SAME (`JointEveryDimension.lean`): for d = 4 the regular families of systems and the word "realized" of this file are those of the paper. The definitions of the vertex flag, of the
frames and of the space W_m were read as parts of `joint_every_dimension`, SAME.
-/

namespace MarkedFacets.Marked.EveryDimension

open Module Matrix
open MarkedFacets.Challenge (IsPolytope IsFacet Realization ShapeSpace classOf IsBasic IsRegularOn IsRegularMap IsBiregular)

section systems
variable {ν J : Type} {V : J → Type}

/-- The list `g` of vectors of `ℝ^(d+1)` has the vertices of a `(d-1)`-polytope with the face list `L`, up to positive factors: it spans a space of dimension `d`; the empty set and each single vector are faces;
and `L` is the set of all faces. A face of `g` is the zero set of a linear form that is `≥ 0` on `g`. -/
structure IsFacetList (d : ℕ) {A : Type} (L : Set (Set A)) (g : A → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = d
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin (d + 1) → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet. -/
def ArePositionForms {d : ℕ} (F : ∀ j, V j → Fin (d + 1) → ℝ) (l : J → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v, l j ⬝ᵥ F j v = 0) ∧ ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ F j v

/-- `F` is a system of facets of `d`-polytopes with the face lists `L j`. -/
def IsSystem (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop := (∀ j, IsFacetList d (L j) (F j)) ∧ ∃ l, ArePositionForms F l

/-- `F` is a regular family of systems on `S`, with the fixed face lists `L j`. -/
def IsRegularFamily (d : ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v a, IsRegularOn S fun y => F y j v a) ∧ ∀ y, IsSystem d L (F y)

/-- The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are
regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, w (e j v))` of all marked
facets to positive multiples of the vectors `F y j v`, where `y = θ (Θ' [w])`. -/
def IsRealized (d : ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v

/-- `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`. -/
def IsVertexFlag {d : ℕ} {A : Type} (L : Set (Set A)) (v : Fin d → A) : Prop :=
  ∃ φ : Fin d → Set A, (∀ i, φ i ∈ L) ∧ (∀ i k, i < k → φ i ⊂ φ k) ∧ (∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ) ∧ (∀ i, v i ∈ φ i) ∧
    ∀ i k : Fin d, (i : ℕ) + 1 = k → v k ∉ φ i

/-- The vector `x`, scaled to the value `1` of the form `s`. -/
noncomputable def scale {n : ℕ} (s x : Fin n → ℝ) : Fin n → ℝ := (s ⬝ᵥ x)⁻¹ • x

/-- A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet. -/
def IsChoice {d : ℕ} {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, ArePositionForms (F y) fun j => l j y) ∧ ∀ j, IsVertexFlag (L j) (v j)

/-- The list `B` of `d × d` matrices is in the space `W_m`: the matrices are invertible, the matrix of the first facet `j0` is `1`, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first
column of `B j`. -/
def InW {d : ℕ} [NeZero d] (j0 : J) (B : J → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ j, (B j).det ≠ 0) ∧ B j0 = 1 ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i a 0) ≠ t • fun a => B j a 0

/-- The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`. At the time `0` it has one value `K` on all of `S`, and at the time `1` it is `A`. -/
def HomotopicToOneConstant {d : ℕ} [NeZero d] {S : Type} (j0 : J) (C : Set (unitInterval × S → ℝ)) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin d) (Fin d) ℝ) (H : J → unitInterval × S → Matrix (Fin d) (Fin d) ℝ), (∀ j a b, (fun x => H j x a b) ∈ C) ∧ (∀ x, InW j0 fun j => H j x) ∧
    (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

variable [Fintype J] [∀ j, Fintype (V j)]

/-- The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms. -/
noncomputable def facetMean {d : ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (j : J) : Fin (d + 1) → ℝ := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, scale (∑ i, l i) (F j v)

/-- The point `p`: the mean of the points `c j`. -/
noncomputable def centre {d : ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := (Fintype.card J : ℝ)⁻¹ • ∑ j, facetMean l F j

/-- The `d` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, where the vectors of the facet are scaled to `σ = 1`. -/
noncomputable def frame {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) (j : J) : Fin d → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - centre l F else scale (∑ i, l i) (F j (v j i)) - scale (∑ i, l i) (F j (v j 0))

/-- `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point. The facet `j0` is the first one. -/
def IsFrameMap {d : ℕ} [NeZero d] {S : Type} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ y j n, frame (fun j => l j y) (F y) v j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) v j0 i

end systems

end MarkedFacets.Marked.EveryDimension
