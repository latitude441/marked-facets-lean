/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointEveryDimension
public import Library.MarkedFacesEveryDim.AnyDimensions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Write d = D + 1. The theorem is `PT4.De.theoremB` (D ≥ 3, `Library/MarkedFacesEveryDim/AnyDimensions.lean`) in the words of the paper. This file compares the notions one by one.

`faceList_iff`, `contractible_iff`, `frame_eq`. The two sides have the same clauses in another order. A vertex flag of the paper is a corner of the library (`flag_iff` of `MarkedFacets/JointEveryDimension.lean`).

`rank_eq`, `faces_of`. A linear bijection T with T(1, w(e v)) = k(v) g(v), k(v) > 0, carries the span of the marked vertices onto the span of the list g, and it carries linear forms that are ≥ 0. So the marked face e of w has the
dimension of g, and a set e(Z) is a face of w if and only if Z is a face of the list g.

`realized_iff`. Let F be realized in the sense of the paper, by P, e, θ : S' → S, Θ' from the shape space of P to S', and one realization W(z) for each z in S' with coordinates regular on S'. Put Q_y = W(θ⁻¹(y)). All Q_y have the
faces of P, so the marked lists are faces of Q_y, of the dimensions a_j, and their faces are given by F_y (`faces_of`). The shape space of Q_y is that of P (`transport`). The class of w goes to y if and only if w and Q_y are projectively
equivalent, vertex by vertex. This is the notion of the library. For the converse take P = Q_y for one y in S.

The theorem of the library has the following proof, in the form of the paper. The Lean proof of "if" differs from it: it keeps the new vectors semialgebraic, builds the cones, and makes the vertices regular at the end.

"Only if". Let F be realized, and let F' be the lists of the marked faces of the realizations W(y') that belong to Θ'. Take for ℓ_j the sum of the forms of the facets that contain the face j, and scale to σ = Σ ℓ_j = 1. Let q be the mean of all
vertices, φ_j a complete flag of proper faces through the face j, H_j its facet, β_j the differences of the means of the members of φ_j. The pair (c_j - q; β_j) is a basis of ker σ, because the form of H_j is 0 at c_j and on β_j and not at q.
Move c_j to c'_j = (1 - ε) c_j + ε x_(H_j), a point in the relative interior of the facet H_j, and then walk with the pairs, one after the other: to the first vertex of φ_j, along edges and through a chain of flags to one fixed flag ψ, and into
the 2-face of ψ to a point Y_j. In the first part ℓ_j is at most ε ℓ_j(x_(H_j)) at the moving point, and at the other points it has a positive lower bound that does not depend on ε. In the second part the moving point is on edges, in the third part in a
2-face; the waiting points c'_i are in the relative interior of facets, of dimension d - 1 ≥ 3, and the points Y_i that are reached are in the relative interior of the 2-face, on one ray from the first vertex. So no two points meet. At the end all
vectors are constant in the basis (x_(H) - q, β(ψ)) of ker σ, H the facet of ψ. In this basis the walk is a homotopy to one constant; leave out the vectors of β_j after the first a_j.

"If". It is enough to realize F' over a closed set. Let B_j(y,t) be the homotopy from a constant to R⁻¹ M_j. Complete the matrices B_j(y,t) to invertible matrices (B_j | U_j)(y,t), starting with constants, by projections along the column spaces in finitely many
small steps in t. At t = 1 change the new columns by multiples of c_j - p to vectors u_(j,k) with ℓ_j = 0. The lists F_j ∪ {c_j + ε u_(j,k)} are facet lists, iterated pyramids over F_j. Replace the new vectors by regular ones over a model. The joint frame map
of the larger family is joined to (R (B_j | U_j)(y,1))_j, so to one constant. By the theorem on facets (`joint_every_dimension`) the larger family is realized, and the faces F_j of the marked facets realize F'.

=== FIDELITY
Printed (Theorem I): "Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$, of the dimensions $a_1,\dots,a_m$. Then $F$ is realized if and only if there are a model $\theta\colon S'\to S$ and a
contractible regular family $F'$ of systems on $S'$, with the same names, faces and dimensions, such that for each $y'\in S'$ one linear bijection of $\R^{d+1}$ takes the vectors of $F'_{y'}$ to positive multiples of the corresponding vectors of $F_{\theta(y')}$."
Lean: `joint_faces_every_dimension`. Differences of the words:
1. The faces are named by a finite set J with at least two elements, and the dimensions are a function a : J → ℕ. "0 ≤ a_j < d" is not written. It follows on both sides from m ≥ 2 and the forms: ℓ_i is 0 on F_i and positive on F_j, and so F_j does not span ℝ^(d+1); for a system without this property there are no forms.
2. S is a subset of ℝ^ν, ν finite. A model is a basic set S' in some ℝ^ν' with a homeomorphism θ : S' → S whose coordinates are regular on S' (`IsRegularMap θ`), as in Definition 1.5.
3. `IsRegularFamilyOfFaces d a L F'` has the same names V, the same face lists L and the same dimensions a as F. This is "with the same names, faces and dimensions".
4. "Semialgebraic" for a function on S or on [0,1] × S means continuous with a semialgebraic graph over the real algebraic numbers, as in Theorems E to H.
5. `IsContractible` has the forms, the flags, the basis R of ker σ and the matrices B_j as data. The homotopy is constant at the time 0 and B at the time 1; the print says "homotopic to one constant".
6. `IsRealized`: the marked faces are injective lists `e j` of vertices of P, pairwise disjoint, `IsFace`, and the vectors (1, P(e j v)) span a space of dimension a_j + 1. This is the word "of the dimension a_j".
7. The remark of the paper that for facets this is Theorem H is not stated here.
No cited theorem and no hypothesis beyond the statement. Axioms: propext, Classical.choice, Quot.sound.
Two limits of the theorem. For d = 3 it is false: two points and a constant pair of triangles of a prism are a counterexample. Without the word "contractible" it is false: over the circle one face can turn once around. Both reasons are by hand, not in Lean.
Reader. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and DIFFERENT are the result. `joint_faces_every_dimension` SAME.
-/

open Module Matrix

namespace MarkedFacets.Marked.FacesEveryDimension

open MarkedFacets.Challenge (IsPolytope IsFace IsFacet IsCombIso IsProjIso Realization ShapeSpace classOf IsBasic IsRegularOn IsRegularMap IsBiregular SemialgebraicFunctions SemialgebraicHomotopies)
open MarkedFacets.Marked.EveryDimension (ArePositionForms IsVertexFlag scale facetMean centre transport)
open PT4.Ari (Basic)

section systems
variable {ν J : Type} {V : J → Type}

/-- The list `g` of vectors of `ℝ^n` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is its face list: `g` spans a space of dimension `a + 1`; the empty set and each single
vector are faces; and `L` is the set of all faces. A face of `g` is the zero set of a linear form that is `≥ 0` on `g`. -/
structure IsFaceList {n : ℕ} (a : ℕ) {A : Type} (L : Set (Set A)) (g : A → Fin n → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = a + 1
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin n → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- `F` is a system of faces of `d`-polytopes; the face `j` has the dimension `a j` and the face list `L j`. -/
def IsSystemOfFaces (d : ℕ) (a : J → ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop := (∀ j, IsFaceList (a j) (L j) (F j)) ∧ ∃ l, ArePositionForms F l

/-- `F` is a regular family of systems of faces on `S`, with the fixed face lists `L j`. -/
def IsRegularFamilyOfFaces (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v i, IsRegularOn S fun y => F y j v i) ∧ ∀ y, IsSystemOfFaces d a L (F y)

/-- The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P` of the dimensions `a j`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose
coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, w (e j v))` of
all marked faces to positive multiples of the vectors `F y j v`, where `y = θ (Θ' [w])`. -/
def IsRealized (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v

/-- `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`. -/
def SameJointClass {d : ℕ} (F G : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (F j v) = k j v • G j v

/-- The list `B` of `d × (a j + 1)` matrices is in the space `W(a)`: the columns of each matrix are independent, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`. -/
def InW {d : ℕ} {a : J → ℕ} (B : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) : Prop :=
  (∀ j, LinearIndependent ℝ fun n i => B j i n) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun x => B i x 0) ≠ t • fun x => B j x 0

variable [Fintype J] [∀ j, Fintype (V j)]

/-- The `a j + 1` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(a j) - v_0)`, where the vectors of the face `j` are scaled to `σ = 1`; `σ` is the sum of the forms `l j`, `c_j` is the mean of the face `j`, and `p` is the
mean of the points `c_j`. -/
noncomputable def frame {d : ℕ} {a : J → ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (j : J) : Fin (a j + 1) → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - centre l F else scale (∑ i, l i) (F j (v j i)) - scale (∑ i, l i) (F j (v j 0))

/-- The family `F` is contractible: there are semialgebraic forms `l j`, one vertex flag `v j` of each face, and a continuous semialgebraic basis `R` of `ker σ`, such that the map `B = (B j)` with `M_j = R B_j` is homotopic
to one constant in the space `W(a)`, by a semialgebraic homotopy `H`. At the time `0` it has one value `K` on all of `S`, and at the time `1` it is `B`. -/
def IsContractible (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (R : S → Fin d → Fin (d + 1) → ℝ) (B : ∀ j, S → Matrix (Fin d) (Fin (a j + 1)) ℝ)
    (K : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) (H : ∀ j, unitInterval × S → Matrix (Fin d) (Fin (a j + 1)) ℝ),
    (∀ j i, (fun y => l j y i) ∈ SemialgebraicFunctions S) ∧ (∀ y, ArePositionForms (F y) fun j => l j y) ∧ (∀ j, IsVertexFlag (L j) (v j)) ∧
    (∀ k i, (fun y => R y k i) ∈ SemialgebraicFunctions S) ∧ (∀ y, LinearIndependent ℝ (R y)) ∧ (∀ y k, (∑ j, l j y) ⬝ᵥ R y k = 0) ∧
    (∀ y j n, frame (fun j => l j y) (F y) v j n = ∑ k, B j y k n • R y k) ∧
    (∀ j x n, (fun z => H j z x n) ∈ SemialgebraicHomotopies S) ∧ (∀ z, InW fun j => H j z) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = B j y

end systems

section compare
variable {J : Type} {V : J → Type} {D : ℕ}

lemma faceList_iff {a : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin (D + 2) → ℝ} : IsFaceList a L g ↔ PT4.Noc.FacA a L g :=
  ⟨fun h => ⟨h.rank, (h.faces _).1 h.pointed, fun v => (h.faces _).1 (h.vertices v), fun Z => (h.faces Z).symm⟩,
    fun h => ⟨h.rk, (h.ls _).1 h.pt, fun v => (h.ls _).1 (h.vt v), fun Z => (h.ls Z).symm⟩⟩

lemma univ_mem {n a : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin n → ℝ} (h : IsFaceList a L g) : Set.univ ∈ L := (h.faces _).2 ⟨0, by simp, fun v hv => absurd trivial hv⟩

lemma frame_eq [Fintype J] [∀ j, Fintype (V j)] {a : J → ℕ} (l : J → Fin (D + 2) → ℝ) (F : ∀ j, V j → Fin (D + 2) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (j : J) :
    frame (d := D + 1) l F v j = PT4.Dw.mXD (dm := a) l F v j := by
  funext i
  induction i using Fin.cases with
  | zero => exact ite_eq_left rfl
  | succ i => exact ite_eq_right (Fin.succ_ne_zero i)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {L : ∀ j, Set (Set (V j))} {a : J → ℕ}

/-- "Contractible" is the condition of the library. -/
lemma contractible_iff [Fintype J] [∀ j, Fintype (V j)] (ne : (Basic E H).Nonempty) {F : Basic E H → ∀ j, V j → Fin (D + 2) → ℝ} (hF : ∀ y j, IsFaceList (a j) (L j) (F y j)) :
    IsContractible (D + 1) a L F ↔ PT4.Dw.NMixD (PT4.Jf.CsF (Basic E H)) (PT4.Jf.CsG (Basic E H)) L a F := by
  have fl : ∀ {v : ∀ j, Fin (a j + 1) → V j}, (∀ j, IsVertexFlag (L j) (v j)) ↔ ∀ j, PT4.Mx.CrnX (L j) (v j) := fun {v} => forall_congr' fun j =>
    MarkedFacets.Marked.EveryDimension.flag_iff (hF ⟨_, ne.some_mem⟩ j).pointed (univ_mem (hF ⟨_, ne.some_mem⟩ j))
  constructor
  · rintro ⟨l, v, R, B, K, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, k1, k2⟩
    exact ⟨l, v, h1, fun y => MarkedFacets.Marked.EveryDimension.forms_iff.1 (h2 y), fl.1 h3, R, B, h4, h5, h6, fun y j n => by have := h7 y j n; rw [frame_eq] at this; exact this, K, H', h8, h9, k1, k2⟩
  · rintro ⟨l, v, h1, h2, h3, R, B, h4, h5, h6, h7, K, H', h8, h9, k1, k2⟩
    exact ⟨l, v, R, B, K, H', h1, fun y => MarkedFacets.Marked.EveryDimension.forms_iff.2 (h2 y), fl.2 h3, h4, h5, h6, fun y j n => by rw [frame_eq]; exact h7 y j n, h8, h9, k1, k2⟩

/-- A linear bijection and positive factors do not change the dimension. -/
lemma rank_eq {A M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] (T : M ≃ₗ[ℝ] N) {k : A → ℝ} {x : A → M} {g : A → N} (h : ∀ v, 0 < k v ∧ T (x v) = k v • g v) :
    finrank ℝ (Submodule.span ℝ (Set.range x)) = finrank ℝ (Submodule.span ℝ (Set.range g)) := by
  have e : (Submodule.span ℝ (Set.range x)).map T.toLinearMap = Submodule.span ℝ (Set.range g) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      show T (x v) ∈ _
      rw [(h v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rintro _ ⟨v, rfl⟩
      have : g v = (k v)⁻¹ • T (x v) := by rw [(h v).2, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  rw [← e]; exact (LinearEquiv.finrank_map_eq T _).symm

/-- The faces of a marked face are given by its vectors. -/
lemma faces_of {U : Type} [Fintype U] {w : U → Fin (D + 1) → ℝ} (hw : IsPolytope w) {b : ℕ} {A : Type} {L : Set (Set A)} {e : A → U} (inj : Function.Injective e) (hF : IsFace w (Set.range e))
    {g : A → Fin (D + 2) → ℝ} (hg : IsFaceList b L g) (T : (ℝ × (Fin (D + 1) → ℝ)) ≃ₗ[ℝ] (Fin (D + 2) → ℝ)) {k : A → ℝ} (hT : ∀ v, 0 < k v ∧ T (1, w (e v)) = k v • g v) (Z : Set A) :
    IsFace w (e '' Z) ↔ Z ∈ L := by
  have K := PT4.Dw.facA_of (L := {Z | IsFace w (e '' Z)}) hw inj hF ((rank_eq T hT).trans hg.rank) (fun _ => Iff.rfl) T hT
  exact (K.ls Z).symm.trans ((faceList_iff.1 hg).ls Z)

/-- "Realized" is the notion of the library. -/
lemma realized_iff (ne : (Basic E H).Nonempty) {F : Basic E H → ∀ j, V j → Fin (D + 2) → ℝ} (hF : ∀ y j, IsFaceList (a j) (L j) (F y j)) :
    IsRealized (D + 1) a F ↔ PT4.Dw.RealizedXD E H L a F := by
  constructor
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, h4, ⟨E', H', h5⟩, h6, ⟨h7, W, h8, h9⟩, h10⟩
    have h5' : S' = Basic E' H' := h5
    subst h5'
    have fac : ∀ w : Realization P, ∀ j, IsFace w.1 (Set.range (e j)) := fun w j => (PT4.Dw.comb_iff w.2.2 _).1 (h4 j).1
    have cl : ∀ y w, Θ' (classOf w) = y ↔ IsProjIso (W y).1 w.1 (Equiv.refl U) := fun y w => by
      rw [← Homeomorph.eq_symm_apply, ← h8 y]
      exact eq_comm.trans (PT4.G.cl_eq (v := P))
    refine ⟨U, fU, fun y => (W (θ.symm y)).1, e, s', fs, E', H', θ, h6, fun u k => ?_, fun y => (W _).2.1, fun y y' => PT4.G.comb_trans (PT4.G.comb_symm (W _).2.2) (W _).2.2, fun y => ⟨h2, h3, fun j => fac _ j, fun j => ?_⟩,
      fun y j Z => ?_, fun y0 => ?_⟩
    · simp only [Homeomorph.symm_apply_apply]; exact h9 u k
    · obtain ⟨T, k, hT⟩ := h10 (W (θ.symm y))
      exact (rank_eq T (hT j)).trans (hF _ j).rank
    · obtain ⟨T, k, hT⟩ := h10 (W (θ.symm y))
      exact faces_of (W _).2.1 (h2 j) (fac _ j) (hF _ j) T (hT j) Z
    · obtain ⟨Θ, t1, t2⟩ := transport (S' := Basic E' H') (fun w z => (∀ y, z = y ↔ IsProjIso (W y).1 w (Equiv.refl U)) ∧ PT4.Dw.JointMD (F (θ z)) w e) (W (θ.symm y0)).2.2
        ⟨Θ', ⟨h7, W, h8, h9⟩, fun w => ⟨fun y => cl y w, h10 w⟩⟩
      refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => (t2 w).2⟩
      refine Iff.trans ?_ ((t2 w).1 (θ.symm y))
      exact (Homeomorph.eq_symm_apply θ).symm
  · rintro ⟨U, fU, Q, e, s', fs, E', H', θ, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨Θ, ⟨Θ', t1, rfl⟩, -, t2⟩ := h7 ⟨_, ne.some_mem⟩
    exact ⟨U, fU, Q ⟨_, ne.some_mem⟩, e, s', fs, _, θ, Θ', h3 _, (h5 ⟨_, ne.some_mem⟩).inj, (h5 ⟨_, ne.some_mem⟩).dis, fun j => ⟨(h5 _).fac j, (h5 _).rk j⟩, ⟨E', H', rfl⟩, h1, t1, t2⟩

end compare

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- **Joint position of disjoint faces of all dimensions.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` faces of `d`-polytopes on `S`. Then `F` is
realized if and only if there are a model `θ : S' → S` and a contractible regular family `F'` of systems on `S'` such that for each `y' ∈ S'` one linear bijection takes the vectors of `F' y'` to positive multiples of
those of `F (θ y')`. -/
theorem joint_faces_every_dimension (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F) :
    IsRealized d a F ↔ ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (F' : S' → ∀ j, V j → Fin (d + 1) → ℝ),
      IsBasic S' ∧ IsRegularMap θ ∧ IsRegularFamilyOfFaces d a L F' ∧ IsContractible d a L F' ∧ ∀ y', SameJointClass (F' y') (F (θ y')) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = Basic E H := hS'
  subst hS'
  refine (realized_iff ne fun y j => (hF.2 y).1 j).trans ((PT4.De.theoremB (D := D) (by omega) ν E H ne J V L a F J2).trans ⟨?_, ?_⟩)
  · rintro ⟨s', fs, E', H', θ, F', h1, h2, h3, h4, h5⟩
    have K : ∀ y j, IsFaceList (a j) (L j) (F' y j) := fun y j => faceList_iff.2 (h4 y j)
    have C := (contractible_iff ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩ K).2 h5
    refine ⟨s', fs, Basic E' H', θ, F', ⟨E', H', rfl⟩, h1, ⟨h2, fun y => ⟨K y, ?_⟩⟩, C, h3⟩
    obtain ⟨l, -, -, -, -, -, -, P, -⟩ := C
    exact ⟨_, P y⟩
  · rintro ⟨s', fs, S', θ, F', ⟨E', H', h0⟩, h1, h2, h3, h4⟩
    have h0' : S' = Basic E' H' := h0
    subst h0'
    exact ⟨s', fs, E', H', θ, F', h1, h2.1, h4, fun y j => faceList_iff.1 ((h2.2 y).1 j), (contractible_iff ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩ fun y j => (h2.2 y).1 j).1 h3⟩

end MarkedFacets.Marked.FacesEveryDimension
