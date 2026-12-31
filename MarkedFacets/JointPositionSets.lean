/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointFaces
public import MarkedFacets.JointPositionSteps.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Write d = D + 1. The theorem is `PT4.Jp.J7` (D ≥ 3, `MarkedFacets/JointPositionSteps/Main.lean`) in the words of the paper. This file compares the notions one by one.

`marked_iff`, `positions_iff`, `possible_iff`. The two sides have the same clauses in another order. `semialgebraic_iff`: a finite list of basic sets on one side, a finite set of basic sets on the other side.
`side_ne`, `orientation_ne`, `orientation_iff`. Let ℓ be a form that is 0 on the marked facet F_i and positive on F_j. The vectors of a vertex flag of F_i are independent and lie in the hyperplane ℓ = 0, and F_j(v'_0) does not. So the determinant is not 0. In the same way the second one is not 0.
For numbers that are not 0, "the same sign" and "both positive or none" are the same. A vertex flag of the paper is a corner of the library (`flag_iff` of `MarkedFacets/JointEveryDimension.lean`).

The theorem of the library has the following proof.

"Only if". (1) and (2) are clear. (3): the classes of the realizations of P are the points of a basic set S, with one realization W(y) in each class that is regular in y. So F is in Z if and only if there are y in S, an invertible matrix T and numbers k > 0 with T(1, W(y)(e_j v)) = k_jv F_j(v). The projection theorem removes the quantifiers.
(4): take the set of ALL realizations of P as the set of parameters, without a topology, and homotopies that are continuous in the time only. The walk in the proof of Theorem I moves the centres and frames of the marked faces of each realization to ONE constant list, through lists of matrices with independent columns. For a facet the matrix is
square. Its determinant is not 0 on the way, so its sign is that of the constant. The relative orientation is the sign of the product of two of these determinants, with a positive factor.

"If". By (4) there is one list of signs for the determinants of the frames of the marked facets, in a suitable basis of ker σ. Let 𝒲 be the space of the lists of frames with these signs. There are a rational point K of 𝒲 and a number N such that each point of 𝒲 is joined to K by N segments in 𝒲: complete the matrices to square ones, write them as products of a bounded
number of elementary matrices, and move the first columns so that their directions stay different. Let E be the set of all lists of F in Z, forms ℓ_j, a basis of ker σ, and the N + 1 corners of a path from K to the frames of F. By (3) it is semialgebraic over ℚ, and by (2) it lies over all of Z. So it is the image of one basic set S under a regular map. Over S the paths are
a homotopy from K to the frames of the family F_y. This is the condition of Theorem I, with S' = S. The polytope of Theorem I has marked faces with the joint classes of the F_y, and by (1) the set of its positions is Z.

`orientation_needed`. Let u_0, …, u_4 be the standard basis of ℝ^5. Take F_1 = (u_0+u_3, u_1+u_3, u_2+u_3, u_3) and F_2 = (u_0+u_4, u_1+u_4, u_2+u_4, u_4), and let F' arise from F by an exchange of the first two vectors of F_1. The coordinates 4 and 3 are forms for both. The relative orientations of F and F' are -1 and 1. Let Z be the union of the two joint classes. Each class
alone has (1) to (4), so each of F and F' is a position, and Z has (1), (2) and (3). By "only if" it is not the set of the positions of one polytope. In a tetrahedron each set of vertices is a face (`simplex_faces`), so any two tetrahedra G can be taken.

=== FIDELITY
Printed (the text before Corollary 1.7, and Corollary 1.7): "The next corollary is the analogue of Corollary 1.4 for the joint position. Let $d\ge4$ and $m\ge2$, and let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$. We look at lists $F=(F_1,\dots,F_m)$, where $F_j$ has one vector of $\R^{d+1}$ for each vertex of $G_j$. Let $w$ be a $d$-polytope with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$. Its marked faces are \emph{in the position} $F$ if one linear bijection of $\R^{d+1}$ takes all vectors $(a,1)$, for the vertices $a$ of the marked faces, to positive multiples of the corresponding vectors of $F$. For two marked facets $F_i$, $F_j$ with vertex flags $v_0,\dots,v_{d-1}$ and $v'_0,\dots,v'_{d-1}$ the \emph{relative orientation} is the sign of \[ \det\bigl(F_j(v'_0),F_i(v_0),\dots,F_i(v_{d-1})\bigr)\cdot\det\bigl(F_i(v_0),F_j(v'_0),\dots,F_j(v'_{d-1})\bigr). \] Let $Z$ be a set of such lists. There is a $d$-polytope $P$ with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$ such that $Z$ is exactly the set of the positions of the marked faces in all realizations of $P$, if and only if (1) $Z$ is not empty, and with $F$ it contains each list to which one linear bijection takes $F$, up to positive factors; (2) each $F$ in $Z$ is the position of marked faces of these types in some $d$-polytope; (3) $Z$ is a finite union of sets given by polynomial equations and strict inequalities with rational coefficients; (4) any two marked facets have, for the same vertex flags, the same relative orientation in all members of $Z$. For $d=4$ and two tetrahedra condition \textup{(4)} cannot be left out."
Lean: `sets_of_joint_positions` for the equivalence, `orientation_needed` for the last sentence. Differences of the words:
1. The faces are named by a finite set J with at least two elements. The dimension of G_j is `r j`. A type is given by a polytope `G j`, and `HasMarkedFaces` says that `e j` takes the faces of `G j` to the faces of the marked face, in both directions.
2. Vectors are (1, x) and not (x, 1). Linear bijections go from ℝ × ℝ^d to ℝ^(d+1).
3. `HasMarkedFaces` has the dimension of the marked face as a clause. It follows from the type.
4. (2) lets the polytope depend on F. A position of marked faces "in some d-polytope" is a position in that polytope itself, not in all its realizations.
5. In (3) all inequalities are p > 0. The polynomials have rational coefficients, and the coordinates of F are the numbers F_j(v)_a.
6. In (4) a marked face is a facet if `r j + 1 = d`. The sign is an element of `SignType`; it is never 0 for lists with (2). The determinants have the vectors as rows. The two vertex flags are arbitrary, and the same for all members of Z.
7. The hypotheses "dimension less than d" and "G_j is a polytope" are in the theorem as in the print, but the proof does not use them.
8. The last sentence holds in Lean for any two tetrahedra, that is, 3-polytopes with four vertices.
No cited theorem and no hypothesis beyond the statement. Axioms: propext, Classical.choice, Quot.sound.
Limits. Nothing is said on d = 3, on infinitely many marked faces, or on the size of P. The coefficients in (3) are rational. That real algebraic coefficients give the same sets is not in Lean.
Reader. A separate AI reader compared these two statements with the printed text: SAME for both.
-/

open Module Matrix

namespace MarkedFacets.Marked.JointPositions

open MarkedFacets.Challenge (IsPolytope IsFace IsCombIso Realization)
open MarkedFacets.Marked.EveryDimension (IsVertexFlag flag_iff)
open MarkedFacets.Marked.FacesEveryDimension (SameJointClass)

section definitions
variable {J : Type} {V : J → Type} {d : ℕ}

/-- `P` is a `d`-polytope with pairwise disjoint marked faces of the types of the polytopes `G j`. The list `e j` names the vertices of the marked face `j` by the vertices of `G j`, each of them once; these vertices
are a face of `P` of the dimension `r j` of `G j`; and a set `Y` of names is a face of `G j` if and only if `e j` takes it to a face of `P`. -/
def HasMarkedFaces {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) {U : Type} (P : U → Fin d → ℝ) (e : ∀ j, V j → U) : Prop :=
  IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = r j + 1) ∧
    ∀ j Y, IsFace P (e j '' Y) ↔ IsFace (G j) Y

/-- The marked faces `e j` of `w` are in the position `F`: one linear bijection takes the vectors `(1, w (e j v))` of all marked faces to positive multiples of the vectors `F j v`. -/
def InPosition (F : ∀ j, V j → Fin (d + 1) → ℝ) {U : Type} (w : U → Fin d → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • F j v

/-- There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all realizations of `P`. -/
def IsSetOfPositions {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U), HasMarkedFaces G P e ∧ Z = {F | ∃ w : Realization P, InPosition F w.1 e}

/-- `S` is a finite union of sets, each given by finitely many equations `p = 0` and finitely many strict inequalities `p > 0`, where the `p` are polynomials with rational coefficients. -/
def IsSemialgebraicOverRat {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial ν ℚ)), S = {y | ∃ i, (∀ p ∈ P i, MvPolynomial.aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < MvPolynomial.aeval y p}

/-- The relative orientation of the marked facets `i` and `j` in the position `F`, for the vertex flags `v` and `v'`: the sign of
`det (F j (v' 0), F i (v 0), …, F i (v (d-1))) * det (F i (v 0), F j (v' 0), …, F j (v' (d-1)))`. The vectors are the rows of the matrices. -/
noncomputable def relativeOrientation [NeZero d] (F : ∀ j, V j → Fin (d + 1) → ℝ) (i j : J) (v : Fin d → V i) (v' : Fin d → V j) : SignType :=
  SignType.sign (Matrix.det (Matrix.of (Fin.cons (F j (v' 0)) fun n => F i (v n)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
    Matrix.det (Matrix.of (Fin.cons (F i (v 0)) fun n => F j (v' n)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))

/-- (1) `Z` is not empty, and with `F` it contains each list to which one linear bijection takes `F`, up to positive factors. -/
def IsClosedUnderBijections (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop := Z.Nonempty ∧ ∀ F ∈ Z, ∀ F', SameJointClass F F' → F' ∈ Z

/-- (2) Each `F` in `Z` is the position of marked faces of the types of the `G j` in some `d`-polytope, which can depend on `F`. -/
def EachIsAPosition {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ F ∈ Z, ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U), HasMarkedFaces G P e ∧ InPosition F P e

/-- (3) `Z` is semialgebraic over the rational numbers. A list `F` is one point, with the coordinates `F j v a`. -/
def IsRationallySemialgebraic (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  IsSemialgebraicOverRat {x : (Σ j, V j) × Fin (d + 1) → ℝ | (fun j v a => x (⟨j, v⟩, a)) ∈ Z}

/-- (4) Any two marked facets have, for the same vertex flags, the same relative orientation in all members of `Z`. -/
def HasOneOrientation [NeZero d] {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ i j, i ≠ j → r i + 1 = d → r j + 1 = d → ∀ (v : Fin d → V i) (v' : Fin d → V j), IsVertexFlag {Y | IsFace (G i) Y} v → IsVertexFlag {Y | IsFace (G j) Y} v' →
    ∀ F ∈ Z, ∀ F' ∈ Z, relativeOrientation F i j v v' = relativeOrientation F' i j v v'

end definitions

section compare
variable {D : ℕ} {J : Type} {V : J → Type} {r : J → ℕ} {G : ∀ j, V j → Fin (r j) → ℝ}

lemma marked_iff {U : Type} {P : U → Fin (D + 1) → ℝ} {e : ∀ j, V j → U} : HasMarkedFaces G P e ↔ PT4.Jp.Marked (fun j => {Y | IsFace (G j) Y}) r P e :=
  ⟨fun ⟨a, b, c, d, f⟩ => ⟨a, ⟨b, c, fun j => (d j).1, fun j => (d j).2⟩, f⟩, fun ⟨a, b, f⟩ => ⟨a, b.inj, b.dis, fun j => ⟨b.fac j, b.rk j⟩, f⟩⟩

lemma positions_iff {Z : Set (∀ j, V j → Fin (D + 2) → ℝ)} : IsSetOfPositions (d := D + 1) G Z ↔ PT4.Jp.FullSet (fun j => {Y | IsFace (G j) Y}) r Z := by
  constructor
  · rintro ⟨U, fU, P, e, h, rfl⟩
    exact ⟨U, fU, P, e, marked_iff.1 h, fun F => ⟨fun ⟨w, hw⟩ => ⟨w.1, w.2.1, w.2.2, hw⟩, fun ⟨w, a, b, hw⟩ => ⟨⟨w, a, b⟩, hw⟩⟩⟩
  · rintro ⟨U, fU, P, e, h, hZ⟩
    exact ⟨U, fU, P, e, marked_iff.2 h, Set.ext fun F => (hZ F).trans ⟨fun ⟨w, a, b, hw⟩ => ⟨⟨w, a, b⟩, hw⟩, fun ⟨w, hw⟩ => ⟨w.1, w.2.1, w.2.2, hw⟩⟩⟩

lemma possible_iff {Z : Set (∀ j, V j → Fin (D + 2) → ℝ)} : EachIsAPosition (d := D + 1) G Z ↔ ∀ F ∈ Z, PT4.Jp.Possible (fun j => {Y | IsFace (G j) Y}) r F :=
  forall₂_congr fun _ _ => ⟨fun ⟨U, fU, P, e, h, k⟩ => ⟨U, fU, P, e, marked_iff.1 h, k⟩, fun ⟨U, fU, P, e, h, k⟩ => ⟨U, fU, P, e, marked_iff.2 h, k⟩⟩

lemma semialgebraic_iff {ν : Type} {S : Set (ν → ℝ)} : IsSemialgebraicOverRat S ↔ PT4.Sa.SemiAlg S := by
  constructor
  · rintro ⟨m, P, Q, rfl⟩
    refine ⟨Set.range fun i => {y : ν → ℝ | (∀ p ∈ P i, MvPolynomial.aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < MvPolynomial.aeval y p}, Set.finite_range _, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨P i, Q i, rfl⟩
    · ext y; simp only [Set.sUnion_range, Set.mem_iUnion]; exact Iff.rfl
  · rintro ⟨F, hF, hB, rfl⟩
    obtain ⟨m, f, -, rfl⟩ := hF.fin_param
    choose P Q h using fun i => hB (f i) ⟨i, rfl⟩
    refine ⟨m, P, Q, ?_⟩
    ext y
    simp only [Set.sUnion_range, Set.mem_iUnion]
    exact exists_congr fun i => by rw [h i]; exact Iff.rfl

lemma sign_eq_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : SignType.sign x = SignType.sign y ↔ (0 < x ↔ 0 < y) := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h' <;> simp [sign_pos, sign_neg, h, h', h.le, h'.le, not_lt.2]

/-- The determinant of a vector beside the hyperplane of a facet and the vectors of a vertex flag is not `0`. -/
lemma side_ne {W : Type} {g : W → Fin (D + 2) → ℝ} {v : Fin (D + 1) → W} (li : LinearIndependent ℝ fun n => g (v n)) {l q : Fin (D + 2) → ℝ} (h0 : ∀ u, l ⬝ᵥ g u = 0) (h1 : l ⬝ᵥ q ≠ 0) :
    PT4.Jp.side g v q ≠ 0 := by
  have key : LinearIndependent ℝ (Fin.cons q (fun n => g (v n)) : Fin (D + 2) → Fin (D + 2) → ℝ) := by
    refine linearIndependent_finCons.2 ⟨li, fun h => h1 ?_⟩
    have hs : Submodule.span ℝ (Set.range fun n => g (v n)) ≤ LinearMap.ker (dotProductBilin ℝ ℝ l) := Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact h0 _)
    exact hs h
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 key))

/-- The two determinants of the relative orientation are not `0`. -/
lemma orientation_ne [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (D + 2) → ℝ} (h : PT4.Jp.Possible L r F) {i j : J} (ij : i ≠ j)
    {v : Fin (D + 1) → V i} {v' : Fin (D + 1) → V j} (hv : PT4.Mx.CrnX (L i) v) (hv' : PT4.Mx.CrnX (L j) v') : PT4.Jp.ori F i j v v' ≠ 0 := by
  obtain ⟨K, l, l0, l1⟩ := PT4.Jp.pos_facts h
  exact mul_ne_zero (side_ne (PT4.Jp.crn_liG (K i) hv) (l0 i) (l1 i j ij _).ne') (side_ne (PT4.Jp.crn_liG (K j) hv') (l0 j) (l1 j i ij.symm _).ne')

lemma empty_face {n : ℕ} {A : Type} (g : A → Fin n → ℝ) : IsFace g ∅ := ⟨1, 0, fun i => by simp, by ext; simp⟩
lemma whole_face {n : ℕ} {A : Type} (g : A → Fin n → ℝ) : IsFace g Set.univ := ⟨0, 0, fun i => by simp, by ext; simp⟩

lemma orientation_iff [Fintype J] [∀ j, Fintype (V j)] [NeZero (D + 1)] {Z : Set (∀ j, V j → Fin (D + 2) → ℝ)} (hZ : ∀ F ∈ Z, PT4.Jp.Possible (fun j => {Y | IsFace (G j) Y}) r F) :
    HasOneOrientation (d := D + 1) G Z ↔ PT4.Jp.SameOri (fun j => {Y | IsFace (G j) Y}) r Z := by
  have fl : ∀ j (v : Fin (D + 1) → V j), IsVertexFlag {Y | IsFace (G j) Y} v ↔ PT4.Mx.CrnX {Y | IsFace (G j) Y} v := fun j v => flag_iff (empty_face _) (whole_face _)
  constructor
  · intro h i j ij hi hj v v' cv cv' F hF F' hF'
    exact (sign_eq_iff (orientation_ne (hZ F hF) ij cv cv') (orientation_ne (hZ F' hF') ij cv cv')).1 (h i j ij (by omega) (by omega) v v' ((fl i v).2 cv) ((fl j v').2 cv') F hF F' hF')
  · intro h i j ij hi hj v v' cv cv' F hF F' hF'
    have cv := (fl i v).1 cv
    have cv' := (fl j v').1 cv'
    exact (sign_eq_iff (orientation_ne (hZ F hF) ij cv cv') (orientation_ne (hZ F' hF') ij cv cv')).2 (h i j ij (by omega) (by omega) v v' cv cv' F hF F' hF')

/-- Every set of vertices of a simplex is a face. -/
lemma simplex_faces {A : Type} [Fintype A] {n : ℕ} (hA : Fintype.card A = n + 1) {g : A → Fin n → ℝ} (hg : IsPolytope g) (Y : Set A) : IsFace g Y := by
  classical
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range (PT4Fin.hom g)) := (PT4Fin.span_of_affine g hg.1).ge
  have li : LinearIndependent ℝ (PT4Fin.hom g) := linearIndependent_of_top_le_span_of_card_eq_finrank sp (by rw [hA, PT4Fin.finrank_Eh])
  let b := Basis.mk li sp
  refine (PT4.GConv.isFace_vf g Y).2 ⟨b.constr ℝ fun a => if a ∈ Y then (0 : ℝ) else 1, fun a ha => ?_, fun a ha => ?_⟩
  · have := b.constr_basis ℝ (fun a => if a ∈ Y then (0 : ℝ) else 1) a
    rw [Basis.mk_apply, ite_eq_left ha] at this; exact this
  · have := b.constr_basis ℝ (fun a => if a ∈ Y then (0 : ℝ) else 1) a
    rw [Basis.mk_apply, ite_eq_right ha] at this; rw [this]; exact one_pos

end compare

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- **Corollary 1.7: the sets of joint positions of one polytope.** Let `d ≥ 4` and `m ≥ 2`, let `G j` be `m` polytopes of dimensions less than `d`, and let `Z` be a set of lists `F`, where `F j` has one vector of `ℝ^(d+1)` for each
vertex of `G j`. There is a `d`-polytope with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all its realizations, if and only if (1) to (4)
hold. -/
theorem sets_of_joint_positions (d : ℕ) [NeZero d] (hd : 4 ≤ d) (J2 : 2 ≤ Fintype.card J) {r : J → ℕ} (_hr : ∀ j, r j < d) {G : ∀ j, V j → Fin (r j) → ℝ} (_hG : ∀ j, IsPolytope (G j))
    (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) :
    IsSetOfPositions G Z ↔ IsClosedUnderBijections Z ∧ EachIsAPosition G Z ∧ IsRationallySemialgebraic Z ∧ HasOneOrientation G Z := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  refine positions_iff.trans ((PT4.Jp.J7 (by omega) J2 Z).trans ⟨?_, ?_⟩)
  · rintro ⟨a, b, c, e, f⟩
    exact ⟨⟨a, b⟩, possible_iff.2 c, semialgebraic_iff.2 e, (orientation_iff c).2 f⟩
  · rintro ⟨⟨a, b⟩, c, e, f⟩
    have c := possible_iff.1 c
    exact ⟨a, b, c, semialgebraic_iff.1 e, (orientation_iff c).1 f⟩

open PT4.Jp in
/-- **Corollary 1.7, last sentence: condition (4) cannot be left out.** For `d = 4` and any two tetrahedra there is a set `Z` with (1), (2) and (3) that is not the set of the positions of the marked faces of one polytope. -/
theorem orientation_needed (G : Bool → Fin 4 → Fin 3 → ℝ) (hG : ∀ j, IsPolytope (G j)) :
    ∃ Z : Set (Bool → Fin 4 → Fin 5 → ℝ), IsClosedUnderBijections Z ∧ EachIsAPosition (V := fun _ => Fin 4) (r := fun _ => 3) (d := 4) G Z ∧ IsRationallySemialgebraic (V := fun _ => Fin 4) (d := 4) Z ∧
      ¬ IsSetOfPositions (V := fun _ => Fin 4) (r := fun _ => 3) (d := 4) G Z := by
  have J2 : 2 ≤ Fintype.card Bool := le_rfl
  have hL : (fun j => {Y | IsFace (G j) Y}) = fun _ : Bool => (Set.univ : Set (Set (Fin 4))) := funext fun j => Set.eq_univ_of_forall fun Y => simplex_faces (by simp) (hG j) Y
  refine ⟨{k | PT4.Dw.SameJD (V := fun _ => Fin 4) (rl (V := fun _ => Fin 4) gg) k ∨ PT4.Dw.SameJD (V := fun _ => Fin 4) (rl (V := fun _ => Fin 4) gh) k}, ⟨⟨_, .inl (PT4.Dg.sameJD_refl _)⟩, ?_⟩, ?_, semialgebraic_iff.2 ?_, fun F => ?_⟩
  · rintro k (h | h) k' h'
    exacts [.inl (sj_trans h h'), .inr (sj_trans h h')]
  · refine (possible_iff (D := 3) (V := fun _ => Fin 4) (r := fun _ => 3)).2 ?_
    rw [hL]
    rintro k (h | h)
    · obtain ⟨U, fU, P, e, M, H⟩ := possible_of (V := fun _ => Fin 4) (L := fun _ => Set.univ) (dm := fun _ => 3) le_rfl J2 gg facA_gg pos_gg
      exact ⟨U, fU, P, e, M, jm_same H h⟩
    · obtain ⟨U, fU, P, e, M, H⟩ := possible_of (V := fun _ => Fin 4) (L := fun _ => Set.univ) (dm := fun _ => 3) le_rfl J2 gh facA_gh pos_gh
      exact ⟨U, fU, P, e, M, jm_same H h⟩
  · exact PT4.Sa.SemiAlg.union (class_sa (V := fun _ => Fin 4) gg) (class_sa (V := fun _ => Fin 4) gh)
  · have F := (positions_iff (D := 3) (V := fun _ => Fin 4) (r := fun _ => 3)).1 F
    rw [hL] at F
    have O := (only_if le_rfl J2 F).2.2.2.2 false true (by decide) rfl rfl id id crn_id crn_id _ (.inl (PT4.Dg.sameJD_refl _)) _ (.inr (PT4.Dg.sameJD_refl _))
    rw [ori_gg, ori_gh] at O
    have := O.2 one_pos
    linarith

end MarkedFacets.Marked.JointPositions
