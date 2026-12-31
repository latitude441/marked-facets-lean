/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Exact
public import Library.TwoPolygonsJoint.OnlyIf
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoPolygonsJoint.Truncation
public import Library.TwoPolygonsJoint.Layerparts
public import Library.TwoPolygonsJoint.Defs
public import Library.Restrict.Main
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points
public import Library.TwoPolygonsJoint.PolygonPath
public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.Classes.Lattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Insertion. (1) and (2) are the two halves of `exactC`. The hypothesis `Weld` of `base_free` and `exact_sa` is the theorem `weld`. For (5) a base facet exists, because there are at least two facets. (6) is `real_fac`, `real_sys` and `real_all`. (7) is `circ`, `ex_sys` and `circ_sphere`.

Notes on the statements. S is compact in (1) to (5). For S that is not compact only (6), one half, is proved. No cited theorem, no hypothesis.

=== STATEMENTS
* facets_joint_compact : The conjunction of seven statements. WORDS. SETTING. A 4-POLYTOPE is given by the finite list of its vertices in R^4 (convex position, affine span R^4, each vertex listed once); the vertices have names. A FACE is the set of the names of the vertices where an affine function that is >= 0 on all vertices is 0. So the empty set and the set of all names are faces also. A FACET is a face that is not the set of all names and is in no other face but itself and the set of all names. A REALIZATION of the polytope v is ANY 4-polytope in R^4 with the same names and the same faces. CLASS. Two realizations are in one class if a linear bijection of R x R^4 carries each vector (1, vertex) to a positive multiple of the vector (1, vertex) with the same name (orientation may change). The CLASS SPACE Cls(v) is the set of the classes with the quotient topology. BASIC SET. The set S of the real solutions of finitely many polynomial equations f = 0 (f in E) and strict inequalities f > 0 (f in H) with rational coefficients, in finitely many coordinates. S has the topology of R^n. Compact, contractible: the usual meanings for this space. REGULAR. A real function on a set with given coordinates is regular if it is ONE quotient of two polynomials with rational coefficients in these coordinates and the denominator has no zero on the set. 3-POLYTOPE IN R^5 (`Fac3 L g`). g gives a vector of R^5 to each name of a finite set V such that: the vectors span a subspace of dimension 4; a linear form is > 0 on all of them; for each name v a linear form is 0 on g(v) and > 0 on all others; and L is exactly the list of the sets Z of names for which a linear form is 0 on Z and > 0 off Z. So the vectors are the vertices of a 3-polytope, each one up to a positive factor, and L is its face list (with the empty set and V). MANY LISTS. J is a finite set, the names of the marked facets, with at least two members. For each j in J: a finite set V_j of names, a face list L_j, and a list g_j of vectors of R^5. JOINT CLASS (`JointM`). A 4-polytope w with marked lists of vertices e_j, j in J, has the joint class of (g_j) if ONE linear bijection T from R x R^4 to R^5 carries (1, w(e_j(v))) to a positive multiple of g_j(v), for all j and all v together. THE LISTS OCCUR (`IsSysM`). There is a 4-polytope w with facets, one for each j, listed by e_j without repetition, no two of them with a common vertex, that has the joint class of (g_j). POSITION (`PosM g l`). l gives a linear form l_j on R^5 for each j, with l_j = 0 on all vectors of g_j and l_j > 0 on all vectors of g_i for each i other than j. THE JOINT FRAME MAP. Let forms l_j with `PosM` be given. Let sigma be the sum of all l_j (`sgm`). Scale each vector g_j(v) by a positive factor to sigma = 1 (`nr`). Let c_j be the mean of the scaled vertices of the list j (`ctr`), and p the mean of the c_j, j in J (`pM`). CORNER of the list j (`Cor`): a vertex a with three different vertices b, c, d and two facets A, B (2-dimensional faces) of the body: ab, ac, ad are edges; ab lies in exactly the two facets A and B; ac is the only other edge of A at a, ad the only other edge of B at a. All this is read from the face list L_j, so it does not depend on y. M_j (`mM`) is the list of the FOUR vectors c_j - p, b - a, c - a, d - a of R^5, where a, b, c, d stand for the scaled vertices of the corner of the list j. Fix one name j0 in J. The matrix A_j (4 x 4) is given by: the n-th vector of M_j is the sum over i of (A_j)_in times the i-th vector of M_(j0). The FIRST COLUMN of A_j gives the direction from p to c_j, the other three columns the frame of the facet j. For a family g_y, y in S, all this is done for each y; the corners are the same for all y. The JOINT FRAME MAP is y -> (A_j(y)), j in J. THE SET W_m (inside the definition `NullW`; m is the number of members of J). It is the set of the lists (B_j), j in J, of 4 x 4 matrices such that: all B_j are invertible; B_(j0) = 1; and for i other than j the first column of B_i is never a positive multiple of the first column of B_j. NULL-HOMOTOPIC IN W_m (`NullW`). There are ONE list K = (K_j) of matrices and maps H_j from [0,1] x S to the 4 x 4 matrices such that (H_j(t, y))_j is in W_m for ALL t and y, H_j(0, y) = K_j for ALL y in S, and H_j(1, y) = A_j(y). K is one constant list for all of S, also if S is not connected. K is not prescribed. THREE FORMS OF THE CONDITION, for a family g and a name j0: ONE CHOICE (`NullFrMN`): there is a choice of forms l_j(y) with `PosM` for each y, continuous in y, and of one corner for each list, such that the joint frame map is null-homotopic in W_m, with all entries of the H_j continuous on [0,1] x S. ALL CHOICES (`AllFr`): for EVERY choice of forms l_j(y) with `PosM` for each y, continuous in y, and EVERY choice of one corner for each list, there are matrices A_j(y) as above and they are null-homotopic in W_m, with all entries of the H_j continuous. (If no such forms exist, nothing is asked.) ONE CHOICE, SEMIALGEBRAIC (`NullFrMG`): as ONE CHOICE, but the entries of the forms and of the H_j are continuous and have semialgebraic graphs (finite unions of sets given by finitely many equations p = 0 and inequalities p > 0 with coefficients that are real algebraic numbers). REALIZED (`RealizedM`). There is a finite set U of names, a family Q_y, y in S, of 4-polytopes with the names U, and injective lists e_j: V_j -> U, for different j without a common value, such that (a) all Q_y have the same faces; each set e_j(V_j) is a facet of each Q_y; e_j(Z) is a face of Q_y exactly if Z is in L_j; (b) there are another basic set S' and a homeomorphism th from S' onto S whose coordinates are regular on S', and the coordinates of Q_th(z) are regular in z on S'; (c) for each y0 in S there is a homeomorphism Th from Cls(Q_y0) onto S such that for each realization w of Q_y0 and each y: Th(class of w) = y exactly if Q_y and w are in one class; Th is th after a homeomorphism from Cls(Q_y0) onto S' that is regular in both directions (the coordinates of the point are regular in the coordinates of the realization, on all realizations; and there is a choice of one realization in each class with coordinates regular on S'); (d) for EVERY realization w of Q_y0, with y = Th(class of w), w has with the lists e_j the joint class of (g_y,j), j in J. U, Q, e, S', th do not depend on y0. THEOREM. COMMON HYPOTHESES of parts 1 to 4. S is a non-empty COMPACT basic set; J is finite with at least two members; V_j finite, L_j any list of subsets of V_j; g_y,j lists of vectors with coordinates regular on S. PART 1 (`ExactOne`). For each j0: the family is realized if and only if each g_y,j is a 3-polytope with the face list L_j and the condition ONE CHOICE holds for j0. PART 2 (`ExactAll`). For each j0: the family is realized if and only if each g_y,j is a 3-polytope with the face list L_j, the lists occur for each y, and the condition ALL CHOICES holds for j0. PART 3 (`BaseFree`). If each g_y,j is a 3-polytope with the face list L_j: the condition ONE CHOICE holds for j0 if and only if it holds for j1, for any two names j0, j1. PART 4 (`ExactSemialg`). As part 1, with ONE CHOICE, SEMIALGEBRAIC in place of ONE CHOICE. PART 5 (`ContractibleAll`). Let S be a compact CONTRACTIBLE basic set and J, V, L, g as above. If each g_y,j is a 3-polytope with the face list L_j and the lists occur for each y, then the family is realized. PART 6 (`RealizedAll`). Let S be ANY non-empty basic set (compact or not) and g_y,j only CONTINUOUS in y. If the family is realized, then each g_y,j is a 3-polytope with the face list L_j, the lists occur for each y, and the condition ALL CHOICES holds for every j0. PART 7 (`CircleSphere`; one family of three tetrahedra over two sets). q_1, .., q_4 are the points (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1). For a point u of R^3, with points (x, t) of R^3 x R written as the vectors (1, x, t) of R^5: F_0 : (q_v/10, 4); F_1 : (q_v/10, 0); F_2(u) : (u + q_v/10, 1 + <u, q_v>/5), v = 1, .., 4. The face list of each is the list of all subsets of its four names. C is the unit circle y_0^2 + y_1^2 = 1 of R^2, with u = (y_0, y_1, 0). T is the unit sphere |u| = 1 of R^3. Then (i) for each y in C, and for each u in T, the three lists occur; (ii) for two points y, y' of C, if a linear bijection of R^5 carries each vector of the three lists at y to a positive multiple of the vector with the same name at y', then y = y'; (iii) the family over C is realized; (iv) the family over T is NOT realized. READ WITH CARE - In parts 1, 2, 4 the condition that the g_y,j are 3-polytopes with the lists L_j is part of the right side, not a hypothesis. In parts 3 and 5 it is a hypothesis. - In part 1 nothing is said on "the lists occur"; in part 2 it is a part of the right side. - "Realized" asks for ONE 4-polytope type with class space S. It does not say that the class space is regular in both directions to S itself, only to S'. - In ALL CHOICES the matrices A_j are given by "there is"; the text does not say that they are the only ones. S NOT EMPTY IS NEEDED: over the empty set part 1 without this hypothesis is false. "THE LISTS OCCUR" IS NEEDED IN PART 2: without these words the right side can hold and the family is not realized; if no forms exist, ALL CHOICES asks nothing. AT LEAST TWO MARKED FACETS is a hypothesis. THE COMPACTNESS OF S is a hypothesis of parts 1 to 5. For S that is not compact only part 6 is proved: "realized" implies the condition. Whether the condition is enough there is open here. NOT SAID - That the condition is enough for a realization when S is not compact. - One marked facet; facets with common vertices; marked polygons, edges or vertices; dimensions other than 4; empty S; sets given with inequalities f >= 0. - That C is not contractible. That the condition fails over T for every name is not a separate statement; it follows from part 1 and part 7. - How K, H, the forms or the names U are found; the number of names in U. - Classes with the names forgotten; the field of a class. - That the statements are new.
-/

/-! # Facets joint compact

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix unitInterval Module

namespace PT4.JqE

open PT4.Dm PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Js

open PT4.Ari (Basic)

/-- (1) THE EXACT THEOREM, ONE CHOICE: over a compact non-empty basic S a regular family of m >= 2 lists is realized if and only if each member is a 3-polytope with its face list and, for ONE choice of forms and corners, the joint frame map is null-homotopic in W_m; for each base facet j0 -/
def ExactOne : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (j0 : J),
    RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ NullFrMN j0 L g

/-- (2) THE EXACT THEOREM, ALL CHOICES: the same with: the members occur, and the condition holds for ALL choices of forms and corners -/
def ExactAll : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (j0 : J),
    RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ (∀ y, IsSysM (g y)) ∧ AllFr j0 L g

/-- (3) the condition does not depend on the base facet -/
def BaseFree : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (j0 j1 : J),
    NullFrMN j0 L g ↔ NullFrMN j1 L g

/-- (4) the exact theorem with a semialgebraic homotopy -/
def ExactSemialg : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (j0 : J),
    RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ NullFrMG j0 L g

/-- (5) over a compact contractible S each regular family of 3-polytopes whose members occur is realized -/
def ContractibleAll : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} [ContractibleSpace (Basic E H)] (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)),
    RealizedM E H L g

/-- (6) for EVERY non-empty S, compact or not, and g only continuous: a realized family has 3-polytopes with the lists L_j, its members occur, and the condition holds for ALL choices and each base facet -/
def RealizedAll : Prop := ∀ {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v a, Continuous fun y => g y j v a) (R : RealizedM E H L g),
    (∀ y j, Fac3 (L j) (g y j)) ∧ (∀ y, IsSysM (g y)) ∧ ∀ j0, AllFr j0 L g

/-- (7) three tetrahedra: over the whole 2-sphere the members occur and the family is not realized -/
def CircleSphere : Prop :=
    (∀ y : Basic Eci ∅, IsSysM (g3 (eqt y.1))) ∧ (∀ u : Basic Esp ∅, IsSysM (g3 u.1)) ∧
    (∀ (y y' : Basic Eci ∅) (T : EV 5 ≃ₗ[ℝ] EV 5) (k : Fin 3 → Fin 4 → ℝ), (∀ j v, 0 < k j v ∧ T (g3 (eqt y.1) j v) = k j v • g3 (eqt y'.1) j v) → y = y') ∧
    RealizedM Eci ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) (fun y => g3 (eqt y.1)) ∧ ¬ RealizedM Esp ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) fun u => g3 u.1

/-- THE MAIN THEOREM OF THIS FILE: m >= 2 disjoint marked facets of one 4-polytope with their relative position over a compact non-empty basic S; the seven statements in one conjunction -/
theorem facets_joint_compact : ExactOne ∧ ExactAll ∧ BaseFree ∧ ExactSemialg ∧ ContractibleAll ∧ RealizedAll ∧ CircleSphere := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _ E H ne co J _ V _ L g J2 gr j0; exact (exactC s E H ne co J j0 V L g J2 gr).1
  · intro s _ E H ne co J _ V _ L g J2 gr j0; exact (exactC s E H ne co J j0 V L g J2 gr).2
  · intro s _ E H ne co J _ V _ L g J2 gr K j0 j1; exact ⟨base_free weld ne co j0 j1 J2 gr K, base_free weld ne co j1 j0 J2 gr K⟩
  · intro s _ E H ne co J _ V _ L g J2 gr j0; exact exact_sa weld ne co j0 J2 gr
  · intro s _ E H _ co J _ V _ L g J2 gr K sys; exact contr co (Classical.choice (Fintype.card_pos_iff.1 (by omega))) J2 gr K sys
  · intro s _ E H ne J _ V _ L g J2 gc R; exact ⟨real_fac J2 R, real_sys R, real_all ne J2 gc R⟩
  · exact ⟨circ.2.2.2.2.1, ex_sys, circ.2.2.2.2.2.1, circ_sphere⟩

end PT4.JqE
