/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file holds definitions only. It states Theorems A to H and Corollaries 1.1 to 1.4 of the paper Universality for projective realization spaces of polytopes and the joint position of marked facets, and one more statement, that the frame maps of Theorems E, F and G exist. It proves none of them. Theorems I, J and K and Corollaries 1.6 and 1.7 are not in this file: they are stated in `AuditExtra/Challenge.lean`, from the definitions of this file and its own. Each theorem is a proposition with a name; the proofs are in another file. So there is no argument to check here, only the agreement of the definitions with the paper.

Polytopes. A d-polytope is the list v of its vertices with their names: the points span R^d affinely and are in convex position. A set Z of names is a face if some affine function is >= 0 at all vertices and 0 exactly at the names in Z; the empty face and the whole polytope are faces. A facet is a maximal proper face. Two polytopes are projectively equivalent along a bijection s of the names if a linear bijection of R x R^d carries each (1, v_i) to a positive multiple of (1, w_(s(i))).

Realizations. A realization of v is a d-polytope with the same names and the same faces. The shape space M(v) is the set of the realizations up to projective maps that keep the names, with the quotient topology. A class is over a subfield L of R if one of its realizations has all coordinates in L. A list e of names is a face with the shape of G if it is injective, its image is a face, and an injective linear map carries each (1, G_i) to a positive multiple of (1, w_(e(i))). The restriction map takes the class of w to the class of the realization of G that is the shape of the face e of w.

Sets and functions. A basic set is given by finitely many equations f = 0 and inequalities f > 0 with rational polynomials f. A regular function is one quotient of two rational polynomials whose denominator has no zero on the set. A homeomorphism from M(v) to a basic set S is regular in both directions if the point of a class is a regular function of the coordinates of the realization, and if some choice of one realization in each class has coordinates that are regular on S. A semialgebraic set is a finite union of sets that are given by polynomial equations and strict inequalities with real algebraic coefficients.

Systems. A facet of a 4-polytope is given as a list of vectors of R^5 that span a hyperplane, are the extreme rays of a pointed cone, each once, and have a given list of faces. A system is a finite family of such lists F_j with linear forms l_j such that l_j = 0 on F_j and l_j > 0 on F_i for i not j. A regular family of systems on S has fixed face lists and regular coordinates. It is realized if there are a 4-polytope P, pairwise disjoint marked facets of P, a basic set S' with a homeomorphism S' -> S with regular coordinates and a homeomorphism from M(P) to S' that is regular in both directions, such that in every realization one linear bijection carries the vectors of all marked facets to positive multiples of the vectors of the system over the point of S.

Frame maps. Let s be the sum of the forms l_j, and scale all vectors to s = 1. Let c_j be the mean of the vectors of F_j, and p the mean of the c_j. A corner (a; b, c, d) is a vertex a with three edges ab, ac, ad, where ab is the common edge of two 2-faces, ac is the other edge of the first one at a and ad is the other edge of the second one at a. The frame M_j is the list (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j), and the joint frame map is the list of the matrices A_j with M_j = M_(j0) A_j. For two facets the frame map of the pair is the 3 x 3 matrix that compares the last three vectors. A homotopy to one constant runs in the space of the lists of invertible matrices whose matrix number j0 is 1 and whose first columns are, two by two, not positive multiples of each other; it starts at one list of matrices for all of S and ends at the frame map.

Bounded families. The explicit functions on S come from the regular functions and the real algebraic constants by sums, products, inverses of functions without zeros and square roots of positive functions. A family is bounded if explicit invertible 5 x 5 matrices and explicit positive factors bring all its systems into one compact set of systems with the same face lists.

Every dimension. Theorem H uses the same notions for facets of d-polytopes, d >= 4: lists of vectors of R^(d+1), and d x d matrices. In place of a corner each facet has a vertex flag: vertices v_0, ..., v_(d-1) and faces phi_0 < ... < phi_(d-1), the last one the whole facet, with v_i in phi_i and not in phi_(i-1). The frame M_j is the list (c_j - p, v_1 - v_0, ..., v_(d-1) - v_0). "Realized without a model" is "realized" with S' = S and the identity.

=== STATEMENTS
* Theorem_A : For `j < d` and `d ≥ 4` the statements (i) and (ii) hold for every `j`-polytope `G`, and for no other pair `(j, d)` do both hold for every `j`-polytope. This one equivalence is the printed (i), (ii) and (iii). Here (i) says: for each regular family F_y of realizations of G over a non-empty basic set S and each N there are a d-polytope P with more than N vertices, a marked face e and a homeomorphism from M(P) to S, regular in both directions, such that a class is over a subfield L of R if and only if its point has all coordinates in L, and e has the shape F_y in every realization over y. And (ii) says: for a d-polytope P with a marked face that has the shape of a realization of G there are such S, F and homeomorphism for this P and this face.
* Theorem_B : Let `d ≥ 5`. Every regular map between two non-empty basic sets is the restriction map of a `d`-polytope to a marked facet, in coordinates that are regular in both directions. For `d ≤ 4` this is false. In detail: for regular f : S -> T there are a polytope G, a d-polytope P with a marked facet e of the type of G and homeomorphisms from M(P) to S and from M(G) to T, both regular in both directions, that carry the restriction map to f.
* Corollary_1_1 : Let `d ≥ 4`, and let `G` be a `(d - 1)`-polytope that is projectively equivalent to one with real algebraic coordinates. There is a projectively unique `d`-polytope with a facet that is projectively equivalent to `G` in every realization.
* Theorem_C : For `d ≥ 4` the statements (i) and (ii) hold. For no `d ≤ 3` does (i) hold for all data. Here (i) says: for polytopes G_j of dimensions less than d, j < m, m >= 0, regular families F_j of realizations of G_j over one non-empty basic set S and each N there are a d-polytope P with more than N vertices, pairwise disjoint marked faces e_j and a homeomorphism from M(P) to S, regular in both directions, such that each e_j has the shape F_j(y) in every realization over y. And (ii) says: for a d-polytope P with marked faces of the types of polytopes G_j, with common vertices or not, there are a non-empty basic set S, regular families F_j and such a homeomorphism. Scope: the paper asks in both parts that the dimensions of the G_j are less than d. Here only (i) has this condition, so (ii) says more than the print; `AuditExtra/TheoremCPrinted.lean` deduces the printed form.
* Corollary_1_2 : Let `d ≥ 4`, and let `S` be a non-empty basic set. For `j < m` let `G j` be a polytope of dimension less than `d`, let `Ψ j` be a homeomorphism from its shape space onto a set `T j` that is regular in both directions, and let `f j : S → T j` be regular. There are a `d`-polytope `P` with pairwise disjoint marked faces `e j` of the types of the `G j` and a homeomorphism `Θ` from its shape space onto `S`, regular in both directions, with `Ψ j ∘ res j = f j ∘ Θ` for all `j`.
* Corollary_1_3 : Let `d ≥ 4`, let `G` be a polytope of dimension less than `d`, let `K i`, `i < k`, `k ≥ 1`, be subfields of `ℝ` of finite degree over `ℚ`, and let `F i` be a realization of `G` with all coordinates in `K i`. There is a `d`-polytope `P` with a marked face `e` whose shape space has exactly `k` elements `c i`; the marked face has the shape `F i` in every realization in the class `c i`; and `c i` is over a subfield `L` of `ℝ` if and only if `K i ⊆ L`.
* Corollary_1_4 : Let `d ≥ 4`, let `G j`, `j < m`, be polytopes of dimensions less than `d`, and let `X` be a set of lists of classes, one class of each `G j`. There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` whose shapes, in all realizations of `P`, are together exactly the lists in `X`, if and only if `X` is not empty and the set of all lists of realizations of the `G j` with classes in `X` is semialgebraic. A list of realizations is one point, with the coordinates `(j, i, a)`.
* Theorem_D : Let `d ≥ 4`, let `S` be a non-empty basic set, and let `X y`, `y ∈ S`, be `d`-polytopes with the same names and the same faces whose coordinates are regular on `S`. Let `𝓕` be a set, possibly empty, of pairwise disjoint facets of the `X y`, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices, an injective map `e` from the set of all vertices of the facets in `𝓕` to the vertices of `P`, and a homeomorphism `Θ` from the shape space of `P` onto `S`, regular in both directions, such that (a) for `G ∈ 𝓕` the set `e(G)` is a facet of `P`, and `e` takes the faces of `G` to faces of `P`; (b) for any realization `w` of `P` and `y = Θ [w]` one linear bijection takes the vector `(1, X y a)` to a positive multiple of `(1, w (e a))` for all vertices `a` of the facets in `𝓕` together.
* Theorem_E : Let `S` be a non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. If `F` is realized, then its joint frame map is homotopic to one constant, for each continuous choice of the forms and each choice of the corners; and for some semialgebraic choice of the forms and some choice of the corners the homotopy can be taken semialgebraic.
* Theorem_F : Let `S` be a non-empty basic set and let `F` be a regular family of systems of two facets on `S`. For each semialgebraic choice of the forms and each choice of the corners, `F` is realized if and only if its frame map `S → GL_3(ℝ)` is homotopic to one constant by a semialgebraic homotopy. If `S` is compact, every continuous choice and every continuous homotopy can be used.
* FrameMapsExist : The frame maps in Theorems E, F and G exist, for some semialgebraic choice of the forms and some choice of the corners. So these theorems are not empty. The paper proves this where it defines the frame map.
* Theorem_G_a : Let `S` be a compact non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. For each continuous choice of the forms and each choice of the corners, `F` is realized if and only if its joint frame map is homotopic to one constant, and then `F` is realized without a model. If `S` is also contractible, every such family is realized. (The paper does not print this last sentence.)
* Theorem_G_b : Let `S` be a non-empty basic set and let `F` be a bounded regular family of systems of at least two facets on `S`. Then `F` is realized if and only if, for some semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy `c` contracts `S` to a point, every bounded family is realized.
* Theorem_H : Let `d ≥ 4`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of at least two facets of `d`-polytopes on `S`. Then `F` is realized if and only if, for some continuous semialgebraic choice of the forms and some choice of a vertex flag of each facet, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice. If `S` is compact, then for each continuous choice of the forms and each choice of the vertex flags, `F` is realized if and only if the joint frame map is homotopic to one constant, and then `F` is realized without a model.
-/

/-!
# Theorems A to H and Corollaries 1.1 to 1.4, stated from Mathlib definitions only

This file is all that a reader has to trust about the statements that it has; the comment above names the results of the introduction that it does not have. It imports Mathlib and nothing else, every further notion is defined
here, and it contains no proof. Each theorem is a definition of type `Prop`. `Solution.lean` proves each of them.

Conventions. A `d`-polytope is given by the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are the names of the vertices. A face is given by
the set of the names of its vertices. A point `x` of `ℝ^d` is homogenized to the vector `(1, x)` of `ℝ × ℝ^d`; the paper writes `(x, 1)`. A space `ℝ^n` is written
`ν → ℝ` with a finite set `ν` of names of the coordinates.
-/

namespace MarkedFacets.Challenge

open MvPolynomial Module Matrix

/-! ## Polytopes and faces -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face and the whole polytope are faces. -/
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- `Z` is the set of the vertices of a facet: a maximal proper face. -/
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- The bijection `σ` of the vertices is an isomorphism of the face lattices. For the identity this says that `v` and `w` have the same faces. -/
def IsCombIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
For the identity this says that `v` and `w` are projectively equivalent, vertex by vertex. -/
def IsProjIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map. -/
def ProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ), IsPolytope w → ∀ σ : V ≃ W, IsCombIso v w σ → IsProjIso v w σ

/-! ## Realizations and the shape space -/

/-- The realizations of `v`: the `d`-polytopes with the same names and the same faces. The topology is that of the coordinates. -/
def Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Realization v) :=
  inferInstanceAs (TopologicalSpace {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)})

/-- The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology. The relation is an
equivalence relation (`Solution.lean`, `classOf_eq`). -/
def ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (ShapeSpace v) :=
  inferInstanceAs (TopologicalSpace (Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)))

/-- The class of a realization. -/
def classOf {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w

/-- The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`. -/
def IsOver {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : ShapeSpace v) (L : Subfield ℝ) : Prop := ∃ w : Realization v, classOf w = c ∧ ∀ a k, w.1 a k ∈ L

/-- `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries
`(1, G i)` to a positive multiple of `(1, w (e i))`. -/
def IsFaceWithShape {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, G i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))

/-- Lists of vertices are pairwise disjoint. -/
def PairwiseDisjoint {V J : Type} {I : J → Type} (e : ∀ j, I j → V) : Prop := ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))

/-- `ρ` is the restriction map of `v` to the marked face `e` of the type of `G`: in every realization `w` of `v` the list `e` is a face with the shape of a realization
of `G`, and `ρ` takes the class of `w` to the class of this realization. -/
def IsRestrictionMap {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace v → ShapeSpace G) : Prop :=
  ∀ w : Realization v, (∃ G' : Realization G, IsFaceWithShape G'.1 w.1 e) ∧ ∀ G' : Realization G, IsFaceWithShape G'.1 w.1 e → ρ (classOf w) = classOf G'

/-! ## Basic sets, regular functions, semialgebraic sets -/

/-- `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational
coefficients. -/
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

/-- The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no
zero on `X`. -/
def IsRegular {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q

/-- A function on a set `S` of points of `ℝ^ν` is regular. -/
def IsRegularOn {ν : Type} (S : Set (ν → ℝ)) (f : S → ℝ) : Prop := IsRegular (Subtype.val : S → ν → ℝ) f

/-- A map between two sets of points is regular: each coordinate is a regular function. -/
def IsRegularMap {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : S → T) : Prop := ∀ k, IsRegularOn S fun x => (f x).1 k

/-- The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and
some choice `W` of one realization in each class is regular in the point of `S`. -/
def IsBiregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ n, IsRegular (fun (w : Realization v) (p : V × Fin d) => w.1 p.1 p.2) fun w => (Θ (classOf w)).1 n) ∧
    ∃ W : S → Realization v, (∀ y, classOf (W y) = Θ.symm y) ∧ ∀ a k, IsRegularOn S fun y => (W y).1 a k

/-- `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials
with real algebraic coefficients. -/
def IsSemialgebraic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial ν (algebraicClosure ℚ ℝ))), S = {y | ∃ i, (∀ p ∈ P i, aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < aeval y p}

/-! ## One marked face: Theorem A, Theorem B and Corollary 1.1 -/

/-- `Θ` is a homeomorphism, regular in both directions, from the shape space of `v` onto `S`; a class is over a subfield `L` of `ℝ` if and only if its point has all
coordinates in `L`; and in every realization `w` of `v` the list `e` is a face with the shape `F y`, `y = Θ [w]`. -/
def PrescribesFace {j d : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {G : I → Fin j → ℝ} (F : S → Realization G) (v : V → Fin d → ℝ) (e : I → V)
    (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  IsBiregular Θ ∧ (∀ (c : ShapeSpace v) (L : Subfield ℝ), IsOver c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ ∀ w : Realization v, IsFaceWithShape (F (Θ (classOf w))).1 w.1 e

/-- Theorem A (i) for the `j`-polytope `G` and the dimension `d`: each regular family of realizations of `G` over a non-empty basic set occurs, with more than `N`
vertices. -/
def EveryFamilyOccurs {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) : Prop :=
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : S → Realization G), IsBasic S → S.Nonempty → (∀ i a, IsRegularOn S fun y => (F y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), N < Fintype.card V ∧ IsPolytope P ∧ PrescribesFace F P e Θ

/-- Theorem A (ii) for the `j`-polytope `G` and the dimension `d`: for a `d`-polytope with a marked face that is projectively equivalent to a realization of `G` the
shapes are such a family. -/
def NothingElseOccurs {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) : Prop :=
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : I → V), IsPolytope P → (∃ G' : Realization G, IsFaceWithShape G'.1 P e) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : S → Realization G) (Θ : ShapeSpace P ≃ₜ S),
      IsBasic S ∧ S.Nonempty ∧ (∀ i a, IsRegularOn S fun y => (F y).1 i a) ∧ PrescribesFace F P e Θ

/-- **Theorem A.** For `j < d` and `d ≥ 4` the statements (i) and (ii) hold for every `j`-polytope `G`, and for no other pair `(j, d)` do both hold for every
`j`-polytope. This one equivalence is the printed (i), (ii) and (iii). -/
def Theorem_A : Prop :=
  ∀ j d : ℕ, ((∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → EveryFamilyOccurs d G) ∧
      ∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → NothingElseOccurs d G) ↔ j < d ∧ 4 ≤ d

/-- The statement of Theorem B for the dimension `d`: every regular map `f : S → T` between non-empty basic sets is, in suitable coordinates, the restriction map of a
`d`-polytope `P` to a marked facet `e` of the type of a polytope `G`. -/
def EveryMapIsARestriction (d : ℕ) : Prop :=
  ∀ (n m : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin m → ℝ)), IsBasic S → S.Nonempty → IsBasic T → T.Nonempty → ∀ f : S → T, IsRegularMap f →
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace G ≃ₜ T)
      (ρ : ShapeSpace P → ShapeSpace G),
      IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRestrictionMap G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ ∀ c, Ψ (ρ c) = f (Θ c)

/-- **Theorem B.** Let `d ≥ 5`. Every regular map between two non-empty basic sets is the restriction map of a `d`-polytope to a marked facet, in coordinates that
are regular in both directions. For `d ≤ 4` this is false. -/
def Theorem_B : Prop := (∀ d, 5 ≤ d → EveryMapIsARestriction d) ∧ ∀ d, d ≤ 4 → ¬ EveryMapIsARestriction d

/-- **Corollary 1.1.** Let `d ≥ 4`, and let `G` be a `(d - 1)`-polytope that is projectively equivalent to one with real algebraic coordinates. There is a projectively
unique `d`-polytope with a facet that is projectively equivalent to `G` in every realization. -/
def Corollary_1_1 : Prop :=
  ∀ d, 4 ≤ d → ∀ (I : Type) [Fintype I] (G : I → Fin (d - 1) → ℝ), IsPolytope G →
    (∃ G' : I → Fin (d - 1) → ℝ, IsPolytope G' ∧ IsProjIso G G' (Equiv.refl I) ∧ ∀ i a, IsAlgebraic ℚ (G' i a)) →
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V),
        IsPolytope P ∧ ProjectivelyUnique P ∧ IsFacet P (Set.range e) ∧ ∀ w : Realization P, IsFaceWithShape G w.1 e

/-! ## Several marked faces, shape by shape: Theorem C and its corollaries -/

/-- Theorem C (i) for the dimension `d`: regular families `F j` of realizations of polytopes `G j` of dimensions less than `d`, over one non-empty basic set, occur
together at pairwise disjoint marked faces. -/
def FamiliesOccurTogether (d : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ F : ∀ j, S → Realization (G j), (∀ j i a, IsRegularOn S fun y => (F j y).1 i a) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : ShapeSpace P ≃ₜ S),
        IsPolytope P ∧ N < Fintype.card V ∧ PairwiseDisjoint e ∧ IsBiregular Θ ∧ ∀ (w : Realization P) j, IsFaceWithShape (F j (Θ (classOf w))).1 w.1 (e j)

/-- Theorem C (ii) for the dimension `d`: the shapes of marked faces of a `d`-polytope, with common vertices or not, are such families. The paper asks that the polytopes `G j` have dimensions less than `d`;
this statement does not have that condition, so it says more. -/
def OnlyFamiliesOccur (d : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (G j)) →
    ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Realization (G j), IsFaceWithShape G'.1 P (e j)) →
      ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Realization (G j)) (Θ : ShapeSpace P ≃ₜ S), IsBasic S ∧ S.Nonempty ∧
        (∀ j i a, IsRegularOn S fun y => (F j y).1 i a) ∧ IsBiregular Θ ∧ ∀ (w : Realization P) j, IsFaceWithShape (F j (Θ (classOf w))).1 w.1 (e j)

/-- **Theorem C.** For `d ≥ 4` the statements (i) and (ii) hold. For no `d ≤ 3` does (i) hold for all data. -/
def Theorem_C : Prop := (∀ d, 4 ≤ d → FamiliesOccurTogether d ∧ OnlyFamiliesOccur d) ∧ ∀ d, d ≤ 3 → ¬ FamiliesOccurTogether d

/-- **Corollary 1.2.** Let `d ≥ 4`, and let `S` be a non-empty basic set. For `j < m` let `G j` be a polytope of dimension less than `d`, let `Ψ j` be a homeomorphism from
its shape space onto a set `T j` that is regular in both directions, and let `f j : S → T j` be regular. There are a `d`-polytope `P` with pairwise disjoint marked faces
`e j` of the types of the `G j` and a homeomorphism `Θ` from its shape space onto `S`, regular in both directions, with `Ψ j ∘ res j = f j ∘ Θ` for all `j`. -/
def Corollary_1_2 : Prop :=
  ∀ d, 4 ≤ d → ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty →
    ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
      ∀ (k : Fin m → ℕ) (T : ∀ j, Set (Fin (k j) → ℝ)) (Ψ : ∀ j, ShapeSpace (G j) ≃ₜ T j), (∀ j, IsBiregular (Ψ j)) →
        ∀ f : ∀ j, S → T j, (∀ j, IsRegularMap (f j)) →
          ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : ShapeSpace P ≃ₜ S) (res : ∀ j, ShapeSpace P → ShapeSpace (G j)),
            IsPolytope P ∧ PairwiseDisjoint e ∧ IsBiregular Θ ∧ ∀ j, IsRestrictionMap (G j) P (e j) (res j) ∧ ∀ c, Ψ j (res j c) = f j (Θ c)

/-- **Corollary 1.3.** Let `d ≥ 4`, let `G` be a polytope of dimension less than `d`, let `K i`, `i < k`, `k ≥ 1`, be subfields of `ℝ` of finite degree over `ℚ`, and let `F i`
be a realization of `G` with all coordinates in `K i`. There is a `d`-polytope `P` with a marked face `e` whose shape space has exactly `k` elements `c i`; the marked face has
the shape `F i` in every realization in the class `c i`; and `c i` is over a subfield `L` of `ℝ` if and only if `K i ⊆ L`. -/
def Corollary_1_3 : Prop :=
  ∀ d k : ℕ, 4 ≤ d → 1 ≤ k → ∀ K : Fin k → Subfield ℝ, (∀ i, FiniteDimensional ℚ (K i)) →
    ∀ (I : Type) [Finite I] (r : ℕ) (G : I → Fin r → ℝ), r < d → IsPolytope G → ∀ F : Fin k → Realization G, (∀ i x a, (F i).1 x a ∈ K i) →
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (c : Fin k ≃ ShapeSpace P), IsPolytope P ∧
        (∀ i (w : Realization P), classOf w = c i → IsFaceWithShape (F i).1 w.1 e) ∧ ∀ i (L : Subfield ℝ), IsOver (c i) L ↔ K i ≤ L

/-- **Corollary 1.4.** Let `d ≥ 4`, let `G j`, `j < m`, be polytopes of dimensions less than `d`, and let `X` be a set of lists of classes, one class of each `G j`. There is a
`d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` whose shapes, in all realizations of `P`, are together exactly the lists in `X`, if and only
if `X` is not empty and the set of all lists of realizations of the `G j` with classes in `X` is semialgebraic. A list of realizations is one point, with the
coordinates `(j, i, a)`. -/
def Corollary_1_4 : Prop :=
  ∀ d, 4 ≤ d → ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ X : Set (∀ j, ShapeSpace (G j)),
      (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ PairwiseDisjoint e ∧
        (∀ (w : Realization P) j, ∃ G' : Realization (G j), IsFaceWithShape G'.1 w.1 (e j)) ∧
        {c | ∃ w : Realization P, ∀ j, ∃ G' : Realization (G j), classOf G' = c j ∧ IsFaceWithShape G'.1 w.1 (e j)} = X) ↔
      X.Nonempty ∧ IsSemialgebraic {z : (Σ j, I j × Fin (r j)) → ℝ | ∃ w : ∀ j, Realization (G j), (fun j => classOf (w j)) ∈ X ∧ ∀ j i a, (w j).1 i a = z ⟨j, i, a⟩}

/-! ## Several marked facets in one position: Theorem D -/

/-- **Theorem D.** Let `d ≥ 4`, let `S` be a non-empty basic set, and let `X y`, `y ∈ S`, be `d`-polytopes with the same names and the same faces whose coordinates are regular
on `S`. Let `𝓕` be a set, possibly empty, of pairwise disjoint facets of the `X y`, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices, an
injective map `e` from the set of all vertices of the facets in `𝓕` to the vertices of `P`, and a homeomorphism `Θ` from the shape space of `P` onto `S`, regular in both
directions, such that (a) for `G ∈ 𝓕` the set `e(G)` is a facet of `P`, and `e` takes the faces of `G` to faces of `P`; (b) for any realization `w` of `P` and `y = Θ [w]` one linear
bijection takes the vector `(1, X y a)` to a positive multiple of `(1, w (e a))` for all vertices `a` of the facets in `𝓕` together. -/
def Theorem_D : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ (A : Type) [Finite A] (X : S → A → Fin d → ℝ),
    (∀ a k, IsRegularOn S fun y => X y a k) → (∀ y, IsPolytope (X y)) → (∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z) →
      ∀ 𝓕 : Set (Set A), (∀ y, ∀ G ∈ 𝓕, IsFacet (X y) G) → (∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G') → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ 𝓕, a ∈ G} → V) (Θ : ShapeSpace P ≃ₜ S),
          IsPolytope P ∧ N < Fintype.card V ∧ Function.Injective e ∧ IsBiregular Θ ∧
          (∀ G ∈ 𝓕, IsFacet P (e '' {a | a.1 ∈ G}) ∧ ∀ y, ∀ Z ⊆ G, IsFace (X y) Z → IsFace P (e '' {a | a.1 ∈ Z})) ∧
          ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : {a // ∃ G ∈ 𝓕, a ∈ G} → ℝ),
            ∀ a, 0 < c a ∧ T (1, X (Θ (classOf w)) a.1) = c a • ((1, w.1 (e a)) : ℝ × (Fin d → ℝ))

/-! ## Systems of facets in dimension four

The facets are named by a finite set `J`, and `V j` is the set of the names of the vertices of the facet `j`. A list of vectors of `ℝ^5` stands for the vertices of a facet,
up to positive factors. A linear form on `ℝ^5` is given by its coefficients, and `l ⬝ᵥ x` is its value at `x`. -/

section systems
variable {ν J : Type} {V : J → Type}

/-- The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single
vector are faces; and `L` is the set of all faces. Here a face of `g` is the zero set of a linear form that is `≥ 0` on `g`. -/
structure IsThreePolytope {A : Type} (L : Set (Set A)) (g : A → Fin 5 → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin 5 → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet. -/
def ArePositionForms (F : ∀ j, V j → Fin 5 → ℝ) (l : J → Fin 5 → ℝ) : Prop :=
  (∀ j v, l j ⬝ᵥ F j v = 0) ∧ ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ F j v

/-- `F` is a system of facets with the face lists `L j`. -/
def IsSystem (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin 5 → ℝ) : Prop := (∀ j, IsThreePolytope (L j) (F j)) ∧ ∃ l, ArePositionForms F l

/-- `F` is a regular family of systems on `S`, with the fixed face lists `L j`. -/
def IsRegularFamily {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  (∀ j v a, IsRegularOn S fun y => F y j v a) ∧ ∀ y, IsSystem L (F y)

/-- **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a
homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions. In every realization `w`
of `P` one linear bijection takes the vectors `(1, w (e j v))` of all marked facets to positive multiples of the vectors `F y j v`, where `y = θ (Θ' [w])`. -/
def IsRealized {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v

/-! ### Corners and the joint frame map -/

/-- `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face. -/
def IsTwoFace {A : Type} (L : Set (Set A)) (Z : Set A) : Prop := Z ∈ L ∧ Z ≠ Set.univ ∧ ∀ Z' ∈ L, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z

/-- `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both. -/
def IsEdge {A : Type} (L : Set (Set A)) (u v : A) : Prop := u ≠ v ∧ ∀ w, (∀ Z, IsTwoFace L Z → u ∈ Z → v ∈ Z → w ∈ Z) → w = u ∨ w = v

/-- `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other
edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`. -/
def IsCorner {A : Type} (L : Set (Set A)) (a b c d : A) : Prop :=
  IsEdge L a b ∧ IsEdge L a c ∧ IsEdge L a d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∃ Z₁ Z₂ : Set A, IsTwoFace L Z₁ ∧ IsTwoFace L Z₂ ∧ (a ∈ Z₁ ∧ b ∈ Z₁ ∧ c ∈ Z₁) ∧ (a ∈ Z₂ ∧ b ∈ Z₂ ∧ d ∈ Z₂) ∧
    (∀ Z, IsTwoFace L Z → a ∈ Z → b ∈ Z → Z = Z₁ ∨ Z = Z₂) ∧
    (∀ w, IsEdge L a w → w ∈ Z₁ → w = b ∨ w = c) ∧ ∀ w, IsEdge L a w → w ∈ Z₂ → w = b ∨ w = d

/-- The vector `x`, scaled to the value `1` of the form `s`. -/
noncomputable def scale (s x : Fin 5 → ℝ) : Fin 5 → ℝ := (s ⬝ᵥ x)⁻¹ • x

/-- The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`. -/
noncomputable def cornerFrame {A : Type} (s : Fin 5 → ℝ) (g : A → Fin 5 → ℝ) (a b c d : A) : Fin 3 → Fin 5 → ℝ :=
  ![scale s (g b) - scale s (g a), scale s (g c) - scale s (g a), scale s (g d) - scale s (g a)]

/-- A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet. -/
def IsChoice {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, ArePositionForms (F y) fun j => l j y) ∧ ∀ j, IsCorner (L j) (a j) (b j) (c j) (d j)

variable [Fintype J] [∀ j, Fintype (V j)]

/-- The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms. -/
noncomputable def facetMean (l : J → Fin 5 → ℝ) (F : ∀ j, V j → Fin 5 → ℝ) (j : J) : Fin 5 → ℝ := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, scale (∑ i, l i) (F j v)

/-- The point `p`: the mean of the points `c j`. -/
noncomputable def centre (l : J → Fin 5 → ℝ) (F : ∀ j, V j → Fin 5 → ℝ) : Fin 5 → ℝ := (Fintype.card J : ℝ)⁻¹ • ∑ j, facetMean l F j

/-- The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1). -/
noncomputable def frame (l : J → Fin 5 → ℝ) (F : ∀ j, V j → Fin 5 → ℝ) (a b c d : ∀ j, V j) (j : J) : Fin 4 → Fin 5 → ℝ :=
  vecCons (facetMean l F j - centre l F) (cornerFrame (∑ i, l i) (F j) (a j) (b j) (c j) (d j))

/-- **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point. The facet `j0` is
the first one. -/
def IsJointFrameMap {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i

omit [Fintype J] [∀ j, Fintype (V j)] in
/-- The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`. The homotopy is in the space `W_m`: all matrices are invertible, the matrix
of the first facet `j0` is `1`, and for `i ≠ j` the first column of the matrix `i` is not a positive multiple of the first column of the matrix `j`. At the time `0` it has one
value `K` on all of `S`, and at the time `1` it is `A`. -/
def HomotopicToOneConstant {S : Type} (j0 : J) (C : Set (unitInterval × S → ℝ)) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin 4) (Fin 4) ℝ) (H : J → unitInterval × S → Matrix (Fin 4) (Fin 4) ℝ), (∀ j a b, (fun x => H j x a b) ∈ C) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

end systems

/-! ### The classes of functions -/

/-- The continuous functions. -/
def ContinuousFunctions (X : Type) [TopologicalSpace X] : Set (X → ℝ) := {f | Continuous f}

/-- The continuous functions on `S` with a semialgebraic graph. -/
def SemialgebraicFunctions {ν : Type} (S : Set (ν → ℝ)) : Set (S → ℝ) :=
  {f | Continuous f ∧ IsSemialgebraic {z : ν ⊕ Unit → ℝ | ∃ y : S, z = Sum.elim y.1 fun _ => f y}}

/-- The continuous functions on `[0,1] × S` with a semialgebraic graph. A point of the graph has the coordinates `((y, t), f (t, y))`. -/
def SemialgebraicHomotopies {ν : Type} (S : Set (ν → ℝ)) : Set (unitInterval × S → ℝ) :=
  {f | Continuous f ∧ IsSemialgebraic {z : (ν ⊕ Unit) ⊕ Unit → ℝ | ∃ (t : unitInterval) (y : S), z = Sum.elim (Sum.elim y.1 fun _ => (t : ℝ)) fun _ => f (t, y)}}

/-- The explicit functions on `S`: they come from the regular functions and the real algebraic constants by sums, products, inverses of functions without zeros, and square
roots of positive functions. -/
inductive IsExplicit {ν : Type} (S : Set (ν → ℝ)) : (S → ℝ) → Prop
  | regular {f} : IsRegularOn S f → IsExplicit S f
  | constant {a : ℝ} : IsAlgebraic ℚ a → IsExplicit S fun _ => a
  | add {f f'} : IsExplicit S f → IsExplicit S f' → IsExplicit S fun y => f y + f' y
  | mul {f f'} : IsExplicit S f → IsExplicit S f' → IsExplicit S fun y => f y * f' y
  | inv {f} : IsExplicit S f → (∀ y, f y ≠ 0) → IsExplicit S fun y => (f y)⁻¹
  | sqrt {f} : IsExplicit S f → (∀ y, 0 < f y) → IsExplicit S fun y => Real.sqrt (f y)

/-- **Definition 11.1.** The family `F` is bounded: there are matrices `U y ∈ GL_5(ℝ)` and numbers `k y j v > 0`, all explicit functions of `y ∈ S`, and a compact set `K` of systems with
the face lists `L j`, such that for each `y` the system of the vectors `k y j v • U y (F y j v)` is in `K`. -/
def IsBounded {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) (K : Set (∀ j, V j → Fin 5 → ℝ)), (∀ y, (U y).det ≠ 0) ∧ (∀ i n, IsExplicit S fun y => U y i n) ∧
    (∀ j v, IsExplicit S fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧ IsCompact K ∧ (∀ x ∈ K, IsSystem L x) ∧ ∀ y, (fun j v => k y j v • (U y *ᵥ F y j v)) ∈ K

/-! ## Joint position: Theorems E, F and G -/

/-- **Theorem E.** Let `S` be a non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. If `F` is realized, then its joint frame map is
homotopic to one constant, for each continuous choice of the forms and each choice of the corners; and for some semialgebraic choice of the forms and some choice of the
corners the homotopy can be taken semialgebraic. -/
def Theorem_E : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → IsRealized F → ∀ j0 : J,
      (∀ A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
      ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A

/-- The frame map `M : S → GL_3(ℝ)` of a pair of facets, for some choice with forms in the class `C`: the three vectors of the corner of the second facet, scaled to `σ = 1`, are the
three vectors of the corner of the first facet times `M`. These vectors are in the space `l 0 = l 1 = 0`. -/
def IsPairFrameMap {S : Type} {V : Fin 2 → Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (M : S → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (l : Fin 2 → S → Fin 5 → ℝ) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j, cornerFrame (∑ i, l i y) (F y 1) (a 1) (b 1) (c 1) (d 1) j = ∑ i, M y i j • cornerFrame (∑ i, l i y) (F y 0) (a 0) (b 0) (c 0) (d 0) i

/-- The map `M` is homotopic to one constant in `GL_3(ℝ)`, by a homotopy with entries in the class `C`. -/
def MatrixHomotopicToOneConstant {S : Type} (C : Set (unitInterval × S → ℝ)) (M : S → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (H : unitInterval × S → Matrix (Fin 3) (Fin 3) ℝ), (∀ i j, (fun x => H x i j) ∈ C) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y

/-- **Theorem F.** Let `S` be a non-empty basic set and let `F` be a regular family of systems of two facets on `S`. For each semialgebraic choice of the forms and each choice of the
corners, `F` is realized if and only if its frame map `S → GL_3(ℝ)` is homotopic to one constant by a semialgebraic homotopy. If `S` is compact, every continuous choice and
every continuous homotopy can be used. -/
def Theorem_F : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ M, IsPairFrameMap (SemialgebraicFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M)) ∧
      (IsCompact S → ∀ M, IsPairFrameMap (ContinuousFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M))

/-- The frame maps in Theorems E, F and G exist, for some semialgebraic choice of the forms and some choice of the corners. So these theorems are not empty. The paper proves
this where it defines the frame map. -/
def FrameMapsExist : Prop :=
  (∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → ∀ j0 : J, ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A) ∧
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → ∃ M, IsPairFrameMap (SemialgebraicFunctions S) L F M

/-- `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`. -/
def IsRealizedWithoutModel {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v

/-- **Theorem G (a).** Let `S` be a compact non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. For each continuous choice of the forms and each
choice of the corners, `F` is realized if and only if its joint frame map is homotopic to one constant, and then `F` is realized without a model. If `S` is also contractible, every such family is realized. (The paper does not print this last sentence.) -/
def Theorem_G_a : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → IsCompact S → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A →
        (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
        (HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A → IsRealizedWithoutModel F)) ∧
      (ContractibleSpace S → IsRealized F)

/-- **Theorem G (b).** Let `S` be a non-empty basic set and let `F` be a bounded regular family of systems of at least two facets on `S`. Then `F` is realized if and only if, for some
semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy `c`
contracts `S` to a point, every bounded family is realized. -/
def Theorem_G_b : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → IsBounded L F →
      (∀ j0, IsRealized F ↔ ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
      ((∃ (c : unitInterval × S → S) (y0 : S), (∀ i, (fun x => (c x).1 i) ∈ SemialgebraicHomotopies S) ∧ (∀ y, c (0, y) = y0) ∧ ∀ y, c (1, y) = y) → IsRealized F)

end MarkedFacets.Challenge

/-! ## Joint position in every dimension: the definitions of Theorem H

They are the definitions above for systems of facets, with `ℝ^(d+1)` in the place of `ℝ^5`, `(d-1)`-polytopes in the place of `3`-polytopes, `d`-polytopes in the place of `4`-polytopes, `d × d` matrices in the place of
`4 × 4` matrices, and a vertex flag in the place of a corner. They have the same names in a namespace of their own. For `d = 4` the notions "regular family" and "realized" are those above (`JointEveryDimension.lean`, `family_four` and `realized_four`). -/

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

namespace MarkedFacets.Marked.CompactEveryDimension

open Matrix
open MarkedFacets.Challenge (IsPolytope IsFacet Realization ShapeSpace classOf IsBiregular)

/-- `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes. -/
def IsExactlyRealized (d : ℕ) {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v

end MarkedFacets.Marked.CompactEveryDimension

namespace MarkedFacets.Challenge

open MarkedFacets.Marked

/-- **Theorem H (joint position).** Let `d ≥ 4`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of at least two facets of `d`-polytopes on `S`. Then `F` is realized if and only if, for some
continuous semialgebraic choice of the forms and some choice of a vertex flag of each facet, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice.
If `S` is compact, let `A` be the joint frame map of any continuous choice of the forms and any choice of the vertex flags: `F` is realized if and only if `A` is homotopic to one constant by a continuous homotopy, and then `F` is
realized without a model. The facet `j0` is the first one. (`NeZero d` says `d ≠ 0`; it follows from `d ≥ 4` and gives the index `0` in `Fin d`.) -/
def Theorem_H : Prop :=
  ∀ (d : ℕ) [NeZero d], 4 ≤ d → ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ), EveryDimension.IsRegularFamily d L F → ∀ j0 : J,
      (EveryDimension.IsRealized d F ↔
        ∃ l v A, EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v ∧ EveryDimension.IsFrameMap F l v j0 A ∧ EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
      ((∃ l v A, EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v ∧ EveryDimension.IsFrameMap F l v j0 A ∧ EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) →
        ∀ l v A, EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v → EveryDimension.IsFrameMap F l v j0 A → EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
      (IsCompact S → ∀ l v A, EveryDimension.IsChoice (ContinuousFunctions S) L F l v → EveryDimension.IsFrameMap F l v j0 A →
        (EveryDimension.IsRealized d F ↔ EveryDimension.HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
        (EveryDimension.HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A → CompactEveryDimension.IsExactlyRealized d F))

end MarkedFacets.Challenge


/-!
# Statements for the Palomar registry

The definitions above are those of `MarkedFacets/Challenge.lean` of this repository, from Mathlib only. Each theorem below
states one of them; its proof is deliberately left as `sorry` here and is given in `Solution.lean`.
-/

namespace Palomar

open MarkedFacets.Challenge

/-- The statement `MarkedFacets.Challenge.Theorem_A` above (see its description there). -/
theorem theorem_A : Theorem_A := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_B` above (see its description there). -/
theorem theorem_B : Theorem_B := sorry

/-- The statement `MarkedFacets.Challenge.Corollary_1_1` above (see its description there). -/
theorem corollary_1_1 : Corollary_1_1 := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_C` above (see its description there). -/
theorem theorem_C : Theorem_C := sorry

/-- The statement `MarkedFacets.Challenge.Corollary_1_2` above (see its description there). -/
theorem corollary_1_2 : Corollary_1_2 := sorry

/-- The statement `MarkedFacets.Challenge.Corollary_1_3` above (see its description there). -/
theorem corollary_1_3 : Corollary_1_3 := sorry

/-- The statement `MarkedFacets.Challenge.Corollary_1_4` above (see its description there). -/
theorem corollary_1_4 : Corollary_1_4 := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_D` above (see its description there). -/
theorem theorem_D : Theorem_D := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_E` above (see its description there). -/
theorem theorem_E : Theorem_E := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_F` above (see its description there). -/
theorem theorem_F : Theorem_F := sorry

/-- The statement `MarkedFacets.Challenge.FrameMapsExist` above (see its description there). -/
theorem frameMapsExist : FrameMapsExist := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_G_a` above (see its description there). -/
theorem theorem_G_a : Theorem_G_a := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_G_b` above (see its description there). -/
theorem theorem_G_b : Theorem_G_b := sorry

/-- The statement `MarkedFacets.Challenge.Theorem_H` above (see its description there). -/
theorem theorem_H : Theorem_H := sorry

end Palomar
