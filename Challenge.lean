/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# "Realization spaces of four-dimensional polytopes": Theorems 1 and 2 and Corollary 3

The statements, from Mathlib definitions only. The proofs of the three theorems at the end are left as `sorry` here and are given in `Solution.lean`. The definitions are, word for word and in the same order, those of the file
`MarkedFacets/ShortPaper/Definitions.lean` of this repository.

Conventions. A `d`-polytope is given by the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are the names of the vertices. A face is given by the set of the names of its vertices. A point `x` of `ℝ^d` is
homogenized to the vector `(1, x)` of `ℝ × ℝ^d`. The projective realization space of the paper is called `ShapeSpace` here.

The question. Fix the combinatorial type of a polytope, with names for its vertices. Which spaces occur as the space of all polytopes of this type, up to projective maps? Richter-Gebert (1996) proved that for
`4`-polytopes, up to affine maps and up to stable equivalence, all solution sets of finitely many polynomial equations and strict inequalities with rational coefficients occur. Theorem 1 gives such sets exactly, up
to a homeomorphism that is given in both directions by quotients of rational polynomials. Winter stated an exact form for polytopes of unrestricted dimension before (manuscript of October 2026); here the dimension is
each `d ≥ 4`. Theorem 2 prescribes the multiplicities of equations too, and Corollary 3 answers a question of Gouveia, Macchia, Thomas and Wiebe: a slack ideal need not be radical.
-/

namespace RealizationSpaces

open MvPolynomial Module Matrix

/-! ## Polytopes and faces -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position (`ConvexIndependent`: no point is in the convex hull of the others, so the points are distinct), and they span
`ℝ^d` affinely. The polytope is their convex hull. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face (`a = 0`, `b = 1`) and the whole polytope (`a = 0`, `b = 0`) are faces. -/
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

/-- The projective realization space `M(v)` of the paper: the realizations of `v` up to projective maps that keep the names, with the quotient topology. The relation is an equivalence relation, as the linear
bijections of `ℝ × ℝ^d` form a group; so two realizations have the same class if and only if they are projectively equivalent (`systems_classOf_eq` in `MarkedFacets/SolutionSystems.lean`). -/
def ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (ShapeSpace v) :=
  inferInstanceAs (TopologicalSpace (Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)))

/-- The class of a realization. -/
def classOf {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w

/-- The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`. -/
def IsOver {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : ShapeSpace v) (L : Subfield ℝ) : Prop := ∃ w : Realization v, classOf w = c ∧ ∀ a k, w.1 a k ∈ L

/-! ## Basic sets and regular functions -/

/-- `S` is a basic set: the solutions of finitely many equations `f = 0` (`f ∈ E`) and finitely many strict inequalities `f > 0` (`f ∈ P`), where the `f` are polynomials with rational
coefficients. Each of the two finite sets can be empty. -/
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

/-- The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no
zero on `X`. -/
def IsRegular {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q

/-- A function on a set `S` of points of `ℝ^ν` is regular. -/
def IsRegularOn {ν : Type} (S : Set (ν → ℝ)) (f : S → ℝ) : Prop := IsRegular (Subtype.val : S → ν → ℝ) f

/-- The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and
some choice `W` of one realization in each class is regular in the point of `S`. -/
def IsBiregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ n, IsRegular (fun (w : Realization v) (p : V × Fin d) => w.1 p.1 p.2) fun w => (Θ (classOf w)).1 n) ∧
    ∃ W : S → Realization v, (∀ y, classOf (W y) = Θ.symm y) ∧ ∀ a k, IsRegularOn S fun y => (W y).1 a k

/-! ## The ring of a polytope, for Theorem 2 -/

section rings
variable {σ : Type}

/-- The polynomials with rational coefficients without a zero on `X`. -/
def nonvanishing (X : Set (σ → ℝ)) : Submonoid (MvPolynomial σ ℚ) where
  carrier := {p | ∀ x ∈ X, aeval x p ≠ 0}
  one_mem' := fun x _ => by simp
  mul_mem' := fun hp hq x hx => by rw [map_mul]; exact mul_ne_zero (hp x hx) (hq x hx)

/-- The ring `ℚ[x]/I`, with all elements without a zero on `X` inverted. In both uses below the points of `X` are zeros of `I`, so an element of `ℚ[x]/I` has a value at each of them. -/
abbrev RingAt (I : Ideal (MvPolynomial σ ℚ)) (X : Set (σ → ℝ)) : Type := Localization ((nonvanishing X).map (Ideal.Quotient.mk I))

/-- The set of the real zeros of the ideal `I`. -/
def realZeros (I : Ideal (MvPolynomial σ ℚ)) : Set (σ → ℝ) := {y | ∀ p ∈ I, aeval y p = (0 : ℝ)}

/-- The ring `B_I`: `ℚ[y]/I` with all elements without a zero on the set of the real zeros of `I` inverted. -/
abbrev IdealRing (I : Ideal (MvPolynomial σ ℚ)) : Type := RingAt I (realZeros I)

end rings

section slack
variable {V : Type} {d : ℕ}

/-- The set of the facets of `P`. -/
def Facet (P : V → Fin d → ℝ) : Type := {Z : Set V // IsFacet P Z}

/-- The graph that joins each vertex to the facets on which it does not lie. -/
def offGraph (P : V → Fin d → ℝ) : SimpleGraph (V ⊕ Facet P) := SimpleGraph.fromRel fun x y => ∃ (a : V) (g : Facet P), x = .inl a ∧ y = .inr g ∧ a ∉ g.1

/-- `T` is a spanning forest of this graph: a subgraph without cycles that joins the same pairs by paths. Each polytope has one, as each graph has a spanning forest (`exists_isSpanningForest` in
`AuditExtra/Sanity.lean`). -/
structure IsSpanningForest (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Prop where
  le : T ≤ offGraph P
  acyclic : T.IsAcyclic
  spanning : ∀ x y, (offGraph P).Reachable x y → T.Reachable x y

/-- The normalized slack matrices of `P`. The slack matrix of a polytope has the value of the affine function of the facet `g` at the vertex `a` in the place `(a, g)`; its rank is `d + 1`, and the edges of `T` fix the
free factors of its rows and columns. So the set has the real matrices with a row for each vertex and a column for each facet, with the entry `0` if the vertex lies on the facet and a positive entry otherwise, with the entry `1` at
the edges of `T`, and with all minors of size `d + 2` equal to `0`. -/
def normalizedSlack (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Set (V × Facet P → ℝ) :=
  {m | (∀ a g, a ∈ g.1 → m (a, g) = 0) ∧ (∀ a g, a ∉ g.1 → 0 < m (a, g)) ∧ (∀ a g, T.Adj (.inl a) (.inr g) → m (a, g) = 1) ∧
    ∀ (r : Fin (d + 2) → V) (c : Fin (d + 2) → Facet P), Matrix.det (Matrix.of fun i k => m (r i, c k)) = 0}

/-- The equations of the normalized slack matrices, for a matrix of unknowns. -/
noncomputable def normalizedSlackIdeal (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Ideal (MvPolynomial (V × Facet P) ℚ) :=
  Ideal.span ({p | ∃ a g, a ∈ g.1 ∧ p = X (a, g)} ∪ {p | ∃ a g, T.Adj (.inl a) (.inr g) ∧ p = X (a, g) - 1} ∪
    {p | ∃ (r : Fin (d + 2) → V) (c : Fin (d + 2) → Facet P), p = Matrix.det (Matrix.of fun i k => X (r i, c k))})

/-- The ring `A_P`: the ring of the polynomials in the entries of a normalized slack matrix, modulo the equations, with all elements without a zero on the set of the normalized slack matrices inverted. -/
abbrev PolytopeRing (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Type := RingAt (normalizedSlackIdeal P T) (normalizedSlack P T)

/-- `m` belongs to the realization `w` of `P`: up to a positive factor for each row, the column of the facet `g` has the values at the vertices of an affine function. (If `m` is a normalized slack matrix, this
function is `0` on `g` and positive at the other vertices, so it is the form of the facet `g` of `w`, up to a positive factor.) -/
def IsSlackOf (P : V → Fin d → ℝ) (w : V → Fin d → ℝ) (m : V × Facet P → ℝ) : Prop :=
  ∃ r : V → ℝ, (∀ a, 0 < r a) ∧ ∀ g : Facet P, ∃ (b : ℝ) (c : Fin d → ℝ), ∀ a, m (a, g) = r a * (b + ∑ k, c k * w a k)

end slack

/-! ## The slack ideal over a field, for Corollary 3 -/

universe u

section slack
variable (K : Type u) [Field K] {V : Type} {d : ℕ} (P : V → Fin d → ℝ)

/-- The places of the slack matrix that are not prescribed zeros: a vertex and a facet on which it does not lie. -/
abbrev OffPlace : Type := {q : V × Facet P // q.1 ∉ q.2.1}

open Classical in
/-- The entry of the symbolic slack matrix over the field `K`: `0` if the vertex lies on the facet, and an unknown of its own otherwise. -/
noncomputable def symbolicEntry (a : V) (g : Facet P) : MvPolynomial (OffPlace P) K := if h : a ∈ g.1 then 0 else X ⟨(a, g), h⟩

/-- The ideal of the minors of size `d + 2` of the symbolic slack matrix. -/
noncomputable def minorIdeal : Ideal (MvPolynomial (OffPlace P) K) :=
  Ideal.span {f | ∃ (r : Fin (d + 2) → V) (c : Fin (d + 2) → Facet P), f = Matrix.det (Matrix.of fun i k => symbolicEntry K P (r i) (c k))}

/-- The slack ideal of `P` over the field `K`: the polynomials that lie, after multiplication by some monomial, in the ideal of the minors of size `d + 2`. (These polynomials form an ideal, so the ideal that
they generate has no other elements; `mem_slackIdeal` in `MarkedFacets/ShortPaper/Headlines.lean` proves this.) -/
noncomputable def slackIdeal : Ideal (MvPolynomial (OffPlace P) K) :=
  Ideal.span {f | ∃ m : OffPlace P →₀ ℕ, monomial m 1 * f ∈ minorIdeal K P}

end slack

/-! ## The theorems -/

/-- **Theorem 1.** Let `d ≥ 4`. (i) Let `S ⊆ ℝ^n` be a non-empty basic set, for any `n`, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices and a homeomorphism `Θ` from its projective realization
space onto `S`, regular in both directions. (ii) Let `P` be a `d`-polytope. There are a non-empty basic set `S` and a homeomorphism `Θ` from the projective realization space of `P` onto `S`, regular in both directions.
In both parts, for each subfield `L` of `ℝ`, a class is over `L` if and only if its image under `Θ` has all coordinates in `L`. -/
theorem theorem_1 :
    ∀ d : ℕ, 4 ≤ d →
      (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
          ∀ (c : ShapeSpace P) (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ c).1 k ∈ L) ∧
      ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ), IsPolytope P →
        ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (Θ : ShapeSpace P ≃ₜ S), IsBasic S ∧ S.Nonempty ∧ IsBiregular Θ ∧
          ∀ (c : ShapeSpace P) (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ c).1 k ∈ L := sorry

/-- **Theorem 2.** Let `d ≥ 4`, let `I` be an ideal of `ℚ[y_1, …, y_n]` whose set `S` of real zeros is not empty, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices and, for each
choice of the spanning forest `T` in the definition of `A_P` (`P` does not depend on `T`), an isomorphism `φ : A_P ≅ B_I` of `ℚ`-algebras that induces a homeomorphism `Θ` from the projective realization space of `P` onto `S`, regular in both
directions. The last clause says what "induces" means: the value of `φ x` at the point `Θ [w]` is the value of `x` at the normalized slack matrix `m` of `w`. Here `α` is the evaluation at `m` and `β` is the evaluation at
`Θ [w]`; a ring homomorphism to `ℝ` is determined by its values at the unknowns. -/
theorem theorem_2 :
    ∀ d : ℕ, 4 ≤ d → ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)), (realZeros I).Nonempty → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ N < Fintype.card V ∧
        ∀ T : SimpleGraph (V ⊕ Facet P), IsSpanningForest P T →
          ∃ (φ : PolytopeRing P T ≃ₐ[ℚ] IdealRing I) (Θ : ShapeSpace P ≃ₜ realZeros I), IsBiregular Θ ∧
            ∀ w : Realization P, ∃ m ∈ normalizedSlack P T, IsSlackOf P w.1 m ∧
              ∃ (α : PolytopeRing P T →+* ℝ) (β : IdealRing I →+* ℝ),
                (∀ s, α (algebraMap (MvPolynomial (V × Facet P) ℚ ⧸ normalizedSlackIdeal P T) (PolytopeRing P T) (Ideal.Quotient.mk (normalizedSlackIdeal P T) (X s))) = m s) ∧
                (∀ k, β (algebraMap (MvPolynomial (Fin n) ℚ ⧸ I) (IdealRing I) (Ideal.Quotient.mk I (X k))) = (Θ (classOf w)).1 k) ∧
                ∀ x : PolytopeRing P T, β (φ x) = α x := sorry

/-- **Corollary 3.** For each `d ≥ 4` there is a `d`-polytope with rational vertices, unique up to projective maps, whose slack ideal is not radical, over any field of characteristic `0`. In Lean: one polytope `P` serves for
all fields `K` of characteristic `0` in the universe `u`, and `u` is arbitrary. This answers a question of Gouveia, Macchia, Thomas and Wiebe, whether slack ideals are always radical. -/
theorem corollary_3 :
    ∀ d : ℕ, 4 ≤ d → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ (∀ a k, ∃ q : ℚ, P a k = q) ∧ ProjectivelyUnique P ∧
      ∀ (K : Type u) [Field K] [CharZero K], ¬ (slackIdeal K P).IsRadical := sorry

end RealizationSpaces
