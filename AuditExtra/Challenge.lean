/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge

@[expose] public section

/-!
# The theorems of the introduction, stated a second time

An AI system wrote this file from the printed text (version 2 of the paper), to compare the formal statements with the print. It did not use the proofs, nor the statements of Theorems I, J and K and Corollaries 1.6 and 1.7
in the other files of this repository. `Solution.lean` and `SolutionK.lean` prove each statement.
One definition `Theorem_X : Prop` for each lettered theorem and each numbered corollary of the introduction. The file imports `MarkedFacets/Challenge.lean`, which imports Mathlib only, and it contains
no proof but the two side conditions of `evalAt`.

* `Theorem_A`, ..., `Theorem_F`, `Theorem_G_b`, `Theorem_H`, `Theorem_1_1`, ..., `Theorem_1_4`: the statements of `MarkedFacets/Challenge.lean`, which cover each printed clause. Part (ii) of Theorem C has no condition on the dimensions of the polytopes there, so it says more than the print;
  `TheoremCPrinted.lean` has the printed form.
* `Theorem_G_a`: the printed theorem with its clause "it can be realized without a model". `MarkedFacets/Challenge.lean` has the same clauses since release `marked-facets-v2.2`, and one more, on a contractible `S`.
* `Theorem_I`, `Theorem_J`, `Theorem_K`, `Theorem_1_6`, `Theorem_1_7`: new.
* `Theorem_1_6_spans`: Corollary 1.6 with the addition of the text after it. It came in with the release `marked-facets-v2.8`, after the theorem in `MarkedFacets/IndependentSpans.lean`.
-/

namespace AuditExtra.Challenge

open MvPolynomial Module Matrix
open MarkedFacets.Challenge (IsPolytope IsFace IsFacet Realization ShapeSpace classOf PairwiseDisjoint IsBasic IsRegularOn IsRegularMap IsBiregular PrescribesFace ContinuousFunctions
  SemialgebraicFunctions SemialgebraicHomotopies)
open MarkedFacets.Marked.EveryDimension (ArePositionForms IsVertexFlag scale facetMean centre)

/-! ## The statements that `MarkedFacets/Challenge.lean` has -/

/-- Theorem A. -/
def Theorem_A : Prop := MarkedFacets.Challenge.Theorem_A
/-- Theorem B. -/
def Theorem_B : Prop := MarkedFacets.Challenge.Theorem_B
/-- Corollary 1.1. -/
def Theorem_1_1 : Prop := MarkedFacets.Challenge.Corollary_1_1
/-- Theorem C. -/
def Theorem_C : Prop := MarkedFacets.Challenge.Theorem_C
/-- Corollary 1.2. -/
def Theorem_1_2 : Prop := MarkedFacets.Challenge.Corollary_1_2
/-- Corollary 1.3. -/
def Theorem_1_3 : Prop := MarkedFacets.Challenge.Corollary_1_3
/-- Corollary 1.4. -/
def Theorem_1_4 : Prop := MarkedFacets.Challenge.Corollary_1_4
/-- Theorem D. -/
def Theorem_D : Prop := MarkedFacets.Challenge.Theorem_D
/-- Theorem E. -/
def Theorem_E : Prop := MarkedFacets.Challenge.Theorem_E
/-- Theorem F. -/
def Theorem_F : Prop := MarkedFacets.Challenge.Theorem_F
/-- Theorem G (b). -/
def Theorem_G_b : Prop := MarkedFacets.Challenge.Theorem_G_b
/-- Theorem H. -/
def Theorem_H : Prop := MarkedFacets.Challenge.Theorem_H

/-! ## Theorem G (a), with its last clause -/

/-- **Theorem G (a).** Let `S` be a compact non-empty basic set, and let `F` be a regular family of systems of `m ≥ 2` facets on `S`. For each continuous choice of the forms and each choice of the
corners: `F` is realized if and only if its joint frame map `A` is homotopic to one constant, and if this holds, `F` is realized without a model, that is, with `S' = S` and `θ = id` in
Definition 1.5. The facet `j0` is the first one. -/
def Theorem_G_a : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → IsCompact S → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), MarkedFacets.Challenge.IsRegularFamily L F →
      ∀ (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ), MarkedFacets.Challenge.IsJointFrameMap (ContinuousFunctions S) L F j0 A →
        (MarkedFacets.Challenge.IsRealized F ↔ MarkedFacets.Challenge.HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
        (MarkedFacets.Challenge.HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A → MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized 4 F)

/-! ## Systems of faces of any dimensions: Theorem I and Corollary 1.6

The faces are named by a finite set `J`, the face `j` has the dimension `a j`, and `V j` is the set of the names of its vertices. -/

section faces
variable {ν J : Type} {V : J → Type}

/-- The list `g` has one vector on each edge of the cone over an `a`-polytope with the face list `L`: it spans a space of dimension `a + 1`; the empty set and each single vector are faces; and `L` is the
set of all faces. A face of `g` is the zero set in `g` of a linear form that is `≥ 0` on `g`. -/
structure IsConeOver {n : ℕ} (a : ℕ) {A : Type} (L : Set (Set A)) (g : A → Fin n → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = a + 1
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin n → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- `F` is a system of faces of `d`-polytopes, of the dimensions `a j`, with the face lists `L j`: there are linear forms `l j` with `l j = 0` on the face `j` and `l j > 0` on each other face. -/
def IsFaceSystem (d : ℕ) (a : J → ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j, IsConeOver (a j) (L j) (F j)) ∧ ∃ l, ArePositionForms F l

/-- `F` is a regular family of systems of faces on `S`, with fixed dimensions and fixed face lists. -/
def IsRegularFaceFamily (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v i, IsRegularOn S fun y => F y j v i) ∧ ∀ y, IsFaceSystem d a L (F y)

/-- The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P`, a model `θ : S' → S` and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both
directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, w (e j v))` of all marked faces to positive multiples of the vectors `F y j v`, where `y = θ (Θ' [w])`. (For
`w = P` it follows that the face `e j` has the dimension `a j` and the face list `L j`.) -/
def IsRealizedByFaces (d : ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ PairwiseDisjoint e ∧ (∀ j, IsFace P (Set.range (e j))) ∧ IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v

/-- The list `B` is in the space `W(a)`: each `B j` is a `d × (a j + 1)` matrix with independent columns, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`. -/
def InFaceSpace {d : ℕ} (a : J → ℕ) (B : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) : Prop :=
  (∀ j, LinearIndependent ℝ fun (i : Fin (a j + 1)) (r : Fin d) => B j r i) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun r => B i r 0) ≠ t • fun r => B j r 0

variable [Fintype J] [∀ j, Fintype (V j)]

/-- The vectors `M_j = (c_j - p, v_1 - v_0, …, v_(a_j) - v_0)`, where all vectors are scaled to `σ = 1`, `σ = ∑ l j`; `c_j` is the mean of the face `j`, `p` is the mean of the `c_j`, and
`v j` is a vertex flag of the face `j`. -/
noncomputable def faceFrame {d : ℕ} (a : J → ℕ) (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (j : J) : Fin (a j + 1) → Fin (d + 1) → ℝ :=
  Fin.cons (facetMean l F j - centre l F) fun i : Fin (a j) => scale (∑ i, l i) (F j (v j i.succ)) - scale (∑ i, l i) (F j (v j 0))

/-- The family `F` is contractible: for some continuous semialgebraic forms `l`, some vertex flags `v` and some continuous semialgebraic basis `R` of `ker σ`, the map `B` with `M_j = R B_j` is homotopic to one
constant by a semialgebraic homotopy `H` in `W(a)`. At the time `0` the homotopy has one value `K` on all of `S`, and at the time `1` it is `B`. -/
def IsContractible (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (R : S → Fin d → Fin (d + 1) → ℝ) (B : ∀ j, S → Matrix (Fin d) (Fin (a j + 1)) ℝ),
    ((∀ j i, (fun y => l j y i) ∈ SemialgebraicFunctions S) ∧ ∀ y, ArePositionForms (F y) fun j => l j y) ∧
    (∀ j, IsVertexFlag (L j) (v j)) ∧
    ((∀ n i, (fun y => R y n i) ∈ SemialgebraicFunctions S) ∧ ∀ y, LinearIndependent ℝ (R y) ∧ ∀ n, (∑ j, l j y) ⬝ᵥ R y n = 0) ∧
    (∀ y j i, faceFrame a (fun j => l j y) (F y) v j i = ∑ n, B j y n i • R y n) ∧
    ∃ (K : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) (H : ∀ j, unitInterval × S → Matrix (Fin d) (Fin (a j + 1)) ℝ),
      (∀ j n i, (fun x => H j x n i) ∈ SemialgebraicHomotopies S) ∧ (∀ x, InFaceSpace a fun j => H j x) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = B j y

end faces

/-- **Theorem I.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` faces of `d`-polytopes on `S`, of the dimensions `a j < d`. Then `F` is realized if
and only if there are a model `θ : S' → S` and a contractible regular family `F'` of systems on `S'`, with the same names, faces and dimensions, such that for each `y' ∈ S'` one linear bijection of
`ℝ^(d+1)` takes the vectors of `F' y'` to positive multiples of the corresponding vectors of `F (θ y')`. -/
def Theorem_I : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (a : J → ℕ), (∀ j, a j < d) → ∀ (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ), IsRegularFaceFamily d a L F →
      (IsRealizedByFaces d F ↔
        ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (F' : S' → ∀ j, V j → Fin (d + 1) → ℝ), IsBasic S' ∧ IsRegularMap θ ∧ IsRegularFaceFamily d a L F' ∧
          IsContractible d a L F' ∧ ∀ y', ∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (F' y' j v) = k j v • F (θ y') j v)

/-- **Corollary 1.6.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` faces of `d`-polytopes on `S`. If for each `y ∈ S` the linear spans of the lists
`F y j` are independent, then `F` is realized. -/
def Theorem_1_6 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (a : J → ℕ), (∀ j, a j < d) → ∀ (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ), IsRegularFaceFamily d a L F →
      (∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) → IsRealizedByFaces d F

/-- **Corollary 1.6 with the text after it.** The corollary adds to Theorem C (i) "that the spans of the marked faces are independent in every realization of `P`". The hypotheses are those of `Theorem_1_6`. The
conclusion is `IsRealizedByFaces d F`, written out, with one more clause: in every realization `w` of `P` the linear spans of the lists of the vectors `(1, w (e j v))`, one list for each marked face `j`, are independent. -/
def Theorem_1_6_spans : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (a : J → ℕ), (∀ j, a j < d) → ∀ (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ), IsRegularFaceFamily d a L F →
      (∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) →
        ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
          (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ PairwiseDisjoint e ∧ (∀ j, IsFace P (Set.range (e j))) ∧ IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
            ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
              ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v) ∧
          ∀ w : Realization P, iSupIndep fun j => Submodule.span ℝ (Set.range fun v => ((1 : ℝ), w.1 (e j v)))

/-! ## The ring of a polytope: Theorem J -/

section rings
variable {σ : Type}

/-- The polynomials with rational coefficients without a zero on `X`. -/
def nonvanishing (X : Set (σ → ℝ)) : Submonoid (MvPolynomial σ ℚ) where
  carrier := {p | ∀ x ∈ X, aeval x p ≠ 0}
  one_mem' := fun x _ => by simp
  mul_mem' := fun hp hq x hx => by rw [map_mul]; exact mul_ne_zero (hp x hx) (hq x hx)

/-- The ring `ℚ[x]/I`, with all elements without a zero on `X` inverted. -/
abbrev RingAt (I : Ideal (MvPolynomial σ ℚ)) (X : Set (σ → ℝ)) : Type := Localization ((nonvanishing X).map (Ideal.Quotient.mk I))

/-- The value of the elements of `RingAt I X` at a point `x` of `X` at which all polynomials of `I` are `0`. -/
noncomputable def evalAt (I : Ideal (MvPolynomial σ ℚ)) (X : Set (σ → ℝ)) (x : σ → ℝ) (hx : x ∈ X) (hI : ∀ p ∈ I, aeval x p = (0 : ℝ)) : RingAt I X →+* ℝ :=
  IsLocalization.lift (M := (nonvanishing X).map (Ideal.Quotient.mk I)) (g := Ideal.Quotient.lift I ((aeval x : MvPolynomial σ ℚ →ₐ[ℚ] ℝ) : MvPolynomial σ ℚ →+* ℝ) hI) (by
    rintro ⟨_, p, hp, rfl⟩
    exact (hp x hx).isUnit)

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

/-- `T` is a spanning forest of this graph: a subgraph without cycles that joins the same pairs by paths. -/
structure IsSpanningForest (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Prop where
  le : T ≤ offGraph P
  acyclic : T.IsAcyclic
  spanning : ∀ x y, (offGraph P).Reachable x y → T.Reachable x y

/-- The normalized slack matrices of `P`: real matrices with a row for each vertex and a column for each facet, with the entry `0` if the vertex lies on the facet and a positive entry otherwise, with the entry `1` at
the edges of `T`, and with all minors of size `d + 2` equal to `0`. -/
def normalizedSlack (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Set (V × Facet P → ℝ) :=
  {m | (∀ a g, a ∈ g.1 → m (a, g) = 0) ∧ (∀ a g, a ∉ g.1 → 0 < m (a, g)) ∧ (∀ a g, T.Adj (.inl a) (.inr g) → m (a, g) = 1) ∧
    ∀ (r : Fin (d + 2) → V) (c : Fin (d + 2) → Facet P), Matrix.det (Matrix.of fun i k => m (r i, c k)) = 0}

/-- The equations of the normalized slack matrices, for a matrix of unknowns. -/
noncomputable def slackIdeal (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Ideal (MvPolynomial (V × Facet P) ℚ) :=
  Ideal.span ({p | ∃ a g, a ∈ g.1 ∧ p = X (a, g)} ∪ {p | ∃ a g, T.Adj (.inl a) (.inr g) ∧ p = X (a, g) - 1} ∪
    {p | ∃ (r : Fin (d + 2) → V) (c : Fin (d + 2) → Facet P), p = Matrix.det (Matrix.of fun i k => X (r i, c k))})

/-- A normalized slack matrix is a zero of the equations. -/
theorem slackIdeal_zero {P : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Facet P)} {m : V × Facet P → ℝ} (hm : m ∈ normalizedSlack P T) : ∀ p ∈ slackIdeal P T, aeval m p = (0 : ℝ) := by
  intro p hp
  have : slackIdeal P T ≤ RingHom.ker (aeval m : MvPolynomial (V × Facet P) ℚ →ₐ[ℚ] ℝ) := by
    refine Ideal.span_le.2 ?_
    rintro q ((⟨a, g, h, rfl⟩ | ⟨a, g, h, rfl⟩) | ⟨r, c, rfl⟩)
    · simpa using hm.1 a g h
    · simpa [sub_eq_zero] using hm.2.2.1 a g h
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.map_det, ← hm.2.2.2 r c]
      congr 1
      ext i k
      simp
  exact this hp

/-- The ring `A_P`: the ring of the polynomials in the entries of a normalized slack matrix, modulo the equations, with all elements without a zero on the set of the normalized slack matrices inverted. -/
abbrev PolytopeRing (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : Type := RingAt (slackIdeal P T) (normalizedSlack P T)

/-- `m` belongs to the realization `w` of `P`: up to a positive factor for each row, the column of the facet `g` has the values at the vertices of an affine function. (If `m` is a normalized slack matrix, this
function is `0` on `g` and positive at the other vertices, so it is the form of the facet `g` of `w`, up to a positive factor.) -/
def IsSlackOf (P : V → Fin d → ℝ) (w : V → Fin d → ℝ) (m : V × Facet P → ℝ) : Prop :=
  ∃ r : V → ℝ, (∀ a, 0 < r a) ∧ ∀ g : Facet P, ∃ (b : ℝ) (c : Fin d → ℝ), ∀ a, m (a, g) = r a * (b + ∑ k, c k * w a k)

end slack

/-- **Theorem J.** Let `d ≥ 4`, let `I` be an ideal of `ℚ[y_1, …, y_n]` whose set `S` of real zeros is not empty, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices and, for each
choice of the spanning forest in the definition of `A_P`, an isomorphism `φ : A_P ≅ B_I` of `ℚ`-algebras that induces a homeomorphism `Θ` from the shape space of `P` onto `S`, regular in both directions: the
value of `φ x` at the point `Θ [w]` is the value of `x` at the normalized slack matrix of `w`. -/
def Theorem_J : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)), (realZeros I).Nonempty → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ N < Fintype.card V ∧
      ∀ T : SimpleGraph (V ⊕ Facet P), IsSpanningForest P T →
        ∃ (φ : PolytopeRing P T ≃ₐ[ℚ] IdealRing I) (Θ : ShapeSpace P ≃ₜ realZeros I), IsBiregular Θ ∧
          ∀ w : Realization P, ∃ (m : V × Facet P → ℝ) (hm : m ∈ normalizedSlack P T), IsSlackOf P w.1 m ∧
            ∀ x : PolytopeRing P T, evalAt I (realZeros I) (Θ (classOf w)).1 (Θ (classOf w)).2 (Θ (classOf w)).2 (φ x) = evalAt (slackIdeal P T) (normalizedSlack P T) m hm (slackIdeal_zero hm) x

/-! ## The number of vertices: Theorem K -/

/-- **Theorem K.** Let `j < d` and `d ≥ 4`, let `G` be a `j`-polytope, let `S` be a non-empty basic set, and let `F y`, `y ∈ S`, be realizations of `G` whose coordinates are regular on `S`. There is a number `n₀` such
that for every `n ≥ n₀` there are a `d`-polytope `P` with exactly `n` vertices, a list `e` of vertices of `P` and a homeomorphism `Θ` from the shape space of `P` onto `S`, regular in both directions, with the
two properties at the end of Theorem A (i), on the marked face and on subfields (`PrescribesFace`). -/
def Theorem_K : Prop :=
  ∀ j d : ℕ, j < d → 4 ≤ d → ∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty →
    ∀ F : S → Realization G, (∀ i a, IsRegularOn S fun y => (F y).1 i a) →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), Fintype.card V = n ∧ IsPolytope P ∧ PrescribesFace F P e Θ

/-! ## Sets of joint positions: Corollary 1.7 -/

section positions
variable {m : ℕ} {I : Fin m → Type} {r : Fin m → ℕ} {d : ℕ}

/-- `e` is a marked face of `P` with the type of `G`: an injective map from the names of `G` to the names of `P` whose image is a face, such that a set of names of `G` is a face of `G` if and only if its image is a
face of `P`. -/
def IsMarkedFace {A V : Type} {s d : ℕ} (G : A → Fin s → ℝ) (P : V → Fin d → ℝ) (e : A → V) : Prop :=
  Function.Injective e ∧ IsFace P (Set.range e) ∧ ∀ Z : Set A, IsFace G Z ↔ IsFace P (e '' Z)

/-- The marked faces `e j` of `w` are in the position `F`: one linear bijection takes all vectors `(1, w (e j i))` to positive multiples of the vectors `F j i`. -/
def InPosition {V : Type} (w : V → Fin d → ℝ) (e : ∀ j, I j → V) (F : ∀ j, I j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, I j → ℝ), ∀ j i, 0 < k j i ∧ T (1, w (e j i)) = k j i • F j i

/-- `Z` is the set of the positions of pairwise disjoint marked faces of the types of the `G j` in all realizations of one `d`-polytope `P`. -/
def IsSetOfPositions (d : ℕ) (G : ∀ j, I j → Fin (r j) → ℝ) (Z : Set (∀ j, I j → Fin (d + 1) → ℝ)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ PairwiseDisjoint e ∧ (∀ j, IsMarkedFace (G j) P (e j)) ∧
    Z = {F | ∃ w : Realization P, InPosition w.1 e F}

/-- Condition (1): `Z` is not empty, and with `F` it contains each list to which one linear bijection takes `F`, up to positive factors. -/
def IsClosedUnderBijections (Z : Set (∀ j, I j → Fin (d + 1) → ℝ)) : Prop :=
  Z.Nonempty ∧ ∀ F ∈ Z, ∀ F' : ∀ j, I j → Fin (d + 1) → ℝ,
    (∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, I j → ℝ), ∀ j i, 0 < k j i ∧ T (F j i) = k j i • F' j i) → F' ∈ Z

/-- Condition (2): each `F` in `Z` is the position of pairwise disjoint marked faces of these types in some `d`-polytope. -/
def EachIsAPosition (G : ∀ j, I j → Fin (r j) → ℝ) (Z : Set (∀ j, I j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ F ∈ Z, ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ PairwiseDisjoint e ∧ (∀ j, IsMarkedFace (G j) P (e j)) ∧ InPosition P e F

/-- Condition (3): `Z` is a finite union of sets given by polynomial equations and strict inequalities with rational coefficients. A list is one point, with the coordinates `(j, i, a)`. -/
def IsRationalSemialgebraic (Z : Set (∀ j, I j → Fin (d + 1) → ℝ)) : Prop :=
  ∃ (n : ℕ) (E Q : Fin n → Finset (MvPolynomial (Σ j, I j × Fin (d + 1)) ℚ)),
    Z = {F | ∃ s, (∀ p ∈ E s, aeval (fun x : Σ j, I j × Fin (d + 1) => F x.1 x.2.1 x.2.2) p = (0 : ℝ)) ∧ ∀ p ∈ Q s, (0 : ℝ) < aeval (fun x : Σ j, I j × Fin (d + 1) => F x.1 x.2.1 x.2.2) p}

/-- The relative orientation of two facets, given by the lists `f` and `f'`, for the vertex flags `v` and `v'`: the sign of `det (f' v'_0, f v_0, …, f v_(d-1)) · det (f v_0, f' v'_0, …, f' v'_(d-1))`. -/
noncomputable def relativeOrientation [NeZero d] {A A' : Type} (f : A → Fin (d + 1) → ℝ) (f' : A' → Fin (d + 1) → ℝ) (v : Fin d → A) (v' : Fin d → A') : SignType :=
  SignType.sign (Matrix.det (Matrix.of (vecCons (f' (v' 0)) fun k => f (v k))) * Matrix.det (Matrix.of (vecCons (f (v 0)) fun k => f' (v' k))))

/-- Condition (4): any two marked facets have, for the same vertex flags, the same relative orientation in all members of `Z`. The marked face `j` is a facet if `G j` has the dimension `d - 1`. -/
def HasFixedOrientations [NeZero d] (G : ∀ j, I j → Fin (r j) → ℝ) (Z : Set (∀ j, I j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ i j, i ≠ j → r i + 1 = d → r j + 1 = d → ∀ (v : Fin d → I i) (v' : Fin d → I j), IsVertexFlag {Z | IsFace (G i) Z} v → IsVertexFlag {Z | IsFace (G j) Z} v' →
    ∀ F ∈ Z, ∀ F' ∈ Z, relativeOrientation (F i) (F j) v v' = relativeOrientation (F' i) (F' j) v v'

end positions

/-- **Corollary 1.7.** Let `d ≥ 4` and `m ≥ 2`, let `G j`, `j < m`, be polytopes of dimensions less than `d`, and let `Z` be a set of lists `F = (F j)`, where `F j` has one vector of `ℝ^(d+1)` for each vertex of
`G j`. There is a `d`-polytope with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all its realizations, if and only if (1),
(2), (3) and (4) hold. For `d = 4` and two tetrahedra condition (4) cannot be left out: some `Z` satisfies (1), (2) and (3) and is not such a set. (`NeZero d` says `d ≠ 0`; it follows from `d ≥ 4`.) -/
def Theorem_1_7 : Prop :=
  (∀ (d : ℕ) [NeZero d], 4 ≤ d → ∀ m : ℕ, 2 ≤ m → ∀ (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ Z : Set (∀ j, I j → Fin (d + 1) → ℝ),
      IsSetOfPositions d G Z ↔ IsClosedUnderBijections Z ∧ EachIsAPosition G Z ∧ IsRationalSemialgebraic Z ∧ HasFixedOrientations G Z) ∧
  ∀ G : Fin 2 → Fin 4 → Fin 3 → ℝ, (∀ j, IsPolytope (G j)) →
    ∃ Z : Set (∀ _ : Fin 2, Fin 4 → Fin (4 + 1) → ℝ), IsClosedUnderBijections Z ∧ EachIsAPosition (r := fun _ => 3) G Z ∧ IsRationalSemialgebraic Z ∧ ¬ IsSetOfPositions (r := fun _ => 3) 4 G Z

end AuditExtra.Challenge
