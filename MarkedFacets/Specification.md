# Specification: what the Lean statements say

This page is for a referee who wants to check by eye that the Lean statements are the printed ones. It has the exact text of the basic definitions, the exact statements of Theorems A to K, and the axioms that Lean reports. It has no proofs.

**How to read it.** All definitions of Section 1 are in one file, `MarkedFacets/Challenge.lean`. That file imports Mathlib and nothing else. A list of points is a function `v : V → Fin d → ℝ`; the finite set `V` holds the names of the vertices. A space `ℝ^n` is written `ν → ℝ` with a finite set `ν`. `aeval x f` is the value of the polynomial `f` at `x`, `≃ₜ` is a homeomorphism, `≃ₗ[ℝ]` a linear bijection, and `l ⬝ᵥ x` the value of the linear form `l` at `x`. The comments of the source are left out here.

**AI systems wrote the Lean statements and this page.** No person has audited this page yet.

## 1. The basic notions

**1. Polytope with names** (Section 2.1). The points span `ℝ^d` and no point is in the convex hull of the others. This is the printed definition; each theorem asks in addition that `V` is finite.

`MarkedFacets/Challenge.lean`, line 64

```lean
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

**2. Face and facet** (Section 2.1). A face is a set of names on which some affine function is 0, while it is positive at all other vertices; a facet is a maximal proper face. The empty set and the whole polytope are faces.

`MarkedFacets/Challenge.lean`, lines 75, 79

```lean
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

**3. Same faces, and projective equivalence, vertex by vertex** (Section 2.1). For `σ` the identity these are "the same names and the same faces" and "a linear bijection takes each vertex vector to a positive multiple of the other one". The paper writes the vector `(x, 1)`; Lean writes `(1, x)`.

`MarkedFacets/Challenge.lean`, lines 83, 88

```lean
def IsCombIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)
def IsProjIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**4. Realizations and the shape space `M(P)`, with their topology** (Section 2.1). A realization has the same `d`, the same names and the same faces. Its topology is that of the vertex coordinates. The shape space is the set of classes with the quotient topology, as printed.

`MarkedFacets/Challenge.lean`, lines 99, 101, 106, 108, 112

```lean
def Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}
instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Realization v) :=
  inferInstanceAs (TopologicalSpace {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)})
def ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)
instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (ShapeSpace v) :=
  inferInstanceAs (TopologicalSpace (Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)))
def classOf {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w
```

**5. A class over a subfield `L` of `ℝ`** (Section 1.3). Some realization in the class has all its coordinates in `L`.

`MarkedFacets/Challenge.lean`, line 109

```lean
def IsOver {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : ShapeSpace v) (L : Subfield ℝ) : Prop := ∃ w : Realization v, classOf w = c ∧ ∀ a k, w.1 a k ∈ L
```

**6. Marked face with a given shape** (Sections 1.3 and 2.1). The list `e` names the vertices of a face of `w`, each once, and a projective map takes `G` to this face, vertex by vertex. That `e` takes the faces of `G` to faces of `w` follows from this.

`MarkedFacets/Challenge.lean`, line 113

```lean
def IsFaceWithShape {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, G i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))
```

**7. Restriction map** (Section 1.3). The map `ρ` takes the class of `w` to the class of its marked face. This property fixes `ρ`.

`MarkedFacets/Challenge.lean`, line 123

```lean
def IsRestrictionMap {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace v → ShapeSpace G) : Prop :=
  ∀ w : Realization v, (∃ G' : Realization G, IsFaceWithShape G'.1 w.1 e) ∧ ∀ G' : Realization G, IsFaceWithShape G'.1 w.1 e → ρ (classOf w) = classOf G'
```

**8. Basic set** (Section 1.3). Finitely many rational polynomials are 0 and finitely many others are positive. The empty set is allowed here; each theorem asks that `S` is not empty.

`MarkedFacets/Challenge.lean`, line 130

```lean
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}
```

**9. Regular function and regular map** (Section 1.3). One quotient of two rational polynomials serves on the whole set, and its denominator has no zero there.

`MarkedFacets/Challenge.lean`, lines 141, 144, 147

```lean
def IsRegular {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q
def IsRegularOn {ν : Type} (S : Set (ν → ℝ)) (f : S → ℝ) : Prop := IsRegular (Subtype.val : S → ν → ℝ) f
def IsRegularMap {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : S → T) : Prop := ∀ k, IsRegularOn S fun x => (f x).1 k
```

**10. Regular in both directions** (Section 1.3). The point `Θ [w]` is regular in the coordinates of `w`, and one realization `W y` in each class can be chosen with coordinates that are regular on `S`.

`MarkedFacets/Challenge.lean`, line 145

```lean
def IsBiregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ n, IsRegular (fun (w : Realization v) (p : V × Fin d) => w.1 p.1 p.2) fun w => (Θ (classOf w)).1 n) ∧
    ∃ W : S → Realization v, (∀ y, classOf (W y) = Θ.symm y) ∧ ∀ a k, IsRegularOn S fun y => (W y).1 a k
```

**11. Semialgebraic set** (Section 1.4). A finite union of sets that are given by finitely many equations and strict inequalities with real algebraic coefficients.

`MarkedFacets/Challenge.lean`, line 151

```lean
def IsSemialgebraic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial ν (algebraicClosure ℚ ℝ))), S = {y | ∃ i, (∀ p ∈ P i, aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < aeval y p}
```

**12. Systems of facets and regular families** (Section 1.5, formula (1.3)). Each list has one vector on each edge of the cone over a 3-polytope; the form `l j` is 0 on the facet `j` and positive on the others; in a family the face lists `L j` are fixed and the coordinates are regular.

`MarkedFacets/Challenge.lean`, lines 287, 294, 298, 301

```lean
structure IsThreePolytope {A : Type} (L : Set (Set A)) (g : A → Fin 5 → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin 5 → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
def ArePositionForms (F : ∀ j, V j → Fin 5 → ℝ) (l : J → Fin 5 → ℝ) : Prop :=
  (∀ j v, l j ⬝ᵥ F j v = 0) ∧ ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ F j v
def IsSystem (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin 5 → ℝ) : Prop := (∀ j, IsThreePolytope (L j) (F j)) ∧ ∃ l, ArePositionForms F l
def IsRegularFamily {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  (∀ j v a, IsRegularOn S fun y => F y j v a) ∧ ∀ y, IsSystem L (F y)
```

**13. Model and realized family** (Definition 1.5). The homeomorphism `θ : S' → S` from the model has regular coordinates. Its inverse is only continuous, as in the paper. So a realized family does not keep the fields of the points of `S` in general.

`MarkedFacets/Challenge.lean`, line 301

```lean
def IsRealized {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
```

**14. Joint frame map** (Definition 8.1). The four vectors `M_j` of each facet are written in the four vectors of the first facet: `M_j = M_{j0} A_j`. The auxiliary definitions `IsCorner`, `IsChoice`, `facetMean`, `centre` and `frame` are in lines 315 to 350 of the same file.

`MarkedFacets/Challenge.lean`, line 349

```lean
def IsJointFrameMap {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i
```

**15. Homotopic to one constant** (Section 1.5 and Definition 8.1). A homotopy through lists of invertible matrices in the printed space `W_m` joins one constant list, the same for all of `S`, to `A`. The class `C` says whether the homotopy is continuous or also semialgebraic. The time runs from the constant to `A`; the paper has the other direction.

`MarkedFacets/Challenge.lean`, line 357

```lean
def HomotopicToOneConstant {S : Type} (j0 : J) (C : Set (unitInterval × S → ℝ)) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin 4) (Fin 4) ℝ) (H : J → unitInterval × S → Matrix (Fin 4) (Fin 4) ℝ), (∀ j a b, (fun x => H j x a b) ∈ C) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y
```

## 2. The main theorems

For Theorems A to H the statement is a proposition in `Challenge.lean`, and `MarkedFacets/Solution.lean` proves it under the name `theorem_A`, and so on. Theorems I, J and K are stated in files of their own. Names in other files can have other letters: for example, `MarkedFacets.theorem_B` is the printed Theorem C.

**Theorem A.** (i) is `EveryFamilyOccurs`, (ii) is `NothingElseOccurs`, and the equivalence contains (iii).

`MarkedFacets/Challenge.lean`, lines 164, 170, 176, 183

```lean
def PrescribesFace {j d : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {G : I → Fin j → ℝ} (F : S → Realization G) (v : V → Fin d → ℝ) (e : I → V)
    (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  IsBiregular Θ ∧ (∀ (c : ShapeSpace v) (L : Subfield ℝ), IsOver c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ ∀ w : Realization v, IsFaceWithShape (F (Θ (classOf w))).1 w.1 e
def EveryFamilyOccurs {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) : Prop :=
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : S → Realization G), IsBasic S → S.Nonempty → (∀ i a, IsRegularOn S fun y => (F y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), N < Fintype.card V ∧ IsPolytope P ∧ PrescribesFace F P e Θ
def NothingElseOccurs {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) : Prop :=
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : I → V), IsPolytope P → (∃ G' : Realization G, IsFaceWithShape G'.1 P e) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : S → Realization G) (Θ : ShapeSpace P ≃ₜ S),
      IsBasic S ∧ S.Nonempty ∧ (∀ i a, IsRegularOn S fun y => (F y).1 i a) ∧ PrescribesFace F P e Θ
def Theorem_A : Prop :=
  ∀ j d : ℕ, ((∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → EveryFamilyOccurs d G) ∧
      ∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → NothingElseOccurs d G) ↔ j < d ∧ 4 ≤ d
```

**Theorem B.**

`MarkedFacets/Challenge.lean`, lines 189, 197

```lean
def EveryMapIsARestriction (d : ℕ) : Prop :=
  ∀ (n m : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin m → ℝ)), IsBasic S → S.Nonempty → IsBasic T → T.Nonempty → ∀ f : S → T, IsRegularMap f →
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace G ≃ₜ T)
      (ρ : ShapeSpace P → ShapeSpace G),
      IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRestrictionMap G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ ∀ c, Ψ (ρ c) = f (Θ c)
def Theorem_B : Prop := (∀ d, 5 ≤ d → EveryMapIsARestriction d) ∧ ∀ d, d ≤ 4 → ¬ EveryMapIsARestriction d
```

**Theorem C.** (i) is `FamiliesOccurTogether`, (ii) is `OnlyFamiliesOccur`. The paper asks in both parts that the dimensions of the `G j` are less than `d`; (ii) does not have this condition here, so it says more than the print.

`MarkedFacets/Challenge.lean`, lines 211, 219, 226

```lean
def FamiliesOccurTogether (d : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ F : ∀ j, S → Realization (G j), (∀ j i a, IsRegularOn S fun y => (F j y).1 i a) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : ShapeSpace P ≃ₜ S),
        IsPolytope P ∧ N < Fintype.card V ∧ PairwiseDisjoint e ∧ IsBiregular Θ ∧ ∀ (w : Realization P) j, IsFaceWithShape (F j (Θ (classOf w))).1 w.1 (e j)
def OnlyFamiliesOccur (d : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (G j)) →
    ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Realization (G j), IsFaceWithShape G'.1 P (e j)) →
      ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Realization (G j)) (Θ : ShapeSpace P ≃ₜ S), IsBasic S ∧ S.Nonempty ∧
        (∀ j i a, IsRegularOn S fun y => (F j y).1 i a) ∧ IsBiregular Θ ∧ ∀ (w : Realization P) j, IsFaceWithShape (F j (Θ (classOf w))).1 w.1 (e j)
def Theorem_C : Prop := (∀ d, 4 ≤ d → FamiliesOccurTogether d ∧ OnlyFamiliesOccur d) ∧ ∀ d, d ≤ 3 → ¬ FamiliesOccurTogether d
```

**Theorem D.**

`MarkedFacets/Challenge.lean`, line 261

```lean
def Theorem_D : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ (A : Type) [Finite A] (X : S → A → Fin d → ℝ),
    (∀ a k, IsRegularOn S fun y => X y a k) → (∀ y, IsPolytope (X y)) → (∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z) →
      ∀ 𝓕 : Set (Set A), (∀ y, ∀ G ∈ 𝓕, IsFacet (X y) G) → (∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G') → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ 𝓕, a ∈ G} → V) (Θ : ShapeSpace P ≃ₜ S),
          IsPolytope P ∧ N < Fintype.card V ∧ Function.Injective e ∧ IsBiregular Θ ∧
          (∀ G ∈ 𝓕, IsFacet P (e '' {a | a.1 ∈ G}) ∧ ∀ y, ∀ Z ⊆ G, IsFace (X y) Z → IsFace P (e '' {a | a.1 ∈ Z})) ∧
          ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : {a // ∃ G ∈ 𝓕, a ∈ G} → ℝ),
            ∀ a, 0 < c a ∧ T (1, X (Θ (classOf w)) a.1) = c a • ((1, w.1 (e a)) : ℝ × (Fin d → ℝ))
```

**Theorems E, F and G.** `IsPairFrameMap` is the 3 × 3 frame map of two facets, and `IsBounded` is Definition 11.1. The second part of `Theorem_G_a` (contractible `S`) is not printed. `IsRealizedWithoutModel` is `IsRealized` with `S' = S` and `θ` the identity; the proof of the words "without a model" is `compact_exact` in `MarkedFacets/CompactExact.lean`.

`MarkedFacets/Challenge.lean`, lines 403, 422, 437, 445, 456

```lean
def Theorem_E : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → IsRealized F → ∀ j0 : J,
      (∀ A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
      ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
def Theorem_F : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ M, IsPairFrameMap (SemialgebraicFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M)) ∧
      (IsCompact S → ∀ M, IsPairFrameMap (ContinuousFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M))
def IsRealizedWithoutModel {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v
def Theorem_G_a : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → IsCompact S → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A →
        (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
        (HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A → IsRealizedWithoutModel F)) ∧
      (ContractibleSpace S → IsRealized F)
def Theorem_G_b : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → IsBounded L F →
      (∀ j0, IsRealized F ↔ ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
      ((∃ (c : unitInterval × S → S) (y0 : S), (∀ i, (fun x => (c x).1 i) ∈ SemialgebraicHomotopies S) ∧ (∀ y, c (0, y) = y0) ∧ ∀ y, c (1, y) = y) → IsRealized F)
```

**Theorem H.** The definitions of Section 1, numbers 12 to 15, are repeated for each `d` in lines 479 to 559 of the same file, with a vertex flag (`IsVertexFlag`) in place of a corner. For `d = 4` the notions "regular family" and "realized" are proved to be those above (`family_four` and `realized_four` in `MarkedFacets/JointEveryDimension.lean`). The first two clauses are the first two sentences after the hypotheses. The last clause is the sentence on a compact `S`; there `IsExactlyRealized` is "realized without a model", that is, `IsRealized` with `S' = S` and `θ` the identity. `NeZero d` says that `d` is not 0.

`MarkedFacets/Challenge.lean`, line 564

```lean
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
```

**Theorem I.** The definitions for marked faces of any dimension, among them `IsContractible`, are in lines 69 to 118 of the same file.

`MarkedFacets/JointFaces.lean`, line 200

```lean
theorem joint_faces_every_dimension (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F) :
    IsRealized d a F ↔ ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (F' : S' → ∀ j, V j → Fin (d + 1) → ℝ),
      IsBasic S' ∧ IsRegularMap θ ∧ IsRegularFamilyOfFaces d a L F' ∧ IsContractible d a L F' ∧ ∀ y', SameJointClass (F' y') (F (θ y'))
```

**Theorem J.** The set `NF v T` is the set of the normalized slack matrices for the spanning forest `T`, and `Fac v` is the type of the facets.

`Library/Restrict/Slack.lean`, lines 54, 109, 156, 166

```lean
def Fac {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {Z : Set V // PT4Fin.IsFacet v Z}
structure Pos (v : V → Fin d → ℝ) (M : V × Fac v → ℝ) : Prop where
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  pos : ∀ i (Z : Fac v), i ∉ Z.1 → 0 < M (i, Z)
def graph (v : V → Fin d → ℝ) : SimpleGraph (V ⊕ Fac v) := SimpleGraph.fromRel fun a b => ∃ i Z, a = .inl i ∧ b = .inr Z ∧ i ∉ Z.1
def NF (v : V → Fin d → ℝ) [Finite V] (T : SimpleGraph (V ⊕ Fac v)) : Set (V × Fac v → ℝ) :=
  {M | Pos v M ∧ (Matrix.of fun i Z => M (i, Z)).rank ≤ d + 1 ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1}
```

`Library/Restrict/Lin.lean`, line 100

```lean
def SpanForest {W : Type} (T G : SimpleGraph W) : Prop := T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable
```

`NoZero S` is the set of the elements without a zero on the set `S` of real points, `At S` is the localization at it, and `atPt S p hp` is the value at the point `p`. `BI I` is the ring `B_I`, and `AP v T` is the ring `A_P`.

`Library/SlackRing/Definitions.lean`, lines 45, 53, 56, 79, 86, 91, 94, 97, 100

```lean
def NoZero (S : Set (C →ₐ[ℚ] ℝ)) : Submonoid C where
  carrier := {a | ∀ p ∈ S, p a ≠ 0}
  mul_mem' ha hb p hp := by rw [map_mul]; exact mul_ne_zero (ha p hp) (hb p hp)
  one_mem' p _ := by rw [map_one]; exact one_ne_zero
abbrev At (S : Set (C →ₐ[ℚ] ℝ)) : Type := Localization (NoZero S)
noncomputable def atPt (S : Set (C →ₐ[ℚ] ℝ)) (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S) : At S →+* ℝ :=
  IsLocalization.lift (M := NoZero S) (g := p.toRingHom) fun y => isUnit_iff_ne_zero.2 (y.2 p hp)
abbrev BI {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) : Type := At (Set.univ : Set ((MvPolynomial σ ℚ ⧸ I) →ₐ[ℚ] ℝ))
def slackEqs : Set (MvPolynomial (V × Fac v) ℚ) :=
  {f | ∃ i, ∃ Z : Fac v, i ∈ Z.1 ∧ f = X (i, Z)} ∪ {f | ∃ i, ∃ Z : Fac v, T.Adj (.inl i) (.inr Z) ∧ f = X (i, Z) - 1} ∪
    {f | ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), f = (Matrix.of fun s l => (X (a s, b l) : MvPolynomial (V × Fac v) ℚ)).det}
abbrev CP : Type := MvPolynomial (V × Fac v) ℚ ⧸ Ideal.span (slackEqs v T)
noncomputable def mk : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] CP v T := Ideal.Quotient.mkₐ ℚ _
def MP : Set (CP v T →ₐ[ℚ] ℝ) := {p | ∀ i, ∀ Z : Fac v, i ∉ Z.1 → 0 < p (mk v T (X (i, Z)))}
abbrev AP : Type := At (MP v T)
```

`Reg co f` says that `f` is one quotient of two polynomials with rational coefficients in the coordinates `co`, and that the denominator has no zero.

`Library/Restriction/Defs.lean`, line 246

```lean
def Reg {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q
```

The theorem has the isomorphism `φ` and the homeomorphism `Θ`. Its first clause says that `φ` induces `Θ`, and the last two say that `Θ` is regular in both directions.

`Library/SlackRing/EveryDimension.lean`, line 69

```lean
theorem theorem_J {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        (∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r) ∧
        (∀ j, PT4.G.Reg (Subtype.val : NF v T → V × Fac v → ℝ) fun c => (Θ c).1 j) ∧
        ∀ s, PT4.G.Reg (Subtype.val : {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0} → Fin n → ℝ) fun y => (Θ.symm y).1 s
```

`theorem_J_shape` in the same file is the same with the space of the projective classes of the realizations in the place of `NF v T`.

**Theorem K.** `PrescribesFace` is the predicate of Theorem A (i). The number `n₀` comes before `n`.

`MarkedFacets/VertexCounts.lean`, line 38

```lean
theorem every_large_number {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) {I : Type} [Finite I] {G : I → Fin j → ℝ} (hG : IsPolytope G) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (F : S → Realization G) (hS : IsBasic S) (hne : S.Nonempty)
    (hF : ∀ i a, IsRegularOn S fun y => (F y).1 i a) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), Fintype.card V = n ∧ IsPolytope P ∧ PrescribesFace F P e Θ
```

**Corollaries.** 1.1 to 1.4 are `Corollary_1_1` to `Corollary_1_4` in `Challenge.lean` (lines 201, 231, 242 and 252). Corollary 1.6 is `independent_faces` in `MarkedFacets/IndependentFaces.lean`. Corollary 1.7 is `sets_of_joint_positions`, and its last sentence `orientation_needed`, in `MarkedFacets/JointPositionSets.lean`.

## 3. The axioms

Output of `#print axioms` in Lean 4.36.0-rc1, run on 29 December 2026. The three axioms are the standard ones of Lean and Mathlib. A proof with a gap would show `sorryAx`.

```text
'MarkedFacets.Solution.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_G_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_G_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.theorem_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.frameMapsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Solution.classOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.compact_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.EveryDimension.joint_every_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.EveryDimension.realized_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.EveryDimension.family_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MarkedFacets.Marked.FacesEveryDimension.independent_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.JointPositions.sets_of_joint_positions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.Marked.JointPositions.orientation_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.SlackRing.theorem_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'PT4.SlackRing.theorem_J_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkedFacets.VertexCounts.every_large_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For these 27 names the list in `MarkedFacets/AXIOMS.txt` is the same. `bash check.sh MarkedFacets` builds the repository and makes that list again.
