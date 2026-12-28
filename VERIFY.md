# Verification guide: *Universality for projective realization spaces of polytopes and the joint position of marked facets*

This guide says, for each theorem of the paper that this release has, what Lean has proved and how you can check it yourself. It is for release `marked-facets-v1`.
The statements and the axiom lists below were printed by Lean from the compiled files. `CORRESPONDENCE.md` compares each statement with the printed text.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems all of this
  is in one file, `MarkedFacets/Challenge.lean`, which imports Mathlib only. The last five entries of Section 1 are the exceptions: the last sentence of Theorem G (a), Theorem H with its last sentence, Theorem I and Corollary 1.6 also use definitions of `MarkedFacets/CompactExact.lean`, `MarkedFacets/JointStatement.lean`, `MarkedFacets/CompactExactEveryDimension.lean` and `MarkedFacets/JointFaces.lean`; Section 3 prints them.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of `Challenge.lean` with `Solution.lean`.

| Section | Content |
|---|---|
| 1 | The main theorems (18 Lean theorems for the nine theorems (A to I) and five corollaries (1.1 to 1.4 and 1.6) of the introduction) |
| 2 | The other statements of the paper: in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md) |
| 3 | The definitions that the main theorems use (74); the 983 other ones are in `VERIFY-OTHER.md` |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## 1. The main theorems

Each entry has the same eight parts: the informal statement, the Lean name, the exact Lean statement, the principal definitions in words, the axioms, the hypotheses, the commit and the toolchain, and the commands. It also names the file with the hand proof. The printed text is that of the version of the paper that belongs to this release.

### 1.1 Theorem A

**1. Informal statement** (the printed text).

> Let $j<d$ and $d\ge4$, and let $G$ be a $j$-polytope.
>
> **(i)** Let $S$ be a non-empty basic set, let $F_y$, $y\in S$, be realizations of $G$ whose coordinates are regular on $S$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, a list $e$ of vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the following properties. In every realization $w$ of $P$ the list $e$ is the list of the vertices of a face, and a projective map takes this face to $F_y$, $y=\Theta([w])$, vertex by vertex. For each subfield $L$ of $\mathbb R$ a class is over $L$ if and only if its image under $\Theta$ has all coordinates in $L$.
>
> **(ii)** Let $P$ be a $d$-polytope, and let $e$ be a list of vertices of $P$ that is the list of the vertices of a face projectively equivalent to a realization of $G$, vertex by vertex. Then there are a non-empty basic set $S$, realizations $F_y$ of $G$ whose coordinates are regular on $S$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the two properties at the end of (i), on the marked face and on subfields, for these $P$ and $e$.
>
> **(iii)** The range is exact. Let now $j$ and $d$ be any natural numbers, without the hypotheses of the first line. The statements (i) and (ii) both hold for every $j$-polytope $G$ if and only if $j<d$ and $d\ge4$.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_A`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.face_theorem` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean (with the option `pp.funBinderTypes`, which shows the types of bound variables, and for the longer names without the prefix of an open namespace; the commands of part 8 use the standard options, so they print the same statement in another layout):

```lean
theorem MarkedFacets.Solution.theorem_A : MarkedFacets.Challenge.Theorem_A

def MarkedFacets.Challenge.Theorem_A : Prop :=
∀ (j d : ℕ),
  ((∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → EveryFamilyOccurs d G) ∧
      ∀ (I : Type) [Finite I] (G : I → Fin j → ℝ), IsPolytope G → NothingElseOccurs d G) ↔
    j < d ∧ 4 ≤ d
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `IsOver c L`: some realization in the class `c` has all coordinates in the field `L`. `EveryFamilyOccurs d G` is (i) and `NothingElseOccurs d G` is (ii), for all realizations of `G`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.NothingElseOccurs`](#def-markedfacets-challenge-nothingelseoccurs): Theorem A (ii) for the `j`-polytope `G` and the dimension `d`: for a `d`-polytope with a marked face that is projectively equivalent to a realization of `G` the shapes are such a family.
- [`MarkedFacets.Challenge.EveryFamilyOccurs`](#def-markedfacets-challenge-everyfamilyoccurs): Theorem A (i) for the `j`-polytope `G` and the dimension `d`: each regular family of realizations of `G` over a non-empty basic set occurs, with more than `N` vertices.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.PrescribesFace`](#def-markedfacets-challenge-prescribesface): `Θ` is a homeomorphism, regular in both directions, from the shape space of `v` onto `S`; a class is over a subfield `L` of `ℝ` if and only if its point has all coordinates in `L`; and in every realization `w` of `v` the list `e` is a face with the shape `F y`, `y = Θ [w]`.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsOver`](#def-markedfacets-challenge-isover): The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_A
#print MarkedFacets.Challenge.Theorem_A
#print axioms MarkedFacets.Solution.theorem_A
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/FaceExactDim/Main.lean`, for the theorem `PT4.Hd.face_theorem`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `famFacetAll`; its hand proof is in the first comment of `Library/FacetFamilyDim/Main.lean`. The files that `Library/FaceExactDim/Main.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** One equivalence gives (i), (ii) and the range (iii): for each pair `(j, d)`, the statements (i) and (ii) hold for all `j`-polytopes if and only if `j < d` and `d ≥ 4`.

### 1.2 Theorem B

**1. Informal statement** (the printed text).

> Let $d\ge5$. For all non-empty basic sets $S$, $T$ and every regular map $f\colon S\to T$ there are a $d$-polytope $P$ with a marked facet $e$ of the type of a polytope $G$ and homeomorphisms $\Theta\colon\mathcal M(P)\to S$ and $\Psi\colon\mathcal M(G)\to T$, regular in both directions, with $\Psi\circ\mathrm{res}_e=f\circ\Theta$. For $d\le4$ this is false.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_B`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.corollary_maps` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_B : MarkedFacets.Challenge.Theorem_B

def MarkedFacets.Challenge.Theorem_B : Prop :=
(∀ (d : ℕ), 5 ≤ d → EveryMapIsARestriction d) ∧ ∀ d ≤ 4, ¬EveryMapIsARestriction d
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `IsRestrictionMap G P e ρ`: in each realization `w` of `P` the list `e` is a face with the shape of a realization of `G`, and `ρ` takes the class of `w` to the class of this realization. `EveryMapIsARestriction d` is the printed sentence for one dimension `d`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.EveryMapIsARestriction`](#def-markedfacets-challenge-everymapisarestriction): The statement of Theorem B for the dimension `d`: every regular map `f : S → T` between non-empty basic sets is, in suitable coordinates, the restriction map of a `d`-polytope `P` to a marked facet `e` of the type of a polytope `G`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsRestrictionMap`](#def-markedfacets-challenge-isrestrictionmap): `ρ` is the restriction map of `v` to the marked face `e` of the type of `G`: in every realization `w` of `v` the list `e` is a face with the shape of a realization of `G`, and `ρ` takes the class of `w` to the class of this realization.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_B
#print MarkedFacets.Challenge.Theorem_B
#print axioms MarkedFacets.Solution.theorem_B
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/MarkedFaces.lean`, for the theorem `PL4F.corollary_maps`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `every_map`; its hand proof is in the first comment of `Library/Polytopes/EveryRegularMapIsAFacetMap.lean`. The files that `Library/MarkedFacetSteps/MarkedFaces.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The library theorem has three parts. This theorem is the last two; the first one is Corollary 1.2. The negation is for each `d ≤ 4`, also for `d < 4`.

### 1.3 Corollary 1.1

**1. Informal statement** (the printed text).

> Let $d\ge4$, and let $G$ be a $(d-1)$-polytope that is projectively equivalent to one with real algebraic coordinates. There is a projectively unique $d$-polytope with a facet that is projectively equivalent to $G$ in every realization.

**2. Lean theorem.** `MarkedFacets.Solution.corollary_1_1`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theoremADim` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.corollary_1_1 : MarkedFacets.Challenge.Corollary_1_1

def MarkedFacets.Challenge.Corollary_1_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (I : Type) [Fintype I] (G : I → Fin (d - 1) → ℝ),
      IsPolytope G →
        (∃ (G' : I → Fin (d - 1) → ℝ),
            IsPolytope G' ∧ IsProjIso G G' (Equiv.refl I) ∧ ∀ (i : I) (a : Fin (d - 1)), IsAlgebraic ℚ (G' i a)) →
          ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : I → V),
            IsPolytope P ∧
              ProjectivelyUnique P ∧ IsFacet P (Set.range e) ∧ ∀ (w : Realization P), IsFaceWithShape G (↑w) e
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `ProjectivelyUnique P`: every polytope with the same faces, for any bijection of the vertices, is projectively equivalent to `P` by this bijection. `IsAlgebraic ℚ x` (Mathlib): `x` is a root of a polynomial, not zero, with rational coefficients.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.ProjectivelyUnique`](#def-markedfacets-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `MarkedFacets.Challenge.IsPolytope G`
  - `∃ (G' : I → Fin (d - 1) → ℝ), MarkedFacets.Challenge.IsPolytope G' ∧ MarkedFacets.Challenge.IsProjIso G G' (Equiv.refl I) ∧ ∀ (i : I) (a : Fin (d - 1)), IsAlgebraic ℚ (G' i a)`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.corollary_1_1
#print MarkedFacets.Challenge.Corollary_1_1
#print axioms MarkedFacets.Solution.corollary_1_1
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/FacetAllDim/Main.lean`, for the theorem `PT4.Dim.theoremADim`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The files that `Library/FacetAllDim/Main.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** "Projectively unique" is for the labelled polytope.

### 1.4 Theorem C

**1. Informal statement** (the printed text).

> Let $d\ge4$, and let $G_1,\dots,G_m$, $m\ge0$, be polytopes of dimensions less than $d$.
>
> **(i)** Let $S$ be a non-empty basic set, let $F_{j,y}$, $y\in S$, be realizations of $G_j$ whose coordinates are regular on $S$, $1\le j\le m$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, pairwise disjoint lists $e_1,\dots,e_m$ of vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that in every realization $w$ of $P$ each $e_j$ is the list of the vertices of a face that is projectively equivalent to $F_{j,y}$, $y=\Theta([w])$, vertex by vertex.
>
> **(ii)** Conversely, let $P$ be a $d$-polytope with marked faces $e_1,\dots,e_m$ that are projectively equivalent to realizations of $G_1,\dots,G_m$. These faces may have common vertices. Then there are a non-empty basic set $S$, realizations $F_{j,y}$ of $G_j$ whose coordinates are regular on $S$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that in every realization $w$ of $P$ each $e_j$ is projectively equivalent to $F_{j,y}$, $y=\Theta([w])$, vertex by vertex.
>
> For no $d\le3$ does (i) hold for all data.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_C`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_B` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_C : MarkedFacets.Challenge.Theorem_C

def MarkedFacets.Challenge.Theorem_C : Prop :=
(∀ (d : ℕ), 4 ≤ d → FamiliesOccurTogether d ∧ OnlyFamiliesOccur d) ∧ ∀ d ≤ 3, ¬FamiliesOccurTogether d
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `PairwiseDisjoint e`: the marked faces have no common vertex. `FamiliesOccurTogether d` is (i) and `OnlyFamiliesOccur d` is (ii) for the dimension `d`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.OnlyFamiliesOccur`](#def-markedfacets-challenge-onlyfamiliesoccur): Theorem C (ii) for the dimension `d`: the shapes of marked faces of a `d`-polytope, with common vertices or not, are such families.
- [`MarkedFacets.Challenge.FamiliesOccurTogether`](#def-markedfacets-challenge-familiesoccurtogether): Theorem C (i) for the dimension `d`: regular families `F j` of realizations of polytopes `G j` of dimensions less than `d`, over one non-empty basic set, occur together at pairwise disjoint marked faces.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.PairwiseDisjoint`](#def-markedfacets-challenge-pairwisedisjoint): Lists of vertices are pairwise disjoint.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_C
#print MarkedFacets.Challenge.Theorem_C
#print axioms MarkedFacets.Solution.theorem_C
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/MarkedFaces.lean`, for the theorem `PL4F.theorem_B`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `faces_occur`; its hand proof is in the first comment of `Library/FacesAnyDim/Exact.lean`. The files that `Library/MarkedFacetSteps/MarkedFaces.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** Part (ii) has no bound on the dimensions of the faces. The library name is `theorem_B`, from another numbering; it is the printed Theorem C.

### 1.5 Corollary 1.2

**1. Informal statement** (the printed text).

> Let $d\ge4$ and let $S$ be a non-empty basic set. For $1\le j\le m$ let $G_j$ be a polytope of dimension less than $d$, let $\Psi_j\colon\mathcal M(G_j)\to T_j$ be a homeomorphism onto a set in some $\mathbb R^{n_j}$ that is regular in both directions, and let $f_j\colon S\to T_j$ be regular. There are a $d$-polytope $P$ with pairwise disjoint marked faces $e_j$ of the types of $G_j$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with $\Psi_j\circ\mathrm{res}_{e_j}=f_j\circ\Theta$ for all $j$.

**2. Lean theorem.** `MarkedFacets.Solution.corollary_1_2`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.corollary_maps` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.corollary_1_2 : MarkedFacets.Challenge.Corollary_1_2

def MarkedFacets.Challenge.Corollary_1_2 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsBasic S →
        S.Nonempty →
          ∀ (m : ℕ) (I : Fin m → Type) [∀ (j : Fin m), Finite (I j)] (r : Fin m → ℕ)
            (G : (j : Fin m) → I j → Fin (r j) → ℝ),
            (∀ (j : Fin m), r j < d) →
              (∀ (j : Fin m), IsPolytope (G j)) →
                ∀ (k : Fin m → ℕ) (T : (j : Fin m) → Set (Fin (k j) → ℝ))
                  (Ψ : (j : Fin m) → ShapeSpace (G j) ≃ₜ ↑(T j)),
                  (∀ (j : Fin m), IsBiregular (Ψ j)) →
                    ∀ (f : (j : Fin m) → ↑S → ↑(T j)),
                      (∀ (j : Fin m), IsRegularMap (f j)) →
                        ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : (j : Fin m) → I j → V) (Θ :
                          ShapeSpace P ≃ₜ ↑S) (res : (j : Fin m) → ShapeSpace P → ShapeSpace (G j)),
                          IsPolytope P ∧
                            PairwiseDisjoint e ∧
                              IsBiregular Θ ∧
                                ∀ (j : Fin m),
                                  IsRestrictionMap (G j) P (e j) (res j) ∧
                                    ∀ (c : ShapeSpace P), (Ψ j) (res j c) = f j (Θ c)
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `IsRestrictionMap G P e ρ`: `ρ` takes the class of a realization `w` of `P` to the class of the shape of the face `e` of `w`. `IsRegularMap f`: each coordinate of `f` is regular.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.PairwiseDisjoint`](#def-markedfacets-challenge-pairwisedisjoint): Lists of vertices are pairwise disjoint.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsRestrictionMap`](#def-markedfacets-challenge-isrestrictionmap): `ρ` is the restriction map of `v` to the marked face `e` of the type of `G`: in every realization `w` of `v` the list `e` is a face with the shape of a realization of `G`, and `ρ` takes the class of `w` to the class of this realization.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `∀ (j : Fin m), Finite (I j)` (instance)
  - `∀ (j : Fin m), r j < d`
  - `∀ (j : Fin m), MarkedFacets.Challenge.IsPolytope (G j)`
  - `∀ (j : Fin m), MarkedFacets.Challenge.IsBiregular (Ψ j)`
  - `∀ (j : Fin m), MarkedFacets.Challenge.IsRegularMap (f j)`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.corollary_1_2
#print MarkedFacets.Challenge.Corollary_1_2
#print axioms MarkedFacets.Solution.corollary_1_2
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/MarkedFaces.lean`, for the theorem `PL4F.corollary_maps`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `every_map`; its hand proof is in the first comment of `Library/Polytopes/EveryRegularMapIsAFacetMap.lean`. The files that `Library/MarkedFacetSteps/MarkedFaces.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** This is the first of the three parts of the library theorem; the other two are Theorem B.

### 1.6 Corollary 1.3

**1. Informal statement** (the printed text).

> Let $d\ge4$, let $G$ be a polytope of dimension less than $d$, and let $K_1,\dots,K_k$, $k\ge1$, be subfields of $\mathbb R$ of finite degree over $\mathbb Q$. Let $F_i$ be a realization of $G$ with all coordinates in $K_i$. There is a $d$-polytope $P$ with a marked face of the type of $G$ such that $\mathcal M(P)$ has exactly $k$ elements $c_1,\dots,c_k$, the marked face is projectively equivalent to $F_i$ in every realization in the class $c_i$, and $c_i$ is over a subfield $L$ of $\mathbb R$ if and only if $K_i\subseteq L$.

**2. Lean theorem.** `MarkedFacets.Solution.corollary_1_3`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.corollary_C` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.corollary_1_3 : MarkedFacets.Challenge.Corollary_1_3

def MarkedFacets.Challenge.Corollary_1_3 : Prop :=
∀ (d k : ℕ),
  4 ≤ d →
    1 ≤ k →
      ∀ (K : Fin k → Subfield ℝ),
        (∀ (i : Fin k), FiniteDimensional ℚ ↥(K i)) →
          ∀ (I : Type) [Finite I] (r : ℕ) (G : I → Fin r → ℝ),
            r < d →
              IsPolytope G →
                ∀ (F : Fin k → Realization G),
                  (∀ (i : Fin k) (x : I) (a : Fin r), ↑(F i) x a ∈ K i) →
                    ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (c : Fin k ≃ ShapeSpace P),
                      IsPolytope P ∧
                        (∀ (i : Fin k) (w : Realization P), classOf w = c i → IsFaceWithShape (↑(F i)) (↑w) e) ∧
                          ∀ (i : Fin k) (L : Subfield ℝ), IsOver (c i) L ↔ K i ≤ L
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsOver c L`: some realization in the class `c` has all coordinates in the field `L`. `FiniteDimensional ℚ (K i)` (Mathlib): the field `K i` has finite degree over `ℚ`. The bijection `c : Fin k ≃ ShapeSpace P` says that there are exactly `k` classes.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsOver`](#def-markedfacets-challenge-isover): The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `1 ≤ k`
  - `∀ (i : Fin k), FiniteDimensional ℚ ↥(K i)`
  - `Finite I` (instance)
  - `r < d`
  - `MarkedFacets.Challenge.IsPolytope G`
  - `∀ (i : Fin k) (x : I) (a : Fin r), ↑(F i) x a ∈ K i`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.corollary_1_3
#print MarkedFacets.Challenge.Corollary_1_3
#print axioms MarkedFacets.Solution.corollary_1_3
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFaces/NumberFields.lean`, for the theorem `PT4.Cor.corollary_C`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The files that `Library/MarkedFaces/NumberFields.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The library theorem is for a list of marked faces. The printed corollary is the case of one face.

### 1.7 Corollary 1.4

**1. Informal statement** (the printed text).

> Let $d\ge4$, let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$, and let $X\subseteq\mathcal M(G_1)\times\dots\times\mathcal M(G_m)$. There is a $d$-polytope $P$ with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$ whose shapes, in all realizations of $P$, are together exactly the lists in $X$, if and only if $X$ is not empty and the set of all lists of realizations of $G_1,\dots,G_m$ with classes in $X$ is semialgebraic.

**2. Lean theorem.** `MarkedFacets.Solution.corollary_1_4`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.corollary_sets` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.corollary_1_4 : MarkedFacets.Challenge.Corollary_1_4

def MarkedFacets.Challenge.Corollary_1_4 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (m : ℕ) (I : Fin m → Type) [∀ (j : Fin m), Finite (I j)] (r : Fin m → ℕ) (G : (j : Fin m) → I j → Fin (r j) → ℝ),
      (∀ (j : Fin m), r j < d) →
        (∀ (j : Fin m), IsPolytope (G j)) →
          ∀ (X : Set ((j : Fin m) → ShapeSpace (G j))),
            (∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : (j : Fin m) → I j → V),
                IsPolytope P ∧
                  PairwiseDisjoint e ∧
                    (∀ (w : Realization P) (j : Fin m), ∃ (G' : Realization (G j)), IsFaceWithShape (↑G') (↑w) (e j)) ∧
                      {c : (j : Fin m) → ShapeSpace (G j) |
                          ∃ (w : Realization P),
                            ∀ (j : Fin m),
                              ∃ (G' : Realization (G j)), classOf G' = c j ∧ IsFaceWithShape (↑G') (↑w) (e j)} =
                        X) ↔
              X.Nonempty ∧
                IsSemialgebraic
                  {z : (j : Fin m) × I j × Fin (r j) → ℝ |
                    ∃ (w : (j : Fin m) → Realization (G j)),
                      (fun (j : Fin m) ↦ classOf (w j)) ∈ X ∧
                        ∀ (j : Fin m) (i : I j) (a : Fin (r j)), ↑(w j) i a = z ⟨j, (i, a)⟩}
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsSemialgebraic`: a finite union of sets that are given by finitely many polynomial equations and strict inequalities with real algebraic coefficients. The set `X` contains lists of classes, one class for each `G j`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.PairwiseDisjoint`](#def-markedfacets-challenge-pairwisedisjoint): Lists of vertices are pairwise disjoint.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `∀ (j : Fin m), Finite (I j)` (instance)
  - `∀ (j : Fin m), r j < d`
  - `∀ (j : Fin m), MarkedFacets.Challenge.IsPolytope (G j)`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.corollary_1_4
#print MarkedFacets.Challenge.Corollary_1_4
#print axioms MarkedFacets.Solution.corollary_1_4
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/ShapeSets.lean`, for the theorem `PL4S.corollary_sets`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The files that `Library/MarkedFacetSteps/ShapeSets.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** Lean uses real algebraic coefficients; the library proves that the sets with rational coefficients are the same (`semiAlgA_iff`). A second proof, along the printed one, is in `MarkedFacets/ShortProofs/RealizationSets.lean`.

### 1.8 Theorem D

**1. Informal statement** (the printed text).

> Let $d\ge4$, let $S$ be a non-empty basic set, and let $X_y$, $y\in S$, be $d$-polytopes with the same names and the same faces whose coordinates are regular on $S$. Let $\mathcal F$ be a set, possibly empty, of pairwise disjoint facets of the $X_y$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, an injective map $e$ from the set of all vertices of the facets in $\mathcal F$ to the set of the vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the following properties.
>
> **(a)** For $F\in\mathcal F$ the set $e(F)$ is a facet of $P$, and $e$ takes the faces of $F$ to faces of $P$.
>
> **(b)** Let $w$ be any realization of $P$, and $y=\Theta([w])$. One linear bijection of $\mathbb R^{d+1}$ takes the vector $(X_{y,a},1)$ to a positive multiple of $(w_{e(a)},1)$ for all vertices $a$ of the facets in $\mathcal F$ together.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_D`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.one_lattice` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_D : MarkedFacets.Challenge.Theorem_D

def MarkedFacets.Challenge.Theorem_D : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsBasic S →
        S.Nonempty →
          ∀ (A : Type) [Finite A] (X : ↑S → A → Fin d → ℝ),
            (∀ (a : A) (k : Fin d), IsRegularOn S fun (y : ↑S) ↦ X y a k) →
              (∀ (y : ↑S), IsPolytope (X y)) →
                (∀ (y y' : ↑S) (Z : Set A), IsFace (X y) Z ↔ IsFace (X y') Z) →
                  ∀ (𝓕 : Set (Set A)),
                    (∀ (y : ↑S), ∀ G ∈ 𝓕, IsFacet (X y) G) →
                      (∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G') →
                        ∀ (N : ℕ),
                          ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : { a : A // ∃ G ∈ 𝓕, a ∈ G } → V) (Θ :
                            ShapeSpace P ≃ₜ ↑S),
                            IsPolytope P ∧
                              N < Fintype.card V ∧
                                Function.Injective e ∧
                                  IsBiregular Θ ∧
                                    (∀ G ∈ 𝓕,
                                        IsFacet P (e '' {a : { a : A // ∃ G ∈ 𝓕, a ∈ G } | ↑a ∈ G}) ∧
                                          ∀ (y : ↑S),
                                            ∀ Z ⊆ G,
                                              IsFace (X y) Z →
                                                IsFace P (e '' {a : { a : A // ∃ G ∈ 𝓕, a ∈ G } | ↑a ∈ Z})) ∧
                                      ∀ (w : Realization P),
                                        ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (c :
                                          { a : A // ∃ G ∈ 𝓕, a ∈ G } → ℝ),
                                          ∀ (a : { a : A // ∃ G ∈ 𝓕, a ∈ G }),
                                            0 < c a ∧ T (1, X (Θ (classOf w)) ↑a) = c a • (1, ↑w (e a))
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `𝓕` is the set of the marked facets, each given by the names of its vertices. The factors `c a > 0` and the linear bijection `T` say that one projective map takes all marked facets together to those of `X y`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `Finite A` (instance)
  - `∀ (a : A) (k : Fin d), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) ↦ X y a k`
  - `∀ (y : ↑S), MarkedFacets.Challenge.IsPolytope (X y)`
  - `∀ (y y' : ↑S) (Z : Set A), MarkedFacets.Challenge.IsFace (X y) Z ↔ MarkedFacets.Challenge.IsFace (X y') Z`
  - `∀ (y : ↑S), ∀ G ∈ 𝓕, MarkedFacets.Challenge.IsFacet (X y) G`
  - `∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G'`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_D
#print MarkedFacets.Challenge.Theorem_D
#print axioms MarkedFacets.Solution.theorem_D
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/OneLattice.lean`, for the theorem `PL4O.one_lattice`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `facetsEveryDim`; its hand proof is in the first comment of `Library/Family/WithMarkedFacets.lean`. The files that `Library/MarkedFacetSteps/OneLattice.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The vectors are `(1, x)` in Lean and `(x, 1)` in print.

### 1.9 Theorem E

**1. Informal statement** (the printed text).

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$. If $F$ is realized, then its joint frame map is homotopic to one constant. For some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners in its definition, the homotopy can be taken semialgebraic.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_E`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_onlyif` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_E : MarkedFacets.Challenge.Theorem_E

def MarkedFacets.Challenge.Theorem_E : Prop :=
∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
  IsBasic S →
    S.Nonempty →
      ∀ (J : Type) [inst : Fintype J],
        2 ≤ Fintype.card J →
          ∀ (V : J → Type) [inst_1 : (j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j)))
            (F : ↑S → (j : J) → V j → Fin 5 → ℝ),
            IsRegularFamily L F →
              IsRealized F →
                ∀ (j0 : J),
                  (∀ (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ),
                      IsJointFrameMap (ContinuousFunctions ↑S) L F j0 A →
                        HomotopicToOneConstant j0 (ContinuousFunctions (↑unitInterval × ↑S)) A) ∧
                    ∃ (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ),
                      IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧
                        HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. Let `σ` be the sum of the forms `l_j`, and scale all vectors to `σ = 1`. A corner `(a; b, c, d)` of a facet is a vertex `a` with three edges `ab`, `ac`, `ad`, where `ab` is the common edge of two 2-faces, and `ac`, `ad` are their other edges at `a` (`IsCorner`). The frame `M_j` has the four vectors `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsJointFrameMap C L F j0 A`: for some forms with coefficients in the class `C` of functions and some corners, `M_j = M_(j0) A_j` at each point of `S`. `HomotopicToOneConstant j0 C A`: a homotopy with entries in the class `C` starts at one list of matrices, the same for all points of `S`, and ends at `A`. All its matrices are invertible, the matrix of the facet `j0` is `1`, and the first columns of two different matrices are never positive multiples of each other. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.HomotopicToOneConstant`](#def-markedfacets-challenge-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Challenge.IsJointFrameMap`](#def-markedfacets-challenge-isjointframemap): **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice): A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.
- [`MarkedFacets.Challenge.frame`](#def-markedfacets-challenge-frame): The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).
- [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner): `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.
- [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge): `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.
- [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface): `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.
- [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe): The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.
- [`MarkedFacets.Challenge.centre`](#def-markedfacets-challenge-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale): The vector `x`, scaled to the value `1` of the form `s`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_E' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `2 ≤ Fintype.card J`
  - `MarkedFacets.Challenge.IsRegularFamily L F`
  - `MarkedFacets.Challenge.IsRealized F`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_E
#print MarkedFacets.Challenge.Theorem_E
#print axioms MarkedFacets.Solution.theorem_E
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/JointFacets.lean`, for the theorem `PL4J.theorem_onlyif`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `facets_joint_only_if`; its hand proof is in the first comment of `Library/FacetsJointOnlyIf/Main.lean`. The files that `Library/MarkedFacetSteps/JointFacets.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The first sentence holds in Lean for each continuous choice of the forms and each choice of the corners, so Lean says more than the print. The facets have indices in any finite set with at least two elements, and any of them can be the reference facet.

### 1.10 Theorem F

**1. Informal statement** (the printed text).

> Let $S$ be a non-empty basic set and let $F$ be a regular family of systems of *two* facets on $S$. Then $F$ is realized if and only if its frame map $S\to\mathrm{GL}_3(\mathbb R)$ is homotopic to one constant by a semialgebraic homotopy. If $S$ is compact, it is enough that the frame map is homotopic to one constant.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_F`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_two` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_F : MarkedFacets.Challenge.Theorem_F

def MarkedFacets.Challenge.Theorem_F : Prop :=
∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
  IsBasic S →
    S.Nonempty →
      ∀ (V : Fin 2 → Type) [(j : Fin 2) → Fintype (V j)] (L : (j : Fin 2) → Set (Set (V j)))
        (F : ↑S → (j : Fin 2) → V j → Fin 5 → ℝ),
        IsRegularFamily L F →
          (∀ (M : ↑S → Matrix (Fin 3) (Fin 3) ℝ),
              IsPairFrameMap (SemialgebraicFunctions S) L F M →
                (IsRealized F ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M)) ∧
            (IsCompact S →
              ∀ (M : ↑S → Matrix (Fin 3) (Fin 3) ℝ),
                IsPairFrameMap (ContinuousFunctions ↑S) L F M →
                  (IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (↑unitInterval × ↑S)) M))
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. For two facets the frame map is the 3 × 3 matrix `M(y)` that writes the three edge vectors of the corner of the second facet in the three edge vectors of the corner of the first one (`IsPairFrameMap`). `MatrixHomotopicToOneConstant C M`: a homotopy in `GL_3(ℝ)` with entries in the class `C` starts at one constant matrix and ends at `M`. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.MatrixHomotopicToOneConstant`](#def-markedfacets-challenge-matrixhomotopictooneconstant): The map `M` is homotopic to one constant in `GL_3(ℝ)`, by a homotopy with entries in the class `C`.
- [`MarkedFacets.Challenge.IsPairFrameMap`](#def-markedfacets-challenge-ispairframemap): The frame map `M : S → GL_3(ℝ)` of a pair of facets, for some choice with forms in the class `C`: the three vectors of the corner of the second facet, scaled to `σ = 1`, are the three vectors of the corner of the first facet times `M`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice): A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.
- [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe): The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.
- [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner): `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.
- [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge): `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.
- [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface): `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.
- [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale): The vector `x`, scaled to the value `1` of the form `s`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_F' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `MarkedFacets.Challenge.IsRegularFamily L F`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_F
#print MarkedFacets.Challenge.Theorem_F
#print axioms MarkedFacets.Solution.theorem_F
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/JointFacets.lean`, for the theorem `PL4J.theorem_two`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `two_facets_joint`; its hand proof is in the first comment of `Library/TwoFacetsJoint/Main.lean`. The files that `Library/MarkedFacetSteps/JointFacets.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The statement holds for each semialgebraic choice of the forms, and for compact `S` for each continuous choice. The two facets have the indices 0 and 1.

### 1.11 Theorem G (a)

**1. Informal statement** (the printed text). This Lean theorem is the equivalence in part (a).

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$.
>
> **(a)** Let $S$ be compact. Then $F$ is realized if and only if its joint frame map is homotopic to one constant. If this holds, it can be realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.
>
> **(b)** Let $F$ be bounded (Definition 11.1). Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts $S$ to a point, every bounded family is realized.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_G_a`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_compact` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_G_a : MarkedFacets.Challenge.Theorem_G_a

def MarkedFacets.Challenge.Theorem_G_a : Prop :=
∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
  IsBasic S →
    S.Nonempty →
      IsCompact S →
        ∀ (J : Type) [inst : Fintype J],
          2 ≤ Fintype.card J →
            ∀ (V : J → Type) [inst_1 : (j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j)))
              (F : ↑S → (j : J) → V j → Fin 5 → ℝ),
              IsRegularFamily L F →
                (∀ (j0 : J) (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ),
                    IsJointFrameMap (ContinuousFunctions ↑S) L F j0 A →
                      (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (↑unitInterval × ↑S)) A)) ∧
                  (ContractibleSpace ↑S → IsRealized F)
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. Let `σ` be the sum of the forms `l_j`, and scale all vectors to `σ = 1`. A corner `(a; b, c, d)` of a facet is a vertex `a` with three edges `ab`, `ac`, `ad`, where `ab` is the common edge of two 2-faces, and `ac`, `ad` are their other edges at `a` (`IsCorner`). The frame `M_j` has the four vectors `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsJointFrameMap C L F j0 A`: for some forms with coefficients in the class `C` of functions and some corners, `M_j = M_(j0) A_j` at each point of `S`. `HomotopicToOneConstant j0 C A`: a homotopy with entries in the class `C` starts at one list of matrices, the same for all points of `S`, and ends at `A`. All its matrices are invertible, the matrix of the facet `j0` is `1`, and the first columns of two different matrices are never positive multiples of each other. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.HomotopicToOneConstant`](#def-markedfacets-challenge-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Challenge.IsJointFrameMap`](#def-markedfacets-challenge-isjointframemap): **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice): A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.
- [`MarkedFacets.Challenge.frame`](#def-markedfacets-challenge-frame): The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).
- [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner): `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.
- [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge): `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.
- [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface): `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.
- [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe): The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.
- [`MarkedFacets.Challenge.centre`](#def-markedfacets-challenge-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale): The vector `x`, scaled to the value `1` of the form `s`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_G_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `IsCompact S`
  - `2 ≤ Fintype.card J`
  - `MarkedFacets.Challenge.IsRegularFamily L F`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_G_a
#print MarkedFacets.Challenge.Theorem_G_a
#print axioms MarkedFacets.Solution.theorem_G_a
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/JointFacets.lean`, for the theorem `PL4J.theorem_compact`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `facets_joint_compact`; its hand proof is in the first comment of `Library/FacetsJointCompact/Main.lean`. The files that `Library/MarkedFacetSteps/JointFacets.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The last clause, on a contractible `S`, is not in the printed theorem. The last printed sentence of (a) is the theorem `compact_exact` near the end of this section.

### 1.12 Theorem G (b)

**1. Informal statement** (the printed text). This Lean theorem is part (b).

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$.
>
> **(a)** Let $S$ be compact. Then $F$ is realized if and only if its joint frame map is homotopic to one constant. If this holds, it can be realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.
>
> **(b)** Let $F$ be bounded (Definition 11.1). Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts $S$ to a point, every bounded family is realized.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_G_b`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_bounded` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_G_b : MarkedFacets.Challenge.Theorem_G_b

def MarkedFacets.Challenge.Theorem_G_b : Prop :=
∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
  IsBasic S →
    S.Nonempty →
      ∀ (J : Type) [inst : Fintype J],
        2 ≤ Fintype.card J →
          ∀ (V : J → Type) [inst_1 : (j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j)))
            (F : ↑S → (j : J) → V j → Fin 5 → ℝ),
            IsRegularFamily L F →
              IsBounded L F →
                (∀ (j0 : J),
                    IsRealized F ↔
                      ∃ (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ),
                        IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧
                          HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
                  ((∃ (c : ↑unitInterval × ↑S → ↑S) (y0 : ↑S),
                      (∀ (i : ν), (fun (x : ↑unitInterval × ↑S) ↦ ↑(c x) i) ∈ SemialgebraicHomotopies S) ∧
                        (∀ (y : ↑S), c (0, y) = y0) ∧ ∀ (y : ↑S), c (1, y) = y) →
                    IsRealized F)
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. `IsExplicit S f`: `f` comes from regular functions and real algebraic constants by sums, products, inverses of functions without zeros and square roots of positive functions. `IsBounded L F` is Definition 11.1: explicit invertible matrices `U y` and explicit positive factors bring all systems `F y` into one compact set of systems with the same face lists. Let `σ` be the sum of the forms `l_j`, and scale all vectors to `σ = 1`. A corner `(a; b, c, d)` of a facet is a vertex `a` with three edges `ab`, `ac`, `ad`, where `ab` is the common edge of two 2-faces, and `ac`, `ad` are their other edges at `a` (`IsCorner`). The frame `M_j` has the four vectors `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsJointFrameMap C L F j0 A`: for some forms with coefficients in the class `C` of functions and some corners, `M_j = M_(j0) A_j` at each point of `S`. `HomotopicToOneConstant j0 C A`: a homotopy with entries in the class `C` starts at one list of matrices, the same for all points of `S`, and ends at `A`. All its matrices are invertible, the matrix of the facet `j0` is `1`, and the first columns of two different matrices are never positive multiples of each other. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.HomotopicToOneConstant`](#def-markedfacets-challenge-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsBounded`](#def-markedfacets-challenge-isbounded): **Definition 11.1.** The family `F` is bounded: there are matrices `U y ∈ GL_5(ℝ)` and numbers `k y j v > 0`, all explicit functions of `y ∈ S`, and a compact set `K` of systems with the face lists `L j`, such that for each `y` the system of the vectors `k y j v • U y (F y j v)` is in `K`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.IsJointFrameMap`](#def-markedfacets-challenge-isjointframemap): **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsExplicit`](#def-markedfacets-challenge-isexplicit): The explicit functions on `S`: they come from the regular functions and the real algebraic constants by sums, products, inverses of functions without zeros, and square roots of positive functions.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice): A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.
- [`MarkedFacets.Challenge.frame`](#def-markedfacets-challenge-frame): The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).
- [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner): `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.
- [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge): `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.
- [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface): `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.
- [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe): The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.
- [`MarkedFacets.Challenge.centre`](#def-markedfacets-challenge-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale): The vector `x`, scaled to the value `1` of the form `s`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.theorem_G_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `2 ≤ Fintype.card J`
  - `MarkedFacets.Challenge.IsRegularFamily L F`
  - `MarkedFacets.Challenge.IsBounded L F`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_G_b
#print MarkedFacets.Challenge.Theorem_G_b
#print axioms MarkedFacets.Solution.theorem_G_b
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/MarkedFacetSteps/JointFacets.lean`, for the theorem `PL4J.theorem_bounded`. The first comment of `MarkedFacets/Solution.lean` has the step from the definitions of `Library/` to those of `Challenge.lean`. The main construction behind it is the theorem `facets_joint_bounded`; its hand proof is in the first comment of `Library/FacetsJointBounded/Main.lean`. The files that `Library/MarkedFacetSteps/JointFacets.lean` imports have the hand proofs of the lemmas.

**Differences from the print.** The facets have indices in any finite set with at least two elements.

### 1.13 The frame maps exist

**1. Informal statement** (our words). Let `S` be a non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. For some semialgebraic choice of the forms and some choice of the corners there is a joint frame map; for two facets there is a frame map of the pair. The paper proves this where it defines the frame map. It is here because it shows that Theorems E, F and G speak about something.

**2. Lean theorem.** `MarkedFacets.Solution.frameMapsExist`, in the file `MarkedFacets/Solution.lean`. A related theorem with more content: `MarkedFacets.Definitions.jointFrameMap_exists_unique` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.frameMapsExist : MarkedFacets.Challenge.FrameMapsExist

def MarkedFacets.Challenge.FrameMapsExist : Prop :=
(∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
    IsBasic S →
      S.Nonempty →
        ∀ (J : Type) [inst : Fintype J],
          2 ≤ Fintype.card J →
            ∀ (V : J → Type) [inst_1 : (j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j)))
              (F : ↑S → (j : J) → V j → Fin 5 → ℝ),
              IsRegularFamily L F →
                ∀ (j0 : J),
                  ∃ (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ), IsJointFrameMap (SemialgebraicFunctions S) L F j0 A) ∧
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
    IsBasic S →
      S.Nonempty →
        ∀ (V : Fin 2 → Type) [(j : Fin 2) → Fintype (V j)] (L : (j : Fin 2) → Set (Set (V j)))
          (F : ↑S → (j : Fin 2) → V j → Fin 5 → ℝ),
          IsRegularFamily L F → ∃ (M : ↑S → Matrix (Fin 3) (Fin 3) ℝ), IsPairFrameMap (SemialgebraicFunctions S) L F M
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. Let `σ` be the sum of the forms `l_j`, and scale all vectors to `σ = 1`. A corner `(a; b, c, d)` of a facet is a vertex `a` with three edges `ab`, `ac`, `ad`, where `ab` is the common edge of two 2-faces, and `ac`, `ad` are their other edges at `a` (`IsCorner`). The frame `M_j` has the four vectors `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsJointFrameMap C L F j0 A`: for some forms with coefficients in the class `C` of functions and some corners, `M_j = M_(j0) A_j` at each point of `S`. For two facets the frame map is the 3 × 3 matrix `M(y)` that writes the three edge vectors of the corner of the second facet in the three edge vectors of the corner of the first one (`IsPairFrameMap`). `MatrixHomotopicToOneConstant C M`: a homotopy in `GL_3(ℝ)` with entries in the class `C` starts at one constant matrix and ends at `M`. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsPairFrameMap`](#def-markedfacets-challenge-ispairframemap): The frame map `M : S → GL_3(ℝ)` of a pair of facets, for some choice with forms in the class `C`: the three vectors of the corner of the second facet, scaled to `σ = 1`, are the three vectors of the corner of the first facet times `M`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsJointFrameMap`](#def-markedfacets-challenge-isjointframemap): **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice): A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.
- [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe): The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.
- [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner): `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.
- [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge): `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.
- [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface): `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.
- [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale): The vector `x`, scaled to the value `1` of the form `s`.
- [`MarkedFacets.Challenge.frame`](#def-markedfacets-challenge-frame): The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).
- [`MarkedFacets.Challenge.centre`](#def-markedfacets-challenge-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Solution.frameMapsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

So the statement assumes no published result.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.frameMapsExist
#print MarkedFacets.Challenge.FrameMapsExist
#print axioms MarkedFacets.Solution.frameMapsExist
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/Solution.lean` (paragraph `frameMapsExist`), in full.

**Differences from the print.** This is not a theorem of the introduction. The library theorem named above says more: for given forms and corners there is exactly one frame map.

### 1.14 Theorem G, last sentence of (a)

**1. Informal statement** (the printed text). This Lean theorem is the last sentence of part (a).

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$.
>
> **(a)** Let $S$ be compact. Then $F$ is realized if and only if its joint frame map is homotopic to one constant. If this holds, it can be realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.
>
> **(b)** Let $F$ be bounded (Definition 11.1). Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts $S$ to a point, every bounded family is realized.

**2. Lean theorem.** `MarkedFacets.Marked.compact_exact`, in the file `MarkedFacets/CompactExact.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.compact_exact (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : MarkedFacets.Challenge.IsBasic S)
  (ne : S.Nonempty) (co : IsCompact S) (J : Type) [Fintype J] (J2 : 2 ≤ Fintype.card J) (V : J → Type)
  [(j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j))) (F : ↑S → (j : J) → V j → Fin 5 → ℝ)
  (hF : MarkedFacets.Challenge.IsRegularFamily L F) (R : MarkedFacets.Challenge.IsRealized F) :
  MarkedFacets.Marked.IsExactlyRealized F
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. `IsExactlyRealized F` is the same with the set `S` itself in the place of `S'`: the homeomorphism goes from `M(P)` to `S` and is regular in both directions.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Marked.IsExactlyRealized`](#def-markedfacets-marked-isexactlyrealized): The family `F` is realized with the shape space `S` itself: one `4`-polytope `P` with shape space `S`, by a homeomorphism that is regular in both directions, has pairwise disjoint marked facets that are in the joint position `F y` in the realizations of the class with the parameter `y`.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem): `F` is a system of facets with the face lists `L j`.
- [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope): The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.
- [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms): The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.compact_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `IsCompact S` (named `co`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `MarkedFacets.Challenge.IsRegularFamily L F` (named `hF`)
  - `MarkedFacets.Challenge.IsRealized F` (named `R`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.CompactExact
#check @MarkedFacets.Marked.compact_exact
#print axioms MarkedFacets.Marked.compact_exact
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/CompactExact.lean`, for the theorem `compact_exact`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`. Its notions `IsRegularFamily` and `IsRealized` are those of `Challenge.lean`, and `IsExactlyRealized` is defined in `MarkedFacets/CompactExact.lean`. The comparison program of Section 5 does not cover it; `check.sh` does.

### 1.15 Theorem H

**1. Informal statement** (the printed text). This Lean theorem is the first two sentences after the hypotheses; the last sentence, on a compact `S`, is the next entry.

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets of $d$-polytopes on $S$. Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of a vertex flag of each facet, its joint frame map $S\to\mathcal W_m$ is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice. If $S$ is compact, continuous forms $\ell_j$ and any homotopy to one constant are enough, and then $F$ is realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.

**2. Lean theorem.** `MarkedFacets.Marked.EveryDimension.joint_every_dimension`, in the file `MarkedFacets/JointEveryDimension.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.EveryDimension.joint_every_dimension {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type}
  [(j : J) → Fintype (V j)] {S : Set (ν → ℝ)} {L : (j : J) → Set (Set (V j))} (d : ℕ) [NeZero d] (hd : 4 ≤ d)
  (hS : MarkedFacets.Challenge.IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J)
  {F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ} (hF : MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F)
  (j0 : J) :
  (MarkedFacets.Marked.EveryDimension.IsRealized d F ↔
      ∃ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (A : J → ↑S → Matrix (Fin d) (Fin d) ℝ),
        MarkedFacets.Marked.EveryDimension.IsChoice (MarkedFacets.Challenge.SemialgebraicFunctions S) L F l v ∧
          MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A ∧
            MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
              (MarkedFacets.Challenge.SemialgebraicHomotopies S) A) ∧
    ((∃ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (A : J → ↑S → Matrix (Fin d) (Fin d) ℝ),
        MarkedFacets.Marked.EveryDimension.IsChoice (MarkedFacets.Challenge.SemialgebraicFunctions S) L F l v ∧
          MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A ∧
            MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
              (MarkedFacets.Challenge.SemialgebraicHomotopies S) A) →
      ∀ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (A : J → ↑S → Matrix (Fin d) (Fin d) ℝ),
        MarkedFacets.Marked.EveryDimension.IsChoice (MarkedFacets.Challenge.SemialgebraicFunctions S) L F l v →
          MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A →
            MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
              (MarkedFacets.Challenge.SemialgebraicHomotopies S) A)
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The notions are those of Theorems E to G with `ℝ^(d+1)` in the place of `ℝ^5` and `d`-polytopes in the place of 4-polytopes. `IsFacetList d L g`: the list `g` has one vector on each edge of the cone over a `(d-1)`-polytope, and `L` is the list of all its faces. `ArePositionForms F l`: `l j = 0` on the facet `j` and `l j > 0` on the other facets. `IsRegularFamily d L F`: each `F y` is such a system with the fixed face lists `L j`, and the coordinates are regular on `S`. `IsRealized d F` is Definition 1.5 with a `d`-polytope. `IsVertexFlag L v`: vertices `v_0, …, v_(d-1)` of the facet and faces `φ_0 ⊂ … ⊂ φ_(d-1)` of it with `v_i` in `φ_i` and not in `φ_(i-1)`. `IsChoice C L F l v`: forms with coefficients in the class `C`, and one vertex flag for each facet. `frame`: all vectors are scaled to `σ = 1`, where `σ` is the sum of the forms; `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsFrameMap F l v j0 A`: `M_j = M_(j0) A_j` at each point of `S`. `InW j0 B`: the list `B` is in the space `W_m`: the matrices are invertible, `B_(j0) = 1`, and the first columns of two different matrices are not positive multiples of each other. `HomotopicToOneConstant j0 C A`: a homotopy in `W_m` with entries in the class `C` starts at one list, the same for all points of `S`, and ends at `A`. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Marked.EveryDimension.IsRealized`](#def-markedfacets-marked-everydimension-isrealized): The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.EveryDimension.IsChoice`](#def-markedfacets-marked-everydimension-ischoice): A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet.
- [`MarkedFacets.Marked.EveryDimension.IsFrameMap`](#def-markedfacets-marked-everydimension-isframemap): `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant`](#def-markedfacets-marked-everydimension-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Marked.EveryDimension.IsRegularFamily`](#def-markedfacets-marked-everydimension-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms): The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag): `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.
- [`MarkedFacets.Marked.EveryDimension.frame`](#def-markedfacets-marked-everydimension-frame): The `d` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, where the vectors of the facet are scaled to `σ = 1`.
- [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale): The vector `x`, scaled to the value `1` of the form `s`.
- [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Marked.EveryDimension.centre`](#def-markedfacets-marked-everydimension-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Marked.EveryDimension.InW`](#def-markedfacets-marked-everydimension-inw): The list `B` of `d × d` matrices is in the space `W_m`: the matrices are invertible, the matrix of the first facet `j0` is `1`, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.
- [`MarkedFacets.Marked.EveryDimension.IsSystem`](#def-markedfacets-marked-everydimension-issystem): `F` is a system of facets of `d`-polytopes with the face lists `L j`.
- [`MarkedFacets.Marked.EveryDimension.IsFacetList`](#def-markedfacets-marked-everydimension-isfacetlist): The list `g` of vectors of `ℝ^(d+1)` has the vertices of a `(d-1)`-polytope with the face list `L`, up to positive factors: it spans a space of dimension `d`; the empty set and each single vector are faces; and `L` is the set of all faces.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.EveryDimension.joint_every_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero d` (instance)
  - `4 ≤ d` (named `hd`)
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F` (named `hF`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.JointEveryDimension
#check @MarkedFacets.Marked.EveryDimension.joint_every_dimension
#print axioms MarkedFacets.Marked.EveryDimension.joint_every_dimension
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/JointEveryDimension.lean`. It compares the definitions with those of the library theorems `PT4.De.theoremA` and `PT4.De.theoremAEvery`; their hand proofs are in the first comments of the files of `Library/MarkedFacesEveryDim/` (the last one is `Main.lean`), `Library/MarkedFacetsExact/` and `Library/CutLemma/`.

**Differences from the print.** The facet `j0` of reference can be any facet. The formal proof takes another route than Section 12 in places; the lettered steps 12.a to 12.p have their own entries in `VERIFY-OTHER.md`, and so has the comparison with Theorems E, F and G for `d = 4`. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it; `check.sh` does. Its definitions are in `MarkedFacets/JointStatement.lean`.

### 1.16 Theorem H, last sentence

**1. Informal statement** (the printed text). This Lean theorem is the last sentence, on a compact `S`.

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets of $d$-polytopes on $S$. Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of a vertex flag of each facet, its joint frame map $S\to\mathcal W_m$ is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice. If $S$ is compact, continuous forms $\ell_j$ and any homotopy to one constant are enough, and then $F$ is realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.

**2. Lean theorem.** `MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension`, in the file `MarkedFacets/CompactExactEveryDimension.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type}
  [(j : J) → Fintype (V j)] {S : Set (ν → ℝ)} {L : (j : J) → Set (Set (V j))} (d : ℕ) [NeZero d] (hd : 4 ≤ d)
  (hS : MarkedFacets.Challenge.IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J)
  {F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ} (hF : MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F) (j0 : J)
  {l : J → ↑S → Fin (d + 1) → ℝ} {v : (j : J) → Fin d → V j}
  (c : MarkedFacets.Marked.EveryDimension.IsChoice (MarkedFacets.Challenge.ContinuousFunctions ↑S) L F l v)
  {A : J → ↑S → Matrix (Fin d) (Fin d) ℝ} (hA : MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A) :
  (MarkedFacets.Marked.EveryDimension.IsRealized d F ↔
      MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
        (MarkedFacets.Challenge.ContinuousFunctions (↑unitInterval × ↑S)) A) ∧
    (MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
        (MarkedFacets.Challenge.ContinuousFunctions (↑unitInterval × ↑S)) A →
      MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized d F)
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The notions are those of Theorems E to G with `ℝ^(d+1)` in the place of `ℝ^5` and `d`-polytopes in the place of 4-polytopes. `IsFacetList d L g`: the list `g` has one vector on each edge of the cone over a `(d-1)`-polytope, and `L` is the list of all its faces. `ArePositionForms F l`: `l j = 0` on the facet `j` and `l j > 0` on the other facets. `IsRegularFamily d L F`: each `F y` is such a system with the fixed face lists `L j`, and the coordinates are regular on `S`. `IsRealized d F` is Definition 1.5 with a `d`-polytope. `IsVertexFlag L v`: vertices `v_0, …, v_(d-1)` of the facet and faces `φ_0 ⊂ … ⊂ φ_(d-1)` of it with `v_i` in `φ_i` and not in `φ_(i-1)`. `IsChoice C L F l v`: forms with coefficients in the class `C`, and one vertex flag for each facet. `frame`: all vectors are scaled to `σ = 1`, where `σ` is the sum of the forms; `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsFrameMap F l v j0 A`: `M_j = M_(j0) A_j` at each point of `S`. `InW j0 B`: the list `B` is in the space `W_m`: the matrices are invertible, `B_(j0) = 1`, and the first columns of two different matrices are not positive multiples of each other. `HomotopicToOneConstant j0 C A`: a homotopy in `W_m` with entries in the class `C` starts at one list, the same for all points of `S`, and ends at `A`. `IsExactlyRealized d F` is Definition 1.5 with `S' = S` and `θ = id`, for a `d`-polytope: the homeomorphism goes from `M(P)` to `S` and is regular in both directions. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Marked.EveryDimension.IsRealized`](#def-markedfacets-marked-everydimension-isrealized): The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.EveryDimension.IsChoice`](#def-markedfacets-marked-everydimension-ischoice): A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet.
- [`MarkedFacets.Marked.EveryDimension.IsFrameMap`](#def-markedfacets-marked-everydimension-isframemap): `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant`](#def-markedfacets-marked-everydimension-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Marked.EveryDimension.IsRegularFamily`](#def-markedfacets-marked-everydimension-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized`](#def-markedfacets-marked-compacteverydimension-isexactlyrealized): `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet): `Z` is the set of the vertices of a facet: a maximal proper face.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms): The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag): `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.
- [`MarkedFacets.Marked.EveryDimension.frame`](#def-markedfacets-marked-everydimension-frame): The `d` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, where the vectors of the facet are scaled to `σ = 1`.
- [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale): The vector `x`, scaled to the value `1` of the form `s`.
- [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Marked.EveryDimension.centre`](#def-markedfacets-marked-everydimension-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Marked.EveryDimension.InW`](#def-markedfacets-marked-everydimension-inw): The list `B` of `d × d` matrices is in the space `W_m`: the matrices are invertible, the matrix of the first facet `j0` is `1`, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.
- [`MarkedFacets.Marked.EveryDimension.IsSystem`](#def-markedfacets-marked-everydimension-issystem): `F` is a system of facets of `d`-polytopes with the face lists `L j`.
- [`MarkedFacets.Marked.EveryDimension.IsFacetList`](#def-markedfacets-marked-everydimension-isfacetlist): The list `g` of vectors of `ℝ^(d+1)` has the vertices of a `(d-1)`-polytope with the face list `L`, up to positive factors: it spans a space of dimension `d`; the empty set and each single vector are faces; and `L` is the set of all faces.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero d` (instance)
  - `4 ≤ d` (named `hd`)
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `IsCompact S` (named `co`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F` (named `hF`)
  - `MarkedFacets.Marked.EveryDimension.IsChoice (MarkedFacets.Challenge.ContinuousFunctions ↑S) L F l v` (named `c`)
  - `MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A` (named `hA`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.CompactExactEveryDimension
#check @MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension
#print axioms MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/CompactExactEveryDimension.lean`, for the theorem `compact_every_dimension`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** Lean says more than the print. It has each choice of continuous forms and of vertex flags, and also the converse: if `F` is realized, the joint frame map of each such choice is homotopic to one constant. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it; `check.sh` does. Its definitions are in `MarkedFacets/JointStatement.lean` and `MarkedFacets/CompactExactEveryDimension.lean`.

### 1.17 Theorem I

**1. Informal statement** (the printed text).

> Let $m\ge2$ and $0\le a_1,\dots,a_m<d$. A *system of $m$ faces of $d$-polytopes*, of the dimensions $a_1,\dots,a_m$, consists of lists $F_1,\dots,F_m$ of vectors in $\mathbb R^{d+1}$, where $F_j$ has one vector on each edge of the cone over an $a_j$-polytope that it spans, such that there are linear forms $\ell_1,\dots,\ell_m$ as in (1.3). Regular families of such systems and the word *realized* are defined as for facets, now with pairwise disjoint marked faces $e_j$ of $P$ of the dimensions $a_j$.
>
> Let $\sigma=\sum\ell_j$, scale all vectors to $\sigma=1$, let $c_j$ be the mean of $F_j$ and $p$ the mean of $c_1,\dots,c_m$, and choose a vertex flag $(v_0,\dots,v_{a_j})$ of each $F_j$. Let
>
> $$M_j=(c_j-p,\ v_1-v_0,\ \dots,\ v_{a_j}-v_0).$$
>
> These are $a_j+1$ independent vectors of $\ker\sigma$ (Section 12.7). Let $\mathcal W(a)$, $a=(a_1,\dots,a_m)$, be the space of all lists $(B_1,\dots,B_m)$ of real $d\times(a_j+1)$ matrices $B_j$ with independent columns such that for $i\ne j$ the first column of $B_i$ is not a positive multiple of the first column of $B_j$. If $R$ is a basis of $\ker\sigma$ that depends on $y\in S$, then $M_j=RB_j$ defines a map $(B_1,\dots,B_m)\colon S\to\mathcal W(a)$. We call the family *contractible* if, for some continuous semialgebraic choice of the forms $\ell_j$, some choice of the vertex flags and some continuous semialgebraic basis $R$ of $\ker\sigma$, this map is homotopic to one constant by a semialgebraic homotopy in $\mathcal W(a)$.
>
> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$, of the dimensions $a_1,\dots,a_m$. Then $F$ is realized if and only if there are a model $\theta\colon S'\to S$ and a contractible regular family $F'$ of systems on $S'$, with the same names, faces and dimensions, such that for each $y'\in S'$ one linear bijection of $\mathbb R^{d+1}$ takes the vectors of $F'_{y'}$ to positive multiples of the corresponding vectors of $F_{\theta(y')}$.

**2. Lean theorem.** `MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension`, in the file `MarkedFacets/JointFaces.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension {ν J : Type} [Fintype ν] [Fintype J]
  {V : J → Type} [(j : J) → Fintype (V j)] {S : Set (ν → ℝ)} {L : (j : J) → Set (Set (V j))} (d : ℕ) (hd : 4 ≤ d)
  (hS : MarkedFacets.Challenge.IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ}
  {F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ}
  (hF : MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F) :
  MarkedFacets.Marked.FacesEveryDimension.IsRealized d a F ↔
    ∃ (ν' : Type) (x : Fintype ν') (S' : Set (ν' → ℝ)) (θ : ↑S' ≃ₜ ↑S) (F' : ↑S' → (j : J) → V j → Fin (d + 1) → ℝ),
      MarkedFacets.Challenge.IsBasic S' ∧
        MarkedFacets.Challenge.IsRegularMap ⇑θ ∧
          MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F' ∧
            MarkedFacets.Marked.FacesEveryDimension.IsContractible d a L F' ∧
              ∀ (y' : ↑S'), MarkedFacets.Marked.FacesEveryDimension.SameJointClass (F' y') (F (θ y'))
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The notions are those of Theorem H with faces of any dimensions `a j` in the place of facets. `IsFaceList a L g`: the list `g` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is the list of all its faces. `ArePositionForms F l`: `l j = 0` on the face `j` and `l j > 0` on the other faces. `IsRegularFamilyOfFaces d a L F`: each `F y` is such a system in `ℝ^(d+1)` with the fixed face lists `L j`, and the coordinates are regular on `S`. `IsRealized d a F` is Definition 1.5 with a `d`-polytope and pairwise disjoint marked faces of the dimensions `a j`. `SameJointClass F G`: one linear bijection takes the vectors of `F` to positive multiples of those of `G`. `IsVertexFlag L v` is the vertex flag of Theorem H. `frame`: all vectors are scaled to `σ = 1`, where `σ` is the sum of the forms; `M_j = (c_j - p, v_1 - v_0, …, v_(a_j) - v_0)`, `c_j` is the mean of the face `j`, and `p` is the mean of the `c_j`. `InW B`: the list `B` is in the space `W(a)`: the columns of each matrix are independent, and the first columns of two different matrices are not positive multiples of each other. `IsContractible d a L F`: there are continuous semialgebraic forms `l j`, vertex flags `v j`, a continuous semialgebraic basis `R` of `ker σ` and matrices `B j` with `M_j = R B_j`, and a semialgebraic homotopy in `W(a)` from one list `K`, the same for all points of `S`, to `B`. The model of `S` is the basic set `S'` with the homeomorphism `θ : S' → S`, whose coordinates are regular.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Marked.FacesEveryDimension.IsContractible`](#def-markedfacets-marked-faceseverydimension-iscontractible): The family `F` is contractible: there are semialgebraic forms `l j`, one vertex flag `v j` of each face, and a continuous semialgebraic basis `R` of `ker σ`, such that the map `B = (B j)` with `M_j = R B_j` is homotopic to one constant in the space `W(a)`, by a semialgebraic homotopy `H`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`](#def-markedfacets-marked-faceseverydimension-samejointclass): `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`.
- [`MarkedFacets.Marked.FacesEveryDimension.IsRealized`](#def-markedfacets-marked-faceseverydimension-isrealized): The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P` of the dimensions `a j`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces`](#def-markedfacets-marked-faceseverydimension-isregularfamilyoffaces): `F` is a regular family of systems of faces on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms): The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Marked.FacesEveryDimension.InW`](#def-markedfacets-marked-faceseverydimension-inw): The list `B` of `d × (a j + 1)` matrices is in the space `W(a)`: the columns of each matrix are independent, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Marked.FacesEveryDimension.frame`](#def-markedfacets-marked-faceseverydimension-frame): The `a j + 1` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(a j) - v_0)`, where the vectors of the face `j` are scaled to `σ = 1`; `σ` is the sum of the forms `l j`, `c_j` is the mean of the face `j`, and `p` is the mean of the points `c_j`.
- [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag): `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.
- [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic): `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.
- [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale): The vector `x`, scaled to the value `1` of the form `s`.
- [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean): The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.
- [`MarkedFacets.Marked.EveryDimension.centre`](#def-markedfacets-marked-everydimension-centre): The point `p`: the mean of the points `c j`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces`](#def-markedfacets-marked-faceseverydimension-issystemoffaces): `F` is a system of faces of `d`-polytopes; the face `j` has the dimension `a j` and the face list `L j`.
- [`MarkedFacets.Marked.FacesEveryDimension.IsFaceList`](#def-markedfacets-marked-faceseverydimension-isfacelist): The list `g` of vectors of `ℝ^n` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is its face list: `g` spans a space of dimension `a + 1`; the empty set and each single vector are faces; and `L` is the set of all faces.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F` (named `hF`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.JointFaces
#check @MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension
#print axioms MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/JointFaces.lean`, in full, with the comparison of its notions with those of the library theorem `PT4.De.theoremB` (`Library/MarkedFacesEveryDim/AnyDimensions.lean`). The files that this file imports have the hand proofs of the lemmas.

**Differences from the print.** The bound `a_j < d` is not written as a hypothesis: it follows from `m ≥ 2` and the forms. "Only if" is the printed walk. "If" differs from the print: the paper replaces the new vectors by regular ones and uses Theorem H, and Lean keeps them semialgebraic and makes the vertices regular at the end. The remark that for facets this is Theorem H has no Lean statement. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it; `check.sh` does. Its definitions are in `MarkedFacets/JointFaces.lean` and `MarkedFacets/JointStatement.lean`.

### 1.18 Corollary 1.6

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$. If for each $y\in S$ the linear spans of $F_{1,y},\dots,F_{m,y}$ are independent, then $F$ is realized.

**2. Lean theorem.** `MarkedFacets.Marked.FacesEveryDimension.independent_faces`, in the file `MarkedFacets/IndependentFaces.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.FacesEveryDimension.independent_faces {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type}
  [(j : J) → Fintype (V j)] {S : Set (ν → ℝ)} {L : (j : J) → Set (Set (V j))} (d : ℕ) (hd : 4 ≤ d)
  (hS : MarkedFacets.Challenge.IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ}
  {F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ}
  (hF : MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F)
  (ind : ∀ (y : ↑S), iSupIndep fun (j : J) ↦ Submodule.span ℝ (Set.range (F y j))) :
  MarkedFacets.Marked.FacesEveryDimension.IsRealized d a F
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The notions are those of Theorem H with faces of any dimensions `a j` in the place of facets. `IsFaceList a L g`: the list `g` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is the list of all its faces. `ArePositionForms F l`: `l j = 0` on the face `j` and `l j > 0` on the other faces. `IsRegularFamilyOfFaces d a L F`: each `F y` is such a system in `ℝ^(d+1)` with the fixed face lists `L j`, and the coordinates are regular on `S`. `IsRealized d a F` is Definition 1.5 with a `d`-polytope and pairwise disjoint marked faces of the dimensions `a j`. `iSupIndep` (Mathlib), for the linear spans of the lists `F_(j,y)`: each span meets the sum of the other spans only in `0`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.FacesEveryDimension.IsRealized`](#def-markedfacets-marked-faceseverydimension-isrealized): The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P` of the dimensions `a j`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces`](#def-markedfacets-marked-faceseverydimension-isregularfamilyoffaces): `F` is a regular family of systems of faces on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap): A map between two sets of points is regular: each coordinate is a regular function.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces`](#def-markedfacets-marked-faceseverydimension-issystemoffaces): `F` is a system of faces of `d`-polytopes; the face `j` has the dimension `a j` and the face list `L j`.
- [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms): The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.
- [`MarkedFacets.Marked.FacesEveryDimension.IsFaceList`](#def-markedfacets-marked-faceseverydimension-isfacelist): The list `g` of vectors of `ℝ^n` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is its face list: `g` spans a space of dimension `a + 1`; the empty set and each single vector are faces; and `L` is the set of all faces.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.FacesEveryDimension.independent_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F` (named `hF`)
  - `∀ (y : ↑S), iSupIndep fun (j : J) ↦ Submodule.span ℝ (Set.range (F y j))` (named `ind`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v1` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v1^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.IndependentFaces
#check @MarkedFacets.Marked.FacesEveryDimension.independent_faces
#print axioms MarkedFacets.Marked.FacesEveryDimension.independent_faces
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/IndependentFaces.lean`, in full.

**Differences from the print.** The proof is the printed one, with one difference: the paper sums the forms over all vertex flags, and Lean over one flag for each vertex. The sentences after the corollary have no Lean statement. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it; `check.sh` does.

## 2. The other statements of the paper

They are in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md), one entry for each row of `CLAIMS.tsv` that Section 1 does not cover, with the further definitions.

## 3. The definitions

Each definition of the project that a statement above uses, directly or through another definition: first those of `Challenge.lean`, then the others by file. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the literature and gives examples on which you can test them.

### File `MarkedFacets/Challenge.lean`

<a id="def-markedfacets-challenge-ispolytope"></a>
**`MarkedFacets.Challenge.IsPolytope`** (line 60). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def MarkedFacets.Challenge.IsPolytope : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-markedfacets-challenge-isface"></a>
**`MarkedFacets.Challenge.IsFace`** (line 64). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def MarkedFacets.Challenge.IsFace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-markedfacets-challenge-isfacet"></a>
**`MarkedFacets.Challenge.IsFacet`** (line 69). `Z` is the set of the vertices of a facet: a maximal proper face.

```lean
def MarkedFacets.Challenge.IsFacet : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set V), IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-challenge-iscombiso"></a>
**`MarkedFacets.Challenge.IsCombIso`** (line 73). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def MarkedFacets.Challenge.IsCombIso : {V W : Type} → {d : ℕ} → (V → Fin d → ℝ) → (W → Fin d → ℝ) → V ≃ W → Prop :=
fun {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) ↦
  ∀ (Z : Set V), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-challenge-isprojiso"></a>
**`MarkedFacets.Challenge.IsProjIso`** (line 77). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def MarkedFacets.Challenge.IsProjIso : {V W : Type} → {d : ℕ} → (V → Fin d → ℝ) → (W → Fin d → ℝ) → V ≃ W → Prop :=
fun {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ), ∀ (i : V), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-markedfacets-challenge-projectivelyunique"></a>
**`MarkedFacets.Challenge.ProjectivelyUnique`** (line 83). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def MarkedFacets.Challenge.ProjectivelyUnique : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ), IsPolytope w → ∀ (σ : V ≃ W), IsCombIso v w σ → IsProjIso v w σ
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso).

<a id="def-markedfacets-challenge-realization"></a>
**`MarkedFacets.Challenge.Realization`** (line 89). The realizations of `v`: the `d`-polytopes with the same names and the same faces.

```lean
def MarkedFacets.Challenge.Realization : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V) }
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso).

<a id="def-markedfacets-challenge-insttopologicalspacerealization"></a>
**`MarkedFacets.Challenge.instTopologicalSpaceRealization`** (line 92). The topology of the space of realizations: the one from the coordinates of the vertices.

```lean
@[instance_reducible] def MarkedFacets.Challenge.instTopologicalSpaceRealization : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (Realization v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := instTopologicalSpaceRealization._aux_1 v, isOpen_univ := instTopologicalSpaceRealization._proof_3 v,
    isOpen_inter := instTopologicalSpaceRealization._proof_4 v,
    isOpen_sUnion := instTopologicalSpaceRealization._proof_5 v }
```

Uses: [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization).

<a id="def-markedfacets-challenge-shapespace"></a>
**`MarkedFacets.Challenge.ShapeSpace`** (line 95). The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.

```lean
def MarkedFacets.Challenge.ShapeSpace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quot fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso).

<a id="def-markedfacets-challenge-insttopologicalspaceshapespace"></a>
**`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`** (line 99). The topology of the shape space: the quotient topology.

```lean
@[instance_reducible] def MarkedFacets.Challenge.instTopologicalSpaceShapeSpace : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (ShapeSpace v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := instTopologicalSpaceShapeSpace._aux_1 v, isOpen_univ := instTopologicalSpaceShapeSpace._proof_3 v,
    isOpen_inter := instTopologicalSpaceShapeSpace._proof_4 v,
    isOpen_sUnion := instTopologicalSpaceShapeSpace._proof_5 v }
```

Uses: [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-classof"></a>
**`MarkedFacets.Challenge.classOf`** (line 102). The class of a realization.

```lean
def MarkedFacets.Challenge.classOf : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → Realization v → ShapeSpace v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) ↦
  Quot.mk (fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)) w
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-isover"></a>
**`MarkedFacets.Challenge.IsOver`** (line 105). The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`.

```lean
def MarkedFacets.Challenge.IsOver : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → ShapeSpace v → Subfield ℝ → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : ShapeSpace v) (L : Subfield ℝ) ↦
  ∃ (w : Realization v), classOf w = c ∧ ∀ (a : V) (k : Fin d), ↑w a k ∈ L
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-isfacewithshape"></a>
**`MarkedFacets.Challenge.IsFaceWithShape`** (line 108). `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.

```lean
def MarkedFacets.Challenge.IsFaceWithShape : {I V : Type} →
  {r d : ℕ} → (I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → Prop :=
fun {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) ↦
  Function.Injective e ∧
    IsFace w (Set.range e) ∧
      ∃ (φ : ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (c : I → ℝ),
        Function.Injective ⇑φ ∧ ∀ (i : I), 0 < c i ∧ φ (1, G i) = c i • (1, w (e i))
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-challenge-pairwisedisjoint"></a>
**`MarkedFacets.Challenge.PairwiseDisjoint`** (line 115). Lists of vertices are pairwise disjoint.

```lean
def MarkedFacets.Challenge.PairwiseDisjoint : {V J : Type} → {I : J → Type} → ((j : J) → I j → V) → Prop :=
fun {V J : Type} {I : J → Type} (e : (j : J) → I j → V) ↦
  ∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))
```

<a id="def-markedfacets-challenge-isrestrictionmap"></a>
**`MarkedFacets.Challenge.IsRestrictionMap`** (line 118). `ρ` is the restriction map of `v` to the marked face `e` of the type of `G`: in every realization `w` of `v` the list `e` is a face with the shape of a realization of `G`, and `ρ` takes the class of `w` to the class of this realization.

```lean
def MarkedFacets.Challenge.IsRestrictionMap : {I V : Type} →
  {r d : ℕ} → (G : I → Fin r → ℝ) → (v : V → Fin d → ℝ) → (I → V) → (ShapeSpace v → ShapeSpace G) → Prop :=
fun {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace v → ShapeSpace G) ↦
  ∀ (w : Realization v),
    (∃ (G' : Realization G), IsFaceWithShape (↑G') (↑w) e) ∧
      ∀ (G' : Realization G), IsFaceWithShape (↑G') (↑w) e → ρ (classOf w) = classOf G'
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace), [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape).

<a id="def-markedfacets-challenge-isbasic"></a>
**`MarkedFacets.Challenge.IsBasic`** (line 125). `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.

```lean
def MarkedFacets.Challenge.IsBasic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (E : Finset (MvPolynomial ν ℚ)) (P : Finset (MvPolynomial ν ℚ)),
    S = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.aeval x) f}
```

<a id="def-markedfacets-challenge-isregular"></a>
**`MarkedFacets.Challenge.IsRegular`** (line 130). The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.

```lean
def MarkedFacets.Challenge.IsRegular : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-markedfacets-challenge-isregularon"></a>
**`MarkedFacets.Challenge.IsRegularOn`** (line 134). A function on a set `S` of points of `ℝ^ν` is regular.

```lean
def MarkedFacets.Challenge.IsRegularOn : {ν : Type} → (S : Set (ν → ℝ)) → (↑S → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) (f : ↑S → ℝ) ↦ MarkedFacets.Challenge.IsRegular Subtype.val f
```

Uses: [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular).

<a id="def-markedfacets-challenge-isregularmap"></a>
**`MarkedFacets.Challenge.IsRegularMap`** (line 137). A map between two sets of points is regular: each coordinate is a regular function.

```lean
def MarkedFacets.Challenge.IsRegularMap : {ν μ : Type} → {S : Set (ν → ℝ)} → {T : Set (μ → ℝ)} → (↑S → ↑T) → Prop :=
fun {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : ↑S → ↑T) ↦ ∀ (k : μ), IsRegularOn S fun (x : ↑S) ↦ ↑(f x) k
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon).

<a id="def-markedfacets-challenge-isbiregular"></a>
**`MarkedFacets.Challenge.IsBiregular`** (line 140). The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.

```lean
def MarkedFacets.Challenge.IsBiregular : {V ν : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → {S : Set (ν → ℝ)} → ShapeSpace v ≃ₜ ↑S → Prop :=
fun {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ ↑S) ↦
  (∀ (n : ν),
      MarkedFacets.Challenge.IsRegular (fun (w : Realization v) (p : V × Fin d) ↦ ↑w p.1 p.2) fun (w : Realization v) ↦
        ↑(Θ (classOf w)) n) ∧
    ∃ (W : ↑S → Realization v),
      (∀ (y : ↑S), classOf (W y) = Θ.symm y) ∧ ∀ (a : V) (k : Fin d), IsRegularOn S fun (y : ↑S) ↦ ↑(W y) a k
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-issemialgebraic"></a>
**`MarkedFacets.Challenge.IsSemialgebraic`** (line 146). `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.

```lean
def MarkedFacets.Challenge.IsSemialgebraic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (m : ℕ) (P : Fin m → Finset (MvPolynomial ν ↥(algebraicClosure ℚ ℝ))) (Q :
    Fin m → Finset (MvPolynomial ν ↥(algebraicClosure ℚ ℝ))),
    S = {y : ν → ℝ | ∃ (i : Fin m), (∀ p ∈ P i, (MvPolynomial.aeval y) p = 0) ∧ ∀ p ∈ Q i, 0 < (MvPolynomial.aeval y) p}
```

<a id="def-markedfacets-challenge-prescribesface"></a>
**`MarkedFacets.Challenge.PrescribesFace`** (line 153). `Θ` is a homeomorphism, regular in both directions, from the shape space of `v` onto `S`; a class is over a subfield `L` of `ℝ` if and only if its point has all coordinates in `L`; and in every realization `w` of `v` the list `e` is a face with the shape `F y`, `y = Θ [w]`.

```lean
def MarkedFacets.Challenge.PrescribesFace : {j d : ℕ} →
  {ν I V : Type} →
    {S : Set (ν → ℝ)} →
      {G : I → Fin j → ℝ} → (↑S → Realization G) → (v : V → Fin d → ℝ) → (I → V) → ShapeSpace v ≃ₜ ↑S → Prop :=
fun {j d : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {G : I → Fin j → ℝ} (F : ↑S → Realization G) (v : V → Fin d → ℝ)
    (e : I → V) (Θ : ShapeSpace v ≃ₜ ↑S) ↦
  IsBiregular Θ ∧
    (∀ (c : ShapeSpace v) (L : Subfield ℝ), IsOver c L ↔ ∀ (n : ν), ↑(Θ c) n ∈ L) ∧
      ∀ (w : Realization v), IsFaceWithShape (↑(F (Θ (classOf w)))) (↑w) e
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsOver`](#def-markedfacets-challenge-isover), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace), [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape).

<a id="def-markedfacets-challenge-everyfamilyoccurs"></a>
**`MarkedFacets.Challenge.EveryFamilyOccurs`** (line 159). Theorem A (i) for the `j`-polytope `G` and the dimension `d`: each regular family of realizations of `G` over a non-empty basic set occurs, with more than `N` vertices.

```lean
def MarkedFacets.Challenge.EveryFamilyOccurs : {j : ℕ} → ℕ → {I : Type} → (I → Fin j → ℝ) → Prop :=
fun {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) ↦
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : ↑S → Realization G),
    IsBasic S →
      S.Nonempty →
        (∀ (i : I) (a : Fin j), IsRegularOn S fun (y : ↑S) ↦ ↑(F y) i a) →
          ∀ (N : ℕ),
            ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ ↑S),
              N < Fintype.card V ∧ IsPolytope P ∧ PrescribesFace F P e Θ
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.PrescribesFace`](#def-markedfacets-challenge-prescribesface), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-nothingelseoccurs"></a>
**`MarkedFacets.Challenge.NothingElseOccurs`** (line 165). Theorem A (ii) for the `j`-polytope `G` and the dimension `d`: for a `d`-polytope with a marked face that is projectively equivalent to a realization of `G` the shapes are such a family.

```lean
def MarkedFacets.Challenge.NothingElseOccurs : {j : ℕ} → ℕ → {I : Type} → (I → Fin j → ℝ) → Prop :=
fun {j : ℕ} (d : ℕ) {I : Type} (G : I → Fin j → ℝ) ↦
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : I → V),
    IsPolytope P →
      (∃ (G' : Realization G), IsFaceWithShape (↑G') P e) →
        ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : ↑S → Realization G) (Θ : ShapeSpace P ≃ₜ ↑S),
          IsBasic S ∧
            S.Nonempty ∧ (∀ (i : I) (a : Fin j), IsRegularOn S fun (y : ↑S) ↦ ↑(F y) i a) ∧ PrescribesFace F P e Θ
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.PrescribesFace`](#def-markedfacets-challenge-prescribesface), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace), [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape).

<a id="def-markedfacets-challenge-everymapisarestriction"></a>
**`MarkedFacets.Challenge.EveryMapIsARestriction`** (line 178). The statement of Theorem B for the dimension `d`: every regular map `f : S → T` between non-empty basic sets is, in suitable coordinates, the restriction map of a `d`-polytope `P` to a marked facet `e` of the type of a polytope `G`.

```lean
def MarkedFacets.Challenge.EveryMapIsARestriction : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (n m : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin m → ℝ)),
    IsBasic S →
      S.Nonempty →
        IsBasic T →
          T.Nonempty →
            ∀ (f : ↑S → ↑T),
              IsRegularMap f →
                ∃ (I : Type) (V : Type) (x : Fintype I) (x : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ)
                  (e : I → V) (Θ : ShapeSpace P ≃ₜ ↑S) (Ψ : ShapeSpace G ≃ₜ ↑T) (ρ : ShapeSpace P → ShapeSpace G),
                  IsPolytope G ∧
                    IsPolytope P ∧
                      IsFacet P (Set.range e) ∧
                        IsRestrictionMap G P e ρ ∧
                          IsBiregular Θ ∧ IsBiregular Ψ ∧ ∀ (c : ShapeSpace P), Ψ (ρ c) = f (Θ c)
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap), [`MarkedFacets.Challenge.IsRestrictionMap`](#def-markedfacets-challenge-isrestrictionmap), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-familiesoccurtogether"></a>
**`MarkedFacets.Challenge.FamiliesOccurTogether`** (line 200). Theorem C (i) for the dimension `d`: regular families `F j` of realizations of polytopes `G j` of dimensions less than `d`, over one non-empty basic set, occur together at pairwise disjoint marked faces.

```lean
def MarkedFacets.Challenge.FamiliesOccurTogether : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (m : ℕ) (I : Fin m → Type) [∀ (j : Fin m), Finite (I j)] (r : Fin m → ℕ) (G : (j : Fin m) → I j → Fin (r j) → ℝ),
    (∀ (j : Fin m), r j < d) →
      (∀ (j : Fin m), IsPolytope (G j)) →
        ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
          IsBasic S →
            S.Nonempty →
              ∀ (F : (j : Fin m) → ↑S → Realization (G j)),
                (∀ (j : Fin m) (i : I j) (a : Fin (r j)), IsRegularOn S fun (y : ↑S) ↦ ↑(F j y) i a) →
                  ∀ (N : ℕ),
                    ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : (j : Fin m) → I j → V) (Θ :
                      ShapeSpace P ≃ₜ ↑S),
                      IsPolytope P ∧
                        N < Fintype.card V ∧
                          PairwiseDisjoint e ∧
                            IsBiregular Θ ∧
                              ∀ (w : Realization P) (j : Fin m), IsFaceWithShape (↑(F j (Θ (classOf w)))) (↑w) (e j)
```

Uses: [`MarkedFacets.Challenge.PairwiseDisjoint`](#def-markedfacets-challenge-pairwisedisjoint), [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace), [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape).

<a id="def-markedfacets-challenge-onlyfamiliesoccur"></a>
**`MarkedFacets.Challenge.OnlyFamiliesOccur`** (line 208). Theorem C (ii) for the dimension `d`: the shapes of marked faces of a `d`-polytope, with common vertices or not, are such families.

```lean
def MarkedFacets.Challenge.OnlyFamiliesOccur : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (m : ℕ) (I : Fin m → Type) [∀ (j : Fin m), Finite (I j)] (r : Fin m → ℕ) (G : (j : Fin m) → I j → Fin (r j) → ℝ),
    (∀ (j : Fin m), IsPolytope (G j)) →
      ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : (j : Fin m) → I j → V),
        IsPolytope P →
          (∀ (j : Fin m), ∃ (G' : Realization (G j)), IsFaceWithShape (↑G') P (e j)) →
            ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : (j : Fin m) → ↑S → Realization (G j)) (Θ : ShapeSpace P ≃ₜ ↑S),
              IsBasic S ∧
                S.Nonempty ∧
                  (∀ (j : Fin m) (i : I j) (a : Fin (r j)), IsRegularOn S fun (y : ↑S) ↦ ↑(F j y) i a) ∧
                    IsBiregular Θ ∧
                      ∀ (w : Realization P) (j : Fin m), IsFaceWithShape (↑(F j (Θ (classOf w)))) (↑w) (e j)
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace), [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape).

<a id="def-markedfacets-challenge-isthreepolytope"></a>
**`MarkedFacets.Challenge.IsThreePolytope`** (line 275). The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.

```lean
structure MarkedFacets.Challenge.IsThreePolytope {A : Type} (L : Set (Set A)) (g : A → Fin 5 → ℝ) : Prop
number of parameters: 3
fields:
  MarkedFacets.Challenge.IsThreePolytope.rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = 4
  MarkedFacets.Challenge.IsThreePolytope.pointed : ∅ ∈ L
  MarkedFacets.Challenge.IsThreePolytope.vertices : ∀ (v : A), {v} ∈ L
  MarkedFacets.Challenge.IsThreePolytope.faces : ∀ (Z : Set A),
      Z ∈ L ↔ ∃ (q : Fin 5 → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v
constructor:
  MarkedFacets.Challenge.IsThreePolytope.mk {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ}
    (rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = 4) (pointed : ∅ ∈ L) (vertices : ∀ (v : A), {v} ∈ L)
    (faces : ∀ (Z : Set A), Z ∈ L ↔ ∃ (q : Fin 5 → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v) :
    IsThreePolytope L g
```

<a id="def-markedfacets-challenge-arepositionforms"></a>
**`MarkedFacets.Challenge.ArePositionForms`** (line 283). The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.

```lean
def MarkedFacets.Challenge.ArePositionForms : {J : Type} →
  {V : J → Type} → ((j : J) → V j → Fin 5 → ℝ) → (J → Fin 5 → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (F : (j : J) → V j → Fin 5 → ℝ) (l : J → Fin 5 → ℝ) ↦
  (∀ (j : J) (v : V j), l j ⬝ᵥ F j v = 0) ∧ ∀ (i j : J), i ≠ j → ∀ (v : V j), 0 < l i ⬝ᵥ F j v
```

<a id="def-markedfacets-challenge-issystem"></a>
**`MarkedFacets.Challenge.IsSystem`** (line 287). `F` is a system of facets with the face lists `L j`.

```lean
def MarkedFacets.Challenge.IsSystem : {J : Type} →
  {V : J → Type} → ((j : J) → Set (Set (V j))) → ((j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (L : (j : J) → Set (Set (V j))) (F : (j : J) → V j → Fin 5 → ℝ) ↦
  (∀ (j : J), IsThreePolytope (L j) (F j)) ∧ ∃ (l : J → Fin 5 → ℝ), ArePositionForms F l
```

Uses: [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope), [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms).

<a id="def-markedfacets-challenge-isregularfamily"></a>
**`MarkedFacets.Challenge.IsRegularFamily`** (line 290). `F` is a regular family of systems on `S`, with the fixed face lists `L j`.

```lean
def MarkedFacets.Challenge.IsRegularFamily : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j))) (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  (∀ (j : J) (v : V j) (a : Fin 5), IsRegularOn S fun (y : ↑S) ↦ F y j v a) ∧ ∀ (y : ↑S), IsSystem L (F y)
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem).

<a id="def-markedfacets-challenge-isrealized"></a>
**`MarkedFacets.Challenge.IsRealized`** (line 294). **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

```lean
def MarkedFacets.Challenge.IsRealized : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin 4 → ℝ) (e : (j : J) → V j → U) (ν' : Type) (x : Fintype ν') (S' :
    Set (ν' → ℝ)) (θ : ↑S' ≃ₜ ↑S) (Θ' : ShapeSpace P ≃ₜ ↑S'),
    IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), IsFacet P (Set.range (e j))) ∧
            IsBasic S' ∧
              IsRegularMap ⇑θ ∧
                IsBiregular Θ' ∧
                  ∀ (w : Realization P),
                    ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] Fin 5 → ℝ) (k : (j : J) → V j → ℝ),
                      ∀ (j : J) (v : V j), 0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-istwoface"></a>
**`MarkedFacets.Challenge.IsTwoFace`** (line 306). `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.

```lean
def MarkedFacets.Challenge.IsTwoFace : {A : Type} → Set (Set A) → Set A → Prop :=
fun {A : Type} (L : Set (Set A)) (Z : Set A) ↦ Z ∈ L ∧ Z ≠ Set.univ ∧ ∀ Z' ∈ L, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z
```

<a id="def-markedfacets-challenge-isedge"></a>
**`MarkedFacets.Challenge.IsEdge`** (line 309). `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.

```lean
def MarkedFacets.Challenge.IsEdge : {A : Type} → Set (Set A) → A → A → Prop :=
fun {A : Type} (L : Set (Set A)) (u v : A) ↦
  u ≠ v ∧ ∀ (w : A), (∀ (Z : Set A), IsTwoFace L Z → u ∈ Z → v ∈ Z → w ∈ Z) → w = u ∨ w = v
```

Uses: [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface).

<a id="def-markedfacets-challenge-iscorner"></a>
**`MarkedFacets.Challenge.IsCorner`** (line 312). `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.

```lean
def MarkedFacets.Challenge.IsCorner : {A : Type} → Set (Set A) → A → A → A → A → Prop :=
fun {A : Type} (L : Set (Set A)) (a b c d : A) ↦
  IsEdge L a b ∧
    IsEdge L a c ∧
      IsEdge L a d ∧
        b ≠ c ∧
          b ≠ d ∧
            c ≠ d ∧
              ∃ (Z₁ : Set A) (Z₂ : Set A),
                IsTwoFace L Z₁ ∧
                  IsTwoFace L Z₂ ∧
                    (a ∈ Z₁ ∧ b ∈ Z₁ ∧ c ∈ Z₁) ∧
                      (a ∈ Z₂ ∧ b ∈ Z₂ ∧ d ∈ Z₂) ∧
                        (∀ (Z : Set A), IsTwoFace L Z → a ∈ Z → b ∈ Z → Z = Z₁ ∨ Z = Z₂) ∧
                          (∀ (w : A), IsEdge L a w → w ∈ Z₁ → w = b ∨ w = c) ∧
                            ∀ (w : A), IsEdge L a w → w ∈ Z₂ → w = b ∨ w = d
```

Uses: [`MarkedFacets.Challenge.IsEdge`](#def-markedfacets-challenge-isedge), [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface).

<a id="def-markedfacets-challenge-scale"></a>
**`MarkedFacets.Challenge.scale`** (line 320). The vector `x`, scaled to the value `1` of the form `s`.

```lean
def MarkedFacets.Challenge.scale : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ :=
fun (s x : Fin 5 → ℝ) ↦ (s ⬝ᵥ x)⁻¹ • x
```

<a id="def-markedfacets-challenge-cornerframe"></a>
**`MarkedFacets.Challenge.cornerFrame`** (line 323). The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.

```lean
def MarkedFacets.Challenge.cornerFrame : {A : Type} →
  (Fin 5 → ℝ) → (A → Fin 5 → ℝ) → A → A → A → A → Fin 3 → Fin 5 → ℝ :=
fun {A : Type} (s : Fin 5 → ℝ) (g : A → Fin 5 → ℝ) (a b c d : A) ↦
  ![scale s (g b) - scale s (g a), scale s (g c) - scale s (g a), scale s (g d) - scale s (g a)]
```

Uses: [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale).

<a id="def-markedfacets-challenge-ischoice"></a>
**`MarkedFacets.Challenge.IsChoice`** (line 327). A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.

```lean
def MarkedFacets.Challenge.IsChoice : {J : Type} →
  {V : J → Type} →
    {S : Type} →
      Set (S → ℝ) →
        ((j : J) → Set (Set (V j))) →
          (S → (j : J) → V j → Fin 5 → ℝ) →
            (J → S → Fin 5 → ℝ) → ((j : J) → V j) → ((j : J) → V j) → ((j : J) → V j) → ((j : J) → V j) → Prop :=
fun {J : Type} {V : J → Type} {S : Type} (C : Set (S → ℝ)) (L : (j : J) → Set (Set (V j)))
    (F : S → (j : J) → V j → Fin 5 → ℝ) (l : J → S → Fin 5 → ℝ) (a b c d : (j : J) → V j) ↦
  (∀ (j : J) (i : Fin 5), (fun (y : S) ↦ l j y i) ∈ C) ∧
    (∀ (y : S), ArePositionForms (F y) fun (j : J) ↦ l j y) ∧
      ∀ (j : J), MarkedFacets.Challenge.IsCorner (L j) (a j) (b j) (c j) (d j)
```

Uses: [`MarkedFacets.Challenge.IsCorner`](#def-markedfacets-challenge-iscorner), [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms).

<a id="def-markedfacets-challenge-facetmean"></a>
**`MarkedFacets.Challenge.facetMean`** (line 333). The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.

```lean
def MarkedFacets.Challenge.facetMean : {J : Type} →
  {V : J → Type} →
    [Fintype J] → [(j : J) → Fintype (V j)] → (J → Fin 5 → ℝ) → ((j : J) → V j → Fin 5 → ℝ) → J → Fin 5 → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] (l : J → Fin 5 → ℝ) (F : (j : J) → V j → Fin 5 → ℝ)
    (j : J) ↦
  (↑(Fintype.card (V j)))⁻¹ • ∑ v : V j, scale (∑ i : J, l i) (F j v)
```

Uses: [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale).

<a id="def-markedfacets-challenge-centre"></a>
**`MarkedFacets.Challenge.centre`** (line 336). The point `p`: the mean of the points `c j`.

```lean
def MarkedFacets.Challenge.centre : {J : Type} →
  {V : J → Type} →
    [Fintype J] → [(j : J) → Fintype (V j)] → (J → Fin 5 → ℝ) → ((j : J) → V j → Fin 5 → ℝ) → Fin 5 → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] (l : J → Fin 5 → ℝ)
    (F : (j : J) → V j → Fin 5 → ℝ) ↦
  (↑(Fintype.card J))⁻¹ • ∑ j : J, facetMean l F j
```

Uses: [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean).

<a id="def-markedfacets-challenge-frame"></a>
**`MarkedFacets.Challenge.frame`** (line 339). The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).

```lean
def MarkedFacets.Challenge.frame : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        (J → Fin 5 → ℝ) →
          ((j : J) → V j → Fin 5 → ℝ) →
            ((j : J) → V j) → ((j : J) → V j) → ((j : J) → V j) → ((j : J) → V j) → J → Fin 4 → Fin 5 → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] (l : J → Fin 5 → ℝ) (F : (j : J) → V j → Fin 5 → ℝ)
    (a b c d : (j : J) → V j) (j : J) ↦
  Matrix.vecCons (facetMean l F j - centre l F) (cornerFrame (∑ i : J, l i) (F j) (a j) (b j) (c j) (d j))
```

Uses: [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe), [`MarkedFacets.Challenge.centre`](#def-markedfacets-challenge-centre), [`MarkedFacets.Challenge.facetMean`](#def-markedfacets-challenge-facetmean).

<a id="def-markedfacets-challenge-isjointframemap"></a>
**`MarkedFacets.Challenge.IsJointFrameMap`** (line 343). **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.

```lean
def MarkedFacets.Challenge.IsJointFrameMap : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {S : Type} →
          Set (S → ℝ) →
            ((j : J) → Set (Set (V j))) →
              (S → (j : J) → V j → Fin 5 → ℝ) → J → (J → S → Matrix (Fin 4) (Fin 4) ℝ) → Prop :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {S : Type} (C : Set (S → ℝ))
    (L : (j : J) → Set (Set (V j))) (F : S → (j : J) → V j → Fin 5 → ℝ) (j0 : J)
    (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) ↦
  ∃ (l : J → S → Fin 5 → ℝ) (a : (j : J) → V j) (b : (j : J) → V j) (c : (j : J) → V j) (d : (j : J) → V j),
    IsChoice C L F l a b c d ∧
      ∀ (y : S) (j : J) (n : Fin 4),
        frame (fun (j : J) ↦ l j y) (F y) a b c d j n =
          ∑ i : Fin 4, A j y i n • frame (fun (j : J) ↦ l j y) (F y) a b c d j0 i
```

Uses: [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice), [`MarkedFacets.Challenge.frame`](#def-markedfacets-challenge-frame).

<a id="def-markedfacets-challenge-homotopictooneconstant"></a>
**`MarkedFacets.Challenge.HomotopicToOneConstant`** (line 350). The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.

```lean
def MarkedFacets.Challenge.HomotopicToOneConstant : {J S : Type} →
  J → Set (↑unitInterval × S → ℝ) → (J → S → Matrix (Fin 4) (Fin 4) ℝ) → Prop :=
fun {J S : Type} (j0 : J) (C : Set (↑unitInterval × S → ℝ)) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) ↦
  ∃ (K : J → Matrix (Fin 4) (Fin 4) ℝ) (H : J → ↑unitInterval × S → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ (j : J) (a b : Fin 4), (fun (x : ↑unitInterval × S) ↦ H j x a b) ∈ C) ∧
      (∀ (j : J) (x : ↑unitInterval × S), (H j x).det ≠ 0) ∧
        (∀ (x : ↑unitInterval × S), H j0 x = 1) ∧
          (∀ (x : ↑unitInterval × S) (i j : J),
              i ≠ j → ∀ (t : ℝ), 0 < t → (fun (a : Fin 4) ↦ H i x a 0) ≠ t • fun (a : Fin 4) ↦ H j x a 0) ∧
            (∀ (j : J) (y : S), H j (0, y) = K j) ∧ ∀ (j : J) (y : S), H j (1, y) = A j y
```

<a id="def-markedfacets-challenge-continuousfunctions"></a>
**`MarkedFacets.Challenge.ContinuousFunctions`** (line 361). The continuous functions.

```lean
def MarkedFacets.Challenge.ContinuousFunctions : (X : Type) → [TopologicalSpace X] → Set (X → ℝ) :=
fun (X : Type) [TopologicalSpace X] ↦ {f : X → ℝ | Continuous f}
```

<a id="def-markedfacets-challenge-semialgebraicfunctions"></a>
**`MarkedFacets.Challenge.SemialgebraicFunctions`** (line 364). The continuous functions on `S` with a semialgebraic graph.

```lean
def MarkedFacets.Challenge.SemialgebraicFunctions : {ν : Type} → (S : Set (ν → ℝ)) → Set (↑S → ℝ) :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  {f : ↑S → ℝ | Continuous f ∧ IsSemialgebraic {z : ν ⊕ Unit → ℝ | ∃ (y : ↑S), z = Sum.elim ↑y fun (x : Unit) ↦ f y}}
```

Uses: [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic).

<a id="def-markedfacets-challenge-semialgebraichomotopies"></a>
**`MarkedFacets.Challenge.SemialgebraicHomotopies`** (line 368). The continuous functions on `[0,1] × S` with a semialgebraic graph.

```lean
def MarkedFacets.Challenge.SemialgebraicHomotopies : {ν : Type} → (S : Set (ν → ℝ)) → Set (↑unitInterval × ↑S → ℝ) :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  {f : ↑unitInterval × ↑S → ℝ |
    Continuous f ∧
      IsSemialgebraic
        {z : (ν ⊕ Unit) ⊕ Unit → ℝ |
          ∃ (t : ↑unitInterval) (y : ↑S), z = Sum.elim (Sum.elim ↑y fun (x : Unit) ↦ ↑t) fun (x : Unit) ↦ f (t, y)}}
```

Uses: [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic).

<a id="def-markedfacets-challenge-isexplicit"></a>
**`MarkedFacets.Challenge.IsExplicit`** (line 372). The explicit functions on `S`: they come from the regular functions and the real algebraic constants by sums, products, inverses of functions without zeros, and square roots of positive functions.

```lean
inductive MarkedFacets.Challenge.IsExplicit : {ν : Type} → (S : Set (ν → ℝ)) → (↑S → ℝ) → Prop
number of parameters: 2
constructors:
MarkedFacets.Challenge.IsExplicit.regular : ∀ {ν : Type} {S : Set (ν → ℝ)} {f : ↑S → ℝ},
  IsRegularOn S f → IsExplicit S f
MarkedFacets.Challenge.IsExplicit.constant : ∀ {ν : Type} {S : Set (ν → ℝ)} {a : ℝ},
  IsAlgebraic ℚ a → IsExplicit S fun (x : ↑S) ↦ a
MarkedFacets.Challenge.IsExplicit.add : ∀ {ν : Type} {S : Set (ν → ℝ)} {f f' : ↑S → ℝ},
  IsExplicit S f → IsExplicit S f' → IsExplicit S fun (y : ↑S) ↦ f y + f' y
MarkedFacets.Challenge.IsExplicit.mul : ∀ {ν : Type} {S : Set (ν → ℝ)} {f f' : ↑S → ℝ},
  IsExplicit S f → IsExplicit S f' → IsExplicit S fun (y : ↑S) ↦ f y * f' y
MarkedFacets.Challenge.IsExplicit.inv : ∀ {ν : Type} {S : Set (ν → ℝ)} {f : ↑S → ℝ},
  IsExplicit S f → (∀ (y : ↑S), f y ≠ 0) → IsExplicit S fun (y : ↑S) ↦ (f y)⁻¹
MarkedFacets.Challenge.IsExplicit.sqrt : ∀ {ν : Type} {S : Set (ν → ℝ)} {f : ↑S → ℝ},
  IsExplicit S f → (∀ (y : ↑S), 0 < f y) → IsExplicit S fun (y : ↑S) ↦ √(f y)
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon).

<a id="def-markedfacets-challenge-isbounded"></a>
**`MarkedFacets.Challenge.IsBounded`** (line 382). **Definition 11.1.** The family `F` is bounded: there are matrices `U y ∈ GL_5(ℝ)` and numbers `k y j v > 0`, all explicit functions of `y ∈ S`, and a compact set `K` of systems with the face lists `L j`, such that for each `y` the system of the vectors `k y j v • U y (F y j v)` is in `K`.

```lean
def MarkedFacets.Challenge.IsBounded : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j))) (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  ∃ (U : ↑S → Matrix (Fin 5) (Fin 5) ℝ) (k : ↑S → (j : J) → V j → ℝ) (K : Set ((j : J) → V j → Fin 5 → ℝ)),
    (∀ (y : ↑S), (U y).det ≠ 0) ∧
      (∀ (i n : Fin 5), IsExplicit S fun (y : ↑S) ↦ U y i n) ∧
        (∀ (j : J) (v : V j), IsExplicit S fun (y : ↑S) ↦ k y j v) ∧
          (∀ (y : ↑S) (j : J) (v : V j), 0 < k y j v) ∧
            IsCompact K ∧
              (∀ x ∈ K, IsSystem L x) ∧ ∀ (y : ↑S), (fun (j : J) (v : V j) ↦ k y j v • (U y).mulVec (F y j v)) ∈ K
```

Uses: [`MarkedFacets.Challenge.IsExplicit`](#def-markedfacets-challenge-isexplicit), [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem).

<a id="def-markedfacets-challenge-ispairframemap"></a>
**`MarkedFacets.Challenge.IsPairFrameMap`** (line 399). The frame map `M : S → GL_3(ℝ)` of a pair of facets, for some choice with forms in the class `C`: the three vectors of the corner of the second facet, scaled to `σ = 1`, are the three vectors of the corner of the first facet times `M`.

```lean
def MarkedFacets.Challenge.IsPairFrameMap : {S : Type} →
  {V : Fin 2 → Type} →
    Set (S → ℝ) →
      ((j : Fin 2) → Set (Set (V j))) → (S → (j : Fin 2) → V j → Fin 5 → ℝ) → (S → Matrix (Fin 3) (Fin 3) ℝ) → Prop :=
fun {S : Type} {V : Fin 2 → Type} (C : Set (S → ℝ)) (L : (j : Fin 2) → Set (Set (V j)))
    (F : S → (j : Fin 2) → V j → Fin 5 → ℝ) (M : S → Matrix (Fin 3) (Fin 3) ℝ) ↦
  ∃ (l : Fin 2 → S → Fin 5 → ℝ) (a : (j : Fin 2) → V j) (b : (j : Fin 2) → V j) (c : (j : Fin 2) → V j) (d :
    (j : Fin 2) → V j),
    IsChoice C L F l a b c d ∧
      ∀ (y : S) (j : Fin 3),
        cornerFrame (∑ i : Fin 2, l i y) (F y 1) (a 1) (b 1) (c 1) (d 1) j =
          ∑ i : Fin 3, M y i j • cornerFrame (∑ i : Fin 2, l i y) (F y 0) (a 0) (b 0) (c 0) (d 0) i
```

Uses: [`MarkedFacets.Challenge.IsChoice`](#def-markedfacets-challenge-ischoice), [`MarkedFacets.Challenge.cornerFrame`](#def-markedfacets-challenge-cornerframe).

<a id="def-markedfacets-challenge-matrixhomotopictooneconstant"></a>
**`MarkedFacets.Challenge.MatrixHomotopicToOneConstant`** (line 405). The map `M` is homotopic to one constant in `GL_3(ℝ)`, by a homotopy with entries in the class `C`.

```lean
def MarkedFacets.Challenge.MatrixHomotopicToOneConstant : {S : Type} →
  Set (↑unitInterval × S → ℝ) → (S → Matrix (Fin 3) (Fin 3) ℝ) → Prop :=
fun {S : Type} (C : Set (↑unitInterval × S → ℝ)) (M : S → Matrix (Fin 3) (Fin 3) ℝ) ↦
  ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (H : ↑unitInterval × S → Matrix (Fin 3) (Fin 3) ℝ),
    (∀ (i j : Fin 3), (fun (x : ↑unitInterval × S) ↦ H x i j) ∈ C) ∧
      (∀ (x : ↑unitInterval × S), (H x).det ≠ 0) ∧ (∀ (y : S), H (0, y) = K) ∧ ∀ (y : S), H (1, y) = M y
```

### File `MarkedFacets/CompactExact.lean`

<a id="def-markedfacets-marked-isexactlyrealized"></a>
**`MarkedFacets.Marked.IsExactlyRealized`** (line 193). The family `F` is realized with the shape space `S` itself: one `4`-polytope `P` with shape space `S`, by a homeomorphism that is regular in both directions, has pairwise disjoint marked facets that are in the joint position `F y` in the realizations of the class with the parameter `y`.

```lean
def MarkedFacets.Marked.IsExactlyRealized : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin 4 → ℝ) (e : (j : J) → V j → U) (Θ :
    MarkedFacets.Challenge.ShapeSpace P ≃ₜ ↑S),
    MarkedFacets.Challenge.IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), MarkedFacets.Challenge.IsFacet P (Set.range (e j))) ∧
            MarkedFacets.Challenge.IsBiregular Θ ∧
              ∀ (w : MarkedFacets.Challenge.Realization P),
                ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] Fin 5 → ℝ) (k : (j : J) → V j → ℝ),
                  ∀ (j : J) (v : V j),
                    0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (Θ (MarkedFacets.Challenge.classOf w)) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

### File `MarkedFacets/CompactExactEveryDimension.lean`

<a id="def-markedfacets-marked-compacteverydimension-isexactlyrealized"></a>
**`MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized`** (line 250). `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes.

```lean
def MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized : (d : ℕ) →
  {ν J : Type} → {V : J → Type} → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun (d : ℕ) {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U) (Θ :
    MarkedFacets.Challenge.ShapeSpace P ≃ₜ ↑S),
    MarkedFacets.Challenge.IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), MarkedFacets.Challenge.IsFacet P (Set.range (e j))) ∧
            MarkedFacets.Challenge.IsBiregular Θ ∧
              ∀ (w : MarkedFacets.Challenge.Realization P),
                ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
                  ∀ (j : J) (v : V j),
                    0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (Θ (MarkedFacets.Challenge.classOf w)) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

### File `MarkedFacets/JointFaces.lean`

<a id="def-markedfacets-marked-faceseverydimension-isfacelist"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsFaceList`** (line 63). The list `g` of vectors of `ℝ^n` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is its face list: `g` spans a space of dimension `a + 1`; the empty set and each single vector are faces; and `L` is the set of all faces.

```lean
structure MarkedFacets.Marked.FacesEveryDimension.IsFaceList {n : ℕ} (a : ℕ) {A : Type} (L : Set (Set A))
  (g : A → Fin n → ℝ) : Prop
number of parameters: 5
fields:
  MarkedFacets.Marked.FacesEveryDimension.IsFaceList.rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = a + 1
  MarkedFacets.Marked.FacesEveryDimension.IsFaceList.pointed : ∅ ∈ L
  MarkedFacets.Marked.FacesEveryDimension.IsFaceList.vertices : ∀ (v : A), {v} ∈ L
  MarkedFacets.Marked.FacesEveryDimension.IsFaceList.faces : ∀ (Z : Set A),
      Z ∈ L ↔ ∃ (q : Fin n → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v
constructor:
  MarkedFacets.Marked.FacesEveryDimension.IsFaceList.mk {n a : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin n → ℝ}
    (rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = a + 1) (pointed : ∅ ∈ L)
    (vertices : ∀ (v : A), {v} ∈ L)
    (faces : ∀ (Z : Set A), Z ∈ L ↔ ∃ (q : Fin n → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v) :
    MarkedFacets.Marked.FacesEveryDimension.IsFaceList a L g
```

<a id="def-markedfacets-marked-faceseverydimension-issystemoffaces"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces`** (line 71). `F` is a system of faces of `d`-polytopes; the face `j` has the dimension `a j` and the face list `L j`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces : {J : Type} →
  {V : J → Type} → (d : ℕ) → (J → ℕ) → ((j : J) → Set (Set (V j))) → ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (d : ℕ) (a : J → ℕ) (L : (j : J) → Set (Set (V j)))
    (F : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J), MarkedFacets.Marked.FacesEveryDimension.IsFaceList (a j) (L j) (F j)) ∧
    ∃ (l : J → Fin (d + 1) → ℝ), MarkedFacets.Marked.EveryDimension.ArePositionForms F l
```

Uses: [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms), [`MarkedFacets.Marked.FacesEveryDimension.IsFaceList`](#def-markedfacets-marked-faceseverydimension-isfacelist).

<a id="def-markedfacets-marked-faceseverydimension-isregularfamilyoffaces"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces`** (line 74). `F` is a regular family of systems of faces on `S`, with the fixed face lists `L j`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces : {ν J : Type} →
  {V : J → Type} →
    (d : ℕ) →
      (J → ℕ) → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j)))
    (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J) (v : V j) (i : Fin (d + 1)), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) ↦ F y j v i) ∧
    ∀ (y : ↑S), MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces d a L (F y)
```

Uses: [`MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces`](#def-markedfacets-marked-faceseverydimension-issystemoffaces), [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon).

<a id="def-markedfacets-marked-faceseverydimension-isrealized"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsRealized`** (line 78). The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P` of the dimensions `a j`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

```lean
def MarkedFacets.Marked.FacesEveryDimension.IsRealized : {ν J : Type} →
  {V : J → Type} → (d : ℕ) → (J → ℕ) → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U) (ν' : Type) (x : Fintype ν') (S' :
    Set (ν' → ℝ)) (θ : ↑S' ≃ₜ ↑S) (Θ' : MarkedFacets.Challenge.ShapeSpace P ≃ₜ ↑S'),
    MarkedFacets.Challenge.IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J),
              MarkedFacets.Challenge.IsFace P (Set.range (e j)) ∧
                Module.finrank ℝ ↥(Submodule.span ℝ (Set.range fun (v : V j) ↦ (1, P (e j v)))) = a j + 1) ∧
            MarkedFacets.Challenge.IsBasic S' ∧
              MarkedFacets.Challenge.IsRegularMap ⇑θ ∧
                MarkedFacets.Challenge.IsBiregular Θ' ∧
                  ∀ (w : MarkedFacets.Challenge.Realization P),
                    ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
                      ∀ (j : J) (v : V j),
                        0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (θ (Θ' (MarkedFacets.Challenge.classOf w))) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap), [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-marked-faceseverydimension-samejointclass"></a>
**`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`** (line 89). `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.SameJointClass : {J : Type} →
  {V : J → Type} → {d : ℕ} → ((j : J) → V j → Fin (d + 1) → ℝ) → ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (F G : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
    ∀ (j : J) (v : V j), 0 < k j v ∧ T (F j v) = k j v • G j v
```

<a id="def-markedfacets-marked-faceseverydimension-inw"></a>
**`MarkedFacets.Marked.FacesEveryDimension.InW`** (line 93). The list `B` of `d × (a j + 1)` matrices is in the space `W(a)`: the columns of each matrix are independent, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.InW : {J : Type} →
  {d : ℕ} → {a : J → ℕ} → ((j : J) → Matrix (Fin d) (Fin (a j + 1)) ℝ) → Prop :=
fun {J : Type} {d : ℕ} {a : J → ℕ} (B : (j : J) → Matrix (Fin d) (Fin (a j + 1)) ℝ) ↦
  (∀ (j : J), LinearIndependent ℝ fun (n : Fin (a j + 1)) (i : Fin d) ↦ B j i n) ∧
    ∀ (i j : J), i ≠ j → ∀ (t : ℝ), 0 < t → (fun (x : Fin d) ↦ B i x 0) ≠ t • fun (x : Fin d) ↦ B j x 0
```

<a id="def-markedfacets-marked-faceseverydimension-frame"></a>
**`MarkedFacets.Marked.FacesEveryDimension.frame`** (line 99). The `a j + 1` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(a j) - v_0)`, where the vectors of the face `j` are scaled to `σ = 1`; `σ` is the sum of the forms `l j`, `c_j` is the mean of the face `j`, and `p` is the mean of the points `c_j`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.frame : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {d : ℕ} →
          {a : J → ℕ} →
            (J → Fin (d + 1) → ℝ) →
              ((j : J) → V j → Fin (d + 1) → ℝ) →
                ((j : J) → Fin (a j + 1) → V j) → (j : J) → Fin (a j + 1) → Fin (d + 1) → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {d : ℕ} {a : J → ℕ} (l : J → Fin (d + 1) → ℝ)
    (F : (j : J) → V j → Fin (d + 1) → ℝ) (v : (j : J) → Fin (a j + 1) → V j) (j : J) (i : Fin (a j + 1)) ↦
  if i = 0 then MarkedFacets.Marked.EveryDimension.facetMean l F j - MarkedFacets.Marked.EveryDimension.centre l F
  else
    MarkedFacets.Marked.EveryDimension.scale (∑ i : J, l i) (F j (v j i)) -
      MarkedFacets.Marked.EveryDimension.scale (∑ i : J, l i) (F j (v j 0))
```

Uses: [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale), [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean), [`MarkedFacets.Marked.EveryDimension.centre`](#def-markedfacets-marked-everydimension-centre).

<a id="def-markedfacets-marked-faceseverydimension-iscontractible"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsContractible`** (line 104). The family `F` is contractible: there are semialgebraic forms `l j`, one vertex flag `v j` of each face, and a continuous semialgebraic basis `R` of `ker σ`, such that the map `B = (B j)` with `M_j = R B_j` is homotopic to one constant in the space `W(a)`, by a semialgebraic homotopy `H`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.IsContractible : {ν J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        (d : ℕ) →
          (J → ℕ) → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)}
    (L : (j : J) → Set (Set (V j))) (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin (a j + 1) → V j) (R : ↑S → Fin d → Fin (d + 1) → ℝ) (B :
    (j : J) → ↑S → Matrix (Fin d) (Fin (a j + 1)) ℝ) (K : (j : J) → Matrix (Fin d) (Fin (a j + 1)) ℝ) (H :
    (j : J) → ↑unitInterval × ↑S → Matrix (Fin d) (Fin (a j + 1)) ℝ),
    (∀ (j : J) (i : Fin (d + 1)), (fun (y : ↑S) ↦ l j y i) ∈ MarkedFacets.Challenge.SemialgebraicFunctions S) ∧
      (∀ (y : ↑S), MarkedFacets.Marked.EveryDimension.ArePositionForms (F y) fun (j : J) ↦ l j y) ∧
        (∀ (j : J), MarkedFacets.Marked.EveryDimension.IsVertexFlag (L j) (v j)) ∧
          (∀ (k : Fin d) (i : Fin (d + 1)),
              (fun (y : ↑S) ↦ R y k i) ∈ MarkedFacets.Challenge.SemialgebraicFunctions S) ∧
            (∀ (y : ↑S), LinearIndependent ℝ (R y)) ∧
              (∀ (y : ↑S) (k : Fin d), (∑ j : J, l j y) ⬝ᵥ R y k = 0) ∧
                (∀ (y : ↑S) (j : J) (n : Fin (a j + 1)),
                    MarkedFacets.Marked.FacesEveryDimension.frame (fun (j : J) ↦ l j y) (F y) v j n =
                      ∑ k : Fin d, B j y k n • R y k) ∧
                  (∀ (j : J) (x : Fin d) (n : Fin (a j + 1)),
                      (fun (z : ↑unitInterval × ↑S) ↦ H j z x n) ∈ MarkedFacets.Challenge.SemialgebraicHomotopies S) ∧
                    (∀ (z : ↑unitInterval × ↑S), MarkedFacets.Marked.FacesEveryDimension.InW fun (j : J) ↦ H j z) ∧
                      (∀ (j : J) (y : ↑S), H j (0, y) = K j) ∧ ∀ (j : J) (y : ↑S), H j (1, y) = B j y
```

Uses: [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies), [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms), [`MarkedFacets.Marked.FacesEveryDimension.InW`](#def-markedfacets-marked-faceseverydimension-inw), [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions), [`MarkedFacets.Marked.FacesEveryDimension.frame`](#def-markedfacets-marked-faceseverydimension-frame), [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag).

### File `MarkedFacets/JointStatement.lean`

<a id="def-markedfacets-marked-everydimension-isfacetlist"></a>
**`MarkedFacets.Marked.EveryDimension.IsFacetList`** (line 36). The list `g` of vectors of `ℝ^(d+1)` has the vertices of a `(d-1)`-polytope with the face list `L`, up to positive factors: it spans a space of dimension `d`; the empty set and each single vector are faces; and `L` is the set of all faces.

```lean
structure MarkedFacets.Marked.EveryDimension.IsFacetList (d : ℕ) {A : Type} (L : Set (Set A))
  (g : A → Fin (d + 1) → ℝ) : Prop
number of parameters: 4
fields:
  MarkedFacets.Marked.EveryDimension.IsFacetList.rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = d
  MarkedFacets.Marked.EveryDimension.IsFacetList.pointed : ∅ ∈ L
  MarkedFacets.Marked.EveryDimension.IsFacetList.vertices : ∀ (v : A), {v} ∈ L
  MarkedFacets.Marked.EveryDimension.IsFacetList.faces : ∀ (Z : Set A),
      Z ∈ L ↔ ∃ (q : Fin (d + 1) → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v
constructor:
  MarkedFacets.Marked.EveryDimension.IsFacetList.mk {d : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin (d + 1) → ℝ}
    (rank : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = d) (pointed : ∅ ∈ L) (vertices : ∀ (v : A), {v} ∈ L)
    (faces : ∀ (Z : Set A), Z ∈ L ↔ ∃ (q : Fin (d + 1) → ℝ), (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v ∉ Z, 0 < q ⬝ᵥ g v) :
    MarkedFacets.Marked.EveryDimension.IsFacetList d L g
```

<a id="def-markedfacets-marked-everydimension-arepositionforms"></a>
**`MarkedFacets.Marked.EveryDimension.ArePositionForms`** (line 44). The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.

```lean
def MarkedFacets.Marked.EveryDimension.ArePositionForms : {J : Type} →
  {V : J → Type} → {d : ℕ} → ((j : J) → V j → Fin (d + 1) → ℝ) → (J → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (F : (j : J) → V j → Fin (d + 1) → ℝ) (l : J → Fin (d + 1) → ℝ) ↦
  (∀ (j : J) (v : V j), l j ⬝ᵥ F j v = 0) ∧ ∀ (i j : J), i ≠ j → ∀ (v : V j), 0 < l i ⬝ᵥ F j v
```

<a id="def-markedfacets-marked-everydimension-issystem"></a>
**`MarkedFacets.Marked.EveryDimension.IsSystem`** (line 48). `F` is a system of facets of `d`-polytopes with the face lists `L j`.

```lean
def MarkedFacets.Marked.EveryDimension.IsSystem : {J : Type} →
  {V : J → Type} → (d : ℕ) → ((j : J) → Set (Set (V j))) → ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (d : ℕ) (L : (j : J) → Set (Set (V j))) (F : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J), MarkedFacets.Marked.EveryDimension.IsFacetList d (L j) (F j)) ∧
    ∃ (l : J → Fin (d + 1) → ℝ), MarkedFacets.Marked.EveryDimension.ArePositionForms F l
```

Uses: [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms), [`MarkedFacets.Marked.EveryDimension.IsFacetList`](#def-markedfacets-marked-everydimension-isfacetlist).

<a id="def-markedfacets-marked-everydimension-isregularfamily"></a>
**`MarkedFacets.Marked.EveryDimension.IsRegularFamily`** (line 51). `F` is a regular family of systems on `S`, with the fixed face lists `L j`.

```lean
def MarkedFacets.Marked.EveryDimension.IsRegularFamily : {ν J : Type} →
  {V : J → Type} →
    (d : ℕ) → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j)))
    (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J) (v : V j) (a : Fin (d + 1)), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) ↦ F y j v a) ∧
    ∀ (y : ↑S), MarkedFacets.Marked.EveryDimension.IsSystem d L (F y)
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Marked.EveryDimension.IsSystem`](#def-markedfacets-marked-everydimension-issystem).

<a id="def-markedfacets-marked-everydimension-isrealized"></a>
**`MarkedFacets.Marked.EveryDimension.IsRealized`** (line 55). The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

```lean
def MarkedFacets.Marked.EveryDimension.IsRealized : {ν J : Type} →
  {V : J → Type} → (d : ℕ) → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U) (ν' : Type) (x : Fintype ν') (S' :
    Set (ν' → ℝ)) (θ : ↑S' ≃ₜ ↑S) (Θ' : MarkedFacets.Challenge.ShapeSpace P ≃ₜ ↑S'),
    MarkedFacets.Challenge.IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), MarkedFacets.Challenge.IsFacet P (Set.range (e j))) ∧
            MarkedFacets.Challenge.IsBasic S' ∧
              MarkedFacets.Challenge.IsRegularMap ⇑θ ∧
                MarkedFacets.Challenge.IsBiregular Θ' ∧
                  ∀ (w : MarkedFacets.Challenge.Realization P),
                    ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
                      ∀ (j : J) (v : V j),
                        0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (θ (Θ' (MarkedFacets.Challenge.classOf w))) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-marked-everydimension-isvertexflag"></a>
**`MarkedFacets.Marked.EveryDimension.IsVertexFlag`** (line 65). `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.

```lean
def MarkedFacets.Marked.EveryDimension.IsVertexFlag : {d : ℕ} → {A : Type} → Set (Set A) → (Fin d → A) → Prop :=
fun {d : ℕ} {A : Type} (L : Set (Set A)) (v : Fin d → A) ↦
  ∃ (φ : Fin d → Set A),
    (∀ (i : Fin d), φ i ∈ L) ∧
      (∀ (i k : Fin d), i < k → φ i ⊂ φ k) ∧
        (∀ (i : Fin d), ↑i + 1 = d → φ i = Set.univ) ∧
          (∀ (i : Fin d), v i ∈ φ i) ∧ ∀ (i k : Fin d), ↑i + 1 = ↑k → v k ∉ φ i
```

<a id="def-markedfacets-marked-everydimension-scale"></a>
**`MarkedFacets.Marked.EveryDimension.scale`** (line 70). The vector `x`, scaled to the value `1` of the form `s`.

```lean
def MarkedFacets.Marked.EveryDimension.scale : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ :=
fun {n : ℕ} (s x : Fin n → ℝ) ↦ (s ⬝ᵥ x)⁻¹ • x
```

<a id="def-markedfacets-marked-everydimension-ischoice"></a>
**`MarkedFacets.Marked.EveryDimension.IsChoice`** (line 73). A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet.

```lean
def MarkedFacets.Marked.EveryDimension.IsChoice : {J : Type} →
  {V : J → Type} →
    {d : ℕ} →
      {S : Type} →
        Set (S → ℝ) →
          ((j : J) → Set (Set (V j))) →
            (S → (j : J) → V j → Fin (d + 1) → ℝ) → (J → S → Fin (d + 1) → ℝ) → ((j : J) → Fin d → V j) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} {S : Type} (C : Set (S → ℝ)) (L : (j : J) → Set (Set (V j)))
    (F : S → (j : J) → V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) ↦
  (∀ (j : J) (i : Fin (d + 1)), (fun (y : S) ↦ l j y i) ∈ C) ∧
    (∀ (y : S), MarkedFacets.Marked.EveryDimension.ArePositionForms (F y) fun (j : J) ↦ l j y) ∧
      ∀ (j : J), MarkedFacets.Marked.EveryDimension.IsVertexFlag (L j) (v j)
```

Uses: [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms), [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag).

<a id="def-markedfacets-marked-everydimension-inw"></a>
**`MarkedFacets.Marked.EveryDimension.InW`** (line 77). The list `B` of `d × d` matrices is in the space `W_m`: the matrices are invertible, the matrix of the first facet `j0` is `1`, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.

```lean
def MarkedFacets.Marked.EveryDimension.InW : {J : Type} →
  {d : ℕ} → [NeZero d] → J → (J → Matrix (Fin d) (Fin d) ℝ) → Prop :=
fun {J : Type} {d : ℕ} [NeZero d] (j0 : J) (B : J → Matrix (Fin d) (Fin d) ℝ) ↦
  (∀ (j : J), (B j).det ≠ 0) ∧
    B j0 = 1 ∧ ∀ (i j : J), i ≠ j → ∀ (t : ℝ), 0 < t → (fun (a : Fin d) ↦ B i a 0) ≠ t • fun (a : Fin d) ↦ B j a 0
```

<a id="def-markedfacets-marked-everydimension-homotopictooneconstant"></a>
**`MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant`** (line 82). The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`.

```lean
def MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant : {J : Type} →
  {d : ℕ} → [NeZero d] → {S : Type} → J → Set (↑unitInterval × S → ℝ) → (J → S → Matrix (Fin d) (Fin d) ℝ) → Prop :=
fun {J : Type} {d : ℕ} [NeZero d] {S : Type} (j0 : J) (C : Set (↑unitInterval × S → ℝ))
    (A : J → S → Matrix (Fin d) (Fin d) ℝ) ↦
  ∃ (K : J → Matrix (Fin d) (Fin d) ℝ) (H : J → ↑unitInterval × S → Matrix (Fin d) (Fin d) ℝ),
    (∀ (j : J) (a b : Fin d), (fun (x : ↑unitInterval × S) ↦ H j x a b) ∈ C) ∧
      (∀ (x : ↑unitInterval × S), MarkedFacets.Marked.EveryDimension.InW j0 fun (j : J) ↦ H j x) ∧
        (∀ (j : J) (y : S), H j (0, y) = K j) ∧ ∀ (j : J) (y : S), H j (1, y) = A j y
```

Uses: [`MarkedFacets.Marked.EveryDimension.InW`](#def-markedfacets-marked-everydimension-inw).

<a id="def-markedfacets-marked-everydimension-facetmean"></a>
**`MarkedFacets.Marked.EveryDimension.facetMean`** (line 89). The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.

```lean
def MarkedFacets.Marked.EveryDimension.facetMean : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {d : ℕ} → (J → Fin (d + 1) → ℝ) → ((j : J) → V j → Fin (d + 1) → ℝ) → J → Fin (d + 1) → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {d : ℕ} (l : J → Fin (d + 1) → ℝ)
    (F : (j : J) → V j → Fin (d + 1) → ℝ) (j : J) ↦
  (↑(Fintype.card (V j)))⁻¹ • ∑ v : V j, MarkedFacets.Marked.EveryDimension.scale (∑ i : J, l i) (F j v)
```

Uses: [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale).

<a id="def-markedfacets-marked-everydimension-centre"></a>
**`MarkedFacets.Marked.EveryDimension.centre`** (line 92). The point `p`: the mean of the points `c j`.

```lean
def MarkedFacets.Marked.EveryDimension.centre : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {d : ℕ} → (J → Fin (d + 1) → ℝ) → ((j : J) → V j → Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {d : ℕ} (l : J → Fin (d + 1) → ℝ)
    (F : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (↑(Fintype.card J))⁻¹ • ∑ j : J, MarkedFacets.Marked.EveryDimension.facetMean l F j
```

Uses: [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean).

<a id="def-markedfacets-marked-everydimension-frame"></a>
**`MarkedFacets.Marked.EveryDimension.frame`** (line 95). The `d` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, where the vectors of the facet are scaled to `σ = 1`.

```lean
def MarkedFacets.Marked.EveryDimension.frame : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {d : ℕ} →
          [NeZero d] →
            (J → Fin (d + 1) → ℝ) →
              ((j : J) → V j → Fin (d + 1) → ℝ) → ((j : J) → Fin d → V j) → J → Fin d → Fin (d + 1) → ℝ :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ)
    (F : (j : J) → V j → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (j : J) (i : Fin d) ↦
  if i = 0 then MarkedFacets.Marked.EveryDimension.facetMean l F j - MarkedFacets.Marked.EveryDimension.centre l F
  else
    MarkedFacets.Marked.EveryDimension.scale (∑ i : J, l i) (F j (v j i)) -
      MarkedFacets.Marked.EveryDimension.scale (∑ i : J, l i) (F j (v j 0))
```

Uses: [`MarkedFacets.Marked.EveryDimension.scale`](#def-markedfacets-marked-everydimension-scale), [`MarkedFacets.Marked.EveryDimension.facetMean`](#def-markedfacets-marked-everydimension-facetmean), [`MarkedFacets.Marked.EveryDimension.centre`](#def-markedfacets-marked-everydimension-centre).

<a id="def-markedfacets-marked-everydimension-isframemap"></a>
**`MarkedFacets.Marked.EveryDimension.IsFrameMap`** (line 99). `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point.

```lean
def MarkedFacets.Marked.EveryDimension.IsFrameMap : {J : Type} →
  {V : J → Type} →
    [Fintype J] →
      [(j : J) → Fintype (V j)] →
        {d : ℕ} →
          [NeZero d] →
            {S : Type} →
              (S → (j : J) → V j → Fin (d + 1) → ℝ) →
                (J → S → Fin (d + 1) → ℝ) → ((j : J) → Fin d → V j) → J → (J → S → Matrix (Fin d) (Fin d) ℝ) → Prop :=
fun {J : Type} {V : J → Type} [Fintype J] [(j : J) → Fintype (V j)] {d : ℕ} [NeZero d] {S : Type}
    (F : S → (j : J) → V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (j0 : J)
    (A : J → S → Matrix (Fin d) (Fin d) ℝ) ↦
  ∀ (y : S) (j : J) (n : Fin d),
    MarkedFacets.Marked.EveryDimension.frame (fun (j : J) ↦ l j y) (F y) v j n =
      ∑ i : Fin d, A j y i n • MarkedFacets.Marked.EveryDimension.frame (fun (j : J) ↦ l j y) (F y) v j0 i
```

Uses: [`MarkedFacets.Marked.EveryDimension.frame`](#def-markedfacets-marked-everydimension-frame).


## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `marked-facets-v1` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| Address | <https://github.com/latitude441/marked-facets-lean> |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**The commit of this release.** A file cannot contain the hash of its own commit. So the hash is not here, and you check it in two steps.

1. Ask git for the commit of the tag. If you have the hash from another source, for example from the author or from an archive copy, compare the two:

```bash
git rev-parse 'marked-facets-v1^{commit}'
```

2. Compare the files with this guide. This guide lies outside the two folders of Lean files, so it can hold their hashes. The command must print exactly the lines below:

```bash
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library MarkedFacets; do echo "$(git rev-parse "marked-facets-v1:$f")  $f"; done
```

```text
4d585ab1977fb6ee4328f34941da1d6e61a34cf6  check.sh
da8b21986a0bfc6ce4bc55c5ec5e8883fbbb674e  lakefile.toml
786b7235f99e858fe8ef77a0d9dc716a89a4b708  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
025f8c81a114877c797666d0bb1a3b6a58e46158  Library
5e214253956adafa301bc5ad92a7f97b40c0a2cd  MarkedFacets
```

If step 2 agrees, the Lean files, the settings and the check script are the ones that this guide describes, whatever the commit is. Run it before you build. Only the commit hash covers this guide, `README.md` and the licences.
If only step 1 fails, the tag was moved or a different revision was cited; `git log --oneline marked-facets-v1` and the changes of this file show what is new. A later revision gets a new tag (`-v2`, `-v3`); a published tag is not moved.

## 5. How to repeat the check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names. The comparison program below also needs Linux and `bwrap` (package `bubblewrap`).

```bash
git clone https://github.com/latitude441/marked-facets-lean
cd marked-facets-lean
git checkout marked-facets-v1
# now compare the hashes of Section 4
lake exe cache get                          # compiled Mathlib
bash check.sh MarkedFacets
```

The last line must be `CHECK PASS: MarkedFacets`. The script builds the paper and its library, lists the axioms of 561 theorems, and compares the list with `MarkedFacets/AXIOMS.txt`.

**What it costs.** We ran `check.sh` on a busy shared Linux machine with 16 processors, from an empty build folder, with the compiled Mathlib in place. It took 11 minutes and 52 seconds of wall time and 115 minutes of processor time, for 975 Lean files. The build folder has 6.9 GB. On top of this: 7.4 GB for the compiled Mathlib and its packages, and 3.1 GB for the Lean toolchain.

**Look at one theorem yourself.** This prints the type, the statement and the axioms from the compiled files:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_A
#print MarkedFacets.Challenge.Theorem_A
#print axioms MarkedFacets.Solution.theorem_A
EOF
lake env lean .lake/look.lean
```

**Optional: compare the solution with the challenge.** `check.sh` does not need this step. The Lean toolchain has a program for this, `lake comparator`. It checks that each main theorem of `Solution.lean` has exactly the statement in
`Challenge.lean`, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export. The first file below states the main theorems again, from `Challenge.lean` only, without a proof.
The `sorry` in it is the place of the proof that the solution must give.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import MarkedFacets.Challenge
theorem MarkedFacets.Solution.theorem_A : MarkedFacets.Challenge.Theorem_A := sorry
theorem MarkedFacets.Solution.theorem_B : MarkedFacets.Challenge.Theorem_B := sorry
theorem MarkedFacets.Solution.corollary_1_1 : MarkedFacets.Challenge.Corollary_1_1 := sorry
theorem MarkedFacets.Solution.theorem_C : MarkedFacets.Challenge.Theorem_C := sorry
theorem MarkedFacets.Solution.corollary_1_2 : MarkedFacets.Challenge.Corollary_1_2 := sorry
theorem MarkedFacets.Solution.corollary_1_3 : MarkedFacets.Challenge.Corollary_1_3 := sorry
theorem MarkedFacets.Solution.corollary_1_4 : MarkedFacets.Challenge.Corollary_1_4 := sorry
theorem MarkedFacets.Solution.theorem_D : MarkedFacets.Challenge.Theorem_D := sorry
theorem MarkedFacets.Solution.theorem_E : MarkedFacets.Challenge.Theorem_E := sorry
theorem MarkedFacets.Solution.theorem_F : MarkedFacets.Challenge.Theorem_F := sorry
theorem MarkedFacets.Solution.theorem_G_a : MarkedFacets.Challenge.Theorem_G_a := sorry
theorem MarkedFacets.Solution.theorem_G_b : MarkedFacets.Challenge.Theorem_G_b := sorry
theorem MarkedFacets.Solution.frameMapsExist : MarkedFacets.Challenge.FrameMapsExist := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "MarkedFacets.Solution",
 "theorem_names": ["MarkedFacets.Solution.theorem_A", "MarkedFacets.Solution.theorem_B", "MarkedFacets.Solution.corollary_1_1", "MarkedFacets.Solution.theorem_C", "MarkedFacets.Solution.corollary_1_2", "MarkedFacets.Solution.corollary_1_3", "MarkedFacets.Solution.corollary_1_4", "MarkedFacets.Solution.theorem_D", "MarkedFacets.Solution.theorem_E", "MarkedFacets.Solution.theorem_F", "MarkedFacets.Solution.theorem_G_a", "MarkedFacets.Solution.theorem_G_b", "MarkedFacets.Solution.frameMapsExist"],
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
THEOREMS="$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' .lake/compare/VerifyChallenge.lean | tr '\n' ' ')"
BIN="$(dirname "$(elan which lean)")"
lake env lean -o .lake/compare/VerifyChallenge.olean .lake/compare/VerifyChallenge.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/compare"
"$BIN/leanexport" VerifyChallenge -- $KERNEL $THEOREMS > .lake/compare/VerifyChallenge.ndjson
"$BIN/leanexport" MarkedFacets.Solution -- $KERNEL $THEOREMS > .lake/compare/Solution.ndjson
unset LEAN_PATH
lake comparator --config .lake/compare/comparator.json --challenge-from-export .lake/compare/VerifyChallenge.ndjson --solution-from-export .lake/compare/Solution.ndjson
```

Our run ended with `Your solution is okay!` for the 13 theorems of `Solution.lean`. In this Lean version `lake comparator` runs on Linux only and needs the program `bwrap` (package `bubblewrap`). Our machine did not have `bwrap`, so we ran it with the option `--inadvisably-no-sandbox`. Lean itself then prints that the run is not trustworthy, because the sandbox protects the verdict against hostile files. Run it with the sandbox, as above. The exported files need 1.2 GB of disk.

**Optional: run the kernel again on the compiled files.**

```bash
lake env bash -c '
  find Library MarkedFacets -name "*.lean" | while read -r f; do [ -d "${f%.lean}" ] || echo "${f%.lean}"; done | tr / . | sort > .lake/modules.txt
  xargs -P 4 -I{} sh -c "leanchecker {} > /dev/null 2>&1 || echo FAIL {}" < .lake/modules.txt
  echo "END: $(wc -l < .lake/modules.txt) modules"'

# the one module that the list leaves out, from a folder of its own
B=Library/ThirdParty/Analysis/Normed/Module/Ball
mkdir -p ".lake/one/$(dirname $B)"; cp .lake/build/lib/lean/$B.* ".lake/one/$(dirname $B)/"
LEAN_PATH="$PWD/.lake/one:$(for p in .lake/packages/*/; do printf '%s:' "$PWD/${p}.lake/build/lib/lean"; done)" leanchecker "$(echo $B | tr / .)" && echo "OK $B"
```

We ran this program on each of the 975 modules of this release, in several groups at the same time; it refused none. As a test we gave it a file with a false theorem that was added without the kernel; it refused that file. The line `END:` must name 974 modules, no line may start with `FAIL`, and the last line must be `OK Library/ThirdParty/Analysis/Normed/Module/Ball`. The list leaves this module out, because `leanchecker` takes with a name also the modules in the folder of the same name (here `Ball/Homeomorph.lean`), and for the two together the program ended with a segmentation fault on our machine. Each of the two alone passes.

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof.

**Who wrote and who compared.** AI systems wrote the formal statements, the formal proofs and the hand proofs in the comments. "Reader verdict" in the Lean files, and "Reader" in `CORRESPONDENCE.md`, mean that another AI system, which had not written the statement, read the Lean statement, and that this reading was compared with the sentence in the file or with the printed text. This is not a check by a person. For the main theorems, please compare Section 1 with the paper yourself.

**What the files record.** For each main theorem `CORRESPONDENCE.md` has the verdict of such a reader. It is "the same statement" for all but these: Theorem E, and the last sentence of Theorem H, say more in Lean than the print, and `theorem_G_a` alone lacks the last sentence of part (a), which is the theorem `compact_exact`. Many lemmas of `Library/` have no sentence of their own and no verdict.

**Published theorems that are assumed.** No main theorem uses them. They are conditions of these entries only:

- Step 8.d, Step 9.f and the sentence after Theorem F on continuous homotopies, when `S` is not compact: Corollary 9.3.7 of Bochnak, Coste and Roy (1998), with their Proposition 5.2.3 (`BCR937`).
- The text of Section 5 on the connected space `M(P)`, in the case `d = 3`: the theorem of Steinitz in the form of Richter-Gebert and Ziegler (1995) (`SteinitzOpenBall`).

**Printed text without a Lean statement.** Each numbered theorem, corollary, proposition, definition and example and each lettered step has an entry, and each of these entries has the status "proved" or "definition". These limits remain:

- *Some connecting sentences have no Lean statement*, for example the remark after Theorem I (for facets it is Theorem H) and the sentences after Corollary 1.6. We do not say that the list of `CLAIMS.tsv` is complete for text without a number.
- *An entry can need all its theorems together.* `CORRESPONDENCE.md` marks a theorem WEAKER if it alone says less than the print, and then names the theorem that has the rest.
- *Another route.* The statement (∗) of Section 10 is proved without a hypothesis on slabs, by another route than the printed one (`MarkedFacets.Remarks.star`). The parts (1) to (4) of the printed proof have their own entries; a few of their sentences occur only inside longer formal proofs. Theorem G does not depend on these entries. The formal proofs of Theorems H and I and of Corollary 1.6 take other routes in places.
- Credits to other papers and the questions of Section 13 are not claims of the paper, so they are not stated.

**Statements that the paper does not print.** Three rows of `CLAIMS.tsv` have the words "not printed in the paper". They are on joint frame maps for lower faces, in the plane, and at a common vertex.

**Names and universes.** In Lean the names of vertices and faces, and the names of the coordinates, are types of the lowest universe (`Type`). Nothing is lost: all these sets are finite, so one can use numbers as names.

**Where Lean and print differ.** The vectors are `(1, x)` in Lean and `(x, 1)` in print. Some library names have the letters of another numbering, for example `theorem_B` for Theorem C. The numbers of this guide, of `CLAIMS.tsv` and of `CORRESPONDENCE.md` are the printed ones.

**Two sets of definitions.** The theorems of Section 1, except the last five, use the definitions of `Challenge.lean`; many entries of `VERIFY-OTHER.md` use those of `Library/`. `Solution.lean` proves each theorem of `Challenge.lean` from the theorem with the definitions of `Library/`, and proves there that the two sets of definitions agree.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
