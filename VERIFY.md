# Verification guide: *Universality for projective realization spaces of polytopes and the joint position of marked facets*

This guide says, for each theorem of the paper that this release has, what Lean has proved and how you can check it yourself. It is for release `marked-facets-v2.4`.
The statements and the axiom lists below were printed by Lean from the compiled files. `CORRESPONDENCE.md` compares each statement with the printed text.
Release `marked-facets-v2.4` has the same theorems as `marked-facets-v2.3`. Its Lean files are converted to the module system of Lean, and four files for a registry are new in the root folder. Section 5 says what was run on the converted files.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems all of this
  is in one file, `MarkedFacets/Challenge.lean`, which imports Mathlib only. Theorems I, J and K and Corollaries 1.6 and 1.7 are not in that file; `AuditExtra/Challenge.lean` states them, with the definitions that they need. The theorems of `MarkedFacets/` and `Library/` that prove them are the last entries of Section 1. Theorem K uses only definitions of `Challenge.lean`. The others also use definitions of `MarkedFacets/CompactExact.lean`, `MarkedFacets/JointFaces.lean`, `MarkedFacets/JointPositionSets.lean`, and, for Theorem J, of `Library/SlackRing/Definitions.lean`, `Library/Restrict/` and `Library/Restriction/Defs.lean`; Section 3 prints them.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of `Challenge.lean` with `Solution.lean`.

| Section | Content |
|---|---|
| 1 | The main theorems (22 Lean theorems for the eleven theorems (A to K) and six corollaries (1.1 to 1.4, 1.6 and 1.7) of the introduction) |
| 2 | The other statements of the paper: in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md) |
| 3 | The definitions that the main theorems use (115); the 1030 other ones are in `VERIFY-OTHER.md` |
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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**Differences from the print.** The print asks in both parts that the `G_j` have dimensions less than `d`. In Lean this condition is in part (i) only, so part (ii) says more than the print. `AuditExtra/TheoremCPrinted.lean` has the theorem with the condition in both parts (`AuditExtra.TheoremC.theorem_C_printed`). The library name is `theorem_B`, from another numbering; it is the printed Theorem C.

### 1.5 Corollary 1.2

**1. Informal statement** (the printed text).

> Let $d\ge4$, let $m\ge0$, and let $S$ be a non-empty basic set. For $1\le j\le m$ let $G_j$ be a polytope of dimension less than $d$, let $\Psi_j\colon\mathcal M(G_j)\to T_j$ be a homeomorphism onto a set in some $\mathbb R^{n_j}$ that is regular in both directions, and let $f_j\colon S\to T_j$ be regular. There are a $d$-polytope $P$ with pairwise disjoint marked faces $e_j$ of the types of $G_j$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with $\Psi_j\circ\mathrm{res}_{e_j}=f_j\circ\Theta$ for all $j$.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**1. Informal statement** (the printed text). This Lean theorem is part (a).

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$.
>
> **(a)** Let $S$ be compact. Then $F$ is realized if and only if its joint frame map is homotopic to one constant. If this holds, it can be realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.
>
> **(b)** Let $F$ be bounded (Definition 11.1). Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts $S$ to a point, every bounded family is realized.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_G_a`, in the file `MarkedFacets/Solution.lean`. The same content with the definitions of `Library/`: `MarkedFacets.theorem_compact`, `MarkedFacets.Marked.compact_exact` (`VERIFY-OTHER.md` uses these definitions).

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
                      (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (↑unitInterval × ↑S)) A) ∧
                        (HomotopicToOneConstant j0 (ContinuousFunctions (↑unitInterval × ↑S)) A →
                          IsRealizedWithoutModel F)) ∧
                  (ContractibleSpace ↑S → IsRealized F)
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The vertices of a facet are given as a list of vectors of `ℝ^5`, up to positive factors. `IsThreePolytope L g`: the list `g` spans a space of dimension 4, each of its vectors is a vertex, and `L` is the list of all its faces. `IsSystem L F`: each `F j` is such a list, and there are linear forms `l_j` with `l_j = 0` on `F j` and `l_j > 0` on every other `F i`; this is (1.3) of the paper. `IsRegularFamily L F`: the systems `F y`, `y ∈ S`, have fixed face lists `L j` and coordinates that are regular on `S`. `IsRealized F` is Definition 1.5: there are a 4-polytope `P`, pairwise disjoint marked facets of `P`, a basic set `S'` with a homeomorphism `θ : S' → S` with regular coordinates, and a homeomorphism `Θ' : M(P) → S'`, regular in both directions. In every realization `w` of `P` one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked facets to positive multiples of the vectors of the system `F y`, `y = θ(Θ'[w])`. `IsRealizedWithoutModel F` is the same with the set `S` itself in the place of `S'`: the homeomorphism goes from `M(P)` to `S` and is regular in both directions. Let `σ` be the sum of the forms `l_j`, and scale all vectors to `σ = 1`. A corner `(a; b, c, d)` of a facet is a vertex `a` with three edges `ab`, `ac`, `ad`, where `ab` is the common edge of two 2-faces, and `ac`, `ad` are their other edges at `a` (`IsCorner`). The frame `M_j` has the four vectors `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsJointFrameMap C L F j0 A`: for some forms with coefficients in the class `C` of functions and some corners, `M_j = M_(j0) A_j` at each point of `S`. `HomotopicToOneConstant j0 C A`: a homotopy with entries in the class `C` starts at one list of matrices, the same for all points of `S`, and ends at `A`. All its matrices are invertible, the matrix of the facet `j0` is `1`, and the first columns of two different matrices are never positive multiples of each other. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsRealizedWithoutModel`](#def-markedfacets-challenge-isrealizedwithoutmodel): `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`.
- [`MarkedFacets.Challenge.HomotopicToOneConstant`](#def-markedfacets-challenge-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.IsRegularFamily`](#def-markedfacets-challenge-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.IsRealized`](#def-markedfacets-challenge-isrealized): **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Challenge.IsJointFrameMap`](#def-markedfacets-challenge-isjointframemap): **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.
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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**Differences from the print.** The last clause, on a contractible `S`, is not in the printed theorem. The last printed sentence of (a) is the clause with `IsRealizedWithoutModel`; releases up to `marked-facets-v2.1` had it only in the theorem `compact_exact`, which has an entry near the end of this section.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

### 1.13 Theorem H

**1. Informal statement** (the printed text). This Lean theorem is the whole theorem: the equivalence, the sentence on every choice, and the sentence on a compact `S`.

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets of $d$-polytopes on $S$. Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of a vertex flag of each facet, its joint frame map $S\to\mathcal W_m$ is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice. If $S$ is compact, continuous forms $\ell_j$ and any homotopy to one constant are enough, and then $F$ is realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.

**2. Lean theorem.** `MarkedFacets.Solution.theorem_H`, in the file `MarkedFacets/Solution.lean`. The first theorem is the first two clauses, and the second one is the clause on a compact `S`. The other three say that for `d = 4` the notions "realized", "regular family of systems" and "realized without a model" are those of Theorems E to G: `MarkedFacets.Marked.EveryDimension.joint_every_dimension`, `MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension`, `MarkedFacets.Marked.EveryDimension.realized_four`, `MarkedFacets.Marked.EveryDimension.family_four`, `MarkedFacets.Marked.CompactEveryDimension.exactly_four` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Solution.theorem_H : MarkedFacets.Challenge.Theorem_H

def MarkedFacets.Challenge.Theorem_H : Prop :=
∀ (d : ℕ) [inst : NeZero d],
  4 ≤ d →
    ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
      IsBasic S →
        S.Nonempty →
          ∀ (J : Type) [inst_2 : Fintype J],
            2 ≤ Fintype.card J →
              ∀ (V : J → Type) [inst_3 : (j : J) → Fintype (V j)] (L : (j : J) → Set (Set (V j)))
                (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ),
                MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F →
                  ∀ (j0 : J),
                    (MarkedFacets.Marked.EveryDimension.IsRealized d F ↔
                        ∃ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (A :
                          J → ↑S → Matrix (Fin d) (Fin d) ℝ),
                          MarkedFacets.Marked.EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v ∧
                            MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A ∧
                              MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S)
                                A) ∧
                      ((∃ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j) (A :
                            J → ↑S → Matrix (Fin d) (Fin d) ℝ),
                            MarkedFacets.Marked.EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v ∧
                              MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A ∧
                                MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S)
                                  A) →
                          ∀ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j)
                            (A : J → ↑S → Matrix (Fin d) (Fin d) ℝ),
                            MarkedFacets.Marked.EveryDimension.IsChoice (SemialgebraicFunctions S) L F l v →
                              MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A →
                                MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0 (SemialgebraicHomotopies S)
                                  A) ∧
                        (IsCompact S →
                          ∀ (l : J → ↑S → Fin (d + 1) → ℝ) (v : (j : J) → Fin d → V j)
                            (A : J → ↑S → Matrix (Fin d) (Fin d) ℝ),
                            MarkedFacets.Marked.EveryDimension.IsChoice (ContinuousFunctions ↑S) L F l v →
                              MarkedFacets.Marked.EveryDimension.IsFrameMap F l v j0 A →
                                (MarkedFacets.Marked.EveryDimension.IsRealized d F ↔
                                    MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
                                      (ContinuousFunctions (↑unitInterval × ↑S)) A) ∧
                                  (MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant j0
                                      (ContinuousFunctions (↑unitInterval × ↑S)) A →
                                    MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized d F))
```

**4. The principal definitions, in words.** `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. The notions are those of Theorems E to G with `ℝ^(d+1)` in the place of `ℝ^5` and `d`-polytopes in the place of 4-polytopes. `IsFacetList d L g`: the list `g` has one vector on each edge of the cone over a `(d-1)`-polytope, and `L` is the list of all its faces. `ArePositionForms F l`: `l j = 0` on the facet `j` and `l j > 0` on the other facets. `IsRegularFamily d L F`: each `F y` is such a system with the fixed face lists `L j`, and the coordinates are regular on `S`. `IsRealized d F` is Definition 1.5 with a `d`-polytope. `IsVertexFlag L v`: vertices `v_0, …, v_(d-1)` of the facet and faces `φ_0 ⊂ … ⊂ φ_(d-1)` of it with `v_i` in `φ_i` and not in `φ_(i-1)`. `IsChoice C L F l v`: forms with coefficients in the class `C`, and one vertex flag for each facet. `frame`: all vectors are scaled to `σ = 1`, where `σ` is the sum of the forms; `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, `c_j` is the mean of the vertices of the facet `j`, and `p` is the mean of the `c_j`. `IsFrameMap F l v j0 A`: `M_j = M_(j0) A_j` at each point of `S`. `InW j0 B`: the list `B` is in the space `W_m`: the matrices are invertible, `B_(j0) = 1`, and the first columns of two different matrices are not positive multiples of each other. `HomotopicToOneConstant j0 C A`: a homotopy in `W_m` with entries in the class `C` starts at one list, the same for all points of `S`, and ends at `A`. `IsExactlyRealized d F` is Definition 1.5 with `S' = S` and `θ = id`, for a `d`-polytope: the homeomorphism goes from `M(P)` to `S` and is regular in both directions. `ContinuousFunctions` and `SemialgebraicFunctions` are the continuous functions and those that also have a semialgebraic graph; `SemialgebraicHomotopies` is the same on `[0,1] × S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.SemialgebraicHomotopies`](#def-markedfacets-challenge-semialgebraichomotopies): The continuous functions on `[0,1] × S` with a semialgebraic graph.
- [`MarkedFacets.Challenge.SemialgebraicFunctions`](#def-markedfacets-challenge-semialgebraicfunctions): The continuous functions on `S` with a semialgebraic graph.
- [`MarkedFacets.Marked.EveryDimension.IsRealized`](#def-markedfacets-marked-everydimension-isrealized): The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.EveryDimension.IsChoice`](#def-markedfacets-marked-everydimension-ischoice): A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet.
- [`MarkedFacets.Marked.EveryDimension.IsFrameMap`](#def-markedfacets-marked-everydimension-isframemap): `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point.
- [`MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant`](#def-markedfacets-marked-everydimension-homotopictooneconstant): The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`.
- [`MarkedFacets.Challenge.ContinuousFunctions`](#def-markedfacets-challenge-continuousfunctions): The continuous functions.
- [`MarkedFacets.Marked.EveryDimension.IsRegularFamily`](#def-markedfacets-marked-everydimension-isregularfamily): `F` is a regular family of systems on `S`, with the fixed face lists `L j`.
- [`MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized`](#def-markedfacets-marked-compacteverydimension-isexactlyrealized): `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes.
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
'MarkedFacets.Solution.theorem_H' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero d` (instance)
  - `4 ≤ d`
  - `MarkedFacets.Challenge.IsBasic S`
  - `S.Nonempty`
  - `2 ≤ Fintype.card J`
  - `MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F`

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.Solution
#check @MarkedFacets.Solution.theorem_H
#print MarkedFacets.Challenge.Theorem_H
#print axioms MarkedFacets.Solution.theorem_H
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/JointEveryDimension.lean`. It compares the definitions with those of the library theorems `PT4.De.theoremA` and `PT4.De.theoremAEvery`; their hand proofs are in the first comments of the files of `Library/MarkedFacesEveryDim/` (the last one is `Main.lean`), `Library/MarkedFacetsExact/` and `Library/CutLemma/`. For the clause on a compact `S`: in words in the first comment of `MarkedFacets/CompactExactEveryDimension.lean`, for the theorem `compact_every_dimension`.

**Differences from the print.** The facet `j0` of reference can be any facet. `NeZero d` says `d ≠ 0`; it follows from `d ≥ 4`. For a compact `S` Lean says more than the print: it has each choice of continuous forms and of vertex flags, and also the converse. The formal proof takes another route than Section 12 in places; the lettered steps 12.a to 12.p have their own entries in `VERIFY-OTHER.md`, and so has the deduction of Theorems E, F and G.

### 1.14 The frame maps exist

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

### 1.15 Theorem G, last sentence of (a)

**1. Informal statement** (the printed text). This Lean theorem is the last sentence of part (a). `theorem_G_a` above has it too, and its proof uses this theorem.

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**Differences from the print.** The notions `IsRegularFamily` and `IsRealized` are those of `Challenge.lean`. `IsExactlyRealized` is defined in `MarkedFacets/CompactExact.lean`, with the same text as `IsRealizedWithoutModel` in `Challenge.lean`.

### 1.16 Theorem I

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**Differences from the print.** The bound `a_j < d` is not written as a hypothesis: it follows from `m ≥ 2` and the forms. "Only if" is the printed walk. "If" differs from the print: the paper replaces the new vectors by regular ones and uses Theorem H, and Lean keeps them semialgebraic and makes the vertices regular at the end. The remark that for facets this is Theorem H has no Lean statement. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_I`), and the comparison of Section 5 covers that statement. Its definitions are in `MarkedFacets/JointFaces.lean` and at the end of `Challenge.lean`.

### 1.17 Theorem J

**1. Informal statement** (the printed text).

Printed text (the definitions before the theorem, and the theorem):

> Let $P$ be a $d$-polytope. By Section 3 the points of $\mathcal M(P)$ correspond to the *normalized slack matrices* of $P$. These are the real matrices with a row for each vertex and a column for each facet that have the entry $0$ if the vertex lies on the facet and a positive entry otherwise, that have the entry $1$ at certain fixed places, and whose minors of size $d+2$ are all $0$. The fixed places are the edges of a spanning forest of the graph that joins each vertex to the facets on which it does not lie. We take the ring of the polynomials with rational coefficients in the entries of such a matrix, modulo these equations. Let $A_P$ be the ring that we get from it when all elements without a zero on $\mathcal M(P)$ are inverted. Another spanning forest gives an isomorphic ring (Section A.10).
>
> In the same way, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ with a non-empty set $S\subseteq\mathbb R^n$ of real zeros, and let $B_I$ be the ring $\mathbb Q[y_1,\dots,y_n]/I$ with all elements without a zero on $S$ inverted.
>
> Let $d\ge4$, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ whose set $S$ of real zeros is not empty, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices and an isomorphism of $\mathbb Q$-algebras $A_P\cong B_I$ that induces a homeomorphism $\mathcal M(P)\to S$, regular in both directions.

**2. Lean theorem.** `PT4.SlackRing.theorem_J`, in the file `Library/SlackRing/EveryDimension.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem PT4.SlackRing.theorem_J {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
  (hI : ∃ (y : Fin n → ℝ), ∀ f ∈ I, (MvPolynomial.aeval y) f = 0) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        ∀ (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
          PT4.GConv.SpanForest T (PT4.GConv.graph v) →
            ∃ (φ : PT4.SlackRing.AP v T ≃ₐ[ℚ] PT4.SlackRing.BI I) (Θ :
              ↑(PT4.GConv.NF v T) ≃ₜ ↑{y : Fin n → ℝ | ∀ f ∈ I, (MvPolynomial.aeval y) f = 0}),
              (∀ (c : ↑(PT4.GConv.NF v T)) (p : PT4.SlackRing.CP v T →ₐ[ℚ] ℝ) (hp : p ∈ PT4.SlackRing.MP v T)
                  (q : MvPolynomial (Fin n) ℚ ⧸ I →ₐ[ℚ] ℝ),
                  (∀ (s : V × PT4.GConv.Fac v), p ((PT4.SlackRing.mk v T) (MvPolynomial.X s)) = ↑c s) →
                    (∀ (j : Fin n), q ((Ideal.Quotient.mk I) (MvPolynomial.X j)) = ↑(Θ c) j) →
                      ∀ (r : PT4.SlackRing.AP v T),
                        (PT4.SlackRing.atPt Set.univ q (Set.mem_univ q)) (φ r) =
                          (PT4.SlackRing.atPt (PT4.SlackRing.MP v T) p hp) r) ∧
                (∀ (j : Fin n),
                    PT4.G.Reg Subtype.val fun (c : { x_1 : V × PT4.GConv.Fac v → ℝ // x_1 ∈ PT4.GConv.NF v T }) ↦
                      ↑(Θ c) j) ∧
                  ∀ (s : V × PT4.GConv.Fac v),
                    PT4.G.Reg Subtype.val
                      fun (y : { x : Fin n → ℝ // x ∈ {y : Fin n → ℝ | ∀ f ∈ I, (MvPolynomial.aeval y) f = 0} }) ↦
                      ↑(Θ.symm y) s
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices (`PU6.IsPolytope`, with the same text as `IsPolytope` in `Challenge.lean`). `Fac v` is the type of its facets, and `graph v` joins a vertex to each facet on which it does not lie. `SpanForest T G`: `T` is a spanning forest of `G`. `NF v T` is the set of the normalized slack matrices: 0 at the incidences, positive elsewhere, 1 at the edges of `T`, and of rank at most `d + 1`. `CP v T` is the ring of the polynomials with rational coefficients in the entries, modulo "0 at the incidences", "1 at the edges of `T`" and all minors of size `d + 2`; `mk v T` takes a polynomial to its class. `MP v T` is the set of the homomorphisms `CP v T → ℝ` with positive values at the other entries, that is, of the points of `M(P)`. `At S` is a ring with all elements inverted that have no zero on the set `S` of real points, and `atPt S p hp` is the value at the point `p`. `AP v T` is `A_P`, and `BI I` is `B_I`. `Reg co f` says that `f` is one quotient of two polynomials with rational coefficients in the coordinates `co`, with a denominator that has no zero. 

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs): The equations of the normalized slack matrices: 0 at the incidences, 1 on the forest, all minors of size d + 2.
- [`PT4.GConv.graph`](#def-pt4-gconv-graph): The graph of the places that are not 0: vertex i and facet Z are joined when i is not on Z.
- [`PT4.SlackRing.atPt`](#def-pt4-slackring-atpt): The point p of S as a homomorphism of the localized ring.
- [`PT4.GConv.Fac`](#def-pt4-gconv-fac): The facets of the polytope v (maximal proper faces).
- [`PT4.SlackRing.BI`](#def-pt4-slackring-bi): The ring B_I of Theorem J for an ideal I: the polynomials modulo I, with all elements inverted that have no zero on the real zeros of I.
- [`PT4.GConv.NF`](#def-pt4-gconv-nf): The set of the normal forms: the zero pattern, positive elsewhere, rank at most d + 1, and 1 on the forest T.
- [`PT4.SlackRing.MP`](#def-pt4-slackring-mp): M(P): the real points of C_P with all entries off the incidences positive.
- [`PT4.SlackRing.CP`](#def-pt4-slackring-cp): C_P.
- [`PT4.SlackRing.AP`](#def-pt4-slackring-ap): A_P: C_P with all elements inverted that have no zero on M(P).
- [`PT4.SlackRing.At`](#def-pt4-slackring-at): C with all elements inverted that have no zero on S.
- [`PT4.GConv.SpanForest`](#def-pt4-gconv-spanforest): T is a spanning forest of G.
- [`PT4.G.Reg`](#def-pt4-g-reg): f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero.
- [`PT4.SlackRing.NoZero`](#def-pt4-slackring-nozero): The elements without a zero on S.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PT4.SlackRing.mk`](#def-pt4-slackring-mk): The class of a polynomial in C_P.
- [`PT4Fin.IsFacet`](#def-pt4fin-isfacet): `Z` is the vertex set of a facet: a maximal proper face.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PT4.GConv.instFintypeFacOfFinite`](#def-pt4-gconv-instfintypefacoffinite): An instance: this set is finite, as Lean needs it for sums and for the number of its elements.
- [`PT4.GConv.Pos`](#def-pt4-gconv-pos): The pattern: 0 at the incidences, positive elsewhere.

**5. Output of `#print axioms`:**

```text
'PT4.SlackRing.theorem_J' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `∃ (y : Fin n → ℝ), ∀ f ∈ I, (MvPolynomial.aeval y) f = 0` (named `hI`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import Library.SlackRing.EveryDimension
#check @PT4.SlackRing.theorem_J
#print axioms PT4.SlackRing.theorem_J
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/SlackRing/EveryDimension.lean`; the step from a polytope to its pyramid is in `Library/SlackRing/PyramidRing.lean`, and the case `d = 4` in `Library/PrintedRing/TheoremJ.lean`. The files that these files import have the hand proofs of the steps. They use the files of `Library/LocalStructure/`, which come from the formal proof of the author's paper on projectively unique polytopes.

**Differences from the print.** Lean says more than the print: the isomorphism exists for each spanning forest. `forest_ex` (in the entry of Theorem J in `CORRESPONDENCE.md`) says that there is one. The first clause after `φ` and `Θ` says that `φ` induces `Θ`, and the last two clauses say that `Θ` is regular in both directions. The set `M(P)` is `NF v T`; `slack_homeo` in `MarkedFacets/SlackShapeSpace.lean` is the homeomorphism from the shape space to it, and the next entry is the theorem for the shape space itself. The step from `d` to `d + 1` is the printed one, by pyramids. For `d = 4` (`PT4.PrintedJ.printed_ring`) the formal proof is that of Section A.10, with the facts (R1) and (R2) (`PT4.PrintedJ.r1`, `PT4.PrintedJ.r2`) and the base host of Section A.3; the half width `H` of its empty window is 9. One difference is left: the facts on the real polytope (that it is a polytope, its facets, and all its realizations) are the theorems of the author's paper on projectively unique polytopes for such polytopes (`PT4.Cls.poly_c`, `PT4.Eng.engine_Qc`), and the print uses Steps A.c and A.i. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_J`), and the comparison of Section 5 covers that statement. Its definitions are in `Library/SlackRing/Definitions.lean`, `Library/Restrict/` and `Library/Restriction/Defs.lean`.

### 1.18 Theorem J, for the shape space

**1. Informal statement** (the printed text). This Lean theorem is the same with the space of the projective classes of the realizations in the place of the set of the normalized slack matrices.

Printed text (the definitions before the theorem, and the theorem):

> Let $P$ be a $d$-polytope. By Section 3 the points of $\mathcal M(P)$ correspond to the *normalized slack matrices* of $P$. These are the real matrices with a row for each vertex and a column for each facet that have the entry $0$ if the vertex lies on the facet and a positive entry otherwise, that have the entry $1$ at certain fixed places, and whose minors of size $d+2$ are all $0$. The fixed places are the edges of a spanning forest of the graph that joins each vertex to the facets on which it does not lie. We take the ring of the polynomials with rational coefficients in the entries of such a matrix, modulo these equations. Let $A_P$ be the ring that we get from it when all elements without a zero on $\mathcal M(P)$ are inverted. Another spanning forest gives an isomorphic ring (Section A.10).
>
> In the same way, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ with a non-empty set $S\subseteq\mathbb R^n$ of real zeros, and let $B_I$ be the ring $\mathbb Q[y_1,\dots,y_n]/I$ with all elements without a zero on $S$ inverted.
>
> Let $d\ge4$, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ whose set $S$ of real zeros is not empty, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices and an isomorphism of $\mathbb Q$-algebras $A_P\cong B_I$ that induces a homeomorphism $\mathcal M(P)\to S$, regular in both directions.

**2. Lean theorem.** `PT4.SlackRing.theorem_J_shape`, in the file `Library/SlackRing/EveryDimension.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem PT4.SlackRing.theorem_J_shape {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
  (hI : ∃ (y : Fin n → ℝ), ∀ f ∈ I, (MvPolynomial.aeval y) f = 0) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        ∀ (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)),
          PT4.GConv.SpanForest T (PT4.GConv.graph v) →
            ∃ (φ : PT4.SlackRing.AP v T ≃ₐ[ℚ] PT4.SlackRing.BI I) (Θ :
              PT4.G.Cls v ≃ₜ ↑{y : Fin n → ℝ | ∀ f ∈ I, (MvPolynomial.aeval y) f = 0}),
              (∀ (w : PT4.G.Real v) (c : ↑(PT4.GConv.NF v T)),
                  PT4.GConv.IsSlack ↑w ↑c →
                    ∀ (p : PT4.SlackRing.CP v T →ₐ[ℚ] ℝ) (hp : p ∈ PT4.SlackRing.MP v T)
                      (q : MvPolynomial (Fin n) ℚ ⧸ I →ₐ[ℚ] ℝ),
                      (∀ (s : V × PT4.GConv.Fac v), p ((PT4.SlackRing.mk v T) (MvPolynomial.X s)) = ↑c s) →
                        (∀ (j : Fin n), q ((Ideal.Quotient.mk I) (MvPolynomial.X j)) = ↑(Θ (PT4.G.cl w)) j) →
                          ∀ (r : PT4.SlackRing.AP v T),
                            (PT4.SlackRing.atPt Set.univ q (Set.mem_univ q)) (φ r) =
                              (PT4.SlackRing.atPt (PT4.SlackRing.MP v T) p hp) r) ∧
                PT4.G.Biregular Θ.toEquiv
```

**4. The principal definitions, in words.** The words of the entry before, and: `PT4.G.Real v` is the space of the realizations of `v`, `PT4.G.Cls v` is the space of their projective classes with the quotient topology, that is, the shape space, and `PT4.G.cl w` is the class of `w`. `IsSlack w M`: `M` is a slack matrix of `w`, that is, `M(i, Z) = k_i a_Z(1, w_i)` with factors `k_i > 0` and linear forms `a_Z`. `PT4.G.Biregular Θ`: the coordinates of `Θ [w]` are regular functions of the coordinates of `w`, and some choice of one realization in each class has coordinates that are regular on `S`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs): The equations of the normalized slack matrices: 0 at the incidences, 1 on the forest, all minors of size d + 2.
- [`PT4.GConv.graph`](#def-pt4-gconv-graph): The graph of the places that are not 0: vertex i and facet Z are joined when i is not on Z.
- [`PT4.SlackRing.atPt`](#def-pt4-slackring-atpt): The point p of S as a homomorphism of the localized ring.
- [`PT4.GConv.Fac`](#def-pt4-gconv-fac): The facets of the polytope v (maximal proper faces).
- [`PT4.SlackRing.BI`](#def-pt4-slackring-bi): The ring B_I of Theorem J for an ideal I: the polynomials modulo I, with all elements inverted that have no zero on the real zeros of I.
- [`PT4.GConv.NF`](#def-pt4-gconv-nf): The set of the normal forms: the zero pattern, positive elsewhere, rank at most d + 1, and 1 on the forest T.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PT4.G.Real`](#def-pt4-g-real): The realizations, with the names V, of the type of v.
- [`PT4.SlackRing.MP`](#def-pt4-slackring-mp): M(P): the real points of C_P with all entries off the incidences positive.
- [`PT4.SlackRing.CP`](#def-pt4-slackring-cp): C_P.
- [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls): The topology of the space of the classes with names: the quotient topology.
- [`PT4.SlackRing.AP`](#def-pt4-slackring-ap): A_P: C_P with all elements inverted that have no zero on M(P).
- [`PT4.GConv.IsSlack`](#def-pt4-gconv-isslack): M is a slack matrix of w: the row i is a positive multiple of the values of affine forms a Z (one for each facet) at the vertex w i.
- [`PT4.SlackRing.At`](#def-pt4-slackring-at): C with all elements inverted that have no zero on S.
- [`PT4.G.Biregular`](#def-pt4-g-biregular): The bijection is regular over ℚ in both directions: the point Θ(class of w) is regular in the coordinates of w, and there is a section y ↦ W y (a realization in the class of y) whose coordinates are regular on S.
- [`PT4.GConv.SpanForest`](#def-pt4-gconv-spanforest): T is a spanning forest of G.
- [`PT4.G.Cls`](#def-pt4-g-cls): M(v): the space of the projective classes with names, with the quotient topology.
- [`PT4.G.cl`](#def-pt4-g-cl): The class of a realization.
- [`PT4.SlackRing.NoZero`](#def-pt4-slackring-nozero): The elements without a zero on S.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PT4.SlackRing.mk`](#def-pt4-slackring-mk): The class of a polynomial in C_P.
- [`PT4Fin.IsFacet`](#def-pt4fin-isfacet): `Z` is the vertex set of a facet: a maximal proper face.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PT4.GConv.instFintypeFacOfFinite`](#def-pt4-gconv-instfintypefacoffinite): An instance: this set is finite, as Lean needs it for sums and for the number of its elements.
- [`PT4.GConv.Pos`](#def-pt4-gconv-pos): The pattern: 0 at the incidences, positive elsewhere.
- [`PT4.G.setoid`](#def-pt4-g-setoid): Projectively equivalent with names.
- [`PT4.G.instTopologicalSpaceReal`](#def-pt4-g-insttopologicalspacereal): The topology of the space of the realizations: the subspace topology of the lists of points.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PT4Fin.Eh`](#def-pt4fin-eh): The space `ℝ × ℝ^d`, in which the point `x` of `ℝ^d` is the vector `(1, x)`.
- [`PT4.G.Reg`](#def-pt4-g-reg): f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero.
- [`PT4.G.coord`](#def-pt4-g-coord): The coordinates of a realization in one list.

**5. Output of `#print axioms`:**

```text
'PT4.SlackRing.theorem_J_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `∃ (y : Fin n → ℝ), ∀ f ∈ I, (MvPolynomial.aeval y) f = 0` (named `hI`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import Library.SlackRing.EveryDimension
#check @PT4.SlackRing.theorem_J_shape
#print axioms PT4.SlackRing.theorem_J_shape
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `Library/SlackRing/EveryDimension.lean`, part (3).

**Differences from the print.** This theorem and the one before each give their own polytope `P`; no theorem says that it is the same one. The print needs only one of the two. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_J`), and the comparison of Section 5 covers that statement.

### 1.19 Theorem K

**1. Informal statement** (the printed text).

> Let $j<d$ and $d\ge4$, let $G$ be a $j$-polytope, let $S$ be a non-empty basic set, and let $F_y$, $y\in S$, be realizations of $G$ whose coordinates are regular on $S$. There is a number $n_0$, which depends only on $d$, $G$, $S$ and the family $F_y$, with the following property. For every integer $n\ge n_0$ there are a $d$-polytope $P$ with exactly $n$ vertices, a list $e$ of vertices of $P$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the two properties at the end of Theorem A(i), on the marked face and on subfields.

**2. Lean theorem.** `MarkedFacets.VertexCounts.every_large_number`, in the file `MarkedFacets/VertexCounts.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.VertexCounts.every_large_number {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) {I : Type} [Finite I]
  {G : I → Fin j → ℝ} (hG : MarkedFacets.Challenge.IsPolytope G) {ν : Type} [Finite ν] {S : Set (ν → ℝ)}
  (F : ↑S → MarkedFacets.Challenge.Realization G) (hS : MarkedFacets.Challenge.IsBasic S) (hne : S.Nonempty)
  (hF : ∀ (i : I) (a : Fin j), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) ↦ ↑(F y) i a) :
  ∃ (n₀ : ℕ),
    ∀ (n : ℕ),
      n₀ ≤ n →
        ∃ (V : Type) (x : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : MarkedFacets.Challenge.ShapeSpace P ≃ₜ ↑S),
          Fintype.card V = n ∧ MarkedFacets.Challenge.IsPolytope P ∧ MarkedFacets.Challenge.PrescribesFace F P e Θ
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `Realization v` is the space of all `d`-polytopes in `ℝ^d` with the names and the faces of `v`. Two realizations are equivalent if a linear bijection of `ℝ × ℝ^d` takes each `(1, w_i)` to a positive multiple of `(1, w'_i)`; this is a projective map that is defined on the whole polytope and keeps the names (`IsProjIso`). `ShapeSpace v` is `M(v)`: the set of the classes, with the quotient topology. `classOf w` is the class of `w`. `IsFaceWithShape G w e`: `e` lists the vertices of one face of `w`, each once, and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_(e i))`. So the face is projectively equivalent to `G`, vertex by vertex. `IsBasic S`: `S` is the set of all points of `ℝ^n` that solve finitely many equations `f = 0` and inequalities `f > 0`, where the `f` are polynomials with rational coefficients. `IsRegularOn S f`: `f` is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `S`. `IsBiregular Θ`, for a homeomorphism `Θ : M(v) → S`: the coordinates of `Θ [w]` are regular functions of the coordinates of the realization `w`, and some choice of one realization in each class has coordinates that are regular on `S`. `IsOver c L`: some realization in the class `c` has all coordinates in the field `L`. `PrescribesFace F P e Θ` has the properties of Theorem A (i): `Θ` is regular in both directions, it keeps subfields, and in every realization `w` of `P` the list `e` is a face with the shape of `F y`, `y = Θ [w]`. `Fintype.card V` is the number of the vertices of `P`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon): A function on a set `S` of points of `ℝ^ν` is regular.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic): `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.
- [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace): The topology of the shape space: the quotient topology.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.PrescribesFace`](#def-markedfacets-challenge-prescribesface): `Θ` is a homeomorphism, regular in both directions, from the shape space of `v` onto `S`; a class is over a subfield `L` of `ℝ` if and only if its point has all coordinates in `L`; and in every realization `w` of `v` the list `e` is a face with the shape `F y`, `y = Θ [w]`.
- [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace): The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.
- [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular): The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Challenge.instTopologicalSpaceRealization`](#def-markedfacets-challenge-insttopologicalspacerealization): The topology of the space of realizations: the one from the coordinates of the vertices.
- [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`MarkedFacets.Challenge.IsOver`](#def-markedfacets-challenge-isover): The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`.
- [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular): The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.
- [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof): The class of a realization.
- [`MarkedFacets.Challenge.IsFaceWithShape`](#def-markedfacets-challenge-isfacewithshape): `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.VertexCounts.every_large_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `j < d` (named `hj`)
  - `4 ≤ d` (named `hd`)
  - `Finite I` (instance)
  - `MarkedFacets.Challenge.IsPolytope G` (named `hG`)
  - `Finite ν` (instance)
  - `MarkedFacets.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hne`)
  - `∀ (i : I) (a : Fin j), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) ↦ ↑(F y) i a` (named `hF`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.VertexCounts
#check @MarkedFacets.VertexCounts.every_large_number
#print axioms MarkedFacets.VertexCounts.every_large_number
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/VertexCounts.lean`; the files of `MarkedFacets/VertexCountSteps/` have the hand proofs of the steps.

**Differences from the print.** The number `n₀` comes after `d`, `G`, `S` and the family and before `n`. Lean gives no explicit `n₀`, and the paper gives none. The formula (A.11) for the number of the vertices of a host, and the sum over the hosts in Section 5, have no formal statement; they are steps inside the formal proof. This theorem uses the definitions of `Challenge.lean`. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_K`), and the comparison of Section 5 covers that statement.

### 1.20 Corollary 1.6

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

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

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

**Differences from the print.** The proof is the printed one, with one difference: the paper sums the forms over all vertex flags, and Lean over one flag for each vertex. The sentences after the corollary have no Lean statement. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_1_6`), and the comparison of Section 5 covers that statement.

### 1.21 Corollary 1.7

**1. Informal statement** (the printed text). This Lean theorem is the equivalence. The last sentence, on condition (4), is the next entry.

> The next corollary is the analogue of Corollary 1.4 for the joint position. Let $d\ge4$ and $m\ge2$, and let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$. We look at lists $F=(F_1,\dots,F_m)$, where $F_j$ has one vector of $\mathbb R^{d+1}$ for each vertex of $G_j$. Let $w$ be a $d$-polytope with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$. Its marked faces are *in the position* $F$ if one linear bijection of $\mathbb R^{d+1}$ takes all vectors $(a,1)$, for the vertices $a$ of the marked faces, to positive multiples of the corresponding vectors of $F$. For two marked facets $F_i$, $F_j$ with vertex flags $v_0,\dots,v_{d-1}$ and $v'_0,\dots,v'_{d-1}$ the *relative orientation* is the sign of \[ \det\bigl(F_j(v'_0),F_i(v_0),\dots,F_i(v_{d-1})\bigr)\cdot\det\bigl(F_i(v_0),F_j(v'_0),\dots,F_j(v'_{d-1})\bigr). \]

> Let $d\ge4$ and $m\ge2$, let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$, and let $Z$ be a set of lists $F=(F_1,\dots,F_m)$ as above. There is a $d$-polytope $P$ with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$ such that $Z$ is exactly the set of the positions of the marked faces in all realizations of $P$, if and only if
>
> (1) $Z$ is not empty, and with $F$ it contains each list to which one linear bijection takes $F$, up to positive factors;
>
> (2) each $F$ in $Z$ is the position of marked faces of these types in some $d$-polytope;
>
> (3) $Z$ is a finite union of sets given by polynomial equations and strict inequalities with rational coefficients;
>
> (4) any two marked facets have, for the same vertex flags, the same relative orientation in all members of $Z$.
>
> For $d=4$ and two tetrahedra condition (4) cannot be left out.

**2. Lean theorem.** `MarkedFacets.Marked.JointPositions.sets_of_joint_positions`, in the file `MarkedFacets/JointPositionSets.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.JointPositions.sets_of_joint_positions {J : Type} [Fintype J] {V : J → Type}
  [(j : J) → Fintype (V j)] (d : ℕ) [NeZero d] (hd : 4 ≤ d) (J2 : 2 ≤ Fintype.card J) {r : J → ℕ}
  (_hr : ∀ (j : J), r j < d) {G : (j : J) → V j → Fin (r j) → ℝ}
  (_hG : ∀ (j : J), MarkedFacets.Challenge.IsPolytope (G j)) (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) :
  MarkedFacets.Marked.JointPositions.IsSetOfPositions G Z ↔
    MarkedFacets.Marked.JointPositions.IsClosedUnderBijections Z ∧
      MarkedFacets.Marked.JointPositions.EachIsAPosition G Z ∧
        MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic Z ∧
          MarkedFacets.Marked.JointPositions.HasOneOrientation G Z
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `G j`, `j ∈ J`, are the polytopes that give the types; `r j` is the dimension of `G j`. `HasMarkedFaces G P e`: `P` is a `d`-polytope, and `e j` names the vertices of its marked face `j` by those of `G j`; the marked faces have no common vertex, and `e j` takes the faces of `G j` to the faces of the marked face. `InPosition F w e`: one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked faces of `w` to positive multiples of the vectors of `F`. `IsSetOfPositions G Z`: for one polytope `P` with such marked faces, `Z` is the set of all `F` such that the marked faces of some realization of `P` are in the position `F`. (1) is `IsClosedUnderBijections Z`, (2) is `EachIsAPosition G Z`, (3) is `IsRationallySemialgebraic Z`, and (4) is `HasOneOrientation G Z`. `relativeOrientation F i j v v'`: the sign of the printed product of two determinants. `IsVertexFlag` is the vertex flag of Theorem H, and `SameJointClass` is that of Theorem I.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Marked.JointPositions.IsSetOfPositions`](#def-markedfacets-marked-jointpositions-issetofpositions): There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all realizations of `P`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Marked.JointPositions.EachIsAPosition`](#def-markedfacets-marked-jointpositions-eachisaposition): (2) Each `F` in `Z` is the position of marked faces of the types of the `G j` in some `d`-polytope, which can depend on `F`.
- [`MarkedFacets.Marked.JointPositions.IsClosedUnderBijections`](#def-markedfacets-marked-jointpositions-isclosedunderbijections): (1) `Z` is not empty, and with `F` it contains each list to which one linear bijection takes `F`, up to positive factors.
- [`MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic`](#def-markedfacets-marked-jointpositions-isrationallysemialgebraic): (3) `Z` is semialgebraic over the rational numbers.
- [`MarkedFacets.Marked.JointPositions.HasOneOrientation`](#def-markedfacets-marked-jointpositions-hasoneorientation): (4) Any two marked facets have, for the same vertex flags, the same relative orientation in all members of `Z`.
- [`MarkedFacets.Marked.JointPositions.InPosition`](#def-markedfacets-marked-jointpositions-inposition): The marked faces `e j` of `w` are in the position `F`: one linear bijection takes the vectors `(1, w (e j v))` of all marked faces to positive multiples of the vectors `F j v`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Marked.JointPositions.HasMarkedFaces`](#def-markedfacets-marked-jointpositions-hasmarkedfaces): `P` is a `d`-polytope with pairwise disjoint marked faces of the types of the polytopes `G j`.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`](#def-markedfacets-marked-faceseverydimension-samejointclass): `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`.
- [`MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat`](#def-markedfacets-marked-jointpositions-issemialgebraicoverrat): `S` is a finite union of sets, each given by finitely many equations `p = 0` and finitely many strict inequalities `p > 0`, where the `p` are polynomials with rational coefficients.
- [`MarkedFacets.Marked.JointPositions.relativeOrientation`](#def-markedfacets-marked-jointpositions-relativeorientation): The relative orientation of the marked facets `i` and `j` in the position `F`, for the vertex flags `v` and `v'`: the sign of `det (F j (v' 0), F i (v 0), …, F i (v (d-1))) * det (F i (v 0), F j (v' 0), …, F j (v' (d-1)))`.
- [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag): `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.JointPositions.sets_of_joint_positions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero d` (instance)
  - `4 ≤ d` (named `hd`)
  - `2 ≤ Fintype.card J` (named `J2`)
  - `∀ (j : J), r j < d` (named `_hr`)
  - `∀ (j : J), MarkedFacets.Challenge.IsPolytope (G j)` (named `_hG`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.JointPositionSets
#check @MarkedFacets.Marked.JointPositions.sets_of_joint_positions
#print axioms MarkedFacets.Marked.JointPositions.sets_of_joint_positions
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/JointPositionSets.lean`, in full, with the comparison of its notions with those of the theorem `PT4.Jp.J7` (`MarkedFacets/JointPositionSteps/Main.lean`). The files of `MarkedFacets/JointPositionSteps/` have the hand proofs of the lemmas.

**Differences from the print.** The hypotheses that `G j` is a polytope of dimension less than `d` are in the Lean theorem, but its proof does not use them. In (2) the polytope can be another one for each `F`. The formal proof takes another route in places: it proves (4) with the homotopy of Theorem I, and the paper uses the flags of the face lattice. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_1_7`), and the comparison of Section 5 covers that statement.

### 1.22 Corollary 1.7, last sentence

**1. Informal statement** (the printed text). This Lean theorem is the last sentence: for `d = 4` and two tetrahedra condition (4) cannot be left out.

> The next corollary is the analogue of Corollary 1.4 for the joint position. Let $d\ge4$ and $m\ge2$, and let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$. We look at lists $F=(F_1,\dots,F_m)$, where $F_j$ has one vector of $\mathbb R^{d+1}$ for each vertex of $G_j$. Let $w$ be a $d$-polytope with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$. Its marked faces are *in the position* $F$ if one linear bijection of $\mathbb R^{d+1}$ takes all vectors $(a,1)$, for the vertices $a$ of the marked faces, to positive multiples of the corresponding vectors of $F$. For two marked facets $F_i$, $F_j$ with vertex flags $v_0,\dots,v_{d-1}$ and $v'_0,\dots,v'_{d-1}$ the *relative orientation* is the sign of \[ \det\bigl(F_j(v'_0),F_i(v_0),\dots,F_i(v_{d-1})\bigr)\cdot\det\bigl(F_i(v_0),F_j(v'_0),\dots,F_j(v'_{d-1})\bigr). \]

> Let $d\ge4$ and $m\ge2$, let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$, and let $Z$ be a set of lists $F=(F_1,\dots,F_m)$ as above. There is a $d$-polytope $P$ with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$ such that $Z$ is exactly the set of the positions of the marked faces in all realizations of $P$, if and only if
>
> (1) $Z$ is not empty, and with $F$ it contains each list to which one linear bijection takes $F$, up to positive factors;
>
> (2) each $F$ in $Z$ is the position of marked faces of these types in some $d$-polytope;
>
> (3) $Z$ is a finite union of sets given by polynomial equations and strict inequalities with rational coefficients;
>
> (4) any two marked facets have, for the same vertex flags, the same relative orientation in all members of $Z$.
>
> For $d=4$ and two tetrahedra condition (4) cannot be left out.

**2. Lean theorem.** `MarkedFacets.Marked.JointPositions.orientation_needed`, in the file `MarkedFacets/JointPositionSets.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem MarkedFacets.Marked.JointPositions.orientation_needed (G : Bool → Fin 4 → Fin 3 → ℝ)
  (hG : ∀ (j : Bool), MarkedFacets.Challenge.IsPolytope (G j)) :
  ∃ (Z : Set (Bool → Fin 4 → Fin 5 → ℝ)),
    MarkedFacets.Marked.JointPositions.IsClosedUnderBijections Z ∧
      MarkedFacets.Marked.JointPositions.EachIsAPosition G Z ∧
        MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic Z ∧
          ¬MarkedFacets.Marked.JointPositions.IsSetOfPositions G Z
```

**4. The principal definitions, in words.** A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices, and the elements of `V` are their names. `IsPolytope v`: the points `v i` are in convex position, each is listed once, and they span `ℝ^d` affinely. A face is the set `Z` of the names of its vertices. `IsFace v Z`: some affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`; so the empty face and the whole polytope are faces. `IsFacet` is a maximal face that is not the whole polytope. `G j`, `j ∈ J`, are the polytopes that give the types; `r j` is the dimension of `G j`. `HasMarkedFaces G P e`: `P` is a `d`-polytope, and `e j` names the vertices of its marked face `j` by those of `G j`; the marked faces have no common vertex, and `e j` takes the faces of `G j` to the faces of the marked face. `InPosition F w e`: one linear bijection takes the vectors `(1, x)` of the vertices `x` of all marked faces of `w` to positive multiples of the vectors of `F`. `IsSetOfPositions G Z`: for one polytope `P` with such marked faces, `Z` is the set of all `F` such that the marked faces of some realization of `P` are in the position `F`. (1) is `IsClosedUnderBijections Z`, (2) is `EachIsAPosition G Z`, (3) is `IsRationallySemialgebraic Z`, and (4) is `HasOneOrientation G Z`. `relativeOrientation F i j v v'`: the sign of the printed product of two determinants. `IsVertexFlag` is the vertex flag of Theorem H, and `SameJointClass` is that of Theorem I.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`MarkedFacets.Marked.JointPositions.IsSetOfPositions`](#def-markedfacets-marked-jointpositions-issetofpositions): There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all realizations of `P`.
- [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`MarkedFacets.Marked.JointPositions.EachIsAPosition`](#def-markedfacets-marked-jointpositions-eachisaposition): (2) Each `F` in `Z` is the position of marked faces of the types of the `G j` in some `d`-polytope, which can depend on `F`.
- [`MarkedFacets.Marked.JointPositions.IsClosedUnderBijections`](#def-markedfacets-marked-jointpositions-isclosedunderbijections): (1) `Z` is not empty, and with `F` it contains each list to which one linear bijection takes `F`, up to positive factors.
- [`MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic`](#def-markedfacets-marked-jointpositions-isrationallysemialgebraic): (3) `Z` is semialgebraic over the rational numbers.
- [`MarkedFacets.Marked.JointPositions.InPosition`](#def-markedfacets-marked-jointpositions-inposition): The marked faces `e j` of `w` are in the position `F`: one linear bijection takes the vectors `(1, w (e j v))` of all marked faces to positive multiples of the vectors `F j v`.
- [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`MarkedFacets.Marked.JointPositions.HasMarkedFaces`](#def-markedfacets-marked-jointpositions-hasmarkedfaces): `P` is a `d`-polytope with pairwise disjoint marked faces of the types of the polytopes `G j`.
- [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization): The realizations of `v`: the `d`-polytopes with the same names and the same faces.
- [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`](#def-markedfacets-marked-faceseverydimension-samejointclass): `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`.
- [`MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat`](#def-markedfacets-marked-jointpositions-issemialgebraicoverrat): `S` is a finite union of sets, each given by finitely many equations `p = 0` and finitely many strict inequalities `p > 0`, where the `p` are polynomials with rational coefficients.

**5. Output of `#print axioms`:**

```text
'MarkedFacets.Marked.JointPositions.orientation_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (j : Bool), MarkedFacets.Challenge.IsPolytope (G j)` (named `hG`)

So the theorem assumes no published result. The conditions above are those of the printed theorem.

**7. Commit and toolchain.** Release `marked-facets-v2.4` of <https://github.com/latitude441/marked-facets-lean>; `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh MarkedFacets` builds and checks everything (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import MarkedFacets.JointPositionSets
#check @MarkedFacets.Marked.JointPositions.orientation_needed
#print axioms MarkedFacets.Marked.JointPositions.orientation_needed
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words in the first comment of `MarkedFacets/JointPositionSets.lean`, in full, with the comparison of its notions with those of the theorem `PT4.Jp.J7` (`MarkedFacets/JointPositionSteps/Main.lean`). The files of `MarkedFacets/JointPositionSteps/` have the hand proofs of the lemmas.

**Differences from the print.** Lean has it for any two tetrahedra: there is a set `Z` with (1), (2) and (3) that is not the set of the positions of the marked faces of one polytope. This theorem is not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the printed result a second time (`Theorem_1_7`), and the comparison of Section 5 covers that statement.

## 2. The other statements of the paper

They are in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md), one entry for each row of `CLAIMS.tsv` that Section 1 does not cover, with the further definitions.

## 3. The definitions

Each definition of the project that a statement above uses, directly or through another definition: first those of `Challenge.lean`, then the others by file. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the paper, and for standard notions with the usual definition from general knowledge (not compared with a textbook), and gives examples on which you can test them.

### File `MarkedFacets/Challenge.lean`

<a id="def-markedfacets-challenge-ispolytope"></a>
**`MarkedFacets.Challenge.IsPolytope`** (line 69). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def MarkedFacets.Challenge.IsPolytope : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-markedfacets-challenge-isface"></a>
**`MarkedFacets.Challenge.IsFace`** (line 73). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def MarkedFacets.Challenge.IsFace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-markedfacets-challenge-isfacet"></a>
**`MarkedFacets.Challenge.IsFacet`** (line 78). `Z` is the set of the vertices of a facet: a maximal proper face.

```lean
def MarkedFacets.Challenge.IsFacet : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set V), IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-challenge-iscombiso"></a>
**`MarkedFacets.Challenge.IsCombIso`** (line 82). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def MarkedFacets.Challenge.IsCombIso : {V W : Type} → {d : ℕ} → (V → Fin d → ℝ) → (W → Fin d → ℝ) → V ≃ W → Prop :=
fun {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) ↦
  ∀ (Z : Set V), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-challenge-isprojiso"></a>
**`MarkedFacets.Challenge.IsProjIso`** (line 86). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def MarkedFacets.Challenge.IsProjIso : {V W : Type} → {d : ℕ} → (V → Fin d → ℝ) → (W → Fin d → ℝ) → V ≃ W → Prop :=
fun {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ), ∀ (i : V), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-markedfacets-challenge-projectivelyunique"></a>
**`MarkedFacets.Challenge.ProjectivelyUnique`** (line 92). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def MarkedFacets.Challenge.ProjectivelyUnique : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ), IsPolytope w → ∀ (σ : V ≃ W), IsCombIso v w σ → IsProjIso v w σ
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso).

<a id="def-markedfacets-challenge-realization"></a>
**`MarkedFacets.Challenge.Realization`** (line 98). The realizations of `v`: the `d`-polytopes with the same names and the same faces.

```lean
def MarkedFacets.Challenge.Realization : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V) }
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso).

<a id="def-markedfacets-challenge-insttopologicalspacerealization"></a>
**`MarkedFacets.Challenge.instTopologicalSpaceRealization`** (line 101). The topology of the space of realizations: the one from the coordinates of the vertices.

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
**`MarkedFacets.Challenge.ShapeSpace`** (line 104). The shape space `M(v)`: the realizations of `v` up to projective maps that keep the names, with the quotient topology.

```lean
def MarkedFacets.Challenge.ShapeSpace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quot fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso).

<a id="def-markedfacets-challenge-insttopologicalspaceshapespace"></a>
**`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`** (line 108). The topology of the shape space: the quotient topology.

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
**`MarkedFacets.Challenge.classOf`** (line 111). The class of a realization.

```lean
def MarkedFacets.Challenge.classOf : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → Realization v → ShapeSpace v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) ↦
  Quot.mk (fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)) w
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsProjIso`](#def-markedfacets-challenge-isprojiso), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-isover"></a>
**`MarkedFacets.Challenge.IsOver`** (line 114). The class `c` is over the subfield `L` of `ℝ`: some realization in the class has all its coordinates in `L`.

```lean
def MarkedFacets.Challenge.IsOver : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → ShapeSpace v → Subfield ℝ → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : ShapeSpace v) (L : Subfield ℝ) ↦
  ∃ (w : Realization v), classOf w = c ∧ ∀ (a : V) (k : Fin d), ↑w a k ∈ L
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-challenge-isfacewithshape"></a>
**`MarkedFacets.Challenge.IsFaceWithShape`** (line 117). `e` lists the vertices of a face of `w`, each of them once, and a projective map takes `G` to this face, vertex by vertex: an injective linear map carries `(1, G i)` to a positive multiple of `(1, w (e i))`.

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
**`MarkedFacets.Challenge.PairwiseDisjoint`** (line 124). Lists of vertices are pairwise disjoint.

```lean
def MarkedFacets.Challenge.PairwiseDisjoint : {V J : Type} → {I : J → Type} → ((j : J) → I j → V) → Prop :=
fun {V J : Type} {I : J → Type} (e : (j : J) → I j → V) ↦
  ∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))
```

<a id="def-markedfacets-challenge-isrestrictionmap"></a>
**`MarkedFacets.Challenge.IsRestrictionMap`** (line 127). `ρ` is the restriction map of `v` to the marked face `e` of the type of `G`: in every realization `w` of `v` the list `e` is a face with the shape of a realization of `G`, and `ρ` takes the class of `w` to the class of this realization.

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
**`MarkedFacets.Challenge.IsBasic`** (line 134). `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.

```lean
def MarkedFacets.Challenge.IsBasic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (E : Finset (MvPolynomial ν ℚ)) (P : Finset (MvPolynomial ν ℚ)),
    S = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.aeval x) f}
```

<a id="def-markedfacets-challenge-isregular"></a>
**`MarkedFacets.Challenge.IsRegular`** (line 139). The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.

```lean
def MarkedFacets.Challenge.IsRegular : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-markedfacets-challenge-isregularon"></a>
**`MarkedFacets.Challenge.IsRegularOn`** (line 143). A function on a set `S` of points of `ℝ^ν` is regular.

```lean
def MarkedFacets.Challenge.IsRegularOn : {ν : Type} → (S : Set (ν → ℝ)) → (↑S → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) (f : ↑S → ℝ) ↦ MarkedFacets.Challenge.IsRegular Subtype.val f
```

Uses: [`MarkedFacets.Challenge.IsRegular`](#def-markedfacets-challenge-isregular).

<a id="def-markedfacets-challenge-isregularmap"></a>
**`MarkedFacets.Challenge.IsRegularMap`** (line 146). A map between two sets of points is regular: each coordinate is a regular function.

```lean
def MarkedFacets.Challenge.IsRegularMap : {ν μ : Type} → {S : Set (ν → ℝ)} → {T : Set (μ → ℝ)} → (↑S → ↑T) → Prop :=
fun {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : ↑S → ↑T) ↦ ∀ (k : μ), IsRegularOn S fun (x : ↑S) ↦ ↑(f x) k
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon).

<a id="def-markedfacets-challenge-isbiregular"></a>
**`MarkedFacets.Challenge.IsBiregular`** (line 149). The homeomorphism `Θ` from the shape space to `S` is regular in both directions: the point `Θ [w]` is regular in the coordinates of the realization `w`, and some choice `W` of one realization in each class is regular in the point of `S`.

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
**`MarkedFacets.Challenge.IsSemialgebraic`** (line 155). `S` is semialgebraic: a finite union of sets, each given by finitely many equations `p = 0` and finitely many inequalities `p > 0`, where the `p` are polynomials with real algebraic coefficients.

```lean
def MarkedFacets.Challenge.IsSemialgebraic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (m : ℕ) (P : Fin m → Finset (MvPolynomial ν ↥(algebraicClosure ℚ ℝ))) (Q :
    Fin m → Finset (MvPolynomial ν ↥(algebraicClosure ℚ ℝ))),
    S = {y : ν → ℝ | ∃ (i : Fin m), (∀ p ∈ P i, (MvPolynomial.aeval y) p = 0) ∧ ∀ p ∈ Q i, 0 < (MvPolynomial.aeval y) p}
```

<a id="def-markedfacets-challenge-prescribesface"></a>
**`MarkedFacets.Challenge.PrescribesFace`** (line 162). `Θ` is a homeomorphism, regular in both directions, from the shape space of `v` onto `S`; a class is over a subfield `L` of `ℝ` if and only if its point has all coordinates in `L`; and in every realization `w` of `v` the list `e` is a face with the shape `F y`, `y = Θ [w]`.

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
**`MarkedFacets.Challenge.EveryFamilyOccurs`** (line 168). Theorem A (i) for the `j`-polytope `G` and the dimension `d`: each regular family of realizations of `G` over a non-empty basic set occurs, with more than `N` vertices.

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
**`MarkedFacets.Challenge.NothingElseOccurs`** (line 174). Theorem A (ii) for the `j`-polytope `G` and the dimension `d`: for a `d`-polytope with a marked face that is projectively equivalent to a realization of `G` the shapes are such a family.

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
**`MarkedFacets.Challenge.EveryMapIsARestriction`** (line 187). The statement of Theorem B for the dimension `d`: every regular map `f : S → T` between non-empty basic sets is, in suitable coordinates, the restriction map of a `d`-polytope `P` to a marked facet `e` of the type of a polytope `G`.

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
**`MarkedFacets.Challenge.FamiliesOccurTogether`** (line 209). Theorem C (i) for the dimension `d`: regular families `F j` of realizations of polytopes `G j` of dimensions less than `d`, over one non-empty basic set, occur together at pairwise disjoint marked faces.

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
**`MarkedFacets.Challenge.OnlyFamiliesOccur`** (line 217). Theorem C (ii) for the dimension `d`: the shapes of marked faces of a `d`-polytope, with common vertices or not, are such families.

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
**`MarkedFacets.Challenge.IsThreePolytope`** (line 285). The list `g` of vectors of `ℝ^5` has the vertices of a `3`-polytope with the face list `L`, up to positive factors: it spans a hyperplane; the empty set and each single vector are faces; and `L` is the set of all faces.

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
**`MarkedFacets.Challenge.ArePositionForms`** (line 293). The linear forms `l j` satisfy (1.3): `l j = 0` on the facet `j`, and `l j > 0` on each other facet.

```lean
def MarkedFacets.Challenge.ArePositionForms : {J : Type} →
  {V : J → Type} → ((j : J) → V j → Fin 5 → ℝ) → (J → Fin 5 → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (F : (j : J) → V j → Fin 5 → ℝ) (l : J → Fin 5 → ℝ) ↦
  (∀ (j : J) (v : V j), l j ⬝ᵥ F j v = 0) ∧ ∀ (i j : J), i ≠ j → ∀ (v : V j), 0 < l i ⬝ᵥ F j v
```

<a id="def-markedfacets-challenge-issystem"></a>
**`MarkedFacets.Challenge.IsSystem`** (line 297). `F` is a system of facets with the face lists `L j`.

```lean
def MarkedFacets.Challenge.IsSystem : {J : Type} →
  {V : J → Type} → ((j : J) → Set (Set (V j))) → ((j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (L : (j : J) → Set (Set (V j))) (F : (j : J) → V j → Fin 5 → ℝ) ↦
  (∀ (j : J), IsThreePolytope (L j) (F j)) ∧ ∃ (l : J → Fin 5 → ℝ), ArePositionForms F l
```

Uses: [`MarkedFacets.Challenge.IsThreePolytope`](#def-markedfacets-challenge-isthreepolytope), [`MarkedFacets.Challenge.ArePositionForms`](#def-markedfacets-challenge-arepositionforms).

<a id="def-markedfacets-challenge-isregularfamily"></a>
**`MarkedFacets.Challenge.IsRegularFamily`** (line 300). `F` is a regular family of systems on `S`, with the fixed face lists `L j`.

```lean
def MarkedFacets.Challenge.IsRegularFamily : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j))) (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  (∀ (j : J) (v : V j) (a : Fin 5), IsRegularOn S fun (y : ↑S) ↦ F y j v a) ∧ ∀ (y : ↑S), IsSystem L (F y)
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Challenge.IsSystem`](#def-markedfacets-challenge-issystem).

<a id="def-markedfacets-challenge-isrealized"></a>
**`MarkedFacets.Challenge.IsRealized`** (line 304). **Definition 1.5.** The family `F` is realized: there are a `4`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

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
**`MarkedFacets.Challenge.IsTwoFace`** (line 316). `A` is a `2`-face in the face list `L` of a `3`-polytope: a maximal proper face.

```lean
def MarkedFacets.Challenge.IsTwoFace : {A : Type} → Set (Set A) → Set A → Prop :=
fun {A : Type} (L : Set (Set A)) (Z : Set A) ↦ Z ∈ L ∧ Z ≠ Set.univ ∧ ∀ Z' ∈ L, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z
```

<a id="def-markedfacets-challenge-isedge"></a>
**`MarkedFacets.Challenge.IsEdge`** (line 319). `uv` is an edge: `u ≠ v`, and `u` and `v` are the only vertices on all `2`-faces that contain both.

```lean
def MarkedFacets.Challenge.IsEdge : {A : Type} → Set (Set A) → A → A → Prop :=
fun {A : Type} (L : Set (Set A)) (u v : A) ↦
  u ≠ v ∧ ∀ (w : A), (∀ (Z : Set A), IsTwoFace L Z → u ∈ Z → v ∈ Z → w ∈ Z) → w = u ∨ w = v
```

Uses: [`MarkedFacets.Challenge.IsTwoFace`](#def-markedfacets-challenge-istwoface).

<a id="def-markedfacets-challenge-iscorner"></a>
**`MarkedFacets.Challenge.IsCorner`** (line 322). `(a; b, c, d)` is a corner of the `3`-polytope with the face list `L`: `ab`, `ac` and `ad` are edges, `ab` is the common edge of two `2`-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.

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
**`MarkedFacets.Challenge.scale`** (line 330). The vector `x`, scaled to the value `1` of the form `s`.

```lean
def MarkedFacets.Challenge.scale : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ :=
fun (s x : Fin 5 → ℝ) ↦ (s ⬝ᵥ x)⁻¹ • x
```

<a id="def-markedfacets-challenge-cornerframe"></a>
**`MarkedFacets.Challenge.cornerFrame`** (line 333). The three vectors `b - a`, `c - a`, `d - a` of a corner of the list `g`, where the vectors of `g` are scaled to `s = 1`.

```lean
def MarkedFacets.Challenge.cornerFrame : {A : Type} →
  (Fin 5 → ℝ) → (A → Fin 5 → ℝ) → A → A → A → A → Fin 3 → Fin 5 → ℝ :=
fun {A : Type} (s : Fin 5 → ℝ) (g : A → Fin 5 → ℝ) (a b c d : A) ↦
  ![scale s (g b) - scale s (g a), scale s (g c) - scale s (g a), scale s (g d) - scale s (g a)]
```

Uses: [`MarkedFacets.Challenge.scale`](#def-markedfacets-challenge-scale).

<a id="def-markedfacets-challenge-ischoice"></a>
**`MarkedFacets.Challenge.IsChoice`** (line 337). A choice in the definition of the frame map: forms `l j` with (1.3), whose coefficients are in the class `C` of functions on `S`, and one corner of each facet.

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
**`MarkedFacets.Challenge.facetMean`** (line 343). The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.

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
**`MarkedFacets.Challenge.centre`** (line 346). The point `p`: the mean of the points `c j`.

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
**`MarkedFacets.Challenge.frame`** (line 349). The four vectors `M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j)` of (8.1).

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
**`MarkedFacets.Challenge.IsJointFrameMap`** (line 353). **Definition 8.1.** `A = (A j)` is the joint frame map of the family `F`, for some choice with forms in the class `C`: `M_j = M_{j0} A_j` at each point.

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
**`MarkedFacets.Challenge.HomotopicToOneConstant`** (line 360). The map `A = (A j)` is homotopic to one constant, by a homotopy `H` with entries in the class `C`.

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
**`MarkedFacets.Challenge.ContinuousFunctions`** (line 371). The continuous functions.

```lean
def MarkedFacets.Challenge.ContinuousFunctions : (X : Type) → [TopologicalSpace X] → Set (X → ℝ) :=
fun (X : Type) [TopologicalSpace X] ↦ {f : X → ℝ | Continuous f}
```

<a id="def-markedfacets-challenge-semialgebraicfunctions"></a>
**`MarkedFacets.Challenge.SemialgebraicFunctions`** (line 374). The continuous functions on `S` with a semialgebraic graph.

```lean
def MarkedFacets.Challenge.SemialgebraicFunctions : {ν : Type} → (S : Set (ν → ℝ)) → Set (↑S → ℝ) :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  {f : ↑S → ℝ | Continuous f ∧ IsSemialgebraic {z : ν ⊕ Unit → ℝ | ∃ (y : ↑S), z = Sum.elim ↑y fun (x : Unit) ↦ f y}}
```

Uses: [`MarkedFacets.Challenge.IsSemialgebraic`](#def-markedfacets-challenge-issemialgebraic).

<a id="def-markedfacets-challenge-semialgebraichomotopies"></a>
**`MarkedFacets.Challenge.SemialgebraicHomotopies`** (line 378). The continuous functions on `[0,1] × S` with a semialgebraic graph.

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
**`MarkedFacets.Challenge.IsExplicit`** (line 382). The explicit functions on `S`: they come from the regular functions and the real algebraic constants by sums, products, inverses of functions without zeros, and square roots of positive functions.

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
**`MarkedFacets.Challenge.IsBounded`** (line 392). **Definition 11.1.** The family `F` is bounded: there are matrices `U y ∈ GL_5(ℝ)` and numbers `k y j v > 0`, all explicit functions of `y ∈ S`, and a compact set `K` of systems with the face lists `L j`, such that for each `y` the system of the vectors `k y j v • U y (F y j v)` is in `K`.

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
**`MarkedFacets.Challenge.IsPairFrameMap`** (line 409). The frame map `M : S → GL_3(ℝ)` of a pair of facets, for some choice with forms in the class `C`: the three vectors of the corner of the second facet, scaled to `σ = 1`, are the three vectors of the corner of the first facet times `M`.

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
**`MarkedFacets.Challenge.MatrixHomotopicToOneConstant`** (line 415). The map `M` is homotopic to one constant in `GL_3(ℝ)`, by a homotopy with entries in the class `C`.

```lean
def MarkedFacets.Challenge.MatrixHomotopicToOneConstant : {S : Type} →
  Set (↑unitInterval × S → ℝ) → (S → Matrix (Fin 3) (Fin 3) ℝ) → Prop :=
fun {S : Type} (C : Set (↑unitInterval × S → ℝ)) (M : S → Matrix (Fin 3) (Fin 3) ℝ) ↦
  ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (H : ↑unitInterval × S → Matrix (Fin 3) (Fin 3) ℝ),
    (∀ (i j : Fin 3), (fun (x : ↑unitInterval × S) ↦ H x i j) ∈ C) ∧
      (∀ (x : ↑unitInterval × S), (H x).det ≠ 0) ∧ (∀ (y : S), H (0, y) = K) ∧ ∀ (y : S), H (1, y) = M y
```

<a id="def-markedfacets-challenge-isrealizedwithoutmodel"></a>
**`MarkedFacets.Challenge.IsRealizedWithoutModel`** (line 436). `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`.

```lean
def MarkedFacets.Challenge.IsRealizedWithoutModel : {ν J : Type} →
  {V : J → Type} → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin 5 → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin 5 → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin 4 → ℝ) (e : (j : J) → V j → U) (Θ : ShapeSpace P ≃ₜ ↑S),
    IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), IsFacet P (Set.range (e j))) ∧
            IsBiregular Θ ∧
              ∀ (w : Realization P),
                ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] Fin 5 → ℝ) (k : (j : J) → V j → ℝ),
                  ∀ (j : J) (v : V j), 0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (Θ (classOf w)) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-marked-everydimension-isfacetlist"></a>
**`MarkedFacets.Marked.EveryDimension.IsFacetList`** (line 477). The list `g` of vectors of `ℝ^(d+1)` has the vertices of a `(d-1)`-polytope with the face list `L`, up to positive factors: it spans a space of dimension `d`; the empty set and each single vector are faces; and `L` is the set of all faces.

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
**`MarkedFacets.Marked.EveryDimension.ArePositionForms`** (line 485). The linear forms `l j`: `l j = 0` on the facet `j`, and `l j > 0` on each other facet.

```lean
def MarkedFacets.Marked.EveryDimension.ArePositionForms : {J : Type} →
  {V : J → Type} → {d : ℕ} → ((j : J) → V j → Fin (d + 1) → ℝ) → (J → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (F : (j : J) → V j → Fin (d + 1) → ℝ) (l : J → Fin (d + 1) → ℝ) ↦
  (∀ (j : J) (v : V j), l j ⬝ᵥ F j v = 0) ∧ ∀ (i j : J), i ≠ j → ∀ (v : V j), 0 < l i ⬝ᵥ F j v
```

<a id="def-markedfacets-marked-everydimension-issystem"></a>
**`MarkedFacets.Marked.EveryDimension.IsSystem`** (line 489). `F` is a system of facets of `d`-polytopes with the face lists `L j`.

```lean
def MarkedFacets.Marked.EveryDimension.IsSystem : {J : Type} →
  {V : J → Type} → (d : ℕ) → ((j : J) → Set (Set (V j))) → ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} (d : ℕ) (L : (j : J) → Set (Set (V j))) (F : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J), MarkedFacets.Marked.EveryDimension.IsFacetList d (L j) (F j)) ∧
    ∃ (l : J → Fin (d + 1) → ℝ), MarkedFacets.Marked.EveryDimension.ArePositionForms F l
```

Uses: [`MarkedFacets.Marked.EveryDimension.ArePositionForms`](#def-markedfacets-marked-everydimension-arepositionforms), [`MarkedFacets.Marked.EveryDimension.IsFacetList`](#def-markedfacets-marked-everydimension-isfacetlist).

<a id="def-markedfacets-marked-everydimension-isregularfamily"></a>
**`MarkedFacets.Marked.EveryDimension.IsRegularFamily`** (line 492). `F` is a regular family of systems on `S`, with the fixed face lists `L j`.

```lean
def MarkedFacets.Marked.EveryDimension.IsRegularFamily : {ν J : Type} →
  {V : J → Type} →
    (d : ℕ) → {S : Set (ν → ℝ)} → ((j : J) → Set (Set (V j))) → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) {S : Set (ν → ℝ)} (L : (j : J) → Set (Set (V j)))
    (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  (∀ (j : J) (v : V j) (a : Fin (d + 1)), IsRegularOn S fun (y : ↑S) ↦ F y j v a) ∧
    ∀ (y : ↑S), MarkedFacets.Marked.EveryDimension.IsSystem d L (F y)
```

Uses: [`MarkedFacets.Challenge.IsRegularOn`](#def-markedfacets-challenge-isregularon), [`MarkedFacets.Marked.EveryDimension.IsSystem`](#def-markedfacets-marked-everydimension-issystem).

<a id="def-markedfacets-marked-everydimension-isrealized"></a>
**`MarkedFacets.Marked.EveryDimension.IsRealized`** (line 496). The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked facets `e j` of `P`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

```lean
def MarkedFacets.Marked.EveryDimension.IsRealized : {ν J : Type} →
  {V : J → Type} → (d : ℕ) → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {ν J : Type} {V : J → Type} (d : ℕ) {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U) (ν' : Type) (x : Fintype ν') (S' :
    Set (ν' → ℝ)) (θ : ↑S' ≃ₜ ↑S) (Θ' : ShapeSpace P ≃ₜ ↑S'),
    IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), IsFacet P (Set.range (e j))) ∧
            IsBasic S' ∧
              IsRegularMap ⇑θ ∧
                IsBiregular Θ' ∧
                  ∀ (w : Realization P),
                    ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
                      ∀ (j : J) (v : V j), 0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsRegularMap`](#def-markedfacets-challenge-isregularmap), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.IsBasic`](#def-markedfacets-challenge-isbasic), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

<a id="def-markedfacets-marked-everydimension-isvertexflag"></a>
**`MarkedFacets.Marked.EveryDimension.IsVertexFlag`** (line 506). `(v 0, …, v (d-1))` is a vertex flag of the facet with the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole facet, `v i` is a vertex of `φ i`, and `v i` is not in `φ (i-1)`.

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
**`MarkedFacets.Marked.EveryDimension.scale`** (line 511). The vector `x`, scaled to the value `1` of the form `s`.

```lean
def MarkedFacets.Marked.EveryDimension.scale : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ :=
fun {n : ℕ} (s x : Fin n → ℝ) ↦ (s ⬝ᵥ x)⁻¹ • x
```

<a id="def-markedfacets-marked-everydimension-ischoice"></a>
**`MarkedFacets.Marked.EveryDimension.IsChoice`** (line 514). A choice in the definition of the joint frame map: forms `l j`, whose coefficients are in the class `C` of functions on `S`, and one vertex flag of each facet.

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
**`MarkedFacets.Marked.EveryDimension.InW`** (line 518). The list `B` of `d × d` matrices is in the space `W_m`: the matrices are invertible, the matrix of the first facet `j0` is `1`, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.

```lean
def MarkedFacets.Marked.EveryDimension.InW : {J : Type} →
  {d : ℕ} → [NeZero d] → J → (J → Matrix (Fin d) (Fin d) ℝ) → Prop :=
fun {J : Type} {d : ℕ} [NeZero d] (j0 : J) (B : J → Matrix (Fin d) (Fin d) ℝ) ↦
  (∀ (j : J), (B j).det ≠ 0) ∧
    B j0 = 1 ∧ ∀ (i j : J), i ≠ j → ∀ (t : ℝ), 0 < t → (fun (a : Fin d) ↦ B i a 0) ≠ t • fun (a : Fin d) ↦ B j a 0
```

<a id="def-markedfacets-marked-everydimension-homotopictooneconstant"></a>
**`MarkedFacets.Marked.EveryDimension.HomotopicToOneConstant`** (line 523). The map `A = (A j)` is homotopic to one constant in the space `W_m`, by a homotopy `H` with entries in the class `C`.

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
**`MarkedFacets.Marked.EveryDimension.facetMean`** (line 530). The point `c j`: the mean of the vectors of the facet `j`, scaled to `σ = 1`, where `σ` is the sum of the forms.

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
**`MarkedFacets.Marked.EveryDimension.centre`** (line 533). The point `p`: the mean of the points `c j`.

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
**`MarkedFacets.Marked.EveryDimension.frame`** (line 536). The `d` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(d-1) - v_0)`, where the vectors of the facet are scaled to `σ = 1`.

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
**`MarkedFacets.Marked.EveryDimension.IsFrameMap`** (line 540). `A = (A j)` is the joint frame map of the family `F` for the forms `l` and the vertex flags `v`: `M_j = M_{j0} A_j` at each point.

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

<a id="def-markedfacets-marked-compacteverydimension-isexactlyrealized"></a>
**`MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized`** (line 553). `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes.

```lean
def MarkedFacets.Marked.CompactEveryDimension.IsExactlyRealized : (d : ℕ) →
  {ν J : Type} → {V : J → Type} → {S : Set (ν → ℝ)} → (↑S → (j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun (d : ℕ) {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U) (Θ : ShapeSpace P ≃ₜ ↑S),
    IsPolytope P ∧
      (∀ (j : J), Function.Injective (e j)) ∧
        (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
          (∀ (j : J), IsFacet P (Set.range (e j))) ∧
            IsBiregular Θ ∧
              ∀ (w : Realization P),
                ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
                  ∀ (j : J) (v : V j), 0 < k j v ∧ T (1, ↑w (e j v)) = k j v • F (Θ (classOf w)) j v
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Challenge.instTopologicalSpaceShapeSpace`](#def-markedfacets-challenge-insttopologicalspaceshapespace), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization), [`MarkedFacets.Challenge.IsFacet`](#def-markedfacets-challenge-isfacet), [`MarkedFacets.Challenge.IsBiregular`](#def-markedfacets-challenge-isbiregular), [`MarkedFacets.Challenge.classOf`](#def-markedfacets-challenge-classof), [`MarkedFacets.Challenge.ShapeSpace`](#def-markedfacets-challenge-shapespace).

### File `Library/DimSix/Main.lean`

<a id="def-pu6-ispolytope"></a>
**`PU6.IsPolytope`** (line 60). `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.

```lean
def PU6.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-pu6-isface"></a>
**`PU6.IsFace`** (line 64). `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

```lean
def PU6.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-pu6-iscombiso"></a>
**`PU6.IsCombIso`** (line 68). The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

```lean
def PU6.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z ↔ PU6.IsFace w (⇑σ '' Z)
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pu6-isprojiso"></a>
**`PU6.IsProjIso`** (line 76). A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

```lean
def PU6.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

### File `Library/FinitelyManyFacets/Main.lean`

<a id="def-pt4fin-eh"></a>
**`PT4Fin.Eh`** (line 91). The space `ℝ × ℝ^d`, in which the point `x` of `ℝ^d` is the vector `(1, x)`.

```lean
@[reducible] def PT4Fin.Eh : ℕ → Type :=
fun (d : ℕ) ↦ ℝ × (Fin d → ℝ)
```

<a id="def-pt4fin-isfacet"></a>
**`PT4Fin.IsFacet`** (line 415). `Z` is the vertex set of a facet: a maximal proper face.

```lean
def PT4Fin.IsFacet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  PU6.IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set ι), PU6.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

### File `Library/Restrict/Lin.lean`

<a id="def-pt4-gconv-spanforest"></a>
**`PT4.GConv.SpanForest`** (line 105). T is a spanning forest of G.

```lean
def PT4.GConv.SpanForest : {W : Type} → SimpleGraph W → SimpleGraph W → Prop :=
fun {W : Type} (T G : SimpleGraph W) ↦ T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable
```

### File `Library/Restrict/Slack.lean`

<a id="def-pt4-gconv-fac"></a>
**`PT4.GConv.Fac`** (line 53). The facets of the polytope v (maximal proper faces).

```lean
def PT4.GConv.Fac : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { Z : Set V // PT4Fin.IsFacet v Z }
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-pt4-gconv-instfintypefacoffinite"></a>
**`PT4.GConv.instFintypeFacOfFinite`** (line 58). An instance: this set is finite, as Lean needs it for sums and for the number of its elements.

```lean
@[instance_reducible] def PT4.GConv.instFintypeFacOfFinite : {V : Type} →
  [Finite V] → {d : ℕ} → (v : V → Fin d → ℝ) → Fintype (PT4.GConv.Fac v) :=
fun {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) ↦ Fintype.ofFinite (PT4.GConv.Fac v)
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-gconv-pos"></a>
**`PT4.GConv.Pos`** (line 108). The pattern: 0 at the incidences, positive elsewhere.

```lean
structure PT4.GConv.Pos {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (M : V × PT4.GConv.Fac v → ℝ) : Prop
number of parameters: 4
fields:
  PT4.GConv.Pos.zero : ∀ (i : V) (Z : PT4.GConv.Fac v), i ∈ ↑Z → M (i, Z) = 0
  PT4.GConv.Pos.pos : ∀ (i : V) (Z : PT4.GConv.Fac v), i ∉ ↑Z → 0 < M (i, Z)
constructor:
  PT4.GConv.Pos.mk {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {M : V × PT4.GConv.Fac v → ℝ}
    (zero : ∀ (i : V) (Z : PT4.GConv.Fac v), i ∈ ↑Z → M (i, Z) = 0)
    (pos : ∀ (i : V) (Z : PT4.GConv.Fac v), i ∉ ↑Z → 0 < M (i, Z)) : PT4.GConv.Pos v M
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-gconv-graph"></a>
**`PT4.GConv.graph`** (line 155). The graph of the places that are not 0: vertex i and facet Z are joined when i is not on Z.

```lean
def PT4.GConv.graph : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  SimpleGraph.fromRel fun (a b : V ⊕ PT4.GConv.Fac v) ↦
    ∃ (i : V) (Z : PT4.GConv.Fac v), a = Sum.inl i ∧ b = Sum.inr Z ∧ i ∉ ↑Z
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-gconv-nf"></a>
**`PT4.GConv.NF`** (line 165). The set of the normal forms: the zero pattern, positive elsewhere, rank at most d + 1, and 1 on the forest T.

```lean
def PT4.GConv.NF : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → [Finite V] → SimpleGraph (V ⊕ PT4.GConv.Fac v) → Set (V × PT4.GConv.Fac v → ℝ) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) [Finite V] (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  {M : V × PT4.GConv.Fac v → ℝ |
    PT4.GConv.Pos v M ∧
      (Matrix.of fun (i : V) (Z : PT4.GConv.Fac v) ↦ M (i, Z)).rank ≤ d + 1 ∧
        ∀ (i : V) (Z : PT4.GConv.Fac v), T.Adj (Sum.inl i) (Sum.inr Z) → M (i, Z) = 1}
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.GConv.instFintypeFacOfFinite`](#def-pt4-gconv-instfintypefacoffinite), [`PT4.GConv.Pos`](#def-pt4-gconv-pos).

<a id="def-pt4-gconv-isslack"></a>
**`PT4.GConv.IsSlack`** (line 204). M is a slack matrix of w: the row i is a positive multiple of the values of affine forms a Z (one for each facet) at the vertex w i.

```lean
def PT4.GConv.IsSlack : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → (V → Fin d → ℝ) → (V × PT4.GConv.Fac v → ℝ) → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : V → Fin d → ℝ) (M : V × PT4.GConv.Fac v → ℝ) ↦
  ∃ (k : V → ℝ) (a : PT4.GConv.Fac v → Module.Dual ℝ (PT4Fin.Eh d)),
    (∀ (i : V), 0 < k i) ∧ ∀ (i : V) (Z : PT4.GConv.Fac v), M (i, Z) = k i * (a Z) (1, w i)
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/Restriction/Defs.lean`

<a id="def-pt4-g-real"></a>
**`PT4.G.Real`** (line 85). The realizations, with the names V, of the type of v.

```lean
def PT4.G.Real : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { w : V → Fin d → ℝ // PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl V) }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-insttopologicalspacereal"></a>
**`PT4.G.instTopologicalSpaceReal`** (line 88). The topology of the space of the realizations: the subspace topology of the lists of points.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceReal : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceReal._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceReal._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceReal._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceReal._proof_5 v }
```

Uses: [`PT4.G.Real`](#def-pt4-g-real).

<a id="def-pt4-g-setoid"></a>
**`PT4.G.setoid`** (line 127). Projectively equivalent with names.

```lean
def PT4.G.setoid : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Setoid (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { r := fun (w w' : PT4.G.Real v) ↦ PU6.IsProjIso (↑w) (↑w') (Equiv.refl V), iseqv := PT4.G.setoid._proof_1 v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsProjIso`](#def-pu6-isprojiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-cls"></a>
**`PT4.G.Cls`** (line 132). M(v): the space of the projective classes with names, with the quotient topology.

```lean
def PT4.G.Cls : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quotient (PT4.G.setoid v)
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid).

<a id="def-pt4-g-insttopologicalspacecls"></a>
**`PT4.G.instTopologicalSpaceCls`** (line 135). The topology of the space of the classes with names: the quotient topology.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceCls : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Cls v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceCls._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceCls._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceCls._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceCls._proof_5 v }
```

Uses: [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-cl"></a>
**`PT4.G.cl`** (line 137). The class of a realization.

```lean
def PT4.G.cl : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → PT4.G.Cls v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) ↦ ⟦w⟧
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-reg"></a>
**`PT4.G.Reg`** (line 251). f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero.

```lean
def PT4.G.Reg : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-pt4-g-coord"></a>
**`PT4.G.coord`** (line 254). The coordinates of a realization in one list.

```lean
def PT4.G.coord : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → V × Fin d → ℝ :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) (p : V × Fin d) ↦ ↑w p.1 p.2
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-biregular"></a>
**`PT4.G.Biregular`** (line 273). The bijection is regular over ℚ in both directions: the point Θ(class of w) is regular in the coordinates of w, and there is a section y ↦ W y (a realization in the class of y) whose coordinates are regular on S.

```lean
def PT4.G.Biregular : {V ν : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → {S : Set (ν → ℝ)} → PT4.G.Cls v ≃ ↑S → Prop :=
fun {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : PT4.G.Cls v ≃ ↑S) ↦
  (∀ (n : ν), PT4.G.Reg PT4.G.coord fun (w : PT4.G.Real v) ↦ ↑(Θ (PT4.G.cl w)) n) ∧
    ∃ (W : ↑S → PT4.G.Real v),
      (∀ (y : ↑S), PT4.G.cl (W y) = Θ.symm y) ∧
        ∀ (x : V) (i : Fin d), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(W y) x i
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PT4.G.Reg`](#def-pt4-g-reg), [`PT4.G.coord`](#def-pt4-g-coord), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/SlackRing/Definitions.lean`

<a id="def-pt4-slackring-nozero"></a>
**`PT4.SlackRing.NoZero`** (line 44). The elements without a zero on S.

```lean
def PT4.SlackRing.NoZero : {C : Type} → [inst : CommRing C] → [inst_1 : Algebra ℚ C] → Set (C →ₐ[ℚ] ℝ) → Submonoid C :=
fun {C : Type} [inst : CommRing C] [inst_1 : Algebra ℚ C] (S : Set (C →ₐ[ℚ] ℝ)) ↦
  { carrier := {a : C | ∀ p ∈ S, p a ≠ 0}, mul_mem' := @PT4.SlackRing.NoZero._proof_2 C inst inst_1 S,
    one_mem' := PT4.SlackRing.NoZero._proof_3 S }
```

<a id="def-pt4-slackring-at"></a>
**`PT4.SlackRing.At`** (line 52). C with all elements inverted that have no zero on S.

```lean
@[reducible] def PT4.SlackRing.At : {C : Type} →
  [inst : CommRing C] → [inst_1 : Algebra ℚ C] → Set (C →ₐ[ℚ] ℝ) → Type :=
fun {C : Type} [CommRing C] [Algebra ℚ C] (S : Set (C →ₐ[ℚ] ℝ)) ↦ Localization (PT4.SlackRing.NoZero S)
```

Uses: [`PT4.SlackRing.NoZero`](#def-pt4-slackring-nozero).

<a id="def-pt4-slackring-atpt"></a>
**`PT4.SlackRing.atPt`** (line 55). The point p of S as a homomorphism of the localized ring.

```lean
def PT4.SlackRing.atPt : {C : Type} →
  [inst : CommRing C] →
    [inst_1 : Algebra ℚ C] → (S : Set (C →ₐ[ℚ] ℝ)) → (p : C →ₐ[ℚ] ℝ) → p ∈ S → PT4.SlackRing.At S →+* ℝ :=
fun {C : Type} [CommRing C] [Algebra ℚ C] (S : Set (C →ₐ[ℚ] ℝ)) (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S) ↦
  IsLocalization.lift (PT4.SlackRing.atPt._proof_2 S p hp)
```

Uses: [`PT4.SlackRing.At`](#def-pt4-slackring-at), [`PT4.SlackRing.NoZero`](#def-pt4-slackring-nozero).

<a id="def-pt4-slackring-bi"></a>
**`PT4.SlackRing.BI`** (line 78). The ring B_I of Theorem J for an ideal I: the polynomials modulo I, with all elements inverted that have no zero on the real zeros of I.

```lean
@[reducible] def PT4.SlackRing.BI : {σ : Type} → Ideal (MvPolynomial σ ℚ) → Type :=
fun {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) ↦ PT4.SlackRing.At Set.univ
```

Uses: [`PT4.SlackRing.At`](#def-pt4-slackring-at).

<a id="def-pt4-slackring-slackeqs"></a>
**`PT4.SlackRing.slackEqs`** (line 85). The equations of the normalized slack matrices: 0 at the incidences, 1 on the forest, all minors of size d + 2.

```lean
def PT4.SlackRing.slackEqs : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) → Set (MvPolynomial (V × PT4.GConv.Fac v) ℚ) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  {f : MvPolynomial (V × PT4.GConv.Fac v) ℚ | ∃ (i : V) (Z : PT4.GConv.Fac v), i ∈ ↑Z ∧ f = MvPolynomial.X (i, Z)} ∪
      {f : MvPolynomial (V × PT4.GConv.Fac v) ℚ |
        ∃ (i : V) (Z : PT4.GConv.Fac v), T.Adj (Sum.inl i) (Sum.inr Z) ∧ f = MvPolynomial.X (i, Z) - 1} ∪
    {f : MvPolynomial (V × PT4.GConv.Fac v) ℚ |
      ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → PT4.GConv.Fac v),
        f = (Matrix.of fun (s l : Fin (d + 1 + 1)) ↦ MvPolynomial.X (a s, b l)).det}
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-slackring-cp"></a>
**`PT4.SlackRing.CP`** (line 90). C_P.

```lean
@[reducible] def PT4.SlackRing.CP : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  MvPolynomial (V × PT4.GConv.Fac v) ℚ ⧸ Ideal.span (PT4.SlackRing.slackEqs v T)
```

Uses: [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-slackring-mk"></a>
**`PT4.SlackRing.mk`** (line 93). The class of a polynomial in C_P.

```lean
def PT4.SlackRing.mk : {V : Type} →
  {d : ℕ} →
    (v : V → Fin d → ℝ) →
      (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) → MvPolynomial (V × PT4.GConv.Fac v) ℚ →ₐ[ℚ] PT4.SlackRing.CP v T :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  Ideal.Quotient.mkₐ ℚ (Ideal.span (PT4.SlackRing.slackEqs v T))
```

Uses: [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.SlackRing.CP`](#def-pt4-slackring-cp).

<a id="def-pt4-slackring-mp"></a>
**`PT4.SlackRing.MP`** (line 96). M(P): the real points of C_P with all entries off the incidences positive.

```lean
def PT4.SlackRing.MP : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) → Set (PT4.SlackRing.CP v T →ₐ[ℚ] ℝ) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  {p : PT4.SlackRing.CP v T →ₐ[ℚ] ℝ |
    ∀ (i : V) (Z : PT4.GConv.Fac v), i ∉ ↑Z → 0 < p ((PT4.SlackRing.mk v T) (MvPolynomial.X (i, Z)))}
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.SlackRing.CP`](#def-pt4-slackring-cp), [`PT4.SlackRing.mk`](#def-pt4-slackring-mk).

<a id="def-pt4-slackring-ap"></a>
**`PT4.SlackRing.AP`** (line 99). A_P: C_P with all elements inverted that have no zero on M(P).

```lean
@[reducible] def PT4.SlackRing.AP : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  PT4.SlackRing.At (PT4.SlackRing.MP v T)
```

Uses: [`PT4.SlackRing.slackEqs`](#def-pt4-slackring-slackeqs), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.SlackRing.MP`](#def-pt4-slackring-mp), [`PT4.SlackRing.CP`](#def-pt4-slackring-cp), [`PT4.SlackRing.At`](#def-pt4-slackring-at).

### File `MarkedFacets/CompactExact.lean`

<a id="def-markedfacets-marked-isexactlyrealized"></a>
**`MarkedFacets.Marked.IsExactlyRealized`** (line 199). The family `F` is realized with the shape space `S` itself: one `4`-polytope `P` with shape space `S`, by a homeomorphism that is regular in both directions, has pairwise disjoint marked facets that are in the joint position `F y` in the realizations of the class with the parameter `y`.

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

### File `MarkedFacets/JointFaces.lean`

<a id="def-markedfacets-marked-faceseverydimension-isfacelist"></a>
**`MarkedFacets.Marked.FacesEveryDimension.IsFaceList`** (line 69). The list `g` of vectors of `ℝ^n` has one vector on each edge of the cone over an `a`-polytope that it spans, and `L` is its face list: `g` spans a space of dimension `a + 1`; the empty set and each single vector are faces; and `L` is the set of all faces.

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
**`MarkedFacets.Marked.FacesEveryDimension.IsSystemOfFaces`** (line 77). `F` is a system of faces of `d`-polytopes; the face `j` has the dimension `a j` and the face list `L j`.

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
**`MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces`** (line 80). `F` is a regular family of systems of faces on `S`, with the fixed face lists `L j`.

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
**`MarkedFacets.Marked.FacesEveryDimension.IsRealized`** (line 84). The family `F` is realized: there are a `d`-polytope `P`, pairwise disjoint marked faces `e j` of `P` of the dimensions `a j`, a model of `S`, that is, a basic set `S'` with a homeomorphism `θ : S' → S` whose coordinates are regular on `S'`, and a homeomorphism `Θ'` from the shape space of `P` onto `S'`, regular in both directions.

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
**`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`** (line 95). `F` and `G` have the same joint class: one linear bijection takes the vectors of `F` to positive multiples of those of `G`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.SameJointClass : {J : Type} →
  {V : J → Type} → {d : ℕ} → ((j : J) → V j → Fin (d + 1) → ℝ) → ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (F G : (j : J) → V j → Fin (d + 1) → ℝ) ↦
  ∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
    ∀ (j : J) (v : V j), 0 < k j v ∧ T (F j v) = k j v • G j v
```

<a id="def-markedfacets-marked-faceseverydimension-inw"></a>
**`MarkedFacets.Marked.FacesEveryDimension.InW`** (line 99). The list `B` of `d × (a j + 1)` matrices is in the space `W(a)`: the columns of each matrix are independent, and for `i ≠ j` the first column of `B i` is not a positive multiple of the first column of `B j`.

```lean
def MarkedFacets.Marked.FacesEveryDimension.InW : {J : Type} →
  {d : ℕ} → {a : J → ℕ} → ((j : J) → Matrix (Fin d) (Fin (a j + 1)) ℝ) → Prop :=
fun {J : Type} {d : ℕ} {a : J → ℕ} (B : (j : J) → Matrix (Fin d) (Fin (a j + 1)) ℝ) ↦
  (∀ (j : J), LinearIndependent ℝ fun (n : Fin (a j + 1)) (i : Fin d) ↦ B j i n) ∧
    ∀ (i j : J), i ≠ j → ∀ (t : ℝ), 0 < t → (fun (x : Fin d) ↦ B i x 0) ≠ t • fun (x : Fin d) ↦ B j x 0
```

<a id="def-markedfacets-marked-faceseverydimension-frame"></a>
**`MarkedFacets.Marked.FacesEveryDimension.frame`** (line 105). The `a j + 1` vectors `M_j = (c_j - p, v_1 - v_0, …, v_(a j) - v_0)`, where the vectors of the face `j` are scaled to `σ = 1`; `σ` is the sum of the forms `l j`, `c_j` is the mean of the face `j`, and `p` is the mean of the points `c_j`.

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
**`MarkedFacets.Marked.FacesEveryDimension.IsContractible`** (line 110). The family `F` is contractible: there are semialgebraic forms `l j`, one vertex flag `v j` of each face, and a continuous semialgebraic basis `R` of `ker σ`, such that the map `B = (B j)` with `M_j = R B_j` is homotopic to one constant in the space `W(a)`, by a semialgebraic homotopy `H`.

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

### File `MarkedFacets/JointPositionSets.lean`

<a id="def-markedfacets-marked-jointpositions-hasmarkedfaces"></a>
**`MarkedFacets.Marked.JointPositions.HasMarkedFaces`** (line 64). `P` is a `d`-polytope with pairwise disjoint marked faces of the types of the polytopes `G j`.

```lean
def MarkedFacets.Marked.JointPositions.HasMarkedFaces : {J : Type} →
  {V : J → Type} →
    {d : ℕ} →
      {r : J → ℕ} → ((j : J) → V j → Fin (r j) → ℝ) → {U : Type} → (U → Fin d → ℝ) → ((j : J) → V j → U) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} {r : J → ℕ} (G : (j : J) → V j → Fin (r j) → ℝ) {U : Type} (P : U → Fin d → ℝ)
    (e : (j : J) → V j → U) ↦
  MarkedFacets.Challenge.IsPolytope P ∧
    (∀ (j : J), Function.Injective (e j)) ∧
      (∀ (i j : J), i ≠ j → ∀ (v : V i) (v' : V j), e i v ≠ e j v') ∧
        (∀ (j : J),
            MarkedFacets.Challenge.IsFace P (Set.range (e j)) ∧
              Module.finrank ℝ ↥(Submodule.span ℝ (Set.range fun (v : V j) ↦ (1, P (e j v)))) = r j + 1) ∧
          ∀ (j : J) (Y : Set (V j)), MarkedFacets.Challenge.IsFace P (e j '' Y) ↔ MarkedFacets.Challenge.IsFace (G j) Y
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface).

<a id="def-markedfacets-marked-jointpositions-inposition"></a>
**`MarkedFacets.Marked.JointPositions.InPosition`** (line 71). The marked faces `e j` of `w` are in the position `F`: one linear bijection takes the vectors `(1, w (e j v))` of all marked faces to positive multiples of the vectors `F j v`.

```lean
def MarkedFacets.Marked.JointPositions.InPosition : {J : Type} →
  {V : J → Type} →
    {d : ℕ} → ((j : J) → V j → Fin (d + 1) → ℝ) → {U : Type} → (U → Fin d → ℝ) → ((j : J) → V j → U) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (F : (j : J) → V j → Fin (d + 1) → ℝ) {U : Type} (w : U → Fin d → ℝ)
    (e : (j : J) → V j → U) ↦
  ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (k : (j : J) → V j → ℝ),
    ∀ (j : J) (v : V j), 0 < k j v ∧ T (1, w (e j v)) = k j v • F j v
```

<a id="def-markedfacets-marked-jointpositions-issetofpositions"></a>
**`MarkedFacets.Marked.JointPositions.IsSetOfPositions`** (line 75). There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` such that `Z` is exactly the set of the positions of the marked faces in all realizations of `P`.

```lean
def MarkedFacets.Marked.JointPositions.IsSetOfPositions : {J : Type} →
  {V : J → Type} →
    {d : ℕ} → {r : J → ℕ} → ((j : J) → V j → Fin (r j) → ℝ) → Set ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} {r : J → ℕ} (G : (j : J) → V j → Fin (r j) → ℝ)
    (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) ↦
  ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U),
    MarkedFacets.Marked.JointPositions.HasMarkedFaces G P e ∧
      Z =
        {F : (j : J) → V j → Fin (d + 1) → ℝ |
          ∃ (w : MarkedFacets.Challenge.Realization P), MarkedFacets.Marked.JointPositions.InPosition F (↑w) e}
```

Uses: [`MarkedFacets.Challenge.IsPolytope`](#def-markedfacets-challenge-ispolytope), [`MarkedFacets.Marked.JointPositions.InPosition`](#def-markedfacets-marked-jointpositions-inposition), [`MarkedFacets.Challenge.IsCombIso`](#def-markedfacets-challenge-iscombiso), [`MarkedFacets.Marked.JointPositions.HasMarkedFaces`](#def-markedfacets-marked-jointpositions-hasmarkedfaces), [`MarkedFacets.Challenge.Realization`](#def-markedfacets-challenge-realization).

<a id="def-markedfacets-marked-jointpositions-issemialgebraicoverrat"></a>
**`MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat`** (line 79). `S` is a finite union of sets, each given by finitely many equations `p = 0` and finitely many strict inequalities `p > 0`, where the `p` are polynomials with rational coefficients.

```lean
def MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (m : ℕ) (P : Fin m → Finset (MvPolynomial ν ℚ)) (Q : Fin m → Finset (MvPolynomial ν ℚ)),
    S = {y : ν → ℝ | ∃ (i : Fin m), (∀ p ∈ P i, (MvPolynomial.aeval y) p = 0) ∧ ∀ p ∈ Q i, 0 < (MvPolynomial.aeval y) p}
```

<a id="def-markedfacets-marked-jointpositions-relativeorientation"></a>
**`MarkedFacets.Marked.JointPositions.relativeOrientation`** (line 83). The relative orientation of the marked facets `i` and `j` in the position `F`, for the vertex flags `v` and `v'`: the sign of `det (F j (v' 0), F i (v 0), …, F i (v (d-1))) * det (F i (v 0), F j (v' 0), …, F j (v' (d-1)))`.

```lean
def MarkedFacets.Marked.JointPositions.relativeOrientation : {J : Type} →
  {V : J → Type} →
    {d : ℕ} → [NeZero d] → ((j : J) → V j → Fin (d + 1) → ℝ) → (i j : J) → (Fin d → V i) → (Fin d → V j) → SignType :=
fun {J : Type} {V : J → Type} {d : ℕ} [NeZero d] (F : (j : J) → V j → Fin (d + 1) → ℝ) (i j : J) (v : Fin d → V i)
    (v' : Fin d → V j) ↦
  SignType.sign
    ((Matrix.of (Fin.cons (F j (v' 0)) fun (n : Fin d) ↦ F i (v n))).det *
      (Matrix.of (Fin.cons (F i (v 0)) fun (n : Fin d) ↦ F j (v' n))).det)
```

<a id="def-markedfacets-marked-jointpositions-isclosedunderbijections"></a>
**`MarkedFacets.Marked.JointPositions.IsClosedUnderBijections`** (line 89). (1) `Z` is not empty, and with `F` it contains each list to which one linear bijection takes `F`, up to positive factors.

```lean
def MarkedFacets.Marked.JointPositions.IsClosedUnderBijections : {J : Type} →
  {V : J → Type} → {d : ℕ} → Set ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) ↦
  Z.Nonempty ∧
    ∀ F ∈ Z,
      ∀ (F' : (j : J) → V j → Fin (d + 1) → ℝ), MarkedFacets.Marked.FacesEveryDimension.SameJointClass F F' → F' ∈ Z
```

Uses: [`MarkedFacets.Marked.FacesEveryDimension.SameJointClass`](#def-markedfacets-marked-faceseverydimension-samejointclass).

<a id="def-markedfacets-marked-jointpositions-eachisaposition"></a>
**`MarkedFacets.Marked.JointPositions.EachIsAPosition`** (line 92). (2) Each `F` in `Z` is the position of marked faces of the types of the `G j` in some `d`-polytope, which can depend on `F`.

```lean
def MarkedFacets.Marked.JointPositions.EachIsAPosition : {J : Type} →
  {V : J → Type} →
    {d : ℕ} → {r : J → ℕ} → ((j : J) → V j → Fin (r j) → ℝ) → Set ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} {r : J → ℕ} (G : (j : J) → V j → Fin (r j) → ℝ)
    (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) ↦
  ∀ F ∈ Z,
    ∃ (U : Type) (x : Fintype U) (P : U → Fin d → ℝ) (e : (j : J) → V j → U),
      MarkedFacets.Marked.JointPositions.HasMarkedFaces G P e ∧ MarkedFacets.Marked.JointPositions.InPosition F P e
```

Uses: [`MarkedFacets.Marked.JointPositions.InPosition`](#def-markedfacets-marked-jointpositions-inposition), [`MarkedFacets.Marked.JointPositions.HasMarkedFaces`](#def-markedfacets-marked-jointpositions-hasmarkedfaces).

<a id="def-markedfacets-marked-jointpositions-isrationallysemialgebraic"></a>
**`MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic`** (line 96). (3) `Z` is semialgebraic over the rational numbers.

```lean
def MarkedFacets.Marked.JointPositions.IsRationallySemialgebraic : {J : Type} →
  {V : J → Type} → {d : ℕ} → Set ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) ↦
  MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat
    {x : ((j : J) × V j) × Fin (d + 1) → ℝ | (fun (j : J) (v : V j) (a : Fin (d + 1)) ↦ x (⟨j, v⟩, a)) ∈ Z}
```

Uses: [`MarkedFacets.Marked.JointPositions.IsSemialgebraicOverRat`](#def-markedfacets-marked-jointpositions-issemialgebraicoverrat).

<a id="def-markedfacets-marked-jointpositions-hasoneorientation"></a>
**`MarkedFacets.Marked.JointPositions.HasOneOrientation`** (line 100). (4) Any two marked facets have, for the same vertex flags, the same relative orientation in all members of `Z`.

```lean
def MarkedFacets.Marked.JointPositions.HasOneOrientation : {J : Type} →
  {V : J → Type} →
    {d : ℕ} →
      [NeZero d] → {r : J → ℕ} → ((j : J) → V j → Fin (r j) → ℝ) → Set ((j : J) → V j → Fin (d + 1) → ℝ) → Prop :=
fun {J : Type} {V : J → Type} {d : ℕ} [NeZero d] {r : J → ℕ} (G : (j : J) → V j → Fin (r j) → ℝ)
    (Z : Set ((j : J) → V j → Fin (d + 1) → ℝ)) ↦
  ∀ (i j : J),
    i ≠ j →
      r i + 1 = d →
        r j + 1 = d →
          ∀ (v : Fin d → V i) (v' : Fin d → V j),
            MarkedFacets.Marked.EveryDimension.IsVertexFlag {Y : Set (V i) | MarkedFacets.Challenge.IsFace (G i) Y} v →
              MarkedFacets.Marked.EveryDimension.IsVertexFlag {Y : Set (V j) | MarkedFacets.Challenge.IsFace (G j) Y}
                  v' →
                ∀ F ∈ Z,
                  ∀ F' ∈ Z,
                    MarkedFacets.Marked.JointPositions.relativeOrientation F i j v v' =
                      MarkedFacets.Marked.JointPositions.relativeOrientation F' i j v v'
```

Uses: [`MarkedFacets.Challenge.IsFace`](#def-markedfacets-challenge-isface), [`MarkedFacets.Marked.JointPositions.relativeOrientation`](#def-markedfacets-marked-jointpositions-relativeorientation), [`MarkedFacets.Marked.EveryDimension.IsVertexFlag`](#def-markedfacets-marked-everydimension-isvertexflag).


## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `marked-facets-v2.4` |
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
git rev-parse 'marked-facets-v2.4^{commit}'
```

2. Compare the files with this guide. This guide lies outside the three folders of Lean files, so it can hold their hashes. The command must print exactly the lines below:

```bash
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain comparator.json formalization.yaml Challenge.lean Solution.lean Library MarkedFacets AuditExtra; do echo "$(git rev-parse "marked-facets-v2.4:$f")  $f"; done
```

```text
35372bce5323ba0aa9f024584ae19bec12c9972f  check.sh
aaaf11d707bc55fcf6b76a369e939fe70b3dc4bf  lakefile.toml
786b7235f99e858fe8ef77a0d9dc716a89a4b708  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
1782909c7c9b22273003fbb95e79b3c220b92066  comparator.json
c7212bfe5614dc95bf76defd1632537052d7f6ae  formalization.yaml
a86c349e7fb01cb16e22001e16246a286ffed421  Challenge.lean
9c69263f640f98e8cc0e844aed26be2fd0fa116d  Solution.lean
e880adf935b5164d528541f5fe3f437df2bea965  Library
ec6bf7827065173804310b48b23f9de9607baec3  MarkedFacets
391c861e157c0510f602fbe775d2e1a79a3b7275  AuditExtra
```

If step 2 agrees, the Lean files, the settings and the check script are the ones that this guide describes, whatever the commit is. Run it before you build. Only the commit hash covers this guide, `README.md` and the licences.
If only step 1 fails, the tag was moved or a different revision was cited; `git log --oneline marked-facets-v2.4` and the changes of this file show what is new. A later revision gets a new tag, as this one did after `marked-facets-v2.3`; a published tag is not moved.

## 5. How to repeat the check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names. On a machine without elan the first two lines below install it. Have 25 GB of free disk and 16 GB of memory. The comparison program below also needs Linux and `bwrap` (package `bubblewrap`).

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y   # only if you have no elan
. "$HOME/.elan/env"                                                # puts lake on the PATH of this shell
git clone https://github.com/latitude441/marked-facets-lean
cd marked-facets-lean
git checkout marked-facets-v2.4
# now compare the hashes of Section 4
lake exe cache get                          # compiled Mathlib
bash check.sh MarkedFacets
bash check.sh AuditExtra                     # the second statements of the main theorems, after the first check
```

The last lines must be `CHECK PASS: MarkedFacets` and `CHECK PASS: AuditExtra`. The script builds the paper and its library, lists the axioms of 600 theorems, and compares the list with `MarkedFacets/AXIOMS.txt`. For `AuditExtra` there are 38 theorems.

The first step prints nothing until the build ends; its progress is in `.lake/build-MarkedFacets.log`. The warnings in that file are about style and old names, not about the proofs. `LEAN_NUM_THREADS=10 bash check.sh MarkedFacets` limits the number of build threads to 10; without it Lean starts one for each processor.

**What was run for `marked-facets-v2.4`, and what was not.** All runs in this table were on 31 December 2026, on a rented Linux machine, on the Lean files of this release with the toolchain and the packages of Section 4 and the compiled Mathlib. A comparison of the hashes of all Lean files showed that the files on that machine and the files of this release are the same.

| Run | Result |
|---|---|
| `lake build` of `Library/` and `MarkedFacets/` (1071 files) | completed, no error (20303 jobs) |
| `lake build` of `AuditExtra/` (8 files) | completed, no error (18548 jobs) |
| `lake build Challenge Solution` | completed, no error (19605 jobs) |
| `lake comparator --config` with the challenge, the solution, the theorem names and the axioms of `comparator.json`, and with the two checkers `con-ron` and `nanoda` of the toolchain named in the configuration | exit code 0: the 14 theorems of `Solution.lean` have the statements of `Challenge.lean` and use no axioms other than the three permitted ones; `con-ron`, `nanoda` and the kernel of Lean accept the proofs; last line `Your solution is okay!` |

In that comparison the sandbox was on, but the machine does not let `bwrap` make a new `/proc` and a new process space. A small script stood in for `bwrap`: it makes a private process space first and then starts `bwrap` with a read-only view of its `/proc`. We did not repeat the test with a wrong statement for this release.

**Not run for this release:** `check.sh`, `AuditExtra/compare.sh`, and `leanchecker`. So no run has compared `AXIOMS.txt` with the converted files; it is the list of `marked-facets-v2.3`. The results of these programs that this section gives are for the earlier releases that it names. The statements and definitions in this guide were printed from the compiled files of `marked-facets-v2.3`. Apart from the module header and the word `public` before the imports, the text of the 1079 Lean files of that release is not changed.

`check.sh` has one change: its pattern for the import lines of `Separate.lean` now also accepts the word `public`. Without it the script would not find the modules that cannot be imported together with the others.

**Line numbers.** The conversion moved the lines of the Lean files, and the line numbers in this guide were computed again for this release. 

**The two files `Challenge.lean` and `Solution.lean` in the root folder.** They are new in `marked-facets-v2.4`, with `comparator.json` and `formalization.yaml`, for the Palomar registry of formal proofs. `Challenge.lean` imports Mathlib only. It repeats the definitions and propositions of `MarkedFacets/Challenge.lean` and states 14 theorems (Theorems A to H and Corollaries 1.1 to 1.4, with Theorem G in two parts and the existence of frame maps) with `sorry` in the place of the proof. `Solution.lean` proves them from `MarkedFacets/Solution.lean`. This command compares the two; it needs `bwrap`, as below:

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

**What it costs.** These figures are for `marked-facets-v2.1`; this release has 27 more files. We built the Lean files of that release from an empty build folder, with 16 build threads on a shared Linux machine with 32 processors that also ran other jobs (load 85 to 130), with the compiled Mathlib in place. It took 23 minutes and 47 seconds of wall time, 134 minutes of user time and 86 minutes of system time, for 1052 Lean files. The build folder has 6.7 GB. Then `check.sh` ran in the same folder with the files of that release and passed. The resident memory of one Lean process was at most 6.0 GB (`Library/Classes/Host.lean`), and that of all Lean processes together at most 6.6 GB, with shared pages counted once; we read these figures every few seconds, so a short peak can be higher. Most files need less than 4 GB. On top of the build folder: 7.3 GB for the compiled Mathlib and its packages, 3.1 GB for the Lean toolchain and 0.5 GB for the download cache, about 18 GB in all; with the exports of the comparison below 19 GB. The same test of `marked-facets-v2` (1048 files), from a clone of the public repository and with 8 threads, took 25 minutes and 47 seconds for the whole of `check.sh`.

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

**A test with a false statement.** Lean must refuse a proof of another statement. We copied the statement of `PT4.SlackRing.theorem_J` (Section 1.17) twice into a new file and gave both copies the proof `theorem_J hd I hI N`. In the second copy we wrote `Fintype.card V < N` in the place of `N < Fintype.card V`. That is false: take `N = 0`; Lean proved this too. Lean accepted the first copy, with the three standard axioms, and refused the second one with the message "Type mismatch". If you repeat this, give your theorems names that these files do not declare: `control`, for example, is taken, and Lean then refuses the file for that reason only.

**Optional: compare the statements with the proofs.** `check.sh` does not need this step. The Lean toolchain has a program for this, `lake comparator`. It checks that each theorem has exactly the statement in the `Challenge.lean` file, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export.

```bash
bash AuditExtra/compare.sh
```

The script does this twice, because the proof of Theorem K cannot be imported together with the others: for the 14 theorems of `MarkedFacets/Solution.lean` with 17 theorems of `AuditExtra/Solution.lean`, and for Theorem K (`AuditExtra/SolutionK.lean`). It first writes a file that states the theorems again, from the two `Challenge.lean` files only. The `sorry` in that file is the place of the proof that the solution must give. The files are in `.lake/compare-main` and `.lake/compare-K`. The last line must be `COMPARE PASS`.

Our run, `bash AuditExtra/compare.sh --paranoid`, was on the Lean files of `marked-facets-v2.3`, with the sandbox. With the option `--paranoid` the program also runs the other checkers that come with this Lean version: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. Each of these five and the kernel of Lean accepted the proofs of the 31 theorems (80,480 declarations) and of Theorem K (46,621 declarations), and both runs ended with `Your solution is okay!`. This is the best answer here to the doubt that the kernel of Lean itself has a fault. As a test we put a wrong statement in the place of a right one, in each of the two runs: that of Theorem I for Theorem J, and that of Theorem A for Theorem K. The program refused both. The exported files need 2 GB of disk.

**The statements that are new in `marked-facets-v2.3`.** `compare.sh` does not have them. We compared 14 of them in the same way in three more runs, each with a file that states them again on top of the files that they use: (R1), the theorem for `d = 4` with its two forms, the example after Theorem J and the two theorems on the ring of Laurent polynomials; `closed_deformation`, Steps 8.d and 9.f and the two theorems of the sentence after Theorem F; and the three theorems of `VertexCountsPrintedLock.lean`. All six programs accepted them (44,680, 56,734 and 44,574 declarations). A changed statement in each of the three runs was refused. The definition `r2` is not a theorem, so the program does not compare it.

**The sandbox, and containers.** In this Lean version `lake comparator` runs on Linux only and needs the program `bwrap` (package `bubblewrap`; on a new Ubuntu image run `apt-get update` first). In most containers (Docker, rented machines) `bwrap` is there but cannot start: "No permissions to create new namespace", and then the last line of the program is `Lean default kernel rejected the solution`, although no kernel has looked at the proof. Then use a real or virtual machine that allows unprivileged user namespaces, or add the option `--inadvisably-no-sandbox`; Lean then prints that the run is not trustworthy, because the sandbox protects the verdict against hostile files. Our run was on a rented machine on which `bwrap` starts, but cannot make a new `/proc`. So we set the variable `COMPARATOR_BWRAP` to a small wrapper that changes one option of the command: in place of a new `/proc` the sandbox gets a read-only view of a fresh private one. All other options are those of Lean. A run with `bwrap` as Lean calls it is still missing.

**Optional: run the kernel again on the compiled files.**

```bash
lake env bash -c '
  find Library MarkedFacets AuditExtra -name "*.lean" | while read -r f; do [ -d "${f%.lean}" ] || echo "${f%.lean}"; done | tr / . | sort > .lake/modules.txt
  xargs -P 4 -I{} sh -c "leanchecker {} > /dev/null 2>&1 || echo FAIL {}" < .lake/modules.txt
  echo "END: $(wc -l < .lake/modules.txt) modules"'

# the one module that the list leaves out, from a folder of its own
B=Library/ThirdParty/Analysis/Normed/Module/Ball
mkdir -p ".lake/one/$(dirname $B)"; cp .lake/build/lib/lean/$B.* ".lake/one/$(dirname $B)/"
LEAN_PATH="$PWD/.lake/one:$(for p in .lake/packages/*/; do printf '%s:' "$PWD/${p}.lake/build/lib/lean"; done)" leanchecker "$(echo $B | tr / .)" && echo "OK $B"
```

Reckon with more than one hour for the first command with `-P 4`. In a test on a shared machine, with 4 to 12 processes, it took 42 minutes. You can raise the number after `-P`. The command prints nothing before the line `END:`, unless a module fails.

We ran this program on all modules of `marked-facets-v2.3`, in the build folder of the check of that release: it accepted each of the 1078 modules of the list and the one module that the list leaves out. A new build does not give the same compiled files byte for byte, so hashes of compiled files are no test. As a test, for an earlier release, we gave the program a file with a false theorem that was added without the kernel; it refused that file. The line `END:` must name 1078 modules, no line may start with `FAIL`, and the last line must be `OK Library/ThirdParty/Analysis/Normed/Module/Ball`. The list leaves this module out, because `leanchecker` takes with a name also the modules in the folder of the same name (here `Ball/Homeomorph.lean`), and for the two together the program ended with a segmentation fault on our machine. Each of the two alone passes.

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof.

**Who wrote and who compared.** AI systems wrote the formal statements, the formal proofs and the hand proofs in the comments. "Reader verdict" in the Lean files, and "Reader" in `CORRESPONDENCE.md`, mean that another AI system, which had not written the statement, read the Lean statement, and that this reading was compared with the sentence in the file or with the printed text. This is not a check by a person. For the main theorems, please compare Section 1 with the paper yourself.

**What the files record.** For each main theorem `CORRESPONDENCE.md` has the verdict of such a reader. It is "the same statement" for all but these: Theorem E, and the clause of Theorem H on a compact `S`, say more in Lean than the print; `Theorem_H` as one statement was read only for `AuditExtra/READERS.md`, and before that its two parts; and `theorem_G_a` was first read when it did not have the last sentence of part (a). Theorem K was read before the paper printed it: "the same statement" as the question that it answers, with the properties of Theorem A (i). A second AI reader, who knew that result, compared it with the printed theorem. Theorem J for every `d ≥ 4` (`theorem_J` and `theorem_J_shape`) was read against the printed theorem, without the proofs: "faithful", and Lean says more, because it has each spanning forest. Before `marked-facets-v2.3` Proposition A.3 was read only for the first claim of (ii), with one more clause in the lock, and the example after Theorem J with the scope that `CORRESPONDENCE.md` gives. One more AI reader read 19 statements for `marked-facets-v2.3` without the proofs, among altered ones: the new ones for Theorem J and its example, those without the hypothesis on closed semialgebraic sets, Proposition A.3 with the lock (H3) as printed, and `theorem_G_a` in its present form. It found the same meaning in all 19 and refused all 12 altered statements; `closed_deformation`, which the paper does not print, it compared with a sentence in words (`AuditExtra/READERS.md`). Many lemmas of `Library/` have no sentence of their own and no verdict.

**A second reading, by two AI readers of different families.** They got the 18 statements of `AuditExtra/Challenge.lean`, mixed with copies in another form and with altered ones, and the printed text, but no proof. Both say that 17 of the 18 are the same as the print. On Theorem C one of them says "not the same", because Lean says more in part (ii). `AuditExtra/READERS.md` has the method, all answers, the faults on the way, and what is still missing: a second formalization by somebody who has not seen this one, a review by a person, and a repetition by another group.

**One published theorem is assumed.** No main theorem and no lettered step uses it. It is a condition in one entry: the text of Section 5 on the connected space `M(P)`, in the case `d = 3`, assumes the theorem of Steinitz in the form of Richter-Gebert and Ziegler (1995) (`SteinitzOpenBall`).

Releases up to `marked-facets-v2.2` assumed one more, for Step 8.d, Step 9.f and the sentence after Theorem F when `S` is not compact: Corollary 9.3.7 of Bochnak, Coste and Roy (1998). What these entries need of it is now proved (`PL.M5.closed_deformation`): a closed semialgebraic set has a continuous semialgebraic deformation inside itself into a compact semialgebraic subset. The points of the subset need not stay fixed; the corollary says more there.

Releases up to `marked-facets-v2.1` had second proofs of Steps 7.a and 7.c that assumed two more published theorems. They are gone; the proofs of these steps have no such hypothesis. At one point each, no formal proof takes the printed route (`CORRESPONDENCE.md`, Steps 7.a and 7.c).

**Printed text without a Lean statement.** Each numbered theorem, corollary, proposition, definition and example and each lettered step has an entry, and each of these entries has the status "proved" or "definition". These limits remain:

- **One sentence before Theorem J has no formal statement**: that another spanning forest gives an isomorphic ring, for every polytope. For the polytopes of Theorem J it follows, because the theorem is proved for each spanning forest.
- **The formula for the number of the vertices has no formal statement.** Theorem K itself is proved. The formula (A.11) for one host and the sum over the hosts in Section 5 are steps inside its formal proof.
- *Some connecting sentences have no Lean statement*, for example the remark after Theorem I (for facets it is Theorem H) and the sentences after Corollaries 1.6 and 1.7. We do not say that the list of `CLAIMS.tsv` is complete for text without a number.
- *An entry can need all its theorems together.* `CORRESPONDENCE.md` marks a theorem WEAKER if it alone says less than the print, and then names the theorem that has the rest.
- *Another route.* The statement (∗) of Section 10 of version 1 is proved without a hypothesis on slabs, by another route than the one printed there (`MarkedFacets.Remarks.star`). The parts (1) to (4) of that proof have their own entries; a few of their sentences occur only inside longer formal proofs.
- *Version 1 only.* Version 2 of the paper does not print Steps 8.e to 8.g, 9.c, 10.a to 10.f and 11.a, Section 10 with (∗), the examples after Definition 11.1, and the sentence on rings of functions in Section 13. Their entries have the words "version 1 only".
- *Two proofs.* The proofs of Theorems E, F and G in `Solution.lean` do not use Theorem H. A deduction from Theorem H is in `StepTwelveContains.lean`; for a compact set `S`, its proofs of Theorems F and G (a) use Step 8.d in place of the last sentence of Theorem H, which the paper uses. `MarkedFacets/PROOF-ROUTES.md` lists the 27 results and lettered steps whose formal proof takes another route, in the whole argument or in at least one step. That of Theorem J is the printed one but for one point: it takes the facts on the real polytope from the author's paper on projectively unique polytopes.
- Credits to other papers and the questions of Section 13 are not claims of the paper, so they are not stated.

**Statements that the paper does not print.** Three rows of `CLAIMS.tsv` have the words "not printed in the paper". They are on joint frame maps for lower faces, in the plane, and at a common vertex.

**Names and universes.** In Lean the names of vertices and faces, and the names of the coordinates, are types of the lowest universe (`Type`). Nothing is lost: all these sets are finite, so one can use numbers as names.

**Where Lean and print differ.** The vectors are `(1, x)` in Lean and `(x, 1)` in print. Some library names have the letters of another numbering, for example `theorem_B` for Theorem C. The numbers of this guide, of `CLAIMS.tsv` and of `CORRESPONDENCE.md` are the printed ones.

**Two sets of definitions.** The theorems of Section 1, except the last eight, use only the definitions of `Challenge.lean`; many entries of `VERIFY-OTHER.md` use those of `Library/`. `Solution.lean` proves each theorem of `Challenge.lean` from the theorem with the definitions of `Library/`, and `SolutionSystems.lean` and `Solution.lean` prove that the two sets of definitions agree.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
