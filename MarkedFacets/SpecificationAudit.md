# Specification audit: the definitions

This file compares each definition of `Challenge.lean`, and the definitions of a star and of a large layout, with the definition of the paper and, where the notion is a standard one, with the usual definition from general knowledge; these definitions were not compared with a textbook (Section 15). It is a reading of definitions. It
does not check proofs; Lean does that. The test examples are stated here; where a test is a theorem in Lean, its name is given. `CORRESPONDENCE.md` compares the theorems with the printed text.

## 1. Result

| No. | Definition | Lean name | Compared with | Mark |
|---|---|---|---|---|
| 1 | polytope with names | `IsPolytope` | the paper, Section 2.1; textbook | SAME WITH A CONVENTION (list of vertices; finiteness is asked in the theorems) |
| 2 | face, facet | `IsFace`, `IsFacet` | the paper, Section 2.1; textbook | SAME (the empty face and the whole polytope are faces) |
| 3 | isomorphism of face lattices | `IsCombIso` | textbook | SAME |
| 4 | projective equivalence | `IsProjIso` | the paper, Section 2.1 | SAME WITH A CONVENTION (the vector `(1, x)` in place of `(x, 1)`) |
| 5 | projectively unique | `ProjectivelyUnique` | the paper, Section 1 (`M(P)` is one point) | SAME (the form with labels) |
| 6 | realization, shape space, class | `Realization`, `ShapeSpace`, `classOf` | the paper, Section 2.1 | SAME |
| 7 | class over a field | `IsOver` | the paper, Section 1 | SAME |
| 8 | marked face with a shape | `IsFaceWithShape` | the paper, Section 2.1 | SAME |
| 9 | restriction map | `IsRestrictionMap` | the paper, Section 1 | SAME (stated as a relation; it fixes the map) |
| 10 | basic set, regular function, regular map | `IsBasic`, `IsRegular`, `IsRegularOn`, `IsRegularMap` | the paper, Section 1 | SAME (one quotient on the whole set) |
| 11 | regular in both directions | `IsBiregular` | the paper, Step 2.a | SAME |
| 12 | semialgebraic set | `IsSemialgebraic` | the paper, before Corollary 1.4 | SAME (real algebraic coefficients) |
| 13 | system of facets, regular family | `IsThreePolytope`, `ArePositionForms`, `IsSystem`, `IsRegularFamily` | the paper, (1.3) | SAME WITH A CONVENTION (names of the facets) |
| 14 | realized family, model | `IsRealized` | the paper, Definition 1.5 | SAME |
| 15 | corner of a 3-polytope | `IsTwoFace`, `IsEdge`, `IsCorner` | the paper, Section 8 | SAME (edges are read from the 2-faces) |
| 16 | joint frame map | `IsChoice`, `scale`, `facetMean`, `centre`, `frame`, `IsJointFrameMap` | the paper, (8.1) and Definition 8.1 | SAME WITH A CONVENTION (any facet can be the first one) |
| 17 | homotopic to one constant | `HomotopicToOneConstant`, `MatrixHomotopicToOneConstant` | the paper, Definition 8.1 | SAME WITH A CONVENTION (direction of time) |
| 18 | frame map of two facets | `IsPairFrameMap` | the paper, Section 1 and (8.2) | SAME WITH A CONVENTION (no projection is needed) |
| 19 | semialgebraic functions and homotopies | `SemialgebraicFunctions`, `SemialgebraicHomotopies` | the paper, Section 1 | SAME |
| 20 | explicit function | `IsExplicit` | the paper, Section 7 | SAME |
| 21 | bounded family | `IsBounded` | the paper, Definition 11.1 | SAME |
| 22 | star | `IsConeOver`, `IsStar` (`Library/LargeLayout/Stars.lean`) | the paper, Definition 4.1 | SAME (any real vector space) |
| 23 | hosts, good star | `IsHostFamily`, `IsNearFamily`, `IsGood` (`Library/LargeLayout/Hosts.lean`) | the paper, Section 4, (H1) to (H3) | SAME WITH A CONVENTION (coordinates of `ℝ^(d+1)`) |
| 24 | large layout | `ContainsCorner`, `IsValid`, `IsEmptyCell`, `IsCap`, `IsLargeLayout`, `HasHostsOfEveryLargeSize` (`Library/LargeLayout/Hosts.lean`) | the paper, Definition A.1 and the text before Proposition A.2 | SAME WITH A CONVENTION (names of the numbers, count from 0) |
| 25 | facet, system and regular family in every dimension | `IsFacetList`, `ArePositionForms`, `IsSystem`, `IsRegularFamily` (`EveryDimension`) | the paper, Section 1.5 and Section 12.1 | SAME WITH A CONVENTION (names of the facets) |
| 26 | realized family in every dimension | `IsRealized` (`EveryDimension`) | the paper, Definition 1.5 | SAME |
| 27 | vertex flag | `IsVertexFlag` | the paper, Section 1.5 | SAME |
| 28 | joint frame map in every dimension | `scale`, `facetMean`, `centre`, `frame`, `IsChoice`, `IsFrameMap` | the paper, Section 12.1 | SAME WITH A CONVENTION (any facet can be the first one) |
| 29 | the space `W_m`, homotopic to one constant | `InW`, `HomotopicToOneConstant` (`EveryDimension`) | the paper, Section 12.1 | SAME WITH A CONVENTION (direction of time) |
| 30 | realized without a model | `IsRealizedWithoutModel`, `IsExactlyRealized` (`CompactEveryDimension`) | the paper, last sentences of Theorems G (a) and H | SAME |
| 31 | normalized slack matrices | `Fac`, `graph`, `SpanForest`, `NF` (`Library/Restrict/`) | the paper, Section 3 | SAME |
| 32 | elements without a zero are inverted | `NoZero`, `At`, `atPt` (`Library/SlackRing/Definitions.lean`) | the paper, text before Theorem J | SAME |
| 33 | the ring `A_P` | `slackEqs`, `CP`, `MP`, `AP` (same file) | the paper, text before Theorem J | SAME WITH A CONVENTION (minors for all maps of numbers) |
| 34 | the ring `B_I` | `BI` (same file) | the paper, text before Theorem J | SAME |

This reading found no hidden hypothesis that makes a printed theorem weaker than its words. Sections 8, 9 and 11 need care.

## 2. How to read the Lean text

- `v : V → Fin d → ℝ` is a list of points of `ℝ^d`. The set `V` holds the names, and `v i k` is the coordinate `k` of the point `i`.
- `σ : V ≃ W` is a bijection, `Θ : X ≃ₜ Y` is a homeomorphism. `Fintype` and `Finite` say that a set is finite. `Prop` means "a statement".
- `ν → ℝ` is the space `ℝ^n` with a finite set `ν` of names of the coordinates. `aeval x f` is the value of the polynomial `f` at `x`. `l ⬝ᵥ x` is the sum of the products `l_a x_a`.
- `unitInterval` is `[0, 1]`.

The definitions 1 to 21 and 25 to 30 are those of `Challenge.lean`, which imports Mathlib only. `Library/` has its own copies. `Solution.lean` proves the theorems for the definitions of `Challenge.lean`; where the
two forms do not unfold to the same term it proves that they are equivalent (`system_iff`, `realized_iff`, `corner_iff`, `choice_iff`, `frameMap_iff`, `pairFrameMap_iff`).

## 3. Polytopes, faces, projective maps (definitions 1 to 5)

**Polytope.** The points span `ℝ^d` as an affine space, and no point is in the convex hull of the others. This is the first sentence of Section 2.1. The definition itself does not ask that the
list is finite. Each theorem asks it: `Finite` or `Fintype` stands beside each set of names. For `d = 0` the only polytope is one point.

**Face.** A set `Z` of names is a face if an affine function is `≥ 0` at all vertices and `0` exactly at the names in `Z`. The function `1` gives the empty face, and the function `0` gives the whole
polytope. The paper writes the faces as sets of names also, and the full set is a face.

**Facet.** A facet is a maximal proper face. For a `d`-polytope with `d ≥ 1` this is a face of dimension `d - 1`.

**Projective equivalence.** A linear bijection of `ℝ × ℝ^d` takes each `(1, v_i)` to a positive multiple of `(1, w_i)`. The paper writes the coordinate `1` at the end. The two forms differ by a
permutation of the coordinates. The positive factors say that the projective map is defined on the whole polytope. A reflection is allowed, as in the paper.

**Projectively unique.** Each isomorphism from the face lattice of `v` to that of a polytope comes from a projective map. After a change of the names by the isomorphism this says that all realizations of `v` are in one
class. So it is the printed notion: the shape space is one point. It is the form with labels. The form without labels, where some projective map is enough, is weaker. In `Challenge.lean` the notion is only in the
conclusion of Corollary 1.1.

**Test.** For the square with the corners (0,0), (1,0), (1,1), (0,1) the face lattice has the empty set, four corners, four sides and the whole square. The square is projectively unique. A regular
pentagon is not: the convex pentagons form a family with two parameters up to projective maps.

## 4. Realizations, shape space, fields (definitions 6 and 7)

A realization is a `d`-polytope in the same `ℝ^d` with the same names and the same faces. It is not asked to be near the given polytope. The topology is that of the coordinates. `ShapeSpace` is
the set of the classes with the quotient topology. `Quot` forms the quotient by the smallest equivalence relation that contains the given relation; the relation is an equivalence relation already
(`classOf_eq`), so two realizations have one class if and only if they are projectively equivalent, name by name.

A class is over `L` if **some** realization in it has all coordinates in `L`. This is the printed definition.

**Test.** For a triangle in the plane the shape space is one point, and it is over `ℚ`.

## 5. Marked faces and restriction (definitions 8 and 9)

`IsFaceWithShape G w e` says three things. The map `e` is injective; its image is a face of `w`; and an injective linear map takes each `(1, G_i)` to a positive multiple of `(1, w_{e(i)})`. The paper takes
the class of the `j`-polytope `(w_{e(i)})` in its affine span. The span of the vectors `(1, w_{e(i)})` has dimension `j + 1` for a face of dimension `j`, so the two forms agree. That `e` takes the faces of `G`
to the faces inside the marked face follows from the linear map, so it is not asked.

`IsRestrictionMap G v e ρ` asks that in every realization `w` of `v` the marked face has the shape of a realization of `G`, and that `ρ` takes the class of `w` to the class of that realization. So
`ρ` is the map `res_e` of the paper, and at most one map has this property.

**Test.** For `v` a square, `G` a segment and `e` a side the restriction map is the only map between two spaces of one point.

## 6. Basic sets, regular functions, semialgebraic sets (definitions 10 to 12)

`IsBasic` has two finite sets of polynomials with rational coefficients, one for the equations and one for the strict inequalities. The empty set is a basic set in this sense. The paper says that all its
basic sets are non-empty. Each theorem of `Challenge.lean` has `S.Nonempty` as a hypothesis or as a part of the conclusion.

`IsRegular` asks for **one** quotient of two polynomials with rational coefficients that is valid on the whole set, with a denominator without a zero there. This is the printed form.

`IsBiregular Θ` has two parts. The coordinates of the point of a class are regular functions of the coordinates of the realization. And there is one realization `W y` in each class whose coordinates are
regular on `S`. This is the form of Step 2.a. The quotient of `ℝ`-valued functions has rational coefficients in both parts.

`IsSemialgebraic` is a finite union of sets that are given by finitely many equations and strict inequalities with real algebraic coefficients. This is the printed form.

**Test.** The set of the `x` with `x^2 = 2` and `x > 0` is basic, and it is one point. On it the function `1/x` is regular. The function `√2` on a one-point set `{0}` is not regular, because its value is not
rational; it is semialgebraic.

## 7. Theorems A to D

- **Theorem A** is one equivalence. For natural numbers `j`, `d` the statements (i) and (ii) both hold for every `j`-polytope if and only if `j < d` and `d ≥ 4`. The printed parts (i), (ii) and (iii) follow.
- **Theorem B** lets `G` have any dimension `r` in the conclusion and asks that the marked face is a facet. The shape forces `r = d - 1`. So the statement is not weaker than the printed one. The second part, for
  `d ≤ 4`, is the negation of the same sentence.
- **Theorem C (ii)** allows marked faces with common vertices, as the paper does. It does not ask that the `G_j` have dimension less than `d`. So the Lean form covers more cases than the printed one. `AuditExtra/TheoremCPrinted.lean` has the printed form.
- **Corollary 1.1** has the dimension `d - 1` as a subtraction of natural numbers. For `d ≥ 4` it is the usual number.
- **Corollary 1.4** writes a list of realizations as one point with the coordinates `(j, i, a)`.
- **Theorem D** has the set `𝓕` of facets as a set of sets of names. The empty set is allowed. The map `e` is defined on the names that are in some member of `𝓕`.

## 8. Systems and realized families (definitions 13 and 14)

```lean
structure IsThreePolytope {A : Type} (L : Set (Set A)) (g : A → Fin 5 → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin 5 → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
```

**In words.** The vectors span a space of dimension 4 in `ℝ^5`. The empty set is a face, so one linear form is positive on all vectors, and the cone over them is pointed. Each single vector is a face, so each
vector is on an extreme ray, and no two are on one ray. `L` is the list of all faces.

**The paper.** "Each `F_j` has one vector on each edge of the cone over a 3-polytope that it spans." This is the same. The face lists are fixed in a family, as in the paper.

**Position forms.** `l_j = 0` on `F_j` and `l_j > 0` on `F_i` for `i ≠ j`. This is (1.3).

**Names of the facets.** The paper numbers the facets from 1 to `m`. Lean names them by a finite set `J` with at least two elements. For two facets `J` is `Fin 2`, with the names 0 and 1 for the first and the second.

**Realized.** `IsRealized` has the parts of Definition 1.5 one by one: a 4-polytope `P`; injective maps `e_j` whose images are pairwise disjoint facets; a basic set `S'`; a homeomorphism `θ` from `S'` to `S` with regular
coordinates; a homeomorphism `Θ'` from the shape space onto `S'`, regular in both directions; and one linear bijection for each realization. The inverse of `θ` is only continuous, as in the paper. `S'` is not asked to be non-empty: it is
non-empty if `S` is.

**Test.** For the two tetrahedra of the introduction with the parameter `t > 1` each member of the family is a system. In Lean: the two tetrahedra of Example 8.2 (`turn_system`) and the three of Example 8.4 (`three_system`) are systems, and the family of Example 8.2 is realized over
the half circle (`half_realized`) and not over the circle (`circle_not_realized`).

## 9. Corners and frame maps (definitions 15, 16 and 18)

**Edges and corners.** The Lean text has only the list of the faces as sets of names. A 2-face is a maximal proper face. Two vertices are the ends of an edge if they are the only vertices on all 2-faces that contain both. For a 3-polytope
these are the usual edges, because each face is the intersection of the 2-faces that contain it. For two vertices with no common 2-face the condition speaks of all vertices, so it is false for a polytope with more than two vertices.
`IsCorner` has the printed words: `ab` is the common edge of two 2-faces `Z₁` and `Z₂`, `ac` is the other edge of `Z₁` at `a`, and `ad` is the other edge of `Z₂` at `a`.

**Scaling.** `scale s x` is `x` divided by the value of the form `s`, with `s = σ = ∑ l_j`. The form `σ` is positive on all vectors of a system with at least two facets, so the division is a true one. Lean gives a
number to a division by 0, but this case does not occur here.

**The four vectors.** `frame` is the list (8.1): `c_j - p`, `b_j - a_j`, `c'_j - a_j`, `d_j - a_j`. Here `c_j` is the mean of the scaled vectors of the facet `j`, and `p` is the mean of the `c_j`.

**The map.** `IsJointFrameMap C L F j0 A` says that for some choice of forms, with coefficients in the class `C`, and of corners the matrices `A_j` satisfy `M_j = M_{j0} A_j`. The columns are the coordinates of the vectors of
`M_j`. The four vectors `M_{j0}` are independent, so the choice fixes the map.

**The first facet.** The paper measures in the first facet. Lean lets any facet `j0` have this part. The theorems hold for each `j0`, so also for the first one.

**Two facets.** For `m = 2` the paper compares the two frames of three edges after a projective map that makes the two facets parallel. In the Lean form the vectors of both frames are differences of points with `σ = 1` on one
facet. On the first of these differences `l_0 = 0` and `σ = 0`, so `l_1 = 0` also. The same holds for the second facet. So both frames are bases of the space `l_0 = l_1 = 0` of dimension 3, and no further map is needed. The matrix is
the one of the paper.

**Existence.** (See also `jointFrameMap_exists_unique` in `Definitions.lean`: the forms and the corners fix the map.) A statement "for each frame map" is true without content if there is no frame map. `FrameMapsExist` excludes this. It is proved in `Solution.lean`. The paper has this fact in the text at (8.1) and in Definition 8.1.

**Test.** For a system of two equal tetrahedra in parallel position with corresponding corners the matrix of the pair is a positive multiple of the matrix `1`.

## 10. Homotopies (definitions 17 and 19)

`HomotopicToOneConstant` asks for a map `H` on `[0,1] × S` into the space `W_m` of the paper: all matrices are invertible, the matrix of the first facet is `1`, and for `i ≠ j` the first column of the matrix `i` is not a positive multiple
of the first column of the matrix `j`. At the time 0 it is one list `K` of matrices on all of `S`; at the time 1 it is the frame map. The paper has the constant at the end of the homotopy. The two forms are the same after `t ↦ 1 - t`.
The value `K` is one value for all of `S`, also if `S` is not connected. The value `K` is in `W_m`, because `S` is not empty in the theorems.

The entries of `H` are in a class of functions. This class is all continuous functions, or the continuous functions with a semialgebraic graph. The paper says that the graph of a semialgebraic homotopy is a semialgebraic
set. A map into a space of matrices has a semialgebraic graph if and only if each entry has one, by the projection theorem of Tarski and Seidenberg. This equivalence is a standard fact, and it is not a theorem of this folder.

In Theorem G (b) the words "a semialgebraic homotopy contracts `S` to a point" are a map `c : [0,1] × S → S` with semialgebraic coordinates, `c(0, y) = y_0` and `c(1, y) = y`. In the last part of `Theorem_G_a`, which the paper does not print, "contractible" is the notion of Mathlib.

**Test.** For `S` a circle a full turn in `GL_3(ℝ)` is not homotopic to one constant (`loop_not` in `Examples.lean`).

## 11. Explicit functions and bounded families (definitions 20 and 21)

`IsExplicit` is the smallest class of functions on `S` that has the regular functions and the real algebraic constants and that is closed under sums, products, inverses of functions without a zero, and square roots of positive
functions. The paper has quotients by functions without a zero; a quotient is a product with an inverse.

`IsBounded` is Definition 11.1: matrices `U(y)` with a determinant that is not 0, positive numbers `k`, all explicit, and one compact set of systems with the same face lists that contains all the changed systems. The compact set is a
set of lists of vectors, so each of its members is a system. A limit of systems that is not a system is not allowed.

**Test.** If `S` is compact, each regular family is bounded: take `U = 1`, `k = 1` and the image of `S` (`compact_bounded` in `Definitions.lean`). A family over an interval that is not bounded: `interval_not_bounded`.

## 12. Stars, hosts and large layouts (definitions 22 to 24)

These definitions are not in `Challenge.lean`, because no theorem there uses them. They use the polytopes, facets, basic sets and regular functions of `Challenge.lean`.

**Star.** `IsStar D h p` has the printed parts: the space has dimension `D + 2`; the set `h = 0`, `p_i ≥ 0` is the cone over a `D`-polytope; the sets with `p_i = 0` are its facets, each for exactly one `i`; the polytope is simple, that is,
each vertex is on exactly `D` facets; and some vector has `h < 0` and `p_i > 0` for all `i`. The paper has `D = d - 1`.

**Hosts.** `IsHostFamily` has (H1), (H2) and (H3) one by one. One table `Z` of vertices and facets serves for all points of `S`. That there are enough vertices is asked in `IsGood` and in `HasHostsOfEveryLargeSize`.

**Large layout.** `IsLargeLayout` has (L1) to (L8) one by one. The printed `b` is `k`, the printed `N_*` is `N`, and `d = r + 4`. The sides are numbered from `0` with the subtraction modulo their number. In (L5) the facets are counted with
`Set.ncard`, which is `0` for an infinite set; `HasHostsOfEveryLargeSize` has finitely many facets. The last sentence of (L8) is a theorem and not a part of the definition.

**Test.** For each `r` there is a star that has hosts of every large size (`exists_large`), so the definitions are not empty. Each such star is good (`HasHostsOfEveryLargeSize.good`).

## 13. Every dimension (definitions 25 to 30)

These definitions are at the end of `Challenge.lean`, in the namespaces `MarkedFacets.Marked.EveryDimension` and `MarkedFacets.Marked.CompactEveryDimension`. Theorem H uses them. They have the names of Sections 8 to 10, with `ℝ^(d+1)` in the place of `ℝ^5` and `d × d` matrices in the place of `4 × 4` matrices.

**Systems and families.** `IsFacetList d L g` is `IsThreePolytope` with the rank `d`: the vectors span a space of dimension `d` in `ℝ^(d+1)`, so they are the vertices of a `(d-1)`-polytope, up to positive factors. `IsRealized d F` is Definition 1.5 with a `d`-polytope. For `d = 4` the regular families and the word "realized" are those of Section 8: `family_four` and `realized_four` in `JointEveryDimension.lean`.

**Vertex flags.** `IsVertexFlag L v`: faces `φ_0 ⊂ ... ⊂ φ_(d-1)`, the last one the whole facet, with `v_i` in `φ_i` and `v_i` not in `φ_(i-1)`. There are `d` faces with proper inclusions, and `φ_0` is not empty. So the dimensions are 0 to `d-1`, and the flag is complete.

**The joint frame map.** `frame` is the list `c_j - p, v_1 - v_0, ..., v_(d-1) - v_0`, with all vectors scaled to `σ = 1`. `IsFrameMap F l v j0 A` says `M_j = M_(j0) A_j` at each point. `InW j0 B` is the space `W_m`: invertible matrices, `B_(j0) = 1`, and first columns that are not positive multiples of each other. `HomotopicToOneConstant` is a homotopy in `W_m` from one constant list, with entries in a class of functions.

**Without a model.** `IsExactlyRealized d F` is Definition 1.5 with `S' = S` and `θ = id`. For `d = 4` it is the notion of the last sentence of Theorem G (a), `IsRealizedWithoutModel`: the two texts differ only in the number `d`, and `exactly_four` in `CompactExactEveryDimension.lean` says the same of the definition in `CompactExact.lean`.

**The number `d`.** `NeZero d` says `d ≠ 0`. Theorem H has `d ≥ 4`, so this is no further condition; it gives the index 0 in `Fin d`.

## 14. The ring of a polytope (definitions 31 to 34)

These definitions are in `Library/SlackRing/Definitions.lean`, `Library/Restrict/Slack.lean` and `Library/Restrict/Lin.lean`. Theorem J (`theorem_J`) uses them. The definitions are for each `d`.

**Normalized slack matrices.** `Fac v` is the type of the facets of `v`. `graph v` joins the vertex `a` to the facet `g` if `a` is not on `g`. `SpanForest T G`: `T` is a subgraph of `G` without cycles, with the same connected components. `NF v T` is the set of the real matrices that are 0 at the incidences, positive elsewhere, 1 at the edges of `T`, and of rank at most `d + 1`. This is the set `S` of Section 3 and, in Theorem J, `M(P)`.

**The equations.** `slackEqs v T` has the equation "entry = 0" for each incidence, "entry = 1" for each edge of `T`, and the determinants for all maps from `d + 2` numbers to the rows and to the columns. A determinant with a repeated row or column is the polynomial 0. `CP v T` is the ring of the polynomials with rational coefficients modulo these equations, without saturation.

**Inverted elements.** A real point of a `ℚ`-algebra is a homomorphism to `ℝ`. `NoZero S` is the set of the elements that are not 0 at any point of `S`, and `At S` is the localization at this set. `MP v T` is the set of the real points of `CP v T` with positive entries off the incidences, and `AP v T` is `At (MP v T)`; this is `A_P`. `BI I` is the ring of the polynomials modulo `I`, localized at the elements without a zero at any real point. The real points of this ring are the real zeros of `I`, so `BI I` is `B_I`.

**Test.** For `I = (t^m)` the only real point is 0, and `BI I` is `ℚ[X]/(X^m)` (`bi_pow`). The points of `MP v T` are the matrices of `NF v T` (`mp_nf`, `nf_mp`).

## 15. Sources and limits

**Compared with the paper.** The definitions of the introduction, of Sections 2, 3, 4, 7, 8, 11 and 12.1, and Definitions 1.5, 4.1, 8.1, 11.1 and A.1.

"Textbook" means the standard definition from general knowledge. It was not compared with a printed textbook.

**Not covered.** Whether the theorems are proved: that is the work of `check.sh`. The definitions that only the steps use are not in `Challenge.lean`;
`CORRESPONDENCE.md` describes them.
