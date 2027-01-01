# Correspondence between the paper and the Lean statements

Paper: *Universality for projective realization spaces of polytopes and the joint position of marked facets*, by W. J. Cahill. In this folder "version 1" is version 1 of the paper, of 28 December 2026. "Version 2" means a longer text that is not published; it does not mean version 2 in the public record of the paper.

For each numbered statement and each lettered step: the printed text, the Lean statement, and every difference between them. `CLAIMS.tsv` is the same list as a table.
Marks: "Reader" is a separate AI reader, which compared a Lean statement with the printed text; SAME, STRONGER, WEAKER and DIFFERENT are its results. "Reader verdict: FAITHFUL" in a comment of a Lean file says that the sentence in words next to it says what the Lean statement says.
"Proved" means that the theorem compiles without `sorry` and uses the axioms `propext`, `Classical.choice` and `Quot.sound` only; see `AXIOMS.txt`.

Hypotheses: no published theorem is a hypothesis. Until `marked-facets-v2.8` the case `d = 3` of the text of Section 5 (`M(P)` is connected) had the theorem of Steinitz, in the form of Richter-Gebert and Ziegler (1995), Definition 2 and Section 2, as the named hypothesis `SteinitzOpenBall`. Since `marked-facets-v2.9` Lean proves this case by another route.

`Statements.lean` and `Separate.lean` have one theorem for each printed statement or part. `Challenge.lean` states Theorems A to H and Corollaries 1.1 to 1.4, and
Definitions 1.5, 8.1 and 11.1 from Mathlib definitions only, and `Solution.lean` proves them. `SpecificationAudit.md` compares the definitions of `Challenge.lean` with the paper.
The definitions of Theorem H, for every dimension d ≥ 4, are at the end of `Challenge.lean`; `JointStatement.lean` compares them with the paper, and `JointEveryDimension.lean` and `CompactExactEveryDimension.lean` have the proof.

The folder `AuditExtra/` states each theorem and corollary of the introduction a second time, written from the printed text, and proves these statements from the theorems of this list. Two AI readers of different families compared the statements with the print; `AuditExtra/READERS.md` has their results. The entries below have the earlier readings.

**What is not formal.** The formula for the number of the vertices of a host, (A.11), has no formal statement. The entries say so.

**Version 1 only.** Version 2 of the paper proves Theorems E, F and G from Theorem H, so it does not print Steps 8.e to 8.g, 9.c, 10.a to 10.f and 11.a, the statement (∗) of Section 10 with its proof, the examples after Definition 11.1, and the sentence on rings of functions after Question 13.4. The entries of these texts begin with the words "Version 1 only", and they quote version 1. The comments of the Lean files also quote version 1 at these places. Two more comments quote an earlier wording of the text: that of `rules_for_slabs` in `Statements.lean` (Step 9.a (c)) and the first comment of `FrameSpaceType.lean` (Section 1.5). The entries here have the printed words. No number of a theorem, step, equation or figure of version 1 has another meaning in version 2. Question 13.4 has a new content: Theorem J answers the old one. Theorem K answers a part of the old Question 13.5.

Five more files have the definitions and the examples: `Definitions.lean` (Definitions 1.5, 8.1 and 11.1), `Examples.lean` with `RotationLoops.lean` (Examples 8.2 to 8.4), `PrintedStar.lean` (Definition 4.1)
and `LargeLayout.lean` (Definition A.1 and Proposition A.2). The definitions and proofs of the last two are in `Library/LargeLayout/` (`Stars.lean` and `Hosts.lean`). A second reading compared the statements of these nine entries with the printed text, without the proofs. The notes name each theorem that says less than
its sentence. The statement (∗) of Section 10 of version 1 is proved by another route than the one printed there; the parts of that proof have their own entries at the end of this file. The questions of the section "Open questions and further directions" are not claims, so they have no entries. Three entries near the end of this file have statements that the paper does not print. The printed text is quoted from version 2 of the paper, except in the entries that say "Version 1 only". Version 2 belongs to the releases `marked-facets-v2.1` and `marked-facets-v2.2`. Formulas can have another layout there.

Six files have further sentences of the text: `RemarkUnique.lean` (the remark after Corollary 1.1), `CompactFamilies.lean` (Section 8.1 and the statement (∗) of Section 10 of version 1), `PairsWithFirst.lean` and
`CompletedSentences.lean` (two facets in Section 8.2, and the remark after Example 8.4), `FullSentences.lean` (sentences in and after Definitions 1.5 and 11.1 and in Examples 8.3 and 8.4) and `ApproximationAllLists.lean`
(Step 7.c for every number of facets). Texts without a number have their entries at the end of this file. For these six files the Lean statements and their definitions were read alone, without the printed text and
the proofs, and then compared with the print. The notes give the result.

Twenty more files have further sentences, examples, tables and a caption without a number: `IntroSentences.lean`, `PentagonFamily.lean`, `ExampleSentences.lean`, `PentagonCrossRatio.lean`, `TwoTetrahedra.lean`,
`EveryContinuousHomotopy.lean` (Section 1), `FormSentences.lean` (Sections 2 and 8), `ConnectedShapes.lean`, `PolygonsConnected.lean`, `AffineShapes.lean`, `FourVertices.lean` (Section 5), `CarrierSentences.lean` (Section 6 and
Step 7.b), `FrustaAndForms.lean` (Section 10 of version 1), `IntervalReason.lean`, `IntervalAllPairs.lean` (Section 11 of version 1), `FrameEveryDimension.lean`, `FrameSmallerFaces.lean`, `FrameVertices.lean`, `FrameData.lean` (statements that the paper does not print) and
`WindowCounts.lean` (Appendix A). Their statements were read and compared in the same way. The first comment of each file has the result for each theorem that was read, and the notes at the end of this file name what is missing.

Nine more files have further claims in the text: `SquareMapCounts.lean`, `CompletionLanguage.lean` (Section 1), `RegularMaps.lean` (Section 2), `CrossRatioNumbers.lean` (Section 4), `ContinuousNullChanges.lean` (Section 10 of version 1),
`FrameNoFacet.lean`, `ThreeFacetsAtAVertex.lean` (statements that the paper does not print), `RimOfTheCapE.lean` and `WindowConditions.lean` (Appendix A). Some further claims have their theorems in `Library/`. Their statements were read and compared in the same
way. "Reader" in these entries is this reading; the words SAME, STRONGER and WEAKER are the result of the comparison with the print.

Six more files prove what was missing in five of these entries: `NormalizedMatrix.lean` (Section 3), `RealizedCrossRatio.lean` (Section 4), `ContinuousSlabs.lean`, `CollarRule.lean` with its first part `CollarCoordinates.lean` (Section 10 of version 1)
and `SquareSystem.lean` (Appendix A.1). Their statements were read and compared in the same way.

Fifteen more files have the statements with the numbers 3.1, 6.1, 6.2, 7.d, 7.1 to 7.4 and 8.5, and the last sentence of Theorem G(a): `MatrixForm.lean` (Corollary 3.1), `RestrictionExamples.lean` and `RestrictionMapExamples.lean`
(Example 6.1), `Towers.lean` (Corollary 6.2), `SmallSimplices.lean` (Step 7.d), `AffineSpaces.lean` (Corollary 7.1), `Hypersurfaces.lean`, `SphericalPolytopes.lean` and `Scribability.lean` (Corollary 7.2), `MarkedPoints.lean` (Corollary 7.3),
`StackedForms.lean` and `StackedPolytopes.lean` (Corollary 7.4), `ThreeSphere.lean` and `ThreeSphereFamily.lean` (Example 8.5), and `CompactExact.lean` (Theorem G(a)). Nine files complete the text of Section 4, of Section 10 of version 1 and of Appendix A.3: `PrintedCrossRatio.lean`,
`EdgewiseDivision.lean`, `EdgewiseShapes.lean`, `PullingByOrder.lean`, `OuterFrusta.lean`, `FrustaPulled.lean`, `SmallCones.lean`, `CollarLengths.lean` and `ColumnOrder.lean`. Their statements were read and compared in the same way.

Ten more files have Corollary 6.3, part (c) of Step 7.c and short claims of the text: `Levels.lean` and `GradedDiagrams.lean` (Corollary 6.3 and the text after it), `ApproximationOnAModel.lean` (Step 7.c(c)), `ShortSentences.lean` (a model of a point in Section 1.5, a simplex after Corollary 7.1,
the frame map of a pair in Section 8.2, the rotation in Example 8.5), `FrameSpaceType.lean` (Section 1.5), `CutShapeNumbers.lean` (after Step 4.d), `FunctionRings.lean` (the section "Open questions and further directions"), and `WindowSentences.lean`, `StarCoordinates.lean` and `StarCoordinatesRational.lean` (Appendix A.5). They were read in the same way.

Four more files have the last clauses of four entries: `SmallSimplicesAll.lean` (Step 7.d), `PathsEveryChoice.lean` (the text on paths after Corollary 6.3), `CollarSecant.lean` (the use of the rule for the collars in Section 10 of version 1) and `PlacesOfColumns.lean` (Appendix A.3).
A separate AI reader read their statements in the same way. An entry is "proved" if all its theorems together have every printed clause, also if one of them alone is WEAKER.

Ten more files belong to the text of Sections 1.5 and 12.1 and of Section 10 of version 1. `JointFrameContinuous.lean` and `TameFrameMap.lean` have the continuity of the joint frame map and the tame families (Sections 1.5 and 12.1).
`ConicDivisions.lean`, `NewFans.lean`, `NewFanTable.lean`, `GrowthStraight.lean` and `ConesApart.lean` have part (4) of the proof of (∗) in Section 10 of version 1; `FaceFan.lean`, `CollaredPolytope.lean` and `PartThree.lean` have the fans of part (3), by a route that the paper does not print.
A separate AI reader read their statements in the same way. DIFFERENT marks a step that the paper does not print.

Sixteen more files belong to Section 12 and to five earlier entries. `StepTwelve.lean` with its first part `StepTwelveMoves.lean` (Steps 12.a to 12.c), `FanSteps.lean` (Steps 12.d and 12.f), `AverageOfAbsoluteValues.lean` (Step 12.e), `ConeSteps.lean` (Steps 12.g, 12.j and 12.k),
`SlabsFramesRefinements.lean` (Steps 12.h and 12.i), `SystemSteps.lean` (Steps 12.l, 12.o and 12.p), `StepTwelveFour.lean` and `StepTwelveContains.lean` (the case d = 4), `FiniteTowers.lean` (Corollary 6.2), `TurnClasses.lean` (Example 8.3), `RemarkDeformation.lean` (the remark after Example 8.4),
`StarCoordinatesRegular.lean` and `StarCoordinatesWhole.lean` (the coordinates for stars in Appendix A.5), `WindowDrawn.lean` and `WindowWords.lean` (the caption of the window figure). Their statements were read and compared in the same way.

Eight more files belong to Section 12 and to Section 10 of version 1. `SmallConeSteps.lean` has Steps 12.m and 12.n, and `SystemsEveryDimension.lean` has the systems and their forms in every dimension (Section 12.1). `StarBoxes.lean`, `StarFans.lean`, `StarProjection.lean`, `SecondEnd.lean`, `BoxAndFamily.lean` and `Joined.lean`
have parts (1) to (3) of the proof of (∗) in Section 10 of version 1. Their statements were read and compared in the same way.

`SolutionSystems.lean` compares the notions of Theorems E, F and G with those of `Library/`, for `Solution.lean`. `SlackShapeSpace.lean` has the end of the proof of Section 3 as one homeomorphism, and `WalkContinuous.lean` has Step 12.b for families that are only continuous.

`CompactExactEveryDimension.lean` has the last sentence of Theorem H, on a compact set `S`, and the sentence on it in the section "Open questions and further directions".

`JointFaces.lean` has the definitions for marked faces of any dimensions and Theorem I, `IndependentFaces.lean` has Corollary 1.6, and `ModelNeeded.lean` has Example 12.1. Theorem I and Corollary 1.6 are not in `Challenge.lean`. A separate AI reader compared their statements, without the names, the comments and the proofs, with the printed text beside them.

`RingsOfPolytopes.lean` has no declarations. It imports the theorems on Theorem J, for every `d ≥ 4`, and on the example after it, which are in `Library/SlackRing/`, and compares them with the paper. `VertexCountsPrintedLock.lean` has Proposition A.3 with the lock (H3) as printed, and `VertexCountsNearStars.lean` has the first claim of (ii) for a lock with one more clause. `VertexCounts.lean` with the folder `VertexCountSteps/` has Theorem K, and the statements for Proposition A.3. They are not in `Challenge.lean`.

`JointPositionSets.lean` with the folder `JointPositionSteps/` has Corollary 1.7, and `TouchingFaces.lean` with the folder `TouchingFaceSteps/` has the statement of Section 7.1 on marked faces that may touch. They are not in `Challenge.lean`. A separate AI reader compared their statements and definitions with the printed text.

The theorems of `Statements.lean`, `Separate.lean` and `Solution.lean`, the second proofs in `ShortProofs/`, and the theorems whose first reading was made against other words of the text or gave WEAKER were read again by a separate reader:
the Lean statement and its definitions first, then the printed statement, without the proofs. The notes that begin with "Reader, against the printed text" give the result.

Proofs: each theorem of `Statements.lean` has a proof in `Library/`. For 25 statements the folder `ShortProofs/` has a second proof of the same statement, written along the proof
that the paper prints. The last note of each such entry below names it and says where it differs from the print, and `CLAIMS.tsv` lists it in the column `second_proof`. Where the
text uses another statement of the paper, a file of `ShortProofs/` can use the proof of that statement in `Library/`.
`ShortProofs/SameStatements.lean` compares the statements with those of `Statements.lean`.

Extracts: most files of `Library/` are extracts of larger files. Such a file holds only declarations that the theorems of the paper use, with few exceptions.


## Theorem A

Printed text:

> Let $j<d$ and $d\ge4$, and let $G$ be a $j$-polytope.
>
> **(i)** Let $S$ be a non-empty basic set, let $F_y$, $y\in S$, be realizations of $G$ whose coordinates are regular on $S$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, a list $e$ of vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the following properties. In every realization $w$ of $P$ the list $e$ is the list of the vertices of a face, and a projective map takes this face to $F_y$, $y=\Theta([w])$, vertex by vertex. For each subfield $L$ of $\mathbb R$ a class is over $L$ if and only if its image under $\Theta$ has all coordinates in $L$.
>
> **(ii)** Let $P$ be a $d$-polytope, and let $e$ be a list of vertices of $P$ that is the list of the vertices of a face projectively equivalent to a realization of $G$, vertex by vertex. Then there are a non-empty basic set $S$, realizations $F_y$ of $G$ whose coordinates are regular on $S$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the two properties at the end of (i), on the marked face and on subfields, for these $P$ and $e$.
>
> **(iii)** The range is exact. Let now $j$ and $d$ be any natural numbers, without the hypotheses of the first line. The statements (i) and (ii) both hold for every $j$-polytope $G$ if and only if $j<d$ and $d\ge4$.

Status: proved. Lean: `MarkedFacets.face_theorem`; in `Challenge.lean`: `Theorem_A`.

In `Challenge.lean`:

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

In `Statements.lean`:

```lean
theorem face_theorem : FaceTheorem
```

Definition used:

```lean
def FaceTheorem : Prop := ∀ j d : ℕ, OneFace j d ↔ j < d ∧ 4 ≤ d
-- in Library.FaceExactDim.Defs
```

Definition used:

```lean
def OneFace (j d : ℕ) : Prop := FaceOccurs j d ∧ FaceOnly j d
-- in Library.FaceExactDim.Defs
```

Differences and notes:

- One Lean equivalence for all `j` and `d` gives (i), (ii) and the range (iii).
- Reader, against the printed text: `face_theorem`, `Solution.theorem_A` SAME.

## Theorem B (restriction maps)

Printed text:

> Let $d\ge5$. For all non-empty basic sets $S$, $T$ and every regular map $f\colon S\to T$ there are a $d$-polytope $P$ with a marked facet $e$ of the type of a polytope $G$ and homeomorphisms $\Theta\colon\mathcal M(P)\to S$ and $\Psi\colon\mathcal M(G)\to T$, regular in both directions, with $\Psi\circ\mathrm{res}_e=f\circ\Theta$. For $d\le4$ this is false.

Status: proved. Lean: `MarkedFacets.corollary_maps`; in `Challenge.lean`: `Theorem_B`.

In `Challenge.lean`:

```lean
def EveryMapIsARestriction (d : ℕ) : Prop :=
  ∀ (n m : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin m → ℝ)), IsBasic S → S.Nonempty → IsBasic T → T.Nonempty → ∀ f : S → T, IsRegularMap f →
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace G ≃ₜ T)
      (ρ : ShapeSpace P → ShapeSpace G),
      IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRestrictionMap G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ ∀ c, Ψ (ρ c) = f (Θ c)

def Theorem_B : Prop := (∀ d, 5 ≤ d → EveryMapIsARestriction d) ∧ ∀ d, d ≤ 4 → ¬ EveryMapIsARestriction d
```

In `Statements.lean`:

```lean
theorem corollary_maps : (∀ d, 4 ≤ d → MapsI d) ∧ (∀ d, 5 ≤ d → MapsII d) ∧ ∀ d, d ≤ 4 → ¬ MapsII d
```

Definition used:

```lean
def MapsI (d : ℕ) : Prop := ∀ (n : ℕ) (S : Set (Fin n → ℝ)), Basic S → S.Nonempty → ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
  ∀ (k : Fin m → ℕ) (T : ∀ j, Set (Fin (k j) → ℝ)) (Ψ : ∀ j, Cls (G j) ≃ₜ T j), (∀ j, Biregular (Ψ j).toEquiv) → ∀ f : ∀ j, S → T j, (∀ j, RegMap (f j)) →
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls P ≃ₜ S) (res : ∀ j, Cls P → Cls (G j)), IsPolytope P ∧ Apart e ∧ Biregular Θ.toEquiv ∧
      ∀ j, IsRes (G j) P (e j) (res j) ∧ ∀ c, Ψ j (res j c) = f j (Θ c)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def MapsII (d : ℕ) : Prop := ∀ (n k : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin k → ℝ)), Basic S → S.Nonempty → Basic T → T.Nonempty → ∀ f : S → T, RegMap f →
  ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : Cls P ≃ₜ S) (Ψ : Cls G ≃ₜ T) (res : Cls P → Cls G),
    IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRes G P e res ∧ Biregular Θ.toEquiv ∧ Biregular Ψ.toEquiv ∧ ∀ c, Ψ (res c) = f (Θ c)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
-- in Library.Restriction.Defs
```

Definition used:

```lean
def RegMap {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : S → T) : Prop := ∀ k, Reg (Subtype.val : S → m → ℝ) fun x => (p x).1 k
-- in Library.Polytopes.EveryRegularMapIsAFacetMap
```

Definition used:

```lean
def IsRes {I V : Type} {r d : ℕ} (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : Cls v → Cls q) : Prop :=
  ∀ w : Real v, (∃ G : Real q, FaceAs G.1 w.1 e) ∧ ∀ G : Real q, FaceAs G.1 w.1 e → ρ (cl w) = cl G
-- in Library.Polytopes.EveryRegularMapIsAFacetMap
```

Definition used:

```lean
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
-- in Library.FinitelyManyFacets.Main
```

Differences and notes:

- The theorem is the last two of the three parts of `corollary_maps`: `MapsII d` for `d ≥ 5`, and its negation for each `d ≤ 4`.
- Reader, against the printed text: `corollary_maps`, `Solution.theorem_B` SAME.

## Corollary 1.1

Printed text:

> Let $d\ge4$, and let $G$ be a $(d-1)$-polytope that is projectively equivalent to one with real algebraic coordinates. There is a projectively unique $d$-polytope with a facet that is projectively equivalent to $G$ in every realization.

Status: proved. Lean: `MarkedFacets.theoremADim`; in `Challenge.lean`: `Corollary_1_1`.

In `Challenge.lean`:

```lean
def Corollary_1_1 : Prop :=
  ∀ d, 4 ≤ d → ∀ (I : Type) [Fintype I] (G : I → Fin (d - 1) → ℝ), IsPolytope G →
    (∃ G' : I → Fin (d - 1) → ℝ, IsPolytope G' ∧ IsProjIso G G' (Equiv.refl I) ∧ ∀ i a, IsAlgebraic ℚ (G' i a)) →
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V),
        IsPolytope P ∧ ProjectivelyUnique P ∧ IsFacet P (Set.range e) ∧ ∀ w : Realization P, IsFaceWithShape G w.1 e
```

In `Statements.lean`:

```lean
theorem theoremADim : TheoremADim
```

Definition used:

```lean
def TheoremADim : Prop := ∀ d, 4 ≤ d → TheoremA d
-- in Library.FacetAllDim.Def
```

Definition used:

```lean
def TheoremA (d : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (G : I → Fin (d - 1) → ℝ), AlgPoly G →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : I → V),
      IsPolytope v ∧ ProjectivelyUnique v ∧ IsFacet v (Set.range e) ∧ ∀ c : Cls v, Restr v e c G
-- in Library.FacetAllDim.Def
```

Differences and notes:

- The Lean statement says "projectively unique" for the labelled polytope.
- Reader, against the printed text: `theoremADim`, `Solution.corollary_1_1` SAME.

## Theorem C

Printed text:

> Let $d\ge4$, and let $G_1,\dots,G_m$, $m\ge0$, be polytopes of dimensions less than $d$.
>
> **(i)** Let $S$ be a non-empty basic set, let $F_{j,y}$, $y\in S$, be realizations of $G_j$ whose coordinates are regular on $S$, $1\le j\le m$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, pairwise disjoint lists $e_1,\dots,e_m$ of vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that in every realization $w$ of $P$ each $e_j$ is the list of the vertices of a face that is projectively equivalent to $F_{j,y}$, $y=\Theta([w])$, vertex by vertex.
>
> **(ii)** Conversely, let $P$ be a $d$-polytope with marked faces $e_1,\dots,e_m$ that are projectively equivalent to realizations of $G_1,\dots,G_m$. These faces may have common vertices. Then there are a non-empty basic set $S$, realizations $F_{j,y}$ of $G_j$ whose coordinates are regular on $S$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that in every realization $w$ of $P$ each $e_j$ is projectively equivalent to $F_{j,y}$, $y=\Theta([w])$, vertex by vertex.
>
> For no $d\le3$ does (i) hold for all data.

Status: proved. Lean: `MarkedFacets.theorem_B`; in `Challenge.lean`: `Theorem_C`.

In `Challenge.lean`:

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

In `Statements.lean`:

```lean
theorem theorem_B : (∀ d, 4 ≤ d → BOccurs d ∧ BOnly d) ∧ ∀ d, d ≤ 3 → ¬ BOccurs d
```

Definition used:

```lean
def BOccurs (d : ℕ) : Prop := ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)), Basic S → S.Nonempty → ∀ F : ∀ j, S → Real (G j), (∀ j i a, Reg (Subtype.val : S → Fin n → ℝ) fun y => (F j y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ Apart e ∧ Biregular Θ.toEquiv ∧
      ∀ (w : Real P) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def BOnly (d : ℕ) : Prop := ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (G j)) →
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Real (G j), FaceAs G'.1 P (e j)) →
    ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Real (G j)) (Θ : Cls P ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → Fin n → ℝ) fun y => (F j y).1 i a) ∧ Biregular Θ.toEquiv ∧
      ∀ (w : Real P) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
-- in Library.Restriction.Defs
```

Definition used:

```lean
def FaceAs {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, G i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))
-- in Library.Restriction.Defs
```

Differences and notes:

- (ii) holds in Lean for each `d` and without the bound on the dimensions of the faces.
- Scope of (ii): the paper asks in both parts that the dimensions of the $G_j$ are less than $d$. `OnlyFamiliesOccur` does not have this condition, so the Lean statement of (ii) says more than the print. `AuditExtra/TheoremCPrinted.lean` deduces the printed form (`AuditExtra.TheoremC.theorem_C_printed`).
- Reader, against the printed text: `theorem_B`, `Solution.theorem_C` SAME.

## Corollary 1.2

Printed text:

> Let $d\ge4$, let $m\ge0$, and let $S$ be a non-empty basic set. For $1\le j\le m$ let $G_j$ be a polytope of dimension less than $d$, let $\Psi_j\colon\mathcal M(G_j)\to T_j$ be a homeomorphism onto a set in some $\mathbb R^{n_j}$ that is regular in both directions, and let $f_j\colon S\to T_j$ be regular. There are a $d$-polytope $P$ with pairwise disjoint marked faces $e_j$ of the types of $G_j$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with $\Psi_j\circ\mathrm{res}_{e_j}=f_j\circ\Theta$ for all $j$.

Status: proved. Lean: `MarkedFacets.corollary_maps`; in `Challenge.lean`: `Corollary_1_2`.

In `Challenge.lean`:

```lean
def Corollary_1_2 : Prop :=
  ∀ d, 4 ≤ d → ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty →
    ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
      ∀ (k : Fin m → ℕ) (T : ∀ j, Set (Fin (k j) → ℝ)) (Ψ : ∀ j, ShapeSpace (G j) ≃ₜ T j), (∀ j, IsBiregular (Ψ j)) →
        ∀ f : ∀ j, S → T j, (∀ j, IsRegularMap (f j)) →
          ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : ShapeSpace P ≃ₜ S) (res : ∀ j, ShapeSpace P → ShapeSpace (G j)),
            IsPolytope P ∧ PairwiseDisjoint e ∧ IsBiregular Θ ∧ ∀ j, IsRestrictionMap (G j) P (e j) (res j) ∧ ∀ c, Ψ j (res j c) = f j (Θ c)
```

In `Statements.lean`:

```lean
theorem corollary_maps : (∀ d, 4 ≤ d → MapsI d) ∧ (∀ d, 5 ≤ d → MapsII d) ∧ ∀ d, d ≤ 4 → ¬ MapsII d
```

Definition used:

```lean
def MapsI (d : ℕ) : Prop := ∀ (n : ℕ) (S : Set (Fin n → ℝ)), Basic S → S.Nonempty → ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
  ∀ (k : Fin m → ℕ) (T : ∀ j, Set (Fin (k j) → ℝ)) (Ψ : ∀ j, Cls (G j) ≃ₜ T j), (∀ j, Biregular (Ψ j).toEquiv) → ∀ f : ∀ j, S → T j, (∀ j, RegMap (f j)) →
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls P ≃ₜ S) (res : ∀ j, Cls P → Cls (G j)), IsPolytope P ∧ Apart e ∧ Biregular Θ.toEquiv ∧
      ∀ j, IsRes (G j) P (e j) (res j) ∧ ∀ c, Ψ j (res j c) = f j (Θ c)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def MapsII (d : ℕ) : Prop := ∀ (n k : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin k → ℝ)), Basic S → S.Nonempty → Basic T → T.Nonempty → ∀ f : S → T, RegMap f →
  ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : Cls P ≃ₜ S) (Ψ : Cls G ≃ₜ T) (res : Cls P → Cls G),
    IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRes G P e res ∧ Biregular Θ.toEquiv ∧ Biregular Ψ.toEquiv ∧ ∀ c, Ψ (res c) = f (Θ c)
-- in Library.MarkedFacetSteps.MarkedFaces
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
-- in Library.Restriction.Defs
```

Definition used:

```lean
def RegMap {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : S → T) : Prop := ∀ k, Reg (Subtype.val : S → m → ℝ) fun x => (p x).1 k
-- in Library.Polytopes.EveryRegularMapIsAFacetMap
```

Definition used:

```lean
def IsRes {I V : Type} {r d : ℕ} (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : Cls v → Cls q) : Prop :=
  ∀ w : Real v, (∃ G : Real q, FaceAs G.1 w.1 e) ∧ ∀ G : Real q, FaceAs G.1 w.1 e → ρ (cl w) = cl G
-- in Library.Polytopes.EveryRegularMapIsAFacetMap
```

Definition used:

```lean
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
-- in Library.FinitelyManyFacets.Main
```

Differences and notes:

- The first of the three parts of the Lean theorem. The other two are Theorem B.
- Reader, against the printed text: `Solution.corollary_1_2` SAME.

## Corollary 1.3

Printed text:

> Let $d\ge4$, let $G$ be a polytope of dimension less than $d$, and let $K_1,\dots,K_k$, $k\ge1$, be subfields of $\mathbb R$ of finite degree over $\mathbb Q$. Let $F_i$ be a realization of $G$ with all coordinates in $K_i$. There is a $d$-polytope $P$ with a marked face of the type of $G$ such that $\mathcal M(P)$ has exactly $k$ elements $c_1,\dots,c_k$, the marked face is projectively equivalent to $F_i$ in every realization in the class $c_i$, and $c_i$ is over a subfield $L$ of $\mathbb R$ if and only if $K_i\subseteq L$.

Status: proved. Lean: `MarkedFacets.corollary_C`; in `Challenge.lean`: `Corollary_1_3`.

In `Challenge.lean`:

```lean
def Corollary_1_3 : Prop :=
  ∀ d k : ℕ, 4 ≤ d → 1 ≤ k → ∀ K : Fin k → Subfield ℝ, (∀ i, FiniteDimensional ℚ (K i)) →
    ∀ (I : Type) [Finite I] (r : ℕ) (G : I → Fin r → ℝ), r < d → IsPolytope G → ∀ F : Fin k → Realization G, (∀ i x a, (F i).1 x a ∈ K i) →
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (c : Fin k ≃ ShapeSpace P), IsPolytope P ∧
        (∀ i (w : Realization P), classOf w = c i → IsFaceWithShape (F i).1 w.1 e) ∧ ∀ i (L : Subfield ℝ), IsOver (c i) L ↔ K i ≤ L
```

In `Statements.lean`:

```lean
theorem corollary_C : FieldsTheorem ∧ LeastFields
```

Definition used:

```lean
def FieldsTheorem : Prop :=
  ∀ (d k : ℕ), 4 ≤ d → 1 ≤ k → ∀ (K : Fin k → Subfield ℝ), (∀ i, FiniteDimensional ℚ (K i)) → ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ), (∀ j, r j < d) →
    ∀ F : Fin k → ∀ j, I j → Fin (r j) → ℝ, (∀ i j, IsPolytope (F i j)) → (∀ i i' j, IsCombIso (F i j) (F i' j) (Equiv.refl _)) →
      (FieldsPrescribed d k K J I r F ↔ ∀ i j, ∃ G : I j → Fin (r j) → ℝ, (∀ x a, G x a ∈ K i) ∧ IsProjIso (F i j) G (Equiv.refl _))
-- in Library.MarkedFaces.NumberFields
```

Definition used:

```lean
def LeastFields : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → Finite (Cls v) → ∀ c : Cls v, ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, Over c L ↔ K ≤ L
-- in Library.MarkedFaces.NumberFields
```

Definition used:

```lean
def FieldsPrescribed (d k : ℕ) (K : Fin k → Subfield ℝ) (J : Type) (I : J → Type) (r : J → ℕ) (F : Fin k → ∀ j, I j → Fin (r j) → ℝ) : Prop :=
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (c : Fin k ≃ Cls v),
    N < Fintype.card V ∧ IsPolytope v ∧ NoSym v ∧ Nonempty (Cls0 v ≃ Fin k) ∧ (∀ i (L : Subfield ℝ), Over (c i) L ↔ K i ≤ L) ∧ Apart e ∧ ∀ i j (w : Real v), cl w = c i → FaceAs (F i j) w.1 (e j)
-- in Library.MarkedFaces.NumberFields
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Over {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (c : Cls v) (L : Subfield ℝ) : Prop := ∃ w : Real v, cl w = c ∧ ∀ x i, w.1 x i ∈ L
-- in Library.Restriction.Defs
```

Differences and notes:

- The Lean theorem is for a list of marked faces. The printed statement is the case of one face.
- Reader, against the printed text: `Solution.corollary_1_3` SAME. `corollary_C` STRONGER: several marked faces at once, an equivalence, any N; its second part is the sentence on least fields after the corollary.

## Corollary 1.4

Printed text:

> Let $d\ge4$, let $G_1,\dots,G_m$ be polytopes of dimensions less than $d$, and let $X\subseteq\mathcal M(G_1)\times\dots\times\mathcal M(G_m)$. There is a $d$-polytope $P$ with pairwise disjoint marked faces of the types of $G_1,\dots,G_m$ whose shapes, in all realizations of $P$, are together exactly the lists in $X$, if and only if $X$ is not empty and the set of all lists of realizations of $G_1,\dots,G_m$ with classes in $X$ is semialgebraic.

Status: proved. Lean: `MarkedFacets.corollary_sets`; in `Challenge.lean`: `Corollary_1_4`.

In `Challenge.lean`:

```lean
def Corollary_1_4 : Prop :=
  ∀ d, 4 ≤ d → ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ X : Set (∀ j, ShapeSpace (G j)),
      (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ PairwiseDisjoint e ∧
        (∀ (w : Realization P) j, ∃ G' : Realization (G j), IsFaceWithShape G'.1 w.1 (e j)) ∧
        {c | ∃ w : Realization P, ∀ j, ∃ G' : Realization (G j), classOf G' = c j ∧ IsFaceWithShape G'.1 w.1 (e j)} = X) ↔
      X.Nonempty ∧ IsSemialgebraic {z : (Σ j, I j × Fin (r j)) → ℝ | ∃ w : ∀ j, Realization (G j), (fun j => classOf (w j)) ∈ X ∧ ∀ j i a, (w j).1 i a = z ⟨j, i, a⟩}
```

In `Statements.lean`:

```lean
theorem corollary_sets (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (hr : ∀ j, r j < d) (G : ∀ j, I j → Fin (r j) → ℝ) (hG : ∀ j, IsPolytope (G j)) (X : Set (∀ j, Cls (G j))) :
    (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ Apart e ∧ (∀ (w : Real P) j, ∃ G' : Real (G j), FaceAs G'.1 w.1 (e j)) ∧
      {c | ∃ w : Real P, ∀ j, ∃ G' : Real (G j), cl G' = c j ∧ FaceAs G'.1 w.1 (e j)} = X) ↔ X.Nonempty ∧ SemiAlgA (Lists X)
```

Differences and notes:

- Semialgebraic sets are given by polynomials with real algebraic coefficients. The library proves that these are the same sets as with rational coefficients (`semiAlgA_iff`).
- Reader, against the printed text: `corollary_sets`, `Solution.corollary_1_4` SAME. The second proof `RealizationSets.corollary_sets` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.RealizationSets.corollary_sets` in `ShortProofs/RealizationSets.lean`, with the same statement. It follows the printed proof.

## Theorem D

Printed text:

> Let $d\ge4$, let $S$ be a non-empty basic set, and let $X_y$, $y\in S$, be $d$-polytopes with the same names and the same faces whose coordinates are regular on $S$. Let $\mathcal F$ be a set, possibly empty, of pairwise disjoint facets of the $X_y$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, an injective map $e$ from the set of all vertices of the facets in $\mathcal F$ to the set of the vertices of $P$, and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the following properties.
>
> **(a)** For $F\in\mathcal F$ the set $e(F)$ is a facet of $P$, and $e$ takes the faces of $F$ to faces of $P$.
>
> **(b)** Let $w$ be any realization of $P$, and $y=\Theta([w])$. One linear bijection of $\mathbb R^{d+1}$ takes the vector $(X_{y,a},1)$ to a positive multiple of $(w_{e(a)},1)$ for all vertices $a$ of the facets in $\mathcal F$ together.

Status: proved. Lean: `MarkedFacets.one_lattice`; in `Challenge.lean`: `Theorem_D`.

In `Challenge.lean`:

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

In `Statements.lean`:

```lean
theorem one_lattice (d : ℕ) (hd : 4 ≤ d) (n : ℕ) (S : Set (Fin n → ℝ)) (hS : Basic S) (ne : S.Nonempty) (A : Type) [Finite A] (X : S → A → Fin d → ℝ)
    (Xr : ∀ a k, Reg (Subtype.val : S → Fin n → ℝ) fun y => X y a k) (hX : ∀ y, IsPolytope (X y)) (Xf : ∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z)
    (F : Set (Set A)) (hF : ∀ y, ∀ G ∈ F, IsFacet (X y) G) (dis : ∀ G ∈ F, ∀ G' ∈ F, G ≠ G' → Disjoint G G') (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ F, a ∈ G} → V) (Θ : Cls P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ Function.Injective e ∧ Biregular Θ.toEquiv ∧
      (∀ G ∈ F, IsFacet P (e '' {a | a.1 ∈ G}) ∧ ∀ y, ∀ Z ⊆ G, IsFace (X y) Z → IsFace P (e '' {a | a.1 ∈ Z})) ∧
      ∀ w : Real P, ∃ (T : Eh d ≃ₗ[ℝ] Eh d) (c : {a // ∃ G ∈ F, a ∈ G} → ℝ), ∀ a, 0 < c a ∧ T (hom (X (Θ (cl w))) a.1) = c a • hom w.1 (e a)
```

Differences and notes:

- The vectors are `(1, x)` in Lean and `(x, 1)` in print.
- Reader, against the printed text: `one_lattice`, `Solution.theorem_D` SAME.

## Definition 1.5

Printed text:

> A *model* of $S$ is a basic set $S'$ with a homeomorphism $\theta\colon S'\to S$ whose coordinates are regular on $S'$. A regular family of systems on $S$ is *realized* if there are a $4$-polytope $P$, pairwise disjoint marked facets $e_1,\dots,e_m$ of $P$, a model $\theta\colon S'\to S$ and a homeomorphism $\Theta'\colon\mathcal M(P)\to S'$, regular in both directions, with the following property. In every realization $w$ of $P$ one linear bijection of $\mathbb R^5$ takes all vectors of $e_1,\dots,e_m$ to positive multiples of the corresponding vectors of $F_{1,y},\dots,F_{m,y}$, where $y=\theta(\Theta'([w]))$.

Status: definition. Lean: `MarkedFacets.Challenge.IsRealized`, `MarkedFacets.Definitions.IsModel`, `MarkedFacets.Definitions.isRealized_iff`, `MarkedFacets.Definitions.realized_homeomorph`, `MarkedFacets.Remarks.realized_composite`; in `Challenge.lean`: `IsRealized`.

In `Challenge.lean`:

```lean
def IsRealized {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
```

In `Definitions.lean`:

```lean
def IsModel {ν ν' : Type} {S : Set (ν → ℝ)} {S' : Set (ν' → ℝ)} (θ : S' ≃ₜ S) : Prop := IsBasic S' ∧ IsRegularMap θ
variable {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)}
theorem isRealized_iff (F : S → ∀ j, V j → Fin 5 → ℝ) :
    IsRealized F ↔ ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
      (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ ∀ j, IsFacet P (Set.range (e j))) ∧ IsModel θ ∧ IsBiregular Θ' ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ),
        ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
theorem realized_homeomorph {F : S → ∀ j, V j → Fin 5 → ℝ} (h : IsRealized F) : ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ), IsPolytope P ∧ Nonempty (ShapeSpace P ≃ₜ S)
```

In `FullSentences.lean`:

```lean
theorem realized_composite {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : IsRealized F ↔
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S') (Θ : ShapeSpace P ≃ₜ S),
      (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ ∀ j, IsFacet P (Set.range (e j))) ∧ IsModel θ ∧ IsBiregular Θ' ∧ (∀ c, Θ c = θ (Θ' c)) ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v
```

Differences and notes:

- `isRealized_iff` writes the definition with the printed parts one after the other: the polytope with its disjoint marked facets, the model, the homeomorphism `Θ'`, the linear bijection.
- The vector of a point `x` is `(1, x)`. The paper writes `(x, 1)`.
- `Solution.lean` proves that `IsRealized` and the form of the library, `PL4J.Realized`, are equivalent (`realized_iff`).
- The model `θ : S' → S` is a homeomorphism with regular coordinates, as printed. Its inverse is continuous.
- `realized_homeomorph` is the sentence after the definition: some `4`-polytope has a shape space that is homeomorphic to `S`. It says less than the sentence, because it does not name the polytope and the map
  `Θ = θ ∘ Θ'`; both are in `isRealized_iff`.
- `realized_composite` is the full sentence after the definition: a realized family has a polytope `P` with the homeomorphism `Θ = θ ∘ Θ'` from its shape space onto `S`, together with the property of every realization at `y = Θ([w])`. It writes the definition out.
- Reader, against the printed text: `realized_homeomorph` WEAKER: it does not name the polytope and the map Θ. `realized_composite` has the rest.

## Theorem E

Printed text:

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$. If $F$ is realized, then its joint frame map is homotopic to one constant. For some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners in its definition, the homotopy can be taken semialgebraic.

Status: proved. Lean: `MarkedFacets.theorem_onlyif`, `MarkedFacets.Marked.StepTwelve.contains_E`; in `Challenge.lean`: `Theorem_E`.

In `Challenge.lean`:

```lean
def Theorem_E : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F → IsRealized F → ∀ j0 : J,
      (∀ A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧
      ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
```

In `Statements.lean`:

```lean
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
theorem theorem_onlyif (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (R : Realized E H g) (j0 : J) :
    (∀ A, IsFrameMap (Ct (Basic E H)) L g j0 A → NullW j0 (Ct (I × Basic E H)) A) ∧ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A
```

Differences and notes:

- Two formal proofs. `contains_E` is the printed proof of version 2: it deduces the theorem from Theorem H (Section 12.6). `theorem_onlyif` is a separate proof, and it does not use Theorem H. `contains_E` is in the entry "Section 12, the case d = 4".
- The first sentence holds in Lean for each continuous choice of the forms and each choice of the corners.
- The facets are indexed by any finite set with at least two elements, and the reference facet is any of them.
- Reader, against the printed text: `theorem_onlyif`, `Solution.theorem_E` STRONGER: the first sentence for each continuous choice of the forms and each choice of the corners.

## Theorem F

Printed text:

> Let $S$ be a non-empty basic set and let $F$ be a regular family of systems of *two* facets on $S$. Then $F$ is realized if and only if its frame map $S\to\mathrm{GL}_3(\mathbb R)$ is homotopic to one constant by a semialgebraic homotopy. If $S$ is compact, it is enough that the frame map is homotopic to one constant.

Status: proved. Lean: `MarkedFacets.theorem_two`, `MarkedFacets.Marked.StepTwelve.contains_F`; in `Challenge.lean`: `Theorem_F`.

In `Challenge.lean`:

```lean
def Theorem_F : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ M, IsPairFrameMap (SemialgebraicFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M)) ∧
      (IsCompact S → ∀ M, IsPairFrameMap (ContinuousFunctions S) L F M → (IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M))
```

In `Statements.lean`:

```lean
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
variable {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
theorem theorem_two (ne : (Basic E H).Nonempty) (S : SysFam E H L g) :
    (∀ M, IsFrame2 (CsF (Basic E H)) L g M → (Realized E H g ↔ NullG (CsG (Basic E H)) M)) ∧ (IsCompact (Basic E H) → ∀ M, IsFrame2 (Ct (Basic E H)) L g M → (Realized E H g ↔ NullG (Ct (I × Basic E H)) M))
```

Definition used:

```lean
structure SysFam (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (F : Basic E H → ∀ j, V j → EV 5) : Prop where
  reg : ∀ j v a, Reg E H fun y => F y j v a
  sys : ∀ y, Sys L (F y)
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def IsFrame2 {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (M : S → M3) : Prop :=
  ∃ (l : Fin 2 → S → EV 5) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j, frm (sgm fun j => l j y) (F y 1) (a 1) (b 1) (c 1) (d 1) j = ∑ i, M y i j • frm (sgm fun j => l j y) (F y 0) (a 0) (b 0) (c 0) (d 0) i
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def Realized (E H : Finset (MvPolynomial s ℚ)) (F : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (Θ' : Cls P ≃ₜ Basic E' H'),
    PU6.IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsModel E H E' H' θ ∧ Biregular Θ'.toEquiv ∧
    ∀ w : PT4.G.Real P, JointM (F (θ (Θ' (cl w)))) w.1 e
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def NullG {S : Type} (G : Set (I × S → ℝ)) (M : S → M3) : Prop :=
  ∃ (K : M3) (H : I × S → M3), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y
-- in Library.TwoFacetsJoint.FrameMapDefs
```

Definition used:

```lean
structure Sys (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → EV 5) : Prop where
  fac : ∀ j, Fac3 (L j) (F j)
  frm : ∃ l, PosM F l
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def IsChoice {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (l : J → S → EV 5) (a b c d : ∀ j, V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, PosM (F y) fun j => l j y) ∧ ∀ j, ∃ B B', Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) B B'
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
-- in Library.FinitelyManyFacets.Main
```

Definition used:

```lean
def IsModel {s s' : Type} (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) : Prop := ∀ i, Reg E' H' fun y => (θ y).1 i
-- in Library.TwoPolygonsJointAll.Words
```

Definition used:

```lean
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
-- in Library.Restriction.Defs
```

Definition used:

```lean
def JointM {U : Type} (g : ∀ j, V j → EV 5) (w : U → Fin 4 → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : Eh 4 ≃ₗ[ℝ] EV 5) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (hom w (e j v)) = k j v • g j v
-- in Library.FacetsJointOnlyIf.Defs
```

Differences and notes:

- Two formal proofs. `contains_F` deduces the theorem from Theorem H (Section 12.6), for a compact `S` by Step 8.d in place of the last sentence of Theorem H. `theorem_two` is a separate proof, and it does not use Theorem H. `contains_F` is in the entry "Section 12, the case d = 4".
- Holds in Lean for each semialgebraic choice of the forms, and for compact `S` for each continuous choice.
- The two facets have the indices 0 and 1.
- Reader, against the printed text: `theorem_two`, `Solution.theorem_F` SAME.

## Theorem G

Printed text:

> Let $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets on $S$.
>
> **(a)** Let $S$ be compact. Then $F$ is realized if and only if its joint frame map is homotopic to one constant. If this holds, it can be realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.
>
> **(b)** Let $F$ be bounded (Definition 11.1). Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts $S$ to a point, every bounded family is realized.

Status: proved. Lean: `MarkedFacets.theorem_compact`, `MarkedFacets.theorem_bounded`, `MarkedFacets.Marked.compact_exact`, `MarkedFacets.Marked.StepTwelve.contains_G_a`, `MarkedFacets.Marked.StepTwelve.contains_G_b`; in `Challenge.lean`: `Theorem_G_a`, `Theorem_G_b`.

In `Challenge.lean`:

```lean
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

In `CompactExact.lean`:

```lean
def IsExactlyRealized {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v
theorem compact_exact (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J : Type) [Fintype J] (J2 : 2 ≤ Fintype.card J) (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (R : IsRealized F) : IsExactlyRealized F
```

In `Statements.lean`:

```lean
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
theorem theorem_compact (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) :
    (∀ j0 A, IsFrameMap (Ct (Basic E H)) L g j0 A → (Realized E H g ↔ NullW j0 (Ct (I × Basic E H)) A)) ∧ (ContractibleSpace (Basic E H) → Realized E H g)
```

Definition used:

```lean
structure SysFam (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (F : Basic E H → ∀ j, V j → EV 5) : Prop where
  reg : ∀ j v a, Reg E H fun y => F y j v a
  sys : ∀ y, Sys L (F y)
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def IsFrameMap {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (j0 : J) (A : J → S → M4) : Prop :=
  ∃ (l : J → S → EV 5) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧ RelA l F a b c d j0 A
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def Realized (E H : Finset (MvPolynomial s ℚ)) (F : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (Θ' : Cls P ≃ₜ Basic E' H'),
    PU6.IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsModel E H E' H' θ ∧ Biregular Θ'.toEquiv ∧
    ∀ w : PT4.G.Real P, JointM (F (θ (Θ' (cl w)))) w.1 e
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def NullW {S : Type} (j0 : J) (G : Set (I × S → ℝ)) (A : J → S → M4) : Prop :=
  ∃ (K : J → M4) (H : J → I × S → M4), (∀ j a b, (fun x => H j x a b) ∈ G) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y
-- in Library.FacetsJointOnlyIf.Defs
```

Definition used:

```lean
structure Sys (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → EV 5) : Prop where
  fac : ∀ j, Fac3 (L j) (F j)
  frm : ∃ l, PosM F l
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def IsChoice {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (l : J → S → EV 5) (a b c d : ∀ j, V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, PosM (F y) fun j => l j y) ∧ ∀ j, ∃ B B', Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) B B'
-- in Library.MarkedFacetSteps.JointFacets
```

Definition used:

```lean
def RelA {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j0 : J) (A : J → S → M4) : Prop :=
  ∀ y j n, mM (fun j => l j y) (g y) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (g y) a b c d j0 i
-- in Library.FacetsJointCompact.AllChoices
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def IsFacet {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
-- in Library.FinitelyManyFacets.Main
```

Definition used:

```lean
def IsModel {s s' : Type} (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) : Prop := ∀ i, Reg E' H' fun y => (θ y).1 i
-- in Library.TwoPolygonsJointAll.Words
```

Definition used:

```lean
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
-- in Library.Restriction.Defs
```

Definition used:

```lean
def JointM {U : Type} (g : ∀ j, V j → EV 5) (w : U → Fin 4 → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : Eh 4 ≃ₗ[ℝ] EV 5) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (hom w (e j v)) = k j v • g j v
-- in Library.FacetsJointOnlyIf.Defs
```

Formal text:

```lean
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
theorem theorem_bounded (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (B : Bounded E H L g) :
    (∀ j0, Realized E H g ↔ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A) ∧
    ((∃ (c : I × Basic E H → Basic E H) (y0 : Basic E H), (∀ i, (fun x => (c x).1 i) ∈ CsG (Basic E H)) ∧ (∀ y, c (0, y) = y0) ∧ ∀ y, c (1, y) = y) → Realized E H g)
```

Differences and notes:

- Two formal proofs. `contains_G_a` and `contains_G_b` deduce the theorem from Theorem H (Section 12.6), `contains_G_a` (for a compact `S`) by Step 8.d in place of the last sentence of Theorem H. "Without a model" is `compact_every_dimension` with `exactly_four`. `theorem_compact`, `theorem_bounded` and `compact_exact` are separate proofs, and they do not use Theorem H; `Solution.theorem_G_a` joins `theorem_compact` and `compact_exact`. `contains_G_a` and `contains_G_b` are in the entry "Section 12, the case d = 4".
- Reader: `compact_exact` SAME as the last sentence of (a): over a compact set each realized family is realized with the shape space `S` itself, by a homeomorphism that is regular in both directions. `Theorem_G_a` has this sentence too, since release `marked-facets-v2.2`: `IsRealizedWithoutModel` there is the same definition as `IsExactlyRealized`.
- The last line of `Theorem_G_a`, and the last part of `theorem_compact`, on a contractible `S`, are not printed in the paper. There the Lean statement says more.
- One Lean theorem for each of the two parts.
- The facets are indexed by any finite set with at least two elements.
- Reader, against the printed text: `theorem_compact` WEAKER: the first sentence of (a) only; missing is that no model is needed. `compact_exact` has the rest. The same reader said this of `Solution.theorem_G_a`, whose statement then did not have "without a model". The statement above has it, and a later reader found this statement SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`"). The readers of `AuditExtra/READERS.md` read part (a) in full, in the form of `AuditExtra/Challenge.lean`, and found it the same; Lean proves that form from this one. `theorem_bounded`, `Solution.theorem_G_b` SAME: part (b).

## Theorem H

Printed text:

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets of $d$-polytopes on $S$. Then $F$ is realized if and only if, for some continuous semialgebraic choice of the forms $\ell_j$ and some choice of a vertex flag of each facet, its joint frame map $S\to\mathcal W_m$ is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice. If $S$ is compact, continuous forms $\ell_j$ and any homotopy to one constant are enough, and then $F$ is realized without a model, that is, with $S'=S$ and $\theta=\mathrm{id}$ in Definition 1.5.

Status: proved. Lean: `MarkedFacets.Marked.EveryDimension.joint_every_dimension`, `MarkedFacets.Marked.EveryDimension.realized_four`, `MarkedFacets.Marked.EveryDimension.family_four`, `MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension`, `MarkedFacets.Marked.CompactEveryDimension.exactly_four`; in `Challenge.lean`: `Theorem_H`.

In `Challenge.lean`:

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

In `JointEveryDimension.lean`:

```lean
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem joint_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (IsRealized d F ↔ ∃ l v A, IsChoice (SemialgebraicFunctions S) L F l v ∧ IsFrameMap F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
    ((∃ l v A, IsChoice (SemialgebraicFunctions S) L F l v ∧ IsFrameMap F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) →
      ∀ l v A, IsChoice (SemialgebraicFunctions S) L F l v → IsFrameMap F l v j0 A → HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A)
theorem realized_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsRealized 4 F ↔ MarkedFacets.Challenge.IsRealized F
theorem family_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsRegularFamily 4 L F ↔ MarkedFacets.Challenge.IsRegularFamily L F
```

Definitions used, in `Challenge.lean`, namespace `MarkedFacets.Marked.EveryDimension`:

```lean
variable {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)}
variable [Fintype J] [∀ j, Fintype (V j)] -- for facetMean, centre, frame, IsFrameMap
structure IsFacetList (d : ℕ) {A : Type} (L : Set (Set A)) (g : A → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = d
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin (d + 1) → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
def ArePositionForms {d : ℕ} (F : ∀ j, V j → Fin (d + 1) → ℝ) (l : J → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v, l j ⬝ᵥ F j v = 0) ∧ ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ F j v
def IsSystem (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop := (∀ j, IsFacetList d (L j) (F j)) ∧ ∃ l, ArePositionForms F l
def IsRegularFamily (d : ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v a, IsRegularOn S fun y => F y j v a) ∧ ∀ y, IsSystem d L (F y)
def IsRealized (d : ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
def IsVertexFlag {d : ℕ} {A : Type} (L : Set (Set A)) (v : Fin d → A) : Prop :=
  ∃ φ : Fin d → Set A, (∀ i, φ i ∈ L) ∧ (∀ i k, i < k → φ i ⊂ φ k) ∧ (∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ) ∧ (∀ i, v i ∈ φ i) ∧
    ∀ i k : Fin d, (i : ℕ) + 1 = k → v k ∉ φ i
noncomputable def scale {n : ℕ} (s x : Fin n → ℝ) : Fin n → ℝ := (s ⬝ᵥ x)⁻¹ • x
def IsChoice {d : ℕ} {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, ArePositionForms (F y) fun j => l j y) ∧ ∀ j, IsVertexFlag (L j) (v j)
def InW {d : ℕ} [NeZero d] (j0 : J) (B : J → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ j, (B j).det ≠ 0) ∧ B j0 = 1 ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i a 0) ≠ t • fun a => B j a 0
def HomotopicToOneConstant {d : ℕ} [NeZero d] {S : Type} (j0 : J) (C : Set (unitInterval × S → ℝ)) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin d) (Fin d) ℝ) (H : J → unitInterval × S → Matrix (Fin d) (Fin d) ℝ), (∀ j a b, (fun x => H j x a b) ∈ C) ∧ (∀ x, InW j0 fun j => H j x) ∧
    (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y
noncomputable def facetMean {d : ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (j : J) : Fin (d + 1) → ℝ := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, scale (∑ i, l i) (F j v)
noncomputable def centre {d : ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := (Fintype.card J : ℝ)⁻¹ • ∑ j, facetMean l F j
noncomputable def frame {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) (j : J) : Fin d → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - centre l F else scale (∑ i, l i) (F j (v j i)) - scale (∑ i, l i) (F j (v j 0))
def IsFrameMap {d : ℕ} [NeZero d] {S : Type} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ y j n, frame (fun j => l j y) (F y) v j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) v j0 i
```

In `Challenge.lean` (`IsExactlyRealized`) and `CompactExactEveryDimension.lean` (the last sentence):

```lean
def IsExactlyRealized (d : ℕ) {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem compact_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J)
    {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice (ContinuousFunctions S) L F l v) {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) :
    (IsRealized d F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A) ∧ (HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A → IsExactlyRealized d F)
theorem exactly_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsExactlyRealized 4 F ↔ MarkedFacets.Marked.IsExactlyRealized F
```

Differences and notes:

- `Theorem_H` in `Challenge.lean` has all three sentences in one statement. `Solution.lean` proves it (`theorem_H`): the first two clauses are `joint_every_dimension`, and the last one is `compact_every_dimension`. The clause on a compact `S` says more than the print: it holds for each continuous choice, and it has the converse. No second reader has read `Theorem_H` as one statement; the verdicts below are for the two theorems.
- Reader: `joint_every_dimension` SAME. `realized_four` SAME and `family_four` SAME: for `d = 4` the regular families of systems and the word "realized" are those of `Challenge.lean`.
- The facets are named by a finite set `J` with at least two elements, and `j0` is the facet that the paper calls the first one. The theorem holds for each `j0`.
- The homotopy runs from the constant to the frame map. The paper has no direction there.
- "If this holds for one choice, it holds for every choice" is the second clause: it holds for each choice of the forms and of the vertex flags.
- "Semialgebraic" for the forms and the homotopy means continuous with a semialgebraic graph over the real algebraic numbers, as in Theorems E, F and G.
- `NeZero d` says `d ≠ 0`. It follows from `d ≥ 4` and gives the index 0 in `Fin d`.
- The comparison with Theorems E, F and G for `d = 4` is at "Section 12, the case d = 4".
- The existence of the joint frame map is at "Sections 1.5 and 12.1, the joint frame map in every dimension".
- The proof is in `Library/MarkedFacesEveryDim/` (the last file is `Main.lean`), `Library/MarkedFacetsExact/` and `Library/CutLemma/`. It differs in places from the proof that the paper prints. The lettered steps of Section 12 have their own entries, from Step 12.a on.
- The last sentence, on a compact `S`: `compact_every_dimension`. Reader: STRONGER. It has each choice of continuous forms and of vertex flags, and also the converse: if `F` is realized, the joint frame map of each such choice is homotopic to one constant. A separate AI reader compared this statement, without its name, its comments and its proof, with the printed text beside it.
- `IsExactlyRealized d F` is Definition 1.5 with `S' = S` and `θ = id`. `exactly_four`: for `d = 4` it is the definition in the entry of Theorem G(a).

## Theorem I

Printed text:

> Let $m\ge2$ and $0\le a_1,\dots,a_m<d$. A *system of $m$ faces of $d$-polytopes*, of the dimensions $a_1,\dots,a_m$, consists of lists $F_1,\dots,F_m$ of vectors in $\mathbb R^{d+1}$, where $F_j$ has one vector on each edge of the cone over an $a_j$-polytope that it spans, such that there are linear forms $\ell_1,\dots,\ell_m$ as in (1.3). Regular families of such systems and the word *realized* are defined as for facets, now with pairwise disjoint marked faces $e_j$ of $P$ of the dimensions $a_j$.
>
> Let $\sigma=\sum\ell_j$, scale all vectors to $\sigma=1$, let $c_j$ be the mean of $F_j$ and $p$ the mean of $c_1,\dots,c_m$, and choose a vertex flag $(v_0,\dots,v_{a_j})$ of each $F_j$. Let
>
> $$M_j=(c_j-p,\ v_1-v_0,\ \dots,\ v_{a_j}-v_0).$$
>
> These are $a_j+1$ independent vectors of $\ker\sigma$ (Section 12.7). Let $\mathcal W(a)$, $a=(a_1,\dots,a_m)$, be the space of all lists $(B_1,\dots,B_m)$ of real $d\times(a_j+1)$ matrices $B_j$ with independent columns such that for $i\ne j$ the first column of $B_i$ is not a positive multiple of the first column of $B_j$. If $R$ is a basis of $\ker\sigma$ that depends on $y\in S$, then $M_j=RB_j$ defines a map $(B_1,\dots,B_m)\colon S\to\mathcal W(a)$. We call the family *contractible* if, for some continuous semialgebraic choice of the forms $\ell_j$, some choice of the vertex flags and some continuous semialgebraic basis $R$ of $\ker\sigma$, this map is homotopic to one constant by a semialgebraic homotopy in $\mathcal W(a)$.
>
> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$, of the dimensions $a_1,\dots,a_m$. Then $F$ is realized if and only if there are a model $\theta\colon S'\to S$ and a contractible regular family $F'$ of systems on $S'$, with the same names, faces and dimensions, such that for each $y'\in S'$ one linear bijection of $\mathbb R^{d+1}$ takes the vectors of $F'_{y'}$ to positive multiples of the corresponding vectors of $F_{\theta(y')}$.

Status: proved. Lean: `MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension`; in `AuditExtra/Challenge.lean`: `Theorem_I`.

In `JointFaces.lean`:

```lean
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem joint_faces_every_dimension (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F) :
    IsRealized d a F ↔ ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (F' : S' → ∀ j, V j → Fin (d + 1) → ℝ),
      IsBasic S' ∧ IsRegularMap θ ∧ IsRegularFamilyOfFaces d a L F' ∧ IsContractible d a L F' ∧ ∀ y', SameJointClass (F' y') (F (θ y'))
```

Definitions used, in the same file (`ArePositionForms`, `IsVertexFlag`, `scale`, `facetMean` and `centre` are those of Theorem H, see its entry):

```lean
variable {ν J : Type} {V : J → Type}
structure IsFaceList {n : ℕ} (a : ℕ) {A : Type} (L : Set (Set A)) (g : A → Fin n → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range g)) = a + 1
  pointed : ∅ ∈ L
  vertices : ∀ v, {v} ∈ L
  faces : ∀ Z, Z ∈ L ↔ ∃ q : Fin n → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
def IsSystemOfFaces (d : ℕ) (a : J → ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop := (∀ j, IsFaceList (a j) (L j) (F j)) ∧ ∃ l, ArePositionForms F l
def IsRegularFamilyOfFaces (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  (∀ j v i, IsRegularOn S fun y => F y j v i) ∧ ∀ y, IsSystemOfFaces d a L (F y)
def IsRealized (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧
    IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v
def SameJointClass {d : ℕ} (F G : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (F j v) = k j v • G j v
def InW {d : ℕ} {a : J → ℕ} (B : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) : Prop :=
  (∀ j, LinearIndependent ℝ fun n i => B j i n) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun x => B i x 0) ≠ t • fun x => B j x 0
variable [Fintype J] [∀ j, Fintype (V j)] -- for frame, IsContractible
noncomputable def frame {d : ℕ} {a : J → ℕ} (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (j : J) : Fin (a j + 1) → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - centre l F else scale (∑ i, l i) (F j (v j i)) - scale (∑ i, l i) (F j (v j 0))
def IsContractible (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (l : J → S → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (R : S → Fin d → Fin (d + 1) → ℝ) (B : ∀ j, S → Matrix (Fin d) (Fin (a j + 1)) ℝ)
    (K : ∀ j, Matrix (Fin d) (Fin (a j + 1)) ℝ) (H : ∀ j, unitInterval × S → Matrix (Fin d) (Fin (a j + 1)) ℝ),
    (∀ j i, (fun y => l j y i) ∈ SemialgebraicFunctions S) ∧ (∀ y, ArePositionForms (F y) fun j => l j y) ∧ (∀ j, IsVertexFlag (L j) (v j)) ∧
    (∀ k i, (fun y => R y k i) ∈ SemialgebraicFunctions S) ∧ (∀ y, LinearIndependent ℝ (R y)) ∧ (∀ y k, (∑ j, l j y) ⬝ᵥ R y k = 0) ∧
    (∀ y j n, frame (fun j => l j y) (F y) v j n = ∑ k, B j y k n • R y k) ∧
    (∀ j x n, (fun z => H j z x n) ∈ SemialgebraicHomotopies S) ∧ (∀ z, InW fun j => H j z) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = B j y
```

Differences and notes:

- Reader: SAME.
- The faces are named by a finite set `J` with at least two elements. The bound `a_j < d` is no hypothesis: it follows on both sides from `m ≥ 2` and the forms, because `ℓ_i` is 0 on `F_i` and positive on the other lists.
- "With the same names, faces and dimensions" is the use of the same `V`, `L` and `a` for `F` and `F'`.
- "Semialgebraic" for a function on `S` or on `[0,1] × S` means continuous with a semialgebraic graph over the real algebraic numbers, as in Theorems E to H.
- In `IsContractible` the forms, the vertex flags, the basis `R` of `ker σ` and the matrices `B_j` are data. The homotopy runs from the constant to `B`; the paper has no direction there.
- `IsRealized` here is for marked faces of the dimensions `a_j`: the vectors `(1, P(e j v))` of the marked face `j` span a space of dimension `a_j + 1`.
- The remark after the theorem, that for facets it is Theorem H, has no theorem here.
- The proof is in `Library/MarkedFacesEveryDim/` (`CompletedMatrices.lean`, `CompletedFaces.lean`, `CompletedFrames.lean`, `AnyDimensions.lean`). "Only if" is the printed walk. "If" differs from the print: the paper replaces the new vectors by regular ones and uses Theorem H, and the file keeps them semialgebraic, builds the cones and makes the vertices regular at the end.

## Theorem J

Printed text (the definitions before the theorem, and the theorem):

> Let $P$ be a $d$-polytope. By Section 3 the points of $\mathcal M(P)$ correspond to the *normalized slack matrices* of $P$. These are the real matrices with a row for each vertex and a column for each facet that have the entry $0$ if the vertex lies on the facet and a positive entry otherwise, that have the entry $1$ at certain fixed places, and whose minors of size $d+2$ are all $0$. The fixed places are the edges of a spanning forest of the graph that joins each vertex to the facets on which it does not lie. We take the ring of the polynomials with rational coefficients in the entries of such a matrix, modulo these equations. Let $A_P$ be the ring that we get from it when all elements without a zero on $\mathcal M(P)$ are inverted. Another spanning forest gives an isomorphic ring (Section A.10).
>
> In the same way, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ with a non-empty set $S\subseteq\mathbb R^n$ of real zeros, and let $B_I$ be the ring $\mathbb Q[y_1,\dots,y_n]/I$ with all elements without a zero on $S$ inverted.
>
> Let $d\ge4$, let $I$ be an ideal of $\mathbb Q[y_1,\dots,y_n]$ whose set $S$ of real zeros is not empty, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices and an isomorphism of $\mathbb Q$-algebras $A_P\cong B_I$ that induces a homeomorphism $\mathcal M(P)\to S$, regular in both directions.

Status: proved. Lean: `PT4.SlackRing.theorem_J`, `PT4.SlackRing.theorem_J_shape`, `PT4.SlackRing.question_all`, `PT4.SlackRing.forest_ex`, `PT4.PrintedJ.theorem_J_four`; in `AuditExtra/Challenge.lean`: `Theorem_J`.

In `Library/SlackRing/EveryDimension.lean`:

```lean
theorem theorem_J {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        (∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r) ∧
        (∀ j, PT4.G.Reg (Subtype.val : NF v T → V × Fac v → ℝ) fun c => (Θ c).1 j) ∧
        ∀ s, PT4.G.Reg (Subtype.val : {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0} → Fin n → ℝ) fun y => (Θ.symm y).1 s
theorem theorem_J_shape {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : PT4.G.Cls v ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        (∀ (w : PT4.G.Real v) (c : NF v T), IsSlack w.1 c.1 → ∀ (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ (PT4.G.cl w)).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r) ∧
        PT4.G.Biregular Θ.toEquiv
```

In `Library/SlackRing/AllIdeals.lean` (the case `d = 4`; `PT4.PrintedJ.theorem_J_four` in `Library/PrintedRing/TheoremJ.lean` is the same statement as `question_all`, by the printed proof):

```lean
theorem question_all {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        ∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r
theorem forest_ex {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : ∃ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v)
```

Definitions used, in `Library/SlackRing/Definitions.lean`:

```lean
variable {C : Type} [CommRing C] [Algebra ℚ C]
def NoZero (S : Set (C →ₐ[ℚ] ℝ)) : Submonoid C where
  carrier := {a | ∀ p ∈ S, p a ≠ 0}
  mul_mem' ha hb p hp := by rw [map_mul]; exact mul_ne_zero (ha p hp) (hb p hp)
  one_mem' p _ := by rw [map_one]; exact one_ne_zero
abbrev At (S : Set (C →ₐ[ℚ] ℝ)) : Type := Localization (NoZero S)
noncomputable def atPt (S : Set (C →ₐ[ℚ] ℝ)) (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S) : At S →+* ℝ :=
  IsLocalization.lift (M := NoZero S) (g := p.toRingHom) fun y => isUnit_iff_ne_zero.2 (y.2 p hp)
abbrev BI {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) : Type := At (Set.univ : Set ((MvPolynomial σ ℚ ⧸ I) →ₐ[ℚ] ℝ))
variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v))
def slackEqs : Set (MvPolynomial (V × Fac v) ℚ) :=
  {f | ∃ i, ∃ Z : Fac v, i ∈ Z.1 ∧ f = X (i, Z)} ∪ {f | ∃ i, ∃ Z : Fac v, T.Adj (.inl i) (.inr Z) ∧ f = X (i, Z) - 1} ∪
    {f | ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), f = (Matrix.of fun s l => (X (a s, b l) : MvPolynomial (V × Fac v) ℚ)).det}
abbrev CP : Type := MvPolynomial (V × Fac v) ℚ ⧸ Ideal.span (slackEqs v T)
noncomputable def mk : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] CP v T := Ideal.Quotient.mkₐ ℚ _
def MP : Set (CP v T →ₐ[ℚ] ℝ) := {p | ∀ i, ∀ Z : Fac v, i ∉ Z.1 → 0 < p (mk v T (X (i, Z)))}
abbrev AP : Type := At (MP v T)
```

In `Library/Restrict/Slack.lean` and `Library/Restrict/Lin.lean`:

```lean
def Fac {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {Z : Set V // PT4Fin.IsFacet v Z}
structure Pos (v : V → Fin d → ℝ) (M : V × Fac v → ℝ) : Prop where
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  pos : ∀ i (Z : Fac v), i ∉ Z.1 → 0 < M (i, Z)
def graph (v : V → Fin d → ℝ) : SimpleGraph (V ⊕ Fac v) := SimpleGraph.fromRel fun a b => ∃ i Z, a = .inl i ∧ b = .inr Z ∧ i ∉ Z.1
def NF (v : V → Fin d → ℝ) [Finite V] (T : SimpleGraph (V ⊕ Fac v)) : Set (V × Fac v → ℝ) :=
  {M | Pos v M ∧ (Matrix.of fun i Z => M (i, Z)).rank ≤ d + 1 ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1}
def SpanForest {W : Type} (T G : SimpleGraph W) : Prop := T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable
```

For "regular", and for `theorem_J_shape`, in `Library/Restriction/Defs.lean` (namespace `PT4.G`) and, for `IsSlack`, in `Library/Restrict/Slack.lean`:

```lean
def Real {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}
def setoid {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Setoid (Real v) where
  r w w' := IsProjIso w.1 w'.1 (Equiv.refl V)
  iseqv := ⟨fun w => proj_refl w.1, fun h => proj_symm h, fun h h' => proj_trans h h'⟩
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
def cl {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : Cls v := Quotient.mk (setoid v) w
def Reg {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q
def coord {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : V × Fin d → ℝ := fun p => w.1 p.1 p.2
def Biregular {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) : Prop :=
  (∀ n, Reg (coord (v := v)) fun w => (Θ (cl w)).1 n) ∧
    ∃ W : S → Real v, (∀ y, cl (W y) = Θ.symm y) ∧ ∀ x i, Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i
def IsSlack {v : V → Fin d → ℝ} (w : V → Fin d → ℝ) (M : V × Fac v → ℝ) : Prop :=
  ∃ (k : V → ℝ) (a : Fac v → Dual ℝ (Eh d)), (∀ i, 0 < k i) ∧ ∀ i Z, M (i, Z) = k i * a Z (1, w i)
```

Differences and notes:

- `theorem_J` is the printed theorem, for every `d ≥ 4`. The proof goes from `d = 4` (`printed_ring`, entry "Appendix A.10, the facts (R1) and (R2) and the isomorphism") to each larger `d` by pyramids, as the paper does at the end of Section A.10; the entry "Appendix A.10, larger dimensions" has this step.
- `theorem_J_shape` is the same with the space of the projective classes of the realizations in the place of the set of the normalized slack matrices. Each of the two theorems gives its own polytope `P`; no theorem says that it is the same one. The print needs only one of the two.
- `theorem_J` is for each number `n` of variables, each ideal `I` with a real zero and each `N`. `AP v T` is the ring `A_P`, `BI I` is the ring `B_I`, and `N < Fintype.card V` says that `P` has more than `N` vertices.
- Lean says more than the print: the isomorphism exists for each spanning forest `T`, not only for a fixed one. `forest_ex` says that there is a spanning forest.
- The set `M(P)` in the theorem is `NF v T`, the set of the normalized slack matrices. `slack_homeo` (entry "Section 3, the normalized matrix") is the homeomorphism from the shape space to it, regular in both directions.
- One clause says that the isomorphism `φ` induces the homeomorphism `Θ`: `φ(r)` has at `Θ(c)` the value that `r` has at `c`. "Regular in both directions" is the last two clauses of `theorem_J`: each coordinate of `Θ` and of its inverse is one quotient of two polynomials with rational coefficients whose denominator has no zero on the set. In `theorem_J_shape` it is `Biregular`. `question_all` does not have these clauses.
- In `CP` the minors are given by all maps from `d + 2` numbers to the rows and the columns. A map with a repeated value gives the equation `0 = 0`, so the ideal is the printed one.
- For `d = 4` the formal proof is the printed one, with the facts (R1) and (R2) of Section A.10. `question_all` is a second proof by another route: the equations are followed in local rings at the real points, and an element of `A_P` that is 0 in all of them is 0 (`Library/SlackRing/LocalGlobal.lean`).
- The sentence that another spanning forest gives an isomorphic ring, for every polytope of any dimension, has no Lean statement of its own.
- Reader: a separate AI reader read `question_all`, `forest_ex` and the definitions without the proofs, before the paper printed Theorem J, and compared them with the question that Theorem J answers (Question 13.4 of version 1): STRONGER for `d = 4`. A second AI reader, who knew this result, compared `question_all` with the printed Theorem J: for `d = 4` the print does not say more than Lean.
- Reader of the theorem for every `d ≥ 4`: a separate AI reader read `theorem_J`, `theorem_J_shape` and the definitions without the proofs and compared them with the printed theorem: each of the two is FAITHFUL, that is, the same statement, and Lean says more (each spanning forest).
- Reader of the case `d = 4` with the printed proof: `theorem_J_four` SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`").

## Theorem K

Printed text:

> Let $j<d$ and $d\ge4$, let $G$ be a $j$-polytope, let $S$ be a non-empty basic set, and let $F_y$, $y\in S$, be realizations of $G$ whose coordinates are regular on $S$. There is a number $n_0$, which depends only on $d$, $G$, $S$ and the family $F_y$, with the following property. For every integer $n\ge n_0$ there are a $d$-polytope $P$ with exactly $n$ vertices, a list $e$ of vertices of $P$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$, regular in both directions, with the two properties at the end of Theorem A(i), on the marked face and on subfields.

Status: proved. Lean: `MarkedFacets.VertexCounts.every_large_number`; in `AuditExtra/Challenge.lean`: `Theorem_K`.

In `VertexCounts.lean`:

```lean
theorem every_large_number {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) {I : Type} [Finite I] {G : I → Fin j → ℝ} (hG : IsPolytope G) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (F : S → Realization G) (hS : IsBasic S) (hne : S.Nonempty)
    (hF : ∀ i a, IsRegularOn S fun y => (F y).1 i a) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), Fintype.card V = n ∧ IsPolytope P ∧ PrescribesFace F P e Θ
```

Definition used, in `Challenge.lean`:

```lean
def PrescribesFace {j d : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {G : I → Fin j → ℝ} (F : S → Realization G) (v : V → Fin d → ℝ) (e : I → V)
    (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  IsBiregular Θ ∧ (∀ (c : ShapeSpace v) (L : Subfield ℝ), IsOver c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ ∀ w : Realization v, IsFaceWithShape (F (Θ (classOf w))).1 w.1 e
```

Differences and notes:

- `PrescribesFace` is the predicate of Theorem A (i), see its entry: `Θ` is regular in both directions, with the two properties on the marked face and on subfields.
- `n₀` comes after `d`, `G`, `S` and the family and before `n`, so it depends on these data only. Lean gives no explicit `n₀`, and the paper gives none.
- A polytope is given by the list of its vertices, each once, so `Fintype.card V = n` says that `P` has exactly `n` vertices.
- **No formal statement of the count.** The formula for the number of the vertices of a host, (A.11), and the sum of the numbers of the vertices over the hosts, in the proof in Section 5, are steps inside the formal proofs of `hostLarge` (`VertexCountSteps/Hosts.lean`) and `fam_of_realLarge` (`VertexCountSteps/Gluing.lean`). No theorem states them.
- The formal proof follows the printed one: hosts with every large number of vertices, one host with the number that is left, and pyramids over the family for `j < d - 1`.
- Reader: a separate AI reader read the statement and its definitions without the proofs, before the paper printed Theorem K, and compared them with Theorem A (i) and with the question that Theorem K answers (the third sentence of Question 13.5 of version 1): SAME. A second AI reader, who knew this result, compared it with the printed Theorem K: SAME.

## Corollary 1.6

Printed text:

> Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$. If for each $y\in S$ the linear spans of $F_{1,y},\dots,F_{m,y}$ are independent, then $F$ is realized.

Status: proved. Lean: `MarkedFacets.Marked.FacesEveryDimension.independent_faces`; in `AuditExtra/Challenge.lean`: `Theorem_1_6`.

In `IndependentFaces.lean`:

```lean
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem independent_faces (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F)
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) : IsRealized d a F
```

Differences and notes:

- Reader: SAME.
- The definitions are those of the entry of Theorem I. "Independent" is `iSupIndep`: each span meets the sum of the others only in 0.
- The dimensions `a_j` are not restricted; the bounds follow from the hypotheses.
- The sentence after the corollary on Theorem C(i) has the next entry. The sentences on the joint class and on the example for `d = 4` have no theorem here.
- The proof is the printed one, with one difference: the paper sums the forms over all vertex flags, and the file over one flag for each vertex.

## Text after Corollary 1.6: the spans in every realization

Printed text:

> In comparison with Theorem C(i) the corollary adds that the spans of the marked faces are independent in every realization of $P$.

Status: proved. Lean: `MarkedFacets.Marked.FacesEveryDimension.independent_faces_spans`, `MarkedFacets.Marked.FacesEveryDimension.spans_independent` (file `IndependentSpans.lean`, new in `marked-facets-v2.8`); in `AuditExtra/Challenge.lean`: `Theorem_1_6_spans`, with the proof `AuditExtra.Solution.theorem_1_6_spans`.

Formal text:

```lean
variable {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)}
theorem spans_independent {d : ℕ} {U ν' : Type} {P : U → Fin d → ℝ} {e : ∀ j, V j → U} {S' : Set (ν' → ℝ)} {θ : S' ≃ₜ S} {Θ' : ShapeSpace P ≃ₜ S'} {F : S → ∀ j, V j → Fin (d + 1) → ℝ}
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j)))
    (H : ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v)
    (w : Realization P) : iSupIndep fun j => Submodule.span ℝ (Set.range fun v => ((1 : ℝ), w.1 (e j v)))

variable [Fintype ν] [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem independent_faces_spans (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F)
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) :
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
      (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
        (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧
        IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
        ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
          ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v) ∧
      ∀ w : Realization P, iSupIndep fun j => Submodule.span ℝ (Set.range fun v => ((1 : ℝ), w.1 (e j v)))
```

Differences and notes:

- `spans_independent` is the sentence for each polytope that realizes the family. Its hypothesis on `P` is the last clause of the definition of "realized".
- `independent_faces_spans` is Corollary 1.6 with the sentence. Its conclusion is `IsRealized d a F`, written out, with one more clause.
- The span of a marked face in the realization `w` is the linear span of the vectors `(1, w(e_j(v)))`, as in the paper. "Independent" is `iSupIndep`.
- "In comparison with Theorem C(i)" is a remark on the two texts. It has no formal content.
- The readers of the other entries did not see these two theorems. `README.md` says who has read them.

## Corollary 1.7 (sets of positions)

Printed text:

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

Status: proved. Lean: `MarkedFacets.Marked.JointPositions.sets_of_joint_positions`, `MarkedFacets.Marked.JointPositions.orientation_needed`; in `AuditExtra/Challenge.lean`: `Theorem_1_7`.

In `JointPositionSets.lean`:

```lean
variable {J : Type} {V : J → Type} {d : ℕ}
def HasMarkedFaces {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) {U : Type} (P : U → Fin d → ℝ) (e : ∀ j, V j → U) : Prop :=
  IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = r j + 1) ∧
    ∀ j Y, IsFace P (e j '' Y) ↔ IsFace (G j) Y
def InPosition (F : ∀ j, V j → Fin (d + 1) → ℝ) {U : Type} (w : U → Fin d → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • F j v
def IsSetOfPositions {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U), HasMarkedFaces G P e ∧ Z = {F | ∃ w : Realization P, InPosition F w.1 e}
def IsSemialgebraicOverRat {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial ν ℚ)), S = {y | ∃ i, (∀ p ∈ P i, MvPolynomial.aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < MvPolynomial.aeval y p}
noncomputable def relativeOrientation [NeZero d] (F : ∀ j, V j → Fin (d + 1) → ℝ) (i j : J) (v : Fin d → V i) (v' : Fin d → V j) : SignType :=
  SignType.sign (Matrix.det (Matrix.of (Fin.cons (F j (v' 0)) fun n => F i (v n)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
    Matrix.det (Matrix.of (Fin.cons (F i (v 0)) fun n => F j (v' n)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
def IsClosedUnderBijections (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop := Z.Nonempty ∧ ∀ F ∈ Z, ∀ F', SameJointClass F F' → F' ∈ Z
def EachIsAPosition {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ F ∈ Z, ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U), HasMarkedFaces G P e ∧ InPosition F P e
def IsRationallySemialgebraic (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  IsSemialgebraicOverRat {x : (Σ j, V j) × Fin (d + 1) → ℝ | (fun j v a => x (⟨j, v⟩, a)) ∈ Z}
def HasOneOrientation [NeZero d] {r : J → ℕ} (G : ∀ j, V j → Fin (r j) → ℝ) (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) : Prop :=
  ∀ i j, i ≠ j → r i + 1 = d → r j + 1 = d → ∀ (v : Fin d → V i) (v' : Fin d → V j), IsVertexFlag {Y | IsFace (G i) Y} v → IsVertexFlag {Y | IsFace (G j) Y} v' →
    ∀ F ∈ Z, ∀ F' ∈ Z, relativeOrientation F i j v v' = relativeOrientation F' i j v v'
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
theorem sets_of_joint_positions (d : ℕ) [NeZero d] (hd : 4 ≤ d) (J2 : 2 ≤ Fintype.card J) {r : J → ℕ} (_hr : ∀ j, r j < d) {G : ∀ j, V j → Fin (r j) → ℝ} (_hG : ∀ j, IsPolytope (G j))
    (Z : Set (∀ j, V j → Fin (d + 1) → ℝ)) :
    IsSetOfPositions G Z ↔ IsClosedUnderBijections Z ∧ EachIsAPosition G Z ∧ IsRationallySemialgebraic Z ∧ HasOneOrientation G Z
theorem orientation_needed (G : Bool → Fin 4 → Fin 3 → ℝ) (hG : ∀ j, IsPolytope (G j)) :
    ∃ Z : Set (Bool → Fin 4 → Fin 5 → ℝ), IsClosedUnderBijections Z ∧ EachIsAPosition (V := fun _ => Fin 4) (r := fun _ => 3) (d := 4) G Z ∧ IsRationallySemialgebraic (V := fun _ => Fin 4) (d := 4) Z ∧
      ¬ IsSetOfPositions (V := fun _ => Fin 4) (r := fun _ => 3) (d := 4) G Z
```

Differences and notes:

- `sets_of_joint_positions` is the equivalence, and `orientation_needed` is the last sentence.
- The marked faces are named by a finite set `J` with at least two elements. Vectors are `(1, x)` and not `(x, 1)`. `r j` is the dimension of `G j`, and a marked face is a facet if `r j + 1 = d`.
- (1) to (4) are `IsClosedUnderBijections`, `EachIsAPosition`, `IsRationallySemialgebraic` and `HasOneOrientation`. In (2) the polytope can be another one for each `F`. The two determinants in (4) are not 0 for a list with (2).
- The hypotheses `_hr` (dimension less than `d`) and `_hG` (each `G j` is a polytope) are as in the print; the proof does not use them.
- `orientation_needed` holds for any two tetrahedra `G`, with any names.
- The proof is in `JointPositionSteps/` and uses the proof of Theorem I. It takes another route than the print in places: Lean proves (4) with the homotopy of Theorem I, and the paper with the flags of the face lattice.
- The sentences after the corollary, on the case that at most one marked face is a facet and on the tetrahedra (1.1) over the circle, have no theorem here.
- Reader, against the printed text: `sets_of_joint_positions` SAME. `orientation_needed` SAME; Lean has it for any two tetrahedra.

## Step 2.a (fields and topology are automatic)

Printed text:

> Let $\Theta\colon\mathcal M(P)\to S$ be a bijection that is regular in both directions. That is, there are a map $\theta\colon\mathrm{Real}(P)\to S$, regular in the coordinates, that induces $\Theta$, and realizations $W(y)$ in the class $\Theta^{-1}(y)$ with coordinates regular on $S$. Then $\Theta$ is a homeomorphism, and a class is over $L$ if and only if its image has all coordinates in $L$.

Status: proved. Lean: `MarkedFacets.fields_and_topology_automatic`.

Formal text:

```lean
theorem fields_and_topology_automatic {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : PT4.G.Cls v ≃ S)
    (θ : PT4.G.Real v → S) (hθ : ∀ w, Θ (PT4.G.cl w) = θ w) (θr : ∀ n, PT4.G.Reg (PT4.G.coord (v := v)) fun w => (θ w).1 n)
    (W : S → PT4.G.Real v) (hW : ∀ y, PT4.G.cl (W y) = Θ.symm y) (Wr : ∀ x i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i) :
    (Continuous Θ ∧ Continuous Θ.symm) ∧ ∀ (c : PT4.G.Cls v) (L : Subfield ℝ), PT4.G.Over c L ↔ ∀ n, (Θ c).1 n ∈ L
```

Differences and notes:

- Holds in Lean for each set `S` of points, not only for basic sets.
- Reader, against the printed text: `fields_and_topology_automatic` SAME.

## Step 2.b (closed model and bounded coordinates)

Printed text:

> Let $S=\{g_a=0,\ h_b>0\}\subset\mathbb R^n$. The set
>
> $$S_1=\{(y,z):\ g_a(y)=0,\ z_bh_b(y)=1,\ z_b>0\}$$
>
> is basic and closed, because on $z_bh_b=1$ the conditions $z_b>0$ and $z_b\ge0$ are the same. The map $y\mapsto(y,1/h_b(y))$ is a biregular bijection $S\to S_1$. For a closed basic set $S\subset\mathbb R^n$ let
>
> $$\tag{2.1}
> u(y)=\frac{(y,1)}{1+|y|^2}\in[-1,1]^{n+1}.$$
>
> The point $y$ is a regular function of $u(y)$: it is the quotient of the first $n$ coordinates by the last one, which is positive.

Status: proved. Lean: `MarkedFacets.closed_model_and_bounded_coordinates`.

Formal text:

```lean
variable {s α β : Type}
theorem closed_model_and_bounded_coordinates [Finite s] [Finite α] [Finite β] (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) :
    PT4.G.Basic (modelSet g h) ∧ IsClosed (modelSet g h) ∧
    (∀ (y : sysSet g h), (∀ i, (toModel g h y).1 (.inl i) = y.1 i) ∧ ∀ b, (toModel g h y).1 (.inr b) = 1 / aeval y.1 (h b)) ∧
    ((∀ n, PT4.G.Reg (Subtype.val : sysSet g h → s → ℝ) fun y => (toModel g h y).1 n) ∧
      ∀ i, PT4.G.Reg (Subtype.val : modelSet g h → s ⊕ β → ℝ) fun x => ((toModel g h).symm x).1 i) ∧
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)), (∀ y ∈ S, ∀ k, uCoord y k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ y ∈ S, 0 < uCoord y (Fin.last n)) ∧
      (∀ y ∈ S, ∀ i : Fin n, y i = uCoord y i.castSucc / uCoord y (Fin.last n)) ∧
      (∀ i : Fin n, PT4.G.Reg (fun y : S => uCoord y.1) fun y => y.1 i) ∧ ∀ k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => uCoord y.1 k
```

Differences and notes:

- No difference in content.
- Reader, against the printed text: `closed_model_and_bounded_coordinates` SAME.

## Step 2.c (small functions)

Printed text:

> Let $S\subset\mathbb R^n$ be closed, non-empty and semialgebraic, and let $\Gamma\subset S\times(0,1]$ be semialgebraic over $\mathbb Q$. Suppose that each $y^*\in S$ has a neighbourhood $O$ and a number $\varepsilon^*>0$ such that $(y,\varepsilon)\in\Gamma$ for all $y\in O\cap S$ and $0<\varepsilon<\varepsilon^*$. Then there are positive integers $C,N$ such that $(y,\varepsilon)\in\Gamma$ for all $y\in S$ and all $0<\varepsilon\le\bigl(C(1+|y|^2)^N\bigr)^{-1}$.

Status: proved. Lean: `MarkedFacets.small_functions`.

Formal text:

```lean
theorem small_functions {k : Type} [Fintype k] {S : Set (k → ℝ)} (hS : IsClosed S) (_hne : S.Nonempty) (sS : PT4.Jc.SAlg S)
    {Γ : Set (k ⊕ Unit → ℝ)} (sΓ : PT4.Jc.SAlg Γ) (_hΓ : ∀ (y : k → ℝ) (ε : ℝ), (Sum.elim y fun _ => ε) ∈ Γ → y ∈ S ∧ 0 < ε ∧ ε ≤ 1)
    (H : ∀ y0 ∈ S, ∃ O ∈ 𝓝 y0, ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ y ∈ O ∩ S, ∀ ε : ℝ, 0 < ε → ε < ε0 → (Sum.elim y fun _ => ε) ∈ Γ) :
    ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ((C : ℝ) * (1 + ∑ i, y i ^ 2) ^ N)⁻¹ → (Sum.elim y fun _ => ε) ∈ Γ
```

Differences and notes:

- "Semialgebraic" is: a finite union of sets given by polynomials with real algebraic coefficients.
- Reader, against the printed text: `small_functions` SAME.

## Step 2.d (facet forms)

Printed text:

> The function $n_g$ is a form of the facet $g$: it is affine in $x$, non-negative on the polytope $w$, and $0$ on the facet $g$ and nowhere else on $w$. Its coefficients are polynomials with integer coefficients in the coordinates of $w$.

Status: proved. Lean: `MarkedFacets.facet_forms`.

Formal text:

```lean
theorem facet_forms {n : ℕ} {V : Type} [Fintype V] (g : Set V) (k : V) :
    (∃ p : Fin (n + 2) → MvPolynomial (V × Fin (n + 1)) ℤ, ∀ (w : V → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ),
      ng w g k x = MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p 0) + ∑ i, MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p i.succ) * x i) ∧
    ∀ w : V → Fin (n + 1) → ℝ, IsPolytope w → IsFacet w g → k ∉ g →
      (∀ x ∈ convexHull ℝ (Set.range w), 0 ≤ ng w g k x) ∧ (∀ x ∈ convexHull ℝ (Set.range w), ng w g k x = 0 ↔ x ∈ convexHull ℝ (w '' g)) ∧ ∀ v, ng w g k (w v) = 0 ↔ v ∈ g
```

Differences and notes:

- One list of integer polynomials serves for all realizations. The form is `≥ 0` on the polytope and 0 exactly on the convex hull of the facet.
- Reader, against the printed text: `facet_forms` SAME.

## Step 3.a (classes are matrices up to scaling)

Printed text:

> Two realizations $w,w'$ of $P$ are equivalent if and only if $M_{w'}(a,g)=r_as_gM_w(a,g)$ with positive numbers $r_a,s_g$.

Status: proved. Lean: `MarkedFacets.slack1`.

Formal text:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
theorem slack1 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1) (w w' : PT4.G.Real v) :
    IsProjIso w.1 w'.1 (Equiv.refl V) ↔ ∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, Mw (v := v) w'.1 k (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)
```

Differences and notes:

- Holds in Lean for each dimension `d ≥ 1`, with the forms of the paper.
- Reader, against the printed text: `slack1` SAME.

## Step 3.b (coordinates along a flag)

Printed text:

> Let $\varnothing=\tau_{-1}<\tau_0<\dots<\tau_d=V$ be a complete flag of faces of $P$. For $i=0,\dots,d$ choose $a_i\in\tau_i\setminus\tau_{i-1}$ and a facet $g_i\supseteq\tau_{i-1}$ with $a_i\notin g_i$. For $m\in S$ the matrix $(m(a_i,g_k))_{i,k}$ is triangular with a non-zero diagonal, the rank of $m$ is $d+1$, and each column of $m$ is a linear combination of the columns $g_0,\dots,g_d$ with coefficients that are regular on $S$.

Status: proved. Lean: `MarkedFacets.flag_step`.

Formal text:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
theorem flag_step [Finite V] (hv : IsPolytope v) (T : SimpleGraph (V ⊕ Fac v)) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) :
    (∀ m ∈ NF v T, (∀ i k, i < k → m (a i, g k) = 0) ∧ (∀ i, m (a i, g i) ≠ 0) ∧ (Matrix.of fun i Z => m (i, Z)).rank = d + 1) ∧
    ∃ c : Fac v → Fin (d + 1) → NF v T → ℝ, (∀ h k, Reg (Subtype.val : NF v T → V × Fac v → ℝ) (c h k)) ∧ ∀ (m : NF v T) h i, m.1 (i, h) = ∑ k, c h k m * m.1 (i, g k)
```

Differences and notes:

- Holds in Lean for each dimension.
- Reader, against the printed text: `flag_step` SAME.

## Step 3.c (each matrix in $S$ comes from a realization)

Printed text:

> Let $m\in S$. The rows $x_a=(m(a,g_0),\dots,m(a,g_d))\in\mathbb R^{d+1}$ are, up to positive factors, the vertex vectors of a realization of $P$ with the normalized matrix $m$.

Status: proved. Lean: `MarkedFacets.slack2`.

Formal text:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
theorem slack2 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1)
    {t : Fin (n + 1 + 2) → Set V} (F : CFlag v t) {a : Fin (n + 1 + 1) → V} {g : Fin (n + 1 + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (hm : m ∈ NF v T) :
    ∃ (w : PT4.G.Real v) (B : Eh (n + 1) ≃ₗ[ℝ] (Fin (n + 1 + 1) → ℝ)) (c : V → ℝ), (∀ i, 0 < c i ∧ B (1, w.1 i) = c i • fun j => m (i, g j)) ∧
      (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) ∧
      ∀ m' ∈ NF v T, (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m' (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) → m' = m
```

Differences and notes:

- Holds in Lean for each dimension `d ≥ 1`.
- The proof in `Library/` counts ranks for the faces of the cone and does not use induction on `d`.
- Reader, against the printed text: `slack2` SAME. The second proof `SlackRealization.slack2` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.SlackRealization.slack2` in `ShortProofs/SlackRealization.lean`, with the same statement. It follows the printed proof.

## Corollary 3.1

Printed text:

> Let $d\ge4$, and let $B$ be a non-empty basic set. There are natural numbers $p$ and $q$, a set $E$ of places in a $p\times q$ matrix and a subset $T\subseteq E$ such that the real $p\times q$ matrices of rank $d+1$ that are $0$ outside $E$, positive on $E$ and $1$ on $T$ form a set that is homeomorphic to $B$, by a map that is regular in both directions. Each real $p\times q$ matrix of rank at most $d+1$ that is $0$ outside $E$ and positive on $E$ can be scaled, by positive factors of the rows and the columns, to exactly one matrix of this set.

Status: proved. Lean: `MarkedFacets.Marked.matrix_universality`.

In `MatrixForm.lean`:

```lean
def Normalized {m k : Type} [Fintype k] (r : ℕ) (E T : Set (m × k)) : Set (m × k → ℝ) :=
  {M | (∀ p, p ∉ E → M p = 0) ∧ (∀ p ∈ E, 0 < M p) ∧ (Matrix.of fun i j => M (i, j)).rank = r ∧ ∀ p ∈ T, M p = 1}
def IsScaling {m k : Type} (M N : m × k → ℝ) : Prop := ∃ (a : m → ℝ) (b : k → ℝ), (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ ∀ i j, N (i, j) = a i * M (i, j) * b j
theorem matrix_universality {d n : ℕ} (hd : 4 ≤ d) {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) :
    ∃ (m k : Type) (_ : Fintype m) (_ : Fintype k) (E T : Set (m × k)) (Θ : Normalized (d + 1) E T ≃ₜ S), T ⊆ E ∧ IsRegularMap Θ ∧ IsRegularMap Θ.symm ∧
      ∀ M : m × k → ℝ, (∀ p, p ∉ E → M p = 0) → (∀ p ∈ E, 0 < M p) → (Matrix.of fun i j => M (i, j)).rank ≤ d + 1 → ∃! N, N ∈ Normalized (d + 1) E T ∧ IsScaling M N
```

Differences and notes:

- Reader: `matrix_universality` SAME.
- A place is a pair (row, column) of two finite sets. `Normalized r E T` is the set of the printed matrices, and `IsScaling M N` says that `N` arises from `M` by positive factors of the rows and the columns.
- Reader, against the printed text: `matrix_universality` SAME: p and q are the numbers of the rows and columns.

## Definition 4.1

Printed text:

> A *star* is a form $h$ on $E$ with a finite list $(p_i)_{i\in I}$ of forms such that $\Phi=\{h=0,\ p_i\ge0\ (i\in I)\}$ is the cone over a simple $D$-polytope, the sets $\Phi\cap\{p_i=0\}$ are its facets, each of them for exactly one $i\in I$, and such that some vector $x$ has $h(x)<0$ and $p_i(x)>0$ for all $i$.

Status: definition. Lean: `MarkedFacets.LargeLayouts.IsStar`, `MarkedFacets.LargeLayouts.IsConeOver`, `MarkedFacets.LargeLayouts.star_iff`, `MarkedFacets.LargeLayouts.cone_pol`.

In `Library/LargeLayout/Stars.lean`:

```lean
def IsConeOver {W V Φ : Type} [AddCommGroup W] [Module ℝ W] (D : ℕ) (x : V → W) (F : Φ → Dual ℝ W) : Prop :=
  ∃ (v : V → Fin D → ℝ) (T : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] W), IsPolytope v ∧ Function.Injective T ∧ (∀ a, ∃ c : ℝ, 0 < c ∧ T (1, v a) = c • x a) ∧
    (∀ φ a, 0 ≤ F φ (x a)) ∧ (∀ Z, IsFacet v Z ↔ ∃ φ, Z = {a | F φ (x a) = 0}) ∧ ∀ φ φ', {a | F φ (x a) = 0} = {a | F φ' (x a) = 0} → φ = φ'
def IsStar {W I : Type} [AddCommGroup W] [Module ℝ W] (D : ℕ) (h : Dual ℝ W) (p : I → Dual ℝ W) : Prop :=
  finrank ℝ W = D + 2 ∧
  (∃ (V : Type) (_ : Fintype V) (x : V → W), (∀ y, (h y = 0 ∧ ∀ i, 0 ≤ p i y) ↔ ∃ c : V → ℝ, (∀ a, 0 ≤ c a) ∧ y = ∑ a, c a • x a) ∧
    IsConeOver D x p ∧ ∀ a, {i | p i (x a) = 0}.ncard = D) ∧
  ∃ u, h u < 0 ∧ ∀ i, 0 < p i u
theorem cone_pol {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 1)} {l : Φ → EV (D + 1)} : IsConeOver D x (fun φ => form (l φ)) ↔ Pol x l
theorem star_iff {D : ℕ} (hD : 2 ≤ D) {I : Type} [Fintype I] {h : EV (D + 2)} {p : I → EV (D + 2)} : IsStar D (form h) (fun i => form (p i)) ↔ Star h p
```

Differences and notes:

- `IsPolytope` and `IsFacet` are defined in `Library/LargeLayout/Notions.lean` with the same text as in `Challenge.lean`; `PrintedStar.lean` proves that they agree. `LargeLayout.lean` does this for `IsBasic` and `IsRegularOn`, which the entries A.1 and A.2 use.
- `W` is any real vector space of dimension `D + 2`; the paper has `D = d - 1`. The rational structure of `E` is not a part of the definition.
- A cone over a polytope is given by one vector on each of its edges (`IsConeOver`). The set `Φ` is the cone that these vectors generate, and "simple" means that each vertex is on exactly `D` facets.
- `star_iff` says that a star in this sense is a star in the sense of the library (`PT4.Dm.Star`), the form that Theorem 4.2 and the steps of Section 4 use. It needs `D ≥ 2`; the paper has `d ≥ 4`.
- `cone_pol` compares the cones with the notion `Pol` of the library. The paper has no such sentence.
- Reader: a separate AI reader compared the statements of this entry, without the names and the proofs, with an earlier text of this paper: they cover the printed definition.

## Theorem 4.2

Printed text:

> Let $d\ge4$, let $h^0$ be a form on $E$ and $p^0=(p^0_i)_{i\in I}$ a finite list of forms. Let $c$ be a function that gives to each list $p=(p_i)_{i\in I}$ real numbers $c_i(p)$, $i\in I$, and that is continuous near $p^0$. Suppose that $h^0$ with the forms $p^0_i+c_i(p^0)h^0$ is a star. Then every neighbourhood of $p^0$ contains a non-empty open set of lists $p$ for which $h^0$ with the forms $p_i+c_i(p)h^0$ is a good star.

Status: proved. Lean: `MarkedFacets.families_host`.

Formal text:

```lean
theorem families_host : ∀ r : ℕ, PT4.Fdm.FamHostR (r + 5)
```

Differences and notes:

- The space of the paper has the dimension `r + 5` with `r = d - 4`.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- "Every neighbourhood of `p^0` contains a non-empty open set" is written as: `p^0` lies in the closure of the interior.
- Lean does not ask that the members of the family are stars, and it says over which fields the points are.
- Reader, against the printed text: `families_host` STRONGER: the lock also has a clause on fields.

## Step 4.a (good stars near a good star)

Printed text:

> If $\sigma$ is good with the number $\varepsilon$, each star whose coefficients differ by less than $\varepsilon/2$ from those of $\sigma$ is good. A linear bijection of $E$ with rational matrix, and rational positive factors at the single forms, take good stars to good stars.

Status: proved. Lean: `MarkedFacets.good_near`, `MarkedFacets.good_image`.

Formal text:

```lean
theorem good_near {m : ℕ} {I : Type} [Fintype I] {ε : ℝ} {h0 h : EV m} {p0 p : I → EV m} (G : GoodWith ε h0 p0) (S : Star h p)
    (hh : ∀ a, |h a - h0 a| < ε / 2) (hp : ∀ e a, |p e a - p0 e a| < ε / 2) : GoodWith (ε / 2) h p
```

Definition used:

```lean
def GoodWith {m : ℕ} {I : Type} [Fintype I] (ε : ℝ) (h0 : EV m) (p0 : I → EV m) : Prop :=
  Star h0 p0 ∧ 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N : ℕ) (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedR E H N h p
-- in Library.MarkedFacetSteps.StarFrame
```

Formal text:

```lean
theorem good_image {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarR h p) (L : EV m ≃ₗ[ℝ] EV m) (Lr : ∀ i j, ∃ x : ℚ, L (Pi.single j 1) i = x)
    {a : ℚ} {b : I → ℚ} (a0 : 0 < a) (b0 : ∀ e, 0 < b e) (hh : ∀ y, h' ⬝ᵥ L y = a * (h ⬝ᵥ y)) (hp : ∀ e y, p' e ⬝ᵥ L y = b e * (p e ⬝ᵥ y)) : FGoodStarR h' p'
```

Differences and notes:

- The first sentence has the number `ε/2`. The second one is for each linear bijection with a rational matrix and rational positive factors.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- Reader, against the printed text: `good_near`, `good_image` SAME.

## Step 4.b (the prism)

Printed text:

> There is a small function $e(y)$ such that for $e_i=(e(y)/2)^{i+1}$, $0\le i\le D-2$, and every $y\in S$ the following holds. $X_y$ is a $d$-polytope. Its facets are the bottom $t=0$, the top $\Pi=\{t=1\}$, and one facet for each $W_\tau$. Its vertices are the points $(f_i(y),0)$ and one point $u_c$ with $t=1$ for each complete flag $c=(\tau_0<\dots<\tau_{D-1})$ of proper faces of $G$. The facets that contain $u_c$ are $\Pi$ and the $W_\tau$, $\tau\in c$, and their $d$ forms are independent. The facets that contain $(f_i(y),0)$ are the bottom and the $W_\tau$ with $i\in\tau$. One edge at $u_c$ does not lie in $\Pi$, and it ends at $(f_i(y),0)$, $\tau_0=\{i\}$. All vertices are regular in $y$.

Status: proved. Lean: `MarkedFacets.prism`, `MarkedFacets.prism_table`.

Formal text:

```lean
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]
theorem prism (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ ∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y)
```

Formal text:

```lean
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]
theorem prism_table (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ (∀ o a, Reg E0 H0 fun y => pf (n y) (e y / 2) o a) ∧
      (∃ (_ : Fintype (Flags (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O), ∀ y, Rlz C (fun nn => pf (n y) (e y / 2) (some nn)) (pf (n y) (e y / 2) none) (sht D) (fun c => Prm.em (1, U y c) 1) fun i => Prm.em (1, F y i) 0) ∧
      ∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y)
```

Differences and notes:

- `prism_table` adds the table of `X_y` that the later steps use. The dimension is `D ≥ 2` in Lean, and `D ≥ 3` in print.
- Reader, against the printed text: `prism` SAME: it also has Step 4.c. `prism_table` STRONGER: also the table of vertices and facets.

## Step 4.c (the bottom is seen from the top)

Printed text:

> Fix $i$. The forms of those facets of $X_y$ that contain $(f_i(y),0)$ and meet the top have rank $d$, and their common zeros are the multiples of $(f_i(y),0)$.

Status: proved. Lean: `MarkedFacets.prism`.

Formal text:

```lean
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]
theorem prism (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ ∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y)
```

Differences and notes:

- A part of the Lean theorem of Step 4.b.
- No separate reader compared this entry alone with the print; the theorem was read as a part of Step 4.b.

## Step 4.d (a corner with many facets)

Printed text:

> There are rational vectors $a^1,\dots,a^R$ in $\mathbb R^D$ with positive entries such that
>
> **(A)** the polyhedron $T=\{z\in\mathbb R^D:\ z\ge0,\ \langle a^r,z\rangle\ge1,\ r=1,\dots,R\}$ is simple, and each of its $D+R$ inequalities gives a facet;
>
> **(B)** $a^1_s-2a^2_s+a^3_s\ne0$ for $s=1,\dots,D$.
>
> All lists of vectors near $(a^1,\dots,a^R)$ have the same properties.

Status: proved. Lean: `MarkedFacets.corner_many`.

Formal text:

```lean
theorem corner_many (D : ℕ) (hD : 2 ≤ D) (μ : Type) [Fintype μ] : ∃ a : Fin 3 ⊕ μ → Fin D → ℚ, ∃ δ : ℝ, 0 < δ ∧
    ∀ α : Fin 3 ⊕ μ → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → CornerOK α
```

Definition used:

```lean
structure CornerOK {D : ℕ} {μ : Type} [Fintype μ] (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop where
  pos : ∀ r s, 0 < α r s
  simple : ∀ z : Fin D → ℝ, (∀ s, 0 ≤ z s) → (∀ r, 1 ≤ ∑ s, α r s * z s) → ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ), (∀ s, z s ≠ 0 → d s = 0) → (∀ r, ∑ s, α r s * z s ≠ 1 → g r = 0) →
    (∀ s, d s + ∑ r, g r * α r s = 0) → (∀ s, d s = 0) ∧ ∀ r, g r = 0
  fz : ∀ s, ∃ z : Fin D → ℝ, z s = 0 ∧ (∀ s', s' ≠ s → 0 < z s') ∧ ∀ r, 1 < ∑ s, α r s * z s
  fa : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s
  B : ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0
-- in Library.MarkedFacetSteps.StarFrame
```

Differences and notes:

- Holds in Lean for each number `R ≥ 3` of the points and for `D ≥ 2`.
- The proof in `Library/` is by general position.
- Reader, against the printed text: `corner_many` SAME. The second proof `CornerCuts.st_corner` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.CornerCuts.st_corner` in `ShortProofs/CornerCuts.lean`, with the same statement. Its lemmas are in `Library/MarkedFacetSteps/CornerRows.lean`. It follows the printed proof. It proves that the tight forms are independent; the print counts at most `D` of them.

## Step 4.e (the star at a vertex)

Printed text:

> The forms $H\in H(v)$ and $1$ are a basis of $E^*$. In the coordinates $z_H=H/\varepsilon$ and $1$ the list $\sigma_v(y)=\bigl(h_v/\varepsilon;\ (p/\varepsilon)_{p\in I_v}\bigr)$ is
>
> $$\tag{4.7}
> \frac{h_v}\varepsilon=\sum_Hz_H-\omega,\quad \frac H\varepsilon=z_H,\quad
> \frac{E^r_l}\varepsilon=\sum_sa^r_{l,s}z_{H_s}-1-\kappa\eta_r(y)\theta_l(v)-\kappa\eta_r(y)\,\varepsilon\sum_H\mu_H(y)z_H,$$
>
> where $\theta_l=\theta_l(v)+\sum_H\mu_H(y)H$, and the $\mu_H$ are regular in $y$. With $\kappa=\varepsilon=0$ on the right sides of (4.7) we get a rational star $\sigma_v^0$ that depends only on the vectors $a^r_l$, $l\ni v$. There are rational vectors $a^r_l$, as near to the $a^r$ as we like, such that $\sigma_v^0$ is good for all $v$.

Status: proved. Lean: `MarkedFacets.star_formula`, `MarkedFacets.mu_reg`, `MarkedFacets.starw`, `MarkedFacets.good_vectors`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}
theorem star_formula (R : Rlz C H ph s u f) (e0 : 0 < ε) (v : G) :
    (∀ t : EV (D + 2), ∃! c : (Fin (D + 1) → ℝ) × ℝ, t = ∑ m, c.1 m • H (C.Hv v m) + c.2 • s) ∧
    (∀ t y : EV (D + 2), t ⬝ᵥ y = (t ⬝ᵥ u v) * (s ⬝ᵥ y) + ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (H (C.Hv v m) ⬝ᵥ y)) ∧
    (∀ y, cap C H s ω ε v ⬝ᵥ y / ε = ∑ m, H (C.Hv v m) ⬝ᵥ y / ε - ω * (s ⬝ᵥ y)) ∧
    ∀ a r y, KF C T H ph s th ε κ w (.inr (C.ed v a, r)) ⬝ᵥ y / ε = ∑ i, T (C.ed v a) r i * (H (C.Hv v (C.q v a i)) ⬝ᵥ y / ε) - s ⬝ᵥ y - κ * eta w r * (th (C.ed v a) ⬝ᵥ u v) * (s ⬝ᵥ y)
      - κ * eta w r * ε * ∑ m : Fin (D + 1), dc C H s v (th (C.ed v a)) m.castSucc * (H (C.Hv v m) ⬝ᵥ y / ε)
```

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
theorem mu_reg (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)) (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a) (v : G) (l : L) (i) :
    Reg E0 H0 fun y => dc C (Hy y) (sy y) v (ty y l) i
```

Definition used:

```lean
structure Rlz {D : ℕ} {G N L B : Type} [Fintype G] [Fintype B] (C : Comb D G N L B) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (u : G → EV (D + 2)) (f : B → EV (D + 2)) : Prop where
  un : ∀ n v, 0 ≤ H n ⬝ᵥ u v ∧ (H n ⬝ᵥ u v = 0 ↔ ∃ m, C.Hv v m = n)
  uk : ∀ v y, (∀ m, H (C.Hv v m) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • u v
  up : ∀ v, 0 < ph ⬝ᵥ u v
  us : ∀ v, s ⬝ᵥ u v = 1
  fn : ∀ n b, 0 ≤ H n ⬝ᵥ f b ∧ (H n ⬝ᵥ f b = 0 ↔ C.Zn n b)
  fp : ∀ b, ph ⬝ᵥ f b = 0
  fs : ∀ b, s ⬝ᵥ f b = 1
  fk : ∀ b y, (∀ n, C.Zn n b → H n ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • f b
  k0 : ∀ y, (∀ b, y ⬝ᵥ f b = 0) → ∃ c : ℝ, y = c • ph
  comp : ∀ y, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → ∃ (c : G → ℝ) (d : B → ℝ), (∀ v, 0 ≤ c v) ∧ (∀ b, 0 ≤ d b) ∧ y = ∑ v, c v • u v + ∑ b, d b • f b
-- in Library.FacetEveryDimension.Defs
```

Formal text:

```lean
variable {D : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)
theorem starw (hD : 2 ≤ D) {l ω : ℝ} (l0 : 0 < l) (hω : (D : ℝ) + 1 < l * (ω - 1)) {τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, Tw l (τ a)) : Star (hw D ω) (LSR q τ)
```

Definition used:

```lean
structure Tw (l : ℝ) (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop where
  lo : ∀ r s, l ≤ α r s
  sm : Simp α fun _ => 1
  fac : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s
-- in Library.MarkedFacetSteps.CornerStar
```

Definition used:

```lean
def Simp (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Prop :=
  ∀ z : Fin D → ℝ, (∀ s, 0 ≤ z s) → (∀ r, b r ≤ ∑ s, α r s * z s) → ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ), (∀ s, z s ≠ 0 → d s = 0) → (∀ r, ∑ s, α r s * z s ≠ b r → g r = 0) →
    (∀ s, d s + ∑ r, g r * α r s = 0) → (∀ s, d s = 0) ∧ ∀ r, g r = 0
-- in Library.MarkedFacetSteps.CornerStar
```

Formal text:

```lean
variable {D : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)
variable {ω : ℝ} [hw0 : Fact (0 < ω)]
variable {G N L B : Type} {C : Comb D G N L B}
variable {G N L B : Type} {C : Comb D G N L B}
theorem good_vectors [Finite G] [Finite L] (hD : 3 ≤ D) {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : (D : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ))
```

Differences and notes:

- Four Lean theorems.
- The Lean bound for `ω` is weaker than the printed one.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- Reader, against the printed text: `star_formula`, `mu_reg`, `starw`, `good_vectors` SAME: one part of the step; the four theorems together are the step.

## Step 4.f (the shape of $K_y$)

Printed text:

> There is a small function $\varepsilon(y)$ such that for $\varepsilon=\varepsilon(y)$ and every $y\in S$:
>
> **(a)** $K_y$ is a $d$-polytope. Its vertices are the vertices $(f_i(y),0)$ of $X_y$, near which $K_y=X_y$, and the vertices of the facets $P_v=K_y\cap\{h_v=0\}$. The facets of $K_y$ are given by the $h_v$, the $E^r_l$ and all facet forms of $X_y$. Which vertices lie on which facets does not depend on $y$.
>
> **(b)** $P_v$ is a simple $D$-polytope, and its facets are given by exactly the forms in $I_v$.
>
> **(c)** The $U_v$ are $d$-polytopes and pairwise disjoint, $U_v\cap K_y=P_v$, and all facet forms of $X_y$ outside $H(v)$, all $E^r_l$ with $v\notin l$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v$.
>
> **(d)** The coefficients of $\sigma_v(y)$ differ from those of $\sigma_v^0$ by less than $\varepsilon_v$.

Status: proved. Lean: `MarkedFacets.shape`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
theorem shape [Nonempty G] (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y))
    (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (pr : ∀ a, Reg E0 H0 fun y => phy y a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (ur : ∀ v a, Reg E0 H0 fun y => uy y v a) (fr : ∀ b a, Reg E0 H0 fun y => fy y b a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (hw' : ∀ y m, |wy y m| ≤ 1)
    {T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {ω' : ℕ} {a0 κ0 : ℝ} (lo : ∀ l r i, a0 ≤ T' l r i) (h01 : κ0 ≤ 1) (hκ0 : KapOK (fun l r i => (T' l r i : ℝ)) κ0) (β0 : 0 < β) (hβ : 1 + 4 * κ0 < a0 * β) (om : 2 * β < (ω' : ℝ))
    {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ κ0) {εv : ℝ} (hε : 8 * κ < εv) (gd : ∀ v, GoodWith εv (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) [Fintype (PV C (fun l r i => (T' l r i : ℝ)) (ω' : ℝ))] :
    ∃ ε : Basic E0 H0 → ℝ, Small ε ∧ ∀ y, ∃ x, ShapeAt C (fun l r i => (T' l r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ (wy y) ω' εv x
```

Differences and notes:

- Parts (a) to (d) are one Lean theorem, for each `κ` below a bound. The Lean conditions on `β` and `ω` are weaker than the printed ones.
- The proof of (b) in `Library/` uses the good stars.
- Reader, against the printed text: `shape` SAME. The second proof `SectionPolytope.shape` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.SectionPolytope.shape` in `ShortProofs/SectionPolytope.lean`, with the same statement. It follows the printed proof. The argument along sequences is one application of compactness to finitely many closed conditions.

## Step 4.g (an edge knows the point $y$ and the frame)

Printed text:

> Let $l$ be an edge of $\Gamma_0$, and let $[p,p']=\det(H_1,\dots,H_D,p,p')$ for two forms on $E$. For all $r,r'$ we have $[E^r_l,E^{r'}_l]=\lambda\,(\eta_{r'}(y)-\eta_r(y))$ with a number $\lambda\ne0$ that does not depend on $r,r'$. So for $r>3$
>
> $$\tag{4.9}
> \chi_r:=\frac{[E^1_l,E^r_l]\,[E^2_l,E^3_l]}{[E^2_l,E^r_l]\,[E^1_l,E^3_l]}=\frac{\eta_r}{2(\eta_r-1)},\qquad \eta_r=\frac{2\chi_r}{2\chi_r-1}.$$
>
> If a linear bijection of $E^*$ has all of $H_1,\dots,H_D,E^1_l,\dots,E^R_l$ as eigenvectors, it is a multiple of the identity.

Status: proved. Lean: `MarkedFacets.frame_bracket`, `MarkedFacets.frame_cross`, `MarkedFacets.frame_eigen`.

Formal text:

```lean
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}
theorem frame_bracket (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = lam * (eta u r' - eta u r)
```

Definition used:

```lean
structure EdgeForms {D : ℕ} (H : Fin D → EV (D + 2)) (S θ v w : EV (D + 2)) : Prop where
  ind : ∀ d : Fin D → ℝ, ∑ s, d s • H s = 0 → d = 0
  hv : ∀ s, H s ⬝ᵥ v = 0
  hw : ∀ s, H s ⬝ᵥ w = 0
  Sv : S ⬝ᵥ v = 1
  Sw : S ⬝ᵥ w = 1
  tv : θ ⬝ᵥ v = 0
  tw : θ ⬝ᵥ w = 1
-- in Library.MarkedFacetSteps.StarFrame
```

Formal text:

```lean
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}
theorem frame_cross (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    let χ := brk H (E (.inl 0)) (E (.inr m)) * brk H (E (.inl 1)) (E (.inl 2)) / (brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)))
    let η := eta u (.inr m)
    brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 ∧ 2 * (η - 1) ≠ 0 ∧ χ = η / (2 * (η - 1)) ∧ 2 * χ - 1 ≠ 0 ∧ η = 2 * χ / (2 * χ - 1)
```

Formal text:

```lean
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}
theorem frame_eigen (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (hB : ∀ s, a (.inl 0) s - 2 * a (.inl 1) s + a (.inl 2) s ≠ 0) (A : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h1 : ∀ s, ∃ c : ℝ, A (H s) = c • H s) (h2 : ∀ r, ∃ c : ℝ, A (cut a ε κ u H S θ r) = c • cut a ε κ u H S θ r) : ∃ c : ℝ, ∀ z, A z = c • z
```

Differences and notes:

- One Lean theorem for each of the three sentences, with the numbers of the paper.
- Reader, against the printed text: `frame_bracket`, `frame_cross`, `frame_eigen` SAME: one sentence of the step. The second proofs `CrossFrame.frame_bracket_short`, `CrossFrame.frame_cross_short`, `CrossFrame.st_frame_eigen` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.CrossFrame.frame_bracket_short`, `MarkedFacetsShort.CrossFrame.frame_cross_short`, `MarkedFacetsShort.CrossFrame.st_frame_eigen` in `ShortProofs/CrossFrame.lean`, with the same statements. They follow the printed proof.

## Step 4.h (one lattice)

Printed text:

> $J_y$ is a $d$-polytope. Its vertices are the vertices of $K_y$ and those of all $R_v(y)$. Its facets are the bottom, one facet $M_p$ for each form $p\in\bigcup_vI_v$, and the facets $q_k=0$ of all $R_v(y)$. The facet $M_p$ contains the vertices of $K_y$ on $p=0$ and the vertices on $p=0$ of all $R_v(y)$ with $p\in I_v$. The facet $q_k=0$ of $R_v(y)$ keeps its vertices. So the face lattice of $J_y$ does not depend on $y$.

Status: proved. Lean: `MarkedFacets.union_one_lattice`, `MarkedFacets.whole`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]
theorem union_one_lattice (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (y : Basic E0 H0) : JAt C T Hy phy sy fy ty ε κ ω wy xh sh Z y
```

Definition used:

```lean
structure Gluing (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (uy : Basic E0 H0 → G → EV (D + 2)) (fy : Basic E0 H0 → B → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω β lam : ℝ) (wy : Basic E0 H0 → μ → ℝ)
    (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop) : Prop where
  R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)
  t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0
  t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1
  P : ∀ y, CutAt C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω β lam
  k0 : 0 < κ
  dt : ∀ l i, T l (.inl 0) i - 2 * T l (.inl 1) i + T l (.inl 2) i ≠ 0
  wi : Function.Injective wy
  st : ∀ y v, Star (cap C (Hy y) (sy y) ω (ε y) v) fun i => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i)
  HH : Hst (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) (fun y => cap C (Hy y) (sy y) ω (ε y)) (rrR C) xh sh Z
  lock : ∀ v (w : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ k a, 0 ≤ t k ⬝ᵥ w a ∧ (t k ⬝ᵥ w a = 0 ↔ Z v (.inr k) a)) →
    ∃ (y : Basic E0 H0) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), ∀ a, 0 < c a ∧ w a = c a • Ψ (xh v y a)
-- in Library.MarkedFacetSteps.GluedLattice
```

Definition used:

```lean
structure JAt (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (fy : Basic E0 H0 → B → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ)
    (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop) (y : Basic E0 H0) : Prop where
  pol : Pol (XV fy xh y) (HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y)
  uni : ∀ z, (∀ F, 0 ≤ HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y F ⬝ᵥ z) ↔ InK C T Hy phy sy ty ε κ ω wy y z ∨ ∃ v, InR C T Hy phy sy ty ε κ ω wy sh y v z
  tab : ∀ F V, HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y F ⬝ᵥ XV fy xh y V = 0 ↔ Tb (rrR C) (zfR C) Z F V
  pv : ∀ v z, (InR C T Hy phy sy ty ε κ ω wy sh y v z ∧ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0) ↔ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0 ∧ ∀ i, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z
  kvx : ∀ (v : G) (W : Finset (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ))) (z : EV (D + 2)), W.card = D → z ≠ 0 → cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0 → (∀ i, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z) → (∀ i, KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z = 0 ↔ i ∈ W) →
    ∃ a, ∃ c : ℝ, 0 < c ∧ z = c • xh v y a
  hid : ∀ v k V, HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y (.inr ⟨v, k⟩) ⬝ᵥ XV fy xh y V = 0 → ∃ a, V = .inr ⟨v, a⟩ ∧ Z v (.inr k) a
-- in Library.MarkedFacetSteps.GluedLattice
```

Definition used:

```lean
structure Rlz {D : ℕ} {G N L B : Type} [Fintype G] [Fintype B] (C : Comb D G N L B) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (u : G → EV (D + 2)) (f : B → EV (D + 2)) : Prop where
  un : ∀ n v, 0 ≤ H n ⬝ᵥ u v ∧ (H n ⬝ᵥ u v = 0 ↔ ∃ m, C.Hv v m = n)
  uk : ∀ v y, (∀ m, H (C.Hv v m) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • u v
  up : ∀ v, 0 < ph ⬝ᵥ u v
  us : ∀ v, s ⬝ᵥ u v = 1
  fn : ∀ n b, 0 ≤ H n ⬝ᵥ f b ∧ (H n ⬝ᵥ f b = 0 ↔ C.Zn n b)
  fp : ∀ b, ph ⬝ᵥ f b = 0
  fs : ∀ b, s ⬝ᵥ f b = 1
  fk : ∀ b y, (∀ n, C.Zn n b → H n ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • f b
  k0 : ∀ y, (∀ b, y ⬝ᵥ f b = 0) → ∃ c : ℝ, y = c • ph
  comp : ∀ y, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → ∃ (c : G → ℝ) (d : B → ℝ), (∀ v, 0 ≤ c v) ∧ (∀ b, 0 ≤ d b) ∧ y = ∑ v, c v • u v + ∑ b, d b • f b
-- in Library.FacetEveryDimension.Defs
```

Definition used:

```lean
structure CutAt (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (th : L → EV (D + 2)) (ε κ : ℝ) (w : μ → ℝ) (ω β lam : ℝ) : Prop where
  e0 : 0 < ε
  b0 : 0 < β
  l0 : 0 < lam
  om : 2 * β < ω
  low : ∀ l r y, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → lam * (∑ i, H (C.tri l i) ⬝ᵥ y - β * (ε * (s ⬝ᵥ y))) ≤ KF C T H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y
  ti : ∀ l y, y ≠ 0 → (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → (∀ r, 0 ≤ KF C T H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y) → ∀ (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)), Y.Nonempty →
    (∀ i ∈ X, H (C.tri l i) ⬝ᵥ y = 0) → (∀ r ∈ Y, KF C T H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = 0) → X.card + Y.card ≤ D
  sm : Sm C H ph s ((ω + β) * ε)
-- in Library.MarkedFacetSteps.CutBounds
```

Definition used:

```lean
noncomputable def KF (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (th : L → EV (D + 2)) (ε κ : ℝ) (w : μ → ℝ) : Option N ⊕ L × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl none => ph
  | .inl (some n) => H n
  | .inr (l, r) => cut (T l) ε κ w (fun i => H (C.tri l i)) s (th l) r
-- in Library.MarkedFacetSteps.CutBounds
```

Definition used:

```lean
structure Hst (A : K → P → (EV (D + 2))) (h : K → G → (EV (D + 2))) (r : G → I → P) (x : ∀ v, K → U v → (EV (D + 2))) (s : ∀ v, K → S v → (EV (D + 2))) (Z : ∀ v, Option I ⊕ S v → U v → Prop) : Prop where
  pol : ∀ v j, Pol (x v j) (fct (h j v) (fun i => A j (r v i)) (s v j))
  tab : ∀ v j g u, fct (h j v) (fun i => A j (r v i)) (s v j) g ⬝ᵥ x v j u = 0 ↔ Z v g u
  phi : ∀ v j y, h j v ⬝ᵥ y = 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → ∀ σ, 0 ≤ s v j σ ⬝ᵥ y
  uni : ∀ v u u', Z v (.inl none) u → (∀ i, Z v (.inl (some i)) u → Z v (.inl (some i)) u') → u' = u
-- in Library.FacetEveryDimension.Glue
```

Definition used:

```lean
def XV (f : K → B → (EV (D + 2))) (x : ∀ v, K → U v → (EV (D + 2))) (j : K) : B ⊕ (Σ v, U v) → (EV (D + 2))
  | .inl b => f j b
  | .inr q => x q.1 j q.2
-- in Library.FacetEveryDimension.Glue
```

Definition used:

```lean
def HF (A : K → P → (EV (D + 2))) (s : ∀ v, K → S v → (EV (D + 2))) (j : K) : P ⊕ (Σ v, S v) → (EV (D + 2))
  | .inl p => A j p
  | .inr q => s q.1 j q.2
-- in Library.FacetEveryDimension.Glue
```

Definition used:

```lean
def InK (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ) (y : Basic E0 H0) (z : EV (D + 2)) : Prop :=
  ∀ o, 0 ≤ KA C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω o ⬝ᵥ z
-- in Library.MarkedFacetSteps.GluedLattice
```

Definition used:

```lean
def InR (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (y : Basic E0 H0) (v : G) (z : EV (D + 2)) : Prop :=
  InU C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω v z ∧ ∀ k, 0 ≤ sh v y k ⬝ᵥ z
-- in Library.MarkedFacetSteps.GluedLattice
```

Formal text:

```lean
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O] {μ : Type} [Fintype μ]
theorem whole (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w)
    {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l β : ℝ} (hl : ∀ r i, l < a r i) (β0 : 0 < β) (hβ : 1 < l * β) {ω : ℕ} (hω : ((D : ℝ) + 1) * β + 1 < ω) {ρ : ℝ} (ρ0 : 0 < ρ) (M : ℕ) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U0 : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U0 y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U0 y)) ∧
      ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O),
      let Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2) := fun y nn => pf (n y) (e y / 2) (some nn)
      let phy : Basic E0 H0 → EV (D + 2) := fun y => pf (n y) (e y / 2) none
      let sy : Basic E0 H0 → EV (D + 2) := fun _ => sht D
      let uy : Basic E0 H0 → Flags (F y0) → EV (D + 2) := fun y c => Prm.em (1, U0 y c) 1
      let fy : Basic E0 H0 → O → EV (D + 2) := fun y i => Prm.em (1, F y i) 0
      let ty : Basic E0 H0 → L → EV (D + 2) := fun y l => thp (sht D) (uy y (C.e0 l)) (uy y (C.e1 l))
      ∃ (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (κ' : ℚ) (lam : ℝ) (ε : Basic E0 H0 → ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
        (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
        (∀ e r i, |(T' e r i : ℝ) - a r i| < ρ) ∧ Small ε ∧ Gluing C (fun e r i => (T' e r i : ℝ)) Hy phy sy uy fy ty ε κ' ω β lam w xh sh Z ∧ (∀ v, M ≤ Fintype.card (U v)) ∧
        (∀ v u, ∃ k : Basic E0 H0 → ℝ, (∀ y, 0 < k y) ∧ ∀ i, Reg E0 H0 fun y => k y * xh v y u i) ∧
        (∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ (∀ v, GoodWith εv (hw D ω) (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) ∧
          ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (w y) ω εv x) ∧
        (∀ y, JAt C (fun e r i => (T' e r i : ℝ)) Hy phy sy fy ty ε κ' ω w xh sh Z y) ∧
        ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M' : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M' F ⬝ᵥ wh V ∧ (M' F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) → ∃! y, Eqv (XV fy xh y) wh
```

Differences and notes:

- The claims are on the cones over the polytopes.
- The data of the construction (the tables of the polytopes `X_y`, the slope forms, the small number `ε`, the hosts with their properties) are the hypothesis `Gluing`. The theorems `gluing_exists` and `whole` prove that such data exist for the prisms of Step 4.b and each regular family over a closed non-empty `S`, in dimension at least 3. Polytopes are cones in `ℝ^(D+2)`.
- Reader, against the printed text: `union_one_lattice` SAME: its hypothesis is the construction before the step. `whole` STRONGER: also that all data of the construction exist for the family. The second proof `UnionOneLattice.union_one_lattice` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.UnionOneLattice.union_one_lattice` in `ShortProofs/UnionOneLattice.lean`, with the same statement. It follows the printed proof. The setting and the lemmas on the gluing are those of `Library/`.

## Step 4.i (at each vertex of the top)

Printed text:

> Fix a vertex $v$ of $\Gamma_0$. The facets $q_k=0$ of $R_v$ are facets of $P$ with the same vertices, by Step 4.h. So their forms for $w$, and the vectors $\hat w_a$ for the names $a$ of the vertices of $R_v$, satisfy the hypothesis of the lock (H3). Hence there are a point $y_v\in S$ and a linear bijection $\Psi_v\colon E\to\mathbb R^{d+1}$ that takes the vertex vectors of $R_v(y_v)$ to positive multiples of the vectors $\hat w_a$. Moreover, for each $p\in I_v$ the form $M_p^*\circ\Psi_v$ is a positive multiple of the form $p$ at the point $y_v$.

Status: proved. Lean: `MarkedFacets.ev1`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]
theorem ev1 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) (v : G) :
    ∃ (y : Basic E0 H0) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), (∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ (xh v y a)) ∧
      ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z)
```

Differences and notes:

- A realization is given by the vectors of its vertices and the forms of its facets.
- The data of the construction (the tables of the polytopes `X_y`, the slope forms, the small number `ε`, the hosts with their properties) are the hypothesis `Gluing`. The theorems `gluing_exists` and `whole` prove that such data exist for the prisms of Step 4.b and each regular family over a closed non-empty `S`, in dimension at least 3. Polytopes are cones in `ℝ^(D+2)`.
- Reader, against the printed text: `ev1` SAME.

## Step 4.j (one point and one frame)

Printed text:

> All points $y_v$ are one point $y\in S$, and after a change by positive factors all $\Psi_v$ are one map $\Psi$.

Status: proved. Lean: `MarkedFacets.ev2`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]
theorem ev2 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (yv : G → Basic E0 H0) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy (yv v)) (phy (yv v)) (sy (yv v)) (ty (yv v)) (ε (yv v)) κ (wy (yv v)) (rrR C v i) ⬝ᵥ z)) :
    ∃ (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), ∀ v, yv v = y ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z
```

Differences and notes:

- Holds for all data with the conclusion of Step 4.i.
- The data of the construction (the tables of the polytopes `X_y`, the slope forms, the small number `ε`, the hosts with their properties) are the hypothesis `Gluing`. The theorems `gluing_exists` and `whole` prove that such data exist for the prisms of Step 4.b and each regular family over a closed non-empty `S`, in dimension at least 3. Polytopes are cones in `ℝ^(D+2)`.
- Reader, against the printed text: `ev2` SAME.

## Step 4.k (all vertices)

Printed text:

> $\Psi$ takes the vertex vectors of $J_y$ to positive multiples of the vectors $\hat w_a$. So $w$ is equivalent to $J_y$.

Status: proved. Lean: `MarkedFacets.ev3`, `MarkedFacets.every`, `MarkedFacets.whole`.

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]
theorem ev3 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V))
    (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (hΨ : ∀ v, ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z) (h1 : ∀ v, ∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ v (xh v y a))
    (h2 : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z)) :
    (∀ V, ∃ c : ℝ, 0 < c ∧ Ψ0 (XV fy xh y V) = c • wh V) ∧ Eqv (XV fy xh y) wh
```

Formal text:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]
theorem every (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) :
    ∃! y, Eqv (XV fy xh y) wh
```

Formal text:

```lean
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O] {μ : Type} [Fintype μ]
theorem whole (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w)
    {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l β : ℝ} (hl : ∀ r i, l < a r i) (β0 : 0 < β) (hβ : 1 < l * β) {ω : ℕ} (hω : ((D : ℝ) + 1) * β + 1 < ω) {ρ : ℝ} (ρ0 : 0 < ρ) (M : ℕ) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U0 : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U0 y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U0 y)) ∧
      ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O),
      let Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2) := fun y nn => pf (n y) (e y / 2) (some nn)
      let phy : Basic E0 H0 → EV (D + 2) := fun y => pf (n y) (e y / 2) none
      let sy : Basic E0 H0 → EV (D + 2) := fun _ => sht D
      let uy : Basic E0 H0 → Flags (F y0) → EV (D + 2) := fun y c => Prm.em (1, U0 y c) 1
      let fy : Basic E0 H0 → O → EV (D + 2) := fun y i => Prm.em (1, F y i) 0
      let ty : Basic E0 H0 → L → EV (D + 2) := fun y l => thp (sht D) (uy y (C.e0 l)) (uy y (C.e1 l))
      ∃ (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (κ' : ℚ) (lam : ℝ) (ε : Basic E0 H0 → ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
        (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
        (∀ e r i, |(T' e r i : ℝ) - a r i| < ρ) ∧ Small ε ∧ Gluing C (fun e r i => (T' e r i : ℝ)) Hy phy sy uy fy ty ε κ' ω β lam w xh sh Z ∧ (∀ v, M ≤ Fintype.card (U v)) ∧
        (∀ v u, ∃ k : Basic E0 H0 → ℝ, (∀ y, 0 < k y) ∧ ∀ i, Reg E0 H0 fun y => k y * xh v y u i) ∧
        (∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ (∀ v, GoodWith εv (hw D ω) (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) ∧
          ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (w y) ω εv x) ∧
        (∀ y, JAt C (fun e r i => (T' e r i : ℝ)) Hy phy sy fy ty ε κ' ω w xh sh Z y) ∧
        ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M' : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M' F ⬝ᵥ wh V ∧ (M' F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) → ∃! y, Eqv (XV fy xh y) wh
```

Differences and notes:

- Equivalence is written with one linear bijection and positive factors.
- The data of the construction (the tables of the polytopes `X_y`, the slope forms, the small number `ε`, the hosts with their properties) are the hypothesis `Gluing`. The theorems `gluing_exists` and `whole` prove that such data exist for the prisms of Step 4.b and each regular family over a closed non-empty `S`, in dimension at least 3. Polytopes are cones in `ℝ^(D+2)`.
- Reader, against the printed text: `ev3` SAME. `every` STRONGER: there is exactly one y.

## Step 6.a (from a carrier to a polytope with shape space $S$)

Printed text:

> Let $X_y$, $y\in S$, be a carrier and $N$ a number. There are a $d$-polytope $P$ with more than $N$ vertices, realizations $J_y\subseteq X_y$ of $P$ with vertices regular in $y$, and a bijection $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that every realization in the class $\Theta^{-1}(y)$ is equivalent to $J_y$. Each face of $X_y$ without a vertex in $V_0$ is a face of $J_y$, with the same names.

Status: proved. Lean: `MarkedFacets.every_carrier_has_a_polytope`.

Formal text:

```lean
theorem every_carrier_has_a_polytope {D : ℕ} (hD : 3 ≤ D) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W : Type} [Fintype W]
    {X : Basic E H → W → Fin (D + 1) → ℝ} {V0 : Set W} (C : Carrier E H X V0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin (D + 1) → ℝ) (J : Basic E H → V → Fin (D + 1) → ℝ) (e : {a // a ∉ V0} → V) (Θ : PT4.G.Cls P ≃ₜ Basic E H),
      IsPolytope P ∧ N < Fintype.card V ∧
      (∀ y, IsPolytope (J y) ∧ IsCombIso P (J y) (Equiv.refl V) ∧ convexHull ℝ (Set.range (J y)) ⊆ convexHull ℝ (Set.range (X y))) ∧
      (∀ v k, Reg E H fun y => J y v k) ∧
      PT4.G.Biregular Θ.toEquiv ∧
      (∀ (w : PT4.G.Real P) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ IsProjIso (J y) w.1 (Equiv.refl V)) ∧
      Function.Injective e ∧ (∀ y a, J y (e a) = X y a.1) ∧
      ∀ y, ∀ F : Set W, IsFace (X y) F → (∀ v ∈ F, v ∉ V0) → IsFace (J y) (e '' {a | a.1 ∈ F})
```

Differences and notes:

- Holds in Lean for each non-empty basic set `S`, for `d ≥ 4`.
- Reader, against the printed text: `every_carrier_has_a_polytope` SAME.

## Step 6.b (gluing two carriers at simple vertices)

Printed text:

> Let $X_y,X'_y$ be carriers over $S$ with tops $\Pi,\Pi'$. Let $u$ be a vertex of $\Pi$ and $u'$ a vertex of $\Pi'$. There is a carrier $X_y\#X'_y$ over $S$ whose vertices are those of $X_y$ except $u$ and those of $X'_y$ except $u'$, up to one projective map for each of the two parts, that is, a linear bijection of the cones. Its top is a sum of $\Pi$ and $\Pi'$. The facets of $X_y$ without $u$ and the facets of $X'_y$ without $u'$ are facets of the sum, and their shapes do not change.

Status: proved. Lean: `MarkedFacets.gluing_two_carriers`.

Formal text:

```lean
theorem gluing_two_carriers {D : ℕ} (hD : 3 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W W' : Type} [Fintype W] [Fintype W']
    {X : Basic E H → W → Fin (D + 1) → ℝ} {X' : Basic E H → W' → Fin (D + 1) → ℝ} {Pi : Set W} {Pi' : Set W'} (C : Carrier E H X Pi) (C' : Carrier E H X' Pi')
    (hP : ∀ y, IsFacet (X y) Pi) (hP' : ∀ y, IsFacet (X' y) Pi') {u : W} (hu : u ∈ Pi) {u' : W'} (hu' : u' ∈ Pi') :
    ∃ (Y : Basic E H → {v // v ≠ u} ⊕ {v // v ≠ u'} → Fin (D + 1) → ℝ) (P : Fin (D + 1) → Set W) (P' : Fin (D + 1) → Set W'),
      Carrier E H Y (jn Pi Pi') ∧ (∀ y, IsFacet (Y y) (jn Pi Pi')) ∧
      (∀ y, ∃ (T T' : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : {v // v ≠ u} → ℝ) (c' : {v // v ≠ u'} → ℝ), (∀ v, 0 < c v ∧ T (ve (X y v.1)) = c v • ve (Y y (.inl v))) ∧ ∀ v, 0 < c' v ∧ T' (ve (X' y v.1)) = c' v • ve (Y y (.inr v))) ∧
      (Function.Injective P ∧ P 0 = Pi ∧ ∀ y F, IsFacet (X y) F ∧ u ∈ F ↔ ∃ i, F = P i) ∧
      (Function.Injective P' ∧ P' 0 = Pi' ∧ ∀ y F, IsFacet (X' y) F ∧ u' ∈ F ↔ ∃ i, F = P' i) ∧
      ∀ y B, IsFacet (Y y) B ↔ (∃ F, IsFacet (X y) F ∧ u ∉ F ∧ B = Sum.inl '' {v | v.1 ∈ F}) ∨ (∃ F, IsFacet (X' y) F ∧ u' ∉ F ∧ B = Sum.inr '' {v | v.1 ∈ F}) ∨ ∃ i, B = jn (P i) (P' i)
```

Differences and notes:

- The complete list of the facets of the sum is a part of the Lean statement.
- Holds for each non-empty basic set `S`.
- Reader, against the printed text: `gluing_two_carriers` SAME. The second proof `GluedSum.gluing_two_carriers` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.GluedSum.gluing_two_carriers` in `ShortProofs/GluedSum.lean`, with the same statement. It follows the printed proof. The lemmas on carriers are those of `Library/`.

## Example 6.1 (four restriction maps)

Printed text:

> Let $d\ge5$, let $k\ge2$, and identify $\mathbb R^2$ with $\mathbb C$. Theorem B applies to the following maps.
>
> **(a)** Let $f(z)=z^k$ on the unit circle. Then each shape of the marked facet has exactly $k$ completions, but there is no continuous choice of one completion for each shape. Such a choice would give a continuous $k$-th root on the circle.
>
> **(b)** Let $f(z)=z^k$ on $\mathbb R^2$. Then one shape of the facet has exactly one completion, and each other shape has exactly $k$.
>
> **(c)** Let $f(x,y)=(x,xy)$ on $\mathbb R^2$. The completions of the shape with the parameters $(a,b)$ form one point if $a\ne0$, a line if $a=b=0$, and the empty set if $a=0\ne b$.
>
> **(d)** Let $A$ and $T$ be non-empty basic sets, and let $f\colon A\times T\to T$ be the projection. Then the completions of each shape of the facet form a space homeomorphic to $A$.

Status: proved. Lean: `MarkedFacets.Marked.covering_map_example`, `MarkedFacets.Marked.branched_map_example`, `MarkedFacets.Marked.jump_map_example`, `MarkedFacets.Marked.product_map_example`, `MarkedFacets.Marked.restriction_fibres`.

In `RestrictionExamples.lean`:

```lean
structure IsMarkedPair {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) : Prop where
  face : IsPolytope G
  whole : IsPolytope P
  facet : IsFacet P (Set.range e)
  restriction : IsRestrictionMap G P e ρ
def plane : Set (Fin 2 → ℝ) := Set.univ
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}
def cx (y : Fin 2 → ℝ) : ℂ := ⟨y 0, y 1⟩
def pt (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]
theorem restriction_fibres {d : ℕ} (hd : 5 ≤ d) {n m : ℕ} {S : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)} (hS : IsBasic S) (nS : S.Nonempty) (hT : IsBasic T) (nT : T.Nonempty) (f : S → T) (hf : IsRegularMap f) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace G ≃ₜ T) (ρ : ShapeSpace P → ShapeSpace G),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, Ψ (ρ c) = f (Θ c)) ∧ ∀ c, Nonempty ({c' // ρ c' = c} ≃ₜ {y // f y = Ψ c})
```

In `RestrictionMapExamples.lean`:

```lean
theorem covering_map_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ circle) (Ψ : ShapeSpace G ≃ₜ circle),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, cx (Ψ (ρ c)).1 = cx (Θ c).1 ^ k) ∧ (∀ c, Nat.card {c' // ρ c' = c} = k) ∧
      (2 ≤ k → ¬ ∃ s : ShapeSpace G → ShapeSpace P, Continuous s ∧ ∀ c, ρ (s c) = c)
theorem branched_map_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ plane) (Ψ : ShapeSpace G ≃ₜ plane) (c0 : ShapeSpace G),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, cx (Ψ (ρ c)).1 = cx (Θ c).1 ^ k) ∧ Nat.card {c' // ρ c' = c0} = 1 ∧ ∀ c, c ≠ c0 → Nat.card {c' // ρ c' = c} = k
theorem jump_map_example {d : ℕ} (hd : 5 ≤ d) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ plane) (Ψ : ShapeSpace G ≃ₜ plane),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, (Ψ (ρ c)).1 0 = (Θ c).1 0 ∧ (Ψ (ρ c)).1 1 = (Θ c).1 0 * (Θ c).1 1) ∧ (∀ c, (Ψ c).1 0 ≠ 0 → ∃! c', ρ c' = c) ∧ (∀ c, (Ψ c).1 0 = 0 → (Ψ c).1 1 ≠ 0 → ¬ ∃ c', ρ c' = c) ∧
      ∀ c, (Ψ c).1 0 = 0 → (Ψ c).1 1 = 0 → Nonempty ({c' // ρ c' = c} ≃ₜ ℝ)
theorem product_map_example {d : ℕ} (hd : 5 ≤ d) {n m : ℕ} {A : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)} (hA : IsBasic A) (nA : A.Nonempty) (hT : IsBasic T) (nT : T.Nonempty) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G)
      (Θ : ShapeSpace P ≃ₜ {y : Fin (n + m) → ℝ | (fun i => y (Fin.castAdd m i)) ∈ A ∧ (fun j => y (Fin.natAdd n j)) ∈ T}) (Ψ : ShapeSpace G ≃ₜ T),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c j, (Ψ (ρ c)).1 j = (Θ c).1 (Fin.natAdd n j)) ∧ ∀ c, Nonempty ({c' // ρ c' = c} ≃ₜ A)
```

Differences and notes:

- Reader: all four parts SAME, and `restriction_fibres` SAME as Theorem B (the existence for `d ≥ 5`) with the fibres.
- `k ≥ 1` is allowed; `k ≥ 2` is a hypothesis only for the sentence on the continuous choice.
- `IsMarkedPair G P e ρ`: `P` is a `d`-polytope with a marked facet `e` of the type of `G`, and `ρ` is the restriction map. A completion of the shape `c` is an element `c'` with `ρ c' = c`. `cx y` is the complex number `y_0 + i y_1`.
- The sentence after the example, that every non-empty basic set is a space of completions, is part (d).

## Corollary 6.2

Printed text:

> Let $d\ge4$, and let $S_0\leftarrow S_1\leftarrow S_2\leftarrow\cdots$ be a finite or infinite sequence of non-empty basic sets and regular maps $f_i\colon S_{i+1}\to S_i$. There are polytopes $P_0,P_1,P_2,\dots$, where $P_i$ has dimension $d+i$, and homeomorphisms $\Theta_i\colon\mathcal M(P_i)\to S_i$, regular in both directions, such that $P_{i+1}$ has a marked facet $e_i$ of the type of $P_i$ and $\Theta_i\circ\mathrm{res}_{e_i}=f_i\circ\Theta_{i+1}$ for all $i$.

Status: proved. Lean: `MarkedFacets.Marked.tower`, `MarkedFacets.Marked.finite_tower`.

In `Towers.lean`:

```lean
structure Stage (d : ℕ) {n : ℕ} (S : Set (Fin n → ℝ)) where
  V : Type
  fin : Fintype V
  P : V → Fin d → ℝ
  poly : IsPolytope P
  Θ : ShapeSpace P ≃ₜ S
  bireg : IsBiregular Θ
def IsStep {d d' n n' : ℕ} {S : Set (Fin n → ℝ)} {S' : Set (Fin n' → ℝ)} (f : S' → S) (A : Stage d S) (B : Stage d' S') : Prop :=
  ∃ (e : A.V → B.V) (ρ : ShapeSpace B.P → ShapeSpace A.P), IsFacet B.P (Set.range e) ∧ IsRestrictionMap A.P B.P e ρ ∧ ∀ c, A.Θ (ρ c) = f (B.Θ c)
theorem tower {d : ℕ} (hd : 4 ≤ d) {n : ℕ → ℕ} (S : ∀ i, Set (Fin (n i) → ℝ)) (hS : ∀ i, IsBasic (S i)) (ne : ∀ i, (S i).Nonempty) (f : ∀ i, S (i + 1) → S i) (hf : ∀ i, IsRegularMap (f i)) :
    ∃ A : ∀ i, Stage (d + i) (S i), ∀ i, IsStep (f i) (A i) (A (i + 1))
```

In `FiniteTowers.lean`:

```lean
theorem finite_tower {d : ℕ} (hd : 4 ≤ d) {N : ℕ} {n : Fin (N + 1) → ℕ} (S : ∀ i, Set (Fin (n i) → ℝ)) (hS : ∀ i, IsBasic (S i)) (ne : ∀ i, (S i).Nonempty)
    (f : ∀ i : Fin N, S i.succ → S i.castSucc) (hf : ∀ i, IsRegularMap (f i)) :
    ∃ A : ∀ i : Fin (N + 1), Stage (d + (i : ℕ)) (S i), ∀ i : Fin N, IsStep (f i) (A i.castSucc) (A i.succ)
```

Differences and notes:

- Reader: `tower` SAME, for infinite sequences. `finite_tower` is WEAKER only because it is for finite sequences `S₀, …, S_N`, `N ≥ 0`; it has every other clause. The two theorems together are the corollary.
- `Stage d S` is a `d`-polytope with a homeomorphism from its shape space to `S`, regular in both directions. `IsStep f A B` says that `B` has a marked facet of the type of `A` with the restriction map `f`.

## Corollary 6.3

Printed text:

> Let $d\ge4$. Let $A_0,A_1,A_2,\dots$ be pairwise disjoint sets, some of them possibly empty, and for each $i\ge0$ and each $a\in A_i$ let $S_a$ be a non-empty basic set. For each $i\ge0$ and each $b\in A_{i+1}$ let finitely many regular maps $f_{b,r}\colon S_b\to S_{a(b,r)}$, $1\le r\le m_b$, be given, with $a(b,r)\in A_i$; the numbers $m_b\ge0$ are arbitrary, and the $a(b,r)$ need not be different. There are, for all $i$ and all $a\in A_i$, a polytope $P_a$ of dimension $d+i$ and a homeomorphism $\Theta_a\colon\mathcal M(P_a)\to S_a$, regular in both directions, such that each $P_b$, $b\in A_{i+1}$, has pairwise disjoint marked facets $e_{b,1},\dots,e_{b,m_b}$ with the following property: $e_{b,r}$ has the type of $P_{a(b,r)}$, and
>
> $$\Theta_{a(b,r)}\circ\mathrm{res}_{e_{b,r}}=f_{b,r}\circ\Theta_b .$$

Status: proved. Lean: `MarkedFacets.Marked.levels`.

In `Levels.lean`:

```lean
theorem levels {d : ℕ} (hd : 4 ≤ d) (A : ℕ → Type) (n : ∀ i, A i → ℕ) (S : ∀ i a, Set (Fin (n i a) → ℝ)) (hS : ∀ i a, IsBasic (S i a)) (ne : ∀ i a, (S i a).Nonempty)
    (m : ∀ i, A (i + 1) → ℕ) (a : ∀ i b, Fin (m i b) → A i) (f : ∀ i b r, S (i + 1) b → S i (a i b r)) (hf : ∀ i b r, IsRegularMap (f i b r)) :
    ∃ (V : ∀ i, A i → Type) (_ : ∀ i a, Fintype (V i a)) (P : ∀ i a, V i a → Fin (d + i) → ℝ) (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ S i a)
      (e : ∀ i b r, V i (a i b r) → V (i + 1) b) (res : ∀ i b r, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (a i b r))),
      (∀ i a, IsPolytope (P i a) ∧ IsBiregular (Θ i a)) ∧ (∀ i b, PairwiseDisjoint (e i b)) ∧
      ∀ i b r, IsFacet (P (i + 1) b) (Set.range (e i b r)) ∧ IsRestrictionMap (P i (a i b r)) (P (i + 1) b) (e i b r) (res i b r) ∧ ∀ c, Θ i (a i b r) (res i b r c) = f i b r (Θ (i + 1) b c)
```

Differences and notes:

- Reader: `levels` SAME.
- The sets `A_i` are types, so they are disjoint. `r` runs from `0` to `m_b - 1`. That `e_{b,r}` has the type of `P_{a(b,r)}` is in `IsRestrictionMap`: in each realization the marked facet is projectively equivalent, vertex by vertex, to a realization of `P_{a(b,r)}`.

## Step 7.a (preparation)

Printed text:

> After adding vertices that are regular in $y$ we may assume the following. (i) For each proper face $\tau$ of $X_y$ the set $\tau\cap|\mathcal A|$ is empty or one face in $\mathcal A$. (ii) The vertices outside $|\mathcal A|$ and the edges between them form a connected graph with at least one edge.

Status: proved. Lean: `MarkedFacets.prep`.

Formal text:

```lean
theorem prep (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Prepared w Mk x l Z i
```

Differences and notes:

- `S` need not be closed.
- The printed statement does not name the new vertices. The proof in `Library/` takes other points than the printed proof.
- Reader, against the printed text: `prep` SAME. The second proof `PreparedBoundary.Pr.st_prep` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.PreparedBoundary.Pr.st_prep` in `ShortProofs/PreparedBoundary.lean`, with the same statement. It follows the printed proof, except that the connected graph in (ii) comes from a lemma on graphs in `Library/` and not from Alexander duality. So no formal proof takes the printed route at this point. (Releases up to `marked-facets-v2.1` also had one with Alexander duality as a named hypothesis.)

## Step 7.b (truncation away from the marked facets)

Printed text:

> For each facet $G$ let $l_G$ be its form, regular in $y$. For a face $\tau$, also for $\tau=\varnothing$, let $\alpha_\tau=\sum_{G\supseteq\tau}l_G$. For a proper face $\tau$ let $\tau_{\mathcal A}=\tau\cap|\mathcal A|$. For $e_0,\dots,e_{D-1}>0$ and $e_D=0$ let
>
> $$W_\tau=\alpha_\tau-e_{\dim\tau}\,\alpha_{\tau_{\mathcal A}}\quad(\tau\notin\mathcal A\text{ proper, non-empty}),\qquad
> X'_y=\{\text{all }W_\tau\ge0,\ l_F\ge0\ (F\in\mathcal F)\}.$$
>
> There are small functions $e_0,\dots,e_{D-1}$ of $y$ such that $X'_y\subseteq X_y$ is a $d$-polytope with a lattice that does not depend on $y$. Its vertices are those in $|\mathcal A|$ and one vertex $u_\phi$ for each complete flag $\phi=(\tau_0<\tau_1<\dots<\tau_D)$ of proper faces of $X_y$ with $\tau_0\notin\mathcal A$. The $F\in\mathcal F$ are facets of $X'_y$. With the set $V_0$ of all $u_\phi$ the family $X'_y$ is a carrier.

Status: proved. Lean: `MarkedFacets.trunc`, `MarkedFacets.prep_trunc`, `MarkedFacets.Remarks.truncation_with_small_functions`, `MarkedFacets.Remarks.small_list`.

Formal text:

```lean
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}
theorem trunc (hD : 3 ≤ D) (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) (y0 : Basic E H)
    (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (two : ∃ q q', q ∉ mA T Mk ∧ q' ∉ mA T Mk ∧ Ed T q q') :
    ∃ K : Basic E H → ℝ, Reg E H K ∧ (∀ y, 1 ≤ K y) ∧
      (∃ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) ∧ ∀ y, Ep D (K y) fun r => e r y) ∧
      ∀ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) → (∀ y, Ep D (K y) fun r => e r y) →
        TopFam E H (fun y => Xv (D := D) (x y) (l y) T Mk fun r => e r y) (fun y => Wf T Mk (l y) (rk (x y)) fun r => e r y) (Tb T Mk D) ∧
        (∀ y z, (∀ ψ, 0 ≤ Wf T Mk (l y) (rk (x y)) (fun r => e r y) ψ ⬝ᵥ z) → ∀ f, 0 ≤ l y f ⬝ᵥ z) ∧
        ∀ τ, Fa T τ → InA T Mk τ → Fa (Tb T Mk D) {i | ∃ a, i = .inl a ∧ a.1 ∈ τ}
```

Formal text:

```lean
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}
theorem prep_trunc (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {A : Type} [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared w Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ r, Reg E H (e r)) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D)
```

In `CarrierSentences.lean`:

```lean
theorem small_list (cl : IsClosed (Basic E H)) {K : Basic E H → ℝ} (Kr : Reg E H K) (K1 : ∀ y, 1 ≤ K y) (D : ℕ) :
    ∃ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) ∧ (∀ i, i < D → PLM3.Small (e (i + 1))) ∧ ∀ y, Ep D (K y) fun r => e r y
theorem truncation_with_small_functions (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) (cl : IsClosed (Basic E H)) {A : Type} [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared w Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ i, i < D → PLM3.Small (e (i + 1))) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D)
```

Differences and notes:

- `trunc` states the claim for every regular list `e` with `K e_(i+1) ≤ e_i`, for one regular function `K`. `truncation_with_small_functions` in `CarrierSentences.lean` gives Steps 7.a and 7.b together, for a non-empty closed `S`, with small functions of the printed form `1/(C(1+|y|^2)^N)`. `small_list` there is only the list of these functions.
- That `X'_y` lies in `X_y` is a clause of `trunc`, for every such list `e`. `truncation_with_small_functions` does not repeat it.
- Reader, against the printed text: `trunc` STRONGER: for every regular list with the printed inequalities; also that X'_y is contained in X_y. `prep_trunc` WEAKER: Steps 7.a and 7.b together, but not that the functions are small. `truncation_with_small_functions` has the rest. `small_list` WEAKER: only the list of the small functions, not the polytope. `truncation_with_small_functions` has the rest. The second proofs `Truncation.Tr.trunc`, `Truncation.Tr.prep_trunc` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.Truncation.Tr.trunc`, `MarkedFacetsShort.Truncation.Tr.prep_trunc` in `ShortProofs/Truncation.lean`, with the same statements. They follow the printed proof. `Tr.prep_trunc` uses the proof of Step 7.a in `Library/`.

## Step 7.c (models and approximation)

Printed text:

> **(a)** If the pull-back of a regular family of systems to a model $\theta\colon S'\to S$ is realized, then the family is realized.
>
> **(b)** Let $S$ be closed, and let $X_y$, $y\in S$, be a continuous semialgebraic family of $4$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$ that form a regular family of systems. Then this family of systems is realized. If $S$ is compact, the word "semialgebraic" can be dropped.
>
> **(c)** Let $S\subset\mathbb R^n$ be a closed basic set, let $f\colon S\to\mathbb R^k$ be continuous and semialgebraic, with real algebraic coefficients, and let $\varepsilon$ be a small function. There are a model $\theta\colon S'\to S$ and a map $g\colon S'\to\mathbb R^k$, regular on $S'$, with $|g(y')-f(\theta(y'))|\le\varepsilon(\theta(y'))$ for all $y'\in S'$. If $S$ is compact, this holds for each continuous $f$ and each constant $\varepsilon>0$, with $S'=S$ and with polynomials $g$ over $\mathbb Q$.

Status: proved. Lean: `MarkedFacets.realModel`, `MarkedFacets.extRealC`, `MarkedFacets.extRealK`, `MarkedFacets.AllLists.extRealC_all`, `MarkedFacets.AllLists.extRealK_all`, `MarkedFacets.Marked.approximation_on_a_model`, `MarkedFacets.Marked.regular_semialgebraic`, `MarkedFacets.Marked.approximation_compact`.

Formal text:

```lean
theorem realModel : RealModel
```

Definition used:

```lean
def RealModel : Prop := ∀ (s s' : Type) [Fintype s] [Fintype s'] (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ → ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j)))
  (g : Basic E H → ∀ j, V j → EV 5), RealizedM E' H' L (fun y => g (θ y)) → RealizedM E H L g
-- in Library.FacetsJointCompact.ExtensionDefs
```

Definition used:

```lean
def IsModel {s s' : Type} (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) : Prop := ∀ i, Reg E' H' fun y => (θ y).1 i
-- in Library.TwoPolygonsJointAll.Words
```

Definition used:

```lean
def RealizedM {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ y j, PT4Fin.IsFacet (Q y) (Set.range (e j))) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (Θ (PT4.G.cl w))) w.1 e
-- in Library.FacetsJointOnlyIf.Defs
```

Formal text:

```lean
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}
theorem extRealC : PT4.Jp.ExtRealC
```

Definition used:

```lean
def ExtRealC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsClosed (Basic E H) → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5),
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → ExtM (CD (Basic E H)) l g → RealizedM E H L g
-- in Library.FacetsJointCompact.ClosedSet
```

Definition used:

```lean
structure Fac3 {V : Type} (L : Set (Set V)) (g : V → EV 5) : Prop where
  rk : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pt : Fc g ∅
  vt : ∀ v, Fc g {v}
  ls : ∀ Z, Fc g Z ↔ Z ∈ L
-- in Library.TwoFacetsJoint.Defs
```

Definition used:

```lean
def ExtM {J : Type} {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ ∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w
-- in Library.FacetsJointCompact.ExtensionDefs
```

Definition used:

```lean
def CD {k : Type} (S : Set (k → ℝ)) : Set (S → ℝ) := {f | Continuous f ∧ ∃ f' : (k → ℝ) → ℝ, DF f' ∧ ∀ y : S, f' y.1 = f y}
-- in Library.TwoPolygonsJointAll.FrameChoice
```

Definition used:

```lean
def RealizedM {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ y j, PT4Fin.IsFacet (Q y) (Set.range (e j))) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (Θ (PT4.G.cl w))) w.1 e
-- in Library.FacetsJointOnlyIf.Defs
```

Formal text:

```lean
theorem extRealK : ExtRealK
```

Definition used:

```lean
def ExtRealK : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5),
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → ExtM {f | Continuous f} l g → RealizedM E H L g
-- in Library.FacetsJointCompact.Approximation
```

Definition used:

```lean
structure Fac3 {V : Type} (L : Set (Set V)) (g : V → EV 5) : Prop where
  rk : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pt : Fc g ∅
  vt : ∀ v, Fc g {v}
  ls : ∀ Z, Fc g Z ↔ Z ∈ L
-- in Library.TwoFacetsJoint.Defs
```

Definition used:

```lean
def ExtM {J : Type} {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ ∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w
-- in Library.FacetsJointCompact.ExtensionDefs
```

Definition used:

```lean
def RealizedM {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ y j, PT4Fin.IsFacet (Q y) (Set.range (e j))) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (Θ (PT4.G.cl w))) w.1 e
-- in Library.FacetsJointOnlyIf.Defs
```

In `ApproximationAllLists.lean`:

```lean
theorem extRealC_all (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (cl : IsClosed (Basic E H)) (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j))
    (X : ExtM (CD (Basic E H)) l g) : RealizedM E H L g
theorem extRealK_all (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (cS : IsCompact (Basic E H)) (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j))
    (X : ExtM {f | Continuous f} l g) : RealizedM E H L g
```

In `ApproximationOnAModel.lean`:

```lean
theorem approximation_on_a_model {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (cS : IsClosed S) {k : ℕ} (f : S → Fin k → ℝ) (hf : ∀ i, (fun y => f y i) ∈ SemialgebraicFunctions S)
    (ε : S → ℝ) (hε : ε ∈ SemialgebraicFunctions S) (ε0 : ∀ y, 0 < ε y) :
    ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (g : S' → Fin k → ℝ), IsModel θ ∧ (∀ i, IsRegularOn S' fun y => g y i) ∧ ∀ y, √(∑ i, (g y i - f (θ y) i) ^ 2) ≤ ε (θ y)
theorem regular_semialgebraic {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) {f : S → ℝ} (hf : IsRegularOn S f) : f ∈ SemialgebraicFunctions S
theorem approximation_compact {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (cS : IsCompact S) {k : ℕ} (f : S → Fin k → ℝ) (hf : Continuous f) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ g : Fin k → MvPolynomial ν ℚ, ∀ y : S, √(∑ i, (MvPolynomial.aeval y.1 (g i) - f y i) ^ 2) ≤ ε
```

Differences and notes:

- Reader, part (c): `approximation_on_a_model` STRONGER: `ε` is any positive continuous semialgebraic function on `S`. A small function is a case by `regular_semialgebraic` (STRONGER: each regular function on a basic set is continuous and semialgebraic). `approximation_compact` SAME as the last sentence.
- In part (c) `f` is semialgebraic coordinate by coordinate. `SemialgebraicFunctions` (`Challenge.lean`) are the continuous functions with a semialgebraic graph, with real algebraic coefficients. `IsModel` is the word of Definition 1.5, and the length is the Euclidean one. The paper cites theorems of real algebraic geometry for (c); the Lean proof has none as a hypothesis.
- (a) is `realModel`, for any number of facets. (b) is `extRealC` for closed `S` and semialgebraic families, and `extRealK` for compact `S` and continuous families, for at least two facets.
- Reader, against the printed text: `realModel` SAME: part (a). `extRealC` WEAKER: part (b) for closed S, only for at least two marked facets. `AllLists.extRealC_all` has the rest. `extRealK` WEAKER: part (b) for compact S, only for at least two marked facets. `AllLists.extRealK_all` has the rest. The second proofs `RealModels.Mo.realModel`, `RealModels.Mo.extRealK`, `RealModels.Mo.extRealC` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.RealModels.Mo.realModel`, `MarkedFacetsShort.RealModels.Mo.extRealK`, `MarkedFacetsShort.RealModels.Mo.extRealC` in `ShortProofs/RealModels.lean`, with the same statements, for parts (a) and (b). They follow the printed proof, except that the approximation comes from `Library/`, where it is proved without Nash functions. So no formal proof takes the printed route, by Nash functions, at this point. (Releases up to `marked-facets-v2.1` also had one with the theorems on Nash functions as a named hypothesis.)
- `extRealC_all` and `extRealK_all` are part (b) for every number of facets, also for one facet and for none. The hypothesis gives the facet forms in the same class of functions and vectors that are exactly those of the family.
  A printed family always has them (Step 2.d and a positive rescaling); this remark has no Lean statement.

## Step 7.d (small simplices at given points)

Printed text:

> Let $p_1,\dots,p_r$, $r\ge2$, be points in $\mathbb R^d$ in convex position, that is, none of them lies in the convex hull of the others. For each $i$ let $a_i$ be a vector with $\langle a_i,p_j-p_i\rangle>0$ for all $j\ne i$, and choose $m_i$ such that the coordinate $a_{i,m_i}$ is not $0$. For $\delta>0$ let $\Delta_i$ be the convex hull of the points
>
> $$p_i+\delta\,(a_{i,m_i}e_k-a_{i,k}e_{m_i}),\qquad k=1,\dots,d .$$
>
> If $\delta$ is small, then $\Delta_1,\dots,\Delta_r$ are pairwise disjoint simplices, $p_i$ is a vertex of $\Delta_i$, and each $\Delta_i$ is a facet of the $d$-polytope $\operatorname{conv}(\Delta_1\cup\dots\cup\Delta_r)$, whose vertices are all the points above.

Status: proved. Lean: `MarkedFacets.Marked.small_simplices`, `MarkedFacets.Marked.smallSimplex_indep`, `MarkedFacets.Marked.simplices_small`, `MarkedFacets.Marked.simplices_of_pos`.

In `SmallSimplicesAll.lean`:

```lean
theorem smallSimplex_indep (p a : Fin d → ℝ) {m : Fin d} (am : a m ≠ 0) {δ : ℝ} (δ0 : δ ≠ 0) : AffineIndependent ℝ (smallSimplex p a m δ)
theorem small_simplices [Finite ι] [Nontrivial ι] {p a : ι → Fin d → ℝ} {m : ι → Fin d} (am : ∀ i, a i (m i) ≠ 0) (h : ∀ i j, j ≠ i → 0 < ∑ k, a i k * (p j k - p i k)) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 →
      -- the hulls are simplices
      (∀ i, AffineIndependent ℝ (smallSimplex (p i) (a i) (m i) δ)) ∧
      -- they are pairwise disjoint
      (∀ i j, i ≠ j → Disjoint (convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))) (convexHull ℝ (Set.range (smallSimplex (p j) (a j) (m j) δ)))) ∧
      -- p_i is a vertex of its simplex
      (∀ i, smallSimplex (p i) (a i) (m i) δ (m i) = p i ∧ p i ∈ (convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))).extremePoints ℝ) ∧
      -- the hull of the simplices is the hull of all the points; it is a d-polytope with all the points as vertices, and each simplex is a facet
      convexHull ℝ (⋃ i, convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))) = convexHull ℝ (Set.range (allSimplices p a m δ)) ∧
      IsPolytope (allSimplices p a m δ) ∧ ∀ i, IsFacet (allSimplices p a m δ) {q | q.1 = i}
```

In `SmallSimplices.lean`:

```lean
variable {d : ℕ} {ι : Type}
def lf (b : ℝ) (a x : Fin d → ℝ) : ℝ := b + ∑ k, a k * x k
def smallSimplex (p a : Fin d → ℝ) (m : Fin d) (δ : ℝ) (k : Fin d) : Fin d → ℝ := fun n => p n + δ * (a m * (if n = k then 1 else 0) - a k * (if n = m then 1 else 0))
def allSimplices (p a : ι → Fin d → ℝ) (m : ι → Fin d) (δ : ℝ) : ι × Fin d → Fin d → ℝ := fun q => smallSimplex (p q.1) (a q.1) (m q.1) δ q.2
theorem simplices_of_pos [Finite ι] [Nontrivial ι] {p a : ι → Fin d → ℝ} {m : ι → Fin d} (am : ∀ i, a i (m i) ≠ 0) {δ : ℝ} (δ0 : 0 < δ)
    (h : ∀ i q, q.1 ≠ i → 0 < lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q)) :
    IsPolytope (allSimplices p a m δ) ∧ ∀ i, IsFacet (allSimplices p a m δ) {q | q.1 = i}
theorem simplices_small [Finite ι] {p a : ι → Fin d → ℝ} (m : ι → Fin d) (h : ∀ i j, j ≠ i → 0 < ∑ k, a i k * (p j k - p i k)) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → ∀ i q, q.1 ≠ i → 0 < lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q)
```

Differences and notes:

- Reader: `small_simplices` STRONGER: every printed clause, for every small `δ` and in each dimension `d ≥ 1`; the paper has `d ≥ 4`.
- Reader: `smallSimplex_indep` WEAKER than the first sentence of the proof: it has the affine independence only, but for each `δ ≠ 0`. The clause for `k = m_i` is in `small_simplices`. That the points lie in the hyperplane `⟨a_i, x⟩ = ⟨a_i, p_i⟩` is the formula `lf_small` in `SmallSimplices.lean`, for the form of `p_i`.
- Reader: `simplices_small` and `simplices_of_pos` WEAKER, each alone. They are the two steps for the last clause; other proofs of this folder use them.
- Convex position of the `p_i` is not a separate hypothesis: the vectors `a_i` give it.
- `simplices_small` gives the positivity that `simplices_of_pos` has as a hypothesis. The points with the index `(i, k)` are the points of the `i`-th simplex.
- Reader, against the printed text: `small_simplices` STRONGER: every d ≥ 1; the vectors a_i give the convex position. `smallSimplex_indep` WEAKER: only the affine independence. `small_simplices` has the rest. `simplices_small` WEAKER: only that the forms are positive for small δ. `small_simplices` has the rest. `simplices_of_pos` WEAKER: the positivity is a hypothesis; not in it: the simplices are disjoint and p_i is a vertex. `small_simplices` has the rest.

## Corollary 7.1

Printed text:

> Let the *affine realization space* of $P$ be the space of all realizations of $P$ up to affine maps that keep the names. It maps onto $\mathcal M(P)$.
>
> Let $d\ge4$, let $S$ be a non-empty basic set, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, a homeomorphism $\Theta\colon\mathcal M(P)\to S$ that is regular in both directions, and a homeomorphism from the affine realization space of $P$ to $S\times\mathbb R^d$ whose first component is the map to $\mathcal M(P)$, followed by $\Theta$.

Status: proved. Lean: `MarkedFacets.Marked.affine_universality`.

In `AffineSpaces.lean`:

```lean
variable {d : ℕ}
def AffineSpace {V : Type} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a)
def affineClassOf {V : Type} {v : V → Fin d → ℝ} (w : Realization v) : AffineSpace v := Quot.mk _ w
theorem affine_universality (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S) (Ψ : AffineSpace P ≃ₜ S × (Fin d → ℝ)), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ w : Realization P, (Ψ (affineClassOf w)).1 = Θ (classOf w)
```

Differences and notes:

- Reader: `affine_universality` SAME.
- `AffineSpace P` has the quotient topology. The homeomorphism to `S × ℝ^d` is not claimed to be regular, in the text and in Lean.
- The remark after the corollary, on a simplex, has its own entry.

## Corollary 7.2

Printed text:

> Let $d\ge4$, and let $S$ be a non-empty basic set.
>
> **(i)** For each $k\ge1$ there is a $d$-polytope $P$ with pairwise disjoint marked facets and with a homeomorphism $\mathcal M(P)\to S$, regular in both directions, such that in no realization of $P$ a hypersurface of degree at most $k$ meets all marked facets.
>
> **(ii)** There is a $d$-polytope $P$ with a homeomorphism $\mathcal M(P)\to S$, regular in both directions, that has no $(0,d-1)$-scribed realization in the strong sense.

Status: proved. Lean: `MarkedFacets.Marked.no_hypersurface`, `MarkedFacets.Marked.not_scribable_shape`, `MarkedFacets.Marked.no_quadric`, `MarkedFacets.Marked.not_scribable`.

In `Hypersurfaces.lean`:

```lean
variable {d : ℕ}
theorem no_hypersurface (hd : 4 ≤ d) (K : ℕ) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S) (r : ℕ) (F : Fin r → Set V), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧ (∀ i, IsFacet P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ (w : Realization P) (p : MvPolynomial (Fin d) ℝ), p ≠ 0 → p.totalDegree ≤ K → ∃ i, ∀ x ∈ convexHull ℝ (w.1 '' F i), eval x p ≠ 0
theorem no_quadric (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ (w : Realization P) (p : MvPolynomial (Fin d) ℝ), p ≠ 0 → p.totalDegree ≤ 2 → ¬ ((∀ v, 0 ≤ eval (w.1 v) p) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), eval x p ≤ 0)
theorem not_scribable (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ (w : Realization P) (z : Fin d → ℝ) (ρ : ℝ), 0 < ρ → ¬ ((∀ v, ρ ^ 2 ≤ ∑ k, (w.1 v k - z k) ^ 2) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), ∑ k, (x k - z k) ^ 2 ≤ ρ ^ 2)
```

In `SphericalPolytopes.lean`:

```lean
variable {d : ℕ}
def lorentz (x y : ℝ × (Fin d → ℝ)) : ℝ := -(x.1 * y.1) + ∑ k, x.2 k * y.2 k
def lightCone (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := {x | lorentz x x ≤ 0 ∧ 0 ≤ x.1}
def sphere (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := {x | x.1 ^ 2 + ∑ k, x.2 k ^ 2 = 1}
def ball (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := lightCone d ∩ sphere d
def IsPolyhedralCone (K : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ A : Finset (ℝ × (Fin d → ℝ)), K = {x | ∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a ∈ A, c a • a}
def IsSphericalPolytope (P : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ K, IsPolyhedralCone K ∧ (∀ x, x ∈ K → -x ∈ K → x = 0) ∧ Submodule.span ℝ K = ⊤ ∧ P = K ∩ sphere d
def IsSphericalFace (P F : Set (ℝ × (Fin d → ℝ))) : Prop := ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ g x) ∧ F = {x | x ∈ P ∧ g x = 0}
def SameType (P Q : Set (ℝ × (Fin d → ℝ))) : Prop := Nonempty ({F // IsSphericalFace P F} ≃o {F // IsSphericalFace Q F})
def spherical {V : Type} (P : V → Fin d → ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (Set.range P), x = (t, t • y)} ∩ sphere d
```

In `Scribability.lean`:

```lean
variable {d : ℕ}
def sphericalRelint (F : Set (ℝ × (Fin d → ℝ))) : Set (ℝ × (Fin d → ℝ)) := intrinsicInterior ℝ {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ F, x = t • y} ∩ sphere d
def StronglyCuts (F : Set (ℝ × (Fin d → ℝ))) : Prop := (sphericalRelint F ∩ ball d).Nonempty
def StronglyAvoids (P F : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, g ≠ 0 ∧ (∀ x ∈ P, 0 ≤ g x) ∧ F = {x | x ∈ P ∧ g x = 0} ∧ ∀ x ∈ ball d, 0 ≤ g x
def IsFaceOfDim (P F : Set (ℝ × (Fin d → ℝ))) (i : ℕ) : Prop := IsSphericalFace P F ∧ finrank ℝ (Submodule.span ℝ F) = i + 1
structure IsScribed (i j : ℕ) (P : Set (ℝ × (Fin d → ℝ))) : Prop where
  polytope : IsSphericalPolytope P
  avoiding : ∀ F, IsFaceOfDim P F i → StronglyAvoids P F
  cutting : ∀ F, IsFaceOfDim P F j → StronglyCuts F
def IsScribable (i j : ℕ) (P : Set (ℝ × (Fin d → ℝ))) : Prop := ∃ Q, SameType P Q ∧ IsScribed i j Q
theorem not_scribable_shape (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧ IsSphericalPolytope (spherical P) ∧ (∀ i j, i < d → j < d → ¬ IsScribable i j (spherical P)) ∧
      ∀ (w : Realization P) (z : Fin d → ℝ) (ρ : ℝ), 0 < ρ → ¬ ((∀ v, ρ ^ 2 ≤ ∑ k, (w.1 v k - z k) ^ 2) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), ∑ k, (x k - z k) ^ 2 ≤ ρ ^ 2)
```

Differences and notes:

- Reader: `no_hypersurface` STRONGER than part (i), and `not_scribable_shape` STRONGER than part (ii): one polytope for all `i, j < d`, with a clause on round balls of `ℝ^d`. The Lean statement also gives more than `N` vertices for each `N`.
- `IsScribed` and `IsScribable` are Definitions 3.6 and 3.8 of Chen and Padrol in the strong sense, with their spherical polytopes and the light cone.
- `no_quadric` has every polynomial of degree at most two in place of a ball. `not_scribable` is the case of round balls of `ℝ^d`.
- The step of the proof from the cones of Chen and Padrol to polytopes in `ℝ^d` is proved in `SphericalPolytopes.lean`.
- Reader, against the printed text: `not_scribable_shape` STRONGER: for all pairs i, j < d, and with more than N vertices. `not_scribable` STRONGER: the sentence on balls in Section 1.5, for each S and with more than N vertices.

## Corollary 7.3

Printed text:

> Let $d\ge4$, and let $p_1,\dots,p_r$, $r\ge2$, be points in $\mathbb R^d$ in convex position with real algebraic coordinates. There are a projectively unique $d$-polytope $P$ and different vertices $v_1,\dots,v_r$ of $P$ such that in each realization $w$ of $P$ one projective map takes $p_i$ to $w_{v_i}$ for all $i$. In particular every $d$-polytope with real algebraic coordinates is projectively equivalent to a subpolytope of a projectively unique $d$-polytope.

Status: proved. Lean: `MarkedFacets.Marked.subpolytope`.

In `MarkedPoints.lean`:

```lean
variable {d : ℕ}
theorem subpolytope (hd : 4 ≤ d) {ι : Type} [Finite ι] [Nontrivial ι] {p : ι → Fin d → ℝ} (alg : ∀ i k, IsAlgebraic ℚ (p i k)) (cp : ConvexIndependent ℝ p) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ι → V), IsPolytope P ∧ N < Fintype.card V ∧ ProjectivelyUnique P ∧ Function.Injective e ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : ι → ℝ), ∀ i, 0 < c i ∧ T (1, p i) = c i • ((1, w.1 (e i)) : ℝ × (Fin d → ℝ))
```

Differences and notes:

- Reader: `subpolytope` STRONGER. The Lean statement also gives more than `N` vertices for each `N`.
- The second sentence of the corollary is the case in which the points are the vertices of the given polytope.

## Corollary 7.4

Printed text:

> A $d$-simplex is *stacked*, and if $Q$ is stacked and a point $v$ lies beyond exactly one facet of $Q$ and beneath all others, then $\operatorname{conv}(Q\cup\{v\})$ is stacked.
>
> For each $d\ge4$ there is a projectively unique $d$-polytope $P$ such that no realization of $P$ is a subpolytope of a stacked $d$-polytope.

Status: proved. Lean: `MarkedFacets.Marked.not_subpolytope_of_stacked`.

In `StackedForms.lean`:

```lean
variable {d : ℕ}
structure IsBeyondOnly (Q : Set (Fin d → ℝ)) (F : Set Q) (v : Fin d → ℝ) : Prop where
  beyond : ∀ (b : ℝ) (a : Fin d → ℝ), (∀ x : Q, 0 ≤ b + ∑ k, a k * x.1 k) → F = {x : Q | b + ∑ k, a k * x.1 k = 0} → b + ∑ k, a k * v k < 0
  beneath : ∀ G : Set Q, IsFacet (fun x : Q => x.1) G → G ≠ F → ∀ (b : ℝ) (a : Fin d → ℝ), (∀ x : Q, 0 ≤ b + ∑ k, a k * x.1 k) → G = {x : Q | b + ∑ k, a k * x.1 k = 0} → 0 < b + ∑ k, a k * v k
inductive IsStacked : Set (Fin d → ℝ) → Prop
  | simplex (x : Fin (d + 1) → Fin d → ℝ) : AffineIndependent ℝ x → IsStacked (Set.range x)
  | stack (Q : Set (Fin d → ℝ)) (F : Set Q) (v : Fin d → ℝ) : IsStacked Q → IsFacet (fun x : Q => x.1) F → IsBeyondOnly Q F v → IsStacked (insert v Q)
```

In `StackedPolytopes.lean`:

```lean
variable {d : ℕ}
theorem not_subpolytope_of_stacked (hd : 4 ≤ d) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ N < Fintype.card V ∧ ProjectivelyUnique P ∧
    ∀ w : Realization P, ∀ Q : Set (Fin d → ℝ), IsStacked Q → ¬ Set.range w.1 ⊆ Q
```

Differences and notes:

- Reader: `not_subpolytope_of_stacked` STRONGER. The Lean statement also gives more than `N` vertices for each `N`.
- `IsStacked` is the printed definition, on vertex sets. `IsBeyondOnly` says "beyond exactly one facet and beneath all others" with all supporting forms.

## Step 8.a (directions are different)

Printed text:

> Let $p$ be any point with $\sigma(p)=1$ and $\ell_i(p)>0$ for all $i$. For $i\ne j$ the vector $c_i-p$ is not a positive multiple of $c_j-p$.

Status: proved. Lean: `MarkedFacets.directions`.

Formal text:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem directions (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) {p : EV 5} (_ : sgm l ⬝ᵥ p = 1) (hp : ∀ i, 0 < l i ⬝ᵥ p) {i j : J} (ij : i ≠ j) {t : ℝ} (t0 : 0 < t) :
    ctr l g i - p ≠ t • (ctr l g j - p)
```

Definition used:

```lean
structure Fac3 {V : Type} (L : Set (Set V)) (g : V → EV 5) : Prop where
  rk : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pt : Fc g ∅
  vt : ∀ v, Fc g {v}
  ls : ∀ Z, Fc g Z ↔ Z ∈ L
-- in Library.TwoFacetsJoint.Defs
```

Definition used:

```lean
structure PosM (g : ∀ j, V j → EV 5) (l : J → EV 5) : Prop where
  z : ∀ j v, l j ⬝ᵥ g j v = 0
  p : ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ g j v
-- in Library.FacetsJointOnlyIf.Defs
```

Definition used:

```lean
def Fc {m : ℕ} {V : Type} (g : V → EV m) (Z : Set V) : Prop := ∃ q : EV m, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
-- in Library.TwoFacetsJoint.Defs
```

Differences and notes:

- Holds for each number `m ≥ 2` of facets.
- Reader, against the printed text: `directions` SAME.

## Definition 8.1

Printed text:

> Let $F$ be a family of systems over $S$ with fixed face lists, with continuous vectors and continuous forms $\ell_j$. Its *joint frame map* is $\Omega=(A_1,\dots,A_m)\colon S\to\mathcal W_m$. We say that $\Omega$ is *homotopic to one constant* if there is a homotopy $S\times[0,1]\to\mathcal W_m$ from $\Omega$ to a map with one value on all of $S$. When we speak of a semialgebraic homotopy, the vectors and the forms $\ell_j$ are semialgebraic in $y$. For a regular family such forms exist, for example those of Step 2.d.

Status: definition. Lean: `MarkedFacets.Challenge.IsJointFrameMap`, `MarkedFacets.Challenge.HomotopicToOneConstant`, `MarkedFacets.Definitions.FrameSpace`, `MarkedFacets.Definitions.jointFrameMap_exists_unique`, `MarkedFacets.Definitions.homotopicToOneConstant_iff`, `MarkedFacets.Definitions.semialgebraic_frame_map`; in `Challenge.lean`: `IsJointFrameMap`, `HomotopicToOneConstant`.

In `Challenge.lean`:

```lean
def IsJointFrameMap {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i
```

```lean
def HomotopicToOneConstant {S : Type} (j0 : J) (C : Set (unitInterval × S → ℝ)) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin 4) (Fin 4) ℝ) (H : J → unitInterval × S → Matrix (Fin 4) (Fin 4) ℝ), (∀ j a b, (fun x => H j x a b) ∈ C) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y
```

In `Definitions.lean`:

```lean
def FrameSpace {J : Type} (j0 : J) : Set (J → Matrix (Fin 4) (Fin 4) ℝ) :=
  {B | (∀ j, (B j).det ≠ 0) ∧ B j0 = 1 ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i a 0) ≠ t • fun a => B j a 0}
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}
theorem jointFrameMap_exists_unique (J2 : 2 ≤ Fintype.card J) (hF : ∀ y, IsSystem L (F y)) (cF : ∀ j v a, Continuous fun y => F y j v a) (j0 : J)
    {l : J → S → Fin 5 → ℝ} {a b c d : ∀ j, V j} (h : IsChoice (ContinuousFunctions S) L F l a b c d) :
    ∃ A : J → S → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i) ∧
      (∀ A' : J → S → Matrix (Fin 4) (Fin 4) ℝ, (∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A' j y i n • frame (fun j => l j y) (F y) a b c d j0 i) → A' = A) ∧
      (Continuous fun y j => A j y) ∧ ∀ y, (fun j => A j y) ∈ FrameSpace j0
theorem homotopicToOneConstant_iff (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A ↔
      ∃ (K : J → Matrix (Fin 4) (Fin 4) ℝ) (H : C(unitInterval × S, FrameSpace j0)), (∀ y, (H (0, y)).1 = K) ∧ ∀ y, (H (1, y)).1 = fun j => A j y
theorem semialgebraic_frame_map {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)]
    {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily L F) (j0 : J) : ∃ A, IsJointFrameMap (SemialgebraicFunctions S) L F j0 A
```

Differences and notes:

- The class `C` holds the coefficients of the forms: all continuous functions, or the semialgebraic ones. `frame` is the list (8.1), and `IsChoice` holds the forms and the corners.
- The facet `j0` is the first one; the theorems hold for each `j0`.
- `jointFrameMap_exists_unique`: for each choice of the forms and the corners the map `Ω` exists, it is the only one, it is continuous, and its values are in the space `W_m` (`FrameSpace`). There are at least two facets.
- `HomotopicToOneConstant` is the second half of the definition. The homotopy starts at the constant and ends at the frame map; the printed one goes the other way. `homotopicToOneConstant_iff` states it with a
  continuous map into `W_m`.
- `semialgebraic_frame_map` is the last sentence. `FrameMapsExist` in `Challenge.lean` says the same for all regular families. It is proved (`MarkedFacets.Solution.frameMapsExist`).
- Reader, against the printed text: `Solution.frameMapsExist` SAME: the sentence that such forms, corners and matrices exist.

## Step 8.b (the choices do not matter)

Printed text:

> Whether $\Omega$ is homotopic to one constant does not depend on the choice of the forms $\ell_j$ and of the corners. In the definition of $M_j$ we may also take for $\sigma$ any continuous form that is positive on all $F_i$, and any continuous $c_j$ and $p$ with $\sigma(c_j)=\sigma(p)=1$, $\ell_j(c_j)=0$, $\ell_i(c_j)>0$ for $i\ne j$, and $\ell_i(p)>0$ for all $i$. The same holds for semialgebraic homotopies if all choices are semialgebraic. The map $\Omega$ does not change if linear bijections of $E$ and positive factors are applied to the system, and the forms are transported.

Status: proved. Lean: `MarkedFacets.choices_continuous`, `MarkedFacets.choices_semialgebraic`.

Formal text:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem choices_continuous {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, Continuous fun y => l j y i) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') →
        IsCh {f : S → ℝ | Continuous f} L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh {f : S → ℝ | Continuous f} L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, Continuous fun y => A j y i n) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    (∀ D D' A A', IsCh {f : S → ℝ | Continuous f} L g D → IsCh {f : S → ℝ | Continuous f} L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 {f : I × S → ℝ | Continuous f} A ↔ NullW j0 {f : I × S → ℝ | Continuous f} A')) ∧
    ∀ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (k : S → ∀ j, V j → ℝ) (g' : S → ∀ j, V j → EV 5), (∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) →
      (∀ D D', Trans T D D' → ∀ A, IsOm D' g' j0 A ↔ IsOm D g j0 A) ∧
      ∀ (l l' : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) → Trans T (stdD l g a b c' d) (stdD l' g' a b c' d)
```

Formal text:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem choices_semialgebraic {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : SAlg S) (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, (fun y => g y j v i) ∈ CsF S) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, (fun y => l j y i) ∈ CsF S) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') → IsCh (CsF S) L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh (CsF S) L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, (fun y => A j y i n) ∈ CsF S) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    ∀ D D' A A', IsCh (CsF S) L g D → IsCh (CsF S) L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 (CsG S) A ↔ NullW j0 (CsG S) A')
```

Differences and notes:

- Two Lean theorems: `S` is any topological space, or `S` is any semialgebraic set.
- The statement on linear bijections and positive factors is stated once, in the first theorem.
- Reader, against the printed text: `choices_continuous` STRONGER: also that the map exists and is unique. `choices_semialgebraic` SAME: the sentence on semialgebraic choices. The second proofs `CornerChoices.choices_continuous_short`, `CornerChoices.choices_semialgebraic_short` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.CornerChoices.choices_continuous_short`, `MarkedFacetsShort.CornerChoices.choices_semialgebraic_short` in `ShortProofs/CornerChoices.lean`, with the same statements. They follow the printed proof.

## Step 8.c (points and frames)

Printed text:

> A continuous map $(1,B_2,\dots,B_m)\colon S\to\mathcal W_m$, with $x_j$ the first column of $B_j$, is homotopic to one constant if and only if
>
> **(a)** $(x_2/|x_2|,\dots,x_m/|x_m|)$ is homotopic to one constant in the space $\mathcal C_{m-1}$ of lists of $m-1$ different points of $S^3\setminus\{e_1\}\cong\mathbb R^3$, and
>
> **(b)** each $\gamma(B_j)\colon S\to\mathrm{GL}_3(\mathbb R)$, $j\ge2$, is homotopic to one constant.

Status: proved. Lean: `MarkedFacets.split`.

Formal text:

```lean
variable {S J : Type} [TopologicalSpace S]
theorem split [Fintype J] (j0 : J) {B : J → S → M4} (hB : ∀ j a b, Continuous fun y => B j y a b) (b1 : ∀ y, B j0 y = 1) (b2 : ∀ j y, (B j y).det ≠ 0) (b3 : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i y a 0) ≠ t • fun a => B j y a 0) :
    NullW j0 {f : I × S → ℝ | Continuous f} B ↔ NullPts j0 (fun j y => un (fcol (B j y))) ∧ ∀ j, j ≠ j0 → NullG {f : I × S → ℝ | Continuous f} fun y => gam (B j y)
```

Differences and notes:

- `S` is any topological space, and the number of facets is any finite number.
- Reader, against the printed text: `split` SAME.

## Step 8.d (semialgebraic homotopies)

Printed text:

> Let $S$ be a closed semialgebraic set, $\mathcal W$ an open semialgebraic subset of some $\mathbb R^k$, and $f\colon S\to\mathcal W$ a continuous semialgebraic map that is homotopic to one constant. Then there is a semialgebraic homotopy in $\mathcal W$ from $f$ to one constant.

Status: proved. Lean: `MarkedFacets.sa_homotopy`, `MarkedFacets.sa_homotopy_compact`, `PL.M5.closed_deformation`.

Formal text:

```lean
variable {S : Type} {k : ℕ} {G : Set (I × S → ℝ)} {W : Set (Fin k → ℝ)}
theorem sa_homotopy {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsClosed S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) (_ : SAlg W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c
```

Formal text:

```lean
variable {S : Type} {k : ℕ} {G : Set (I × S → ℝ)} {W : Set (Fin k → ℝ)}
theorem sa_homotopy_compact {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsCompact S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c
```

Differences and notes:

- No hypothesis beyond the statement. The printed proof cites Corollary 9.3.7 with Proposition 5.2.3 (p. 99) of Bochnak, Coste and Roy, *Real Algebraic Geometry* (Springer 1998), for a retraction of `S` to a compact set. `closed_deformation` in `Library/MarkedFacetSteps/BoundedDeformation.lean` proves what the step needs, by another argument (an induction on the dimension, without a triangulation):

```lean
theorem closed_deformation {n : ℕ} {S : Set (Fin n → ℝ)} (cS : IsClosed S) (hS : SAlg S) : ∃ S0 R, SAlg S0 ∧ Defo S S0 R
structure Defo {n : ℕ} (S S0 : Set (Fin n → ℝ)) (R : I × S → Fin n → ℝ) : Prop where
  sub : S0 ⊆ S
  cpt : IsCompact S0
  sa : ∀ i, (fun z => R z i) ∈ CsG S
  mem : ∀ z, R z ∈ S
  zero : ∀ y : S, R (0, y) = y
  one : ∀ y : S, R (1, y) ∈ S0
```

- `closed_deformation` says less than the cited corollary at one point: the points of `S0` need not stay fixed. The step does not need it.
- For compact `S` the second theorem has a shorter proof.
- Reader, against the printed text: `sa_homotopy` SAME; `sa_homotopy_compact` WEAKER: only for compact S. `sa_homotopy` has the rest. The reader saw the statement of release `marked-facets-v2.1`, which had the cited corollary as a hypothesis; the statement now is the same without it, and a later reader found it SAME. The same later reader compared `closed_deformation` with the description in words that this entry gives, not with a printed text: SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`").

## Step 8.e (flags give no obstruction)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay.
Printed text:

> For complete flags $\phi=(\tau_0<\tau_1<\tau_2<\tau_3<\tau_4=P)$ and $\psi$ of the lattice let $B_\phi=(b_{\tau_0},\dots,b_{\tau_4})$. Then $B_\phi^{-1}B_\psi\colon S\to\mathrm{GL}_5(\mathbb R)$ is homotopic to one constant.

Status: proved. Lean: `MarkedFacets.flags`.

Formal text:

```lean
variable {S U : Type} [Fintype U] [TopologicalSpace S]
theorem flags {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {m : S → EV 5} (mc : Continuous m) (m0 : ∀ y u, 0 < m y ⬝ᵥ x y u) {φ ψ : ℕ → Set U} (hφ : ∀ y, Flg (x y) φ) (hψ : ∀ y, Flg (x y) ψ) :
    (∀ y, (colM (flw (nr (m y) (x y)) φ)).det ≠ 0 ∧ (colM (flw (nr (m y) (x y)) ψ)).det ≠ 0) ∧
    ∃ (K : M5) (H : I × S → M5), (∀ i j, Continuous fun z => H z i j) ∧ (∀ z, (H z).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = (colM (flw (nr (m y) (x y)) φ))⁻¹ * colM (flw (nr (m y) (x y)) ψ)
```

Differences and notes:

- `S` is any topological space.
- Reader, against the printed text: `flags` SAME.

## Step 8.f (two disjoint facets)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay.
Printed text:

> Let $F_1$ and $F_j$ be disjoint facets of $X_y$. Their frame map $M=M_{1j}\colon S\to\mathrm{GL}_3(\mathbb R)$ is homotopic to one constant.

Status: proved. Lean: `MarkedFacets.two_facets`.

Formal text:

```lean
variable {S U V V' : Type} [Fintype U] [Fintype V] [Fintype V'] [TopologicalSpace S]
theorem two_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v') (h : ∀ y, Fct (x y) e) (h' : ∀ y, Fct (x y) e')
    {L : Set (Set V)} {L' : Set (Set V')} (hL : ∀ y Z, Z ∈ L ↔ Vf (x y) (e '' Z)) (hL' : ∀ y Z, Z ∈ L' ↔ Vf (x y) (e' '' Z)) {l1 l2 : S → EV 5} (c1 : Continuous l1) (c2 : Continuous l2) (P : ∀ y, Pos2 (fun v => x y (e v)) (fun v => x y (e' v)) (l1 y) (l2 y))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {a' b' c' d' : V'} {A' B' : Ft L'} (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') :
    (∀ y j, l1 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l1 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0) ∧
    ∃! M : S → M3, (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) ∧ (∀ i j, Continuous fun y => M y i j) ∧ (∀ y, (M y).det ≠ 0) ∧ NullG {f : I × S → ℝ | Continuous f} M
```

Differences and notes:

- `S` is any topological space, and the forms and corners are any choice.
- The two Lean proofs use no cited theorem. The printed one does.
- Reader, against the printed text: `two_facets` SAME. The second proof `FrameNecessity.two_facets_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.FrameNecessity.two_facets_short` in `ShortProofs/FrameNecessity.lean`, with the same statement. It follows the printed proof, except that an explicit lift to the quaternions takes the place of the finite complex and the lift of loops. So it needs no cited theorem.

## Step 8.g (the points)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay.
Printed text:

> Let $F_1,\dots,F_m$ be pairwise disjoint facets of $X_y$. Then the joint frame map of $(F_1,\dots,F_m)$ is homotopic to one constant.

Status: proved. Lean: `MarkedFacets.disjoint_facets`.

Formal text:

```lean
variable {S U J : Type} [Fintype U] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [TopologicalSpace S]
theorem disjoint_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) (J2 : 2 ≤ Fintype.card J) (j0 : J) {e : ∀ j, V j → U} (ie : ∀ j, Function.Injective (e j)) (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (h : ∀ y j, Fct (x y) (e j))
    {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, Z ∈ L j ↔ Vf (x y) (e j '' Z)) {l : J → S → EV 5} (lc : ∀ j, Continuous (l j)) (P : ∀ y, PosM (fun j v => x y (e j v)) fun j => l j y)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    (∃! A : J → S → M4, IsOm (stdD l (fun y j v => x y (e j v)) a b c d) (fun y j v => x y (e j v)) j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A) ∧
    ∀ D A, IsCh {f : S → ℝ | Continuous f} L (fun y j v => x y (e j v)) D → IsOm D (fun y j v => x y (e j v)) j0 A → NullW j0 {f : I × S → ℝ | Continuous f} A
```

Differences and notes:

- `S` is any topological space.
- The proof in `Library/` moves points along paths of edges. The printed one uses another argument.
- Reader, against the printed text: `disjoint_facets` STRONGER: for every allowed choice of the forms and corners. The second proof `PointNecessity.disjoint_facets_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.PointNecessity.disjoint_facets_short` in `ShortProofs/PointNecessity.lean`, with the same statement. It follows the printed proof, except that the contraction starts at one small scale for the finite configuration and the last dilation is left out. It uses the proof of Step 8.b in `Library/`.

## Example 8.2 (two tetrahedra over the circle)

Printed text:

> In (1.1) the forms are $\ell_0=t$ and $\ell_1=1-t$, where $t$ is the last coordinate of $\mathbb R^4$. The hyperplanes are parallel, so in $E$ the space $V_0\cap V_1$ is the space of directions of $\mathbb R^3$, and the projection does not change directions in $\mathbb R^3$. For the corners with $a=0$ and with the other three vertices in the given order the frame map is
>
> $$M(u,w)=\begin{pmatrix}1&0&0\\0&u&-w\\0&w&u\end{pmatrix}.$$
>
> On the circle this loop generates $\pi_1(SO(3))=\mathbb Z/2$. So by Theorem E the family is not realized. The open semicircle $u>0$ is a basic set, and $(u,w)\mapsto(u,sw)/|(u,sw)|$, $0\le s\le1$, contracts it to $(1,0)$. So there the family is realized, by Theorem F.

Status: proved. Lean: `MarkedFacets.Examples.turn_forms`, `MarkedFacets.Examples.turn_directions`, `MarkedFacets.Examples.turn_matrix`, `MarkedFacets.Examples.turn_system`, `MarkedFacets.Examples.turn_frame`, `MarkedFacets.Examples.loop_not`, `MarkedFacets.Rotations.fundamentalGroup_rotations`, `MarkedFacets.Examples.circle_not_realized`, `MarkedFacets.Examples.half_basic`, `MarkedFacets.Examples.half_contraction`, `MarkedFacets.Examples.half_realized`, `MarkedFacets.Remarks.projection_keeps_directions`.

In `Examples.lean` and, for `turn` and `fundamentalGroup_rotations`, in `RotationLoops.lean`:

```lean
def hom (x : Fin 4 → ℝ) : Fin 5 → ℝ := vecCons 1 x
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}
def halfCircle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 0}
def allFaces {J : Type} : ∀ _ : J, Set (Set (Fin 4)) := fun _ => Set.univ
def T0 : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
def T1 (u w : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 1], ![1, 0, 0, 1], ![0, u, w, 1], ![0, -w, u, 1]]
def turnPair (u w : ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun j v => hom ((![T0, T1 u w] : Fin 2 → Fin 4 → Fin 4 → ℝ) j v)
def turnForms : Fin 2 → Fin 5 → ℝ := ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, -1]]
def M (u w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u, -w; 0, w, u]
noncomputable def re (k : ℕ) (y : Fin 2 → ℝ) : ℝ := (((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ k).re
noncomputable def im (k : ℕ) (y : Fin 2 → ℝ) : ℝ := (((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ k).im
theorem turn_forms (u w : ℝ) : ArePositionForms (turnPair u w) turnForms
theorem turn_directions (x : Fin 5 → ℝ) : (turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0) ↔ x 0 = 0 ∧ x 4 = 0
theorem turn_matrix (u w : ℝ) (j : Fin 3) :
    cornerFrame (∑ i, turnForms i) (turnPair u w 1) 0 1 2 3 j = ∑ i, M u w i j • cornerFrame (∑ i, turnForms i) (turnPair u w 0) 0 1 2 3 i
theorem turn_system {u w : ℝ} (h : u ^ 2 + w ^ 2 = 1) : IsSystem allFaces (turnPair u w)
theorem turn_frame {S : Set (Fin 2 → ℝ)} {C : Set (S → ℝ)} (hC : ∀ q : ℚ, (fun _ => (q : ℝ)) ∈ C) (k : ℕ) : IsPairFrameMap C allFaces (fun y : S => turnPair (re k y.1) (im k y.1)) fun y => M (re k y.1) (im k y.1)
theorem loop_not : ¬ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × circle)) fun y => M (y.1 0) (y.1 1)
noncomputable def turn : Path (1 : SO3) 1 where
  toFun t := ⟨M (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)), PT4.Jo.Rx_mem (by have := Real.cos_sq_add_sin_sq (2 * Real.pi * t); linarith)⟩
  continuous_toFun := Continuous.subtype_mk (M_cont (by fun_prop) (by fun_prop)) _
  source' := Subtype.ext (by simp [M_one])
  target' := Subtype.ext (by simp [M_one])
theorem fundamentalGroup_rotations : ∃ e : FundamentalGroup SO3 1 ≃* Multiplicative (ZMod 2), e (FundamentalGroup.fromPath ⟦turn⟧) = Multiplicative.ofAdd 1
theorem circle_not_realized : ¬ IsRealized (S := circle) fun y => turnPair (y.1 0) (y.1 1)
theorem half_basic : IsBasic halfCircle
theorem half_contraction : ∃ c : unitInterval × halfCircle → halfCircle, Continuous c ∧
    (∀ x, (c x).1 = (Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ • ![x.2.1 0, x.1 * x.2.1 1]) ∧ (∀ y, (c (0, y)).1 = ![1, 0]) ∧ ∀ y, c (1, y) = y
theorem half_realized : IsRealized (S := halfCircle) fun y => turnPair (y.1 0) (y.1 1)
```

In `FormSentences.lean`:

```lean
theorem projection_keeps_directions : (∀ x : Fin 5 → ℝ, (turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0) ↔ ∃ d : Fin 3 → ℝ, x = ![0, d 0, d 1, d 2, 0]) ∧
    ∀ π : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), (∀ x, turnForms 0 ⬝ᵥ π x = 0 ∧ turnForms 1 ⬝ᵥ π x = 0) → (∀ x, π (π x) = π x) → (∀ x, turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0 → ∃ z, π z = x) → ∀ d : Fin 3 → ℝ, π ![0, d 0, d 1, d 2, 0] = ![0, d 0, d 1, d 2, 0]
```

Differences and notes:

- The forms: `turn_forms`. The space `V_0 ∩ V_1`: `turn_directions`. The matrix `M(u, w)`: `turn_matrix`, and `turn_frame` with `k = 1`. The sentence that the projection does not change directions:
  `projection_keeps_directions` in `FormSentences.lean`, for each linear projection onto `V_0 ∩ V_1`, not only the one of the paper.
- The generator of the fundamental group: `fundamentalGroup_rotations`. The base point is the matrix `1`, and `ℤ/2` is written as a multiplicative group. `loop_not` says that the loop is not homotopic to one constant in `GL₃(ℝ)`.
- The family is not realized: `circle_not_realized`. The half circle: `half_basic`, `half_contraction`, `half_realized`.
- `turn_forms` and `turn_matrix` hold for all real `u`, `w`. The vector of a point `x` is `(1, x)`; the paper writes `(x, 1)`.
- Reader: a separate AI reader compared the statements of this entry, without the names and the proofs, with an earlier text of this paper: they cover the example, except that "the projection does not change directions" has no theorem of its own.

## Example 8.3 (more than one turn)

Printed text:

> Let $k\ge0$ be an integer, and for a point $(u,w)$ of the circle let $u_k$ and $w_k$ be the real and the imaginary part of $(u+iw)^k$. So $(u_2,w_2)=(u^2-w^2,\,2uw)$. In (1.1) replace $T_1(u,w)$ by $T_1(u_k,w_k)$. Now the second tetrahedron makes $k$ full turns while $(u,w)$ goes once around the circle. *This family is realized if and only if $k$ is even.*
>
> Its frame map is $M(u_k,w_k)=M(u,w)^k$. If $k$ is odd, this loop is not trivial in $\pi_1(SO(3))=\mathbb Z/2$, and by Theorem E the family is not realized. Let $k=2m$. For $0\le s\le\pi$ let $R_s(u,w)$ be the rotation of $\mathbb R^3$ about the unit vector $\cos s\,e_1+\sin s\,e_2$ with cosine $u_m$ and sine $w_m$. Then $R_0=M^m$ and $R_\pi=M^{-m}$. So the maps $M^mR_s$ join $M^{k}$ to the constant $1$, and since the circle is compact, Theorem F applies.
>
> The families for $k=1$ and $k=2$ pass through the same pairs of tetrahedra, and only the second one is realized. So the set of the joint classes in a family does not decide whether it is realized. The dependence on the parameter matters. This is the belt trick: a turn by $4\pi$ can be undone while the ends are held fixed, and a turn by $2\pi$ cannot.
>
> For $k=2$ the points $(u,w)$ and $(-u,-w)$ give the same two tetrahedra. So if a polytope $P$ realizes this family, then different classes in $\mathcal M(P)$ have marked facets with the same joint class. The joint class of the marked facets is determined by the class of $P$, but it does not determine this class.

Status: proved. Lean: `MarkedFacets.Examples.re_two`, `MarkedFacets.Examples.M_pow`, `MarkedFacets.Examples.join_spec`, `MarkedFacets.Examples.R_axis`, `MarkedFacets.Examples.R_trace`, `MarkedFacets.Examples.loop_iff`, `MarkedFacets.Examples.turns_realized_iff`, `MarkedFacets.Examples.two_turns_same`, `MarkedFacets.Examples.two_turns_classes`, `MarkedFacets.Examples.class_joint`, `MarkedFacets.Remarks.R_rodrigues`, `MarkedFacets.Remarks.R_rotation`, `MarkedFacets.Remarks.R_rotation_s`, `MarkedFacets.TurnClasses.pairs_same`, `MarkedFacets.TurnClasses.classes_same`, `MarkedFacets.TurnClasses.joint_classes_same`, `MarkedFacets.TurnClasses.only_second_realized`, `MarkedFacets.TurnClasses.classes_do_not_decide`, `MarkedFacets.TurnClasses.joint_classes_do_not_decide`.

In `Examples.lean`, with the definitions of Example 8.2:

```lean
theorem re_two (y : Fin 2 → ℝ) : re 2 y = y 0 ^ 2 - y 1 ^ 2 ∧ im 2 y = 2 * y 0 * y 1
theorem M_pow (y : Fin 2 → ℝ) : ∀ k, M (re k y) (im k y) = M (y 0) (y 1) ^ k
def R (c z a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a + (1 - a) * c ^ 2, (1 - a) * c * z, b * z; (1 - a) * c * z, a + (1 - a) * z ^ 2, -(b * c); -(b * z), b * c, a]
theorem R_axis {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) : R c z a b *ᵥ ![c, z, 0] = ![c, z, 0]
theorem R_trace {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) : (R c z a b).trace = 1 + 2 * a
noncomputable def join (m : ℕ) (x : unitInterval × circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  M (re m x.2.1) (im m x.2.1) * R (Real.cos (Real.pi * (1 - x.1))) (Real.sin (Real.pi * (1 - x.1))) (re m x.2.1) (im m x.2.1)
theorem join_spec (m : ℕ) : Continuous (join m) ∧ (∀ x, join m x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧ (∀ y, join m (0, y) = 1) ∧ ∀ y, join m (1, y) = M (re (2 * m) y.1) (im (2 * m) y.1)
theorem loop_iff (k : ℕ) : MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × circle)) (fun y => M (re k y.1) (im k y.1)) ↔ Even k
theorem turns_realized_iff (k : ℕ) : IsRealized (S := circle) (fun y => turnPair (re k y.1) (im k y.1)) ↔ Even k
def SameJointClass {U J : Type} {V : J → Type} (e : ∀ j, V j → U) (w w' : U → Fin 4 → ℝ) : Prop :=
  ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ))) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • ((1 : ℝ), w' (e j v))
theorem two_turns_same (y : Fin 2 → ℝ) : turnPair (re 2 (-y)) (im 2 (-y)) = turnPair (re 2 y) (im 2 y)
theorem two_turns_classes {U ν' : Type} {P : U → Fin 4 → ℝ} {e : ∀ _ : Fin 2, Fin 4 → U} {S' : Set (ν' → ℝ)} (θ : S' ≃ₜ circle) (Θ' : ShapeSpace P ≃ₜ S')
    (h : ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ _ : Fin 2, Fin 4 → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • turnPair (re 2 (θ (Θ' (classOf w))).1) (im 2 (θ (Θ' (classOf w))).1) j v) :
    ∃ w w' : Realization P, classOf w ≠ classOf w' ∧ SameJointClass e w.1 w'.1
theorem class_joint {U J : Type} {V : J → Type} (e : ∀ j, V j → U) {P : U → Fin 4 → ℝ} {w w' : Realization P} (h : classOf w = classOf w') : SameJointClass e w.1 w'.1
```

In `FullSentences.lean`:

```lean
theorem R_rodrigues {c z a b : ℝ} (v : Fin 3 → ℝ) : (c ^ 2 + z ^ 2 = 1) → R c z a b *ᵥ v = a • v + ((1 - a) * (![c, z, 0] ⬝ᵥ v)) • ![c, z, 0] + b • crossProduct ![c, z, 0] v
theorem R_rotation {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) (h' : a ^ 2 + b ^ 2 = 1) : R c z a b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ R c z a b *ᵥ ![c, z, 0] = ![c, z, 0] ∧
    ∀ v : Fin 3 → ℝ, ![c, z, 0] ⬝ᵥ v = 0 → R c z a b *ᵥ v = a • v + b • crossProduct ![c, z, 0] v ∧ ![c, z, 0] ⬝ᵥ crossProduct ![c, z, 0] v = 0 ∧ v ⬝ᵥ crossProduct ![c, z, 0] v = 0 ∧
      crossProduct ![c, z, 0] v ⬝ᵥ crossProduct ![c, z, 0] v = v ⬝ᵥ v
theorem R_rotation_s (m : ℕ) (s : ℝ) (y : circle) : R (Real.cos s) (Real.sin s) (re m y.1) (im m y.1) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    ∀ v : Fin 3 → ℝ, ![Real.cos s, Real.sin s, 0] ⬝ᵥ v = 0 → R (Real.cos s) (Real.sin s) (re m y.1) (im m y.1) *ᵥ v = re m y.1 • v + im m y.1 • crossProduct ![Real.cos s, Real.sin s, 0] v
```

In `TurnClasses.lean`:

```lean
noncomputable def fam (k : ℕ) (y : circle) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ :=
  turnPair (re k y.1) (im k y.1)
def SameClass (a b : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) : Prop :=
  ∃ (T : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) (κ : ∀ _ : Fin 2, Fin 4 → ℝ),
    ∀ j v, 0 < κ j v ∧ T (a j v) = κ j v • b j v
def jointClass (a : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) : Set (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) :=
  {b | SameClass a b}
theorem pairs_same : Set.range (fam 1) = Set.range (fam 2)
theorem classes_same {C : Type*} (c : (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) → C) :
    Set.range (c ∘ fam 1) = Set.range (c ∘ fam 2)
theorem joint_classes_same : Set.range (jointClass ∘ fam 1) = Set.range (jointClass ∘ fam 2)
theorem only_second_realized : ¬ IsRealized (S := circle) (fam 1) ∧ IsRealized (S := circle) (fam 2)
theorem classes_do_not_decide {C : Type*} (c : (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) → C) :
    ¬ ∃ Φ : Set C → Prop, ∀ k ∈ ({1, 2} : Set ℕ),
      (IsRealized (S := circle) (fam k) ↔ Φ (Set.range (c ∘ fam k)))
theorem joint_classes_do_not_decide :
    ¬ ∃ Φ : Set (Set (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ)) → Prop, ∀ k ∈ ({1, 2} : Set ℕ),
      (IsRealized (S := circle) (fam k) ↔ Φ (Set.range (jointClass ∘ fam k)))
```

Differences and notes:

- The claim in italics is `turns_realized_iff`, for every `k ≥ 0`.
- `R c z a b` is the matrix of the rotation about `(c, z, 0)` with the cosine `a` and the sine `b`, by the usual formula. `R_axis` proves the axis and `R_trace` proves the cosine. The sign of the sine is only in the formula.
- `join_spec`: the maps `M^m R_s` are continuous, have values in `SO(3)`, and go from `1` to `M^(2m)`. The angle is `s = π(1 - t)`, so the time `0` is `s = π`. The matrix `M^(-m)` is written `M(u_m, -w_m)`.
- The last paragraph: `two_turns_same`; `two_turns_classes` (two classes of `P` with one joint class, for each `P` that realizes the family for `k = 2`); `class_joint` (the class of `P` determines the joint class).
  `SameJointClass` says that one linear bijection takes the marked vectors of one realization to positive multiples of those of the other.
- `R_rotation_s` says that `R_s(u, w)` is a rotation that fixes the printed unit vector, with the cosine `u_m` and the sine `w_m`. `R_rodrigues` is the formula of the rotation for each vector, with the sign of the sine; `R_rotation` holds for all unit vectors `(c, z, 0)` and all `a`, `b` with `a² + b² = 1`.
- The third paragraph is in `TurnClasses.lean`: `pairs_same`, `only_second_realized`, and `joint_classes_do_not_decide` with the steps `joint_classes_same`, `classes_same` and `classes_do_not_decide`. A pair of tetrahedra is the ordered pair of the two lists of vertices. "Does not decide" says that no property of the set of the classes is equivalent to "realized".
- Reader: `pairs_same`, `classes_same`, `joint_classes_same`, `only_second_realized`, `joint_classes_do_not_decide` SAME. `classes_do_not_decide` STRONGER: for every notion of class.
- Reader, against the printed text: `re_two`, `M_pow`, `join_spec`, `turns_realized_iff`, `two_turns_same`, `two_turns_classes`, `class_joint`, `loop_iff`, `R_rotation_s` SAME. `R_axis` WEAKER: only the axis. `R_rotation_s` has the rest. `R_trace` WEAKER: only the cosine. `R_rotation_s` has the rest. `R_rodrigues` STRONGER: the formula for each vector. `R_rotation` STRONGER: for all unit vectors (c, z, 0).

## Example 8.4 (three tetrahedra over the sphere)

Printed text:

> In (1.2) let
>
> $$\tag{8.3}
> \ell_0=4-t,\qquad\ell_1=t,\qquad\ell_2=t-2\langle u,x\rangle+1 .$$
>
> On $F_2(u)$ we have $x=u+\frac1{10}q_v$ and $t=1+\frac15\langle u,q_v\rangle$, so $\ell_2=0$. Since $|\langle u,q_v\rangle|\le\sqrt3$, both $\ell_0$ and $\ell_1$ are positive there. On $F_0$ the form $\ell_2$ is $5-\frac15\langle u,q_v\rangle>0$, and on $F_1$ it is $1-\frac15\langle u,q_v\rangle>0$. So the three tetrahedra are a system for each unit vector $u$.
>
> Each pair is realized over the sphere. The frame map of a pair is a map $S^2\to\mathrm{GL}_3(\mathbb R)$, and it is homotopic to one constant because $\pi_2(SO(3))=0$. So Theorem F applies.
>
> The three together are not realized. Let $F_0$ be the first facet. By Step 8.b we may scale by the last coordinate of $E=\mathbb R^4\times\mathbb R$ in place of $\sigma$, that is, take the means in $\mathbb R^4$. They are $c_0=(0,4)$, $c_1=(0,0)$ and $c_2=(u,1)$. We may take $p$ on the open segment between $c_0$ and $c_1$. Then the direction of $c_1-p$ is constant, opposite to that of $c_0-p$, and the direction of $c_2-p$ is a point of $S^3\setminus\{\pm e_1\}$. The projection $\mathcal C_2\to\mathcal C_1$ to the first point is a bundle over a contractible space with the fibre $S^3\setminus\{\pm e_1\}$. So the condition (a) of Step 8.c says that $c_2-p$, projected along $c_1-c_0$ to $\mathbb R^3\setminus\{0\}$, is homotopic to one constant. This projection is $u$, in a constant frame of $F_0$. The identity of $S^2$ is not homotopic to a constant.
>
> On the circle $u=(y_0,y_1,0)$ the three together are realized. Here $\Omega$ is the restriction of a map that is defined on a half sphere, which is contractible. So $\Omega$ is homotopic to one constant, and Theorem G(a) applies.

Status: proved. Lean: `MarkedFacets.Examples.three_values`, `MarkedFacets.Examples.three_forms`, `MarkedFacets.Examples.three_system`, `MarkedFacets.Examples.pair_realized`, `MarkedFacets.Examples.pair_frame_null`, `MarkedFacets.Rotations.sphere_rotations_null`, `MarkedFacets.Examples.three_not_realized`, `MarkedFacets.Examples.three_means`, `MarkedFacets.Examples.three_directions`, `MarkedFacets.Examples.sphere_id_not`, `MarkedFacets.Examples.equator_realized`, `MarkedFacets.Examples.equator_restrict`, `MarkedFacets.Examples.equator_null`, `MarkedFacets.Examples.half_sphere_contractible`, `MarkedFacets.Remarks.two_points_bundle`, `MarkedFacets.Remarks.second_point_null`, `MarkedFacets.Remarks.three_points_not_null`.

In `Examples.lean` and, for `sphere_rotations_null`, in `RotationLoops.lean`; `SO3` is the group `SO(3)` as a subspace of the matrices:

```lean
def sphere : Set (Fin 3 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1}
def q : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
def uq (u : Fin 3 → ℝ) (v : Fin 4) : ℝ := u ⬝ᵥ q v
noncomputable def threePoints (u : Fin 3 → ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![fun v => ![q v 0 / 10, q v 1 / 10, q v 2 / 10, 4], fun v => ![q v 0 / 10, q v 1 / 10, q v 2 / 10, 0], fun v => ![u 0 + q v 0 / 10, u 1 + q v 1 / 10, u 2 + q v 2 / 10, 1 + uq u v / 5]]
noncomputable def three (u : Fin 3 → ℝ) : ∀ _ : Fin 3, Fin 4 → Fin 5 → ℝ := fun j v => hom (threePoints u j v)
def threeForms (u : Fin 3 → ℝ) : Fin 3 → Fin 5 → ℝ := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![1, -2 * u 0, -2 * u 1, -2 * u 2, 1]]
theorem three_values {u : Fin 3 → ℝ} (hu : u ∈ sphere) (v : Fin 4) :
    |uq u v| ≤ Real.sqrt 3 ∧ (threeForms u 2 ⬝ᵥ three u 2 v = 0) ∧ (threeForms u 0 ⬝ᵥ three u 2 v = 3 - uq u v / 5 ∧ 0 < 3 - uq u v / 5) ∧ (threeForms u 1 ⬝ᵥ three u 2 v = 1 + uq u v / 5 ∧ 0 < 1 + uq u v / 5) ∧
      (threeForms u 2 ⬝ᵥ three u 0 v = 5 - uq u v / 5 ∧ 0 < 5 - uq u v / 5) ∧ threeForms u 2 ⬝ᵥ three u 1 v = 1 - uq u v / 5 ∧ 0 < 1 - uq u v / 5
theorem three_forms {u : Fin 3 → ℝ} (hu : u ∈ sphere) : ArePositionForms (three u) (threeForms u)
theorem three_system {u : Fin 3 → ℝ} (hu : u ∈ sphere) : IsSystem allFaces (three u)
noncomputable def pair (i j : Fin 3) (u : Fin 3 → ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun n => three u (![i, j] n)
theorem pair_realized {i j : Fin 3} (h : i < j) : IsRealized (S := sphere) fun u => pair i j u.1
theorem pair_frame_null {i j : Fin 3} (h : i < j) {A : sphere → Matrix (Fin 3) (Fin 3) ℝ} (hA : IsPairFrameMap (ContinuousFunctions sphere) allFaces (fun u : sphere => pair i j u.1) A) :
    MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × sphere)) A
theorem sphere_rotations_null (f : C(sphere, SO3)) : f.Nullhomotopic
theorem three_not_realized : ¬ IsRealized (S := sphere) fun u => three u.1
theorem three_means (u : Fin 3 → ℝ) : ((4 : ℝ)⁻¹ • ∑ v, threePoints u 0 v = ![0, 0, 0, 4]) ∧ ((4 : ℝ)⁻¹ • ∑ v, threePoints u 1 v = 0) ∧ (4 : ℝ)⁻¹ • ∑ v, threePoints u 2 v = ![u 0, u 1, u 2, 1]
theorem three_directions {u : Fin 3 → ℝ} (hu : u ∈ sphere) {s : ℝ} (s0 : 0 < s) (s1 : s < 4) :
    (∃ k : ℝ, k < 0 ∧ (0 : Fin 4 → ℝ) - ![0, 0, 0, s] = k • (![0, 0, 0, 4] - ![0, 0, 0, s])) ∧ (∀ k : ℝ, (![u 0, u 1, u 2, 1] : Fin 4 → ℝ) - ![0, 0, 0, s] ≠ k • (![0, 0, 0, 4] - ![0, 0, 0, s])) ∧
      ∀ i : Fin 3, ((![u 0, u 1, u 2, 1] : Fin 4 → ℝ) - ![0, 0, 0, s]) i.castSucc = u i
theorem sphere_id_not : ¬ ∃ (H : unitInterval × sphere → Fin 3 → ℝ) (c : Fin 3 → ℝ), Continuous H ∧ (∀ x, H x ≠ 0) ∧ (∀ u, H (0, u) = c) ∧ ∀ u, H (1, u) = u.1
def equator (y : circle) : sphere := ⟨![y.1 0, y.1 1, 0], by have h : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := y.2; simp [sphere, h]⟩
theorem equator_realized : IsRealized (S := circle) fun y => three (equator y).1
theorem equator_restrict (j0 : Fin 3) {A : Fin 3 → sphere → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions sphere) allFaces (fun u : sphere => three u.1) j0 A) :
    IsJointFrameMap (ContinuousFunctions circle) allFaces (fun y : circle => three (equator y).1) j0 fun j y => A j (equator y)
theorem equator_null (j0 : Fin 3) {A : Fin 3 → circle → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions circle) allFaces (fun y : circle => three (equator y).1) j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × circle)) A
theorem half_sphere_contractible : ContractibleSpace {u : Fin 3 → ℝ // u ∈ sphere ∧ 0 ≤ u 2}
```

In `FullSentences.lean`:

```lean
abbrev Punct : Type := {v : Fin 4 → ℝ // v ⬝ᵥ v = 1 ∧ v 0 ≠ 1}
abbrev TwoPoints : Type := {p : Punct × Punct // p.1 ≠ p.2}
abbrev Fibre : Type := {v : Fin 4 → ℝ // v ⬝ᵥ v = 1 ∧ v 0 ≠ 1 ∧ v 0 ≠ -1}
theorem two_points_bundle : ContractibleSpace Punct ∧ ∃ T : TwoPoints ≃ₜ Punct × Fibre, (∀ p, (T p).1 = p.1.1) ∧ ∀ p, p.1.1 = south → (T p).2.1 = p.1.2.1
def JoinedToConstant {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (g : S → X) : Prop := ∃ (H : unitInterval × S → X) (c : X), Continuous H ∧ (∀ y, H (0, y) = c) ∧ ∀ y, H (1, y) = g y
abbrev Nonzero : Type := {x : Fin 3 → ℝ // x ≠ 0}
def along (v : Fibre) : Nonzero := ⟨![v.1 1, v.1 2, v.1 3], proj_ne v⟩
theorem second_point_null {S : Type} [TopologicalSpace S] {f : S → Fibre} (cf : Continuous f) :
    JoinedToConstant (fun y => (⟨(south, ⟨(f y).1, (f y).2.1, (f y).2.2.1⟩), fun h => (f y).2.2.2 (by rw [← show south.1 0 = (f y).1 0 from congrFun (congrArg Subtype.val h) 0]; rfl)⟩ : TwoPoints)) ↔ JoinedToConstant fun y => along (f y)
noncomputable def direction (s : ℝ) (u : sphere) : Fibre := ⟨![(1 - s) / √(1 + (1 - s) ^ 2), u.1 0 / √(1 + (1 - s) ^ 2), u.1 1 / √(1 + (1 - s) ^ 2), u.1 2 / √(1 + (1 - s) ^ 2)], _⟩
-- `_` is the proof that this vector is in the fibre
theorem three_points_not_null {s : ℝ} (_ : 0 < s) (_ : s < 4) :
    ¬ JoinedToConstant (fun u : sphere => (⟨(south, ⟨(direction s u).1, (direction s u).2.1, (direction s u).2.2.1⟩),
      fun h => (direction s u).2.2.2 (by rw [← show south.1 0 = (direction s u).1 0 from congrFun (congrArg Subtype.val h) 0]; rfl)⟩ : TwoPoints))
```

Differences and notes:

- The first paragraph: `three_values`, `three_forms`, `three_system`.
- The pairs: `pair_realized` and `pair_frame_null`. The printed reason `π₂(SO(3)) = 0` is `sphere_rotations_null`, for maps without a base point. The Lean proof for the pairs does not use it: it has a homotopy by formulas.
- The three together: `three_not_realized`. The means and the directions are `three_means` and `three_directions`, and the last sentence is `sphere_id_not`. The Lean proof uses the homotopy directly.
  The printed reason with the bundle `𝒞₂ → 𝒞₁` is in the last three theorems.
- The circle: `equator_realized`, `equator_restrict`, `equator_null`, `half_sphere_contractible`. The half sphere is the closed one, `u₃ ≥ 0`, and it contains the circle.
- `three_means`, `sphere_id_not` and `equator_restrict` say more than the paper.
- `two_points_bundle`: the first point runs over a contractible space, and the projection to it is a trivial bundle with the printed fibre. `second_point_null`: for each space `S` and each map to the fibre, the map to the space of the two points with a constant first point is
  homotopic to one constant exactly if its projection to `ℝ³ ∖ {0}` is. `three_points_not_null`: for the directions of this example that is not so.
- `three_points_not_null` has the directions in the coordinates of `ℝ⁴`. The change to the frame of `F₀` is not in it. That the three are not realized is `three_not_realized`.
- Reader: a separate AI reader compared the statements of this entry, without the names and the proofs, with an earlier text of this paper: they cover each claim. The sentences of the printed argument on the bundle and on the reduction of condition (a) to a projection are not stated in full; `three_points_not_null` is the conclusion.

## Example 8.5 (two tetrahedra over the three-sphere)

Printed text:

> Loops do not show every obstruction. Let $S$ be the set of the unit quaternions $q=q_0+q_1i+q_2j+q_3k$, that is, the unit sphere in $\mathbb R^4$. It is a compact basic set and it is simply connected. Identify $\mathbb R^3$ with the space of the quaternions $xi+yj+zk$, and let $D(q)$ be the rotation $x\mapsto qxq^{-1}$ of $\mathbb R^3$. The entries of its matrix are quadratic polynomials in $q_0,\dots,q_3$ with integer coefficients. In (1.1) replace $T_1(u,w)$ by
>
> $$T_1(q)=\operatorname{conv}\bigl(0,\,D(q)e_1,\,D(q)e_2,\,D(q)e_3\bigr)\times\{1\}.$$
>
> Now the second tetrahedron takes every position that a rotation about its vertex $(0,1)$ can give, and it takes each of them for exactly two points $q$ and $-q$. *This family is not realized.*
>
> As in Example 8.2 the frame map is $q\mapsto D(q)$. Suppose that it is homotopic to one constant. By the Gram--Schmidt process there is a homotopy to one constant in $SO(3)$. Since $q\mapsto D(q)$ is a covering $S\to SO(3)$, this homotopy lifts to a homotopy of maps $S\to S$ from the identity to a constant; the end map is constant, because it lifts a constant map and $S$ is connected. But the identity of the three-sphere is not homotopic to a constant. So by Theorem E the family is not realized. The restriction of the family to each compact basic subset of $S$ that is not all of $S$ is realized, by Theorem F. Indeed such a set lies in the sphere without one point, which is contractible.

Status: proved. Lean: `MarkedFacets.Marked.three_sphere_family`, `MarkedFacets.Marked.three_sphere_restricted`, `MarkedFacets.Marked.conjugation_is_rotation`, `MarkedFacets.Marked.conjugation_matrix`, `MarkedFacets.Marked.rotated_family`.

In `ThreeSphere.lean`:

```lean
def unitQuaternions : Set (Fin 4 → ℝ) := {q | q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1}
def T1q (q : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 1],
  ![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 + q 0 * q 3), 2 * (q 1 * q 3 - q 0 * q 2), 1],
  ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 + q 0 * q 1), 1],
  ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2, 1]]
def rotatedPair (q : Fin 4 → ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun j v => hom ((![T0, T1q q] : Fin 2 → Fin 4 → Fin 4 → ℝ) j v)
theorem rotated_family : IsRegularFamily (S := unitQuaternions) allFaces fun y => rotatedPair y.1
```

In `ThreeSphereFamily.lean`:

```lean
theorem conjugation_matrix {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) (x : Fin 3 → ℝ) :
    (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ) * ⟨0, x 0, x 1, x 2⟩ * (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨0, (Pq q *ᵥ x) 0, (Pq q *ᵥ x) 1, (Pq q *ᵥ x) 2⟩
theorem three_sphere_family :
    IsBasic unitQuaternions ∧ IsCompact unitQuaternions ∧ SimplyConnectedSpace unitQuaternions ∧ IsRegularFamily (S := unitQuaternions) allFaces (fun y => rotatedPair y.1) ∧
      (∀ q : Fin 4 → ℝ, T1q q 0 = ![0, 0, 0, 1] ∧ ∀ j : Fin 3, T1q q j.succ = ![Pq q 0 j, Pq q 1 j, Pq q 2 j, 1]) ∧
      (∀ M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ q ∈ unitQuaternions, q ≠ -q ∧ ∀ q' ∈ unitQuaternions, Pq q' = M ↔ q' = q ∨ q' = -q) ∧
      ¬ IsRealized (S := unitQuaternions) fun y => rotatedPair y.1
theorem three_sphere_restricted {R : Set (Fin 4 → ℝ)} (hR : IsBasic R) (ne : R.Nonempty) (cR : IsCompact R) (sub : R ⊆ unitQuaternions) (pr : R ≠ unitQuaternions) :
    IsRegularFamily (S := R) allFaces (fun y => rotatedPair y.1) ∧ IsRealized (S := R) fun y => rotatedPair y.1
```

In `ShortSentences.lean`:

```lean
theorem conjugation_is_rotation {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) :
    (Pq q)ᵀ * Pq q = 1 ∧ Pq q * (Pq q)ᵀ = 1 ∧ (Pq q).det = 1 ∧
      ∀ x : Fin 3 → ℝ, (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ) * ⟨0, x 0, x 1, x 2⟩ * (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨0, (Pq q *ᵥ x) 0, (Pq q *ᵥ x) 1, (Pq q *ᵥ x) 2⟩
```

Differences and notes:

- Reader: "This family is not realized" SAME. `conjugation_matrix` SAME: `Pq q` is the matrix of `D(q)`. `rotated_family` SAME: the family is a regular family of systems. `three_sphere_restricted` SAME, for non-empty subsets. The set-up in `three_sphere_family` is WEAKER, because it does not say that `D(q)` is a rotation.
- Reader: `conjugation_is_rotation` SAME: for each unit quaternion `q` the map `x ↦ q x q⁻¹` is a rotation, and `Pq q` is its matrix. This is the part that `three_sphere_family` does not say. The other direction is in `three_sphere_family`: each rotation is `D(q)` for exactly two unit quaternions, `q` and `-q`.
- The second paragraph of the text up to "is not realized" is the proof.
- Reader, against the printed text: `three_sphere_family` WEAKER: not that D(q) is a rotation. `conjugation_is_rotation` has the rest.

## Step 9.a (rules for slabs)

Printed text:

> **(a)** If $D\sim D'$, then $AD+b\sim sAD'+b'$ for all explicit $A\colon S\to\mathrm{GL}_3(\mathbb R)$, $s>0$ and $b,b'$.
>
> **(b)** If $D\sim D'$, then $D'\sim D$.
>
> **(c)** If $D\sim K$ and $K\sim D'$, then $D\sim D'$. If the two slabs are first moved by suitable projective maps that bring them to a common end $K$, as in the proof, then their union, one after the other, is a slab from $D$ to $D'$. Its facets are the facets of the two slabs except the common facet $K$.

Status: proved. Lean: `MarkedFacets.rules_for_slabs`.

Formal text:

```lean
variable {S : Type} {F : Set (S → ℝ)} {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}
theorem rules_for_slabs (hF : FunCls F) [Nonempty S] (B : Body F D) (BC : Body F C) (B' : Body F D') :
    (Rel F D D' → ∀ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (s : S → ℝ) (b b' : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) → (∀ y, (A y).det ≠ 0) → s ∈ F → (∀ y, 0 < s y) → CV F b → CV F b' →
      Rel F (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel F D D' → Rel F D' D) ∧
    (Rel F D C → Rel F C D' → Rel F D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab F D C X i j → IsSlab F C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y)
```

Differences and notes:

- Holds for each class of functions that is closed as the explicit functions are.
- Reader, against the printed text: `rules_for_slabs` SAME. The second proof `SlabRules.rules_for_slabs_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.SlabRules.rules_for_slabs_short` in `ShortProofs/SlabRules.lean`, with the same statement. It follows the printed proof.

## Step 9.b (cuts)

Printed text:

> Let $D$ be a body and $\lambda$ an explicit affine function on $\mathbb R^3$ that is not $0$ at any vertex of $D$, such that the set $Z$ of the vertices with $\lambda<0$ does not depend on $y$ and is not the set of all vertices. Then $D\sim D\cap\{\lambda\ge0\}$.

Status: proved. Lean: `MarkedFacets.cuts`.

Formal text:

```lean
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}
theorem cuts (hF : FunCls F) [Nonempty S] (B : Body F D) {c : S → ℝ} {a : S → EV 3} (cr : c ∈ F) (ar : CV F a) (h0 : ∀ y v, c y + a y ⬝ᵥ D y v ≠ 0)
    (Zs : Set V) (hZ : ∀ y v, c y + a y ⬝ᵥ D y v < 0 ↔ v ∈ Zs) (hn : Zs ≠ Set.univ) :
    ∃ (W : Type) (_ : Fintype W) (D1 : S → W → EV 3), Body F D1 ∧ (∀ y, convexHull ℝ (Set.range (D1 y)) = convexHull ℝ (Set.range (D y)) ∩ {p | 0 ≤ c y + a y ⬝ᵥ p}) ∧ Rel F D D1
```

Differences and notes:

- The case of no negative vertex is included.
- Holds for each class of functions that is closed as the explicit functions are.
- Reader, against the printed text: `cuts` SAME.

## Step 9.c (to a tetrahedron)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Let $T_0$ be the tetrahedron with the vertices $0,e_1,e_2,e_3$. For each body $D$ there are an explicit $A\colon S\to\mathrm{GL}_3(\mathbb R)$ and an explicit $b$ with $D\sim AT_0+b$.

Status: proved. Lean: `MarkedFacets.to_tetrahedron`.

Formal text:

```lean
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}
theorem to_tetrahedron (hF : FunCls F) [Nonempty S] (B : Body F D) :
    ∃ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (b : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) ∧ (∀ y, (A y).det ≠ 0) ∧ CV F b ∧ Rel F D fun y t => A y *ᵥ tet t + b y
```

Definition used:

```lean
structure FunCls {S : Type} (F : Set (S → ℝ)) : Prop where
  con : ∀ a : ℝ, IsAlgebraic ℚ a → (fun _ => a) ∈ F
  add : ∀ f ∈ F, ∀ g ∈ F, (fun y => f y + g y) ∈ F
  mul : ∀ f ∈ F, ∀ g ∈ F, (fun y => f y * g y) ∈ F
  inv : ∀ f ∈ F, (∀ y, f y ≠ 0) → (fun y => (f y)⁻¹) ∈ F
  sqrt : ∀ f ∈ F, (∀ y, 0 < f y) → (fun y => Real.sqrt (f y)) ∈ F
-- in Library.TwoPolygonsJoint.Layerparts
```

Definition used:

```lean
structure Body {S V : Type} (F : Set (S → ℝ)) (D : S → V → EV 3) : Prop where
  poly : ∀ y, PU6.IsPolytope (D y)
  lat : ∀ y z, PU6.IsCombIso (D y) (D z) (Equiv.refl V)
  expl : ∀ v, CV F fun y => D y v
-- in Library.MarkedFacetSteps.SlabBase
```

Definition used:

```lean
def CV {m : ℕ} (u : S → EV m) : Prop := ∀ a, (fun y => u y a) ∈ F
-- in Library.TwoFacetsJoint.Slabs
```

Differences and notes:

- The matrix and the vector are given by a corner of the body.
- Holds for each class of functions that is closed as the explicit functions are.
- Reader, against the printed text: `to_tetrahedron` SAME.

## Step 9.d (single matrices)

Printed text:

> Let $B=[-1,1]^3$.
>
> **(a)** Any two constant bodies with real algebraic vertices are related by $\sim$.
>
> **(b)** $B\sim AB$ for $A=\mathrm{diag}(a_1,a_2,a_3)$ with explicit $a_i>0$.
>
> **(c)** $B\sim AB$ if $A$ is a unit matrix with one more entry $f$ off the diagonal, for each explicit $f$.

Status: proved. Lean: `MarkedFacets.single_matrices`.

Formal text:

```lean
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}
theorem single_matrices (hF : FunCls F) [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel F (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, CV F a → (∀ y i, 0 < a y i) → Rel F (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ F, Rel F (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v
```

Differences and notes:

- The proof in `Library/` uses corners of bodies.
- Holds for each class of functions that is closed as the explicit functions are.
- Reader, against the printed text: `single_matrices` SAME. The second proof `SlabMatrices.single_matrices_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.SlabMatrices.single_matrices_short` in `ShortProofs/SlabMatrices.lean`, with the same statement. It follows the printed proof. The forms are non-negative on the bodies, so minima take the place of maxima.

## Step 9.e (finitely many small steps)

Printed text:

> Let $H\colon S\times[0,1]\to\mathbb R^N$ be a continuous semialgebraic map with bounded values, and let $\delta>0$. There are a number $n$ and continuous semialgebraic maps $w_0,\dots,w_n\colon S\to\mathbb R^N$ with $w_0=H(\cdot,0)$, $w_n=H(\cdot,1)$, $|w_i-w_{i+1}|\le\delta$, and $w_i(y)\in H(\{y\}\times[0,1])$ for all $y$.

Status: proved. Lean: `MarkedFacets.finitely_many_small_steps`.

Formal text:

```lean
variable {k : Type}
theorem finitely_many_small_steps [Finite k] {S : Set (k → ℝ)} (sS : SAlg S) {N : ℕ} (H : S × unitInterval → Fin N → ℝ) (Hc : Continuous H)
    (Hs : ∀ i, SAlg (graphST H i)) (Hb : ∃ B : ℝ, ∀ x i, |H x i| ≤ B) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (n : ℕ) (w : ℕ → S → Fin N → ℝ), (∀ i ≤ n, Continuous (w i) ∧ ∀ j, SAlg (Grf fun y => w i y j)) ∧
      (∀ y, w 0 y = H (y, 0)) ∧ (∀ y, w n y = H (y, 1)) ∧
      (∀ i < n, ∀ y, Real.sqrt (∑ j, (w i y j - w (i + 1) y j) ^ 2) ≤ δ) ∧ ∀ i ≤ n, ∀ y, ∃ t : unitInterval, w i y = H (y, t)
```

Differences and notes:

- `S` is any semialgebraic set.
- The Lean proof does not use the cited theorem of the print.
- Reader, against the printed text: `finitely_many_small_steps` SAME.

## Step 9.f (null-homotopic changes)

Printed text:

> Let $A\colon S\to\mathrm{GL}_3(\mathbb R)$ be explicit and homotopic to one constant. Then there is a model $\theta\colon S'\to S$ such that $(A\circ\theta)B\sim B$ on $S'$.

Status: proved. Lean: `MarkedFacets.null_homotopic_changes_cited`.

Formal text:

```lean
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}
theorem null_homotopic_changes_cited (cl : IsClosed (Basic E H)) (ne : (Basic E H).Nonempty) (A : Basic E H → M3) (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (N : NullG {g : I × Basic E H → ℝ | Continuous g} A) :
    ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube
```

Differences and notes:

- No hypothesis beyond the statement, and `S` need not be compact. The name of the theorem is from the first releases, where it had a cited hypothesis for a set `S` that is not compact.
- Reader, against the printed text: `null_homotopic_changes_cited` SAME. The reader saw the statement of release `marked-facets-v2.1`, which had a cited hypothesis for a set `S` that is not compact; the statement now is the same without it, and a later reader found it SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`"). The second proof `NullHomotopicSlabs.null_homotopic_changes_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.NullHomotopicSlabs.null_homotopic_changes_short` in `ShortProofs/NullHomotopicSlabs.lean`, with the same statement. It follows the printed proof, except that `Q` is a diagonal matrix with the entries 1 and -1 and the sign of the determinant of `A`.

## Step 10.a (change of facets)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Let $X_y$ be a continuous family of $4$-polytopes with one lattice and with disjoint marked facets $K_1,\dots,K_m$. For each $j$ let $F_j(y)$ be a body in the relative interior of $K_j$, let $c_j$ be an interior point of $F_j$, and let $Q_j$ be a slab from $F_j-c_j$ to $K_j-c_j$ such that
>
> $$\tag{10.1}
> \varphi(p_1)>\varphi(p_0)\quad\text{for each facet form $\varphi$ of $Q_j$ other than those of the two ends.}$$
>
> Then there is a continuous family of $4$-polytopes with one lattice that has $F_1,\dots,F_m$ as disjoint facets.

Status: proved. Lean: `MarkedFacets.change`.

Formal text:

```lean
theorem change {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V U : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] {σ : S → EV 5} {l c : J → S → EV 5} {b : J → S → Fin 3 → EV 5} {D : ∀ j, S → V j → EV 3} {D' : ∀ j, S → U j → EV 3}
    (σr : ∀ a, Continuous fun y => σ y a) (cr : ∀ j a, Continuous fun y => c j y a) (br : ∀ j k a, Continuous fun y => b j y k a) (cl : ∀ j y, l j y ⬝ᵥ c j y = 0) (cs : ∀ j y, σ y ⬝ᵥ c j y = 1) (bl : ∀ j y k, l j y ⬝ᵥ b j y k = 0) (bs : ∀ j y k, σ y ⬝ᵥ b j y k = 0)
    (bi : ∀ j y, LinearIndependent ℝ (b j y)) (X : Core {f : S → ℝ | Continuous f} σ l fun y j v => c j y + ∑ k, D' j y v k • b j y k) (Q : ∀ j, SlabGrow (D j) (D' j)) : ExtM {f : S → ℝ | Continuous f} l fun y j v => c j y + ∑ k, D j y v k • b j y k
```

Differences and notes:

- `S` is any topological space. Two hypotheses of the print are not needed: that `F_j` lies in the relative interior of `K_j`, and that `c_j` is an inner point of `F_j`.
- Reader, against the printed text: `change` SAME. The second proof `ChangeOfFacets.change_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.ChangeOfFacets.change_short` in `ShortProofs/ChangeOfFacets.lean`, with the same statement. It follows the printed proof. `S` is any space, so the small number `u` is a continuous function on `S`.

## Step 10.b (triangles)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> It is enough to prove $(\ast)$ for systems in which all $2$-faces of all facets are triangles.

Status: proved. Lean: `MarkedFacets.tri`, `MarkedFacets.tri_enough`.

Formal text:

```lean
theorem tri {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gc : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j (A : Ft (L' j)), A.1.ncard = 3) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g)
```

Formal text:

```lean
theorem tri_enough (H : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → (∀ j (A : Ft (L j)), A.1.ncard = 3) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g) :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g
```

Differences and notes:

- `S` is compact and Hausdorff.
- Lean says that the joint frame map of the new family is null-homotopic. It does not say that the joint frame maps of the two families are homotopic to each other.
- The proof of the null-homotopy in `Library/` uses the sufficiency theorem for compact `S`.
- Reader, against the printed text: `tri_enough` SAME. `tri` STRONGER: for each single S. The second proofs `TriangularFaces.tri_short`, `TriangularFaces.tri_enough_short` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.TriangularFaces.tri_short`, `MarkedFacetsShort.TriangularFaces.tri_enough_short` in `ShortProofs/TriangularFaces.lean`, with the same statements. They follow the printed proof, but one round treats one face in each body at the same time.

## Step 10.c (one fan has a convex refinement)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Let $\Sigma$ be a fan of this kind, for one $y$. There is a piecewise linear convex function $h$ on $\mathbb R^4$, positive outside $0$, equal to $1$ at the vertices of all $F_j$ and linear on each cone $F_j$, such that its domains of linearity are the cones $F_j$ and cones that each lie in one cone of $\Sigma$.

Status: proved. Lean: `MarkedFacets.refine_fan`.

Formal text:

```lean
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]
variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}
variable (C : Cfg p m Z φ a c) {y : S} {v : W → EV 4} (H : IsStraight (p y) v K e)
theorem refine_fan [Nonempty J] : ∃ (T : Finset (EV 4)) (h : EV 4 → ℝ), IsMax T h ∧ (∀ x, x ≠ 0 → 0 < h x) ∧ (∀ j u, h (p y j u) = 1) ∧ (∀ t ∈ T, (interior {x | t ⬝ᵥ x = h x}).Nonempty) ∧
    (∀ j, φ j y ∈ T ∧ {x | φ j y ⬝ᵥ x = h x} = cone v (Set.range (e j))) ∧ ∀ t ∈ T, (∀ j, t ≠ φ j y) → ∃ s ∈ K, {x | t ⬝ᵥ x = h x} ⊆ cone v s
```

Differences and notes:

- The function `h` of the Lean proof is another one than in print. The printed statement asks only that one exists.
- Reader, against the printed text: `refine_fan` SAME.

## Step 10.d (from a straight family to an extension)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> If there is a straight family over $S$, then $F$ has an extension.

Status: proved. Lean: `MarkedFacets.straight`.

Formal text:

```lean
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]
variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}
theorem straight [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (H : Straight p) : ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v)
```

Definition used:

```lean
structure Cfg (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) : Prop where
  fam : ∀ j, Fam (Cn S) (fun y => p y j) (fun y => m y j) (Z j)
  tri : ∀ j A, {v | Z j A v}.ncard = 3
  fc : ∀ j, CV (Cn S) (φ j)
  ac : ∀ j, Continuous (a j)
  cc : ∀ j, CV (Cn S) (c j)
  one : ∀ y j v, φ j y ⬝ᵥ p y j v = 1
  lt : ∀ y i j, i ≠ j → ∀ v, φ i y ⬝ᵥ p y j v < 1
  a0 : ∀ y j, 0 < a j y
  az : ∀ y, ∑ j, a j y • φ j y = 0
  a1 : ∀ y, ∑ j, a j y = 1
  oc : ∀ y j, φ j y ⬝ᵥ c j y = 1
  inn : ∀ y j A, 0 < m y j A ⬝ᵥ c j y
  bal : ∀ y, ∑ j, c j y = 0
-- in Library.FacetsJointCompact.RoadDefs
```

Definition used:

```lean
def Straight (p : S → ∀ j, U j → EV 4) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (v : S → W → EV 4) (K : Set (Set W)) (e : ∀ j, U j → W), (∀ w a, Continuous fun y => v y w a) ∧ ∀ y, IsStraight (p y) (v y) K e
-- in Library.MarkedFacetSteps.StraightFamily
```

Definition used:

```lean
def ExtM {J : Type} {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ ∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w
-- in Library.FacetsJointCompact.ExtensionDefs
```

Definition used:

```lean
abbrev Cn (S : Type) [TopologicalSpace S] : Set (S → ℝ) := {f : S → ℝ | Continuous f}
-- in Library.FacetsJointCompact.RoadDefs
```

Definition used:

```lean
structure Fam {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] (x : S → W → EV m) (l : S → Φ → EV m) (Z : Φ → W → Prop) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f w, l y f ⬝ᵥ x y w = 0 ↔ Z f w
  xr : ∀ w, CV F fun y => x y w
  lr : ∀ f, CV F fun y => l y f
-- in Library.TwoFacetsJoint.Slabs
```

Definition used:

```lean
def CV {m : ℕ} (u : S → EV m) : Prop := ∀ a, (fun y => u y a) ∈ F
-- in Library.TwoFacetsJoint.Slabs
```

Definition used:

```lean
structure IsStraight {W : Type} [Fintype W] (p : ∀ j, U j → EV 4) (v : W → EV 4) (K : Set (Set W)) (e : ∀ j, U j → W) : Prop where
  fan : IsFan v K
  val : ∀ j u, v (e j u) = p j u
  mem : ∀ j, Set.range (e j) ∈ K
  simp : ∀ s ∈ K, Submodule.span ℝ (v '' s) = ⊤ → (∀ j, s ≠ Set.range (e j)) → LinearIndependent ℝ fun i : s => v i.1
-- in Library.MarkedFacetSteps.StraightFamily
```

Differences and notes:

- `S` is compact, Hausdorff and not empty.
- The Lean proof is not the printed one.
- Reader, against the printed text: `straight` SAME: the systems are in normalized coordinates.

## Step 10.e (motions)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Let $C_1,\dots,C_m$ be closed convex cones in $\mathbb R^4$ that contain no line and are continuous in $y\in S$. Let $L_j(y,q)\in\mathrm{GL}_4(\mathbb R)$, $0\le q\le1$, be continuous with $L_j(y,0)=1$, such that for all $(y,q)$ the cones $L_j(y,q)C_j(y)$ meet pairwise in $0$ only. Then there are homogeneous homeomorphisms $\Upsilon_y$ of $\mathbb R^4$, continuously differentiable outside $0$ with invertible derivative, with $\Upsilon_y$ and $D\Upsilon_y$ continuous in $(y,x)$, such that $\Upsilon_y=L_j(y,1)$ in a neighbourhood of $C_j(y)\setminus\{0\}$.

Status: proved. Lean: `MarkedFacets.motions`.

Formal text:

```lean
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X Y S F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type} [Fintype J]
theorem motions [CompactSpace S] (C : J → S → Set E) (hC : ∀ j y, Cone (C j y)) (nl : ∀ j y, ∀ x ∈ C j y, -x ∈ C j y → x = 0) (dC : ∀ j, DistCont (C j))
    (L : J → S × I → E →L[ℝ] E) (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z)) (L0 : ∀ j y, L j (y, 0) = 1)
    (dis : ∀ (y : S) (q : I) i j, i ≠ j → (L i (y, q) '' C i y) ∩ (L j (y, q) '' C j y) = {0}) :
    ∃ Υ : S → E ≃ₜ E, IsMotion Υ ∧ ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j (y, 1) x
```

Differences and notes:

- Holds in each Euclidean space, for each compact `S`.
- Reader, against the printed text: `motions` STRONGER: every finite dimension. The second proof `ConeMotions.motions_short` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.ConeMotions.motions_short` in `ShortProofs/ConeMotions.lean`, with the same statement. It follows the printed proof. The calculus of the cones and of the cutoff functions is that of `Library/`.

## Step 10.f (secant maps)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Let $\Upsilon_y$ be as in Step 10.e, and let $a\ge1$, $\vartheta>0$. There is $\mu_0>0$ with the following property. Let $\Delta_y$, $y\in S$, be complete fans with one table and with continuous generators of length in $[1/a,a]$. Let $\Upsilon_y$ be linear on some of the cones of dimension $4$, and let each other cone of dimension $4$ be simplicial, with generators $v_1,\dots,v_4$ whose simplex has a distance of at least $1/a$ from $0$ and a diameter $\mu\le\mu_0$. Suppose that each vector $x$ is $\alpha_1v_1+\sum_{i>1}\alpha_i(v_i-v_1)$ with $|\alpha_1|\le|x|/\vartheta$ and $|\alpha_i|\le|x|/(\vartheta\mu)$. Then the map that is linear on each cone and equal to $\Upsilon_y$ at the generators is a homeomorphism $g_y$ of $\mathbb R^4$. So the images of the cones form a complete fan with the same table.

Status: proved. Lean: `MarkedFacets.secant`.

Formal text:

```lean
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type} [Fintype W]
variable [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]
theorem secant {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {Υ : S → E ≃ₜ E} (h : IsMotion Υ) {a ϑ : ℝ} (a1 : 1 ≤ a) (ϑ0 : 0 < ϑ) :
    ∃ μ0 : ℝ, 0 < μ0 ∧ ∀ (W : Type) [Fintype W] (K : Set (Set W)) (v : S → W → E), (∀ y, IsFan (v y) K) → (∀ y w, 1 / a ≤ ‖v y w‖ ∧ ‖v y w‖ ≤ a) →
      (∀ y, ∀ s ∈ K, Submodule.span ℝ (v y '' s) = ⊤ → (∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, Υ y x = M x) ∨ Small k a ϑ μ0 (v y) s) →
      ∀ y, ∃ g : E ≃ₜ E, (∀ s ∈ K, ∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, g x = M x) ∧ (∀ w, {w} ∈ K → g (v y w) = Υ y (v y w)) ∧
        IsFan (fun w => Υ y (v y w)) K ∧ ∀ s ∈ K, g '' cone (v y) s = cone (fun w => Υ y (v y w)) s
```

Differences and notes:

- Holds in each finite dimension, and the cones need not be simplicial.
- The Lean proof uses a contraction in the place of the invariance of domain.
- Reader, against the printed text: `secant` STRONGER: every finite dimension.

## Definition 11.1

Printed text:

> A regular family $F$ of systems of $m$ facets on a basic set $S$ is *bounded* if there are a matrix $U(y)\in\mathrm{GL}_5(\mathbb R)$ and numbers $k_{j,a}(y)>0$, one for each vector $F_{j,a,y}$ of the lists, all explicit functions of $y\in S$ (Section 7), and a compact set $\mathcal K$ of systems with the face lists of $F$, such that for each $y$ the system of the vectors $k_{j,a}(y)\,U(y)F_{j,a,y}$ is in $\mathcal K$.

Status: definition. Lean: `MarkedFacets.Challenge.IsBounded`, `MarkedFacets.Definitions.isBounded_iff`, `MarkedFacets.Definitions.compact_bounded`, `MarkedFacets.Definitions.sphereLine_bounded_not_realized`, `MarkedFacets.Definitions.interval_not_bounded`, `MarkedFacets.Remarks.isBounded_iff_by`, `MarkedFacets.Remarks.compact_bounded_by_one`; in `Challenge.lean`: `IsBounded`.

In `Challenge.lean`:

```lean
def IsBounded {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) (K : Set (∀ j, V j → Fin 5 → ℝ)), (∀ y, (U y).det ≠ 0) ∧ (∀ i n, IsExplicit S fun y => U y i n) ∧
    (∀ j v, IsExplicit S fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧ IsCompact K ∧ (∀ x ∈ K, IsSystem L x) ∧ ∀ y, (fun j v => k y j v • (U y *ᵥ F y j v)) ∈ K
```

In `Definitions.lean`; `Basic E H` is the basic set of the equations `E` and the strict inequalities `H`, and `three` is the family of Example 8.4:

```lean
variable {s J : Type} {V : J → Type} {E H : Finset (MvPolynomial s ℚ)} {L : ∀ j, Set (Set (V j))}
theorem isBounded_iff {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} : IsBounded L F ↔ PL4J.Bounded E H L F
theorem compact_bounded {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (co : IsCompact S) (hF : IsRegularFamily L F) : IsBounded L F
def sphereLine : Set (Fin 4 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1}
theorem sphereLine_bounded_not_realized : ¬ IsCompact sphereLine ∧ IsRegularFamily (S := sphereLine) allFaces (fun y => three ![y.1 0, y.1 1, y.1 2]) ∧
    IsBounded (S := sphereLine) allFaces (fun y => three ![y.1 0, y.1 1, y.1 2]) ∧ ¬ IsRealized (S := sphereLine) fun y => three ![y.1 0, y.1 1, y.1 2]
def interval : Set (Fin 1 → ℝ) := {c | 0 < 10 * c 0 ^ 2 - c 0 - 5 ∧ 0 < c 0 ∧ c 0 < 2}
theorem interval_not_bounded : IsRegularFamily (S := interval) allFaces (fun c => three ![c.1 0, 0, 0]) ∧ ¬ IsBounded (S := interval) allFaces fun c => three ![c.1 0, 0, 0]
```

In `FullSentences.lean`:

```lean
def IsBoundedBy {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (U : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) : Prop :=
  (∀ y, (U y).det ≠ 0) ∧ (∀ i n, IsExplicit S fun y => U y i n) ∧ (∀ j v, IsExplicit S fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧
    ∃ K : Set (∀ j, V j → Fin 5 → ℝ), IsCompact K ∧ (∀ x ∈ K, IsSystem L x) ∧ ∀ y, (fun j v => k y j v • (U y *ᵥ F y j v)) ∈ K
theorem isBounded_iff_by {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsBounded L F ↔ ∃ U k, IsBoundedBy L F U k
theorem compact_bounded_by_one {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (co : IsCompact S) (hF : IsRegularFamily L F) :
    IsBoundedBy L F (fun _ => 1) fun _ _ _ => 1
```

Differences and notes:

- `IsExplicit` is the class of the explicit functions of Section 7. `K` is a compact set of lists of vectors, and each of its members is a system.
- `isBounded_iff`: the definition agrees with the one of the library, `PL4J.Bounded`.
- Of the claims after the definition, version 2 prints only the one on compact sets. The two examples, with `sphereLine_bounded_not_realized` and `interval_not_bounded`, are in version 1 only.
- The sentences after the definition: `compact_bounded` (the printed witness `U = 1`, `k = 1` is in its proof and not in its statement), `sphereLine_bounded_not_realized`, `interval_not_bounded`. The printed reason why the
  last family is not bounded, with the number `ℓ₂(a)ℓ₀(b)/(ℓ₂(b)ℓ₀(a))`, is in `IntervalAllPairs.lean` and `IntervalReason.lean`; see the entry on Section 11 below.
- `compact_bounded_by_one` is the full sentence "Over a compact set every family is bounded, with `U = 1` and `k = 1`". `IsBoundedBy` has the conditions of the definition for a given `U` and `k`; `isBounded_iff_by` writes the definition with it.
- Reader, against the printed text: `compact_bounded` WEAKER: not that U = 1 and k = 1 serve. `compact_bounded_by_one` has the rest.

## Step 11.a (a deformation into a compact set)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay.
Printed text:

> Let $\mathcal C_{m-1}(\mathbb R^3)$ be the space of lists $z=(z_2,\dots,z_m)$ of different points of $\mathbb R^3$, and let $\mathcal Q=\mathcal C_{m-1}(\mathbb R^3)\times\mathrm{GL}_3(\mathbb R)^{m-1}$. Let $e(u)=u/|u|$ for $u\ne0$ and $e(0)=0$. For $(z;\gamma)\in\mathcal Q$ and $0\le q\le1$ let
>
> $$f_j(z)=\sum_{k=2}^me(z_j-z_k),\qquad z_j^q=(1-q)z_j+q\,f_j(z),\qquad\gamma_j^q=(1-q)\gamma_j+q\,G(\gamma_j),$$
>
> where $G(\gamma)$ is the orthogonal matrix that the process of Gram and Schmidt makes from the columns of $\gamma$. This is a continuous semialgebraic homotopy in $\mathcal Q$ from the identity to a map $\rho$ with values in the compact set $\mathcal Q^c=\{|z_j|\le m,\ |z_i-z_j|\ge2\ (i\ne j),\ \gamma_j\in O(3)\}$.

Status: proved. Lean: `MarkedFacets.deform`.

Formal text:

```lean
variable {J : Type} [Fintype J]
theorem deform (J : Type) [Fintype J] :
    IsCompact (QC J) ∧ QC J ⊆ QQ J ∧
    (∀ x ∈ QQ J, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → hT q x ∈ QQ J) ∧ (∀ x : Co J → ℝ, hT 0 x = x) ∧ (∀ x ∈ QQ J, hT 1 x ∈ QC J) ∧
    (∀ p : Co J, (fun s : I × QQ J => hT s.1 s.2.1 p) ∈ CsG (QQ J)) ∧
    ∀ γ : Matrix (Fin 3) (Fin 3) ℝ, γ.det ≠ 0 → (GS γ)ᵀ * GS γ = 1 ∧ ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U.BlockTriangular id ∧ (∀ i, 0 < U i i) ∧ GS γ = γ * U
```

Differences and notes:

- No difference in content.
- Reader, against the printed text: `deform` SAME.

## Step 12.a (the choices do not matter, in dimension $d$)

Printed text:

> Whether $\Omega$ is null does not depend on the choice of tame forms $\ell_j$ and of the vertex flags. In the definition we may replace $p$ by any tame $q$ with $\sigma(q)=1$ and $\ell_i(q)>0$ for all $i$, and the vertices $v_l$ by the means $x_{\tau_l}$. The map $\Omega$ does not change if tame linear bijections of $E$ and positive factors are applied to the system, and the forms are transported.

Status: proved. Lean: `MarkedFacets.Marked.StepTwelve.choices_do_not_matter`, `MarkedFacets.Marked.StepTwelve.forms_and_vertex_flags_do_not_matter`, `MarkedFacets.Marked.StepTwelve.frame_map_transport`, `MarkedFacets.Marked.StepTwelve.vertex_flag_is_wide`, `MarkedFacets.Marked.StepTwelve.face_means_are_wide`, `MarkedFacets.Marked.StepTwelve.choice_is_wide`, `MarkedFacets.Marked.StepTwelve.wide_frame_map_exists`.

In `StepTwelve.lean`:

```lean
structure IsCompleteFlag {d : ℕ} {A : Type} (L : Set (Set A)) (φ : Fin d → Set A) : Prop where
  face : ∀ i, φ i ∈ L
  nonempty : ∀ i, (φ i).Nonempty
  strict : ∀ i k, i < k → φ i ⊂ φ k
  top : ∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ
structure ArePointWeights {d : ℕ} {S A : Type} [Fintype A] (C : Set (S → ℝ)) (φ : Fin d → Set A) (w : S → Fin d → A → ℝ) : Prop where
  tame : ∀ i v, (fun y => w y i v) ∈ C
  nonneg : ∀ y i v, 0 ≤ w y i v
  sum : ∀ y i, ∑ v, w y i v = 1
  inside : ∀ y i v, v ∉ φ i → w y i v = 0
  outside : ∀ y (i k : Fin d), (i : ℕ) + 1 = k → ∃ v, v ∉ φ i ∧ 0 < w y k v
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
structure IsWideChoice {d : ℕ} {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (q : S → Fin (d + 1) → ℝ)
    (φ : ∀ j, Fin d → Set (V j)) (w : ∀ j, S → Fin d → V j → ℝ) : Prop where
  forms : ∀ j i, (fun y => l j y i) ∈ C
  position : ∀ y, ArePositionForms (F y) fun j => l j y
  point : ∀ i, (fun y => q y i) ∈ C
  scaled : ∀ y, (∑ j, l j y) ⬝ᵥ q y = 1
  inner : ∀ y j, 0 < l j y ⬝ᵥ q y
  flag : ∀ j, IsCompleteFlag (L j) (φ j)
  weights : ∀ j, ArePointWeights C (φ j) (w j)
noncomputable def wideFrame {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (q : Fin (d + 1) → ℝ) (w : ∀ j, Fin d → V j → ℝ) (j : J) : Fin d → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - q else ∑ v, w j i v • scale (∑ i, l i) (F j v) - ∑ v, w j 0 v • scale (∑ i, l i) (F j v)
def IsWideFrameMap {d : ℕ} [NeZero d] {S : Type} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (q : S → Fin (d + 1) → ℝ) (w : ∀ j, S → Fin d → V j → ℝ) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ y j n, wideFrame (fun j => l j y) (F y) (q y) (fun j => w j y) j n = ∑ i, A j y i n • wideFrame (fun j => l j y) (F y) (q y) (fun j => w j y) j0 i
noncomputable def vertexWeights {d : ℕ} {A : Type} (v : Fin d → A) (i : Fin d) (u : A) : ℝ := if u = v i then 1 else 0
noncomputable def meanWeights {d : ℕ} {A : Type} (φ : Fin d → Set A) (i : Fin d) (u : A) : ℝ := if u ∈ φ i then ((φ i).ncard : ℝ)⁻¹ else 0
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {j0 : J}
theorem choices_do_not_matter (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {q q' : S → Fin (d + 1) → ℝ} {φ φ' : ∀ j, Fin d → Set (V j)} {w w' : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) L F l q φ w) (W' : IsWideChoice (SemialgebraicFunctions S) L F l' q' φ' w')
    {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsWideFrameMap F l q w j0 A) (hA' : IsWideFrameMap F l' q' w' j0 A') : HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A'
theorem forms_and_vertex_flags_do_not_matter (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {v v' : ∀ j, Fin d → V j} (c : IsChoice (SemialgebraicFunctions S) L F l v) (c' : IsChoice (SemialgebraicFunctions S) L F l' v') {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) (hA' : IsFrameMap F l' v' j0 A') :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A'
theorem frame_map_transport (d : ℕ) [NeZero d] {S : Type} {F F' : S → ∀ j, V j → Fin (d + 1) → ℝ} {l l' : J → S → Fin (d + 1) → ℝ} (T : S → (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) {k : S → ∀ j, V j → ℝ} (hk : ∀ y j v, 0 < k y j v ∧ F' y j v = k y j v • T y (F y j v))
    (hl : ∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) :
    (∀ v, IsFrameMap F' l' v j0 A ↔ IsFrameMap F l v j0 A) ∧ ∀ q w, IsWideFrameMap F' l' (fun y => T y (q y)) w j0 A ↔ IsWideFrameMap F l q w j0 A
theorem vertex_flag_is_wide {d : ℕ} {S A : Type} [Fintype A] {C : Set (S → ℝ)} (hC : FunCls C) {L : Set (Set A)} {v : Fin d → A} (h : IsVertexFlag L v) : ∃ φ : Fin d → Set A, IsCompleteFlag L φ ∧ ArePointWeights C φ fun _ => vertexWeights v
theorem face_means_are_wide {d : ℕ} {S A : Type} [Fintype A] {C : Set (S → ℝ)} (hC : FunCls C) {L : Set (Set A)} {φ : Fin d → Set A} (h : IsCompleteFlag L φ) : ArePointWeights C φ fun _ => meanWeights φ
theorem choice_is_wide (d : ℕ) [NeZero d] {S : Type} {C : Set (S → ℝ)} (hC : FunCls C) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ C) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice C L F l v) :
    ∃ φ, IsWideChoice C L F l (fun y => centre (fun j => l j y) (F y)) φ (fun j _ => vertexWeights (v j)) ∧ ∀ j0 A, IsFrameMap F l v j0 A ↔ IsWideFrameMap F l (fun y => centre (fun j => l j y) (F y)) (fun j _ => vertexWeights (v j)) j0 A
theorem wide_frame_map_exists (d : ℕ) [NeZero d] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l : J → S → Fin (d + 1) → ℝ} {q : S → Fin (d + 1) → ℝ} {φ : ∀ j, Fin d → Set (V j)} {w : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) L F l q φ w) (j0 : J) :
    ∃ A, IsWideFrameMap F l q w j0 A ∧ (∀ A', IsWideFrameMap F l q w j0 A' → A' = A) ∧ (∀ y, InW j0 fun j => A j y) ∧ ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S
```

Differences and notes:

- Reader: each of the seven theorems is WEAKER, because each has a part of the text; together they have every printed clause.
- First sentence: `forms_and_vertex_flags_do_not_matter`. Second sentence: `choices_do_not_matter`, with `vertex_flag_is_wide` (the vertices), `face_means_are_wide` (the means) and `choice_is_wide` (the point `p`). Last sentence: `frame_map_transport`. `wide_frame_map_exists` says that the maps exist.
- `IsSystem`, `IsChoice`, `IsFrameMap`, `InW` and `HomotopicToOneConstant` are the definitions of the entry of Theorem H.
- `choices_do_not_matter`: `S` is any semialgebraic set, `F` any tame family of systems with fixed face lists, realized or not. Both choices are wide choices (`IsWideChoice`): any tame forms, any tame `q` as printed, any complete flag of each facet, and any tame points `u_l` of `τ_l` outside `τ_(l-1)`. The vertices of a vertex flag are such points (`vertex_flag_is_wide`), and so are the means (`face_means_are_wide`); the point `p` of the definition is such a `q` (`choice_is_wide`). So the theorem has each printed replacement, alone and together. It says more than the print, because it allows all such points `u_l`; this is the use of (F1) in the paper. The names of the facets and of the first facet are those of the general remarks. The last printed sentence is `frame_map_transport`.
- `forms_and_vertex_flags_do_not_matter`: The definition of the joint frame map is literally that of Section 12.1 (`frame`, `IsFrameMap`), for a tame family of systems over any semialgebraic `S`, realized or not. Same words.
- `frame_map_transport`: The first part is for the definition with p and vertex flags, the second for each point q, transported to T q, and all weights. The bijections and the factors may depend on `y` in any way, tame or not; so the statement is stronger than the print. The conclusion is that each `A` is the joint frame map of one side if and only if it is that of the other.
- `vertex_flag_is_wide`: One half of the sentence "we may replace … the vertices v_l by the means" speaks of these points; the statement is for each class with the algebraic constants.
- `face_means_are_wide`: The same words, for each complete flag.
- `choice_is_wide`: The forms and the vertex flags of the definition of the joint frame map, with `q = p`; the frame maps are the same. For each class with the operations of `FunCls`.
- `wide_frame_map_exists`: For each wide choice there is exactly one joint frame map; its values are in `W_m` and its entries are tame. So `choices_do_not_matter` is not empty. It holds for every `d ≥ 1`.

## Step 12.b (the walk)

Printed text:

> Let $X_y$, $y\in S$, be a tame family of $d$-polytopes with one lattice, over any semialgebraic set $S$, and let $F_1,\dots,F_m$, $m\ge2$, be pairwise disjoint facets of the $X_y$. Then their joint frame map is null.

Status: proved. Lean: `MarkedFacets.Marked.StepTwelve.walk`, `MarkedFacets.Marked.StepTwelve.walk_wide`.

In `StepTwelve.lean`:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
structure IsPolytopeList (d : ℕ) {U : Type} (P : Set (Set U)) (x : U → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = d + 1
  pointed : ∅ ∈ P
  vertices : ∀ u, {u} ∈ P
  faces : ∀ Z, Z ∈ P ↔ ∃ q : Fin (d + 1) → ℝ, (∀ u ∈ Z, q ⬝ᵥ x u = 0) ∧ ∀ u, u ∉ Z → 0 < q ⬝ᵥ x u
structure AreDisjointFacets {U : Type} (P : Set (Set U)) (e : ∀ j, V j → U) : Prop where
  inj : ∀ j, Function.Injective (e j)
  disjoint : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v'
  face : ∀ j, Set.range (e j) ∈ P
  proper : ∀ j, Set.range (e j) ≠ Set.univ
  maximal : ∀ j, ∀ Z ∈ P, Z ≠ Set.univ → Set.range (e j) ⊆ Z → Z = Set.range (e j)
def facesOf {U A : Type} (P : Set (Set U)) (e : A → U) : Set (Set A) := {Z | e '' Z ∈ P}
theorem walk (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v))
    {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (ch : IsChoice (SemialgebraicFunctions S) (fun j => facesOf P (e j)) F l v) {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
theorem walk_wide (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v))
    {l : J → S → Fin (d + 1) → ℝ} {q : S → Fin (d + 1) → ℝ} {φ : ∀ j, Fin d → Set (V j)} {w : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) (fun j => facesOf P (e j)) F l q φ w) {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsWideFrameMap F l q w j0 A) :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
```

Differences and notes:

- Version 2 has two more sentences after this step, on families that are only continuous. They have their own entry, "Section 8.4, families that are only continuous".
- Reader: `walk` SAME. `walk_wide` STRONGER: the same for each point `q` and all points in the faces of the flags.
- `walk`: `x y` lists the vertex vectors of `X_y` in ℝ^(d+1), tame in `y`, with one face list `P` for all `y`. The vectors of the marked facets are `F y j v`, tame positive multiples of the vertex vectors; the paper has vertices up to positive factors. The conclusion holds for EACH choice of tame forms and of vertex flags, and by `walk_wide` for each wide choice. In the library the points move with all heights at once; the paper moves one point after the other.
- `walk_wide`: As for `walk`, for each tame point `q` and all tame points in the faces of the flags.

## Step 12.c (a tame family is enough)

Printed text:

> Let $S$ be a closed basic set, and let $X_y$, $y\in S$, be a tame family of $d$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$, $m\ge2$, that form a regular family of systems. Then this family of systems is realized.

Status: proved. Lean: `MarkedFacets.Marked.StepTwelve.tame_family_is_enough`.

In `StepTwelve.lean`:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
theorem tame_family_is_enough (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) {c : S → ∀ j, V j → ℝ} (hc : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v)) : IsRealized d F
```

Differences and notes:

- Reader: `tame_family_is_enough` SAME.
- `IsPolytopeList` and `AreDisjointFacets` are in the entry of Step 12.b.
- `tame_family_is_enough`: The statement is the printed one: `F` is a regular family of systems with the face lists `L`, and its vectors are positive multiples of the vertex vectors of the marked facets of the tame family `x y`. "Realized" is Definition 1.5 for d-polytopes (`IsRealized`). Two differences: `S` need not be closed, so the theorem is stronger; `S` is not empty, as for every basic set of families in the paper (for an empty `S` no family is realized, because a shape space is not empty). The PROOF is not the printed one: the paper moves the unmarked vertices of `X_y` to regular functions and uses this step for Theorem H; here the step follows from Theorem H.

## Step 12.d (making a fan relatively simplicial)

Printed text:

> Let $g$ be strictly convex on a fan with one table and with marked cells, and let $\varepsilon>0$ be tame. There are a refinement that is relatively simplicial and has the marked cells as cells, and a strictly convex function $g'$ on it with $g'=g$ on the marked cells, $|g'(x)-g(x)|\le\varepsilon|x|$, and $\kappa(g')\ge(1-\varepsilon)\kappa_W(g)$ at each piece of an old wall $W$.

Status: proved. Lean: `MarkedFacets.FanSteps.step_derived`.

In `FanSteps.lean`:

```lean
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
def Normal (u : W → EV n) (G G' : Finset W) (m : EV n) : Prop :=
  (∀ w ∈ G, w ∈ G' → m ⬝ᵥ u w = 0) ∧ ∀ w ∈ G', w ∉ G → 0 < m ⬝ᵥ u w
def RelSimp {J : Type} (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) : Prop :=
  ∀ G ∈ C, ∃ R : Finset W, R ⊆ G ∧ (∀ w ∈ G, w ∈ R ↔ ∃ j, w ∈ c j) ∧
    (R = ∅ ∨ ∃ j, R ⊆ c j ∧ ∀ y, ∃ q : EV n, ∀ w ∈ c j, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ R)) ∧
    ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → w ∈ G ∧ w ∉ R) →
      ∑ w, b w • v y w ∈ Submodule.span ℝ (v y '' (R : Set W)) → ∀ w, b w = 0
def Refinement (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (v' : S → W' → EV n)
    (C' : Finset (Finset W')) (π : Finset W' → Finset W) : Prop :=
  TFan F v' C' ∧ Rf v C v' C' π ∧
    ∀ B ∈ C', ∀ t ⊆ B, ∃ Z : Finset W, ∀ y,
      (∃ G ∈ C, Z ⊆ G ∧ ∃ q : EV n, ∀ u ∈ G, 0 ≤ q ⬝ᵥ v y u ∧ (q ⬝ᵥ v y u = 0 ↔ u ∈ Z)) ∧
      (∀ w ∈ t, InS (v y) Z (v' y w)) ∧
      ∀ G ∈ C, ∀ Q ⊆ G, (∃ q : EV n, ∀ u ∈ G, 0 ≤ q ⬝ᵥ v y u ∧ (q ⬝ᵥ v y u = 0 ↔ u ∈ Q)) →
        (∀ w ∈ t, InS (v y) Q (v' y w)) → Z ⊆ Q
theorem step_derived (S : Type) (F : Set (S → ℝ)) (hF : FunCls F) (n : ℕ) (W : Type) [Fintype W]
    [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W))
    (c : J → Finset W) (g : S → Finset W → EV n) (e : S → ℝ) (T : TFan F v C) (M : Mrk C c)
    (P : PLf F v C g) (G0 : SC v C g) (eF : e ∈ F) (e0 : ∀ y, 0 < e y) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (π : Finset W' → Finset W) (ι : W → W') (g' : S → Finset W' → EV n),
      Refinement F v C v' C' π ∧ RelSimp v' C' (fun j => (c j).image ι) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' g' ∧ SC v' C' g' ∧
      (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      ∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' →
        Wl (v y) C (π A) (π A') ∧ ∀ m, Normal (v y) (π A) (π A') m → Normal (v' y) A A' m ∧
          ∀ κ κ' : ℝ, g y (π A') - g y (π A) = κ • m → g' y A' - g' y A = κ' • m → (1 - e y) * κ ≤ κ'
```

Differences and notes:

- Reader: `step_derived` SAME.
- `TFan`, `PLf`, `SC`, `Mrk`, `CSi`, `Vl` and `len` are in `Library/CutLemma/Definitions.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_derived`: The fan notions are those of the dictionary at the top; the one difference is that the hypothesis "fan with one table" is `TFan`, which includes tame facet forms. "piece of an old wall" is a new wall with `π A ≠ π A'`; `piece` shows that each new wall in an old wall `W` is of this kind, with `π A, π A'` the two cells of `W`. The bends exist and are unique (`bend_exists`, `normal_exists`). `ε` is `e`, `|x|` is `len x`.

## Step 12.e (an average of absolute values)

Printed text:

> Let $\delta>0$ be tame. For an unmarked ray $b$ let $a_b=|\lambda_b|$ if $b$ is of fixed sign and $a_b=(\lambda_b^2+\delta^2)^{1/2}$ if not. Let $\epsilon_b$ be independent random signs with the mean $\lambda_b/a_b$, and $\epsilon_b=1$ if $a_b=0$. For $x=x_R+\sum_bx_bv_b$ in a cell let
>
> $$X(x)=\lambda(x_R)+\sum_b\epsilon_ba_bx_b,\qquad M(x)=\mathbf E|X(x)| .$$
>
> (i) $M$ is a well-defined function on $V$, $|\lambda(x)|\le M(x)\le|\lambda(x)|+\delta\sum_bx_b$, and $M=|\lambda|$ on the marked cells and at the rays of fixed sign.
>
> (ii) There is a refinement of $\Sigma$ that has the $C_j$ as cells, on which $M$ is piecewise linear, with positive bends at all walls that do not lie in walls of $\Sigma$.
>
> (iii) For each wall $W$ of $\Sigma$ there is a tame $\mu_W\ge0$, which does not depend on $\delta$ and $\lambda$, such that at each piece of $W$ and for each $y$ there is $t\in[-1,1]$ with $\kappa(M)\ge t\,\kappa_W(\lambda)-\mu_W\delta$.
>
> (iv) Let all rays of the smallest cone of $\Sigma$ that contains $x$ be of fixed sign, and $\lambda(x)\ne0$. On each cell of the refinement that contains $x$ we have $M=\lambda$ if $\lambda(x)>0$, and $M=-\lambda$ if $\lambda(x)<0$.

Status: proved. Lean: `MarkedFacets.Average.average_of_absolute_values`.

In `AverageOfAbsoluteValues.lean`:

```lean
variable {W : Type} [Fintype W] [DecidableEq W]
noncomputable def signMean (lam a : W → ℝ) (b : W) : ℝ := if a b = 0 then 1 else lam b / a b
noncomputable def signE (ρ : W → ℝ) (f : (W → Bool) → ℝ) : ℝ := ∑ e, (∏ b, (1 + sg (e b) * ρ b) / 2) * f e
noncomputable def meanAbs (lam a : W → ℝ) (c : ℝ) (x : W → ℝ) : ℝ := signE (signMean lam a) fun e => |c + ∑ b, sg (e b) * a b * x b|
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}
structure IsWallForm (F : Set (S → ℝ)) (v : S → W → EV n) (G G' : Finset W) (ν : S → EV n) : Prop where
  tame : CV F ν
  zero : ∀ y, ∀ w ∈ G, w ∈ G' → ν y ⬝ᵥ v y w = 0
  pos : ∀ y, ∀ w ∈ G', w ∉ G → 0 < ν y ⬝ᵥ v y w
structure IsSplit {J : Type} (v : S → W → EV n) (c : J → Finset W) (y : S) (G : Finset W) (xR : EV n) (b : W → ℝ) (x : EV n) : Prop where
  marked : ∃ r : W → ℝ, (∀ w, 0 ≤ r w) ∧ (∀ w, r w ≠ 0 → w ∈ G ∧ ∃ j, w ∈ c j) ∧ xR = ∑ w, r w • v y w
  nonneg : ∀ w, 0 ≤ b w
  unmarked : ∀ w, b w ≠ 0 → w ∈ G ∧ ∀ j, w ∉ c j
  eq : x = xR + ∑ w, b w • v y w
variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}
noncomputable def amp (τ : W → Cl) (lam : S → W → ℝ) (δ : S → ℝ) (y : S) (b : W) : ℝ := match τ b with
  | .any => Real.sqrt (lam y b ^ 2 + δ y ^ 2)
  | _ => |lam y b|
def AverageStep (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (nW : Finset W → Finset W → S → EV n) : Prop :=
  -- one tame `μ_W ≥ 0` for each wall, chosen before `λ`, the rays of fixed sign and `δ`; it does not see the order of the two cells
  ∃ μ : Finset W → Finset W → S → ℝ, (∀ G G', μ G G' ∈ F ∧ (∀ y, 0 ≤ μ G G' y) ∧ μ G G' = μ G' G) ∧
  -- `p` gives the linear forms of `λ`, `lam` its values at the rays, `τ` the rays of fixed sign
  ∀ (p : S → Finset W → EV n) (lam : S → W → ℝ) (τ : W → Cl) (δ : S → ℝ), PLf F v C p → Vl v C p lam → Kl τ lam → Mc τ c → δ ∈ F → (∀ y, 0 < δ y) →
  ∃ Mf : S → EV n → ℝ,
    -- (i) `M` is well defined: each `x` has such coordinates, and each choice of a cell and of coordinates gives the same number
    (∀ y x, ∃ G ∈ C, ∃ xR b, IsSplit v c y G xR b x) ∧
    (∀ y, ∀ G ∈ C, ∀ xR b x, IsSplit v c y G xR b x →
      Mf y x = meanAbs (lam y) (amp τ lam δ y) (p y G ⬝ᵥ xR) b ∧ |p y G ⬝ᵥ x| ≤ Mf y x ∧ Mf y x ≤ |p y G ⬝ᵥ x| + δ y * ∑ w, b w) ∧
    (∀ y j x, InS (v y) (c j) x → Mf y x = |p y (c j) ⬝ᵥ x|) ∧
    (∀ y, ∀ G ∈ C, ∀ w ∈ G, τ w ≠ .any → Mf y (v y w) = |lam y w|) ∧
    -- (ii) the refinement
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (mM : S → Finset W' → EV n),
      TFan F v' C' ∧ Rf v C v' C' π ∧
      (∀ A' ∈ C', ∀ B ⊆ A', ∃ (𝒯 : Finset (Finset W)) (D : Finset W), 𝒯 ⊆ C ∧ π A' ∈ 𝒯 ∧ (∀ w, w ∈ D ↔ ∀ G ∈ 𝒯, w ∈ G) ∧
        ∀ y, (∀ w' ∈ B, InS (v y) D (v' y w')) ∧ ∀ G ∈ C, (∀ w' ∈ B, InS (v y) G (v' y w')) ↔ G ∈ 𝒯) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' mM ∧ (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → Mf y x = mM y A' ⬝ᵥ x) ∧
      -- (ii) a positive bend at each new wall inside an old cell, for each form `ν` of this wall
      (∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ ν : EV n, (∀ w ∈ A, w ∈ A' → ν ⬝ᵥ v' y w = 0) → (∀ w ∈ A', w ∉ A → 0 < ν ⬝ᵥ v' y w) →
        ∃ κ : ℝ, 0 < κ ∧ mM y A' - mM y A = κ • ν) ∧
      -- (iii) the bend `κM` of `M` at a piece of the old wall `W` between `π A` and `π A'`; `κl` is the bend of `λ` at `W`
      (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → (∀ y', Wl (v y') C (π A) (π A')) ∧
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, ∃ κM κl : ℝ, mM y A' - mM y A = κM • nW (π A) (π A') y ∧ p y (π A') - p y (π A) = κl • nW (π A) (π A') y ∧
          t * κl - μ (π A) (π A') y * δ y ≤ κM) ∧
      -- (iv) `D` is the list of the rays of an old cone that contains `x`, for example of the smallest one
      ∀ y, ∀ A' ∈ C', ∀ D ⊆ π A', (∀ w ∈ D, τ w ≠ .any) → ∀ x, InS (v' y) A' x → InS (v y) D x →
        (0 < p y (π A') ⬝ᵥ x → mM y A' = p y (π A')) ∧ (p y (π A') ⬝ᵥ x < 0 → mM y A' = -p y (π A'))
variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {nW : Finset W → Finset W → S → EV n}
theorem average_of_absolute_values {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : IsSemialgebraic S) (ne : S.Nonempty) [Fintype J] {v : S → W → EV n} {nW : Finset W → Finset W → S → EV n}
    (T : TFan (SemialgebraicFunctions S) v C) (K : Mrk C c) (Q : CSi v C c)
    (hn : ∀ G G', (∀ y, Wl (v y) C G G') → IsWallForm (SemialgebraicFunctions S) v G G' (nW G G')) : AverageStep (SemialgebraicFunctions S) v C c nW
```

Differences and notes:

- Reader: `average_of_absolute_values` SAME.
- `TFan`, `PLf`, `SC`, `Mrk`, `CSi`, `Vl` and `len` are in `Library/CutLemma/Definitions.lean`; the first comment of the file has the differences between the print and the statement.

## Step 12.f (the maximum with one table)

Printed text:

> Let $\Sigma$, $f$, $l$, $\lambda$ and the rays of fixed sign be as above, let $g$ be strictly convex on $\Sigma$, and let $\varepsilon>0$ be tame. There are a refinement $\Sigma'$ of $\Sigma$ that is relatively simplicial with the same marked cells, a strictly convex function $g'$ on $\Sigma'$ and a piecewise linear function $h$ on $\Sigma'$ with the following properties.
>
> (a) $\max(f,l)\le h\le\max(f,l)+\varepsilon|x|$, with $h=\max(f,l)$ on the marked cells and at the rays of fixed sign. Also $g'=g$ on the marked cells and $|g'-g|\le\varepsilon|x|$.
>
> (b) Let all rays of the smallest cone of $\Sigma$ that contains $x$ be of fixed sign. On each cell of $\Sigma'$ that contains $x$ we have $h=l$ if $\lambda(x)>0$, and $h=f$ if $\lambda(x)<0$.
>
> (c) At each piece of a wall $W$ of $\Sigma$ we have $\kappa(g')\ge\frac12\kappa_W(g)$, and there is $t\in[-1,1]$ with
>
> $$\kappa(h)\ge\tfrac{1-t}2\,\kappa_W(f)+\tfrac{1+t}2\,\kappa_W(l)-\varepsilon\,\kappa_W(g).$$
>
> At all other walls of $\Sigma'$ we have $\kappa(h)\ge0$.

Status: proved. Lean: `MarkedFacets.FanSteps.step_maximum`.

In `FanSteps.lean`:

```lean
theorem step_maximum (S : Type) (F : Set (S → ℝ)) (hF : FunCls F) (n : ℕ) (W : Type) [Fintype W]
    [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W))
    (c : J → Finset W) (f l g : S → Finset W → EV n) (lam : S → W → ℝ) (X : Finset W) (e : S → ℝ)
    (T : TFan F v C) (M : Mrk C c) (Q : CSi v C c) (Pf : PLf F v C f) (Pl : PLf F v C l)
    (Pg : PLf F v C g) (G0 : SC v C g) (hlam : Vl v C (fun y A => l y A - f y A) lam)
    (hmark : ∀ j, (∀ w ∈ c j, (∀ y, lam y w = 0) ∨ ∀ y, 0 < lam y w) ∨
      ∀ w ∈ c j, (∀ y, lam y w = 0) ∨ ∀ y, lam y w < 0)
    (hX : ∀ w ∈ X, (∀ y, lam y w = 0) ∨ (∀ y, 0 < lam y w) ∨ ∀ y, lam y w < 0)
    (eF : e ∈ F) (e0 : ∀ y, 0 < e y) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (π : Finset W' → Finset W) (ι : W → W') (g' h : S → Finset W' → EV n),
      Refinement F v C v' C' π ∧ RelSimp v' C' (fun j => (c j).image ι) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ PLf F v' C' h ∧
      -- g'
      (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      -- (a)
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x →
        max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) ≤ h y A' ⬝ᵥ x ∧
          h y A' ⬝ᵥ x ≤ max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) + e y * len x) ∧
      (∀ y j x, InS (v y) (c j) x → h y ((c j).image ι) ⬝ᵥ x = max (f y (c j) ⬝ᵥ x) (l y (c j) ⬝ᵥ x)) ∧
      (∀ y w, (w ∈ X ∨ ∃ j, w ∈ c j) → ∀ G ∈ C, w ∈ G → ∀ B ∈ C', InS (v' y) B (v y w) →
        h y B ⬝ᵥ v y w = max (f y G ⬝ᵥ v y w) (l y G ⬝ᵥ v y w)) ∧
      -- (b)
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x →
        (∃ G ∈ C, ∃ b : W → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ w, b w ≠ 0 → w ∈ G ∧ (w ∈ X ∨ ∃ j, w ∈ c j)) ∧
          x = ∑ w, b w • v y w) →
        (0 < l y (π A') ⬝ᵥ x - f y (π A') ⬝ᵥ x → h y A' = l y (π A')) ∧
          (l y (π A') ⬝ᵥ x - f y (π A') ⬝ᵥ x < 0 → h y A' = f y (π A'))) ∧
      -- (c), pieces of old walls
      (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' →
        Wl (v y) C (π A) (π A') ∧ ∀ m, Normal (v y) (π A) (π A') m → Normal (v' y) A A' m ∧
          ∀ kf kl kg kg' kh : ℝ, f y (π A') - f y (π A) = kf • m → l y (π A') - l y (π A) = kl • m →
            g y (π A') - g y (π A) = kg • m → g' y A' - g' y A = kg' • m → h y A' - h y A = kh • m →
            kg / 2 ≤ kg' ∧ ∃ t : ℝ, |t| ≤ 1 ∧ (1 - t) / 2 * kf + (1 + t) / 2 * kl - e y * kg ≤ kh) ∧
      -- (c), all other walls
      ∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ m, Normal (v' y) A A' m →
        ∀ kh : ℝ, h y A' - h y A = kh • m → 0 ≤ kh
```

Differences and notes:

- Reader: `step_maximum` SAME.
- `Normal`, `RelSimp` and `Refinement` are in the entry of Step 12.d; `TFan`, `PLf`, `SC`, `Mrk`, `CSi`, `Vl` and `len` are in `Library/CutLemma/Definitions.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_maximum`: Dictionary as at the top; the hypothesis "fan with one table" is `TFan` (with tame facet forms). Of "Σ relatively simplicial" only `CSi v C c` is assumed, which the printed property gives. λ at the rays is `lam`, fixed by `Vl` as the value of l-f. In (b) "all rays of the smallest cone of Σ that contains x are of fixed sign" is used in the weaker form: x is a nonnegative combination of rays of fixed sign of one cell of Σ. The number t may depend on y and on the piece, as printed.

## Step 12.g (prescribed heights)

Printed text:

> Let $C_1,\dots,C_k$, $k\ge1$, be compatible, and let $\lambda_1,\dots,\lambda_k$ separate them. Then there are a relatively simplicial fan with one table and with the marked cells $C_j$, and a strictly convex function $f$ on it with $f>0$ outside $0$ and $f=\lambda_j$ on $C_j$ for all $j$.

Status: proved. Lean: `MarkedFacets.ConeSteps.step_heights`.

In `ConeSteps.lean`:

```lean
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}
def InCone {V : Type} [Fintype V] (x : V → EV n) (p : EV n) : Prop :=
  ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ p = ∑ v, b v • x v
def Separate {J : Type} {U : J → Type} [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) : Prop :=
  ∀ y j p, p ≠ 0 → InCone (q y j) p → 0 < lam j y ⬝ᵥ p ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ p < lam j y ⬝ᵥ p
def RelSimp {W J : Type} [Fintype W] (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) : Prop :=
  ∀ A ∈ C, ∃ j0, (∀ j, ∀ w ∈ A, w ∈ c j → w ∈ c j0) ∧
    (∀ y, ∃ m : EV n, ∀ w ∈ c j0, 0 ≤ m ⬝ᵥ v y w ∧ (m ⬝ᵥ v y w = 0 ↔ w ∈ A)) ∧
    ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → w ∈ A ∧ w ∉ c j0) →
      ∑ w, b w • v y w ∈ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ c j0}) → ∀ w, b w = 0
theorem step_heights (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] [Nonempty J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (compat : Gd F q) (tame : ∀ j, CV F (lam j)) (sep : Separate q lam) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (f : S → Finset W → EV n)
      (c : J → Finset W),
      TFan F v C ∧ Mrk C c ∧ (∀ j, Lst v (c j) fun y => q y j) ∧ RelSimp v C c ∧ PLf F v C f ∧ SC v C f ∧
      (∀ y, ∀ A ∈ C, ∀ p, p ≠ 0 → InS (v y) A p → 0 < f y A ⬝ᵥ p) ∧ ∀ y j, f y (c j) = lam j y
```

Differences and notes:

- Reader: `step_heights` SAME.
- `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_heights`: `k ≥ 1` is `Nonempty J`. `V = R^n` with `2 ≤ n` (the step is used with `d ≥ 4`). `S` is any set and "tame" is any class with `FunCls`; `S` closed semialgebraic with the tame functions is one case. `f = λ_j on C_j` is stated as equality of the linear forms.

## Step 12.h (slabs from frames)

Printed text:

> Let $h>0$ on $D\setminus\{0\}$ and on $D'\setminus\{0\}$. Let $\beta$ and $\beta'$ be the frames of $D$ and $D'$ at vertex flags, and $\beta'=\beta M$. If $M\colon S\to\mathrm{GL}_{d-1}(\mathbb R)$ is null, then $D\sim D'$ for $h$. In particular $D\sim D'$ if $M$ is a positive multiple of $1$, and if $S=\mathbb R^n$ this holds for all $D$ and $D'$.

Status: proved. Lean: `MarkedFacets.SlabSteps.slabs_from_frames`.

In `SlabsFramesRefinements.lean`:

```lean
variable {S V V' : Type} {n : ℕ}
def IsFaceOf (g : V → Fin n → ℝ) (Z : Set V) : Prop := ∃ q : Fin n → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v
structure IsBodyCone (C : Set (S → ℝ)) (L : Set (Set V)) (D : S → V → Fin n → ℝ) : Prop where
  tame : ∀ v a, (fun y => D y v a) ∈ C
  full : ∀ y, Submodule.span ℝ (Set.range (D y)) = ⊤
  pointed : ∅ ∈ L
  rays : ∀ v, {v} ∈ L
  faces : ∀ y Z, Z ∈ L ↔ IsFaceOf (D y) Z
noncomputable def scale (h x : Fin n → ℝ) : Fin n → ℝ := (h ⬝ᵥ x)⁻¹ • x
def IsSlab (C : Set (S → ℝ)) (h : S → Fin n → ℝ) (D : S → V → Fin n → ℝ) (D' : S → V' → Fin n → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (t : S → W → ℝ) (x : S → W → Fin n → ℝ) (K : Set (Set W)) (e : V → W) (e' : V' → W),
    IsBodyCone C K (fun y w => (Fin.cons (t y w) (x y w) : Fin (n + 1) → ℝ)) ∧
    (∀ y w, 0 ≤ t y w ∧ t y w ≤ 1 ∧ h y ⬝ᵥ x y w = 1) ∧
    Function.Injective e ∧ Function.Injective e' ∧
    (∀ y w, t y w = 0 ↔ ∃ v, w = e v) ∧ (∀ y w, t y w = 1 ↔ ∃ v, w = e' v) ∧
    (∀ y v, x y (e v) = scale (h y) (D y v)) ∧ ∀ y v, x y (e' v) = scale (h y) (D' y v)
def IsVertexFlag {d : ℕ} (L : Set (Set V)) (v : Fin d → V) : Prop :=
  ∃ φ : Fin d → Set V, (∀ i, φ i ∈ L) ∧ (∀ i k, i < k → φ i ⊂ φ k) ∧ (∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ) ∧ (∀ i, v i ∈ φ i) ∧
    ∀ i k : Fin d, (i : ℕ) + 1 = k → v k ∉ φ i
noncomputable def frame {m : ℕ} (h : S → Fin (m + 1) → ℝ) (D : S → V → Fin (m + 1) → ℝ) (v : Fin (m + 1) → V) (y : S) (j : Fin m) : Fin (m + 1) → ℝ :=
  scale (h y) (D y (v j.succ)) - scale (h y) (D y (v 0))
def IsNull {m : ℕ} (G : Set (I × S → ℝ)) (M : S → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ (K : Matrix (Fin m) (Fin m) ℝ) (H : I × S → Matrix (Fin m) (Fin m) ℝ), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y
variable {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {m : ℕ}
theorem slabs_from_frames (hS : SAlg S) (ne : S.Nonempty) (hm : 2 ≤ m) {L : Set (Set V)} {L' : Set (Set V')} {D : S → V → Fin (m + 1) → ℝ} {D' : S → V' → Fin (m + 1) → ℝ} (B : IsBodyCone (CsF S) L D) (B' : IsBodyCone (CsF S) L' D')
    {h : S → Fin (m + 1) → ℝ} (hh : ∀ a, (fun y => h y a) ∈ CsF S) (h0 : ∀ y v, 0 < h y ⬝ᵥ D y v) (h0' : ∀ y v, 0 < h y ⬝ᵥ D' y v) :
    (∀ (v : Fin (m + 1) → V) (v' : Fin (m + 1) → V') (M : S → Matrix (Fin m) (Fin m) ℝ), IsVertexFlag L v → IsVertexFlag L' v' → (∀ y j, frame h D' v' y j = ∑ i, M y i j • frame h D v y i) →
      (IsNull (CsG S) M → IsSlab (CsF S) h D D') ∧ ((∀ y, ∃ α : ℝ, 0 < α ∧ M y = α • (1 : Matrix (Fin m) (Fin m) ℝ)) → IsSlab (CsF S) h D D')) ∧
    (S = Set.univ → IsSlab (CsF S) h D D')
```

Differences and notes:

- Reader: `slabs_from_frames` SAME.
- The theorem `frame_matrix` of the same file says that the matrix `M` exists, is unique, and is tame and invertible. It is not a clause of the step, and `CLAIMS.tsv` does not list it.
- `slabs_from_frames`: The three sentences are the three conclusions. `h > 0` on the cones without `0` is `h > 0` on the generators. In the second conclusion the factor `α` may depend on `y`. The third conclusion has no flag and no matrix: it is for all body cones `D` and `D'` on which `h` is positive. Wider than the print: `d ≥ 3` (print: `d ≥ 4`), and `S` is any non-empty semialgebraic set (print: also closed). `M` is a map to all matrices; it has invertible values by `frame_matrix`. Difference in the proof: the paper shows that the matrix `A` of a slab from `D` to a simplex is null; here the simplex is that of the flag, so no such matrix occurs.

## Step 12.i (slabs from refinements)

Printed text:

> Let $\Sigma_1$ be a refinement of a fan $\Sigma$ with one table in $V^*$, let $p$ and $p'$ be strictly convex functions on $\Sigma$ and on $\Sigma_1$, and let $r$ be a common ray, with one name for all $y$ in each of the two fans, given by a tame form $r$ on $V$ with $p(r)>0$ and $p'(r)>0$. The forms of $p$ on the cells of $\Sigma$ are vectors $p_G\in V$. Let $D$ be the cone over the $p_G$ with $r\in G\in\Sigma$, and $D'$ the cone over the $p'_G$ with $r\in G\in\Sigma_1$. Then $D$ and $D'$ are body cones, and $D\sim D'$ for the form $r$.

Status: proved. Lean: `MarkedFacets.SlabSteps.slabs_from_refinements`.

In `SlabsFramesRefinements.lean`:

```lean
variable {S V V' : Type} {n : ℕ}
def InCone {W : Type} [Fintype W] (v : W → Fin n → ℝ) (A : Finset W) (x : Fin n → ℝ) : Prop := ∃ b : W → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ w, b w ≠ 0 → w ∈ A) ∧ x = ∑ w, b w • v w
structure IsFan {W : Type} [Fintype W] [DecidableEq W] (C : Set (S → ℝ)) (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) : Prop where
  cell : ∀ A ∈ Kf, ∃ L, IsBodyCone C L fun y (w : {w // w ∈ A}) => v y w.1
  cover : ∀ y x, ∃ A ∈ Kf, InCone (v y) A x
  face : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, IsFaceOf (fun w : {w // w ∈ A} => v y w.1) {w | w.1 ∈ A'}
  meet : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, ∀ x, InCone (v y) A x → InCone (v y) A' x → InCone (v y) (A ∩ A') x
structure IsStrictlyConvex {W : Type} [Fintype W] [DecidableEq W] (C : Set (S → ℝ)) (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) (p : S → Finset W → Fin n → ℝ) : Prop where
  tame : ∀ A ∈ Kf, ∀ a, (fun y => p y A a) ∈ C
  agree : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, ∀ w ∈ A, w ∈ A' → p y A ⬝ᵥ v y w = p y A' ⬝ᵥ v y w
  bend : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, A ≠ A' → finrank ℝ (Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'})) + 1 = n → ∀ w ∈ A', w ∉ A → 0 < (p y A' - p y A) ⬝ᵥ v y w
def IsRefinement {W W' : Type} [Fintype W] (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) (v' : S → W' → Fin n → ℝ) (K₁ : Finset (Finset W')) : Prop :=
  ∀ A' ∈ K₁, ∃ A ∈ Kf, ∀ y, ∀ w' ∈ A', InCone (v y) A (v' y w')
variable {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} {n : ℕ} {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
theorem slabs_from_refinements (hS : SAlg S) (ne : S.Nonempty) (hn : 2 ≤ n) {v : S → W → Fin n → ℝ} {K : Finset (Finset W)} {v' : S → W' → Fin n → ℝ} {K₁ : Finset (Finset W')} (T : IsFan (CsF S) v K) (T' : IsFan (CsF S) v' K₁)
    (R : IsRefinement v K v' K₁) {p : S → Finset W → Fin n → ℝ} {p' : S → Finset W' → Fin n → ℝ} (P : IsStrictlyConvex (CsF S) v K p) (P' : IsStrictlyConvex (CsF S) v' K₁ p')
    {r : S → Fin n → ℝ} (hr : ∀ a, (fun y => r y a) ∈ CsF S) {b : W} {b' : W'} (hb : ∃ G ∈ K, b ∈ G) (hb' : ∃ G ∈ K₁, b' ∈ G) (rb : ∀ y, ∃ a : ℝ, 0 < a ∧ r y = a • v y b) (rb' : ∀ y, ∃ a : ℝ, 0 < a ∧ r y = a • v' y b')
    (pr : ∀ y, ∀ G ∈ K, b ∈ G → 0 < p y G ⬝ᵥ r y) (pr' : ∀ y, ∀ G ∈ K₁, b' ∈ G → 0 < p' y G ⬝ᵥ r y) :
    (∃ L, IsBodyCone (CsF S) L fun y (G : {G // G ∈ K ∧ b ∈ G}) => p y G.1) ∧ (∃ L, IsBodyCone (CsF S) L fun y (G : {G // G ∈ K₁ ∧ b' ∈ G}) => p' y G.1) ∧
      IsSlab (CsF S) r (fun y (G : {G // G ∈ K ∧ b ∈ G}) => p y G.1) fun y (G : {G // G ∈ K₁ ∧ b' ∈ G}) => p' y G.1
```

Differences and notes:

- Reader: `slabs_from_refinements` SAME.
- `IsBodyCone` and `IsSlab` are in the entry of Step 12.h.
- `slabs_from_refinements`: All conclusions of the print are here; `p_G` for `r ∈ G` are the generators of `D`, each on its own extreme ray. `b` and `b'` name the ray `r` in the two fans. `p(r) > 0` is stated for the form of each cell that contains the ray; these forms have one value there. There is no normalization in the hypotheses. Weaker hypothesis than in the print: `IsRefinement` asks only that each new cell lies in an old cell whose name does not depend on `y`; the print asks for the smallest old cone of each new cone. For a cell the smallest old cone is a cell, so the printed notion implies this one. Wider than the print: every dimension `n ≥ 2` (print: `n = d ≥ 4`), and `S` is any non-empty semialgebraic set (print: also closed). Difference in the proof: the paper lists the faces of the convex hull of the two ends; here the forms of the facets are written down.

## Step 12.j (enlargement)

Printed text:

> Let $C_1,\dots,C_k$ be compatible, and let $\lambda_1,\dots,\lambda_k$ separate them. Fix an index $i$ and tame vectors $w_1,\dots,w_r$ with $\lambda_i(w_a)>0$ and $\lambda_i(w_a)>\lambda_j(w_a)$ for all $a$ and all $j\ne i$. Let finitely many tame forms $\mu$ and tame vectors $x$ be given. Then there are compatible body cones $C'_1,\dots,C'_k$ such that
>
> (a) $C_j\sim C'_j$ for the form $\lambda_j$, for each $j$;
>
> (b) if one of the given forms $\mu$ is positive on $C_j\setminus\{0\}$, and for $j=i$ also at all $w_a$, then $\mu>0$ on $C'_j\setminus\{0\}$; and $\lambda_1,\dots,\lambda_k$ separate the $C'_j$;
>
> (c) if one of the given vectors $x$ is an interior point of $C_j$, $j\ne i$, then it is an interior point of $C'_j$;
>
> (d) if one of the given vectors $x$ is a combination of all generators of $C_i$ and of $w_1,\dots,w_r$ with positive tame coefficients, then it is an interior point of $C'_i$.

Status: proved. Lean: `MarkedFacets.ConeSteps.step_enlargement`.

In `ConeSteps.lean`:

```lean
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}
theorem step_enlargement (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (compat : Gd F q) (tame : ∀ j, CV F (lam j)) (sep : Separate q lam)
    (i0 : J) {R : Type} [Fintype R] (w : S → R → EV n) (wt : ∀ r, CV F fun y => w y r)
    (wpos : ∀ y r, 0 < lam i0 y ⬝ᵥ w y r ∧ ∀ j, j ≠ i0 → lam j y ⬝ᵥ w y r < lam i0 y ⬝ᵥ w y r)
    {M : Type} [Fintype M] (μ : M → S → EV n) (μt : ∀ a, CV F (μ a))
    {B : Type} [Fintype B] (x : B → S → EV n) (xt : ∀ b, CV F (x b)) :
    ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV n), Gd F q' ∧
      (∀ j, Slab F (lam j) (fun y => q y j) (fun y => q' y j) ∧
        (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < lam j y ⬝ᵥ p) ∧ (∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < lam j y ⬝ᵥ p)) ∧
      (∀ a j, (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < μ a y ⬝ᵥ p) → (j = i0 → ∀ y r, 0 < μ a y ⬝ᵥ w y r) →
        ∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < μ a y ⬝ᵥ p) ∧
      Separate q' lam ∧
      (∀ b j, j ≠ i0 → (∀ y, Ins (q y j) (x b y)) → ∀ y, Ins (q' y j) (x b y)) ∧
      ∀ b, (∃ (β : S → U i0 → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧
          (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ ∀ y, x b y = ∑ u, β y u • q y i0 u + ∑ r, γ y r • w y r) →
        ∀ y, Ins (q' y i0) (x b y)
```

Differences and notes:

- Reader: `step_enlargement` SAME.
- `InCone` and `Separate` are in the entry of Step 12.g; `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_enlargement`: `i` is `i0`, the `w_a` are `w r` (`r : R`), the forms are `μ a` (`a : M`), the vectors are `x b` (`b : B`). `V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with `FunCls`. "interior point" is `Ins`. "`C_j ~ C'_j` for `λ_j`" is `Slab` with `λ_j` positive on both cones outside 0. The body cone property of `C'_j` is part of `Gd F q'`.

## Step 12.k (a body cone in a cell)

Printed text:

> Let $C$ be a cell of a fan with one table that has a strictly convex function, let $C^*$ be a body cone with $C^*\setminus\{0\}$ in the interior of $C$, and let $C\sim C^*$ for a form $h$. Then there is a fan with one table and with a strictly convex function that has $C^*$ as a cell and also each cell of the given fan other than $C$. So if $C_1,\dots,C_k$ are compatible, $C_j^*\setminus\{0\}$ is in the interior of $C_j$ and $C_j\sim C_j^*$ for all $j$, then $C_1^*,\dots,C_k^*$ are compatible.

Status: proved. Lean: `MarkedFacets.ConeSteps.step_cone_in_cell`, `MarkedFacets.ConeSteps.step_cones_in_cells`.

In `ConeSteps.lean`:

```lean
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}
theorem step_cone_in_cell (hn : 2 ≤ n) (hF : FunCls F) {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n}
    {C : Finset (Finset W)} {g : S → Finset W → EV n} (T : TFan F v C) (Pl : PLf F v C g) (X : SC v C g)
    {A0 : Finset W} (hA : A0 ∈ C) {V' : Type} [Fintype V'] {x' : S → V' → EV n} (body : OneT F x')
    (inside : ∀ y p, p ≠ 0 → InCone (x' y) p → Ins (fun w : {w // w ∈ A0} => v y w.1) p)
    (h : S → EV n) (ht : CV F h) (hC : ∀ y p, p ≠ 0 → InS (v y) A0 p → 0 < h y ⬝ᵥ p)
    (hC' : ∀ y p, p ≠ 0 → InCone (x' y) p → 0 < h y ⬝ᵥ p)
    (sim : Slab F h (fun y (w : {w // w ∈ A0}) => v y w.1) x') :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (g' : S → Finset W' → EV n) (ι : W → W') (A1 : Finset W'),
      TFan F v' C' ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ Function.Injective ι ∧ (∀ y w, v' y (ι w) = v y w) ∧
      (∀ A ∈ C, A ≠ A0 → A.image ι ∈ C') ∧ A1 ∈ C' ∧ (∀ w, ι w ∉ A1) ∧ Lst v' A1 x'
theorem step_cones_in_cells (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)]
    [∀ j, Fintype (U' j)] (q : S → ∀ j, U j → EV n) (q' : S → ∀ j, U' j → EV n) (compat : Gd F q)
    (body : ∀ j, OneT F fun y => q' y j)
    (inside : ∀ y j p, p ≠ 0 → InCone (q' y j) p → Ins (q y j) p)
    (sim : ∀ j, ∃ h : S → EV n, CV F h ∧ (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < h y ⬝ᵥ p) ∧
      (∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < h y ⬝ᵥ p) ∧ Slab F h (fun y => q y j) fun y => q' y j) :
    Gd F q'
```

Differences and notes:

- Reader: `step_cone_in_cell` (one cone, the second sentence) and `step_cones_in_cells` (several cones, the last sentence) are WEAKER, each alone; together they have every clause.
- `TFan`, `PLf`, `SC`, `Mrk`, `CSi`, `Vl` and `len` are in `Library/CutLemma/Definitions.lean`; `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_cone_in_cell`: `C` is the cell `A0`, `C^*` is the cone over `x'`. `V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with `FunCls`. "interior of `C`" is `Ins`. "`C~C^*` for a form `h`" is: `h` tame, positive on `C\{0}` and `C^*\{0}`, and a `Slab`. "has the cell" means: the old rays are renamed by an injective `ι` and keep their vectors, each cell `A ≠ A0` is `A.image ι`, and a cell `A1` without old rays is listed by `x'`.
- `step_cones_in_cells`: `C_j`, `C_j^*` are the cones over `q j`, `q' j`; `C_j^*` are body cones (`body`, "body cones" in the print). The form `h` of "~" may depend on `j`. `V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with `FunCls`.

## Step 12.l (the same forms)

Printed text:

> Let $C_1,\dots,C_k$ be compatible over $\mathbb R^n$, let $C^*_1,\dots,C_k^*$ be body cones, and let the same forms $\lambda_1,\dots,\lambda_k$ separate the $C_j$ and separate the $C^*_j$. Then $C_1^*,\dots,C_k^*$ are compatible.

Status: proved. Lean: `MarkedFacets.SystemSteps.step_12l`.

In `SystemSteps.lean`:

```lean
theorem step_12l {s : Type} [Fintype s] {n : ℕ} (hn : 3 ≤ n) [NeZero n] {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (U' j)]
    {q : Rn s → ∀ j, U j → EV n} {q' : Rn s → ∀ j, U' j → EV n} {lam : J → Rn s → EV n}
    (compat : Gd (Cu s) q) (body : ∀ j, OneT (Cu s) fun y => q' y j) (tame : ∀ j, CV (Cu s) (lam j))
    (sep : ∀ y, PT4.Cb.Pp (q y) fun j => lam j y) (sep' : ∀ y, PT4.Cb.Pp (q' y) fun j => lam j y) : Gd (Cu s) q'
```

Differences and notes:

- Reader: `step_12l` SAME.
- `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `pp_iff_on_cones` says that `Pp`, the condition at the generators, is the printed condition on the cones outside 0.
- `step_12l`: Differences from the print: the dimension of V is any n >= 3 (the print of this section has d >= 4, so all printed cases are covered); R^n of the base is R^s for a finite type s; the k cones are indexed by a finite type J; "separate" is `Pp` (see `pp_iff_on_cones`).

## Step 12.m (moving a small cone)

Printed text:

> Let $C_1,\dots,C_k$ be marked cells of a fan with one table over $\mathbb R^n$ with a strictly convex function $g$, and let some forms $\lambda_1,\dots,\lambda_k$ separate them. Let $z,z'\colon\mathbb R^n\to V\setminus\{0\}$ be tame, never in a $C_j$, and suppose that for each $y$ some cell contains both $z(y)$ and $z'(y)$. If $\mathcal C$ admits $z$, then it admits $z'$.
>
> There is a tame $Q\colon\mathbb R^n\to SO(d)$ with $Qe_1=z/|z|$. [...] For a tame $\eta>0$ let $D_\eta(z)$ be the cone over the $d$ vectors $z+\eta|z|Qa_u$, $0\le u\le d-1$. Their sum is $dz$ [...]. So $D_\eta(z)$ is a body cone with $z$ in its interior. [...] We say that $\mathcal C$ *admits* $z$ if $C_1,\dots,C_k,D_\eta(z)$ are compatible for some $\eta$. By Step 12.k they are then compatible for each smaller $\eta$. [The text before the step.]

Status: proved. Lean: `MarkedFacets.SmallConeSteps.moving_a_small_cone`, `MarkedFacets.SmallConeSteps.exists_rot`, `MarkedFacets.SmallConeSteps.dcone_sum`, `MarkedFacets.SmallConeSteps.dcone_oneT`, `MarkedFacets.SmallConeSteps.dcone_ins`, `MarkedFacets.SmallConeSteps.admits_iff`, `MarkedFacets.SmallConeSteps.admits_smaller`.

In `SmallConeSteps.lean`:

```lean
variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} [NeZero n]
structure Rot (F : Set (S → ℝ)) (w : S → EV n) (Q : S → Matrix (Fin n) (Fin n) ℝ) : Prop where
  cl : ∀ i j, (fun y => Q y i j) ∈ F
  so : ∀ y, Q y ∈ specialOrthogonalGroup (Fin n) ℝ
  ax : ∀ y, Q y *ᵥ Pi.single 0 1 = w y
variable {n : ℕ} [NeZero n] {s : Type} [Fintype s]
noncomputable def unit (z : Rn s → EV n) (y : Rn s) : EV n := (len (z y))⁻¹ • z y
noncomputable def av (u : Fin n) : EV n := if u = 0 then -∑ w ∈ univ.erase 0, Pi.single w 1 else Pi.single u 1
noncomputable def Dcone (Q : Rn s → Matrix (Fin n) (Fin n) ℝ) (η : Rn s → ℝ) (z : Rn s → EV n) (y : Rn s) (u : Fin n) : EV n :=
  z y + (η y * len (z y)) • (Q y *ᵥ av u)
def InCone {U : Type} [Fintype U] (q : U → EV n) (x : EV n) : Prop := ∃ b : U → ℝ, (∀ u, 0 ≤ b u) ∧ x = ∑ u, b u • q u
variable {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
def Separate (a : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n) : Prop :=
  ∀ y j x, InCone (a y j) x → x ≠ 0 → 0 < lam j y ⬝ᵥ x ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ x < lam j y ⬝ᵥ x
def Admits (a : Rn s → ∀ j, U j → EV n) (z : Rn s → EV n) : Prop :=
  ∃ Q η, Rot (Cu s) (unit z) Q ∧ η ∈ Cu s ∧ (∀ y, 0 < η y) ∧ Gd (Cu s) fun y => qo (a y) (Dcone Q η z y)
variable {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)} {g : Rn s → Finset W → EV n} {c : J → Finset W} {a : Rn s → ∀ j, U j → EV n}
theorem moving_a_small_cone (hn : 3 ≤ n) (T : TFan (Cu s) v C) (Pg : PLf (Cu s) v C g) (Sg : SC v C g) (M : Mrk C c) (L : ∀ j, Lst v (c j) fun y => a y j)
    {lam : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (lam j)) (P : Separate a lam)
    {z z' : Rn s → EV n} (hz : CV (Cu s) z) (hz' : CV (Cu s) z') (z0 : ∀ y, z y ≠ 0) (z0' : ∀ y, z' y ≠ 0) (zn : ∀ y j, ¬ InCone (a y j) (z y)) (zn' : ∀ y j, ¬ InCone (a y j) (z' y))
    (H : ∀ y, ∃ A ∈ C, InS (v y) A (z y) ∧ InS (v y) A (z' y)) (G : Admits a z) : Admits a z'
theorem exists_rot (hn : 2 ≤ n) {z : Rn s → EV n} (zr : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) : ∃ Q, Rot (Cu s) (unit z) Q
variable {z : Rn s → EV n} {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} {η : Rn s → ℝ}
theorem dcone_sum (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (y : Rn s) : ∑ u, Dcone Q η z y u = (n : ℝ) • z y
theorem dcone_oneT (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (hη : η ∈ Cu s) (η0 : ∀ y, 0 < η y) : OneT (Cu s) (Dcone Q η z)
theorem dcone_ins (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (hη : η ∈ Cu s) (η0 : ∀ y, 0 < η y) (y : Rn s) : Ins (Dcone Q η z y) (z y)
variable {a : Rn s → ∀ j, U j → EV n} {z : Rn s → EV n}
theorem admits_iff (hn : 3 ≤ n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) :
    Admits a z ↔ ∀ Q, Rot (Cu s) (unit z) Q → ∃ η ∈ Cu s, (∀ y, 0 < η y) ∧ Gd (Cu s) fun y => qo (a y) (Dcone Q η z y)
theorem admits_smaller (hn : 3 ≤ n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} (R : Rot (Cu s) (unit z) Q) {η η' : Rn s → ℝ} (hη : η ∈ Cu s) (hη' : η' ∈ Cu s) (η0 : ∀ y, 0 < η' y) (h : ∀ y, η' y < η y)
    (G : Gd (Cu s) fun y => qo (a y) (Dcone Q η z y)) : Gd (Cu s) fun y => qo (a y) (Dcone Q η' z y)
```

Differences and notes:

- Reader: `exists_rot`, `dcone_oneT`, `dcone_ins` SAME; `dcone_sum`, `admits_iff` STRONGER. `moving_a_small_cone` and `admits_smaller`: the reader found one difference, the hypothesis `3 ≤ n` for the dimension `n` of `V`, and called them SAME if the section assumes `d ≥ 3`. Section 12 begins with "In this section $d\ge4$ is arbitrary", so they are SAME.
- `Cu s` is the class of the tame functions on `Rn s`, the space `ℝ^n` with a finite set `s` of names of the coordinates. `Gd` ("compatible"), `TFan`, `PLf`, `SC`, `Mrk`, `Lst`, `OneT` and `Ins` are in `Library/MarkedFacetsExact/Statements.lean`. `qo a D` is the list `a` with one more cone `D`.
- `Separate` is the printed condition on `C_j ∖ {0}`. The index set of the cones is a finite type; `k = 0` is allowed.
- `admits_iff` is not a printed sentence. It shows that "admits" does not depend on the choice of `Q`, which the paper does not say.
- The text also says that finitely many tame forms that are positive at $z$ are positive on $D_\eta(z)\setminus\{0\}$ for small $\eta$, and that $D_{\eta'}(z)$ is inside $D_\eta(z)$ for $\eta'<\eta$. These are steps of the proofs in Lean (`SmallConeSteps.lean`) and have no claim here.

## Step 12.n (small cones everywhere)

Printed text:

> Let $\mathcal C=(C_1,\dots,C_k)$ be compatible over $\mathbb R^n$ and separated by some forms, and let $z\colon\mathbb R^n\to V\setminus\{0\}$ be tame and never in a $C_j$. Then $\mathcal C$ admits $z$.

Status: proved. Lean: `MarkedFacets.SmallConeSteps.small_cones_everywhere`.

In `SmallConeSteps.lean`:

```lean
variable {n : ℕ} [NeZero n] {s : Type} [Fintype s]
variable {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
variable {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)} {g : Rn s → Finset W → EV n} {c : J → Finset W} {a : Rn s → ∀ j, U j → EV n}
theorem small_cones_everywhere (hn : 3 ≤ n) {a : Rn s → ∀ j, U j → EV n} (G : Gd (Cu s) a) {lam : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (lam j)) (P : Separate a lam)
    {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (zn : ∀ y j, ¬ InCone (a y j) (z y)) : Admits a z
```

The definitions are at Step 12.m.

Differences and notes:

- Reader: `small_cones_everywhere`: one difference, the hypothesis `3 ≤ n` for the dimension of `V`, as at Step 12.m. Section 12 assumes `d ≥ 4`, so it is SAME.
- `R^n` of the print is `Rn s`; the index set of the cones is a finite type, and `k = 0` is allowed.

## Step 12.o (every system over $\mathbb R^n$)

Printed text:

> Let $C_1,\dots,C_k$ be body cones over $\mathbb R^n$ that are separated by some forms $\lambda_1,\dots,\lambda_k$. Then they are compatible.

Status: proved. Lean: `MarkedFacets.SystemSteps.step_12o`.

In `SystemSteps.lean`:

```lean
theorem step_12o {s : Type} [Fintype s] {n : ℕ} (hn : 3 ≤ n) {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n)
    (body : ∀ j, OneT (Cu s) fun y => q y j) (tame : ∀ j, CV (Cu s) (lam j)) (sep : ∀ y, PT4.Cb.Pp (q y) fun j => lam j y) : Gd (Cu s) q
```

Differences and notes:

- Reader: `step_12o` SAME.
- `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_12o`: Differences from the print: any dimension n >= 3 (print: d >= 4); base R^s, s a finite type; index type J finite; "separated" is `Pp` (see `pp_iff_on_cones`).

## Step 12.p (the given facets)

Printed text:

> If $\Omega=(A_1,\dots,A_m)$ is null, then $C_1,\dots,C_m$ are compatible over $S$.

Status: proved. Lean: `MarkedFacets.SystemSteps.step_12p`.

In `SystemSteps.lean`:

```lean
theorem step_12p {D : ℕ} (hD : 2 ≤ D) {s : Type} [Fintype s] (S : Set (s → ℝ)) (ne : S.Nonempty) (cl : IsClosed S) (dS : PT4.Jc.Dn fun y => y ∈ S)
    {J : Type} [Fintype J] (j0 : J) (V Φ : J → Type) [∀ j, Fintype (V j)] [∀ j, Fintype (Φ j)]
    (q : S → ∀ j, V j → EV (D + 1)) (m : S → ∀ j, Φ j → EV (D + 1)) (Z : ∀ j, Φ j → V j → Prop) (lam : J → S → EV (D + 1))
    (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (J2 : 2 ≤ Fintype.card J) (Q : JFD (PT4.Jc.CD S) (PT4.Jc.CDT S) j0 q m Z lam A) :
    Gd (PT4.Jc.CD S) q
```

Differences and notes:

- Reader: `step_12p` SAME. The condition that `Ω` is null is the field `null` of `JFD`.
- `JFD` is in `Library/MarkedFacesEveryDim/FanStatements.lean` and `NullWD` in `Library/MarkedFacesEveryDim/Definitions.lean`; `Pp`, `Ins`, `Lst`, `Gd` and `OneT` are in `Library/MarkedFacetsExact/Statements.lean`, and `Slab` is in `Library/TwoFacetsJoint/Slabs.lean`; the first comment of the file has a dictionary from the printed words to these names.
- `step_12p`: `JFD (PT4.Jc.CD S) (PT4.Jc.CDT S) j0 q m Z lam A` is the list of the printed data: body cones with one table (`fam`), tame forms (`lc`), the values 1 and < 1 (`one`, `lt`), vertex flag and frame (`cor`: columns v_k - v_0), mean (`mean`), Omega null (`null`: `NullWD`, with A_{j0} = 1 along the homotopy, the printed condition B_1 = 1). "semialgebraic" is `PT4.Jc.Dn` (real algebraic coefficients, as the tame maps of the print). Differences from the print: d = D + 1 >= 3 (print: d >= 4); m >= 2 is the hypothesis `2 <= card J` (the print has m >= 2).

## Example 12.1 (a triangle and a tetrahedron)

Printed text:

> Let $d=4$ and $S=\{t\in\mathbb R:\ t^2>0\}$. Write $u_1,u_2,u_3,x_1,x_2$ for the unit vectors of $\mathbb R^5$. Let $F_1$ be the triangle with the vectors $u_1,u_2,u_3$, and let $F_{2,t}$ be the tetrahedron with the vectors
>
> $$x_1,\qquad x_2,\qquad x_3=u_1+u_2-2u_3+x_1+t\,x_2,\qquad x_4=u_1-2u_2+u_3+t\,x_1+2t^2x_2 .$$
>
> *This is a regular family of systems on $S$. It is realized, but not without a model, that is, not with $S'=S$ and $\theta=\mathrm{id}$ in the definition of "realized".*
>
> *It is realized.* The set $S'=\{(t,s)\in\mathbb R^2:\ s^2=t^2,\ s>0\}$ is basic, and with $\theta(t,s)=t$ it is a model of $S$. On $S'$ we have $s=|t|$. We show that the pull-back of the family to $S'$ is contractible; at the point $(t,s)$ it has the same vectors as the given family at $t$.
>
> [...] The constant is the same on both components of $S'$. So the pull-back to $S'$ is contractible, and by Theorem I the family on $S$ is realized.

Status: proved. Lean: `MarkedFacets.Marked.FacesEveryDimension.model_needed`, `MarkedFacets.Marked.FacesEveryDimension.not_without_model`, `MarkedFacets.Marked.FacesEveryDimension.contractible_both`.

In `ModelNeeded.lean`:

```lean
def IsRealizedWithoutModel {ν J : Type} {V : J → Type} (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v
def dims (j : Fin 2) : ℕ := j.1 + 2
def triangleAndTetrahedron (t : ℝ) : ∀ j : Fin 2, Fin (dims j + 1) → Fin 5 → ℝ
  | 0 => (![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]] : Fin 3 → Fin 5 → ℝ)
  | 1 => (![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![1, 1, -2, 1, t], ![1, -2, 1, t, 2 * t ^ 2]] : Fin 4 → Fin 5 → ℝ)
def nonzero : Set (Unit → ℝ) := {y | 0 < y () ^ 2}
noncomputable abbrev modE : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2}
noncomputable abbrev modH : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 1}
noncomputable def theta : Basic modE modH ≃ₜ nonzero where
  toFun z := ⟨fun _ => z.1 0, _⟩ -- the proofs are left out
theorem model_needed : IsBasic nonzero ∧ nonzero.Nonempty ∧ IsRegularFamilyOfFaces 4 dims (fun _ => Set.univ) (fun y : nonzero => triangleAndTetrahedron (y.1 ())) ∧
    IsRealized 4 dims (fun y : nonzero => triangleAndTetrahedron (y.1 ())) ∧ ¬ IsRealizedWithoutModel 4 dims fun y : nonzero => triangleAndTetrahedron (y.1 ())
theorem not_without_model : ¬ IsRealizedWithoutModel 4 dims fun (y : nonzero) => triangleAndTetrahedron (y.1 ())
theorem contractible_both : IsContractible 4 dims (fun _ => Set.univ) fun z : Basic modE modH => triangleAndTetrahedron (z.1 0)
```

Differences and notes:

- Reader: `model_needed` SAME. `not_without_model` SAME for the part "not without a model".
- `contractible_both` is a statement over the model `{(t,s) : s^2 = t^2, s > 0}` of `S`, and not over `S` itself: the pull-back of the family is contractible, with one constant `K` for all points, so with the same constant on both components. The paper prints it over this model too. The reader compared it with a statement over `S` itself, and gave DIFFERENT for this reason; no second reader has compared the present sentence with the theorem.
- `IsRealizedWithoutModel` is the word "realized" with `S' = S` and `θ = id`.
- `S` is a set of functions on a one-point set, that is, of real numbers `t = y ()`. The coordinates of `ℝ^5` are in the order `u_1, u_2, u_3, x_1, x_2`. The face lists are the sets of all subsets, as for simplices.
- The part "not without a model" follows the printed proof; its last step is an argument on the degree of the denominator in place of the limit at 0.

## Step A.a (a normal form of a basic set)

Printed text:

> Let $S$ be a basic set and let $f_1,\dots,f_s$ be regular functions on $S$ with values in $(0,1)$. There are finitely many *names* $1,\dots,n_0$, finitely many equations of the forms
>
> $$\tag{A.1}
> x_i+x_j=x_l+g\quad(g\in\{0,1\}),\qquad 2(x_j+3)=(x_i+2)^2,$$
>
> and a bijection $y\mapsto x(y)$ from $S$ to the set of all solutions $x\in(0,1)^{n_0}$, regular in both directions, such that each $f_l(y)$ is one of the coordinates $x_i(y)$, and such that $|x_i-\frac23|<\frac1{1000}$ in each equation of the second form, for each solution.

Status: proved. Lean: `MarkedFacets.st_basic`.

Formal text:

```lean
theorem st_basic {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ)
    (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → Fin n → ℝ) (Y : (Fin n → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (Solutions L Q) ∧ Set.InvOn Y X (Basic E H) (Solutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (Solutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y i) ∧
      ∀ x ∈ Solutions L Q, ∀ r ∈ Q, |x r.1 - 2 / 3| < 1 / 1000
```

Differences and notes:

- No difference in content.
- Reader, against the printed text: `st_basic` SAME. The second proof `BasicNormalForm.st_basic` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.BasicNormalForm.st_basic` in `ShortProofs/BasicNormalForm.lean`, with the same statement. It follows the printed proof.

## Step A.b (non-negative forms are points)

Printed text:

> A form $\psi\ne0$ on $\mathcal P_r$ that is non-negative at all sides and at all $s_i$ and $1-s_i$ is $\lambda\mathrm{ev}_q$ with $\lambda>0$ and $q\in A\times B\times[0,1]^r$.

Status: proved. Lean: `MarkedFacets.st_points`.

Formal text:

```lean
variable {n m : ℕ}
variable {r : ℕ}
theorem st_points (hn : 3 ≤ n) (hm : 3 ≤ m) {x : Fin n → ℝ} {z : Fin m → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (ψ : (Pt r →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ) (h0 : ψ ≠ 0) (hA : ∀ t, 0 ≤ ψ (lift r (colSide x t))) (hB : ∀ c, 0 ≤ ψ (lift r (rowSide z c)))
    (hs : ∀ i, 0 ≤ ψ (sco i)) (hs' : ∀ i, 0 ≤ ψ (AffineMap.const ℝ (Pt r) (1 : ℝ) - sco i)) :
    ∃ l : ℝ, 0 < l ∧ ∃ q : Pt r, q.1.1 ∈ poly x ∧ q.1.2 ∈ poly z ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧ ∀ w, ψ w = l * w q
```

Differences and notes:

- No difference in content.
- Reader, against the printed text: `st_points` SAME.

## Step A.c (polytopes from functions)

Printed text:

> Let $\mathcal L\subset\mathcal P_r$ be a finite set that spans $\mathcal P_r$. A *vertex form* of $\mathcal L$ is a form $\psi\ne0$ that is non-negative on $\mathcal L$ and whose zeros in $\mathcal L$ have rank $d$. Suppose that some form is positive on $\mathcal L$, that no two elements of $\mathcal L$ are proportional, and that for each $a\in\mathcal L$ the common zeros of all vertex forms $\psi$ with $\psi(a)=0$ are the multiples of $a$. Then $\mathcal L$ is the list of the vertex vectors of a $d$-polytope cone, and its facets are given by the vertex forms.

Status: proved. Lean: `MarkedFacets.st_polar`.

Formal text:

```lean
variable {n m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem st_polar {d : ℕ} [FiniteDimensional ℝ E] (hd : finrank ℝ E = d + 1) (L : Finset E) (span : Submodule.span ℝ (L : Set E) = ⊤)
    (pos : ∃ ψ : Dual ℝ E, ∀ a ∈ L, 0 < ψ a) (prop : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a)
    (zer : ∀ a ∈ L, ∀ y : E, (∀ ψ, IsVertexForm d L ψ → ψ a = 0 → ψ y = 0) ↔ ∃ k : ℝ, y = k • a) :
    (∃ ψ : Dual ℝ E, ∀ y ∈ coneOf L, y ≠ 0 → 0 < ψ y) ∧ (interior (coneOf L)).Nonempty ∧
    (∀ a ∈ L, IsExtremeRay (coneOf L) a) ∧ (∀ y, IsExtremeRay (coneOf L) y → ∃ a ∈ L, ∃ s : ℝ, 0 < s ∧ y = s • a) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a) ∧
    ∀ F : Set E, IsFacet d (coneOf L) F ↔ ∃ ψ, IsVertexForm d L ψ ∧ F = {y | y ∈ coneOf L ∧ ψ y = 0}
```

Differences and notes:

- Holds in each real normed space of dimension `d + 1`.
- Reader, against the printed text: `st_polar` SAME.

## Step A.d (rank)

Printed text:

> Let $\phi\in\mathcal P$ be a cap that is $0$ at the cells $\{x_1,x_2\}\times\{z_1,z_2\}$, $x_1\ne x_2$, $z_1\ne z_2$, and at one more cell $(x_3,z_3)$. Then each element of $\mathcal P$ that is $0$ at these five cells is a multiple of $\phi$.

Status: proved. Lean: `MarkedFacets.st_rank`.

Formal text:

```lean
variable {n m : ℕ}
theorem st_rank {φ ψ : E4 →ᵃ[ℝ] ℝ} (hφ : IsCap φ) {x1 x2 x3 z1 z2 z3 : ℝ} (hx : x1 ≠ x2) (hz : z1 ≠ z2) (h5 : ¬ ((x3 = x1 ∨ x3 = x2) ∧ (z3 = z1 ∨ z3 = z2)))
    (h11 : φ (pt x1, pt z1) = 0) (h12 : φ (pt x1, pt z2) = 0) (h21 : φ (pt x2, pt z1) = 0) (_h22 : φ (pt x2, pt z2) = 0) (h33 : φ (pt x3, pt z3) = 0)
    (g11 : ψ (pt x1, pt z1) = 0) (g12 : ψ (pt x1, pt z2) = 0) (g21 : ψ (pt x2, pt z1) = 0) (_g22 : ψ (pt x2, pt z2) = 0) (g33 : ψ (pt x3, pt z3) = 0) :
    ∃ k : ℝ, ψ = k • φ
```

Differences and notes:

- No difference in content.
- Reader, against the printed text: `st_rank` SAME.

## Step A.e (lattice)

Printed text:

> Let $\mathcal H\subset\mathcal P$ be a finite set of caps such that
>
> **(S0)** at a cell in the hole of one cap all other caps are positive;
>
> **(S1)** cells in the holes of two different caps are never neighbours.
>
> Then the vertices of $Q=\{p\in A\times B:\phi(p)\ge0\text{ for }\phi\in\mathcal H\}$ are (a) the cells at which no cap is negative, and (b) for each $\phi\in\mathcal H$ and each pair of neighbours $c,c'$ with $\phi(c)<0<\phi(c')$ the zero of $\phi$ on the edge $cc'$ of $A\times B$. In (b) the functions that are $0$ are $\phi$ and the three sides that are $0$ on the edge. So the list of all vertices, with the functions that are $0$ there, depends only on the signs of the caps at the cells.

Status: proved. Lean: `MarkedFacets.st_lattice`, `MarkedFacets.st_lattice_same`.

Formal text:

```lean
variable {n m : ℕ}
variable {κ : Type*}
variable {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}
theorem st_lattice [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) :
    BijOn (VN.pnt x z φ) {N | N.In (sgn x z φ)} (extremePoints ℝ (Qp x z φ)) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → ∀ j, φ j (N.pnt x z φ) = 0 ↔ N.Zc (sgn x z φ) j) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → (∀ t, colSide x t (N.pnt x z φ) = 0 ↔ N.Zv t) ∧ ∀ c, rowSide z c (N.pnt x z φ) = 0 ↔ N.Zu c) ∧
    (∀ i (σ σ' : Cell n m), Nb σ σ' → φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → ∀ p ∈ segment ℝ (cel x z σ) (cel x z σ'), φ i p = 0 ↔ p = (VN.cut i σ σ').pnt x z φ) ∧
    ∀ (i : κ) (σ σ' : Cell n m), Nb σ σ' → {t | (VN.cut i σ σ').Zv t}.ncard + {c | (VN.cut i σ σ').Zu c}.ncard = 3
```

Formal text:

```lean
variable {n m : ℕ}
variable {κ : Type*}
variable {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}
theorem st_lattice_same [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) {x' : Fin n → ℝ} {z' : Fin m → ℝ} {φ' : κ → E4 →ᵃ[ℝ] ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hx' : StrictMono x') (hz' : StrictMono z') (h0 : S0 x z φ) (h1 : S1 x z φ) (h0' : S0 x' z' φ') (h1' : S1 x' z' φ') (same : sgn x z φ = sgn x' z' φ') :
    ∃ e : extremePoints ℝ (Qp x z φ) ≃ extremePoints ℝ (Qp x' z' φ'), ∀ p, (∀ j, φ j p.1 = 0 ↔ φ' j (e p).1 = 0) ∧
      (∀ t, colSide x t p.1 = 0 ↔ colSide x' t (e p).1 = 0) ∧ ∀ c, rowSide z c p.1 = 0 ↔ rowSide z' c (e p).1 = 0
```

Differences and notes:

- The condition on the signs of the coefficients is not needed in Lean.
- Reader, against the printed text: `st_lattice` WEAKER: the list of the vertices and of the functions that are 0 there; not that the list depends only on the signs. `st_lattice_same` has the rest. `st_lattice_same` SAME: the last sentence. The second proofs `CapLattice.st_lattice_names`, `CapLattice.st_lattice_same` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.CapLattice.st_lattice_names`, `MarkedFacetsShort.CapLattice.st_lattice_same` in `ShortProofs/CapLattice.lean`, with the same statements. They follow the printed proof.

## Step A.f (signs of the arithmetic)

Printed text:

> The signs of the caps of the arithmetic at all cells do not depend on $y$. These caps are $\le0$ only at columns in $[10,N_1-3]$ and only in the rows $c-8,\dots,c+8$ around their centre rows. A chord cap is $0$ exactly at $(\xi_1,c),(\xi_2,c),(\xi_3,c\pm1),(\xi_4,c\pm1)$. A square cap is $0$ exactly at
>
> $$(e,c\pm5),\quad(e+14+\chi,c\pm5),\quad(e+2+\varsigma,c\pm7),\quad(e-2+\varrho,c\pm1).$$

Status: proved. Lean: `MarkedFacets.st_arsign`.

Formal text:

```lean
variable (B : Base)
variable {B}
theorem st_arsign (O : B.Ok) :
    (∀ y y' κ τ (z : ℕ), SignType.sign (capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z)) = SignType.sign (capF (B.C y' κ) (pt (cv (B.ξ y') τ), pt z))) ∧
    (∀ y κ τ (z : ℕ), capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z) ≤ 0 → 10 ≤ cv (B.ξ y) τ ∧ cv (B.ξ y) τ ≤ B.N1 - 3 ∧ (B.ce κ : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ B.ce κ + 8) ∧
    (∀ y (q : B.Q) τ (z : ℕ), capF (B.C y (.inl q)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = B.o q 0 ∨ τ = B.o q 1) ∧ (z : ℤ) = B.ce (.inl q)) ∨ ((τ = B.o q 2 ∨ τ = B.o q 3) ∧ ((z : ℤ) = B.ce (.inl q) + 1 ∨ (z : ℤ) = B.ce (.inl q) - 1))) ∧
    ∀ y (j : Fin B.m2) τ (z : ℕ), capF (B.C y (.inr j)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = .inl (B.ee j) ∨ τ = .inr (.inr (.inl (.inr j, 2)))) ∧ ((z : ℤ) = B.ce (.inr j) + 5 ∨ (z : ℤ) = B.ce (.inr j) - 5)) ∨
      (τ = .inr (.inr (.inl (.inr j, 1))) ∧ ((z : ℤ) = B.ce (.inr j) + 7 ∨ (z : ℤ) = B.ce (.inr j) - 7)) ∨
      (τ = .inr (.inr (.inl (.inr j, 0))) ∧ ((z : ℤ) = B.ce (.inr j) + 1 ∨ (z : ℤ) = B.ce (.inr j) - 1))
```

Differences and notes:

- `Y` is any set of values with the printed equations and bounds.
- Reader, against the printed text: `st_arsign` SAME.

## Step A.g (the frame caps do not disturb each other)

Printed text:

> (a) The frame caps satisfy (S0) and (S1), and no hole cell is in the first or last row or column. (b) Their signs at the cells depend only on $N_1$, $M_1$ and the order of the columns. (c) They are positive at all cells with $x\le N_1-2$ and $z\le M_1-1$.

Status: proved. Lean: `MarkedFacets.st_frameok`, `MarkedFacets.frame_values`.

Formal text:

```lean
variable {N1 M1 c : ℕ} {X : Finset ℝ}
theorem st_frameok (hF : FrameCols N1 X) (hc : X.card = c) :
    (S0 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧ S1 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧
      ∀ d (σ : Cell (nc N1 c) (mm M1)), frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1) ∧
    (∀ X' : Finset ℝ, FrameCols N1 X' → X'.card = c → (∀ t (k : ℤ), (xs N1 X c t < k ↔ xs N1 X' c t < k) ∧ ((k : ℝ) < xs N1 X c t ↔ (k : ℝ) < xs N1 X' c t)) →
      sgn (xs N1 X c) (zs M1) (frameF N1 M1 X c) = sgn (xs N1 X' c) (zs M1) (frameF N1 M1 X' c)) ∧
    ∀ d (σ : Cell (nc N1 c) (mm M1)), xs N1 X c σ.1 < N1 → zs M1 σ.2 ≤ M1 - 1 → 0 < frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ)
```

Formal text:

```lean
variable {N1 M1 c : ℕ} {X : Finset ℝ}
theorem frame_values (hF : FrameCols N1 X) (hc : X.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) (x z : ℝ) : frameF N1 M1 X c d (pt x, pt z) = frameVal N1 M1 (col N1 X) d.1 x z
```

Definition used:

```lean
structure FrameCols (N1 : ℕ) (X : Finset ℝ) : Prop where
  big : 10 ≤ N1
  pl : ∀ x ∈ X, x < N1 - 5 ∧ ∃ p : ℕ, (p % 12 = 3 ∨ p % 12 = 7) ∧ (p : ℝ) < x ∧ x < p + 1
-- in Library.MarkedFacetSteps.FrameCaps
```

Differences and notes:

- (c) is proved for all `x < N_1`. The print has `x ≤ N_1 - 2`.
- Reader, against the printed text: `st_frameok` SAME. `frame_values` SAME: the values that define the frame caps. The second proof `FrameCaps.st_frameok` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.FrameCaps.st_frameok` in `ShortProofs/FrameCaps.lean`, with the same statement. It follows the printed proof.

## Step A.h (facts about the base host)

Printed text:

> **(B1)** $\mathcal H$ satisfies (S0) and (S1), and all caps of $\mathcal H$ are positive at the cells of the window. The signs of the caps at the cells, the set $\mathcal O$, and the vertices of $\{p\in A\times B:\mathcal H\ge0\}$ with their lists do not depend on $y$, as sets of names.
>
> **(B2)** The rim cells of the caps of $\mathcal H$ are in $\mathcal O$. Each row and each column has at least three cells in $\mathcal O$. All cells of the first and last row and column are in $\mathcal O$. Two cells in $\mathcal O$ are joined by a chain in $\mathcal O$ in which consecutive cells have a common row or a common column.
>
> **(B3)** For each row $j$ except the first and the last one there are three columns $i_1,i_2,i_3$, no two of them equal or cyclically consecutive, and for each $i=i_s$ a cap in $\mathcal H$ that is $0$ at $(i,j\pm1)$, $(i^+,j\pm1)$ and at $(t,j)$ for some column $t\ne i,i^+$, where $i^+$ is the next column. The same holds with rows and columns exchanged.
>
> **(B4)** Let $a$ be a side or an element of $\mathcal H$. An element of $\mathcal P$ that is $0$ at all cells of $\mathcal O$ at which $a$ is $0$ is a multiple of $a$.

Status: proved. Lean: `MarkedFacets.st_basefacts`.

Formal text:

```lean
variable (B : Base)
variable {B}
variable (B)
variable {B}
theorem st_basefacts (O : B.Ok) :
    
    ((∀ (_y : B.Y) (t : Fin B.nC), ∃! τ, In B.N1 τ ∧ ∀ y', B.xc y' t = cv (B.ξ y') τ) ∧
      (∀ y : B.Y, S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧ ∀ κ σ, B.Win y σ → 0 < B.cap y κ (cel (B.xc y) B.zc σ)) ∧
      ∀ y y' : B.Y, sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') ∧ B.Out y = B.Out y' ∧
        ∃ e : extremePoints ℝ (Qp (B.xc y) B.zc (B.cap y)) ≃ extremePoints ℝ (Qp (B.xc y') B.zc (B.cap y')), ∀ p, (∀ κ, B.cap y κ p.1 = 0 ↔ B.cap y' κ (e p).1 = 0) ∧
          (∀ t, colSide (B.xc y) t p.1 = 0 ↔ colSide (B.xc y') t (e p).1 = 0) ∧ ∀ r, rowSide B.zc r p.1 = 0 ↔ rowSide B.zc r (e p).1 = 0) ∧
    
    (∀ y : B.Y, (∀ κ σ, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → σ ∈ B.Out y) ∧
      (∀ r, ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y) ∧
      (∀ t, ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y) ∧
      (∀ σ : Cell B.nC (mm B.M1), σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1 → σ ∈ B.Out y) ∧
      ∀ σ ∈ B.Out y, ∀ σ' ∈ B.Out y, Relation.ReflTransGen (fun a b => a ∈ B.Out y ∧ b ∈ B.Out y ∧ (a.1 = b.1 ∨ a.2 = b.2)) σ σ') ∧
    
    (∀ y : B.Y, (∀ (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1), ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
        ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0) ∧
      ∀ (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC), ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
        ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0) ∧
    
    ∀ (y : B.Y) (f : E4 →ᵃ[ℝ] ℝ), (∀ t, (∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • colSide (B.xc y) t) ∧
      (∀ r, (∀ σ ∈ B.Out y, rowSide B.zc r (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • rowSide B.zc r) ∧
      ∀ κ, (∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • B.cap y κ
```

Differences and notes:

- (B1) to (B4) are one Lean theorem.
- `Y` is any set of values with the printed equations and bounds.
- Reader, against the printed text: `st_basefacts` SAME. The second proof `BaseFacts.st_basefacts` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.BaseFacts.st_basefacts` in `ShortProofs/BaseFacts.lean`, with the same statement. It follows the printed proof. It uses the proof of Step A.e in `Library/`.

## Step A.i (the lock)

Printed text:

> For each host system there are a point $y'\in S$ and a linear bijection $\hat\Psi\colon\mathcal P_r\to \mathcal G$ such that $\hat\Psi(a)$ is a positive multiple of $a^*$ for each side $a$, each $a\in\mathcal H(y')$ and each $a=s_i,1-s_i$, and such that $F_{\sigma,J}\circ\hat\Psi$ is a positive multiple of $\mathrm{ev}_{\sigma,J}$, for the cells of $y'$, for all valid $(\sigma,J)$.

Status: proved. Lean: `MarkedFacets.st_lock`.

Formal text:

```lean
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
theorem st_lock (h : HostInput E x vm mw H) (L : Y → Λu → FF r) (c1 : ∀ y, (PB E x vm mw H N y).C1 (L y))
    (c2 : ∀ y, C2W (Np I K R H N) (Mp I K R Wn H) (colP E x vm mw H N) (capP E x vm mw H N) (kz I K R H) (bz I K R Wn H) H (L y) y)
    (hv : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → (PB E x vm mw H N y').valid (L y') t c S)
    (hz : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → ∀ i, TL ((PB E x vm mw H N y).A t c) S (L y i) = 0 → TL ((PB E x vm mw H N y').A t c) S (L y' i) = 0)
    (y : Y) (hS : (PB E x vm mw H N y).GSys (L y) g F) :
    ∃ (y' : Y) (Ψ : FF r ≃ₗ[ℝ] G), (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Ψ ((PB E x vm mw H N y').vec (L y') i) = k • g i) ∧
      ∀ t c S, (PB E x vm mw H N y).valid (L y) t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Ψ e) = k * TL ((PB E x vm mw H N y').A t c) S e
```

Differences and notes:

- The properties (C1) and (C2) of the upper caps are hypotheses, as in print. The list of the upper caps may be infinite.
- Reader, against the printed text: `st_lock` SAME.

## Step A.j (integer points)

Printed text:

> There are affine bijections of the two planes that take $a_k$ to $\mathrm{pt}(k)$ for $0\le k\le\ell_0$ and $b_k$ to $\mathrm{pt}(k)$ for $0\le k\le M$.

Status: proved. Lean: `MarkedFacets.st_integers_host`.

Formal text:

```lean
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
theorem st_integers_host (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F) :
    (∃ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ) ∧
    ∀ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ → ∃ α β : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      (∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → α (a t) = ((k : ℝ), (k : ℝ) ^ 2)) ∧ ∀ c, β (b c) = ((c.val : ℝ), (c.val : ℝ) ^ 2)
```

Differences and notes:

- The caps, columns, rows and numbers of the paper are written out.
- Reader, against the printed text: `st_integers_host` STRONGER: also that the two polygons exist.

## Step A.k (the point $y'$)

Printed text:

> There is a point $y'\in S$ such that $A'$ is the polygon of the columns for $y'$, name by name.

Status: proved. Lean: `MarkedFacets.st_arith`.

Formal text:

```lean
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
theorem st_arith (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F)
    {a : ZMod (nP E Wn H N) → ℝ × ℝ} {b : ZMod (mm (Mp I K R Wn H)) → ℝ × ℝ} {Φ : Mx g ≃ₗ[ℝ] (Fin 5 → ℝ)} (P : Pres (PB E x vm mw H N y) (FV g F) a b Φ)
    (ha : ∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → a t = pt (k : ℝ)) (hb : ∀ c, b c = pt (c.val : ℝ)) :
    ∃ y' : Y, ∀ t, a t = pt (col (Np I K R H N) (XF (colP E x vm mw H N y')) t.val)
```

Differences and notes:

- The solutions are the points of `S` by the structure `HostInput`.
- Reader, against the printed text: `st_arith` SAME.

## Step A.l (the start values)

Printed text:

> Let $\varepsilon_2>0$. For suitable $\varkappa,\delta,K_0,\gamma$ the following holds at $\lambda^1$ and the start values of $G$. All elements of $\mathcal B$ differ from $w_0$ by less than $\varepsilon_2$ in each coefficient, and the segments $[q_0,r_i]$ are in the $\varepsilon_2$-ball of $q_0$. At $q_0$ the $w_\nu$ are $0$ and the $g_i$ are positive. At $r_i$ the $w_\nu$ with $\nu\in i$ and $g_i$ are $0$ and all other elements of $\mathcal B$ are positive. For each $\mathsf b\in\mathcal B$ write $\mathsf b=\beta_{\mathsf b}(Z-L_{\mathsf b}(x,z,s))$ on $X=x^2$. The open set
>
> $$O_{\mathsf b}=\{(x,z,s):\ L_{\mathsf b}>L_{\mathsf b'}\text{ for all other }\mathsf b'\in\mathcal B,\ L_{\mathsf b}>z^2+\tfrac12,\ s\in(0,1)^r\}$$
>
> contains points with $|x|$ within $\varepsilon_2$ of $1$, $|z|<\varepsilon_2$ and $|s_j-\frac12|<\varepsilon_2$.

Status: proved. Lean: `MarkedFacets.st_start_star`.

Formal text:

```lean
theorem st_start_star {r : ℕ} {I V : Type} [Fintype I] [Fintype V] {m : I → FV r} {s : I → ℝ} (S : StarCoord m s) {f : V → FV r} (H : IsVert m f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ka δ K0 γ : ℚ, 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ StartOK ε ka δ K0 γ (onf m f) m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ (onf m f) f fun i => (m i, s i)))
```

Differences and notes:

- The star is given in the coordinates of the paper.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- Reader, against the printed text: `st_start_star` SAME.

## Step A.m (steep caps)

Printed text:

> (a) At the rim cells of $Y_i$ all other $Y_l$ of this pin are positive.
> (b) An element of $\mathcal P_r$ that is $0$ at the $d$ rim cells of $Y_i$ is a multiple of $Y_i$.
> (c) After a small change of the start values the numbers $\xi_{i,k}$, $1\le k\le r+3$, are rational, and if we keep them fixed, then $c_i$, $\Delta_i$ and $\xi_{i,-}$ are regular functions of the height $Z_0$.
> (d) The $d$ functions $v,v',Y_0,\dots,Y_{r+1}$ are independent, where $v,v'$ are two independent functions of $(x,X)$ that are $0$ at $\mathrm{pt}(x_0)$.
> (e) There is a positive integer $H_0$, given by $r$ and $\rho$ only, such that for small $\varepsilon_2$ and all $K\ge1$: if some element of $\mathcal B$ or some $Y_i$ is $\le0$ at a point with $X\ge x^2$, $Z\ge z^2$ and $s\in[0,1]^r$, then $|x|,|z|<H_0$ and $X,Z<H_0^2$ there.

Status: proved. Lean: `MarkedFacets.st_steep_abd`, `MarkedFacets.st_steep_c`, `MarkedFacets.st_steep_e`.

Formal text:

```lean
variable {r : ℕ}
theorem st_steep_abd {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
      (∀ i c, rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P i)) = 0) ∧
      (∀ i l, l ≠ i → ∀ c, 0 < rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P l))) ∧
      (∀ i (e : FF r), (∀ c, rcell R K x0 z0 Z0 s0 (P i) c e = 0) → ∃ a : ℝ, e = a • Yc K x0 z0 Z0 s0 (P i)) ∧
      ∀ v v' : FF r, (v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.2 = 0) → (v'.1 3 = 0 ∧ v'.1 4 = 0 ∧ v'.2 = 0) → LinearIndependent ℝ ![v, v'] → LinearIndependent ℝ (Sum.elim ![v, v'] fun i => Yc K x0 z0 Z0 s0 (P i))
```

Formal text:

```lean
variable {r : ℕ}
theorem st_steep_c {ρ : ℝ} {R : RP r → ℚ} (h : RimRows ρ fun k => (R k : ℝ)) {z0 : ℚ} {Z0 : ℝ} {s0 : Fin r → ℚ} (hp : PinNear ρ z0 Z0 fun j => (s0 j : ℝ)) {U : Set (Fin (r + 2) → SP r)} (hU : U ∈ 𝓝 (p0 (r := r) ρ (z0 : ℝ))) :
    ∃ ξ : Fin (r + 2) → RP r → ℚ, (fun i => pX (fun k => (R k : ℝ)) z0 Z0 (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∈ U ∧ ∀ i,
      (∀ᶠ Z in 𝓝 Z0, (∀ k, rt (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) k = ξ i k) ∧
        rm (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) = 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0) ∧
        ∀ p : SP r, (∀ k, (ξ i k : ℝ) ^ 2 - 2 * p.1 * ξ i k + Dk (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) p k = 0) → p = pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1) ∧ RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.1) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.1) ∧ (∀ j, RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.2 j)) ∧
      RegH Z0 (fun Z => 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0))
```

Formal text:

```lean
variable {r : ℕ}
theorem st_steep_e (r : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (H0 : ℕ) (ε : ℝ), 0 < H0 ∧ 0 < ε ∧ ∀ (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
      (∀ b : FF r, (∀ k, |b.1 k - (w0 (r := r)).1 k| ≤ ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| ≤ ε) → ev x X z Z s b ≤ 0 → |x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧
      ∀ (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ), 1 ≤ K → |x0| ≤ 2 → |z0| ≤ 1 → |Z0| ≤ 2 → (∀ j, |s0 j| ≤ 1) → ∀ (i : Fin (r + 2)) (p : SP r), ‖p - p0 ρ z0 i‖ ≤ 1 / 2 → ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0 →
        (|x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧ K * |x - x0| < H0
```

Differences and notes:

- Three Lean theorems, for (a), (b), (d), for (c) and for (e). The number `ρ` is any real number.
- Reader, against the printed text: `st_steep_abd` SAME: parts (a), (b) and (d). `st_steep_c` SAME: part (c). `st_steep_e` SAME: part (e), with the bound that (W4) uses. The second proofs `SteepRims.st_steep_abd`, `SteepRims.st_steep_c`, `SteepRims.st_steep_e` have the same statements and the same results.
- Second proof: `MarkedFacetsShort.SteepRims.st_steep_abd`, `MarkedFacetsShort.SteepRims.st_steep_c`, `MarkedFacetsShort.SteepRims.st_steep_e` in `ShortProofs/SteepRims.lean`, with the same statements. They follow the printed proof.

## Step A.n (a criterion for a constant pattern)

Printed text:

> Let $x^\circ$ be a finite list of vectors that spans a space of dimension $d+1$ and on which some form is positive. Let $x$ run through lists near $x^\circ$. Suppose that for each vertex form of $x^\circ$ with the zero set $T$ the vectors of $x$ with names in $T$ have rank at most $d$. Then for $x$ near $x^\circ$ the lists $x$ and $x^\circ$ have the same pattern.

Status: proved. Lean: `MarkedFacets.st_pattern`.

Formal text:

```lean
variable {U E : Type}
theorem st_pattern [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite U] (x0 : U → E) (hs : Submodule.span ℝ (Set.range x0) = ⊤) (_hp : ∃ ψ : Dual ℝ E, ∀ u, 0 < ψ (x0 u)) :
    ∀ᶠ x in 𝓝 x0, (∀ ψ, IsVF x0 ψ → finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x0 u) = 0})) + 1 ≤ finrank ℝ E) → SamePat x x0
```

Differences and notes:

- The positive form of the print is not needed.
- Reader, against the printed text: `st_pattern` SAME. The second proof `StablePattern.st_pattern` has the same statement and the same result.
- Second proof: `MarkedFacetsShort.StablePattern.st_pattern` in `ShortProofs/StablePattern.lean`, with the same statement. It follows the printed proof, except that the compactness of the unit sphere takes the place of the subdivision of a cube.

## Step A.o (at most one $g_i$)

Printed text:

> At and near the start values each vertex form of $x(\lambda,G)$ is $0$ at most at one $g_i$.

Status: proved. Lean: `MarkedFacets.st_onecut_star`.

Formal text:

```lean
theorem st_onecut_star {r : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Finite J] (D : LD r (V ⊕ I) J) (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (hk : 0 < D.ka) (hd : 0 < D.δ) (hK : 0 < D.K0) {la : I → FV r × ℝ}
    (S : StarCoord (fun i => (la i).1) fun i => (la i).2) {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (la i).1) F) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G0 D.ka D.δ D.K0 γ (onf (fun i => (la i).1) (F fun i => (la i).1)) (F fun i => (la i).1) la), (∀ i, evq (x.2 i) = 0) →
      ∀ ψ : FF r →ₗ[ℝ] ℝ, IsVF (xL D F x.1 x.2) ψ → ∀ i k, ψ (xL D F x.1 x.2 (.inr (.inr i))) = 0 → ψ (xL D F x.1 x.2 (.inr (.inr k))) = 0 → i = k
```

Differences and notes:

- Lean says "for all small `γ`". The print fixes one small `γ`.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- Reader, against the printed text: `st_onecut_star` SAME.

## Step A.p (from the thin set to all stars)

Printed text:

> Let $(p',G')$ be near the start values, and suppose that the set of the independent subsets of $x(\tilde\lambda(p),G)$, as sets of names, is constant for $(p,G)$ near $(p',G')$. Then the pattern of $x(\lambda,G')$ is constant for *all* $\lambda$ near $\lambda':=\tilde\lambda(p')$.

Status: proved. Lean: `MarkedFacets.st_thin_star`.

Formal text:

```lean
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}
theorem st_thin_star [Fintype V] [Fintype I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N)
    {h0 : E →L[ℝ] ℝ} {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p)
    (S : IsStar (h0 : E →ₗ[ℝ] ℝ) fun i => ((p0 i + c p0 i • h0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (hB : Frame B h0 fun i => p0 i + c p0 i • h0)
    {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (lamt B c p0 i).1) F) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ (onf (fun i => (lamt B c p0 i).1) (F fun i => (lamt B c p0 i).1)) (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2))
```

Differences and notes:

- The rows `R_k` are real numbers with the printed bounds. That `n_* R_k` is an integer comes from the choice of `N` and has no statement here.
- A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`.
- Reader, against the printed text: `st_thin_star` STRONGER: also that the constants exist and that (W1) to (W4) hold near the start values.

## Definition A.1

Printed text:

> Let $N_*,f\ge1$ and $b\ge0$ be integers, $n_B=N_*+101$ and $n_A=n_B+f$. A host has a *large layout* with the numbers $(N_*,b,f)$ if its vertices have names with the following properties.
>
> **(L1)** The vertices are, without repetition, the *sides* $a_t$, $t\in\mathbb Z/n_A$, and $b_c$, $c\in\mathbb Z/n_B$, the *cube vertices* $s_i$ and $s'_i$, $1\le i\le r$, and further vertices, which we call *caps*.
>
> **(L2)** The facets given by $-h$ and by the $p_i$ contain only caps.
>
> **(L3)** A facet contains at most two of the $a_t$, and if it contains two, they are $a_{t-1}$ and $a_t$ for some $t$. The same holds for the $b_c$. A facet contains at most one of $s_i$ and $s'_i$, for each $i$. For each *cell* $(t,c)\in\mathbb Z/n_A\times\mathbb Z/n_B$ and each level $J$ there is at most one facet that contains $a_{t-1}$, $a_t$, $b_{c-1}$, $b_c$, all $s_i$ with $i\notin J$ and all $s'_i$ with $i\in J$. If there is one, we call $(t,c,J)$ *valid* and denote the facet by $F(t,c,J)$.
>
> **(L4)** For each $t$ there are at least $\frac14N_*-b$ indices $c$ such that $(t,c,J)$ is valid for all $J$. For each $c$ there are at least $\frac14N_*-b$ indices $t$ such that $(t,c,J)$ is valid for all $J$.
>
> **(L5)** Each side lies on at most $2^{r+3}N_*$ facets, and each cap lies on at most $b$ facets.
>
> **(L6)** A cell $(t,c)$ is *empty* if $(t,c,J)$ is valid for no $J$. We number the columns $t=0,\dots,n_A-1$ and the rows $c=0,\dots,n_B-1$. The columns $0$ and $n_A-1$ and the rows $0$ and $n_B-1$ have no empty cell. Each of the remaining columns and rows has at least one. The column $n_A-100$ and the row $n_B-100$ have at least $\frac12N_*-b$ empty cells each, and the column $99$ and the row $99$ have at most $b$.
>
> **(L7)** For each $i$ there is a cell $(t,c)$ such that $(t,c,J)$ is valid exactly for the levels $J$ that contain $i$.
>
> **(L8)** There is a cell $(t,c)$ such that $(t,c,\emptyset)$ is valid and $F(t,c,\emptyset)$ contains no cap. So this facet has exactly the $d$ vertices $a_{t-1},a_t,b_{c-1},b_c,s_1,\dots,s_r$, and it is a simplex.

Status: definition. Lean: `MarkedFacets.LargeLayouts.IsHostFamily`, `MarkedFacets.LargeLayouts.ContainsCorner`, `MarkedFacets.LargeLayouts.IsValid`, `MarkedFacets.LargeLayouts.IsEmptyCell`, `MarkedFacets.LargeLayouts.IsCap`, `MarkedFacets.LargeLayouts.IsLargeLayout`, `MarkedFacets.LargeLayouts.IsLargeLayout.exact`, `MarkedFacets.LargeLayouts.IsHostFamily.simplex`.

In `Library/LargeLayout/Hosts.lean`:

```lean
def facetForms {n : ℕ} {I K : Type} (h : Fin n → ℝ) (p : I → Fin n → ℝ) (q : K → Fin n → ℝ) : Option I ⊕ K → Fin n → ℝ :=
  Sum.elim (fun o => o.elim (-h) p) q
structure IsHostFamily {ν I U K : Type} {S : Set (ν → ℝ)} (d : ℕ) (h : S → Fin (d + 1) → ℝ) (p : S → I → Fin (d + 1) → ℝ) (x : S → U → Fin (d + 1) → ℝ) (q : S → K → Fin (d + 1) → ℝ)
    (Z : Option I ⊕ K → U → Prop) : Prop where
  /-- (H1) each `R y` is the cone over a `d`-polytope with these vertices and facets -/
  cone : ∀ y, IsConeOver d (x y) fun φ => form (facetForms (h y) (p y) (q y) φ)
  /-- (H1) which vertex lies on which facet does not depend on `y` -/
  table : ∀ y φ a, facetForms (h y) (p y) (q y) φ ⬝ᵥ x y a = 0 ↔ Z φ a
  /-- (H1) up to positive factors the vertex vectors are regular in `y` -/
  regular : ∀ a, ∃ κ : S → ℝ, (∀ y, 0 < κ y) ∧ ∀ i, IsRegularOn S fun y => κ y * x y a i
  /-- (H2) the forms `q y k` are non-negative on the cone `h y = 0`, `p y i ≥ 0` -/
  outside : ∀ y k z, h y ⬝ᵥ z = 0 → (∀ i, 0 ≤ p y i ⬝ᵥ z) → 0 ≤ q y k ⬝ᵥ z
  /-- (H2) a vertex on `h = 0` is the only vertex on all its facets `p i = 0` -/
  alone : ∀ a a', Z (.inl none) a → (∀ i, Z (.inl (some i)) a → Z (.inl (some i)) a') → a' = a
  /-- (H3) the lock -/
  lock : ∀ (W : Type) [AddCommGroup W] [Module ℝ W], finrank ℝ W = d + 1 → ∀ (w : U → W) (t : K → Dual ℝ W), (∀ k a, 0 ≤ t k (w a) ∧ (t k (w a) = 0 ↔ Z (.inr k) a)) →
    ∃ (y : S) (Ψ : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] W) (c : U → ℝ), ∀ a, 0 < c a ∧ Ψ (x y a) = c a • w a
variable {Φ U : Type} {r N f : ℕ}
def ContainsCorner (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (φ : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) : Prop :=
  Z φ (a (t - 1)) ∧ Z φ (a t) ∧ Z φ (b (c - 1)) ∧ Z φ (b c) ∧ (∀ i, i ∉ J → Z φ (s i)) ∧ ∀ i, i ∈ J → Z φ (s' i)
def IsValid (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) : Prop :=
  ∃ φ, ContainsCorner Z a b s s' φ t c J
def IsEmptyCell (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) : Prop :=
  ∀ J, ¬ IsValid Z a b s s' t c J
def IsCap (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (u : U) : Prop := (∀ t, u ≠ a t) ∧ (∀ c, u ≠ b c) ∧ (∀ i, u ≠ s i) ∧ ∀ i, u ≠ s' i
structure IsLargeLayout (own : Φ → Prop) (Z : Φ → U → Prop) (N k f : ℕ) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) : Prop where
  /-- the numbers -/
  numbers : 1 ≤ N ∧ 1 ≤ f
  /-- (L1) the names are without repetition; the further vertices are the caps -/
  L1 : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim s s'))
  /-- (L2) -/
  L2 : ∀ φ, own φ → ∀ u, Z φ u → IsCap a b s s' u
  /-- (L3) at most two of the `a t`, and two only if they are `a (t - 1)` and `a t` -/
  L3a : ∀ φ, {t | Z φ (a t)}.ncard ≤ 2 ∧ ∀ t t', t ≠ t' → Z φ (a t) → Z φ (a t') → t = t' - 1 ∨ t' = t - 1
  L3b : ∀ φ, {c | Z φ (b c)}.ncard ≤ 2 ∧ ∀ c c', c ≠ c' → Z φ (b c) → Z φ (b c') → c = c' - 1 ∨ c' = c - 1
  /-- (L3) at most one of `s i` and `s' i` -/
  L3s : ∀ φ i, ¬ (Z φ (s i) ∧ Z φ (s' i))
  /-- (L3) at most one facet at each cell and level -/
  L3u : ∀ φ φ' t c J, ContainsCorner Z a b s s' φ t c J → ContainsCorner Z a b s s' φ' t c J → φ = φ'
  /-- (L4) -/
  L4a : ∀ t, (N : ℝ) / 4 - k ≤ {c | ∀ J, IsValid Z a b s s' t c J}.ncard
  L4b : ∀ c, (N : ℝ) / 4 - k ≤ {t | ∀ J, IsValid Z a b s s' t c J}.ncard
  /-- (L5) -/
  L5a : ∀ t, {φ | Z φ (a t)}.ncard ≤ 2 ^ (r + 3) * N
  L5b : ∀ c, {φ | Z φ (b c)}.ncard ≤ 2 ^ (r + 3) * N
  L5c : ∀ u, IsCap a b s s' u → {φ | Z φ u}.ncard ≤ k
  /-- (L6) the first and the last column and row have no empty cell, each of the others has one -/
  L6a : ∀ t, (∃ c, IsEmptyCell Z a b s s' t c) ↔ t.val ≠ 0 ∧ t.val ≠ N + 101 + f - 1
  L6b : ∀ c, (∃ t, IsEmptyCell Z a b s s' t c) ↔ c.val ≠ 0 ∧ c.val ≠ N + 101 - 1
  /-- (L6) the column `n_A - 100` and the row `n_B - 100` -/
  L6c : ∀ t : Fin (N + 101 + f), t.val = N + 101 + f - 100 → (N : ℝ) / 2 - k ≤ {c | IsEmptyCell Z a b s s' t c}.ncard
  L6d : ∀ c : Fin (N + 101), c.val = N + 101 - 100 → (N : ℝ) / 2 - k ≤ {t | IsEmptyCell Z a b s s' t c}.ncard
  /-- (L6) the column `99` and the row `99` -/
  L6e : ∀ t : Fin (N + 101 + f), t.val = 99 → {c | IsEmptyCell Z a b s s' t c}.ncard ≤ k
  L6f : ∀ c : Fin (N + 101), c.val = 99 → {t | IsEmptyCell Z a b s s' t c}.ncard ≤ k
  /-- (L7) -/
  L7 : ∀ i : Fin r, ∃ t c, ∀ J, IsValid Z a b s s' t c J ↔ i ∈ J
  /-- (L8) -/
  L8 : ∃ t c φ, ContainsCorner Z a b s s' φ t c ∅ ∧ ∀ u, IsCap a b s s' u → ¬ Z φ u
theorem IsLargeLayout.exact {Φ U : Type} {r N k f : ℕ} {own : Φ → Prop} {Z : Φ → U → Prop} {a : Fin (N + 101 + f) → U} {b : Fin (N + 101) → U} {s s' : Fin r → U} (T : IsLargeLayout own Z N k f a b s s') :
    ∃ t c φ, ContainsCorner Z a b s s' φ t c ∅ ∧ {u | Z φ u} = {a (t - 1), a t, b (c - 1), b c} ∪ Set.range s ∧ {u | Z φ u}.ncard = r + 4
theorem IsHostFamily.simplex {ν I U K : Type} [Fintype I] [Fintype U] [Fintype K] {S : Set (ν → ℝ)} {d : ℕ} {h : S → Fin (d + 1) → ℝ} {p : S → I → Fin (d + 1) → ℝ} {x : S → U → Fin (d + 1) → ℝ} {q : S → K → Fin (d + 1) → ℝ}
    {Z : Option I ⊕ K → U → Prop} (T : IsHostFamily d h p x q Z) {φ : Option I ⊕ K} (hφ : {u | Z φ u}.ncard = d) (y : S) : LinearIndependent ℝ fun u : {u | Z φ u} => x y u.1
```

Differences and notes:

- The printed number `b` is `k` in Lean, because `b` names the sides `b c`. The printed `N_*` is `N`, and `d = r + 4`.
- `Z φ a` says that the vertex `a` lies on the facet `φ`. The definition speaks of this table only, as the printed one does. `IsHostFamily` holds the conditions (H1), (H2), (H3) of Section 4.
- The indices of the sides are `0, …, n - 1` with the subtraction modulo `n`. The levels are sets of numbers from `0` to `r - 1`; the paper counts from `1`.
- In (L5) the facets are counted with `Set.ncard`, which is `0` for an infinite set. In Proposition A.2 the set of facets is finite, so there it is the true number.
- The last sentence of (L8) is not a part of the Lean definition. It is proved: `IsLargeLayout.exact` (exactly these `d` vertices) and `IsHostFamily.simplex` (a facet of a host with `d` vertices is a simplex).
- Reader: a separate AI reader compared the statements of this entry, without the names and the proofs, with an earlier text of this paper: they cover the printed definition. In (L5) the facets are counted with `ncard`, so finitely many facets are needed.

## Proposition A.2

Printed text:

> (i) Let $h$, $p^0$ and the functions $c_i$ be as in Theorem 4.2. Then every neighbourhood of $p^0$ contains a non-empty open set of lists $p$ for which $h$ with the forms $p_i+c_i(p)h$ is a star that has hosts of every large size.
>
> (ii) If a star $\sigma$ has hosts of every large size, then so has each star near $\sigma$, and so has the image of $\sigma$ under a rational linear bijection of $E$, also after its forms $p_i$ are multiplied by positive rational numbers.

Status: proved. Lean: `MarkedFacets.LargeLayouts.proposition_A_2_i`, `MarkedFacets.LargeLayouts.proposition_A_2_ii`, `MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize`, `MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize.good`, `MarkedFacets.LargeLayouts.exists_large`.

In `Library/LargeLayout/Hosts.lean`:

```lean
def IsNearFamily {ν I : Type} {S : Set (ν → ℝ)} (D : ℕ) (ε : ℝ) (h0 : Fin (D + 2) → ℝ) (p0 : I → Fin (D + 2) → ℝ) (h : S → Fin (D + 2) → ℝ) (p : S → I → Fin (D + 2) → ℝ) : Prop :=
  (∀ y, IsStar D (form (h y)) fun i => form (p y i)) ∧ (∀ j, IsRegularOn S fun y => h y j) ∧ (∀ i j, IsRegularOn S fun y => p y i j) ∧
    (∀ y j, |h y j - h0 j| < ε) ∧ ∀ y i j, |p y i j - p0 i j| < ε
def HasHostsOfEveryLargeSize (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  IsStar (r + 3) (form h0) (fun i => form (p0 i)) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∃ f k N0 : ℕ, 1 ≤ f ∧ ∀ N, N0 ≤ N → ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N < Fintype.card U ∧
      ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U), IsLargeLayout (fun φ => ∃ o, φ = .inl o) Z N k f a b s s'
def IsGood (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  IsStar (r + 3) (form h0) (fun i => form (p0 i)) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∀ N : ℕ, ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N ≤ Fintype.card U
def Proposition_A_2_i : Prop :=
  ∀ (r : ℕ) (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) (c : (I → Fin (r + 3 + 2) → ℝ) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    IsStar (r + 3) (form h) (fun i => form (p0 i + c p0 i • h)) → ∀ O ∈ 𝓝 p0, ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ p ∈ O', HasHostsOfEveryLargeSize r h fun i => p i + c p i • h
def Proposition_A_2_ii : Prop :=
  ∀ (r : ℕ) (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p →
    (∃ δ : ℝ, 0 < δ ∧ ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < δ) → (∀ i j, |p' i j - p i j| < δ) → HasHostsOfEveryLargeSize r h' p') ∧
    ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) → ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) →
      HasHostsOfEveryLargeSize r h' p'
theorem proposition_A_2_i : Proposition_A_2_i
theorem proposition_A_2_ii : Proposition_A_2_ii
theorem HasHostsOfEveryLargeSize.good {r : ℕ} {I : Type} {h0 : Fin (r + 3 + 2) → ℝ} {p0 : I → Fin (r + 3 + 2) → ℝ} (G : HasHostsOfEveryLargeSize r h0 p0) : IsGood r h0 p0
theorem exists_large (r : ℕ) : ∃ (h : Fin (r + 3 + 2) → ℝ) (p : Fin (r + 4) → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p
```

Differences and notes:

- The space `E` is `ℝ^(d+1)` with its rational structure, `d = r + 4`. `HasHostsOfEveryLargeSize` is the property that the paper defines before the proposition, with the integers `f`, `k`, `N0` chosen in the printed order.
- In (i) "continuous near `p^0`" means: continuous at every list of some neighbourhood of `p^0`.
- In (ii) "near" means that all coefficients differ by less than some `δ > 0`. The image of a form `g` under `L` is the form `g'` with `g'(L y) = g(y)`.
- `HasHostsOfEveryLargeSize.good` is the sentence "Such a star is good" before the proposition. `exists_large` is not in the paper; it shows that for each `d ≥ 4` there is such a star.
- `LargeLayout.lean` cannot be imported together with `Statements.lean`, because two files of the library use one name. `Separate.lean` imports it.
- Reader: a separate AI reader compared the statements of this entry, without the names and the proofs, with an earlier text of this paper: they cover (i) and (ii).

## Proposition A.3

Printed text (the definition before the proposition, and the proposition):

> We say that a family of stars *has hosts with exactly $n$ vertices* if there are cones $R_y$ with (H1), (H2) and (H3) that have exactly $n$ vertices. A star $\sigma$ has *hosts with every large number of vertices* if there is an $\varepsilon>0$ such that for each non-empty basic set $S$ and each regular family of stars $\sigma_y$, $y\in S$, with coefficients that differ from those of $\sigma$ by less than $\varepsilon$, there is a number $n_1$ with the following property: for every integer $n\ge n_1$ the family has hosts with exactly $n$ vertices. The number $\varepsilon$ is chosen before the family, and $n_1$ after it. Such a star is good, because the numbers of vertices of its hosts are arbitrarily large.
>
> (i) Let $h^0$, $p^0$ and $c$ be as in Theorem 4.2. Then every neighbourhood of $p^0$ contains a non-empty open set of lists $p$ for which $h^0$ with the forms $p_i+c_i(p)h^0$ is a star that has hosts with every large number of vertices.
>
> (ii) If a star $\sigma$ has hosts with every large number of vertices, then so has each star near $\sigma$, and so has the image of $\sigma$ under a rational linear bijection of $E$, also after its forms $p_i$ are multiplied by positive rational numbers.

Status: proved. Lean: `MarkedFacets.VertexCounts.PrintedLock.printed_i`, `MarkedFacets.VertexCounts.PrintedLock.printed_ii_near`, `MarkedFacets.VertexCounts.PrintedLock.printed_ii_image`; for hosts whose lock has one more clause: `MarkedFacets.VertexCounts.proposition_A_3_i`, `MarkedFacets.VertexCounts.proposition_A_3_ii_near_full`, `MarkedFacets.VertexCounts.proposition_A_3_ii_near`, `MarkedFacets.VertexCounts.proposition_A_3_ii_image`.

In `VertexCountsPrintedLock.lean`:

```lean
def HostsCard {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (n : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ (U S : Type) (_ : Fintype U) (_ : Fintype S) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    Fintype.card U = n ∧ (∀ y, Pol (x y) (fct (h y) (p y) (f y))) ∧
    (∀ y g u, fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), ∀ u, 0 < c u ∧ Ψ (x y u) = c u • w u
def HostsLarge {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ n1 : ℕ, ∀ n, n1 ≤ n → HostsCard E H n h p
def EveryLargeStar {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → HostsLarge E H h p
theorem printed_i (r : ℕ) (I : Type) [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) (c : (I → EV (r + 5)) → I → ℝ) (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p) (hs : Star h0 fun e => p0 e + c p0 e • h0) :
    p0 ∈ closure (interior {p : I → EV (r + 5) | EveryLargeStar h0 fun e => p e + c p e • h0})
theorem printed_ii_near {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : EveryLargeStar h p) :
    ∀ᶠ σ in 𝓝 (h, p), Star σ.1 σ.2 → EveryLargeStar σ.1 σ.2
theorem printed_ii_image {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : EveryLargeStar h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0)
    (Ma : ∀ i j, M i j ∈ RQ) {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : EveryLargeStar h' p'
```

With one more clause in the lock, in `VertexCounts.lean`:

```lean
theorem proposition_A_3_i (r : ℕ) : PT4.Fdm.FamHostLarge (r + 5)
theorem proposition_A_3_ii_near {m : ℕ} {I : Type} [Fintype I] {h : PT4.Dm.EV m} {p : I → PT4.Dm.EV m} (G : PT4.Fdm.FGoodStarLarge h p) :
    ∀ᶠ p' in nhds p, PT4.Dm.Star h p' → PT4.Fdm.FGoodStarLarge h p'
theorem proposition_A_3_ii_image {m : ℕ} {I : Type} [Fintype I] {h h' : PT4.Dm.EV m} {p p' : I → PT4.Dm.EV m} (G : PT4.Fdm.FGoodStarLarge h p) (S' : PT4.Dm.Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0)
    (Ma : ∀ i j, M i j ∈ PT4.Fa.RQ) {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ PT4.Fa.RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : PT4.Fdm.FGoodStarLarge h' p'
```

In `VertexCountsNearStars.lean`:

```lean
theorem proposition_A_3_ii_near_full {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarLarge h p) :
    ∀ᶠ σ in 𝓝 (h, p), Star σ.1 σ.2 → FGoodStarLarge σ.1 σ.2
```

Definitions used, in `VertexCountSteps/Hosts.lean`:

```lean
def FServedCard {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (n : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ (U S : Type) (_ : Fintype U) (_ : Fintype S) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    Fintype.card U = n ∧ (∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y))) ∧
    (∀ y g u, Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L
def FServedLarge {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ n1 : ℕ, ∀ n, n1 ≤ n → FServedCard E H n h p
def FGoodStarLarge {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Dm.Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedLarge E H h p
def FamHostLarge (m : ℕ) : Prop := ∀ (I : Type) [Fintype I] (h0 : EV m) (p0 : I → EV m) (c : (I → EV m) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Dm.Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → EV m | FGoodStarLarge h0 fun e => p e + c p e • h0})
```

Differences and notes:

- `FGoodStarLarge h p` says that the star `h`, `p` has hosts with every large number of vertices: the number `ε` comes before the basic set and the family, and `n₁` after them. `FServedCard` has the properties (H1), (H2) and (H3) with exactly `n` vertices.
- **The lock (H3).** `HostsCard` has (H3) as printed. `FServedCard` has one more clause: if the given vectors have coordinates in a subfield `L` of `ℝ`, then so has the point `y`. The proof of Theorem K uses hosts with this clause. `HostsCard` is `FServedCard` without it, and `EveryLargeStar` is `FGoodStarLarge` with `HostsCard`.
- The three theorems of `PrintedLock` are the whole of Proposition A.3. Reader, against the printed text: `printed_i`, `printed_ii_near`, `printed_ii_image` SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`").
- (i) is `proposition_A_3_i`. The space has the dimension `r + 5` with `r = d - 4`. As in the entry of Theorem 4.2, "every neighbourhood of `p^0` contains a non-empty open set" is written as: `p^0` lies in the closure of the interior.
- (ii), first claim: `proposition_A_3_ii_near_full`. The form `h` and the forms `p_i` vary together, as in the print. `proposition_A_3_ii_near` is the case in which `h` stays the same; the formal proof of Theorem K uses only this case.
- (ii), second claim: `proposition_A_3_ii_image` is for each invertible matrix with rational entries and rational positive factors at the forms `p_i`.
- The formula (A.11) for the number of the vertices has no formal statement; it is a step inside the proof of `hostLarge`. `every_residue` is only the arithmetic modulo 6.
- The proofs are `famHostLarge` in `VertexCountSteps/Hosts.lean` and `largeGood_open` and `largeGood_tr` in `VertexCountSteps/Gluing.lean`.
- `VertexCounts.lean` cannot be imported together with `Statements.lean`, because two files of the library use one name. `Separate.lean` imports it.
- Reader: a separate AI reader read `proposition_A_3_ii_near_full` and its definitions without the proof: FAITHFUL to the first claim of (ii). The scope of this reading is that claim only. The reader did not have the printed definition of "hosts with every large number of vertices", and asked if `n₁` may depend on the family; the printed definition above says that it is chosen after the family, as in Lean. For the versions with the clause on subfields, (i) and the second claim of (ii) were not compared word by word with the print by a separate reader. An AI reader found that the order of the choices is the same.

## Remark after Corollary 1.1

Printed text:

> Without the facet, two statements on projectively unique polytopes are contained in Theorem A. For every $d\ge4$ there are infinitely many of them, and for every real number field $K$ there are some that have a realization over a subfield $L$ of $\mathbb R$ if and only if $K\subseteq L$.

Status: proved. Lean: `MarkedFacets.Remarks.infinitely_many_unique`, `MarkedFacets.Remarks.number_field_unique`, `MarkedFacets.Remarks.number_field_many`.

In `RemarkUnique.lean`:

```lean
theorem infinitely_many_unique (d : ℕ) (hd : 4 ≤ d) : ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (P : ∀ n, V n → Fin d → ℝ),
    (∀ n, IsPolytope (P n) ∧ ProjectivelyUnique (P n)) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (P m) (P n) σ
theorem number_field_unique (d : ℕ) (hd : 4 ≤ d) (K : Subfield ℝ) [FiniteDimensional ℚ K] : ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (P : ∀ n, V n → Fin d → ℝ),
    (∀ n, IsPolytope (P n) ∧ ProjectivelyUnique (P n) ∧ ∀ L : Subfield ℝ, (∃ w : Realization (P n), ∀ a k, w.1 a k ∈ L) ↔ K ≤ L) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (P m) (P n) σ
theorem number_field_many {d : ℕ} (hd : 4 ≤ d) (K : Subfield ℝ) [FiniteDimensional ℚ K] (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope P ∧ ProjectivelyUnique P ∧
    ∀ L : Subfield ℝ, (∃ w : Realization P, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L
```

Differences and notes:

- "Infinitely many" is a sequence of polytopes, no two of them with isomorphic face lattices.
- For a number field `K` the Lean theorem gives infinitely many, where the remark has "some". `number_field_many` gives one with more than `N` vertices, for each `N`.
- The sentences of the remark on earlier results are not claims of the paper.

## Section 8.1, which lists are systems

Printed text:

> Let $F_1,\dots,F_m$, $m\ge2$, be lists of vectors in $E$ such that each $F_j$ spans a hyperplane $V_j$ of $E$ and consists of the vertex vectors of the cone over a $3$-polytope. We claim that $F_1,\dots,F_m$ are pairwise disjoint facets of some $4$-polytope if and only if there are linear forms $\ell_1,\dots,\ell_m$ with (1.3).

Status: proved. Lean: `MarkedFacets.Remarks.which_lists`.

In `CompactFamilies.lean`:

```lean
def IsConeFace (x : W → Fin 5 → ℝ) (Z : Set W) : Prop := ∃ q : Fin 5 → ℝ, (∀ w ∈ Z, q ⬝ᵥ x w = 0) ∧ ∀ w, w ∉ Z → 0 < q ⬝ᵥ x w
structure IsFourPolytope (x : W → Fin 5 → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = 5
  pointed : IsConeFace x ∅
  vertices : ∀ w, IsConeFace x {w}
def IsConeFacet (x : W → Fin 5 → ℝ) (Z : Set W) : Prop := IsConeFace x Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsConeFace x Z' → Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z
def AreDisjointFacets {W J : Type} {V : J → Type} (x : W → Fin 5 → ℝ) (e : ∀ j, V j → W) (F : ∀ j, V j → Fin 5 → ℝ) : Prop :=
  (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsConeFacet x (Set.range (e j))) ∧ ∀ j v, x (e j v) = F j v
theorem which_lists {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} (J2 : 2 ≤ Fintype.card J) {F : ∀ j, V j → Fin 5 → ℝ} (hF : ∀ j, IsThreePolytope (L j) (F j)) :
    (∃ (W : Type) (_ : Fintype W) (x : W → Fin 5 → ℝ) (e : ∀ j, V j → W), IsFourPolytope x ∧ AreDisjointFacets x e F) ↔ ∃ l, ArePositionForms F l
```

Differences and notes:

- A `4`-polytope is the cone over it in `ℝ⁵`, given by one vector for each vertex. The same claim with a polytope in `ℝ⁴`, up to one linear bijection and positive factors, is `PT4.Mf.sysM_iff` in `Library/FacetsJointOnlyIf/WhichLists.lean`.
- The print takes the hull of the lists. The Lean proof takes the polytope from the statement (∗) for a space of one point.

## Section 8.2, two facets

Printed text:

> Let $m=2$. Take $p$ on the open segment between $c_1$ and $c_2$. Then the first column of $A_2$ is a negative multiple of $e_1$, and $\tau$ is the identity. Let $\beta_j$ be the list of the last three vectors of $M_j$, projected to the $3$-space $V_1\cap V_2$ along the line of $c_2-c_1$. Then
>
> $$\gamma(A_2)=\beta_1^{-1}\beta_2=:M\colon S\to\mathrm{GL}_3(\mathbb R).\qquad (8.2)$$
>
> This is the *frame map* of the pair. Since $\mathcal C_1$ is contractible, $\Omega$ is homotopic to one constant if and only if $M$ is.
>
> For any $m$, let $M_{1j}$ be the frame map of the pair $(F_1,F_j)$. [...] So $\gamma(A_j)$ is homotopic to $M_{1j}$.

Status: proved. Lean: `MarkedFacets.Marked.joint_iff_pair`, `MarkedFacets.Remarks.first_pair_frame_homotopic`.

In `CompletedSentences.lean`:

```lean
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5}
def HomotopicInGL3 (M M' : S → M3) : Prop := ∃ f g : C(S, G3), (∀ y, (f y).1 = M y) ∧ (∀ y, (g y).1 = M' y) ∧ f.Homotopic g
def IsJointFrameMapFor (F : S → ∀ j, V j → Fin 5 → ℝ) (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j) (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i
def IsPairFrameMapFor {V : Fin 2 → Type} (F : S → ∀ j, V j → Fin 5 → ℝ) (l : Fin 2 → S → Fin 5 → ℝ) (a b c d : ∀ j, V j) (M : S → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ y j, cornerFrame (∑ i, l i y) (F y 1) (a 1) (b 1) (c 1) (d 1) j = ∑ i, M y i j • cornerFrame (∑ i, l i y) (F y 0) (a 0) (b 0) (c 0) (d 0) i
theorem first_pair_frame_homotopic (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMapFor F l a b c d j0 A)
    {j : J} (h : j0 ≠ j) {l' : Fin 2 → S → EV 5} (hc' : IsChoice (ContinuousFunctions S) (listsOf L j0 j) (pairOf F j0 j) l' (fun n => a (![j0, j] n)) (fun n => b (![j0, j] n)) (fun n => c (![j0, j] n)) (fun n => d (![j0, j] n)))
    {M : S → M3} (hM : IsPairFrameMapFor (pairOf F j0 j) l' (fun n => a (![j0, j] n)) (fun n => b (![j0, j] n)) (fun n => c (![j0, j] n)) (fun n => d (![j0, j] n)) M) :
    HomotopicInGL3 M fun y => gam (A j y)
```

In `ShortSentences.lean`:

```lean
variable {S : Type} [TopologicalSpace S] {W : Fin 2 → Type} [∀ j, Fintype (W j)] {L : ∀ j, Set (Set (W j))} {F : S → ∀ j, W j → Fin 5 → ℝ}
theorem joint_iff_pair (cF : ∀ j v i, Continuous fun y => F y j v i) (hF : ∀ y, IsSystem L (F y)) {A : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions S) L F 0 A)
    {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (ContinuousFunctions S) L F M) :
    HomotopicToOneConstant 0 (ContinuousFunctions (unitInterval × S)) A ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M
```

Differences and notes:

- Reader: `joint_iff_pair` STRONGER: the equivalence at the end of the first paragraph, for continuous homotopies, over any space `S`. The two maps can come from different forms and corners. `IsJointFrameMap` and `IsPairFrameMap` are the words of `Challenge.lean`. For two facets the projection in the text is the identity on the corner frames, so `M` is the map of the text.
- Both maps have the same corners. The first facet is any chosen facet `j0`. The deformation of the forms and of `p` is in the proof.
- Reader, against the printed text: `first_pair_frame_homotopic` SAME. `joint_iff_pair` STRONGER: an equivalence of the two conditions, for each choice.

## Remark after Example 8.4

Printed text:

> In general only the pairs with the first facet enter condition (b) of Step 8.c. If these pairs satisfy their conditions, so do all others. Indeed let $i,j\ge2$ be different. By (b) and the proof of Step 8.c we can deform $A_i$ and $A_j$ into $\bigl(x\mid\tau_x^{-1}\binom{0}{G}\bigr)$, with $x=x_i$ or $x_j$ and with constant matrices $G$, so that the directions of $x_i$ and $x_j$ stay as they are. With $F_i$ as reference facet the frame map of the pair $(F_i,F_j)$ is homotopic to $\gamma(A_i^{-1}A_j)$, by the comparison after (8.2), with $F_i$ in place of $F_1$. After the deformation this is a function of the two different points $x_i/|x_i|$ and $x_j/|x_j|$ of $S^3\setminus\{e_1\}\cong\mathbb R^3$. The space of two different points of $\mathbb R^3$ has the homotopy type of $S^2$, and $\pi_2(\mathrm{GL}_3(\mathbb R))=0$.

Status: proved. Lean: `MarkedFacets.Remarks.joint_iff_first_pairs`, `MarkedFacets.Remarks.condition_b_iff`, `MarkedFacets.Remarks.pairs_with_first_facet`, `MarkedFacets.Remarks.pairs_with_first_facet_regular`, `MarkedFacets.Remarks.pair_frame_homotopic`, `MarkedFacets.Remarks.pair_frame_exists`, `MarkedFacets.Remarks.two_points_homotopy_type`, `MarkedFacets.Remarks.two_points_homotopy_equiv`, `MarkedFacets.Remarks.sphere_gl_null`, `MarkedFacets.Remarks.remark_deformation`, `MarkedFacets.Remarks.remark_deformation_first_column_fixed`.

In `PairsWithFirst.lean`:

```lean
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5}
abbrev G3 : Type := {M : M3 // M.det ≠ 0}
abbrev P3 : Type := {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) // p.1 ≠ p.2}
theorem sphere_gl_null (f : C(sphere, G3)) : f.Nullhomotopic
def pairOf (F : S → ∀ j, V j → EV 5) (i j : J) : S → ∀ n : Fin 2, V (![i, j] n) → EV 5 := fun y n => F y (![i, j] n)
def listsOf (L : ∀ j, Set (Set (V j))) (i j : J) : ∀ n : Fin 2, Set (Set (V (![i, j] n))) := fun n => L (![i, j] n)
def PairCondition (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (i j : J) : Prop :=
  ∀ M, IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) M → MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M
theorem condition_b_iff (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {j : J} (h : j ≠ j0) :
    PairCondition L F j0 j ↔ NullG (Cts (I × S)) fun y => gam (A j y)
theorem joint_iff_first_pairs (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A ↔ NullPts j0 (fun j y => un (fcol (A j y))) ∧ ∀ j, j ≠ j0 → PairCondition L F j0 j
theorem pairs_with_first_facet (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} (hA : ∃ A, IsJointFrameMap (ContinuousFunctions S) L F j0 A) (H : ∀ j, j ≠ j0 → PairCondition L F j0 j) :
    ∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → PairCondition L F i j
theorem pairs_with_first_facet_regular {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
    {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily L F) (j0 : J) (H : ∀ j, j ≠ j0 → PairCondition L F j0 j) : ∀ i j, i ≠ j → PairCondition L F i j
```

In `CompletedSentences.lean`:

```lean
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5}
theorem two_points_homotopy_type : ∃ (r : C(P3, sphere)) (ι : C(sphere, P3)), (∀ p : P3, (r p).1 = (√(Remarks.nn (p.1.2 - p.1.1)))⁻¹ • (p.1.2 - p.1.1)) ∧ (∀ w : sphere, (ι w).1 = (0, w.1)) ∧
    (ι.comp r).Homotopic (ContinuousMap.id P3) ∧ (r.comp ι).Homotopic (ContinuousMap.id sphere)
theorem two_points_homotopy_equiv : Nonempty (ContinuousMap.HomotopyEquiv P3 sphere)
theorem pair_frame_homotopic (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMapFor F l a b c d j0 A)
    {i j : J} (ij : i ≠ j) {l' : Fin 2 → S → EV 5} (hc' : IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) l' (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)))
    {M : S → M3} (hM : IsPairFrameMapFor (pairOf F i j) l' (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) M) :
    HomotopicInGL3 M fun y => gam ((A i y)⁻¹ * A j y)
theorem pair_frame_exists (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {i j : J} (ij : i ≠ j) :
    IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) ∧
    ∃ M, IsPairFrameMapFor (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) M
```

In `RemarkDeformation.lean`:

```lean
def scaledBlock (r : ℝ) (G : M3) : M4 := !![-r, 0, 0, 0; 0, G 0 0, G 0 1, G 0 2; 0, G 1 0, G 1 1, G 1 2; 0, G 2 0, G 2 1, G 2 2]
noncomputable def framed (r : ℝ) (u : EV 4) (G : M3) : M4 := (PL.M5.rot u)ᵀ * scaledBlock r G
theorem remark_deformation {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) (bi : PairCondition L F j0 i) (bj : PairCondition L F j0 j)
    (ρi ρj : S → ℝ) (ci : Continuous ρi) (cj : Continuous ρj) (pi : ∀ y, 0 < ρi y) (pj : ∀ y, 0 < ρj y) :
    ∃ (Gi Gj : M3) (Hi Hj : I × S → M4), Gi.det ≠ 0 ∧ Gj.det ≠ 0 ∧ Continuous Hi ∧ Continuous Hj ∧ (∀ y, Hi (0, y) = A i y) ∧ (∀ y, Hj (0, y) = A j y) ∧
      (∀ y, Hi (1, y) = framed (ρi y) (un (fcol (A i y))) Gi) ∧ (∀ y, Hj (1, y) = framed (ρj y) (un (fcol (A j y))) Gj) ∧
      (∀ t y, un (fcol (Hi (t, y))) = un (fcol (A i y)) ∧ un (fcol (Hj (t, y))) = un (fcol (A j y))) ∧
      (∀ t y, (∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (Hi (t, y)) = ((1 - l) * √(fcol (A i y) ⬝ᵥ fcol (A i y)) + l * ρi y) • un (fcol (A i y))) ∧
        ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (Hj (t, y)) = ((1 - l) * √(fcol (A j y) ⬝ᵥ fcol (A j y)) + l * ρj y) • un (fcol (A j y))) ∧
      ∀ t y, Good (Hi (t, y)) ∧ Good (Hj (t, y)) ∧ un (fcol (Hi (t, y))) ≠ un (fcol (Hj (t, y))) ∧ (gam ((Hi (t, y))⁻¹ * Hj (t, y))).det ≠ 0
theorem remark_deformation_first_column_fixed {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) (bi : PairCondition L F j0 i) (bj : PairCondition L F j0 j) :
    ∃ (Gi Gj : M3) (Hi Hj : I × S → M4), Gi.det ≠ 0 ∧ Gj.det ≠ 0 ∧ Continuous Hi ∧ Continuous Hj ∧ (∀ y, Hi (0, y) = A i y) ∧ (∀ y, Hj (0, y) = A j y) ∧
      (∀ y, Hi (1, y) = framed (√(fcol (A i y) ⬝ᵥ fcol (A i y))) (un (fcol (A i y))) Gi) ∧ (∀ y, Hj (1, y) = framed (√(fcol (A j y) ⬝ᵥ fcol (A j y))) (un (fcol (A j y))) Gj) ∧
      (∀ t y, fcol (Hi (t, y)) = fcol (A i y) ∧ fcol (Hj (t, y)) = fcol (A j y)) ∧
      ∀ t y, Good (Hi (t, y)) ∧ Good (Hj (t, y)) ∧ un (fcol (Hi (t, y))) ≠ un (fcol (Hj (t, y))) ∧ (gam ((Hi (t, y))⁻¹ * Hj (t, y))).det ≠ 0
```

Differences and notes:

- The first sentence: `joint_iff_first_pairs` and `condition_b_iff`. The second sentence: `pairs_with_first_facet`, for continuous families over any space; `pairs_with_first_facet_regular` is the case of a regular family on a basic set.
- The homotopy from the frame map of the pair to `γ(A_i⁻¹ A_j)`: `pair_frame_homotopic`, also if one of the two is the first facet. `pair_frame_exists` says that the pair has a frame map with the given corners.
- The homotopy type of `S²`: `two_points_homotopy_type` names the two maps, and `two_points_homotopy_equiv` is the notion of Mathlib. `π₂(GL₃(ℝ)) = 0` is `sphere_gl_null`, for maps without a base point.
- The deformation of `A_i` and `A_j` to constant matrices `G` is `remark_deformation`: `S` is any topological space, `F` a continuous family of systems of at least two facets, `j0` the facet that the print calls 1; `j0, i, j` take the place of `1, i, j`. The joint frame map `A` is given (as in the print). Condition (b) is assumed for `i` and `j` only, as the pair condition `PairCondition L F j0 i` (equivalent to "`γ(A_i)` is homotopic to one constant" by `condition_b_iff`). `ρ` is any positive continuous function: `ρ_k = 1` gives the matrix `(u | τ_u⁻¹(0;G))`, `ρ_k = |x_k|` gives `(x_k | τ⁻¹(0;G))` with the first column fixed at all times (`remark_deformation_first_column_fixed`). The last clause (`γ(H_i⁻¹ H_j)` invertible) is what the next sentence of the print uses; it is not in the quoted words.
- Reader: `remark_deformation` STRONGER. `remark_deformation_first_column_fixed` SAME: the first columns stay fixed.
- Reader, against the printed text: `pair_frame_exists` WEAKER: only that the matrices exist; not that they are continuous, and not the homotopy. `pair_frame_homotopic` has the rest. `pairs_with_first_facet_regular` WEAKER: only regular families. `pairs_with_first_facet` has the rest.

## Section 10, the statement (∗)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> $(\ast)$ Let $S$ be a compact semialgebraic set, and let $F$ be a continuous family of systems of $m\ge2$ facets over $S$, with fixed face lists, whose joint frame map is homotopic to one constant. Then $F$ has an extension.

Status: proved. Lean: `MarkedFacets.Remarks.star`.

In `CompactFamilies.lean`:

```lean
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}
def HasExtension {S J : Type} [TopologicalSpace S] {V : J → Type} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (x : S → W → Fin 5 → ℝ) (e : ∀ j, V j → W), Continuous x ∧ (∀ y, IsFourPolytope (x y)) ∧ (∀ y y' Z, IsConeFace (x y) Z ↔ IsConeFace (x y') Z) ∧
    ∀ y, AreDisjointFacets (x y) e (F y)
theorem star [CompactSpace S] [T2Space S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) (j0 : J) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) : HasExtension F
```

Differences and notes:

- `HasExtension` has the words of the paper before (∗): a continuous family of `4`-polytopes with one face lattice that has the lists as pairwise disjoint facets.
- `S` is any compact Hausdorff space; the print has a compact semialgebraic set.
- `star_contractible` in the same file is not printed in the paper; the proof of `which_lists` uses it.

## Section 1.1, the shapes of small polygons

Printed text:

> With this convention all triangles have one shape, all quadrilaterals have one shape, and the pentagons have a family of shapes of dimension two.

Status: proved. Lean: `MarkedFacets.Remarks.triangles_one_shape`, `MarkedFacets.Remarks.quadrilaterals_one_shape`, `MarkedFacets.Remarks.quadrilateral_named`, `MarkedFacets.Remarks.pentagon_shapes`.

In `IntroSentences.lean`:

```lean
theorem triangles_one_shape {V W : Type} {v : V → Fin 2 → ℝ} {w : W → Fin 2 → ℝ} (cV : Nat.card V = 3) (hv : IsPolytope v) (hw : IsPolytope w) (σ : V ≃ W) : IsProjIso v w σ
theorem quadrilaterals_one_shape {v w : Fin 4 → Fin 2 → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) : ∃ σ : Fin 4 ≃ Fin 4, IsProjIso v w σ
theorem quadrilateral_named {V : Type} [Fintype V] {v : V → Fin 2 → ℝ} (cV : Fintype.card V ≤ 4) (hv : IsPolytope v) : ProjectivelyUnique v
```

In `PentagonFamily.lean`:

```lean
def br {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : ℝ := (w j 0 - w i 0) * (w k 1 - w i 1) - (w j 1 - w i 1) * (w k 0 - w i 0)
def FollowsBoundary (w : Fin 5 → Fin 2 → ℝ) : Prop := ∀ i : Fin 5, IsFace w {i, i + 1}
def pentagonSet : Set (Fin 2 → ℝ) := {y | 1 < y 1 ∧ y 1 < y 0}
theorem pentagon_shapes {P : Fin 5 → Fin 2 → ℝ} (hP : IsPolytope P) (hB : FollowsBoundary P) : IsOpen pentagonSet ∧ pentagonSet.Nonempty ∧ ∃ Θ : ShapeSpace P ≃ₜ pentagonSet, IsBiregular Θ
```

Differences and notes:

- `quadrilaterals_one_shape` is the reading without names: some bijection of the vertices is given by a projective map. `quadrilateral_named` is the reading with names: each polygon with at most four named vertices is projectively unique.
- "A family of shapes of dimension two" is read as: the shape space is homeomorphic, regularly in both directions, to a non-empty open set of the plane. In `pentagon_shapes` the names follow the boundary; that the vertices of each pentagon can be named in this way is not stated.

## Section 1.2, the type of the hull

Printed text:

> The combinatorial type of this convex hull changes during the turn (Figure 1(a)).

Status: proved. Lean: `MarkedFacets.Remarks.hull_type_changes`.

In `ExampleSentences.lean`:

```lean
def turnHull (u w : ℝ) : Fin 2 × Fin 4 → Fin 4 → ℝ := fun v => (![T0, T1 u w] : Fin 2 → Fin 4 → Fin 4 → ℝ) v.1 v.2
theorem hull_type_changes : ![(1 : ℝ), 0] ∈ circle ∧ ![(-1 : ℝ), 0] ∈ circle ∧ ∀ σ : Fin 2 × Fin 4 ≃ Fin 2 × Fin 4, ¬ IsCombIso (turnHull 1 0) (turnHull (-1) 0) σ
```

Differences and notes:

- The theorem compares the hulls at the points `(1, 0)` and `(-1, 0)` of the circle: no bijection of the eight vertices is a combinatorial isomorphism.

## Section 1.2, the hyperplane and the paraboloid

Printed text:

> The third one lies in the hyperplane $t=2\langle u,x\rangle-1$, which touches the paraboloid $t=|x|^2$ over the point $u$.

Status: proved. Lean: `MarkedFacets.Remarks.hyperplane_touches`.

In `ExampleSentences.lean`:

```lean
theorem hyperplane_touches (u : Fin 3 → ℝ) (hu : u ∈ sphere) (q : Fin 3 → ℝ) :
    (1 + 1 / 5 * u ⬝ᵥ q = 2 * u ⬝ᵥ (u + (1 / 10 : ℝ) • q) - 1) ∧ (∀ x : Fin 3 → ℝ, 2 * u ⬝ᵥ x - 1 ≤ x ⬝ᵥ x) ∧ ∀ x : Fin 3 → ℝ, 2 * u ⬝ᵥ x - 1 = x ⬝ᵥ x ↔ x = u
```

Differences and notes:

- Lean is stronger: the point is in the hyperplane for every `q`, not only for the four vertices. "Touches" means that the hyperplane is not above the paraboloid and meets it only over `u`.

## Section 1.3, basic sets

Printed text:

> A circle $u^2+w^2=1$, the open semicircle $u>0$, the whole space $\mathbb R^n$, and the single point $\sqrt2$, given by $y^2=2$ and $y>0$, are basic sets.

Status: proved. Lean: `MarkedFacets.Examples.circle_basic`, `MarkedFacets.Examples.half_basic`, `MarkedFacets.Remarks.space_basic`, `MarkedFacets.Remarks.sqrt_two_basic`, `MarkedFacets.Remarks.point_basic`.

In `Examples.lean`:

```lean
theorem circle_basic : IsBasic circle
theorem half_basic : IsBasic halfCircle
```

In `ExampleSentences.lean`:

```lean
theorem space_basic (n : ℕ) : IsBasic (Set.univ : Set (Fin n → ℝ))
theorem sqrt_two_basic : IsBasic {y : Fin 1 → ℝ | y 0 ^ 2 = 2 ∧ 0 < y 0} ∧ {y : Fin 1 → ℝ | y 0 ^ 2 = 2 ∧ 0 < y 0} = {fun _ => √2}
```

In `RemarkUnique.lean`:

```lean
theorem point_basic {x : ℝ} (hx : IsAlgebraic ℚ x) : IsBasic {y : Unit → ℝ | y () = x}
```

Differences and notes:

- `point_basic` is stronger than the print: the point of each real algebraic number is a basic set.
- Reader, against the printed text: `circle_basic` SAME. `point_basic` STRONGER: every real algebraic number.

## Section 1.3, stable equivalence

Printed text:

> This is a weaker relation: a line is stably equivalent to a point.

Status: proved. Lean: `MarkedFacets.Remarks.line_stably_point`.

In `ExampleSentences.lean`:

```lean
def IsRationalChange {ν μ : Type} (S : Set (ν → ℝ)) (T : Set (μ → ℝ)) : Prop := ∃ f : S ≃ T, IsRegularMap f ∧ IsRegularMap f.symm
def IsStableProjection {ν μ : Type} [Fintype μ] (S : Set (ν ⊕ μ → ℝ)) (T : Set (ν → ℝ)) : Prop :=
  (∃ E P : Finset (Option μ → MvPolynomial ν ℚ), S = {z | (fun i => z (.inl i)) ∈ T ∧
      (∀ φ ∈ E, MvPolynomial.aeval (fun i => z (.inl i)) (φ none) + ∑ j, MvPolynomial.aeval (fun i => z (.inl i)) (φ (some j)) * z (.inr j) = 0) ∧
      ∀ φ ∈ P, 0 < MvPolynomial.aeval (fun i => z (.inl i)) (φ none) + ∑ j, MvPolynomial.aeval (fun i => z (.inl i)) (φ (some j)) * z (.inr j)}) ∧
    ∀ x ∈ T, ∃ z ∈ S, (fun i => z (.inl i)) = x
inductive StablyEquivalent : ∀ {ν μ : Type}, Set (ν → ℝ) → Set (μ → ℝ) → Prop
  | change {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} : IsRationalChange S T → StablyEquivalent S T
  | projection {ν μ : Type} [Fintype μ] {S : Set (ν ⊕ μ → ℝ)} {T : Set (ν → ℝ)} : IsStableProjection S T → StablyEquivalent S T
  | symm {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} : StablyEquivalent S T → StablyEquivalent T S
  | trans {ν μ κ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} {U : Set (κ → ℝ)} : StablyEquivalent S T → StablyEquivalent T U → StablyEquivalent S U
theorem line_stably_point : StablyEquivalent (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 0 → ℝ)) ∧ IsEmpty ((Set.univ : Set (Fin 1 → ℝ)) ≃ₜ (Set.univ : Set (Fin 0 → ℝ)))
```

Differences and notes:

- `StablyEquivalent` follows the words of Section 1.8: it is generated by bijections that are regular in both directions and by projections whose fibres are given by linear equations and strict linear inequalities. The coefficients are polynomials in the base point with rational coefficients.
- "Weaker": the second part of `line_stably_point` says that a line is not homeomorphic to a point.

## Text after Theorem B, restriction maps are regular

Printed text:

> Conversely, every restriction map is regular in such coordinates, by Theorem C(ii).

Status: proved. Lean: `PT4.Mp.res_regular`.

In `Library/Polytopes/EveryRegularMapIsAFacetMap.lean`:

```lean
def ResRegular : Prop := ∀ (d r : ℕ) (I V : Type) [Finite V] (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V), IsPolytope q → IsPolytope v →
  ∀ (m n : Type) (S : Set (m → ℝ)) (T : Set (n → ℝ)) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T), Biregular Θ.toEquiv → Biregular Ψ.toEquiv → ∀ ρ, IsRes q v e ρ → RegMap fun x => Ψ (ρ (Θ.symm x))
theorem res_regular : ResRegular
```

Differences and notes:

- In `Library/Polytopes/EveryRegularMapIsAFacetMap.lean`. `Cls` is the shape space and `IsRes q v e ρ` says that `ρ` is the restriction map to the marked face. The dimensions are any, and the sets `S`, `T` need not be basic.
- The Lean statement was read without the proof and agrees with its description in words. It was not compared with this printed sentence.
- Reader, against the printed text: `res_regular` STRONGER: any two polytopes and any sets.

## Example after Theorem B, the map $t^2$

Printed text:

> For example, take $S=T=\mathbb R$ and $f(t)=t^2$. The theorem gives a $5$-polytope $P$ and a facet type $G$ whose shapes are both parametrized by the real line. The shape of $G$ with the parameter $y$ is the shape of the marked facet for exactly two shapes of $P$ if $y>0$, for exactly one if $y=0$, and for none if $y<0$. So all three cases occur for one face lattice.

Status: proved. Lean: `MarkedFacets.Remarks.square_map_counts`.

In `SquareMapCounts.lean`:

```lean
abbrev line : Set (Fin 1 → ℝ) := Set.univ
def pt (y : ℝ) : line := ⟨fun _ => y, trivial⟩
theorem square_map_counts :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin 5 → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ line) (Ψ : ShapeSpace G ≃ₜ line)
      (ρ : ShapeSpace P → ShapeSpace G), IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRestrictionMap G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧
      (∀ c, (Ψ (ρ c)).1 0 = (Θ c).1 0 ^ 2) ∧
      ∀ y : ℝ, (0 < y → {c | ρ c = Ψ.symm (pt y)}.ncard = 2) ∧ (y = 0 → {c | ρ c = Ψ.symm (pt y)}.ncard = 1) ∧ (y < 0 → {c | ρ c = Ψ.symm (pt y)} = ∅)
```

Differences and notes:

- Reader: `square_map_counts` SAME.
- `line` is the real line as a basic set, and `pt y` is its point `y`. `ρ` is the restriction map to the marked facet.

## Example after Corollary 1.1 (a pentagon carries numbers)

Printed text:

> For example, the four lines that join one vertex of a pentagon to the other four vertices have a cross ratio, and projective maps do not change it. Let $c\ne0,1$ be a real algebraic number and $d\ge4$. Corollary 1.1, applied to a repeated pyramid over a pentagon, gives a projectively unique $d$-polytope with a marked pentagon for which this cross ratio, for one order of the lines, is $c$ in every realization. Conversely, a cross ratio that is the same in all realizations of a polytope is algebraic, because by Tarski's theorem one of the realizations has algebraic coordinates.

Status: proved. Lean: `MarkedFacets.Remarks.crossRatio_unique`, `MarkedFacets.Remarks.crossRatio_det`, `MarkedFacets.Remarks.crossRatio_ne`, `MarkedFacets.Remarks.crossRatio_shape`, `MarkedFacets.Remarks.pentagon_with_cross_ratio`, `MarkedFacets.Remarks.constant_cross_ratio_algebraic`, `MarkedFacets.Remarks.pentagon_has_cross_ratio`.

In `PentagonCrossRatio.lean`:

```lean
variable {E : Type} [AddCommGroup E] [Module ℝ E]
def IsCrossRatio {E : Type} [AddCommGroup E] [Module ℝ E] (u : Fin 4 → E) (c : ℝ) : Prop :=
  LinearIndependent ℝ ![u 0, u 1] ∧ ∃ α β γ δ : ℝ, u 2 = α • u 0 + β • u 1 ∧ u 3 = γ • u 0 + δ • u 1 ∧
    α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0 ∧ α * δ ≠ β * γ ∧ c = β * γ / (α * δ)
def joins {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (e : Fin 5 → V) : Fin 4 → Fin d → ℝ := fun i => w (e i.succ) - w (e 0)
theorem crossRatio_unique {u : Fin 4 → E} {c c' : ℝ} (h : IsCrossRatio u c) (h' : IsCrossRatio u c') : c = c'
theorem crossRatio_det {u : Fin 4 → E} {c : ℝ} (h : IsCrossRatio u c) (f g : E →ₗ[ℝ] ℝ) :
    c * ((f (u 0) * g (u 3) - f (u 3) * g (u 0)) * (f (u 1) * g (u 2) - f (u 2) * g (u 1))) =
      (f (u 0) * g (u 2) - f (u 2) * g (u 0)) * (f (u 1) * g (u 3) - f (u 3) * g (u 1))
theorem crossRatio_ne {u : Fin 4 → E} {c : ℝ} (h : IsCrossRatio u c) : c ≠ 0 ∧ c ≠ 1
theorem crossRatio_shape {V : Type} {r d : ℕ} {G : Fin 5 → Fin r → ℝ} {w : V → Fin d → ℝ} {e : Fin 5 → V} {c : ℝ} (h : IsFaceWithShape G w e) (hc : IsCrossRatio (joins G id) c) : IsCrossRatio (joins w e) c
theorem pentagon_with_cross_ratio (d : ℕ) (hd : 4 ≤ d) (c : ℝ) (hc : IsAlgebraic ℚ c) (c0 : c ≠ 0) (c1 : c ≠ 1) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : Fin 5 → V) (G : Fin 5 → Fin 2 → ℝ), IsPolytope P ∧ ProjectivelyUnique P ∧ IsPolytope G ∧
      ∀ w : Realization P, IsFaceWithShape G w.1 e ∧ IsCrossRatio (joins w.1 e) c
theorem constant_cross_ratio_algebraic {V : Type} [Fintype V] {d : ℕ} {P : V → Fin d → ℝ} (hP : IsPolytope P) (e : Fin 5 → V) (c : ℝ) (h : ∀ w : Realization P, IsCrossRatio (joins w.1 e) c) : IsAlgebraic ℚ c
```

In `IntroSentences.lean`:

```lean
theorem pentagon_has_cross_ratio {V : Type} {G : V → Fin 2 → ℝ} (h : IsPolytope G) (e : Fin 5 ≃ V) : ∃ c, IsCrossRatio (joins G e) c
```

Differences and notes:

- The first sentence: `pentagon_has_cross_ratio`, for each pentagon, each vertex and each order of the other four. `crossRatio_unique` says that there is only one such number, `crossRatio_det` gives the formula with determinants, `crossRatio_ne` says that it is not 0 or 1, and `crossRatio_shape` says that it depends only on the shape (for any five points in any dimension).
- `pentagon_with_cross_ratio` is proved from Theorem A(i) for the pentagon itself. The way of the paper, Corollary 1.1 for a repeated pyramid, is not in the statement: it does not say that the pentagon is in a facet that is a repeated pyramid.
- `constant_cross_ratio_algebraic` is stronger than the print: any dimension and any five vertices. The printed reason, a realization with algebraic coordinates, is not in the statement.
- Reader, against the printed text: `crossRatio_unique` WEAKER: at most one value. `pentagon_has_cross_ratio` has the rest.

## Text after Theorem D, the hulls $X_t$

Printed text:

> The polytopes $X_y$ themselves can have many more realizations, and different points $y$ can give equivalent polytopes $X_y$. [...] On the other hand, the position of the facets can carry the parameter alone, while the shape of each facet stays the same. For $t>1$ let $X_t$ be the convex hull in $\mathbb R^4$ of the tetrahedra $\mathrm{conv}(0,e_1,e_2,e_3)\times\{0\}$ and $\mathrm{conv}(0,te_1,e_2,e_3)\times\{1\}$, where $e_1,e_2,e_3$ is the standard basis of $\mathbb R^3$. These hulls have one face lattice. Each tetrahedron has the same shape for all $t$, but the two together determine $t$.

Status: proved. Lean: `MarkedFacets.Remarks.hullX_hull`, `MarkedFacets.Remarks.hullX_polytope`, `MarkedFacets.Remarks.hullX_facets`, `MarkedFacets.Remarks.hullX_faces`, `MarkedFacets.Remarks.tetra_shape`, `MarkedFacets.Remarks.pair_determines`, `MarkedFacets.Remarks.example_X`, `MarkedFacets.Remarks.position_carries`, `MarkedFacets.Remarks.realizations_and_equivalent_members`.

In `TwoTetrahedra.lean`:

```lean
def tetra (t h : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, h], ![t, 0, 0, h], ![0, 1, 0, h], ![0, 0, 1, h]]
def hullX (t : ℝ) : Fin 2 × Fin 4 → Fin 4 → ℝ := fun v => (![tetra 1 0, tetra t 1] : Fin 2 → Fin 4 → Fin 4 → ℝ) v.1 v.2
def ray : Set (Fin 1 → ℝ) := {y | 1 < y 0}
theorem hullX_hull (t : ℝ) : convexHull ℝ (Set.range (hullX t)) = convexHull ℝ (convexHull ℝ (Set.range (tetra 1 0)) ∪ convexHull ℝ (Set.range (tetra t 1)))
theorem hullX_polytope {t : ℝ} (ht : 1 < t) : IsPolytope (hullX t)
theorem hullX_facets {t : ℝ} (ht : 1 < t) (j : Fin 2) : IsFacet (hullX t) {v | v.1 = j}
theorem hullX_faces {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (Z : Set (Fin 2 × Fin 4)) : IsFace (hullX t) Z ↔ IsFace (hullX t') Z
theorem tetra_shape {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (j : Fin 2) : IsProjIso (fun i => hullX t (j, i)) (fun i => hullX t' (j, i)) (Equiv.refl _)
theorem pair_determines {t t' : ℝ} (ht : 1 < t) (h : IsProjIso (hullX t) (hullX t') (Equiv.refl _)) : t = t'
theorem example_X (t t' : ℝ) (ht : 1 < t) (ht' : 1 < t') : (IsPolytope (hullX t) ∧ ∀ j, IsFacet (hullX t) {v | v.1 = j}) ∧ (∀ Z, IsFace (hullX t) Z ↔ IsFace (hullX t') Z) ∧
    (∀ j, IsProjIso (fun i => hullX t (j, i)) (fun i => hullX t' (j, i)) (Equiv.refl _)) ∧ (IsProjIso (hullX t) (hullX t') (Equiv.refl _) ↔ t = t')
theorem position_carries : ∃ (V : Type) (_ : Fintype V) (P : V → Fin 4 → ℝ) (e : Fin 2 × Fin 4 → V) (Θ : ShapeSpace P ≃ₜ ray), IsPolytope P ∧ Function.Injective e ∧ IsBiregular Θ ∧ (∀ j, IsFacet P (e '' {v | v.1 = j})) ∧
    (∀ w : Realization P, IsProjIso (hullX ((Θ (classOf w)).1 0)) (fun v => w.1 (e v)) (Equiv.refl _)) ∧
    ∀ w w' : Realization P, IsProjIso (fun v => w.1 (e v)) (fun v => w'.1 (e v)) (Equiv.refl _) → classOf w = classOf w'
```

In `IntroSentences.lean`:

```lean
theorem realizations_and_equivalent_members :
    ∃ X : ray → Fin 2 × Fin 4 → Fin 4 → ℝ, IsBasic ray ∧ (∃ y y' : ray, y ≠ y') ∧ (∀ y, IsPolytope (X y)) ∧ (∀ y y', IsCombIso (X y) (X y') (Equiv.refl _)) ∧ (∀ a k, IsRegularOn ray fun y => X y a k) ∧
      (∀ y j, IsFacet (X y) {v | v.1 = j}) ∧ (∀ y y', IsProjIso (X y) (X y') (Equiv.refl _)) ∧
      ∀ y, ∃ R : Set.Ioi (1 : ℝ) → Realization (X y), (∀ t t', IsProjIso (R t).1 (R t').1 (Equiv.refl _) → t = t') ∧ ∀ t, t.1 ≠ 2 → ∀ y', ¬ IsProjIso (R t).1 (X y') (Equiv.refl _)
```

Differences and notes:

- `example_X` is the example as a whole. `pair_determines` is stronger than the print: `t'` is any real number. "Determine `t`" is for the tetrahedra with the names of their vertices, as in the definition of shape in the paper.
- `position_carries` makes the first sentence of the example exact: Theorem D for the family `X_t` gives one polytope whose shape space is the ray `t > 1`. The shape of each marked facet is constant by `tetra_shape`.
- `realizations_and_equivalent_members`: the printed "can" is read as "there is a family". The family of the theorem is constant.

## Section 7.1, marked faces that may touch

Printed text:

> *Marked faces that may touch.* The marked faces may also have common vertices. [...]
>
> Let $d\ge4$, let $S'\to S$ be a model of a non-empty basic set (Definition 1.5), and let $X_y$, $y\in S$, be $d$-polytopes with the same names and the same faces whose coordinates are regular on $S'$. Mark some faces of the $X_y$, which may meet in any way. Suppose that for one $y$ the boundary of $X_y$ without the marked faces is connected and not empty, and that each vertex of a marked face lies in its closure. Then for each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, a model $\theta\colon S''\to S$ and a homeomorphism $\Theta'\colon\mathcal M(P)\to S''$, regular in both directions, such that in every realization $w$ of $P$ one linear bijection of $\mathbb R^{d+1}$ takes the vectors $(a,1)$ of all marked vertices $a$ of $X_y$, $y=\theta(\Theta'([w]))$, to positive multiples of the corresponding vectors of $w$. The marked faces and their faces are faces of $P$, with the same names. The statement does not say when such a family $X_y$ exists.

Status: proved. Lean: `MarkedFacets.Marked.Touching.touching_faces`.

In `TouchingFaces.lean`:

```lean
def boundaryWithout {A J : Type} {d : ℕ} (X : A → Fin d → ℝ) (B : J → Set A) : Set (Fin d → ℝ) :=
  frontier (convexHull ℝ (Set.range X)) \ ⋃ j, convexHull ℝ (X '' B j)
theorem touching_faces (d : ℕ) (hd : 4 ≤ d) {ν ν' : Type} [Fintype ν] [Fintype ν'] {S : Set (ν → ℝ)} {S' : Set (ν' → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (hS' : IsBasic S') (θ : S' ≃ₜ S) (hθ : IsRegularMap θ)
    {A : Type} [Fintype A] {X : S → A → Fin d → ℝ} (reg : ∀ a k, IsRegularOn S' fun y' => X (θ y') a k) (pol : ∀ y, IsPolytope (X y)) (same : ∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z)
    {J : Type} [Nonempty J] {B : J → Set A} (hB : ∀ j, (B j).Nonempty) (face : ∀ y j, IsFace (X y) (B j))
    (free : ∃ y, IsConnected (boundaryWithout (X y) B) ∧ ∀ j, ∀ a ∈ B j, X y a ∈ closure (boundaryWithout (X y) B)) (N : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : {a // ∃ j, a ∈ B j} → U) (ν'' : Type) (_ : Fintype ν'') (S'' : Set (ν'' → ℝ)) (η : S'' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S''),
      IsPolytope P ∧ N < Fintype.card U ∧ Function.Injective e ∧ (∀ y j, ∀ Z ⊆ B j, IsFace P (e '' {a | a.1 ∈ Z}) ↔ IsFace (X y) Z) ∧ IsBasic S'' ∧ IsRegularMap η ∧ IsBiregular Θ' ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : {a // ∃ j, a ∈ B j} → ℝ),
        ∀ a, 0 < k a ∧ T (1, X (η (Θ' (classOf w))) a.1) = k a • ((1, w.1 (e a)) : ℝ × (Fin d → ℝ))
```

Differences and notes:

- There is at least one marked face, and none is empty. The marked faces are sets `B j` of names, and `free` is the condition on the boundary, for one `y`.
- The sentence on the faces of the marked faces is an equivalence in Lean: a set of vertices of a marked face is a face of `P` if and only if it is a face of `X_y`. One injective map `e` serves for all realizations.
- Vectors are `(1, a)` and not `(a, 1)`. The last sentence of the passage is a remark and has no Lean statement.
- The proof is in `TouchingFaceSteps/`.
- Reader, against the printed text: SAME.

## Section 1.5, regular functions are semialgebraic

Printed text:

> Regular functions and square roots of positive regular functions are semialgebraic.

Status: proved. Lean: `PT4.Jk.expl_sa`.

In `Library/TwoPolygonsJointAll/OnlyIf.lean`:

```lean
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}
theorem expl_sa {f : Basic E H → ℝ} (h : Expl E H f) : SAlg (Grf f)
```

Differences and notes:

- Reader: `expl_sa` STRONGER: also sums, products, inverses and real algebraic constants, not only the two printed kinds.
- `Expl E H` is the set of the functions on the basic set of `E` and `H` that are built from regular functions and real algebraic constants by sums, products, inverses and square roots of positive functions. `Grf f` is the graph of `f`, and `SAlg` says that a set is semialgebraic.

## Section 1.5, a model of a point

Printed text:

> For example, $\{\sqrt2\}$ is a model of $\{0\}$, and the only point of the first set is not rational.

Status: proved. Lean: `MarkedFacets.Marked.root_two_model`.

In `ShortSentences.lean`:

```lean
noncomputable def rootTwo : Set (Fin 1 → ℝ) := {fun _ => √2}
def zeroPoint : Set (Fin 1 → ℝ) := {fun _ => 0}
theorem root_two_model : ∃ θ : rootTwo ≃ₜ zeroPoint, IsModel θ ∧ (∀ y ∈ rootTwo, Irrational (y 0)) ∧ (∀ y ∈ zeroPoint, y 0 = ((0 : ℚ) : ℝ)) ∧ ¬ IsRegularMap θ.symm
```

Differences and notes:

- Reader: `root_two_model` SAME. Both sets are in `ℝ^1`.
- The theorem also says that the inverse of the model map is not regular; the text says one sentence before that this can occur.

## Section 1.5, the space of the values of the joint frame map

Printed text:

> The first facet serves as a frame of reference. Each other facet gives a direction, namely that from the mean of the centres of all the facets to its own centre, and three independent vectors. All directions together form a three-sphere, and no two facets have the same one (Step 8.a). Without the direction of the first facet the sphere is an $\mathbb R^3$. The other facets thus give different points of $\mathbb R^3$, each with three vectors. So up to homotopy the space is
>
> $$\mathcal C_{m-1}(\mathbb R^3)\times\mathrm{GL}_3(\mathbb R)^{m-1},$$
>
> where $\mathcal C_{m-1}(\mathbb R^3)$ is the space of all lists of $m-1$ different points of $\mathbb R^3$, one of the configuration spaces of Fadell and Neuwirth [17] (Step 8.c).

Status: proved. Lean: `MarkedFacets.Marked.frameSpace_homotopy_equiv`.

In `Library/MarkedFacetSteps/PointsFrames.lean`:

```lean
noncomputable def un (x : EV 4) : EV 4 := (√(x ⬝ᵥ x))⁻¹ • x
def fcol (B : M4) : EV 4 := fun a => B a 0
noncomputable def gam (B : M4) : M3 := cg (un (fcol B)) B
```

In `FrameSpaceType.lean`:

```lean
variable {J : Type} (j0 : J)
noncomputable def ster (u : Fin 4 → ℝ) : Fin 3 → ℝ := fun k => (1 - u 0)⁻¹ * u k.succ
abbrev Conf (K : Type) : Type := {x : K → Fin 3 → ℝ // Function.Injective x}
abbrev GL3 : Type := {M : Matrix (Fin 3) (Fin 3) ℝ // M.det ≠ 0}
theorem frameSpace_homotopy_equiv : ∃ e : ContinuousMap.HomotopyEquiv (FrameSpace j0) (Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)),
    ∀ (B : FrameSpace j0) (j : {j // j ≠ j0}), (e B).1.1 j = ster (un (fcol (B.1 j))) ∧ ((e B).2 j).1 = gam (B.1 j)
```

Differences and notes:

- Reader: `frameSpace_homotopy_equiv` STRONGER: the homotopy type in the text, for each index set `J`, with the map given by formulas.
- `FrameSpace j0` (`Definitions.lean`, shown at Definition 8.1) is the space of the values. The names of the other facets are the `j ≠ j0`. `Conf K` is the space of the lists of different points of `ℝ^3` with the names `K`.
- `ster` is the stereographic map from the point `e_1`, and `gam` is the `γ` of Step 8.c.
- The printed sentences on the directions describe the first columns of the frame matrices: `fcol` is this column, and `un` makes it a unit vector. That no two facets have the same direction is Step 8.a.

## Section 12, the case d = 4 (comparison with Theorems E, F and G)

Printed text (the first sentence is in Section 12.1, the rest in Section 12.6):

> [...] For $d=4$ a corner $(a;b,c',d')$ is the vertex flag $a,b,c',d'$ for the flag $a<ab<A<F_j$, so these are the definitions of Section 8.2. [...]
>
> *The case $d=4$.* Now let $d=4$. A corner $(a;b,c',d')$ of a facet is the vertex flag $a,b,c',d'$ (Section 12.1). So the joint frame maps of Section 8.2 are among those of Theorem H, and Theorems E, F and G follow from it.
>
> *Proof of Theorem E.* Let $F$ be realized. By Theorem H its joint frame map is homotopic to one constant by a semialgebraic homotopy, for each continuous semialgebraic choice of the forms $\ell_j$ and each choice of the corners. By Step 8.b it is then homotopic to one constant for each choice of continuous forms and of corners.
>
> *Proof of Theorem F.* Let $m=2$, let the forms $\ell_1,\ell_2$ be continuous and semialgebraic, and let $M$ be the frame map. We compare $M$ with $\Omega=(1,A_2)$. The point $p$ is the mean of $c_1$ and $c_2$, so $c_2-p=-(c_1-p)$, and the first column of $A_2$ is $-e_1$. On $\ker\sigma$ we have $\ell_2=-\ell_1$. So the last three vectors of $M_1$ and those of $M_2$ are in $V_1\cap V_2$, and by (8.2) $A_2=(-1)\oplus M$.
>
> If a semialgebraic homotopy $M^t$ in $\mathrm{GL}_3(\mathbb R)$ joins $M$ to one constant, then $(1,(-1)\oplus M^t)$ is a semialgebraic homotopy in $\mathcal W_2$ from $\Omega$ to one constant. Conversely, let $(1,B^t)$ be a semialgebraic homotopy in $\mathcal W_2$ from $\Omega$ to one constant. With the map $\gamma$ of Section 8.2, $\gamma(B^t)$ is a semialgebraic homotopy in $\mathrm{GL}_3(\mathbb R)$ from $M$ to one constant. So Theorem H for $d=4$ and $m=2$ gives the first statement. If $S$ is compact and some homotopy joins $M$ to one constant, the same formula gives a homotopy from $\Omega$ to one constant, and the last sentence of Theorem H applies.
>
> *Proof of Theorem G.* (a) "Only if" is Theorem E. "If", without a model, is the last sentence of Theorem H.
>
> (b) The equivalence is the one of Theorem H. Now let $h\colon S\times[0,1]\to S$ be a semialgebraic homotopy from the identity to a constant map. If the forms are continuous and semialgebraic, $(y,t)\mapsto\Omega(h(y,t))$ is a semialgebraic homotopy from $\Omega$ to one constant. So each regular family on $S$ is realized. The proof does not use that $F$ is bounded.

Status: proved. Lean: `MarkedFacets.Marked.StepTwelve.corner_flag`, `MarkedFacets.Marked.StepTwelve.semialgebraic_homotopy`, `MarkedFacets.Marked.StepTwelve.contains_E`, `MarkedFacets.Marked.StepTwelve.contains_F`, `MarkedFacets.Marked.StepTwelve.contains_G_a`, `MarkedFacets.Marked.StepTwelve.contains_G_b`, `MarkedFacets.Marked.StepTwelve.contraction_realized`, `MarkedFacets.Marked.StepTwelve.corner_is_vertex_flag`, `MarkedFacets.Marked.StepTwelve.corners_iff_vertex_flags`, `MarkedFacets.Marked.StepTwelve.corners_iff_vertex_flags_continuous`, `MarkedFacets.Marked.StepTwelve.pairs_iff_vertex_flags`, `MarkedFacets.Marked.StepTwelve.pairs_iff_vertex_flags_continuous`, `MarkedFacets.Marked.CompactEveryDimension.compact_every_dimension`, `MarkedFacets.Marked.CompactEveryDimension.exactly_four`.

In `StepTwelveFour.lean`:

```lean
theorem corner_is_vertex_flag {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} (h : IsFacetList 4 L g) {a b c d : A} (k : IsCorner L a b c d) : IsVertexFlag L ![a, b, c, d]
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {j0 : J}
theorem corners_iff_vertex_flags {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y))
    {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (SemialgebraicFunctions S) L F j0 A) {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A' : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v j0 A') :
    Challenge.HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A'
theorem corners_iff_vertex_flags_continuous {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y))
    {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (ContinuousFunctions S) L F l v) {A' : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v j0 A') :
    Challenge.HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A'
variable {D : ℕ}
variable {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem pairs_iff_vertex_flags {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M)
    {l : Fin 2 → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A' : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v 0 A') :
    MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M ↔ HomotopicToOneConstant 0 (SemialgebraicHomotopies S) A'
theorem pairs_iff_vertex_flags_continuous {S : Type} [TopologicalSpace S] {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (ContinuousFunctions S) L F M)
    {l : Fin 2 → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (ContinuousFunctions S) L F l v) {A' : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v 0 A') :
    MatrixHomotopicToOneConstant (ContinuousFunctions (I × S)) M ↔ HomotopicToOneConstant 0 (ContinuousFunctions (I × S)) A'
```

In `StepTwelveContains.lean`:

```lean
theorem corner_flag {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} (h : IsFacetList 4 L g) {a b c d : A} (k : IsCorner L a b c d) :
    ∃ Z, IsTwoFace L Z ∧ ({a} : Set A) ∈ L ∧ ({a, b} : Set A) ∈ L ∧ Z ∈ L ∧ Set.univ ∈ L ∧ ({a} : Set A) ⊂ {a, b} ∧ ({a, b} : Set A) ⊂ Z ∧ Z ⊂ Set.univ ∧ b ∉ ({a} : Set A) ∧ (c ∈ Z ∧ c ∉ ({a, b} : Set A)) ∧ d ∉ Z
variable {ν J : Type} [Finite ν] [Fintype J] {S : Set (ν → ℝ)} {j0 : J}
theorem semialgebraic_homotopy (cS : IsCompact S) (hS : IsSemialgebraic S) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A) : HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A
def TheoremHFour : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily 4 L F → ∀ j0 : J,
    (IsRealized 4 F ↔ ∃ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v ∧ IsFrameMap (d := 4) F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
    ((∃ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v ∧ IsFrameMap (d := 4) F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) →
      ∀ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v → IsFrameMap (d := 4) F l v j0 A → HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A)
theorem theorem_H_four : TheoremHFour
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {j0 : J}
theorem contains_E (T : TheoremHFour) : Challenge.Theorem_E
theorem contains_F (T : TheoremHFour) : Challenge.Theorem_F
theorem contains_G_a (T : TheoremHFour) : Solution.TheoremGaWithModels
theorem contains_G_b (T : TheoremHFour) : Challenge.Theorem_G_b
theorem contraction_realized (T : TheoremHFour) (hS : IsBasic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : Challenge.IsRegularFamily L F)
    {c : I × S → S} {y0 : S} (hc : ∀ i, (fun x => (c x).1 i) ∈ SemialgebraicHomotopies S) (c0 : ∀ y, c (0, y) = y0) (c1 : ∀ y, c (1, y) = y) : Challenge.IsRealized F
```

In `SolutionSystems.lean`:

```lean
def TheoremGaWithModels : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → IsCompact S → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A)) ∧
      (ContractibleSpace S → IsRealized F)
```

Differences and notes:

- Version 1 had a shorter text here, without the three proofs. The verdicts of the reader below are for the text of version 1; the new text was not read against the Lean statements by a second reader.
- "Without a model" in Theorem G (a) is `compact_every_dimension`, and `exactly_four` says that for `d = 4` it is the notion of Theorem G (a). Both are in `CompactExactEveryDimension.lean`; the entry of Theorem H has their statements.
- For a compact `S` the proofs of `contains_F` and `contains_G_a` use Step 8.d and Theorem H without its last sentence; the print uses the last sentence of Theorem H.
- Reader, `StepTwelveContains.lean`: `corner_flag`, `contains_E` and `contraction_realized` SAME. `contains_F`, `contains_G_a` and `contains_G_b` SAME for the theorem each one names; together the last two cover Theorem G, without the words "without a model". `semialgebraic_homotopy` SAME for compact S; the closed case is Step 8.d, which has its own entry.
- Reader: the five theorems of `StepTwelveFour.lean` are WEAKER, each alone and together: they compare the maps of corners and of vertex flags, for one facet list and for two facets. The words that they leave out are in `StepTwelveContains.lean`.
- The sentence on corners: `corner_flag` (with the flag) and `corner_is_vertex_flag`. The proofs of the three theorems: `contains_E`, `contains_F`, `contains_G_a` and `contains_G_b` deduce the four statements of `Challenge.lean`, that of Theorem G (a) without the words "without a model", from the statement of Theorem H for `d = 4` (`TheoremHFour`; `theorem_H_four` says that it is `joint_every_dimension` with `d = 4`). Step 8.d for lists of matrices: `semialgebraic_homotopy`. The part of the proof of (b) on a contraction: `contraction_realized`.
- `contains_G_a` proves `TheoremGaWithModels` (`SolutionSystems.lean`): Theorem G (a) without the words "without a model", so "realized" allows a model of `S`; "without a model" is the last sentence of Theorem H, `compact_every_dimension` in the entry of that theorem, and `exactly_four` says that for `d = 4` it has the meaning of Theorem G(a). `TheoremHFour` does not have this sentence.
- `corner_flag`: A is the 2-face `Z`. `L` is the list of the vertex sets of the faces of F_j, so "a < ab < A < F_j" are the four members of `L` with three proper inclusions, and the last three clauses say that a, b, c', d' is a vertex flag for this flag.
- `semialgebraic_homotopy`: S is a compact semialgebraic set, and A is any list of semialgebraic maps. The constant can be another one, as in Step 8.d. For S that is not compact, Step 8.d is `MarkedFacets.sa_homotopy`; this case is not here, and Theorems E, F and G do not need it.
- `contraction_realized`: d = 4, with the statement of Theorem H for d = 4 as the hypothesis. `c` is a continuous map [0,1] × S → S with semialgebraic graph, c(0, y) = y₀ and c(1, y) = y. No condition says that F is bounded. "Realized" is the word of Theorem H (a model of S is allowed).
- `corners_iff_vertex_flags`: `S` is any semialgebraic set and `F` any tame family of systems of facets of 4-polytopes, realized or not, regular or not. `A` is a joint frame map for any tame forms and corners in the words of Theorems E and G (`IsJointFrameMap`), `A'` for any other tame forms and any vertex flags in the words of Theorem H. The two forms of "homotopic to one constant" are those of the two statement files.
- `pairs_iff_vertex_flags`: `M` is the frame map of the pair in the words of Theorem F, for any tame forms and corners; `A'` is the joint frame map in the words of Theorem H, for any other tame forms and any vertex flags, with the first facet `0`. `S` is any semialgebraic set and `F` any tame family of systems of two facets, realized or not.

## Section 8.4, families that are only continuous

Printed text (the sentences after Step 12.b, and the text of Section 8.4):

> The proofs of Steps 12.a and 12.b use only that the data are continuous in $y$, and no property of $S$. So they also hold for a family $X_y$ over any topological space whose vertex vectors are only continuous in $y$, with continuous forms $\ell_j$: then the joint frame map is homotopic to one constant.
>
> *Families with one lattice.* Let $X_y$ be a family of $4$-polytopes with one face lattice, over any topological space, with vertex vectors that are continuous in $y$, and let $F_1,\dots,F_m$, $m\ge2$, be pairwise disjoint facets of the $X_y$. Then their joint frame map is homotopic to one constant. This is proved in Section 12.1 for every dimension $d\ge4$: in Step 12.b the centres of the facets move, together with their frames, along the boundary of the polytope to one small region. Version 1 had here a separate proof for $d=4$, in Steps 8.e to 8.g; these letters are not used again.

Status: proved. Lean: `MarkedFacets.Marked.StepTwelve.walk_continuous`, `MarkedFacets.disjoint_facets`.

In `WalkContinuous.lean`; `IsPolytopeList`, `AreDisjointFacets` and `facesOf` are in the entry of Step 12.b:

```lean
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
theorem walk_continuous {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (d : ℕ) [NeZero d] (hd : 4 ≤ d) {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U}
    {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, Continuous fun y => x y u a) (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, Continuous fun y => F y j v a)
    {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v)) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (ch : IsChoice (ContinuousFunctions S) (fun j => facesOf P (e j)) F l v)
    {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A
```

Differences and notes:

- `walk_continuous` has every `d ≥ 4` and any topological space `S`. The vertex vectors `x y` are continuous in `y`, with one face list `P`. The vectors of the marked facets are continuous positive multiples of the vertex vectors. The conclusion holds for each choice of continuous forms and of vertex flags. The homotopy is in `W_m`.
- `disjoint_facets` is the theorem for `d = 4` of version 1 (Step 8.g). Its statement is in the entry of that step. It has the corners of Section 8.2 in place of the vertex flags.
- The part of the first sentence that speaks of the printed proofs is not a statement in Lean.
- No second reader has read `walk_continuous`.

## Sections 1.5 and 12.1, the joint frame map in every dimension

Printed text:

> The systems are the same as the lists of vertices of $m$ disjoint facets of $4$-polytopes (Section 8.1). [Section 1.5.]
>
> Let $E=\mathbb R^{d+1}$, and let $(F_1,\dots,F_m)$ be a system of $m\ge2$ facets with forms $\ell_j$. Section 8.1 holds with $d$, $d-1$ and $d+1$ in place of $4$, $3$ and $5$: the systems are the lists of vertices of $m$ pairwise disjoint facets of $d$-polytopes, and the $\ell_j$ are unique up to positive factors. [Section 12.1.]
>
> Again the first facet is the frame of reference, and each other facet gives a direction and $d-1$ independent vectors. So the joint frame map $\Omega\colon S\to\mathcal W_m$ now has lists of invertible $d\times d$ matrices as values (Section 12.1).
>
> $$M_j=(c_j-p,\ v_1-v_0,\ \dots,\ v_{d-1}-v_0),\qquad M_j=M_1A_j .$$ [Section 12.1.]
>
> So $\Omega=(A_1,\dots,A_m)$ is a map into the space $\mathcal W_m$ of the lists $(B_1,\dots,B_m)$ of invertible $d\times d$ matrices with $B_1=1$ such that for $i\ne j$ the first column of $B_i$ is not a positive multiple of the first column of $B_j$. This is the *joint frame map*. [Section 12.1.]

Status: proved. Lean: `MarkedFacets.Marked.EveryDimension.joint_frame_map_exists`, `MarkedFacets.Marked.EveryDimension.joint_frame_map_continuous`, `MarkedFacets.Marked.EveryDimension.frame_map_class`, `MarkedFacets.Marked.EveryDimension.tame_joint_frame_map`, `MarkedFacets.Marked.EveryDimension.frame_map_of_class`, `MarkedFacets.Marked.EveryDimension.frame_map_continuous_of_continuous`, `MarkedFacets.Marked.EveryDimension.position_forms_unique_every_dimension`, `MarkedFacets.Marked.EveryDimension.systems_every_dimension`, `MarkedFacets.Marked.EveryDimension.systems_every_dimension_cones`, `MarkedFacets.Marked.EveryDimension.which_lists_every_dimension`.

In `JointEveryDimension.lean`:

```lean
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem joint_frame_map_exists (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    ∀ (C : Set (S → ℝ)) l v, IsChoice C L F l v → ∃ A, IsFrameMap F l v j0 A ∧ (∀ A', IsFrameMap F l v j0 A' → A' = A) ∧ ∀ y, InW j0 fun j => A j y
```

In `JointFrameContinuous.lean`:

```lean
theorem joint_frame_map_continuous (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    (∀ l v, IsChoice {f : S → ℝ | Continuous f} L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j) ∧
    ∀ l v, IsChoice (SemialgebraicFunctions S) L F l v → ∀ A, IsFrameMap F l v j0 A → ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S
theorem frame_map_class (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J)
    {C : Set (S → ℝ)} (h : FunCls C) (hC : ∀ j v a, (fun y => F y j v a) ∈ C) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice C L F l v) {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A)
    (j : J) (a b : Fin d) : (fun y => A j y a b) ∈ C
```

In `TameFrameMap.lean`:

```lean
theorem tame_joint_frame_map (d : ℕ) [NeZero d] (hS : IsSemialgebraic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S)
    (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    ∀ l v, IsChoice (SemialgebraicFunctions S) L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ (∀ j a b, (fun y => (A y).1 j a b) ∈ SemialgebraicFunctions S) ∧
        IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j
theorem frame_map_of_class (d : ℕ) [NeZero d] [Nonempty S] (J2 : 2 ≤ Fintype.card J) {C : Set (S → ℝ)} (hC : FunCls C) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (cF : ∀ j v a, (fun y => F y j v a) ∈ C) (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice C L F l v) ∧
    ∀ l v, IsChoice C L F l v → ∃ A : J → S → Matrix (Fin d) (Fin d) ℝ, IsFrameMap F l v j0 A ∧ (∀ A', IsFrameMap F l v j0 A' → A' = A) ∧ (∀ y, InW j0 fun j => A j y) ∧ ∀ j a b, (fun y => A j y a b) ∈ C
theorem frame_map_continuous_of_continuous (d : ℕ) [NeZero d] [TopologicalSpace S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (cF : Continuous F) (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice {f : S → ℝ | Continuous f} L F l v) ∧
    ∀ l v, IsChoice {f : S → ℝ | Continuous f} L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j
```

In `SystemsEveryDimension.lean`:

```lean
def IsConeFace {n : ℕ} {W : Type} (x : W → Fin n → ℝ) (Z : Set W) : Prop := ∃ q : Fin n → ℝ, (∀ w ∈ Z, q ⬝ᵥ x w = 0) ∧ ∀ w, w ∉ Z → 0 < q ⬝ᵥ x w
structure IsPolytopeCone (d : ℕ) {W : Type} (x : W → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = d + 1
  pointed : IsConeFace x ∅
  vertices : ∀ w, IsConeFace x {w}
def IsConeFacet {n : ℕ} {W : Type} (x : W → Fin n → ℝ) (Z : Set W) : Prop := IsConeFace x Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsConeFace x Z' → Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z
variable {J : Type} {V : J → Type} {d : ℕ}
def AreDisjointFacetsOfAPolytope (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (w : U → Fin d → ℝ) (e : ∀ j, V j → U), IsPolytope w ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFacet w (Set.range (e j))) ∧ (∀ j Z, IsFace w (e j '' Z) ↔ Z ∈ L j) ∧
    ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • F j v
def AreDisjointFacetsOfACone (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (x : U → Fin (d + 1) → ℝ) (e : ∀ j, V j → U), IsPolytopeCone d x ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsConeFacet x (Set.range (e j))) ∧ (∀ j Z, IsConeFace x (e j '' Z) ↔ Z ∈ L j) ∧ ∀ j v, x (e j v) = F j v
theorem position_forms_unique_every_dimension [Fintype J] (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsSystem d L F) {l : J → Fin (d + 1) → ℝ}
    (h : ArePositionForms F l) (l' : J → Fin (d + 1) → ℝ) : ArePositionForms F l' ↔ ∃ t : J → ℝ, ∀ j, 0 < t j ∧ l' j = t j • l j
variable [Fintype J] [∀ j, Fintype (V j)]
theorem systems_every_dimension (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} : IsSystem d L F ↔ AreDisjointFacetsOfAPolytope d L F
theorem systems_every_dimension_cones (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} : IsSystem d L F ↔ AreDisjointFacetsOfACone d L F
theorem which_lists_every_dimension (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (hF : ∀ j, IsFacetList d (L j) (F j)) :
    AreDisjointFacetsOfAPolytope d L F ↔ ∃ l, ArePositionForms F l
```

The definitions are at Theorem H. `S` is a set in a space `ν → ℝ` in `tame_joint_frame_map`, any type in `frame_map_of_class`, and any topological space in `frame_map_continuous_of_continuous`.

Differences and notes:

- Reader: `tame_joint_frame_map` STRONGER than Section 12.1. For each tame family of systems with fixed face lists over a non-empty semialgebraic set `S`, tame forms and vertex flags exist, and for each choice of them there is exactly one joint frame map. It is a continuous map into `W_m` with tame entries. It holds for each `d ≥ 1`; the paper has `d ≥ 4`.
- Reader: `joint_frame_map_continuous` STRONGER than Section 1.5, for regular families over a basic set. It is WEAKER than Section 12.1, because it does not have the tame families that are not regular and the sets `S` that are not basic. `tame_joint_frame_map` has these.
- Reader: `frame_map_class` STRONGER than Section 1.5 and WEAKER than Section 12.1, for the same reason. `frame_map_of_class` STRONGER: each class of functions with the listed closure properties and each non-empty set `S`.
- Reader: `frame_map_continuous_of_continuous` STRONGER than the definition of the joint frame map in Section 8.2: each `d ≥ 1` and each non-empty space `S`. For `d = 4` a corner is a vertex flag.
- Reader: `joint_frame_map_exists` WEAKER: the continuity of the map is not stated. The theorem gives the matrices at each point, says that they are unique, and says that the list of them is in the space `W_m`. The other proofs of this folder use it.
- The reference facet `j0` is any facet; the paper has the first one. `S` is not empty.
- Reader: `position_forms_unique_every_dimension`, `systems_every_dimension`, `systems_every_dimension_cones` and `which_lists_every_dimension` SAME. They hold for each `d ≥ 1`; the paper has `d ≥ 4`.
- `systems_every_dimension` has a polytope in `ℝ^d`, up to one linear bijection of `ℝ × ℝ^d` onto `ℝ^(d+1)` and positive factors; this is the convention of Section 1.5. `systems_every_dimension_cones` has the cone over a polytope, and the vertices of the facets are the vectors of the lists themselves. `which_lists_every_dimension` is the claim of Section 8.1 for each `d`.
- Section 8.1 also says, for `d = 4`, that the forms can be chosen regular in $y$ (`regular_position_forms`). For each `d`, `tame_joint_frame_map` gives tame forms. Section 12.1 does not repeat the word "regular".
- That the property "homotopic to one constant" does not depend on the choices is not in these theorems: Step 8.b has it for `d = 4`, and Theorem H has the last sentence "If this holds for one choice, it holds for every choice."
- Reader, against the printed text: `joint_frame_map_exists` WEAKER: not that the map is continuous. `joint_frame_map_continuous` and `tame_joint_frame_map` have the rest. `joint_frame_map_continuous` WEAKER: only regular families over basic sets; Section 12.1 has tame families. `tame_joint_frame_map` has the rest. `frame_map_class` WEAKER: only regular families over basic sets. `frame_map_of_class` has the rest. `tame_joint_frame_map` STRONGER: every d ≥ 1, and the map is unique for each choice. `frame_map_of_class` STRONGER: every class of functions with the closure properties. `frame_map_continuous_of_continuous` STRONGER: every non-empty topological space S.

## Sentence after Theorem F

Printed text:

> In this theorem the frame map is made with continuous semialgebraic forms $\ell_j$, for example with the regular ones of Step 2.d, and with any choice of the corners. By Steps 2.b and 8.d, which are proved later, the last sentence of the theorem then holds for each $S$.

Status: proved. Lean: `MarkedFacets.Remarks.continuous_iff_semialgebraic`, `MarkedFacets.Remarks.every_continuous_homotopy`.

In `EveryContinuousHomotopy.lean`:

```lean
theorem continuous_iff_semialgebraic (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (M : S → Matrix (Fin 3) (Fin 3) ℝ) (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M) :
    MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M
theorem every_continuous_homotopy (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (M : S → Matrix (Fin 3) (Fin 3) ℝ) (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M) :
    IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M
```

Differences and notes:

- The last sentence of Theorem F is: "If $S$ is compact, it is enough that the frame map is homotopic to one constant." `every_continuous_homotopy` is Theorem F with continuous homotopies, for each non-empty basic set and semialgebraic forms.
- No hypothesis beyond the statement. In release `marked-facets-v2.1` both theorems had the hypothesis of Step 8.d.
- Reader, against the printed text: `every_continuous_homotopy`, `continuous_iff_semialgebraic` SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`").

## Section 1.8, completion conditions

Printed text:

> Dobbins ends by asking which conditions can be the completion condition of a face of a polytope, and for a formal language that states exactly these [15, Section 5]. Corollary 1.4 answers this for one face: the sets of shapes that a face takes are exactly the non-empty semialgebraic ones. So such a language consists of the first-order formulas over the ordered field $\mathbb R$, with rational constants, in the coordinates of the face, that satisfy two conditions. Their truth does not change under projective maps of the face, and they hold for at least one realization.

Status: proved. Lean: `MarkedFacets.Remarks.semialgebraic_iff_formula`, `MarkedFacets.Remarks.completion_conditions`.

In `CompletionLanguage.lean`:

```lean
inductive FieldTerm (k : Type) : Type
  | var (i : k) : FieldTerm k
  | const (q : ℚ) : FieldTerm k
  | add (s t : FieldTerm k) : FieldTerm k
  | mul (s t : FieldTerm k) : FieldTerm k
inductive FieldFormula : Type → Type 1
  | eq {k : Type} (s t : FieldTerm k) : FieldFormula k
  | lt {k : Type} (s t : FieldTerm k) : FieldFormula k
  | not {k : Type} (φ : FieldFormula k) : FieldFormula k
  | and {k : Type} (φ ψ : FieldFormula k) : FieldFormula k
  | ex {k : Type} (φ : FieldFormula (Option k)) : FieldFormula k
def FieldTerm.value {k : Type} (y : k → ℝ) : FieldTerm k → ℝ
  | .var i => y i
  | .const q => q
  | .add s t => s.value y + t.value y
  | .mul s t => s.value y * t.value y
def FieldFormula.Holds : {k : Type} → FieldFormula k → (k → ℝ) → Prop
  | _, .eq s t, y => s.value y = t.value y
  | _, .lt s t, y => s.value y < t.value y
  | _, .not φ, y => ¬ φ.Holds y
  | _, .and φ ψ, y => φ.Holds y ∧ ψ.Holds y
  | _, .ex φ, y => ∃ t : ℝ, φ.Holds fun o => o.elim t y
def coordsOf {I : Type} {r : ℕ} (w : I → Fin r → ℝ) : I × Fin r → ℝ := fun p => w p.1 p.2
def IsProjectivelyInvariant {I : Type} {r : ℕ} (G : I → Fin r → ℝ) (φ : FieldFormula (I × Fin r)) : Prop :=
  ∀ w w' : Realization G, IsProjIso w.1 w'.1 (Equiv.refl I) → (φ.Holds (coordsOf w.1) ↔ φ.Holds (coordsOf w'.1))
def IsCompletionCondition {I : Type} {r : ℕ} (d : ℕ) (G : I → Fin r → ℝ) (X : Set (ShapeSpace G)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V), IsPolytope P ∧ (∀ w : Realization P, ∃ G' : Realization G, IsFaceWithShape G'.1 w.1 e) ∧
    {c | ∃ w : Realization P, ∃ G' : Realization G, classOf G' = c ∧ IsFaceWithShape G'.1 w.1 e} = X
theorem semialgebraic_iff_formula {k : Type} (G : Set (k → ℝ)) : IsSemialgebraic G ↔ ∃ φ : FieldFormula k, ∀ y, φ.Holds y ↔ y ∈ G
theorem completion_conditions {d : ℕ} (hd : 4 ≤ d) {I : Type} [Finite I] {r : ℕ} (hr : r < d) {G : I → Fin r → ℝ} (hG : IsPolytope G) (X : Set (ShapeSpace G)) :
    IsCompletionCondition d G X ↔ ∃ φ : FieldFormula (I × Fin r), IsProjectivelyInvariant G φ ∧ (∃ w : Realization G, φ.Holds (coordsOf w.1)) ∧ X = {c | ∃ w : Realization G, classOf w = c ∧ φ.Holds (coordsOf w.1)}
```

Differences and notes:

- Reader: `semialgebraic_iff_formula` STRONGER: also for infinitely many variables. `completion_conditions` SAME.
- `FieldFormula k` is the set of the first-order formulas over the ordered field `ℝ` with rational constants and free variables with the names in `k`. A bounded variable is the added name `none` of `Option k`.
- The set of the shapes that one marked face takes is also in Corollary 1.4 (`MarkedFacets.corollary_sets`).

## Section 2.2, regular functions

Printed text:

> Sums, products and compositions of regular functions are regular, and so is $1/f$ if $f$ has no zero. The graph of a regular map $S\to\mathbb R^k$ is a basic set. A bijection between basic sets is biregular if it and its inverse are regular. If $\Theta\colon\mathcal M(P)\to S$ is regular in both directions and $S\to S'$ is biregular, the composition is regular in both directions.

Status: proved. Lean: `MarkedFacets.Remarks.regular_add`, `MarkedFacets.Remarks.regular_mul`, `MarkedFacets.Remarks.regular_inv`, `MarkedFacets.Remarks.regular_comp`, `MarkedFacets.Remarks.regular_map_comp`, `MarkedFacets.Remarks.graph_basic`, `MarkedFacets.Remarks.biregular_comp`.

In `RegularMaps.lean`:

```lean
variable {X ν : Type} {co : X → ν → ℝ} {f g : X → ℝ}
theorem regular_add (hf : IsRegular co f) (hg : IsRegular co g) : IsRegular co fun x => f x + g x
theorem regular_mul (hf : IsRegular co f) (hg : IsRegular co g) : IsRegular co fun x => f x * g x
theorem regular_inv (hf : IsRegular co f) (h0 : ∀ x, f x ≠ 0) : IsRegular co fun x => 1 / f x
theorem regular_comp {Y μ : Type} {co' : Y → μ → ℝ} {F : X → Y} (hF : ∀ k, IsRegular co fun x => co' (F x) k) {u : Y → ℝ} (hu : IsRegular co' u) :
    IsRegular co fun x => u (F x)
variable {ν μ κ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} {U : Set (κ → ℝ)}
theorem regular_map_comp {f : S → T} {g : T → U} (hf : IsRegularMap f) (hg : IsRegularMap g) : IsRegularMap (g ∘ f)
theorem graph_basic [Finite κ] (hS : IsBasic S) {f : S → κ → ℝ} (hf : ∀ k, IsRegularOn S fun y => f y k) : IsBasic {z : ν ⊕ κ → ℝ | ∃ y : S, z = Sum.elim y.1 (f y)}
theorem biregular_comp {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {Θ : ShapeSpace v ≃ₜ S} (hΘ : IsBiregular Θ) (φ : S ≃ₜ T) (h : IsRegularMap φ) (h' : IsRegularMap φ.symm) :
    IsBiregular (Θ.trans φ)
```

Differences and notes:

- Reader: `regular_add`, `regular_mul`, `regular_inv`, `regular_comp`, `regular_map_comp`, `graph_basic`, `biregular_comp` SAME. `biregular_comp` asks for a homeomorphism; a biregular bijection is one.
- `IsRegular co f` says that `f` is a quotient of two polynomials with rational coefficients in the coordinates `co`, with a denominator that has no zero.

## Section 2, a fixed list of vertices

Printed text:

> An arbitrary fixed list $c$ is not enough: $D$ chosen vertices of a facet can be affinely independent in one realization and dependent in another one.

Status: proved. Lean: `MarkedFacets.Remarks.fixed_list_fails`.

In `FormSentences.lean`:

```lean
theorem fixed_list_fails : ∃ (V : Type) (_ : Fintype V) (w w' : V → Fin 4 → ℝ) (g : Set V) (c : Fin 4 → V), IsPolytope w ∧ IsPolytope w' ∧ IsCombIso w w' (Equiv.refl V) ∧ IsFacet w g ∧ IsFacet w' g ∧ Function.Injective c ∧ (∀ i, c i ∈ g) ∧
    AffineIndependent ℝ (fun i => w (c i)) ∧ ¬ AffineIndependent ℝ (fun i => w' (c i))
```

Differences and notes:

- The "can" is one example: a pyramid over an octahedron, with `D = 4`.

## Section 3, the normalized matrix

Printed text:

> Fix a spanning forest $\mathcal T$ of it. In each class of matrices up to positive scaling there is exactly one matrix with the entry $1$ at all edges of $\mathcal T$. To see this, go through each tree of $\mathcal T$ from a root in $V$. Each tree has a vertex in $V$, because no facet contains all vertices. The factor at the root is a free choice, and along the tree the entries at the edges then determine all other factors. The result is the same for each choice: a change of the factor at the root of a tree by $\lambda$ multiplies the factors $r_a$ in its component by $\lambda$ and the factors $s_g$ by $\lambda^{-1}$, so the matrix does not change.
>
> We now compute the entries of this matrix. For $a\notin g$ let $a=a_0,g_0,a_1,g_1,\dots,a_k,g_k=g$ be the path in $\mathcal T$ from $a$ to $g$. There is exactly one, because $ag$ is an edge of the graph. The entry at $ag$ of the normalized matrix $m(w)$ is
>
> $$M_w(a,g)\,\frac{\prod_{i=1}^kM_w(a_i,g_{i-1})}{\prod_{i=0}^kM_w(a_i,g_i)} .$$
>
> So $w\mapsto m(w)$ is regular on $\mathrm{Real}(P)$.
>
> Let $S$ be the set of all real matrices $m$ of the format $V\times\mathcal F$ with $m(a,g)=0$ for $a\in g$, with $m(a,g)=1$ for $ag\in\mathcal T$, with $m(a,g)>0$ for all other $a\notin g$, and with rank at most $d+1$. The last condition says that all minors of size $d+2$ are $0$. So $S$ is a basic set. It contains all $m(w)$, so it is not empty.

Status: proved. Lean: `MarkedFacets.Remarks.one_normalized_matrix`, `MarkedFacets.Remarks.tree_meets_vertices`, `MarkedFacets.Remarks.root_factor`, `MarkedFacets.Remarks.path_exists`, `MarkedFacets.Remarks.normalized_entry`, `MarkedFacets.Remarks.normalized_map`, `PT4.GConv.exists_forest`, `PT4.GConv.NF_basic`, `PT4.GConv.slack_unique`, `PT4.GConv.nrm_mem`, `PT4.GConv.nrm_reg`, `PT4.GConv.classes`, `MarkedFacets.Remarks.slack_homeo`.

In `NormalizedMatrix.lean`:

```lean
variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)}
def Scaled (M N : V × Fac v → ℝ) : Prop := ∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, N (a, g) = r a * s g * M (a, g)
def OneOn (T : SimpleGraph (V ⊕ Fac v)) (N : V × Fac v → ℝ) : Prop := ∀ a g, T.Adj (.inl a) (.inr g) → N (a, g) = 1
theorem one_normalized_matrix (hT : SpanForest T (graph v)) {M : V × Fac v → ℝ} (hM : Pos v M) : ∃! N, Scaled M N ∧ OneOn T N
theorem tree_meets_vertices (hT : SpanForest T (graph v)) (x : V ⊕ Fac v) : ∃ a : V, T.Reachable x (.inl a)
theorem root_factor (hT : SpanForest T (graph v)) {M : V × Fac v → ℝ} (hM : Pos v M) (r : V → ℝ) (s : Fac v → ℝ) (c : V ⊕ Fac v → ℝ) (c0 : ∀ x, 0 < c x) (hc : ∀ x y, T.Reachable x y → c x = c y) (a : V) (g : Fac v) :
    c (.inl a) * r a * ((c (.inr g))⁻¹ * s g) * M (a, g) = r a * s g * M (a, g)
theorem path_exists (hT : SpanForest T (graph v)) {a : V} {g : Fac v} (h : a ∉ g.1) : ∃! p : T.Walk (.inl a) (.inr g), p.IsPath
theorem normalized_entry (hT : T ≤ graph v) {M N : V × Fac v → ℝ} (hM : Pos v M) (hN : Scaled M N) (h1 : OneOn T N) {a : V} {g : Fac v} (p : T.Walk (.inl a) (.inr g)) :
    ∃ (k : ℕ) (x : ℕ → V) (y : ℕ → Fac v), p.length = 2 * k + 1 ∧ (∀ i ≤ k, p.getVert (2 * i) = .inl (x i) ∧ p.getVert (2 * i + 1) = .inr (y i)) ∧
      N (a, g) = M (a, g) * (∏ i ∈ Finset.range k, M (x (i + 1), y i)) / ∏ i ∈ Finset.range (k + 1), M (x i, y i)
theorem normalized_map (hv : IsPolytope v) (hT : SpanForest T (graph v)) :
    ∃ m : Real v → NF v T, (∀ (w : Real v) (N : NF v T), IsSlack w.1 N.1 ↔ N = m w) ∧ (∀ (w : Real v) (M : V × Fac v → ℝ), Pos v M → IsSlack w.1 M → Scaled M (m w).1) ∧
      (∀ p, Reg (coord (v := v)) fun w => (m w).1 p) ∧ (∀ w w' : Real v, cl w = cl w' ↔ m w = m w') ∧ Function.Surjective m ∧
      Basic (NF v T) ∧ (NF v T).Nonempty ∧ ∀ N : V × Fac v → ℝ, N ∈ NF v T ↔ Pos v N ∧ OneOn T N ∧ ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), ((Matrix.of fun i Z => N (i, Z)).submatrix a b).det = 0
```

In `Library/Restrict/Lin.lean`:

```lean
def SpanForest {W : Type} (T G : SimpleGraph W) : Prop := T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable
theorem exists_forest {W : Type} (G : SimpleGraph W) : ∃ T, SpanForest T G
```

In `Library/Restrict/Slack.lean`:

```lean
variable {V : Type} {d : ℕ}
def NF (v : V → Fin d → ℝ) [Finite V] (T : SimpleGraph (V ⊕ Fac v)) : Set (V × Fac v → ℝ) :=
  {M | Pos v M ∧ (Matrix.of fun i Z => M (i, Z)).rank ≤ d + 1 ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1}
variable [Finite V]
noncomputable def nrm {v : V → Fin d → ℝ} (q : V ⊕ Fac v → (V × Fac v → ℤ)) (M : V × Fac v → ℝ) : V × Fac v → ℝ :=
  fun p => mon M (q (.inl p.1)) * M p * mon M (-q (.inr p.2))
theorem NF_basic [Finite V] (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Basic (NF v T)
theorem slack_unique [Finite V] {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) (w : Real v)
    {M M' : V × Fac v → ℝ} (h : Pos v M) (h' : Pos v M') (s : IsSlack w.1 M) (s' : IsSlack w.1 M')
    (t : ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1) (t' : ∀ i Z, T.Adj (.inl i) (.inr Z) → M' (i, Z) = 1) : M = M'
theorem nrm_mem {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} (hT : T ≤ graph v) {q : V ⊕ Fac v → (V × Fac v → ℤ)} (hq : Expo T q) {w : V → Fin d → ℝ}
    {M : V × Fac v → ℝ} (h : Pos v M) (s : IsSlack w M) : nrm q M ∈ NF v T
theorem nrm_reg {X' ν : Type} {co : X' → ν → ℝ} {v : V → Fin d → ℝ} (s : V × Fac v → MvPolynomial ν ℚ) (h : ∀ x, Pos v fun p => aeval (co x) (s p))
    (q : V ⊕ Fac v → (V × Fac v → ℤ)) (p : V × Fac v) : Reg co fun x => nrm q (fun p => aeval (co x) (s p)) p
```

In `Library/Restrict/Main.lean`:

```lean
variable {V : Type} [Finite V] {d r : ℕ} {v : V → Fin d → ℝ}
theorem classes (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {z : Fin d → Fac v} (hz : IsChart v Set.univ z) :
    ∃ Θ : Cls v ≃ NF v T, (∀ (w : Real v) (M : NF v T), Θ (cl w) = M ↔ IsSlack w.1 M.1) ∧ (∀ (w : Real v) (M : NF v T), w.1 = ch z M.1 → Θ (cl w) = M) ∧
      (∀ c L, Over c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ Homeo Θ ∧ Biregular Θ
```

In `SlackShapeSpace.lean`:

```lean
theorem slack_homeo {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) :
    ∃ Φ : ShapeSpace v ≃ₜ NF v T, IsBiregular Φ ∧ ∀ (w : Realization v) (M : NF v T), Φ (classOf w) = M ↔ IsSlack w.1 M.1
```

Differences and notes:

- `slack_homeo` puts the end of the proof of Section 3 in one statement: the shape space with its quotient topology is homeomorphic to the set `S` of the normalized slack matrices, by a map that is regular in both directions and takes the class of `w` to the normalized slack matrix of `w`. It has no hypothesis on `d` facets with a chart. No second reader has read it.
- Reader: `one_normalized_matrix`, `tree_meets_vertices`, `root_factor` SAME. `path_exists` STRONGER: the path exists, and it is the only one. `normalized_entry` SAME: the printed quotient, for each walk in the forest. `normalized_map` STRONGER: `m(w)` is regular on `Real(P)`, `S` is basic by the minors of size `d+2`, and `S` is not empty; also the classes correspond one to one to the points of `S`.
- No theorem of `NormalizedMatrix.lean` assumes exponents for the forest or `d` facets with a chart. The forest `T` is any spanning forest, and `exists_forest` gives one.
- `Pos v M` says that `M` is 0 at the incidences and positive elsewhere, `Scaled M N` that `N` arises from `M` by positive scaling of rows and columns, and `OneOn T N` that `N` has the entry 1 at all edges of `T`. `NF v T` is the set `S`, and `IsSlack w M` says that `M` is in the class of the matrices of `w`. In `normalized_entry` the vertices `2i` and `2i+1` of the walk are `a_i` and `g_i`.
- `root_factor` changes the factors on all trees at once.
- Reader, for the theorems of `Library/`: `exists_forest` STRONGER: for every graph. `NF_basic` STRONGER: for every configuration. `slack_unique` WEAKER: at most one normalized matrix. `nrm_mem` WEAKER: one normalized matrix if exponents for the forest are given. `nrm_reg` STRONGER: for all integer exponents. `classes` WEAKER: a bijection of the classes with `S`, regular in both directions, if `d` facets with a chart are given.
- Reader, against the printed text: `slack_unique` WEAKER: at most one normalized matrix. `one_normalized_matrix` has the rest. `nrm_mem` WEAKER: exponents for the forest are a hypothesis. `one_normalized_matrix` has the rest. `classes` WEAKER: d facets with a chart are a hypothesis. `normalized_map` has the rest.

## Section 3, the last sentence

Printed text:

> Both proofs work for every $d\ge1$.

Status: proved. Lean: `PT4.Dma.faces_only`, `PL4F.bOnly`.

In `Library/FacesAnyDim/Definitions.lean`:

```lean
def FacesOnly (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (g j)) →
  ∀ (V : Type) [Finite V] (v : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope v → (∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : ∀ j, S → Real (g j)) (Th : Cls v ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) ∧ IsFacesMap F v e Th
```

In `Library/FacesAnyDim/Exact.lean`:

```lean
theorem faces_only (d : ℕ) : FacesOnly d
```

In `Library/MarkedFacetSteps/MarkedFaces.lean`:

```lean
def BOnly (d : ℕ) : Prop := ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (G j)) →
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Real (G j), FaceAs G'.1 P (e j)) →
    ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Real (G j)) (Θ : Cls P ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → Fin n → ℝ) fun y => (F j y).1 i a) ∧ Biregular Θ.toEquiv ∧
      ∀ (w : Real P) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)
theorem bOnly (d : ℕ) : BOnly d
```

Differences and notes:

- The two proofs are those of Theorem A(ii) and Theorem C(ii). `faces_only` is in `Library/FacesAnyDim/Exact.lean`, with the definition in `Definitions.lean` there; `bOnly` is in `Library/MarkedFacetSteps/MarkedFaces.lean`. Both theorems are for every `d`, also `d = 0`.
- `faces_only` has both parts together, with the clause on subfields of Theorem A(ii), and for marked faces that can have common vertices. `bOnly` is Theorem C(ii), which prints no clause on subfields.
- Reader, against the printed text: `faces_only`, `bOnly` SAME.

## Text after Step 4.d, the numbers $\kappa_0$ and $\beta$

Printed text:

> For numbers $\vartheta=(\vartheta^1,\dots,\vartheta^R)$ let
>
> $$T(\vartheta)=\{z\ge0,\ \langle a^r,z\rangle\ge\vartheta^r\text{ for all }r\}.\qquad (4.2)$$
>
> There is a number $\kappa_0\in(0,1)$ such that for $\vartheta$ near $[1,1+4\kappa_0]^R$ the polyhedron $T(\vartheta)$ is simple, with the same sets of tight inequalities at its vertices as $T$; and this stays true for vectors near the $a^r$. [...] If some $a^r$ is tight at $z\in T(\vartheta)$, then
>
> $$z_s\le\beta\ \ (s=1,\dots,D),\qquad \beta:=\frac{1+5\kappa_0}{\text{smallest entry of the }a^r}.\qquad (4.3)$$
>
> We enlarge $\beta$ a little, so that this holds also for vectors near the $a^r$.

Status: proved. Lean: `MarkedFacets.Marked.kappa_zero`.

In `CutShapeNumbers.lean`:

```lean
variable {D : ℕ} {μ : Type} [Fintype μ]
def cutSet (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Set (Fin D → ℝ) := {z | (∀ s, 0 ≤ z s) ∧ ∀ r, b r ≤ ∑ s, α r s * z s}
def tightAt (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) (z : Fin D → ℝ) : Set (Fin D ⊕ (Fin 3 ⊕ μ)) := {i | Sum.elim (fun s => z s = 0) (fun r => ∑ s, α r s * z s = b r) i}
def vertexSets (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Set (Set (Fin D ⊕ (Fin 3 ⊕ μ))) := {I | ∃ z ∈ (cutSet α b).extremePoints ℝ, tightAt α b z = I}
theorem kappa_zero {a : Fin 3 ⊕ μ → Fin D → ℝ} {m : ℝ} (m0 : 0 < m) (hm : ∀ r s, m ≤ a r s) (h : Simp a fun _ => 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ β' : ℝ, (1 + 5 * κ) / m < β' → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (α : Fin 3 ⊕ μ → Fin D → ℝ) (ϑ : Fin 3 ⊕ μ → ℝ), (∀ r s, |α r s - a r s| < ρ) → (∀ r, 1 - ρ < ϑ r ∧ ϑ r < 1 + 4 * κ + ρ) →
      Simp α ϑ ∧ vertexSets α ϑ = vertexSets a (fun _ => 1) ∧ (∀ z ∈ cutSet α ϑ, (∃ r, ∑ s, α r s * z s = ϑ r) → ∀ s, z s ≤ β') ∧
      (α = a → ∀ z ∈ cutSet α ϑ, (∃ r, ∑ s, α r s * z s = ϑ r) → ∀ s, z s ≤ (1 + 5 * κ) / m)
```

Differences and notes:

- Reader: `kappa_zero` STRONGER: for all vectors with positive entries for which `T` is simple. There are at least three vectors, as in Step 4.d.
- `Simp` (`Library/MarkedFacetSteps/CornerStar.lean`, shown at Step 4.e) is "simple" in this form: at each point the linear parts of the tight inequalities are independent.
- `m` is a positive lower bound of the entries; with the smallest entry the bound is the `β` of the text. For near vectors the bound is any larger number, which is the enlarged `β`.

## Example after Step 4.g, the numbers 7/2 and 7/10

Printed text:

> We follow one coordinate. Suppose that $u_1(y)=0$. Then $\eta_4(y)=\frac72$ by (4.4), and (4.9) gives $\chi_4=\frac7{10}$ at each edge $l$ of $\Gamma_0$. Conversely, let $\chi_4=\frac7{10}$ be computed from the forms of the facets $H_1,\dots,H_D,E^1_l,\dots,E^4_l$ in a realization. Then $\eta_4=\frac{7/5}{2/5}=\frac72$ and $u_1=2\eta_4-7=0$. The number $\chi_4$ does not change if a form is multiplied by a positive number or if all forms are changed by one linear bijection. Moreover these facets are seen from both ends of $l$.

Status: proved. Lean: `MarkedFacets.Remarks.printed_cross_ratio`, `MarkedFacets.Remarks.realized_cross_ratio`, `MarkedFacets.Remarks.seen_from_both_ends`, `MarkedFacets.Remarks.crossRatio_seven_tenths`, `MarkedFacets.Remarks.crossRatio_invariant`.

In `CrossRatioNumbers.lean`:

```lean
noncomputable def crossRatio {D : ℕ} (H : Fin D → EV (D + 2)) (e₁ e₂ e₃ e : EV (D + 2)) : ℝ :=
  brk H e₁ e * brk H e₂ e₃ / (brk H e₂ e * brk H e₁ e₃)
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)} {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}
theorem crossRatio_seven_tenths (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    (u m = 0 → eta u (.inr m) = 7 / 2 ∧ crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) = 7 / 10) ∧
    ∀ (H' : Fin D → EV (D + 2)) (e' : Fin 4 → EV (D + 2)) (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (l : Fin D → ℝ) (c : Fin 4 → ℝ), (∀ s, 0 < l s) → (∀ i, 0 < c i) →
      (∀ s y, H' s ⬝ᵥ g y = l s * (H s ⬝ᵥ y)) → (∀ i y, e' i ⬝ᵥ g y = c i * (![E (.inl 0), E (.inl 1), E (.inl 2), E (.inr m)] i ⬝ᵥ y)) →
      crossRatio H' (e' 0) (e' 1) (e' 2) (e' 3) = 7 / 10 → eta u (.inr m) = (7 / 5) / (2 / 5) ∧ eta u (.inr m) = 7 / 2 ∧ u m = 2 * eta u (.inr m) - 7 ∧ u m = 0
theorem crossRatio_invariant {D : ℕ} {H H' : Fin D → EV (D + 2)} {e e' : Fin 4 → EV (D + 2)} (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) {l : Fin D → ℝ} {c : Fin 4 → ℝ}
    (hl : ∀ s, 0 < l s) (hc : ∀ i, 0 < c i) (hH : ∀ s y, H' s ⬝ᵥ g y = l s * (H s ⬝ᵥ y)) (he : ∀ i y, e' i ⬝ᵥ g y = c i * (e i ⬝ᵥ y)) :
    crossRatio H' (e' 0) (e' 1) (e' 2) (e' 3) = crossRatio H (e 0) (e 1) (e 2) (e 3)
```

In `RealizedCrossRatio.lean`:

```lean
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
theorem seen_from_both_ends (C : Comb D G N L B) (l : L) (v : G) (hv : v = C.e0 l ∨ v = C.e1 l) :
    (∀ s, ∃ i, rrR (μ := μ) C v i = .inl (some (C.tri l s))) ∧ ∀ r : Fin 3 ⊕ μ, ∃ i, rrR C v i = .inr (l, r)
variable [Nonempty G]
theorem realized_cross_ratio (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (hu : ∀ y m, -1 ≤ wy y m) (wh : B ⊕ (Σ v, U v) → EV (D + 2))
    (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) :
    (∃! y, Eqv (XV fy xh y) wh) ∧ ∀ y, Eqv (XV fy xh y) wh → ∀ (l : L) (m : μ),
      let χ := crossRatio (fun s => M (.inl (.inl (some (C.tri l s))))) (M (.inl (.inr (l, .inl 0)))) (M (.inl (.inr (l, .inl 1)))) (M (.inl (.inr (l, .inl 2)))) (M (.inl (.inr (l, .inr m))))
      let η := eta (wy y) (.inr m)
      χ = η / (2 * (η - 1)) ∧ (χ = 7 / 10 → η = (7 / 5) / (2 / 5) ∧ η = 7 / 2 ∧ wy y m = 2 * η - 7 ∧ wy y m = 0) ∧ (wy y m = 0 → χ = 7 / 10)
```

In `PrintedCrossRatio.lean`:

```lean
theorem printed_cross_ratio (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w) :
    ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O)
      (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (uy : Basic E0 H0 → Flags (F y0) → EV (D + 2)) (fy : Basic E0 H0 → O → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2))
      (ε : Basic E0 H0 → ℝ) (κ ω β lam : ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
      (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
      Gluing C T Hy phy sy uy fy ty ε κ ω β lam w xh sh Z ∧ (∀ y i, fy y i = Prm.em (1, F y i) 0) ∧
      (∀ y, JAt C T Hy phy sy fy ty ε κ ω w xh sh Z y) ∧
      ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) →
        (∃! y, Eqv (XV fy xh y) wh) ∧ ∀ y, Eqv (XV fy xh y) wh → ∀ (l : L) (m : μ),
          let χ := crossRatio (fun s => M (.inl (.inl (some (C.tri l s))))) (M (.inl (.inr (l, .inl 0)))) (M (.inl (.inr (l, .inl 1)))) (M (.inl (.inr (l, .inl 2)))) (M (.inl (.inr (l, .inr m))))
          let η := eta (w y) (.inr m)
          χ = η / (2 * (η - 1)) ∧ (χ = 7 / 10 → η = (7 / 5) / (2 / 5) ∧ η = 7 / 2 ∧ w y m = 2 * η - 7 ∧ w y m = 0) ∧ (w y m = 0 → χ = 7 / 10)
```

Differences and notes:

- Reader: `printed_cross_ratio` SAME: data of the construction exist with the printed cuts, forms and hosts, and for each realization the numbers are 7/2 and 7/10 as printed. Here `Gluing` is a conclusion and not a hypothesis. The data are given by an existence statement; that their prism forms are the forms of (4.1) is not stated.
- Reader: `realized_cross_ratio` SAME within the printed setting: for each realization, `χ = η/(2(η-1))`; `χ = 7/10` gives `η = 7/2` and `u = 0`, and `u = 0` gives `χ = 7/10`. It is conditional on `Gluing`, the facts of the construction. `seen_from_both_ends` SAME. `crossRatio_invariant` SAME. `crossRatio_seven_tenths` WEAKER: the first half is as printed; the converse is only for forms that arise from the forms at y by one linear bijection and positive factors. `realized_cross_ratio` has the converse for each realization.
- `Gluing` is the hypothesis on the data of the construction in the entries of the Steps 4.i to 4.k too; the entry on Step 4.i says which theorems prove that such data exist. `M` and `wh` are the facet forms and the vertex vectors of any realization with the table of the polytopes `J_y`. The coordinate `m` is any one; the printed one is the first.
- The sentence after the printed text announces Step 4.j, which is `MarkedFacets.ev2`.
- Reader, against the printed text: `crossRatio_seven_tenths` WEAKER: the converse only for forms that arise from the forms at y. `realized_cross_ratio` has the rest.

## Section 5, $\mathcal M(P)$ is connected for $d\le3$

Printed text:

> We show that $\mathcal M(P)$ is connected for $d\le3$. For $d=1$ it is one point. For $d=2$ the convex $n$-gons with vertices in a given cyclic order and orientation form a connected set, and a reflection exchanges the two orientations. For $d=3$ take a vertex $a$ of $P$, two vertices $b,c$ that are joined to $a$ by edges of one $2$-face, and a vertex $b'$ outside this $2$-face. These four points are affinely independent in every realization. So every realization is affinely equivalent to one in which they are four fixed points, and $\mathcal M(P)$ is a continuous image of the space of these realizations. This is the realization space with a fixed affine basis in [Richter-Gebert and Ziegler, Definition 2]. By the work of Steinitz it is an open ball [...]. So $\mathcal M(P)$ is connected.

Status: proved; for d = 3 by another route than the printed one. Lean: `MarkedFacets.Remarks.shapes_connected`, `MarkedFacets.Remarks.one_shape`, `MarkedFacets.Remarks.polygon_shapes_connected`, `MarkedFacets.Remarks.three_shapes_connected`, `MarkedFacets.Remarks.conv_connected`, `MarkedFacets.Remarks.four_vertices_exist`, `MarkedFacets.Remarks.four_vertices_independent`, `MarkedFacets.Remarks.four_vertices_fixed`, `MarkedFacets.Remarks.always_independent`, `MarkedFacets.Remarks.class_with_fixed`, `LiftStatement.lift`, `LiftStatement.three`.

In `ConnectedShapes.lean`:

```lean
theorem shapes_connected {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    (d ≤ 1 → Nonempty (ShapeSpace v) ∧ Subsingleton (ShapeSpace v)) ∧ (d ≤ 2 → ConnectedSpace (ShapeSpace v)) ∧ (d ≤ 3 → ConnectedSpace (ShapeSpace v))
theorem one_shape {V : Type} [Finite V] {d : ℕ} (hd : d ≤ 1) {v : V → Fin d → ℝ} (hv : IsPolytope v) : Nonempty (ShapeSpace v) ∧ Subsingleton (ShapeSpace v)
theorem polygon_shapes_connected {V : Type} [Finite V] {v : V → Fin 2 → ℝ} (hv : IsPolytope v) : ConnectedSpace (ShapeSpace v)
theorem three_shapes_connected {V : Type} [Finite V] {v : V → Fin 3 → ℝ} (hv : IsPolytope v) : ConnectedSpace (ShapeSpace v)
```

In `Library/LiftLemma/Statement.lean` (namespace `LiftStatement`):

```lean
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

def Real {V : Type} {d : ℕ} (x : V → Fin d → ℝ) : Set (V → Fin d → ℝ) := {p | IsPolytope p ∧ ∀ Z, IsFace x Z ↔ IsFace p Z}

def Lifted {I : Type} (x : I → Fin 3 → ℝ) (a b c : I) : Set (I → Fin 3 → ℝ) :=
  {p | p ∈ Real x ∧ (p a = 0 ∧ p b = ![1, 0, 0] ∧ p c = ![0, 1, 0]) ∧
    ∀ i, i ≠ a → i ≠ b → i ≠ c → 0 < p i 2 ∧ 0 < p i 0 ∧ 0 < p i 1 ∧ p i 0 + p i 1 < 1}

def Proj {V : Type} {d : ℕ} (v w : V → Fin d → ℝ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w i) : ℝ × (Fin d → ℝ))
theorem lift {I : Type} [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) :
    ∃ r : ℕ, r + 3 = {z : Sym2 I | ∃ i j, z = s(i, j) ∧ i ≠ j ∧ IsFace x {i, j}}.ncard ∧ Nonempty (Lifted x a b c ≃ₜ (Fin r → ℝ))
theorem three {I : Type} [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) : ConnectedSpace (Quot fun p q : Real x => Proj p.1 q.1)
```

In `PolygonsConnected.lean`:

```lean
def Oriented {n : ℕ} (w : Fin n → Fin 2 → ℝ) : Prop := ∀ i j k : Fin n, i < j → j < k → 0 < br w i j k
def Conv (m : ℕ) : Set (Fin (m + 2) → Fin 2 → ℝ) := {w | w 0 ≠ w 1 ∧ Oriented w}
theorem conv_connected : ∀ m, IsPreconnected (Conv m)
```

In `FourVertices.lean`:

```lean
structure FourVertices {V : Type} (v : V → Fin 3 → ℝ) (F : Set V) (a b c b' : V) : Prop where
  twoFace : IsFacet v F
  a_mem : a ∈ F
  b_mem : b ∈ F
  c_mem : c ∈ F
  b_ne_a : b ≠ a
  c_ne_a : c ≠ a
  b_ne_c : b ≠ c
  edge_ab : IsFace v {a, b}
  edge_ac : IsFace v {a, c}
  outside : b' ∉ F
theorem four_vertices_exist [Finite V] {v : V → Fin 3 → ℝ} (hv : IsPolytope v) (a : V) : (∃ F, IsFacet v F ∧ a ∈ F) ∧ ∀ F, IsFacet v F → a ∈ F → ∃ b c b', FourVertices v F a b c b'
theorem four_vertices_independent {v : V → Fin 3 → ℝ} {F : Set V} {a b c b' : V} (h : FourVertices v F a b c b') (w : Realization v) : AffineIndependent ℝ (w.1 ∘ ![a, b, c, b'])
theorem four_vertices_fixed {v : V → Fin 3 → ℝ} {F : Set V} {a b c b' : V} (h : FourVertices v F a b c b') {q : Fin 4 → Fin 3 → ℝ} (hq : AffineIndependent ℝ q) :
    (∀ w : Realization v, ∃ (A : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (w' : Realization v), (∀ i, w'.1 i = A (w.1 i)) ∧ (w'.1 a = q 0 ∧ w'.1 b = q 1 ∧ w'.1 c = q 2 ∧ w'.1 b' = q 3) ∧ classOf w' = classOf w) ∧
    Continuous (fun w : {w : Realization v // w.1 a = q 0 ∧ w.1 b = q 1 ∧ w.1 c = q 2 ∧ w.1 b' = q 3} => classOf w.1) ∧
    Function.Surjective (fun w : {w : Realization v // w.1 a = q 0 ∧ w.1 b = q 1 ∧ w.1 c = q 2 ∧ w.1 b' = q 3} => classOf w.1)
```

In `AffineShapes.lean`:

```lean
theorem always_independent [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) : ∃ b : Fin (d + 1) → V, ∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b)
theorem class_with_fixed {v : V → Fin d → ℝ} (hv : IsPolytope v) {b : Fin (d + 1) → V} (hb : ∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b)) (c : ShapeSpace v) :
    ∃ w : Realization v, (∀ i, w.1 (b i) = v (b i)) ∧ classOf w = c
```

Differences and notes:

- `shapes_connected` has the three cases, without a hypothesis; the case `d = 0` is included. The printed proof for `d = 3` cites Steinitz: the realizations with four fixed points form an open ball (Richter-Gebert and Ziegler, *Realization spaces of 4-polytopes are universal*, Bull. Amer. Math. Soc. 32 (1995), 403-412, Definition 2 and Section 2, first consequence of Steinitz's Theorem; Steinitz and Rademacher 1934). That sentence has no Lean proof here, and no theorem uses it. Lean proves the printed conclusion in another way: `lift` says that the realizations over a fixed triangular facet, with the other vertices above the triangle, form a space homeomorphic to `ℝ^r`, where `r + 3` is the number of the edges. A projective map takes each realization to one of these, so the shape space of a 3-polytope with a triangular facet is connected. If three facets meet at a vertex, the polar has a triangular facet, and its realizations give those of the polytope. A count of vertices, edges and facets shows that each 3-polytope has such a facet or such a vertex. The hand proof is at the head of `Library/LiftLemma/Statement.lean`.
- Reader, who had only the Lean statements with neutral names and no text of the paper: `shapes_connected` SAME as the printed conclusion. Its second part (`d ≤ 2`) is contained in the third. `three` SAME as the printed conclusion for `d = 3`. `lift` DIFFERENT from the printed sentence on the open ball: another normalization, and only for a polytope with a triangular facet; the dimension fits, `e - 3` for a fixed triangle and `e - 6` for four fixed points, where `e` is the number of the edges.
- The steps for `d = 3` in the printed form are `four_vertices_exist` (for each vertex `a` and each 2-face through `a`; the print needs one choice), `four_vertices_independent` and `four_vertices_fixed` (for any four affinely independent target points).
- The proof of `shapes_connected` uses another choice of the four vertices: `always_independent` gives some `d + 1` vertices from a complete flag, and `class_with_fixed` is the projective form. Alone these two say less than the print.
- `conv_connected` has the word preconnected in Lean; that the set is not empty is not stated.
- Reader, against the printed text: `always_independent` WEAKER: some d + 1 vertices, not the printed four. `four_vertices_independent` has the rest. `class_with_fixed` WEAKER: a projective map, not an affine one. `four_vertices_fixed` has the rest.

## Section 6.1, prisms are a carrier

Printed text:

> By Steps 4.b and 4.c the prisms (4.1) with the vertices of the top as $V_0$ are a carrier.

Status: proved. Lean: `MarkedFacets.Remarks.prisms_are_a_carrier`.

In `CarrierSentences.lean`:

```lean
def prismPoints {C : Type} (U : C → Fin D → ℝ) (f : O → Fin D → ℝ) : C ⊕ O → Fin (D + 1) → ℝ := Sum.elim (fun c => Fin.snoc (U c) 1) fun i => Fin.snoc (f i) 0
theorem prisms_are_a_carrier (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y)) ∧
      Carrier E0 H0 (fun y => prismPoints (U y) (F y)) {v | ∃ c, v = .inl c}
```

Differences and notes:

- `Carrier` is the structure of `Library/MarkedFacetSteps/CarrierDefs.lean`: regular vertices, one lattice, (P1), (P2) and (P3). The facet forms are given as a hypothesis, regular in `y`; that they exist is Step 2.d. The dimension of the prism is `D + 1` with `D ≥ 2`.

## Section 6.2, one facet as $V_0$

Printed text:

> Now consider carriers for which $V_0$ is the set of all vertices of one facet $\Pi$, the *top*. Then (P1) says that all vertices of the top are simple in $X_y$. The top is then a simple $D$-polytope, and (P2) holds automatically.

Status: proved. Lean: `MarkedFacets.Remarks.one_facet_top`.

In `CarrierSentences.lean`:

```lean
def IsRidge {W : Type} {d : ℕ} (x : W → Fin d → ℝ) (V0 G : Set W) : Prop := IsFace x G ∧ G ⊆ V0 ∧ G ≠ V0 ∧ ∀ G', IsFace x G' → G ⊆ G' → G' ⊆ V0 → G' = G ∨ G' = V0
theorem one_facet_top {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} (hD : 1 ≤ D) {W : Type} [Fintype W] {X : Basic E H → W → Fin (D + 1) → ℝ} (poly : ∀ y, IsPolytope (X y)) (same : ∀ y y', IsCombIso (X y) (X y') (Equiv.refl W))
    (reg : ∀ v k, Reg E H fun y => X y v k) {V0 : Set W} (h0 : ∀ y, IsFacet (X y) V0) (p1 : ∀ y, ∀ v ∈ V0, Nat.card {F : Set W // IsFacet (X y) F ∧ v ∈ F} = D + 1) (y : Basic E H) :
    (∀ v ∈ V0, Nat.card {G : Set W // IsRidge (X y) V0 G ∧ v ∈ G} = D) ∧ (∀ v ∈ V0, ∀ v' ∈ V0, Relation.ReflTransGen (Eg (X y) V0) v v') ∧ ∃ v v', Eg (X y) V0 v v'
```

Differences and notes:

- Lean is stronger: only (P1) and "`V_0` is a facet" are used, not (P3), and `D ≥ 1`.

## Text after Corollary 6.3, paths

Printed text:

> For $b\in A_j$ and $a\in A_{j-k}$, $1\le k\le j$, a *path* from $b$ to $a$ consists of a sequence $b=b_0,b_1,\dots,b_k=a$ and of numbers $r_0,\dots,r_{k-1}$ with $b_{l+1}=a(b_l,r_l)$. It leads to a face of $P_b$ of the type of $P_a$: take the marked facet of $P_b$ with the number $r_0$, in it the marked facet with the number $r_1$, and so on. In the coordinates $\Theta_b$ and $\Theta_a$ the restriction map to this face is the composition of the maps $f_{b_l,r_l}$. So if two paths from $b$ to $a$ have the same composed map, then their restriction maps are equal, because $\Theta_a$ is injective, and in each realization of $P_b$ the two faces at their ends have the same shape. They need not be the same face: if $a(b,1)=a(b,2)$ and $f_{b,1}=f_{b,2}$, the two marked facets are disjoint.

Status: proved. Lean: `MarkedFacets.Marked.path_restriction`, `MarkedFacets.Marked.equal_maps_equal_restrictions`, `MarkedFacets.Marked.one_step_faces_disjoint`, `MarkedFacets.Marked.faces_need_not_agree`, `MarkedFacets.Marked.graded_diagram`, `MarkedFacets.Marked.same_shape_of_equal_maps`.

In `GradedDiagrams.lean`:

```lean
structure GradedDiagram where
  Node : ℕ → Type
  num : ∀ i, Node i → ℕ
  space : ∀ i a, Set (Fin (num i a) → ℝ)
  Arrow : ∀ i, Node (i + 1) → Type
  tgt : ∀ i b, Arrow i b → Node i
  map : ∀ i b k, space (i + 1) b → space i (tgt i b k)
  finite : ∀ i b, Finite (Arrow i b)
  basic : ∀ i a, IsBasic (space i a)
  nonempty : ∀ i a, (space i a).Nonempty
  regular : ∀ i b k, IsRegularMap (map i b k)

namespace GradedDiagram
variable (D : GradedDiagram)
inductive Path : ∀ {i j : ℕ}, D.Node i → D.Node j → Type
  | nil {i : ℕ} (a : D.Node i) : Path a a
  | cons {i j : ℕ} (b : D.Node (i + 1)) (k : D.Arrow i b) {a : D.Node j} (π : Path (D.tgt i b k) a) : Path b a
def Path.map : ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → D.space i b → D.space j a
  | _, _, _, _, .nil _, y => y
  | _, _, _, _, .cons b k π, y => π.map (D.map _ b k y)
def Path.res {d : ℕ} {V : ∀ i, D.Node i → Type} {P : ∀ i a, V i a → Fin (d + i) → ℝ} (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k))) :
    ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → ShapeSpace (P i b) → ShapeSpace (P j a)
  | _, _, _, _, .nil _, c => c
  | _, _, _, _, .cons b k π, c => π.res ρ (ρ _ b k c)
def Path.names {V : ∀ i, D.Node i → Type} (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) : ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → V j a → V i b
  | _, _, _, _, .nil _, x => x
  | _, _, _, _, .cons b k π, x => e _ b k (π.names e x)
theorem path_restriction (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} [∀ i a, Fintype (V i a)] {P : ∀ i a, V i a → Fin (d + i) → ℝ} (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
    (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k)))
    (h : ∀ i b k, IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) {i j : ℕ} {b : D.Node i} {a : D.Node j} (π : D.Path b a) :
    IsRestrictionMap (P j a) (P i b) (π.names e) (π.res ρ) ∧ ∀ c, Θ j a (π.res ρ c) = π.map (Θ i b c)
theorem graded_diagram (D : GradedDiagram) {d : ℕ} (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : ∀ i, D.Node i → Type) (_ : ∀ i a, Fintype (V i a)) (P : ∀ i a, V i a → Fin (d + i) → ℝ) (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
      (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k))),
      (∀ i a, IsPolytope (P i a) ∧ N < Fintype.card (V i a) ∧ HasNoSymmetry (P i a) ∧ IsBiregular (Θ i a) ∧ ∀ c (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ i a c).1 k ∈ L) ∧
      (∀ i b, PairwiseDisjoint (e i b)) ∧
      (∀ i b k, IsFacet (P (i + 1) b) (Set.range (e i b k)) ∧ IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) ∧
      (∀ {i j : ℕ} {b : D.Node i} {a : D.Node j} (π : D.Path b a), IsRestrictionMap (P j a) (P i b) (π.names e) (π.res ρ) ∧ ∀ c, Θ j a (π.res ρ c) = π.map (Θ i b c)) ∧
      ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j} (π π' : D.Path b a), π.map = π'.map → π.res ρ = π'.res ρ
```

In `Levels.lean`:

```lean
theorem same_shape_of_equal_maps {I V : Type} {r d : ℕ} {G : I → Fin r → ℝ} {v : V → Fin d → ℝ} {e e' : I → V} {ρ ρ' : ShapeSpace v → ShapeSpace G} (h : IsRestrictionMap G v e ρ) (h' : IsRestrictionMap G v e' ρ') (q : ρ = ρ')
    (w : Realization v) : (∃ G₁ : Realization G, IsFaceWithShape G₁.1 w.1 e) ∧ (∃ G₂ : Realization G, IsFaceWithShape G₂.1 w.1 e') ∧
      ∀ G₁ G₂ : Realization G, IsFaceWithShape G₁.1 w.1 e → IsFaceWithShape G₂.1 w.1 e' → IsProjIso G₁.1 G₂.1 (Equiv.refl I)
```

In `PathsEveryChoice.lean`:

```lean
theorem equal_maps_equal_restrictions (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} [∀ i a, Fintype (V i a)] {P : ∀ i a, V i a → Fin (d + i) → ℝ} (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
    (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k)))
    (h : ∀ i b k, IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) {i j : ℕ} {b : D.Node i} {a : D.Node j}
    (π π' : D.Path b a) (q : π.map = π'.map) :
    π.res ρ = π'.res ρ ∧ ∀ w : Realization (P i b), (∃ G₁ : Realization (P j a), IsFaceWithShape G₁.1 w.1 (π.names e)) ∧ (∃ G₂ : Realization (P j a), IsFaceWithShape G₂.1 w.1 (π'.names e)) ∧
      ∀ G₁ G₂ : Realization (P j a), IsFaceWithShape G₁.1 w.1 (π.names e) → IsFaceWithShape G₂.1 w.1 (π'.names e) → IsProjIso G₁.1 G₂.1 (Equiv.refl _)
theorem one_step_faces_disjoint (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} {P : ∀ i a, V i a → Fin (d + i) → ℝ} (poly : ∀ i a, IsPolytope (P i a)) (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) {i : ℕ} (b : D.Node (i + 1))
    (pd : PairwiseDisjoint (e i b)) {k k' : D.Arrow i b} (ne : k ≠ k') :
    Disjoint (Set.range ((Path.cons b k (.nil _)).names e)) (Set.range ((Path.cons b k' (.nil _)).names e)) ∧
      Set.range ((Path.cons b k (.nil _)).names e) ≠ Set.range ((Path.cons b k' (.nil _)).names e)
theorem faces_need_not_agree {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {f : S → S} (hf : IsRegularMap f) {d : ℕ} (hd : 4 ≤ d) :
    ∃ (V : ℕ → Type) (_ : ∀ i, Fintype (V i)) (P : ∀ i, V i → Fin (d + i) → ℝ) (Θ : ∀ i, ShapeSpace (P i) ≃ₜ S) (e : ∀ i, Fin 2 → V i → V (i + 1)) (ρ : ∀ i, Fin 2 → ShapeSpace (P (i + 1)) → ShapeSpace (P i)),
      (∀ i, IsPolytope (P i) ∧ IsBiregular (Θ i)) ∧
      (∀ i k, IsFacet (P (i + 1)) (Set.range (e i k)) ∧ IsRestrictionMap (P i) (P (i + 1)) (e i k) (ρ i k) ∧ ∀ c, Θ i (ρ i k c) = f (Θ (i + 1) c)) ∧
      ∀ i, ρ i 0 = ρ i 1 ∧ Disjoint (Set.range (e i 0)) (Set.range (e i 1)) ∧ Set.range (e i 0) ≠ Set.range (e i 1)
```

Differences and notes:

- Reader: `path_restriction` STRONGER for the first sentences: a path leads to a face of the type of the polytope at its end, and the restriction map to this face is the composition of the maps `f`. It holds for all polytopes with the property of Corollary 6.3 for one step. `Path` also has the path without a step; the text has `k ≥ 1`.
- Reader: `same_shape_of_equal_maps` SAME for "the two faces have the same shape": if the two restriction maps are equal, then in each realization the two faces have the same shape. It holds for any polytopes.
- Reader: `graded_diagram` WEAKER. Its last clause says that two paths with the same composed map have equal restriction maps, but only for the polytopes that the theorem constructs. For these polytopes it gives more than the text: more than `N` vertices, no symmetry, and a clause on fields.
- Reader: `equal_maps_equal_restrictions` STRONGER for the sentence on two paths with the same composed map: for all polytopes with the property of Corollary 6.3 for one step, equal composed maps give equal restriction maps, and the two faces have the same shape in each realization. It also allows paths without a step.
- Reader: `one_step_faces_disjoint` SAME for the last sentence: the faces of two different marked facets of one polytope are disjoint, so they are different. That the marked facets are disjoint is the hypothesis, from Corollary 6.3.
- Reader: `faces_need_not_agree` WEAKER than the last sentence: it gives examples, but only with one set `S` and one map `f : S → S`. `one_step_faces_disjoint` has the general case.
- All printed clauses together: `path_restriction` for the face at the end of a path and for the composition of the maps, `equal_maps_equal_restrictions` for equal composed maps, `one_step_faces_disjoint` for the last sentence.
- Reader, against the printed text: `graded_diagram` WEAKER: the sentence on two paths only for the polytopes that it constructs. `equal_maps_equal_restrictions` has the rest. `faces_need_not_agree` WEAKER: examples with one set and one map only. `one_step_faces_disjoint` has the rest.

## Sentence after Corollary 7.1, a simplex

Printed text:

> So for these polytopes the only trace of the other convention is a factor $\mathbb R^d$. For an arbitrary polytope this can fail: a simplex has one realization up to affine maps.

Status: proved. Lean: `MarkedFacets.Marked.simplex_one_affine_class`.

In `ShortSentences.lean`:

```lean
variable {d : ℕ} {V : Type} [Fintype V]
theorem simplex_one_affine_class (h : Fintype.card V = d + 1) {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    (∀ c c' : AffineSpace v, c = c') ∧ Nonempty (AffineSpace v) ∧ ∀ (S : Type) [TopologicalSpace S], 1 ≤ d → IsEmpty (AffineSpace v ≃ₜ S × (Fin d → ℝ))
```

Differences and notes:

- Reader: `simplex_one_affine_class` SAME: a simplex has one affine class, and for `d ≥ 1` its affine realization space is not homeomorphic to a product `S × ℝ^d`.

## Section 7.2, explicit functions

Printed text:

> For finitely many explicit functions there is a model of the basic set (Definition 1.5) on which they are regular.

Status: proved. Lean: `PT4.Jm.modelEx`.

In `Library/TwoPolygonsJointAll/Words.lean`:

```lean
def ModelEx : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (k : ℕ) (f : Fin k → Basic E H → ℝ), (∀ i, Expl E H (f i)) →
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsClosed (Basic E' H') ∧ IsModel E H E' H' θ ∧ ∀ i, Reg E' H' fun y => f i (θ y)
```

In `Library/TwoPolygonsJointAll/Models.lean`:

```lean
theorem modelEx : ModelEx
```

Differences and notes:

- In `Library/TwoPolygonsJointAll/Models.lean`. Lean is stronger: the model is also closed.
- Reader, against the printed text: `modelEx` STRONGER: also that the model is closed if S is closed.

## Section 7.3, two conjectures of Chen and Padrol

Printed text:

> Chen and Padrol conjectured that for each $d>3$ there are $d$-polytopes that are not $(0,d-1)$-scribable [Chen and Padrol, Conjecture 8.1]. Part (ii) of the next corollary proves the conjecture in the strong sense.
>
> In the strong sense an $(i,j)$-scribable polytope is $(0,d-1)$-scribable, for all $0\le i\le j\le d-1$ [Chen and Padrol, Lemma 3.12(i)]. So the polytope in (ii) is not $(i,j)$-scribable for any $i\le j$. In particular it has no realization with all vertices on a sphere, and none with all facets tangent to a sphere. The case $i=1$, $j=d-1$ proves another conjecture of Chen and Padrol, in the strong sense, for each odd $d\ge5$. They state it for each odd $d\ge3$ [Chen and Padrol, Conjecture 8.2], and the case $d=3$ is not covered here.

Status: proved. Lean: `MarkedFacets.Marked.chen_padrol_conjecture_8_1`, `MarkedFacets.Marked.not_scribable_shape`, `MarkedFacets.Marked.not_scribable`, `MarkedFacets.Marked.chen_padrol_conjecture_8_2_from_four`.

In `Scribability.lean`:

```lean
theorem chen_padrol_conjecture_8_1 : ∀ d : ℕ, 3 < d → ∃ P : Set (ℝ × (Fin d → ℝ)), IsSphericalPolytope P ∧ ¬ IsScribable 0 (d - 1) P
theorem chen_padrol_conjecture_8_2_from_four : ∀ d : ℕ, 3 < d → ∃ P : Set (ℝ × (Fin d → ℝ)), IsSphericalPolytope P ∧ ¬ IsScribable 1 (d - 1) P
```

Differences and notes:

- Reader: `chen_padrol_conjecture_8_1` SAME, in the strong sense. `chen_padrol_conjecture_8_2_from_four` STRONGER than the case that the text names: all `d ≥ 4`. The reader compared the conjectures with their quotation in the text, not with the paper of Chen and Padrol.
- `not_scribable_shape` excludes all pairs `(i,j)` for one polytope, so the cited Lemma 3.12(i) is not used.
- The sentence on spheres is a case of `not_scribable`: it excludes each realization with all vertices outside an open ball and a point of the closed ball in each facet.
- Nothing is claimed for `d = 3`.
- Reader, against the printed text: `chen_padrol_conjecture_8_1` SAME. `chen_padrol_conjecture_8_2_from_four` STRONGER: every d ≥ 4; the text names the odd d ≥ 5.

## Section 8.1, the position forms

Printed text:

> The form $\ell_j$ is unique up to a positive factor. If the $F_j$ are regular families, the $\ell_j$ can be chosen regular in $y$, as in Step 2.d.

Status: proved. Lean: `MarkedFacets.Remarks.position_forms_unique`, `MarkedFacets.Remarks.regular_position_forms`.

In `IntervalReason.lean`:

```lean
variable {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
theorem position_forms_unique {F : ∀ j, V j → Fin 5 → ℝ} (hF : IsSystem L F) {l l' : J → Fin 5 → ℝ} (h : ArePositionForms F l) (h' : ArePositionForms F l') {i j : J} (ij : i ≠ j) (v : V i) : ∃ t : ℝ, 0 < t ∧ l' j = t • l j
```

In `FormSentences.lean`:

```lean
variable {ν : Type} {S : Set (ν → ℝ)}
theorem regular_position_forms {ν J : Type} {S : Set (ν → ℝ)} (J2 : ∀ j : J, ∃ i, i ≠ j) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily L F) :
    ∃ l : J → S → Fin 5 → ℝ, (∀ j a, IsRegularOn S fun y => l j y a) ∧ ∀ y, ArePositionForms (F y) fun j => l j y
```

Differences and notes:

- `regular_position_forms` is stronger than the print: `S` is any set, not only a basic one. There are at least two facets.

## Section 10, continuous slabs over a compact set

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> Over a compact set, small functions can be replaced by small constants. So the slabs of Section 9 exist for continuous bodies too, with ``continuous'' for ``explicit'' in Steps 9.a to 9.f. In Step 9.f no model is needed then: the $w_i$ may be taken continuous on $S$.

Status: proved. Lean: `MarkedFacets.Remarks.continuous_body`, `MarkedFacets.Remarks.continuous_rules_for_slabs`, `MarkedFacets.Remarks.continuous_cuts`, `MarkedFacets.Remarks.continuous_to_tetrahedron`, `MarkedFacets.Remarks.continuous_single_matrices`, `MarkedFacets.Remarks.continuous_steps`, `MarkedFacets.Remarks.continuous_small_steps`, `MarkedFacets.Remarks.null_homotopic_changes_continuous`.

In `ContinuousSlabs.lean`:

```lean
variable {S : Type} [TopologicalSpace S] {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}
abbrev Cont (S : Type) [TopologicalSpace S] : Set (S → ℝ) := {f | Continuous f}
theorem continuous_body : Body (Cont S) D ↔ (∀ y, PU6.IsPolytope (D y)) ∧ (∀ y z, PU6.IsCombIso (D y) (D z) (Equiv.refl V)) ∧ ∀ v, Continuous fun y => D y v
theorem continuous_rules_for_slabs [Nonempty S] (B : Body (Cont S) D) (BC : Body (Cont S) C) (B' : Body (Cont S) D') :
    (Rel (Cont S) D D' → ∀ (A : S → M3) (s : S → ℝ) (b b' : S → EV 3), Continuous A → (∀ y, (A y).det ≠ 0) → Continuous s → (∀ y, 0 < s y) → Continuous b → Continuous b' →
      Rel (Cont S) (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel (Cont S) D D' → Rel (Cont S) D' D) ∧
    (Rel (Cont S) D C → Rel (Cont S) C D' → Rel (Cont S) D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab (Cont S) D C X i j → IsSlab (Cont S) C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab (Cont S) D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y)
theorem continuous_cuts [Nonempty S] (B : Body (Cont S) D) {c : S → ℝ} {a : S → EV 3} (cc : Continuous c) (ca : Continuous a) (h0 : ∀ y v, c y + a y ⬝ᵥ D y v ≠ 0)
    (Zs : Set V) (hZ : ∀ y v, c y + a y ⬝ᵥ D y v < 0 ↔ v ∈ Zs) (hn : Zs ≠ Set.univ) :
    ∃ (W : Type) (_ : Fintype W) (D1 : S → W → EV 3), Body (Cont S) D1 ∧ (∀ y, convexHull ℝ (Set.range (D1 y)) = convexHull ℝ (Set.range (D y)) ∩ {p | 0 ≤ c y + a y ⬝ᵥ p}) ∧ Rel (Cont S) D D1
theorem continuous_to_tetrahedron [Nonempty S] (B : Body (Cont S) D) :
    ∃ (A : S → M3) (b : S → EV 3), Continuous A ∧ (∀ y, (A y).det ≠ 0) ∧ Continuous b ∧ Rel (Cont S) D fun y t => A y *ᵥ tet t + b y
theorem continuous_single_matrices [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel (Cont S) (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, Continuous a → (∀ y i, 0 < a y i) → Rel (Cont S) (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f : S → ℝ, Continuous f → Rel (Cont S) (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v
theorem continuous_steps {S : Type} [TopologicalSpace S] [CompactSpace S] {n : ℕ} {H : I × S → EuclideanSpace ℝ (Fin n)} (hH : Continuous H) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (k : ℕ) (w : ℕ → S → EuclideanSpace ℝ (Fin n)), (∀ i, Continuous (w i)) ∧ (∀ y, w 0 y = H (0, y)) ∧ (∀ y, w k y = H (1, y)) ∧ (∀ i y, ‖w i y - w (i + 1) y‖ ≤ δ) ∧ ∀ i y, ∃ t : I, w i y = H (t, y)
```

In `ContinuousNullChanges.lean`:

```lean
theorem continuous_small_steps {S : Type} [TopologicalSpace S] [CompactSpace S] {H : I × S → M3} (hH : Continuous H) (h0 : ∀ x, (H x).det ≠ 0) {U : Set M3} (hU : IsOpen U) (h1 : (1 : M3) ∈ U) :
    ∃ (n : ℕ) (w : ℕ → S → M3), 0 < n ∧ (∀ k, Continuous (w k)) ∧ (∀ k y, (w k y).det ≠ 0) ∧ (∀ y, w 0 y = H (0, y)) ∧ (∀ y, w n y = H (1, y)) ∧ ∀ k y, (w k y)⁻¹ * w (k + 1) y ∈ U
theorem null_homotopic_changes_continuous {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] {A : S → M3} (N : NullG {g : I × S → ℝ | Continuous g} A) :
    Rel {f : S → ℝ | Continuous f} (fun y v => A y *ᵥ cube v) fun _ => cube
```

Differences and notes:

- Reader: `continuous_rules_for_slabs` (Step 9.a), `continuous_cuts` (Step 9.b), `continuous_to_tetrahedron` (Step 9.c) and `continuous_single_matrices` (Step 9.d) STRONGER: all of the step with continuous data, and `S` is any non-empty space. `continuous_body` SAME: the definition of a body with "continuous" for "explicit". `continuous_steps` STRONGER: all of Step 9.e with continuous maps on a compact space; the homotopy need not be semialgebraic.
- Reader: `continuous_small_steps` SAME, for the last printed sentence. `null_homotopic_changes_continuous` STRONGER than Step 9.f for continuous maps: every non-empty compact space.
- In Step 9.d the constant polytopes have real algebraic vertices, as printed there.
- The first printed sentence is the reason for the second one. It has no theorem of its own.

## Section 10.1, frusta

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> *Frusta.* Let $D$ be a body with $0$ in its interior and $\eta>0$. The hull of $D\times\{0\}\cup(1+\eta)D\times\{1\}$ is a slab from $D$ to $(1+\eta)D$ with (10.1), because a facet other than the ends touches both ends in the faces with one and the same outer normal.

Status: proved. Lean: `MarkedFacets.Remarks.frustum_slab`.

In `FrustaAndForms.lean`:

```lean
def frustum {A : Type} {n : ℕ} (η : ℝ) (D : A → Fin n → ℝ) : Fin 2 × A → Fin (n + 1) → ℝ := fun v => (![vecCons 0 (D v.2), vecCons 1 ((1 + η) • D v.2)] : Fin 2 → Fin (n + 1) → ℝ) v.1
theorem frustum_slab [Finite A] (hη : 0 < η) (hD : IsPolytope D) (h0 : (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D))) :
    IsPolytope (frustum η D) ∧ (∀ j, IsFacet (frustum η D) {v | v.1 = j}) ∧
      (∀ D' : A → Fin n → ℝ, (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D')) → (∀ F, IsFace D F ↔ IsFace D' F) → ∀ Z, IsFace (frustum η D) Z ↔ IsFace (frustum η D') Z) ∧
      ∀ (b : ℝ) (a : Fin (n + 1) → ℝ), (∀ v, 0 ≤ b + ∑ k, a k * frustum η D v k) → IsFacet (frustum η D) {v | b + ∑ k, a k * frustum η D v k = 0} → (∀ j, {v | b + ∑ k, a k * frustum η D v k = 0} ≠ {v | v.1 = j}) →
        b + ∑ k, a k * (vecCons 0 0 : Fin (n + 1) → ℝ) k < b + ∑ k, a k * (vecCons 1 0 : Fin (n + 1) → ℝ) k
```

Differences and notes:

- Lean is stronger: every dimension `n`, not only three. The printed reason, one outer normal for both ends, is not in the statement.
- The vertices are products of `η` and the coordinates of `D`. That they are regular if these are regular is not a clause of the statement.

## Section 10, fine subdivisions

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> To divide polytopes or cones into simplices by an order of the vertices or rays means to pull the first vertex, and to do the same in the faces that do not contain it. With one order these divisions agree on common faces. For a fan choose one continuous generator on each ray, and divide the simplices of these generators. The edgewise subdivision of a simplex into $r^3$ small simplices is given by an order of the names of the vertices. It agrees on common faces, and its simplices have only finitely many shapes, up to scale and for all $r$ together [Edelsbrunner and Grayson]. So for a compact family of simplices the condition in Step 10.f holds with one $\vartheta$ for all $r$.

Status: proved. Lean: `MarkedFacets.Remarks.Collar.pulling_polytopes`, `MarkedFacets.Remarks.Collar.pulling_cones`, `MarkedFacets.Remarks.Collar.edgewise_division`, `MarkedFacets.Remarks.Collar.edge_face`, `MarkedFacets.Remarks.Collar.edge_count`, `MarkedFacets.Remarks.Collar.edge_count_three`, `MarkedFacets.Remarks.Collar.finitely_many_shapes`, `MarkedFacets.Remarks.Collar.small_cones`.

In `PullingByOrder.lean`:

```lean
variable {N : Type} [Fintype N] [LinearOrder N] {E : Type} [AddCommGroup E] [Module ℝ E] {P : N → E}
def coneOf {N : Type} [Fintype N] (P : N → E) (F : Finset N) : Set E := {x | ∃ a : N → ℝ, (∀ v, 0 ≤ a v) ∧ supp a ⊆ F ∧ x = ∑ v, a v • P v}
def IsFace (P : N → E) (F G : Finset N) : Prop := G ⊆ F ∧ ∃ l : E →ₗ[ℝ] ℝ, ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)
structure IsFan (P : N → E) (𝒞 : Set (Finset N)) : Prop where
  pointed : ∀ C ∈ 𝒞, IsFace P C ∅
  meet : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, IsFace P C (C ∩ D) ∧ coneOf P C ∩ coneOf P D ⊆ coneOf P (C ∩ D)
def Faces (P : N → E) (𝒞 : Set (Finset N)) : Set (Finset N) := {G | ∃ C ∈ 𝒞, IsFace P C G}
inductive Pull (ℱ : Set (Finset N)) : Finset N → Finset N → Prop
  | nil {F : Finset N} : F ∈ ℱ → Pull ℱ F ∅
  | stay {F G : Finset N} {m : N} {σ : Finset N} : F ∈ ℱ → m ∈ F → (∀ v ∈ F, m ≤ v) → G ⊆ F → m ∉ G → Pull ℱ G σ → Pull ℱ F σ
  | add {F G : Finset N} {m : N} {σ : Finset N} : F ∈ ℱ → m ∈ F → (∀ v ∈ F, m ≤ v) → G ⊆ F → m ∉ G → Pull ℱ G σ → Pull ℱ F (insert m σ)
def Pulled (ℱ : Set (Finset N)) : Set (Finset N) := {σ | ∃ F, Pull ℱ F σ}
theorem pulling_cones {𝒞 : Set (Finset N)} (H : IsFan P 𝒞) :
    -- each vector has at most one list of coefficients
    (∀ w w' : N → ℝ, (∀ v, 0 ≤ w v) → (∀ v, 0 ≤ w' v) → supp w ∈ Pulled (Faces P 𝒞) → supp w' ∈ Pulled (Faces P 𝒞) → ∑ v, w v • P v = ∑ v, w' v • P v → w = w') ∧
    -- the simplicial cones of the division of a cell or face fill it
    (∀ F ∈ Faces P 𝒞, ∀ x, x ∈ coneOf P F ↔ ∃ w : N → ℝ, (∀ v, 0 ≤ w v) ∧ Pull (Faces P 𝒞) F (supp w) ∧ x = ∑ v, w v • P v) ∧
    -- they are simplicial cones, on old rays, and their faces are in the division
    (∀ F σ, Pull (Faces P 𝒞) F σ → σ ⊆ F ∧ (LinearIndependent ℝ fun v : σ => P v) ∧ ∀ τ ⊆ σ, Pull (Faces P 𝒞) F τ) ∧
    -- the divisions agree on common faces
    (∀ F ∈ Faces P 𝒞, ∀ F' ∈ Faces P 𝒞, ∀ σ, (Pull (Faces P 𝒞) F σ ∧ σ ⊆ F' ↔ Pull (Faces P 𝒞) (F ∩ F') σ) ∧ (Pull (Faces P 𝒞) F' σ ∧ σ ⊆ F ↔ Pull (Faces P 𝒞) (F ∩ F') σ))
def IsPolyFace (P : N → E) (F G : Finset N) : Prop := G ⊆ F ∧ ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ v ∈ F, c ≤ l (P v) ∧ (l (P v) = c ↔ v ∈ G)
def IsComplex (P : N → E) (𝒞 : Set (Finset N)) : Prop := ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, IsPolyFace P C (C ∩ D) ∧ convexHull ℝ (P '' C) ∩ convexHull ℝ (P '' D) ⊆ convexHull ℝ (P '' (C ∩ D : Finset N))
def PolyFaces (P : N → E) (𝒞 : Set (Finset N)) : Set (Finset N) := {G | ∃ C ∈ 𝒞, IsPolyFace P C G}
theorem pulling_polytopes {𝒞 : Set (Finset N)} (H : IsComplex P 𝒞) :
    -- the division by the order is a division of the union of the polytopes into simplices
    Division P (Pulled (PolyFaces P 𝒞)) (⋃ C ∈ 𝒞, convexHull ℝ (P '' C)) ∧
    -- the simplices of the division of one polytope or face are a division of it
    (∀ F ∈ PolyFaces P 𝒞, Division P {σ | Pull (PolyFaces P 𝒞) F σ} (convexHull ℝ (P '' F))) ∧
    -- the divisions agree on common faces
    (∀ F ∈ PolyFaces P 𝒞, ∀ F' ∈ PolyFaces P 𝒞, ∀ σ, (Pull (PolyFaces P 𝒞) F σ ∧ σ ⊆ F' ↔ Pull (PolyFaces P 𝒞) (F ∩ F') σ) ∧ (Pull (PolyFaces P 𝒞) F' σ ∧ σ ⊆ F ↔ Pull (PolyFaces P 𝒞) (F ∩ F') σ))
```

In `EdgewiseDivision.lean`:

```lean
def Near (a b : W → ℕ) : Prop := (∀ w, a w ≤ b w ∧ b w ≤ a w + 1) ∨ ∀ w, b w ≤ a w ∧ a w ≤ b w + 1
structure Wt (𝒯 : Set (Finset N)) (w : N → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  tab : supp w ∈ 𝒯
structure Division (P : N → E) (𝒯 : Set (Finset N)) (X : Set E) : Prop where
  down : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯
  inj : ∀ w w', Wt 𝒯 w → Wt 𝒯 w' → ∑ i, w i • P i = ∑ i, w' i • P i → w = w'
  fill : ∀ x, x ∈ X ↔ ∃ w, Wt 𝒯 w ∧ x = ∑ i, w i • P i
def Lists (W : Type) [Fintype W] (r : ℕ) : Type := {n : W → Fin (r + 1) // ∑ w, (n w : ℕ) = r}
def Lists.at {r : ℕ} (n : Lists W r) (w : W) : ℕ := (n.1 w : ℕ)
noncomputable def Lists.car {r : ℕ} (n : Lists W r) : Finset W := univ.filter fun w => n.at w ≠ 0
def Edge (𝒯 : Set (Finset W)) (r : ℕ) : Set (Finset (Lists W r)) :=
  {σ | σ.biUnion Lists.car ∈ 𝒯 ∧ ∀ n ∈ σ, ∀ n' ∈ σ, Near (cum n.at) (cum n'.at)}
noncomputable def place (P : W → E) {r : ℕ} (n : Lists W r) : E := ∑ w, ((n.at w : ℝ) / r) • P w
theorem edgewise_division (r0 : 0 < r) {P : W → E} {𝒯 : Set (Finset W)} {X : Set E} (D : Division P 𝒯 X) : Division (place P) (Edge 𝒯 r) X
theorem edge_face (𝒯 : Set (Finset W)) (A : Finset W) (σ : Finset (Lists W r)) : σ ∈ Edge {B | B ∈ 𝒯 ∧ B ⊆ A} r ↔ σ ∈ Edge 𝒯 r ∧ ∀ n ∈ σ, n.car ⊆ A
```

In `EdgewiseShapes.lean`:

```lean
variable {W : Type} [Fintype W] [LinearOrder W] {d : ℕ}
theorem edge_count (hW : Fintype.card W = d + 1) (r : ℕ) : {σ : Finset (Lists W r) | σ ∈ Edge Set.univ r ∧ σ.card = d + 1}.ncard = r ^ d
theorem edge_count_three (hW : Fintype.card W = 4) (r : ℕ) : {σ : Finset (Lists W r) | σ ∈ Edge Set.univ r ∧ σ.card = 4}.ncard = r ^ 3
theorem finitely_many_shapes (W : Type) [Fintype W] [LinearOrder W] : ∃ 𝒬 : Finset (Finset (W → ℤ)), ∀ r : ℕ, 0 < r → ∀ (𝒯 : Set (Finset W)), ∀ σ ∈ Edge 𝒯 r, ∃ Q ∈ 𝒬, Q.card = σ.card ∧
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (P : W → E), ∃ v : E, place P '' (σ : Set (Lists W r)) = (fun m : W → ℤ => v + (1 / (r : ℝ)) • ∑ w, (m w : ℝ) • P w) '' (Q : Set (W → ℤ))
```

In `SmallCones.lean`:

```lean
theorem small_cones {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
      (∀ n : Lists W r, n.car ∈ 𝒯 → 1 / a ≤ ‖place (P y) n‖ ∧ ‖place (P y) n‖ ≤ a) ∧
      ∀ σ ∈ Edge 𝒯 r, σ.card = k + 1 → Small k a ϑ μ0 (place (P y)) (σ : Set (Lists W r))
```

Differences and notes:

- Reader, first two sentences: `pulling_cones` SAME for cones and `pulling_polytopes` SAME for polytopes, in each dimension.
- Reader, edgewise subdivision: `edgewise_division` says that it is a triangulation of the same set, by one table that depends on the order of the names only; `edge_face` SAME: it agrees on common faces; `edge_count_three` SAME: the number `r^3`, and `edge_count` STRONGER: `r^d` in dimension `d`; `finitely_many_shapes` STRONGER: one finite list of shapes, chosen before `r` and before the positions. The paper cites Edelsbrunner and Grayson for the shapes; here they are proved.
- Reader, last sentence: `small_cones` STRONGER: one `ϑ` for all large `r`, for each compact family of simplicial cones, in every dimension. It does not use the two facts before it.
- `Division P 𝒯 X` says that the table `𝒯` of sets of names, with the positions `P`, is a triangulation of `X`: each point of `X` has exactly one list of weights with support in the table. `Lists W r` are the names of the new vertices, and `Edge 𝒯 r` is the table of the edgewise subdivision. `Small` is the condition of Step 10.f; it is in `Library/MarkedFacetSteps/SecantMaps.lean`.
- The sentence on the generators of a fan is a definition.
- Reader, against the printed text: `edgewise_division` WEAKER: not the number of the simplices and not that they have finitely many shapes. `edge_count_three` and `finitely_many_shapes` have the rest.

## Section 10, the rule for the collars

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> *Collars.* [...] Let a cell $C_j$ of our fans be the cone over a $3$-polytope $K$ that has triangles as $2$-faces and an interior point $c$. Let the cells that meet $K$ in a $2$-face fill the homothetic collar between $K$ and $c+(1+\varrho)(K-c)$, $\varrho(y)>0$, with one frustum over each $2$-face. We want to subdivide finely without dividing $K$. Let $\varrho_0>0$ be a constant smaller than all $\varrho(y)$, and cut the collar at $1+\varrho_0$. Divide the outer frusta into simplices by the order of the names, and take the edgewise subdivision outside the thin collar. 
>
> The thin collar lies between $K$ and the divided part. So its division must leave $K$ whole and must agree with the division outside. We proceed in two steps, first for its sides and then for its frusta. The side $e\times[1,1+\varrho_0]$ over an edge $e$ has a top edge that is already divided. We divide this side from the first vertex of $e$. Then we divide each thin frustum from the mean of its vertices. This is one constant rule. In the use below $\Upsilon_y$ is linear on the cones over $K$ and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one $\vartheta$.

Status: proved. Lean: `MarkedFacets.Remarks.Collar.whole_collar_rule`, `MarkedFacets.Remarks.Collar.frusta_division`, `MarkedFacets.Remarks.Collar.frusta_pulled`, `MarkedFacets.Remarks.Collar.outer_of_edge`, `MarkedFacets.Remarks.Collar.collar_use`, `MarkedFacets.Remarks.Collar.small_cones`, `MarkedFacets.Remarks.Collar.collar_rule`, `MarkedFacets.Remarks.Collar.collar_complex`.

In `CollarCoordinates.lean`:

```lean
variable {V : Type} [Fintype V] [LinearOrder V] {U : Type} [Fintype U]
noncomputable def supp {ι : Type} [Fintype ι] (f : ι → ℝ) : Finset ι := univ.filter fun i => f i ≠ 0
def Wall (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (α : Finset V) (β : Finset U) : Prop :=
  (β = ∅ ∧ α ∈ F) ∨ (α = ∅ ∧ β ∈ G) ∨ (β ∈ G ∧ ∃ a b, a ≤ b ∧ ({a, b} : Finset V) ∈ F ∧ ((α ⊆ {a} ∧ ∀ u ∈ β, car u ⊆ {a, b}) ∨ (α ⊆ {a, b} ∧ β ⊆ {top b})))
def Table (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (α : Finset V) (β : Finset U) (μ : Finset (Finset V)) : Prop :=
  Wall F G car top α β ∧ (μ = ∅ ∨ ∃ A ∈ F, A.card = 3 ∧ μ = {A} ∧ α ⊆ A ∧ ∀ u ∈ β, car u ⊆ A)
```

In `CollarRule.lean`:

```lean
variable {V : Type} [Fintype V] [LinearOrder V] {U : Type} [Fintype U] {E : Type} [AddCommGroup E] [Module ℝ E]
def faces (T : Set (Finset V)) : Set (Finset V) := {A | ∃ B ∈ T, A ⊆ B}
structure Body3 (p : V → E) (c : E) (T : Set (Finset V)) (h : Finset V → E →ₗ[ℝ] ℝ) : Prop where
  ne : T.Nonempty
  three : ∀ B ∈ T, B.card = 3
  vert : ∀ a, ∃ B ∈ T, a ∈ B
  form : ∀ B ∈ T, ∀ a, h B (p a - c) ≤ 1 ∧ (h B (p a - c) = 1 ↔ a ∈ B)
  tri : ∀ B ∈ T, AffineIndependent ℝ fun a : B => p a
  hull : ∀ x, x ∈ convexHull ℝ (Set.range p) ↔ ∀ B ∈ T, h B (x - c) ≤ 1
noncomputable def phi (p : V → E) (c : E) (z : V → ℝ) : E := ∑ a, z a • (p a - c)
structure Outer (p : V → E) (c : E) (T : Set (Finset V)) (h : Finset V → E →ₗ[ℝ] ℝ) (ρ : ℝ) (q : U → E) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) : Prop where
  empty : ∅ ∈ G
  down : ∀ A ∈ G, ∀ B ⊆ A, B ∈ G
  place : ∀ u, ∃ m : V → ℝ, (∀ a, 0 ≤ m a) ∧ ∑ a, m a = 1 ∧ (∀ a, m a ≠ 0 ↔ a ∈ car u) ∧ q u = c + (1 + ρ) • (∑ a, m a • p a - c)
  one : ∀ β ∈ G, ∃ A ∈ faces T, ∀ u ∈ β, car u ⊆ A
  copy : ∀ a, q (top a) = c + (1 + ρ) • (p a - c) ∧ car (top a) = {a} ∧ {top a} ∈ G
  inj : ∀ β β' : U → ℝ, (∀ u, 0 ≤ β u) → (∀ u, 0 ≤ β' u) → ∑ u, β u = 1 → ∑ u, β' u = 1 → supp β ∈ G → supp β' ∈ G → ∑ u, β u • q u = ∑ u, β' u • q u → β = β'
  cov : ∀ x, (∀ B ∈ T, h B (x - c) ≤ 1 + ρ) → (∃ B ∈ T, h B (x - c) = 1 + ρ) → ∃ β : U → ℝ, (∀ u, 0 ≤ β u) ∧ ∑ u, β u = 1 ∧ supp β ∈ G ∧ x = ∑ u, β u • q u
noncomputable def mid (p : V → E) (q : U → E) (top : V → U) (A : Finset V) : E := (6 : ℝ)⁻¹ • (∑ a ∈ A, p a + ∑ a ∈ A, q (top a))
noncomputable def pos (p : V → E) (q : U → E) (top : V → U) : V ⊕ U ⊕ Finset V → E := Sum.elim p (Sum.elim q (mid p q top))
def InTable (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (w : V ⊕ U ⊕ Finset V → ℝ) : Prop :=
  Table F G car top (supp fun a => w (.inl a)) (supp fun u => w (.inr (.inl u))) (supp fun A => w (.inr (.inr A)))
structure Weights (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (w : V ⊕ U ⊕ Finset V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  tab : InTable F G car top w
variable {p : V → E} {c : E} {T : Set (Finset V)} {h : Finset V → E →ₗ[ℝ] ℝ} {ρ : ℝ} {q : U → E} {G : Set (Finset U)} {car : U → Finset V} {top : V → U}
def Over (p : V → E) (c : E) (ρ : ℝ) (A : Finset V) : Set E := {x | ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ⊆ A ∧ 1 ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + ρ ∧ x = c + phi p c z}
theorem collar_rule (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) :
    -- parts of a simplex are simplices
    (∀ α β μ, Table (faces T) G car top α β μ → ∀ α' ⊆ α, ∀ β' ⊆ β, ∀ μ' ⊆ μ, Table (faces T) G car top α' β' μ') ∧
    -- each point has at most one list of weights
    (∀ w w', Weights (faces T) G car top w → Weights (faces T) G car top w' → ∑ i, w i • pos p q top i = ∑ i, w' i • pos p q top i → w = w') ∧
    -- the simplices fill the collar between K and c + (1 + ρ)(K - c)
    (∀ x, (∃ w, Weights (faces T) G car top w ∧ x = ∑ i, w i • pos p q top i) ↔ x ∈ (fun k => c + (1 + ρ) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)) ∧
    -- over each face A the simplices carried by A fill the part over A
    (∀ A ∈ faces T, ∀ x, (∃ w, Weights (faces T) G car top w ∧ (∀ a, w (.inl a) ≠ 0 → a ∈ A) ∧ (∀ u, w (.inr (.inl u)) ≠ 0 → car u ⊆ A) ∧ (∀ X, w (.inr (.inr X)) ≠ 0 → X ⊆ A) ∧ x = ∑ i, w i • pos p q top i) ↔ x ∈ Over p c ρ A) ∧
    -- K is not divided, and the outer division is not changed
    (∀ α, Table (faces T) G car top α ∅ ∅ ↔ α ∈ faces T) ∧ ∀ β, Table (faces T) G car top ∅ β ∅ ↔ β ∈ G
def Simplex (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (σ : Finset (V ⊕ U ⊕ Finset V)) : Prop :=
  Table F G car top (univ.filter fun a => .inl a ∈ σ) (univ.filter fun u => .inr (.inl u) ∈ σ) (univ.filter fun A => .inr (.inr A) ∈ σ)
theorem collar_complex (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) :
    (∀ σ, Simplex (faces T) G car top σ → AffineIndependent ℝ fun i : σ => pos p q top i) ∧
    ∀ σ σ', Simplex (faces T) G car top σ → Simplex (faces T) G car top σ' →
      convexHull ℝ (pos p q top '' σ) ∩ convexHull ℝ (pos p q top '' σ') = convexHull ℝ (pos p q top '' (σ ∩ σ' : Finset (V ⊕ U ⊕ Finset V)))
theorem outer_exists (K : Body3 p c T h) (ρ0 : 0 < ρ) : Outer p c T h ρ (fun a => c + (1 + ρ) • (p a - c)) (faces T) (fun a => {a}) id
theorem tetrahedron_body : Body3 tetV (0 : Fin 3 → ℝ) (Set.range fun j : Fin 4 => univ.erase j) tetH
```

In `OuterFrusta.lean`:

```lean
def Two (V : Type) : Type := V ⊕ V
def inn (a : V) : Two V := Sum.inl a
def out (a : V) : Two V := Sum.inr a
def out (a : V) : Two V := Sum.inr a
def First [LinearOrder (Two V)] (a b : V) : Prop :=
  (inn a < inn b ∧ inn a < out a ∧ inn a < out b) ∨ (out b < inn a ∧ out b < inn b ∧ out b < out a)
noncomputable def under (σ : Finset (Two V)) : Finset V := univ.filter fun a => inn a ∈ σ ∨ out a ∈ σ
def Stair [LinearOrder (Two V)] (F : Set (Finset V)) : Set (Finset (Two V)) := {σ | under σ ∈ F ∧ ∀ a b, a ≠ b → inn a ∈ σ → out b ∈ σ → First a b}
def level (p : V → E) (c : E) (s t : ℝ) : Two V → E := Sum.elim (fun a => c + (1 + s) • (p a - c)) fun a => c + (1 + t) • (p a - c)
def Shell (p : V → E) (c : E) (T : Set (Finset V)) (s t : ℝ) : Set E := {x | ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ∈ faces T ∧ 1 + s ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + t ∧ x = c + phi p c z}
abbrev Low (V : Type) [Fintype V] (r : ℕ) : Type := {n : Lists (Two V) r // ∀ a : V, n.at (out a) = 0}
noncomputable def lowCar (u : Low V r) : Finset V := univ.filter fun a => u.1.at (inn a) ≠ 0
def LowTable (F : Set (Finset V)) (r : ℕ) : Set (Finset (Low V r)) := {β | β.image Subtype.val ∈ Edge (Stair F) r}
def thinName : V ⊕ Low V r ⊕ Finset V → V ⊕ Lists (Two V) r ⊕ Finset V := Sum.map id (Sum.map Subtype.val id)
def outerName : Lists (Two V) r → V ⊕ Lists (Two V) r ⊕ Finset V := fun n => .inr (.inl n)
def Whole (F : Set (Finset V)) (r : ℕ) : Set (Finset (V ⊕ Lists (Two V) r ⊕ Finset V)) :=
  Rename thinName {σ | Simplex F (LowTable F r) lowCar lowTop σ} ∪ Rename outerName (Edge (Stair F) r)
noncomputable def wholePos (p : V → E) (c : E) (s t : ℝ) (r : ℕ) : V ⊕ Lists (Two V) r ⊕ Finset V → E :=
  Sum.elim p (Sum.elim (place (level p c s t)) (mid p (fun u : Low V r => place (level p c s t) u.1) lowTop))
theorem frusta_division [LinearOrder (Two V)] (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) : Division (level p c s t) (Stair (faces T)) (Shell p c T s t)
theorem outer_of_edge (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) : Outer p c T h s (fun u : Low V r => place (level p c s t) u.1) (LowTable (faces T) r) lowCar lowTop
theorem whole_collar_rule (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) :
    -- the constant table divides exactly the collar between K and c + (1 + ϱ)(K - c)
    Division (wholePos p c s t r) (Whole (faces T) r) {x | x ∈ (fun k => c + (1 + t) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)} ∧
    -- K is not divided
    ∀ α : Finset V, α.image Sum.inl ∈ Whole (V := V) (faces T) r ↔ α ∈ faces T
```

In `FrustaPulled.lean`:

```lean
noncomputable def cell (A : Finset V) (b₁ b₂ : Prop) : Finset (Two V) := univ.filter fun w => (∃ a ∈ A, w = inn a ∧ b₁) ∨ ∃ a ∈ A, w = out a ∧ b₂
def Frusta (T : Set (Finset V)) : Set (Finset (Two V)) := {X | ∃ B ∈ T, X = cell B True True}
theorem frusta_pulled (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) :
    IsComplex (level p c s t) (Frusta T) ∧ Pulled (PolyFaces (level p c s t) (Frusta T)) = Stair (faces T)
```

In `SmallCones.lean`:

```lean
theorem collar_use [LinearOrder (Two V)] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ y, Body3 (d y) 0 T (h y)) (ni : ∀ y, Function.Injective (N y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c)
    (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1) {ϱ : S → ℝ} (cϱ : Continuous ϱ) (ϱ0 : ∀ y, 0 < ϱ y)
    {C : S → Set E} (KC : ∀ y, convexHull ℝ (Set.range fun a => c y + N y (d y a)) ⊆ C y) {Υ : S → E → E} {L : S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ y x, x ≠ 0 → Metric.infDist x (C y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L y x) :
    ∃ s : ℝ, 0 < s ∧ (∀ y, s < ϱ y) ∧
      -- Υ_y is linear on the cones over K and over its thin collar
      (∀ y, ∀ x ∈ (fun k => c y + (1 + s) • (k - c y)) '' convexHull ℝ (Set.range fun a => c y + N y (d y a)), ∀ l : ℝ, 0 ≤ l → Υ y (l • x) = L y (l • x)) ∧
      -- the other new cones are small and satisfy the condition of Step 10.f with one ϑ
      ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
        (∀ n : Lists (Two V) r, n.car ∈ Stair (faces T) → 1 / a ≤ ‖place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y)) n‖ ∧ ‖place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y)) n‖ ≤ a) ∧
        ∀ σ ∈ Edge (Stair (faces T)) r, σ.card = k + 1 → Small k a ϑ μ0 (place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y))) (σ : Set (Lists (Two V) r))
```

Differences and notes:

- Reader: `whole_collar_rule` SAME: one table, in which no position occurs, is a triangulation of the whole collar between `K` and `c+(1+ϱ)(K-c)`, and `K` is not divided. `frusta_division` SAME: the outer frusta are divided by the order of the names, for any linear order. `outer_of_edge` SAME: the edgewise subdivision divides the outer boundary of the thin collar, with the properties `Outer`.
- Reader, last sentence: `collar_use` together with `small_cones` has it: one constant `ϱ_0` below all `ϱ(y)`, the maps are linear on the cones over `K` and over its thin collar, and the other new cones satisfy the condition of Step 10.f with one `ϑ`. `collar_use` alone is WEAKER. The next entry has the condition of Step 10.f for all new cones in one theorem.
- That the maps are linear within one angle of the cones is a hypothesis of `collar_use`. The paper gets it in the proof of Step 10.e; the statement of that step says only "in a neighbourhood". `MarkedFacets.motions` (Step 10.e) gives one angle for all `y`. `new_fan`, at part (4) of the proof of (∗) below, joins the collars and the other cells to one complete fan.
- `First` and `Stair` are the rule "pull the first vertex" for the frusta. `frusta_pulled` proves that they are this rule: the frusta meet in common faces, and the sets of `Stair` are the sets that the rule gives, for each order of the names.
- Reader: `collar_rule`, `collar_complex` SAME, for the thin collar only. There the division of the outer boundary is the hypothesis `Outer`; `outer_of_edge` proves it for the printed rule. `ρ` in `collar_rule` is the printed `ϱ_0`.
- `Body3` has the standard facts on a 3-polytope with triangles as 2-faces and an inner point, as hypotheses. `outer_exists` and `tetrahedron_body` are not printed claims; they show that the hypotheses can be met. The other theorems of the files are steps of the proof.
- Theorem G is proved in Lean without this rule as a statement of its own.
- Reader, against the printed text: `frusta_pulled` WEAKER: not that the simplices divide the frusta. `pulling_polytopes` has the rest. `collar_use` WEAKER: not the new cones outside the collar. `small_cones` has the rest.

## Section 10, the use of the rule for the collars

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> In the use below $\Upsilon_y$ is linear on the cones over $K$ and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one $\vartheta$.
>
> Let $\Delta_y$, $y\in S$, be complete fans with one table and with continuous generators of length in $[1/a,a]$. Let $\Upsilon_y$ be linear on some of the cones of dimension $4$, and let each other cone of dimension $4$ be simplicial, with generators $v_1,\dots,v_4$ whose simplex has a distance of at least $1/a$ from $0$ and a diameter $\mu\le\mu_0$. Suppose that each vector $x$ is $\alpha_1v_1+\sum_{i>1}\alpha_i(v_i-v_1)$ with $|\alpha_1|\le|x|/\vartheta$ and $|\alpha_i|\le|x|/(\vartheta\mu)$. [The condition of Step 10.f.]

Status: proved. Lean: `MarkedFacets.Remarks.Collar.new_cones`, `MarkedFacets.Remarks.Collar.collar_cones`, `MarkedFacets.Remarks.Collar.collar_lengths`, `MarkedFacets.Remarks.Collar.collar_use`, `MarkedFacets.Remarks.Collar.small_cones`.

In `CollarSecant.lean`:

```lean
theorem collar_cones [LinearOrder (Two V)] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ y, Body3 (d y) 0 T (h y)) (ni : ∀ y, Function.Injective (N y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c)
    (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1) {ϱ : S → ℝ} (cϱ : Continuous ϱ) (ϱ0 : ∀ y, 0 < ϱ y)
    {C : S → Set E} (KC : ∀ y, convexHull ℝ (Set.range fun a => c y + N y (d y a)) ⊆ C y) {Υ : S → E → E} {L : S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ y x, x ≠ 0 → Metric.infDist x (C y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L y x) :
    ∃ s : ℝ, 0 < s ∧ (∀ y, s < ϱ y) ∧
      -- the generators are continuous
      (∀ r i, Continuous fun y => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) ∧
      ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
        -- their lengths are in [1/a, a]
        (∀ σ ∈ Whole (V := V) (faces T) r, ∀ i ∈ σ, 1 / a ≤ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ∧ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ≤ a) ∧
        -- on the cone over K the map is linear
        (∀ x ∈ cone (fun a => c y + N y (d y a)) ((univ : Finset V) : Set V), Υ y x = L y x) ∧
        -- on each cone over a simplex of the collar it is linear, or the cone is small, if it has the full dimension
        ∀ σ ∈ Whole (V := V) (faces T) r, (∀ x ∈ cone (fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) (σ : Set _), Υ y x = L y x) ∨
          (Submodule.span ℝ ((fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) '' (σ : Set _)) = ⊤ → Small k a ϑ μ0 (fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) (σ : Set _))
def NewCone (T : ∀ j, Set (Finset (V j))) (c : J → S → E) (d : ∀ j, S → V j → F j) (N : ∀ j, S → F j →ₗ[ℝ] E) (ϱ : J → S → ℝ) (P : S → W → E) (𝒯 : Set (Finset W)) (s : J → ℝ) (r : ℕ) {A : Type} (v : S → A → E) (t : Set A) : Prop :=
  (∃ j, ∃ n : V j → A, Function.Injective n ∧ t = Set.range n ∧ ∀ y a, v y (n a) = c j y + N j y (d j y a)) ∨
  (∃ j, ∃ σ ∈ Whole (V := V j) (faces (T j)) r, ∃ n : V j ⊕ Lists (Two (V j)) r ⊕ Finset (V j) → A, Set.InjOn n σ ∧ t = n '' σ ∧ ∀ y, ∀ i ∈ σ, v y (n i) = c j y + N j y (wholePos (d j y) 0 (s j) (ϱ j y) r i)) ∨
  ∃ σ ∈ Edge 𝒯 r, ∃ n : Lists W r → A, Set.InjOn n σ ∧ t = n '' σ ∧ ∀ y, ∀ i ∈ σ, v y (n i) = place (P y) i
theorem new_cones {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y)) (ni : ∀ j y, Function.Injective (N j y)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cc : ∀ j, Continuous (c j))
    (cg : ∀ j, Continuous (g j)) (gp : ∀ j y a, g j y (c j y + N j y (d j y a)) = 1) (cϱ : ∀ j, Continuous (ϱ j)) (ϱ0 : ∀ j y, 0 < ϱ j y)
    {C : J → S → Set E} (KC : ∀ j y, convexHull ℝ (Set.range fun a => c j y + N j y (d j y a)) ⊆ C j y) {Υ : S → E → E} {L : J → S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ j y x, x ≠ 0 → Metric.infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j y x)
    (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ s : J → ℝ, (∀ j, 0 < s j ∧ ∀ y, s j < ϱ j y) ∧ ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r →
      ∀ (A : Type) [Fintype A] (v : S → A → E) (t : Set A), NewCone T c d N ϱ P 𝒯 s r v t →
        (∀ i ∈ t, Continuous fun y => v y i) ∧ ∀ y, (∀ i ∈ t, 1 / a ≤ ‖v y i‖ ∧ ‖v y i‖ ≤ a) ∧
          (Submodule.span ℝ (v y '' t) = ⊤ → (∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) t, Υ y x = M x) ∨ Small k a ϑ μ0 (v y) t)
```

In `CollarLengths.lean`:

```lean
theorem collar_lengths [LinearOrder (Two V)] (K : ∀ y, Body3 (d y) 0 T (h y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c) (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1)
    {ϱ : S → ℝ} (cϱ : Continuous ϱ) {s : ℝ} (s0 : 0 < s) (sϱ : ∀ y, s < ϱ y) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ r : ℕ, 0 < r → ∀ y, ∀ σ ∈ Whole (V := V) (faces T) r, ∀ i ∈ σ,
      1 / a ≤ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ∧ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ≤ a
```

`collar_use` is shown in the entry before this one, and `small_cones` at "Section 10, fine subdivisions".

Differences and notes:

- Reader: `new_cones` WEAKER. It is for all new cones: finitely many collars and all other cells. One `a` and one `ϑ` are chosen before `μ_0`, as Step 10.f needs, and it has the continuous generators, their lengths, the distance from `0`, the diameter and the coefficients. But for each cone of full dimension it says only "linear or small". Not in it: which cones are the linear ones.
- `collar_use` has this: `Υ_y` is linear on the cones over `K` and over its thin collar, and the cones over the simplices of the outer frusta are the small ones. The cones outside the collars are small by `small_cones`. So the theorems together have every printed clause, also for one `ϱ_0`: take the `ϱ_0` of `collar_use`; the lengths (`collar_lengths`) and the continuity (`wholePos_continuous`) hold for each `ϱ_0`, and `small_mono` gives one `a` and one `ϑ` for finitely many collars and the other cells. No single theorem states all of this at once.
- Reader: `collar_cones` WEAKER. It is for one collar and names the linear map on the cone over `K`. Not in it: the cones outside the collar (they are in `new_cones`), and that the map is linear on the thin collar (it is in `collar_use`).
- Reader: `collar_lengths` WEAKER: one number `a` for all `y` and all `r`, for the lengths of the generators in the collar only. The other parts of the condition are in `new_cones`.
- Hypothesis: `Υ_y` is linear within one angle `w` of the marked cones, for all `y`. `MarkedFacets.motions` (Step 10.e) gives this.
- `NewCone` lists the cones: over a polytope `K_j`, over a simplex of its divided collar, and over a simplex of the edgewise subdivision of the other cells. The paper has cones of dimension `4`; the theorems have each dimension `k + 1`.
- Reader, against the printed text: `new_cones` WEAKER: it does not say which cones are the linear ones. `collar_use` has the rest. `collar_cones` WEAKER: one collar only, not the cones outside it. `new_cones` has the rest. `collar_lengths` WEAKER: the lengths only. `new_cones` has the rest.

## Section 10, parts (1) and (2) and the middle of part (3) of the proof of (∗)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> (1) *Boxes.* [...] The homotopy of $\Omega=(A_j)$ to a constant gives paths $A_j^q=(x_j^q\,|\,N_j^q)$, $0\le q\le1$, from a constant matrix $A_j^0$ to $A_j(y)$, such that the vectors $x_j^q$ have pairwise different directions. By compactness there is a constant $r>0$ such that for all $(y,q)$ the cones over $x_j^q+2rN_j^qB$, $1\le j\le m$, meet pairwise in $0$ only. Step 10.e with $L_j=A_j^q(A_j^0)^{-1}$, applied to the cones over the constant doubled boxes $\bar B_j^0=x_j^0+2rN_j^0B$, gives homeomorphisms $\Upsilon_y$ that are linear near these cones, away from $0$, and that take the box $B_j^0=x_j^0+rN_j^0B$ to the box $B_j(y)=c_j+rN_jB$.
>
> (2) *A first family of fans.* Cut each square face of $B$ into two triangles along the diagonal through its first vertex, for an order of the names of the vertices of $B$, and cut the faces of all boxes in the same way. We describe a constant complete simplicial fan.
>
> *Outside the cones over the doubled boxes.* Cut $\mathbb R^4$ by the hyperplanes of all facets of these cones and by the linear hyperplanes that contain the centre of a doubled box and the chosen diagonal of one of its square faces. Divide the parts outside the cones over the doubled boxes into simplicial cones without new rays, by an order of the rays, and take a fine edgewise subdivision. It divides the boundary of each doubled box, and this division refines the chosen triangles.
>
> *Inside the cone over a box $B_j^0$.* Take the cones over the triangles of its boundary from its centre.
>
> *Between $B_j^0$ and $\bar B_j^0$.* There is one frustum over each triangle of the boundary of $B_j^0$. Its inner triangle is not divided, and its outer triangle is divided already. Divide the side over each edge $e$ of the inner triangle from the first vertex of $e$, with the given division of the outer edge, and then divide the frustum from the mean of its vertices.
>
> In the cones over the doubled boxes $\Upsilon_y$ is linear. All other cones are small if the edgewise subdivision is fine. So Step 10.f gives a family of complete fans with one table, and on the cones over the boxes $B_j^0$ its map is $\Upsilon_y$. So these fans contain the cones over the boxes $B_j(y)$ as unions of cones, with the chosen triangles on the boundary [...].
>
> (3) [...] The projection of this slab divides the enlarged box, outside the first end of the slab, into cells. Indeed, all facet forms other than those of the ends increase in the direction $p_1-p_0$. So over each point $x$ of $sN_jB\setminus\mathrm{int}\,D_j$ the slab is an interval $[t(x),1]$, and the other facets form the graph of the function $t$. Their projections divide $sN_jB\setminus\mathrm{int}\,D_j$ into cells with one table. The frustum from $D_j$ to $2D_j$ projects to a homothetic collar of $D_j$, with one frustum over each triangle of the boundary.
>
> In (4) we need one positive number below all widths of this collar, so we compute the width. Two facts give it: the place of the middle facet when two slabs are joined, and the effect of a scaling of the second end. Let $N(y)\ge1$ be the number in the proof of Step 9.a(c), so that the middle facet is $\frac1{N}(p_0+p_2)+2D_j$. If the second end is multiplied by $s$, then $p_2$ becomes $\frac1sp_2$ in terms of the new end point (Step 9.a(a)). On the slice where the two outer coordinates have the sum $1$ the middle facet becomes $(1+\varrho)D_j$ with $$1+\varrho(y)=\frac{2sN(y)}{s+1} .$$ Since $N\ge1$, we have $\varrho>0$ for each $s>1$, and by compactness $\varrho$ has a positive lower bound on $S$.

Status: proved. Lean: `MarkedFacets.Remarks.Boxes.boxes`, `MarkedFacets.Remarks.Fans.const_fan`, `MarkedFacets.Remarks.Fans.first_fans`, `MarkedFacets.Remarks.Fans.start_fans`, `MarkedFacets.Remarks.Projection.slab_projection`, `MarkedFacets.Remarks.Projection.collar_width`, `MarkedFacets.Remarks.Joined.star_cones`.

In `StarBoxes.lean`:

```lean
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℝ
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
def col (M : M4) (k : Fin 4) : E4 := WithLp.toLp 2 fun a => M a k
noncomputable def boxPt (ρ : ℝ) (M : M4) (z : Fin 3 → ℝ) : E4 := col M 0 + ρ • ∑ k, z k • col M k.succ
def Box (ρ : ℝ) (M : M4) : Set E4 := {p | ∃ z : Fin 3 → ℝ, (∀ k, |z k| ≤ 1) ∧ p = boxPt ρ M z}
def BoxCone (ρ : ℝ) (M : M4) : Set E4 := {p | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ Box ρ M, p = t • b}
noncomputable def lin (M : M4) : E4 →L[ℝ] E4 := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) M
theorem boxes {S J : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [Fintype J] {j0 : J} {A : J → S → M4} (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → M4) (P : J → unitInterval × S → M4) (r : ℝ) (Υ : S → E4 ≃ₜ E4),
      (∀ j, Continuous (P j)) ∧ (∀ j x, (P j x).det ≠ 0) ∧ (∀ j y, P j (0, y) = A0 j) ∧ (∀ j y, P j (1, y) = A j y) ∧ (∀ x i j, i ≠ j → ¬ SameRay ℝ (col (P i x) 0) (col (P j x) 0)) ∧
      0 < r ∧ (∀ x i j, i ≠ j → BoxCone (2 * r) (P i x) ∩ BoxCone (2 * r) (P j x) = {0}) ∧
      IsMotion Υ ∧ (∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (BoxCone (2 * r) (A0 j)) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = lin (A j y * (A0 j)⁻¹) x) ∧
      (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧ ∀ y j, Υ y '' Box (2 * r) (A0 j) = Box (2 * r) (A j y)
```

In `StarFans.lean`:

```lean
def CubeV : Type := Fin 3 → Bool
def sgn (s : Bool) : ℝ := if s then 1 else -1
def cubePt (a : CubeV) : Fin 3 → ℝ := fun i => sgn (a i)
noncomputable def square (i : Fin 3) (s : Bool) : Finset CubeV := univ.filter fun a => a i = s
variable [LinearOrder CubeV]
def CubeT : Set (Finset CubeV) := Pulled (Faces cubePt {Q | ∃ i s, Q = square i s})
variable {M : M4} (dM : M.det ≠ 0)
noncomputable def fct (ρ : ℝ) (M : M4) (i : Fin 3) (s : Bool) : E4 →ₗ[ℝ] ℝ := ρ • ht M - sgn s • (LinearMap.proj i ∘ₗ sd M)
variable [LinearOrder CubeV] {J : Type} [Fintype J] {M : J → M4} {r : ℝ} {χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {U : Type} [Fintype U] {p : U → E4} {𝒢 : Set (Finset U)}
def Outside (r : ℝ) (M : J → M4) : Set E4 := {x | ∀ j, ∃ i s, fct (2 * r) (M j) i s x ≤ 0}
variable [LinearOrder CubeV] {J : Type} [Fintype J] {M : J → M4} {r : ℝ} {U : Type} [Fintype U] {p : U → E4} {𝒢 : Set (Finset U)}
noncomputable def Top (ρ : ℝ) (M : M4) (X : Finset CubeV) : Set E4 := cone (fun a => boxPt ρ M (cubePt a)) (X : Set CubeV)
variable [LinearOrder CubeV] {J : Type} [Fintype J]
abbrev Tri : Type := {A : Finset CubeV // A ∈ CubeT ∧ A.card = 3}
structure FirstFan (r : ℝ) (M : J → M4) {W : Type} [Fintype W] (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W) : Prop where
  fan : PL.M6.Secant.IsFan v K
  used : ∀ w, {w} ∈ K
  indep : ∀ s ∈ K, LinearIndependent ℝ fun w : s => v w
  v_ctr : ∀ j, v (ctr j) = col (M j) 0
  v_ver : ∀ j a, v (ver j a) = boxPt r (M j) (cubePt a)
  v_mid : ∀ j A, v (mid j A) = (1 / 6 : ℝ) • ∑ a ∈ A.1, (boxPt r (M j) (cubePt a) + boxPt (2 * r) (M j) (cubePt a))
  parts : ∀ s ∈ K, (∀ w ∈ s, v w ∈ Outside r M) ∨ ∃ j, cone v s ⊆ BoxCone (2 * r) (M j)
  refines : ∀ j, ∀ s ∈ K, (∀ w ∈ s, v w ∈ Outside r M ∧ v w ∈ BoxCone (2 * r) (M j)) → ∃ A ∈ CubeT, ∀ w ∈ s, v w ∈ Top (2 * r) (M j) A
  inside : ∀ j, ∀ A ∈ CubeT, insert (ctr j) (ver j '' (A : Set CubeV)) ∈ K
  inner : ∀ j (A : Tri), insert (mid j A) (ver j '' (A.1 : Set CubeV)) ∈ K
  outer : ∀ j (A : Tri), ∀ s ∈ K, (∀ w ∈ s, v w ∈ Top (2 * r) (M j) A.1) → insert (mid j A) s ∈ K
  side : ∀ j (A : Tri), ∀ a ∈ A.1, ∀ b ∈ A.1, a ≤ b → ∀ s ∈ K, (∀ w ∈ s, v w ∈ Top (2 * r) (M j) {a, b}) → insert (mid j A) (insert (ver j a) s) ∈ K
  last : ∀ j (A : Tri), ∀ a ∈ A.1, ∀ b ∈ A.1, a ≤ b → ∃ u, v u ∈ Top (2 * r) (M j) {b} ∧ {mid j A, ver j a, ver j b, u} ∈ K
theorem const_fan [Nonempty J] {r : ℝ} (r0 : 0 < r) {M : J → M4} (dM : ∀ j, (M j).det ≠ 0) (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0}) :
    ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
      FirstFan r M K v ctr ver mid ∧ (∀ w, 1 / a ≤ ‖v w‖ ∧ ‖v w‖ ≤ a) ∧
        ∀ s ∈ K, Submodule.span ℝ (v '' s) = ⊤ → (∃ j, cone v s ⊆ BoxCone (2 * r) (M j)) ∨ PL.M6.Secant.Small 3 a ϑ μ0 v s
variable [LinearOrder CubeV] {S : Type} [TopologicalSpace S] [CompactSpace S] {J : Type} [Fintype J]
theorem first_fans [Nonempty J] {A0 : J → M4} (d0 : ∀ j, (A0 j).det ≠ 0) {A : J → S → M4} (dA : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (A0 i) ∩ BoxCone (2 * r) (A0 j) = {0}) {Υ : S → E4 ≃ₜ E4} (hΥ : PL.M6.Motion.IsMotion Υ)
    (near : ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → Metric.infDist x (BoxCone (2 * r) (A0 j)) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = lin (A j y * (A0 j)⁻¹) x) :
    ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
      FirstFan r A0 K v ctr ver mid ∧ (∀ w, Continuous fun y => Υ y (v w)) ∧
        ∀ y, ∃ g : E4 ≃ₜ E4, (∀ s ∈ K, ∃ L : E4 →ₗ[ℝ] E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧
          (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧
          PL.M6.Secant.IsFan (fun w => Υ y (v w)) K ∧ (∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
          ∀ j, Υ y (v (ctr j)) = col (A j y) 0 ∧ (∀ a, Υ y (v (ver j a)) = boxPt r (A j y) (cubePt a)) ∧
            BoxCone r (A j y) = ⋃ X ∈ CubeT, cone (fun w => Υ y (v w)) (insert (ctr j) (ver j '' (X : Set CubeV)))
theorem start_fans [Nonempty S] {j0 : J} {A : J → S → M4} (h : MarkedFacets.Challenge.HomotopicToOneConstant j0 (MarkedFacets.Challenge.ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → M4) (r : ℝ) (Υ : S → E4 ≃ₜ E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
        FirstFan r A0 K v ctr ver mid ∧ (∀ w, Continuous fun y => Υ y (v w)) ∧
          ∀ y, ∃ g : E4 ≃ₜ E4, (∀ s ∈ K, ∃ L : E4 →ₗ[ℝ] E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧
            (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧
            PL.M6.Secant.IsFan (fun w => Υ y (v w)) K ∧ (∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
            ∀ j, Υ y (v (ctr j)) = col (A j y) 0 ∧ (∀ a, Υ y (v (ver j a)) = boxPt r (A j y) (cubePt a)) ∧
              BoxCone r (A j y) = ⋃ X ∈ CubeT, cone (fun w => Υ y (v w)) (insert (ctr j) (ver j '' (X : Set CubeV)))
```

In `Joined.lean`:

```lean
variable [ord : LinearOrder CubeV] {J : Type} [Fintype J]
theorem star_cones {r : ℝ} (r0 : 0 < r) {M : J → Boxes.M4} (dM : ∀ j, (M j).det ≠ 0) {W : Type} [Fintype W] {K : Set (Set W)} {v : W → Boxes.E4} {ctr : J → W} {ver : J → CubeV → W} {mid : J → Fans.Tri → W}
    (F : FirstFan r M K v ctr ver mid) (j : J) (t : Set W) : (t ∈ K ∧ ctr j ∈ t) ↔ ∃ σ ∈ (CubeT : Set (Finset CubeV)), t = insert (ctr j) (ver j '' (σ : Set CubeV))
```

In `StarProjection.lean`:

```lean
def Cn {W : Type} [Fintype W] (x : W → EV 5) : Set (EV 5) := {u | ∃ c : W → ℝ, (∀ w, 0 ≤ c w) ∧ u = ∑ w, c w • x w}
structure GrowSlab {S V V' W Φ : Type} [TopologicalSpace S] [Fintype W] [Fintype Φ] (D : S → V → EV 3) (D' : S → V' → EV 3) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ) : Prop where
  pol : ∀ y, Pol (x y) (m y)
  tab : ∀ y f w, m y f ⬝ᵥ x y w = 0 ↔ Z f w
  xc : ∀ w a, Continuous fun y => x y w a
  mc : ∀ f a, Continuous fun y => m y f a
  v0 : ∀ y v, x y (e v) = pt 1 0 (D y v)
  v1 : ∀ y v, x y (e' v) = pt 0 1 (D' y v)
  m0 : ∀ y, m y f0 = pt 0 1 0
  m1 : ∀ y, m y f1 = pt 1 0 0
  z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v
  z1 : ∀ w, Z f1 w ↔ ∃ v, w = e' v
  i0 : Function.Injective e
  i1 : Function.Injective e'
  grow : ∀ y f, f ≠ f0 → f ≠ f1 → m y f ⬝ᵥ pt 1 0 0 < m y f ⬝ᵥ pt 0 1 0
def above (z : EV 3) (s : ℝ) : EV 5 := pt (1 - s) s z
def low (u : EV 5) : EV 3 := fun k => u k.succ.succ
noncomputable def height {W : Type} [Fintype W] (x : W → EV 5) (z : EV 3) : ℝ := sInf {s | above z s ∈ Cn x}
noncomputable def shadow (u : EV 5) : EV 3 := (u 0 + u 1)⁻¹ • low u
theorem slab_projection {S V V' W Φ : Type} [TopologicalSpace S] [Fintype V] [Fintype V'] [Fintype W] [Fintype Φ] {D : S → V → EV 3} {D' : S → V' → EV 3} {x : S → W → EV 5} {m : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
    (H : GrowSlab D D' x m Z e e' f0 f1) :
    (∀ y,
      (∀ z, (∃ s, above z s ∈ Cn (x y)) ↔ z ∈ convexHull ℝ (range (D' y))) ∧
      (∀ z ∈ convexHull ℝ (range (D' y)), {s | above z s ∈ Cn (x y)} = Icc (height (x y) z) 1 ∧ height (x y) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ convexHull ℝ (range (D' y)), height (x y) z = 0 ↔ z ∈ convexHull ℝ (range (D y))) ∧
      (∀ z s, (above z s ∈ Cn (x y) ∧ ∃ f, f ≠ f0 ∧ f ≠ f1 ∧ m y f ⬝ᵥ above z s = 0) ↔ z ∈ convexHull ℝ (range (D' y)) \ interior (convexHull ℝ (range (D y))) ∧ s = height (x y) z) ∧
      (∀ f, {z | ∃ s, above z s ∈ Cn (x y) ∧ m y f ⬝ᵥ above z s = 0} = convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w})) ∧
      (⋃ f ∈ {f | f ≠ f0 ∧ f ≠ f1}, convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w})) = convexHull ℝ (range (D' y)) \ interior (convexHull ℝ (range (D y))) ∧
      (∀ f g, f ≠ f0 → f ≠ f1 → g ≠ f0 → g ≠ f1 → convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w}) ∩ convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z g w}) = convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w ∧ Z g w})) ∧
      ∀ f g, f ≠ f0 → f ≠ f1 → ∃ (a : ℝ) (l : EV 3), ∀ w, Z f w → 0 ≤ a + l ⬝ᵥ shadow (x y w) ∧ (a + l ⬝ᵥ shadow (x y w) = 0 ↔ Z g w)) ∧
    ∀ w, Continuous fun y => shadow (x y w)
noncomputable def stretch (s : ℝ) (u : EV 5) : EV 5 := pt (u 0) (u 1 / s) (low u)
noncomputable def middle (N : ℝ) (d : EV 3) : EV 5 := pt N⁻¹ N⁻¹ ((2 : ℝ) • d)
noncomputable def frust {V : Type} (N s : ℝ) (d : V → EV 3) : V ⊕ V → EV 5 := Sum.elim (fun a => pt 1 0 (d a)) fun a => stretch s (middle N (d a))
theorem collar_width {S V : Type} [Fintype V] (d : S → V → EV 3) {N : S → ℝ} (N1 : ∀ y, 1 ≤ N y) {s : ℝ} (s1 : 1 < s) :
    ∃ ϱ : S → ℝ, (∀ y, 1 + ϱ y = 2 * s * N y / (s + 1)) ∧
      (∀ d' : EV 3, stretch s (pt 0 1 d') = s⁻¹ • pt 0 1 (s • d')) ∧
      (∀ y a, stretch s (middle (N y) (d y a)) = ((s + 1) / (s * N y)) • above ((1 + ϱ y) • d y a) (s + 1)⁻¹) ∧
      (∀ y, {z | ∃ t, above z t ∈ Cn fun a => stretch s (middle (N y) (d y a))} = (fun q => (1 + ϱ y) • q) '' convexHull ℝ (range (d y))) ∧
      (∀ y (A : Set V), {z | ∃ t, ∃ c : V ⊕ V → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ a, a ∉ A → c (.inl a) = 0 ∧ c (.inr a) = 0) ∧ above z t = ∑ i, c i • frust (N y) s (d y) i} =
        {z | ∃ q ∈ convexHull ℝ (d y '' A), ∃ l : ℝ, 1 ≤ l ∧ l ≤ 1 + ϱ y ∧ z = l • q}) ∧
      (∀ y, 0 < ϱ y) ∧ ∃ ϱ0 : ℝ, 0 < ϱ0 ∧ ∀ y, ϱ0 < ϱ y
```

`HomotopicToOneConstant` is in `Challenge.lean`. `PL.M6.Motion.IsMotion` is the word of Step 10.e, and `PL.M6.Secant.IsFan` and `Small` are those of Step 10.f. `Pulled` and `Faces` are at "Section 10, fine subdivisions".

Differences and notes:

- Reader: `boxes` SAME. `const_fan`, `first_fans` and `start_fans` SAME. `slab_projection` SAME. `collar_width` STRONGER: the positive lower bound of $\varrho$ holds without compactness of `S` and without continuity of `N`.
- (1): `boxes` also gives the image of the doubled boxes. The sentence "The columns of $N_j(y)$ are a basis of the space of directions" fixes the coordinates; that the matrices are invertible is in the conclusion.
- (2): `first_fans` starts from the conclusions of `boxes`; `start_fans` has the homotopy as its only hypothesis. `const_fan` has the smallness of the cones outside the doubled boxes, with the condition of Step 10.f; its bounds `a` and `ϑ` do not depend on the fineness `μ0`.
- (2): the way in which the outside is divided (the hyperplanes, the order of the rays, the edgewise subdivision) is in the proof and not in the statements. The proof uses the printed hyperplanes and further linear hyperplanes through the centres, so the fan is divided further.
- (2): reader: `star_cones` SAME. The cones of the constant fan with the ray $x_j^0$ are exactly the printed ones, "the cones over the triangles of its boundary from its centre", with their faces. `fans_exist` (the next entry) has the fans of (2) with the list of properties that part (3) uses.
- (3): `slab_projection` holds for every slab with (10.1) and any second end `D'`; in the print `D'` is $sN_jB$. `height` is the printed $t$, and `shadow` is the projection. `slabGrow_iff` in the same file says that `GrowSlab` is the slab of Step 10.a.
- (3): the slab itself is in the next entry (`slab_to_box`, `enlarge_second_end`), and the gluing of the frustum is Step 9.a(c) (`rules_for_slabs`; over a compact set `continuous_rules_for_slabs`). In `collar_width` the middle facet $\frac1N(p_0+p_2)+2D_j$ is the definition `middle`.
- `S` is any compact non-empty space in (1) and (2). The set of the boxes is a finite type.

## Section 10, the end of part (3) of the proof of (∗)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> The body $N_j^{-1}D_j$ has the constant frame $1$. So by the proof of Theorem F there is a slab from $2D_j$ to $N_jB$. By Step 9.a(a) we may move its second end so that $0$ is the centre of both ends. [...] If we multiply the second end by a constant $s$, this value is multiplied by $s$, and the value at $p_0$ stays. So (10.1) holds for large $s$.
>
> We return to the cells. The frusta of the collar are divided in (4). Divide all other cells into simplices without new vertices, by an order of the names that begins with the order in (2) on the vertices of $B$.
>
> Scale everything by $r/s$. This fills the box $B_j(y)$ with the cell $F'_j=c_j+r'D_j$, $r'=r/s$, with its collar, and with simplices. The division of the boundary of $B$ is the one that we take in (2), so this filling can replace the cones inside $B_j(y)$ in the fans of (2). The resulting fans satisfy the conditions of a straight family for the systems $(F'_1,\dots,F'_m)$, except that the frusta of the collars still have to be divided into simplices. We do this in (4).
>
> So these fans contain the cones over the boxes $B_j(y)$ as unions of cones, with the chosen triangles on the boundary, and in (3) we replace the cones inside them. [End of part (2).]
>
> The result is a straight family for $F$. [End of part (4); here from the hypotheses of (∗), without the fans of part (3) as a hypothesis.]

Status: proved. Lean: `MarkedFacets.Remarks.Collar.part_three`, `MarkedFacets.Remarks.Collar.straight_of_cfg`, `MarkedFacets.Remarks.Collar.straight_of_null`, `MarkedFacets.Remarks.Collar.collared`, `MarkedFacets.Remarks.Collar.FaceData.fan`, `MarkedFacets.Remarks.Collar.slab_to_box`, `MarkedFacets.Remarks.Collar.hom4_given`, `MarkedFacets.Remarks.Projection.enlarge_second_end`, `MarkedFacets.Remarks.Collar.box_filling`, `MarkedFacets.Remarks.Collar.replace_cx`, `MarkedFacets.Remarks.Collar.new_fans`, `MarkedFacets.Remarks.Collar.straight_of_boxes`, `MarkedFacets.Remarks.Collar.straight_given`, `MarkedFacets.Remarks.Collar.straight_family_for_F`, `MarkedFacets.Remarks.Joined.fans_exist`, `MarkedFacets.Remarks.Joined.cut_eq`, `MarkedFacets.Remarks.Joined.replace_fan`, `MarkedFacets.Remarks.Joined.fans_replaced`, `MarkedFacets.Remarks.Joined.straight_by_replacement`.

In `PartThree.lean`:

```lean
theorem part_three [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ (W : Type) (_ : Fintype W) (e o : ∀ j, U j → W) (𝒦 : Set (Set W)) (u : S → W → E4), (∀ w, Continuous fun y => u y w) ∧ (∀ y j v, u y (o j v) = WithLp.toLp 2 (p y j v)) ∧
      ∀ y, CollarFan e o (fun j => Tri (Z j)) 𝒦 (u y) (fun j => WithLp.toLp 2 (c j y)) (fun j => (eg φ j y).toLinearMap) (fun j => eN P j y) (fun j v => r • fd p c P j y v) (fun j B => r⁻¹ • eh m Z c P j y B) (fun _ => r⁻¹ - 1)
theorem straight_of_cfg [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) : PL.M6.Straight.Straight p
theorem straight_of_null {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) (J2 : 2 ≤ Fintype.card J)
    (cg : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U Φ : J → Type) (_ : ∀ j, Fintype (U j)) (_ : ∀ j, Fintype (Φ j)) (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (l : J → S → EV 5),
      Cfg p m Z φ a c ∧ PL.M6.Straight.Straight p ∧ (ExtM (Cn S) (lf φ a) (fun y j v => up 1 (p y j v)) → ExtM (Cn S) l g)
```

In `NewFans.lean`:

```lean
structure CollarFan (e o : ∀ j, V j → W) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) (u : W → E) (c : J → E) (g : J → E →ₗ[ℝ] ℝ) (N : ∀ j, F j →ₗ[ℝ] E) (d : ∀ j, V j → F j) (h : ∀ j, Finset (V j) → F j →ₗ[ℝ] ℝ) (ϱ : J → ℝ) : Prop where
  body : ∀ j, Body3 (d j) 0 (T j) (h j)
  ni : ∀ j, Function.Injective (N j)
  gc : ∀ j, g j (c j) = 1
  ker : ∀ j x, g j x = 0 ↔ ∃ z, N j z = x
  pos : ∀ j, 0 < ϱ j
  fan : PL.M6.Secant.IsFan u 𝒦
  inner : ∀ j a, u (e j a) = c j + N j (d j a)
  outer : ∀ j a, u (o j a) = c j + N j ((1 + ϱ j) • d j a)
  marked : ∀ j, Set.range (e j) ∈ 𝒦
  collar : ∀ j, ∀ B ∈ T j, Frustum (e j) (o j) B ∈ 𝒦
  names : Function.Injective fun x : Σ j, Two (V j) => two (e x.1) (o x.1) x.2
  others : ∀ t ∈ 𝒦, Submodule.span ℝ (u '' t) = ⊤ → (∃ j, t = Set.range (e j)) ∨ (∃ j, ∃ B ∈ T j, t = Frustum (e j) (o j) B) ∨ LinearIndependent ℝ fun i : t => u i
```

In `CollaredPolytope.lean`:

```lean
variable (D : At p m Z φ c x M T e f)
variable (hl : ∀ j, ∃ a : ℝ, 0 < a ∧ M (f j) = a • up 1 (-φ j)) {r δ : ℝ} (r0 : 0 < r) (r1 : r < 1)
variable (s : SmallD p m φ c x M T f r δ)
structure SmallD (p : ∀ j, U j → EV 4) (m : ∀ j, Φ j → EV 4) (φ c : J → EV 4) (x : W → EV 5) (M : Ψ → EV 5) (T : Ψ → W → Prop) (f : J → Ψ) (r δ : ℝ) : Prop where
  d0 : 0 < δ
  a : ∀ F, (∀ j, F ≠ f j) → ∀ u : Σ j, U j, 0 < M F ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))
  b : ∀ j w, ¬ T (f j) w → 0 < up 1 (-φ j) ⬝ᵥ x w + δ * (up 0 (φ j) ⬝ᵥ x w)
  cc : ∀ j (u : Σ j, U j), u.1 ≠ j → 0 < up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)) + δ * (up 0 (φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)))
  d : ∀ j (A : Φ j) w, ¬ T (f j) w → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ x w) + δ * (up 0 (m j A) ⬝ᵥ x w)
  ee : ∀ j (A : Φ j) (u : Σ j, U j), u.1 ≠ j → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))) + δ * (up 0 (m j A) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)))
theorem collared : FaceData (cX p c x r δ) (fun F => dotL (cN m φ c M f r δ F)) (up 1 0) (cZ Z T e f)
```

In `FaceFan.lean`:

```lean
variable (D : FaceData X N o Zf)
structure FaceData {V I Ψ : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] (X : I → V) (N : Ψ → V →ₗ[ℝ] ℝ) (o : V) (Zf : Ψ → I → Prop) : Prop where
  nn : ∀ F i, 0 ≤ N F (X i)
  tab : ∀ F i, N F (X i) = 0 ↔ Zf F i
  comp : ∀ z, (∀ F, 0 ≤ N F z) → ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ z = ∑ i, b i • X i
  org : ∀ F, 0 < N F o
  ne : Nonempty Ψ
  inc : ∀ i, ∃ F, Zf F i
  sep : ∀ i i', (∀ F, Zf F i → Zf F i') → i' = i
  kf : ∀ F (q : V →ₗ[ℝ] ℝ), (∀ i, Zf F i → q (X i) = 0) → ∃ c : ℝ, q = c • N F
def FaceTable {I Ψ : Type} (Zf : Ψ → I → Prop) : Set (Set I) := {s | ∃ T : Set Ψ, T.Nonempty ∧ s = {i | ∀ F ∈ T, Zf F i}}
theorem fan (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) (sπ : Function.Surjective π) : PL.M6.Secant.IsFan (fun i => π (X i)) (FaceTable Zf)
```

In `BoxAndFamily.lean`:

```lean
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
structure ChartFrame (p : S → ∀ j, U j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (c : J → S → EV 4) (v0 v1 v2 v3 : ∀ j, U j) (A : J → S → M4) : Prop where
  cor : ∀ j, ∃ f f', Cor (Z j) (v0 j) (v1 j) (v2 j) (v3 j) f f'
  c0 : ∀ j y, c j y = fun i => A j y i 0
  e1 : ∀ j y, p y j (v1 j) - p y j (v0 j) = fun i => A j y i 1
  e2 : ∀ j y, p y j (v2 j) - p y j (v0 j) = fun i => A j y i 2
  e3 : ∀ j y, p y j (v3 j) - p y j (v0 j) = fun i => A j y i 3
def ChartNull (A : J → S → M4) : Prop :=
  ∃ (K : J → M4) (H : J → I × S → M4), (∀ j a b, Continuous fun x => H j x a b) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y
variable {S : Type} [TopologicalSpace S]
theorem slab_to_box {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {m : S → Φ → EV 4} {Z : Φ → V → Prop} (F : Fam (Cn S) x m Z) {h c : S → EV 4} (hh : CV (Cn S) h) (hc : CV (Cn S) c)
    (h1 : ∀ y v, h y ⬝ᵥ x y v = 1) (oc : ∀ y, h y ⬝ᵥ c y = 1) {a b c' d : V} {f f' : Φ} (C : Cor Z a b c' d f f') {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0)
    (c0 : ∀ y, c y = fun i => A y i 0) (e1 : ∀ y, x y b - x y a = fun i => A y i 1) (e2 : ∀ y, x y c' - x y a = fun i => A y i 2) (e3 : ∀ y, x y d - x y a = fun i => A y i 3) {t : ℝ} (t0 : 0 < t) :
    Slab (Cn S) h (fun y v => c y + t • (x y v - c y)) fun y => bx (A y)
theorem hom4_given (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (N : ChartNull A) (y0 : S) :
    (∃ P : J → I × S → M4, Hom4 p φ c P y0 ∧ ∀ j y, P j (1, y) = A j y) ∧ ∀ j, Slab (Cn S) (φ j) (fun y v => c j y + (2 : ℝ) • (p y j v - c j y)) fun y => bx (A j y)
theorem straight_given [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (N : ChartNull A) :
    PL.M6.Straight.Straight p
variable {S J : Type} [TopologicalSpace S] {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}
theorem straight_family_for_F [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y))
    (tri : ∀ j, ∀ Z ∈ L j, Z ≠ Set.univ → (∀ Z' ∈ L j, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z) → Z.ncard = 3) (j0 : J) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (p : S → ∀ j, V j → EV 4) (B : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ), (∀ i n, Continuous fun y => B y i n) ∧ (∀ y, (B y).det ≠ 0) ∧ (∀ j v, Continuous fun y => k y j v) ∧
      (∀ y j v, 0 < k y j v ∧ up 1 (p y j v) ᵥ* B y = k y j v • F y j v) ∧
      (∃ (Φ : J → Type) (_ : ∀ j, Fintype (Φ j)) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → V j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ), Cfg p m Z φ a fun j y => (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, p y j v) ∧
      PL.M6.Straight.Straight p
variable {N : Type} [Fintype N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : N → E}
def SF (P : N → E) (F G : Set N) : Prop := G ⊆ F ∧ ∃ l : E →ₗ[ℝ] ℝ, ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)
structure Cx (P : N → E) (K : Set (Set N)) : Prop where
  pointed : ∀ F ∈ K, SF P F ∅
  face : ∀ F ∈ K, ∀ G, SF P F G → G ∈ K
  ray : ∀ F ∈ K, ∀ v ∈ F, {v} ∈ K
  meet : ∀ F ∈ K, ∀ G ∈ K, SF P F (F ∩ G) ∧ ∀ x, x ∈ cone P F → x ∈ cone P G → x ∈ cone P (F ∩ G)
theorem replace_cx {J : Type} {K0 : Set (Set N)} {z : J → N} {Q : J → Set (Set N)} (H0 : Cx P K0) (HQ : ∀ j, Cx P (Q j)) (sub : ∀ j, ∀ s ∈ Q j, ∀ x ∈ cone P s, ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone P t)
    (link : ∀ j, ∀ t ∈ K0, z j ∉ t → ∀ t' ∈ K0, z j ∈ t' → t ∩ t' ∈ Q j) (ap : ∀ i j, i ≠ j → ∀ s ∈ Q i, ∀ s' ∈ Q j, s ∩ s' = ∅ ∧ ∀ x, x ∈ cone P s → x ∈ cone P s' → x = 0) :
    Cx P ({t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j})
noncomputable def Wb (s : Fin 3 → Bool) : E4 := tE (bx 1 s)
noncomputable def sq (f : Fin 3 × Bool) : Finset (Fin 3 → Bool) := Finset.univ.filter fun s => s f.1 ≠ f.2
theorem mem_sq {f : Fin 3 × Bool} {s : Fin 3 → Bool} : s ∈ sq f ↔ s f.1 ≠ f.2 := by simp [sq]
def Cut (ord : LinearOrder (Fin 3 → Bool)) : Set (Finset (Fin 3 → Bool)) := {σ | ∃ f, Pull (Faces Wb (Set.range sq)) (sq f) σ}
noncomputable def sq (f : Fin 3 × Bool) : Finset (Fin 3 → Bool) := Finset.univ.filter fun s => s f.1 ≠ f.2
theorem mem_sq {f : Fin 3 × Bool} {s : Fin 3 → Bool} : s ∈ sq f ↔ s f.1 ≠ f.2 := by simp [sq]
def Cut (ord : LinearOrder (Fin 3 → Bool)) : Set (Finset (Fin 3 → Bool)) := {σ | ∃ f, Pull (Faces Wb (Set.range sq)) (sq f) σ}
def Cut (ord : LinearOrder (Fin 3 → Bool)) : Set (Finset (Fin 3 → Bool)) := {σ | ∃ f, Pull (Faces Wb (Set.range sq)) (sq f) σ}
noncomputable def tE : EV 4 →ₗ[ℝ] E4 := (WithLp.linearEquiv 2 ℝ (EV 4)).symm.toLinearMap
theorem tE_apply (v : EV 4) : tE v = WithLp.toLp 2 v := rfl
noncomputable def fE (u : EV 4) : E4 →ₗ[ℝ] ℝ := dotL u ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
theorem fE_apply (u v : EV 4) : fE u (tE v) = u ⬝ᵥ v := rfl
noncomputable def fE (u : EV 4) : E4 →ₗ[ℝ] ℝ := dotL u ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
theorem fE_apply (u v : EV 4) : fE u (tE v) = u ⬝ᵥ v := rfl
noncomputable def colN (A : M4) : (Fin 3 → ℝ) →ₗ[ℝ] EV 4 where
  toFun z := A *ᵥ PT4.Jl.up 0 z
  map_add' z z' := by rw [← mulVec_add, up_add, add_zero]
  map_smul' t z := by rw [RingHom.id_apply, ← mulVec_smul, up_smul, mul_zero]
structure Filling (ord : LinearOrder (Fin 3 → Bool)) {S U : Type} [TopologicalSpace S] (T : Set (Finset U)) (p : S → U → EV 4) (c : S → EV 4) (A : S → M4) (r r' : ℝ) {N : Type} [Fintype N] (PN : S → N → E4) (Q : Set (Set N)) (ei eo : U → N) (bn : (Fin 3 → Bool) → N) : Prop where
  cont : ∀ i, Continuous fun y => PN y i
  names : Function.Injective (Sum.elim (Sum.elim ei eo) bn)
  inner : ∀ y a, PN y (ei a) = tE (c y + r' • (p y a - c y))
  outer : ∀ y a, PN y (eo a) = tE (c y + (2 * r') • (p y a - c y))
  box : ∀ y s, PN y (bn s) = tE (c y + r • (bx (A y) s - c y))
  list : ∀ y, Cx (PN y) Q
  inside : ∀ y, ∀ s ∈ Q, ∀ x ∈ cone (PN y) s, x ∈ cone (PN y) (Set.range bn)
  cover : ∀ y, ∀ x ∈ cone (PN y) (Set.range bn), ∃ s ∈ Q, x ∈ cone (PN y) s
  bdry : ∀ σ ∈ Cut ord, bn '' (σ : Set (Fin 3 → Bool)) ∈ Q
  cell : Set.range ei ∈ Q
  coll : ∀ B ∈ T, Frustum ei eo B ∈ Q
  simp : ∀ y, ∀ t ∈ Q, Submodule.span ℝ (PN y '' t) = ⊤ → t = Set.range ei ∨ (∃ B ∈ T, t = Frustum ei eo B) ∨ LinearIndependent ℝ fun i : t => PN y i
theorem box_filling {S U Φ : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [Fintype U] [Fintype Φ] (ord : LinearOrder (Fin 3 → Bool)) {p : S → U → EV 4} {m : S → Φ → EV 4} {Z : Φ → U → Prop} (F : Fam (Cn S) p m Z) (tri : ∀ B, {v | Z B v}.ncard = 3)
    {φ c : S → EV 4} (hφ : CV (Cn S) φ) (hc : CV (Cn S) c) (one : ∀ y v, φ y ⬝ᵥ p y v = 1) (oc : ∀ y, φ y ⬝ᵥ c y = 1) (inn : ∀ y B, 0 < m y B ⬝ᵥ c y)
    {v0 v1 v2 v3 : U} {f f' : Φ} (C : Cor Z v0 v1 v2 v3 f f') {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (c0 : ∀ y, c y = fun i => A y i 0)
    (e1 : ∀ y, p y v1 - p y v0 = fun i => A y i 1) (e2 : ∀ y, p y v2 - p y v0 = fun i => A y i 2) (e3 : ∀ y, p y v3 - p y v0 = fun i => A y i 3) {r : ℝ} (r0 : 0 < r) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (N : Type) (_ : Fintype N) (PN : S → N → E4) (Q : Set (Set N)) (ei eo : U → N) (bn : (Fin 3 → Bool) → N), Filling ord (Tri Z) p c A r (r / s) PN Q ei eo bn
structure BoxFans (ord : LinearOrder (Fin 3 → Bool)) (c : J → S → EV 4) (A : J → S → M4) (r : ℝ) {W : Type} [Fintype W] (v : S → W → E4) (K0 : Set (Set W)) (z : J → W) (b : J → (Fin 3 → Bool) → W) : Prop where
  cont : ∀ w, Continuous fun y => v y w
  fan : ∀ y, PL.M6.Secant.IsFan (v y) K0
  simp : ∀ y, ∀ t ∈ K0, LinearIndependent ℝ fun i : t => v y i
  inj : ∀ j, Function.Injective (b j)
  centre : ∀ y j, v y (z j) = tE (c j y)
  box : ∀ y j s, v y (b j s) = tE (c j y + r • (bx (A j y) s - c j y))
  star : ∀ j t, (t ∈ K0 ∧ z j ∈ t) ↔ ∃ σ ∈ Cut ord, t = insert (z j) (b j '' (σ : Set (Fin 3 → Bool)))
  apart : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (v y) (Set.range (b i)) → x ∈ cone (v y) (Set.range (b j)) → x = 0
theorem new_fans [CompactSpace S] [Nonempty S] (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (Ar : ∀ j i k, Continuous fun y => A j y i k) (A0 : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    {ord : LinearOrder (Fin 3 → Bool)} {W : Type} [Fintype W] {v : S → W → E4} {K0 : Set (Set W)} {z : J → W} {b : J → (Fin 3 → Bool) → W} (B : BoxFans ord c A r v K0 z b) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (M : Type) (_ : Fintype M) (old : W → M) (e o : ∀ j, U j → M) (𝒦 : Set (Set M)) (u : S → M → E4),
      Function.Injective old ∧ (∀ i, Continuous fun y => u y i) ∧ (∀ y w, u y (old w) = v y w) ∧ (∀ y j a, u y (e j a) = tE (c j y + (r / s) • (p y j a - c j y))) ∧
      (∀ t ∈ K0, (∀ j, z j ∉ t) → old '' t ∈ 𝒦) ∧ (∀ t ∈ 𝒦, (∃ t0 ∈ K0, (∀ j, z j ∉ t0) ∧ t = old '' t0) ∨ ∃ j, ∀ y, ∀ x ∈ cone (u y) t, x ∈ cone (v y) (Set.range (b j))) ∧
      ∀ y, CollarFan e o (fun j => Tri (Z j)) 𝒦 (u y) (fun j => tE (c j y)) (fun j => fE (φ j y)) (fun j => tE ∘ₗ colN (A j y)) (fun j a => (r / s) • Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y)))
        (fun j B => (r / s)⁻¹ • triForm (m y j) (Z j) (c j y) (colN (A j y)) B) (fun _ => 1)
theorem straight_of_boxes [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (Ar : ∀ j i k, Continuous fun y => A j y i k) (A0 : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    {ord : LinearOrder (Fin 3 → Bool)} {W : Type} [Fintype W] {v : S → W → E4} {K0 : Set (Set W)} {z : J → W} {b : J → (Fin 3 → Bool) → W} (B : BoxFans ord c A r v K0 z b) : PL.M6.Straight.Straight p
```

In `Joined.lean`:

```lean
variable [ord : LinearOrder CubeV]
theorem cut_eq : (CubeT : Set (Finset (Fin 3 → Bool))) = Cut ord
variable [ord : LinearOrder CubeV] {J : Type} [Fintype J]
theorem fans_exist {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] {j0 : J} {A : J → S → Boxes.M4} (h : MarkedFacets.Challenge.HomotopicToOneConstant j0 (MarkedFacets.Challenge.ContinuousFunctions (unitInterval × S)) A)
    {c : J → S → Fin 4 → ℝ} (c0 : ∀ j y, c j y = fun i => A j y i 0) :
    ∃ (A0 : J → Boxes.M4) (r : ℝ) (Υ : S → Boxes.E4 ≃ₜ Boxes.E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → Boxes.E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Fans.Tri → W),
        FirstFan r A0 K v ctr ver mid ∧
        (∀ y, ∃ g : Boxes.E4 ≃ₜ Boxes.E4, (∀ s ∈ K, ∃ L : Boxes.E4 →ₗ[ℝ] Boxes.E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧ (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧ ∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
        BoxFans ord c A r (fun y w => Υ y (v w)) K ctr ver
variable {N : Type} [Fintype N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : N → E}
theorem replace_fan {J : Type} {K0 : Set (Set N)} {z : J → N} {Q : J → Set (Set N)} (H0 : PL.M6.Secant.IsFan P K0) (HQ : ∀ j, Cx P (Q j)) (sub : ∀ j, ∀ s ∈ Q j, ∀ x ∈ cone P s, ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone P t)
    (link : ∀ j, ∀ t ∈ K0, z j ∉ t → ∀ t' ∈ K0, z j ∈ t' → t ∩ t' ∈ Q j) (ap : ∀ i j, i ≠ j → ∀ s ∈ Q i, ∀ s' ∈ Q j, s ∩ s' = ∅ ∧ ∀ x, x ∈ cone P s → x ∈ cone P s' → x = 0)
    (fill : ∀ j, ∀ t ∈ K0, z j ∈ t → ∀ x ∈ cone P t, ∃ s ∈ Q j, x ∈ cone P s) :
    (∀ x : E, ∃ s ∈ {t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}, x ∈ cone P s) ∧ PL.M6.Secant.IsFan P ({t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j})
variable [ord : LinearOrder CubeV] {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
theorem fans_replaced [CompactSpace S] [Nonempty S] (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {j0 : J} {A : J → S → Boxes.M4} (R : ChartFrame p Z c v0 v1 v2 v3 A)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → Boxes.M4) (r : ℝ) (Υ : S → Boxes.E4 ≃ₜ Boxes.E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Boxes.Box r (A0 j) = Boxes.Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → Boxes.E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Fans.Tri → W),
        Fans.FirstFan r A0 K v ctr ver mid ∧ BoxFans ord c A r (fun y w => Υ y (v w)) K ctr ver ∧
        ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (M : Type) (_ : Fintype M) (old : W → M) (e o : ∀ j, U j → M) (𝒦 : Set (Set M)) (u : S → M → Boxes.E4),
          Function.Injective old ∧ (∀ i, Continuous fun y => u y i) ∧ (∀ y w, u y (old w) = Υ y (v w)) ∧ (∀ y j a, u y (e j a) = tE (c j y + (r / s) • (p y j a - c j y))) ∧
          (∀ t ∈ K, (∀ j, ctr j ∉ t) → old '' t ∈ 𝒦) ∧
          (∀ t ∈ 𝒦, (∃ t0 ∈ K, (∀ j, ctr j ∉ t0) ∧ t = old '' t0) ∨ ∃ j, ∀ y, ∀ x ∈ cone (u y) t, x ∈ cone (fun w => Υ y (v w)) (Set.range (ver j))) ∧
          (∀ y x, ∃ t ∈ 𝒦, x ∈ cone (u y) t) ∧
          ∀ y, CollarFan e o (fun j => Collar.Tri (Z j)) 𝒦 (u y) (fun j => tE (c j y)) (fun j => fE (φ j y)) (fun j => tE ∘ₗ colN (A j y)) (fun j a => (r / s) • Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y)))
            (fun j B => (r / s)⁻¹ • triForm (m y j) (Z j) (c j y) (colN (A j y)) B) (fun _ => 1)
theorem straight_by_replacement [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {j0 : J} {A : J → S → Boxes.M4} (R : ChartFrame p Z c v0 v1 v2 v3 A)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) : PL.M6.Straight.Straight p
```

`FirstFan`, `CubeT`, `CubeV`, `boxPt`, `Box` and `BoxCone` are at the entry before this one.

In `SecondEnd.lean`:

```lean
theorem enlarge_second_end {S V V' W Φ : Type} [TopologicalSpace S] [CompactSpace S] [Fintype W] [Fintype Φ] {D : S → V → EV 3} {D' : S → V' → EV 3} {x : S → W → EV 5} {m : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
    (F : PT4.Jl.Fam {f : S → ℝ | Continuous f} x m Z) (v0 : ∀ y v, x y (e v) = pt 1 0 (D y v)) (v1 : ∀ y v, x y (e' v) = pt 0 1 (D' y v)) (m0 : ∀ y, m y f0 = pt 0 1 0) (m1 : ∀ y, m y f1 = pt 1 0 0)
    (z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v) (z1 : ∀ w, Z f1 w ↔ ∃ v, w = e' v) (i0 : Function.Injective e) (i1 : Function.Injective e') (h0 : ∀ y, (0 : EV 3) ∈ interior (convexHull ℝ (range (D' y)))) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, s₀ ≤ s → SlabGrow D fun y v => s • D' y v
```

From `Library/FacetsJointCompact/RoadDefs.lean`:

```lean
structure Hom4 (p : S → ∀ j, U j → EV 4) (φ : J → S → EV 4) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S) : Prop where
  ct : ∀ j a b, Continuous fun x => P j x a b
  dt : ∀ j x, (P j x).det ≠ 0
  ray : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => P i x a 0) ≠ t • fun a => P j x a 0
  st : ∀ j y, P j (0, y) = P j (1, y0)
  c1 : ∀ j y a, P j (1, y) a 0 = c j y a
  fr : ∀ j y (k : Fin 3), φ j y ⬝ᵥ (fun a => P j (1, y) a k.succ) = 0
  sl : ∀ j, Slab (Cn S) (φ j) (fun y => p y j) fun y => bx (P j (1, y))
```

`Cfg`, `Straight` and `ExtM` are at Step 10.d. `At` (file `Library/FacetsJointCompact/Fan.lean`) has the conditions on one polytope with the marked facets `F_j`, at one point `y`. The lines `variable` are hypotheses of the theorems after them.

Differences and notes:

- Reader: `part_three` WEAKER. The conclusion is at least the printed one: for each `r` in `(0, 1)` there are fans with one table and with continuous rays that have the cells `F'_j = c_j + r(F_j - c_j)` and their collars, and all other cones of dimension `4` are simplicial. But the slab from each body to its box is a hypothesis: it is the field `sl` of `Hom4`.
- Reader: `straight_of_cfg` WEAKER, for the same reason: the conclusion is a straight family for `F` (all `2`-faces are triangles), and the slab is a hypothesis.
- Reader: `straight_of_null` WEAKER. It starts from a continuous family with a null-homotopic joint frame map and has no hypothesis about slabs. But its straight family is for a new system `p`, and the only stated link to the given family is: if `p` has an extension, then the given family has one. It does not say that `p` is the given system if its `2`-faces are triangles.
- Reader: `collared` and `FaceData.fan` DIFFERENT. They are steps of the proof of `part_three`, and the paper does not print them: a frustum on each marked facet of one polytope, and the complete fan of the cones over the proper faces, seen from an inner point.
- **The proof of `part_three` does not follow the printed route.** The paper makes the fans from boxes and slabs, and gets (∗) from them. In Lean the fans of `part_three` come from an extension of the family, which the library proves first by another way. So `part_three` is not a second proof of (∗). `box_filling`, `new_fans` and `straight_of_boxes` follow the printed route, from the fans of part (2) on.
- Reader: `slab_to_box` STRONGER: the slab from `c_j + tD_j` to the box `c_j + N_jB` for every `t > 0`; the print has `t = 2`. `hom4_given` SAME: for the given bodies it proves the hypothesis `Hom4` of `part_three` and `straight_of_cfg`.
- Reader: `straight_given` and `straight_family_for_F` SAME: "The result is a straight family for $F$", without a slab as a hypothesis. `straight_family_for_F` is for the given system in the chart of the paper, and all `2`-faces are triangles (Step 10.b). Their proofs use `straight_of_cfg`, so they do not follow the printed route.
- Reader: `box_filling` SAME, for one box, for each large `s` and without a hypothesis about slabs. The frustum from $D_j$ to $2D_j$ is glued in after the second end is enlarged. So the collar has the width $1+\varrho=2$ for all $y$, where the print has $2sN(y)/(s+1)$.
- Reader: `new_fans` and `straight_of_boxes` SAME, but both have the fans of part (2) as the hypothesis `BoxFans`. `fans_exist` proves this hypothesis from the homotopy, and `fans_replaced` and `straight_by_replacement` are the two theorems without it.
- Reader: `fans_replaced` SAME: the filling with the scaled cell $F'_j$ and its collar, the old cones outside the boxes, all new cones inside the cones over the boxes, the cover of $\mathbb R^4$, one table, continuous rays, and all cones of dimension `4` simplicial but for the marked cells and the frusta. "A large constant $s$" is each $s\ge s_0$. The collar has the width $1+\varrho=2$, as in `box_filling`.
- Reader: `cut_eq` SAME: "The division of the boundary of $B$ is the one that we take in (2)". `CubeT` is the division of part (2) and `Cut` the one of part (3).
- Reader: `fans_exist` WEAKER in one sentence of part (2): it does not say that $\Upsilon_y$ is linear in the cones over the doubled boxes. `boxes` (the entry before this one) has this sentence, and the proof takes $\Upsilon_y$ from `boxes`. The rest of the end of part (2) is in the statement.
- Reader: `replace_cx` WEAKER: it says that the new cones are pointed and meet in common faces, and not that they cover the space. `replace_fan` has the cover: if the fillings fill the cones that they replace, the new cones are a complete fan. Reader: `replace_fan` WEAKER than the passage: the filling is given, and only the complete fan is in the conclusion. `box_filling` has the filling, and `fans_replaced` has the other conditions of a straight family.
- Reader: `straight_by_replacement` WEAKER than (∗): it ends at the straight family, as the printed sentence does, for bodies in the normal form with triangles as `2`-faces (Step 10.b). `straight_family_for_F` has the given system, and `MarkedFacets.Remarks.star` has the extension. The proof of `straight_by_replacement` follows the printed route, parts (1) to (4).
- "Divide all other cells into simplices without new vertices, by an order of the names": the simplices are in the conclusions of `box_filling` and `fans_replaced`. The order and "without new vertices" are in the proof of `box_filling`, which uses `pulling_cones` (Section 10, fine subdivisions).
- The move of the second end is Step 9.a(a), and the gluing of the frustum is Step 9.a(c) (`rules_for_slabs`; over a compact set `continuous_rules_for_slabs`).
- Reader: `enlarge_second_end` SAME. It has the sentence on the large constant $s$: over a compact `S`, if `0` is an inner point of the second end, one $s_0$ gives (10.1) for all $s\ge s_0$.
- `S` is a non-empty compact Hausdorff space and there are at least two marked facets.
- The statement (∗) is proved in Lean: `MarkedFacets.Remarks.star`, at "Section 10, the statement (∗)". That proof does not use this passage. Theorem G does not depend on it either.
- Reader, against the printed text: `part_three`, `straight_of_cfg` WEAKER: the slab from each body to its box is a hypothesis. `hom4_given` has the rest. `straight_of_null` WEAKER: the straight family is for a new system p; not that p is the given system if its 2-faces are triangles. `straight_family_for_F` has the rest. `collared` DIFFERENT: a step of another construction, which the paper does not print. `FaceData.fan` DIFFERENT: a standard fact on fans that the paper uses and does not state.

## Section 10, part (4) of the proof of (∗)

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay, because the proof of Theorem H uses many of them.
Printed text:

> These meet pairwise in $0$ only: the proof of Step 8.a works for any point of $\mathrm{conv}\,F_i$ and any point of $\mathrm{conv}\,F_j$ in place of $c_i$ and $c_j$. ["These" are the cones over the $F_j$.]
>
> Choose $\varrho_0$ so small that $\Upsilon_y$ is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f. The result is a straight family for $F$.

Status: proved, from the fans of part (3). Lean: `MarkedFacets.Remarks.Collar.growth_straight_of_system`, `MarkedFacets.Remarks.Collar.system_cones_apart`, `MarkedFacets.Remarks.Collar.chart_cones_apart`, `MarkedFacets.Remarks.Collar.directions_apart`, `MarkedFacets.Remarks.Collar.new_fan`, `MarkedFacets.Remarks.Collar.collar_secant`, `MarkedFacets.Remarks.Collar.growth_straight`, `MarkedFacets.Remarks.Collar.growth`, `MarkedFacets.Remarks.Collar.fan_of`.

In `ConesApart.lean`:

```lean
theorem system_cones_apart (z : ∀ j a, ℓ j (F j a) = 0) (pos : ∀ i j, i ≠ j → ∀ a, 0 < ℓ i (F j a)) (pp : ∀ i, 0 < ℓ i p) {i j : J} (ij : i ≠ j) {w : V i → ℝ} {w' : V j → ℝ} (w0 : ∀ a, 0 ≤ w a) (w0' : ∀ b, 0 ≤ w' b)
    (h : ∑ a, w a • (F i a - p) = ∑ b, w' b • (F j b - p)) : ∑ a, w a • (F i a - p) = 0
theorem directions_apart (z : ∀ j a, ℓ j (F j a) = 0) (pos : ∀ i j, i ≠ j → ∀ a, 0 < ℓ i (F j a)) (pp : ∀ i, 0 < ℓ i p) {i j : J} (ij : i ≠ j) {x x' : E} (hx : x ∈ convexHull ℝ (Set.range (F i))) (hx' : x' ∈ convexHull ℝ (Set.range (F j))) {t : ℝ} (t0 : 0 < t) :
    x - p ≠ t • (x' - p)
theorem chart_cones_apart {q : ∀ j, V j → E} {g : J → E →ₗ[ℝ] ℝ} (one : ∀ j a, g j (q j a) = 1) (lt : ∀ i j, i ≠ j → ∀ a, g i (q j a) < 1) {i j : J} (ij : i ≠ j) {x : E} (hx : x ∈ cone (q i) Set.univ) (hx' : x ∈ cone (q j) Set.univ) : x = 0
theorem growth_straight_of_system [Nonempty J] {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (sys : ∀ y i j, i ≠ j → ∀ a, g i y (c j y + N j y (d j y a)) < 1)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    Straight fun y j a => (c j y + N j y (d j y a)).ofLp
```

In `NewFanTable.lean`:

```lean
variable [∀ j, LinearOrder (Two (V j))] (H : CollarFan e o T 𝒦 u c g N d h ϱ) (s0 : ∀ j, 0 < s j) (sϱ : ∀ j, s j < ϱ j)
def NewTable (e o : ∀ j, V j → W) (oi : ∀ j, Function.Injective (o j)) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) [∀ j, LinearOrder (Two (V j))] (r : ℕ) : Set (Set (NewNames W V r)) :=
  {s | ∃ j, s = Set.range fun a : V j => (Sum.inl ⟨j, a⟩ : NewNames W V r)} ∪ {s | ∃ σ ∈ ⋃ i, NewSimplices e o oi T 𝒦 r i, s = (σ : Set _)}
theorem new_fan [Nonempty J] (mono : ∀ j (a b : Two (V j)), outerNames o j a ≤ outerNames o j b ↔ a ≤ b) {r : ℕ} (r0 : 0 < r) (oi : ∀ j, Function.Injective (o j)) :
    PL.M6.Secant.IsFan (newPos u c N d s ϱ r) (NewTable e o oi T 𝒦 r) ∧ ∀ σ ∈ ⋃ i, NewSimplices e o oi T 𝒦 r i, LinearIndependent ℝ fun i : σ => newPos u c N d s ϱ r i
```

In `GrowthStraight.lean`:

```lean
theorem growth [Nonempty J] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (dis : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (fun a => c i y + N i y (d i y a)) Set.univ → x ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ → x = 0)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    ∃ (A : Type) (_ : Fintype A) (v : S → A → E) (𝒦' : Set (Set A)) (e' : ∀ j, V j → A), (∀ i, Continuous fun y => v y i) ∧ ∀ y,
      PL.M6.Secant.IsFan (v y) 𝒦' ∧ (∀ j a, v y (e' j a) = c j y + N j y (d j y a)) ∧ (∀ j, Set.range (e' j) ∈ 𝒦') ∧
        ∀ s ∈ 𝒦', Submodule.span ℝ (v y '' s) = ⊤ → (∀ j, s ≠ Set.range (e' j)) → LinearIndependent ℝ fun i : s => v y i
theorem growth_straight [Nonempty J] {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (dis : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (fun a => c i y + N i y (d i y a)) Set.univ → x ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ → x = 0)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    Straight fun y j a => (c j y + N j y (d j y a)).ofLp
```

In `ConicDivisions.lean`:

```lean
theorem fan_of {J : Type} {𝒮 : Set (Finset A)} {R : J → Finset A} (e0 : ∅ ∈ 𝒮) (dn : ∀ σ ∈ 𝒮, ∀ τ ⊆ σ, τ ∈ 𝒮) (inj : ∀ w w', Cw 𝒮 w → Cw 𝒮 w' → ∑ i, w i • v i = ∑ i, w' i • v i → w = w')
    (cov : ∀ x, (∃ j, x ∈ cone v (R j : Set A)) ∨ ∃ w, Cw 𝒮 w ∧ x = ∑ i, w i • v i) (bd : ∀ j w, Cw 𝒮 w → ∑ i, w i • v i ∈ cone v (R j : Set A) → supp w ⊆ R j)
    (face : ∀ j, ∀ σ ⊆ R j, (σ ∈ 𝒮 ↔ (∃ φ : E →ₗ[ℝ] ℝ, ∀ i ∈ R j, 0 ≤ φ (v i) ∧ (φ (v i) = 0 ↔ i ∈ σ)) ∧ σ ≠ R j)) (pts : ∀ j, ∀ i ∈ R j, {i} ∈ 𝒮)
    (dis : ∀ i j, i ≠ j → R i ∩ R j = ∅ ∧ ∀ x ∈ cone v (R i : Set A), x ∈ cone v (R j : Set A) → x = 0) :
    PL.M6.Secant.IsFan v ({s | ∃ j, s = (R j : Set A)} ∪ {s | ∃ σ ∈ 𝒮, s = (σ : Set A)})
```

In `CollarSecant.lean`:

```lean
theorem collar_secant [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y)) (ni : ∀ j y, Function.Injective (N j y)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cc : ∀ j, Continuous (c j))
    (cg : ∀ j, Continuous (g j)) (gp : ∀ j y a, g j y (c j y + N j y (d j y a)) = 1) (cϱ : ∀ j, Continuous (ϱ j)) (ϱ0 : ∀ j y, 0 < ϱ j y)
    {C : J → S → Set E} (KC : ∀ j y, convexHull ℝ (Set.range fun a => c j y + N j y (d j y a)) ⊆ C j y) {Υ : S → E ≃ₜ E} (hΥ : IsMotion Υ) {L : J → S → E →L[ℝ] E}
    {w : ℝ} (w0 : 0 < w) (near : ∀ j y x, x ≠ 0 → Metric.infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j y x)
    (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ s : J → ℝ, (∀ j, 0 < s j ∧ ∀ y, s j < ϱ j y) ∧ ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r →
      ∀ (A : Type) [Fintype A] (𝒦 : Set (Set A)) (v : S → A → E), (∀ y, IsFan (v y) 𝒦) → (∀ i, {i} ∈ 𝒦) →
        (∀ t ∈ 𝒦, (∃ y, Submodule.span ℝ (v y '' t) = ⊤) → NewCone T c d N ϱ P 𝒯 s r v t) →
        ∀ y, ∃ G : E ≃ₜ E, (∀ t ∈ 𝒦, ∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) t, G x = M x) ∧ (∀ i, G (v y i) = Υ y (v y i)) ∧
          IsFan (fun i => Υ y (v y i)) 𝒦 ∧ ∀ t ∈ 𝒦, G '' cone (v y) t = cone (fun i => Υ y (v y i)) t
```


`CollarFan` is in the entry before this one, and `Straight` is at Step 10.d.

Differences and notes:

- Reader: `growth_straight_of_system` STRONGER for the passage from the fans of part (3) to the straight family for `F`. It starts from these fans and from the inequalities of the system, as the paper does. `S` is any compact space, and one facet is permitted. The fans of part (3) are its hypothesis `H` (`CollarFan`); the entry before this one has them.
- Reader: `system_cones_apart` and `chart_cones_apart` STRONGER: the cones over the `F_j` meet pairwise in `0` only, in the form of the system and in the chart `σ = 1`. The scaling `σ = 1` is not needed. `directions_apart` STRONGER: Step 8.a for any two points of the two hulls.
- Reader: `new_fan` SAME, for the new cones as complete fans with one table: the definition of `NewTable` does not have the point `y`. The bounds for the size and the shape of the new cones are not in it; they are in `new_cones`, at "Section 10, the use of the rule for the collars".
- Reader: `growth_straight` and `growth` WEAKER, each alone: they assume that the cones over the `F_j` meet only in `0`. `chart_cones_apart` gives this, and `growth_straight_of_system` puts the two together. `growth` has the dimension `k + 1`, but for a non-empty `S` its hypotheses can hold only for `k = 3`.
- Reader: `collar_secant` WEAKER. For all fine subdivisions it applies Step 10.f to the new cones: the map that is linear on each cone and equal to `Υ_y` at the generators is a homeomorphism, and the images of the cones form a complete fan with the same table. That the new cones form complete fans is its hypothesis `IsFan`, and `new_fan` proves it.
- Reader: `fan_of` DIFFERENT: a criterion for complete fans that the paper does not print. It is a step for `new_fan`.
- The other sentences of part (4) are steps in the proof of `growth` and have no statement of their own: the map `L_j(y, q)`, that the cones over `c_j + λD_j` lie in the cones over the `F_j`, and the use of Step 10.e.
- That the hypotheses can hold together is a calculation by hand, not a Lean theorem.
- Reader, against the printed text: `growth`, `growth_straight` WEAKER: it assumes that the cones over the F_j meet only in 0. `growth_straight_of_system` has the rest. `collar_secant` WEAKER: that the new cones form complete fans is a hypothesis; not that the result is a straight family for F. `new_fan` and `growth_straight_of_system` have the rest. `fan_of` DIFFERENT: a criterion for complete fans that the paper does not print; a step for new_fan.

## Section 11, the reason why a family is not bounded

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay.
Printed text:

> An example of a family that is not bounded comes from a hyperplane of one facet that reaches an edge of another facet. Take the family $F_0,F_1,F_2(u)$ of (1.2) with $u=(c,0,0)$ over the interval on which $10c^2-c-5>0$ and $0<c<2$. Here $\ell_2=t-2\langle u,x\rangle+2|u|^2-1$ is the form that vanishes on $F_2(u)$. At the vertices of $F_1$ it is $2c^2-1\pm\frac c5$. So the condition $10c^2-c-5>0$ says that $\ell_2$ is positive on $F_1$, and at the left end of the interval the hyperplane of $F_2(u)$ reaches an edge of $F_1$. For a vertex $a$ on this edge and a vertex $b$ off it the number $\ell_2(a)\ell_0(b)/(\ell_2(b)\ell_0(a))$ tends to $0$. In a bounded family this is impossible. Indeed, the number does not change under linear bijections and positive factors, and on a compact set of systems it has a positive lower bound.

Status: proved. Lean: `MarkedFacets.Remarks.ray_values`, `MarkedFacets.Remarks.ratio_invariant`, `MarkedFacets.Remarks.ratio_bound`, `MarkedFacets.Remarks.interval_reason`, `MarkedFacets.Remarks.second_form`, `MarkedFacets.Remarks.interval_reason_all_pairs`.

In `IntervalReason.lean`:

```lean
variable {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
def rayForms (c : ℝ) : Fin 3 → Fin 5 → ℝ := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![2 * c ^ 2 - 1, -2 * c, 0, 0, 1]]
theorem ray_values (c : ℝ) : (∀ v, rayForms c 0 ⬝ᵥ three ![c, 0, 0] 1 v = 4) ∧ ∀ v, rayForms c 2 ⬝ᵥ three ![c, 0, 0] 1 v = (![2 * c ^ 2 - 1 - c / 5, 2 * c ^ 2 - 1 - c / 5, 2 * c ^ 2 - 1 + c / 5, 2 * c ^ 2 - 1 + c / 5] : Fin 4 → ℝ) v
theorem ratio_invariant {F F' : ∀ j, V j → Fin 5 → ℝ} (hF : IsSystem L F) {l l' : J → Fin 5 → ℝ} (h : ArePositionForms F l) (h' : ArePositionForms F' l') (g : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) (c : ∀ j, V j → ℝ) (hg : ∀ j v, 0 < c j v ∧ g (F j v) = c j v • F' j v)
    {i j k : J} (ij : i ≠ j) (ik : i ≠ k) (a b : V i) : l j ⬝ᵥ F i a * l k ⬝ᵥ F i b / (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a) = l' j ⬝ᵥ F' i a * l' k ⬝ᵥ F' i b / (l' j ⬝ᵥ F' i b * l' k ⬝ᵥ F' i a)
theorem ratio_bound {K : Set (∀ j, V j → Fin 5 → ℝ)} (hK : IsCompact K) (sK : ∀ F ∈ K, IsSystem L F) {i j k : J} (ij : i ≠ j) (ik : i ≠ k) (a b : V i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F ∈ K, ∀ l, ArePositionForms F l → δ ≤ l j ⬝ᵥ F i a * l k ⬝ᵥ F i b / (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a)
theorem interval_reason : let c₀ : ℝ := (1 + √201) / 20
    (0 < c₀ ∧ c₀ < 2 ∧ ∀ c, 0 < c → c < 2 → (0 < 10 * c ^ 2 - c - 5 ↔ c₀ < c)) ∧
    (rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 0 = 0 ∧ rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 1 = 0 ∧ 0 < rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 2 ∧ 0 < rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 3) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c₁, c₀ < c₁ ∧ ∀ c, c₀ < c → c < c₁ → c ∈ {c : ℝ | (fun _ : Fin 1 => c) ∈ interval} ∧ ∀ l, ArePositionForms (three ![c, 0, 0]) l →
      0 < l 2 ⬝ᵥ three ![c, 0, 0] 1 0 * l 0 ⬝ᵥ three ![c, 0, 0] 1 2 / (l 2 ⬝ᵥ three ![c, 0, 0] 1 2 * l 0 ⬝ᵥ three ![c, 0, 0] 1 0) ∧
      l 2 ⬝ᵥ three ![c, 0, 0] 1 0 * l 0 ⬝ᵥ three ![c, 0, 0] 1 2 / (l 2 ⬝ᵥ three ![c, 0, 0] 1 2 * l 0 ⬝ᵥ three ![c, 0, 0] 1 0) < δ
```

In `IntervalAllPairs.lean`:

```lean
theorem second_form (c : ℝ) : (∀ (x : Fin 3 → ℝ) (t : ℝ), rayForms c 2 ⬝ᵥ hom ![x 0, x 1, x 2, t] = t - 2 * (![c, 0, 0] ⬝ᵥ x) + 2 * (![c, 0, 0] ⬝ᵥ ![c, 0, 0]) - 1) ∧
    ∀ v, rayForms c 2 ⬝ᵥ three ![c, 0, 0] 2 v = 0
theorem interval_reason_all_pairs : let c₀ : ℝ := (1 + √201) / 20
    let N : ℝ → (Fin 3 → Fin 5 → ℝ) → Fin 4 → Fin 4 → ℝ := fun c l a b => l 2 ⬝ᵥ three ![c, 0, 0] 1 a * l 0 ⬝ᵥ three ![c, 0, 0] 1 b / (l 2 ⬝ᵥ three ![c, 0, 0] 1 b * l 0 ⬝ᵥ three ![c, 0, 0] 1 a)
    (∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval ↔ c₀ < c ∧ c < 2) ∧
    (∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval → IsSystem allFaces (three ![c, 0, 0]) ∧ ArePositionForms (three ![c, 0, 0]) (rayForms c)) ∧
    (∀ v, rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 v = 0 ↔ v = 0 ∨ v = 1) ∧ (∀ v, 0 ≤ rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 v) ∧
    (∀ δ : ℝ, 0 < δ → ∃ c₁, c₀ < c₁ ∧ ∀ c, c₀ < c → c < c₁ → (fun _ : Fin 1 => c) ∈ interval ∧ ∀ l, ArePositionForms (three ![c, 0, 0]) l →
      ∀ a b : Fin 4, (a = 0 ∨ a = 1) → ¬ (b = 0 ∨ b = 1) → 0 < N c l a b ∧ N c l a b < δ) ∧
    ¬ IsBounded (S := interval) allFaces fun c => three ![c.1 0, 0, 0]
```

Differences and notes:

- `interval_reason_all_pairs` has the interval, the systems, the position forms, the edge at the left end, the limit 0 for all four pairs `(a, b)` and that the family is not bounded. `second_form`: the form vanishes on `F_2(u)`. `ray_values`: the values at the vertices of `F_1`. `ratio_invariant` and `ratio_bound`: the last sentence, for all indices.
- `interval_reason` alone says less than the print: it has the limit for one pair only.
- Reader, against the printed text: `interval_reason` WEAKER: the limit for one pair of vertices only. `interval_reason_all_pairs` has the rest.

## Section "Open questions and further directions", no model over a compact set

Printed text:

> For compact $S$ no model is needed for marked facets, by Theorem H.

Status: proved. Lean: `MarkedFacets.Marked.CompactEveryDimension.compact_exact_every_dimension`, `MarkedFacets.Marked.CompactEveryDimension.realized_of_exactly`.

In `CompactExactEveryDimension.lean`:

```lean
variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}
theorem compact_exact_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) :
    IsRealized d F ↔ IsExactlyRealized d F
theorem realized_of_exactly {d : ℕ} {S : Set (ν → ℝ)} (hS : IsBasic S) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (h : IsExactlyRealized d F) : IsRealized d F
```

Differences and notes:

- Reader: `compact_exact_every_dimension` SAME: under the hypotheses of Theorem H and for a compact `S`, `F` is realized if and only if it is realized with `S' = S` and `θ = id`. The definition `IsExactlyRealized` is in the entry of Theorem H.
- `realized_of_exactly` is the easy direction, for each basic set `S`.

## Section 13 of version 1, the rings of functions

Version 1 only: version 2 of the paper does not print this text. The Lean theorems stay. Version 2 has Theorem J in its place.

Printed text:

> If each ring is replaced by its ring of functions on the real points, Theorem A gives such a $P$.

Status: proved. Lean: `MarkedFacets.Marked.function_rings`.

In `FunctionRings.lean`:

```lean
def functionRing {ν : Type} (S : Set (ν → ℝ)) : Subalgebra ℚ (S → ℝ) where
  carrier := {f | IsRegularOn S f}
  mul_mem' := by
    rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * p', q * q', fun x => ⟨?_, ?_⟩⟩
    · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
    · rw [map_mul, map_mul, Pi.mul_apply, (h x).2, (h' x).2, div_mul_div_comm]
  add_mem' := by
    rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * q' + q * p', q * q', fun x => ⟨?_, ?_⟩⟩
    · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
    · rw [map_add, map_mul, map_mul, map_mul, Pi.add_apply, (h x).2, (h' x).2, div_add_div _ _ (h x).1 (h' x).1]
  algebraMap_mem' c := ⟨C c, 1, fun x => ⟨by simp, by simp⟩⟩
def realZeros {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) : Set (Fin n → ℝ) := {x | ∀ p ∈ I, aeval x p = 0}
theorem function_rings {d n : ℕ} (hd : 4 ≤ d) (I : Ideal (MvPolynomial (Fin n) ℚ)) (ne : (realZeros I).Nonempty) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ realZeros I), IsPolytope P ∧ IsBiregular Θ ∧ (∃ T, SpanForest T (graph P)) ∧
      ∀ T, SpanForest T (graph P) → ∃ φ : functionRing (realZeros I) ≃ₐ[ℚ] functionRing (NF P T),
        ∀ (f : functionRing (realZeros I)) (w : Realization P) (N : NF P T), IsSlack w.1 N.1 → (φ f).1 N = f.1 (Θ (classOf w))
```

Differences and notes:

- Reader: `function_rings` STRONGER: for each `d ≥ 4` and for each spanning forest of the normalization; the text needs `d = 4` and one normalization. The formula for the isomorphism is an addition.
- `functionRing S` is the ring of the regular functions on `S`, as an algebra over `ℚ`. `realZeros I` is the set `S` of the question before the printed sentence. `NF P T` is the set of the normalized slack matrices for the spanning forest `T`; it is shown at "Section 3, the normalized matrix". The question itself is not a claim.

## Not printed in the paper, a joint frame map in higher dimensions

What the statement is, in words (not a text of the paper):

> Theorem D holds for all $d\ge4$, and a joint frame map can be defined for all $d\ge4$ and, with fewer columns, for marked faces of any dimensions.

Status: proved. Lean: `MarkedFacets.Remarks.frame_every_dimension`, `MarkedFacets.Remarks.joint_frame_map`, `MarkedFacets.Remarks.frame_vertices`, `MarkedFacets.Remarks.joint_frame_map_exists`, `MarkedFacets.Remarks.system_frame_map_exists`, `MarkedFacets.Remarks.realizations_are_families`, `MarkedFacets.Remarks.system_frame_map_any`.

In `FrameEveryDimension.lean`:

```lean
variable {E : Type} [AddCommGroup E] [Module ℝ E] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
noncomputable def faceMean (F : ∀ j, V j → E) (j : J) : E := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, F j v
noncomputable def allMean (F : ∀ j, V j → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, faceMean F j
noncomputable def columns (F : ∀ j, V j → E) (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (j : J) : Fin (r j + 1) → E := Fin.cons (faceMean F j - allMean F) fun i => F j (b j i) - F j (a j)
theorem frame_every_dimension [Nontrivial J] {F : ∀ j, V j → E} {l : J → E →ₗ[ℝ] ℝ} (h0 : ∀ j v, l j (F j v) = 0) (h1 : ∀ i j, i ≠ j → ∀ v, 0 < l i (F j v)) (hs : ∀ j v, ∑ i, l i (F j v) = 1)
    (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (li : ∀ j, LinearIndependent ℝ (Fin.cons (F j (a j)) fun i => F j (b j i) : Fin (r j + 1) → E)) :
    (∀ j i, ∑ k, l k (columns F r a b j i) = 0) ∧ (∀ j, LinearIndependent ℝ (columns F r a b j)) ∧
    ∀ j₀, FiniteDimensional ℝ E → r j₀ + 2 = finrank ℝ E →
      Submodule.span ℝ (Set.range (columns F r a b j₀)) = LinearMap.ker (∑ k, l k) ∧
      ∃ A : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ, (∀ j i, columns F r a b j i = ∑ k, A j k i • columns F r a b j₀ k) ∧
        (∀ A' : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ, (∀ j i, columns F r a b j i = ∑ k, A' j k i • columns F r a b j₀ k) → A' = A) ∧
        (∀ j, LinearIndependent ℝ (A j).col) ∧ A j₀ = 1 ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (A i).col 0 ≠ t • (A j).col 0
```

In `FrameSmallerFaces.lean`:

```lean
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
noncomputable def longColumns (F : ∀ j, V j → E) (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (j₀ : J) {n : ℕ} (w : Fin n → E) : Fin (r j₀ + 1) ⊕ Fin n → E :=
  Sum.elim (columns F r a b j₀) fun i => w i - F j₀ (a j₀)
theorem joint_frame_map [Nontrivial J] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v) {l : S → J → E →ₗ[ℝ] ℝ}
    (h0 : ∀ y j v, l y j (F y j v) = 0) (h1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v)) (hs : ∀ y j v, ∑ i, l y i (F y j v) = 1)
    (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (li : ∀ y j, LinearIndependent ℝ (Fin.cons (F y j (a j)) fun i => F y j (b j i) : Fin (r j + 1) → E))
    (j₀ : J) {n : ℕ} (w : S → Fin n → E) (wc : ∀ i, Continuous fun y => w y i) (ws : ∀ y i, ∑ k, l y k (w y i) = 1)
    (liw : ∀ y, LinearIndependent ℝ (Sum.elim (Fin.cons (F y j₀ (a j₀)) fun i => F y j₀ (b j₀ i) : Fin (r j₀ + 1) → E) (w y)))
    (g : S → E →ₗ[ℝ] ℝ) (g0 : ∀ y v, g y (F y j₀ v) = 0) (gw : ∀ y i, g y (w y i) = 0) (g1 : ∀ y j v, 0 ≤ g y (F y j v)) (g2 : ∀ y, ∃ j v, 0 < g y (F y j v))
    (dim : r j₀ + n + 2 = finrank ℝ E) :
    (∀ y, LinearIndependent ℝ (longColumns (F y) r a b j₀ (w y)) ∧ Submodule.span ℝ (Set.range (longColumns (F y) r a b j₀ (w y))) = LinearMap.ker (∑ k, l y k)) ∧
    ∃ A : S → ∀ j, Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ,
      (∀ y j i, columns (F y) r a b j i = ∑ k, A y j k i • longColumns (F y) r a b j₀ (w y) k) ∧
      (∀ y j (A' : Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ), (∀ i, columns (F y) r a b j i = ∑ k, A' k i • longColumns (F y) r a b j₀ (w y) k) → A' = A y j) ∧
      (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = Matrix.fromRows 1 0) ∧
      ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0
```

In `FrameVertices.lean`:

```lean
theorem frame_vertices {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {K : Set V} (hK : IsFace v K) (ne : K.Nonempty) (pr : K ≠ Set.univ) :
    ∃ (r n : ℕ) (c : Fin (r + 1) → V) (e : Fin n → V) (G : Set V), r + n + 1 = d ∧ (∀ i, c i ∈ K) ∧ K ⊆ G ∧ G ≠ Set.univ ∧ (∀ i, e i ∈ G) ∧
      ∀ w : Realization v, IsFace w.1 K ∧ IsFace w.1 G ∧
        LinearIndependent ℝ (Sum.elim (fun i => ((1 : ℝ), w.1 (c i))) fun i => ((1 : ℝ), w.1 (e i)) : Fin (r + 1) ⊕ Fin n → ℝ × (Fin d → ℝ))
```

In `FrameData.lean`:

```lean
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def unitVec {J : Type} [Fintype J] (l : J → E →ₗ[ℝ] ℝ) (u : E) : E := (∑ k, l k u)⁻¹ • u
theorem joint_frame_map_exists [Nonempty S] {V : Type} [Fintype V] {d : ℕ} (hd : finrank ℝ E = d + 1) {x : S → V → E} (xc : ∀ v, Continuous fun y => x y v) (sp : ∀ y, Submodule.span ℝ (Set.range (x y)) = ⊤)
    (ext : ∀ y v, Vf (x y) {v}) (lat : ∀ y y' Z, Vf (x y) Z ↔ Vf (x y') Z) {J : Type} [Fintype J] [Nontrivial J] {K : J → Set V} [∀ j, Fintype (K j)] (ne : ∀ j, (K j).Nonempty) (dis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j, ∀ v ∈ K j, l y j (x y v) = 0) (l1 : ∀ y j v, v ∉ K j → 0 < l y j (x y v)) (j₀ : J) :
    ∃ (r : J → ℕ) (n : ℕ) (c : ∀ j, Fin (r j + 1) → K j) (e : Fin n → V) (G : Set V),
      (∀ y j, rk (x y) (K j) = r j + 1) ∧ r j₀ + n + 1 = d ∧ K j₀ ⊆ G ∧ (∀ y, Vf (x y) G ∧ rk (x y) G = d) ∧ (∃ j, ¬ K j ⊆ G) ∧ (∀ i, e i ∈ G) ∧
      (∀ y j (i : Fin (r j)), Vf (x y) {(c j 0).1, (c j i.succ).1}) ∧ (∀ y i, Vf (x y) {(c j₀ 0).1, e i}) ∧
      (∀ y j, LinearIndependent ℝ fun i => x y (c j i)) ∧ (∀ y, LinearIndependent ℝ (Sum.elim (fun i => x y (c j₀ i)) fun i => x y (e i) : Fin (r j₀ + 1) ⊕ Fin n → E)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (B : S → Fin (r j₀ + 1) ⊕ Fin n → E) (A : S → ∀ j, Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ),
        (∀ y, M y = columns (fun j (v : K j) => unitVec (l y) (x y v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y, B y = Sum.elim (M y j₀) fun i => unitVec (l y) (x y (e i)) - unitVec (l y) (x y (c j₀ 0))) ∧
        (∀ y, LinearIndependent ℝ (B y) ∧ Submodule.span ℝ (Set.range (B y)) = LinearMap.ker (∑ k, l y k)) ∧
        (∀ y j i, M y j i = ∑ k, A y j k i • B y k) ∧
        (∀ y j (A' : Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ), (∀ i, M y j i = ∑ k, A' k i • B y k) → A' = A y j) ∧
        (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = Matrix.fromRows 1 0) ∧
        ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0
theorem system_frame_map_exists [Nonempty S] {d : ℕ} (hd : finrank ℝ E = d + 1) {J : Type} [Fintype J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v)
    (ext : ∀ y j v, Vf (F y j) {v}) (lat : ∀ j y y' Z, Vf (F y j) Z ↔ Vf (F y' j) Z) {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j v, l y j (F y j v) = 0) (l1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v))
    (j₀ : J) (hf : ∀ y, rk (F y j₀) Set.univ = d) :
    ∃ (r : J → ℕ) (c : ∀ j, Fin (r j + 1) → V j), (∀ y j, rk (F y j) Set.univ = r j + 1) ∧ r j₀ + 1 = d ∧ (∀ y j (i : Fin (r j)), Vf (F y j) {c j 0, c j i.succ}) ∧ (∀ y j, LinearIndependent ℝ fun i => F y j (c j i)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (A : S → ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ),
        (∀ y, M y = columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y, LinearIndependent ℝ (M y j₀) ∧ Submodule.span ℝ (Set.range (M y j₀)) = LinearMap.ker (∑ k, l y k)) ∧
        (∀ y j i, M y j i = ∑ k, A y j k i • M y j₀ k) ∧
        (∀ y (A' : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ), (∀ j i, M y j i = ∑ k, A' j k i • M y j₀ k) → A' = A y) ∧
        (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = 1) ∧
        ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0
theorem realizations_are_families {V : Type} [Finite V] {d : ℕ} {p : V → Fin d → ℝ} {w : S → Realization p} (wc : Continuous w) :
    finrank ℝ (ℝ × (Fin d → ℝ)) = d + 1 ∧ (∀ v, Continuous fun y => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) ∧ (∀ y, Submodule.span ℝ (Set.range fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) = ⊤) ∧
      (∀ y i, Vf (fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) {i}) ∧
      ∀ y Z, Vf (fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) Z ↔ IsFace p Z
```

In `FrameNoFacet.lean`:

```lean
variable {J : Type}
abbrev FrameLists (d : ℕ) (r : J → ℕ) : Type :=
  {B : ∀ j, Matrix (Fin d) (Fin (r j + 1)) ℝ // (∀ j, LinearIndependent ℝ (B j).col) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (B i).col 0 ≠ t • (B j).col 0}
def frameSetoid (d : ℕ) (r : J → ℕ) : Setoid (FrameLists d r) where
  r B B' := ∃ g : GL (Fin d) ℝ, ∀ j, B'.1 j = g.1 * B.1 j
  iseqv :=
    { refl := fun B => ⟨1, fun j => by simp⟩
      symm := fun {B B'} ⟨g, h⟩ => ⟨g⁻¹, fun j => by rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]⟩
      trans := fun {B B' B''} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun j => by rw [h', h, Units.val_mul, Matrix.mul_assoc]⟩ }
abbrev FrameClasses (d : ℕ) (r : J → ℕ) : Type := Quotient (frameSetoid d r)
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Type}
theorem system_frame_map_any [Nonempty S] {d : ℕ} (hd : finrank ℝ E = d + 1) [Fintype J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v)
    (ext : ∀ y j v, Vf (F y j) {v}) (lat : ∀ j y y' Z, Vf (F y j) Z ↔ Vf (F y' j) Z) {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j v, l y j (F y j v) = 0) (l1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v)) :
    ∃ (r : J → ℕ) (c : ∀ j, Fin (r j + 1) → V j), (∀ y j, rk (F y j) Set.univ = r j + 1) ∧ (∀ y j (i : Fin (r j)), Vf (F y j) {c j 0, c j i.succ}) ∧ (∀ y j, LinearIndependent ℝ fun i => F y j (c j i)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (Ω : S → FrameClasses d r),
        (∀ y, M y = columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y j, LinearIndependent ℝ (M y j) ∧ ∀ i, ∑ k, l y k (M y j i) = 0) ∧ Continuous Ω ∧
        ∀ y (b : Fin d → E), LinearIndependent ℝ b → (∀ k, ∑ m, l y m (b k) = 0) →
          ∃ A : FrameLists d r, (∀ j i, M y j i = ∑ k, A.1 j k i • b k) ∧ Ω y = Quotient.mk (frameSetoid d r) A
```

Differences and notes:

- The paper does not print this sentence. Section 12 of the paper has its own joint frame map for all `d ≥ 4`; these theorems were not compared with it.
- The first clause is `MarkedFacets.one_lattice` (Theorem D), which is for all `d ≥ 4`.
- The marked faces of the sentence are read as pairwise disjoint faces of one polytope, or of a family of polytopes with one face lattice. For these `joint_frame_map_exists` gives the map, for every `d` and faces of any dimensions: the vertices, the further vertices and the matrices are in the conclusion, and the matrices are unique and continuous. `realizations_are_families` says that a continuous family of realizations is such a family.
- `system_frame_map_exists` is for lists of vectors alone, as in Section 8, when one of them is a facet. `system_frame_map_any` is for lists of lower faces with no marked facet, also when the whole polytopes do not have one face lattice.
- Reader: `system_frame_map_any` SAME, with this point: the paper prints no definition for this case, and the values (lists of matrices up to one change of basis) are the reading of this file. That a marked facet gives the printed list with A_1 = 1 is not a theorem here. The values are in the quotient `FrameClasses d r`.
- The forms `ℓ_j` are data, as in Definition 8.1. For `d = 4` the paper lets any corner be fixed; the theorems say that some vertex with independent edges exists.
- `frame_every_dimension`, `joint_frame_map` and `frame_vertices` are steps to these theorems, and each of them alone says less than the print. `facet_past` in `FrameData.lean` gives the facet `G`; it has no printed counterpart.
- That the homotopy class does not depend on the choices, and a theorem like Theorem E, are not claimed by the paper at this place and are not in Lean.
- Reader, against the printed text: `frame_every_dimension`, `joint_frame_map`, `frame_vertices`, `joint_frame_map_exists`, `system_frame_map_exists`, `realizations_are_families`, `system_frame_map_any` DIFFERENT: the paper has no such passage.

## Not printed in the paper, the case of the plane

What the statement is, in words (not a text of the paper):

> A first case may be $S=\mathbb R^2$. This set is contractible, so there the condition on the joint frame map always holds.

Status: proved. Lean: `MarkedFacets.Remarks.maps_from_contractible`, `MarkedFacets.Remarks.joint_null_contractible`.

In `CompletedSentences.lean`:

```lean
theorem maps_from_contractible [ContractibleSpace S] {Y : Type*} [TopologicalSpace Y] (f : C(S, Y)) : ∃ c : Y, f.Homotopic (ContinuousMap.const S c)
theorem joint_null_contractible [ContractibleSpace S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A
```

Differences and notes:

- Reader: the two theorems were read against the sentence that every map from a contractible set is homotopic to one constant. `maps_from_contractible` STRONGER: any contractible space and any target. `joint_null_contractible` is its case for the joint frame map of a continuous family over any contractible space, for each choice of the forms and corners.
- The paper does not print this passage.
- That `ℝ^2` is contractible is a fact of the library Mathlib.
- Reader, against the printed text: `maps_from_contractible`, `joint_null_contractible` DIFFERENT: the paper has no such passage.

## Not printed in the paper, three marked facets with one common vertex

What the statement is, in words (not a text of the paper):

> The first case is that of three marked facets of a $4$-polytope with exactly one common vertex $v$. A linear bijection of $\mathbb R^5$ that takes the three facets to three others also takes $v$ to the corresponding vertex, up to a positive factor. So it induces a linear bijection of the quotients by the lines of these two vertices. Hence the joint position of the three facets determines the joint position of the three faces that they give in the vertex figure at $v$.

Status: proved. Lean: `MarkedFacets.Remarks.position_at_common_vertex`.

In `ThreeFacetsAtAVertex.lean`:

```lean
abbrev vec {d : ℕ} (x : Fin d → ℝ) : ℝ × (Fin d → ℝ) := (1, x)
abbrev AtVertex {d : ℕ} (x : Fin d → ℝ) : Type := (ℝ × (Fin d → ℝ)) ⧸ Submodule.span ℝ {vec x}
theorem position_at_common_vertex {V J : Type} {d : ℕ} {K : J → Set V} {w w' : V → Fin d → ℝ} {v : V} (j₀ : J) (hv : ∀ j, v ∈ K j)
    {T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))} (hT : ∀ j, ∀ a ∈ K j, ∃ c : ℝ, 0 < c ∧ T (vec (w a)) = c • vec (w' a)) :
    (∃ c : ℝ, 0 < c ∧ T (vec (w v)) = c • vec (w' v)) ∧
    ∃ T₀ : AtVertex (w v) ≃ₗ[ℝ] AtVertex (w' v), (∀ x, T₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x)) ∧
      ∀ j, ∀ a ∈ K j, ∃ c : ℝ, 0 < c ∧ T₀ (Submodule.Quotient.mk (vec (w a))) = c • Submodule.Quotient.mk (vec (w' a))
```

Differences and notes:

- The paper does not print this passage. It says only that marked facets with common vertices restrict each other already at one point of `S`, and asks for the exact conditions.
- Reader: `position_at_common_vertex` STRONGER: any dimension and any number of lists with a common vertex.
- `AtVertex x` is the quotient by the line of the vector `(1,x)`; its rays are the points of the vertex figure.
- Reader, against the printed text: `position_at_common_vertex` DIFFERENT: the paper has no such passage.

## Appendix A.1, the further names and (A.3)

Printed text:

> We replace the second equation in (A.1) by one that a single cap can express, the square cap of Section A.3. The aim is the last equation below, in which a sum of two squares equals a product of two sums. The new names serve only to write it. This needs some constants, and for them we add names $c_1,\dots,c_6$ with $c_1+c_1=c_2$, $c_2+c_2=c_3$, $c_2+c_3=c_4$, $c_1+c_4=c_5$, $c_3+c_3=c_6$, $c_5+c_5=c_2+1$. All are multiples of $c_1$ and $14c_1=2c_1+1$. So they are $\frac1{12},\frac16,\frac13,\frac12,\frac7{12},\frac23$. The square cap contains three numbers that sums compute from the two names of the equation. For each equation $2(x'+3)=(x+2)^2$ we add seven names, for these three numbers and for four partial results, with $\varsigma+c_2=x$, $\varrho+\varsigma=c_6$, $x'+x'=h_1+1$, $h_2+x=h_1+1$, $h_2+h_2=h_3$, $h_3+h_2=h_4+1$, $c_1+h_4=\chi$.
>
> So $\varsigma=x-\frac16$, $\varrho=\frac56-x$ and $\chi=6x'-3x-\frac{11}{12}$. At $x=\frac23$ the values of $(\varsigma,\varrho,h_1,h_2,h_3,h_4,\chi)$ are $(\frac12,\frac16,\frac19,\frac49,\frac89,\frac13,\frac5{12})$. For $x=\frac23+a$ with $|a|<\frac1{1000}$ we have $\chi=\frac5{12}+13a+3a^2$, so all values are in $(0,1)$ and
>
> $$|\varsigma-\tfrac12|<\tfrac1{1000},\qquad|\chi-\tfrac5{12}|<\tfrac{14}{1000}. \qquad (A.2)$$
>
> With these names the equation $2(x'+3)=(x+2)^2$ is equivalent to
>
> $$(2+\varsigma)^2+(-2+\varrho)^2=(14+\chi)(\varsigma+\varrho), \qquad (A.3)$$
>
> because the left side is $2x^2+6x+\frac{85}{18}$, the right side is $4x'-2x+\frac{157}{18}$, and the difference is $4(\frac12(x+2)^2-3-x')$. Let $x_1,\dots,x_{\bar n}$ be all names, and let $\Sigma$ be the system of the sum equations and of the equations (A.3). Its solutions in $(0,1)^{\bar n}$ are the points $x(y)$, $y\in S$.

Status: proved. Lean: `MarkedFacets.Remarks.constants`, `MarkedFacets.Remarks.new_names`, `MarkedFacets.Remarks.square_identity`, `MarkedFacets.Remarks.square_iff`, `MarkedFacets.Remarks.values_near`, `MarkedFacets.Remarks.extend_sums`, `MarkedFacets.Remarks.extend_old`, `MarkedFacets.Remarks.square_solutions`, `MarkedFacets.Remarks.basic_square_system`, `PT4.Gf.ext_of`, `PT4.Gf.sq_near`, `PT4.Gf.big_ok`, `PT4.Gf.ext_sl`, `PT4.Gf.sl_ext`.

In `SquareSystem.lean`:

```lean
abbrev AllNames (n : ℕ) (Q : List (Fin n × Fin n)) : Type := Fin n ⊕ Fin 6 ⊕ Fin Q.length × Fin 7
variable {n : ℕ} (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n))
def old (x : AllNames n Q → ℝ) (i : Fin n) : ℝ := x (.inl i)
def con (x : AllNames n Q → ℝ) (i : Fin 6) : ℝ := x (.inr (.inl i))
def new (x : AllNames n Q → ℝ) (r : Fin Q.length) (i : Fin 7) : ℝ := x (.inr (.inr (r, i)))
structure Sums (x : AllNames n Q → ℝ) : Prop where
  ol : ∀ r ∈ L, old Q x r.1 + old Q x r.2.1 = old Q x r.2.2.1 + (r.2.2.2 : ℝ)
  co : con Q x 0 + con Q x 0 = con Q x 1 ∧ con Q x 1 + con Q x 1 = con Q x 2 ∧ con Q x 1 + con Q x 2 = con Q x 3 ∧ con Q x 0 + con Q x 3 = con Q x 4 ∧ con Q x 2 + con Q x 2 = con Q x 5 ∧ con Q x 4 + con Q x 4 = con Q x 1 + 1
  ne : ∀ r, new Q x r 0 + con Q x 1 = old Q x (Q.get r).1 ∧ new Q x r 1 + new Q x r 0 = con Q x 5 ∧ old Q x (Q.get r).2 + old Q x (Q.get r).2 = new Q x r 2 + 1 ∧
    new Q x r 3 + old Q x (Q.get r).1 = new Q x r 2 + 1 ∧ new Q x r 3 + new Q x r 3 = new Q x r 4 ∧ new Q x r 4 + new Q x r 3 = new Q x r 5 + 1 ∧ con Q x 0 + new Q x r 5 = new Q x r 6
def Square (x : AllNames n Q → ℝ) (r : Fin Q.length) : Prop := (2 + new Q x r 0) ^ 2 + (-2 + new Q x r 1) ^ 2 = (14 + new Q x r 6) * (new Q x r 0 + new Q x r 1)
def SquareSolutions : Set (AllNames n Q → ℝ) := {x | (∀ i, 0 < x i ∧ x i < 1) ∧ Sums L Q x ∧ ∀ r, Square Q x r}
variable {L Q} {x : AllNames n Q → ℝ}
theorem constants (h : Sums L Q x) : con Q x 0 = 1 / 12 ∧ con Q x 1 = 1 / 6 ∧ con Q x 2 = 1 / 3 ∧ con Q x 3 = 1 / 2 ∧ con Q x 4 = 7 / 12 ∧ con Q x 5 = 2 / 3
theorem new_names (h : Sums L Q x) (r : Fin Q.length) :
    let p := old Q x (Q.get r).1; let q := old Q x (Q.get r).2
    new Q x r 0 = p - 1 / 6 ∧ new Q x r 1 = 5 / 6 - p ∧ new Q x r 2 = 2 * q - 1 ∧ new Q x r 3 = 2 * q - p ∧ new Q x r 4 = 4 * q - 2 * p ∧ new Q x r 5 = 6 * q - 3 * p - 1 ∧ new Q x r 6 = 6 * q - 3 * p - 11 / 12
theorem square_identity (h : Sums L Q x) (r : Fin Q.length) :
    let p := old Q x (Q.get r).1; let q := old Q x (Q.get r).2
    (2 + new Q x r 0) ^ 2 + (-2 + new Q x r 1) ^ 2 = 2 * p ^ 2 + 6 * p + 85 / 18 ∧ (14 + new Q x r 6) * (new Q x r 0 + new Q x r 1) = 4 * q - 2 * p + 157 / 18 ∧
      (2 * p ^ 2 + 6 * p + 85 / 18) - (4 * q - 2 * p + 157 / 18) = 4 * (1 / 2 * (p + 2) ^ 2 - 3 - q)
theorem square_iff (h : Sums L Q x) (r : Fin Q.length) : 2 * (old Q x (Q.get r).2 + 3) = (old Q x (Q.get r).1 + 2) ^ 2 ↔ Square Q x r
theorem values_near (h : Sums L Q x) (r : Fin Q.length) (e : 2 * (old Q x (Q.get r).2 + 3) = (old Q x (Q.get r).1 + 2) ^ 2) :
    (old Q x (Q.get r).1 = 2 / 3 → new Q x r 0 = 1 / 2 ∧ new Q x r 1 = 1 / 6 ∧ new Q x r 2 = 1 / 9 ∧ new Q x r 3 = 4 / 9 ∧ new Q x r 4 = 8 / 9 ∧ new Q x r 5 = 1 / 3 ∧ new Q x r 6 = 5 / 12) ∧
    (∀ a, old Q x (Q.get r).1 = 2 / 3 + a → new Q x r 6 = 5 / 12 + 13 * a + 3 * a ^ 2) ∧
    (|old Q x (Q.get r).1 - 2 / 3| < 1 / 1000 → (∀ i, 0 < new Q x r i ∧ new Q x r i < 1) ∧ |new Q x r 0 - 1 / 2| < 1 / 1000 ∧ |new Q x r 6 - 5 / 12| < 14 / 1000)
variable (Q) in
noncomputable def extend (v : Fin n → ℝ) : AllNames n Q → ℝ
  | .inl i => v i
  | .inr (.inl i) => (![1 / 12, 1 / 6, 1 / 3, 1 / 2, 7 / 12, 2 / 3] : Fin 6 → ℝ) i
  | .inr (.inr (r, i)) => (![v (Q.get r).1 - 1 / 6, 5 / 6 - v (Q.get r).1, 2 * v (Q.get r).2 - 1, 2 * v (Q.get r).2 - v (Q.get r).1, 4 * v (Q.get r).2 - 2 * v (Q.get r).1, 6 * v (Q.get r).2 - 3 * v (Q.get r).1 - 1, 6 * v (Q.get r).2 - 3 * v (Q.get r).1 - 11 / 12] : Fin 7 → ℝ) i
theorem extend_sums {v : Fin n → ℝ} (h : ∀ r ∈ L, v r.1 + v r.2.1 = v r.2.2.1 + (r.2.2.2 : ℝ)) : Sums L Q (extend Q v)
theorem extend_old (h : Sums L Q x) : extend Q (old Q x) = x
theorem square_solutions (near : ∀ v ∈ Solutions L Q, ∀ r ∈ Q, |v r.1 - 2 / 3| < 1 / 1000) :
    Set.BijOn (extend Q) (Solutions L Q) (SquareSolutions L Q) ∧ Set.BijOn (old Q) (SquareSolutions L Q) (Solutions L Q) ∧ Set.InvOn (old Q) (extend Q) (Solutions L Q) (SquareSolutions L Q)
theorem basic_square_system {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ) (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → AllNames n Q → ℝ) (Y : (AllNames n Q → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (SquareSolutions L Q) ∧ Set.InvOn Y X (Basic E H) (SquareSolutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (SquareSolutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y (.inl i)) ∧
      ∀ x ∈ SquareSolutions L Q, ∀ r, |new Q x r 0 - 1 / 2| < 1 / 1000 ∧ |new Q x r 6 - 5 / 12| < 14 / 1000
```

In `Library/Universal/Bridge.lean`:

```lean
variable (A : PT4.Ari.Sys)
noncomputable def ext (v : Fin A.n → ℝ) : In A → ℝ
  | .inl i => v i
  | .inr (.inl c) => cv c
  | .inr (.inr (r, t)) => sv (v (A.sq.get r).1) (v (A.sq.get r).2.2) t
def big : ES (In A) (Kn A) (Fin A.sq.length) where
  a := fun k => (rel A k).1
  b := fun k => (rel A k).2.1
  c := fun k => (rel A k).2.2.1
  g := fun k => (rel A k).2.2.2
  u := fun r => .inr (.inr (r, .u))
  m := fun r => .inr (.inr (r, .m))
  w := fun r => .inr (.inr (r, .w))
variable {A}
theorem ext_of {x : In A → ℝ} (l : ∀ k, x ((big A).a k) + x ((big A).b k) = x ((big A).c k) + (big A).g k) : x = ext A (fun i => x (.inl i))
theorem sq_near {p q : ℝ} (n : |p - 2 / 3| < 1 / 1000) (s : 2 * (q + 3) = (p + 2) ^ 2) : 5 / 9 - 27 / 10000 < q ∧ q < 5 / 9 + 27 / 10000 ∧ |6 * q - 3 * p - 11 / 12 - 5 / 12| < 14 / 1000
theorem big_ok (h : A.Ok) : (big A).Ok
theorem ext_sl (h : A.Ok) {v : Fin A.n → ℝ} (hv : v ∈ A.Sol) : (big A).Sl (ext A v) ∧ (big A).Nr (ext A v)
theorem sl_ext {x : In A → ℝ} (hx : (big A).Sl x) : ∃ v ∈ A.Sol, ext A v = x
```

Differences and notes:

- Reader: `constants`, `square_identity`, `square_iff`, `values_near`, `extend_sums`, `extend_old` SAME. `new_names` STRONGER: the values of all seven added names. `square_solutions` SAME; its hypothesis `|x - 2/3| < 1/1000` is the printed conclusion of Step A.a. `basic_square_system` SAME, for the last printed sentence: a bijection from `S` to the solutions in the open cube, regular in both directions, with each `f_l` a coordinate and with the bounds (A.2); the empty set is allowed too.
- No theorem of `SquareSystem.lean` assumes a name with the value `1 - x`. `extend Q v` gives the new names their printed values.
- Reader, for the theorems of `Library/`: `ext_of` STRONGER: for every real solution of the sum equations. `sq_near` SAME. `sl_ext` SAME. `big_ok` WEAKER and `ext_sl` WEAKER: they assume that for each square equation the old system has a further name whose value is always `1 - x`, and the printed system has no such name. There `A` is the system before the new names, and `big A` is the system with them.
- Reader, against the printed text: `big_ok`, `ext_sl` WEAKER: it assumes a name with the value 1 - x. `basic_square_system` has the rest.

## Appendix A.3, the places and the chord caps

Printed text:

> The integer below a column that is not an integer is its place. All places are $\equiv3$ or $7\pmod{12}$, and they are in $[15,k_0+H]$.
>
> The chord caps are allowed.

Status: proved. Lean: `PL.M1.Base.places`, `PL.M1.Base.allowed`.

In `Library/MarkedFacetSteps/BaseHost.lean`:

```lean
variable (B : Base)
variable {B}
theorem places (O : B.Ok) (a : B.L) : (B.pl a % 12 = 3 ∨ B.pl a % 12 = 7) ∧ 15 ≤ B.pl a ∧ B.pl a + 2 ≤ B.k0 + B.H
theorem allowed (O : B.Ok) (y : B.Y) (q : B.Q) : Ch (cv (B.ξ y) (B.o q 0)) (cv (B.ξ y) (B.o q 1)) (cv (B.ξ y) (B.o q 2)) (cv (B.ξ y) (B.o q 3))
```

Differences and notes:

- Reader: `places` STRONGER: the upper bound is `k_0 + H - 2`. `allowed` SAME.
- `B.pl a` is the place of the column `a`, and `Ch` has the three conditions of a chord cap on its four columns.
- Not stated: the two sentences near the first one, that `p - P_i ≥ 24` and that the order of all columns does not depend on `y`. They are in the next entry. The first quoted sentence is the definition of the place.

## Appendix A.3, the copies and the order of the columns

Printed text:

> The integer below a column that is not an integer is its *place*. [...] So each column of the last three kinds is given as $p+x_i$ with its place $p$ and a fixed name $x_i$. We call it a *copy* of this $x_i$. Then $p-P_i\ge24$. The order of all columns does not depend on $y$.

Status: proved. Lean: `MarkedFacets.Remarks.columns_and_copies`, `MarkedFacets.Remarks.place_below`, `PL.M1.Base.places`, `MarkedFacets.Remarks.copy_place`, `MarkedFacets.Remarks.column_order`.

In `ColumnOrder.lean`:

```lean
theorem copy_place {B : Base} (O : B.Ok) (c : B.K) :
    (∀ y, B.ξ y (.inr c) = (B.pl (.inr c) : ℝ) + B.v y (B.cn c) ∧ ⌊B.ξ y (.inr c)⌋ = (B.pl (.inr c) : ℤ)) ∧ 24 ≤ (B.pl (.inr c) : ℤ) - B.P (B.cn c)
theorem column_order {B : Base} (O : B.Ok) (y y' : B.Y) (τ τ' : ℕ ⊕ B.L) :
    (cv (B.ξ y) τ < cv (B.ξ y) τ' ↔ cv (B.ξ y') τ < cv (B.ξ y') τ') ∧ (cv (B.ξ y) τ = cv (B.ξ y) τ' ↔ τ = τ')
```

In `PlacesOfColumns.lean`:

```lean
theorem place_below {B : Base} (O : B.Ok) (y : B.Y) (a : B.L) : (B.pl a : ℝ) < B.ξ y a ∧ B.ξ y a < B.pl a + 1 ∧ ⌊B.ξ y a⌋ = (B.pl a : ℤ) ∧ ∀ n : ℤ, B.ξ y a ≠ n
theorem columns_and_copies {B : Base} (O : B.Ok) :
    -- the integer below a column that is not an integer is its place
    (∀ y a, ⌊B.ξ y a⌋ = (B.pl a : ℤ) ∧ ∀ n : ℤ, B.ξ y a ≠ n) ∧
    -- the home columns P_i + x_i and P_i + 4 + x_i, with the places P_i and P_i + 4
    (∀ y i, B.ξ y (.inl (i, 0)) = B.P i + B.v y i ∧ B.ξ y (.inl (i, 1)) = B.P i + 4 + B.v y i ∧ ⌊B.ξ y (.inl (i, 0))⌋ = (B.P i : ℤ) ∧ ⌊B.ξ y (.inl (i, 1))⌋ = (B.P i : ℤ) + 4) ∧
    -- each column of the last three kinds is p + x_i with its place p and a fixed name x_i, and p - P_i ≥ 24
    (∀ c : B.K, (∀ y, B.ξ y (.inr c) = (B.pl (.inr c) : ℝ) + B.v y (B.cn c)) ∧ 24 ≤ (B.pl (.inr c) : ℤ) - B.P (B.cn c)) ∧
    -- the order of all columns does not depend on y
    ∀ (y y' : B.Y) (τ τ' : ℕ ⊕ B.L), cv (B.ξ y) τ < cv (B.ξ y) τ' ↔ cv (B.ξ y') τ < cv (B.ξ y') τ'
```

Differences and notes:

- Reader: `columns_and_copies` SAME for the copies and the order: the home columns, the copies `p + x_i` with a fixed name, `p - P_i ≥ 24`, and one order of all columns for all `y`. That the order of the numbers `m_a + θ_a(y)` does not depend on `y` is a hypothesis in the paper also.
- Reader: `place_below` WEAKER than the printed text on the places: it says that the integer below each column that is not an integer is its place. Not in it: all places are 3 or 7 modulo 12 and lie in `[15, k_0+H]`. `places`, shown in the entry before this one, has this.
- Reader: `column_order` STRONGER: for the integer columns and all named columns at once; and different names give different columns.
- Reader: `copy_place` SAME for the sentence that `p - P_i ≥ 24`. For the first quoted sentence it is WEAKER: it gives the integer below the copies only. The home columns `P_i + x_i` and `P_i + 4 + x_i` are in `columns_and_copies`.
- `B` has the data of the base host and `O : B.Ok` the printed assumptions on them. The names `Sum.inr c` are the copies, and `B.cn c` is the name `x_i` of the copy `c`.
- Reader, against the printed text: `place_below` WEAKER: not that all places are 3 or 7 modulo 12 and lie in [15, k_0+H]. `Base.places` has the rest. `copy_place` WEAKER: the integer below a column for the copies only, not for the home columns. `columns_and_copies` has the rest.

## Appendix A, the table of caps with integer zeros

What the paper has there is a table; in our words:

> The table gives for each of the caps $\mathsf D,\mathsf D',\mathsf X,\mathsf X',\mathsf L_1,\mathsf L_2,\mathsf L_3$ the value at the cell $(x,z)$ and the zeros at integer cells.

Status: proved. Lean: `MarkedFacets.Remarks.cap_zeros`.

In `ExampleSentences.lean`:

```lean
theorem cap_zeros (i j a b : ℤ) :
    ((1 / 2 : ℝ) * ((i + a : ℝ) - i) * ((i + a : ℝ) - i - 1) + ((j + b : ℝ) - j) ^ 2 - 1 = 0 ↔ (a, b) ∈ ({(0, 1), (0, -1), (1, 1), (1, -1), (-1, 0), (2, 0)} : Finset (ℤ × ℤ))) ∧
    (((i + a : ℝ) - i) ^ 2 - 1 + (1 / 2 : ℝ) * ((j + b : ℝ) - j) * ((j + b : ℝ) - j - 1) = 0 ↔ (a, b) ∈ ({(1, 0), (-1, 0), (1, 1), (-1, 1), (0, -1), (0, 2)} : Finset (ℤ × ℤ))) ∧
    ((1 / 3 : ℝ) * (((i + a : ℝ) - i) ^ 2 - 1) + ((j + b : ℝ) - j) ^ 2 - 1 = 0 ↔ (a, b) ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0)} : Finset (ℤ × ℤ))) ∧
    (((i + a : ℝ) - i) ^ 2 - 1 + (1 / 3 : ℝ) * (((j + b : ℝ) - j) ^ 2 - 1) = 0 ↔ (a, b) ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1), (0, 2), (0, -2)} : Finset (ℤ × ℤ))) ∧
    (15 * ((i + a : ℝ) - i) ^ 2 + ((j + b : ℝ) - j) ^ 2 - 64 = 0 ↔ (a, b) ∈ ({(0, 8), (0, -8), (1, 7), (1, -7), (-1, 7), (-1, -7), (2, 2), (2, -2), (-2, 2), (-2, -2)} : Finset (ℤ × ℤ))) ∧
    (15 * ((i + a : ℝ) - i) ^ 2 + 4 * ((j + b : ℝ) - j) ^ 2 - 256 = 0 ↔ (a, b) ∈ ({(0, 8), (0, -8), (2, 7), (2, -7), (-2, 7), (-2, -7), (4, 2), (4, -2), (-4, 2), (-4, -2)} : Finset (ℤ × ℤ))) ∧
    (((i + a : ℝ) - i) ^ 2 + 15 * ((j + b : ℝ) - j) ^ 2 - 64 = 0 ↔ (a, b) ∈ ({(8, 0), (-8, 0), (7, 1), (7, -1), (-7, 1), (-7, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)} : Finset (ℤ × ℤ)))
```

Differences and notes:

- The printed text above is a description of the table, not a quotation. All seven rows are in the statement: the integer zeros are exactly the printed ones.

## Appendix A.3, the hole and the rim of the cap E

Printed text:

> For a column $\xi$ between its neighbours $\xi^-<\xi<\xi^+$ let
>
> $$\mathsf E(\xi,j)=\frac{(x-\xi^-)(x-\xi^+)}{(\xi-\xi^-)(\xi^+-\xi)}+\tfrac12(z-j)(z-j-1).$$
>
> For $1\le j\le M-2$ its hole is $\{(\xi,j),(\xi,j+1)\}$ and its rim is $\{(\xi^\pm,j),(\xi^\pm,j+1),(\xi,j-1),(\xi,j+2)\}$.

Status: proved. Lean: `MarkedFacets.Remarks.capE_is_cap`, `MarkedFacets.Remarks.capE_hole_rim`.

In `RimOfTheCapE.lean`:

```lean
noncomputable def capE (ξm ξ ξp j x z : ℝ) : ℝ := (x - ξm) * (x - ξp) / ((ξ - ξm) * (ξp - ξ)) + (z - j) * (z - j - 1) / 2
theorem capE_is_cap {ξm ξ ξp : ℝ} (h : ξm < ξ) (h' : ξ < ξp) (j : ℝ) :
    ∃ a b c e f : ℝ, 0 < c ∧ 0 < f ∧ ∀ x z, capE ξm ξ ξp j x z = a + b * x + c * x ^ 2 + e * z + f * z ^ 2
theorem capE_hole_rim {l M : ℕ} {c : ℕ → ℝ} (hc : ∀ s s', s < s' → s' ≤ l → c s < c s') {t : ℕ} (ht : 1 ≤ t) (tl : t + 1 ≤ l) {j : ℕ} (hj : 1 ≤ j) (jM : j + 2 ≤ M) :
    (∀ s ≤ l, ∀ i ≤ M, capE (c (t - 1)) (c t) (c (t + 1)) j (c s) i < 0 ↔ s = t ∧ (i = j ∨ i = j + 1)) ∧
    (∀ s ≤ l, ∀ i ≤ M, capE (c (t - 1)) (c t) (c (t + 1)) j (c s) i = 0 ↔
      ((s = t - 1 ∨ s = t + 1) ∧ (i = j ∨ i = j + 1)) ∨ (s = t ∧ (i = j - 1 ∨ i = j + 2))) ∧
    t - 1 ≤ l ∧ j - 1 ≤ M
```

Differences and notes:

- Reader: `capE_hole_rim` SAME. `capE_is_cap` SAME.
- The columns are the numbers `c 0 < … < c l`, the column `ξ` is `c t`, and the rows are the integers `0, …, M`.

## Appendix A, the table of square caps

What the paper has there is a table; in our words:

> The table gives for each integer $i$ from $-1$ to $16$ the number $h(i)$ and an interval for $\mathsf e(i)$.

Status: proved. Lean: `MarkedFacets.Remarks.square_table`.

In `ExampleSentences.lean`:

```lean
def tableH : ℤ → ℕ := fun i => match i with
  | -1 => 4 | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 8 | 5 => 8 | 6 => 9 | 7 => 9 | 8 => 9 | 9 => 9 | 10 => 8 | 11 => 8 | 12 => 7 | 13 => 7 | 14 => 6 | 15 => 5 | 16 => 3 | _ => 0
def tableE : ℤ → ℤ × ℤ := fun i => match i with
  | -1 => (125, 127) | 1 => (357, 359) | 2 => (449, 451) | 3 => (525, 527) | 4 => (584, 587) | 5 => (628, 631) | 6 => (655, 659) | 7 => (666, 670) | 8 => (661, 666) | 9 => (641, 645)
  | 10 => (604, 608) | 11 => (551, 555) | 12 => (481, 486) | 13 => (396, 401) | 14 => (295, 299) | 15 => (177, 182) | 16 => (43, 49) | _ => (0, 0)
theorem square_table {ϖ χ : ℝ} (h1 : 1.2392 < ϖ) (h2 : ϖ < 1.2434) (h3 : |χ - 5 / 12| < 14 / 1000) :
    (25 + ((0 : ℤ) : ℝ) * (14 + χ - (0 : ℤ)) / ϖ = 25) ∧
    (∀ i ∈ Finset.Icc (-1 : ℤ) 16, i ≠ 0 → ((tableE i).1 : ℝ) / 10 < 25 + (i : ℝ) * (14 + χ - i) / ϖ ∧ 25 + (i : ℝ) * (14 + χ - i) / ϖ < ((tableE i).2 : ℝ) / 10) ∧
    (∀ i ∈ Finset.Icc (-1 : ℤ) 16, ∀ r : ℤ, (i : ℝ) * (i - 14 - χ) + ϖ * ((r : ℝ) ^ 2 - 25) < 0 ↔ |r| < tableH i) ∧
    ∀ i : ℤ, i ≤ -2 ∨ 17 ≤ i → 25 + (i : ℝ) * (14 + χ - i) / ϖ < 0
```

Differences and notes:

- The printed text above is a description of the table, not a quotation. All 18 rows are in the statement, and also that `e(i) < 0` outside. The bounds of `ϖ` and `χ` are hypotheses, as in the text above the table.

## Appendix A.5, the coordinates for stars

Printed text:

> Let $(h^0;p^1)$, $p^1_i=p^0_i+c_i(p^0)h^0$, be the star in Theorem 4.2, with $D=d-1=r+3$. Choose a vector $u_0\in E$ with rational coordinates, $h^0(u_0)<0$ and $p^1_i(u_0)>0$, and a rational hyperplane $E_0$ of $E$ with $u_0\notin E_0$. By the definition of a star some vector satisfies these inequalities, and they are strict, so a rational one does too. For $h$ near $h^0$, scaled by $h(u_0)=-1$, the map $e\mapsto e+h(e)u_0$ takes $E_0$ to $\ker h$. On $E_0$ we take rational linear coordinates $(c,f)$, $f\in\mathbb R^{r+3}$, such that for $h^0$ the cone $\Phi$ lies in $c>0$ apart from its apex and contains the point $c=1,f=0$ in its interior. Let $e\in E_0$ be the point with the coordinates $(c,f)$. Then $B_h(c,f,t)=e+h(e)u_0+tu_0$ is a linear bijection $\mathbb R\times\mathbb R^{r+3}\times\mathbb R\to E$ that depends regularly on $h$, and for a star $(h;p)$ near $(h^0;p^1)$, with a suitable positive factor at each $p_i$,
>
> $$h\circ B_h=-t,\qquad p_i\circ B_h=c+m^i\!\cdot f+s_i^\circ t,\qquad m^i\in\mathbb R^{r+3},\ s_i^\circ>0 .\qquad (A.8)$$
>
> After a rational linear change of $f$ we have $m^i_1\ne0$ for all $i$. So the star is given by $h$ and $\lambda=(m^i,s^\circ_i)_{i\in I}$, up to positive factors, and $\lambda$ is a regular function of the coefficients. Let $\lambda^1$ belong to $(h^0;p^1)$. If we add a multiple of $h$ to $p_i$, only $s_i^\circ$ changes.

Status: proved. Lean: `MarkedFacets.Marked.star_coordinates_near`, `MarkedFacets.Marked.star_map`, `MarkedFacets.Marked.multiple_of_h`, `MarkedFacets.Marked.star_coordinates_whole`, `MarkedFacets.Marked.add_multiple`, `MarkedFacets.Marked.Bh_regular`, `MarkedFacets.Marked.lambda_regular`, `MarkedFacets.Marked.star_coordinates_regular`.

In `StarCoordinates.lean`:

```lean
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem star_map (hE : finrank ℝ E = r + 5) (ι : ℝ × FV r →ₗ[ℝ] E) (hι : Function.Injective ι) (u0 : E) (h : E →L[ℝ] ℝ) (hu : h u0 = -1) (ou : u0 ∉ LinearMap.range ι) :
    ∃ B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] E, (∀ v, B v = ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 + v.2.2 • u0) ∧ (∀ v, h (B v) = -v.2.2) ∧ ∀ e : ℝ × FV r, h (ι e + h (ι e) • u0) = 0
```

In `StarCoordinatesRational.lean`:

```lean
variable {r : ℕ} {I : Type} [Fintype I]
abbrev Sp (r : ℕ) : Type := Fin (r + 5) → ℝ
abbrev Col (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin r
def iot (g : Col r → Sp r) (e : ℝ × FV r) : Sp r := e.1 • g (.inl 0) + ∑ k, e.2.1 k • g (.inr (.inl k)) + ∑ j, e.2.2 j • g (.inr (.inr j))
noncomputable def Bh (h : Sp r →L[ℝ] ℝ) (g : Col r → Sp r) (v : ℝ × FV r × ℝ) : Sp r :=
  iot g (v.1, v.2.1) + (h (iot g (v.1, v.2.1)) / -h (g (.inl 1))) • g (.inl 1) + v.2.2 • g (.inl 1)
theorem star_coordinates_near {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1), x.1 (g (.inl 1)) < 0 ∧ (∀ i, 0 < x.2 i (g (.inl 1))) ∧ g (.inl 1) ∉ Set.range (iot g) ∧
        ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ), (∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
          (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ (∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
          (∀ y, y ≠ 0 → x.1 y = 0 → (∀ i, 0 ≤ x.2 i y) → 0 < (B.symm y).1) ∧ x.1 (B (1, 0, 0)) = 0 ∧ ∀ i, 0 < x.2 i (B (1, 0, 0))
```

In `WindowSentences.lean`:

```lean
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem multiple_of_h {B : E ≃ₗ[ℝ] ℝ × FV r × ℝ} {h : E →L[ℝ] ℝ} (hB : ∀ v, h (B.symm v) = -v.2.2) (p : E →L[ℝ] ℝ) (hp : 0 < p (B.symm (1, 0, 0))) (k : ℝ) :
    (∀ v, p (B.symm v) = p (B.symm (1, 0, 0)) * (v.1 + dt (par B p).1 v.2.1 + (par B p).2 * v.2.2)) ∧
      (p + k • h) (B.symm (1, 0, 0)) = p (B.symm (1, 0, 0)) ∧ (par B (p + k • h)).1 = (par B p).1 ∧ (par B (p + k • h)).2 = (par B p).2 - k / p (B.symm (1, 0, 0))
```

In `StarCoordinatesRegular.lean`:

```lean
variable {r : ℕ} {I : Type}
def bas : Col r → ℝ × FV r × ℝ :=
  Sum.elim ![(1, 0, 0), (0, 0, 1)] (Sum.elim (fun k => (0, (Pi.single k 1, 0), 0)) fun j => (0, (0, Pi.single j 1), 0))
def coef (h : Sp r →L[ℝ] ℝ) : Fin (r + 5) → ℝ := fun k => h (Pi.single k 1)
def coefs (h : Sp r →L[ℝ] ℝ) (p : I → Sp r →L[ℝ] ℝ) : Fin (r + 5) ⊕ I × Fin (r + 5) → ℝ :=
  Sum.elim (coef h) fun ik => p ik.1 (Pi.single ik.2 1)
theorem Bh_regular (q : Col r → Fin (r + 5) → ℚ) (g : Col r → Sp r) (hg : g = fun c i => (q c i : ℝ)) :
    ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ), ∀ h : Sp r →L[ℝ] ℝ,
      aeval (coef h) Q = -h (g (.inl 1)) ∧ (aeval (coef h) Q ≠ 0 → ∀ c j, Bh h g (bas c) j = aeval (coef h) (P c j) / aeval (coef h) Q)
theorem lambda_regular (q : Col r → Fin (r + 5) → ℚ) (g : Col r → Sp r) (hg : g = fun c i => (q c i : ℝ)) :
    ∃ N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ,
      ∀ (h : Sp r →L[ℝ] ℝ) (p : I → Sp r →L[ℝ] ℝ) (B : ℝ × FV r × ℝ → Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ),
        h (g (.inl 1)) ≠ 0 → (∀ v, B v = Bh h g v) → (∀ i v, p i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) → (∀ i, a i ≠ 0) →
          ∀ i, aeval (coefs h p) (N i (.inl 0)) ≠ 0 ∧
            (∀ k, (m i).1 k = aeval (coefs h p) (N i (.inr (.inl k))) / aeval (coefs h p) (N i (.inl 0))) ∧
            (∀ j, (m i).2 j = aeval (coefs h p) (N i (.inr (.inr j))) / aeval (coefs h p) (N i (.inl 0))) ∧
            s i = aeval (coefs h p) (N i (.inl 1)) / aeval (coefs h p) (N i (.inl 0))
theorem star_coordinates_regular [Fintype I] {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ) (N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ),
        ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1), x.1 (g (.inl 1)) < 0 ∧
          aeval (coef x.1) Q = -x.1 (g (.inl 1)) ∧ aeval (coef x.1) Q ≠ 0 ∧ (∀ c j, Bh x.1 g (bas c) j = aeval (coef x.1) (P c j) / aeval (coef x.1) Q) ∧
          ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ), (∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
            (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ (∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
            ∀ i, aeval (coefs x.1 x.2) (N i (.inl 0)) ≠ 0 ∧
              (∀ k, (m i).1 k = aeval (coefs x.1 x.2) (N i (.inr (.inl k))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              (∀ j, (m i).2 j = aeval (coefs x.1 x.2) (N i (.inr (.inr j))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              s i = aeval (coefs x.1 x.2) (N i (.inl 1)) / aeval (coefs x.1 x.2) (N i (.inl 0))
```

In `StarCoordinatesWhole.lean`:

```lean
variable {r : ℕ} {I : Type}
theorem add_multiple {h p : Sp r →L[ℝ] ℝ} {B : ℝ × FV r × ℝ → Sp r} {e a s : ℝ} {m : FV r} (hB : ∀ v, h (B v) = -v.2.2 * e) (a0 : a ≠ 0)
    (hp : ∀ v, p (B v) = a * (v.1 + dt m v.2.1 + s * v.2.2)) (k : ℝ) :
    (∀ v, (p + k • h) (B v) = a * (v.1 + dt m v.2.1 + (s - k * e / a) * v.2.2)) ∧
      ∀ (a' : ℝ) (m' : FV r) (s' : ℝ), (∀ v, (p + k • h) (B v) = a' * (v.1 + dt m' v.2.1 + s' * v.2.2)) → a' = a ∧ m' = m ∧ s' = s - k * e / a
theorem star_coordinates_whole [Fintype I] {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ) (N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ),
        ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1),
          (x.1 (g (.inl 1)) < 0 ∧ (∀ i, 0 < x.2 i (g (.inl 1))) ∧ g (.inl 1) ∉ Set.range (iot g)) ∧
          (aeval (coef x.1) Q = -x.1 (g (.inl 1)) ∧ aeval (coef x.1) Q ≠ 0 ∧ ∀ c j, Bh x.1 g (bas c) j = aeval (coef x.1) (P c j) / aeval (coef x.1) Q) ∧
          ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ),
            ((∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
              (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ ∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
            ((∀ y, y ≠ 0 → x.1 y = 0 → (∀ i, 0 ≤ x.2 i y) → 0 < (B.symm y).1) ∧
              ∃ k1 : B (1, 0, 0) ∈ LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ), (⟨B (1, 0, 0), k1⟩ : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ)) ∈ interior {y : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ) | ∀ i, 0 ≤ x.2 i (y : Sp r)}) ∧
            (∀ i, aeval (coefs x.1 x.2) (N i (.inl 0)) ≠ 0 ∧
              (∀ k, (m i).1 k = aeval (coefs x.1 x.2) (N i (.inr (.inl k))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              (∀ j, (m i).2 j = aeval (coefs x.1 x.2) (N i (.inr (.inr j))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              s i = aeval (coefs x.1 x.2) (N i (.inl 1)) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
            ∀ (k : I → ℝ) (i : I), (∀ v, (x.2 i + k i • x.1) (B v) = a i * (v.1 + dt (m i) v.2.1 + (s i + k i * x.1 (g (.inl 1)) / a i) * v.2.2)) ∧
              ∀ (a' : ℝ) (m' : FV r) (s' : ℝ), (∀ v, (x.2 i + k i • x.1) (B v) = a' * (v.1 + dt m' v.2.1 + s' * v.2.2)) →
                a' = a i ∧ m' = m i ∧ s' = s i + k i * x.1 (g (.inl 1)) / a i
```

Differences and notes:

- Reader: `star_coordinates_near` SAME: rational `u_0`, `E_0` and coordinates, the map `B_h`, both formulas, `s_i° > 0`, `m^i_1 ≠ 0`, and the conditions on the cone `Φ`, for all lists of forms near the given star. `star_map` SAME for the sentence on `B_h`.
- Reader: `multiple_of_h` STRONGER: `m` and the positive factor stay, only `s` changes, and the change is given.
- Reader: `star_coordinates_whole` STRONGER: every clause of the passage in one theorem, also that `B_h` depends regularly on `h` and that `λ` is a regular function of the coefficients. `Bh_regular` and `lambda_regular` SAME, each for its sentence. `add_multiple` SAME for the last sentence. `star_coordinates_regular` WEAKER: it has all but the last sentence; `star_coordinates_whole` has it.
- "Regular" is a quotient of two polynomials with rational coefficients with a denominator that is not 0. For `B_h` this is stated for the matrix entries in the basis `bas` and the standard basis.
- `E` is `ℝ^(r+5)` in `star_coordinates_near`, `FV r` is `ℝ^(r+3)`, and `dt m f` is `m · f`. The columns `g` are the rational vectors: `g (inl 1)` is `u_0`, and the others are the coordinate vectors of `E_0`. The numbers `a i` are the positive factors. `par B p` is the pair `(m, s)` of `p`.

## Appendix A.5, the map $\Lambda$

Printed text:

> Let $q_0=(0,1,0,1;\frac12,\dots,\frac12)\in\mathbb R^d$, $w_0=\frac12(X+Z-2)$ and $\mathcal P^0=\{w\in\mathcal P_r:w(q_0)=0\}$. For small $\varkappa,\delta>0$ and a large number $K_0$, all rational, let $\Lambda\colon\mathbb R\times\mathbb R^{r+3}\times\mathbb R\to\mathcal P_r$ be the linear bijection with
>
> $$\begin{gathered} \Lambda(c,f,0)=c\,w_0+\delta\Bigl(f_1x+\frac{f_2}\varkappa\cdot\frac{X-Z}2+\frac{f_3}\varkappa z+\sum_{j=1}^r\frac{f_{3+j}}\varkappa\bigl(s_j-\tfrac12\bigr)\Bigr),\\ \Lambda(0,0,1)=1-K_0w_0 . \end{gathered}$$
>
> So $\operatorname{ev}_{q_0}\circ\Lambda=t=-h\circ B_h$.

Status: proved. Lean: `MarkedFacets.Marked.lambda_bijective`, `MarkedFacets.Marked.star_map`.

In `WindowSentences.lean`:

```lean
variable {r : ℕ}
noncomputable def Lam (ka δ K0 : ℝ) : ℝ × FV r × ℝ →ₗ[ℝ] FF r where
  toFun v := Lam0 ka δ v.1 v.2.1 + v.2.2 • (one1 - K0 • w0)
  map_add' v w := by
    have e : Lam0 ka δ (v.1 + w.1) (v.2.1 + w.2.1) = Lam0 ka δ v.1 v.2.1 + Lam0 ka δ w.1 w.2.1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> simp [Lam0, w0, add_div, Finset.sum_add_distrib] <;> ring
      · simp [Lam0, w0]; ring
    show Lam0 ka δ (v.1 + w.1) (v.2.1 + w.2.1) + (v.2.2 + w.2.2) • _ = _
    rw [e, add_smul]; abel
  map_smul' c v := by
    have e : Lam0 ka δ (c * v.1) (c • v.2.1) = c • Lam0 ka δ v.1 v.2.1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> simp [Lam0, w0, mul_div_assoc, ← Finset.mul_sum] <;> ring
      · simp [Lam0, w0]; ring
    show Lam0 ka δ (c * v.1) (c • v.2.1) + (c * v.2.2) • _ = _
    rw [e, mul_smul, ← smul_add]; rfl
theorem lambda_bijective {ka δ : ℝ} (hk : ka ≠ 0) (hd : δ ≠ 0) (K0 : ℝ) :
    Function.Bijective (Lam (r := r) ka δ K0) ∧
      (∀ (c : ℝ) (f : FV r) (x X z Z : ℝ) (s : Fin r → ℝ), ev x X z Z s (Lam ka δ K0 (c, f, 0)) =
        c * ((X + Z - 2) / 2) + δ * (f.1 0 * x + f.1 1 / ka * ((X - Z) / 2) + f.1 2 / ka * z + ∑ j, f.2 j / ka * (s j - 1 / 2))) ∧
      (∀ (x X z Z : ℝ) (s : Fin r → ℝ), ev x X z Z s (Lam ka δ K0 (0, 0, 1)) = 1 - K0 * ((X + Z - 2) / 2)) ∧
      ∀ v : ℝ × FV r × ℝ, ev 0 1 0 1 (fun _ => 1 / 2) (Lam ka δ K0 v) = v.2.2
```

Differences and notes:

- Reader: `lambda_bijective` STRONGER: for all `ϰ, δ ≠ 0` and each `K_0`. It has the two formulas, the bijection and the value `t` at `q_0`. That `h ∘ B_h = -t` is a clause of `star_map`, in the entry before.
- An element of `FF r` is a function of the window, given by its coefficients, and `ev x X z Z s` is its value at a point. `Lam0` is shown in the next entry.

## Appendix A.5, the values at $q_0$ and $r_i$

Printed text:

> So $\operatorname{ev}_{q_0}\circ\Lambda=t=-h\circ B_h$. [...] So for each $i$ there is one direction $d_i$ such that the derivative of $\Lambda(c,f,0)$ along $d_i$ is $c+m^i\cdot f$. [...] Put $t_i=1/(K_0+s_i^\circ)$ and $r_i=q_0+t_id_i$. Then
>
> $$\operatorname{ev}_{r_i}\circ\Lambda=t_i\,(p_i\circ B_h) . \qquad (A.9)$$
>
> On $t=0$ this is clear. At $(0,0,1)$ the left side is $1-K_0w_0(r_i)=1-K_0t_i=t_is_i^\circ$.
>
> So $g_i(r_i)=0$. [...]

Status: proved. Lean: `PaperM.ev_w0`, `PaperM.evq_w0`, `PaperM.ray_Lam0`, `PaperM.evq_Lam0`, `PaperM.Lam0_sur`, `PaperM.gi_start`, `PaperM.st_start`.

In `Library/MarkedFacetSteps/WindowPlace.lean`:

```lean
variable {r : ℕ}
noncomputable def w0 : FF r := (![-1, 0, 1 / 2, 0, 1 / 2], 0)
noncomputable def evq : FF r →ₗ[ℝ] ℝ := ev 0 1 0 1 fun _ => 1 / 2
noncomputable def ray (ka δ : ℝ) (m : FV r) (τ : ℝ) : FF r →ₗ[ℝ] ℝ :=
  ev (τ * (m.1 0 / δ)) (1 + τ * (1 + ka * m.1 1 / δ)) (τ * (ka * m.1 2 / δ)) (1 + τ * (1 - ka * m.1 1 / δ)) fun j => 1 / 2 + τ * (ka * m.2 j / δ)
noncomputable def Lam0 (ka δ : ℝ) (c : ℝ) (f : FV r) : FF r :=
  c • w0 + δ • (![-(∑ j, f.2 j / ka) / 2, f.1 0, f.1 1 / ka / 2, f.1 2 / ka, -(f.1 1 / ka / 2)], fun j => f.2 j / ka)
theorem ev_w0 (x X z Z : ℝ) (s : Fin r → ℝ) : ev x X z Z s w0 = (X + Z - 2) / 2
theorem evq_w0 : evq (r := r) w0 = 0
theorem ray_Lam0 {ka δ : ℝ} (hk : ka ≠ 0) (hd : δ ≠ 0) (m : FV r) (τ c : ℝ) (f : FV r) : ray ka δ m τ (Lam0 ka δ c f) = τ * (c + dt m f)
theorem evq_Lam0 {ka δ : ℝ} (c : ℝ) (f : FV r) : evq (Lam0 ka δ c f) = 0
theorem Lam0_sur {ka δ : ℝ} (hk : ka ≠ 0) (hd : δ ≠ 0) {w : FF r} (h : evq w = 0) : ∃ c f, w = Lam0 ka δ c f
variable {I V : Type} [Fintype V]
theorem gi_start {ka δ K0 γ : ℝ} (hk : ka ≠ 0) (hd : δ ≠ 0) {inc : V → I → Prop} {m : I → FV r} {f : V → FV r} (P : StarPoly m f inc) {s : I → ℝ} (hs : ∀ i, K0 + s i ≠ 0) (i : I) :
    gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i) = mean inc (wv ka δ f) i + γ • (one1 - (K0 + s i) • w0)
```

In `Library/MarkedFacetSteps/WindowStart.lean`:

```lean
variable {r : ℕ} {I V : Type} [Fintype V]
theorem st_start [Finite I] {m : I → FV r} {s : I → ℝ} {f : V → FV r} {inc : V → I → Prop} (P : StarPoly m f inc) (hm : ∀ i, (m i).1 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ka δ K0 γ : ℚ, 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ StartOK ε ka δ K0 γ inc m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ inc f fun i => (m i, s i)))
```

Differences and notes:

- Reader: `ev_w0` SAME. `evq_w0` SAME. `ray_Lam0` STRONGER: for all `ka, δ ≠ 0`. `evq_Lam0` STRONGER: for all real `ka, δ`. `Lam0_sur` WEAKER: each element of the space is some `Λ(c,f,0)`; that `c` and `f` are unique is not in it. `gi_start` STRONGER: no condition on signs. `st_start` SAME.
- `evq` is the value at `q_0`, `ray ka δ m τ` is the value at `q_0 + τ d_i`, and `Lam0 ka δ c f` is `Λ(c,f,0)`. The two printed equations follow from the theorems by linearity; this last step is not a theorem of its own.
- `gi_start` gives the start value of `g_i`, and `st_start` is Step A.l (`MarkedFacets.st_start_star`) in the coordinates of this section.
- Reader, against the printed text: `Lam0_sur` WEAKER: not that c and f are unique. `lambda_bijective` has the rest.

## Appendix A.5, the pins determine an element

Printed text:

> An element of $\mathcal P_r$ that is $0$ at the $d$ pins of $\mathsf b$ is a multiple of $\mathsf b$, because the pins are affinely independent points of the hyperplane $\mathsf b=0$.

Status: proved. Lean: `MarkedFacets.Marked.pins_determine`.

In `WindowSentences.lean`:

```lean
variable {r : ℕ}
theorem pins_determine {ι : Type} [Fintype ι] (card : Fintype.card ι = r + 4) {y : ι → ℝ × ℝ × (Fin r → ℝ)} (Z : ι → ℝ) (li : LinearIndependent ℝ fun j => pvec (y j))
    {b w : FF r} (b0 : b ≠ 0) (hb : ∀ j, ev (y j).1 ((y j).1 ^ 2) (y j).2.1 (Z j) (y j).2.2 b = 0) (hw : ∀ j, ev (y j).1 ((y j).1 ^ 2) (y j).2.1 (Z j) (y j).2.2 w = 0) : ∃ c : ℝ, w = c • b
```

Differences and notes:

- Reader: `pins_determine` STRONGER: for each function `b ≠ 0` and all heights `Z_j`.
- The pins are `d = r + 4` points with `X = x^2` and with independent vectors `pvec = (1, x_0, x_0^2, z_0, s_0)`, as the text chooses them.

## Appendix A.5, the conditions (W1) to (W4)

Printed text:

> (W1) $q_0$, all $r_i$ and all pins are interior points of $B_1$ in the coordinates $(z,Z)$, and $q_0$ and all $r_i$ are interior points of $A_K$. Their coordinates $s_j$ are in $(0,1)$.
>
> (W2) At $q_0$ and at all $r_i$ all $Y$ are positive. At a pin all $Y$ of the other pins and all other elements of $\mathcal B$ are positive.
>
> (W3) At a rim cell of $Y$ all elements of $\mathcal B$ and all other steep caps are positive.
>
> (W4) If a steep cap of a pin is $\le0$ at a point with $X\ge x^2$, $Z\ge z^2$ and $s\in[0,1]^r$, then $|x-x_0|<\frac1{n_*}$ and $X<H_0^2$ there.

Status: proved. Lean: `MarkedFacets.Remarks.window_conditions`.

In `WindowConditions.lean`:

```lean
variable {r : ℕ} {I V J : Type}
noncomputable def rimCell (D : LD r (V ⊕ I) J) (Z : J → ℝ) (j : J) (i : Fin (r + 2)) (k : Option (RP r)) : FF r →ₗ[ℝ] ℝ := rc D.R D.K (D.x0 j) (plc k) (D.rn j i (Z j) k)
structure RimAndBox (D : LD r (V ⊕ I) J) (b : V ⊕ I → FF r) : Prop where
  /-- (W3), first half: at each rim cell all elements of the list `b` are positive. -/
  w3b : ∀ j i k a, 0 < rimCell D (D.ht b) j i k (b a)
  /-- (W3), second half: at each rim cell of one steep cap all other steep caps are positive. -/
  w3y : ∀ j i k j' i', (j', i') ≠ (j, i) → 0 < rimCell D (D.ht b) j i k (D.core (D.ht b) (.inr (.inr (.inr (j', i')))))
  /-- (W4): where a steep cap of a pin is `≤ 0`, in the region `X ≥ x²`, `Z ≥ z²`, `s ∈ [0,1]^r`, both bounds hold. -/
  w4 : ∀ j i (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ l, 0 ≤ s l ∧ s l ≤ 1) → ev x X z Z s (D.core (D.ht b) (.inr (.inr (.inr (j, i))))) ≤ 0 → |x - D.x0 j| < 1 / D.n ∧ X < (D.H0 : ℝ) ^ 2
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}
theorem window_conditions [Fintype V] [Fintype I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N)
    {h0 : E →L[ℝ] ℝ} {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p)
    (S : IsStar (h0 : E →ₗ[ℝ] ℝ) fun i => ((p0 i + c p0 i • h0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (hB : Frame B h0 fun i => p0 i + c p0 i • h0)
    {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (lamt B c p0 i).1) F) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ (onf (fun i => (lamt B c p0 i).1) (F fun i => (lamt B c p0 i).1)) (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          RimAndBox D (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2))
```

Differences and notes:

- Reader: `window_conditions` SAME. It speaks of the parameters that come from p with a correction; for all parameters near the start values take the correction constant.
- (W1) and (W2) are parts of `WinAt`, and (W3) and (W4) are `RimAndBox`. The conditions hold for all large `K` and for all parameters near the start values.

## Appendix A, the window figure

Printed text:

> The window for $d=5$, $r=1$ and a simplex $\Phi$, at the start values [...] (a) The point $q_0$, one $r_i$ for each of the five facets of $\Phi$, and the pins (squares; five are drawn near $x=-1$ and five near $x=1$, of the $50$). [...] Dotted: the strips $|x-x_0|<1/n_*$ of four of the $50$ pins. Each thick line shows the three discs of (c), and its circle the $15$ rim cells. [...] (c) The steep caps of one pin $\pi$, with $\xi=K(x-x_0)$. Each is $\le0$ in one disc, which depends only slightly on the level. A circle stands for five rim cells [...]. (d) The zeros of $Y_2$ near the rim rows, against $\xi$. The rim cells are both zeros in $R_1$ and the larger ones in $R_2,R_3$ for $J=\emptyset$, and the larger one in $R_4$ for $J=\{1\}$.

Status: proved. Lean: `MarkedFacets.Remarks.window_counts`, `MarkedFacets.Remarks.pin_count`, `MarkedFacets.Remarks.simplex_count`, `MarkedFacets.Remarks.rim_cells_differ`, `MarkedFacets.Remarks.cap_disc`, `MarkedFacets.Remarks.drawn_discs`, `MarkedFacets.Remarks.rim_signs`, `MarkedFacets.Remarks.rim_columns`, `MarkedFacets.Remarks.drawn_columns`, `MarkedFacets.Remarks.cap_disc_slightly`, `MarkedFacets.Remarks.drawn_discs_slightly`, `MarkedFacets.Remarks.rim_cells_are_zeros`, `MarkedFacets.Remarks.drawn_curve_ends`.

In `WindowCounts.lean`:

```lean
theorem window_counts :
    (∀ (N I J : Type) [Fintype N] [Fintype I] [Fintype J] (m : I → FV 1) (f : N → FV 1) (inc : N → I → Prop), StarPoly m f inc → Fintype.card I = 5 →
      ∀ b : J → N ⊕ I, (∀ β, Nat.card {π // b π = β} = 5) → Fintype.card J = 50) ∧
    ∀ (ρ : ℝ) (R : RP 1 → ℝ) (z0 Z0 : ℝ) (s0 : Fin 1 → ℝ), RimRows ρ R → PinNear ρ z0 Z0 s0 →
      ∀ᶠ P : Fin 3 → SP 1 in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
        (∀ i, (Set.range (rcell R K x0 z0 Z0 s0 (P i))).ncard = 5) ∧
        (⋃ i, Set.range (rcell R K x0 z0 Z0 s0 (P i))).ncard = 15 ∧
        ∀ e ∈ ⋃ i, Set.range (rcell R K x0 z0 Z0 s0 (P i)), ∃! l, e (Yc K x0 z0 Z0 s0 (P l)) = 0
theorem pin_count {N I J : Type} [Fintype N] [Fintype I] [Fintype J] {d : ℕ} (b : J → N ⊕ I) (h : ∀ β, Nat.card {π // b π = β} = d) :
    Fintype.card J = (Fintype.card N + Fintype.card I) * d
theorem simplex_count {N I : Type} [Fintype N] [Fintype I] {m : I → FV r} {f : N → FV r} {inc : N → I → Prop} (P : StarPoly m f inc) (hI : Fintype.card I = r + 4) :
    Fintype.card N = r + 4
theorem rim_cells_differ {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
      Function.Injective (fun c : Fin (r + 2) × Option (RP r) => rcell R K x0 z0 Z0 s0 (P c.1) c.2) ∧
      ∀ (c : Fin (r + 2) × Option (RP r)) l, rcell R K x0 z0 Z0 s0 (P c.1) c.2 (Yc K x0 z0 Z0 s0 (P l)) = 0 ↔ l = c.1
```

In `WindowDrawn.lean`:

```lean
noncomputable def rimXi (R : RP 1 → ℝ) (z0 Z0 : ℝ) (s0 : Fin 1 → ℝ) (p : SP 1) : Option (RP 1) → ℝ
  | none => rm R z0 Z0 s0 p
  | some k => rt R z0 Z0 s0 p k
theorem cap_disc {r : ℕ} (ρ z0 Z0 : ℝ) (s0 : Fin r → ℝ) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin (r + 2)) (ξ z : ℝ) (s : Fin r → ℝ) :
    ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) =
      (ξ - ρ * ((i : ℝ) + 1)) ^ 2 + (z - z0 - ρ * (((i : ℝ) + 1) ^ 2 - 1) / 2) ^ 2 -
        ((ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2) ^ 2 + Z0 - z0 ^ 2 - ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (s j - s0 j))
theorem drawn_discs (ρ z0 Z0 : ℝ) (s0 : Fin 1 → ℝ) (hρ : 0 < ρ) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) (ξ z : ℝ) (s : Fin 1 → ℝ) :
    (ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
      (ξ / ρ - ![1, 2, 3] i) ^ 2 + ((z - z0) / ρ - ![0, 3 / 2, 4] i) ^ 2 ≤
        (![1, 5 / 2, 5] i : ℝ) ^ 2 + (Z0 - z0 ^ 2 - ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (s j - s0 j)) / ρ ^ 2) ∧
    (![0, 3 / 2, 4] i : ℝ) - ![1, 5 / 2, 5] i = -1
theorem rim_signs {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ)
    (i l : Fin 3) (c : Option (RP 1)) :
    (l = i → rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c (Yc K x0 z0 Z0 s0 (p0 ρ z0 l)) = 0) ∧
    (l ≠ i → 0 < rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c (Yc K x0 z0 Z0 s0 (p0 ρ z0 l)))
theorem rim_columns {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) (h4 : R (.inr 0) < R (.inl 2)) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    let X := fun (i : Fin 3) (c : Option (RP 1)) => rimXi R z0 Z0 s0 (p0 ρ z0 i) c
    (∀ i, X i none < ρ * ((i : ℝ) + 1) ∧ ρ * ((i : ℝ) + 1) < X i (some (.inr 0)) ∧ X i (some (.inr 0)) < X i (some (.inl 2)) ∧
      X i (some (.inl 2)) < X i (some (.inl 1)) ∧ X i (some (.inl 1)) < X i (some (.inl 0))) ∧
    (∀ i l : Fin 3, i < l → ∀ c c', X i c < X l c') ∧
    (∀ K x0 : ℝ, 0 < K → Function.Injective (fun q : Fin 3 × Option (RP 1) => x0 + X q.1 q.2 / K) ∧
      ∀ (i : Fin 3) (c : Option (RP 1)), rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c = rc R K x0 (c.getD (.inl 0)) (X i c))
noncomputable def drawnR : RP 1 → ℝ := Sum.elim ![-1600 + 4 / 1000000, -1600 + 3 / 1000000, -1600 + 2 / 1000000] fun _ => -1600 + 1 / 1000000
theorem drawn_columns :
    let s0 : Fin 1 → ℝ := fun _ => 1 / 2
    let p := p0 (r := 1) 1600 0 2
    let t := fun (R : RP 1 → ℝ) (k : RP 1) => rt R 0 1 s0 p k - 3 * 1600
    RimRows 1600 drawnR ∧ PinNear 1600 0 1 s0 ∧ drawnR (.inr 0) < drawnR (.inl 2) ∧
    |t drawnR (.inl 0) - 1.146298| < 1 / 1000000 ∧ |(rm drawnR 0 1 s0 p - 3 * 1600) - (-1.146298)| < 1 / 1000000 ∧
    |t drawnR (.inl 1) - 1.139298| < 1 / 1000000 ∧ |t drawnR (.inl 2) - 1.132254| < 1 / 1000000 ∧ |t drawnR (.inr 0) - 0.875214| < 1 / 1000000 ∧
    |t (fun _ => -1600) (.inl 0) - 1.118034| < 1 / 1000000 ∧ |t (fun _ => -1600 + 5 / 1000000) (.inl 0) - 1.153256| < 1 / 1000000 ∧
    |t (fun _ => -1600) (.inr 0) - 0.866025| < 1 / 1000000 ∧ |t (fun _ => -1600 + 5 / 1000000) (.inr 0) - 0.911043| < 1 / 1000000
```

In `WindowWords.lean`:

```lean
theorem cap_disc_slightly {r : ℕ} {ρ z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hρ : 100 * ((r : ℝ) + 3) ^ 2 ≤ ρ) (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin (r + 2)) :
    ∃ q : (Fin r → ℝ) → ℝ,
      (∀ s, (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → 0 < q s ∧
        (∀ ξ z : ℝ, ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
          (ξ - ρ * ((i : ℝ) + 1)) ^ 2 + (z - (z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1) / 2)) ^ 2 ≤ q s ^ 2) ∧
        ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2 < q s ∧ q s < ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2 + 3 / (4 * ρ)) ∧
      (∀ s s', (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) → |q s - q s'| ≤ 1 / (4 * ρ)) ∧
      ((i : ℕ) < 2 → ∀ s s', q s = q s')
theorem drawn_discs_slightly {ρ z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hρ : 1600 ≤ ρ) (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) :
    ∃ q : ℝ → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < q s ∧
        (∀ ξ z : ℝ, ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ => s) (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
          (ξ / ρ - ![1, 2, 3] i) ^ 2 + ((z - z0) / ρ - ![0, 3 / 2, 4] i) ^ 2 ≤ q s ^ 2) ∧
        |q s - ![1, 5 / 2, 5] i| < 1 / 1000000 ∧ |((![0, 3 / 2, 4] i : ℝ) - q s) - (-1)| < 1 / 1000000) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, |q s - q s'| < 1 / 1000000
theorem rim_cells_are_zeros {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) :
    let cell := fun z s ξ : ℝ => ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ : Fin 1 => s)
    let Z := fun z s : ℝ => {ξ : ℝ | cell z s ξ (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) = 0}
    ∃ y1 ξ1 y2 ξ2 y3 ξ3 y4 ξ4 : ℝ,
      (Z (R (.inl 0)) 0 = {y1, ξ1} ∧ y1 < ξ1) ∧ (Z (R (.inl 1)) 0 = {y2, ξ2} ∧ y2 < ξ2) ∧ (Z (R (.inl 2)) 0 = {y3, ξ3} ∧ y3 < ξ3) ∧ (Z (R (.inr 0)) 1 = {y4, ξ4} ∧ y4 < ξ4) ∧
      (y1 = rm R z0 Z0 s0 (p0 ρ z0 i) ∧ ξ1 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 0) ∧ ξ2 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 1) ∧ ξ3 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 2) ∧ ξ4 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inr 0)) ∧
      Set.range (rcell R K x0 z0 Z0 s0 (p0 ρ z0 i)) = {cell (R (.inl 0)) 0 y1, cell (R (.inl 0)) 0 ξ1, cell (R (.inl 1)) 0 ξ2, cell (R (.inl 2)) 0 ξ3, cell (R (.inr 0)) 1 ξ4}
theorem drawn_curve_ends {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) :
    let Z := fun z s : ℝ => {ξ : ℝ | ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ : Fin 1 => s) (Yc K x0 0 1 (fun _ => 1 / 2) (p0 1600 0 2)) = 0}
    (∃ l r : ℝ, Z (-1600) 0 = {l, r} ∧ |(l - 3 * 1600) - (-1.118034)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 1.118034| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600 + 5 / 1000000) 0 = {l, r} ∧ |(l - 3 * 1600) - (-1.153256)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 1.153256| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600) 1 = {l, r} ∧ |(l - 3 * 1600) - (-0.866025)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 0.866025| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600 + 5 / 1000000) 1 = {l, r} ∧ |(l - 3 * 1600) - (-0.911043)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 0.911043| < 1 / 1000000)
```

Differences and notes:

- `window_counts` has both numbers. That each element has five pins is a hypothesis, because it is a choice in the text. `pin_count`, `simplex_count` and `rim_cells_differ` are the general forms, for every `r`.
- (c): `cap_disc_slightly` and `drawn_discs_slightly` (one disc with a positive radius that the level changes by at most `1/(4ρ)`, and the centres and radii of the drawing), with the steps `cap_disc` and `drawn_discs`. (d): `rim_cells_are_zeros`, with `rim_columns` (the order of the five columns; the 15 columns are different) and `rim_signs` (the signs of the steep caps at the rim cells). `drawn_columns` and `drawn_curve_ends` compare the drawn numbers with one choice of the constants.
- Reader: `rim_signs`, `cap_disc_slightly`, `drawn_discs_slightly`, `rim_cells_are_zeros` STRONGER. `drawn_curve_ends` SAME. `cap_disc`, `drawn_discs`, `rim_columns` and `drawn_columns` WEAKER, each alone: the theorems of `WindowWords.lean` have the rest.
- The sentences of the caption that are left out above are not quoted in this entry. The drawing itself is not a statement.

## Example after Theorem J, the ideal $(y^m)$

Printed text:

> For example, let $I=(y^m)$ in $\mathbb Q[y]$, $m\ge1$. The only real zero is $0$, and a polynomial that is not $0$ there is already a unit modulo $y^m$. So for each $d\ge4$ there is a projectively unique $d$-polytope $P$ with $A_P\cong\mathbb Q[y]/(y^m)$: the equations of $P$ have exactly one real solution whose entries are positive outside the prescribed zeros, and it has the multiplicity $m$. This polytope has a realization with rational coordinates, because $\mathcal M(P)$ is one point that corresponds to the rational point $0$. For $m\ge2$ the element $y$ of $\mathbb Q[y]/(y^m)$ is nilpotent and not $0$. If the slack ideal of $P$ were radical, $A_P$ would have no such element. Indeed, scaling the rows and the columns makes the entries on the spanning forest equal to $1$. So the polynomial ring modulo the slack ideal, with the entries off the prescribed zeros inverted, is a ring of Laurent polynomials in the entries on the forest. The coefficients form the ring of the normalized matrices with the same entries inverted, and $A_P$ is a localization of this ring. Hence the slack ideal is not radical.

Status: proved. Lean: `PT4.SlackRing.example_pow`, `PT4.SlackRing.example_not_radical`, `PT4.SlackRing.radical_reduced`, `PT4.SlackRing.truncated_ring`, `PT4.SlackRing.question_pow`, `PT4.SlackRing.bi_pow`, `PT4.PrintedJ.example_printed`, `PT4.SlackRing.laurent`, `PT4.SlackRing.ap_of_coefficients`, `PT4.SlackRing.radical_reduced_laurent`.

In `Library/PrintedRing/Example.lean` (the example by the printed argument):

```lean
theorem example_printed {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∃ w : PT4.G.Real v, ∀ i k, ∃ q : ℚ, w.1 i k = q) ∧
      (∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → (∃! M, M ∈ NF v T) ∧
        Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) ∧ Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}))) ∧
      (2 ≤ m → ∀ (K : Type) [Field K] [CharZero K], ¬ (slackIdeal K v).IsRadical)
```

In `Library/PrintedRing/Laurent.lean` (the ring of Laurent polynomials and its ring of coefficients):

```lean
variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) [Finite V]
abbrev Edge : Type := {q : Off v // T.Adj (.inl q.1.1) (.inr q.1.2)}
abbrev SInv : Type := Localization.Away (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q))
noncomputable def sx (q : Off v) : SInv v := algebraMap _ (SInv v) (Ideal.Quotient.mk (slackIdeal ℚ v) (X q))
abbrev CInv : Type := Localization.Away (∏ q : Off v, mk v T (X q.1))
noncomputable def nx (q : Off v) : CInv v T := algebraMap _ (CInv v T) (mk v T (X q.1))
abbrev Laurent : Type := AddMonoidAlgebra (CInv v T) (Edge v T →₀ ℤ)
noncomputable def lx (e : Edge v T) : Laurent v T := AddMonoidAlgebra.single (Finsupp.single e 1) 1
theorem laurent (hT : SpanForest T (graph v)) : ∃ Φ : SInv v ≃ₐ[ℚ] Laurent v T, (∀ e : Edge v T, Φ (sx v e.1) = lx v T e) ∧
    ∃ n : Off v → (Edge v T →₀ ℤ), ∀ q, Φ (sx v q) = AddMonoidAlgebra.single (n q) (nx v T q)
theorem ap_of_coefficients : ∃ f : CInv v T →+* AP v T, (∀ a : CP v T, f (algebraMap (CP v T) (CInv v T) a) = algebraMap (CP v T) (AP v T) a) ∧
    @IsLocalization (CInv v T) _ ((NoZero (MP v T)).map (algebraMap (CP v T) (CInv v T))) (AP v T) _ f.toAlgebra
theorem radical_reduced_laurent (hT : SpanForest T (graph v)) (h : (slackIdeal ℚ v).IsRadical) : IsReduced (AP v T)
```

In `Library/SlackRing/EveryDimension.lean`:

```lean
theorem example_pow {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → (∃! M, M ∈ NF v T) ∧
        Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) ∧ Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}))
```

In `Library/SlackRing/SlackIdealNotRadical.lean`, with the definition of the slack ideal over a field `K`:

```lean
abbrev Off : Type := {q : V × Fac v // q.1 ∉ q.2.1}
open Classical in
noncomputable def symS (i : V) (Z : Fac v) : MvPolynomial (Off v) K := if h : i ∈ Z.1 then 0 else X ⟨(i, Z), h⟩
noncomputable def minorIdeal : Ideal (MvPolynomial (Off v) K) :=
  Ideal.span {f | ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), f = (Matrix.of fun s l => symS K v (a s) (b l)).det}
noncomputable def slackIdeal : Ideal (MvPolynomial (Off v) K) where
  carrier := {f | ∃ k : ℕ, (∏ q : Off v, X q) ^ k * f ∈ minorIdeal K v}
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have := (minorIdeal K v).add_mem ((minorIdeal K v).mul_mem_left ((∏ q : Off v, X q) ^ l) hk) ((minorIdeal K v).mul_mem_left ((∏ q : Off v, X q) ^ k) hl)
    convert this using 1; ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c f ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := (minorIdeal K v).mul_mem_left c hk
    rw [smul_eq_mul]; convert this using 1; ring
theorem radical_reduced (hT : SpanForest T (graph v)) (h : (slackIdeal ℚ v).IsRadical) : IsReduced (AP v T)
theorem example_not_radical {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      (∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}))) ∧
      ∀ (K : Type) [Field K] [CharZero K], ¬ (slackIdeal K v).IsRadical
```

In `Library/SlackRing/TruncatedRing.lean` (the case `d = 4`):

```lean
theorem truncated_ring (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}))
theorem question_pow (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}))
theorem bi_pow (m : ℕ) (hm : 1 ≤ m) : Nonempty (BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}) ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}))
```

Differences and notes:

- `example_pow` has, for each `d ≥ 4` and `m ≥ 1`, the projectively unique `d`-polytope with rational vertices, exactly one normalized slack matrix, `A_P ≅ ℚ[X]/(X^m)` and `A_P ≅ B_I`, for each spanning forest, and with more than `N` vertices.
- `example_not_radical` has, for each `d ≥ 4` and `m ≥ 2`, such a polytope whose slack ideal is not radical, over each field of characteristic 0; the print has the coefficients `ℚ`. `slackIdeal K v` is the ideal of the minors of size `d + 2` of the matrix with a variable at each place off the incidences, saturated by the product of the variables. `radical_reduced` is the sentence "If the slack ideal of `P` were radical, `A_P` would have no such element", for each list of points.
- `laurent` is the sentence that the inverted ring is the ring of the Laurent polynomials in the entries on the forest; `CInv v T` is the ring of the coefficients. `ap_of_coefficients` says that `A_P` is a localization of `CInv v T`. `radical_reduced_laurent` is the conclusion from the two; `radical_reduced` is the same statement with another proof.
- `truncated_ring` has the projectively unique 4-polytope with rational vertices and `A_P ≅ ℚ[X]/(X^m)`, for each `m ≥ 1`, each spanning forest, and with more than `N` vertices. `question_pow` is the same with `B_I` for `I = (t^m)`, and `bi_pow` says that this `B_I` is `ℚ[X]/(X^m)`.
- The paper deduces the example from Theorem J, and so does `example_printed`: the polytope is that of `theorem_J_shape` for `I = (y^m)`; it has a realization with rational coordinates. `example_pow` and `example_not_radical` have a separate proof with another polytope, whose own vertices are rational; larger `d` follow by pyramids.
- The words "multiplicity `m`" are the sentence on the ring, so they have no statement of their own.
- Reader: a separate AI reader read `example_pow` and `example_not_radical` without the proofs and compared them with the printed example. `example_pow`: FAITHFUL. `example_not_radical`: FAITHFUL on a smaller scope, that is, for the conclusion that the slack ideal is not radical; the sentences on the structure of the ring are outside this scope. That reader did not see `radical_reduced`, so this theorem has no reader verdict.
- Reader, against the printed text: `example_printed`, `laurent`, `ap_of_coefficients`, `radical_reduced_laurent` SAME, each for its sentences (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`").
- Reader of `truncated_ring`, `question_pow` and `bi_pow`: a separate AI reader compared these theorems with a description in words, not with the printed example: SAME.

## Appendix A.10, larger dimensions (the ring of a pyramid)

Printed text:

> Let $P$ be a $d$-polytope and let $P'$ be the pyramid over $P$ with the apex $o$. We show that $A_{P'}$ is isomorphic to $A_P$; then $d-4$ pyramids over the $4$-polytope above prove the theorem for each $d\ge4$. The facets of $P'$ are the base $g_0=P$ and the pyramids over the facets of $P$. The apex $o$ is on all facets but $g_0$, and the other vertices are all on $g_0$. So in the graph of the pairs $ag$ with $a\notin g$ the edge $og_0$ is a component, and the rest of this graph is the graph of $P$. Hence a spanning forest for $P'$ consists of this edge and a spanning forest for $P$. The matrix of the unknowns for $P'$ is the matrix for $P$ with one more row and one more column, which are $0$ except for the entry $1$ at their common place. A minor of size $d+3$ of the larger matrix that contains the new row and the new column is, up to the sign, a minor of size $d+2$ of the smaller one, and each minor of size $d+2$ arises in this way. A minor that contains only one of the two is $0$. A minor of size $d+3$ that contains none of them is a combination of minors of size $d+2$ of the smaller matrix. So the two ideals are the same, and so are the sets of normalized matrices. Therefore $A_{P'}=A_P$ and $\mathcal M(P')=\mathcal M(P)$. The number of the vertices grows by $1$.

Status: proved. Lean: `PT4.SlackRing.ap_pyr`.

In `Library/SlackRing/PyramidRing.lean`:

```lean
theorem ap_pyr {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) : ∃ φ : AP (pyr v) T ≃ₐ[ℚ] AP v (dF T), PtIso φ
```

Differences and notes:

- `pyr v` is the pyramid over the list `v` of points, and `dF T` is the restriction of the spanning forest `T` of the pyramid to the base. `PtIso φ` says that the isomorphism `φ` takes the points of the one ring to the points of the other, in both directions; this is `M(P') = M(P)`. `dF_span` in the same file says that `dF T` is a spanning forest of the base.
- The print has the two ideals of minors equal. The formal proof compares the solutions of the two systems of equations over each `ℚ`-algebra, which gives the same isomorphism.
- Nothing is assumed on the list `v`, so Lean says more than the print. "The number of the vertices grows by 1" is a step inside the proof of `theorem_J`.
- No separate reader compared this theorem with the print.

## Appendix A.10, the fact (L) and the identity (A.14)

Printed text:

> (L) Let $a_1,\dots,a_k$ be vectors in $R^n$ and $\psi_1,\dots,\psi_l$, $l\ge0$, linear forms on $R^n$ with $\psi_i(a_j)=0$ for all $i,j$. Suppose that at each point the vectors $a_j$ are independent and span the common kernel of the forms $\psi_i$. Then the $a_j$ are a basis of the common kernel of the $\psi_i$ over $R$. Vectors in $R^n$ that are independent at each point are independent over $R$.
>
> $$\delta_l\theta_{ql}=-\delta_q\theta_{lq}\qquad(q\ne l).$$ [...] So $\delta_1=-\kappa\delta_1$, where $\kappa$ is a product of positive units. Then $(1+\kappa)\delta_1=0$, and $1+\kappa$ is a positive unit. So $\delta_1=0$, hence $\delta_3=\delta_2=0$, and all $\varepsilon_l$ are $0$.

Status: proved. Lean: `PT4.SlackRing.ker_eq`, `PT4.SlackRing.ker_inj`, `PT4.SlackRing.cyc3`.

In `Library/SlackRing/CyclicIdentity.lean`:

```lean
structure RealPointed (R : Type*) [CommRing R] (X : Set (R →+* ℝ)) : Prop where
  ne : X.Nonempty
  unit : ∀ r : R, (∀ p ∈ X, p r ≠ 0) → IsUnit r
theorem cyc3 {R : Type*} [CommRing R] {X : Set (R →+* ℝ)} (h : RealPointed R X) {e1 e2 e3 t12 t21 t23 t32 t31 t13 : R}
    (h1 : e1 * t21 = -(e2 * t12)) (h2 : e2 * t32 = -(e3 * t23)) (h3 : e3 * t13 = -(e1 * t31))
    (p12 : ∀ p ∈ X, 0 < p t12) (p21 : ∀ p ∈ X, 0 < p t21) (p23 : ∀ p ∈ X, 0 < p t23) (p32 : ∀ p ∈ X, 0 < p t32) (p31 : ∀ p ∈ X, 0 < p t31) (p13 : ∀ p ∈ X, 0 < p t13) :
    e1 = 0 ∧ e2 = 0 ∧ e3 = 0
variable {R : Type*} [CommRing R] {X : Set (R →+* ℝ)} {n k l : Type*} [Fintype n] [Fintype k] [Fintype l] [DecidableEq n] [DecidableEq k]
theorem ker_inj (h : RealPointed R X) (E : Matrix n k R) (hE : ∀ p ∈ X, ∀ y : k → ℝ, E.map p *ᵥ y = 0 → y = 0) {y : k → R} (hy : E *ᵥ y = 0) : y = 0
theorem ker_eq (h : RealPointed R X) (E : Matrix n k R) (Φ : Matrix l n R) (h0 : Φ * E = 0) (hE : ∀ p ∈ X, ∀ y : k → ℝ, E.map p *ᵥ y = 0 → y = 0)
    (hK : ∀ p ∈ X, ∀ w : n → ℝ, Φ.map p *ᵥ w = 0 → ∃ y : k → ℝ, w = E.map p *ᵥ y) {z : n → R} (hz : Φ *ᵥ z = 0) : ∃ y : k → R, z = E *ᵥ y
```

Differences and notes:

- `RealPointed R X` is the notion of a ring with points, for any commutative ring and any homomorphisms of rings to `ℝ`. The vectors `a_j` are the columns of `E`, and the forms `ψ_i` are the rows of `Φ`. `ker_inj` says that the vectors are independent over `R`, and `ker_eq` that they span the common kernel.
- `cyc3` has the three equations (A.14) for the pairs (1,2), (2,3) and (3,1), with `e_l` for `δ_l`, and the conclusion that all three elements are 0.
- The formal proof of Theorem J uses `ker_eq` (`Library/PrintedRing/Reverse.lean`) and `cyc3` (`Library/PrintedRing/Planes.lean`), as the print does. The next entry has the other steps of Section A.10.
- Reader: a separate AI reader compared these theorems with a description in words, not with the printed text: SAME.

## Appendix A.10, the facts (R1) and (R2) and the isomorphism

Printed text:

> (R1) The formulas of Section A.2 give a bijection $y\mapsto x(y)$ from the set of all $y\in R^n$ with $g_i(y)=0$ for all $i$ to the set of the solutions over $(R,\Omega)$.
>
> (R2) There is a bijection $x\mapsto m(x)$ from the set of the solutions over $(R,\Omega)$ to the set of the matrices over $(R,\Omega)$. It is given by formulas that are compatible with maps of rings with points.

Status: proved. Lean: `PT4.PrintedJ.r1`, `PT4.PrintedJ.r2`, `PT4.PrintedJ.r2_rel`, `PT4.PrintedJ.NatBij.iso`, `PT4.PrintedJ.printed_ring`, `PT4.PrintedJ.numbers`, `PT4.PrintedJ.base_host`.

In `Library/PrintedRing/RingMaps.lean` (bijections for all rings with points, and the ring from them):

```lean
abbrev Fam (σ : Type) := ∀ (A : Type) [CommRing A] [Algebra ℚ A], Set (A →+* ℝ) → (σ → A) → Prop
structure NatBij {σ σ' : Type} (P : Fam σ) (P' : Fam σ') where
  /-- the bijection for (A, Ω) -/
  toFun : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)), RealPointed A Ω → {z : σ → A // P A Ω z} ≃ {w : σ' → A // P' A Ω w}
  nat : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (B : Type) [CommRing B] [Algebra ℚ B] (Ω' : Set (B →+* ℝ)) (H' : RealPointed B Ω') (g : A →+* B),
    (∀ p ∈ Ω', p.comp g ∈ Ω) → ∀ (z : {z : σ → A // P A Ω z}) (hz : P B Ω' fun i => g (z.1 i)), (toFun B Ω' H' ⟨_, hz⟩).1 = fun j => g ((toFun A Ω H z).1 j)
theorem NatBij.iso (hS : S.Nonempty) (hS' : S'.Nonempty) (F : NatBij (Pnt S) (Pnt S')) : ∃ φ : At S' ≃ₐ[ℚ] At S, PtIso φ ∧
    ∀ (H : RealPointed (At S) (PtS S)) (h : Pnt S (At S) (PtS S) (gen S)) j, φ (gen S' j) = (F.toFun _ _ H ⟨_, h⟩).1 j
```

In `Library/PrintedRing/Parametrization.lean`, with `SolR` from `Values.lean`:

```lean
structure SolR (Ω : Set (A →+* ℝ)) (E : ES I K J) (z : I → A) : Prop where
  ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)
  sq : ∀ r, 2 * (14 + z (E.w r)) = 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2)
  bd : ∀ p ∈ Ω, ∀ i, 0 < p (z i) ∧ p (z i) < 1
def Zers {ρ : Type} (g : ρ → MvPolynomial s ℚ) : Fam s := fun _ _ _ _ y => ∀ k, aeval y (g k) = 0
theorem r1 {ρ : Type} [Fintype ρ] (g : ρ → MvPolynomial s ℚ) : ∃ (S : Sys) (Y : In S → MvPolynomial (Option s) ℚ) (e : Option s → In S) (F : NatBij (Zers g) (Sols (big S))),
    (big S).Ok ∧ (∀ v, (big S).Sl v → (big S).Nr v) ∧ (∀ o, Y (e o) = X o) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (y : {y : s → A // Zers g A Ω y}) (j : In S), ((F.toFun A Ω H y).1 j) = aeval (tuR (tinv y.1) y.1) (Y j)
```

In `Library/PrintedRing/Matrices.lean`, with `NR` and `Rel` from `Normalized.lean`:

```lean
structure NR (Ω : Set (A →+* ℝ)) (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) (M : V × Fac v → A) : Prop where
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  one : ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1
  minor : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => M (a s, b l)).det = 0
  pos : ∀ p ∈ Ω, ∀ i (Z : Fac v), i ∉ Z.1 → 0 < p (M (i, Z))
def Rel {n : ℕ} (x : V → Fin n → A) (M : V × Fac v → A) : Prop := ∃ (u : V → A) (w : Fac v → Fin n → A), (∀ i, IsUnit (u i)) ∧ ∀ i Z, M (i, Z) = u i * (w Z ⬝ᵥ x i)
def Sols : Fam I := fun _ _ _ Ω z => SolR Ω E z
def Mats {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Fam (V × Fac v) := fun _ _ _ Ω M => NR Ω v T M
noncomputable def r2 (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0))) :
    NatBij (Sols E) (Mats (PS N h hn h0) T)
theorem r2_rel (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0)))
    (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (z : {z : I → A // Sols E A Ω z}) : Rel (xR E N z.1) ((r2 h hn N h0 hT).toFun A Ω H z).1
```

In `Library/PrintedRing/TheoremJ.lean`:

```lean
theorem printed_ring {s ρ : Type} [Fintype s] [Fintype ρ] (g : ρ → MvPolynomial s ℚ) {ys : s → ℝ} (hys : ∀ k, aeval ys (g k) = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ φ : AP v T ≃ₐ[ℚ] BI (Ideal.span (Set.range g)), PtIso φ
```

In `Library/PrintedRing/Host.lean` (the numbers of the base host):

```lean
theorem numbers : ∃ c k0 M0 b0 H : ℕ, H = 9 ∧ c = Fintype.card (Qc' I K R ⊕ R) ∧ c = 3 * Fintype.card I + 7 * Fintype.card (K ⊕ R) ∧
    k0 = 12 * (Fintype.card I + 2 * Fintype.card (K ⊕ R) + 2 * H) + 3 ∧ (lay E N).N1 = 2 * (k0 + H) + 10 + N ∧
    M0 = 20 * c + 20 ∧ b0 = M0 + H ∧ (lay E N).M1 = b0 + H + 2
```

In `Library/PrintedRing/BaseHost.lean` (the comparison with the base host of Step A.i, `Library/MarkedFacetSteps/LockLayout.lean`):

```lean
theorem base_host {I K R Y : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (x : Y → I → ℝ) (vm : Empty → I) (mw : Empty → ℤ) (N : ℕ) :
    (lay E N).N1 = PaperM.Np I K R 9 N ∧ (lay E N).M1 = PaperM.Mp I K R Empty 9 ∧
      (∀ y (c : ℝ), c ∈ Xv E N (x y) ↔ ∃ a, PaperM.colP E x vm mw 9 N y a = c) ∧
      ∀ y κ, Cv E N (x y) κ = PaperM.capP E x vm mw 9 N y (.inl κ)
```

Differences and notes:

- `RealPointed A Ω` is a ring with points. A map of rings with points is a homomorphism `g` of rings with `p ∘ g` in `Ω` for each `p` in `Ω'`. `NatBij` is a bijection for each ring with points, with the compatibility as the field `nat`.
- In `r1` the equation (square) is written as `2(14 + χ) = 3((2 + ς)² + (-2 + ϱ)²)`; with the sum `ς + ϱ = 2/3` of the system this is the printed equation. Each coordinate of `x(y)` is one polynomial over `ℚ` in `t` and `1/2 + t y_i`, with `t = 1/(2 + Σ y_i²)`.
- In `r2` the matrix `m(x)` is the only normalized matrix that arises from the values of the forms of the facets at the vectors of the polytope over the ring by units of the rows and columns (`r2_rel`, `norm_uniq`). The steps of the printed proof are in the files `Values`, `Facets`, `Normalized` (the read-off), `Planes` (the planes, with the identity (A.14)), `IntegerPoints`, `Arithmetic` and `Reverse` (the comparison).
- The polytope is the base host of Section A.3 for the system, with the index set `∅` and an empty window; `base_host` says that its columns, caps and numbers are those of the formal base host of Step A.i. The formal proof takes `H = 9` for the half width of the window. Section A.3 allows every positive integer `H`, and the window plays no part in the proof of Section A.10.
- One difference to the printed proof: the facts on the real polytope (that it is a polytope, its facets, and all its realizations) are the theorems of the author's paper on projectively unique polytopes for such polytopes (`PT4.Cls.poly_c`, `PT4.Eng.engine_Qc`). The print uses Steps A.c and A.i there, which have their own entries (`MarkedFacets.st_polar`, `MarkedFacets.st_lock`).
- In `r1` one of the six sums for the constants differs from the print: `c_5 + c_4 = c_1 + 1` in place of `c_5 + c_5 = c_2 + 1`. With the other five sums each of the two says `12 c_1 = 1`, so the six constants are the printed ones.
- Reader, against the printed text: `r1`, `r2`, `NatBij.iso`, `printed_ring`, `numbers` SAME (`AuditExtra/READERS.md`, "Reading for `marked-facets-v2.3`"). For `r2` and `numbers` the reader knew that the half width of the empty window is one fixed positive integer. `r2_rel` and `base_host` compare two formal notions, so they have no reader verdict.
