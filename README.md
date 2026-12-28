# Lean proofs for "Universality for projective realization spaces of polytopes and the joint position of marked facets"

Lean 4 proofs of the theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets* by W. J. Cahill. The statements are in `MarkedFacets/`. The proofs use `Library/`, which holds only the 821 files that this paper needs.

**Paper.** W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, December 2026, DOI [10.5281/zenodo.25703597](https://doi.org/10.5281/zenodo.25703597). It is the second of three papers on prescribed realizations of polytopes. **Release:** `marked-facets-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Each numbered theorem, corollary, proposition, definition and example of the paper has a Lean theorem or a Lean definition, and so has each lettered step of its proofs. `CLAIMS.tsv` has one row for each of them, and 62 rows for sentences without a number. The questions of Section 13 are not claims, so they have no row.

- Theorem H, Theorem I, Corollary 1.6 and the last sentence of Theorem G (a) are not in `Challenge.lean`. Their definitions are in `MarkedFacets/JointStatement.lean`, `CompactExactEveryDimension.lean`, `JointFaces.lean` and `CompactExact.lean`, and `VERIFY.md` prints them.
- The formal proofs of Theorems H and I and of Corollary 1.6 take other routes than the paper in places. The statement (∗) of Section 10 is proved by another route than the printed proof; the parts (1) to (4) of the printed proof have their own entries.
- Two published theorems are named hypotheses of four entries (`VERIFY.md`, Section 6): Step 8.d, Step 9.f, the sentence after Theorem F, and the text of Section 5 on the connected space `M(P)` for `d = 3`. No numbered theorem or corollary of the paper uses them.
- Some connecting sentences have no Lean statement, for example the remarks after Theorem I and after Corollary 1.6. `CORRESPONDENCE.md` says so at the entry.
- Three rows of `CLAIMS.tsv` have statements that the paper does not print. They have this mark.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author.

## Verification guide

`VERIFY.md` has, for each main theorem: the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/marked-facets-lean
cd marked-facets-lean
git checkout marked-facets-v1
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh MarkedFacets
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MarkedFacets`. It does three things:

1. It builds `MarkedFacets/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles 975 Lean files. From an empty build folder this took 12 minutes of wall time and 115 minutes of processor time on a busy shared machine with 16 processors; the build folder has 6.9 GB.
Mathlib and its dependencies need 7.4 GB of disk and the Lean toolchain 3.1 GB. The download cache of Mathlib comes on top of this.

## Files

In `MarkedFacets/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the literature |
| `Challenge.lean` | the main theorems as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | the examples of the paper with their proofs, and the support files for them |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints; the first comment has the proof in words |
| `AffineShapes.lean`, `AffineSpaces.lean`, `ApproximationAllLists.lean`, `ApproximationOnAModel.lean`, `AverageOfAbsoluteValues.lean`, `BoxAndFamily.lean`, `CarrierSentences.lean`, `CollarCoordinates.lean`, `CollarLengths.lean`, `CollarRule.lean`, `CollarSecant.lean`, `CollaredPolytope.lean`, `ColumnOrder.lean`, `CompactExact.lean`, `CompactExactEveryDimension.lean`, `CompactFamilies.lean`, `CompletedSentences.lean`, `CompletionLanguage.lean`, `ConeSteps.lean`, `ConesApart.lean`, `ConicDivisions.lean`, `ConnectedShapes.lean`, `ContinuousNullChanges.lean`, `ContinuousSlabs.lean`, `CrossRatioNumbers.lean`, `CutShapeNumbers.lean`, `Definitions.lean`, `EdgewiseDivision.lean`, `EdgewiseShapes.lean`, `EveryContinuousHomotopy.lean`, `FaceFan.lean`, `FanSteps.lean`, `FiniteTowers.lean`, `FormSentences.lean`, `FourVertices.lean`, `FrameData.lean`, `FrameEveryDimension.lean`, `FrameNoFacet.lean`, `FrameSmallerFaces.lean`, `FrameSpaceType.lean`, `FrameVertices.lean`, `FrustaAndForms.lean`, `FrustaPulled.lean`, `FullSentences.lean`, `FunctionRings.lean`, `GradedDiagrams.lean`, `GrowthStraight.lean`, `Hypersurfaces.lean`, `IndependentFaces.lean`, `IntervalAllPairs.lean`, `IntervalReason.lean`, `IntroSentences.lean`, `Joined.lean`, `JointEveryDimension.lean`, `JointFaces.lean`, `JointFrameContinuous.lean`, `JointStatement.lean`, `LargeLayout.lean`, `Levels.lean`, `MarkedPoints.lean`, `MatrixForm.lean`, `ModelNeeded.lean`, `NewFanTable.lean`, `NewFans.lean`, `NormalizedMatrix.lean`, `OuterFrusta.lean`, `PairsWithFirst.lean`, `PartThree.lean`, `PathsEveryChoice.lean`, `PentagonCrossRatio.lean`, `PentagonFamily.lean`, `PlacesOfColumns.lean`, `PolygonsConnected.lean`, `PrintedCrossRatio.lean`, `PrintedStar.lean`, `PullingByOrder.lean`, `RealizedCrossRatio.lean`, `RegularMaps.lean`, `RemarkDeformation.lean`, `RemarkUnique.lean`, `RestrictionExamples.lean`, `RestrictionMapExamples.lean`, `RimOfTheCapE.lean`, `RotationLoops.lean`, `Scribability.lean`, `SecondEnd.lean`, `ShortSentences.lean`, `SlabsFramesRefinements.lean`, `SmallConeSteps.lean`, `SmallCones.lean`, `SmallSimplices.lean`, `SmallSimplicesAll.lean`, `SphericalPolytopes.lean`, `SquareMapCounts.lean`, `SquareSystem.lean`, `StackedForms.lean`, `StackedPolytopes.lean`, `StarBoxes.lean`, `StarCoordinates.lean`, `StarCoordinatesRational.lean`, `StarCoordinatesRegular.lean`, `StarCoordinatesWhole.lean`, `StarFans.lean`, `StarProjection.lean`, `StepTwelve.lean`, `StepTwelveContains.lean`, `StepTwelveFour.lean`, `StepTwelveMoves.lean`, `SystemSteps.lean`, `SystemsEveryDimension.lean`, `TameFrameMap.lean`, `ThreeFacetsAtAVertex.lean`, `ThreeSphere.lean`, `ThreeSphereFamily.lean`, `Towers.lean`, `TurnClasses.lean`, `TwoTetrahedra.lean`, `WindowConditions.lean`, `WindowCounts.lean`, `WindowDrawn.lean`, `WindowSentences.lean`, `WindowWords.lean` | further statements of the paper with their proofs; `CLAIMS.tsv` and `CORRESPONDENCE.md` name the file of each |

Most files of `Library/` are extracts of larger files. A comment in each such file says so.

To judge what is proved, read `VERIFY.md`, `MarkedFacets/Challenge.lean`, `MarkedFacets/CORRESPONDENCE.md` and `MarkedFacets/SpecificationAudit.md`. Lean checks the proofs. The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of each theorem in words ("Hand proof and fidelity statement").

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `definition` (a definition of the paper and its Lean form), `open` (no Lean proof), `no claim` (a remark without a mathematical statement about its paper), `hypothesis` (a published theorem that has no proof here; a Lean statement assumes it by name). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `marked-facets-v1`. `git rev-parse marked-facets-v1^{commit}` prints its commit.

## Citation

W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, 2026, https://doi.org/10.5281/zenodo.25703597. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

83 files are changed copies of the work of others, under the Apache License 2.0. The first comment of each of these files names the source.

- The 81 files of `Library/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
