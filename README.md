# Lean proofs for "Universality for projective realization spaces of polytopes and the joint position of marked facets"

Lean 4 proofs of the theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets* by W. J. Cahill. The statements are in `MarkedFacets/`. The proofs use `Library/`, which holds only the 869 files that this paper needs.

**To judge the claims, read one file first:** `MarkedFacets/Challenge.lean` (565 lines). It states Theorems A to H (without the last sentence of Theorem G (a)) and Corollaries 1.1 to 1.4, from Mathlib definitions only. The next section says where the other results are stated.

**Where the files come from.** The files here are an extract of a private working repository. The first release, `marked-facets-v1`, was published on 28 December 2026 (UTC). The history of that repository, and the larger files from which many files of `Library/` were taken, are not public.

**Paper.** W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, December 2026, DOI [10.5281/zenodo.25703596](https://doi.org/10.5281/zenodo.25703596). It is the second of three papers on prescribed realizations of polytopes. **Release:** `marked-facets-v2`. It belongs to version 2 of the paper. It has four results that `marked-facets-v1` does not have: Theorem J on the ring of a polytope, for `d = 4` (49 more Lean files: 48 in `Library/`, and `RingsOfPolytopes.lean`), Theorem K on the numbers of vertices (6 files), Corollary 1.7 on the sets of joint positions, and the statement of Section 7.1 on marked faces that may touch (15 files for these two). Theorem H is now in `Challenge.lean` and `Solution.lean`; its definitions moved there, without a change, from `JointStatement.lean` and `CompactExactEveryDimension.lean`. Three more files are new: `SolutionSystems.lean` (a part of the former `Solution.lean`), `SlackShapeSpace.lean` and `WalkContinuous.lean`. Nine further files have other names for these theorems or another `import` line. The Lean code of all other files is that of `marked-facets-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Each numbered theorem, corollary, proposition, definition and example of the paper has a Lean theorem or a Lean definition, and so has each lettered step of its proofs. Two of these statements are formal only in part: Theorem J and Proposition A.3 (next points). `CLAIMS.tsv` has one row for each of them, and 66 rows for sentences without a number. The 22 rows with the words "version 1 only" are for text that version 2 of the paper does not print. The questions of Section 13 are not claims, so they have no row.

- **Theorem J is proved for `d = 4` only**, and so is the example after it, the ideal `(y^m)`. The paper goes from `d = 4` to each larger `d` by pyramids (end of Section A.10). This step has no formal statement. The formal proof for `d = 4` takes another route than the print and another polytope.
- Theorem K is proved in full. The formula for the number of the vertices, (A.11), and the sum over the hosts in Section 5 have no formal statement; they are steps inside the formal proof. Proposition A.3 (i) is proved. The first claim of A.3 (ii) is proved only for stars with the same form `h`, which is what the formal proof of Theorem K uses.
- Theorems I, J and K, Corollaries 1.6 and 1.7, the statement on marked faces that may touch, and the last sentence of Theorem G (a) are not in `Challenge.lean`. Their definitions are in `MarkedFacets/JointFaces.lean`, `JointPositionSets.lean`, `TouchingFaces.lean` and `CompactExact.lean`, for Theorem J in `Library/SlackRing/Definitions.lean` and `Library/Restrict/`; Theorem K uses those of `Challenge.lean`. `VERIFY.md` prints them, and `VERIFY-OTHER.md` prints the statement on marked faces that may touch.
- The formal proofs of Theorems H and I and of Corollaries 1.6 and 1.7 take other routes than the paper in places. Theorems E, F and G each have two formal proofs: a deduction from Theorem H (`StepTwelveContains.lean`), and a separate proof that does not use Theorem H. For a compact set `S`, the deductions of Theorems F and G (a) use Step 8.d in place of the last sentence of Theorem H, which the paper uses.
- Version 2 of the paper does not print some steps of version 1: Steps 8.e to 8.g, 9.c, 10.a to 10.f and 11.a, the statement (∗) of Section 10 with its proof, the examples after Definition 11.1, and the sentence on rings of functions in Section 13. Their Lean theorems are still here, because the proof of Theorem H uses many of them. Comments that name or quote these texts mean version 1.
- Two published theorems are named hypotheses of four entries with the status "proved relative to a cited hypothesis" (`VERIFY.md`, Section 6): Step 8.d, Step 9.f, the sentence after Theorem F, and the text of Section 5 on the connected space `M(P)` for `d = 3`. No numbered theorem or corollary of the paper uses them. Two further second proofs, of Steps 7.a and 7.c, each have a published theorem as a named hypothesis (`AlexanderConn`, `NashArtinMazur`); the first proofs of these steps do not.
- Some connecting sentences have no Lean statement, for example the remarks after Theorem I and after Corollaries 1.6 and 1.7. `CORRESPONDENCE.md` says so at the entry.
- Three rows of `CLAIMS.tsv` have statements that the paper does not print. The column `kind` of these rows says "not printed in the paper".

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. "Reader verdict" in the comments of the Lean files is the verdict of another AI system, not of a person (`VERIFY.md`, Section 6).

## Verification guide

`VERIFY.md` has, for each main theorem: the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/marked-facets-lean
cd marked-facets-lean
git checkout marked-facets-v2
# before you build, compare the hashes of the files: VERIFY.md, Section 4
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh MarkedFacets
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MarkedFacets`. It does three things:

1. It builds `MarkedFacets/` and the files of `Library/` that it imports. This step prints nothing until it ends; its progress is in `.lake/build-MarkedFacets.log`. The warnings in that file are about style and old names, not about the proofs. `LEAN_NUM_THREADS=10 bash check.sh MarkedFacets` limits the number of build threads to 10.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

`check.sh` does not compare the statements of `Solution.lean` with those of `Challenge.lean`. The comparison program in `VERIFY.md`, Section 5, does this.

The build compiles 1048 Lean files. From an empty build folder this took, before the last 58 files were added, 21 minutes of wall time and 163 minutes of processor time, with 10 build threads on a shared machine with 32 processors that also ran other jobs; the build folder has 6.9 GB.
Mathlib and its dependencies need 7.4 GB of disk and the Lean toolchain 3.1 GB. The download cache of Mathlib comes on top of this, and the optional comparison of `VERIFY.md`, Section 5, needs 1.2 GB more.

## Files

In `MarkedFacets/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the paper; for standard notions also with the usual definition from general knowledge (not compared with a textbook) |
| `Specification.md` | one page for a referee: the basic definitions and the statements of Theorems A to K, copied from the Lean files, with the axioms |
| `Challenge.lean` | Theorems A to H (without the last sentence of Theorem G (a)) and Corollaries 1.1 to 1.4 as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others; it also imports `LargeLayout.lean` and `VertexCounts.lean` |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | the examples of the paper with their proofs, and the support files for them |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints; the first comment has the proof in words |
| `JointPositionSteps/`, `TouchingFaceSteps/`, `VertexCountSteps/` | the proofs of Corollary 1.7, of the statement on marked faces that may touch, and of Theorem K |
| the other `.lean` files (129) | further statements of the paper with their proofs, among them Theorems H, I and K and Corollaries 1.6 and 1.7; Theorem J is in `Library/SlackRing/`, and `RingsOfPolytopes.lean` imports it; `CORRESPONDENCE.md` names the file of each |

Most files of `Library/` are extracts of larger files. A comment in each such file says so.

To judge what is proved, read `VERIFY.md`, `MarkedFacets/Challenge.lean`, `MarkedFacets/CORRESPONDENCE.md` and `MarkedFacets/SpecificationAudit.md`. Lean checks the proofs. The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of each theorem in words ("Hand proof and fidelity statement").

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved for d = 4 only` (the same for `d = 4`, and no formal statement for larger `d`), `proved in part` (some printed claims have no formal statement; `CORRESPONDENCE.md` names them), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis), `definition` (a definition of the paper and its Lean form), `open` (no Lean proof), `no claim` (a remark without a mathematical statement about its paper), `hypothesis` (a published theorem that has no proof here; a Lean statement assumes it by name). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `marked-facets-v2`. `git rev-parse 'marked-facets-v2^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, 2026, https://doi.org/10.5281/zenodo.25703596. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`), without the comments in the 85 files below.

85 files are changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source.

- The 81 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
