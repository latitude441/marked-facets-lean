# Lean proofs for "Universality for projective realization spaces of polytopes and the joint position of marked facets"

Lean 4 proofs of the theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets* by W. J. Cahill. The statements are in `MarkedFacets/`. The proofs use `Library/`, which holds only the 872 files that this paper needs.

**To judge the claims, read one file first:** `MarkedFacets/Challenge.lean` (565 lines). It states Theorems A to H (without the last sentence of Theorem G (a)) and Corollaries 1.1 to 1.4, from Mathlib definitions only. The next section says where the other results are stated.

**Where the files come from.** The files here are an extract of a private working repository. The first release, `marked-facets-v1`, was published on 28 December 2026 (UTC). The history of that repository, and the larger files from which many files of `Library/` were taken, are not public.

**Paper.** W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, December 2026, DOI [10.5281/zenodo.25703596](https://doi.org/10.5281/zenodo.25703596). It is the second of three papers on prescribed realizations of polytopes. This release belongs to **version 2** of the paper. The DOI always leads to the newest version that is posted. If the page still shows version 1, version 2 is not posted yet; version 1 does not have Theorems J and K and Corollary 1.7. Until then compare with the printed text that `VERIFY.md` and `MarkedFacets/CORRESPONDENCE.md` quote.

**Release:** `marked-facets-v2.1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

What is new since `marked-facets-v2` (four new Lean files; the only other changes in Lean files are comments in five files and `import` lines in two of these):

- **Theorem J for every `d ≥ 4`.** `marked-facets-v2` had `d = 4` only. The step to larger `d` by pyramids is in `Library/SlackRing/PyramidRing.lean`, and the theorem is `theorem_J` in `Library/SlackRing/EveryDimension.lean`. `theorem_J_shape` is the same for the shape space. "Regular in both directions" is now a part of the statement.
- **The example after Theorem J, the ideal `(y^m)`, for every `d ≥ 4`** (`example_pow`), and that the slack ideal is not radical for `m ≥ 2` (`example_not_radical`, in `Library/SlackRing/SlackIdealNotRadical.lean`).
- **The first claim of Proposition A.3 (ii) as printed**, with the form `h` free (`MarkedFacets/VertexCountsNearStars.lean`).

What `marked-facets-v2` added to `marked-facets-v1`: Theorem J for `d = 4`, Theorem K on the numbers of vertices, Corollary 1.7 on the sets of joint positions, and the statement of Section 7.1 on marked faces that may touch. Theorem H came into `Challenge.lean` and `Solution.lean`.

## What is proved, and what is not

Each numbered theorem, corollary, proposition, definition and example of the paper has a Lean theorem or a Lean definition, and so has each lettered step of its proofs. Proposition A.3 has one more clause in Lean than in print (below). `CLAIMS.tsv` has one row for each of them, and 67 rows for sentences without a number. The 22 rows with the words "version 1 only" are for text that version 2 of the paper does not print. The questions of Section 13 are not claims, so they have no row.

- **Theorem J is proved for every `d ≥ 4`.** For `d = 4` the formal proof takes another route than the print and another polytope; from `d` to `d + 1` it goes by pyramids, as the print does (end of Section A.10). So the facts (R1) and (R2) of the printed proof have no formal statement.
- **The example after Theorem J** is proved for every `d ≥ 4`, with the conclusion that the slack ideal is not radical. Two sentences of its printed argument have no formal statement: that the ring of the slack ideal with its variables inverted is a ring of Laurent polynomials, and that `A_P` is a localization of its ring of coefficients.
- **Readers of the new statements.** A separate AI reader, who did not see the proofs, compared them with the printed text. The verdict is "faithful" for `theorem_J`, `theorem_J_shape`, `example_pow` and the first claim of Proposition A.3 (ii). For `example_not_radical` it is "faithful" on a smaller scope: the conclusion on the slack ideal, not the sentences on the structure of the ring. `ap_pyr` (the ring of a pyramid) and `radical_reduced` have no reader verdict.
- Theorem K is proved in full. The formula for the number of the vertices, (A.11), and the sum over the hosts in Section 5 have no formal statement; they are steps inside the formal proof. Proposition A.3 is proved for hosts whose lock (H3) has one more clause than the print: if the given vectors have coordinates in a subfield `L` of `ℝ`, then so has the point `y`. This makes (i) stronger; in (ii) the clause is in the hypothesis and in the conclusion.
- Theorems I, J and K, Corollaries 1.6 and 1.7, the statement on marked faces that may touch, and the last sentence of Theorem G (a) are not in `Challenge.lean`. Their definitions are in `MarkedFacets/JointFaces.lean`, `JointPositionSets.lean`, `TouchingFaces.lean` and `CompactExact.lean`, for Theorem J in `Library/SlackRing/Definitions.lean`, `Library/Restrict/` and `Library/Restriction/Defs.lean`; Theorem K uses those of `Challenge.lean`. `VERIFY.md` prints them, and `VERIFY-OTHER.md` prints the statement on marked faces that may touch.
- The formal proofs of Theorems H and I and of Corollaries 1.6 and 1.7 take other routes than the paper in places. Theorems E, F and G each have two formal proofs: a deduction from Theorem H (`StepTwelveContains.lean`), and a separate proof that does not use Theorem H. For a compact set `S`, the deductions of Theorems F and G (a) use Step 8.d in place of the last sentence of Theorem H, which the paper uses.
- Version 2 of the paper does not print some steps of version 1: Steps 8.e to 8.g, 9.c, 10.a to 10.f and 11.a, the statement (∗) of Section 10 with its proof, the examples after Definition 11.1, and the sentence on rings of functions in Section 13. Their Lean theorems are still here, because the proof of Theorem H uses many of them. Comments that name or quote these texts mean version 1.
- Two published theorems are named hypotheses of four entries with the status "proved relative to a cited hypothesis" (`VERIFY.md`, Section 6): Step 8.d, Step 9.f, the sentence after Theorem F, and the text of Section 5 on the connected space `M(P)` for `d = 3`. No numbered theorem or corollary of the paper uses them. Two further second proofs, of Steps 7.a and 7.c, each have a published theorem as a named hypothesis (`AlexanderConn`, `NashArtinMazur`); the first proofs of these steps do not.
- Some connecting sentences have no Lean statement, for example the remarks after Theorem I and after Corollaries 1.6 and 1.7. `CORRESPONDENCE.md` says so at the entry.
- Three rows of `CLAIMS.tsv` have statements that the paper does not print. The column `kind` of these rows says "not printed in the paper".

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. "Reader verdict" in the comments of the Lean files is the verdict of another AI system, not of a person (`VERIFY.md`, Section 6).

## Verification guide

`VERIFY.md` has, for each main theorem: the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux or macOS, `git`, `curl` and `bash`. [elan](https://github.com/leanprover/elan) installs the Lean version that `lean-toolchain` names.

| Need | Measured |
|---|---|
| Free disk | 25 GB: 7.3 GB for Mathlib and its packages, 3.1 GB for the Lean toolchain, 0.5 GB for the download cache, 6.7 GB for the build folder; the optional comparison adds 1.3 GB |
| Memory | at most 6.0 GB for one Lean process and 6.6 GB (shared pages counted once) for all Lean processes together, with 16 build threads. With less memory use fewer threads |
| Time | 24 minutes of wall time with 16 build threads (134 minutes of user time and 86 of system time), 26 minutes with 8 threads for `marked-facets-v2`, both from an empty build folder on a shared Linux machine with 32 processors that also ran other jobs (load 85 to 130). The steps 2 and 3 of `check.sh` take a few minutes more. The downloads took 95 seconds there |

```bash
# only if you have no elan: install it, and put lake on the PATH of this shell
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
. "$HOME/.elan/env"

git clone https://github.com/latitude441/marked-facets-lean
cd marked-facets-lean
git checkout marked-facets-v2.1

# the files are those that this page and VERIFY.md describe: the output must be the six lines below
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library MarkedFacets; do echo "$(git rev-parse "marked-facets-v2.1:$f")  $f"; done

lake exe cache get                                # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh MarkedFacets     # 8 build threads; without the variable Lean uses all processors
```

```text
4d585ab1977fb6ee4328f34941da1d6e61a34cf6  check.sh
da8b21986a0bfc6ce4bc55c5ec5e8883fbbb674e  lakefile.toml
786b7235f99e858fe8ef77a0d9dc716a89a4b708  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
5da2f2ad658d58652abc84a053c54eb8df84a71a  Library
19e89eb0820c1742af95e1d7cbdb60fb5590f0ba  MarkedFacets
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MarkedFacets`. It does three things:

1. It builds `MarkedFacets/` and the files of `Library/` that it imports. **This step prints nothing until it ends**, which can take half an hour; its progress is in `.lake/build-MarkedFacets.log` (`tail -f` shows it in a second shell). The warnings in that file are about style and old names, not about the proofs.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

`check.sh` does not compare the statements of `Solution.lean` with those of `Challenge.lean`. The comparison program in `VERIFY.md`, Section 5, does this. It needs the program `bwrap`, which makes a sandbox. **In most containers (Docker, rented machines) `bwrap` cannot start** and prints "No permissions to create new namespace". Then run the comparison on a real or virtual machine that allows user namespaces, or add the option `--inadvisably-no-sandbox`. The check is the same, but without the sandbox Lean warns that the run is not trustworthy, because a hostile file could change the verdict.

The build compiles 1052 Lean files.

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
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others; it also imports `LargeLayout.lean`, `VertexCounts.lean` and `VertexCountsNearStars.lean` |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | the examples of the paper with their proofs, and the support files for them |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints; the first comment has the proof in words |
| `JointPositionSteps/`, `TouchingFaceSteps/`, `VertexCountSteps/` | the proofs of Corollary 1.7, of the statement on marked faces that may touch, and of Theorem K |
| the other `.lean` files (130) | further statements of the paper with their proofs, among them Theorems H, I and K and Corollaries 1.6 and 1.7; Theorem J is in `Library/SlackRing/`, and `RingsOfPolytopes.lean` imports it; `CORRESPONDENCE.md` names the file of each |

Most files of `Library/` are extracts of larger files. A comment in each such file says so.

To judge what is proved, read `VERIFY.md`, `MarkedFacets/Challenge.lean`, `MarkedFacets/CORRESPONDENCE.md` and `MarkedFacets/SpecificationAudit.md`. Lean checks the proofs. The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of each theorem in words ("Hand proof and fidelity statement").

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved in part` (some printed claims have no formal statement; `CORRESPONDENCE.md` names them), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis), `definition` (a definition of the paper and its Lean form), `open` (no Lean proof), `no claim` (a remark without a mathematical statement about its paper), `hypothesis` (a published theorem that has no proof here; a Lean statement assumes it by name). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `marked-facets-v2.1`. `git rev-parse 'marked-facets-v2.1^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, 2026, https://doi.org/10.5281/zenodo.25703596. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`), without the comments in the 85 files below.

85 files are changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source.

- The 81 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
