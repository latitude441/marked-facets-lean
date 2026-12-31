# Lean proofs for "Universality for projective realization spaces of polytopes and the joint position of marked facets"

Lean 4 proofs of the theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets* by W. J. Cahill. The statements are in `MarkedFacets/`. The proofs use `Library/`, which holds only the 890 files that this paper needs.

**To judge the claims, read one file first:** `MarkedFacets/Challenge.lean` (581 lines). It states Theorems A to H and Corollaries 1.1 to 1.4, from Mathlib definitions only. `AuditExtra/Challenge.lean` adds Theorems I, J and K and Corollaries 1.6 and 1.7. The next section says where the other results are stated.

**Where the files come from.** The files here are an extract of a private working repository. The first release, `marked-facets-v1`, was published on 28 December 2026 (UTC). The history of that repository, and the larger files from which many files of `Library/` were taken, are not public.

**Paper.** W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, December 2026, DOI [10.5281/zenodo.25703596](https://doi.org/10.5281/zenodo.25703596). It is the second of three papers on prescribed realizations of polytopes. This release belongs to **version 2** of the paper. The DOI always leads to the newest version that is posted. If the page still shows version 1, version 2 is not posted yet; version 1 does not have Theorems J and K and Corollary 1.7. Until then compare with the printed text that `VERIFY.md` and `MarkedFacets/CORRESPONDENCE.md` quote.

**Release:** `marked-facets-v2.4`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

What is new since `marked-facets-v2.3`: no new theorem. All Lean files are now modules of the module system of Lean, with public imports and one public section; nothing else in the 1079 files of `marked-facets-v2.3` was changed. `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` in the root folder are new, for the Palomar registry. On 31 December 2026 all 1081 files were compiled and `lake comparator` accepted the 14 theorems of `Solution.lean`. `check.sh`, `compare.sh` and `leanchecker` were not run on this release; `VERIFY.md`, Section 5, has the details.

What `marked-facets-v2.3` added to `marked-facets-v2.2`:

- **Theorem J for `d = 4` has the printed proof**, with the facts (R1) and (R2) of Section A.10 as theorems (`Library/PrintedRing/`, 16 new files). The example after Theorem J has the printed argument too, with the ring of Laurent polynomials. The earlier proof stays as a second one.
- **No hypothesis on closed semialgebraic sets is left.** Steps 8.d and 9.f and the sentence after Theorem F assumed a theorem of Bochnak, Coste and Roy when `S` is not compact. What they need of it is now proved: `closed_deformation` in `Library/MarkedFacetSteps/BoundedDeformation.lean`.
- **Proposition A.3 with the lock (H3) as printed** (`MarkedFacets/VertexCountsPrintedLock.lean`). Before, the lock had one more clause.

What `marked-facets-v2.2` added to `marked-facets-v2.1`:

- **`MarkedFacets/Challenge.lean` has the whole Theorem G (a)**, with its last sentence "without a model" (`IsRealizedWithoutModel`). Theorem C has a note on its scope: part (ii) has no condition on the dimensions of the marked faces, so Lean says more than the print.
- **The folder `AuditExtra/`.** It states all theorems and corollaries of the introduction in one file, also Theorems I, J and K and Corollaries 1.6 and 1.7, and proves these statements. It has Theorem C with the printed condition, examples for the definitions, and an example that satisfies the hypotheses of each theorem.
- **The reports of two AI readers** on these statements (`AuditExtra/READERS.md`).
- **The comparison program now covers all these statements** (`AuditExtra/compare.sh`), also Theorems I, J and K and Corollaries 1.6 and 1.7.
- **The list of the proof routes** (`MarkedFacets/PROOF-ROUTES.md`): for each numbered statement and each lettered step, whether the formal proof follows the printed one, and where it differs.
- **Two second proofs are gone** from `MarkedFacets/ShortProofs/`, `st_prep_alexander` of Step 7.a and `extRealC_of` of Step 7.c. They assumed published theorems. The proofs of these steps without a hypothesis are here as before, so both assumptions are gone. At one point each, no formal proof takes the printed route any more (`CORRESPONDENCE.md`, Steps 7.a and 7.c).

What `marked-facets-v2.1` added to `marked-facets-v2`:

- **Theorem J for every `d ≥ 4`.** `marked-facets-v2` had `d = 4` only. The step to larger `d` by pyramids is in `Library/SlackRing/PyramidRing.lean`, and the theorem is `theorem_J` in `Library/SlackRing/EveryDimension.lean`. `theorem_J_shape` is the same for the shape space. "Regular in both directions" is now a part of the statement.
- **The example after Theorem J, the ideal `(y^m)`, for every `d ≥ 4`** (`example_pow`), and that the slack ideal is not radical for `m ≥ 2` (`example_not_radical`, in `Library/SlackRing/SlackIdealNotRadical.lean`).
- **The first claim of Proposition A.3 (ii) as printed**, with the form `h` free (`MarkedFacets/VertexCountsNearStars.lean`).

What `marked-facets-v2` added to `marked-facets-v1`: Theorem J for `d = 4`, Theorem K on the numbers of vertices, Corollary 1.7 on the sets of joint positions, and the statement of Section 7.1 on marked faces that may touch. Theorem H came into `Challenge.lean` and `Solution.lean`.

## What is proved, and what is not

Each numbered theorem, corollary, proposition, definition and example of the paper has a Lean theorem or a Lean definition, and so has each lettered step of its proofs. `CLAIMS.tsv` has one row for each of them, and 68 rows for sentences without a number. The 22 rows with the words "version 1 only" are for text that version 2 of the paper does not print. The questions of Section 13 are not claims, so they have no row.

- **Theorem J is proved for every `d ≥ 4`, by the printed proof.** For `d = 4` this is the proof in Section A.10, with the facts (R1) and (R2) as the theorems `r1` and `r2` (`Library/PrintedRing/`). The polytope is the base host of Section A.3 with an empty window; its half width `H` is 9. One difference is left: the facts on the real polytope (that it is a polytope, its facets, and all its realizations) are the theorems of the first paper of the series for such polytopes (`PT4.Cls.poly_c`, `PT4.Eng.engine_Qc`), and the print uses Steps A.c and A.i. From `d` to `d + 1` the proof goes by pyramids, as the print does (end of Section A.10). A second proof for `d = 4` by another route is `question_all` in `Library/SlackRing/AllIdeals.lean`.
- **The example after Theorem J** is proved for every `d ≥ 4`, with the conclusion that the slack ideal is not radical (`example_printed`), by the printed argument: the ring of the slack ideal with its variables inverted is a ring of Laurent polynomials (`laurent`), and `A_P` is a localization of its ring of coefficients (`ap_of_coefficients`).
- **Readers of the theorems of the introduction.** Two AI readers of different families, who did not see the proofs, compared these statements with the print, among altered ones. Both found the same meaning in 17 of 18. On Theorem C one of them did not, because Lean says more in part (ii). `AuditExtra/READERS.md` has the reports.
- **An earlier reader of the statements that `marked-facets-v2.1` added.** A separate AI reader, who did not see the proofs, compared them with the printed text. The verdict is "faithful" for `theorem_J`, `theorem_J_shape`, `example_pow` and the first claim of Proposition A.3 (ii). For `example_not_radical` it is "faithful" on a smaller scope: the conclusion on the slack ideal, not the sentences on the structure of the ring. `ap_pyr` (the ring of a pyramid) and `radical_reduced` have no reader verdict.
- **A reader of the statements that are new in `marked-facets-v2.3`.** One AI reader, who did not see the proofs, compared 19 statements with the printed text, among 11 in another form and 12 altered ones: the new ones for Theorem J and its example, those without the hypothesis on closed semialgebraic sets, Proposition A.3 as printed, and `theorem_G_a` with the words "without a model". It found the same meaning in all 19, accepted the 11, and refused the 12. `closed_deformation` was compared with a sentence in words, because the paper does not print it. `AuditExtra/READERS.md` has the scope and the limits.
- Theorem K is proved in full. The formula for the number of the vertices, (A.11), and the sum over the hosts in Section 5 have no formal statement; they are steps inside the formal proof. Proposition A.3 is proved as printed (`MarkedFacets/VertexCountsPrintedLock.lean`), and also for hosts whose lock (H3) has one more clause, which Theorem K uses.
- Theorems I, J and K, Corollaries 1.6 and 1.7 and the statement on marked faces that may touch are not in `MarkedFacets/Challenge.lean`. `AuditExtra/Challenge.lean` states the five theorems and corollaries, with their definitions. The definitions that the proofs use are in `MarkedFacets/JointFaces.lean`, `JointPositionSets.lean` and `TouchingFaces.lean`, for Theorem J in `Library/SlackRing/Definitions.lean`, `Library/Restrict/` and `Library/Restriction/Defs.lean`; Theorem K uses those of `Challenge.lean`. `VERIFY.md` prints them, and `VERIFY-OTHER.md` prints the statement on marked faces that may touch.
- For 27 of the 98 results and lettered steps the formal proof takes another route than the paper, in the whole argument or in at least one step; `MarkedFacets/PROOF-ROUTES.md` lists them. Theorems E, F and G each have two formal proofs: a deduction from Theorem H (`StepTwelveContains.lean`), and a separate proof that does not use Theorem H. For a compact set `S`, the deductions of Theorems F and G (a) use Step 8.d in place of the last sentence of Theorem H, which the paper uses.
- Version 2 of the paper does not print some steps of version 1: Steps 8.e to 8.g, 9.c, 10.a to 10.f and 11.a, the statement (∗) of Section 10 with its proof, the examples after Definition 11.1, and the sentence on rings of functions in Section 13. Their Lean theorems are still here, because the proof of Theorem H uses many of them. Comments that name or quote these texts mean version 1.
- One published theorem is a named hypothesis of one entry with the status "proved relative to a cited hypothesis" (`VERIFY.md`, Section 6): the text of Section 5 on the connected space `M(P)` for `d = 3`. No numbered theorem or corollary and no lettered step of the paper uses it.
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
git checkout marked-facets-v2.4

# the files are those that this page and VERIFY.md describe: the output must be the eleven lines below
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain comparator.json formalization.yaml Challenge.lean Solution.lean Library MarkedFacets AuditExtra; do echo "$(git rev-parse "marked-facets-v2.4:$f")  $f"; done

lake exe cache get                                # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh MarkedFacets     # 8 build threads; without the variable Lean uses all processors
LEAN_NUM_THREADS=8 bash check.sh AuditExtra       # the statements of AuditExtra/, after the first check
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

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MarkedFacets`. It does three things:

1. It builds `MarkedFacets/` and the files of `Library/` that it imports. **This step prints nothing until it ends**, which can take half an hour; its progress is in `.lake/build-MarkedFacets.log` (`tail -f` shows it in a second shell). The warnings in that file are about style and old names, not about the proofs.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

`check.sh` does not compare the statements of `Solution.lean` with those of `Challenge.lean`. The program `lake comparator` does this; `bash AuditExtra/compare.sh` runs it for both `Challenge.lean` files (`VERIFY.md`, Section 5). It needs the program `bwrap`, which makes a sandbox. **In most containers (Docker, rented machines) `bwrap` cannot start** and prints "No permissions to create new namespace". Then run the comparison on a real or virtual machine that allows user namespaces, or add the option `--inadvisably-no-sandbox`. The check is the same, but without the sandbox Lean warns that the run is not trustworthy, because a hostile file could change the verdict.

The first check compiles 1071 Lean files, and the second one 8 more. The times in the table are for the first one, measured for `marked-facets-v2.1`, which had 1052 files.

## Files

In `MarkedFacets/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `PROOF-ROUTES.md` | for each numbered statement and each lettered step: whether the formal proof follows the printed one, and where it differs |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the paper; for standard notions also with the usual definition from general knowledge (not compared with a textbook) |
| `Specification.md` | one page for a referee: the basic definitions and the statements of Theorems A to K, copied from the Lean files, with the axioms |
| `Challenge.lean` | Theorems A to H and Corollaries 1.1 to 1.4 as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others; it also imports `LargeLayout.lean`, `VertexCounts.lean`, `VertexCountsNearStars.lean` and `VertexCountsPrintedLock.lean` |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | the examples of the paper with their proofs, and the support files for them |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints; the first comment has the proof in words |
| `JointPositionSteps/`, `TouchingFaceSteps/`, `VertexCountSteps/` | the proofs of Corollary 1.7, of the statement on marked faces that may touch, and of Theorem K |
| the other `.lean` files (131) | further statements of the paper with their proofs, among them Theorems H, I and K and Corollaries 1.6 and 1.7; Theorem J is in `Library/SlackRing/` and `Library/PrintedRing/`, and `RingsOfPolytopes.lean` imports it; `CORRESPONDENCE.md` names the file of each |

`AuditExtra/` has the statements of the introduction a second time, their proofs, and the reports of the readers. `AuditExtra/READERS.md` lists its files. In `CLAIMS.tsv` the column `challenge` names the theorem that proves the statement of one of the two `Challenge.lean` files.

Most files of `Library/` are extracts of larger files. A comment in each such file says so.

To judge what is proved, read `VERIFY.md`, `MarkedFacets/Challenge.lean`, `MarkedFacets/CORRESPONDENCE.md` and `MarkedFacets/SpecificationAudit.md`. Lean checks the proofs. The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of each theorem in words ("Hand proof and fidelity statement").

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved in part` (some printed claims have no formal statement; `CORRESPONDENCE.md` names them), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis), `definition` (a definition of the paper and its Lean form), `open` (no Lean proof), `no claim` (a remark without a mathematical statement about its paper), `hypothesis` (a published theorem that has no proof here; a Lean statement assumes it by name). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `marked-facets-v2.4`. `git rev-parse 'marked-facets-v2.4^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Universality for projective realization spaces of polytopes and the joint position of marked facets*, 2026, https://doi.org/10.5281/zenodo.25703596. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`), without the comments in the 85 files below.

85 files are changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source.

- The 81 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
