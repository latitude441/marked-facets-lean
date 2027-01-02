# How to check this release

Lean proofs for the paper *Realization spaces of four-dimensional polytopes* by W. J. Cahill (January 2027), release `marked-facets-v2.12`.

## 1. What is proved, and what is compared

The compared theorems are:

- `RealizationSpaces.theorem_1` (Theorem 1, both parts and the sentence on subfields): for each dimension from four on, the projective realization spaces of polytopes with named vertices are, up to homeomorphisms that are regular in both directions and keep the fields of coordinates, exactly the non-empty sets that finitely many polynomial equations and strict inequalities with rational coefficients define.
- `RealizationSpaces.theorem_2` (Theorem 2): for sets that equations alone define, the ring of the slack matrices of the polytope can be prescribed too.
- `RealizationSpaces.corollary_3` (Corollary 3): for each dimension from four on there is a projectively unique polytope with rational vertices whose slack ideal is not radical over any field of characteristic zero, in any universe of Lean.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` imports the same 3 theorems with their proofs from `MarkedFacets/ShortPaper/Headlines.lean`. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The lemmas and the example in the first table of `README.md`, and the statements of its other two tables, have Lean theorems too, but `Challenge.lean` does not state them, and the comparison does not cover them. None of them assumes a published result as a hypothesis.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 60 names, among them all Lean names in the three tables of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  17 hashes agree
  1121 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 3 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (20405 jobs).
  Build completed successfully (19779 jobs).
step axioms
  52 names, only the axioms propext, Classical.choice, Quot.sound
  5 names, only the axioms propext, Classical.choice, Quot.sound
  3 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build`, from an empty build folder | yes, 1 January 2027 | pass, 20405 jobs, no error, 33 minutes with 10 threads, beside other builds |
| `bash check.sh`, all four steps in one call | yes, 1 January 2027 | pass: 17 hashes, 1121 Lean files, 20405 and 19779 jobs, 52, 5 and 3 names, the comparison |
| `lake comparator` with the kernels con-ron and NanoDa added to a copy of `comparator.json` | yes, 1 January 2027 | pass: both accept (con-ron 64623 declarations), and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (`N ≤ card V` in place of `N < card V` in `theorem_1`) | yes, 1 January 2027 | refused, as it must be |
| `lake comparator` with the same three kernels for `LiftStatement.lift`, `LiftStatement.three` and `MarkedFacets.Remarks.shapes_connected`, against a separate file that states them again with `sorry` and imports only `MarkedFacets/Challenge.lean` | yes, 1 January 2027 | pass: all three accept (con-ron 38913 declarations) |
| the same comparison with `r + 2` in place of `r + 3` in `lift` | yes, 1 January 2027 | refused, as it must be |
| `bash AuditExtra/compare.sh`, the statements of the longer text | yes, 1 January 2027 | pass: 32 theorems and Theorem K, the Lean kernel accepts both |
| the axioms of the theorems in the two files `CLAIMS.tsv`, compared with the files `AXIOMS.txt` | yes, 1 January 2027 | pass, 603 theorems of `MarkedFacets/` and 39 of `AuditExtra/` |
| `leanchecker` on the 20 modules of `Library/LiftLemma/`, `MarkedFacets.ConnectedShapes` and `MarkedFacets.FourVertices` | yes, 1 January 2027 | pass, 22 of 22; it replays these modules in the Lean kernel, not the files that they import |
| the comparison with a changed `Challenge.lean`, two changes: `3 ≤ d` in Theorem 1; `K` in the lowest universe in Corollary 3 | no, on earlier files: 31 December 2026 | both refused, as they must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 10 threads. The steps of `check.sh` started from the compiled files of that build. The axiom lists of the two files `CLAIMS.tsv` came from `longer-paper/check.sh`, with two changes: it ran in the top folder, and it also read the form `public import`. After these runs only texts changed: this page, `README.md`, `CITATION.cff`, `formalization.yaml` and `longer-paper/README.md` (the date and the versions of the paper, and the texts that are named below). Then `bash check.sh files` was run again. So "these files" in the table means the Lean files, the settings and the scripts.

This release differs from `marked-facets-v2.11` only in the release name, in `README.md` and `CITATION.cff`, in the sentences on who compared the formal statements with the printed text (the author compared those of the main theorems), in `README.md` and `formalization.yaml`, and in this page. The release `marked-facets-v2.11` differs from `marked-facets-v2.10` only in `README.md`, `CITATION.cff`, `formalization.yaml` and this page. The Lean files, the settings and the scripts are those of `marked-facets-v2.11`, of `marked-facets-v2.10`, and those of `marked-facets-v2.9`, byte for byte; only texts changed. The release `marked-facets-v2.8` has the same three compared statements with the same proofs. New since then are the 20 modules of `Library/LiftLemma/`, a new `MarkedFacets/ConnectedShapes.lean` without a hypothesis, and the text pages on them. In `MarkedFacets/FourVertices.lean` only comments changed. No other Lean file changed. The folder `longer-paper/` has the pages of an earlier release; the hashes in them are for other files.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
3bb79783f74ecbc8c48c5c3414b532e195df54db283a93ced70ca5a6e8713716  AuditExtra/
7066fe453410fb079e3df5b68a7e7be96bbc3abbe8111403a589d68074e7ff58  CITATION.cff
68a3598f2317b902fa763c89eef95e9899b44a76bab5040548dc7ccf480d6ceb  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
cdb7f92f73c5a4cb725dc169328befc59a839a7ea71945e5a87283570bd0c94f  Library/
88df920bf6a70e953b2407ff1f6013e72c48c675d8f1527261571a767e821c8c  MarkedFacets/
96b554c043fc6259a9a6d52a7fea1b00e40e43c5dab473669415bfd387350127  README.md
a1b8c327200419a9b0bfb10ef6b870f87285a6d43233dcb59aeec71fbcaaa19e  STATEMENT-MAP.tsv
1dfde78f92e2c9cd19bb25c0d385ae1fbcab11b432a97e4264779b2fbcad788c  Solution.lean
33de946605de3ef74b5db9ab1324a9b8218191e19cff3c1004e1cf9bf0e54073  check.sh
c15ee437086bc842bde537cc5a9cc0a11ef03a969283bfc61fd09de9dc2f01c4  comparator.json
70530d46d17a1759d75fe65493dc8fbd81f36e901b4a9b3c21454c1377a1d22f  formalization.yaml
ba26f9f55953551388250b46716b5e2d0a548e7f8ed8096b03fd7ee0e8eca6f3  lake-manifest.json
24e4234c7832b8cb36ba2d3f35fcc50eba4d1ed38f60d4d344a89332df109573  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
e81cfaef800365cf70776212eb5202c386a953a08ee6d48fef520da548b9eace  longer-paper/
```
