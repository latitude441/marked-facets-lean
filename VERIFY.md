# How to check this release

Lean proofs for the paper *Realization spaces of four-dimensional polytopes* by W. J. Cahill (December 2026), release `marked-facets-v2.6`.

## 1. What is proved, and what is compared

The compared theorems are:

- `RealizationSpaces.theorem_1` (Theorem 1, both parts and the sentence on subfields): for each dimension from four on, the projective realization spaces of polytopes with named vertices are, up to homeomorphisms that are regular in both directions and keep the fields of coordinates, exactly the non-empty sets that finitely many polynomial equations and strict inequalities with rational coefficients define.
- `RealizationSpaces.theorem_2` (Theorem 2): for sets that equations alone define, the ring of the slack matrices of the polytope can be prescribed too.
- `RealizationSpaces.corollary_3` (Corollary 3): for each dimension from four on there is a projectively unique polytope with rational vertices whose slack ideal is not radical over any field of characteristic zero, in any universe of Lean.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` imports the same 3 theorems with their proofs from `MarkedFacets/ShortPaper/Headlines.lean`. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The lemmas and the example in the table of `README.md` have Lean theorems too, but `Challenge.lean` does not state them, and the comparison does not cover them. The remark on dimension three assumes a cited theorem of Steinitz as a hypothesis; no compared theorem uses it.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 54 names, among them all Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  18 hashes agree
  1100 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 3 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (20363 jobs).
  Build completed successfully (19777 jobs).
step axioms
  49 names, only the axioms propext, Classical.choice, Quot.sound
  5 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build Library MarkedFacets AuditExtra Challenge Solution`, from an empty build folder | yes, 31 December 2026, before the last changes | all 1100 of 1100 Lean files compiled, 20364 jobs, no error, 664 seconds |
| `bash check.sh` after this build | yes, 31 December 2026, before the last changes | pass, 321 seconds |
| `bash check.sh files` | yes, 31 December 2026 | pass |
| `bash check.sh build` | yes, 31 December 2026 | pass, 20363 and 19777 jobs |
| `bash check.sh axioms` | yes, 31 December 2026 | pass, 49 and 5 names |
| `bash check.sh compare` | yes, 31 December 2026 | pass, the Lean kernel accepts |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | yes, 31 December 2026, before the last changes | both accept, and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean`, two changes: `3 ≤ d` in Theorem 1; `K` in the lowest universe in Corollary 3 | yes, 31 December 2026, before the last changes | both refused, as they must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The last changes are in the text pages, in the list of names of `check.sh`, and in the comments of 43 Lean files; no statement and no proof changed. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 12 threads. The last run of the four steps of `check.sh` started from the compiled files of that build, and compiled again the changed files and all files that import them. After it only the release name and the version number of the paper changed, in the text pages; no Lean file changed. On the final files `bash check.sh files` was run. The folder `longer-paper/` has the pages of an earlier release; the hashes in them are for other files.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
9ca1079da1eb805f0cdf26d0de3f2320e28e2d1cb2dfaf3afad0178aafbabc7b  .gitignore
3c9428a1c40c5115e628eacaa64c14abddd3a7822a30d613753cf5d603654fc0  AuditExtra/
a3e78280d318ce51ecfef507cc03b88499141889aee615dfb0a3c2e4882fb02e  CITATION.cff
89a8a95d558cfd4fc33c0603cd02e0d79cb647a5fa23d98bc403c784d420a451  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
811670e0e0fe47e2e33f33cfa49f2f23853381f210182b0d922431466bf4c03e  LICENSE-TEXT.md
797585f423ae2b2c6e38dd681dcf7a9764404f2e43e30d29fbebb4aa85e8469f  Library/
e36ad06308b6f9b1a8fa2ca264a79339eaeacec828aa6fef8735be52391a2292  MarkedFacets/
672279d6483f73a3848c1d79a98710bd6bdff0739a51fad22e96e2d79e744ab7  README.md
7de99c2ee650521252f784d8bbc25606299ef30c8c2a839c993beecd056e260f  STATEMENT-MAP.tsv
e609891da20f47cb6a5b36ed2af908c1e821f27ce27358c315a5d77851636ef3  Solution.lean
dcad143a2da59070695603dfc5f0e4ac1501e6c399866c93644a817b257f75b2  check.sh
c15ee437086bc842bde537cc5a9cc0a11ef03a969283bfc61fd09de9dc2f01c4  comparator.json
3274993022632b85eca2c504c2d30776d56d6f928670c25cfae5a5a9c156c1da  formalization.yaml
ba26f9f55953551388250b46716b5e2d0a548e7f8ed8096b03fd7ee0e8eca6f3  lake-manifest.json
24e4234c7832b8cb36ba2d3f35fcc50eba4d1ed38f60d4d344a89332df109573  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
4ff338eab4ada92581d018cabf9e20614229d405f3c6b851a15c601d208f1f6b  longer-paper/
```
