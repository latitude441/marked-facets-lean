# How to check this release

Lean proofs for the paper *Realization spaces of four-dimensional polytopes* by W. J. Cahill (December 2026), release `marked-facets-v2.7`.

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
  17 hashes agree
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
| `lake build`, from an empty build folder | yes, 1 January 2027 | pass, 20363 jobs, no error, 18 minutes |
| `bash check.sh files` | yes, 1 January 2027 | pass, 17 hashes, 1100 Lean files |
| `bash check.sh build` | yes, 1 January 2027 | pass, 20363 and 19777 jobs |
| `bash check.sh axioms` | yes, 1 January 2027 | pass, 49 and 5 names |
| `lake comparator` on the exported files of `Challenge.lean` and `Solution.lean` | yes, 1 January 2027 | pass, the Lean kernel accepts the solution |
| `bash check.sh compare` | no; the last pass was on earlier files, 31 December 2026 | see the text below this table |
| con-ron, a second kernel, on the exported proofs of the three theorems | yes, 1 January 2027 | accepted, 64623 declarations |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | no, on earlier files: 31 December 2026 | both accept, and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (`N ≤ card V` in place of `N < card V` in `theorem_1`) | yes, 1 January 2027 | refused, as it must be |
| the comparison with a changed `Challenge.lean`, two changes: `3 ≤ d` in Theorem 1; `K` in the lowest universe in Corollary 3 | no, on earlier files: 31 December 2026 | both refused, as they must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. On this server the sandboxed build of `check.sh compare` stopped before it read a file (Lake did not find its installation). So `lake env leanexport` wrote the two exported files first, and `lake comparator` compared them with the options `--challenge-from-export` and `--solution-from-export`. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 8 threads. The steps of `check.sh` started from the compiled files of that build. After these runs only this page changed. The release `marked-facets-v2.6` has the same statements and proofs. Since then comments, text pages and metadata changed, `LICENSE-TEXT.md` moved to `MarkedFacets/`, two settings for old code were deleted in 1011 files, and some lines that print axioms and one display setting were deleted. The folder `longer-paper/` has the pages of an earlier release; the hashes in them are for other files.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
1287f4b219e1ddbae7662d0a35919f3f46597c2cbb6e9e9c61ce948d17324475  AuditExtra/
66ca3cf076a714257533d3582b7d7d904f0db358f753a88b7f8393f24cc33308  CITATION.cff
68a3598f2317b902fa763c89eef95e9899b44a76bab5040548dc7ccf480d6ceb  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
ae0cc32f3f0b3fdd500726a01d737473167875fa4e1de4e38303433649e5fb87  Library/
af6eba44aa367a627aad25e47e5898bb0cfcb9d2fe00a1db5db9cc11ec67ba76  MarkedFacets/
54c3b4822c9fbb03ecbeab69fe2ca1ac995363d8aac390ec8c6f3fc43580d4a9  README.md
7de99c2ee650521252f784d8bbc25606299ef30c8c2a839c993beecd056e260f  STATEMENT-MAP.tsv
1dfde78f92e2c9cd19bb25c0d385ae1fbcab11b432a97e4264779b2fbcad788c  Solution.lean
dcad143a2da59070695603dfc5f0e4ac1501e6c399866c93644a817b257f75b2  check.sh
c15ee437086bc842bde537cc5a9cc0a11ef03a969283bfc61fd09de9dc2f01c4  comparator.json
26c342b9d07f766828d2b80337cc37b76e10daee6d8f4c65fe8537d01aa06fcd  formalization.yaml
ba26f9f55953551388250b46716b5e2d0a548e7f8ed8096b03fd7ee0e8eca6f3  lake-manifest.json
24e4234c7832b8cb36ba2d3f35fcc50eba4d1ed38f60d4d344a89332df109573  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
99138c948bcac0e581030b8721e92a73004869ae48adacf6a68dca23fbb5c196  longer-paper/
```
