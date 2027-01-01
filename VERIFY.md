# How to check this release

Lean proofs for the paper *Realization spaces of four-dimensional polytopes* by W. J. Cahill (December 2026), release `marked-facets-v2.8`.

## 1. What is proved, and what is compared

The compared theorems are:

- `RealizationSpaces.theorem_1` (Theorem 1, both parts and the sentence on subfields): for each dimension from four on, the projective realization spaces of polytopes with named vertices are, up to homeomorphisms that are regular in both directions and keep the fields of coordinates, exactly the non-empty sets that finitely many polynomial equations and strict inequalities with rational coefficients define.
- `RealizationSpaces.theorem_2` (Theorem 2): for sets that equations alone define, the ring of the slack matrices of the polytope can be prescribed too.
- `RealizationSpaces.corollary_3` (Corollary 3): for each dimension from four on there is a projectively unique polytope with rational vertices whose slack ideal is not radical over any field of characteristic zero, in any universe of Lean.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` imports the same 3 theorems with their proofs from `MarkedFacets/ShortPaper/Headlines.lean`. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The lemmas and the example in the first table of `README.md`, and the statement of the longer text in its second table, have Lean theorems too, but `Challenge.lean` does not state them, and the comparison does not cover them. The remark on dimension three assumes a cited theorem of Steinitz as a hypothesis; no compared theorem uses it.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 57 names, among them all Lean names in the two tables of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  17 hashes agree
  1101 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 3 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (20365 jobs).
  Build completed successfully (19779 jobs).
step axioms
  49 names, only the axioms propext, Classical.choice, Quot.sound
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
| `lake build`, from an empty build folder | yes, 1 January 2027 | pass, 20365 jobs, no error, 20 minutes |
| `bash check.sh`, all four steps in one call | yes, 1 January 2027 | pass: 17 hashes, 1101 Lean files, 20365 and 19779 jobs, 49, 5 and 3 names, the comparison |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | yes, 1 January 2027 | pass: both accept (con-ron 64623 declarations), and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (`N ≤ card V` in place of `N < card V` in `theorem_1`) | yes, 1 January 2027 | refused, as it must be |
| `bash AuditExtra/compare.sh`, the statements of the longer text, among them `Theorem_1_6_spans` | yes, 1 January 2027 | pass: 32 theorems and Theorem K, the Lean kernel accepts both |
| the axioms of the theorems in the two files `CLAIMS.tsv`, compared with the files `AXIOMS.txt` | yes, 1 January 2027 | pass, 602 theorems of `MarkedFacets/` and 39 of `AuditExtra/` |
| `leanchecker` on `MarkedFacets.IndependentSpans`, `AuditExtra.Challenge` and `AuditExtra.Solution` | yes, 1 January 2027 | pass; it replays these modules in the Lean kernel, not the files that they import |
| the comparison with a changed `Challenge.lean`, two changes: `3 ≤ d` in Theorem 1; `K` in the lowest universe in Corollary 3 | no, on earlier files: 31 December 2026 | both refused, as they must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 8 threads. The steps of `check.sh` started from the compiled files of that build. The axiom lists of the two files `CLAIMS.tsv` came from `longer-paper/check.sh`, with two changes: it ran in the top folder, and it also read the form `public import`. After these runs only this page and the sentences on the reading in `README.md` changed, and `bash check.sh files` was run again.

The release `marked-facets-v2.7` has the same three compared statements with the same proofs. New since then are the module `MarkedFacets/IndependentSpans.lean`, the statement `Theorem_1_6_spans` in `AuditExtra/Challenge.lean` with its proof in `AuditExtra/Solution.lean`, and the text pages on them. No other Lean file changed. The folder `longer-paper/` has the pages of an earlier release; the hashes in them are for other files.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
3bb79783f74ecbc8c48c5c3414b532e195df54db283a93ced70ca5a6e8713716  AuditExtra/
f20a8485bbc9ee8d3a5a328356e71b973b24da9a52de701655479dafaef6f50d  CITATION.cff
68a3598f2317b902fa763c89eef95e9899b44a76bab5040548dc7ccf480d6ceb  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
ae0cc32f3f0b3fdd500726a01d737473167875fa4e1de4e38303433649e5fb87  Library/
9b85d2f3d22cc19dee52b23eb7052230d6a1e71f9f4fde447d6be6b5c8c56945  MarkedFacets/
eea84f5151373540b0c4e76c257b61f31bd458cf6fc1e77156329e215801161c  README.md
7de99c2ee650521252f784d8bbc25606299ef30c8c2a839c993beecd056e260f  STATEMENT-MAP.tsv
1dfde78f92e2c9cd19bb25c0d385ae1fbcab11b432a97e4264779b2fbcad788c  Solution.lean
da051f40ca6c1648227469c7d1f6a274ddcb2091b6b3735c73a06c7df253186a  check.sh
c15ee437086bc842bde537cc5a9cc0a11ef03a969283bfc61fd09de9dc2f01c4  comparator.json
26c342b9d07f766828d2b80337cc37b76e10daee6d8f4c65fe8537d01aa06fcd  formalization.yaml
ba26f9f55953551388250b46716b5e2d0a548e7f8ed8096b03fd7ee0e8eca6f3  lake-manifest.json
24e4234c7832b8cb36ba2d3f35fcc50eba4d1ed38f60d4d344a89332df109573  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
99138c948bcac0e581030b8721e92a73004869ae48adacf6a68dca23fbb5c196  longer-paper/
```
