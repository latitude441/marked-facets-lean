# Lean proofs for "Realization spaces of four-dimensional polytopes"

Lean 4 proofs of the theorems of the paper *Realization spaces of four-dimensional polytopes* by W. J. Cahill, January 2027. The paper is version 2 of the record [10.5281/zenodo.25703596](https://doi.org/10.5281/zenodo.25703596); this link opens the newest version that is public. Version 1, posted on 28 December 2026, is longer and has another title. This is the release `marked-facets-v2.12`.

**To judge the claims, read one file:** `Challenge.lean`. It states Theorems 1 and 2 and Corollary 3 from Mathlib definitions only. `Solution.lean` proves the same statements. The `lake comparator` tool checks that the statements agree, that the proofs use only the three standard axioms of Lean, and that the kernels accept the proofs.

## The theorems and earlier work

The projective realization space `M(P)` of a polytope `P` consists of all polytopes with the same face lattice and the same names of the vertices, up to projective maps that keep the names. A basic set is the set of the solutions of finitely many equations and strict inequalities between polynomials with rational coefficients.

- **Theorem 1.** For each `d ≥ 4`, each non-empty basic set is homeomorphic to `M(P)` for a `d`-polytope `P` with as many vertices as we like, and each `M(P)` is homeomorphic to a non-empty basic set. The homeomorphisms are given in both directions by quotients of rational polynomials. So they keep, for each class of polytopes, the real fields over which it has a realization.
- **Theorem 2.** For sets given by equations alone, the multiplicities can be prescribed too: the ring of the normalized slack matrices of `P`, localized at these matrices, can be made isomorphic to `ℚ[y_1, …, y_n]/I`, localized at the real zeros of `I`, for each ideal `I` with a real zero.
- **Corollary 3.** For each `d ≥ 4` some projectively unique `d`-polytope with rational vertices has a slack ideal that is not radical, over any field of characteristic zero.

N. E. Mnëv (1988) and J. Richter-Gebert (1996, for 4-polytopes) proved universality theorems up to stable equivalence, for realizations up to affine maps. M. Winter stated an exact form for polytopes of unrestricted dimension in a preliminary manuscript of 10 October 2026; Theorem 1 has each fixed dimension from four on. J. Gouveia, A. Macchia, R. R. Thomas and A. Wiebe asked whether slack ideals are always radical, and Corollary 3 answers this. No theorem here uses a result of these works. T. Correia (preprint of 3 December 2026) has a formal verification in Lean for one polytope with a compact and not discrete realization space; this repository does not use it. We know of no formal proof of the theorems above by others; we cannot exclude one.

## Printed statements and Lean names

"Compared" says whether the statement is in `Challenge.lean`. `STATEMENT-MAP.tsv` has the same table with the files.

| Printed statement | Lean name | Compared | Note |
|---|---|---|---|
| Theorem 1 | `RealizationSpaces.theorem_1` | yes | both parts and the sentence on subfields |
| Theorem 1 (i), d = 4 | `PT4.Topo.basic_is_space` | no | follows the printed proof, with the printed list of caps and its sizes; used in the proof of theorem_1; "The proofs" below has the differences |
| Theorem 1 (ii), for each d >= 1 | `PL4F.bOnly` | no | for each natural number d, also with marked faces; the print is the case without one |
| Theorem 2 | `RealizationSpaces.theorem_2` | yes | for each choice of the spanning forest |
| Corollary 3 | `RealizationSpaces.corollary_3` | yes | fields in any universe |
| Corollary 3, along the printed proof | `PT4.PrintedJ.example_printed`, `PT4.SlackRing.laurent` | no | fields in the lowest universe; laurent: the step with Laurent polynomials |
| Section 1, connected for d <= 3 | `MarkedFacets.Remarks.three_shapes_connected`, `MarkedFacets.Remarks.polygon_shapes_connected`, `MarkedFacets.Remarks.one_shape` | no | for d = 3 by another proof than the printed one; no published result is assumed |
| Example 2.1 | `MarkedFacets.ShortPaper.example_half` | no |  |
| Lemma 3.1 | `MarkedFacets.fields_and_topology_automatic` | no |  |
| Lemma 3.2 | `MarkedFacets.facet_forms` | no | other letters |
| Lemma 4.1 | `MarkedFacets.slack1` | no |  |
| Lemma 4.2 | `MarkedFacets.flag_step` | no | other letters |
| Lemma 4.3 | `MarkedFacets.slack2` | no | other letters |
| Lemma 4.4 | `MarkedFacets.ShortPaper.lemma_pyramids` | no |  |
| Section 4, formula for the entries of the normalized matrix | `MarkedFacets.ShortPaper.real_formula`, `MarkedFacets.ShortPaper.path_formula` | no | real_formula is for each real matrix, not only a slack matrix; path_formula is over each commutative ring |
| Lemma 5.1 | `MarkedFacets.st_basic`, `PT4.Ari.basic_sys` | no | with further functions; the print is the case without them |
| Lemma 6.1 | `MarkedFacets.st_points` | no | more general; the print is d = 4, r = 0 |
| Lemma 6.2 | `MarkedFacets.st_polar` | no | more general; the print is d = 4, r = 0 |
| Lemma 6.3 | `MarkedFacets.st_rank` | no |  |
| Lemma 6.4 | `MarkedFacets.st_lattice`, `MarkedFacets.st_lattice_same` | no |  |
| Section 7, list of caps | `PT4.Gf.lay`, `PT4.Gf.lay_ok`, `PT4.Arith.cap0`, `MarkedFacets.ShortPaper.printed_list` | no | a definition, with the printed columns and formulas in printed_list |
| Lemma 7.1 | `MarkedFacets.ShortPaper.arsign_printed`, `MarkedFacets.ShortPaper.code_range` | no |  |
| Lemma 7.2 | `MarkedFacets.st_frameok`, `PT4.Arith.sep0`, `PT4.Arith.non_out`, `PT4.Arith.hol_out`, `PT4.Arith.c0_signs`, `PT4.Arith.disj` | no | st_frameok is the whole lemma; the other names are parts of it |
| Lemma 7.3 | `MarkedFacets.ShortPaper.basefacts_printed`, `MarkedFacets.ShortPaper.printed_ok` | no |  |
| Section 8, incidence system; Lemma 8.1 | `RealizationShort.lock`, `RealizationShort.lemma_lock` | no | the hypotheses of lock are the printed definition; lemma_lock is the printed list |
| Lemmas 8.2 and 8.3 | `MarkedFacets.ShortPaper.integers_arith_printed`, `MarkedFacets.ShortPaper.planes_core` | no |  |
| Lemma 9.1 | `MarkedFacets.ShortPaper.readoff_printed` | no |  |
| Section 10, (R1), (R2), (L) | `PT4.PrintedJ.numbers`, `PT4.PrintedJ.r1`, `PT4.PrintedJ.r2`, `PT4.PrintedJ.printed_ring`, `PT4.PrintedJ.theorem_J_four`, `PT4.SlackRing.ker_eq`, `PT4.SlackRing.ker_inj` | no | ker_eq and ker_inj are (L); the other names are in `RingPrintedSizes/`, with the printed sizes; never import this folder together with Library/PrintedRing, which has the same names |
| Section 10, another spanning forest | `MarkedFacets.ShortPaper.forest_formula`, `MarkedFacets.ShortPaper.forest_ring` | no | forest_formula: the matrix for the other forest by the formula of Section 4, with uniqueness; forest_ring: the rings are isomorphic |

## New in `marked-facets-v2.12`: texts only

This release, of 1 January 2027, has the Lean files, the settings and the scripts of `marked-facets-v2.11`, byte for byte. The texts now say that the author compared the formal statements of the main theorems with the printed ones.

## New in `marked-facets-v2.11`: texts only

That release has the Lean files, the settings and the scripts of `marked-facets-v2.10`, byte for byte. `formalization.yaml` now says more exactly how Theorem 1 differs from the statement of M. Winter, and it names the module that has the three compared theorems.

## New in `marked-facets-v2.10`: texts only

That release has the Lean files, the settings and the scripts of `marked-facets-v2.9`, byte for byte. The section "The other files" and `formalization.yaml` now say how many Lean files have the same code as files of the repository for the paper on projectively unique polytopes. The pages now give January 2027 as the date of the paper. The comments inside the `.lean` files are now under the Apache License 2.0, as the code is; before, the licence text put those that are not copied under CC BY 4.0.

## New in `marked-facets-v2.9`: no cited theorem for `d = 3`

The paper says in Section 1 that `M(P)` is connected for `d ≤ 3`. For `d = 3` it cites Steinitz: the realizations with four fixed vertices form an open ball. Until `marked-facets-v2.8` this was a hypothesis of the Lean theorem. Now the theorem has no hypothesis, and no theorem of this repository assumes a published result. `Challenge.lean` does not state the theorems of this table, and `lake comparator` does not compare them.

| Statement | Lean name | Note |
|---|---|---|
| Section 1, connected for `d ≤ 3`, in one theorem | `MarkedFacets.Remarks.shapes_connected` | one point for `d ≤ 1` |
| the same for `d = 3`, with the definitions written out | `LiftStatement.three` | for each 3-polytope |
| the lift lemma; the paper does not print it | `LiftStatement.lift` | if a 3-polytope with `e` edges has a triangular facet, its realizations over a fixed triangle, with all other vertices above the triangle, form a space homeomorphic to `ℝ^(e-3)` |

`Library/LiftLemma/Statement.lean` has the proof in words. The cited sentence itself, that the realizations with four fixed vertices form an open ball, is not proved here. An AI reader, who had only Lean statements with their definitions, these three among them, with neutral names for the theorems and without comments, proofs or the paper, wrote down in words what they say. A second AI agent compared these words with the paper. `shapes_connected` and `three` say what the paper says in its conclusion; `lift` is another statement than the cited one, as said above.

## New in `marked-facets-v2.8`: one statement of the longer text

Corollary 1.6 of the longer text on marked faces and facets (the section "The other files" says which text this is) realizes each regular family of systems of at least two faces of `d`-polytopes, `d ≥ 4`, whose linear spans are independent at each point. The text adds after it "that the spans of the marked faces are independent in every realization of P". This addition now has a proof. `Challenge.lean` does not state it, and `lake comparator` with `comparator.json` does not compare it.

| Printed statement of the longer text | Lean name | Note |
|---|---|---|
| Section 1.5, the sentence on Theorem C (i) after Corollary 1.6 | `MarkedFacets.Marked.FacesEveryDimension.spans_independent` | for each polytope that realizes the family |
| Corollary 1.6 with this sentence | `MarkedFacets.Marked.FacesEveryDimension.independent_faces_spans`<br>`AuditExtra.Solution.theorem_1_6_spans` | the second name proves the statement `Theorem_1_6_spans` of `AuditExtra/Challenge.lean`, which states it again with the definitions of that file |

No published result is assumed. The words "in comparison with Theorem C (i)" compare two texts and have no formal content. An AI reader, who had only Lean statements with their definitions, `spans_independent` and `independent_faces_spans` among them, with neutral names for the theorems and without comments, proofs or the paper, wrote down in words what they say. A second AI agent compared these words with the printed text in `MarkedFacets/CORRESPONDENCE.md` and found no difference in content. The reader did not have `Theorem_1_6_spans`.

## The proofs

- Theorem 1 (i) for `d = 4` follows the printed proof, with the printed list of caps and its sizes (`MarkedFacets/ShortPaper/ListTheorem.lean`). It differs in three places. The proof of Lemma 5.1 starts with another change of variables. The system has one more name, with the value `1 - x_i`, for each square equation. The point of `S` is read off by determinants of five vertices, and not by Lemma 9.1. The facts on the polytope and its realizations come from a more general part of `Library/`.
- For `d > 4`, and for Theorem 1 (ii), the proof uses a theorem of version 1 on marked faces, with no marked face.
- Theorem 2 for `d = 4` has the printed argument, with other sizes in the list, and with the facts on the real polytope from another part of `Library/`. The folder `MarkedFacets/ShortPaper/RingPrintedSizes/` has its steps with the printed sizes.
- Corollary 3 uses another projectively unique polytope with the same ring, and no Laurent polynomials. The printed proof is formalized separately (`Library/PrintedRing/Example.lean`, `Library/PrintedRing/Laurent.lean`).
- For `d = 3` the paper cites a theorem of Steinitz for the remark in Section 1 that the space is connected. Lean proves the remark in another way, from the lift lemma of the next section, and does not assume that theorem. No numbered statement uses the remark.

## Who wrote and who checked

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. On 31 December 2026 an AI reader, who had `Challenge.lean` without its comments and did not have the paper, wrote down in words what its three statements say. A second AI agent compared these words with the print. It found no part lost and no condition added. Theorem 2 is stronger in one point: one polytope serves for all spanning forests.

## Check

Lean and Mathlib have the versions of `lean-toolchain` and `lake-manifest.json`. [elan](https://github.com/leanprover/elan) installs Lean.

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

`VERIFY.md` has the expected output of each command, the runs on these files, among them a build from an empty folder, and the file hashes. `bash check.sh` does all checks in one call.

## The other files

`MarkedFacets/ShortPaper/` belongs to this paper. The other files of `Library/`, `MarkedFacets/` and `AuditExtra/` come from the release `marked-facets-v2.4`, which was made for a longer text on marked faces and facets. Since then comments were changed, two settings for old code were deleted in almost all files, some lines that print axioms were deleted, and the fields in `Library/SlackRing/SlackIdealNotRadical.lean` are now in any universe. 117 of the 1121 Lean files have the same code as files of the release `unique-polytopes-v2.11` of <https://github.com/latitude441/unique-polytopes-lean>, if one ignores comments, import lines and white space and does not count files without a declaration; that repository has Lean proofs by the same author for a paper on projectively unique polytopes. `Solution.lean` needs 114 of these files. The folder `longer-paper/` has the documents of the release `marked-facets-v2.3`, with small changes of wording. The file hashes and line numbers in them, and the script `check.sh` in that folder, are for the files of that release. They still have the theorem of Steinitz as a hypothesis, which is no longer there. The `VERIFY.md` and the `check.sh` beside this page are for the present files. Where these documents, or the files of `MarkedFacets/` and `AuditExtra/`, say "version 2", they mean that longer text, which is not published, and not version 2 of the record, which is the paper of this release.

## Licence

The code is under the Apache License 2.0 (`LICENSE`). The comments inside the `.lean` files are under the Apache License 2.0 too, as the code is. `MarkedFacets/LICENSE-TEXT.md` has the licence of the texts. Some files are changed copies of the work of others; the section "Licence" of `longer-paper/README.md` lists them, and a comment in each file names its source.
