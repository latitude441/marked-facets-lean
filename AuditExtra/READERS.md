# Readers of the main statements

Two AI readers of different families, a Claude model (Anthropic) and a GPT model (OpenAI, through Codex), compared the formal statements of the theorems and corollaries of the introduction with the printed ones. They did not see the proofs. This is not a review by a person.

**Result.** There are 18 statements: Theorems A to K, with the two parts of Theorem G apart, and Corollaries 1.1 to 1.4, 1.6 and 1.7. Both readers found that 17 of them say the same as the print. On Theorem C they differ: the first reader says "the same, and more general in (ii)"; the second one says "not the same".

**Theorem C (ii).** The paper asks at the start of the theorem that the polytopes `G_1, …, G_m` have dimensions less than `d`. The formal part (ii) does not ask this. So it proves more, and the printed part (ii) is a special case. `TheoremCPrinted.lean` has the theorem with the condition, and its proof.

A later reading, by one reader, is on the statements that are new in `marked-facets-v2.3`; it is at the end, before the limits.

## What the readers got

The statements are those of `Challenge.lean`. An AI system wrote this file from the printed text. For 12 of the 18 its statement is by definition that of `MarkedFacets/Challenge.lean`. For Theorems G (a), I, J and K and Corollaries 1.6 and 1.7 it was written anew. `Solution.lean` and `SolutionK.lean` prove all 18.

A reader got 48 items in a mixed order. Each item has a printed statement, the printed definitions, a formal statement as Lean prints it, and the formal definitions under the names D1, D2, ... in the place of their own names. Of these items

- 18 have the formal statement without a change;
- 18 have it in another form with the same meaning (two sides exchanged, or two more brackets);
- 12 have one change of the meaning, for example `<` in the place of `≤`, or "for all" in the place of "there is".

The readers knew that some items were altered, but not which ones. For each item a reader said whether the formal statement says what the print says, and if not, where it differs.

| | first reader (Claude) | second reader (GPT) |
|---|---|---|
| unchanged, "the same" | 18 of 18 | 17 of 18 (not Theorem C) |
| other form, "the same" | 18 of 18 | 17 of 18 (not Theorem C) |
| altered, "not the same" | 12 of 12 | 11 of 12 |

The altered item that the second reader accepted is on Theorem D (b): `0 ≤ c` in the place of `0 < c`. It has the same meaning after all, because a linear bijection takes no vector `(x, 1)` to `0`.

## What went wrong on the way

- A first set of 48 items was spoiled: the program that wrote them had garbled three of the statements in another form, and a fourth was not clear. Its readings do not count.
- In the second set, 23 of the 48 items had a fault too, and new readers of both families read them again after the correction. The table above counts these new readings.
  - Corollary 1.7 (6 items): the printed text broke off before the assertion.
  - Theorems E, F, G, H and I and Corollary 1.6 (17 items): the text did not say that a Lean structure has no other members than those that its fields describe.
- Before the correction the first reader had said "not the same" for one of the 18 unchanged items (Corollary 1.7), and the second reader for 8 (Corollary 1.7, Theorems C, E, F, G (a), G (b) and H, Corollary 1.6). `readings.tsv` has these answers with their reasons.
- The first reader said that pairs of items on one theorem made three of the altered items easier to see.

## Reading for `marked-facets-v2.3`

One AI reader, a Claude model (Anthropic), compared the statements that are new in `marked-facets-v2.3`, those that lost a hypothesis there, and `Theorem_G_a` with the words "without a model" (new in `marked-facets-v2.2`) with the printed text. The reader did not see the proofs, the names of the statements, or which items were altered. It knew that some were altered. The rule was fixed before the reading: it counts only if at least 90 % of the altered items are refused and at least 90 % of the items in another form are accepted.

| 42 items in a mixed order | result |
|---|---|
| 19 unchanged statements, "the same" | 19 of 19 |
| 11 in another form with the same meaning, "the same" | 11 of 11 |
| 12 with one change of the meaning, "not the same" | 12 of 12, each time for the right reason |

The 19 statements:

- for Theorem J: `r1`, `r2`, `NatBij.iso`, `numbers`, `printed_ring`, `theorem_J_four` (namespace `PT4.PrintedJ`);
- for the example after Theorem J: `example_printed` (`PT4.PrintedJ`), `laurent`, `ap_of_coefficients`, `radical_reduced_laurent` (`PT4.SlackRing`);
- for closed semialgebraic sets: `PL.M5.closed_deformation`, `MarkedFacets.sa_homotopy` (Step 8.d), `MarkedFacets.null_homotopic_changes_cited` (Step 9.f), `MarkedFacets.Remarks.every_continuous_homotopy` and `continuous_iff_semialgebraic` (the sentence after Theorem F);
- for Proposition A.3: `printed_i`, `printed_ii_near`, `printed_ii_image` (`MarkedFacets.VertexCounts.PrintedLock`);
- `MarkedFacets.Solution.theorem_G_a`.

What this reading does not say:

- `closed_deformation` is not a statement of the paper. The reader compared it with a sentence in words, which says that the points of the compact set need not stay fixed. The published corollary says more there.
- For `r2` and `numbers` the text of the item said that the formal half width of the empty window is one fixed positive integer (for `r2`: 9), as Section A.3 allows. So this reading does not compare its value with the print.
- On `r1` the reader noted that one of the six sums for the constants is `c_5 + c_4 = c_1 + 1` in Lean and `c_5 + c_5 = c_2 + 1` in print. With the other five sums each of the two says `12 c_1 = 1`, so the constants are the same.
- On `theorem_J_four` the reader noted that "regular in both directions" is not a clause of its own there; it is carried by the isomorphism of the rings. In `theorem_J` it is a clause.
- `r2_rel`, `base_host` and `sa_homotopy_compact` were not among the items: the first two compare two formal notions, and the third is a case of `sa_homotopy`.
- There was one reader only, of the same family as an AI system that wrote statements here.

## Limits

- None of these readers saw `Theorem_1_6_spans`, which came in with `marked-facets-v2.8`. `README.md` of the release says who has read it.
- The two readers did not read the new `Theorem_G_a` of `MarkedFacets/Challenge.lean`, with the words "without a model". They read `Theorem_G_a` of `Challenge.lean` in this folder, and `Solution.lean` proves it from the other one. The one reader of the reading for `marked-facets-v2.3` read the new one.
- The two readers did not judge the other statements of the paper (lettered steps, propositions, lemmas, examples). `MarkedFacets/CORRESPONDENCE.md` has their earlier readings.
- A second formalization by somebody who has not seen this one, a review by a person, and a repetition by another group are still missing.

## Files

| File | Content |
|---|---|
| `readings.tsv` | one row for each of the 48 items: the theorem, the kind of the item, the answers and the reasons of both readers |
| `reading-items.txt` | the 18 unchanged items as the readers got them, with all definitions |
| `reading-clauses.md` | for each of these 18 items the table of the first reader: each clause of the print and the formal part that says it |
| `readings-2.tsv` | one row for each of the 42 items of the reading for `marked-facets-v2.3` |
| `reading-items-2.txt` | the 19 unchanged items of that reading, with all definitions |
| `Challenge.lean` | the 18 statements, and `Theorem_1_6_spans` |
| `Solution.lean`, `SolutionK.lean` | their proofs, from the theorems of `MarkedFacets/` and `Library/` |
| `TheoremCPrinted.lean` | Theorem C with the printed condition in both parts |
| `Sanity.lean` | for the definitions: examples that satisfy them and examples that do not |
| `Witness.lean`, `Hypotheses.lean` | for each theorem that has hypotheses an example that satisfies all of them |
| `Separate.lean` | the import of `SolutionK.lean`, which `check.sh` needs in a file of its own |
| `CLAIMS.tsv`, `AXIOMS.txt` | the list of the theorems, and their axioms, for `check.sh` |
| `compare.sh` | the comparison of the statements with the proofs by the program `lake comparator` (`VERIFY.md`, Section 5) |
