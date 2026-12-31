/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.AllIdeals
public import Library.SlackRing.TruncatedRing
public import Library.SlackRing.EveryDimension
public import Library.SlackRing.SlackIdealNotRadical
public import Library.PrintedRing.TheoremJ
public import Library.PrintedRing.Example
public import Library.PrintedRing.BaseHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The ring of a polytope: Theorem J

This file has no declarations. It imports the four files of `Library/SlackRing/` and the files of `Library/PrintedRing/` that have the theorems, so that `check.sh` finds them, and its comment compares them with the paper.

=== HAND PROOF
The hand proofs are in the first comments of `Library/SlackRing/EveryDimension.lean` (`theorem_J`, `theorem_J_shape`, `example_pow`), `Library/SlackRing/SlackIdealNotRadical.lean` (`example_not_radical`), and, for d = 4, `Library/SlackRing/AllIdeals.lean` (`question_all`, `forest_ex`) and `Library/SlackRing/TruncatedRing.lean` (`truncated_ring`, `bi_pow`, `question_pow`). The step to a pyramid is `ap_pyr` in `Library/SlackRing/PyramidRing.lean`. The printed proof for d = 4 is in `Library/PrintedRing/TheoremJ.lean` (`printed_ring`, `theorem_J_four`), with the fact (R1) in `Parametrization.lean` (`r1`) and the fact (R2) in `Matrices.lean` (`r2`); the example by the printed argument is in `Example.lean` (`example_printed`) and `Laurent.lean` (`laurent`, `ap_of_coefficients`).

=== FIDELITY
* `PT4.SlackRing.theorem_J` is Theorem J, for every d ≥ 4. The ring A_P is `AP v T` and the ring B_I is `BI I` (`Library/SlackRing/Definitions.lean`). The set M(P) of the normalized slack matrices is `NF v T`; `slack_homeo` in `SlackShapeSpace.lean` identifies it with the shape space. The theorem holds for each spanning forest T, and `forest_ex` says that there is one.
* That the isomorphism φ induces the homeomorphism Θ is a clause of the statement: φ(r) has at Θ(c) the value that r has at c. "Regular in both directions" is the last two clauses: each coordinate of Θ and of its inverse is one quotient of two polynomials over ℚ whose denominator has no zero.
* `PT4.SlackRing.theorem_J_shape` is the same with the space of the projective classes of the realizations in the place of `NF v T`.
* `PT4.PrintedJ.theorem_J_four` is the case d = 4, by the printed proof; `theorem_J` starts from `PT4.PrintedJ.printed_ring` in the same file. `PT4.SlackRing.question_all` is the same statement with another proof. It has all clauses but the two on "regular".
* `PT4.SlackRing.example_pow` and `example_not_radical` are the example after the theorem, the ideal (y^m), for every d ≥ 4; `truncated_ring` and `question_pow` are the case d = 4 of the first one.
* `PT4.PrintedJ.r1` and `r2` are the facts (R1) and (R2) of Section A.10: bijections for all rings with points, compatible with the maps of rings with points. The polytope is the base host of Section A.3 with an empty window and H = 9 (`Library/PrintedRing/Host.lean`, `numbers`; `base_host` in `BaseHost.lean` compares it with the base host of Step A.i).
* `PT4.SlackRing.laurent` and `ap_of_coefficients` are the sentences of the example on the ring of Laurent polynomials and on its ring of coefficients. `PT4.PrintedJ.example_printed` is the example for the polytope of `theorem_J`, by the printed argument.
-/
