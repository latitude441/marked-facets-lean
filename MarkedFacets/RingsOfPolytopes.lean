/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.SlackRing.AllIdeals
import Library.SlackRing.TruncatedRing

/-!
# The ring of a polytope: Theorem J for d = 4

This file has no declarations. It imports the two files of `Library/SlackRing/` that have the theorems, so that `check.sh` finds them, and its comment compares them with the paper.

=== HAND PROOF
The hand proofs are in the first comments of `Library/SlackRing/AllIdeals.lean` (`question_all`, `forest_ex`) and `Library/SlackRing/TruncatedRing.lean` (`truncated_ring`, `bi_pow`, `question_pow`).

=== FIDELITY
* `PT4.SlackRing.question_all` is Theorem J for d = 4. The ring A_P is `AP v T` and the ring B_I is `BI I` (`Library/SlackRing/Definitions.lean`). The set M(P) of the normalized slack matrices is `NF v T`; `slack_homeo` in `SlackShapeSpace.lean` identifies it with the shape space. The theorem holds for each spanning forest T, and `forest_ex` says that there is one.
* That the isomorphism φ induces the homeomorphism Θ is the last clause: φ(r) has at Θ(c) the value that r has at c. "Regular in both directions" is not written. It follows: the coordinates of Θ(c) are the values at c of the images of the variables under the inverse of φ, and those of c are the values at Θ(c) of the images of the entries under φ. All these elements are quotients of polynomials over ℚ whose denominators have no zero.
* `PT4.SlackRing.truncated_ring` and `question_pow` are the example after the theorem, the ideal (y^m), for d = 4.
* NOT STATED: Theorem J and the example for d > 4. The paper goes there by pyramids, at the end of Section A.10, and this step has no formal statement.
-/
