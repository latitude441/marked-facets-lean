/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Enough
public import Library.FacetsJointCompact.ExactFromWeld

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The half "if" for a bounded family: what is left is `Weld`.
Put the six proved lemmas into `extC_of`, then `ifB_of`.

Notes on the statements. The one hypothesis is `Weld` (Lemma 6.5). No cited theorem.

=== STATEMENTS
* extC_w, ifB_w : The theorems extC_w and ifB_w have the proposition Weld as a hypothesis, in view.
-/

/-! # Facets joint bounded: enough from weld

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.JqBd

open PT4.Jq

theorem extC_w (hW : Weld) : ExtC := extC_of (start_of PT4.JqT.triStep PT4.JqT.growOf) smallExt_all stack fanOf move push hW

/-- a bounded family over any basic set S is realized if its joint frame map is null-homotopic in a compact part of W_m -/
theorem ifB_w (hW : Weld) : IfB := ifB_of (extC_w hW)

end PT4.JqBd
