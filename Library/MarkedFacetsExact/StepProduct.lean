/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Rigid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The restriction of a continuous function is continuous, and the substitution of the rational number 1 for t keeps a definable function definable.

=== STATEMENTS
* `cdt_end`: for a function f(t, y) of the class on [0,1] x S, the function f(1, y) is in the class on S.
-/

/-! # Marked facets exact: step product

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cbs

open PT4.Jc

open PT4.Jo PT4.Dm PT4.Fp PT4.Jl PT4.Jf unitInterval

section sa

variable {k : Type} [Finite k] {S : Set (k → ℝ)}

/-- a function of the class on the end t = 1 -/
theorem cdt_end {f : I × S → ℝ} (h : f ∈ CDT S) : (fun y => f (1, y)) ∈ CD S := by
  obtain ⟨c, a, a1, a2⟩ := h
  refine ⟨c.comp (continuous_const.prodMk continuous_id), _, a1.comp (f := Sum.elim (fun i z => z i) fun _ _ => ((1 : ℚ) : ℝ)) (by rintro (i | i); exacts [DF.crd _, DF.rat 1]), fun y => ?_⟩
  refine Eq.trans ?_ (a2 (1, y))
  show a _ = a _
  congr 1; funext i; rcases i with i | i
  · rfl
  · show ((1 : ℚ) : ℝ) = ((1 : I) : ℝ); simp

end sa

end PT4.Cbs
