/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StepExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let n ≥ 3 and x in Fin n, the integers modulo n. If x = x - 1, then after subtraction of x and addition of 1 on both sides 1 = 0 modulo n. This is false for n ≥ 3.

=== STATEMENTS
* pred_ne : for n ≥ 3 a number of a side of an n-gon is different from the number before it.
-/

/-! # Two sides of a polygon at a vertex are different -/

namespace PL.N2.Ex

namespace Large

theorem pred_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) : x ≠ x - 1 := fun q =>
  one_ne hn (by have : x - x + 1 = x - 1 - x + 1 := congrArg (fun u => u - x + 1) q; rw [sub_self, zero_add] at this; rw [this]; abel)

end Large

end PL.N2.Ex
