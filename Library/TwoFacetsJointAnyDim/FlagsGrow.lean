/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.NullHomotopic
public import Library.TwoFacetsJointAnyDim.FlagFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

Each face of the flag is in the next one, and after the last index all members are the whole set. Induction on j - i.

=== STATEMENTS
* `flag_mono`: in a complete flag f the face f(i) is in the face f(j) for i <= j.
-/

/-! # Two facets joint any dim: flags grow

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Coo

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Mk (Cov inter_face eq_of_rk)

open PT4.Au (Fl Adj flag_conn)

variable {D : ℕ}

variable {S : Type} [TopologicalSpace S] {V Φ : Type} [Fintype V] [Fintype Φ]

variable {x : S → V → EV (D + 2)} {l : S → Φ → EV (D + 2)} {T : Φ → V → Prop}

theorem flag_mono {y : S} {f : ℕ → Set V} (h : Fl (x y) (D + 2) f) {i j : ℕ} (hij : i ≤ j) : f i ⊆ f j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases q : m < D + 2
    · exact (h.1 m q).2.1.1
    · rw [h.2 (m + 1) (by omega)]; exact Set.subset_univ _

end PT4.Coo
