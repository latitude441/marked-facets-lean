/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Heights (4.1) for every n >= 2.
If J is not empty (`PT4.Ch.core`, for each n >= 2): make the fan C-simplicial by a stellar division (`derived`) and subtract the form of one marked cell from the convex function g; let r_j be the form of g on the cell j. For k > 0 small, lam_j - k r_j still satisfy (P). Make the stars of the marked cells small, start with -N (lam_j - k r_j) for N large, and make all cuts (`cutLemma`, by induction on the finite set of cuts) with an error less than k/2: the function is then lam_j - k r_j on the star of j and strictly convex up to a bend of k/2. Add k g: strictly convex, equal to lam_j on the cell j, > 0. If J is empty (`PT4.Ch.coreE`): no condition. If S is empty: only names. The numbers N, k come from finitely many strict inequalities in the class.

Notes on the statements. `HeightsN n` for n >= 2. `GlobCvx` and `CutLemma` are proved for every n (`globCvx`, `cutLemma`). The output contains the separation property `CSi`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `heightsN`
-/

/-! # Marked faces every dim: heights

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Dg

open PT4.Cb

theorem heightsN {n : ℕ} (hn : 2 ≤ n) : HeightsN n := by
  classical
  have GC := globCvx
  have CUT := cutLemma
  intro S F hF J _ U _ q lam hG lF PP
  obtain ⟨W, _, _, v, C, g, c, T, P, G, K, L⟩ := hG
  rcases isEmpty_or_nonempty S with E | E
  · refine ⟨W, inferInstance, inferInstance, v, univ.image c, fun y => isEmptyElim y, c, ⟨fun A hA => ?_, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩, ⟨fun A hA a => ?_, fun y => isEmptyElim y⟩, fun y => isEmptyElim y, ⟨fun j => Finset.mem_image_of_mem _ (mem_univ j), K.2⟩, L, fun A hA => ⟨fun i j w hw hi w' hw' hj => ?_, fun y => isEmptyElim y⟩, fun y => isEmptyElim y, fun y => isEmptyElim y⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA; exact T.cell _ (K.1 j)
    · have : (fun y : S => (isEmptyElim y : Finset W → EV n) A a) = fun _ => 0 := funext fun y => isEmptyElim y
      rw [this]; exact cls_zero hF
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
      have h1 : k = i := by by_contra q; exact Finset.disjoint_left.1 (K.2 k i q) hw hi
      have h2 : k = j := by by_contra q; exact Finset.disjoint_left.1 (K.2 k j q) hw' hj
      exact h1.symm.trans h2
  rcases isEmpty_or_nonempty J with E' | E'
  · obtain ⟨W', i1, i2, v', C', f, c', h1, h2, h3, h4, h5, h6⟩ := PT4.Ch.coreE (J := J) GC hF T P G
    exact ⟨W', i1, i2, v', C', f, c', h1, h2, h3, h4, fun j => isEmptyElim j, h5, fun y j => isEmptyElim j, h6⟩
  · refine PT4.Ch.core GC CUT hF hn T K P G lF (fun y j w hw => ?_) L
    obtain ⟨e, -, e2, e3⟩ := L j
    rw [← e2] at hw
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
    rw [e3 y u]; exact PP y j u

end PT4.Dg
