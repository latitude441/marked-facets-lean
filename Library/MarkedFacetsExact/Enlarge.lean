/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.EnlargeOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The end theorem: `Enlarge_of` (lemmas 5.1 and 5.2).
S empty: all clauses are empty, and there is a slab between each two lists. S not empty: induction on I. I empty: one step `grow1` with w = a ray of the cell j0 and gam = 0. I + {i}: one step with w_i, then the induction for the new system with pp + gam_i w_i. (P) is kept: the forms lam_j and lam_j - lam_k are put in the list of the forms that stay positive. Slabs are joined with `Slab.trans` (2 <= n). Last clause: pp = the sum of beta_u q_u with beta > 0 is an inner point of the old cell.

Notes on the statements. `Heights` gives a new convex function after each point, so each step has one cut; the conclusion is the same. The end theorem has exactly the type `PT4.Cb.Enlarge_of`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `emF`: over the empty S each function is in the class
* `emSlab`: over the empty S there is a slab between each two lists
* `ins_sum`: a sum of the generators with positive coefficients is an inner point
-/

/-! # Marked facets exact: enlarge

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

section

variable {S : Type} {F : Set (S → ℝ)}

/-- over the empty S each function is in the class -/
theorem emF [IsEmpty S] (hF : FunCls F) (f : S → ℝ) : f ∈ F := by
  rw [Subsingleton.elim f fun _ => 0]; exact cls_zero hF

/-- over the empty S there is a slab between each two lists -/
theorem emSlab [IsEmpty S] (hF : FunCls F) {n : ℕ} (h : S → EV n) {V V' : Type} [Fintype V] [Fintype V'] (D : S → V → EV n) (D' : S → V' → EV n) : Slab F h D D' := by
  refine ⟨V ⊕ V', Bool, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun b w => match b, w with | true, .inl _ => True | false, .inr _ => True | _, _ => False, Sum.inl, Sum.inr, true, false,
    ⟨fun y => isEmptyElim y, fun y => isEmptyElim y, fun _ _ => emF hF _, fun _ _ => emF hF _⟩, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y, ?_, ?_, by simp, fun _ => id, Sum.inl_injective, Sum.inr_injective⟩
  · rintro (v | v)
    · exact ⟨fun _ => ⟨v, rfl⟩, fun _ => trivial⟩
    · exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
  · rintro (v | v)
    · exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
    · exact ⟨fun _ => ⟨v, rfl⟩, fun _ => trivial⟩

/-- a sum of the generators with positive coefficients is an inner point -/
theorem ins_sum {n : ℕ} {V : Type} [Fintype V] {x : V → EV n} (h0 : ∀ m : EV n, (∀ v, m ⬝ᵥ x v = 0) → m = 0) {b : V → ℝ} (b0 : ∀ v, 0 < b v) : Ins x (∑ v, b v • x v) := fun m m0 hm => by
  obtain ⟨v, hv⟩ : ∃ v, m ⬝ᵥ x v ≠ 0 := by by_contra q; push Not at q; exact m0 (h0 m q)
  rw [dotProduct_sum]
  exact Finset.sum_pos' (fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (b0 v).le (hm v)) ⟨v, mem_univ _, by rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (b0 v) (lt_of_le_of_ne (hm v) hv.symm)⟩

end

end PT4.Cg
