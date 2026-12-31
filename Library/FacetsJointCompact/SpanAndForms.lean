/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.OneStepSlab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

Let phi be a form other than 0 that is 0 on the vectors x_u, u in Z. The forms that are 0 on these vectors are the annihilator of their span W, a space of dimension n - dim W that contains phi. Each such form is a multiple of phi exactly if this dimension is 1.

=== STATEMENTS
* `spn_ann`: each form that is 0 on Z is a multiple of phi if and only if the rank of the vectors of Z is n - 1.
-/

/-! # Facets joint compact: span and forms

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Fdm

/-! ## 2. Rank and facets -/
theorem spn_ann {n : ℕ} {U : Type} (x : U → EV n) (Z : Set U) (φ : Dual ℝ (EV n)) (h0 : φ ≠ 0) (hz : ∀ u ∈ Z, φ (x u) = 0) :
    (∀ D : Dual ℝ (EV n), (∀ u ∈ Z, D (x u) = 0) → ∃ c : ℝ, D = c • φ) ↔ finrank ℝ (Submodule.span ℝ (x '' Z)) + 1 = n := by
  have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (x '' Z))
  rw [finrank_fin_fun] at k
  have mem : ∀ D : Dual ℝ (EV n), D ∈ (Submodule.span ℝ (x '' Z)).dualAnnihilator ↔ ∀ u ∈ Z, D (x u) = 0 := fun D => by
    rw [Submodule.mem_dualAnnihilator]
    refine ⟨fun h u hu => h _ (Submodule.subset_span ⟨u, hu, rfl⟩), fun h w hw => ?_⟩
    have : Submodule.span ℝ (x '' Z) ≤ LinearMap.ker D := Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)
    exact this hw
  have hφ : Submodule.span ℝ {φ} ≤ (Submodule.span ℝ (x '' Z)).dualAnnihilator := by
    rw [Submodule.span_singleton_le_iff_mem, mem]; exact hz
  have f1 : finrank ℝ (Submodule.span ℝ {φ}) = 1 := finrank_span_singleton h0
  constructor
  · intro h
    have : (Submodule.span ℝ (x '' Z)).dualAnnihilator = Submodule.span ℝ {φ} := le_antisymm (fun D hD => by
      obtain ⟨c, rfl⟩ := h D ((mem D).1 hD); exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hφ
    rw [this, f1] at k; exact k
  · intro h D hD
    have : Submodule.span ℝ {φ} = (Submodule.span ℝ (x '' Z)).dualAnnihilator := Submodule.eq_of_le_of_finrank_eq hφ (by rw [f1]; omega)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (this ▸ (mem D).2 hD); exact ⟨c, hc.symm⟩

end PT4.Jp
