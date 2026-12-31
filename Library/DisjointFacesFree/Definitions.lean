/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsEverySpace.NearMatrices
public import Library.TwoFacetsJointAnyDim.IfCompact
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointOnlyIf.Pairs
public import Library.MarkedMixCompact.RealizedLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

`rk_joint`: a linear bijection T carries the vectors (1, w(e v)) to positive multiples of the vectors g(v). So it carries the span of the first list onto the span of the second one, and the two spans have the same dimension, a + 1.

=== STATEMENTS
* `FacA a L g`: g lists the vertices of an a-polytope, up to positive factors, in a subspace of dimension a + 1 of R^(D+2), and L is its face list.
* `rk_joint`: the marked vectors of a realization span a space of dimension a + 1.
-/

/-! # Disjoint faces free: definitions

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Noc

export PT4.Dma.C1 (Fc)

end PT4.Noc

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Noc

open PT4.Ari PT4.Dm PT4.Dma.C1

open PT4.Fp (Reg)

open PT4Fin (Eh hom)

variable {D : ℕ}

/-- g lists the vertices of an a-polytope, up to positive factors, in R^(D+2); L is its face list -/
structure FacA (a : ℕ) {V : Type} (L : Set (Set V)) (g : V → EV (D + 2)) : Prop where
  rk : finrank ℝ (Submodule.span ℝ (Set.range g)) = a + 1
  pt : Fc g ∅
  vt : ∀ v, Fc g {v}
  ls : ∀ Z, Fc g Z ↔ Z ∈ L

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V V' X X' : Type} {L : Set (Set V)} {L' : Set (Set V')} {a b : ℕ}

theorem rk_joint {U : Type} {g : V → EV (D + 2)} {w : U → Fin (D + 1) → ℝ} {e : V → U} (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) {k : V → ℝ} (h : ∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) (K : FacA a L g) :
    finrank ℝ (Submodule.span ℝ (Set.range fun v => hom w (e v))) = a + 1 := by
  rw [← K.rk, ← LinearEquiv.finrank_map_eq T, Submodule.map_span, ← Set.range_comp]
  refine congrArg (fun S : Submodule ℝ (EV (D + 2)) => finrank ℝ S) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨v, rfl⟩
    show T (hom w (e v)) ∈ _
    rw [(h v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rintro _ ⟨v, rfl⟩
    have : g v = (k v)⁻¹ • T (hom w (e v)) := by rw [(h v).2, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]
    show g v ∈ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

end

end PT4.Noc
