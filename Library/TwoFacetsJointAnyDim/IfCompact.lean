/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.ElementaryFactors
public import Library.TwoFacetsJointAnyDim.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

Let phi be a form of the face R, and let f be a form that is 0 on Z and positive on the other vertices of R. For a large number N the form f + N phi is 0 on Z and positive on all other vertices.

=== STATEMENTS
* `face_in`: a face of a face is a face.
-/

/-! # Two facets joint any dim: if compact

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Cif

open PT4.Dm PT4.Jc PT4.GConv PT4.Dma PT4.Dma.C1

open PT4.Fp

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.Pa (iv iv_mul mul_iv eqm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv Reg.det)

attribute [local instance] Classical.propDecidable

variable {D : ℕ}

/-! ## 1. Faces of a marked facet -/
/-- a face of a face is a face -/
theorem face_in {U : Type} [Finite U] {m : ℕ} {w : U → Eh m} {R Z : Set U} (hR : Vf w R) (hZ : Z ⊆ R) (f : Dual ℝ (Eh m)) (f0 : ∀ u ∈ Z, f (w u) = 0) (f1 : ∀ u ∈ R, u ∉ Z → 0 < f (w u)) : Vf w Z := by
  obtain ⟨φ, p0, p1⟩ := hR
  obtain ⟨N, hN⟩ := (Set.finite_range fun u => -f (w u) / φ (w u)).bddAbove
  refine ⟨f + (N + 1) • φ, fun u hu => ?_, fun u hu => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, f0 u hu, p0 u (hZ hu), smul_zero, add_zero]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : u ∈ R
    · rw [p0 u h, mul_zero, add_zero]; exact f1 u h hu
    · have a := hN ⟨u, rfl⟩
      have b := p1 u h
      simp only at a
      rw [div_le_iff₀ b] at a; nlinarith

end PT4.Cif
