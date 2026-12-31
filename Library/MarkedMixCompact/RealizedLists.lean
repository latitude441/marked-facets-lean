/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedMixCompact.TwoPolygons
public import Library.MarkedMixCompact.OnlyIf
public import Library.FacetsJointCompact.AllChoices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Realized families have `FacX`, so the half "only if" holds for every choice of forms and corners.
(1) f is a form for the face Z of F, n a form for F; f + N n for large N is a form for Z. (2) Forms go along a linear bijection, positive factors do not change signs. (3) Take the realization Q_y of the class y itself. (4) Insertion.

Notes on the statements. No cited theorem.

=== STATEMENTS
* `face_face`: a face of a face is a face.
-/

/-! # Marked mix compact: realized lists

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Jk

export PT4.Jl (Fc)

end PT4.Jk

open Matrix unitInterval Module Function

namespace PT4.Jk

open PT4.GConv (Vf rk isFace_vf)

open PT4.Jc

open PT4.Jl PT4.Dm PT4.Fp PT4.Jf PT4.Mf PT4.Mx

open PT4.Ari (Basic)

open PT4Fin (Eh hom)

theorem face_face {U W A : Type} [Finite U] [AddCommGroup A] [Module ℝ A] {x : U → A} {e : W → U} (hF : Vf x (Set.range e)) {Z : Set W} (h : Vf (fun w => x (e w)) Z) : Vf x (e '' Z) := by
  obtain ⟨n, n0, n1⟩ := hF
  obtain ⟨f, f0, f1⟩ := h
  obtain ⟨N, hN⟩ := (Set.finite_range fun u => -f (x u) / n (x u)).bddAbove
  refine ⟨f + (N + 1) • n, ?_, fun u hu => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    show f _ + (N + 1) * n _ = 0
    rw [f0 w hw, n0 _ ⟨w, rfl⟩, mul_zero, add_zero]
  · show 0 < f _ + (N + 1) * n _
    by_cases q : u ∈ Set.range e
    · obtain ⟨w, rfl⟩ := q
      rw [n0 _ ⟨w, rfl⟩, mul_zero, add_zero]
      exact f1 w fun hw => hu ⟨w, hw, rfl⟩
    · have np := n1 u q
      have := (div_le_iff₀ np).1 (hN ⟨u, rfl⟩)
      linarith

theorem vf_tr {W A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {g : W → A} {h : W → B} (T : A →ₗ[ℝ] B) {k : W → ℝ} (hT : ∀ v, 0 < k v ∧ T (g v) = k v • h v) {Z : Set W} (H : Vf h Z) : Vf g Z := by
  obtain ⟨f, f0, f1⟩ := H
  refine ⟨f.comp T, fun v hv => ?_, fun v hv => ?_⟩
  · show f (T (g v)) = 0; rw [(hT v).2, map_smul, f0 v hv, smul_zero]
  · show 0 < f (T (g v)); rw [(hT v).2, map_smul]; exact mul_pos (hT v).1 (f1 v hv)

theorem tr_symm {W A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {g : W → A} {h : W → B} (T : A ≃ₗ[ℝ] B) {k : W → ℝ} (hT : ∀ v, 0 < k v ∧ T (g v) = k v • h v) : ∀ v, 0 < (k v)⁻¹ ∧ T.symm (h v) = (k v)⁻¹ • g v := fun v =>
  ⟨inv_pos.2 (hT v).1, by rw [LinearEquiv.symm_apply_eq, map_smul, (hT v).2, smul_smul, inv_mul_cancel₀ (hT v).1.ne', one_smul]⟩

theorem rank_tr {W A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {g : W → A} {h : W → B} (T : A ≃ₗ[ℝ] B) {k : W → ℝ} (hT : ∀ v, 0 < k v ∧ T (g v) = k v • h v) :
    finrank ℝ (Submodule.span ℝ (Set.range h)) = finrank ℝ (Submodule.span ℝ (Set.range g)) := by
  have e : Submodule.span ℝ (Set.range h) = (Submodule.span ℝ (Set.range g)).map T.toLinearMap := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have : h v = (k v)⁻¹ • T (g v) := by rw [(hT v).2, smul_smul, inv_mul_cancel₀ (hT v).1.ne', one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show T (g v) ∈ _
      rw [(hT v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  rw [e]; exact LinearEquiv.finrank_map_eq T _

end PT4.Jk
