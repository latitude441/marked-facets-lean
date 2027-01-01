/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Main

/-!
# The shape space of a 3-polytope with a triangular facet is connected

=== HAND PROOF
Each realization has a projective image that is a lifted realization (`normalize`). So the lifted realizations go onto the shape space. They form a cell (`lift_lemma`), and a continuous image of a connected space is connected.
-/

@[expose] public section

open Finset Matrix

namespace LiftLemma

/-- `σ` is induced by a projective map. -/
def IsProjIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- The realizations of `v`. -/
def Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Realization v) :=
  inferInstanceAs (TopologicalSpace {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)})

/-- The shape space: the realizations up to projective maps that keep the names. -/
def ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (ShapeSpace v) :=
  inferInstanceAs (TopologicalSpace (Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)))

variable {I : Type}

/-- `(t, y) ↦ (t, y 0, y 1, - y 2)`. -/
def J : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![z.1, z.2 0, z.2 1, -z.2 2]
  invFun y := (y 0, ![y 1, y 2, -y 3])
  map_add' y z := by funext i; fin_cases i <;> simp; ring
  map_smul' r y := by funext i; fin_cases i <;> simp
  left_inv z := by refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp
  right_inv y := by funext i; fin_cases i <;> simp

theorem J_um (p : I → Fin 3 → ℝ) (v : I) : J (1, p v) = um p v := rfl

/-- Projective equivalence in `ℝ⁴`. -/
theorem proj_of {p q : I → Fin 3 → ℝ} (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (k : I → ℝ) (h : ∀ i, 0 < k i ∧ g (um p i) = k i • um q i) : IsProjIso p q (Equiv.refl I) :=
  ⟨(J.trans g).trans J.symm, k, fun i => ⟨(h i).1, by
    show J.symm (g (J (1, p i))) = _
    rw [J_um, (h i).2, map_smul, ← J_um, LinearEquiv.symm_apply_apply]; rfl⟩⟩

theorem four_norm {x : I → Fin 3 → ℝ} {f0 f1 f2 f3 : Fin 4 → ℝ} (pos : ∀ v, 0 < f0 ⬝ᵥ um x v) (li : LinearIndependent ℝ ![f0, f1, f2, f3]) :
    ∃ g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ v, g (um x v) = (f0 ⬝ᵥ um x v) • um (fun v => ![f1 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f2 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f3 ⬝ᵥ um x v / f0 ⬝ᵥ um x v]) v := by
  have hu := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![f0, f1, f2, f3])).1 li
  have inj : Function.Injective (Matrix.mulVecLin (Matrix.of ![f0, f1, f2, f3])) := Matrix.mulVec_injective_of_isUnit hu
  have e : ∀ v, Matrix.mulVecLin (Matrix.of ![f0, f1, f2, f3]) (um x v) = ![f0 ⬝ᵥ um x v, f1 ⬝ᵥ um x v, f2 ⬝ᵥ um x v, f3 ⬝ᵥ um x v] := fun v => by
    funext i; fin_cases i <;> rfl
  let s : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun y => ![y 0, y 1, y 2, -y 3]
      invFun := fun y => ![y 0, y 1, y 2, -y 3]
      map_add' := fun y z => by funext i; fin_cases i <;> simp; ring
      map_smul' := fun r y => by funext i; fin_cases i <;> simp
      left_inv := fun y => by funext i; fin_cases i <;> simp
      right_inv := fun y => by funext i; fin_cases i <;> simp }
  refine ⟨(LinearEquiv.ofInjectiveEndo _ inj).trans s, fun v => ?_⟩
  show s (Matrix.mulVecLin (Matrix.of ![f0, f1, f2, f3]) (um x v)) = _
  rw [e]
  have n := (pos v).ne'
  have gen : ∀ r0 r1 r2 r3 : ℝ, r0 ≠ 0 → s ![r0, r1, r2, r3] = r0 • (![1, r1 / r0, r2 / r0, -(r3 / r0)] : Fin 4 → ℝ) := fun r0 r1 r2 r3 h => by
    funext i; fin_cases i <;> simp [s] <;> field_simp
  exact gen _ _ _ _ n

theorem proj_norm {x : I → Fin 3 → ℝ} {f0 f1 f2 f3 : Fin 4 → ℝ} (pos : ∀ v, 0 < f0 ⬝ᵥ um x v) (li : LinearIndependent ℝ ![f0, f1, f2, f3]) :
    IsProjIso x (fun v => ![f1 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f2 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f3 ⬝ᵥ um x v / f0 ⬝ᵥ um x v]) (Equiv.refl I) := by
  obtain ⟨g, hg⟩ := four_norm pos li
  exact proj_of g (fun v => f0 ⬝ᵥ um x v) fun v => ⟨pos v, hg v⟩

/-- **The shape space of a `3`-polytope with a triangular facet is connected.** No theorem is cited. -/
theorem triangle_connected [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) : ConnectedSpace (ShapeSpace x) := by
  have := lifted_connected x P a b c ab ac bc f
  refine Function.Surjective.connectedSpace (f := fun p : Lifted x a b c => (Quot.mk _ ⟨p.1, p.2.1⟩ : ShapeSpace x)) (fun z => ?_) (continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _))
  obtain ⟨⟨w, Pw, xw⟩, rfl⟩ := Quot.exists_rep z
  have xw' : ∀ Z, IsFace x Z ↔ IsFace w Z := fun Z => by have := xw Z; rwa [Equiv.coe_refl, Set.image_id] at this
  have fw : IsFacet w {a, b, c} := ⟨(xw' _).1 f.1, f.2.1, fun Z h => f.2.2 Z ((xw' Z).2 h)⟩
  obtain ⟨f0, f1, f2, f3, pos, li, hp⟩ := normalize ab ac bc Pw fw
  exact ⟨⟨_, ⟨hp.1.1, fun Z => (xw' Z).trans (hp.1.2 Z)⟩, hp.2⟩, (Quot.sound (proj_norm pos li)).symm⟩

end LiftLemma
