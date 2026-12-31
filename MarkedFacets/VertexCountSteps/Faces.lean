/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Main
public import MarkedFacets.VertexCountSteps.Gluing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# One marked face, with every large number of vertices

Source. The proof of Theorem K in Section 5 of the paper.

=== HAND PROOF
The case j = d - 1 (`facet_occursLarge`) is the proof of Theorem A (i) for one marked facet, with `famFacetLarge` (`Gluing.lean`), which gives exactly n vertices for each large n. The case j < d - 1 (`down_one`, `down_to`): the pyramids over the F_y are a regular family of realizations of the pyramid over G, and the marked face of the case j + 1 contains the marked face F_y. The polytope does not change, so n₀ does not change. `face_occursLarge` has the two cases together.

=== FIDELITY
The definitions are those of `Library/FaceExactDim/Defs.lean`. `VertexCounts.lean` has the statement with the definitions of `Challenge.lean`, and compares it with the printed theorem. No cited theorem.
-/

open MvPolynomial Module

namespace PT4.Hd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G PT4.GConv

/-- `FaceOccurs j d` WITH EXACT NUMBERS: "for every N, more than N vertices" is replaced by "for every n from some number on, exactly n vertices" -/
def FaceOccursLarge (j d : ℕ) : Prop := ∀ (I : Type) [Finite I] (g : I → Fin j → ℝ), IsPolytope g →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : S → Real g), Basic S → S.Nonempty → (∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : I → V) (Th : Cls v ≃ₜ S), Fintype.card V = n ∧ IsPolytope v ∧ IsFaceMap F v e Th

/-- one marked facet: the proof of `one_facet_dim`, part (i), with `famFacetLarge` in the place of `famFacetAll` -/
theorem facet_occursLarge (D : ℕ) (hD : 3 ≤ D) : FaceOccursLarge D (D + 1) := by
  intro I _ g hg ν _ S F hS hne hF
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite I
  obtain ⟨E, P, hS⟩ := hS
  have hS : S = PT4.Ari.Basic E P := hS
  subst hS
  obtain ⟨n0, H⟩ := PT4.Fdm.famFacetLarge D hD ν E P hne I (fun y => (F y).1) (fun y => (F y).2.1) (same F).2 hF
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨V, fV, Q, e, a0, a1, a2, -, -, a5, -, -, a8⟩ := H n hn
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨Θ, b1, b2⟩ := a8 ⟨y0, hy0⟩
  refine ⟨V, fV, Q ⟨y0, hy0⟩, e, Θ, a0, a1 _, b1, b1.fields, fun w => ?_⟩
  have h := (b2 w _).1 rfl
  exact facet_face_dim (a5 _ V w.1 (Equiv.refl V) (proj_comb h) h)

/-- one dimension down: a pyramid over the family; the polytope and the number n₀ do not change -/
theorem FaceOccursLarge.down_one {j d : ℕ} (H : FaceOccursLarge (j + 1) d) : FaceOccursLarge j d := by
  intro I _ g hg ν _ S F hS hne hF
  obtain ⟨n0, H0⟩ := H (Option I) (pyr g) (poly_pyr hg) ν S (fun y => pyrR (F y)) hS hne (fun o a => by
    have c0 : Reg (Subtype.val : S → ν → ℝ) fun _ => (0 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 0
    have c1 : Reg (Subtype.val : S → ν → ℝ) fun _ => (1 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 1
    rcases o with _ | i <;> refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa [pyrR, pyr] using c1
    · simpa [pyrR, pyr] using c0
    · simpa [pyrR, pyr] using c0
    · simpa [pyrR, pyr] using hF i a)
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨V, fV, v, e, Th, a0, a1, a2, a3, a4⟩ := H0 n hn
  exact ⟨V, fV, v, e ∘ some, Th, a0, a1, a2, a3, fun w => PT4.Fd.FaceAs.trans (ε := some) (e := e) (faceAs_pyr _) (a4 w)⟩

theorem FaceOccursLarge.down_to {j d : ℕ} (k : ℕ) (H : FaceOccursLarge (j + k) d) : FaceOccursLarge j d := by
  induction k with
  | zero => exact H
  | succ k ih => exact ih (FaceOccursLarge.down_one H)

/-- one marked face of any dimension j < d, for each d ≥ 4, with every large number of vertices -/
theorem face_occursLarge {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) : FaceOccursLarge j d := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  exact FaceOccursLarge.down_to (D - j) (by rw [Nat.add_sub_cancel' (by omega)]; exact facet_occursLarge D (by omega))

end PT4.Hd
