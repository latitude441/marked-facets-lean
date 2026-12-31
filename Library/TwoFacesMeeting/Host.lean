/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Tops
public import Library.DisjointFacesFree.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

Let a linear bijection T carry the vectors (1, w(e v)) of the marked face to positive multiples of the vectors g(v). A form of a face of w restricts to the marked face and goes along T to a form of g. In the other direction, a form of a face of g goes back along T to a form on the marked face, and a face of a face is a face (`face_in`).

=== STATEMENTS
* `mark_face`: for a set Z of names of the marked face, e(Z) is a face of the realization w if and only if Z is in the face list of g.
-/

/-! # Two faces meeting: host

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Dma.C1 PT4.Noc

open PT4.Fp (Reg)

open PT4.GConv (Vf isFace_vf)

open PT4Fin (Eh hom)

variable {D : ℕ}

/-- a marked face in one realization: its faces -/
theorem mark_face {U V : Type} [Finite U] {a : ℕ} {L : Set (Set V)} {g : V → EV (D + 2)} (hL : FacA a L g) {w : U → Fin (D + 1) → ℝ} {e : V → U} (ei : Function.Injective e) (hR : Vf (hom w) (Set.range e))
    (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) {k : V → ℝ} (hT : ∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) (Z : Set V) : Vf (hom w) (e '' Z) ↔ Z ∈ L := by
  rw [← hL.ls]
  have val : ∀ (q : EV (D + 2)) v, (vd q).comp T.toLinearMap (hom w (e v)) = k v * (q ⬝ᵥ g v) := fun q v => by
    show q ⬝ᵥ T (hom w (e v)) = _
    rw [(hT v).2, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro ⟨φ, p0, p1⟩
    have e1 : ∀ z, (vd (dv (φ.comp T.symm.toLinearMap))).comp T.toLinearMap z = φ z := fun z => by
      show dv (φ.comp T.symm.toLinearMap) ⬝ᵥ T z = _
      rw [dv_dot]; show φ (T.symm (T z)) = _; rw [T.symm_apply_apply]
    refine ⟨dv (φ.comp T.symm.toLinearMap), fun v hv => ?_, fun v hv => ?_⟩
    · have := p0 (e v) ⟨v, hv, rfl⟩
      rw [← e1, val] at this
      exact (mul_eq_zero.1 this).resolve_left (hT v).1.ne'
    · have := p1 (e v) fun ⟨v', h1, h2⟩ => hv (ei h2 ▸ h1)
      rw [← e1, val] at this
      exact (mul_pos_iff_of_pos_left (hT v).1).1 this
  · rintro ⟨q, q0, q1⟩
    refine PT4.Cif.face_in hR (Set.image_subset_range e Z) ((vd q).comp T.toLinearMap) ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; rw [val, q0 v hv, mul_zero]
    · rintro _ ⟨v, rfl⟩ hv
      rw [val]; exact mul_pos (hT v).1 (q1 v fun h => hv ⟨v, h, rfl⟩)

end PT4.Fac
