/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.Shear

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

The frame map of a pair does not depend on the choices.
The form that is 0 on g' and positive on g is unique up to a positive factor (`mult`), so a change of the forms multiplies the frame by a positive function (`sim_pos`: the segment to 1). A change of the corner: `cor_sim`. Then `nullG_change`. M has its entries in F by `frm_rel`; it is unique, because the frame of a corner is independent.

Notes on the statements. Exactly "the homotopy class does not depend on the choices", with the correction that it is meant up to diag(s,1,1) on the left and diag(s',1,1) on the right: a corner with the other orientation changes the sign of det. The property "null-homotopic" does not depend on the choices. No condition on S. No cited theorem.

=== STATEMENTS
* frm_change, nfr_all, nfr_iff : The frame map of a pair does not depend on the choices.
* form_sim : Two choices of the forms, the same corner
-/

/-! # Two facets joint: any choice

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Jf PT4.GConv PT4.Ari

section

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5}

/-- two choices of the forms, the same corner -/
theorem form_sim [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) {l1 l2 m1 m2 : S → EV 5} (r1 : CV F l1) (s1 : CV F m1)
    (ps : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) (pt : ∀ y, Pos2 (g y) (g' y) (m1 y) (m2 y)) (a b c d : V) : Sim G (fun y => frm (l1 y) (g y) a b c d) fun y => frm (m1 y) (g y) a b c d := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨v0⟩ := fac_ne' (K y0)
  have m0 : ∀ y v, m1 y ⬝ᵥ g y v ≠ 0 := fun y v => ((pt y).a1 v).ne'
  have ex : ∀ y v, nr (m1 y) (g y) v = ((l1 y ⬝ᵥ g y v0) * (m1 y ⬝ᵥ g y v0)⁻¹) • nr (l1 y) (g y) v := fun y v => by
    obtain ⟨c, hc⟩ := mult (K' y) (ps y).symm v0 (ψ := vd (m1 y)) fun v => (pt y).b1 v
    have e : ∀ z, m1 y ⬝ᵥ z = c * (l1 y ⬝ᵥ z) := fun z => LinearMap.congr_fun hc z
    have c0 : c ≠ 0 := fun q => m0 y v (by rw [e, q, zero_mul])
    have a0 := ((ps y).a1 v0).ne'
    have a1 := ((ps y).a1 v).ne'
    unfold nr; rw [smul_smul, e, e]; congr 1; field_simp
  refine sim_pos h (r := fun y => (l1 y ⬝ᵥ g y v0) * (m1 y ⬝ᵥ g y v0)⁻¹) (h.hF.mul _ (CV.dot h.hF r1 (gr v0)) _ (h.hF.inv _ (CV.dot h.hF s1 (gr v0)) fun y => m0 y v0)) (fun y => mul_pos ((ps y).a1 v0) (inv_pos.2 ((pt y).a1 v0))) fun y j => ?_
  unfold frm
  fin_cases j <;> simp [ex, smul_sub]

/-- **THE COMPARISON.** Two choices of the forms and of the corners for one family of pairs: M0 = P^-1 M Q; P is joined to diag(s,1,1), Q to diag(s',1,1), s, s' = 1 or -1 -/
theorem frm_change [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y))
    {l1 l2 m1 m2 : S → EV 5} (r1 : CV F l1) (r2 : CV F l2) (s1 : CV F m1) (s2 : CV F m2) (ps : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) (pt : ∀ y, Pos2 (g y) (g' y) (m1 y) (m2 y))
    {a b c d p q r t : V} {A B A1 B1 : Ft L} {a' b' c' d' p' q' r' t' : V'} {A' B' A1' B1' : Ft L'}
    (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') (D : Cor (fun (f : Ft L) v => v ∈ f.1) p q r t A1 B1) (D' : Cor (fun (f : Ft L') v => v ∈ f.1) p' q' r' t' A1' B1')
    {M M0 : S → M3} (e : ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) (e0 : ∀ y j, frm (m2 y) (g' y) p' q' r' t' j = ∑ i, M0 y i j • frm (m1 y) (g y) p q r t i) :
    ∃ (s s' : ℝ) (P Q : S → M3), (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧ Nul G s P ∧ Nul G s' Q ∧ (∀ y j, frm (m1 y) (g y) p q r t j = ∑ i, P y i j • frm (l1 y) (g y) a b c d i) ∧
      (∀ y j, frm (m2 y) (g' y) p' q' r' t' j = ∑ i, Q y i j • frm (l2 y) (g' y) a' b' c' d' i) ∧ (∀ y, M0 y = (P y)⁻¹ * M y * Q y) ∧ (NullG G M ↔ NullG G M0) ∧
      (∀ i j, (fun y => M y i j) ∈ F) ∧ (∀ y, (M y).det ≠ 0) ∧ Hgl G (fun y => Js s * M y * Js s') M0 := by
  have X := (cor_sim h gr r1 K (fun y => (ps y).a1) C D).trans h.hG (form_sim h gr K K' r1 s1 ps pt p q r t)
  have Y := (cor_sim h gr' r2 K' (fun y => (ps y).b2) C' D').trans h.hG (form_sim h gr' K' K r2 s2 (fun y => (ps y).symm) (fun y => (pt y).symm) p' q' r' t')
  have li : ∀ y, LinearIndependent ℝ (frm (l1 y) (g y) a b c d) := fun y => frm_li (K y) (ps y).a1 C
  obtain ⟨s, s', P, Q, hs, hs', hp, hq, x, y, z⟩ := nullG_change li X Y e e0
  obtain ⟨M', n1, n2, n3⟩ := frm_rel h.hF gr gr' K K' r1 r2 ps C C'
  have MM : M' = M := by
    funext y; ext i j
    have z : ∑ i, (M' y i j - M y i j) • frm (l1 y) (g y) a b c d i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← n3, ← e, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (li y) _ z i)
  subst MM
  refine ⟨s, s', P, Q, hs, hs', hp, hq, x, y, z, ⟨nullG_change' h.hG hp hq z, fun m => ?_⟩, n1, n2, hgl_change h n1 n2 hs hp hq z⟩
  have : ∀ y, M' y = P y * M0 y * (Q y)⁻¹ := fun y => by
    have a := nullG_det hp.nullG y; have b := nullG_det hq.nullG y
    show M' y = P y * M0 y * (Q y)⁻¹
    rw [z, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 a), Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 b), Matrix.mul_one]
  rw [funext this]; exact nullG_mul h.hG (nullG_mul h.hG hp.nullG m) (nullG_inv h.hG hq.nullG)

/-- **EACH CHOICE.** If one choice of the forms and corners has a null-homotopic frame map, then each choice has one. S any set -/
theorem nfr_all (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (N : NFr F G L L' g g')
    {m1 m2 : S → EV 5} (s1 : CV F m1) (s2 : CV F m2) (pt : ∀ y, Pos2 (g y) (g' y) (m1 y) (m2 y)) {p q r t : V} {A1 B1 : Ft L} {p' q' r' t' : V'} {A1' B1' : Ft L'}
    (D : Cor (fun (f : Ft L) v => v ∈ f.1) p q r t A1 B1) (D' : Cor (fun (f : Ft L') v => v ∈ f.1) p' q' r' t' A1' B1') {M0 : S → M3} (e0 : ∀ y j, frm (m2 y) (g' y) p' q' r' t' j = ∑ i, M0 y i j • frm (m1 y) (g y) p q r t i) : NullG G M0 := by
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', e, n⟩ := N
  rcases isEmpty_or_nonempty S with o | o
  · exact ⟨1, fun _ => 1, fun i j => by show (fun _ => (1 : M3) i j) ∈ G; rw [Matrix.one_apply]; split_ifs; exacts [cls_one h.hG, cls_zero h.hG], fun x => (o.false x.2).elim, fun y => (o.false y).elim, fun y => (o.false y).elim⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := frm_change h gr gr' K K' r1 r2 s1 s2 ps pt C C' D D' e e0
    exact k.1 n

/-- NFr is the statement for ONE choice; it is equivalent to the statement for EVERY choice (S not empty, one choice exists by frame_ex) -/
theorem nfr_iff [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2) :
    NFr F G L L' g g' ↔ ∀ (m1 m2 : S → EV 5) (p q r t : V) (A1 B1 : Ft L) (p' q' r' t' : V') (A1' B1' : Ft L') (M0 : S → M3), CV F m1 → CV F m2 → (∀ y, Pos2 (g y) (g' y) (m1 y) (m2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) p q r t A1 B1 → Cor (fun (f : Ft L') v => v ∈ f.1) p' q' r' t' A1' B1' → (∀ y j, frm (m2 y) (g' y) p' q' r' t' j = ∑ i, M0 y i j • frm (m1 y) (g y) p q r t i) → NullG G M0 := by
  refine ⟨fun N m1 m2 p q r t A1 B1 p' q' r' t' A1' B1' M0 s1 s2 pt D D' e0 => nfr_all h gr gr' K K' N s1 s2 pt D D' e0, fun H => ?_⟩
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', -, -, e⟩ := frame_ex h.hF gr gr' K K' P
  exact ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', e, H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1 r2 ps C C' e⟩

end

end PT4.Jl
