/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.JoinedFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The two forms of the condition for facets.
l_j is 0 at c_j and at the tail, positive at p; forms that are 0 on the sets phi_i of the corner make the tail triangular. From (r, B) to M_j0: A_j = B_j0^(-1) B_j, and the homotopy H_j0^(-1) H_j; a common invertible matrix keeps the condition on the first columns.

Notes on the statements. No hypothesis on S; the class only needs `FunCls`.

=== STATEMENTS
* `tri_li`: a triangular system of forms
* `mXD_li`: the frame of a list is linearly independent
* `mXD_cls`: the frames have entries in the class
* `nfr_iff`: **THE TWO FORMS OF THE CONDITION**, facets, one choice
-/

/-! # Marked faces every dim: two forms

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1 PT4.Noc

open PT4.Mx (CrnX)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_dot cls_sub cls_sum cls_det mem_congr cls_one cls_zero)

/-- a triangular system of forms -/
theorem tri_li {ι : Type} [Fintype ι] {m : ℕ} (b n : ι → EV m) (o : ι → ℕ) (oi : Function.Injective o) (h0 : ∀ i k, o i < o k → n k ⬝ᵥ b i = 0) (h1 : ∀ k, n k ⬝ᵥ b k ≠ 0) : LinearIndependent ℝ b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! q
  obtain ⟨i, hi⟩ := q
  obtain ⟨k, k1, k2⟩ := Finset.exists_max_image (Finset.univ.filter fun i => c i ≠ 0) o ⟨i, by simpa using hi⟩
  have k1' : c k ≠ 0 := by simpa using k1
  have := congrArg (n k ⬝ᵥ ·) hc
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single k (fun i _ ik => ?_) fun h => absurd (Finset.mem_univ _) h] at this
  · exact (mul_ne_zero k1' (h1 k)) this
  · rcases lt_trichotomy (o i) (o k) with h | h | h
    · rw [h0 i k h, mul_zero]
    · exact absurd (oi h) ik
    · by_contra q
      have := k2 i (by simpa using left_ne_zero_of_mul q); omega

section pt

variable {D : ℕ} {J : Type} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {g : ∀ j, V j → EV (D + 2)} {l : J → EV (D + 2)}

theorem sgD_dot (l : J → EV (D + 2)) (z : EV (D + 2)) : sgD l ⬝ᵥ z = ∑ j, l j ⬝ᵥ z := sum_dotProduct _ _ _

theorem sg_pos (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (j : J) (v : V j) : 0 < sgD l ⬝ᵥ g j v := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  rw [sgD_dot]
  refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, P.p i j hi v⟩
  by_cases h : k = j
  · subst h; exact (P.z k v).ge
  · exact (P.p k j h v).le

theorem nr_dot (n : EV (D + 2)) (j : J) (v : V j) : n ⬝ᵥ nr (sgD l) (g j) v = (sgD l ⬝ᵥ g j v)⁻¹ * (n ⬝ᵥ g j v) := by
  unfold nr; rw [dotProduct_smul, smul_eq_mul]

theorem nr_sg (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (j : J) (v : V j) : sgD l ⬝ᵥ nr (sgD l) (g j) v = 1 := by
  rw [nr_dot]; exact inv_mul_cancel₀ (sg_pos J2 P j v).ne'

theorem ct_dot (n : EV (D + 2)) (j : J) : n ⬝ᵥ ctD l g j = (Fintype.card (V j) : ℝ)⁻¹ * ∑ v, n ⬝ᵥ nr (sgD l) (g j) v := by
  unfold ctD; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]

theorem p_dot (n : EV (D + 2)) : n ⬝ᵥ pD l g = (Fintype.card J : ℝ)⁻¹ * ∑ j, n ⬝ᵥ ctD l g j := by
  unfold pD; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]

theorem ct_sg (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) (j : J) : sgD l ⬝ᵥ ctD l g j = 1 := by
  have := Fintype.card_pos_iff.2 (ne j)
  rw [ct_dot, Finset.sum_congr rfl fun v _ => nr_sg J2 P j v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by exact_mod_cast this.ne')]

theorem p_sg (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) : sgD l ⬝ᵥ pD l g = 1 := by
  rw [p_dot, Finset.sum_congr rfl fun j _ => ct_sg J2 P ne j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by exact_mod_cast (by omega : Fintype.card J ≠ 0))]

theorem nr_l0 (P : PosMD g l) (j : J) (v : V j) : l j ⬝ᵥ nr (sgD l) (g j) v = 0 := by rw [nr_dot, P.z, mul_zero]

theorem ct_l0 (P : PosMD g l) (j : J) : l j ⬝ᵥ ctD l g j = 0 := by rw [ct_dot, Finset.sum_eq_zero fun v _ => nr_l0 P j v, mul_zero]

theorem ct_lp (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) {i j : J} (ij : i ≠ j) : 0 < l i ⬝ᵥ ctD l g j := by
  have h := Fintype.card_pos_iff.2 (ne j)
  rw [ct_dot]
  refine mul_pos (inv_pos.2 (by exact_mod_cast h)) (Finset.sum_pos (fun v _ => ?_) (Finset.univ_nonempty_iff.2 (ne j)))
  rw [nr_dot]; exact mul_pos (inv_pos.2 (sg_pos J2 P j v)) (P.p i j ij v)

theorem p_lp (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) (j : J) : 0 < l j ⬝ᵥ pD l g := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  rw [p_dot]
  refine mul_pos (inv_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card J))) (Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, ct_lp J2 P ne hi.symm⟩)
  by_cases h : j = k
  · subst h; exact (ct_l0 P j).ge
  · exact (ct_lp J2 P ne h).le

variable {dm : J → ℕ} {v : ∀ j, Fin (dm j + 1) → V j}

theorem mXD_sg (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (v : ∀ j, Fin (dm j + 1) → V j) (j : J) (n : Fin (dm j + 1)) : sgD l ⬝ᵥ mXD l g v j n = 0 := by
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  refine Fin.cases ?_ (fun i => ?_) n
  · show sgD l ⬝ᵥ (ctD l g j - pD l g) = 0; rw [dotProduct_sub, ct_sg J2 P ne, p_sg J2 P ne, sub_self]
  · show sgD l ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, nr_sg J2 P, nr_sg J2 P, sub_self]

/-- the frame of a list is linearly independent -/
theorem mXD_li (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) {j : J} {L : Set (Set (V j))} (K : FacA (dm j) L (g j)) (C : CrnX L (v j)) : LinearIndependent ℝ (mXD l g v j) := by
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  obtain ⟨φ, c1, c2, c3⟩ := C
  choose n n0 n1 using fun i => (K.ls (φ i)).2 (c1 i)
  have np : ∀ i u, u ∉ φ i → 0 < n i ⬝ᵥ nr (sgD l) (g j) u := fun i u h => by rw [nr_dot]; exact mul_pos (inv_pos.2 (sg_pos J2 P j u)) (n1 i u h)
  have nz : ∀ i u, u ∈ φ i → n i ⬝ᵥ nr (sgD l) (g j) u = 0 := fun i u h => by rw [nr_dot, n0 i u h, mul_zero]
  refine tri_li _ (Fin.cons (l j) fun i => n i.succ) (Fin.cons (dm j) fun i => i.1) ?_ (fun p q => ?_) fun q => ?_
  · intro p q; refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro; rfl
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := p.2; omega
    · simp only [Fin.cons_succ]; intro h; rw [Fin.ext h]
  · refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro h; exact absurd h (lt_irrefl _)
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
    · intro _
      show l j ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, nr_l0 P, nr_l0 P, sub_self]
    · simp only [Fin.cons_succ]; intro h
      show n q.succ ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, nz _ _ (c3 p.succ q.succ (Fin.succ_lt_succ_iff.2 h)).2, nz _ _ (c3 0 q.succ (Fin.succ_pos q)).2, sub_self]
  · refine Fin.cases ?_ (fun q => ?_) q
    · show l j ⬝ᵥ (ctD l g j - pD l g) ≠ 0
      rw [dotProduct_sub, ct_l0 P, zero_sub]; exact (neg_neg_of_pos (p_lp J2 P ne j)).ne
    · show n q.succ ⬝ᵥ (_ - _) ≠ 0
      rw [dotProduct_sub, nz _ _ (c3 0 q.succ (Fin.succ_pos q)).2, sub_zero]; exact (np _ _ (c2 _)).ne'

end pt

section fam

variable {D : ℕ} {J S : Type} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {g : S → ∀ j, V j → EV (D + 2)} {l : J → S → EV (D + 2)} {dm : J → ℕ}

/-- the frames have entries in the class -/
theorem mXD_cls (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV F fun y => g y j v) (cl : ∀ j, CV F (l j)) (P : ∀ y, PosMD (g y) fun j => l j y) (v : ∀ j, Fin (dm j + 1) → V j) (j : J) (n : Fin (dm j + 1)) : CV F fun y => mXD (fun j => l j y) (g y) v j n := by
  have cs : CV F fun y => sgD fun j => l j y := CV.sum hF cl
  have cn : ∀ j v, CV F fun y => nr (sgD fun j => l j y) (g y j) v := fun j v => cv_smul hF (hF.inv _ (CV.dot hF cs (cg j v)) fun y => (sg_pos J2 (P y) j v).ne') (cg j v)
  have ci : ∀ k : ℕ, (fun _ : S => ((k : ℝ))⁻¹) ∈ F := fun k => mem_congr (PT4.Ch.cq hF ((k : ℚ)⁻¹)) fun _ => by push_cast; rfl
  have cc : ∀ j, CV F fun y => ctD (fun j => l j y) (g y) j := fun j => cv_smul hF (ci _) (CV.sum hF (cn j))
  have cp : CV F fun y => pD (fun j => l j y) (g y) := cv_smul hF (ci _) (CV.sum hF cc)
  refine Fin.cases ?_ (fun i => ?_) n
  · exact cv_sub hF (cc j) cp
  · exact cv_sub hF (cn _ _) (cn _ _)

/-- **THE TWO FORMS OF THE CONDITION**, facets, one choice -/
theorem nfr_iff [Nonempty S] (hF : FunCls F) (hG : FunCls G) (J2 : 2 ≤ Fintype.card J) (j0 : J) (cg : ∀ j v, CV F fun y => g y j v) (cl : ∀ j, CV F (l j)) (P : ∀ y, PosMD (g y) fun j => l j y) {L : ∀ j, Set (Set (V j))} (K : ∀ y j, FacA D (L j) (g y j)) {v : ∀ j, Fin (D + 1) → V j} (C : ∀ j, CrnX (L j) (v j)) :
    NFrAt j0 G g l v ↔ NAtD (dm := fun _ => D) F G g l v := by
  constructor
  · rintro ⟨A, hA, K', H, h1, h2, -, h4, h5, h6⟩
    refine ⟨fun y => mXD (dm := fun _ => D) (fun j => l j y) (g y) v j0, A, fun k a => mXD_cls (dm := fun _ => D) hF J2 cg cl P v j0 k a, fun y => mXD_li (dm := fun _ => D) J2 (P y) (K y j0) (C j0), fun y k => mXD_sg (dm := fun _ => D) J2 (P y) v j0 k, hA, K', H, h1, fun z => ⟨fun j => ?_, fun i j ij => h4 z i j ij⟩, h5, h6⟩
    exact Matrix.linearIndependent_cols_of_det_ne_zero (h2 j z)
  · rintro ⟨r, A, h1, h2, h3, h4, K', H, h5, h6, h7, h8⟩
    have Hd : ∀ j z, (H j z).det ≠ 0 := fun j z => isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 ((h6 z).1 j)))
    have Kd : ∀ j, (K' j).det ≠ 0 := fun j => by rw [← h7 j (Classical.arbitrary S)]; exact Hd _ _
    have Ad : ∀ j y, (A j y).det ≠ 0 := fun j y => by rw [← h8 j y]; exact Hd _ _
    refine ⟨fun j y => (A j0 y)⁻¹ * A j y, fun y j n => ?_, fun j => (K' j0)⁻¹ * K' j, fun j z => (H j0 z)⁻¹ * H j z, fun j a b => PT4.Cnc.c_mul hG (PT4.Cnc.c_inv hG (h5 j0) (Hd j0)) (h5 j) a b, fun j z => ?_, fun z => nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Hd j0 z)), fun z i j ij t t0 q => ?_, fun j y => by simp only [h7], fun j y => by simp only [h8]⟩
    · have e : ∀ n, mXD (dm := fun _ => D) (fun j => l j y) (g y) v j n = ∑ k, A j y k n • r y k := h4 y j
      have e0 : ∀ n, mXD (dm := fun _ => D) (fun j => l j y) (g y) v j0 n = ∑ k, A j0 y k n • r y k := h4 y j0
      rw [e]
      simp only [e0, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]; congr 1
      have : A j0 y * ((A j0 y)⁻¹ * A j y) = A j y := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Ad j0 y)), Matrix.one_mul]
      have := congrFun (congrFun this k) n
      rw [← this, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [det_mul]; refine mul_ne_zero ?_ (Hd j z); rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (Hd j0 z)
    · refine (h6 z).2 i j ij t t0 ?_
      have e : ∀ j, (fun a => ((H j0 z)⁻¹ * H j z) a 0) = (H j0 z)⁻¹ *ᵥ fun a => H j z a 0 := fun j => rfl
      rw [e, e, ← mulVec_smul] at q
      have := congrArg (H j0 z *ᵥ ·) q
      simpa only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Hd j0 z)), one_mulVec] using this

end fam

end PT4.Dw
