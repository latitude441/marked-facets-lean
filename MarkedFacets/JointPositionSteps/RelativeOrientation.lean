/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.AnyDimensions
public import MarkedFacets.JointPositionSteps.Formulas

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The words of the statement, and the relative orientation as the sign of the frames.

Scale all vectors to sigma = 1 (positive factors). Subtract the row x_0 = g_i(v_0): side(g_i; q) = det(q - x_0, x_0, x_1 - x_0, ..). All rows but the first are zeros of l_i; so for two first rows u, w the numbers l_i(w) det(u, ..) and l_i(u) det(w, ..) are equal. With u = q - x_0, l_i(u) > 0, and w = c_i - p, l_i(w) = -l_i(p) < 0, the side is a positive multiple of -det(c_i - p, x_0, ..) = det(x_0, c_i - p, x_1 - x_0, ..) = det A_i det(x_0, r). The last factor is the same for every vector with sigma = 1, so it occurs in the product for i and j as a square. A linear bijection T multiplies both sides by det T, so the product by (det T)^2; positive factors stay positive.

=== STATEMENTS
Definitions Marked, Possible, FullSet, SemiAlgF, side, ori, SameOri: the words of the end theorem. `ori_eq`: for forms l in position (`PosMD`), a basis r of sigma = 0 and the square matrices A_i, A_j of the frames of two marked facets in the basis r, ori(g; i, j) = c det A_i det A_j with c > 0. `ori_same`: for two families in one joint class the numbers ori differ by a positive factor.

=== FIDELITY
The relative orientation is given by determinants of the vectors themselves, with no forms; `ori_eq` compares it with the frames, so it does not depend on the forms. No published theorem is a hypothesis.
-/

open Matrix Module

set_option linter.unusedSectionVars false

namespace PT4.Jp
open PT4.Dm PT4.Dw
open PT4.Mx (CrnX)
open PT4.Noc (FacA)
open PT4.Dma.C1 (nr)
open PT4.Sa (SemiAlg)

/-! ## 1. The definitions of the statement -/

section defs
variable {D : ℕ} {J : Type} {V : J → Type}

/-- P is a (D+1)-polytope and e marks in it pairwise disjoint faces of the dimensions dm j with the face lists L j -/
def Marked (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) {U : Type} (P : U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U) : Prop :=
  PU6.IsPolytope P ∧ MkdD P dm e ∧ ∀ j Y, PU6.IsFace P (e j '' Y) ↔ Y ∈ L j

/-- g is possible: it is the joint position of the marked faces of SOME polytope -/
def Possible (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U), Marked L dm P e ∧ JointMD g P e

/-- Z is the FULL set of the joint positions of the marked faces, over ALL realizations of ONE polytope -/
def FullSet (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (Z : Set (∀ j, V j → EV (D + 2))) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U), Marked L dm P e ∧
    ∀ g, g ∈ Z ↔ ∃ w : U → Fin (D + 1) → ℝ, PU6.IsPolytope w ∧ PU6.IsCombIso P w (Equiv.refl U) ∧ JointMD g w e

/-- Z is semialgebraic over the rational numbers, in the coordinates of all vectors of the lists -/
def SemiAlgF (Z : Set (∀ j, V j → EV (D + 2))) : Prop :=
  SemiAlg {x : (Σ j, V j) × Fin (D + 2) → ℝ | (fun j v a => x (⟨j, v⟩, a)) ∈ Z}

/-- the determinant with the rows q, g (v 0), .., g (v D) -/
noncomputable def side {W : Type} (g : W → EV (D + 2)) (v : Fin (D + 1) → W) (q : EV (D + 2)) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons q fun i => g (v i)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)

/-- the relative orientation of the marked facets i and j at the vertex flags v and v': the sign of this number -/
noncomputable def ori (g : ∀ j, V j → EV (D + 2)) (i j : J) (v : Fin (D + 1) → V i) (v' : Fin (D + 1) → V j) : ℝ :=
  side (g i) v (g j (v' 0)) * side (g j) v' (g i (v 0))

/-- any two marked facets have the same relative orientation in all members of Z -/
def SameOri (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (Z : Set (∀ j, V j → EV (D + 2))) : Prop :=
  ∀ i j, i ≠ j → dm i = D → dm j = D → ∀ (v : Fin (D + 1) → V i) (v' : Fin (D + 1) → V j), CrnX (L i) v → CrnX (L j) v' →
    ∀ g ∈ Z, ∀ h ∈ Z, (0 < ori g i j v v' ↔ 0 < ori h i j v v')
end defs

/-! ## 2. Rows that a form annihilates -/

/-- all rows orthogonal to one vector that is not 0 -/
theorem det_z {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} (w0 : w ≠ 0) (h : ∀ i, w ⬝ᵥ M i = 0) : M.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, w0, funext fun i => by show M i ⬝ᵥ w = 0; rw [dotProduct_comm]; exact h i⟩

section row
variable {n : ℕ} (R : Fin n → Fin (n + 1) → ℝ)

/-- the determinant as a function of the first row -/
noncomputable def dr (u : Fin (n + 1) → ℝ) : ℝ := Matrix.det (Matrix.of (Fin.cons u R) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

theorem dr_up (u : Fin (n + 1) → ℝ) : (Matrix.of (Fin.cons u R) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = (Matrix.of (Fin.cons 0 R) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateRow 0 u := by
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Matrix.updateRow_self]; rfl
  · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]; rfl
theorem dr_add (u v : Fin (n + 1) → ℝ) : dr R (u + v) = dr R u + dr R v := by
  unfold dr; rw [dr_up, Matrix.det_updateRow_add, ← dr_up, ← dr_up]
theorem dr_smul (c : ℝ) (u : Fin (n + 1) → ℝ) : dr R (c • u) = c * dr R u := by
  unfold dr; rw [dr_up, Matrix.det_updateRow_smul, ← dr_up]
theorem dr_z {w : Fin (n + 1) → ℝ} (w0 : w ≠ 0) (h : ∀ i, w ⬝ᵥ R i = 0) {u : Fin (n + 1) → ℝ} (hu : w ⬝ᵥ u = 0) : dr R u = 0 :=
  det_z w0 fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [hu, h i]
/-- two forms with the same zeros -/
theorem dr_two {w : Fin (n + 1) → ℝ} (w0 : w ≠ 0) (h : ∀ i, w ⬝ᵥ R i = 0) (u v : Fin (n + 1) → ℝ) : (w ⬝ᵥ v) * dr R u = (w ⬝ᵥ u) * dr R v := by
  have := dr_z R w0 h (u := (w ⬝ᵥ v) • u + (-(w ⬝ᵥ u)) • v) (by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring)
  rw [dr_add, dr_smul, dr_smul] at this; linarith
end row

/-! ## 3. The determinants and the frames -/
section frame
variable {D : ℕ} {J : Type} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {g : ∀ j, V j → EV (D + 2)} {l : J → EV (D + 2)}

/-- the frame of the list j at a corner with a + 1 names -/
noncomputable def fra (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (j : J) {a : ℕ} (w : Fin (a + 1) → V j) : Fin (a + 1) → EV (D + 2) :=
  Fin.cons (ctD l g j - pD l g) fun i : Fin a => nr (sgD l) (g j) (w i.succ) - nr (sgD l) (g j) (w 0)

theorem fra_eq {dm : J → ℕ} (v : ∀ j, Fin (dm j + 1) → V j) (j : J) : mXD l g v j = fra l g j (v j) := rfl

theorem side_eq (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) {i j : J} (ij : i ≠ j) (w : Fin (D + 1) → V i) (u : V j) {r : Fin (D + 1) → EV (D + 2)} (r0 : ∀ k, sgD l ⬝ᵥ r k = 0)
    {A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ n, fra l g i w n = ∑ k, A k n • r k) {X : EV (D + 2)} (hX : sgD l ⬝ᵥ X = 1) : ∃ c : ℝ, 0 < c ∧ side (g i) w (g j u) = c * (A.det * dr r X) := by
  let x : Fin (D + 1) → EV (D + 2) := fun n => nr (sgD l) (g i) (w n)
  let q : EV (D + 2) := nr (sgD l) (g j) u
  let y : Fin D → EV (D + 2) := fun n => x n.succ - x 0
  let e : EV (D + 2) := ctD l g i - pD l g
  have sg := sg_pos J2 P
  have li0 : l i ≠ 0 := fun h => by have := P.p i j ij u; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this
  have s0 : sgD l ≠ 0 := fun h => by have := sg j u; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this
  -- the positive factors
  have h1 : side (g i) w (g j u) = ((sgD l ⬝ᵥ g j u) * ∏ n, (sgD l ⬝ᵥ g i (w n))) * (Matrix.of (Fin.cons q x) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).det := by
    have := Matrix.det_mul_column (Fin.cons (sgD l ⬝ᵥ g j u) fun n => sgD l ⬝ᵥ g i (w n) : Fin (D + 2) → ℝ) (Matrix.of (Fin.cons q x) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)
    rw [Fin.prod_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    rw [← this]
    unfold side; congr 1; ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · show g j u b = (sgD l ⬝ᵥ g j u) * ((sgD l ⬝ᵥ g j u)⁻¹ * g j u b)
      rw [mul_inv_cancel_left₀ (sg j u).ne']
    · show g i (w a) b = (sgD l ⬝ᵥ g i (w a)) * ((sgD l ⬝ᵥ g i (w a))⁻¹ * g i (w a) b)
      rw [mul_inv_cancel_left₀ (sg i _).ne']
  -- subtract the row x 0
  have h2 : (Matrix.of (Fin.cons q x) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).det = dr (Fin.cons (x 0) y : Fin (D + 1) → EV (D + 2)) (q - x 0) := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 1 (Fin.cons 0 fun _ => 1) : Fin (D + 2) → ℝ) 1 rfl fun a b => ?_
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · show q b = (q - x 0) b + 1 * x 0 b; simp
    · show x 0 b = x 0 b + 0 * x 0 b; simp
    · show x a.succ b = (x a.succ - x 0) b + 1 * x 0 b; simp
  -- the first row q - x 0 against the first row e
  have lx : ∀ n, l i ⬝ᵥ x n = 0 := fun n => nr_l0 P i _
  have h3 := dr_two (Fin.cons (x 0) y : Fin (D + 1) → EV (D + 2)) li0 (fun n => by
    refine Fin.cases ?_ (fun n => ?_) n
    · exact lx 0
    · show l i ⬝ᵥ (x n.succ - x 0) = 0; rw [dotProduct_sub, lx, lx, sub_zero]) (q - x 0) e
  have a1 : 0 < l i ⬝ᵥ (q - x 0) := by
    rw [dotProduct_sub, lx, sub_zero]; show 0 < l i ⬝ᵥ nr (sgD l) (g j) u; rw [nr_dot]; exact mul_pos (inv_pos.2 (sg j u)) (P.p i j ij u)
  have a2 : l i ⬝ᵥ e = -(l i ⬝ᵥ pD l g) := by show l i ⬝ᵥ (ctD l g i - pD l g) = _; rw [dotProduct_sub, ct_l0 P, zero_sub]
  have a3 := p_lp J2 P ne i
  -- exchange of the rows e and x 0
  have h4 : dr (Fin.cons (x 0) y : Fin (D + 1) → EV (D + 2)) e = -dr (Fin.cons e y : Fin (D + 1) → EV (D + 2)) (x 0) := by
    have := Matrix.det_permute (Equiv.swap (0 : Fin (D + 2)) 1) (Matrix.of (Fin.cons (x 0) (Fin.cons e y : Fin (D + 1) → EV (D + 2))) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)
    rw [Equiv.Perm.sign_swap (by simp)] at this
    have t : (Matrix.of (Fin.cons (x 0) (Fin.cons e y : Fin (D + 1) → EV (D + 2))) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).submatrix (Equiv.swap (0 : Fin (D + 2)) 1) id = Matrix.of (Fin.cons e (Fin.cons (x 0) y : Fin (D + 1) → EV (D + 2))) := by
      ext a b
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_left]; rfl
      · rw [Matrix.submatrix_apply, show (Fin.succ (0 : Fin (D + 1))) = 1 from rfl, Equiv.swap_apply_right]; rfl
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => by simpa using congrArg Fin.val h)]; rfl
    rw [t] at this
    unfold dr; rw [this]; simp
  -- the rows of the frame in the basis r
  have h5 : dr (Fin.cons e y : Fin (D + 1) → EV (D + 2)) (x 0) = A.det * dr r (x 0) := by
    have : (Matrix.of (Fin.cons (x 0) (Fin.cons e y : Fin (D + 1) → EV (D + 2))) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) = em 0 Aᵀ * Matrix.of (Fin.cons (x 0) r) := by
      ext a b
      refine Fin.cases ?_ (fun n => ?_) a
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [em_00, em_0s, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul]; rfl
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [em_s0, em_ss, zero_mul, zero_add]
        have := congrFun (hA n) b
        rw [Finset.sum_apply] at this
        exact this
    unfold dr; rw [this, det_mul, em_det, det_transpose]
  have h6 : dr r (x 0) = dr r X := by
    have hx : sgD l ⬝ᵥ x 0 = 1 := nr_sg J2 P i _
    have := dr_two r s0 r0 (x 0) X
    rwa [hX, hx, one_mul, one_mul] at this
  refine ⟨((sgD l ⬝ᵥ g j u) * ∏ n, (sgD l ⬝ᵥ g i (w n))) * ((l i ⬝ᵥ (q - x 0)) / (l i ⬝ᵥ pD l g)), mul_pos (mul_pos (sg j u) (Finset.prod_pos fun n _ => sg i _)) (div_pos a1 a3), ?_⟩
  rw [h1, h2, ← h6, ← h5]
  rw [a2, h4] at h3
  have h7 : dr (Fin.cons (x 0) y : Fin (D + 1) → EV (D + 2)) (q - x 0) = (l i ⬝ᵥ (q - x 0)) / (l i ⬝ᵥ pD l g) * dr (Fin.cons e y : Fin (D + 1) → EV (D + 2)) (x 0) := by
    field_simp; linarith
  rw [h7]; ring

theorem dr_ne {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) {σ : EV (D + 2)} (r0 : ∀ k, σ ⬝ᵥ r k = 0) {X : EV (D + 2)} (hX : σ ⬝ᵥ X = 1) : dr r X ≠ 0 := by
  have : LinearIndependent ℝ (Fin.cons X r : Fin (D + 2) → EV (D + 2)) := by
    refine linearIndependent_finCons.2 ⟨hr, fun q => ?_⟩
    have key : Submodule.span ℝ (Set.range r) ≤ LinearMap.ker (dotProductBilin ℝ ℝ σ) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact r0 k
    have : σ ⬝ᵥ X = 0 := key q
    rw [hX] at this; exact one_ne_zero this
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 this))

/-- THE RELATIVE ORIENTATION IS THE SIGN OF THE FRAMES: in one basis r of sigma = 0 -/
theorem ori_eq (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) {i j : J} (ij : i ≠ j) (w : Fin (D + 1) → V i) (w' : Fin (D + 1) → V j) {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) (r0 : ∀ k, sgD l ⬝ᵥ r k = 0)
    {A B : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ n, fra l g i w n = ∑ k, A k n • r k) (hB : ∀ n, fra l g j w' n = ∑ k, B k n • r k) : ∃ c : ℝ, 0 < c ∧ ori g i j w w' = c * (A.det * B.det) := by
  have hX := p_sg J2 P ne
  obtain ⟨c, c0, hc⟩ := side_eq J2 P ne ij w (w' 0) r0 hA hX
  obtain ⟨c', c0', hc'⟩ := side_eq J2 P ne ij.symm w' (w 0) r0 hB hX
  have d := dr_ne hr r0 hX
  refine ⟨c * c' * (dr r (pD l g) * dr r (pD l g)), mul_pos (mul_pos c0 c0') (mul_self_pos.2 d), ?_⟩
  unfold ori; rw [hc, hc']; ring

/-- the relative orientation is one for a joint class -/
theorem ori_same {g h : ∀ j, V j → EV (D + 2)} (H : SameJD g h) (i j : J) (w : Fin (D + 1) → V i) (w' : Fin (D + 1) → V j) : ∃ c : ℝ, 0 < c ∧ ori g i j w w' = c * ori h i j w w' := by
  obtain ⟨T, k, hk⟩ := H
  let M := LinearMap.toMatrix' T.toLinearMap
  have hM : ∀ z, M *ᵥ z = T z := fun z => by simpa [M] using congrFun (LinearMap.toMatrix'_mulVec T.toLinearMap) z
  have dM : M.det ≠ 0 := fun q => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    rw [hM] at hv; exact v0 (T.map_eq_zero_iff.1 hv)
  have key : ∀ (i j : J) (w : Fin (D + 1) → V i) (u : V j), side (g i) w (g j u) * M.det = (k j u * ∏ n, k i (w n)) * side (h i) w (h j u) := fun i j w u => by
    have := Matrix.det_mul_column (Fin.cons (k j u) fun n => k i (w n) : Fin (D + 2) → ℝ) (Matrix.of (Fin.cons (h j u) fun n => h i (w n)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)
    rw [Fin.prod_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    unfold side
    rw [← this, ← det_transpose M, ← det_mul]
    congr 1; ext a b
    have e : ∀ z : EV (D + 2), (∑ c, z c * Mᵀ c b) = T z b := fun z => by
      rw [← hM]; show _ = ∑ c, M b c * z c; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun a => ?_) a
    · refine (e (g j u)).trans ?_; rw [(hk j u).2]; rfl
    · refine (e (g i (w a))).trans ?_; rw [(hk i _).2]; rfl
  refine ⟨(M.det * M.det)⁻¹ * ((k j (w' 0) * ∏ n, k i (w n)) * (k i (w 0) * ∏ n, k j (w' n))), ?_, ?_⟩
  · exact mul_pos (inv_pos.2 (mul_self_pos.2 dM)) (mul_pos (mul_pos (hk _ _).1 (Finset.prod_pos fun n _ => (hk _ _).1)) (mul_pos (hk _ _).1 (Finset.prod_pos fun n _ => (hk _ _).1)))
  · have a := key i j w (w' 0)
    have b := key j i w' (w 0)
    unfold ori
    have : side (g i) w (g j (w' 0)) * side (g j) w' (g i (w 0)) = (M.det * M.det)⁻¹ * ((side (g i) w (g j (w' 0)) * M.det) * (side (g j) w' (g i (w 0)) * M.det)) := by field_simp
    rw [this, a, b]; ring
end frame

end PT4.Jp
