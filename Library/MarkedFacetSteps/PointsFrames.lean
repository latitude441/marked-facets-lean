/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.JointChoices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
split. Let u = x/|x| for the first column x of B. The first column of tau_u B is -|x| e_1, so det B = -|x| det gamma(B), and gamma(B) is invertible. The first column of B_1 = 1 is e_1, so u_j ≠ e_1, and the u_j are different, since x_i is no positive multiple of x_j. "Only if": apply the continuous map B -> (u_j, gamma(B_j)) to the homotopy. "If": let h_j and G_j be homotopies for (a) and (b). The matrices (h_j | tau_{h_j}^{-1} (0; G_j)) are a homotopy in W_m from one constant to C = (u_j | tau_{u_j}^{-1} (0; gamma(B_j))). Join C to B along the segments (1 - s) C_j + s B_j: the first column is (1 - s + s |x_j|) u_j, a positive multiple of u_j, and gamma is gamma(B_j) at all times, because the last rows of tau_{u_j} X are linear in X. So the segments stay in W_m. Put the two homotopies one after the other.

Definitions. `e1`: The vector e_1. `un`: x/|x|. `cg`: The last three rows and columns of rot u * X. `fcol`: The first column. `gam`: gamma(B): for B = (x | N) the last three rows of tau_x N. `bl`: The block matrix (-1, G). `rinv`: The right inverse: the matrix (u | tau_u^{-1} (0; G)). `NullPts`: The list (u_j), j ≠ j0, of points of S^3 minus e_1 is homotopic to one constant in the space of lists of different points of S^3 minus e_1.

=== STATEMENTS
* rot_spec : Rot u is the least rotation that takes u to -e_1: it is in SO(4), u goes to -e_1, and the vectors that are orthogonal to u and e_1 are fixed
* det_cg : The determinant of a matrix whose first column is c u
* dir_W : The directions of the first columns in a list of W_m
* split : STEP st:split. "A continuous map (1, B_2, ..., B_m): S -> W_m, with x_j the first column of B_j, is homotopic to one constant if and only if (a) (x_2/|x_2|, ..., x_m/|x_m|) is homotopic to one constant in the space C_{m-1} of lists of m - 1 different points of S^3 minus {e_1}, and (b) each gamma(B_j): Note: J is the set of names of the facets, j0 the reference facet (the paper: 1), so the lists of (a) and (b) are over j ≠ j0. The hypotheses say that B is a continuous map to W_m. S is any topological space. `NullW j0 {continuous} B` is the condition that the paper calls homotopic to one constant in W_m. The rotation is given by a formula, and `rot_spec` proves that it is the least rotation of the paper.
-/

/-! # Marked facet steps: points frames

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix unitInterval

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace PL.M5

open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf

/-- the vector e_1 -/
def e1 : EV 4 := ![1, 0, 0, 0]

/-- x/|x| -/
noncomputable def un (x : EV 4) : EV 4 := (√(x ⬝ᵥ x))⁻¹ • x

noncomputable def rot (u : EV 4) : M4 :=
  !![-u 0, -u 1, -u 2, -u 3;
     u 1, 1 - (1 - u 0)⁻¹ * (u 1 * u 1), -((1 - u 0)⁻¹ * (u 1 * u 2)), -((1 - u 0)⁻¹ * (u 1 * u 3));
     u 2, -((1 - u 0)⁻¹ * (u 2 * u 1)), 1 - (1 - u 0)⁻¹ * (u 2 * u 2), -((1 - u 0)⁻¹ * (u 2 * u 3));
     u 3, -((1 - u 0)⁻¹ * (u 3 * u 1)), -((1 - u 0)⁻¹ * (u 3 * u 2)), 1 - (1 - u 0)⁻¹ * (u 3 * u 3)]

/-- the last three rows and columns of rot u * X -/
noncomputable def cg (u : EV 4) (X : M4) : M3 := (rot u * X).submatrix Fin.succ Fin.succ

/-- the first column -/
def fcol (B : M4) : EV 4 := fun a => B a 0

/-- gamma(B): for B = (x | N) the last three rows of tau_x N -/
noncomputable def gam (B : M4) : M3 := cg (un (fcol B)) B

theorem unit_ne {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) : 1 - u 0 ≠ 0 := fun q => h1 (by
  simp only [dotProduct, Fin.sum_univ_four] at h
  have q0 : u 0 = 1 := by linarith
  rw [q0] at h
  have a := mul_self_nonneg (u 1); have b := mul_self_nonneg (u 2); have c := mul_self_nonneg (u 3)
  have a' : u 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have b' : u 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have c' : u 3 = 0 := mul_self_eq_zero.1 (by linarith)
  funext i; fin_cases i; exacts [q0, a', b', c'])

/-- rot u is the least rotation that takes u to -e_1: it is in SO(4), u goes to -e_1, and the vectors that are orthogonal to u and e_1 are fixed -/
theorem rot_spec {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) : rot u * (rot u)ᵀ = 1 ∧ (rot u).det = 1 ∧ rot u *ᵥ u = -e1 ∧ ∀ z : EV 4, u ⬝ᵥ z = 0 → e1 ⬝ᵥ z = 0 → rot u *ᵥ z = z := by
  have e : (1 - u 0)⁻¹ * (1 - u 0) - 1 = 0 := by rw [inv_mul_cancel₀ (unit_ne h h1), sub_self]
  have k : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 - 1 = 0 := by simp only [dotProduct, Fin.sum_univ_four] at h; linarith
  have kr := congrArg (fun q => (1 - u 0)⁻¹ * q) k
  unfold rot
  set r := (1 - u 0)⁻¹
  refine ⟨?_, ?_, ?_, fun z z1 z2 => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j
    · simp; linear_combination k
    · simp; linear_combination r * u 1 * k + u 1 * (1 + u 0) * e
    · simp; linear_combination r * u 2 * k + u 2 * (1 + u 0) * e
    · simp; linear_combination r * u 3 * k + u 3 * (1 + u 0) * e
    · simp; linear_combination r * u 1 * k + u 1 * (1 + u 0) * e
    · simp; linear_combination r ^ 2 * u 1 * u 1 * k + u 1 * u 1 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 1 * u 2 * k + u 1 * u 2 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 1 * u 3 * k + u 1 * u 3 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r * u 2 * k + u 2 * (1 + u 0) * e
    · simp; linear_combination r ^ 2 * u 2 * u 1 * k + u 2 * u 1 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 2 * u 2 * k + u 2 * u 2 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 2 * u 3 * k + u 2 * u 3 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r * u 3 * k + u 3 * (1 + u 0) * e
    · simp; linear_combination r ^ 2 * u 3 * u 1 * k + u 3 * u 1 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 3 * u 2 * k + u 3 * u 2 * (r * (1 + u 0) - 1) * e
    · simp; linear_combination r ^ 2 * u 3 * u 3 * k + u 3 * u 3 * (r * (1 + u 0) - 1) * e
  · simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination (r * u 0 + 1) * k + u 0 * (1 + u 0) * e
  · funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, e1]; linear_combination -k
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, e1]; linear_combination -r * u 1 * k - u 1 * (1 + u 0) * e
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, e1]; linear_combination -r * u 2 * k - u 2 * (1 + u 0) * e
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, e1]; linear_combination -r * u 3 * k - u 3 * (1 + u 0) * e
  · simp only [dotProduct, Fin.sum_univ_four] at z1
    have z0 : z 0 = 0 := by simpa [dotProduct, Fin.sum_univ_four, e1] using z2
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0]; rw [z0] at z1; linear_combination -z1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0]; rw [z0] at z1; linear_combination -r * u 1 * z1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0]; rw [z0] at z1; linear_combination -r * u 2 * z1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0]; rw [z0] at z1; linear_combination -r * u 3 * z1

theorem rot_cont {X : Type} [TopologicalSpace X] {u : X → EV 4} (hu : Continuous u) (h : ∀ x, 1 - u x 0 ≠ 0) : Continuous fun x => rot (u x) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop (disch := assumption)

theorem un_unit {x : EV 4} (h : x ≠ 0) : un x ⬝ᵥ un x = 1 ∧ 0 < √(x ⬝ᵥ x) ∧ x = √(x ⬝ᵥ x) • un x := by
  have p : 0 < x ⬝ᵥ x := lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x) fun q => h (dotProduct_self_eq_zero.1 q.symm)
  have s := Real.sqrt_pos.2 p
  refine ⟨?_, s, ?_⟩
  · unfold un
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
  · unfold un; rw [smul_smul, mul_inv_cancel₀ s.ne', one_smul]

theorem un_smul {u : EV 4} (h : u ⬝ᵥ u = 1) {c : ℝ} (c0 : 0 < c) : un (c • u) = u := by
  unfold un
  rw [dotProduct_smul, smul_dotProduct, h, smul_eq_mul, smul_eq_mul, mul_one, Real.sqrt_mul_self c0.le, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]

theorem un_e1 : un e1 = e1 := by
  have := un_smul (u := e1) (by simp [e1, dotProduct, Fin.sum_univ_four]) one_pos
  rwa [one_smul] at this

theorem un_cont {X : Type} [TopologicalSpace X] {x : X → EV 4} (hx : Continuous x) (h : ∀ z, x z ≠ 0) : Continuous fun z => un (x z) := by
  have q : ∀ z, √(x z ⬝ᵥ x z) ≠ 0 := fun z => (un_unit (h z)).2.1.ne'
  exact ((Real.continuous_sqrt.comp (hx.dotProduct hx)).inv₀ q).smul hx

/-- the determinant of a matrix whose first column is c u -/
theorem det_cg {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) {X : M4} {c : ℝ} (hX : fcol X = c • u) : X.det = -c * (cg u X).det := by
  obtain ⟨-, d, w, -⟩ := rot_spec h h1
  have col : ∀ a, (rot u * X) a 0 = -(c * e1 a) := fun a => by
    have : (rot u *ᵥ fcol X) a = -(c * e1 a) := by rw [hX, mulVec_smul, w]; simp
    exact this
  rw [← one_mul X.det, ← d, ← det_mul, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero, col]
  · simp [e1, cg]
  · rw [col]
    have : e1 i.succ = 0 := by fin_cases i <;> rfl
    rw [this]; ring

/-- the block matrix (-1, G) -/
def bl (G : M3) : M4 := !![-1, 0, 0, 0; 0, G 0 0, G 0 1, G 0 2; 0, G 1 0, G 1 1, G 1 2; 0, G 2 0, G 2 1, G 2 2]

/-- the right inverse: the matrix (u | tau_u^{-1} (0; G)) -/
noncomputable def rinv (u : EV 4) (G : M3) : M4 := (rot u)ᵀ * bl G

theorem rinv_col (u : EV 4) (G : M3) : fcol (rinv u G) = u := by
  funext a
  show ((rot u)ᵀ * bl G) a 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [bl, rot]

theorem cg_rinv {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) (G : M3) : cg u (rinv u G) = G := by
  unfold cg rinv
  rw [← Matrix.mul_assoc, (rot_spec h h1).1, Matrix.one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem bl_cont {X : Type} [TopologicalSpace X] {G : X → M3} (h : ∀ i j, Continuous fun x => G x i j) : Continuous fun x => bl (G x) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [continuous_const, continuous_const, continuous_const, continuous_const, continuous_const, h 0 0, h 0 1, h 0 2, continuous_const, h 1 0, h 1 1, h 1 2, continuous_const, h 2 0, h 2 1, h 2 2]

variable {S J : Type} [TopologicalSpace S]

/-- the list (u_j), j ≠ j0, of points of S^3 minus e_1 is homotopic to one constant in the space of lists of different points of S^3 minus e_1 -/
def NullPts (j0 : J) (u : J → S → EV 4) : Prop :=
  ∃ (K : J → EV 4) (H : J → I × S → EV 4), (∀ j, j ≠ j0 → Continuous (H j)) ∧ (∀ j, j ≠ j0 → ∀ z, H j z ⬝ᵥ H j z = 1 ∧ H j z ≠ e1) ∧ (∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → ∀ z, H i z ≠ H j z) ∧
    (∀ j, j ≠ j0 → ∀ y, H j (0, y) = K j) ∧ ∀ j, j ≠ j0 → ∀ y, H j (1, y) = u j y

theorem fcol_one : fcol 1 = e1 := by funext a; fin_cases a <;> rfl

theorem fcol_ne {X : M4} (h : X.det ≠ 0) : fcol X ≠ 0 := fun q => h (det_eq_zero_of_column_eq_zero 0 fun a => congrFun q a)

/-- the directions of the first columns in a list of W_m -/
theorem dir_W {j0 : J} {B : J → M4} (b1 : B j0 = 1) (b2 : ∀ j, (B j).det ≠ 0) (b3 : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i a 0) ≠ t • fun a => B j a 0) :
    (∀ j, j ≠ j0 → un (fcol (B j)) ⬝ᵥ un (fcol (B j)) = 1 ∧ un (fcol (B j)) ≠ e1) ∧ ∀ i j, i ≠ j → un (fcol (B i)) ≠ un (fcol (B j)) := by
  have v := fun j => un_unit (fcol_ne (b2 j))
  have ne : ∀ i j, i ≠ j → un (fcol (B i)) ≠ un (fcol (B j)) := fun i j ij q => by
    refine b3 i j ij (√(fcol (B i) ⬝ᵥ fcol (B i)) * (√(fcol (B j) ⬝ᵥ fcol (B j)))⁻¹) (mul_pos (v i).2.1 (inv_pos.2 (v j).2.1)) ?_
    show fcol (B i) = _ • fcol (B j)
    conv_lhs => rw [(v i).2.2, q]
    unfold un; rw [smul_smul]
  refine ⟨fun j hj => ⟨(v j).1, fun q => ne j j0 hj (q.trans ?_)⟩, ne⟩
  rw [b1, fcol_one, un_e1]

/-- STEP st:split. "A continuous map (1, B_2, ..., B_m): S -> W_m, with x_j the first column of B_j, is homotopic to one constant if and only if (a) (x_2/|x_2|, ..., x_m/|x_m|) is homotopic to one constant in the space C_{m-1} of lists of m - 1 different points of
S^3 minus {e_1}, and (b) each gamma(B_j):
HAND PROOF. Let u = x/|x| for the first column x of B. The first column of tau_u B is -|x| e_1, so det B = -|x| det gamma(B), and gamma(B) is invertible. The first column of B_1 = 1 is e_1, so u_j ≠ e_1, and the u_j are different, since x_i is no positive multiple of x_j.
"Only if": apply the continuous map B -> (u_j, gamma(B_j)) to the homotopy. "If": let h_j and G_j be homotopies for (a) and (b). The matrices (h_j | tau_{h_j}^{-1} (0; G_j)) are a homotopy in W_m from one constant to C = (u_j | tau_{u_j}^{-1} (0; gamma(B_j))).
Join C to B along the segments (1 - s) C_j + s B_j: the first column is (1 - s + s |x_j|) u_j, a positive multiple of u_j, and gamma is gamma(B_j) at all times, because the last rows of tau_{u_j} X are linear in X. So the segments stay in W_m. Put the two homotopies one after the other.
FIDELITY. J is the set of names of the facets, j0 the reference facet (the paper: 1), so the lists of (a) and (b) are over j ≠ j0. The hypotheses say that B is a continuous map to W_m. S is any topological space. `NullW j0 {continuous} B` is the condition that the paper calls homotopic to one constant in W_m.
The rotation is given by a formula, and `rot_spec` proves that it is the least rotation of the paper. -/
theorem split [Fintype J] (j0 : J) {B : J → S → M4} (hB : ∀ j a b, Continuous fun y => B j y a b) (b1 : ∀ y, B j0 y = 1) (b2 : ∀ j y, (B j y).det ≠ 0) (b3 : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i y a 0) ≠ t • fun a => B j y a 0) :
    NullW j0 {f : I × S → ℝ | Continuous f} B ↔ NullPts j0 (fun j y => un (fcol (B j y))) ∧ ∀ j, j ≠ j0 → NullG {f : I × S → ℝ | Continuous f} fun y => gam (B j y) := by
  classical
  constructor
  · rintro ⟨K, H, h1, h2, h3, h4, h5, h6⟩
    have w := fun z => dir_W (B := fun j => H j z) (h3 z) (fun j => h2 j z) (h4 z)
    have uc : ∀ j, Continuous fun z => un (fcol (H j z)) := fun j => un_cont (continuous_pi fun a => h1 j a 0) fun z => fcol_ne (h2 j z)
    refine ⟨⟨fun j => un (fcol (K j)), fun j z => un (fcol (H j z)), fun j _ => uc j, fun j hj z => (w z).1 j hj, fun i j _ _ ij z => (w z).2 i j ij, fun j _ y => by simp only [h5], fun j _ y => by simp only [h6]⟩, fun j hj => ⟨gam (K j), fun z => gam (H j z), fun a b => ?_, fun z q => ?_, fun y => by simp only [h5], fun y => by simp only [h6]⟩⟩
    · have r := rot_cont (uc j) fun z => unit_ne ((w z).1 j hj).1 ((w z).1 j hj).2
      exact (r.matrix_mul (continuous_matrix fun a b => h1 j a b)).matrix_elem a.succ b.succ
    · have := det_cg ((w z).1 j hj).1 ((w z).1 j hj).2 (un_unit (fcol_ne (h2 j z))).2.2
      exact h2 j z (this.trans (by rw [show cg (un (fcol (H j z))) (H j z) = gam (H j z) from rfl, q, mul_zero]))
  · rintro ⟨⟨K, h, h1, h2, h3, h4, h5⟩, G⟩
    choose! KG G g1 g2 g3 g4 using G
    have w := fun y => dir_W (B := fun j => B j y) (b1 y) (fun j => b2 j y) (b3 y)
    replace h5 : ∀ j, j ≠ j0 → ∀ y, h j (1, y) = un (fcol (B j y)) := h5
    replace g4 : ∀ j, j ≠ j0 → ∀ y, G j (1, y) = gam (B j y) := g4
    -- the first homotopy
    let R : J → I × S → M4 := fun j z => if j = j0 then 1 else rinv (h j z) (G j z)
    have R1 : ∀ j, j ≠ j0 → ∀ z, R j z = rinv (h j z) (G j z) := fun j hj z => ite_eq_right hj
    have R0 : ∀ z, R j0 z = 1 := fun z => ite_eq_left rfl
    have Rf : ∀ j, j ≠ j0 → ∀ z, fcol (R j z) = h j z := fun j hj z => by rw [R1 j hj, rinv_col]
    have Rd : ∀ j z, (R j z).det ≠ 0 := fun j z => by
      by_cases hj : j = j0
      · rw [hj, R0, det_one]; exact one_ne_zero
      · rw [det_cg (h2 j hj z).1 (h2 j hj z).2 ((Rf j hj z).trans (one_smul ℝ _).symm), R1 j hj, cg_rinv (h2 j hj z).1 (h2 j hj z).2]
        exact mul_ne_zero (by norm_num) (g2 j hj z)
    have Rc : ∀ j a b, Continuous fun z => R j z a b := fun j a b => by
      by_cases hj : j = j0
      · have : (fun z => R j z a b) = fun _ => (1 : M4) a b := funext fun z => by rw [hj, R0]
        rw [this]; exact continuous_const
      · have : (fun z => R j z a b) = fun z => rinv (h j z) (G j z) a b := funext fun z => by rw [R1 j hj]
        rw [this]
        exact ((rot_cont (h1 j hj) fun z => unit_ne (h2 j hj z).1 (h2 j hj z).2).matrix_transpose.matrix_mul (bl_cont (g1 j hj))).matrix_elem a b

    have dd : ∀ {u : J → EV 4} {X : J → M4}, (∀ j, j ≠ j0 → u j ⬝ᵥ u j = 1 ∧ u j ≠ e1) → (∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → u i ≠ u j) → X j0 = 1 → (∀ j, j ≠ j0 → ∃ c : ℝ, 0 < c ∧ fcol (X j) = c • u j) →
        ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => X i a 0) ≠ t • fun a => X j a 0 := fun {u X} u1 u2 x1 x2 i j ij t t0 q => by
      have uX : ∀ j, un (fcol (X j)) = if j = j0 then e1 else u j := fun j => by
        split_ifs with hj
        · rw [hj, x1, fcol_one, un_e1]
        · obtain ⟨c, c0, e⟩ := x2 j hj; rw [e, un_smul (u1 j hj).1 c0]
      have q' : un (fcol (X i)) = un (fcol (X j)) := by
        obtain ⟨c, c0, v, hv, e⟩ : ∃ c : ℝ, 0 < c ∧ ∃ v : EV 4, v ⬝ᵥ v = 1 ∧ fcol (X j) = c • v := by
          by_cases hj : j = j0
          · exact ⟨1, one_pos, e1, by simp [e1, dotProduct, Fin.sum_univ_four], by rw [hj, x1, fcol_one, one_smul]⟩
          · obtain ⟨c, c0, e⟩ := x2 j hj; exact ⟨c, c0, _, (u1 j hj).1, e⟩
        rw [show fcol (X i) = t • fcol (X j) from q, e, smul_smul, un_smul hv (mul_pos t0 c0), un_smul hv c0]
      rw [uX, uX] at q'
      by_cases hi : i = j0
      · rw [ite_eq_left hi, ite_eq_right (fun hj => ij (hi.trans hj.symm))] at q'
        exact (u1 j fun hj => ij (hi.trans hj.symm)).2 q'.symm
      · by_cases hj : j = j0
        · rw [ite_eq_right hi, ite_eq_left hj] at q'; exact (u1 i hi).2 q'
        · rw [ite_eq_right hi, ite_eq_right hj] at q'; exact u2 i j hi hj ij q'
    have N : NullW j0 {f : I × S → ℝ | Continuous f} fun j y => R j (1, y) := by
      refine ⟨fun j => if j = j0 then 1 else rinv (K j) (KG j), R, Rc, Rd, R0, fun z => dd (fun j hj => h2 j hj z) (fun i j hi hj ij => h3 i j hi hj ij z) (R0 z) fun j hj => ⟨1, one_pos, by rw [Rf j hj, one_smul]⟩, fun j y => ?_, fun _ _ => rfl⟩
      show R j (0, y) = if j = j0 then 1 else rinv (K j) (KG j)
      by_cases hj : j = j0
      · rw [hj, R0, ite_eq_left rfl]
      · rw [R1 j hj, ite_eq_right hj, h4 j hj, g3 j hj]
    -- the segments
    let Z : J → I × S → M4 := fun j z => (1 - (z.1 : ℝ)) • R j (1, z.2) + (z.1 : ℝ) • B j z.2
    have Z0 : ∀ z, Z j0 z = 1 := fun z => by show (1 - (z.1 : ℝ)) • R j0 (1, z.2) + (z.1 : ℝ) • B j0 z.2 = 1; rw [R0, b1, ← add_smul, sub_add_cancel, one_smul]
    have Zf : ∀ j, j ≠ j0 → ∀ z, ∃ c : ℝ, 0 < c ∧ fcol (Z j z) = c • un (fcol (B j z.2)) := fun j hj z => by
      obtain ⟨-, p, e⟩ := un_unit (fcol_ne (b2 j z.2))
      refine ⟨(1 - (z.1 : ℝ)) + z.1 * √(fcol (B j z.2) ⬝ᵥ fcol (B j z.2)), ?_, ?_⟩
      · rcases z.1.2.1.eq_or_lt with q | q
        · rw [← q]; norm_num
        · have := mul_pos q p; have := z.1.2.2; linarith
      · rw [add_smul, mul_smul, ← e, ← h5 j hj z.2, ← Rf j hj]; rfl
    have Zd : ∀ j z, (Z j z).det ≠ 0 := fun j z => by
      by_cases hj : j = j0
      · rw [hj, Z0, det_one]; exact one_ne_zero
      · obtain ⟨c, c0, e⟩ := Zf j hj z
        obtain ⟨u1, u2⟩ := (w z.2).1 j hj
        have e' : cg (un (fcol (B j z.2))) (Z j z) = gam (B j z.2) := by
          have a1 : cg (un (fcol (B j z.2))) (R j (1, z.2)) = gam (B j z.2) := by
            rw [R1 j hj, h5 j hj, g4 j hj, cg_rinv u1 u2]
          have a2 : ∀ (s t : ℝ) (X Y : M4) (u : EV 4), cg u (s • X + t • Y) = s • cg u X + t • cg u Y := fun s t X Y u => by
            unfold cg; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; rfl
          show cg _ ((1 - (z.1 : ℝ)) • R j (1, z.2) + (z.1 : ℝ) • B j z.2) = _
          rw [a2, a1, show cg (un (fcol (B j z.2))) (B j z.2) = gam (B j z.2) from rfl, ← add_smul, sub_add_cancel, one_smul]
        rw [det_cg u1 u2 e, e', ← g4 j hj z.2]
        exact mul_ne_zero (neg_ne_zero.2 c0.ne') (g2 j hj _)
    refine null_move (PT4.JqE.ct_kcls S) (H := Z) (fun j a b => ?_) Zd Z0 (fun z => dd (fun j hj => (w z.2).1 j hj) (fun i j _ _ ij => (w z.2).2 i j ij) (Z0 z) fun j hj => Zf j hj z) (fun j y => ?_) (fun j y => ?_) N
    · have s : Continuous fun z : I × S => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub s).mul ((Rc j a b).comp (continuous_const.prodMk continuous_snd))).add (s.mul ((hB j a b).comp continuous_snd))
    · show (1 - ((0 : I) : ℝ)) • R j (1, y) + ((0 : I) : ℝ) • B j y = _; simp
    · show (1 - ((1 : I) : ℝ)) • R j (1, y) + ((1 : I) : ℝ) • B j y = _; simp

end PL.M5
