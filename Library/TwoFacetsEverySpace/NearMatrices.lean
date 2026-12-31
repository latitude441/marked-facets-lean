/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.ElementaryFactors
public import Library.TwoFacetsEverySpace.FunctionClasses

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Matrices near O(d), triangular matrices, and Q R factors in a class.
`gen_tri`: M = U diag(M_jj), U unipotent. Let U_n be U with the columns from n on replaced by those of 1. Row n of U_n is e_n, so U_(n+1) = (1 + sum_(i<n) U_in E_in) U_n.
 `near_step`: the pairs (A, B) with det A not 0 and A^(-1) B within (1/2)^(D+2) of 1 are an open set that contains (Q, Q) for Q in the compact O(D); take a thickening. Then B = A (A^(-1) B) and `gen_near`.
 `qr_ex`: Gram-Schmidt; each step uses sums, products, inverses of functions without a zero and square roots of positive functions.

Notes on the statements. `Gen` and `Reg` are those of `ElementaryFactors.lean`. No cited theorem.

=== STATEMENTS
* `gen_tri`: a regular upper triangular matrix with a positive diagonal is `Gen` (a finite product of regular elementary factors), every S.
* `Ort`: the orthogonal matrices, as functions of two indices
* `gs_ex`: the columns after Gram-Schmidt, without norms
* `gsw`: the columns after Gram-Schmidt, without norms, as a function of the matrix
* `qf`: the orthogonal factor
* `rf`: the triangular factor
-/

/-! # Two facets every space: near matrices

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Cnc

export PT4.Pa (iv)

end PT4.Cnc

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Cnc

open PT4.Ari PT4.Dm PT4.Cif

open PT4.Fp (Reg)

open PT4.Pa (iv)

open PT4.Fa (Reg.one Reg.zero)

open PT4.Jc (FunCls)

open PT4.Jl (cls_sum cls_dot cls_sub cls_zero cls_one)

variable {D : ℕ}

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem gen_uni {U : Basic E H → Matrix (Fin D) (Fin D) ℝ} (Ur : ∀ i j, Reg E H fun y => U y i j) (h0 : ∀ y i j, j < i → U y i j = 0) (h1 : ∀ y i, U y i i = 1) :
    ∀ n ≤ D, Gen E H fun y => (Matrix.of fun i j => if (j : ℕ) < n then U y i j else if i = j then 1 else 0 : Matrix (Fin D) (Fin D) ℝ) := by
  intro n
  induction n with
  | zero => intro _; convert Gen.one (E := E) (H := H) (D := D) using 1; funext y; ext i j; simp [Matrix.one_apply]
  | succ n ih =>
    intro hn
    let p : Fin D := ⟨n, hn⟩
    have g := (gen_colM (E := E) (H := H) (c := fun y i => if i = p then 0 else U y i p) (fun i => by
      by_cases q : i = p
      · simp only [ite_eq_left q]; exact Reg.zero
      · simp only [ite_eq_right q]; exact Ur i p) p fun y => ite_eq_left rfl).mul (ih (by omega))
    convert g using 1
    funext y; ext i j
    rw [colM_mul]
    simp only [Matrix.of_apply]
    have pv : (p : ℕ) = n := rfl
    rcases lt_trichotomy (j : ℕ) n with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left h, h0 y p j (by rw [Fin.lt_def]; omega), mul_zero, add_zero]
    · have : j = p := Fin.ext h
      subst this
      have n1 : ¬ (p : ℕ) < n := by omega
      have n2 : (p : ℕ) < n + 1 := by omega
      by_cases q : i = p
      · subst q; simp [n1, n2, h1]
      · simp [n1, n2, q]
    · have : p ≠ j := fun q => by rw [← q] at h; omega
      have n1 : ¬ (j : ℕ) < n := by omega
      have n2 : ¬ (j : ℕ) < n + 1 := by omega
      simp [n1, n2, this]

/-- a regular upper triangular matrix with a positive diagonal is a finite product of regular elementary factors -/
theorem gen_tri {M : Basic E H → Matrix (Fin D) (Fin D) ℝ} (Mr : ∀ i j, Reg E H fun y => M y i j) (ht : ∀ y, (M y).BlockTriangular id) (hd : ∀ y i, 0 < M y i i) : Gen E H M := by
  have g1 := gen_uni (U := fun y => Matrix.of fun i j => M y i j / M y j j) (fun i j => (Mr i j).div (Mr j j) fun y => (hd y j).ne') (fun y i j h => by
    show M y i j / _ = 0; rw [ht y h, zero_div]) (fun y i => div_self (hd y i).ne') D le_rfl
  have g2 := g1.mul (Gen.one.dia (fun y j => M y j j) (fun j => Mr j j) hd)
  convert g2 using 1
  funext y; ext i j
  rw [Matrix.mul_one, Matrix.mul_diagonal]
  show _ = (if (j : ℕ) < D then M y i j / M y j j else _) * _
  rw [ite_eq_left j.2, div_mul_cancel₀ _ (hd y j).ne']

end

/-! ## Matrices near the orthogonal group -/
/-- the orthogonal matrices, as functions of two indices -/
def Ort (D : ℕ) : Set (Fin D → Fin D → ℝ) := {q | (Matrix.of q : Matrix (Fin D) (Fin D) ℝ)ᵀ * Matrix.of q = 1}

theorem ort_abs {q : Fin D → Fin D → ℝ} (h : q ∈ Ort D) (i j) : |q i j| ≤ 1 := by
  have e : ∑ k, q k j * q k j = 1 := by
    have := congrFun (congrFun h j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this; exact this
  have := Finset.single_le_sum (f := fun k => q k j * q k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [e] at this
  exact abs_le_one_iff_mul_self_le_one.2 this

/-! ## Gram-Schmidt in a class -/
/-- the columns after Gram-Schmidt, without norms -/
theorem gs_ex (M : Matrix (Fin D) (Fin D) ℝ) (h : M.det ≠ 0) : ∃ w : Fin D → Fin D → ℝ, (∀ j, w j = (fun i => M i j) - ∑ k ∈ Finset.Iio j, ((w k ⬝ᵥ fun i => M i j) * (w k ⬝ᵥ w k)⁻¹) • w k) ∧ (∀ i j, i ≠ j → w i ⬝ᵥ w j = 0) ∧ ∀ j, 0 < w j ⬝ᵥ w j := by
  let f : Fin D → EuclideanSpace ℝ (Fin D) := fun j => WithLp.toLp 2 fun i => M i j
  have li : LinearIndependent ℝ f := by
    have a : LinearIndependent ℝ fun j => (fun i => M i j) := by
      have := Matrix.linearIndependent_cols_of_det_ne_zero h; exact this
    exact a.map' (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  let g := InnerProductSpace.gramSchmidt ℝ f
  have ip : ∀ a b : EuclideanSpace ℝ (Fin D), inner ℝ a b = (WithLp.ofLp a) ⬝ᵥ (WithLp.ofLp b) := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  refine ⟨fun j => WithLp.ofLp (g j), fun j => ?_, fun i j hij => ?_, fun j => ?_⟩
  · have e := InnerProductSpace.gramSchmidt_def'' ℝ f j
    have e2 : g j = f j - ∑ k ∈ Finset.Iio j, (inner ℝ (g k) (f j) / ((‖g k‖ : ℝ) ^ 2)) • g k := by
      rw [eq_sub_iff_add_eq]; exact e.symm
    have e3 := congrArg WithLp.ofLp e2
    rw [WithLp.ofLp_sub, WithLp.ofLp_sum] at e3
    refine e3.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [WithLp.ofLp_smul, ip, ← real_inner_self_eq_norm_sq, ip, div_eq_mul_inv]
  · rw [← ip]; exact InnerProductSpace.gramSchmidt_orthogonal ℝ f hij
  · rw [← ip]; exact real_inner_self_pos.2 (InnerProductSpace.gramSchmidt_ne_zero j li)

open Classical in
/-- the columns after Gram-Schmidt, without norms, as a function of the matrix -/
noncomputable def gsw (M : Matrix (Fin D) (Fin D) ℝ) : Fin D → Fin D → ℝ := if h : M.det ≠ 0 then (gs_ex M h).choose else 0

theorem gsw_spec {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) : (∀ j, gsw M j = (fun i => M i j) - ∑ k ∈ Finset.Iio j, ((gsw M k ⬝ᵥ fun i => M i j) * (gsw M k ⬝ᵥ gsw M k)⁻¹) • gsw M k) ∧ (∀ i j, i ≠ j → gsw M i ⬝ᵥ gsw M j = 0) ∧ ∀ j, 0 < gsw M j ⬝ᵥ gsw M j := by
  have : gsw M = (gs_ex M h).choose := dite_eq_left h
  rw [this]; exact (gs_ex M h).choose_spec

/-- the orthogonal factor -/
noncomputable def qf (M : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => gsw M j i * (√(gsw M j ⬝ᵥ gsw M j))⁻¹

/-- the triangular factor -/
noncomputable def rf (M : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ := (qf M)ᵀ * M

theorem qf_ort {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) : (qf M)ᵀ * qf M = 1 := by
  obtain ⟨-, h2, h3⟩ := gsw_spec h
  ext i j
  have e : ((qf M)ᵀ * qf M) i j = (gsw M i ⬝ᵥ gsw M j) * ((√(gsw M i ⬝ᵥ gsw M i))⁻¹ * (√(gsw M j ⬝ᵥ gsw M j))⁻¹) := by
    rw [Matrix.mul_apply, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [qf, Matrix.transpose_apply, Matrix.of_apply]; ring
  rw [e]
  by_cases q : i = j
  · subst q
    rw [Matrix.one_apply_eq, ← mul_inv, Real.mul_self_sqrt (h3 i).le, mul_inv_cancel₀ (h3 i).ne']
  · rw [Matrix.one_apply_ne q, h2 i j q, zero_mul]

theorem qf_rf {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) : M = qf M * rf M := by
  rw [rf, ← Matrix.mul_assoc, mul_eq_one_comm.1 (qf_ort h), Matrix.one_mul]

theorem rf_ent {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) (i j) : rf M i j = (√(gsw M i ⬝ᵥ gsw M i))⁻¹ * (gsw M i ⬝ᵥ gsw M j + ∑ k ∈ Finset.Iio j, ((gsw M k ⬝ᵥ fun i => M i j) * (gsw M k ⬝ᵥ gsw M k)⁻¹) * (gsw M i ⬝ᵥ gsw M k)) := by
  have e : (fun i => M i j) = gsw M j + ∑ k ∈ Finset.Iio j, ((gsw M k ⬝ᵥ fun i => M i j) * (gsw M k ⬝ᵥ gsw M k)⁻¹) • gsw M k := by
    conv_rhs => rw [(gsw_spec h).1 j]
    abel
  have a : rf M i j = (√(gsw M i ⬝ᵥ gsw M i))⁻¹ * (gsw M i ⬝ᵥ fun i => M i j) := by
    rw [rf, Matrix.mul_apply]
    show _ = _ * ∑ k, gsw M i k * M k j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [qf, Matrix.transpose_apply, Matrix.of_apply]; ring
  rw [a]
  conv_lhs => rw [e]
  rw [dotProduct_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem rf_tri {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) : (rf M).BlockTriangular id := fun i j hij => by
  have hij : j < i := hij
  obtain ⟨-, h2, -⟩ := gsw_spec h
  rw [rf_ent h, h2 i j hij.ne', zero_add, Finset.sum_eq_zero, mul_zero]
  intro k hk
  rw [h2 i k ((Finset.mem_Iio.1 hk).trans hij).ne', mul_zero]

theorem rf_pos {M : Matrix (Fin D) (Fin D) ℝ} (h : M.det ≠ 0) (i) : 0 < rf M i i := by
  obtain ⟨-, h2, h3⟩ := gsw_spec h
  rw [rf_ent h, Finset.sum_eq_zero, add_zero]
  · exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (h3 i))) (h3 i)
  · intro k hk
    rw [h2 i k (Finset.mem_Iio.1 hk).ne', mul_zero]

section

variable {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {M : X → Matrix (Fin D) (Fin D) ℝ} (hM : ∀ i j, (fun y => M y i j) ∈ F) (h0 : ∀ y, (M y).det ≠ 0)

include hF hM h0

theorem gsw_c : ∀ j i, (fun y => gsw (M y) j i) ∈ F := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i
    have e : (fun y => gsw (M y) j i) = fun y => M y i j - ∑ k ∈ Finset.Iio j, ((gsw (M y) k ⬝ᵥ fun i => M y i j) * (gsw (M y) k ⬝ᵥ gsw (M y) k)⁻¹) * gsw (M y) k i := by
      funext y
      have := congrFun ((gsw_spec (h0 y)).1 j) i
      rw [this, Pi.sub_apply, Finset.sum_apply]; rfl
    rw [e]
    refine cls_sub hF (hM i j) (cls_sum hF _ _ fun k hk => ?_)
    have w := ih k (Finset.mem_Iio.1 hk)
    exact hF.mul _ (hF.mul _ (cls_dot hF w fun a => hM a j) _ (hF.inv _ (cls_dot hF w w) fun y => ((gsw_spec (h0 y)).2.2 k).ne')) _ (w i)

theorem qf_c (i j) : (fun y => qf (M y) i j) ∈ F := by
  have w := gsw_c hF hM h0 j
  have p : ∀ y, 0 < gsw (M y) j ⬝ᵥ gsw (M y) j := fun y => (gsw_spec (h0 y)).2.2 j
  exact hF.mul _ (w i) _ (hF.inv _ (hF.sqrt _ (cls_dot hF w w) p) fun y => (Real.sqrt_pos.2 (p y)).ne')

theorem rf_c (i j) : (fun y => rf (M y) i j) ∈ F := by
  simp only [rf, Matrix.mul_apply, Matrix.transpose_apply]
  exact cls_sum hF _ _ fun k _ => hF.mul _ (qf_c hF hM h0 k i) _ (hM k j)

end

end PT4.Cnc
