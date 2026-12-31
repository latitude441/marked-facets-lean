/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.ClosedExtension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Step (G1): the matrices A_j go from the closed set S to the whole space R^k, inside the space W_m.
Extend each entry of H from S x [0,1], a closed set, to R^k x R, and call it H1. Put H2(y,t) = H1(y,t) - H1(y,0) + K. Then H2 = H on S x [0,1], because H(y,0) = K there, and H2(y,0) = K for all y. (So no glueing of two closed sets is needed.) "Outside of W_m" is given by finitely many continuous definable functions n_q = 0: the determinants, and for i, j the number |u|^2|v|^2 - (uv)^2 + |uv| - uv for the first columns u, v. Let B be the set of all y with n_q(y,t) = 0 for some q and some t in [0,1]. B is closed, because [0,1] is compact, and definable. S and B are disjoint. Put chi = d(y,B)/(d(y,B) + d(y,S)) (chi = 1 if B is empty) and A(y) = H2(y, chi(y)). For y in S: chi = 1. For y in B: chi = 0 and the value is K, which is in W_m because S is not empty. For y not in B: the value is in W_m by the definition of B.

Notes on the statements. The four clauses of W_m that are used in 8.2: entries in the class, determinant, directions of the first columns, equality with H(1,y) on S. The clause H(j0) = 1 of `NullW` is not used.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `bd2`: the function that is 0 exactly if two vectors other than 0 have the same direction.
* `Cdf`: continuous and definable
-/

/-! # Marked facets exact: frame extension

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Cb

section dir

variable {n : ℕ}

/-- 0 exactly if u and v have the same direction (u, v not 0) -/
def bd2 (u v : EV n) : ℝ := (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (u ⬝ᵥ v) + (|u ⬝ᵥ v| - u ⬝ᵥ v)

theorem dd_pos {v : EV n} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => h (dotProduct_self_eq_zero.1 q.symm)

theorem bd2_z {u v : EV n} {t : ℝ} (t0 : 0 < t) (h : u = t • v) : bd2 u v = 0 := by
  have : 0 ≤ t * (v ⬝ᵥ v) := mul_nonneg t0.le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  unfold bd2; rw [h]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [abs_of_nonneg this]; ring

theorem bd2_ne {u v : EV n} (hu : u ≠ 0) (hv : v ≠ 0) (h : ∀ t : ℝ, 0 < t → u ≠ t • v) : bd2 u v ≠ 0 := by
  intro e
  have vv := dd_pos hv
  let z : EV n := (v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v
  have hz : z ⬝ᵥ z = (v ⬝ᵥ v) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (u ⬝ᵥ v)) := by
    show ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v u]; ring
  have z0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have a0 : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (u ⬝ᵥ v) := nonneg_of_mul_nonneg_right (by rw [hz] at z0; exact z0) vv
  have b0 : 0 ≤ |u ⬝ᵥ v| - u ⬝ᵥ v := sub_nonneg.2 (le_abs_self _)
  have e' : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (u ⬝ᵥ v) + (|u ⬝ᵥ v| - u ⬝ᵥ v) = 0 := e
  have a1 : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (u ⬝ᵥ v) = 0 := by linarith
  have b1 : 0 ≤ u ⬝ᵥ v := by have := abs_nonneg (u ⬝ᵥ v); linarith
  rw [a1, mul_zero] at hz
  have hz' : (v ⬝ᵥ v) • u = (u ⬝ᵥ v) • v := sub_eq_zero.1 (dotProduct_self_eq_zero.1 hz)
  have e2 : u = ((u ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v := by
    rw [mul_comm, ← smul_smul, ← hz', smul_smul, inv_mul_cancel₀ vv.ne', one_smul]
  rcases b1.eq_or_lt with q | q
  · rw [← q, zero_mul, zero_smul] at e2; exact hu e2
  · exact h _ (mul_pos q (inv_pos.2 vv)) e2

end dir

section cdf

variable {k : Type}

/-- continuous and definable -/
def Cdf (f : (k → ℝ) → ℝ) : Prop := Continuous f ∧ DF f

theorem Cdf.add {f g : (k → ℝ) → ℝ} (h : Cdf f) (h' : Cdf g) : Cdf fun y => f y + g y := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem Cdf.sub {f g : (k → ℝ) → ℝ} (h : Cdf f) (h' : Cdf g) : Cdf fun y => f y - g y := ⟨h.1.sub h'.1, h.2.sub h'.2⟩

theorem Cdf.mul {f g : (k → ℝ) → ℝ} (h : Cdf f) (h' : Cdf g) : Cdf fun y => f y * g y := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem Cdf.abs {f : (k → ℝ) → ℝ} (h : Cdf f) : Cdf fun y => |f y| := ⟨h.1.abs, h.2.abs⟩

theorem Cdf.sum {ι : Type} (T : Finset ι) {f : ι → (k → ℝ) → ℝ} (h : ∀ i, Cdf (f i)) : Cdf fun y => ∑ i ∈ T, f i y := ⟨by have := fun i => (h i).1; fun_prop, DF.sum T fun i => (h i).2⟩

theorem Cdf.dot {n : ℕ} {u v : (k → ℝ) → EV n} (h : ∀ i, Cdf fun y => u y i) (h' : ∀ i, Cdf fun y => v y i) : Cdf fun y => u y ⬝ᵥ v y := Cdf.sum _ fun i => (h i).mul (h' i)

theorem Cdf.comp {j : Type} [Finite j] {g : (j → ℝ) → ℝ} (h : Cdf g) {f : j → (k → ℝ) → ℝ} (hf : ∀ i, Cdf (f i)) : Cdf fun y => g fun i => f i y := ⟨h.1.comp (continuous_pi fun i => (hf i).1), h.2.comp fun i => (hf i).2⟩

theorem Cdf.crd (i : k) : Cdf fun y : k → ℝ => y i := ⟨continuous_apply i, DF.crd i⟩

theorem Cdf.con {a : ℝ} (h : IsAlgebraic ℚ a) : Cdf fun _ : k → ℝ => a := ⟨continuous_const, DF.con h⟩

theorem Cdf.cu {f : (k → ℝ) → ℝ} (h : Cdf f) : (fun y : Rn k => f y.1) ∈ Cu k := ⟨h.1.comp continuous_subtype_val, f, h.2, fun _ => rfl⟩

theorem Cdf.of {f : Rn k → ℝ} (h : f ∈ Cu k) : Cdf fun y => f ⟨y, trivial⟩ := by
  obtain ⟨c, f', d, e⟩ := h
  refine ⟨c.comp (Continuous.subtype_mk continuous_id _), ?_⟩
  have : (fun y => f ⟨y, trivial⟩) = f' := funext fun y => (e ⟨y, trivial⟩).symm
  rw [this]; exact d

theorem Cdf.det {ι : Type} [Fintype ι] [DecidableEq ι] {M : (k → ℝ) → Matrix ι ι ℝ} (h : ∀ i j, Cdf fun y => M y i j) : Cdf fun y => (M y).det :=
  Cdf.of (f := fun y : Rn k => (M y.1).det) (cls_det (cd_cls _) fun i j => (h i j).cu)

end cdf

end PT4.Cb
