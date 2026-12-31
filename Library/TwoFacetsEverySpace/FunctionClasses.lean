/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.Rigid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The entries of a product are sums of products. The inverse is the adjugate divided by the determinant, and the class contains the inverse of a function without a zero.

=== STATEMENTS
* `c_mul`: a product of matrices with entries in the class has entries in the class.
* `c_inv`: the inverse of a matrix with entries in the class and determinant not 0 has entries in the class.
-/

/-! # Two facets every space: function classes

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Cnc

open PT4.Dm PT4.Dma.C1 PT4.Ari

open PT4.Jc (FunCls CD CDT)

open PT4.Jl (CV cls_sum cls_det cls_adj cls_dot cls_sub cls_zero cls_one cls_neg)

variable {D : ℕ}

export PT4.Jf (cd_cls)

section

variable {X : Type} {F : Set (X → ℝ)} (hF : FunCls F)

include hF

theorem c_mul {l m n : Type} [Fintype m] {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} (h : ∀ i j, (fun y => A y i j) ∈ F) (h' : ∀ i j, (fun y => B y i j) ∈ F) (i j) : (fun y => (A y * B y) i j) ∈ F := by
  simp only [Matrix.mul_apply]; exact cls_sum hF _ _ fun a _ => hF.mul _ (h i a) _ (h' a j)

theorem c_inv {n : Type} [Fintype n] [DecidableEq n] {A : X → Matrix n n ℝ} (h : ∀ i j, (fun y => A y i j) ∈ F) (h0 : ∀ y, (A y).det ≠ 0) (i j) : (fun y => (A y)⁻¹ i j) ∈ F := by
  have : (fun y => (A y)⁻¹ i j) = fun y => (A y).det⁻¹ * (A y).adjugate i j := by funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]; exact hF.mul _ (hF.inv _ (cls_det hF h) h0) _ (cls_adj hF h i j)

end

end PT4.Cnc
