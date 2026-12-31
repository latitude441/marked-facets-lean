/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.FrameExtension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

`eps_ex`: take e = 1/(1 + sum of (b_i^2 + 1)/a_i). Then d b_i <= d (b_i^2 + 1) < a_i for 0 < d <= e.
`cs_lt`: this is the inequality of Cauchy and Schwarz. Equality with u.v > 0 holds only if u and v have the same direction.
`pick_e`: extend the inverse of the size on the closed set S to a function f of the class on R^s, and take 1/(1/e1 + f^2 + 1).

Notes on the statements. `pick_e` has the extension from a closed set as its hypothesis `Tie`; it is proved in `Library/MarkedFacetsExact/ClosedExtension.lean`.

=== STATEMENTS
* `alg_nat`: 1/N is algebraic.
* `eps_ex`: one positive function of the class is small enough for finitely many strict inequalities.
* `cu_res`: the restriction to S of a function of the class on R^s is in the class on S.
* `cs_lt`: u.v < |u| |v| if u and v are not 0 and do not have the same direction.
* `pick_e`: one positive function of the class on R^s is at most a given one on R^s and at most a given one on S.
-/

/-! # Marked facets exact: good system

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Cb

export PT4.Jl (Good)

export PT4.Jl (dl)

end PT4.Cb

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Ca unitInterval

open PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cb

section tools

variable {S : Type} {F : Set (S → ℝ)}

theorem alg_nat (N : ℕ) : IsAlgebraic ℚ ((N : ℝ)⁻¹) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((N : ℚ)⁻¹)

/-- one size for finitely many strict inequalities -/
theorem eps_ex (hF : FunCls F) {ι : Type} [Fintype ι] {α β : ι → S → ℝ} (ha : ∀ i, α i ∈ F) (hb : ∀ i, β i ∈ F) (a0 : ∀ i y, 0 < α i y) :
    ∃ e ∈ F, (∀ y, 0 < e y) ∧ ∀ i y (d : ℝ), 0 < d → d ≤ e y → d * β i y < α i y := by
  let r : ι → S → ℝ := fun i y => (β i y * β i y + 1) * (α i y)⁻¹
  have rF : ∀ i, r i ∈ F := fun i => hF.mul _ (hF.add _ (hF.mul _ (hb i) _ (hb i)) _ (cls_one hF)) _ (hF.inv _ (ha i) fun y => (a0 i y).ne')
  have r0 : ∀ i y, 0 < r i y := fun i y => mul_pos (by nlinarith [mul_self_nonneg (β i y)]) (inv_pos.2 (a0 i y))
  have s0 : ∀ y, 0 < 1 + ∑ i, r i y := fun y => add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (r0 i y).le)
  refine ⟨fun y => (1 + ∑ i, r i y)⁻¹, hF.inv _ (hF.add _ (cls_one hF) _ (cls_sum hF _ _ fun i _ => rF i)) fun y => (s0 y).ne', fun y => inv_pos.2 (s0 y), fun i y d d0 de => ?_⟩
  have h1 : d * (1 + ∑ i, r i y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show d ≤ (1 + ∑ i, r i y)⁻¹ from de) (s0 y).le
    rwa [inv_mul_cancel₀ (s0 y).ne'] at this
  have h2 : r i y ≤ ∑ i, r i y := Finset.single_le_sum (f := fun i => r i y) (fun i _ => (r0 i y).le) (mem_univ i)
  have h3 : d * r i y < 1 := by nlinarith [mul_le_mul_of_nonneg_left h2 d0.le]
  have h4 : r i y * α i y = β i y * β i y + 1 := inv_mul_cancel_right₀ (a0 i y).ne' _
  calc d * β i y ≤ d * (β i y * β i y + 1) := mul_le_mul_of_nonneg_left (by nlinarith [mul_self_nonneg (β i y - 1)]) d0.le
    _ = (d * r i y) * α i y := by rw [← h4]; ring
    _ < 1 * α i y := mul_lt_mul_of_pos_right h3 (a0 i y)
    _ = α i y := one_mul _

end tools

/-! ## (G2), (G3) -/
theorem cu_res {s : Type} {S : Set (s → ℝ)} {f : Rn s → ℝ} (h : f ∈ Cu s) : (fun y : S => f ⟨y.1, trivial⟩) ∈ CD S := by
  obtain ⟨c, f', d, e⟩ := h
  exact ⟨c.comp (continuous_subtype_val.subtype_mk _), f', d, fun y => e ⟨y.1, trivial⟩⟩

theorem cs_lt {n : ℕ} {u v : EV n} (hu : u ≠ 0) (hv : v ≠ 0) (h : ∀ t : ℝ, 0 < t → u ≠ t • v) : u ⬝ᵥ v < √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  have U := dd_pos hu; have V := dd_pos hv
  rcases le_or_gt (u ⬝ᵥ v) 0 with x | x
  · exact lt_of_le_of_lt x (mul_pos (Real.sqrt_pos.2 U) (Real.sqrt_pos.2 V))
  · have cs : (u ⬝ᵥ v) * (u ⬝ᵥ v) ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ u v
      simpa only [dotProduct, sq] using this
    have ne := bd2_ne hu hv h
    unfold bd2 at ne; rw [abs_of_pos x, sub_self, add_zero] at ne
    rw [← Real.sqrt_mul U.le]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq]; exact lt_of_le_of_ne cs fun q => ne (by rw [q, sub_self])

/-- one size over R^s, below a size over S -/
theorem pick_e (hT : Tie) {s : Type} [Fintype s] {S : Set (s → ℝ)} (cl : IsClosed S) (dS : Dn fun y => y ∈ S) {e1 : Rn s → ℝ} (h1 : e1 ∈ Cu s) (p1 : ∀ y, 0 < e1 y) {e2 : S → ℝ} (h2 : e2 ∈ CD S) (p2 : ∀ y, 0 < e2 y) :
    ∃ e ∈ Cu s, (∀ y, 0 < e y) ∧ (∀ y, e y ≤ e1 y) ∧ ∀ y : S, e ⟨y.1, trivial⟩ ≤ e2 y := by
  have hF : FunCls (Cu s) := cd_cls _
  obtain ⟨f, f1, f2⟩ := hT s S cl dS _ ((cd_cls S).inv _ h2 fun y => (p2 y).ne')
  have pos : ∀ y, 0 < (e1 y)⁻¹ + f y * f y + 1 := fun y => by have := inv_pos.2 (p1 y); nlinarith [mul_self_nonneg (f y)]
  refine ⟨fun y => ((e1 y)⁻¹ + f y * f y + 1)⁻¹, hF.inv _ (hF.add _ (hF.add _ (hF.inv _ h1 fun y => (p1 y).ne') _ (hF.mul _ f1 _ f1)) _ (cls_one hF)) fun y => (pos y).ne', fun y => inv_pos.2 (pos y), fun y => ?_, fun y => ?_⟩
  · exact inv_le_of_inv_le₀ (p1 y) (by nlinarith [mul_self_nonneg (f y)])
  · refine inv_le_of_inv_le₀ (p2 y) ?_
    have := f2 y
    rw [← this]
    have a := inv_pos.2 (p1 ⟨y.1, trivial⟩)
    nlinarith [mul_self_nonneg (f ⟨y.1, trivial⟩ - 1), mul_self_nonneg (f ⟨y.1, trivial⟩)]

end PT4.Cb
