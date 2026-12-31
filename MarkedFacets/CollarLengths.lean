/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallCones

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the use of the rule for the collars: the generators have bounded lengths

PRINTED (Step 10.f): "Let Δ_y, y ∈ S, be complete fans with one table and with continuous generators of length in [1/a,a]." PRINTED (part (4) of the proof of (∗)): "take a fine subdivision with the rule for collars, and apply Step 10.f."
Step 10.f needs one a for all generators: the vertices of K, the vertices of the subdivision and the means. The paper does not print a reason. The file `SmallCones` has the bound for the vertices of the subdivision only.

HAND PROOF. Each generator x of the divided collar is c + Σ z_a (p_a - c) with z ≥ 0 and 1 ≤ Σz ≤ 1 + ϱ(y), because it lies in the collar (`whole_over`). The space S is compact, so |c|, |p_a| and ϱ have bounds M_c, M, R, and |x| ≤ M_c + (1+R)(M + M_c). The hyperplane g_y = 1 contains all p_a, so it contains c and x. So 1 = g_y(x) ≤ |g_y||x|, and |g_y| has a bound. The two bounds do not depend on r.

FIDELITY. The data are those of `collar_use` (file `SmallCones`): K_y has the vertices `d y a` in the coordinates of its hyperplane, with the inner point 0, and x ↦ c y + N y x puts it on the hyperplane g_y = 1 of the space E of the fans. `Whole (faces T) r` is the table of the whole collar and `wholePos` gives the positions of its names, r is the number of parts of each edge. The number a is chosen before r and y. Only names that occur in a simplex of the table are generators. That the collar and the other cells together are one fan is not stated here.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `collar_lengths` WEAKER than the condition of Step 10.f: it has the bound of the lengths for all generators in the collar. Missing: that the generators are continuous, all generators outside the collar, the distance of the simplices from 0, their diameter, and the bounds of the coefficients. `new_cones` (file `CollarSecant`) has all of these.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S] {V : Type} [Fintype V] [LinearOrder V]
  {T : Set (Finset V)} {c : S → E} {g : S → E →L[ℝ] ℝ} {F : Type} [AddCommGroup F] [Module ℝ F] {d : S → V → F} {N : S → F →ₗ[ℝ] E} {h : S → Finset V → F →ₗ[ℝ] ℝ}

/-- **All generators of the divided collar have a length in `[1/a, a]`**, with one `a` for all `y` and all `r`: the vertices of `K`, the vertices of the subdivision, and the means. -/
theorem collar_lengths [LinearOrder (Two V)] (K : ∀ y, Body3 (d y) 0 T (h y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c) (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1)
    {ϱ : S → ℝ} (cϱ : Continuous ϱ) {s : ℝ} (s0 : 0 < s) (sϱ : ∀ y, s < ϱ y) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ r : ℕ, 0 < r → ∀ y, ∀ σ ∈ Whole (V := V) (faces T) r, ∀ i ∈ σ,
      1 / a ≤ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ∧ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ≤ a := by
  obtain ⟨M, M0, hM⟩ := bound_all cp
  obtain ⟨Mc, hMc⟩ := isCompact_univ.exists_bound_of_continuousOn cc.continuousOn
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn cϱ.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have gN : ∀ y a, g y (N y (d y a)) = 1 - g y (c y) := fun y a => by have := gp y a; rw [map_add] at this; linarith
  have gc : ∀ y, g y (c y) = 1 := fun y => by
    obtain ⟨l, l0, l1, e⟩ := (hull_iff _).1 (((K y).hull 0).2 fun B _ => by simp)
    have e := congrArg (fun x => g y (N y x)) e
    simp only [map_zero, map_sum, map_smul, gN, smul_eq_mul, ← Finset.sum_mul, l1, one_mul] at e
    linarith
  set U := |Mc| + (1 + |R|) * (M + |Mc|) with hU
  have U0 : 0 ≤ U := by positivity
  refine ⟨1 + |B| + U, by linarith [abs_nonneg B], fun r r0 y σ hσ i hi => ?_⟩
  have hc : ‖c y‖ ≤ |Mc| := (hMc y (Set.mem_univ y)).trans (le_abs_self _)
  have hϱ : ϱ y ≤ |R| := (le_abs_self _).trans ((hR y (Set.mem_univ y)).trans (le_abs_self _))
  obtain ⟨A, -, k⟩ := whole_over (K y) s0 (sϱ y) r0 hσ
  obtain ⟨z, z0, -, z1, z2, e⟩ := k (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  have e' : c y + N y (wholePos (d y) 0 s (ϱ y) r i) = c y + ∑ a, z a • N y (d y a) := by
    rw [e]; unfold phi; simp
  rw [e']
  constructor
  · have g1 : g y (c y + ∑ a, z a • N y (d y a)) = 1 := by
      rw [map_add, map_sum, gc]; simp only [map_smul, gN, gc, sub_self, smul_zero, Finset.sum_const_zero, add_zero]
    have : (1 : ℝ) ≤ (1 + |B| + U) * ‖c y + ∑ a, z a • N y (d y a)‖ := by
      calc (1 : ℝ) = ‖g y (c y + ∑ a, z a • N y (d y a))‖ := by rw [g1, norm_one]
        _ ≤ ‖g y‖ * ‖c y + ∑ a, z a • N y (d y a)‖ := (g y).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hB y (Set.mem_univ y), le_abs_self B]) (norm_nonneg _)
    rw [div_le_iff₀ (by linarith [abs_nonneg B])]; linarith
  · have n : ∀ a, ‖N y (d y a)‖ ≤ M + |Mc| := fun a => by
      have : N y (d y a) = (c y + N y (d y a)) - c y := by abel
      rw [this]; exact (norm_sub_le _ _).trans (add_le_add (hM y a) hc)
    have : ‖∑ a, z a • N y (d y a)‖ ≤ (1 + |R|) * (M + |Mc|) := by
      calc _ ≤ ∑ a, z a * (M + |Mc|) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by rw [norm_smul, Real.norm_of_nonneg (z0 a)]; exact mul_le_mul_of_nonneg_left (n a) (z0 a))
        _ = (∑ a, z a) * (M + |Mc|) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (norm_add_le _ _).trans (by linarith [abs_nonneg B])

end MarkedFacets.Remarks.Collar
