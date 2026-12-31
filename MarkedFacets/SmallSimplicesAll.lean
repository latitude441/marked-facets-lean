/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallSimplices
public import Library.LinkedCaps.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Step 7.d, the whole statement: small simplices at given points

HAND PROOF. The d points p + δ(a_m e_k - a_k e_m) are affinely independent: in a combination with the sum 0 that is 0, the coordinate n ≠ m is δ a_m w_n, so w_n = 0, and then w_m = 0. So each hull is a simplex, and for k = m the point is p.
The function ⟨a_i, x - p_i⟩ is 0 on the simplex of p_i, and for small δ it is positive at the points of the other simplices (`simplices_small`), so on their hulls. So the simplices are pairwise disjoint. By `simplices_of_pos` all the points together are the
vertices of a d-polytope, and each simplex is a facet. So the d points of one simplex are in convex position, and p_i is an extreme point of it.

FIDELITY. `small_simplices` is the printed statement in one theorem. It adds to `simplices_small` and `simplices_of_pos` (file `SmallSimplices`) the two clauses that they do not have: p_i is a vertex of Δ_i, and the simplices are pairwise disjoint; and it says that each Δ_i is a simplex.
Convex position of the p_i is not a separate hypothesis, because the vectors a_i with ⟨a_i, p_j - p_i⟩ > 0 give it. `Nontrivial ι` is r ≥ 2. Clean: only the three standard axioms. No cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `small_simplices` STRONGER than Step 7.d: every clause of the print, in each dimension d ≥ 1; the paper has d ≥ 4.
* `smallSimplex_indep` WEAKER than the first sentence of the proof: only the affine independence, but for each δ ≠ 0. That the points lie in the hyperplane ⟨a_i, x⟩ = ⟨a_i, p_i⟩ follows from the formula `lf_small` (file `SmallSimplices`); the clause for k = m_i is in `small_simplices`.

Reader, against the printed text: `small_simplices` STRONGER: every d ≥ 1; the vectors a_i give the convex position. `smallSimplex_indep` WEAKER: only the affine independence. `small_simplices` has the rest.
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- The zero set of an affine form is convex. A step of `small_simplices`. -/
theorem lf_zero_convex (b : ℝ) (a : Fin d → ℝ) : Convex ℝ {x : Fin d → ℝ | lf b a x = 0} := by
  intro x hx y hy s t _ _ st
  have := lf_comb (Finset.univ : Finset (Fin 2)) b a ![s, t] ![x, y] (by simpa [Fin.sum_univ_two] using st)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  show lf b a (s • x + t • y) = 0
  rw [this, show lf b a x = 0 from hx, show lf b a y = 0 from hy, mul_zero, mul_zero, add_zero]

/-- **Step 7.d, proof, first sentence:** "The d points of Δ_i are affinely independent". Hand proof: a combination with the sum 0 that is 0 has the coordinate δ a_m w_n at each n ≠ m, so w_n = 0, and then w_m = 0. Fidelity: the same statement, for each δ ≠ 0. -/
theorem smallSimplex_indep (p a : Fin d → ℝ) {m : Fin d} (am : a m ≠ 0) {δ : ℝ} (δ0 : δ ≠ 0) : AffineIndependent ℝ (smallSimplex p a m δ) := by
  rw [affineIndependent_iff_of_fintype]
  intro w w0 hw
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ w0 (0 : Fin d → ℝ), Finset.weightedVSubOfPoint_apply] at hw
  have c : ∀ n, δ * (a m * w n - (∑ k, w k * a k) * (if n = m then 1 else 0)) = 0 := fun n => by
    have h := congrFun hw n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, sub_zero, Pi.zero_apply, smallSimplex] at h
    have e : ∀ k, w k * (p n + δ * (a m * (if n = k then 1 else 0) - a k * (if n = m then 1 else 0))) = w k * p n + (δ * a m * (if n = k then w k else 0) - δ * (if n = m then 1 else 0) * (w k * a k)) := fun k => by
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w0, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    linear_combination h
  have z : ∀ n, n ≠ m → w n = 0 := fun n hn => by
    have := c n
    rw [ite_eq_right hn, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left δ0)).resolve_left am
  intro n
  by_cases hn : n = m
  · subst hn; rwa [Finset.sum_eq_single n (fun k _ hk => z k hk) fun k => absurd (Finset.mem_univ _) k] at w0
  · exact z n hn

variable {ι : Type}

/-- **Step 7.d.** Printed: "Let p_1, …, p_r, r ≥ 2, be points in ℝ^d in convex position. For each i let a_i be a vector with ⟨a_i, p_j - p_i⟩ > 0 for all j ≠ i, and choose m_i such that the coordinate a_{i,m_i} is not 0. For δ > 0 let Δ_i be the convex hull of the points
p_i + δ(a_{i,m_i} e_k - a_{i,k} e_{m_i}), k = 1, …, d. If δ is small, then Δ_1, …, Δ_r are pairwise disjoint simplices, p_i is a vertex of Δ_i, and each Δ_i is a facet of the d-polytope conv(Δ_1 ∪ … ∪ Δ_r), whose vertices are all the points above."
Hand proof: the form ⟨a_i, x - p_i⟩ is 0 on Δ_i and, for small δ, positive on the other simplices; so they are disjoint, and Δ_i is a facet; the point for k = m_i is p_i.
Fidelity: all clauses of the print. The vertices of the polytope are the points with the names (i, k), so different names give different points. -/
theorem small_simplices [Finite ι] [Nontrivial ι] {p a : ι → Fin d → ℝ} {m : ι → Fin d} (am : ∀ i, a i (m i) ≠ 0) (h : ∀ i j, j ≠ i → 0 < ∑ k, a i k * (p j k - p i k)) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 →
      -- the hulls are simplices
      (∀ i, AffineIndependent ℝ (smallSimplex (p i) (a i) (m i) δ)) ∧
      -- they are pairwise disjoint
      (∀ i j, i ≠ j → Disjoint (convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))) (convexHull ℝ (Set.range (smallSimplex (p j) (a j) (m j) δ)))) ∧
      -- p_i is a vertex of its simplex
      (∀ i, smallSimplex (p i) (a i) (m i) δ (m i) = p i ∧ p i ∈ (convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))).extremePoints ℝ) ∧
      -- the hull of the simplices is the hull of all the points; it is a d-polytope with all the points as vertices, and each simplex is a facet
      convexHull ℝ (⋃ i, convexHull ℝ (Set.range (smallSimplex (p i) (a i) (m i) δ))) = convexHull ℝ (Set.range (allSimplices p a m δ)) ∧
      IsPolytope (allSimplices p a m δ) ∧ ∀ i, IsFacet (allSimplices p a m δ) {q | q.1 = i} := by
  obtain ⟨δ0, d0, H⟩ := simplices_small m h
  refine ⟨δ0, d0, fun δ δp δl => ?_⟩
  have pos := H δ δp δl
  have ind := fun i => smallSimplex_indep (p i) (a i) (am i) δp.ne'
  obtain ⟨P, Fc⟩ := simplices_of_pos am δp pos
  refine ⟨ind, fun i j ij => ?_, fun i => ⟨small_corner _ _ _ _, ?_⟩, ?_, P, Fc⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    have h1 : lf (-∑ k, a i k * p i k) (a i) x = 0 := convexHull_min (by
      rintro _ ⟨k, rfl⟩
      show lf _ _ _ = 0
      rw [lf_small]; unfold lf; ring) (lf_zero_convex _ _) hx
    have h2 : 0 < lf (-∑ k, a i k * p i k) (a i) x := convexHull_min (by
      rintro _ ⟨k, rfl⟩; exact pos i (j, k) ij.symm) (lf_pos_convex _ _) hy
    exact h2.ne' h1
  · have cv : ConvexIndependent ℝ (smallSimplex (p i) (a i) (m i) δ) := P.2.comp_embedding ⟨fun k => (i, k), fun _ _ q => (Prod.mk.inj q).2⟩
    rw [PT4.Lnk.extreme cv]; exact ⟨m i, small_corner _ _ _ _⟩
  · refine (convexHull_min (Set.iUnion_subset fun i => convexHull_mono ?_) (convex_convexHull ℝ _)).antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨k, rfl⟩; exact ⟨(i, k), rfl⟩
    · rintro _ ⟨⟨i, k⟩, rfl⟩; exact subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i, subset_convexHull ℝ _ ⟨k, rfl⟩⟩)

end MarkedFacets.Marked
