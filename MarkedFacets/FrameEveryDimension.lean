/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let σ = ∑ ℓ_j = 1 on all vectors, c_j the mean of F_j and p the mean of the c_j. Then ℓ_j(c_j) = 0, ℓ_i(c_j) > 0 for i ≠ j, and ℓ_i(p) > 0 because there are at least two faces.
The vectors b_i - a are linearly independent and in ker ℓ_j. ℓ_j(c_j - p) = -ℓ_j(p) ≠ 0, so the r_j + 1 columns c_j - p, b_1 - a, ..., b_(r_j) - a are linearly independent. σ is 0 on all of them.
If F_(j₀) is a facet, r_(j₀) = d - 1, its d columns are a basis of ker σ, which has dimension d. So each M_j is M_(j₀)A_j for exactly one matrix A_j, and A_j has independent columns because M_j has.
If c_i - p = t(c_j - p) with t > 0 and i ≠ j, apply ℓ_i and ℓ_j: (t - 1)ℓ_i(p) = tℓ_i(c_j) > 0 and (1 - t)ℓ_j(p) = ℓ_j(c_i) > 0, so t > 1 and t < 1.

=== FIDELITY
Not printed in the paper: "Theorem D holds for all $d\ge4$, and a joint frame map can be defined for all $d\ge4$ and, with fewer columns, for marked faces of any dimensions."
Lean: The definition of the paper for d = 4 is in Section 8.2 (label ss:frame): the columns are c_j - p and three edge vectors of a corner, and A_j = M_1^{-1}M_j.
`frame_every_dimension`: E is any space of dimension d + 1, J has at least two elements, and each F_j is a finite list with a form as in a system. r_j is the dimension of the marked face, and a_j, b_1, ..., b_(r_j) are
r_j + 1 independent vertices of it (for a facet in dimension four a corner is one such choice). The matrices A_j exist, are unique, have d rows and r_j + 1 columns, so "fewer columns" for faces of smaller dimension, have
independent columns, A_(j₀) = 1, and the first columns have different directions: these are the properties of the space W_m of the paper.
One of the marked faces, the face j₀ that gives the coordinates, is a facet. If no marked face is a facet, the columns M_j themselves are a frame in ker σ, and the statement gives their independence only. The forms of a
smaller face exist only if it is in a hyperplane that has the other marked faces on one side, and they are not unique; so they are a part of the data.
That the map is an invariant up to homotopy, and a theorem like Theorem E for it, are not claimed by the paper and are not here.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `frame_every_dimension` WEAKER: missing are the matrices A_j when no marked
face is a facet, and that the map is continuous on S. Both are in `joint_frame_map` of FrameSmallerFaces.lean and `joint_frame_map_exists` of FrameData.lean.

Reader, against the printed text: `frame_every_dimension` DIFFERENT: the paper has no such passage.
-/

open Module

namespace MarkedFacets.Remarks

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- The mean of the vectors of the marked face `j`. -/
noncomputable def faceMean (F : ∀ j, V j → E) (j : J) : E := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, F j v
/-- The mean of the means. -/
noncomputable def allMean (F : ∀ j, V j → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, faceMean F j

/-- The columns `M_j = (c_j - p, b_1 - a, …, b_r - a)` of the marked face `j`, for a vertex `a` and `r` further vertices `b_1, …, b_r` of this face. -/
noncomputable def columns (F : ∀ j, V j → E) (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (j : J) : Fin (r j + 1) → E := Fin.cons (faceMean F j - allMean F) fun i => F j (b j i) - F j (a j)

/-- **A joint frame map for all dimensions and for marked faces of any dimensions.** Let `F_j`, `j ∈ J`, be at least two lists of vectors of a space `E` of dimension `d + 1`, with linear forms `ℓ_j` that are `0` on `F_j` and positive on the other lists, scaled to `σ = ∑ ℓ_j = 1`. Let a list `F_j` have a vertex `a_j` and
`r_j` further vertices such that these `r_j + 1` vectors are linearly independent; `r_j` is the dimension of the marked face. Then the `r_j + 1` columns `M_j` are linearly independent vectors of `ker σ`. If the face `j₀` is a facet, `r_(j₀) = d - 1`, they are a basis of `ker σ`, and for each `j` there is exactly one matrix `A_j` with
`M_j = M_(j₀) A_j`; it has `d` rows and `r_j + 1` columns, its columns are linearly independent, `A_(j₀) = 1`, and for `i ≠ j` the first column of `A_i` is not a positive multiple of the first column of `A_j`. -/
theorem frame_every_dimension [Nontrivial J] {F : ∀ j, V j → E} {l : J → E →ₗ[ℝ] ℝ} (h0 : ∀ j v, l j (F j v) = 0) (h1 : ∀ i j, i ≠ j → ∀ v, 0 < l i (F j v)) (hs : ∀ j v, ∑ i, l i (F j v) = 1)
    (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (li : ∀ j, LinearIndependent ℝ (Fin.cons (F j (a j)) fun i => F j (b j i) : Fin (r j + 1) → E)) :
    (∀ j i, ∑ k, l k (columns F r a b j i) = 0) ∧ (∀ j, LinearIndependent ℝ (columns F r a b j)) ∧
    ∀ j₀, FiniteDimensional ℝ E → r j₀ + 2 = finrank ℝ E →
      Submodule.span ℝ (Set.range (columns F r a b j₀)) = LinearMap.ker (∑ k, l k) ∧
      ∃ A : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ, (∀ j i, columns F r a b j i = ∑ k, A j k i • columns F r a b j₀ k) ∧
        (∀ A' : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ, (∀ j i, columns F r a b j i = ∑ k, A' j k i • columns F r a b j₀ k) → A' = A) ∧
        (∀ j, LinearIndependent ℝ (A j).col) ∧ A j₀ = 1 ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (A i).col 0 ≠ t • (A j).col 0 := by
  classical
  have cV : ∀ j, (0 : ℝ) < Fintype.card (V j) := fun j => by exact_mod_cast Fintype.card_pos_iff.2 ⟨a j⟩
  have cJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  -- the values of the forms at the means
  have m0 : ∀ j, l j (faceMean F j) = 0 := fun j => by simp [faceMean, h0]
  have m1 : ∀ i j, i ≠ j → 0 < l i (faceMean F j) := fun i j n => by
    simp only [faceMean, map_smul, map_sum, smul_eq_mul]
    exact mul_pos (inv_pos.2 (cV j)) (Finset.sum_pos (fun v _ => h1 i j n v) ⟨a j, Finset.mem_univ _⟩)
  have ms : ∀ j, ∑ i, l i (faceMean F j) = 1 := fun j => by
    simp only [faceMean, map_smul, map_sum, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [hs]; simp [(cV j).ne']
  have p1 : ∀ i, 0 < l i (allMean F) := fun i => by
    simp only [allMean, map_smul, map_sum, smul_eq_mul]
    obtain ⟨j, hj⟩ := exists_ne i
    refine mul_pos (inv_pos.2 cJ) (Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, m1 i j hj.symm⟩)
    by_cases h : i = k
    · rw [← h, m0]
    · exact (m1 i k h).le
  have ps : ∑ i, l i (allMean F) = 1 := by
    simp only [allMean, map_smul, map_sum, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [ms]; simp [cJ.ne']
  have K : ∀ j i, ∑ k, l k (columns F r a b j i) = 0 := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [columns, Fin.cons_zero, map_sub, Finset.sum_sub_distrib, ms, ps, sub_self]
    · simp only [columns, Fin.cons_succ, map_sub, Finset.sum_sub_distrib, hs, sub_self]
  have I : ∀ j, LinearIndependent ℝ (columns F r a b j) := fun j => by
    have d : LinearIndependent ℝ fun i => F j (b j i) - F j (a j) := by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      have := Fintype.linearIndependent_iff.1 (li j) (Fin.cons (-∑ i, g i) g) (by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hg
        rw [neg_smul, neg_add_eq_sub]; exact hg)
      exact fun i => by simpa using this i.succ
    refine linearIndependent_finCons.2 ⟨d, fun q => ?_⟩
    have : Submodule.span ℝ (Set.range fun i => F j (b j i) - F j (a j)) ≤ LinearMap.ker (l j) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      show l j _ = 0
      rw [map_sub, h0, h0, sub_self]
    have : l j (faceMean F j - allMean F) = 0 := this q
    rw [map_sub, m0] at this; linarith [p1 j]
  -- different directions
  have dir : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → faceMean F i - allMean F ≠ t • (faceMean F j - allMean F) := fun i j n t t0 q => by
    have e1 := congrArg (l i) q; have e2 := congrArg (l j) q
    simp only [map_sub, map_smul, smul_eq_mul, m0] at e1 e2
    have a1 := m1 i j n; have a2 := m1 j i n.symm; have a3 := p1 i; have a4 := p1 j
    -- `l i (c_j) t = (t - 1) l i (p)` and `l j (c_i) = (1 - t) l j (p)`
    have b1 : 0 < (t - 1) * l i (allMean F) := by have := mul_pos t0 a1; nlinarith
    have b2 : 0 < (1 - t) * l j (allMean F) := by nlinarith
    have := pos_of_mul_pos_left b1 a3.le; have := pos_of_mul_pos_left b2 a4.le
    linarith
  refine ⟨K, I, fun j₀ fd hr => ?_⟩
  have sg : ∑ k, l k ≠ 0 := fun q => by
    have := congrArg (fun f : E →ₗ[ℝ] ℝ => f (allMean F)) q
    simp only [LinearMap.sum_apply, ps, LinearMap.zero_apply] at this; exact one_ne_zero this
  have sp : Submodule.span ℝ (Set.range (columns F r a b j₀)) = LinearMap.ker (∑ k, l k) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩; show (∑ k, l k) _ = 0; rw [LinearMap.sum_apply]; exact K j₀ i
    · rw [finrank_span_eq_card (I j₀), Fintype.card_fin]
      have rk := (∑ k, l k).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective sg), finrank_top, finrank_self] at rk
      omega
  refine ⟨sp, ?_⟩
  have ex : ∀ j i, ∃ c : Fin (r j₀ + 1) → ℝ, ∑ k, c k • columns F r a b j₀ k = columns F r a b j i := fun j i => by
    have : columns F r a b j i ∈ Submodule.span ℝ (Set.range (columns F r a b j₀)) := by
      rw [sp]; show (∑ k, l k) _ = 0; rw [LinearMap.sum_apply]; exact K j i
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  choose C hC using ex
  have uq : ∀ c c' : Fin (r j₀ + 1) → ℝ, ∑ k, c k • columns F r a b j₀ k = ∑ k, c' k • columns F r a b j₀ k → c = c' := fun c c' q => by
    funext k
    have := Fintype.linearIndependent_iff.1 (I j₀) (fun k => c k - c' k) (by simp only [sub_smul, Finset.sum_sub_distrib, q, sub_self]) k
    exact sub_eq_zero.1 this
  refine ⟨fun j k i => C j i k, fun j i => (hC j i).symm, fun A' hA' => ?_, fun j => ?_, ?_, fun i j n t t0 q => ?_⟩
  · funext j k i
    exact congrFun (uq (fun k => A' j k i) (C j i) ((hA' j i).symm.trans (hC j i).symm)) k
  · refine Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 (I j) g ?_
    have : ∀ k, ∑ i, g i * C j i k = 0 := fun k => by simpa [Matrix.col, Matrix.transpose] using congrFun hg k
    rw [show ∑ i, g i • columns F r a b j i = ∑ i, ∑ k, (g i * C j i k) • columns F r a b j₀ k from Finset.sum_congr rfl fun i _ => by rw [← hC j i, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _, Finset.sum_comm]
    simp only [← Finset.sum_smul, this, zero_smul, Finset.sum_const_zero]
  · ext k i
    have := uq (C j₀ i) (fun k => if k = i then 1 else 0) (by rw [hC]; simp)
    show C j₀ i k = _
    rw [this, Matrix.one_apply]
  · refine dir i j n t t0 ?_
    have e1 : columns F r a b i 0 = _ := (hC i 0).symm
    have e2 : columns F r a b j 0 = _ := (hC j 0).symm
    have q' : ∀ k, C i 0 k = t * C j 0 k := fun k => congrFun q k
    show columns F r a b i 0 = t • columns F r a b j 0
    rw [e1, e2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [q', smul_smul]
end

end MarkedFacets.Remarks
