/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FrameEveryDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let sigma = sum l_j = 1 on all vectors, c_j the mean of F_j and p the mean of the c_j. Let w_1, ..., w_n be further vectors such that a, b_1, ..., b_r, w_1, ..., w_n are independent, r = r_(j0), r + n + 1 = d, and let g be a form
that is 0 on F_(j0) and on all w_i, is not negative on the marked faces and is
positive somewhere on them (the form of a facet that contains F_(j0) and does not contain all marked faces).
(1) g(p) > 0 and g(c_(j0)) = 0. In a relation of the d columns c_(j0) - p, b_i - a, w_i - a apply g: the first coefficient is 0. The rest is a relation of a, b_i, w_i, so it is 0.
(2) The d columns are in ker sigma, which has dimension d. So they are a basis, and each M_j is this basis times exactly one matrix A_j. The other properties are those of `frame_every_dimension`.
(3) `coord_continuous`: coordinates with respect to independent vectors B_k(y) that are continuous in y are continuous. At y_0 take a linear map L with L(B_k(y_0)) = e_k. The matrix G(y) of the vectors L(B_k(y)) is continuous and
is 1 at y_0, and near y_0 the coordinates are det(G)^(-1) adj(G) L(x(y)).

=== FIDELITY
Not printed in the paper: "Theorem D holds for all $d\ge4$, and a joint frame map can be defined for all $d\ge4$ and, with fewer columns, for marked faces of any dimensions."
Lean: `joint_frame_map`: S is any topological space, E is any space of dimension d + 1 = r + n + 2, J has at least two elements, and the vectors F_j(y) are continuous in y. r_j is the dimension of the marked face j, with r_j + 1
independent vertices a_j, b_1, ..., b_(r_j). No marked face has to be a facet: the n further vertices w_i
of a facet through the marked face j0 complete its columns to a basis of ker sigma; for n = 0 the face j0 is itself a facet. For each y and j there is exactly one matrix A_j(y) with M_j = (M_(j0), w_i - a) A_j; it has d rows and
r_j + 1 columns, so fewer columns for smaller faces, its columns are independent, A_(j0) is the
unit matrix over zeros, the first columns have different directions, and A_j is a continuous function of y on all of S.
The forms l_j, scaled to the sum 1, and g are data, as in frame_every_dimension; g(y) need not be continuous. That lists a, b, w with the same names for all y exist for a family with one face lattice is `frame_vertices` in
FrameVertices.lean. The definition of the paper for d = 4 is A_j = M_1^(-1)M_j in Section 8.2. The matrices depend on the
choice of w. That the homotopy class does not depend on it, and a theorem like Theorem E, are not claimed by the paper and are not here. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `joint_frame_map` WEAKER: the frame data are hypotheses; missing is that
such data exist for marked faces of any dimensions. That is in `joint_frame_map_exists` of FrameData.lean, for families with one face lattice. For given forms and corners the case n = 0, a marked facet, is complete.

Reader, against the printed text: `joint_frame_map` DIFFERENT: the paper has no such passage.
-/

open Module Matrix Filter Topology

namespace MarkedFacets.Remarks

/-- The directions `c_i - p` of different marked faces are different. -/
theorem directions_differ {E : Type} [AddCommGroup E] [Module ℝ E] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {F : ∀ j, V j → E} {l : J → E →ₗ[ℝ] ℝ} (h0 : ∀ j v, l j (F j v) = 0) (h1 : ∀ i j, i ≠ j → ∀ v, 0 < l i (F j v)) (_ : ∀ j v, ∑ i, l i (F j v) = 1) (a : ∀ j, V j)
    {i j : J} (n : i ≠ j) {t : ℝ} (t0 : 0 < t) (q : faceMean F i - allMean F = t • (faceMean F j - allMean F)) : False := by
  classical
  have : Nonempty J := ⟨i⟩
  have cV : ∀ j, (0 : ℝ) < Fintype.card (V j) := fun j => by exact_mod_cast Fintype.card_pos_iff.2 ⟨a j⟩
  have cJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have m0 : ∀ j, l j (faceMean F j) = 0 := fun j => by simp [faceMean, h0]
  have m1 : ∀ i j, i ≠ j → 0 < l i (faceMean F j) := fun i j n => by
    simp only [faceMean, map_smul, map_sum, smul_eq_mul]
    exact mul_pos (inv_pos.2 (cV j)) (Finset.sum_pos (fun v _ => h1 i j n v) ⟨a j, Finset.mem_univ _⟩)
  have p1 : ∀ i j, i ≠ j → 0 < l i (allMean F) := fun i j hj => by
    simp only [allMean, map_smul, map_sum, smul_eq_mul]
    refine mul_pos (inv_pos.2 cJ) (Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, m1 i j hj⟩)
    by_cases h : i = k
    · rw [← h, m0]
    · exact (m1 i k h).le
  have e1 := congrArg (l i) q; have e2 := congrArg (l j) q
  simp only [map_sub, map_smul, smul_eq_mul, m0] at e1 e2
  have a1 := m1 i j n; have a2 := m1 j i n.symm; have a3 := p1 i j n; have a4 := p1 j i n.symm
  have b1 : 0 < (t - 1) * l i (allMean F) := by have := mul_pos t0 a1; nlinarith
  have b2 : 0 < (1 - t) * l j (allMean F) := by nlinarith
  have := pos_of_mul_pos_left b1 a3.le; have := pos_of_mul_pos_left b2 a4.le
  linarith

section
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinates with respect to independent vectors that depend continuously on `y` are continuous. -/
theorem coord_continuous {ι : Type} [Fintype ι] {B : S → ι → E} (Bc : ∀ k, Continuous fun y => B y k) (I : ∀ y, LinearIndependent ℝ (B y)) {x : S → E} (xc : Continuous x) {c : S → ι → ℝ}
    (h : ∀ y, x y = ∑ k, c y k • B y k) : Continuous c := by
  classical
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ (B y0)) (LinearMap.ker_eq_bot'.2 fun m hm => funext (Fintype.linearIndependent_iff.1 (I y0) m hm))
  have Lc : Continuous L := L.continuous_of_finiteDimensional
  let G : S → Matrix ι ι ℝ := fun y => Matrix.of fun k m => L (B y m) k
  have Gc : Continuous G := continuous_matrix fun k m => (continuous_apply k).comp (Lc.comp (Bc m))
  have G0 : G y0 = 1 := by
    ext k m
    have := congrFun (LinearMap.congr_fun hL (Pi.single m 1)) k
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at this
    show L (B y0 m) k = _
    rw [this, Matrix.one_apply, Pi.single_apply]
  have e : ∀ y, G y *ᵥ c y = L (x y) := fun y => by
    funext k
    rw [h y, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have d0 : ∀ᶠ y in 𝓝 y0, (G y).det ≠ 0 := Gc.matrix_det.continuousAt.eventually_ne (by rw [G0, Matrix.det_one]; exact one_ne_zero)
  have : ContinuousAt (fun y => (G y).det⁻¹ • ((G y).adjugate *ᵥ L (x y))) y0 :=
    (Gc.matrix_det.continuousAt.inv₀ (by rw [G0, Matrix.det_one]; exact one_ne_zero)).smul (Gc.matrix_adjugate.matrix_mulVec (Lc.comp xc)).continuousAt
  refine this.congr (d0.mono fun y hy => ?_)
  show (G y).det⁻¹ • ((G y).adjugate *ᵥ L (x y)) = c y
  rw [← e, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hy, one_smul]

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- The columns `M_(j₀)` of the marked face `j₀`, followed by the edge vectors `w_i - a` to the further vertices `w_1, …, w_n`. -/
noncomputable def longColumns (F : ∀ j, V j → E) (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (j₀ : J) {n : ℕ} (w : Fin n → E) : Fin (r j₀ + 1) ⊕ Fin n → E :=
  Sum.elim (columns F r a b j₀) fun i => w i - F j₀ (a j₀)

/-- **The joint frame map as a continuous map on `S`, for marked faces of any dimensions; no marked face has to be a facet.** -/
theorem joint_frame_map [Nontrivial J] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v) {l : S → J → E →ₗ[ℝ] ℝ}
    (h0 : ∀ y j v, l y j (F y j v) = 0) (h1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v)) (hs : ∀ y j v, ∑ i, l y i (F y j v) = 1)
    (r : J → ℕ) (a : ∀ j, V j) (b : ∀ j, Fin (r j) → V j) (li : ∀ y j, LinearIndependent ℝ (Fin.cons (F y j (a j)) fun i => F y j (b j i) : Fin (r j + 1) → E))
    (j₀ : J) {n : ℕ} (w : S → Fin n → E) (wc : ∀ i, Continuous fun y => w y i) (ws : ∀ y i, ∑ k, l y k (w y i) = 1)
    (liw : ∀ y, LinearIndependent ℝ (Sum.elim (Fin.cons (F y j₀ (a j₀)) fun i => F y j₀ (b j₀ i) : Fin (r j₀ + 1) → E) (w y)))
    (g : S → E →ₗ[ℝ] ℝ) (g0 : ∀ y v, g y (F y j₀ v) = 0) (gw : ∀ y i, g y (w y i) = 0) (g1 : ∀ y j v, 0 ≤ g y (F y j v)) (g2 : ∀ y, ∃ j v, 0 < g y (F y j v))
    (dim : r j₀ + n + 2 = finrank ℝ E) :
    (∀ y, LinearIndependent ℝ (longColumns (F y) r a b j₀ (w y)) ∧ Submodule.span ℝ (Set.range (longColumns (F y) r a b j₀ (w y))) = LinearMap.ker (∑ k, l y k)) ∧
    ∃ A : S → ∀ j, Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ,
      (∀ y j i, columns (F y) r a b j i = ∑ k, A y j k i • longColumns (F y) r a b j₀ (w y) k) ∧
      (∀ y j (A' : Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ), (∀ i, columns (F y) r a b j i = ∑ k, A' k i • longColumns (F y) r a b j₀ (w y) k) → A' = A y j) ∧
      (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = Matrix.fromRows 1 0) ∧
      ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0 := by
  classical
  have cV : ∀ j, (0 : ℝ) < Fintype.card (V j) := fun j => by exact_mod_cast Fintype.card_pos_iff.2 ⟨a j⟩
  have cJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have gp : ∀ y, 0 < g y (allMean (F y)) := fun y => by
    obtain ⟨j, v, hv⟩ := g2 y
    have m : ∀ j, 0 ≤ g y (faceMean (F y) j) := fun j => by
      simp only [faceMean, map_smul, map_sum, smul_eq_mul]
      exact mul_nonneg (inv_pos.2 (cV j)).le (Finset.sum_nonneg fun v _ => g1 y j v)
    have m' : 0 < g y (faceMean (F y) j) := by
      simp only [faceMean, map_smul, map_sum, smul_eq_mul]
      exact mul_pos (inv_pos.2 (cV j)) (Finset.sum_pos' (fun v _ => g1 y j v) ⟨v, Finset.mem_univ _, hv⟩)
    simp only [allMean, map_smul, map_sum, smul_eq_mul]
    exact mul_pos (inv_pos.2 cJ) (Finset.sum_pos' (fun j _ => m j) ⟨j, Finset.mem_univ _, m'⟩)
  have gm : ∀ y, g y (faceMean (F y) j₀) = 0 := fun y => by simp [faceMean, g0]
  have old := fun y => frame_every_dimension (h0 y) (h1 y) (hs y) r a b (li y)
  have K : ∀ y k, ∑ m, l y m (longColumns (F y) r a b j₀ (w y) k) = 0 := fun y k => by
    rcases k with k | k
    · exact (old y).1 j₀ k
    · show ∑ m, l y m (w y k - F y j₀ (a j₀)) = 0
      simp only [map_sub, Finset.sum_sub_distrib, hs, ws, sub_self]
  have I : ∀ y, LinearIndependent ℝ (longColumns (F y) r a b j₀ (w y)) := fun y => by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ] at hc
    simp only [longColumns, Sum.elim_inl, Sum.elim_inr, columns, Fin.cons_zero, Fin.cons_succ] at hc
    have c0 : c (.inl 0) = 0 := by
      have := congrArg (g y) hc
      simp only [map_add, map_sum, map_smul, map_sub, g0, gw, gm, sub_self, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, map_zero, zero_sub, mul_neg, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (gp y).ne'
    rw [c0, zero_smul, zero_add] at hc
    have := Fintype.linearIndependent_iff.1 (liw y) (Sum.elim (Fin.cons (-(∑ i, c (.inl (Fin.succ i)) + ∑ i, c (.inr i))) fun i => c (.inl (Fin.succ i))) fun i => c (.inr i)) (by
      rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
      rw [← hc]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul, add_smul]
      abel)
    rintro (k | k)
    · refine Fin.cases c0 (fun k => ?_) k
      simpa using this (.inl k.succ)
    · simpa using this (.inr k)
  have sp : ∀ y, Submodule.span ℝ (Set.range (longColumns (F y) r a b j₀ (w y))) = LinearMap.ker (∑ k, l y k) := fun y => by
    have sg : ∑ k, l y k ≠ 0 := fun q => by
      have := congrArg (fun f : E →ₗ[ℝ] ℝ => f (F y j₀ (a j₀))) q
      simp only [LinearMap.sum_apply, hs, LinearMap.zero_apply] at this; exact one_ne_zero this
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩; show (∑ k, l y k) _ = 0; rw [LinearMap.sum_apply]; exact K y i
    · rw [finrank_span_eq_card (I y), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have rk := (∑ k, l y k).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective sg), finrank_top, finrank_self] at rk
      omega
  refine ⟨fun y => ⟨I y, sp y⟩, ?_⟩
  have ex : ∀ y j i, ∃ c : Fin (r j₀ + 1) ⊕ Fin n → ℝ, ∑ k, c k • longColumns (F y) r a b j₀ (w y) k = columns (F y) r a b j i := fun y j i => by
    have : columns (F y) r a b j i ∈ Submodule.span ℝ (Set.range (longColumns (F y) r a b j₀ (w y))) := by
      rw [sp]; show (∑ k, l y k) _ = 0; rw [LinearMap.sum_apply]; exact (old y).1 j i
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  choose C hC using ex
  have uq : ∀ y (c c' : Fin (r j₀ + 1) ⊕ Fin n → ℝ), ∑ k, c k • longColumns (F y) r a b j₀ (w y) k = ∑ k, c' k • longColumns (F y) r a b j₀ (w y) k → c = c' := fun y c c' q => by
    funext k
    have := Fintype.linearIndependent_iff.1 (I y) (fun k => c k - c' k) (by simp only [sub_smul, Finset.sum_sub_distrib, q, sub_self]) k
    exact sub_eq_zero.1 this
  -- everything is continuous
  have mc : ∀ j, Continuous fun y => faceMean (F y) j := fun j => (continuous_finsetSum _ fun v _ => Fc j v).const_smul _
  have pc : Continuous fun y => allMean (F y) := (continuous_finsetSum _ fun j _ => mc j).const_smul _
  have cc : ∀ j i, Continuous fun y => columns (F y) r a b j i := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [columns, Fin.cons_zero]; exact (mc j).sub pc
    · simp only [columns, Fin.cons_succ]; exact (Fc j (b j i)).sub (Fc j (a j))
  have Bc : ∀ k, Continuous fun y => longColumns (F y) r a b j₀ (w y) k := fun k => by
    rcases k with k | k
    · exact cc j₀ k
    · exact (wc k).sub (Fc j₀ (a j₀))
  refine ⟨fun y j k i => C y j i k, fun y j i => (hC y j i).symm, fun y j A' hA' => ?_, fun j => ?_, fun y j => ?_, fun y => ?_, fun y i j n t t0 q => ?_⟩
  · funext k i
    exact congrFun (uq y (fun k => A' k i) (C y j i) ((hA' i).symm.trans (hC y j i).symm)) k
  · exact continuous_matrix fun k i => (continuous_apply k).comp (coord_continuous Bc I (cc j i) fun y => (hC y j i).symm)
  · refine Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 ((old y).2.1 j) g ?_
    have : ∀ k, ∑ i, g i * C y j i k = 0 := fun k => by simpa [Matrix.col, Matrix.transpose] using congrFun hg k
    rw [show ∑ i, g i • columns (F y) r a b j i = ∑ i, ∑ k, (g i * C y j i k) • longColumns (F y) r a b j₀ (w y) k from Finset.sum_congr rfl fun i _ => by rw [← hC y j i, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _, Finset.sum_comm]
    simp only [← Finset.sum_smul, this, zero_smul, Finset.sum_const_zero]
  · ext k i
    have := uq y (C y j₀ i) (fun k => if k = .inl i then 1 else 0) (by rw [hC]; simp [longColumns])
    show C y j₀ i k = _
    rw [this]
    rcases k with k | k
    · simp [Matrix.one_apply]
    · simp
  · have e1 := (hC y i 0).symm
    have e2 := (hC y j 0).symm
    have q' : ∀ k, C y i 0 k = t * C y j 0 k := fun k => congrFun q k
    have Q : faceMean (F y) i - allMean (F y) = t • (faceMean (F y) j - allMean (F y)) := by
      show columns (F y) r a b i 0 = t • columns (F y) r a b j 0
      rw [e1, e2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [q', smul_smul]
    exact directions_differ (h0 y) (h1 y) (hs y) a n t0 Q
end

end MarkedFacets.Remarks
