/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let p be a vertex of a finite set in convex position and let a be a form with a·(q - p) > 0 at all other points q. Let a_m ≠ 0. The d points
p + δ(a_m e_k - a_k e_m), k = 1, …, d, lie in the hyperplane a·x = a·p; for k = m the point is p itself. For δ > 0 they are affinely independent, so they span a simplex of
dimension d - 1. For small δ the form of p stays positive at the points of the other simplices, because each value is a·(q - p) plus δ times a constant. So the hyperplane
of p cuts the hull of all these simplices in the simplex of p, and this simplex is a facet. The simplices are pairwise disjoint, since the form of p is 0 on the simplex of p and
positive on the others. Each point is a vertex: add a large multiple of the form of the facet to a form that is 0 at this vertex of the simplex only.

=== FIDELITY
Paper: Step 7.d. The proofs of Corollaries 7.1 to 7.4 use it.
`simplices_of_pos`: with strict positivity the points form a `d`-polytope and each simplex is a facet. `simplices_small`: strict positivity holds for each small δ. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `simplices_small` and `simplices_of_pos` WEAKER, each alone: the first has only the positivity for small δ, the second takes it as a hypothesis and gives the polytope, its vertices and the facets. Missing in both: that p_i is a vertex of its simplex (the case k = m_i), and that the simplices are pairwise disjoint. `small_simplices` (file `SmallSimplicesAll`) has the whole statement, with these two clauses.

=== STATEMENTS
`lf_comb` `lf_pos_convex` `convexIndependent_of_forms` `span_top_of_forms` `facet_of_multiples` `small_corner` `lf_small` `simplices_of_pos` `simplices_small`

Reader, against the printed text: `simplices_small` WEAKER: only that the forms are positive for small δ. `small_simplices` has the rest. `simplices_of_pos` WEAKER: the positivity is a hypothesis; not in it: the simplices are disjoint and p_i is a vertex. `small_simplices` has the rest.
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- The affine form `b + ∑ a_k x_k`. -/
def lf (b : ℝ) (a x : Fin d → ℝ) : ℝ := b + ∑ k, a k * x k

theorem lf_comb {ι : Type*} (s : Finset ι) (b : ℝ) (a : Fin d → ℝ) (c : ι → ℝ) (x : ι → Fin d → ℝ) (h : ∑ i ∈ s, c i = 1) :
    lf b a (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i * lf b a (x i) := by
  unfold lf
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem lf_pos_convex (b : ℝ) (a : Fin d → ℝ) : Convex ℝ {x : Fin d → ℝ | 0 < lf b a x} := by
  intro x hx y hy s t hs ht st
  have := lf_comb (Finset.univ : Finset (Fin 2)) b a ![s, t] ![x, y] (by simpa [Fin.sum_univ_two] using st)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  show 0 < lf b a (s • x + t • y)
  rw [this]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    rw [← h, this]; simpa using hy
  · have := mul_pos h hx
    have := mul_nonneg ht (le_of_lt hy)
    linarith

/-- Points that are zeros of non-negative forms with no other zero are in convex position. -/
theorem convexIndependent_of_forms {V : Type} {v : V → Fin d → ℝ} (h : ∀ i, IsFace v {i}) : ConvexIndependent ℝ v := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨b, a, h1, h2⟩ := h i
  have : convexHull ℝ (v '' (s \ {i})) ⊆ {x | 0 < lf b a x} := by
    refine convexHull_min ?_ (lf_pos_convex b a)
    rintro _ ⟨j, ⟨-, hj⟩, rfl⟩
    refine lt_of_le_of_ne (h1 j) fun q => hj ?_
    rw [h2]; exact q.symm
  have q := this hi
  have : i ∈ ({i} : Set V) := rfl
  rw [h2] at this
  exact absurd this (ne_of_gt q)

/-- Points on which no nonzero affine form vanishes span the space. -/
theorem span_top_of_forms {V : Type} [Nonempty V] {v : V → Fin d → ℝ} (h : ∀ b a, (∀ i, lf b a (v i) = 0) → a = 0) : affineSpan ℝ (Set.range v) = ⊤ := by
  by_contra n
  obtain ⟨i0⟩ := ‹Nonempty V›
  have hi0 : v i0 ∈ affineSpan ℝ (Set.range v) := subset_affineSpan ℝ _ ⟨i0, rfl⟩
  have : (affineSpan ℝ (Set.range v)).direction ≠ ⊤ := fun q => n ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hi0⟩).1 q)
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 this)
  let a : Fin d → ℝ := fun k => f (Pi.single k 1)
  have e : ∀ x, f x = ∑ k, a k * x k := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_eq_mul, mul_comm]; show f _ * _ = f _ * _; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  have a0 : a = 0 := h (-f (v i0)) a fun i => by
    have : v i -ᵥ v i0 ∈ (affineSpan ℝ (Set.range v)).direction := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩) hi0
    have := hf this
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
    unfold lf; rw [← e]; linarith
  exact f0 (LinearMap.ext fun x => by rw [e, a0]; simp)

/-- The zero set of a form that is `≥ 0` is a facet if each form that vanishes on it is a multiple of this form. -/
theorem facet_of_multiples {V : Type} {v : V → Fin d → ℝ} {b : ℝ} {a : Fin d → ℝ} {Z : Set V} (h0 : ∀ i, 0 ≤ lf b a (v i)) (hZ : Z = {i | lf b a (v i) = 0}) (ne : Z ≠ Set.univ)
    (h : ∀ b' a', (∀ i ∈ Z, lf b' a' (v i) = 0) → ∃ r : ℝ, b' = r * b ∧ a' = r • a) : IsFacet v Z := by
  refine ⟨⟨b, a, h0, hZ⟩, ne, ?_⟩
  rintro Z' ⟨b', a', -, rfl⟩ s
  obtain ⟨r, rfl, rfl⟩ := h b' a' fun i hi => s hi
  have e : ∀ i, r * b + ∑ k, (r • a) k * v i k = r * lf b a (v i) := fun i => by
    unfold lf; rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  by_cases r0 : r = 0
  · right; ext i; simp [r0]
  · left; rw [hZ]; ext i; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e]; exact ⟨fun h => (mul_eq_zero.1 h).resolve_left r0, fun h => by rw [h, mul_zero]⟩

/-! ## Small simplices at points in convex position -/

/-- the vertices of a small simplex at the point `p` in the hyperplane `a · (x - p) = 0` -/
def smallSimplex (p a : Fin d → ℝ) (m : Fin d) (δ : ℝ) (k : Fin d) : Fin d → ℝ := fun n => p n + δ * (a m * (if n = k then 1 else 0) - a k * (if n = m then 1 else 0))

theorem small_corner (p a : Fin d → ℝ) (m : Fin d) (δ : ℝ) : smallSimplex p a m δ m = p := by
  funext n; simp [smallSimplex]

theorem lf_small (b : ℝ) (c p a : Fin d → ℝ) (m : Fin d) (δ : ℝ) (k : Fin d) : lf b c (smallSimplex p a m δ k) = lf b c p + δ * (a m * c k - a k * c m) := by
  unfold lf smallSimplex
  have : ∀ n, c n * (p n + δ * (a m * (if n = k then 1 else 0) - a k * (if n = m then 1 else 0))) = c n * p n + ((if n = k then δ * a m * c n else 0) - (if n = m then δ * a k * c n else 0)) := fun n => by
    split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {ι : Type}

/-- All the small simplices at the points `p i`. -/
def allSimplices (p a : ι → Fin d → ℝ) (m : ι → Fin d) (δ : ℝ) : ι × Fin d → Fin d → ℝ := fun q => smallSimplex (p q.1) (a q.1) (m q.1) δ q.2

theorem simplices_of_pos [Finite ι] [Nontrivial ι] {p a : ι → Fin d → ℝ} {m : ι → Fin d} (am : ∀ i, a i (m i) ≠ 0) {δ : ℝ} (δ0 : 0 < δ)
    (h : ∀ i q, q.1 ≠ i → 0 < lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q)) :
    IsPolytope (allSimplices p a m δ) ∧ ∀ i, IsFacet (allSimplices p a m δ) {q | q.1 = i} := by
  have z : ∀ i k, lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ (i, k)) = 0 := fun i k => by
    unfold allSimplices; rw [lf_small]; unfold lf; ring
  have nn : ∀ i q, 0 ≤ lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := fun i q => by
    by_cases e : q.1 = i
    · subst e; exact (z q.1 q.2).ge
    · exact (h i q e).le
  have Zi : ∀ i, {q : ι × Fin d | q.1 = i} = {q | lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) = 0} := fun i => by
    ext q; constructor
    · rintro rfl; exact z q.1 q.2
    · intro e; by_contra n; exact (h i q n).ne' e
  have mult : ∀ i b' a', (∀ q ∈ {q : ι × Fin d | q.1 = i}, lf b' a' (allSimplices p a m δ q) = 0) → ∃ r : ℝ, b' = r * (-∑ k, a i k * p i k) ∧ a' = r • a i := fun i b' a' H => by
    have h1 : lf b' a' (p i) = 0 := by have := H (i, m i) rfl; unfold allSimplices at this; rwa [small_corner] at this
    have h2 : ∀ k, a i (m i) * a' k = a i k * a' (m i) := fun k => by
      have := H (i, k) rfl
      unfold allSimplices at this; rw [lf_small, h1, zero_add] at this
      linarith [(mul_eq_zero.1 this).resolve_left δ0.ne']
    have h3 : a' = (a' (m i) / a i (m i)) • a i := by
      funext k; rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (am i)]; linarith [h2 k]
    refine ⟨a' (m i) / a i (m i), ?_, h3⟩
    unfold lf at h1
    have : ∑ k, a' k * p i k = a' (m i) / a i (m i) * ∑ k, a i k * p i k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => rw [h3]
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    linarith
  have facet : ∀ i, IsFacet (allSimplices p a m δ) {q | q.1 = i} := fun i => by
    refine facet_of_multiples (nn i) (Zi i) (fun u => ?_) (mult i)
    obtain ⟨j, hj⟩ := exists_ne i
    have : (j, m j) ∈ {q : ι × Fin d | q.1 = i} := by rw [u]; trivial
    exact hj this
  refine ⟨⟨?_, convexIndependent_of_forms fun q => ?_⟩, facet⟩
  · obtain ⟨i, j, ij⟩ := exists_pair_ne ι
    have : Nonempty (ι × Fin d) := ⟨(i, m i)⟩
    refine span_top_of_forms fun b' a' H => ?_
    obtain ⟨r, hb, ha⟩ := mult i b' a' fun q _ => H q
    have q1 := H (j, m j)
    have q2 := h i (j, m j) ij.symm
    have e : lf b' a' (allSimplices p a m δ (j, m j)) = r * lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ (j, m j)) := by
      rw [hb, ha]; unfold lf; rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [e] at q1
    rw [ha, (mul_eq_zero.1 q1).resolve_right q2.ne', zero_smul]
  · obtain ⟨i, k⟩ := q
    -- a form on the simplex `i` that is zero at `k` only
    obtain ⟨b', a', g0, g1⟩ : ∃ b' a', lf b' a' (allSimplices p a m δ (i, k)) = 0 ∧ ∀ k', k' ≠ k → 0 < lf b' a' (allSimplices p a m δ (i, k')) := by
      have D : δ * a i (m i) ≠ 0 := mul_ne_zero δ0.ne' (am i)
      by_cases km : k = m i
      · let c : Fin d → ℝ := fun n => if n = m i then 0 else (δ * a i (m i))⁻¹
        refine ⟨-∑ n, c n * p i n, c, ?_, fun k' hk' => ?_⟩
        · unfold allSimplices; rw [lf_small, km]; unfold lf; simp
        · unfold allSimplices; rw [lf_small]; unfold lf
          have e1 : c (m i) = 0 := ite_eq_left rfl
          have e2 : c k' = (δ * a i (m i))⁻¹ := ite_eq_right (by rw [← km]; exact hk')
          show 0 < -∑ n, c n * p i n + ∑ n, c n * p i n + δ * (a i (m i) * c k' - a i k' * c (m i))
          rw [e1, e2, mul_zero, sub_zero, ← mul_assoc, mul_inv_cancel₀ D]; norm_num
      · let c : Fin d → ℝ := fun n => if n = k then -(δ * a i (m i))⁻¹ else 0
        have e1 : c (m i) = 0 := ite_eq_right (Ne.symm km)
        have e2 : c k = -(δ * a i (m i))⁻¹ := ite_eq_left rfl
        refine ⟨1 - ∑ n, c n * p i n, c, ?_, fun k' hk' => ?_⟩
        · unfold allSimplices; rw [lf_small]; unfold lf
          show 1 - ∑ n, c n * p i n + ∑ n, c n * p i n + δ * (a i (m i) * c k - a i k * c (m i)) = 0
          rw [e1, e2, mul_zero, sub_zero, mul_neg, mul_neg, ← mul_assoc, mul_inv_cancel₀ D]; ring
        · unfold allSimplices; rw [lf_small]; unfold lf
          have e3 : c k' = 0 := ite_eq_right hk'
          show 0 < 1 - ∑ n, c n * p i n + ∑ n, c n * p i n + δ * (a i (m i) * c k' - a i k' * c (m i))
          rw [e1, e3]; norm_num
    -- add a large multiple of the form of the facet
    obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ q, 0 < lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) → 0 < lf b' a' (allSimplices p a m δ q) + N * lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := by
      let R : ι × Fin d → ℝ := fun q => -lf b' a' (allSimplices p a m δ q) / lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q)
      obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
      refine ⟨M + 1, fun q hq => ?_⟩
      have : R q ≤ M := hM ⟨q, rfl⟩
      have : -lf b' a' (allSimplices p a m δ q) ≤ M * lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := (div_le_iff₀ hq).1 this
      linarith
    have S : ∀ q, (b' + N * (-∑ k, a i k * p i k)) + ∑ n, (a' + N • a i) n * allSimplices p a m δ q n = lf b' a' (allSimplices p a m δ q) + N * lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := fun q => by
      unfold lf
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]; ring
    have P : ∀ q, q ≠ (i, k) → 0 < lf b' a' (allSimplices p a m δ q) + N * lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := by
      rintro ⟨j, k'⟩ hq
      by_cases ji : j = i
      · subst ji
        rw [z, mul_zero, add_zero]; exact g1 k' fun e => hq (by rw [e])
      · exact hN _ (h i _ ji)
    refine ⟨b' + N * (-∑ k, a i k * p i k), a' + N • a i, fun q => ?_, ?_⟩
    · rw [S]
      by_cases e : q = (i, k)
      · rw [e, g0, z]; simp
      · exact (P q e).le
    · ext q; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, S]
      constructor
      · rintro rfl; rw [g0, z]; simp
      · intro e; by_contra n; exact (P q n).ne' e

/-- For points with strict supporting forms each sufficiently small size gives a polytope with the small simplices as disjoint facets. -/
theorem simplices_small [Finite ι] {p a : ι → Fin d → ℝ} (m : ι → Fin d) (h : ∀ i j, j ≠ i → 0 < ∑ k, a i k * (p j k - p i k)) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 → ∀ i q, q.1 ≠ i → 0 < lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) := by
  have e : ∀ δ i q, lf (-∑ k, a i k * p i k) (a i) (allSimplices p a m δ q) = ∑ k, a i k * (p q.1 k - p i k) + δ * (a q.1 (m q.1) * a i q.2 - a q.1 q.2 * a i (m q.1)) := fun δ i q => by
    unfold allSimplices; rw [lf_small]; unfold lf; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  classical
  let R : ι × (ι × Fin d) → ℝ := fun x => if x.2.1 = x.1 then 0 else |a x.2.1 (m x.2.1) * a x.1 x.2.2 - a x.2.1 x.2.2 * a x.1 (m x.2.1)| / ∑ k, a x.1 k * (p x.2.1 k - p x.1 k)
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  refine ⟨(|M| + 1)⁻¹, by positivity, fun δ δ0 δ1 i q hq => ?_⟩
  rw [e]
  have h1 := h i q.1 hq
  have h2 : R (i, q) ≤ M := hM ⟨_, rfl⟩
  simp only [R, ite_eq_right hq] at h2
  rw [div_le_iff₀ h1] at h2
  have h3 : δ * (|M| + 1) < 1 := by rwa [lt_inv_comm₀ δ0 (by positivity), lt_inv_comm₀ (by positivity) δ0, ← one_div, lt_div_iff₀ (by positivity)] at δ1
  have h4 := neg_abs_le (a q.1 (m q.1) * a i q.2 - a q.1 q.2 * a i (m q.1))
  have h5 := le_abs_self M
  have h6 := abs_nonneg M
  generalize a q.1 (m q.1) * a i q.2 - a q.1 q.2 * a i (m q.1) = X at *
  generalize ∑ k, a i k * (p q.1 k - p i k) = Y at *
  have h7 : δ * |X| ≤ δ * (|M| * Y) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h5 h1.le)) δ0.le
  have h8 : δ * (|M| + 1) * Y < 1 * Y := mul_lt_mul_of_pos_right h3 h1
  have h9 : δ * -|X| ≤ δ * X := mul_le_mul_of_nonneg_left h4 δ0.le
  have := mul_pos δ0 h1
  nlinarith

end MarkedFacets.Marked
