/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StackedForms
public import MarkedFacets.MarkedPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Take finitely many real algebraic points u_i on the unit sphere such that each unit vector b has b·u_i ≥ 0.99 for some i. They are in convex position. By `subpolytope` there is a projectively unique P such that in each realization
one projective map takes the u_i to vertices of P. Suppose that all vertices of some realization are vertices of a stacked polytope Q. Pull the facet forms of Q and the vertices of Q back by the projective map. The pulled back forms g = (A, b), A t - b·x,
are ≥ 0 at all (1, u_i), and at each u_i one of them is 0. So 0.99|b| ≤ A, and each pulled back point (t, x) of Q has t > 0 and |x| ≤ 1.2 t (`point_bound`). The centre 0 is in the hull of the u_i, so its image is in Q, hence in one of
the simplices of the covering of StackedForms. Each two vertices x_i, x_j of this simplex lie on one common facet form g, so b·(t_j x_i + t_i x_j) = 2 A t_i t_j ≥ 1.98 |b| t_i t_j. With |x_i| ≤ 1.2 t_i this gives x_i·x_j ≥ 0.5 t_i t_j. But 0 is a
combination Σ μ_j x_j with μ_j ≥ 0 and Σ μ_j t_j > 0. Then 0 = |Σ μ_j x_j|² ≥ 0.5 (Σ μ_j t_j)² > 0, a contradiction.

=== FIDELITY
Paper: Corollary 7.4. The printed text is in `CORRESPONDENCE.md`.
Lean: `not_subpolytope_of_stacked`: for every realization w of P and every stacked vertex set Q, the vertices of w are not all in Q. `N` is a lower bound for the number of vertices of P. Realizations of P, not only P itself, so this is the negation of Shephard's
conjecture for combinatorial types and for projective images. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `not_subpolytope_of_stacked` STRONGER: also more than N vertices for each N.

=== STATEMENTS
`form_bound` `point_bound` `no_simplex` `net_ex` `inner_fin` `not_subpolytope_of_stacked`
-/

open MarkedFacets.Challenge RealInnerProductSpace

namespace MarkedFacets.Marked

section ball
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} {u : ι → E}

/-- forms `(A, b)`, `(t, x) ↦ A t - ⟪b, x⟫`, that are `≥ 0` on a fine net of the unit sphere -/
theorem form_bound (net : ∀ b : E, ‖b‖ = 1 → ∃ i, 0.99 ≤ ⟪b, u i⟫) {A : ℝ} {b : E} (hb : b ≠ 0) (h : ∀ i, ⟪b, u i⟫ ≤ A) : 0.99 * ‖b‖ ≤ A := by
  have n0 := norm_pos_iff.2 hb
  obtain ⟨i, hi⟩ := net (‖b‖⁻¹ • b) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ n0] at hi
  exact hi.trans (h i)

theorem point_bound (hu : ∀ i, ‖u i‖ = 1) (net : ∀ b : E, ‖b‖ = 1 → ∃ i, 0.99 ≤ ⟪b, u i⟫) {𝓖 : Set (ℝ × E)} (g1 : ∀ g ∈ 𝓖, ∀ i, ⟪g.2, u i⟫ ≤ g.1) (g2 : ∀ g ∈ 𝓖, g ≠ 0)
    (g4 : ∀ i, ∃ g ∈ 𝓖, g.1 = ⟪g.2, u i⟫) {t : ℝ} {x : E} (z0 : t ≠ 0 ∨ x ≠ 0) (g3 : ∀ g ∈ 𝓖, ⟪g.2, x⟫ ≤ g.1 * t) (ne : Nonempty ι) : 0 < t ∧ ‖x‖ ≤ 1.2 * t := by
  have b0 : ∀ i, ∀ g ∈ 𝓖, g.1 = ⟪g.2, u i⟫ → g.2 ≠ 0 := fun i g hg h q => g2 g hg (Prod.ext (by rw [h, q, inner_zero_left]; rfl) q)
  by_cases x0 : x = 0
  · obtain ⟨i⟩ := ne
    obtain ⟨g, hg, h⟩ := g4 i
    have q := g3 g hg
    have r := form_bound net (b0 i g hg h) (g1 g hg)
    have n0 := norm_pos_iff.2 (b0 i g hg h)
    rw [x0, inner_zero_right] at q
    have t0 : t ≠ 0 := z0.resolve_right (not_not.2 x0)
    have A0 : 0 < g.1 := by linarith
    have : 0 < t := lt_of_le_of_ne (nonneg_of_mul_nonneg_right q A0) t0.symm
    exact ⟨this, by rw [x0, norm_zero]; positivity⟩
  · have r0 := norm_pos_iff.2 x0
    obtain ⟨i, hi⟩ := net (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ r0.ne'])
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ r0] at hi
    obtain ⟨g, hg, h⟩ := g4 i
    have n0 := norm_pos_iff.2 (b0 i g hg h)
    have q := g3 g hg
    have r := form_bound net (b0 i g hg h) (g1 g hg)
    -- the normalized form
    let c : E := ‖g.2‖⁻¹ • g.2
    let a : ℝ := ‖g.2‖⁻¹ * g.1
    have ca : a = ⟪c, u i⟫ := by simp only [a, c, real_inner_smul_left, h]
    have c1 : ‖c‖ = 1 := by simp only [c]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
    have a1 : a ≤ 1 := by rw [ca]; have := real_inner_le_norm c (u i); rwa [c1, hu, one_mul] at this
    have a2 : 0.99 ≤ a := by simp only [a]; rw [inv_mul_eq_div, le_div_iff₀ n0]; exact r
    have q' : ⟪c, x⟫ ≤ a * t := by
      simp only [a, c, real_inner_smul_left, mul_assoc]; exact mul_le_mul_of_nonneg_left q (inv_nonneg.2 n0.le)
    have d1 : ‖c - u i‖ ≤ 0.15 := by
      have : ‖c - u i‖ ^ 2 = 2 - 2 * a := by rw [norm_sub_sq_real, c1, hu, ← ca]; ring
      exact abs_le_of_sq_le_sq' (by rw [this]; norm_num; linarith) (by norm_num) |>.2
    have d2 : -(0.15 * ‖x‖) ≤ ⟪c - u i, x⟫ := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm (c - u i) x)
      have := mul_le_mul_of_nonneg_right d1 r0.le
      linarith
    rw [inner_sub_left, real_inner_comm x (u i)] at d2
    have d3 : 0.84 * ‖x‖ ≤ a * t := by linarith
    have t0 : 0 < t := by
      by_contra n
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 n)
      nlinarith
    exact ⟨t0, by nlinarith⟩

/-- No simplex around the centre of the ball has all its edges on supporting hyperplanes of a set close to the ball. -/
theorem no_simplex (hu : ∀ i, ‖u i‖ = 1) (net : ∀ b : E, ‖b‖ = 1 → ∃ i, 0.99 ≤ ⟪b, u i⟫) {𝓖 : Set (ℝ × E)} (g1 : ∀ g ∈ 𝓖, ∀ i, ⟪g.2, u i⟫ ≤ g.1) (g2 : ∀ g ∈ 𝓖, g ≠ 0)
    (g4 : ∀ i, ∃ g ∈ 𝓖, g.1 = ⟪g.2, u i⟫) (ne : Nonempty ι) {κ : Type} [Fintype κ] {t : κ → ℝ} {x : κ → E} (z0 : ∀ j, t j ≠ 0 ∨ x j ≠ 0) (g3 : ∀ g ∈ 𝓖, ∀ j, ⟪g.2, x j⟫ ≤ g.1 * t j)
    (pair : ∀ i j, ∃ g ∈ 𝓖, ⟪g.2, x i⟫ = g.1 * t i ∧ ⟪g.2, x j⟫ = g.1 * t j) {μ : κ → ℝ} (m0 : ∀ j, 0 ≤ μ j) (mt : 0 < ∑ j, μ j * t j) (mx : ∑ j, μ j • x j = 0) : False := by
  have pb := fun j => point_bound hu net g1 g2 g4 (z0 j) (fun g hg => g3 g hg j) ne
  have ip : ∀ i j, 0.5 * (t i * t j) ≤ ⟪x i, x j⟫ := fun i j => by
    obtain ⟨g, hg, h1, h2⟩ := pair i j
    obtain ⟨ti, xi⟩ := pb i
    obtain ⟨tj, xj⟩ := pb j
    have b0 : g.2 ≠ 0 := fun q => by
      rw [q, inner_zero_left] at h1
      exact g2 g hg (Prod.ext ((mul_eq_zero.1 h1.symm).resolve_right ti.ne') q)
    have n0 := norm_pos_iff.2 b0
    have r := form_bound net b0 (g1 g hg)
    have tt := mul_pos ti tj
    have e : ⟪g.2, t j • x i + t i • x j⟫ = 2 * g.1 * (t i * t j) := by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; ring
    have c1 : 1.98 * (t i * t j) ≤ ‖t j • x i + t i • x j‖ := by
      have := real_inner_le_norm g.2 (t j • x i + t i • x j)
      rw [e] at this
      have h3 : 2 * (0.99 * ‖g.2‖) * (t i * t j) ≤ 2 * g.1 * (t i * t j) := by
        apply mul_le_mul_of_nonneg_right _ tt.le; linarith
      have h4 : ‖g.2‖ * (1.98 * (t i * t j)) ≤ ‖g.2‖ * ‖t j • x i + t i • x j‖ := by linarith
      exact le_of_mul_le_mul_left h4 n0
    have c2 : ‖t j • x i + t i • x j‖ ^ 2 = (t j * ‖x i‖) ^ 2 + 2 * (t i * t j) * ⟪x i, x j⟫ + (t i * ‖x j‖) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ti.le, Real.norm_of_nonneg tj.le]; ring
    have c3 : (1.98 * (t i * t j)) ^ 2 ≤ ‖t j • x i + t i • x j‖ ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
    have c4 : (t j * ‖x i‖) ^ 2 ≤ (1.2 * (t i * t j)) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have c5 : (t i * ‖x j‖) ^ 2 ≤ (1.2 * (t i * t j)) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    rw [c2] at c3
    have c6 : 2 * (t i * t j) * (0.5 * (t i * t j)) ≤ 2 * (t i * t j) * ⟪x i, x j⟫ := by nlinarith [sq_nonneg (t i * t j)]
    exact le_of_mul_le_mul_left c6 (by positivity)
  have s : ⟪∑ i, μ i • x i, ∑ j, μ j • x j⟫ = ∑ i, ∑ j, μ i * (μ j * ⟪x i, x j⟫) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [mx, inner_zero_left] at s
  have : 0.5 * ((∑ j, μ j * t j) * ∑ j, μ j * t j) ≤ ∑ i, ∑ j, μ i * (μ j * ⟪x i, x j⟫) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (ip i j) (mul_nonneg (m0 i) (m0 j))
    linarith
  have := mul_pos mt mt
  linarith
end ball

variable {d : ℕ}

/-- **A net of algebraic points on the unit sphere.** -/
theorem net_ex (d : ℕ) : ∃ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i k, IsAlgebraic ℚ (u i k)) ∧ ∀ b, ‖b‖ = 1 → ∃ i, 0.99 ≤ ⟪b, u i⟫ := by
  classical
  let q : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) := fun a => WithLp.toLp 2 fun k => (a k : ℝ)
  let U : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) := fun a => ‖q a‖⁻¹ • q a
  have dq : DenseRange q := by
    have h1 : DenseRange (fun a : Fin d → ℚ => fun k => (a k : ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.surjective.denseRange.comp h1 (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋃ a : {a // q a ≠ 0}, {b | 0.99 < ⟪b, U a.1⟫} := fun b hb => by
    have nb : ‖b‖ = 1 := by simpa using hb
    have b0 : b ≠ 0 := by rintro rfl; simp at nb
    have oW : IsOpen {y : EuclideanSpace ℝ (Fin d) | y ≠ 0 ∧ 0.99 * ‖y‖ < ⟪b, y⟫} := isOpen_ne.inter (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))
    obtain ⟨a, ha0, ha⟩ := dq.exists_mem_open oW ⟨b, b0, by rw [real_inner_self_eq_norm_sq, nb]; norm_num⟩
    refine Set.mem_iUnion.2 ⟨⟨a, ha0⟩, ?_⟩
    show 0.99 < ⟪b, ‖q a‖⁻¹ • q a⟫
    rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.2 ha0)]; exact ha
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover (fun a : {a // q a ≠ 0} => {b | 0.99 < ⟪b, U a.1⟫}) (fun a => isOpen_lt continuous_const (continuous_id.inner continuous_const)) cov
  let t : Finset (EuclideanSpace ℝ (Fin d)) := s.image fun a => U a.1
  have mt : ∀ i : Fin t.card, ∃ a : {a // q a ≠ 0}, U a.1 = (t.equivFin.symm i).1 := fun i => by
    obtain ⟨a, -, h⟩ := Finset.mem_image.1 (t.equivFin.symm i).2; exact ⟨a, h⟩
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, fun i j h => t.equivFin.symm.injective (Subtype.ext h), fun i => ?_, fun i k => ?_, fun b hb => ?_⟩
  · obtain ⟨a, h⟩ := mt i
    show ‖(t.equivFin.symm i).1‖ = 1
    rw [← h]; show ‖‖q a.1‖⁻¹ • q a.1‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 a.2).ne']
  · obtain ⟨a, h⟩ := mt i
    show IsAlgebraic ℚ ((t.equivFin.symm i).1 k)
    rw [← h]; show IsAlgebraic ℚ (‖q a.1‖⁻¹ * (a.1 k : ℝ))
    have r : ∀ q : ℚ, IsAlgebraic ℚ (q : ℝ) := fun q => isAlgebraic_algebraMap q
    refine (IsAlgebraic.inv ?_).mul (r _)
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : ‖q a.1‖ ^ 2 = ((∑ k, a.1 k ^ 2 : ℚ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [e]; exact r _
  · obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hs (show b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 by simpa using hb))
    refine ⟨t.equivFin ⟨U a.1, Finset.mem_image_of_mem _ ha⟩, ?_⟩
    show 0.99 ≤ ⟪b, (t.equivFin.symm (t.equivFin ⟨U a.1, Finset.mem_image_of_mem _ ha⟩)).1⟫
    rw [Equiv.symm_apply_apply]; exact le_of_lt h

theorem inner_fin (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

/-- **Shephard's conjecture fails in dimension four.** For each `d ≥ 4` there is a projectively unique `d`-polytope `P` such that no realization of `P` has its vertices among the vertices of a stacked polytope. -/
theorem not_subpolytope_of_stacked (hd : 4 ≤ d) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ N < Fintype.card V ∧ ProjectivelyUnique P ∧
    ∀ w : Realization P, ∀ Q : Set (Fin d → ℝ), IsStacked Q → ¬ Set.range w.1 ⊆ Q := by
  classical
  obtain ⟨n, u, ui, un, ua, net⟩ := net_ex d
  have e1 : ‖(EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))‖ = 1 := by simp
  obtain ⟨i0, hi0⟩ := net _ e1
  have nt : Nontrivial (Fin n) := by
    obtain ⟨i1, hi1⟩ := net (-u i0) (by rw [norm_neg, un])
    refine ⟨i0, i1, fun h => ?_⟩
    rw [← h, inner_neg_left, real_inner_self_eq_norm_sq, un] at hi1; norm_num at hi1
  have cp : ConvexIndependent ℝ fun i => (fun k => u i k : Fin d → ℝ) := convexIndependent_of_forms fun i => by
    have e : ∀ j, (1 : ℝ) + ∑ k, (fun k => -u i k) k * u j k = 1 - ⟪u i, u j⟫ := fun j => by rw [inner_fin]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    refine ⟨1, fun k => -u i k, fun j => ?_, ?_⟩
    · rw [e]; have := real_inner_le_norm (u i) (u j); rw [un, un] at this; linarith
    · ext j; rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, e]
      constructor
      · rintro rfl; rw [real_inner_self_eq_norm_sq, un]; norm_num
      · intro h
        have h' : ⟪u i, u j⟫ = 1 := by linarith
        exact (ui ((inner_eq_one_iff_of_norm_eq_one (un i) (un j)).1 h')).symm
  obtain ⟨V, fV, P, e, h1, h2, h3, h4, h5⟩ := subpolytope hd ua cp N
  refine ⟨V, fV, P, h1, h2, h3, fun w Q hQ sub => ?_⟩
  obtain ⟨T, c, hT⟩ := h5 w
  obtain ⟨𝓕, 𝓣, t⟩ := tame_stacked hd hQ
  have wQ : ∀ i, w.1 (e i) ∈ Q := fun i => sub ⟨_, rfl⟩
  -- a form of the stacked polytope as a linear form
  let Λ : (ℝ × (Fin d → ℝ)) → (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := fun f =>
    { toFun := fun z => f.1 * z.1 + ∑ k, f.2 k * z.2 k
      map_add' := fun z z' => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r z => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]; congr 1; ring; exact Finset.sum_congr rfl fun k _ => by ring }
  have Λ1 : ∀ f x, Λ f (1, x) = L f x := fun f x => by show f.1 * 1 + _ = _; rw [mul_one]; rfl
  -- its pullback
  let G : (ℝ × (Fin d → ℝ)) → ℝ × EuclideanSpace ℝ (Fin d) := fun f => (Λ f (T (1, 0)), WithLp.toLp 2 fun k => -Λ f (T (0, Pi.single k 1)))
  have dec : ∀ z : ℝ × (Fin d → ℝ), z = z.1 • ((1, 0) : ℝ × (Fin d → ℝ)) + ∑ k, z.2 k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := fun z => by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun l => ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have GΛ : ∀ f (z : ℝ × (Fin d → ℝ)), Λ f (T z) = (G f).1 * z.1 - ⟪(G f).2, WithLp.toLp 2 z.2⟫ := fun f z => by
    conv_lhs => rw [dec z]
    rw [map_add, map_add, map_smul, map_smul, map_sum, map_sum, inner_fin]
    simp only [map_smul, smul_eq_mul, G, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have Gu : ∀ f i, (G f).1 - ⟪(G f).2, u i⟫ = c i * L f (w.1 (e i)) := fun f i => by
    have := GΛ f (1, fun k => u i k)
    rw [(hT i).2, map_smul, Λ1, smul_eq_mul, mul_one] at this
    exact this.symm
  have Gy : ∀ f y, (G f).1 * (T.symm (1, y)).1 - ⟪(G f).2, WithLp.toLp 2 (T.symm (1, y)).2⟫ = L f y := fun f y => by
    rw [← GΛ, T.apply_symm_apply, Λ1]
  have G0 : ∀ f ∈ 𝓕, G f ≠ 0 := fun f hf q => by
    obtain ⟨x, -, hx⟩ := t.pos f hf
    have := Gy f x
    rw [q] at this; simp at this; exact hx.ne this
  -- the centre
  have hull : (0 : Fin d → ℝ) ∈ convexHull ℝ (Set.range fun i => (fun k => u i k : Fin d → ℝ)) := by
    by_contra n0
    obtain ⟨f, r, q1, q2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) ((Set.finite_range _).isClosed_convexHull ℝ) n0
    rw [map_zero] at q1
    let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => -f (Pi.single k 1)
    have eb : ∀ x : EuclideanSpace ℝ (Fin d), ⟪b, x⟫ = -f fun k => x k := fun x => by
      rw [inner_fin]
      conv_rhs => rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [smul_eq_mul, mul_comm, ← mul_neg]; show _ * -f _ = _ * -f _; congr 3; funext l; simp [Pi.single_apply, eq_comm]
    have neg : ∀ i, ⟪b, u i⟫ < 0 := fun i => by
      rw [eb]; have := q2 _ (subset_convexHull ℝ _ ⟨i, rfl⟩); linarith
    have b0 : b ≠ 0 := by intro q; have := neg i0; rw [q, inner_zero_left] at this; exact lt_irrefl _ this
    have := form_bound net b0 (A := 0) fun i => (neg i).le
    have := norm_pos_iff.2 b0
    linarith
  obtain ⟨lam, l0, l1, l2⟩ : ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • (fun k => u i k : Fin d → ℝ) = 0 := by
    rw [convexHull_range_eq_exists_affineCombination] at hull
    obtain ⟨s, w', a1, a2, a3⟩ := hull
    rw [Finset.affineCombination_eq_linear_combination _ _ _ a2] at a3
    refine ⟨fun i => if i ∈ s then w' i else 0, fun i => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter, a2], ?_⟩
    · dsimp only; split_ifs with h; exacts [a1 i h, le_rfl]
    · rw [← a3]; simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  have c0 : ∀ i, 0 < c i := fun i => (hT i).1
  let m : ℝ := ∑ i, lam i * c i
  have m0 : 0 < m := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < lam i := by
      by_contra q; push Not at q
      have := Finset.sum_nonpos q; rw [l1] at this; norm_num at this
    exact Finset.sum_pos' (fun i _ => mul_nonneg (l0 i) (c0 i).le) ⟨i, Finset.mem_univ i, mul_pos hi (c0 i)⟩
  let q : Fin d → ℝ := m⁻¹ • ∑ i, (lam i * c i) • w.1 (e i)
  have Tq : T (1, 0) = m • ((1, q) : ℝ × (Fin d → ℝ)) := by
    have a : ((1, 0) : ℝ × (Fin d → ℝ)) = ∑ i, lam i • ((1, fun k => u i k) : ℝ × (Fin d → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum, l1]) ?_
      rw [Prod.snd_sum]; exact l2.symm
    rw [a, map_sum]
    simp only [map_smul, (hT _).2, smul_smul]
    refine Prod.ext (by simp [Prod.fst_sum, m]) ?_
    rw [Prod.snd_sum]
    show _ = m • m⁻¹ • _
    rw [smul_smul, mul_inv_cancel₀ m0.ne', one_smul]; rfl
  have qf : ∀ f ∈ 𝓕, 0 ≤ L f q := fun f hf => by
    have a : m * L f q = ∑ i, lam i * (c i * L f (w.1 (e i))) := by
      rw [← Λ1, ← smul_eq_mul, ← map_smul, ← Tq, GΛ]
      have a : ∀ i, lam i * (c i * L f (w.1 (e i))) = lam i * (G f).1 - lam i * ⟪(G f).2, u i⟫ := fun i => by rw [← Gu]; ring
      simp only [a, Finset.sum_sub_distrib, ← Finset.sum_mul, l1]
      congr 1
      · ring
      · rw [show (WithLp.toLp 2 ((1, 0) : ℝ × (Fin d → ℝ)).2 : EuclideanSpace ℝ (Fin d)) = ∑ i, lam i • u i from ?_, inner_sum]
        · exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
        · ext k
          have := congrFun l2 k
          simp only [Finset.sum_apply, Pi.smul_apply] at this
          simpa using this.symm
    have b : 0 ≤ m * L f q := by rw [a]; exact Finset.sum_nonneg fun i _ => mul_nonneg (l0 i) (mul_nonneg (c0 i).le (t.nn f hf _ (wQ i)))
    exact nonneg_of_mul_nonneg_right b m0
  obtain ⟨τ, hτ, qτ⟩ := t.cover q qf
  obtain ⟨κ, fκ, μ, z, a1, a2, a3, a4⟩ := mem_convexHull_iff_exists_fintype.1 qτ
  have zQ : ∀ j, z j ∈ Q := fun j => t.sub τ hτ (a3 j)
  have sm : ∑ j, μ j • T.symm (1, z j) = m⁻¹ • ((1, 0) : ℝ × (Fin d → ℝ)) := by
    have a : ((1, q) : ℝ × (Fin d → ℝ)) = ∑ j, μ j • ((1, z j) : ℝ × (Fin d → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum, a2]) ?_
      rw [Prod.snd_sum]; exact a4.symm
    have b : T.symm (1, q) = m⁻¹ • ((1, 0) : ℝ × (Fin d → ℝ)) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, Tq, smul_smul, inv_mul_cancel₀ m0.ne', one_smul]
    rw [← b, a, map_sum]; simp only [map_smul]
  refine no_simplex (𝓖 := G '' 𝓕) un net ?_ ?_ ?_ ⟨i0⟩ (t := fun j => (T.symm (1, z j)).1) (x := fun j => WithLp.toLp 2 (T.symm (1, z j)).2) (fun j => ?_) ?_ ?_ a1 ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩ i
    have := Gu f i
    have := mul_nonneg (c0 i).le (t.nn f hf _ (wQ i))
    linarith
  · rintro _ ⟨f, hf, rfl⟩; exact G0 f hf
  · intro i
    obtain ⟨f, hf, h⟩ := t.on _ (wQ i)
    refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    have := Gu f i
    rw [h, mul_zero] at this; linarith
  · by_contra n
    push Not at n
    have : T.symm (1, z j) = 0 := Prod.ext n.1 (by have := congrArg (WithLp.ofLp) n.2; simpa using this)
    rw [LinearEquiv.symm_apply_eq, map_zero] at this
    exact one_ne_zero (congrArg Prod.fst this)
  · rintro _ ⟨f, hf, rfl⟩ j
    have := Gy f (z j)
    have := t.nn f hf _ (zQ j)
    linarith
  · intro i j
    obtain ⟨f, hf, -, -, h1, h2, -⟩ := t.pair τ hτ _ (a3 i) _ (a3 j)
    refine ⟨_, ⟨f, hf, rfl⟩, ?_, ?_⟩
    · have := Gy f (z i); rw [h1] at this; linarith
    · have := Gy f (z j); rw [h2] at this; linarith
  · have := congrArg Prod.fst sm
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one] at this
    rw [this]; exact inv_pos.2 m0
  · have := congrArg Prod.snd sm
    simp only [Prod.snd_sum, Prod.smul_snd, smul_zero] at this
    ext k
    have := congrFun this k
    simpa [Finset.sum_apply] using this

end MarkedFacets.Marked
