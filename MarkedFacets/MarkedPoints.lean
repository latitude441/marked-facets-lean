/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallSimplices
public import MarkedFacets.RemarkUnique
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem D for one polytope: apply Theorem D to the basic set with one point, whose coordinates are the coordinates of X; a real algebraic point is a basic set, because each
real algebraic number is the only zero of a rational polynomial in some rational interval.
Subpolytopes: each p_i has a rational strict supporting form, because the forms that are strictly positive at the other differences are a non-empty open set. Put a small simplex
at each p_i in its supporting hyperplane, with vertex p_i (SmallSimplices), with rational δ. All coordinates are real algebraic. Theorem D for one polytope, with these simplices as the marked
facets, gives a projectively unique polytope P. In each realization one projective map takes all the simplices to the marked facets, so it takes each p_i to a vertex of P.

=== FIDELITY
Paper: Corollary 7.3. The printed text is in `CORRESPONDENCE.md`.
Lean: `subpolytope`. The points p_i need only be in convex position, at least two of them; they need not span. The projective map is a linear bijection of ℝ × ℝ^d with positive factors, for each realization.
`one_polytope`: Theorem D for one polytope with algebraic coordinates; `N` is a lower bound for the number of vertices. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `subpolytope` STRONGER: also more than N vertices for each N; the second sentence of the corollary is the case in which the points are the vertices of the given polytope. `one_polytope` is a step of the proof and no printed statement.

=== STATEMENTS
`singleton_basic` `one_polytope` `rational_forms` `subpolytope`
-/

open MarkedFacets.Challenge MvPolynomial

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- One point with real algebraic coordinates is a basic set. -/
theorem singleton_basic {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, IsAlgebraic ℚ (y i)) : IsBasic ({y} : Set (Fin n → ℝ)) := by
  classical
  choose m lo hi h1 h2 h3 h4 using fun i => PT4.G.isolate (hy i)
  have ev : ∀ (z : Fin n → ℝ) i, aeval z (Polynomial.aeval (X i : MvPolynomial (Fin n) ℚ) (m i)) = Polynomial.aeval (z i) (m i) := fun z i => by
    rw [← Polynomial.aeval_algHom_apply (aeval z) (X i), aeval_X]
  refine ⟨Finset.univ.image fun i => Polynomial.aeval (X i : MvPolynomial (Fin n) ℚ) (m i), (Finset.univ.image fun i => X i - C (lo i)) ∪ Finset.univ.image fun i => C (hi i) - X i, ?_⟩
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Finset.mem_union, or_imp, forall_and, ev]
  simp only [map_sub, aeval_X, aeval_C, eq_ratCast, sub_pos]
  constructor
  · rintro rfl; exact ⟨h3, h1, h2⟩
  · rintro ⟨q1, q2, q3⟩; funext i; exact h4 i _ (q2 i) (q3 i) (q1 i)

/-- **Theorem D for one polytope.** Let `X` be a polytope of dimension at least four with real algebraic coordinates, and let `𝓕` be a set of pairwise disjoint facets. There is a projectively unique
polytope that has these facets, and in each of its realizations one projective map takes all of them together to the marked facets. -/
theorem one_polytope (hd : 4 ≤ d) {A : Type} [Finite A] {X : A → Fin d → ℝ} (alg : ∀ a k, IsAlgebraic ℚ (X a k)) (hX : IsPolytope X) (𝓕 : Set (Set A)) (h𝓕 : ∀ G ∈ 𝓕, IsFacet X G)
    (dis : ∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G') (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ 𝓕, a ∈ G} → V), IsPolytope P ∧ N < Fintype.card V ∧ ProjectivelyUnique P ∧ Function.Injective e ∧
      (∀ G ∈ 𝓕, IsFacet P (e '' {a | a.1 ∈ G})) ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : {a // ∃ G ∈ 𝓕, a ∈ G} → ℝ),
        ∀ a, 0 < c a ∧ T (1, X a.1) = c a • ((1, w.1 (e a)) : ℝ × (Fin d → ℝ)) := by
  classical
  have := Fintype.ofFinite A
  let σ := Fintype.equivFin (A × Fin d)
  let y : Fin (Fintype.card (A × Fin d)) → ℝ := fun i => X (σ.symm i).1 (σ.symm i).2
  obtain ⟨V, fV, P, e, Θ, h1, h2, h3, -, h5, h6⟩ := Solution.theorem_D d hd _ {y} (singleton_basic fun i => alg _ _) ⟨y, rfl⟩ A (fun _ => X)
    (fun a k => ⟨MvPolynomial.X (σ (a, k)), 1, fun z => ⟨by simp, by
      have : z.1 = y := z.2
      simp [this, y]⟩⟩) (fun _ => hX) (fun _ _ _ => Iff.rfl) 𝓕 (fun _ => h𝓕) dis N
  refine ⟨V, fV, P, e, h1, h2, Remarks.unique_of_one_class h1 Θ.injective.subsingleton, h3, fun G hG => (h5 G hG).1, fun w => h6 w⟩

/-- Rational strict supporting forms at the points of a finite set in convex position. -/
theorem rational_forms {ι : Type} [Finite ι] {p : ι → Fin d → ℝ} (h : ConvexIndependent ℝ p) (i : ι) : ∃ a : Fin d → ℚ, ∀ j, j ≠ i → 0 < ∑ k, (a k : ℝ) * (p j k - p i k) := by
  have q := convexIndependent_iff_notMem_convexHull_sdiff.1 h i Set.univ
  have fin : (p '' (Set.univ \ {i})).Finite := Set.toFinite _
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (p '' (Set.univ \ {i}))) (fin.isClosed_convexHull ℝ) q
  let U : Set (Fin d → ℝ) := {a | ∀ j, j ≠ i → 0 < ∑ k, a k * (p j k - p i k)}
  have oU : IsOpen U := by
    have : U = ⋂ j : ι, {a | j ≠ i → 0 < ∑ k, a k * (p j k - p i k)} := by ext a; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases ji : j = i
    · simp [ji]
    · simp only [ne_eq, ji, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const)
  have nU : U.Nonempty := ⟨fun k => f (Pi.single k 1), fun j hj => by
    have e : ∑ k, f (Pi.single k 1) * (p j k - p i k) = f (p j - p i) := by
      conv_rhs => rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (p j - p i)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [smul_eq_mul, mul_comm]; show _ * f _ = _ * f _; congr 2; funext l; simp [Pi.single_apply, eq_comm]
    rw [e, map_sub]
    have := h2 (p j) (subset_convexHull ℝ _ ⟨j, ⟨trivial, hj⟩, rfl⟩)
    linarith⟩
  have dn : DenseRange (fun a : Fin d → ℚ => fun k => (a k : ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨a, ha⟩ := dn.exists_mem_open oU nU
  exact ⟨a, ha⟩

/-- **Subpolytopes in the same dimension.** Let `d ≥ 4`, and let `p i` be finitely many points of `ℝ^d` with real algebraic coordinates, at least two, none in the convex hull of the others. There is a
projectively unique `d`-polytope `P` with vertices `e i` such that in each realization of `P` one projective map takes each `p i` to the vertex `e i`. -/
theorem subpolytope (hd : 4 ≤ d) {ι : Type} [Finite ι] [Nontrivial ι] {p : ι → Fin d → ℝ} (alg : ∀ i k, IsAlgebraic ℚ (p i k)) (cp : ConvexIndependent ℝ p) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ι → V), IsPolytope P ∧ N < Fintype.card V ∧ ProjectivelyUnique P ∧ Function.Injective e ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : ι → ℝ), ∀ i, 0 < c i ∧ T (1, p i) = c i • ((1, w.1 (e i)) : ℝ × (Fin d → ℝ)) := by
  choose a ha using rational_forms cp
  have hm : ∀ i, ∃ m, (a i m : ℝ) ≠ 0 := fun i => by
    by_contra n
    push Not at n
    obtain ⟨j, hj⟩ := exists_ne i
    have := ha i j hj
    simp [n] at this
  choose m hm using hm
  obtain ⟨δ0, h0, h⟩ := simplices_small (a := fun i k => (a i k : ℝ)) m ha
  obtain ⟨δ, δ1, δ2⟩ := exists_rat_btwn h0
  obtain ⟨hP, hF⟩ := simplices_of_pos (a := fun i k => (a i k : ℝ)) hm δ1 (h δ δ1 δ2)
  obtain ⟨V, fV, P, e, h1, h2, h3, h4, -, h6⟩ := one_polytope hd (X := allSimplices p (fun i k => (a i k : ℝ)) m δ) (fun q k => by
      have r : ∀ q : ℚ, IsAlgebraic ℚ (q : ℝ) := fun q => isAlgebraic_algebraMap q
      unfold allSimplices smallSimplex
      refine (alg _ _).add ((r δ).mul (((r _).mul ?_).sub ((r _).mul ?_))) <;> split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero) hP
    (Set.range fun i => {q : ι × Fin d | q.1 = i}) (by rintro _ ⟨i, rfl⟩; exact hF i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne; exact Set.disjoint_left.2 fun q (hi : q.1 = i) (hj : q.1 = j) => ne (by rw [← hi, ← hj])) N
  have mem : ∀ i, ∃ G ∈ Set.range (fun i => {q : ι × Fin d | q.1 = i}), ((i, m i) : ι × Fin d) ∈ G := fun i => ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨V, fV, P, fun i => e ⟨(i, m i), mem i⟩, h1, h2, h3, fun i j q => congrArg (fun x => x.1.1) (h4 q), fun w => ?_⟩
  obtain ⟨T, c, hT⟩ := h6 w
  refine ⟨T, fun i => c ⟨(i, m i), mem i⟩, fun i => ?_⟩
  have := hT ⟨(i, m i), mem i⟩
  simp only [allSimplices, small_corner] at this
  exact this

end MarkedFacets.Marked
