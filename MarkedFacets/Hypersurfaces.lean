/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StackedForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let W be the space of the polynomials of degree at most K + 1. There are rational points q_1, …, q_r, in given small boxes near points of a parabola, such that a polynomial in W that vanishes at all q_i is 0: choose them one after the
other, each outside the zero set of a non-zero polynomial that vanishes at the earlier ones. Evaluation at the q_i is then injective on W, and it stays injective for points within some ε of the q_i, by compactness of the unit sphere of W.
Points near a parabola have strict supporting forms, so `SmallSimplices.lean` gives a rational polytope X with small simplices at the q_i as disjoint facets, each within ε of q_i. Theorem D with the constant family X over S and these facets gives P. Take a
realization w of P and a polynomial p of degree at most K with a zero on each marked facet. Pull p back by the projective map T from X to w and clear the denominator with a power of the form of T: the result p' has degree at most K + 1
and a zero within ε of each q_i, so p' = 0. So p times a non-zero affine form is 0, and p = 0.
Scribability: if a quadratic polynomial is ≥ 0 at the vertices and ≤ 0 at some point of a facet, it has a zero on this facet. This contradicts the case K = 2.

=== FIDELITY
Paper: Corollary 7.2. The printed text is in `CORRESPONDENCE.md`.
Lean: `no_hypersurface`, `no_quadric` and `not_scribable`. A hypersurface is the zero set of a non-zero real polynomial of total degree at most K, facets are convex hulls of their vertices, and all realizations are meant.
Chen and Padrol (Definitions 3.6 and 3.8) work with cones and with the ball of a quadratic form: a vertex that avoids the ball in the strong sense has a value ≥ 0 of the form, and a facet that cuts it in the strong sense has a point with a value ≤ 0. A linear map takes
the cone to the cone over a polytope in ℝ^d and the form to another quadratic form. So `no_quadric` contains the strong version of their Conjecture 8.1. The weak version, in which only the span of a facet has to meet the ball, is not claimed. `not_scribable` is the case of a ball of ℝ^d. The ball has positive radius. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `no_hypersurface`, `no_quadric`, `not_scribable` STRONGER: also more than N vertices for each N; the degree 0 is allowed; `not_scribable` excludes each round ball of ℝ^d with all vertices outside its interior and a point in each facet.

=== STATEMENTS
`eval_lin` `deg_lin` `pull` `generic_points` `stable_points` `hull_back` `parts` `no_hypersurface` `no_quadric` `not_scribable`

Reader, against the printed text: `not_scribable` STRONGER: the sentence on balls in Section 1.5, for each S and with more than N vertices.
-/

open MarkedFacets.Challenge MvPolynomial

namespace MarkedFacets.Marked

variable {d : ℕ}

/-! ## Polynomials of bounded degree at generic points -/

/-- the polynomial of an affine form -/
noncomputable def lin (f : ℝ × (Fin d → ℝ)) : MvPolynomial (Fin d) ℝ := C f.1 + ∑ k, C (f.2 k) * X k

theorem eval_lin (f : ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) : eval x (lin f) = L f x := by simp [lin, L, lf]

theorem deg_lin (f : ℝ × (Fin d → ℝ)) : (lin f).totalDegree ≤ 1 := by
  unfold lin
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)))
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

/-- the pullback of a polynomial of degree at most `K` under a projective map -/
theorem pull (K : ℕ) (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≤ K) (l0 : ℝ × (Fin d → ℝ)) (l : Fin d → ℝ × (Fin d → ℝ)) :
    ∃ p' : MvPolynomial (Fin d) ℝ, p'.totalDegree ≤ K ∧ ∀ (x y : Fin d → ℝ) (t : ℝ), L l0 x = t → (∀ k, L (l k) x = t * y k) → eval x p' = t ^ K * eval y p := by
  have dg : ∀ α ∈ p.support, ∑ k, α k ≤ K := fun α hα => by
    have := (le_totalDegree hα).trans hp
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  refine ⟨∑ α ∈ p.support, C ((p.coeff α)) * (lin l0 ^ (K - ∑ k, α k) * ∏ k, lin (l k) ^ α k), ?_, fun x y t h0 h => ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (lin l0 ^ (K - ∑ k, α k)).totalDegree ≤ K - ∑ k, α k := (totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left (K - ∑ k, α k) (deg_lin l0); omega)
    have h2 : (∏ k, lin (l k) ^ α k).totalDegree ≤ ∑ k, α k := (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun k _ => (totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left (α k) (deg_lin (l k)); omega))
    have := dg α hα
    omega
  · rw [map_sum, eval_eq' y p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_mul, eval_C, map_mul, map_pow, eval_lin, h0, map_prod]
    simp only [map_pow, eval_lin, h, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have := dg α hα
    calc _ = (p.coeff α) * (t ^ (K - ∑ k, α k) * t ^ (∑ k, α k)) * ∏ k, y k ^ α k := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel this]; ring

/-- generic rational points in given boxes -/
theorem generic_points (n : ℕ) : ∀ (W : Submodule ℝ (MvPolynomial (Fin d) ℝ)) [FiniteDimensional ℝ W], Module.finrank ℝ W ≤ n → ∀ lo hi : Fin n → Fin d → ℝ, (∀ i k, lo i k < hi i k) →
    ∃ q : Fin n → Fin d → ℚ, (∀ i k, lo i k < q i k ∧ (q i k : ℝ) < hi i k) ∧ ∀ p ∈ W, (∀ i, eval (fun k => (q i k : ℝ)) p = 0) → p = 0 := by
  induction n with
  | zero =>
    intro W _ hW lo hi _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun p hp _ => ?_⟩
    rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)] at hp; exact (Submodule.mem_bot ℝ).1 hp
  | succ n ih =>
    intro W _ hW lo hi lh
    -- the first point
    obtain ⟨q0, h0, W', fW', hW', sub⟩ : ∃ q0 : Fin d → ℚ, (∀ k, lo 0 k < q0 k ∧ (q0 k : ℝ) < hi 0 k) ∧ ∃ W' : Submodule ℝ (MvPolynomial (Fin d) ℝ), ∃ _ : FiniteDimensional ℝ W', Module.finrank ℝ W' ≤ n ∧
        ∀ p ∈ W, eval (fun k => (q0 k : ℝ)) p = 0 → p ∈ W' := by
      by_cases b : W = ⊥
      · choose q0 a1 a2 using fun k => exists_rat_btwn (lh 0 k)
        exact ⟨q0, fun k => ⟨a1 k, a2 k⟩, ⊥, inferInstance, by simp, fun p hp _ => b ▸ hp⟩
      · obtain ⟨p0, hp0, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
        obtain ⟨x, hx, ex⟩ : ∃ x ∈ Set.univ.pi fun k => {r : ℝ | (lo 0 k < r ∧ r < hi 0 k) ∧ ∃ q : ℚ, (q : ℝ) = r}, eval x p0 ≠ 0 := by
          by_contra n0
          push Not at n0
          refine ne (MvPolynomial.funext_set (fun k => {r : ℝ | (lo 0 k < r ∧ r < hi 0 k) ∧ ∃ q : ℚ, (q : ℝ) = r}) (fun k => ?_) fun x hx => by rw [n0 x hx, map_zero])
          obtain ⟨a, a1, a2⟩ := exists_rat_btwn (lh 0 k)
          obtain ⟨b, b1, b2⟩ := exists_rat_btwn a2
          have ab : a < b := by exact_mod_cast b1
          refine ((Set.Ioo_infinite ab).image (f := ((↑) : ℚ → ℝ)) Rat.cast_injective.injOn).mono ?_
          rintro _ ⟨r, ⟨r1, r2⟩, rfl⟩
          have r1' : (a : ℝ) < r := by exact_mod_cast r1
          have r2' : (r : ℝ) < b := by exact_mod_cast r2
          exact ⟨⟨a1.trans r1', r2'.trans b2⟩, r, rfl⟩
        choose q0 hq using fun k => (hx k trivial).2
        have ex0 : (fun k => (q0 k : ℝ)) = x := funext hq
        let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ := (aeval x : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ).toLinearMap
        have evx : ∀ p, ev p = eval x p := fun p => by show aeval x p = _; rw [aeval_eq_eval]
        refine ⟨q0, fun k => by rw [hq]; exact (hx k trivial).1, W ⊓ LinearMap.ker ev, inferInstance, ?_, fun p hp h => ⟨hp, LinearMap.mem_ker.2 (by rw [evx, ← ex0]; exact h)⟩⟩
        have : W ⊓ LinearMap.ker ev < W := lt_of_le_of_ne inf_le_left fun q => ex (by
          have : p0 ∈ W ⊓ LinearMap.ker ev := by rw [q]; exact hp0
          rw [← evx]; exact LinearMap.mem_ker.1 this.2)
        have := Submodule.finrank_lt_finrank_of_lt this
        omega
    obtain ⟨q, h1, h2⟩ := ih W' hW' (fun i => lo i.succ) (fun i => hi i.succ) fun i k => lh _ _
    refine ⟨Fin.cons q0 q, fun i => ?_, fun p hp h => h2 p (sub p hp (h 0)) fun i => h i.succ⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h0
    · exact h1 i

/-- Evaluation of the polynomials of degree at most `K` at finitely many points in given boxes stays injective near suitable rational points. -/
theorem stable_points (hd : 0 < d) (K : ℕ) (hK : 1 ≤ K) : ∃ n : ℕ, 2 ≤ n ∧ ∀ lo hi : Fin n → Fin d → ℝ, (∀ i k, lo i k < hi i k) → ∃ q : Fin n → Fin d → ℚ, (∀ i k, lo i k < q i k ∧ (q i k : ℝ) < hi i k) ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ q' : Fin n → Fin d → ℝ, (∀ i, dist (q' i) (fun k => (q i k : ℝ)) < ε) → ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ K → (∀ i, eval (q' i) p = 0) → p = 0 := by
  classical
  let W := restrictTotalDegree (Fin d) ℝ K
  have : Module.Finite ℝ W := inferInstanceAs (Module.Finite ℝ (restrictTotalDegree (Fin d) ℝ K))
  let b := Module.finBasis ℝ W
  have two : 2 ≤ Module.finrank ℝ W := by
    let e : W := ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp)⟩
    let f : W := ⟨X ⟨0, hd⟩, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]; exact hK)⟩
    have li : LinearIndependent ℝ ![e, f] := LinearIndependent.pair_iff.2 fun s t h => by
      have h' : s • (1 : MvPolynomial (Fin d) ℝ) + t • X ⟨0, hd⟩ = 0 := congrArg Subtype.val h
      have a := congrArg (eval (0 : Fin d → ℝ)) h'
      have b := congrArg (eval (1 : Fin d → ℝ)) h'
      simp [smul_eval] at a b
      exact ⟨a, by rw [a, zero_add] at b; exact b⟩
    simpa using li.fintype_card_le_finrank
  refine ⟨Module.finrank ℝ W, two, fun lo hi lh => ?_⟩
  obtain ⟨q, h1, h2⟩ := generic_points _ W le_rfl lo hi lh
  refine ⟨q, h1, ?_⟩
  let M : (Fin (Module.finrank ℝ W) → Fin d → ℝ) → Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ := fun x => Matrix.of fun i j => eval (x i) (b j).1
  have cM : Continuous fun x => (M x).det := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (MvPolynomial.continuous_eval (b j).1).comp (continuous_apply i)
  have Mv : ∀ x (c : Fin (Module.finrank ℝ W) → ℝ) i, (M x).mulVec c i = eval (x i) (∑ j, c j • b j : W).1 := fun x c i => by
    rw [Matrix.mulVec, dotProduct, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Submodule.coe_smul, smul_eval, mul_comm]; rfl
  have d0 : (M fun i k => (q i k : ℝ)).det ≠ 0 := fun h => by
    obtain ⟨c, c0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := h2 _ (∑ j, c j • b j : W).2 fun i => by have := congrFun hc i; rw [Mv] at this; exact this
    exact c0 (funext fun j => Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext this) j)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (isOpen_ne.preimage cM) _ d0
  refine ⟨ε, ε0, fun q' hq' p hp h => ?_⟩
  have dq : (M q').det ≠ 0 := hε (by rw [Metric.mem_ball, dist_pi_lt_iff ε0]; exact hq')
  let p' : W := ⟨p, (mem_restrictTotalDegree _ _ _).2 hp⟩
  have e : ∑ j, b.repr p' j • b j = p' := b.sum_repr p'
  have : (M q').mulVec (b.repr p') = 0 := funext fun i => by rw [Mv, e]; exact h i
  have := Matrix.eq_zero_of_mulVec_eq_zero dq this
  have : p' = 0 := by rw [← e, this]; simp
  exact congrArg Subtype.val this

/-- A projective map takes the hull of a part of the vertices onto the hull of their images. -/
theorem hull_back {A : Type} {X w : A → Fin d → ℝ} {T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : A → ℝ} (h : ∀ a, 0 < c a ∧ T (1, X a) = c a • ((1, w a) : ℝ × (Fin d → ℝ))) {x : Fin d → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range w)) : ∃ x' ∈ convexHull ℝ (Set.range X), ∃ μ : ℝ, 0 < μ ∧ T (1, x') = μ • ((1, x) : ℝ × (Fin d → ℝ)) := by
  let K : Set (Fin d → ℝ) := {x | ∃ x' ∈ convexHull ℝ (Set.range X), ∃ μ : ℝ, 0 < μ ∧ T (1, x') = μ • ((1, x) : ℝ × (Fin d → ℝ))}
  have cK : Convex ℝ K := by
    rintro x ⟨x', hx', μ, μ0, e⟩ y ⟨y', hy', ν, ν0, f⟩ s t hs ht st
    have r0 : 0 < s / μ + t / ν := by
      rcases hs.eq_or_lt with q | q
      · rw [← q, zero_add] at st; rw [← q, st, zero_div, zero_add]; positivity
      · exact add_pos_of_pos_of_nonneg (div_pos q μ0) (div_nonneg ht ν0.le)
    refine ⟨(s / μ + t / ν)⁻¹ • ((s / μ) • x' + (t / ν) • y'), ?_, (s / μ + t / ν)⁻¹, inv_pos.2 r0, ?_⟩
    · rw [smul_add, smul_smul, smul_smul]
      exact convex_convexHull ℝ _ hx' hy' (by positivity) (mul_nonneg (inv_nonneg.2 r0.le) (div_nonneg ht ν0.le)) (by rw [← mul_add, inv_mul_cancel₀ r0.ne'])
    · have a : ((1, (s / μ + t / ν)⁻¹ • ((s / μ) • x' + (t / ν) • y')) : ℝ × (Fin d → ℝ)) = (s / μ + t / ν)⁻¹ • ((s / μ) • (1, x') + (t / ν) • (1, y')) := by
        refine Prod.ext ?_ rfl
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_one]; rw [inv_mul_cancel₀ r0.ne']
      rw [a, map_smul, map_add, map_smul, map_smul, e, f, smul_smul, smul_smul, div_mul_cancel₀ _ μ0.ne', div_mul_cancel₀ _ ν0.ne']
      congr 1
      refine Prod.ext ?_ rfl
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_one]; exact st
  refine convexHull_min (t := K) ?_ cK hx
  rintro _ ⟨a, rfl⟩
  exact ⟨X a, subset_convexHull ℝ _ ⟨a, rfl⟩, c a, (h a).1, (h a).2⟩

/-- the linear forms of the two parts of a linear map, on the vectors `(1, x)` -/
theorem parts (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) : ∃ (l0 : ℝ × (Fin d → ℝ)) (l : Fin d → ℝ × (Fin d → ℝ)), ∀ x, L l0 x = (T (1, x)).1 ∧ ∀ k, L (l k) x = (T (1, x)).2 k := by
  have dec : ∀ x : Fin d → ℝ, ((1, x) : ℝ × (Fin d → ℝ)) = (1, 0) + ∑ k, x k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := fun x => by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun l => ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  refine ⟨((T (1, 0)).1, fun k => (T (0, Pi.single k 1)).1), fun j => ((T (1, 0)).2 j, fun k => (T (0, Pi.single k 1)).2 j), fun x => ⟨?_, fun j => ?_⟩⟩
  · rw [dec x, map_add, map_sum]
    simp only [map_smul, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, L, lf]
    congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rw [dec x, map_add, map_sum]
    simp only [map_smul, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, lf]
    congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **No hypersurface of bounded degree meets all marked facets.** Let `d ≥ 4`, let `K` be a natural number and let `S` be a non-empty basic set. There is a `d`-polytope `P` with shape space `S`, by a
homeomorphism that is regular in both directions, and with finitely many pairwise disjoint facets `F i` such that in no realization of `P` a nonzero polynomial of degree at most `K` has a zero on each
of the facets `F i`. -/
theorem no_hypersurface (hd : 4 ≤ d) (K : ℕ) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S) (r : ℕ) (F : Fin r → Set V), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧ (∀ i, IsFacet P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ (w : Realization P) (p : MvPolynomial (Fin d) ℝ), p ≠ 0 → p.totalDegree ≤ K → ∃ i, ∀ x ∈ convexHull ℝ (w.1 '' F i), eval x p ≠ 0 := by
  classical
  obtain ⟨r, r2, hr⟩ := stable_points (d := d) (by omega) (K + 1) (by omega)
  let k0 : Fin d := ⟨0, by omega⟩
  let k1 : Fin d := ⟨1, by omega⟩
  have k01 : k0 ≠ k1 := fun h => by simp [k0, k1] at h
  -- points near a parabola
  let base : Fin r → Fin d → ℝ := fun i k => if k = k0 then ((i : ℕ) : ℝ) else if k = k1 then ((i : ℕ) : ℝ) ^ 2 else 0
  let η : ℝ := (8 * ((r : ℝ) + 1))⁻¹
  have η0 : 0 < η := by positivity
  obtain ⟨q, q1, ε, ε0, hq⟩ := hr (fun i k => base i k - η) (fun i k => base i k + η) fun i k => by linarith
  let a : Fin r → Fin d → ℝ := fun i k => if k = k0 then -2 * ((i : ℕ) : ℝ) else if k = k1 then 1 else 0
  have suma : ∀ i (x : Fin d → ℝ), ∑ k, a i k * x k = -2 * ((i : ℕ) : ℝ) * x k0 + x k1 := fun i x => by
    have : ∀ k, a i k * x k = (if k = k0 then -2 * ((i : ℕ) : ℝ) * x k else 0) + (if k = k1 then x k else 0) := fun k => by
      simp only [a]
      by_cases h : k = k0
      · have h' : k ≠ k1 := h ▸ k01
        simp [h, k01]
      · by_cases h' : k = k1 <;> simp [h, h', k01.symm]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have form : ∀ i j, j ≠ i → 0 < ∑ k, a i k * ((q j k : ℝ) - (q i k : ℝ)) := fun i j ji => by
    rw [suma i fun k => (q j k : ℝ) - (q i k : ℝ)]
    have b0 : ∀ i, base i k0 = ((i : ℕ) : ℝ) := fun i => by simp [base]
    have b1 : ∀ i, base i k1 = ((i : ℕ) : ℝ) ^ 2 := fun i => by simp [base, k01.symm]
    have h1 := q1 i k0; have h2 := q1 i k1; have h3 := q1 j k0; have h4 := q1 j k1
    rw [b0] at h1 h3; rw [b1] at h2 h4
    have ir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast i.2.le
    have i0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have sq : (1 : ℝ) ≤ (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 := by
      have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ 0 := fun h => ji (Fin.ext (by omega))
      have : (1 : ℤ) ≤ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ^ 2 := by have := sq_pos_of_ne_zero this; omega
      exact_mod_cast this
    have e : 8 * ((r : ℝ) + 1) * η = 1 := mul_inv_cancel₀ (by positivity)
    have h5 : ((i : ℕ) : ℝ) * ((q j k0 : ℝ) - (q i k0 : ℝ)) ≤ ((i : ℕ) : ℝ) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) + 2 * η) := mul_le_mul_of_nonneg_left (by linarith) i0
    have h6 : ((i : ℕ) : ℝ) * η ≤ r * η := mul_le_mul_of_nonneg_right ir η0.le
    nlinarith
  have a1 : ∀ i, a i k1 ≠ 0 := fun i => by simp [a, k01.symm]
  have nt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
  obtain ⟨δ0, d0, hδ⟩ := simplices_small (p := fun i k => (q i k : ℝ)) (a := a) (fun _ => k1) form
  -- a bound for the coefficients
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i k, |a i k| ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x : Fin r × Fin d => |a x.1 x.2|).bddAbove
    exact ⟨M, fun i k => hM ⟨(i, k), rfl⟩⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, by omega⟩ k0)
  obtain ⟨δ, δ1, δ2⟩ := exists_rat_btwn (lt_min d0 (show 0 < ε / (2 * M + 1) by positivity))
  have δ3 : (δ : ℝ) * (2 * M + 1) < ε := (lt_div_iff₀ (by positivity)).1 (δ2.trans_le (min_le_right _ _))
  obtain ⟨hP, hF⟩ := simplices_of_pos (p := fun i k => (q i k : ℝ)) (a := a) (m := fun _ => k1) a1 δ1 (hδ δ δ1 (δ2.trans_le (min_le_left _ _)))
  let X0 : Fin r × Fin d → Fin d → ℝ := allSimplices (fun i k => (q i k : ℝ)) a (fun _ => k1) δ
  have near : ∀ i, convexHull ℝ (X0 '' {x | x.1 = i}) ⊆ Metric.ball (fun k => (q i k : ℝ)) ε := fun i => by
    refine convexHull_min ?_ (convex_ball _ _)
    rintro _ ⟨⟨j, k⟩, rfl, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff ε0]
    intro l
    show |smallSimplex _ _ _ _ _ l - _| < ε
    unfold smallSimplex
    rw [add_sub_cancel_left, abs_mul, abs_of_pos δ1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ δ1.le) δ3
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have u : ∀ c : Prop, [Decidable c] → |(if c then (1 : ℝ) else 0)| ≤ 1 := fun c _ => by split_ifs <;> simp
    have h1 := mul_le_mul (hM j k1) (u (l = k)) (abs_nonneg _) M0
    have h2 := mul_le_mul (hM j k) (u (l = k1)) (abs_nonneg _) M0
    linarith
  -- rational coordinates
  have rat : ∀ x k, ∃ s : ℚ, X0 x k = s := fun x k => by
    have ra : ∀ i k, ∃ s : ℚ, a i k = s := fun i k => by
      simp only [a]; split_ifs
      · exact ⟨-2 * (i : ℕ), by push_cast; ring⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨s1, h1⟩ := ra x.1 k1
    obtain ⟨s2, h2⟩ := ra x.1 x.2
    refine ⟨q x.1 k + δ * (s1 * (if k = x.2 then 1 else 0) - s2 * (if k = k1 then 1 else 0)), ?_⟩
    show (q x.1 k : ℝ) + δ * (a x.1 k1 * (if k = x.2 then 1 else 0) - a x.1 x.2 * (if k = k1 then 1 else 0)) = _
    rw [h1, h2]; split_ifs <;> push_cast <;> ring
  let 𝓕 : Set (Set (Fin r × Fin d)) := Set.range fun i => {x | x.1 = i}
  obtain ⟨V, fV, P, e, Θ, h1, h2, h3, h4, h5, h6⟩ := Solution.theorem_D d hd n S hS ne (Fin r × Fin d) (fun _ => X0)
    (fun x k => by obtain ⟨s, hs⟩ := rat x k; exact ⟨C s, 1, fun y => ⟨by simp, by simp [hs]⟩⟩) (fun _ => hP) (fun _ _ _ => Iff.rfl) 𝓕 (fun _ => by rintro _ ⟨i, rfl⟩; exact hF i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne; exact Set.disjoint_left.2 fun x (hi : x.1 = i) (hj : x.1 = j) => ne (by rw [← hi, ← hj])) N
  have mem : ∀ x : Fin r × Fin d, ∃ G ∈ 𝓕, x ∈ G := fun x => ⟨_, ⟨x.1, rfl⟩, rfl⟩
  refine ⟨V, fV, P, Θ, r, fun i => e '' {x | x.1.1 = i}, h1, h2, h4, fun i => (h5 _ ⟨i, rfl⟩).1, fun i j ij => ?_, fun w p p0 dp => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    rw [h3 h] at hy
    exact ij (hx.symm.trans hy)
  by_contra no
  push Not at no
  obtain ⟨T, c, hT⟩ := h6 w
  obtain ⟨l0, l, hl⟩ := parts (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
  obtain ⟨p', dp', hp'⟩ := pull (K + 1) p (dp.trans (Nat.le_succ K)) l0 l
  -- the zeros of the pullback
  have z : ∀ i, ∃ x' ∈ Metric.ball (fun k => (q i k : ℝ)) ε, eval x' p' = 0 := fun i => by
    obtain ⟨x, hx, ex⟩ := no i
    let A := {x : {a // ∃ G ∈ 𝓕, a ∈ G} // x.1.1 = i}
    have hx' : x ∈ convexHull ℝ (Set.range fun y : A => w.1 (e y.1)) := by
      have : w.1 '' (e '' {x | x.1.1 = i}) = Set.range fun y : A => w.1 (e y.1) := by
        ext v; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        · rintro ⟨y, rfl⟩; exact ⟨_, ⟨y.1, y.2, rfl⟩, rfl⟩
      rwa [this] at hx
    obtain ⟨x', hx1, μ, μ0, hμ⟩ := hull_back (T := T) (X := fun y : A => X0 y.1.1) (c := fun y => c y.1) (fun y => hT y.1) hx'
    refine ⟨x', near i (convexHull_mono ?_ hx1), ?_⟩
    · rintro _ ⟨y, rfl⟩; exact ⟨y.1.1, y.2, rfl⟩
    · rw [hp' x' x μ (by rw [(hl x').1]; show (T (1, x')).1 = μ; rw [hμ]; simp) fun k => by rw [(hl x').2]; show (T (1, x')).2 k = _; rw [hμ]; simp, ex, mul_zero]
  choose x' hx1 hx2 using z
  have p'0 : p' = 0 := hq x' (fun i => hx1 i) p' dp' hx2
  -- hence the polynomial itself is zero
  obtain ⟨m0, m, hm⟩ := parts (T.symm : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
  have pr : lin m0 * p = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_lin, map_zero]
    by_cases t0 : L m0 y = 0
    · rw [t0, zero_mul]
    · have e1 : (T.symm (1, y)).1 = L m0 y := ((hm y).1).symm
      have e2 : T (1, (L m0 y)⁻¹ • (T.symm (1, y)).2) = (L m0 y)⁻¹ • ((1, y) : ℝ × (Fin d → ℝ)) := by
        have : ((1, (L m0 y)⁻¹ • (T.symm (1, y)).2) : ℝ × (Fin d → ℝ)) = (L m0 y)⁻¹ • T.symm (1, y) := by
          refine Prod.ext ?_ rfl
          rw [Prod.smul_fst, e1, smul_eq_mul, inv_mul_cancel₀ t0]
        rw [this, map_smul, T.apply_symm_apply]
      have := hp' _ y (L m0 y)⁻¹ (by rw [(hl _).1]; show (T _).1 = _; rw [e2]; simp) fun k => by rw [(hl _).2]; show (T _).2 k = _; rw [e2]; simp
      rw [p'0, map_zero] at this
      rw [(mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero t0)), mul_zero]
  have m00 : lin m0 ≠ 0 := fun h => by
    let x0 : {a // ∃ G ∈ 𝓕, a ∈ G} := ⟨(⟨0, by omega⟩, k0), mem _⟩
    have e1 : L m0 (w.1 (e x0)) = 0 := by rw [← eval_lin, h, map_zero]
    rw [(hm _).1] at e1
    have : T.symm (1, w.1 (e x0)) = (c x0)⁻¹ • ((1, X0 x0.1) : ℝ × (Fin d → ℝ)) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, (hT x0).2, smul_smul, inv_mul_cancel₀ (hT x0).1.ne', one_smul]
    have e2 : (T.symm (1, w.1 (e x0))).1 = 0 := e1
    rw [this] at e2
    simp only [Prod.smul_fst, smul_eq_mul, mul_one] at e2
    exact (inv_pos.2 (hT x0).1).ne' e2
  exact p0 ((mul_eq_zero.1 pr).resolve_left m00)

/-- **No quadric separates the vertices from the facets.** Let `d ≥ 4` and let `S` be a non-empty basic set, for example one rational point. There is a `d`-polytope `P` with shape space `S` such that for no realization of `P`
and no nonzero polynomial `p` of degree at most two, `p` is `≥ 0` at all vertices and `≤ 0` at some point of each facet. This contains Conjecture 8.1 of Chen and Padrol in the strong sense: there a ball is given by a quadratic form in
homogeneous coordinates, and each realization by a cone is a projective image of a realization in `ℝ^d`. -/
theorem no_quadric (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ (w : Realization P) (p : MvPolynomial (Fin d) ℝ), p ≠ 0 → p.totalDegree ≤ 2 → ¬ ((∀ v, 0 ≤ eval (w.1 v) p) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), eval x p ≤ 0) := by
  obtain ⟨V, fV, P, Θ, r, F, h1, h2, h3, h4, -, h6⟩ := no_hypersurface hd 2 hS ne N
  refine ⟨V, fV, P, Θ, h1, h2, h3, fun w p p0 dp ⟨a, b⟩ => ?_⟩
  obtain ⟨i, hi⟩ := h6 w p p0 dp
  obtain ⟨x, hx, xs⟩ := b _ (h4 i)
  obtain ⟨v, hv⟩ : (F i).Nonempty := by
    by_contra q
    rw [Set.not_nonempty_iff_eq_empty.1 q] at hx; simp at hx
  obtain ⟨y, hy, e⟩ := (convex_convexHull ℝ (w.1 '' F i)).isPreconnected.intermediate_value hx (subset_convexHull ℝ _ ⟨v, hv, rfl⟩) (f := fun x => eval x p) (MvPolynomial.continuous_eval p).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨xs, a v⟩)
  exact hi y hy e

/-- **The same for balls in `ℝ^d`.** Let `d ≥ 4` and let `S` be a non-empty basic set, for example one rational point. There is a `d`-polytope `P` with shape space `S` such that for no realization of `P`
and no ball, with centre `z` and radius `ρ > 0`, all vertices lie outside the interior of the ball and each facet has a point in the ball. -/
theorem not_scribable (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ (w : Realization P) (z : Fin d → ℝ) (ρ : ℝ), 0 < ρ → ¬ ((∀ v, ρ ^ 2 ≤ ∑ k, (w.1 v k - z k) ^ 2) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), ∑ k, (x k - z k) ^ 2 ≤ ρ ^ 2) := by
  obtain ⟨V, fV, P, Θ, h1, h2, h3, h6⟩ := no_quadric hd hS ne N
  refine ⟨V, fV, P, Θ, h1, h2, h3, fun w z ρ ρ0 ⟨a, b⟩ => ?_⟩
  let p : MvPolynomial (Fin d) ℝ := ∑ k, (X k + C (-z k)) ^ 2 + C (-ρ ^ 2)
  have ep : ∀ x, eval x p = ∑ k, (x k - z k) ^ 2 - ρ ^ 2 := fun x => by simp [p, sub_eq_add_neg]
  have p0 : p ≠ 0 := fun h => by
    have := ep z
    rw [h, map_zero] at this; simp at this; exact ρ0.ne' this
  have dp : p.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)) (by rw [totalDegree_C]; omega))
    refine (totalDegree_pow _ _).trans ?_
    have : (X k + C (-z k) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))
    omega
  refine h6 w p p0 dp ⟨fun v => by rw [ep]; linarith [a v], fun F hF => ?_⟩
  obtain ⟨x, hx, xs⟩ := b F hF
  exact ⟨x, hx, by rw [ep]; linarith⟩

end MarkedFacets.Marked
