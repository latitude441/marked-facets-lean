/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.FloCap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

THE FLOWER AND THE FIRST CAPS, D5 + D6 + D7 in one theorem, for every r (d = 4 + r >= 4) and every algebraic flower.

Let G be the (3+r)-polytope, H_R = g_R o phi, H_R(1,G_i) = b + a.G_i.
(1) `exists_t`. a /= 0, because H_R is 0 at a vertex of R and positive at another vertex. So a_0 + a_1 t + a_2 t^2 + .. is not 0 for all but finitely many t; take one natural t for all R. New coordinates `tr t`: p_0 stays, p_k becomes p_k - p_0 t^k. In them the first coefficient of H_R is a_0 + a_1 t + .. /= 0 (`fm_co`).
(2) `exists_o`. The sum f_0 of the vertices has h(f_0) = 0 and g_R(f_0) > 0. So near f_0 there is o' with h(o') > 0 and all g_R(o') > 0; these conditions are open, so o' can be taken rational.
(3) `flw_of`. The functions (m0_R, m_R) = H_R/g_R(o') in the new coordinates and the points C_i = tr t G_i are a flower in coordinates: each vertex is in a facet (the vertex is a proper face, a maximal proper face contains it), a facet has at least two vertices (its vectors have rank 3 + r), no facet is in another one (maximal), and each vertex has a supporting function.
(4) `alg_form`. H_R has algebraic coefficients: it has algebraic values at the algebraic vectors (1,G_i), and these span the space also over the field of the real algebraic numbers [a form over this field that is 0 on them is 0 on the real space].
(5) `exists_num`, `caps_pins` give the numbers and the pins.
(6) J. Each e in E is a o' + phi(s,p) in one way (dimensions, and h). J(e) = W(a, s, tr t p). J is an isomorphism, because the coefficients of W(a,s,p) give back a, s, p. J(phi(1,G_i)) = w_i. T(q0) J(e) = de^2 a = (de^2/h(o')) h(e), T(q_R) J(e) = de^2 (a + H_R(s,p)/g_R(o')) = (de^2/g_R(o')) g_R(e).

1. COORDINATES. H_R = g_R o phi, H_R(1,p) = b + a.p. a /= 0, because H_R is 0 at a vertex of R and > 0 at another vertex. For all but finitely many t, a_0 + a_1 t + a_2 t^2 + .. /= 0. Take one natural t for all R. Replace p_k by p_k - p_0 t^k for k >= 1. The first coefficient of each H_R is then not 0.
2. Take a rational o' with h(o') > 0 and all g_R(o') > 0 (near the sum of the vertices). Each e is a o' + phi(s,p). J(e) = de^2 a + s (X+Z-2)/2 + de (p_0 x + p_1 (X-Z)/2 + p_2 z) + (de^2/et) sum_j p_(3+j) (s_j - 1/2). The point P(n0,n) of a function n0 s + n.p has T(P) J(e) = de^2 (a + n0 s + n.p). So q0 = P(0,0), and q_R = P(H_R / g_R(o')). The points q_R are inner points for de, et small.
3. EXIT. On a line with x-part not 0, X - x^2 has a negative square term. So the minimum of X - x^2 and Z - z^2 becomes 0 at some later place (intermediate value theorem).
4. SECOND CAPS. w'_R = 1 - x/x(q_R) + K sum_(i in R) w_i.
For w_i: take the ray of H_R + ep n, R a facet at i, n >= 0 with the only zero i. At the exit point w_i = 0 and w_j > 0 for j /= i. Each facet has a vertex j /= i, so w'_R > 0 for K large. For w'_R: take the line of the points P(t H_R + u), u = (t-1)/(K de^2 |R|), t >= 1. On it w'_R = 0 and, for t > 1, all w_j > 0. It starts at the inner point q_R, so it has an exit point with t > 1. There t <= B_R, and B_R does not depend on K >= 1. So one K makes w'_R' > 0 for all R' /= R. et comes last: the parts (x,X,z,Z) of the finitely many points do not depend on et.
5. A POINT OF ONE TYPE. If the exit point y has X = x^2 and Z = z^2, let ph be c on the fibre points. ph is convex, ph(y) = 0, and ph < 0 at some place (below an inner point where c = 0). So ph < 0 on the segment from y to that place, without y. Near y this gives a point of type 1 with c = 0 and c' > 0.
6. PINS. In a small cube: (t_0,z,s), (t_1,z,s), (t_2,z,s), (t_3,z+ep,s), (t_(4+j),z,s+ep e_j), all numbers rational, Z from c = 0. If g is 0 at them, subtract the multiple of c that removes Z. Three different x remove x and x^2; the steps remove z and each s_j; then the constant is 0. Type 2: exchange the factors.
7. ALGEBRAIC. H_R is algebraic at the algebraic vectors (1,G_i). These span the space over the real algebraic numbers too, because a form over that field that is 0 on them is 0 on the real space. So the coefficients of H_R are algebraic.

Notes on the statements. `IsPolytope`: PU6; `IsFacet`: PT4Fin. The conclusion is the structure `First` for the vectors f_i = phi(1,G_i), the form h and the forms g_R, R in the set of ALL facets of G. No realization of the d-polytope occurs in this part; there is no statement "near one realization". No cited theorem beyond Mathlib. `first_caps_dim` is the same for any d with d = r + 4 (so for 4 + r).

=== STATEMENTS
* first_caps_rat : Let G be a (3+r)-polytope with algebraic coordinates, phi, h, g_R as in the strong form for d = r + 4 (h need not be algebraic here). Then the structure `First` exists for the vectors phi(1,G_i), the form h and the forms g_R, R in the set of all facets of G, and all pins have rational tags.
* rat_point : (2), a rational point of an open set
* rat_row : For l-dhost: the pins of type 2 have a rational z
-/

/-! # Facet all dim: flower

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Dim.Flo

open Module Filter Topology

open PU6 (IsPolytope IsFace)

open PT4Fin (IsFacet)

variable {r : ℕ}

/-! ## 1. Coordinates with first coefficient ≠ 0 -/
/-- the change of the coordinates -/
def tr {r : ℕ} (t : ℝ) (p : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ := fun k => if k = 0 then p 0 else p k - p 0 * t ^ (k : ℕ)

/-- the coefficients of a form in the new coordinates -/
noncomputable def co {r : ℕ} (t : ℝ) (H : Dual ℝ (ℝ × (Fin (r + 3) → ℝ))) : Fin (r + 3) → ℝ :=
  fun k => if k = 0 then ∑ k : Fin (r + 3), H (0, Pi.single k 1) * t ^ (k : ℕ) else H (0, Pi.single k 1)

theorem fm_co (t : ℝ) (H : Dual ℝ (ℝ × (Fin (r + 3) → ℝ))) (s : ℝ) (p : Fin (r + 3) → ℝ) : H (1, 0) * s + ∑ k, co t H k * tr t p k = H (s, p) := by
  rw [PU6.dual_coord H s p, Fin.sum_univ_succ, Fin.sum_univ_succ (fun k => H (0, Pi.single k 1) * p k)]
  simp only [co, tr, ite_true, Fin.succ_ne_zero, ite_false]
  rw [Fin.sum_univ_succ]
  have : ∑ i : Fin (r + 2), H (0, Pi.single i.succ 1) * (p i.succ - p 0 * t ^ (i.succ : ℕ)) =
      ∑ i : Fin (r + 2), H (0, Pi.single i.succ 1) * p i.succ - (∑ i : Fin (r + 2), H (0, Pi.single i.succ 1) * t ^ (i.succ : ℕ)) * p 0 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  simp only [Fin.val_zero, pow_zero]
  ring

theorem poly_ne {n : ℕ} (a : Fin n → ℝ) (ha : ∃ k, a k ≠ 0) : ∀ᶠ t : ℕ in cofinite, ∑ k : Fin n, a k * (t : ℝ) ^ (k : ℕ) ≠ 0 := by
  let q : Polynomial ℝ := ∑ k : Fin n, Polynomial.monomial (k : ℕ) (a k)
  have q0 : q ≠ 0 := by
    obtain ⟨k, hk⟩ := ha
    intro h
    apply hk
    have := congrArg (fun q => Polynomial.coeff q (k : ℕ)) h
    have e : q.coeff (k : ℕ) = ∑ j : Fin n, (Polynomial.monomial (j : ℕ) (a j)).coeff (k : ℕ) := map_sum (Polynomial.lcoeff ℝ (k : ℕ)) _ _
    simp only [e, Polynomial.coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Polynomial.coeff_zero] at this
    exact this
  have e : ∀ x : ℝ, q.eval x = ∑ k : Fin n, a k * x ^ (k : ℕ) := fun x => by
    have e : q.eval x = ∑ j : Fin n, (Polynomial.monomial (j : ℕ) (a j)).eval x := map_sum (Polynomial.evalRingHom x) _ _
    rw [e]
    exact Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial
  have fin : {x : ℝ | q.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot q0
  have : ((fun t : ℕ => (t : ℝ)) ⁻¹' {x : ℝ | q.IsRoot x}).Finite := fin.preimage Nat.cast_injective.injOn
  refine this.subset fun t ht => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at ht
  show q.eval (t : ℝ) = 0
  rw [e, ht]

/-- (1) -/
theorem exists_t {ρ : Type} [Finite ρ] (H : ρ → Dual ℝ (ℝ × (Fin (r + 3) → ℝ))) (h : ∀ R, ∃ k, H R (0, Pi.single k 1) ≠ 0) : ∃ t : ℕ, ∀ R, co (t : ℝ) (H R) 0 ≠ 0 := by
  have : ∀ᶠ t : ℕ in cofinite, ∀ R, ∑ k : Fin (r + 3), H R (0, Pi.single k 1) * (t : ℝ) ^ (k : ℕ) ≠ 0 := eventually_all.2 fun R => poly_ne _ (h R)
  obtain ⟨t, ht⟩ := this.exists
  exact ⟨t, fun R => by simpa [co] using ht R⟩

/-! ## 2. Rational points and algebraic forms -/
/-- (2), a rational point of an open set -/
theorem rat_point {n : ℕ} {ρ : Type} [Finite ρ] (F : ρ → Dual ℝ (ℝ × (Fin n → ℝ))) (o : ℝ × (Fin n → ℝ)) (h : ∀ R, 0 < F R o) :
    ∃ (a : ℚ) (u : Fin n → ℚ), ∀ R, 0 < F R ((a : ℝ), fun k => (u k : ℝ)) := by
  have ev : ∀ᶠ y in 𝓝 o, ∀ R, 0 < F R y := eventually_all.2 fun R =>
    ((F R).continuous_of_finiteDimensional.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (h R))).mono fun _ q => q
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 ev
  have near : ∀ x : ℝ, ∃ q : ℚ, |(q : ℝ) - x| < η := fun x => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < x + η by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  obtain ⟨a, ha⟩ := near o.1
  choose u hu using fun k => near (o.2 k)
  refine ⟨a, u, H ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (by rwa [Real.dist_eq]) ((dist_pi_lt_iff hη).2 fun k => by rw [Real.dist_eq]; exact hu k)

theorem alg_val {n : ℕ} {H : Dual ℝ (ℝ × (Fin n → ℝ))} (hH : AlgForm H) {t : ℝ} {u : Fin n → ℝ} (ht : IsAlgebraic ℚ t) (hu : ∀ k, IsAlgebraic ℚ (u k)) : IsAlgebraic ℚ (H (t, u)) := by
  rw [PU6.dual_coord]
  exact (ht.mul hH.1).add (sum_alg fun k => (hH.2 k).mul (hu k))

/-- (4) -/
theorem alg_form {n : ℕ} {I : Type} [Fintype I] (G : I → Fin n → ℝ) (hA : ∀ i a, IsAlgebraic ℚ (G i a)) (hs : Submodule.span ℝ (Set.range fun i => ((1, G i) : ℝ × (Fin n → ℝ))) = ⊤)
    (H : Dual ℝ (ℝ × (Fin n → ℝ))) (h : ∀ i, IsAlgebraic ℚ (H (1, G i))) : AlgForm H := by
  let K := algebraicClosure ℚ ℝ
  let G' : I → Fin n → K := fun i a => ⟨G i a, mem_algebraicClosure_iff.2 (hA i a)⟩
  have top : Submodule.span K (Set.range fun i => ((1, G' i) : K × (Fin n → K))) = ⊤ := by
    by_contra hne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply f0
    have fc : ∀ s u, f (s, u) = s * f (1, 0) + ∑ k, u k * f (0, Pi.single k 1) := by
      intro s u
      have e : ((s, u) : K × (Fin n → K)) = s • (1, 0) + ∑ k, u k • ((0, Pi.single k 1) : K × (Fin n → K)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e]
      simp only [map_add, map_smul, map_sum, smul_eq_mul]
    let F : Dual ℝ (ℝ × (Fin n → ℝ)) := (((f (1, 0) : K) : ℝ) • LinearMap.id).coprod (∑ k, ((f (0, Pi.single k 1) : K) : ℝ) • LinearMap.proj k)
    have Fv : ∀ s u, F (s, u) = ((f (1, 0) : K) : ℝ) * s + ∑ k, ((f (0, Pi.single k 1) : K) : ℝ) * u k := fun s u => by simp [F]
    have F0 : F = 0 := by
      have : (⊤ : Submodule ℝ (ℝ × (Fin n → ℝ))) ≤ LinearMap.ker F := by
        rw [← hs, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h1 : f (1, G' i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
        rw [fc] at h1
        have h2 := congrArg (fun x : K => (x : ℝ)) h1
        show F (1, G i) = 0
        rw [Fv]
        push_cast at h2
        rw [← h2, mul_one, one_mul]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      exact LinearMap.ker_eq_top.1 (top_le_iff.1 this)
    have a0 : f (1, 0) = 0 := by
      have := Fv 1 0
      rw [F0] at this
      simp only [LinearMap.zero_apply, mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact_mod_cast this.symm
    have a1 : ∀ k, f (0, Pi.single k 1) = 0 := fun k => by
      have := Fv 0 (Pi.single k 1)
      rw [F0] at this
      simp only [LinearMap.zero_apply, mul_zero, zero_add, Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact_mod_cast this.symm
    refine LinearMap.ext fun ⟨s, u⟩ => ?_
    rw [fc, a0]
    simp [a1]
  have fin : ∀ x : K × (Fin n → K), IsAlgebraic ℚ (H ((x.1 : ℝ), fun k => (x.2 k : ℝ))) := by
    intro x
    have hx : x ∈ Submodule.span K (Set.range fun i => ((1, G' i) : K × (Fin n → K))) := by rw [top]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    have e : (((x.1 : ℝ), fun k => (x.2 k : ℝ)) : ℝ × (Fin n → ℝ)) = ∑ i, (c i : ℝ) • ((1, G i) : ℝ × (Fin n → ℝ)) := by
      rw [← hc]
      refine Prod.ext ?_ (funext fun k => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, G']
    rw [e, map_sum]
    exact sum_alg fun i => by rw [map_smul, smul_eq_mul]; exact (mem_algebraicClosure_iff.1 (c i).2).mul (h i)
  constructor
  · have := fin (1, 0)
    have e : (fun k => (((0 : Fin n → K) k : K) : ℝ)) = 0 := by funext j; simp
    simp only [e, OneMemClass.coe_one] at this
    exact this
  · intro k
    have := fin (0, Pi.single k 1)
    have e : (fun j => ((Pi.single k 1 : Fin n → K) j : ℝ)) = Pi.single k 1 := by
      funext j
      by_cases h : j = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    simp only [e, ZeroMemClass.coe_zero] at this
    exact this

section

variable {I : Type} [Fintype I] {G : I → Fin (r + 3) → ℝ}

omit [Fintype I] in
theorem small_rank (R : Set I) (h : finrank ℝ (Submodule.span ℝ (PT4Fin.hom G '' R)) = r + 3) (i : I) : ∃ j ∈ R, j ≠ i := by
  by_contra hc
  push Not at hc
  have h1 : PT4Fin.hom G '' R ⊆ {PT4Fin.hom G i} := by
    rintro _ ⟨j, hj, rfl⟩
    rw [hc j hj]; rfl
  have h2 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) h1)
  have h3 := finrank_span_le_card ({PT4Fin.hom G i} : Set (ℝ × (Fin (r + 3) → ℝ))) (R := ℝ)
  rw [Set.toFinset_singleton, Finset.card_singleton] at h3
  have h5 := h2.trans h3
  rw [h] at h5
  omega

omit [Fintype I] in
theorem vertex_ne_univ (hG : IsPolytope G) (i : I) : ({i} : Set I) ≠ Set.univ := by
  intro h
  have h1 := PT4Fin.span_of_affine G hG.1
  have h2 : Set.range (PT4Fin.hom G) = {PT4Fin.hom G i} := by rw [← Set.image_univ, ← h, Set.image_singleton]
  have h3 := finrank_span_le_card ({PT4Fin.hom G i} : Set (ℝ × (Fin (r + 3) → ℝ))) (R := ℝ)
  have h4 : Submodule.span ℝ ({PT4Fin.hom G i} : Set (ℝ × (Fin (r + 3) → ℝ))) = ⊤ := by rw [← h2]; exact h1
  rw [h4, finrank_top, PT4Fin.finrank_Eh, Set.toFinset_singleton, Finset.card_singleton] at h3
  omega

theorem vertex_facet (hG : IsPolytope G) (i : I) : ∃ R, IsFacet G R ∧ i ∈ R := by
  obtain ⟨R, h1, h2⟩ := Finite.exists_le_maximal (p := fun Z : Set I => IsFace G Z ∧ Z ≠ Set.univ) (a := {i}) ⟨PT4Fin.face_vertex G hG.2 i, vertex_ne_univ hG i⟩
  refine ⟨R, ⟨h2.prop.1, h2.prop.2, fun Z' hZ' hs => ?_⟩, h1 rfl⟩
  by_cases h : Z' = Set.univ
  · exact Or.inr h
  · exact Or.inl (h2.eq_of_ge ⟨hZ', h⟩ hs)

/-- (3) -/
theorem flw_of (hG : IsPolytope G) (H : Set I → Dual ℝ (ℝ × (Fin (r + 3) → ℝ))) (hH : ∀ R, IsFacet G R → ∀ i, 0 ≤ H R (1, G i) ∧ (H R (1, G i) = 0 ↔ i ∈ R)) (t : ℝ)
    (ht : ∀ R : {R // IsFacet G R}, co t (H R.1) 0 ≠ 0) (o : Set I → ℝ) (ho : ∀ R, IsFacet G R → 0 < o R) :
    Flw (fun i => tr t (G i)) (fun R : {R // IsFacet G R} => H R.1 (1, 0) / o R.1) (fun R k => co t (H R.1) k / o R.1) := by
  have e : ∀ (R : {R // IsFacet G R}) i, fm (H R.1 (1, 0) / o R.1) (fun k => co t (H R.1) k / o R.1) (tr t (G i)) = H R.1 (1, G i) / o R.1 := by
    intro R i
    rw [← fm_co t (H R.1) 1 (G i), add_div, Finset.sum_div, fm, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have z : ∀ (R : {R // IsFacet G R}) i, fm (H R.1 (1, 0) / o R.1) (fun k => co t (H R.1) k / o R.1) (tr t (G i)) = 0 ↔ i ∈ R.1 := fun R i => by
    rw [e, div_eq_zero_iff, or_iff_left (ho _ R.2).ne', (hH _ R.2 i).2]
  have nn : ∀ (R : {R // IsFacet G R}) i, 0 ≤ fm (H R.1 (1, 0) / o R.1) (fun k => co t (H R.1) k / o R.1) (tr t (G i)) := fun R i => by
    rw [e]; exact div_nonneg (hH _ R.2 i).1 (ho _ R.2).le
  refine ⟨nn, fun R => div_ne_zero (ht R) (ho _ R.2).ne', fun i => ?_, fun i R => ?_, fun R R' h => ?_, fun i => ?_⟩
  · obtain ⟨R, h1, h2⟩ := vertex_facet hG i
    exact ⟨⟨R, h1⟩, (z ⟨R, h1⟩ i).2 h2⟩
  · obtain ⟨j, h1, h2⟩ := small_rank R.1 ((PT4Fin.isFacet_iff G hG R.1).1 R.2).2 i
    exact ⟨j, h2, (z R j).2 h1⟩
  · obtain ⟨j, h1, h2⟩ : ∃ j ∈ R'.1, j ∉ R.1 := by
      by_contra hc
      push Not at hc
      rcases R'.2.2.2 R.1 R.2.1 hc with q | q
      · exact h (Subtype.ext q.symm)
      · exact R.2.2.1 q
    exact ⟨j, (z R' j).2 h1, lt_of_le_of_ne (nn R j) fun q => h2 ((z R j).1 q.symm)⟩
  · obtain ⟨g, g1, g2⟩ := PT4Fin.vertex_form G hG.2 i
    refine ⟨g (1, 0), co t g, fun j => ?_⟩
    have e : fm (g (1, 0)) (co t g) (tr t (G j)) = g (1, G j) := by rw [← fm_co t g 1 (G j), fm, mul_one]
    rw [e]
    by_cases h : j = i
    · subst h; exact ⟨g1.ge, fun _ => rfl, fun _ => g1⟩
    · exact ⟨(g2 j h).le, fun q => absurd q (g2 j h).ne', fun q => absurd q h⟩

end

/-! ## 4. The isomorphism J -/
theorem tr_add (t : ℝ) (p q : Fin (r + 3) → ℝ) (k : Fin (r + 3)) : tr t (p + q) k = tr t p k + tr t q k := by
  simp only [tr, Pi.add_apply]
  split_ifs <;> ring

theorem tr_smul (t c : ℝ) (p : Fin (r + 3) → ℝ) (k : Fin (r + 3)) : tr t (c • p) k = c * tr t p k := by
  simp only [tr, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- W as a linear map, after the change of coordinates -/
noncomputable def Wl (r : ℕ) (de et t : ℝ) : (ℝ × (ℝ × (Fin (r + 3) → ℝ))) →ₗ[ℝ] FF r where
  toFun x := W de et x.1 x.2.1 (tr t x.2.2)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have e : ∑ j : Fin r, de ^ 2 / et * tr t (x.2.2 + y.2.2) (u3 j) / 2 = ∑ j : Fin r, de ^ 2 / et * tr t x.2.2 (u3 j) / 2 + ∑ j : Fin r, de ^ 2 / et * tr t y.2.2 (u3 j) / 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [tr_add]; ring
      fin_cases i
      · show de ^ 2 * (x.1 + y.1) - (x.2.1 + y.2.1) - ∑ j : Fin r, de ^ 2 / et * tr t (x.2.2 + y.2.2) (u3 j) / 2 =
          (de ^ 2 * x.1 - x.2.1 - ∑ j : Fin r, de ^ 2 / et * tr t x.2.2 (u3 j) / 2) + (de ^ 2 * y.1 - y.2.1 - ∑ j : Fin r, de ^ 2 / et * tr t y.2.2 (u3 j) / 2)
        rw [e]; ring
      · show de * tr t (x.2.2 + y.2.2) 0 = de * tr t x.2.2 0 + de * tr t y.2.2 0
        rw [tr_add]; ring
      · show (x.2.1 + y.2.1) / 2 + de * tr t (x.2.2 + y.2.2) 1 / 2 = (x.2.1 / 2 + de * tr t x.2.2 1 / 2) + (y.2.1 / 2 + de * tr t y.2.2 1 / 2)
        rw [tr_add]; ring
      · show de * tr t (x.2.2 + y.2.2) 2 = de * tr t x.2.2 2 + de * tr t y.2.2 2
        rw [tr_add]; ring
      · show (x.2.1 + y.2.1) / 2 - de * tr t (x.2.2 + y.2.2) 1 / 2 = (x.2.1 / 2 - de * tr t x.2.2 1 / 2) + (y.2.1 / 2 - de * tr t y.2.2 1 / 2)
        rw [tr_add]; ring
    · show de ^ 2 / et * tr t (x.2.2 + y.2.2) (u3 j) = de ^ 2 / et * tr t x.2.2 (u3 j) + de ^ 2 / et * tr t y.2.2 (u3 j)
      rw [tr_add]; ring
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have e : ∑ j : Fin r, de ^ 2 / et * tr t (c • x.2.2) (u3 j) / 2 = c * ∑ j : Fin r, de ^ 2 / et * tr t x.2.2 (u3 j) / 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [tr_smul]; ring
      fin_cases i
      · show de ^ 2 * (c * x.1) - c * x.2.1 - ∑ j : Fin r, de ^ 2 / et * tr t (c • x.2.2) (u3 j) / 2 = c * (de ^ 2 * x.1 - x.2.1 - ∑ j : Fin r, de ^ 2 / et * tr t x.2.2 (u3 j) / 2)
        rw [e]; ring
      · show de * tr t (c • x.2.2) 0 = c * (de * tr t x.2.2 0)
        rw [tr_smul]; ring
      · show c * x.2.1 / 2 + de * tr t (c • x.2.2) 1 / 2 = c * (x.2.1 / 2 + de * tr t x.2.2 1 / 2)
        rw [tr_smul]; ring
      · show de * tr t (c • x.2.2) 2 = c * (de * tr t x.2.2 2)
        rw [tr_smul]; ring
      · show c * x.2.1 / 2 - de * tr t (c • x.2.2) 1 / 2 = c * (x.2.1 / 2 - de * tr t x.2.2 1 / 2)
        rw [tr_smul]; ring
    · show de ^ 2 / et * tr t (c • x.2.2) (u3 j) = c * (de ^ 2 / et * tr t x.2.2 (u3 j))
      rw [tr_smul]; ring

theorem Wl_inj (r : ℕ) {de et : ℝ} (hd : de ≠ 0) (he : et ≠ 0) (t : ℝ) : Function.Injective (Wl r de et t) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, s, p⟩ h
  have h1 : W de et a s (tr t p) = 0 := h
  have c : ∀ i, (W de et a s (tr t p)).1 i = 0 := fun i => by rw [h1]; rfl
  have c' : ∀ j, (W de et a s (tr t p)).2 j = 0 := fun j => by rw [h1]; rfl
  have q1 : de * tr t p 0 = 0 := c 1
  have q2 : s / 2 + de * tr t p 1 / 2 = 0 := c 2
  have q3 : de * tr t p 2 = 0 := c 3
  have q4 : s / 2 - de * tr t p 1 / 2 = 0 := c 4
  have q5 : ∀ j : Fin r, tr t p (u3 j) = 0 := fun j =>
    (mul_eq_zero.1 (c' j : de ^ 2 / et * tr t p (u3 j) = 0)).resolve_left (div_ne_zero (pow_ne_zero 2 hd) he)
  have s0 : s = 0 := by linarith
  have p0 : tr t p 0 = 0 := (mul_eq_zero.1 q1).resolve_left hd
  have p1 : tr t p 1 = 0 := (mul_eq_zero.1 (by linarith : de * tr t p 1 = 0)).resolve_left hd
  have p2 : tr t p 2 = 0 := (mul_eq_zero.1 q3).resolve_left hd
  have q0 : de ^ 2 * a - s - ∑ j : Fin r, de ^ 2 / et * tr t p (u3 j) / 2 = 0 := c 0
  have a0 : a = 0 := by
    simp only [q5, mul_zero, zero_div, Finset.sum_const_zero, s0, sub_zero] at q0
    exact (mul_eq_zero.1 q0).resolve_left (pow_ne_zero 2 hd)
  have all : ∀ k, tr t p k = 0 := by
    intro k
    refine Fin.cases p0 (fun k => ?_) k
    refine Fin.cases p1 (fun k => ?_) k
    exact Fin.cases p2 (fun k => q5 k) k
  have pz : p = 0 := by
    have z0 : p 0 = 0 := by simpa [tr] using p0
    funext k
    by_cases h : k = 0
    · rw [h]; exact z0
    · have := all k
      simp only [tr, h, ite_false, z0, zero_mul, sub_zero] at this
      exact this
  rw [a0, s0, pz]; rfl

theorem alg_tr (t : ℕ) {p : Fin (r + 3) → ℝ} (h : ∀ k, IsAlgebraic ℚ (p k)) (k : Fin (r + 3)) : IsAlgebraic ℚ (tr (t : ℝ) p k) := by
  unfold tr
  split_ifs
  · exact h 0
  · exact (h k).sub ((h 0).mul ((isAlgebraic_natCast t).pow _))

theorem alg_co (t : ℕ) {H : Dual ℝ (ℝ × (Fin (r + 3) → ℝ))} (h : AlgForm H) (k : Fin (r + 3)) : IsAlgebraic ℚ (co (t : ℝ) H k) := by
  unfold co
  split_ifs
  · exact sum_alg fun k => (h.2 k).mul ((isAlgebraic_natCast t).pow _)
  · exact h.2 k

theorem alg_div {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x / y) := by rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem alg_P (de et : ℚ) {n0 : ℝ} {n : Fin (r + 3) → ℝ} (h0 : IsAlgebraic ℚ n0) (h : ∀ k, IsAlgebraic ℚ (n k)) : AlgPt (P (de : ℝ) (et : ℝ) n0 n) := by
  refine ⟨fun k => ?_, fun j => ?_⟩
  · fin_cases k
    · exact (ratA _).mul (h _)
    · exact isAlgebraic_one.add ((((ratA _).pow 2).mul h0).add ((ratA _).mul (h _)))
    · exact (ratA _).mul (h _)
    · exact isAlgebraic_one.add ((((ratA _).pow 2).mul h0).sub ((ratA _).mul (h _)))
  · have : IsAlgebraic ℚ ((((1 / 2 : ℚ)) : ℝ) + et * n (u3 j)) := (ratA _).add ((ratA _).mul (h _))
    push_cast at this
    exact this

theorem alg_cap {I : Type} (C : I → Fin (r + 3) → ℝ) (h : ∀ i k, IsAlgebraic ℚ (C i k)) (de et : ℚ) (i : I) : AlgFF (cap C (de : ℝ) (et : ℝ) i) := by
  have h2 : IsAlgebraic ℚ ((2 : ℕ) : ℝ) := isAlgebraic_natCast 2
  push_cast at h2
  have hq : ∀ j : Fin r, IsAlgebraic ℚ ((de : ℝ) ^ 2 / et * C i (u3 j)) := fun j => (alg_div ((ratA _).pow 2) (ratA _)).mul (h _ _)
  refine ⟨fun k => ?_, hq⟩
  fin_cases k
  · exact (((((ratA _).pow 2).mul isAlgebraic_zero).sub isAlgebraic_one).sub (sum_alg fun j => alg_div (hq j) h2))
  · exact (ratA _).mul (h _ _)
  · exact (alg_div isAlgebraic_one h2).add (alg_div ((ratA _).mul (h _ _)) h2)
  · exact (ratA _).mul (h _ _)
  · exact (alg_div isAlgebraic_one h2).sub (alg_div ((ratA _).mul (h _ _)) h2)

theorem alg_cap' {I ρ : Type} [Fintype I] (C : I → Fin (r + 3) → ℝ) (m0 : ρ → ℝ) (m : ρ → Fin (r + 3) → ℝ) (h : ∀ i k, IsAlgebraic ℚ (C i k)) (hm : ∀ R k, IsAlgebraic ℚ (m R k))
    (de et : ℚ) (K : ℕ) (R : ρ) : AlgFF (cap' C m0 m (de : ℝ) (et : ℝ) (K : ℝ) R) := by
  have hs : ∀ (s : Finset I) (f : I → ℝ), (∀ i, IsAlgebraic ℚ (f i)) → IsAlgebraic ℚ (∑ i ∈ s, f i) := fun s f hf =>
    mem_algebraicClosure_iff.1 (sum_mem fun i _ => mem_algebraicClosure_iff.2 (hf i))
  constructor
  · intro a
    have e : (cap' C m0 m (de : ℝ) (et : ℝ) (K : ℝ) R).1 a = (![1, -1 / (de * m R 0), 0, 0, 0] : Fin 5 → ℝ) a + K * ∑ i ∈ S C m0 m R, (cap C (de : ℝ) (et : ℝ) i).1 a := by
      simp only [cap', Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Finset.sum_apply]
    rw [e]
    refine IsAlgebraic.add ?_ ((isAlgebraic_natCast K).mul (hs _ _ fun i => (alg_cap C h de et i).1 a))
    fin_cases a
    · exact isAlgebraic_one
    · exact alg_div isAlgebraic_one.neg ((ratA _).mul (hm _ _))
    all_goals exact isAlgebraic_zero
  · intro a
    have e : (cap' C m0 m (de : ℝ) (et : ℝ) (K : ℝ) R).2 a = K * ∑ i ∈ S C m0 m R, (cap C (de : ℝ) (et : ℝ) i).2 a := by
      simp only [cap', Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_sum, Finset.sum_apply, Pi.zero_apply, zero_add]
    rw [e]
    exact (isAlgebraic_natCast K).mul (hs _ _ fun i => (alg_cap C h de et i).2 a)

/-! ## 5. The theorem -/
/-- D5, D6, D7: THE FLOWER AND THE FIRST CAPS, with the hypotheses of `TheoremALock (r+4)`; the tags of the pins (x for type 1, z for type 2) are rational -/
theorem first_caps_rat {r : ℕ} {I : Type} [Fintype I] (G : I → Fin (r + 3) → ℝ) (φ : (ℝ × (Fin (r + 3) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (hG : IsPolytope G) (hA : ∀ i a, IsAlgebraic ℚ (G i a))
    (hφ : Function.Injective φ) (hφA : ∀ i, IsAlgebraic ℚ (φ (1, G i)).1 ∧ ∀ a, IsAlgebraic ℚ ((φ (1, G i)).2 a)) (h0 : h ≠ 0) (hh : ∀ p, h (φ p) = 0)
    (hg : ∀ R, IsFacet G R → AlgForm (g R) ∧ ∀ i, 0 ≤ g R (φ (1, G i)) ∧ (g R (φ (1, G i)) = 0 ↔ i ∈ R)) :
    ∃ F : First r (fun i => φ (1, G i)) h fun R : {R // IsFacet G R} => g R.1, ∀ c a, ∃ q : ℚ, tag (F.pins.ty c) (F.pins.pin c a) = q := by
  classical
  have hs := PT4Fin.span_of_affine G hG.1
  have neI : Nonempty I := by
    by_contra q
    rw [not_nonempty_iff] at q
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := PT4Fin.finrank_Eh (r + 3)
    rw [← finrank_top, ← hs, finrank_bot] at this
    omega
  let H : Set I → Dual ℝ (ℝ × (Fin (r + 3) → ℝ)) := fun R => g R ∘ₗ φ
  have hH : ∀ R, IsFacet G R → ∀ i, 0 ≤ H R (1, G i) ∧ (H R (1, G i) = 0 ↔ i ∈ R) := fun R hR => (hg R hR).2
  have out : ∀ R, IsFacet G R → ∃ i, 0 < H R (1, G i) := fun R hR => by
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem R).1 hR.2.1
    exact ⟨i, lt_of_le_of_ne (hH R hR i).1 fun q => hi ((hH R hR i).2.1 q.symm)⟩
  -- the number t
  obtain ⟨t, ht⟩ := exists_t (fun R : {R // IsFacet G R} => H R.1) (by
    rintro ⟨R, hR⟩
    by_contra hc
    push Not at hc
    have e : ∀ i, H R (1, G i) = H R (1, 0) := fun i => by rw [PU6.dual_coord]; simp [hc]
    obtain ⟨i, hi⟩ := out R hR
    obtain ⟨j, hj, -⟩ := small_rank R ((PT4Fin.isFacet_iff G hG R).1 hR).2 i
    have := (hH R hR j).2.2 hj
    rw [e] at this hi
    exact hi.ne' this)
  -- the point o'
  obtain ⟨w, hw⟩ : ∃ w, 0 < h w := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h0
    rcases lt_or_gt_of_ne hw with q | q
    · exact ⟨-w, by rw [map_neg]; simpa using q⟩
    · exact ⟨w, by simpa using q⟩
  let f0 := ∑ i, φ (1, G i)
  obtain ⟨ε, ε0, hε⟩ := small (p := fun e => ∀ R : {R // IsFacet G R}, 0 < g R.1 f0 + e * g R.1 w) (eventually_all.2 fun R => ev_pos (by fun_prop) (by
    simp only [zero_mul, add_zero, f0, map_sum]
    obtain ⟨i, hi⟩ := out R.1 R.2
    exact Finset.sum_pos' (fun i _ => (hH R.1 R.2 i).1) ⟨i, Finset.mem_univ _, hi⟩))
  have ε0' : (0 : ℝ) < ε := by exact_mod_cast ε0
  obtain ⟨a, u, hu⟩ := rat_point (fun R : Option {R // IsFacet G R} => R.elim h fun R => g R.1) (f0 + (ε : ℝ) • w) (by
    rintro (_ | R)
    · show 0 < h (f0 + (ε : ℝ) • w)
      rw [map_add, map_smul, smul_eq_mul]
      have : h f0 = 0 := by simp only [f0, map_sum, hh, Finset.sum_const_zero]
      rw [this, zero_add]; exact mul_pos ε0' hw
    · show 0 < g R.1 (f0 + (ε : ℝ) • w)
      rw [map_add, map_smul, smul_eq_mul]; exact hε R)
  let o : ℝ × (Fin (r + 4) → ℝ) := ((a : ℝ), fun k => (u k : ℝ))
  have ho : 0 < h o := hu none
  have hgo : ∀ R, IsFacet G R → 0 < g R o := fun R hR => hu (some ⟨R, hR⟩)
  -- the flower in coordinates
  let C : I → Fin (r + 3) → ℝ := fun i => tr t (G i)
  let m0 : {R // IsFacet G R} → ℝ := fun R => H R.1 (1, 0) / g R.1 o
  let m : {R // IsFacet G R} → Fin (r + 3) → ℝ := fun R k => co t (H R.1) k / g R.1 o
  have hF : Flw C m0 m := flw_of hG H hH t ht (fun R => g R o) hgo
  have aC : ∀ i k, IsAlgebraic ℚ (C i k) := fun i k => alg_tr t (hA i) k
  have aH : ∀ R : {R // IsFacet G R}, AlgForm (H R.1) := fun R => alg_form G hA hs _ fun i => alg_val (hg R.1 R.2).1 (hφA i).1 (hφA i).2
  have ago : ∀ R : {R // IsFacet G R}, IsAlgebraic ℚ (g R.1 o) := fun R => alg_val (hg R.1 R.2).1 (ratA _) fun k => ratA _
  have am0 : ∀ R, IsAlgebraic ℚ (m0 R) := fun R => alg_div (aH R).1 (ago R)
  have am : ∀ R k, IsAlgebraic ℚ (m R k) := fun R k => alg_div (alg_co t (aH R) k) (ago R)
  obtain ⟨de, et, K, N⟩ := exists_num hF
  have d0 := N.hde.ne'
  have t0 := N.het.ne'
  have d2 : 0 < (de : ℝ) ^ 2 := by have := N.hde; positivity
  -- J
  let Ψ : (ℝ × (ℝ × (Fin (r + 3) → ℝ))) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)) := (LinearMap.toSpanSingleton ℝ _ o).coprod φ
  have Ψv : ∀ a p, Ψ (a, p) = a • o + φ p := fun a p => by simp [Ψ]
  have Ψi : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, p⟩ q
    rw [Ψv] at q
    have q1 := congrArg h q
    rw [map_add, hh, add_zero, map_smul, map_zero, smul_eq_mul] at q1
    have a0 : a = 0 := (mul_eq_zero.1 q1).resolve_right ho.ne'
    rw [a0, zero_smul, zero_add] at q
    rw [a0, (injective_iff_map_eq_zero φ).1 hφ p q]; rfl
  let Ψe := LinearEquiv.ofInjectiveOfFinrankEq Ψ Ψi (by simp; ring)
  let We := LinearEquiv.ofInjectiveOfFinrankEq (Wl r de et t) (Wl_inj r d0 t0 t) (by simp; ring)
  let J := Ψe.symm.trans We
  have JΨ : ∀ x, J (Ψ x) = Wl r de et t x := fun x => by
    have e : Ψe.symm (Ψ x) = x := Ψe.symm_apply_apply x
    show We (Ψe.symm (Ψ x)) = _
    rw [e]; rfl
  have onto : ∀ e, ∃ x, Ψ x = e := fun e => ⟨Ψe.symm e, Ψe.apply_symm_apply e⟩
  have Jf : ∀ i, J (φ (1, G i)) = cap C de et i := fun i => by
    have := JΨ (0, (1, G i))
    rw [Ψv, zero_smul, zero_add] at this
    rw [this]; rfl
  have eLA : (Sum.elim (fun i => J (φ (1, G i))) (cap' C m0 m de et K)) = Sum.elim (cap C de et) (cap' C m0 m de et K) := by
    rw [show (fun i => J (φ (1, G i))) = cap C de et from funext Jf]
  have aLA : ∀ c, AlgFF (Sum.elim (cap C (de : ℝ) (et : ℝ)) (cap' C m0 m (de : ℝ) (et : ℝ) (K : ℝ)) c) := by
    rintro (i | R)
    · exact alg_cap C aC de et i
    · exact alg_cap' C m0 m aC am de et K R
  obtain ⟨pins, hrat⟩ : ∃ p : Pins (Sum.elim (fun i => J (φ (1, G i))) (cap' C m0 m (de : ℝ) (et : ℝ) (K : ℝ))), ∀ c a, ∃ q : ℚ, tag (p.ty c) (p.pin c a) = q := by
    rw [eLA]; exact caps_pins hF N aLA
  refine ⟨{ J := J, q0 := P de et 0 0, q := fun R => P de et (m0 R) (m R), w' := cap' C m0 m de et K, in0 := inner_zero _ _, in1 := N.a2, J0 := ?_, J1 := ?_, w0 := ?_, w1 := ?_, w2 := ?_,
            pos := ?_, alg := ?_, alg0 := alg_P de et isAlgebraic_zero fun _ => isAlgebraic_zero, alg1 := fun R => alg_P de et (am0 R) (am R), pins := pins }, hrat⟩
  · refine ⟨(de : ℝ) ^ 2 / h o, div_pos d2 ho, fun e => ?_⟩
    obtain ⟨⟨a, p⟩, rfl⟩ := onto e
    rw [JΨ, Ψv, map_add, hh, map_smul, smul_eq_mul]
    show ev (P de et 0 0) (W de et a p.1 (tr t p.2)) = _
    rw [ev_PW t0]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    field_simp
  · intro R
    have go := hgo R.1 R.2
    refine ⟨(de : ℝ) ^ 2 / g R.1 o, div_pos d2 go, fun e => ?_⟩
    obtain ⟨⟨a, p⟩, rfl⟩ := onto e
    rw [JΨ, Ψv, map_add, map_smul, smul_eq_mul]
    show ev (P de et (m0 R) (m R)) (W de et a p.1 (tr t p.2)) = _
    rw [ev_PW t0]
    have e : m0 R * p.1 + ∑ k, m R k * tr t p.2 k = g R.1 (φ p) / g R.1 o := by
      have := fm_co (t : ℝ) (H R.1) p.1 p.2
      rw [show g R.1 (φ p) = H R.1 (p.1, p.2) from rfl, ← this, add_div, Finset.sum_div]
      exact congrArg₂ _ (by simp only [m0]; ring) (Finset.sum_congr rfl fun k _ => by simp only [m]; ring)
    rw [e]
    field_simp
  · intro R
    show ev _ (cap' C m0 m de et K R) = 1
    rw [ev_cap' d0 t0]
    simp [val', fm]
  · intro R
    show ev _ (cap' C m0 m de et K R) = 0
    rw [ev_cap' d0 t0, self' hF]
  · intro R R' q
    show 0 < ev _ (cap' C m0 m de et K R')
    rw [ev_cap' d0 t0]; exact N.a3 R R' q
  · rw [eLA]
    rintro (i | R)
    · exact cap_coef i (N.a1 i)
    · exact cap'_coef hF N.hK N.a1 R
  · rw [eLA]; exact aLA

/-- for l-dhost: the pins of type 2 have a rational z -/
theorem rat_row {r : ℕ} {C : Type} {LA : C → FF r} (p : Pins LA) (h : ∀ c a, ∃ q : ℚ, tag (p.ty c) (p.pin c a) = q) (c : C) (a : Fin 4 ⊕ Fin r) (hc : p.ty c = false) :
    ∃ q : ℚ, (p.pin c a).1 2 = q := by
  have := h c a
  rw [hc] at this
  exact this

end PT4.Dim.Flo
