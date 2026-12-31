/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SphericalPolytopes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let P be the d-polytope of `no_quadric`: for no realization w of P in ℝ^d and no non-zero polynomial p of degree at most 2 is p ≥ 0 at all vertices and p ≤ 0 at some point of each facet.
Suppose that a spherical polytope Q of the type of hom(P) ∩ S^d is (i, j)-scribed, i, j ≤ d - 1. By `spherical_param` Q is the cone over a polytope u in ℝ^d in linear coordinates T, and the isomorphism of the face lattices is given by a bijection σ of the vertices. So w = u ∘ σ is a realization of P.
Let q(x) = ⟨x, x⟩ and p(y) = q(T⁻¹(1, y)). This is a polynomial of degree at most 2. It is not 0, since q < 0 near the vector (1, 0) and the first coordinate of T is not 0 on an open set.
A vertex x of Q is in an i-face, and this face avoids S: a linear form g ≠ 0 is 0 at x and ≥ 0 on B. If q(x) < 0, then x or -x is in the interior of the light cone, where g ≥ 0. Since g is 0 at this interior point, g = 0, a contradiction. So q(x) ≥ 0, and p ≥ 0 at the vertices of w.
A facet of Q contains a j-face, and this face cuts S: it has a point x in B, so q(x) ≤ 0. This x is a positive multiple of T⁻¹(1, y) with y in the facet of w, so p(y) ≤ 0. This contradicts the choice of P.

=== FIDELITY
Printed (Chen and Padrol, arXiv:1508.03537v2). Definition 3.6: "Consider a spherical polytope P ⊂ S^d, and let F be a proper face of P. We say that F strongly cuts S if relint(F) ∩ B ≠ ∅; [...] strongly avoids S if there is a supporting hyperplane H of P such that F = H ∩ P and B ⊂ H^-."
Definition 3.8: "Let 0 ≤ i ≤ j ≤ d - 1. In the strong or weak sense, a spherical d-polytope P ⊂ S^d is i-avoiding if every i-face of P avoids S, and j-cutting if every j-face of P cuts S. We say that P is (i, j)-scribed if it is i-avoiding and j-cutting.
A combinatorial type of polytope is (i, j)-scribable if it has an (i, j)-scribed realization (as a spherical polytope)." Conjecture 8.1: "For d > 3, there are d-polytopes that are not (0, d - 1)-scribable."
Lean: `StronglyCuts`, `StronglyAvoids`, `IsScribed`, `IsScribable`, and `chen_padrol_conjecture_8_1`, which PROVES the conjecture as printed in the strong sense.
The conjecture does not print "strongly". In the weak sense it is false by Theorem 7 of the same paper: "Every d-polytope is weakly (i, j)-scribable for 0 ≤ i < j ≤ d - 1". So only the strong sense can be meant. Theorem 7 is not in Lean and is not used.
An i-face is a face whose linear span has dimension i + 1. The relative interior of a face is the part in S^d of the relative interior of its cone.
`not_scribable_shape` is Corollary 7.2 (ii): "There is a d-polytope P with a homeomorphism M(P) → S, regular in both directions, that has no (0, d-1)-scribed realization in the strong sense." It gives more: no (i, j)-scribed spherical realization for all i, j ≤ d - 1 (the paper takes this from Lemma 3.12(i) of Chen and Padrol; here it is proved),
and, for realizations in ℝ^d, no ball with all vertices outside its interior and a point in each facet.
Conjecture 8.2: "For every odd d ≥ 3, there are d-polytopes that are not (1, d - 1)-scribable." Lean: `chen_padrol_conjecture_8_2_from_four`, for all d ≥ 4. This contains all odd d ≥ 5.
Nothing is claimed for d = 3.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `chen_padrol_conjecture_8_1` SAME, in the strong sense. `not_scribable_shape` STRONGER: one polytope for all i, j < d, also more than N vertices, and the clause on round balls of ℝ^d. `chen_padrol_conjecture_8_2_from_four` STRONGER than the case of odd d ≥ 5 that the paper names. `quadric_of_scribable` STRONGER than the step of the proof.

=== STATEMENTS
`avoid_nonneg` `quadric_of_scribable` `not_scribable_shape` `chen_padrol_conjecture_8_1` `chen_padrol_conjecture_8_2_from_four`

Reader, against the printed text: `chen_padrol_conjecture_8_1` SAME. `not_scribable_shape` STRONGER: for all pairs i, j < d, and with more than N vertices. `chen_padrol_conjecture_8_2_from_four` STRONGER: every d ≥ 4; the text names the odd d ≥ 5.
-/

open MarkedFacets.Challenge MvPolynomial Module Topology

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- The relative interior of a face `F` of a spherical polytope: the vectors of `S^d` in the relative interior of the cone of the multiples `t y`, `t ≥ 0`, `y ∈ F`. -/
def sphericalRelint (F : Set (ℝ × (Fin d → ℝ))) : Set (ℝ × (Fin d → ℝ)) := intrinsicInterior ℝ {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ F, x = t • y} ∩ sphere d

/-- `F` strongly cuts the sphere: its relative interior meets the ball `B`. -/
def StronglyCuts (F : Set (ℝ × (Fin d → ℝ))) : Prop := (sphericalRelint F ∩ ball d).Nonempty

/-- `F` strongly avoids the sphere: a supporting hyperplane `g = 0` of `P` meets `P` in `F`, and `B` is on the side of `P`. -/
def StronglyAvoids (P F : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, g ≠ 0 ∧ (∀ x ∈ P, 0 ≤ g x) ∧ F = {x | x ∈ P ∧ g x = 0} ∧ ∀ x ∈ ball d, 0 ≤ g x

/-- `F` is an `i`-face of `P`: a face whose linear span has dimension `i + 1`. -/
def IsFaceOfDim (P F : Set (ℝ × (Fin d → ℝ))) (i : ℕ) : Prop := IsSphericalFace P F ∧ finrank ℝ (Submodule.span ℝ F) = i + 1

/-- `P` is an `(i, j)`-scribed spherical polytope in the strong sense: every `i`-face avoids the sphere, and every `j`-face cuts it. -/
structure IsScribed (i j : ℕ) (P : Set (ℝ × (Fin d → ℝ))) : Prop where
  polytope : IsSphericalPolytope P
  avoiding : ∀ F, IsFaceOfDim P F i → StronglyAvoids P F
  cutting : ∀ F, IsFaceOfDim P F j → StronglyCuts F

/-- The combinatorial type of `P` is `(i, j)`-scribable: some spherical polytope with an isomorphic face lattice is `(i, j)`-scribed. -/
def IsScribable (i j : ℕ) (P : Set (ℝ × (Fin d → ℝ))) : Prop := ∃ Q, SameType P Q ∧ IsScribed i j Q

theorem lorentz_smul (t : ℝ) (x : ℝ × (Fin d → ℝ)) : lorentz (t • x) (t • x) = t ^ 2 * lorentz x x := by
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem lorentz_line (x z : ℝ × (Fin d → ℝ)) : Continuous fun ε : ℝ => lorentz (x + ε • z) (x + ε • z) := by
  simp only [lorentz, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- a form that is `≥ 0` on the ball is `≥ 0` on the light cone -/
theorem cone_nonneg {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ x ∈ ball d, 0 ≤ g x) {x : ℝ × (Fin d → ℝ)} (hx : x ∈ lightCone d) : 0 ≤ g x := by
  by_cases x0 : x = 0
  · rw [x0, map_zero]
  · obtain ⟨t, t0, ht⟩ := to_sphere x0
    have := h (t • x) ⟨⟨by rw [lorentz_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.1, mul_nonneg t0.le hx.2⟩, ht⟩
    rw [map_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this t0

/-- **A point on a hyperplane that has the ball on one side is not in the interior of `B` or `-B`.** -/
theorem avoid_nonneg {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (g0 : g ≠ 0) (h : ∀ x ∈ ball d, 0 ≤ g x) {x : ℝ × (Fin d → ℝ)} (hx : g x = 0) : 0 ≤ lorentz x x := by
  by_contra q
  push Not at q
  have x1 : x.1 ≠ 0 := fun e => by
    have : 0 ≤ ∑ k, x.2 k * x.2 k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    simp only [lorentz, e] at q; linarith
  -- we may take `x_0 > 0`
  obtain ⟨z, z1, zq, zg⟩ : ∃ z : ℝ × (Fin d → ℝ), 0 < z.1 ∧ lorentz z z < 0 ∧ g z = 0 := by
    rcases lt_or_gt_of_ne x1 with n | p
    · refine ⟨(-1 : ℝ) • x, by simpa using n, by rw [lorentz_smul]; linarith, by rw [map_smul, hx, smul_zero]⟩
    · exact ⟨x, p, q, hx⟩
  have key : ∀ y, 0 ≤ g y := fun y => by
    have c1 : ∀ᶠ ε : ℝ in 𝓝 0, lorentz (z + ε • y) (z + ε • y) < 0 := (lorentz_line z y).continuousAt.eventually_lt continuousAt_const (by simpa using zq)
    have c2 : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (z + ε • y).1 := by
      have : Continuous fun ε : ℝ => (z + ε • y).1 := by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; fun_prop
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using z1)
    obtain ⟨ε, ⟨h1, h2⟩, ε0⟩ := (((c1.and c2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have := cone_nonneg h (x := z + ε • y) ⟨h1.le, h2.le⟩
    rw [map_add, zg, zero_add, map_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this ε0
  refine g0 (LinearMap.ext fun y => le_antisymm ?_ (key y))
  have := key (-y); rw [map_neg] at this; show g y ≤ 0; linarith

/-- the quadratic polynomial of the light cone in the coordinates `T` -/
theorem cone_poly (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) :
    ∃ p : MvPolynomial (Fin d) ℝ, p ≠ 0 ∧ p.totalDegree ≤ 2 ∧ ∀ y, eval y p = lorentz (T.symm (1, y)) (T.symm (1, y)) := by
  obtain ⟨l0, l, hl⟩ := parts (T.symm : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
  let p : MvPolynomial (Fin d) ℝ := C (-1) * lin l0 ^ 2 + ∑ k, lin (l k) ^ 2
  have ep : ∀ y, eval y p = lorentz (T.symm (1, y)) (T.symm (1, y)) := fun y => by
    have e1 : L l0 y = (T.symm (1, y)).1 := (hl y).1
    have e2 : ∀ k, L (l k) y = (T.symm (1, y)).2 k := (hl y).2
    simp only [p, map_add, map_mul, map_sum, map_pow, eval_C, eval_lin, e1, e2, lorentz]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have sq : ∀ f : ℝ × (Fin d → ℝ), (lin f ^ 2).totalDegree ≤ 2 := fun f => (totalDegree_pow _ _).trans (by have := deg_lin f; omega)
  refine ⟨p, fun p0 => ?_, (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact sq l0)) ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => sq _))), ep⟩
  -- a vector with `q < 0` and first coordinate not `0`
  obtain ⟨x, hx, xq⟩ : ∃ x, (T x).1 ≠ 0 ∧ lorentz x x < 0 := by
    let e0 : ℝ × (Fin d → ℝ) := (1, 0)
    have q0 : lorentz e0 e0 < 0 := by simp [lorentz, e0]
    by_cases h0 : (T e0).1 = 0
    · let z := T.symm (1, 0)
      have c1 : ∀ᶠ ε : ℝ in 𝓝 0, lorentz (e0 + ε • z) (e0 + ε • z) < 0 := (lorentz_line e0 z).continuousAt.eventually_lt continuousAt_const (by simpa using q0)
      obtain ⟨ε, h1, ε0⟩ := ((c1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      refine ⟨_, ?_, h1⟩
      rw [map_add, map_smul, Prod.fst_add, h0]
      simpa [z] using (ne_of_gt ε0 : ε ≠ 0)
    · exact ⟨e0, h0, q0⟩
  have e := ep ((T x).1⁻¹ • (T x).2)
  have : T.symm (1, (T x).1⁻¹ • (T x).2) = (T x).1⁻¹ • x := by
    rw [LinearEquiv.symm_apply_eq, map_smul]
    refine Prod.ext ?_ rfl
    show 1 = (T x).1⁻¹ * (T x).1
    rw [inv_mul_cancel₀ hx]
  rw [p0, map_zero, this, lorentz_smul] at e
  have : 0 < (T x).1⁻¹ ^ 2 := by positivity
  nlinarith

/-- a bijection of the vertices that carries faces to faces carries facets to facets -/
theorem facet_image {V W : Type} {p : V → Fin d → ℝ} {u : W → Fin d → ℝ} {σ : V ≃ W} (h : IsCombIso p u σ) {Z : Set V} (hZ : IsFacet p Z) : IsFacet u (σ '' Z) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨(h Z).1 h1, fun e => h2 ?_, fun Z' f s => ?_⟩
  · exact Set.image_injective.2 σ.injective (by rw [e, Set.image_univ, σ.range_eq_univ])
  · have e : σ '' (σ ⁻¹' Z') = Z' := Set.image_preimage_eq _ σ.surjective
    rcases h3 (σ ⁻¹' Z') ((h _).2 (by rwa [e])) (Set.image_subset_iff.1 s) with q | q
    · exact Or.inl (by rw [← e, q])
    · exact Or.inr (by rw [← e, q, Set.image_univ, σ.range_eq_univ])

/-- **From a scribed spherical polytope to a quadric.** If the type of the polytope `P` in `ℝ^d` is `(i, j)`-scribable for some `i, j ≤ d - 1`, then a realization `w` of `P` in `ℝ^d` and a non-zero polynomial of degree at most two exist, such that the
polynomial is `≥ 0` at all vertices of `w` and `≤ 0` at some point of each facet. -/
theorem quadric_of_scribable {i j : ℕ} (hi : i < d) (hj : j < d) {V : Type} [Finite V] {P : V → Fin d → ℝ} (hP : IsPolytope P) (h : IsScribable i j (spherical P)) :
    ∃ (w : Realization P) (p : MvPolynomial (Fin d) ℝ), p ≠ 0 ∧ p.totalDegree ≤ 2 ∧ (∀ v, 0 ≤ eval (w.1 v) p) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), eval x p ≤ 0 := by
  obtain ⟨Q, ⟨φ⟩, sQ, av, cu⟩ := h
  obtain ⟨W, fW, u, T, hu, rfl⟩ := spherical_param sQ
  rw [spherical_eq] at φ
  obtain ⟨Φ, hΦ⟩ := faceIso (LinearEquiv.refl ℝ (ℝ × (Fin d → ℝ))) P
  obtain ⟨Ψ, hΨ⟩ := faceIso T u
  obtain ⟨σ, hσ, -⟩ := combIso_of_orderIso hP.2 hu.2 ((Φ.trans φ).trans Ψ.symm)
  have im : ∀ F : Set V, (u ∘ σ) '' F = u '' (σ '' F) := fun F => Set.image_comp _ _ _
  have pw : IsPolytope (u ∘ σ) := ⟨by rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]; exact hu.1, hu.2.comp_embedding σ.toEmbedding⟩
  have cw : IsCombIso P (u ∘ σ) (Equiv.refl V) := fun Z => by
    rw [hσ Z, isFace_iff, isFace_iff, Equiv.coe_refl, Set.image_id]
    refine exists_congr fun g => and_congr ⟨fun a v => a (σ v), fun a w => by simpa using a (σ.symm w)⟩ ⟨fun e => ?_, fun e => ?_⟩
    · ext v; rw [← σ.injective.mem_set_image, e]; rfl
    · ext w; obtain ⟨v, rfl⟩ := σ.surjective w; rw [σ.injective.mem_set_image, e]; rfl
  obtain ⟨p, p0, dp, ep⟩ := cone_poly T
  refine ⟨⟨u ∘ σ, pw, cw⟩, p, p0, dp, fun v => ?_, fun F hF => ?_⟩
  · -- the vertices
    obtain ⟨Z, Z1, Z2, -, Z4⟩ := face_of_rank hu.2 (univ_isFace u) (Set.mem_univ (σ v)) i (by rw [finrank_univ hu]; omega)
    have f1 : IsFaceOfDim (sph T (Set.range u)) (sph T (u '' Z)) i := ⟨sph_face Z1, by rw [finrank_sph, Z4]⟩
    obtain ⟨g, g0, g1, g2, g3⟩ := av _ f1
    obtain ⟨t, t0, ht⟩ := point_sph (T := T) (subset_convexHull ℝ (u '' Z) ⟨_, Z2, rfl⟩)
    rw [g2] at ht
    have := avoid_nonneg g0 g3 ht.2
    rw [lorentz_smul] at this
    show 0 ≤ eval (u (σ v)) p
    rw [ep]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  · -- the facets
    have hF' := facet_image hσ hF
    have rF : finrank ℝ (Submodule.span ℝ (lifts u (σ '' F))) = d := by rw [← finrank_sph (T := T), finrank_facet hu hF']
    obtain ⟨v, hv⟩ : (σ '' F).Nonempty := by
      by_contra q
      rw [Set.not_nonempty_iff_eq_empty.1 q, lifts, Set.image_empty, Submodule.span_empty, finrank_bot] at rF; omega
    obtain ⟨Z, Z1, -, Z3, Z4⟩ := face_of_rank hu.2 hF'.1 hv j (by omega)
    have f1 : IsFaceOfDim (sph T (Set.range u)) (sph T (u '' Z)) j := ⟨sph_face Z1, by rw [finrank_sph, Z4]⟩
    obtain ⟨x, ⟨x1, -⟩, x2, x3⟩ := cu _ f1
    obtain ⟨t, t0, y, hy, rfl⟩ := intrinsicInterior_subset x1
    obtain ⟨s, s0, z, hz, rfl⟩ := sph_factor hy
    refine ⟨z, by show z ∈ convexHull ℝ ((u ∘ σ) '' F); rw [im]; exact convexHull_mono (Set.image_mono Z3) hz, ?_⟩
    have tp : 0 < t := lt_of_le_of_ne t0 fun q => sphere_ne x3 (by rw [← q, zero_smul])
    have := x2.1
    rw [lorentz_smul, lorentz_smul, ← mul_assoc, ← ep] at this
    exact nonpos_of_mul_nonpos_right this (by positivity)

/-- **No scribed realization, with a prescribed shape space.** Let `d ≥ 4` and let `S` be a non-empty basic set. There is a `d`-polytope `P` with more than `N` vertices and with a homeomorphism from its shape space onto `S`, regular in both
directions, such that the type of `P` is not `(i, j)`-scribable in the strong sense, for all `i, j ≤ d - 1`; in particular no spherical polytope with the face lattice of `P` has all vertices avoiding the sphere and all facets cutting it. Also, for no realization of `P` in `ℝ^d` and no
ball, all vertices lie outside the interior of the ball and each facet has a point in the ball. -/
theorem not_scribable_shape (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧ IsSphericalPolytope (spherical P) ∧ (∀ i j, i < d → j < d → ¬ IsScribable i j (spherical P)) ∧
      ∀ (w : Realization P) (z : Fin d → ℝ) (ρ : ℝ), 0 < ρ → ¬ ((∀ v, ρ ^ 2 ≤ ∑ k, (w.1 v k - z k) ^ 2) ∧ ∀ F, IsFacet P F → ∃ x ∈ convexHull ℝ (w.1 '' F), ∑ k, (x k - z k) ^ 2 ≤ ρ ^ 2) := by
  obtain ⟨V, fV, P, Θ, h1, h2, h3, h6⟩ := no_quadric hd hS ne N
  refine ⟨V, fV, P, Θ, h1, h2, h3, sph_spherical h1, fun i j hi hj h => ?_, fun w z ρ ρ0 ⟨a, b⟩ => ?_⟩
  · obtain ⟨w, p, p0, dp, a, b⟩ := quadric_of_scribable hi hj h1 h
    exact h6 w p p0 dp ⟨a, b⟩
  · let p : MvPolynomial (Fin d) ℝ := ∑ k, (X k + C (-z k)) ^ 2 + C (-ρ ^ 2)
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

/-- **Conjecture 8.2 of Chen and Padrol for `d ≥ 5`,** in the strong sense, and for even `d ≥ 4` also: there are `d`-polytopes that are not `(1, d-1)`-scribable. The printed conjecture is for every odd `d ≥ 3`; the case `d = 3` is not in this theorem (see the fidelity statement). -/
theorem chen_padrol_conjecture_8_2_from_four : ∀ d : ℕ, 3 < d → ∃ P : Set (ℝ × (Fin d → ℝ)), IsSphericalPolytope P ∧ ¬ IsScribable 1 (d - 1) P := fun d hd => by
  have hS : IsBasic (Set.univ : Set (Fin 0 → ℝ)) := ⟨∅, ∅, by ext; simp⟩
  obtain ⟨V, fV, P, Θ, h1, h2, h3, h4, h5, h6⟩ := not_scribable_shape (d := d) hd hS Set.univ_nonempty 0
  exact ⟨_, h4, h5 1 (d - 1) (by omega) (by omega)⟩

/-- **Conjecture 8.1 of Chen and Padrol,** in the strong sense: for `d > 3` there are `d`-polytopes that are not `(0, d-1)`-scribable. -/
theorem chen_padrol_conjecture_8_1 : ∀ d : ℕ, 3 < d → ∃ P : Set (ℝ × (Fin d → ℝ)), IsSphericalPolytope P ∧ ¬ IsScribable 0 (d - 1) P := fun d hd => by
  have hS : IsBasic (Set.univ : Set (Fin 0 → ℝ)) := ⟨∅, ∅, by ext; simp⟩
  obtain ⟨V, fV, P, Θ, h1, h2, h3, h4, h5, h6⟩ := not_scribable_shape (d := d) hd hS Set.univ_nonempty 0
  exact ⟨_, h4, h5 0 (d - 1) (by omega) (by omega)⟩

end MarkedFacets.Marked
