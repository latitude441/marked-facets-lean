/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.Motions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
secant. The derivatives DΥ_y(x)⁻¹ are bounded on S x S³ by compactness and constant on rays, and Υ_y⁻¹ is homogeneous; so there is one n > 0 with |Υ_y(x) - Υ_y(x')| ≥ n|x - x'|. For η > 0 there is δ > 0 with |DΥ_y(x) - DΥ_y(x')| ≤ η for all y and all x, x' with length in [1/a,a] and |x - x'| ≤ δ. Take a small simplicial cone with μ ≤ δ; let A be its linear map and B = DΥ_y(v_1). By Euler's formula Bv_1 = Υ_y(v_1) = Av_1, and the mean value theorem on the simplex gives |(A - B)(v_i - v_1)| ≤ ημ. So |A - B| ≤ 3η/ϑ, and |A - DΥ_y(x)| ≤ η(1 + 3/ϑ) for x ≠ 0 in the cone. Take η with η(1 + 3/ϑ) = n/2. The linear maps of two cones agree on the common face, so g_y is well defined. The map f = Υ_y - g_y is n/2-Lipschitz on each cone of dimension 4 (it is 0 on the cones where Υ_y is linear). These cones are closed and cover the space; so f is n/2-Lipschitz on the whole space (go along a segment). So |g_y(x) - g_y(x')| ≥ (n/2)|x - x'|. For z in R⁴ the map x ↦ Υ_y⁻¹(z + f(x)) is a contraction with the factor 1/2; its fixed point has g_y(x) = z. So g_y is a homeomorphism. (This replaces the invariance of domain of the paper.) A bijection that is linear on each cone takes faces to faces and intersections to intersections, so the images form a complete fan with the same table.

Definitions. `cone`: The cone of the vectors v_w, w in s. `IsFace`: a face of a cone: its points on which a linear form that is non-negative on the cone is 0 (the cone itself is a face). `IsFan`: a COMPLETE FAN with the generators v_w and the table K: K is the list of the sets of generators of the cones of the fan. `Small`: a SMALL SIMPLICIAL CONE for the numbers a, ϑ, μ0: k + 1 independent generators v_0, ..., v_k; their simplex has a distance of at least 1/a from 0 and the diameter μ ≤ μ0; and each x is α_0 v_0 + ∑_{i>0} α_i (v_i - v_0) with |α_0| ≤ |x|/ϑ and |α_i| ≤ |x|/(ϑμ).

=== STATEMENTS
* cone_map : a linear map on a cone is known from its values at the generators
* image_fan : a bijection that is linear on each cone of a complete fan takes it to a complete fan with the same table
* lip_cone : On a convex cone: a homogeneous map with derivative of norm at most K
* lip_glue : "go along segments": a map that is K-Lipschitz on each of finitely many closed sets that cover the space is K-Lipschitz
* motion_low : The maps Υ_y⁻¹ have one Lipschitz constant
* modulus : One modulus of continuity for all DΥ_y between two spheres
* euler : Euler: DG(x)x = G(x)
* cell : ONE SMALL SIMPLICIAL CONE: the linear map A with the values of G at the generators is near the derivative of G on the cone
-/

/-! # Marked facet steps: secant maps

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Filter Topology Metric Set

open PL.M6.Motion

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Secant

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {W : Type} [Fintype W]

/-! ### Fans -/
/-- the cone of the vectors v_w, w in s -/
def cone (v : W → E) (s : Set W) : Set E := {x | ∃ c : W → ℝ, (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ x = ∑ w, c w • v w}

/-- a face of a cone: its points on which a linear form that is non-negative on the cone is 0 (the cone itself is a face) -/
def IsFace (F C : Set E) : Prop := ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ φ x) ∧ F = {x ∈ C | φ x = 0}

/-- a COMPLETE FAN with the generators v_w and the table K: K is the list of the sets of generators of the cones of the fan -/
structure IsFan (v : W → E) (K : Set (Set W)) : Prop where
  /-- the cones contain no line -/
  pt : ∀ s ∈ K, ∀ x ∈ cone v s, -x ∈ cone v s → x = 0
  /-- each generator of a cone spans a ray of the fan -/
  ray : ∀ s ∈ K, ∀ w ∈ s, {w} ∈ K
  ne : ∀ w, {w} ∈ K → v w ≠ 0
  /-- the faces of a cone of the fan are the cones of the fan with a part of its generators -/
  faces : ∀ s ∈ K, ∀ F, IsFace F (cone v s) ↔ ∃ s' ∈ K, s' ⊆ s ∧ F = cone v s'
  /-- two cones meet in the common face with the common generators -/
  inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone v s ∩ cone v s' = cone v (s ∩ s')
  /-- the cones cover the space -/
  cover : ∀ x, ∃ s ∈ K, x ∈ cone v s
  /-- each cone is a part of a cone of full dimension -/
  top : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ Submodule.span ℝ (v '' t) = ⊤

section cone

variable {v : W → E} {s : Set W}

theorem cone_zero : (0 : E) ∈ cone v s := ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩

theorem cone_add {x y : E} (hx : x ∈ cone v s) (hy : y ∈ cone v s) : x + y ∈ cone v s := by
  obtain ⟨c, c0, c1, rfl⟩ := hx; obtain ⟨d, d0, d1, rfl⟩ := hy
  exact ⟨fun w => c w + d w, fun w => add_nonneg (c0 w) (d0 w), fun w h => by simp [c1 w h, d1 w h], by simp only [add_smul, Finset.sum_add_distrib]⟩

theorem cone_smul {x : E} (hx : x ∈ cone v s) {t : ℝ} (t0 : 0 ≤ t) : t • x ∈ cone v s := by
  obtain ⟨c, c0, c1, rfl⟩ := hx
  exact ⟨fun w => t * c w, fun w => mul_nonneg t0 (c0 w), fun w h => by simp [c1 w h], by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => smul_smul _ _ _⟩

theorem cone_gen {w : W} (hw : w ∈ s) : v w ∈ cone v s := by
  classical
  exact ⟨Pi.single w 1, fun w' => by by_cases h : w' = w <;> simp [Pi.single_apply, h], fun w' h => by
    have : w' ≠ w := fun q => h (q ▸ hw)
    simp [Pi.single_apply, this], by simp [Pi.single_apply]⟩

theorem cone_mono {s' : Set W} (h : s ⊆ s') : cone v s ⊆ cone v s' := fun x ⟨c, c0, c1, e⟩ => ⟨c, c0, fun w hw => c1 w fun q => hw (h q), e⟩

theorem cone_cvx : Convex ℝ (cone v s) := fun x hx y hy a b a0 b0 _ => cone_add (cone_smul hx a0) (cone_smul hy b0)

/-- a linear map on a cone is known from its values at the generators -/
theorem cone_map (M : E →ₗ[ℝ] E) {u : W → E} (h : ∀ w ∈ s, M (v w) = u w) : M '' cone v s = cone u s := by
  have e : ∀ c : W → ℝ, (∀ w, w ∉ s → c w = 0) → M (∑ w, c w • v w) = ∑ w, c w • u w := fun c hc => by
    rw [map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases q : w ∈ s
    · rw [map_smul, h w q]
    · rw [hc w q, zero_smul, zero_smul, map_zero]
  ext y; constructor
  · rintro ⟨x, ⟨c, c0, c1, rfl⟩, rfl⟩; exact ⟨c, c0, c1, e c c1⟩
  · rintro ⟨c, c0, c1, rfl⟩; exact ⟨_, ⟨c, c0, c1, rfl⟩, e c c1⟩

theorem cone_eq (M M' : E →ₗ[ℝ] E) (h : ∀ w ∈ s, M (v w) = M' (v w)) {x : E} (hx : x ∈ cone v s) : M x = M' x := by
  obtain ⟨c, c0, c1, rfl⟩ := hx
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  by_cases q : w ∈ s
  · rw [map_smul, map_smul, h w q]
  · rw [c1 w q, zero_smul, map_zero, map_zero]

end cone

/-- a bijection that is linear on each cone of a complete fan takes it to a complete fan with the same table -/
theorem image_fan [FiniteDimensional ℝ E] {v u : W → E} {K : Set (Set W)} (P : IsFan v K) {g : E → E} (bij : Function.Bijective g) (M : Set W → E →ₗ[ℝ] E) (hM : ∀ s ∈ K, ∀ x ∈ cone v s, g x = M s x)
    (hu : ∀ w, {w} ∈ K → g (v w) = u w) : IsFan u K ∧ ∀ s ∈ K, g '' cone v s = cone u s := by
  have g0 : ∀ s ∈ K, g 0 = 0 := fun s hs => by rw [hM s hs 0 cone_zero, map_zero]
  have Mu : ∀ s ∈ K, ∀ w ∈ s, M s (v w) = u w := fun s hs w hw => by rw [← hM s hs _ (cone_gen hw), hu w (P.ray s hs w hw)]
  have im : ∀ s ∈ K, g '' cone v s = cone u s := fun s hs => by
    rw [← cone_map (M s) (Mu s hs)]; exact image_congr fun x hx => hM s hs x hx
  -- M s is injective on the span of the cone
  have inj : ∀ s ∈ K, ∀ x ∈ Submodule.span ℝ (cone v s), M s x = 0 → x = 0 := fun s hs x hx h => by
    have dif : ∃ a ∈ cone v s, ∃ b ∈ cone v s, x = a - b := by
      refine Submodule.span_induction (fun x hx => ⟨x, hx, 0, cone_zero, by simp⟩) ⟨0, cone_zero, 0, cone_zero, by simp⟩ ?_ ?_ hx
      · rintro x y - - ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        exact ⟨a + a', cone_add ha ha', b + b', cone_add hb hb', by abel⟩
      · rintro t x - ⟨a, ha, b, hb, rfl⟩
        rcases le_total 0 t with q | q
        · exact ⟨t • a, cone_smul ha q, t • b, cone_smul hb q, by rw [smul_sub]⟩
        · exact ⟨(-t) • b, cone_smul hb (neg_nonneg.2 q), (-t) • a, cone_smul ha (neg_nonneg.2 q), by module⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := dif
    rw [map_sub, ← hM s hs a ha, ← hM s hs b hb, sub_eq_zero] at h
    rw [bij.1 h, sub_self]
  refine ⟨⟨fun s hs x hx hx' => ?_, P.ray, fun w hw q => ?_, fun s hs F => ⟨?_, ?_⟩, fun s hs s' hs' => ⟨(P.inter s hs s' hs').1, ?_⟩, fun y => ?_, fun s hs => ?_⟩, im⟩
  · rw [← im s hs] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, e⟩ := hx'
    have : g (a + b) = g 0 := by
      rw [hM s hs _ (cone_add ha hb), map_add, ← hM s hs a ha, ← hM s hs b hb, e, g0 s hs, add_neg_cancel]
    have := bij.1 this
    have hb' : b = -a := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact this
    rw [P.pt s hs a ha (hb' ▸ hb)]; exact g0 s hs
  · rw [← hu w hw, ← g0 _ hw] at q
    exact P.ne w hw (bij.1 q)
  · rintro ⟨φ, h1, rfl⟩
    have h2 : IsFace {x ∈ cone v s | φ (M s x) = 0} (cone v s) := ⟨φ ∘ₗ M s, fun x hx => h1 _ (by rw [← im s hs, ← hM s hs x hx]; exact ⟨x, hx, rfl⟩), rfl⟩
    obtain ⟨s', hs', ss, e⟩ := (P.faces s hs _).1 h2
    refine ⟨s', hs', ss, ?_⟩
    rw [← im s' hs', ← e]
    ext y; constructor
    · rintro ⟨hy, h0⟩
      rw [← im s hs] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, by rw [← hM s hs x hx]; exact h0⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      exact ⟨by rw [← im s hs]; exact ⟨x, hx, rfl⟩, by rw [hM s hs x hx]; exact h0⟩
  · rintro ⟨s', hs', ss, rfl⟩
    obtain ⟨φ, h1, h2⟩ := (P.faces s hs _).2 ⟨s', hs', ss, rfl⟩
    let U := Submodule.span ℝ (cone v s)
    obtain ⟨r, hr⟩ := ((M s) ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext (inj s hs x.1 x.2 hx))
    have rx : ∀ x ∈ cone v s, (r (M s x) : E) = x := fun x hx => congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, Submodule.subset_span hx⟩)
    refine ⟨φ ∘ₗ U.subtype ∘ₗ r, fun y hy => ?_, ?_⟩
    · rw [← im s hs] at hy; obtain ⟨x, hx, rfl⟩ := hy
      show 0 ≤ φ (r (g x) : E); rw [hM s hs x hx, rx x hx]; exact h1 x hx
    · rw [← im s' hs', h2]
      ext y; constructor
      · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
        exact ⟨by rw [← im s hs]; exact ⟨x, hx, rfl⟩, by show φ (r (g x) : E) = 0; rw [hM s hs x hx, rx x hx]; exact h0⟩
      · rintro ⟨hy, h0⟩
        rw [← im s hs] at hy; obtain ⟨x, hx, rfl⟩ := hy
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        have : φ (r (g x) : E) = 0 := h0
        rwa [hM s hs x hx, rx x hx] at this
  · rw [← im s hs, ← im s' hs', ← im _ (P.inter s hs s' hs').1, ← (P.inter s hs s' hs').2, image_inter bij.1]
  · obtain ⟨x, rfl⟩ := bij.2 y
    obtain ⟨s, hs, hx⟩ := P.cover x
    exact ⟨s, hs, by rw [← im s hs]; exact ⟨x, hx, rfl⟩⟩
  · obtain ⟨t, ht, st, sp⟩ := P.top s hs
    refine ⟨t, ht, st, ?_⟩
    have full : Submodule.span ℝ (cone v t) = ⊤ := top_le_iff.1 (by rw [← sp]; exact Submodule.span_mono (by rintro _ ⟨w, hw, rfl⟩; exact cone_gen hw))
    have mi : Function.Injective (M t) := (injective_iff_map_eq_zero _).2 fun x hx => inj t ht x (by rw [full]; trivial) hx
    have ms : Function.Surjective (M t) := LinearMap.injective_iff_surjective.1 mi
    have : u '' t = M t '' (v '' t) := by rw [image_image]; exact image_congr fun w hw => (Mu t ht w hw).symm
    rw [this, Submodule.span_image, sp, Submodule.map_top, LinearMap.range_eq_top.2 ms]

/-! ### Lipschitz bounds -/
/-- on a convex cone: a homogeneous map with derivative of norm at most K -/
theorem lip_cone {C : Set E} (cv : Convex ℝ C) (sm : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) {G : E → E} {D : E → (E →L[ℝ] E)} {K : ℝ} (K0 : 0 ≤ K) (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t • G x)
    (d : ∀ x ∈ C, x ≠ 0 → HasFDerivAt G (D x) x) (b : ∀ x ∈ C, x ≠ 0 → ‖D x‖ ≤ K) {x x' : E} (hx : x ∈ C) (hx' : x' ∈ C) : ‖G x - G x'‖ ≤ K * ‖x - x'‖ := by
  have seg : ∀ x ∈ C, ∀ x' ∈ C, (0 : E) ∉ segment ℝ x' x → ‖G x - G x'‖ ≤ K * ‖x - x'‖ := fun x hx x' hx' h =>
    (convex_segment x' x).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (d z (cv.segment_subset hx' hx hz) fun q => h (q ▸ hz)).hasFDerivWithinAt) (fun z hz => b z (cv.segment_subset hx' hx hz) fun q => h (q ▸ hz)) (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  have G0 : G 0 = 0 := by simpa using hom 0 0 le_rfl
  have one : ∀ x ∈ C, ‖G x‖ ≤ K * ‖x‖ := fun x hx => by
    rcases eq_or_ne x 0 with q | q
    · rw [q, G0]; simp
    · have h : (0 : E) ∉ segment ℝ ((1 / 2 : ℝ) • x) x := by
        rintro ⟨a, b, a0, b0, ab, h⟩
        rw [smul_smul, ← add_smul] at h
        rcases smul_eq_zero.1 h with r | r
        · nlinarith
        · exact q r
      have := seg _ hx _ (sm (1 / 2) (by norm_num) x hx) h
      rw [hom _ _ (by norm_num)] at this
      have e : ∀ z : E, z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z := fun z => by module
      rw [e, e, norm_smul, norm_smul] at this
      norm_num at this ⊢; linarith
  by_cases h : (0 : E) ∈ segment ℝ x' x
  · have := dist_add_dist_of_mem_segment h
    rw [dist_zero_right, dist_zero_left, dist_eq_norm, norm_sub_rev] at this
    calc _ ≤ ‖G x‖ + ‖G x'‖ := norm_sub_le _ _
      _ ≤ K * ‖x‖ + K * ‖x'‖ := add_le_add (one x hx) (one x' hx')
      _ = _ := by rw [← this]; ring
  · exact seg x hx x' hx' h

/-- "go along segments": a map that is K-Lipschitz on each of finitely many closed sets that cover the space is K-Lipschitz -/
theorem lip_glue {ι : Type} [Finite ι] {C : ι → Set E} (cl : ∀ i, IsClosed (C i)) (cov : ∀ x, ∃ i, x ∈ C i) {f : E → E} {K : ℝ} (h : ∀ i, ∀ x ∈ C i, ∀ x' ∈ C i, ‖f x - f x'‖ ≤ K * ‖x - x'‖) (x x' : E) :
    ‖f x - f x'‖ ≤ K * ‖x - x'‖ := by
  have fc : Continuous f := by
    refine LocallyFinite.continuous (locallyFinite_of_finite C) (eq_univ_of_forall fun x => mem_iUnion.2 (cov x)) cl fun i => ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun a ha b hb => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact (h i a ha b hb).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
  let p : ℝ → E := fun s => x' + s • (x - x')
  have pc : Continuous p := by fun_prop
  let G : Set ℝ := {s | ‖f (p s) - f x'‖ ≤ K * (s * ‖x - x'‖)}
  have Gc : IsClosed (G ∩ Icc 0 1) := (isClosed_le ((fc.comp pc).sub continuous_const).norm (by fun_prop)).inter isClosed_Icc
  have G0 : (0 : ℝ) ∈ G := by simp [G, p]
  have := Gc.Icc_subset_of_forall_exists_gt G0 fun s ⟨hs, hs'⟩ y hy => by
    -- near s only cells that contain p(s)
    have nb : ∀ᶠ r in 𝓝 s, ∀ i, p r ∈ C i → p s ∈ C i := eventually_all.2 fun i => by
      by_cases q : p s ∈ C i
      · exact Eventually.of_forall fun _ _ => q
      · filter_upwards [((cl i).preimage pc).isOpen_compl.mem_nhds q] with r hr hr'
        exact absurd hr' hr
    obtain ⟨r, hr, hr'⟩ := ((nb.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (show s < y from hy))).exists
    obtain ⟨i, hi⟩ := cov (p r)
    refine ⟨r, ?_, hr'⟩
    have e1 := h i _ hi _ (hr i hi)
    have e2 : p r - p s = (r - s) • (x - x') := by simp only [p]; module
    rw [e2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr'.1.le)] at e1
    have hs1 : ‖f (p s) - f x'‖ ≤ K * (s * ‖x - x'‖) := hs
    show ‖f (p r) - f x'‖ ≤ K * (r * ‖x - x'‖)
    calc ‖f (p r) - f x'‖ = ‖(f (p r) - f (p s)) + (f (p s) - f x')‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * ((r - s) * ‖x - x'‖) + K * (s * ‖x - x'‖) := add_le_add e1 hs1
      _ = _ := by ring
  have h1 : ‖f (p 1) - f x'‖ ≤ K * (1 * ‖x - x'‖) := this (right_mem_Icc.2 zero_le_one)
  have e : p 1 = x := by simp [p]
  rwa [e, one_mul] at h1

/-! ### Finitely generated cones are closed -/
theorem cone_closed [FiniteDimensional ℝ E] {v : W → E} {s : Set W} (pt : ∀ x ∈ cone v s, -x ∈ cone v s → x = 0) (ne : ∀ w ∈ s, v w ≠ 0) : IsClosed (cone v s) := by
  classical
  let T : (W → ℝ) → E := fun c => ∑ w, c w • v w
  have Tc : Continuous T := continuous_finsetSum _ fun w _ => (continuous_apply w).smul continuous_const
  have Ts : ∀ (t : ℝ) c, T (t • c) = t • T c := fun t c => by simp only [T, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  have cb : ∀ R : ℝ, IsCompact {c : W → ℝ | (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ ∑ w, c w ≤ R} := fun R => by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := (0 : W → ℝ)) (r := |R|)).subset fun c hc => ?_)
    · have h1 : IsClosed {c : W → ℝ | ∀ w, 0 ≤ c w} := by rw [ofPred_forall]; exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
      have h2 : IsClosed {c : W → ℝ | ∀ w, w ∉ s → c w = 0} := by
        rw [ofPred_forall]; refine isClosed_iInter fun w => ?_
        rw [ofPred_forall]; exact isClosed_iInter fun _ => isClosed_eq (continuous_apply w) continuous_const
      exact h1.inter (h2.inter (isClosed_le (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const))
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro w
      rw [Real.norm_of_nonneg (hc.1 w)]
      exact ((Finset.single_le_sum (fun w _ => hc.1 w) (Finset.mem_univ w)).trans hc.2.2).trans (le_abs_self R)
  have nz : ∀ c : W → ℝ, (∀ w, 0 ≤ c w) → (∀ w, w ∉ s → c w = 0) → T c = 0 → c = 0 := fun c c0 c1 h => by
    funext w0
    by_contra q
    have p : 0 < c w0 := lt_of_le_of_ne (c0 w0) fun r => q r.symm
    have hw : w0 ∈ s := by by_contra r; exact q (c1 w0 r)
    have e : -(c w0 • v w0) = ∑ w, (Function.update c w0 0) w • v w := by
      have := Finset.add_sum_erase Finset.univ (fun w => c w • v w) (Finset.mem_univ w0)
      have e2 : ∑ w, (Function.update c w0 0) w • v w = ∑ w ∈ Finset.univ.erase w0, c w • v w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
        simp only [Function.update_self, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      rw [e2, neg_eq_iff_add_eq_zero, this]; exact h
    have := pt _ (cone_smul (cone_gen hw) p.le) ⟨_, fun w => ?_, fun w h' => ?_, e⟩
    · exact ne w0 hw ((smul_eq_zero.1 this).resolve_left p.ne')
    · by_cases r : w = w0
      · rw [r, Function.update_self]
      · rw [Function.update_of_ne r]; exact c0 w
    · by_cases r : w = w0
      · rw [r, Function.update_self]
      · rw [Function.update_of_ne r]; exact c1 w h'
  obtain ⟨m, m0, hm⟩ := ((cb 1).inter_right (isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) (continuous_const (y := (1 : ℝ))))).exists_forall_le' (f := fun c => ‖T c‖) Tc.norm.continuousOn (a := 0) fun c hc => norm_pos_iff.2 fun q => by
    have h0 := nz c hc.1.1 hc.1.2.1 q
    have h1' : ∑ w, c w = 1 := hc.2
    rw [h0] at h1'; simp at h1'
  have big : ∀ c : W → ℝ, (∀ w, 0 ≤ c w) → (∀ w, w ∉ s → c w = 0) → m * ∑ w, c w ≤ ‖T c‖ := fun c c0 c1 => by
    rcases (Finset.sum_nonneg fun w _ => c0 w : 0 ≤ ∑ w, c w).eq_or_lt with q | q
    · rw [← q, mul_zero]; exact norm_nonneg _
    · have e1 : ∑ w, ((∑ w, c w)⁻¹ • c) w = 1 := by simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, inv_mul_cancel₀ q.ne']
      have := hm ((∑ w, c w)⁻¹ • c) ⟨⟨fun w => mul_nonneg (inv_pos.2 q).le (c0 w), fun w h => by simp [c1 w h], e1.le⟩, e1⟩
      simp only [Ts] at this
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 q).le, ← div_eq_inv_mul, le_div_iff₀ q] at this
      exact this
  refine isClosed_of_closure_subset fun x hx => ?_
  have Q := (cb ((‖x‖ + 1) / m)).image Tc
  have sub : cone v s ∩ ball x 1 ⊆ T '' {c : W → ℝ | (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ ∑ w, c w ≤ (‖x‖ + 1) / m} := by
    rintro _ ⟨⟨c, c0, c1, rfl⟩, hb⟩
    refine ⟨c, ⟨c0, c1, ?_⟩, rfl⟩
    rw [le_div_iff₀' m0]
    refine (big c c0 c1).trans ?_
    have h1 : ‖T c - x‖ < 1 := by rw [← dist_eq_norm]; exact hb
    have h2 := norm_add_le (T c - x) x
    rw [sub_add_cancel] at h2; linarith
  have hx' : x ∈ closure (cone v s ∩ ball x 1) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨z, hz, hz'⟩ := hx _ (inter_mem ht (ball_mem_nhds x one_pos))
    exact ⟨z, hz.1, hz', hz.2⟩
  obtain ⟨c, hc, e⟩ := Q.isClosed.closure_subset_iff.2 sub hx'
  exact ⟨c, hc.1, hc.2.1, e.symm⟩

section motion

variable [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]

theorem inv_eq (e : E ≃L[ℝ] E) : Ring.inverse (e : E →L[ℝ] E) = (e.symm : E →L[ℝ] E) := by
  have u : IsUnit (e : E →L[ℝ] E) := ⟨⟨e, e.symm, by ext x; simp, by ext x; simp⟩, rfl⟩
  ext x
  have := inv_l u (e.symm x)
  simpa using this

/-- the maps Υ_y⁻¹ have one Lipschitz constant -/
theorem motion_low {Υ : S → E ≃ₜ E} (h : IsMotion Υ) : ∃ n : ℝ, 0 < n ∧ ∀ y x x', n * ‖x - x'‖ ≤ ‖Υ y x - Υ y x'‖ := by
  obtain ⟨D, d1, d2⟩ := h.df
  have nz : ∀ x : sphere (0 : E) 1, x.1 ≠ 0 := fun x q => by have := mem_sphere_zero_iff_norm.1 x.2; rw [q, norm_zero] at this; exact zero_ne_one this
  have c1 : Continuous fun z : S × sphere (0 : E) 1 => (D z.1 z.2.1 : E →L[ℝ] E) := d2.comp_continuous (f := fun z : S × sphere (0 : E) 1 => (z.1, z.2.1)) (by fun_prop) fun z => nz z.2
  have c2 := inv_ct c1 fun z => ⟨⟨D z.1 z.2.1, (D z.1 z.2.1).symm, by ext x; simp, by ext x; simp⟩, rfl⟩
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S × sphere (0 : E) 1)).exists_bound_of_continuousOn c2.continuousOn
  have M0 : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hs : ∀ y (t : ℝ) x, 0 ≤ t → (Υ y).symm (t • x) = t • (Υ y).symm x := fun y t x ht => by
    apply (Υ y).injective; rw [h.hom y t _ ht, (Υ y).apply_symm_apply, (Υ y).apply_symm_apply]
  have z0 : ∀ y, Υ y 0 = 0 := fun y => by simpa using h.hom y 0 0 le_rfl
  have nz' : ∀ y x, x ≠ 0 → (Υ y).symm x ≠ 0 := fun y x hx q => hx (by rw [← (Υ y).apply_symm_apply x, q, z0])
  refine ⟨(max M 1)⁻¹, inv_pos.2 M0, fun y x x' => ?_⟩
  have := lip_of (G := (Υ y).symm) (D := fun z => ((D y ((Υ y).symm z)).symm : E →L[ℝ] E)) M0.le (hs y) (fun z hz => ?_) (fun z hz => ?_) (Υ y x) (Υ y x')
  · rw [(Υ y).symm_apply_apply, (Υ y).symm_apply_apply] at this
    rw [← div_eq_inv_mul, div_le_iff₀' M0]; exact this
  · exact (d1 y _ (nz' y z hz)).of_local_left_inverse (Υ y).symm.continuous.continuousAt (Eventually.of_forall fun w => (Υ y).apply_symm_apply w)
  · set x := (Υ y).symm z
    have hx : x ≠ 0 := nz' y z hz
    have n0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have e := der_ray (D := fun x => (D y x : E →L[ℝ] E)) (h.hom y) (d1 y) (inv_pos.2 n0) hx
    have s1 : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.2 n0).le, inv_mul_cancel₀ n0.ne']
    have b := hM (y, ⟨_, s1⟩) (mem_univ _)
    show ‖((D y x).symm : E →L[ℝ] E)‖ ≤ _
    rw [← inv_eq, ← e]
    exact b.trans (le_max_left _ _)

/-- one modulus of continuity for all DΥ_y between two spheres -/
theorem modulus {D : S → E → (E →L[ℝ] E)} (d2 : ContinuousOn (fun z : S × E => D z.1 z.2) {z | z.2 ≠ 0}) {a b : ℝ} (a0 : 0 < a) {η : ℝ} (η0 : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y x x', a ≤ ‖x‖ → ‖x‖ ≤ b → a ≤ ‖x'‖ → ‖x'‖ ≤ b → ‖x - x'‖ ≤ δ → ‖D y x - D y x'‖ ≤ η := by
  let A : Set E := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}
  have Ac : IsCompact A := Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    ((isBounded_closedBall (x := (0 : E)) (r := b)).subset fun x hx => by rw [mem_closedBall_zero_iff]; exact hx.2)
  have : CompactSpace A := isCompact_iff_compactSpace.1 Ac
  have nz : ∀ x : A, x.1 ≠ 0 := fun x q => by have := x.2.1; rw [q, norm_zero] at this; linarith
  have c1 : Continuous fun z : S × A × A => D z.1 z.2.1.1 := d2.comp_continuous (f := fun z : S × A × A => (z.1, z.2.1.1)) (by fun_prop) fun z => nz _
  have c2 : Continuous fun z : S × A × A => D z.1 z.2.2.1 := d2.comp_continuous (f := fun z : S × A × A => (z.1, z.2.2.1)) (by fun_prop) fun z => nz _
  have K : IsCompact {z : S × A × A | η ≤ ‖D z.1 z.2.1.1 - D z.1 z.2.2.1‖} := (isClosed_le continuous_const (c1.sub c2).norm).isCompact
  obtain ⟨δ, δ0, h⟩ := K.exists_forall_le' (f := fun z => ‖z.2.1.1 - z.2.2.1‖) (by refine Continuous.continuousOn ?_; fun_prop) (a := 0) fun z hz => norm_pos_iff.2 fun q => by
    have hz' : η ≤ ‖D z.1 z.2.1.1 - D z.1 z.2.2.1‖ := hz
    rw [sub_eq_zero.1 q, sub_self, norm_zero] at hz'; linarith
  refine ⟨δ / 2, by positivity, fun y x x' h1 h2 h3 h4 h5 => ?_⟩
  by_contra q; push Not at q
  have := h (y, ⟨x, h1, h2⟩, ⟨x', h3, h4⟩) q.le
  simp only at this; linarith

/-- Euler: DG(x)x = G(x) -/
theorem euler {G : E → E} {D : E →L[ℝ] E} {x : E} (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t • G x) (d : HasFDerivAt G D x) : D x = G x := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have d' : HasFDerivAt G D ((1 : ℝ) • x) := by rwa [one_smul]
  have h2 := d'.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => t • G x) (G x) 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const (G x)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ))] with t ht
  exact hom t x (le_of_lt ht)

/-- ONE SMALL SIMPLICIAL CONE: the linear map A with the values of G at the generators is near the derivative of G on the cone -/
theorem cell {G : E → E} {D : E → (E →L[ℝ] E)} (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t • G x) (d : ∀ x, x ≠ 0 → HasFDerivAt G (D x) x) {a b η δ ϑ μ : ℝ} (a0 : 0 < a) (η0 : 0 ≤ η) (ϑ0 : 0 < ϑ)
    (md : ∀ x x', a ≤ ‖x‖ → ‖x‖ ≤ b → a ≤ ‖x'‖ → ‖x'‖ ≤ b → ‖x - x'‖ ≤ δ → ‖D x - D x'‖ ≤ η) {k : ℕ} {v : Fin (k + 1) → E} (h1 : ∀ x ∈ convexHull ℝ (range v), a ≤ ‖x‖) (h2 : ∀ i, ‖v i‖ ≤ b)
    (dm : ∀ i j, ‖v i - v j‖ ≤ μ) (μδ : μ ≤ δ) (co : ∀ x, ∃ α : Fin (k + 1) → ℝ, x = α 0 • v 0 + ∑ i : Fin k, α i.succ • (v i.succ - v 0) ∧ |α 0| ≤ ‖x‖ / ϑ ∧ ∀ i : Fin k, |α i.succ| ≤ ‖x‖ / (ϑ * μ))
    {A : E →L[ℝ] E} (hA : ∀ i, A (v i) = G (v i)) {c : Fin (k + 1) → ℝ} (c0 : ∀ i, 0 ≤ c i) (hz : ∑ i, c i • v i ≠ 0) : ‖D (∑ i, c i • v i) - A‖ ≤ η * (1 + k / ϑ) := by
  have μ0 : 0 ≤ μ := (norm_nonneg _).trans (dm 0 0)
  have vm : ∀ i, v i ∈ convexHull ℝ (range v) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have up : ∀ x ∈ convexHull ℝ (range v), ‖x‖ ≤ b := fun x hx => by
    have := convexHull_min (s := range v) (t := closedBall 0 b) (by rintro _ ⟨i, rfl⟩; rw [mem_closedBall_zero_iff]; exact h2 i) (convex_closedBall _ _) hx
    rwa [mem_closedBall_zero_iff] at this
  have nr : ∀ x ∈ convexHull ℝ (range v), ‖x - v 0‖ ≤ μ := fun x hx => by
    have := convexHull_min (s := range v) (t := closedBall (v 0) μ) (by rintro _ ⟨i, rfl⟩; rw [mem_closedBall, dist_eq_norm]; exact dm i 0) (convex_closedBall _ _) hx
    rwa [mem_closedBall, dist_eq_norm] at this
  have nz : ∀ x ∈ convexHull ℝ (range v), x ≠ 0 := fun x hx q => by have := h1 x hx; rw [q, norm_zero] at this; linarith
  have clo : ∀ x ∈ convexHull ℝ (range v), ‖D x - D (v 0)‖ ≤ η := fun x hx => md x (v 0) (h1 x hx) (up x hx) (h1 _ (vm 0)) (h2 0) ((nr x hx).trans μδ)
  have e0 : (A - D (v 0)) (v 0) = 0 := by rw [_root_.sub_apply, hA, euler hom (d _ (nz _ (vm 0))), sub_self]
  have ei : ∀ i, ‖(A - D (v 0)) (v i - v 0)‖ ≤ η * μ := fun i => by
    have := (convex_convexHull ℝ (range v)).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G) (f' := D) (φ := D (v 0)) (fun x hx => (d x (nz x hx)).hasFDerivWithinAt) clo (vm 0) (vm i)
    rw [_root_.sub_apply, map_sub A, hA, hA]
    exact this.trans (mul_le_mul_of_nonneg_left (dm i 0) η0)
  have op : ‖A - D (v 0)‖ ≤ η * (k / ϑ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    obtain ⟨α, e, -, α1⟩ := co x
    have e' : (A - D (v 0)) x = ∑ i : Fin k, α i.succ • (A - D (v 0)) (v i.succ - v 0) := by
      conv_lhs => rw [e]
      rw [map_add, map_smul, e0, smul_zero, zero_add, map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [e']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (b := ∑ _i : Fin k, η * ‖x‖ / ϑ) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (α1 i) (ei i.succ) (norm_nonneg _) (by positivity)).trans ?_
      rcases μ0.eq_or_lt with q | q
      · rw [← q]; simp only [mul_zero]; positivity
      · refine le_of_eq ?_; field_simp
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; refine le_of_eq ?_; ring
  -- the point on the simplex
  have σ0 : 0 < ∑ i, c i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => c0 i) fun q => hz (Finset.sum_eq_zero fun i _ => by
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => c0 i).1 q.symm i (Finset.mem_univ i), zero_smul])
  have hm : (∑ i, c i)⁻¹ • ∑ i, c i • v i ∈ convexHull ℝ (range v) := by
    have := (convex_convexHull ℝ (range v)).sum_mem (t := Finset.univ) (w := fun i => (∑ i, c i)⁻¹ * c i) (z := v) (fun i _ => mul_nonneg (inv_pos.2 σ0).le (c0 i)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ σ0.ne']) fun i _ => vm i
    rw [Finset.smul_sum]; simpa only [smul_smul] using this
  rw [← der_ray hom d (inv_pos.2 σ0) hz]
  calc _ = ‖(D ((∑ i, c i)⁻¹ • ∑ i, c i • v i) - D (v 0)) - (A - D (v 0))‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (clo _ hm) op)
    _ = _ := by ring

/-- a SMALL SIMPLICIAL CONE for the numbers a, ϑ, μ0: k + 1 independent generators v_0, ..., v_k; their simplex has a distance of at least 1/a from 0 and the diameter μ ≤ μ0; and each x is
α_0 v_0 + ∑_{i>0} α_i (v_i - v_0) with |α_0| ≤ |x|/ϑ and |α_i| ≤ |x|/(ϑμ) -/
def Small (k : ℕ) (a ϑ μ0 : ℝ) (v : W → E) (s : Set W) : Prop :=
  ∃ e : Fin (k + 1) → W, Function.Injective e ∧ range e = s ∧ LinearIndependent ℝ (fun i => v (e i)) ∧ (∀ x ∈ convexHull ℝ (range fun i => v (e i)), 1 / a ≤ ‖x‖) ∧
    diam (convexHull ℝ (range fun i => v (e i))) ≤ μ0 ∧
    ∀ x : E, ∃ α : Fin (k + 1) → ℝ, x = α 0 • v (e 0) + ∑ i : Fin k, α i.succ • (v (e i.succ) - v (e 0)) ∧ |α 0| ≤ ‖x‖ / ϑ ∧
      ∀ i : Fin k, |α i.succ| ≤ ‖x‖ / (ϑ * diam (convexHull ℝ (range fun i => v (e i))))

/--
SOURCE. Let Υ_y be as in the step on motions, a ≥ 1, ϑ > 0. There is μ_0 > 0 with the following property. Let Δ_y, y ∈ S, be complete fans with one table
and with continuous generators of length in [1/a, a]. Let Υ_y be linear on some of the cones of dimension 4, and let each other cone of dimension 4 be simplicial,
with generators v_1, ..., v_4 whose simplex has a distance of at least 1/a from 0 and a diameter μ ≤ μ_0. Suppose that each vector x is α_1 v_1 + ∑_{i>1} α_i (v_i - v_1)
with |α_1| ≤ |x|/ϑ and |α_i| ≤ |x|/(ϑμ). Then the map that is linear on each cone and equal to Υ_y at the generators is a homeomorphism g_y of R⁴. So the images of
the cones form a complete fan with the same table.
HAND PROOF. The derivatives DΥ_y(x)⁻¹ are bounded on S x S³ by compactness and constant on rays, and Υ_y⁻¹ is homogeneous; so there is one n > 0 with
|Υ_y(x) - Υ_y(x')| ≥ n|x - x'|. For η > 0 there is δ > 0 with |DΥ_y(x) - DΥ_y(x')| ≤ η for all y and all x, x' with length in [1/a,a] and |x - x'| ≤ δ. Take a small simplicial cone
with μ ≤ δ; let A be its linear map and B = DΥ_y(v_1). By Euler's formula Bv_1 = Υ_y(v_1) = Av_1, and the mean value theorem on the simplex gives |(A - B)(v_i - v_1)| ≤ ημ. So
|A - B| ≤ 3η/ϑ, and |A - DΥ_y(x)| ≤ η(1 + 3/ϑ) for x ≠ 0 in the cone. Take η with η(1 + 3/ϑ) = n/2. The linear maps of two cones agree on the common face, so g_y is well defined.
The map f = Υ_y - g_y is n/2-Lipschitz on each cone of dimension 4 (it is 0 on the cones where Υ_y is linear). These cones are closed and cover the space; so f is n/2-Lipschitz on the whole space (go along
a segment). So |g_y(x) - g_y(x')| ≥ (n/2)|x - x'|. For z in R⁴ the map x ↦ Υ_y⁻¹(z + f(x)) is a contraction with the factor 1/2; its fixed point has g_y(x) = z. So g_y is a homeomorphism. (This replaces
the invariance of domain of the paper.) A bijection that is linear on each cone takes faces to faces and intersections to intersections, so the images form a complete fan with the same table.
FIDELITY. E is a Euclidean space of dimension k + 1 (paper: k = 3), S any compact topological space, `IsMotion` the properties listed in the step on motions. A complete fan with the table K is `IsFan`: names w of the
generators, K the sets of the names of the generators of the cones; the table is one set K for all y. Cones need not be simplicial. The last field of `IsFan` (each cone lies in a cone of full dimension) holds for each complete fan;
it is written as a part of the definition, and it is proved again for the images. The generators need not be continuous in y (weaker hypothesis). The choice "linear / small" may depend on y. μ is the diameter of the simplex.
The conclusion lists: g_y is a homeomorphism, linear on each cone, equal to Υ_y at the generators (the map with these two properties is unique), the images of the cones are the cones of the vectors Υ_y(v_w), and these
form a complete fan with the table K. -/
theorem secant {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {Υ : S → E ≃ₜ E} (h : IsMotion Υ) {a ϑ : ℝ} (a1 : 1 ≤ a) (ϑ0 : 0 < ϑ) :
    ∃ μ0 : ℝ, 0 < μ0 ∧ ∀ (W : Type) [Fintype W] (K : Set (Set W)) (v : S → W → E), (∀ y, IsFan (v y) K) → (∀ y w, 1 / a ≤ ‖v y w‖ ∧ ‖v y w‖ ≤ a) →
      (∀ y, ∀ s ∈ K, Submodule.span ℝ (v y '' s) = ⊤ → (∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, Υ y x = M x) ∨ Small k a ϑ μ0 (v y) s) →
      ∀ y, ∃ g : E ≃ₜ E, (∀ s ∈ K, ∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, g x = M x) ∧ (∀ w, {w} ∈ K → g (v y w) = Υ y (v y w)) ∧
        IsFan (fun w => Υ y (v y w)) K ∧ ∀ s ∈ K, g '' cone (v y) s = cone (fun w => Υ y (v y w)) s := by
  classical
  obtain ⟨n, n0, low⟩ := motion_low h
  obtain ⟨D, d1, d2⟩ := h.df
  have p0 : 0 < 1 + (k : ℝ) / ϑ := by positivity
  have a0 : 0 < 1 / a := by positivity
  obtain ⟨δ, δ0, md⟩ := modulus (D := fun y x => (D y x : E →L[ℝ] E)) d2 (b := a) a0 (η := n / 2 / (1 + k / ϑ)) (by positivity)
  refine ⟨δ, δ0, fun W _ K v P len H y => ?_⟩
  let Top : Type := {s : Set W // s ∈ K ∧ Submodule.span ℝ (v y '' s) = ⊤}
  have z0 : Υ y 0 = 0 := by simpa using h.hom y 0 0 le_rfl
  -- the linear map of each cone of full dimension
  have one : ∀ t : Top, ∃ A : E →ₗ[ℝ] E, (∀ w ∈ t.1, A (v y w) = Υ y (v y w)) ∧ ∀ x ∈ cone (v y) t.1, ∀ x' ∈ cone (v y) t.1, ‖(Υ y x - A x) - (Υ y x' - A x')‖ ≤ n / 2 * ‖x - x'‖ := by
    rintro ⟨t, ht, sp⟩
    rcases H y t ht sp with ⟨M, hM⟩ | ⟨e, ie, re, li, q1, q2, q3⟩
    · refine ⟨M, fun w hw => (hM _ (cone_gen hw)).symm, fun x hx x' hx' => ?_⟩
      rw [hM x hx, hM x' hx', sub_self, sub_self, sub_self, norm_zero]; positivity
    · have : Nonempty (Fin (k + 1)) := ⟨0⟩
      let bs := basisOfLinearIndependentOfCardEqFinrank li (by rw [Fintype.card_fin, hk])
      let A : E →ₗ[ℝ] E := bs.constr ℝ fun i => Υ y (v y (e i))
      have hA : ∀ i, A (v y (e i)) = Υ y (v y (e i)) := fun i => by
        have := bs.constr_basis ℝ (fun i => Υ y (v y (e i))) i
        rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this
      refine ⟨A, fun w hw => ?_, fun x hx x' hx' => ?_⟩
      · have hw' : w ∈ range e := by rw [re]; exact hw
        obtain ⟨i, rfl⟩ := hw'; exact hA i
      let A' : E →L[ℝ] E := LinearMap.toContinuousLinearMap A
      have eA : ∀ x, A' x = A x := fun _ => rfl
      have bd : Bornology.IsBounded (convexHull ℝ (range fun i => v y (e i))) := isBounded_convexHull.2 (finite_range _).isBounded
      refine lip_cone (G := fun x => Υ y x - A x) (D := fun x => (D y x : E →L[ℝ] E) - A') cone_cvx (fun t t0 x hx => cone_smul hx t0) (by positivity) (fun t x ht => by simp only [h.hom y t x ht, map_smul, smul_sub])
        (fun x _ hx => (d1 y x hx).sub A'.hasFDerivAt) (fun x hx hx0 => ?_) hx hx'
      -- the point as a sum over the k + 1 generators
      obtain ⟨c, c0, c1, e1⟩ := hx
      have e2 : x = ∑ i, c (e i) • v y (e i) := by
        rw [e1, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun w _ hw => ?_, Finset.sum_image fun i _ j _ q => ie q]
        rw [c1 w fun q => hw ?_, zero_smul]
        have q' : w ∈ range e := by rw [re]; exact q
        obtain ⟨i, rfl⟩ := q'; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [e2] at hx0 ⊢
      refine (cell (h.hom y) (d1 y) (a := 1 / a) (b := a) (δ := δ) (μ := diam (convexHull ℝ (range fun i => v y (e i)))) a0 (by positivity) ϑ0 (md y) (v := fun i => v y (e i)) q1 (fun i => (len y _).2)
        (fun i j => ?_) q2 q3 (A := A') hA (c := fun i => c (e i)) (fun i => c0 _) hx0).trans (le_of_eq ?_)
      · rw [← dist_eq_norm]; exact dist_le_diam_of_mem bd (subset_convexHull ℝ _ ⟨i, rfl⟩) (subset_convexHull ℝ _ ⟨j, rfl⟩)
      · field_simp
  choose A hA hL using one
  have cov : ∀ x, ∃ t : Top, x ∈ cone (v y) t.1 := fun x => by
    obtain ⟨s, hs, hx⟩ := (P y).cover x
    obtain ⟨t, ht, st, sp⟩ := (P y).top s hs
    exact ⟨⟨t, ht, sp⟩, cone_mono st hx⟩
  choose τ hτ using cov
  let g : E → E := fun x => A (τ x) x
  have gA : ∀ (t : Top) x, x ∈ cone (v y) t.1 → g x = A t x := fun t x hx => by
    have : x ∈ cone (v y) ((τ x).1 ∩ t.1) := by rw [← ((P y).inter _ (τ x).2.1 _ t.2.1).2]; exact ⟨hτ x, hx⟩
    exact cone_eq _ _ (fun w hw => by rw [hA _ w hw.1, hA _ w hw.2]) this
  have cl : ∀ t : Top, IsClosed (cone (v y) t.1) := fun t => cone_closed ((P y).pt _ t.2.1) fun w hw => (P y).ne w ((P y).ray _ t.2.1 w hw)
  have L := lip_glue (C := fun t : Top => cone (v y) t.1) cl (fun x => ⟨τ x, hτ x⟩) (f := fun x => Υ y x - g x) (K := n / 2) fun t x hx x' hx' => by
    simp only [gA t x hx, gA t x' hx']; exact hL t x hx x' hx'
  have lo : ∀ x x', n / 2 * ‖x - x'‖ ≤ ‖g x - g x'‖ := fun x x' => by
    have h1 := low y x x'
    have h2 : ‖Υ y x - Υ y x'‖ ≤ ‖g x - g x'‖ + ‖(Υ y x - g x) - (Υ y x' - g x')‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; abel
    have h3 := L x x'
    linarith
  have fc : Continuous fun x => Υ y x - g x := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (n / 2)) fun x x' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact L x x').continuous
  have gc : Continuous g := by
    have := (Υ y).continuous.sub fc
    refine this.congr fun x => ?_
    show Υ y x - (Υ y x - g x) = g x
    abel
  have bij : Function.Bijective g := by
    refine ⟨fun x x' q => ?_, fun z => ?_⟩
    · have := lo x x'
      rw [q, sub_self, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - x')]))
    · have C : ContractingWith (1 / 2) fun x => (Υ y).symm (z + (Υ y x - g x)) := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x x' => by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 := low y ((Υ y).symm (z + (Υ y x - g x))) ((Υ y).symm (z + (Υ y x' - g x')))
        rw [(Υ y).apply_symm_apply, (Υ y).apply_symm_apply, add_sub_add_left_eq_sub] at h1
        have h2 := h1.trans (L x x')
        have h3 : ‖(Υ y).symm (z + (Υ y x - g x)) - (Υ y).symm (z + (Υ y x' - g x'))‖ ≤ 1 / 2 * ‖x - x'‖ := by
          refine le_of_mul_le_mul_left ?_ n0; linarith
        simpa using h3⟩
      refine ⟨ContractingWith.fixedPoint _ C, ?_⟩
      have := C.fixedPoint_isFixedPt
      set x := ContractingWith.fixedPoint _ C
      have q : (Υ y).symm (z + (Υ y x - g x)) = x := this
      have q' := congrArg (Υ y) q
      rw [(Υ y).apply_symm_apply] at q'
      have : z - g x = 0 := by have := sub_eq_zero.2 q'; rw [← this]; abel
      exact (sub_eq_zero.1 this).symm
  have li : LipschitzWith (Real.toNNReal (n / 2)⁻¹) (Equiv.ofBijective g bij).symm := LipschitzWith.of_dist_le_mul fun p q => by
    have := lo ((Equiv.ofBijective g bij).symm p) ((Equiv.ofBijective g bij).symm q)
    rw [Equiv.ofBijective_apply_symm_apply g bij, Equiv.ofBijective_apply_symm_apply g bij] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.2 (half_pos n0)).le, ← div_eq_inv_mul, le_div_iff₀' (half_pos n0)]
    exact this
  let g' : E ≃ₜ E := { toEquiv := Equiv.ofBijective g bij, continuous_toFun := gc, continuous_invFun := li.continuous }
  have eg : ∀ x, g' x = g x := fun _ => rfl
  -- the linear map of each cone of the table
  have lin : ∀ s : Set W, ∃ M : E →ₗ[ℝ] E, s ∈ K → ∀ x ∈ cone (v y) s, g x = M x := fun s => by
    by_cases hs : s ∈ K
    · obtain ⟨t, ht, st, sp⟩ := (P y).top s hs
      exact ⟨A ⟨t, ht, sp⟩, fun _ x hx => gA ⟨t, ht, sp⟩ x (cone_mono st hx)⟩
    · exact ⟨0, fun q => absurd q hs⟩
  choose M hM using lin
  have gen : ∀ w, {w} ∈ K → g (v y w) = Υ y (v y w) := fun w hw => by
    obtain ⟨t, ht, st, sp⟩ := (P y).top _ hw
    rw [gA ⟨t, ht, sp⟩ _ (cone_gen (st rfl)), hA ⟨t, ht, sp⟩ w (st rfl)]
  obtain ⟨F, im⟩ := image_fan (P y) bij M (fun s hs => hM s hs) gen
  exact ⟨g', fun s hs => ⟨M s, hM s hs⟩, gen, F, im⟩

end motion

end PL.M6.Secant
