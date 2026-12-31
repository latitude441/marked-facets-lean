/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CutShape
public import Library.TwoPolygonsJoint.Frames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. For the family K_y of Step 4 (the prism X_y cut near the edges and the vertices of the graph Γ_0 by the forms E_l^r and h_v) there is one
small function ε(y) such that (a) K_y is a d-polytope with the listed vertices and facets, and with a table that does not depend on y; (b) P_v = K_y ∩
{h_v = 0} is a simple D-polytope with the facets given by exactly the forms in I_v; (c) the bodies U_v are d-polytopes, pairwise disjoint, U_v ∩ K_y =
P_v, and the other forms are positive on them; (d) the coefficients of the star σ_v(y) are within ε_v of those of σ_v^0.

Reduction. S is closed and the claims are finitely many first-order conditions. By the step on small functions it is enough to show: there is no
sequence y_k → y* in S with ε_k → 0 along which a claim fails. In all formulas replace κ by λκ with an arbitrary λ ∈ [0, 1].

(d). By the star formula the coefficients differ by ε_k μ_H(y_k), which goes to 0, and by a term of size at most 8κ < ε_v.

At ε = 0 the form E_l^r is 0 on X_y exactly on the edge l, and h_v is 0 exactly at v. In the coordinates z_H ≥ 0 at v the body U_v lies in the simplex
given by the sum of the z_H at most ω, in the scale ε, so it shrinks to v. So the U_v are disjoint for small ε, the other forms are positive on them,
and U_v ∩ K_y = U_v ∩ {h_v = 0} = P_v.

The vertices of K_y. Let q_k be a vertex of K_(y_k) with a fixed set A of tight forms, and let q_k → q*.
(1) q* is on no edge of Γ_0. Then all new forms are positive near q*, so q_k is a vertex of X_(y_k) outside Γ_0, that is some (f_i(y_k), 0). Each such
vertex stays a vertex of K_y with its neighbourhood.
(2) q* is an inner point of an edge l. Only the D forms H_s of l and the cuts E_l^r can be tight. After division by ε_k they are the tight
inequalities at one point of the polyhedron T(ϑ) of Step 4.d, with right sides ϑ^r near [1, 1 + 4κ_0]. T(ϑ) is simple, so at most D < d of them are
tight, and q_k is no vertex.
(3) q* is a vertex v of Γ_0. Only h_v and forms of I_v can be tight. Suppose that a cut E_l^r is tight, l ∋ v. The bound on tight cuts gives that the
coordinates other than z_l are at most β, so h_v ≥ 0 forces z_l ≥ ω - Dβ > β + 1. For another edge at v the coordinate z_l is one of its transverse
coordinates, so none of its cuts is tight. So at most D forms of I_v are tight, by the simplicity of T(ϑ). If no cut is tight, at most D of the
coordinates are 0, because their sum is at least ω > 0. A vertex has at least d = D + 1 tight forms, so h_v and exactly D forms of I_v are tight, and
they are independent.

One combinatorial type. By (3) the count holds at each vertex of the section P_v, for all λ ∈ [0, 1]. Take D forms of I_v. The set of all λ for which
they vanish together at a point of P_v is closed, by compactness of the z-simplex. It is open: such a common face contains a vertex, its D + 1
equations are independent, so the solution moves continuously with λ, and all other inequalities are strict there. So this set is empty or all of [0,
1]. So the tight sets of the vertices of P_v are those at λ = 0, which are those of σ_v^0, and one corner of the simplex survives for each edge at v
outside Γ_0. This is (b).

Conclusion. At each vertex of P_v the tight forms are a basis. So K_y and U_v are near it two orthants on the two sides of h_v = 0. This gives both
dimensions and the facets named by h_v and by I_v. The facets of X_y that avoid Γ_0 survive by (1). This is (a) and (c).

=== STATEMENTS
* shape : for a prism with its data (`Rlz`), closed S, regular coordinates, |w_m| ≤ 1, rational cuts T', and constants with 0 < κ ≤ κ_0 ≤ 1, 1 + 4κ_0
  < a_0 β, 2β < ω and 8κ < ε_v for which the model star is good, there is one small function ε such that for each y a vertex list with all claims (a)
  to (d) exists (`ShapeAt`). This is the statement of the paper. Differences in form: polytopes are pointed cones in R^(D+2), so an extreme ray stands
  for a vertex; (a) to (d) are one theorem; the conditions on β and ω are weaker than the printed ones, because the bound β holds here for the sum of
  the D transverse coordinates. The argument along sequences is formal as follows: the violations of the claims are finitely many closed conditions,
  definable over the real algebraic numbers, on y, ε and a point of norm 1; there is none at ε = 0; compactness gives none near each y; and the step
  on small functions gives one small function. The numbers κη_r are replaced by one variable in an interval with rational ends, so κ and the functions
  w_m need not be definable. No hypothesis is added.
-/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace MarkedFacetsShort.SectionPolytope.Sh

open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PLM3
open PT4.Dm.Prm (moreB raysB)

/-! ## 1. tight sets along a path of simple lists -/
section path

variable {m : ℕ} {I : Type} [Fintype I]

/-- the tight forms and h are independent at each point of the slice -/
def Ind (h : EV m) (p : I → EV m) : Prop :=
  ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ (a : ℝ) (c : I → ℝ), (∀ e, p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e, c e • p e = 0 → a = 0 ∧ ∀ e, c e = 0

theorem ind_li {h : EV m} {p : I → EV m} (S : Ind h p) {V : Finset I} {y : EV m} (y0 : y ≠ 0) (z : Zs h p V y) : LinearIndependent ℝ (fam h p V) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have := S y y0 z.1 z.2.1 (c none) (fun e => if k : e ∈ V then c (some ⟨e, k⟩) else 0) (fun e he => dite_eq_right fun k => he (z.2.2 e k)) (by
    rw [← hc, Fintype.sum_option]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ V) (fun e _ k => by rw [dite_eq_right k, zero_smul]), ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun e _ => by rw [dite_eq_left e.2]; rfl)
  rintro (_ | e)
  · exact this.1
  · have := this.2 e.1; rwa [dite_eq_left e.2] at this

/-- a point where the forms of a set W of m - 2 names are tight has exactly the tight set W -/
theorem tight_eq {h : EV m} {p : I → EV m} (S : Ind h p) {W : Finset I} (cW : W.card + 2 = m) {y : EV m} (y0 : y ≠ 0) (z : Zs h p W y) (e : I) : p e ⬝ᵥ y = 0 ↔ e ∈ W := by
  classical
  refine ⟨fun he => ?_, z.2.2 e⟩
  by_contra k
  have z' : Zs h p (insert e W) y := ⟨z.1, z.2.1, fun e' h' => by
    rcases Finset.mem_insert.1 h' with rfl | h'
    exacts [he, z.2.2 e' h']⟩
  have := (card_zero (ind_li S y0 z') y0 (fam_z.2 ⟨z'.1, z'.2.2⟩)).1
  rw [fam_card, Finset.card_insert_of_notMem k] at this; omega

/-- W is tight at a point of norm 1 of the slice -/
def At (h : EV m) (p : I → EV m) (W : Finset I) : Prop := ∃ y : Metric.sphere (0 : EV m) 1, Zs h p W y.1

theorem vtx_at {h : EV m} {p : I → EV m} (S : Ind h p) {W : Finset I} (cW : W.card + 2 = m) : Vtx h p W ↔ At h p W := by
  constructor
  · rintro ⟨-, y, y0, y1, y2, y3⟩
    have n0 : 0 < ‖y‖ := norm_pos_iff.2 y0
    refine ⟨⟨‖y‖⁻¹ • y, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']⟩, ?_, fun e => ?_, fun e he => ?_⟩
    · show h ⬝ᵥ (‖y‖⁻¹ • y) = 0; rw [dotProduct_smul, y1, smul_zero]
    · show 0 ≤ p e ⬝ᵥ (‖y‖⁻¹ • y); rw [dotProduct_smul]; exact mul_nonneg (inv_pos.2 n0).le (y2 e)
    · show p e ⬝ᵥ (‖y‖⁻¹ • y) = 0; rw [dotProduct_smul, (y3 e).2 he, smul_zero]
  · rintro ⟨y, z⟩
    have y0 : y.1 ≠ 0 := fun k => by have := mem_sphere_zero_iff_norm.1 y.2; rw [k, norm_zero] at this; exact zero_ne_one this
    exact ⟨cW, y.1, y0, z.1, z.2.1, tight_eq S cW y0 z⟩

theorem dot_c {X : Type} [TopologicalSpace X] {f g : X → EV m} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x ⬝ᵥ g x := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

/-- the parameters where the forms of W vanish together form a closed set -/
theorem at_closed {h : EV m} {p : unitInterval → I → EV m} (pc : ∀ e, Continuous fun t => p t e) (W : Finset I) : IsClosed {t | At h (p t) W} := by
  have cl : IsClosed {x : unitInterval × Metric.sphere (0 : EV m) 1 | Zs h (p x.1) W x.2.1} := by
    have cy : Continuous fun x : unitInterval × Metric.sphere (0 : EV m) 1 => x.2.1 := continuous_subtype_val.comp continuous_snd
    have ce : ∀ e, Continuous fun x : unitInterval × Metric.sphere (0 : EV m) 1 => p x.1 e ⬝ᵥ x.2.1 := fun e => dot_c ((pc e).comp continuous_fst) cy
    have e : {x : unitInterval × Metric.sphere (0 : EV m) 1 | Zs h (p x.1) W x.2.1} = {x | h ⬝ᵥ x.2.1 = 0} ∩ ((⋂ e, {x | 0 ≤ p x.1 e ⬝ᵥ x.2.1}) ∩ ⋂ e ∈ W, {x | p x.1 e ⬝ᵥ x.2.1 = 0}) := by
      ext x; simp [Zs]
    rw [e]
    exact (isClosed_eq (dot_c continuous_const cy) continuous_const).inter ((isClosed_iInter fun e => isClosed_le continuous_const (ce e)).inter (isClosed_biInter fun e _ => isClosed_eq (ce e) continuous_const))
  have := isClosedMap_fst_of_compactSpace _ cl
  convert this using 1
  ext t; constructor
  · rintro ⟨y, z⟩; exact ⟨(t, y), z, rfl⟩
  · rintro ⟨⟨t', y⟩, z, rfl⟩; exact ⟨y, z⟩

/-- it is open too: the independent equations have a solution that varies continuously, with all other inequalities strict -/
theorem at_open {h : EV m} {p : unitInterval → I → EV m} (pc : ∀ e, Continuous fun t => p t e) (ind : ∀ t, Ind h (p t)) {W : Finset I} (cW : W.card + 2 = m) : IsOpen {t | At h (p t) W} := by
  classical
  refine isOpen_iff_eventually.2 ?_
  rintro t0 ⟨y0, z⟩
  have n0 : ∀ y : Metric.sphere (0 : EV m) 1, y.1 ≠ 0 := fun y k => by have := mem_sphere_zero_iff_norm.1 y.2; rw [k, norm_zero] at this; exact zero_ne_one this
  have tq := tight_eq (ind t0) cW (n0 y0) z
  have pos : ∀ e, e ∉ W → 0 < p t0 e ⬝ᵥ y0.1 := fun e he => lt_of_le_of_ne (z.2.1 e) fun k => he ((tq e).1 k.symm)
  have line : ∀ y : EV m, h ⬝ᵥ y = 0 → (∀ e ∈ W, p t0 e ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • y0.1 := fun y h1 h2 =>
    (card_zero (ind_li (ind t0) (n0 y0) z) (n0 y0) (fam_z.2 ⟨z.1, z.2.2⟩)).2 (by rw [fam_card]; exact cW) y (fam_z.2 ⟨h1, h2⟩)
  have cy : Continuous fun x : unitInterval × Metric.sphere (0 : EV m) 1 => x.2.1 := continuous_subtype_val.comp continuous_snd
  have ce : ∀ e, Continuous fun x : unitInterval × Metric.sphere (0 : EV m) 1 => p x.1 e ⬝ᵥ x.2.1 := fun e => dot_c ((pc e).comp continuous_fst) cy
  have tube : ∀ᶠ t in 𝓝 t0, ∀ y ∈ (Set.univ : Set (Metric.sphere (0 : EV m) 1)), (h ⬝ᵥ y.1 = 0 ∧ ∀ e ∈ W, p t e ⬝ᵥ y.1 = 0) → (∀ e, e ∉ W → 0 < p t e ⬝ᵥ y.1) ∨ ∀ e, e ∉ W → p t e ⬝ᵥ y.1 < 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases k : h ⬝ᵥ y.1 = 0 ∧ ∀ e ∈ W, p t0 e ⬝ᵥ y.1 = 0
    · obtain ⟨c, hc⟩ := line y.1 k.1 k.2
      have c0 : c ≠ 0 := by rintro rfl; exact n0 y (by rw [hc, zero_smul])
      rcases lt_or_gt_of_ne c0 with c0 | c0
      · have : ∀ᶠ x : unitInterval × Metric.sphere (0 : EV m) 1 in 𝓝 (t0, y), ∀ e, e ∉ W → p x.1 e ⬝ᵥ x.2.1 < 0 := eventually_all.2 fun e => by
          by_cases he : e ∈ W
          · exact Eventually.of_forall fun _ q => absurd he q
          · refine ((ce e).continuousAt.eventually_lt continuousAt_const ?_).mono fun _ q _ => q
            show p t0 e ⬝ᵥ y.1 < 0
            rw [hc, dotProduct_smul]; exact mul_neg_of_neg_of_pos c0 (pos e he)
        exact this.mono fun _ q _ => .inr q
      · have : ∀ᶠ x : unitInterval × Metric.sphere (0 : EV m) 1 in 𝓝 (t0, y), ∀ e, e ∉ W → 0 < p x.1 e ⬝ᵥ x.2.1 := eventually_all.2 fun e => by
          by_cases he : e ∈ W
          · exact Eventually.of_forall fun _ q => absurd he q
          · refine ((ce e).continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).mono fun _ q _ => q
            show 0 < p t0 e ⬝ᵥ y.1
            rw [hc, dotProduct_smul]; exact mul_pos c0 (pos e he)
        exact this.mono fun _ q _ => .inl q
    · by_cases k1 : h ⬝ᵥ y.1 = 0
      · have : ∃ e ∈ W, p t0 e ⬝ᵥ y.1 ≠ 0 := by by_contra q; push Not at q; exact k ⟨k1, q⟩
        obtain ⟨e, he, k2⟩ := this
        exact ((ce e).continuousAt.eventually (isOpen_ne.mem_nhds k2)).mono fun _ q q' => absurd (q'.2 e he) q
      · exact ((dot_c continuous_const cy).continuousAt.eventually (isOpen_ne.mem_nhds k1)).mono fun _ q q' => absurd q'.1 q
  refine tube.mono fun t ht => ?_
  obtain ⟨y, y1, y2⟩ : ∃ y : EV m, y ≠ 0 ∧ ∀ o, fam h (p t) W o ⬝ᵥ y = 0 := by
    let F : EV m →ₗ[ℝ] (Option W → ℝ) := LinearMap.pi fun o => ∑ k, fam h (p t) W o k • LinearMap.proj k
    have : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_fintype_fun_eq_card, fam_card, finrank_fin_fun]; omega)
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 this
    refine ⟨y, y0, fun o => ?_⟩
    have := congrFun (show F y = 0 from hy) o
    simpa [F, dotProduct] using this
  have k0 : 0 < ‖y‖ := norm_pos_iff.2 y1
  obtain ⟨z1, z2⟩ := fam_z.1 y2
  have on : ∀ s : ℝ, |s| = 1 → ∃ y' : Metric.sphere (0 : EV m) 1, y'.1 = (s * ‖y‖⁻¹) • y := fun s hs => ⟨⟨(s * ‖y‖⁻¹) • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (inv_pos.2 k0), inv_mul_cancel₀ k0.ne']⟩, rfl⟩
  have zz : ∀ (s : ℝ), h ⬝ᵥ (s • y) = 0 ∧ ∀ e ∈ W, p t e ⬝ᵥ (s • y) = 0 := fun s => ⟨by rw [dotProduct_smul, z1, smul_zero], fun e he => by rw [dotProduct_smul, z2 e he, smul_zero]⟩
  obtain ⟨y', hy'⟩ := on 1 abs_one
  obtain ⟨y'', hy''⟩ := on (-1) (by rw [abs_neg, abs_one])
  have fin : ∀ u : Metric.sphere (0 : EV m) 1, (h ⬝ᵥ u.1 = 0 ∧ ∀ e ∈ W, p t e ⬝ᵥ u.1 = 0) → (∀ e, e ∉ W → 0 < p t e ⬝ᵥ u.1) → At h (p t) W := fun u a b => ⟨u, a.1, fun e => by
    by_cases he : e ∈ W
    exacts [(a.2 e he).ge, (b e he).le], a.2⟩
  rcases ht y' (Set.mem_univ _) (by rw [hy']; exact zz _) with q | q
  · exact fin y' (by rw [hy']; exact zz _) q
  · refine fin y'' (by rw [hy'']; exact zz _) fun e he => ?_
    have := q e he
    rw [hy', dotProduct_smul, smul_eq_mul] at this
    rw [hy'', dotProduct_smul, smul_eq_mul]; linarith

/-- the vertex tight sets are constant along a path of simple lists, and the list at the end is a star -/
theorem star_path [Nonempty I] (hm : 4 ≤ m) {h : EV m} {p : unitInterval → I → EV m} (pc : ∀ e, Continuous fun t => p t e) (S0 : Star h (p 0)) (pt : ∀ t y, h ⬝ᵥ y = 0 → (∀ e, p t e ⬝ᵥ y = 0) → y = 0) (ind : ∀ t, Ind h (p t)) :
    Star h (p 1) ∧ ∀ W, Vtx h (p 1) W ↔ Vtx h (p 0) W := by
  classical
  have V : ∀ W, Vtx h (p 1) W ↔ Vtx h (p 0) W := fun W => by
    by_cases cW : W.card + 2 = m
    · rw [vtx_at (ind 1) cW, vtx_at (ind 0) cW]
      rcases isClopen_iff.1 ⟨at_closed pc W, at_open pc ind cW⟩ with k | k
      · have a : ∀ t, ¬ At h (p t) W := fun t q => by have : t ∈ {t | At h (p t) W} := q; rw [k] at this; exact this
        exact iff_of_false (a 1) (a 0)
      · have a : ∀ t, At h (p t) W := fun t => by have : t ∈ {t | At h (p t) W} := by rw [k]; trivial
                                                  exact this
        exact iff_of_true (a 1) (a 0)
    · exact iff_of_false (fun q => cW q.1) fun q => cW q.1
  refine ⟨star_of_vtx S0 hm (pt 1) (ind 1) ?_ V, V⟩
  -- the tight forms at a vertex give a point on the other side
  obtain ⟨W, hW, -⟩ := star_vtx S0 hm (Classical.arbitrary I)
  obtain ⟨-, y, y0, y1, y2, y3⟩ := (V W).2 hW
  obtain ⟨w, hw⟩ := dualv (ind_li (ind 1) y0 (V := W) ⟨y1, y2, fun e he => (y3 e).2 he⟩)
  let d : EV m := ∑ e : W, w (some e) - w none
  have d1 : h ⬝ᵥ d = -1 := by
    have a := hw none
    have a' : ∀ j, h ⬝ᵥ w j = if none = j then 1 else 0 := a
    simp [d, dotProduct_sub, dotProduct_sum, a']
  have d2 : ∀ e ∈ W, p 1 e ⬝ᵥ d = 1 := fun e he => by
    have a' : ∀ j, p 1 e ⬝ᵥ w j = if some ⟨e, he⟩ = j then 1 else 0 := hw (some ⟨e, he⟩)
    simp [d, dotProduct_sub, dotProduct_sum, a']
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ e, e ∉ W → 0 < p 1 e ⬝ᵥ (y + s • d) := eventually_all.2 fun e => by
    by_cases he : e ∈ W
    · exact Eventually.of_forall fun _ q => absurd he q
    · have c : Continuous fun s : ℝ => p 1 e ⬝ᵥ (y + s • d) := by simp only [dotProduct_add, dotProduct_smul]; fun_prop
      have p0 : 0 < p 1 e ⬝ᵥ (y + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact lt_of_le_of_ne (y2 e) fun k => he ((y3 e).1 k.symm)
      exact ((c.continuousAt.eventually (lt_mem_nhds p0)).filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨s, hs, s0⟩ := (ev.and self_mem_nhdsWithin).exists
  have s0 : (0 : ℝ) < s := s0
  refine ⟨y + s • d, by rw [dotProduct_add, y1, dotProduct_smul, d1, smul_eq_mul]; linarith, fun e => ?_⟩
  by_cases he : e ∈ W
  · rw [dotProduct_add, (y3 e).2 he, dotProduct_smul, d2 e he, smul_eq_mul]; linarith
  · exact hs e he

end path

/-! ## 2. the list at a vertex of Γ_0: simple for small changes, uniformly -/
section corner

variable {D : ℕ} {μ : Type} [Fintype μ] {q : Fin D → Fin D → Fin (D + 1)} {τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} {a0 β ω c1 : ℝ}

/-- the list σ_v^0 with the vectors Θ taken off from the cuts -/
noncomputable def lst (q : Fin D → Fin D → Fin (D + 1)) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (Θ : Fin D → (Fin 3 ⊕ μ) → EV (D + 2)) : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl m => LSR q τ (.inl m)
  | .inr (a, r) => LSR q τ (.inr (a, r)) - Θ a r

theorem lst_pt (w0 : 0 < ω) (Θ : Fin D → (Fin 3 ⊕ μ) → EV (D + 2)) (y : EV (D + 2)) (h : hw D ω ⬝ᵥ y = 0) (hy : ∀ e, lst q τ Θ e ⬝ᵥ y = 0) : y = 0 := by
  have a : ∀ m : Fin (D + 1), y m.castSucc = 0 := fun m => by have := hy (.inl m); rwa [show lst q τ Θ (.inl m) = LSR q τ (.inl m) from rfl, LSR_inl] at this
  rw [hw_dot, Finset.sum_eq_zero fun m _ => a m, zero_sub, neg_eq_zero, mul_eq_zero] at h
  exact funext (Fin.lastCases (h.resolve_left w0.ne') a)

/-- case (3) at ε = 0: a tight cut of one edge bounds its D coordinates by β, so the last one is > β; then no other edge has a tight cut, and the tight forms are independent -/
theorem lim_ind (Q : QP q) (a00 : 0 < a0) (lo : ∀ a r i, a0 ≤ τ a r i) (b0 : 0 < β) (hβ : 1 + c1 < a0 * β) (om : 2 * β < ω) (sT : ∀ a b, (∀ r, 1 ≤ b r ∧ b r ≤ 1 + c1) → Simp (τ a) b)
    {Θ : Fin D → (Fin 3 ⊕ μ) → EV (D + 2)} (h0 : ∀ a r (m : Fin (D + 1)), Θ a r m.castSucc = 0) (h1 : ∀ a r, 0 ≤ Θ a r (Fin.last (D + 1)) ∧ Θ a r (Fin.last (D + 1)) ≤ c1) : Ind (hw D ω) (lst q τ Θ) := by
  classical
  intro z z0 hz hp a c hc rel
  have w0 : 0 < ω := by linarith
  set x := z (Fin.last (D + 1)) with hx
  have zn : ∀ m : Fin (D + 1), 0 ≤ z m.castSucc := fun m => by have := hp (.inl m); rwa [show lst q τ Θ (.inl m) = LSR q τ (.inl m) from rfl, LSR_inl] at this
  rw [hw_dot, sub_eq_zero] at hz
  have x0 : 0 < x := by
    have a1 : 0 ≤ ω * x := by rw [← hz]; exact Finset.sum_nonneg fun m _ => zn m
    rcases (nonneg_of_mul_nonneg_right a1 w0).eq_or_lt with k | k
    · exfalso; apply z0
      have a2 : ∑ m : Fin (D + 1), z m.castSucc = 0 := by rw [hz, ← hx, ← k, mul_zero]
      have a3 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => zn m).1 a2
      exact funext (Fin.lastCases k.symm fun m => a3 m (Finset.mem_univ m))
    · exact k
  have val : ∀ b r, lst q τ Θ (.inr (b, r)) ⬝ᵥ z = ∑ i, τ b r i * z (q b i).castSucc - (1 + Θ b r (Fin.last (D + 1))) * x := fun b r => by
    show (LSR q τ (.inr (b, r)) - Θ b r) ⬝ᵥ z = _
    have : Θ b r ⬝ᵥ z = Θ b r (Fin.last (D + 1)) * x := by
      rw [dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun m _ => by rw [h0, zero_mul], zero_add]
    rw [sub_dotProduct, LSR_inr, this]; ring
  have cm : ∀ m : Fin (D + 1), z m.castSucc ≠ 0 → c (.inl m) = 0 := fun m k => hc _ (by rw [show lst q τ Θ (.inl m) = LSR q τ (.inl m) from rfl, LSR_inl]; exact k)
  -- the relation, coordinate by coordinate
  have co : ∀ j : Fin (D + 1), a + c (.inl j) + ∑ b, ∑ r, c (.inr (b, r)) * ∑ i, τ b r i * (if q b i = j then 1 else 0) = 0 := fun j => by
    have := congrFun rel j.castSucc
    rw [Pi.add_apply, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw_c, mul_one] at this
    refine Eq.trans ?_ this
    rw [add_assoc]
    congr 2
    · rw [Finset.sum_eq_single j]
      · show c (.inl j) = c (.inl j) * (Pi.single j.castSucc (1 : ℝ) : EV (D + 2)) j.castSucc; rw [Pi.single_eq_same, mul_one]
      · intro b _ hb
        show c (.inl b) * (Pi.single b.castSucc (1 : ℝ) : EV (D + 2)) j.castSucc = 0
        rw [Pi.single_eq_of_ne (fun k => hb (Fin.castSucc_injective _ k).symm), mul_zero]
      · simp
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
      congr 1
      show _ = (LSR q τ (.inr (b, r)) - Θ b r) j.castSucc
      rw [Pi.sub_apply, h0, sub_zero]
      simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.single_apply]; congr 1
      by_cases k : q b i = j
      · rw [ite_eq_left k, ite_eq_left (by rw [k])]
      · rw [ite_eq_right k, ite_eq_right fun k' => k (Fin.castSucc_injective _ k').symm]
  by_cases hE : ∃ b r, c (.inr (b, r)) ≠ 0
  · obtain ⟨b, r, hb⟩ := hE
    have t0 : lst q τ Θ (.inr (b, r)) ⬝ᵥ z = 0 := by by_contra k; exact hb (hc _ k)
    rw [val, sub_eq_zero] at t0
    -- the D coordinates of the edge b
    have s1 : ∑ i, z (q b i).castSucc < β * x := by
      have a1 : a0 * ∑ i, z (q b i).castSucc ≤ (1 + Θ b r (Fin.last (D + 1))) * x := by
        rw [← t0, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lo b r i) (zn _)
      have a2 : (1 + Θ b r (Fin.last (D + 1))) * x < a0 * β * x := mul_lt_mul_of_pos_right (by linarith [(h1 b r).2]) x0
      have a3 : a0 * ∑ i, z (q b i).castSucc < a0 * (β * x) := by rw [← mul_assoc]; linarith
      exact lt_of_mul_lt_mul_left a3 a00.le
    have s2 : β * x < z b.castSucc.castSucc := by
      rw [Q.split b fun m => z m.castSucc] at hz
      have := mul_lt_mul_of_pos_right om x0
      linarith
    have ob : ∀ b' r', b' ≠ b → c (.inr (b', r')) = 0 := fun b' r' k => hc _ (by
      obtain ⟨i, hi⟩ := Q.other k
      rw [val]
      have a1 : a0 * z b.castSucc.castSucc ≤ ∑ i, τ b' r' i * z (q b' i).castSucc := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => τ b' r' i * z (q b' i).castSucc) (fun i _ => mul_nonneg (a00.le.trans (lo b' r' i)) (zn _)) (Finset.mem_univ i))
        show _ ≤ τ b' r' i * z (q b' i).castSucc
        rw [hi]; exact mul_le_mul_of_nonneg_right (lo b' r' i) (zn _)
      have a2 := mul_lt_mul_of_pos_left s2 a00
      have a3 : (1 + Θ b' r' (Fin.last (D + 1))) * x < a0 * β * x := mul_lt_mul_of_pos_right (by linarith [(h1 b' r').2]) x0
      have : 0 < ∑ i, τ b' r' i * z (q b' i).castSucc - (1 + Θ b' r' (Fin.last (D + 1))) * x := by rw [mul_assoc] at a3; linarith
      exact this.ne')
    have co' : ∀ j : Fin (D + 1), a + c (.inl j) + ∑ r, c (.inr (b, r)) * ∑ i, τ b r i * (if q b i = j then 1 else 0) = 0 := fun j => by
      refine Eq.trans ?_ (co j); congr 1
      exact (Finset.sum_eq_single (s := Finset.univ) (f := fun b' => ∑ r, c (.inr (b', r)) * ∑ i, τ b' r i * (if q b' i = j then (1 : ℝ) else 0)) b
        (fun b' _ k => Finset.sum_eq_zero fun r _ => by rw [ob b' r k, zero_mul]) fun k => absurd (Finset.mem_univ b) k).symm
    have cb : c (.inl b.castSucc) = 0 := cm _ ((mul_pos b0 x0).trans s2).ne'
    have az : a = 0 := by
      have := co' b.castSucc
      rw [cb, add_zero, Finset.sum_eq_zero fun r _ => ?_, add_zero] at this
      · exact this
      · rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (Q.ne b i), mul_zero], mul_zero]
    have key := sT b (fun r => 1 + Θ b r (Fin.last (D + 1))) (fun r => ⟨by linarith [(h1 b r).1], by linarith [(h1 b r).2]⟩) (fun i => z (q b i).castSucc / x) (fun i => div_nonneg (zn _) x0.le) (fun r => by
        have := hp (.inr (b, r)); rw [val, sub_nonneg] at this
        simp only [← mul_div_assoc]; rw [← Finset.sum_div, le_div_iff₀ x0]; exact this)
      (fun i => c (.inl (q b i))) (fun r => c (.inr (b, r))) (fun i k => cm _ fun k' => k (by rw [k', zero_div])) (fun r k => hc _ fun k' => k (by
        rw [val, sub_eq_zero] at k'
        simp only [← mul_div_assoc]; rw [← Finset.sum_div, k', mul_div_cancel_right₀ _ x0.ne'])) (fun i => by
        have := co' (q b i)
        rw [az, zero_add] at this
        refine Eq.trans ?_ this; congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single i (fun i' _ k => by rw [ite_eq_right fun k' => k (Q.inj b k'), mul_zero]) (by simp), ite_eq_left rfl, mul_one])
    refine ⟨az, ?_⟩
    rintro (m | ⟨b', r'⟩)
    · rcases Q.cases b m with rfl | ⟨i, rfl⟩
      exacts [cb, key.1 i]
    · by_cases k : b' = b
      · subst k; exact key.2 r'
      · exact ob b' r' k
  · push Not at hE
    have az : a = 0 := by
      have := congrFun rel (Fin.last (D + 1))
      rw [Pi.add_apply, Finset.sum_apply, Fintype.sum_sum_type, Finset.sum_eq_zero fun m _ => ?_, Finset.sum_eq_zero fun e _ => ?_] at this
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw_l, add_zero] at this
        have : a * ω = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right w0.ne'
      · obtain ⟨b, r⟩ := e; rw [hE b r, zero_smul]; rfl
      · show c (.inl m) * (Pi.single m.castSucc (1 : ℝ) : EV (D + 2)) (Fin.last (D + 1)) = 0
        rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne', mul_zero]
    refine ⟨az, ?_⟩
    rintro (m | ⟨b, r⟩)
    · have := co m
      rw [az, zero_add, Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by rw [hE b r, zero_mul], add_zero] at this
      exact this
    · exact hE b r

/-- the changes, a point of the slice and a relation -/
abbrev XX (D : ℕ) (μ : Type) : Type := (Fin D → (Fin 3 ⊕ μ) → EV (D + 2)) × EV (D + 2) × (ℝ × (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → ℝ))

/-- the same for small changes of the coefficients, uniformly in all data: the violations form a compact set, and none is at 0 -/
theorem near_ind (Q : QP q) (a00 : 0 < a0) (lo : ∀ a r i, a0 ≤ τ a r i) (b0 : 0 < β) (hβ : 1 + c1 < a0 * β) (om : 2 * β < ω) (sT : ∀ a b, (∀ r, 1 ≤ b r ∧ b r ≤ 1 + c1) → Simp (τ a) b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Θ : Fin D → (Fin 3 ⊕ μ) → EV (D + 2), (∀ a r (m : Fin (D + 1)), |Θ a r m.castSucc| ≤ δ) → (∀ a r, 0 ≤ Θ a r (Fin.last (D + 1)) ∧ Θ a r (Fin.last (D + 1)) ≤ c1) → Ind (hw D ω) (lst q τ Θ) := by
  classical
  let J := Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)
  let K : Set (XX D μ) := {x | (∀ a r (m : Fin (D + 1)), |x.1 a r m.castSucc| ≤ 1) ∧ (∀ a r, 0 ≤ x.1 a r (Fin.last (D + 1)) ∧ x.1 a r (Fin.last (D + 1)) ≤ c1) ∧ ‖x.2.1‖ = 1 ∧ ‖x.2.2‖ = 1 ∧ hw D ω ⬝ᵥ x.2.1 = 0 ∧ (∀ e, 0 ≤ lst q τ x.1 e ⬝ᵥ x.2.1) ∧
    (∀ e, x.2.2.2 e * (lst q τ x.1 e ⬝ᵥ x.2.1) = 0) ∧ x.2.2.1 • hw D ω + ∑ e, x.2.2.2 e • lst q τ x.1 e = 0}
  have cT : ∀ a r j, Continuous fun x : XX D μ => x.1 a r j := fun a r j => by fun_prop
  have cz : Continuous fun x : XX D μ => x.2.1 := by fun_prop
  have cl : ∀ e, Continuous fun x : XX D μ => lst q τ x.1 e := by
    rintro (m | ⟨a, r⟩)
    · exact continuous_const
    · show Continuous fun x : XX D μ => LSR q τ (.inr (a, r)) - x.1 a r; fun_prop
  have cle : ∀ e, Continuous fun x : XX D μ => lst q τ x.1 e ⬝ᵥ x.2.1 := fun e => dot_c (cl e) cz
  have cc : ∀ e, Continuous fun x : XX D μ => x.2.2.2 e := fun e => by fun_prop
  have Kc : IsClosed K := by
    refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))))))
    · simp only [Set.ofPred_forall]; exact isClosed_iInter fun a => isClosed_iInter fun r => isClosed_iInter fun m => isClosed_le (cT a r _).abs continuous_const
    · simp only [Set.ofPred_forall]; exact isClosed_iInter fun a => isClosed_iInter fun r => (isClosed_le continuous_const (cT a r _)).and (isClosed_le (cT a r _) continuous_const)
    · exact isClosed_eq cz.norm continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (dot_c continuous_const cz) continuous_const
    · simp only [Set.ofPred_forall]; exact isClosed_iInter fun e => isClosed_le continuous_const (cle e)
    · simp only [Set.ofPred_forall]; exact isClosed_iInter fun e => isClosed_eq ((cc e).mul (cle e)) continuous_const
    · exact isClosed_eq ((by fun_prop : Continuous fun x : XX D μ => x.2.2.1 • hw D ω).add (continuous_finsetSum _ fun e _ => (cc e).smul (cl e))) continuous_const
  have Kb : K ⊆ Metric.closedBall 0 (1 + |c1|) := fun x hx => by
    have p1 : 0 ≤ |c1| := abs_nonneg _
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le (by rw [hx.2.2.1]; linarith) (by rw [hx.2.2.2.1]; linarith))
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun r => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [abs_of_nonneg (hx.2.1 a r).1]; linarith [(hx.2.1 a r).2, le_abs_self c1]
    · linarith [hx.1 a r m]
  have Kk : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset Kc Kb
  let g : XX D μ → ℝ := fun x => ∑ a, ∑ r, ∑ m : Fin (D + 1), |x.1 a r m.castSucc|
  have gc : Continuous g := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun m _ => (cT a r _).abs
  have g0 : ∀ x ∈ K, 0 < g x := fun x hx => by
    have n3 : 0 ≤ g x := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => abs_nonneg _
    refine lt_of_le_of_ne n3 fun k => ?_
    have h0 : ∀ a r (m : Fin (D + 1)), x.1 a r m.castSucc = 0 := fun a r m => by
      have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => abs_nonneg _).1 k.symm a (Finset.mem_univ a)
      have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun m _ => abs_nonneg _).1 a1 r (Finset.mem_univ r)
      exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m _ => abs_nonneg _).1 a2 m (Finset.mem_univ m))
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hx
    obtain ⟨p1, p2⟩ := lim_ind Q a00 lo b0 hβ om sT h0 h1 x.2.1 (fun k => by rw [k, norm_zero] at h2; exact zero_ne_one h2) h4 h5 x.2.2.1 x.2.2.2 (fun e k => (mul_eq_zero.1 (h6 e)).resolve_right k) h7
    have : x.2.2 = 0 := Prod.ext p1 (funext p2)
    rw [this, norm_zero] at h3; exact zero_ne_one h3
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ K, γ ≤ g x := by
    rcases K.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, fun x hx => by rw [k] at hx; exact absurd hx (Set.notMem_empty _)⟩
    · obtain ⟨x, hx, h⟩ := Kk.exists_isMinOn k gc.continuousOn
      exact ⟨g x, g0 x hx, fun y hy => h hy⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ∑ a : Fin D, ∑ r : Fin 3 ⊕ μ, ∑ m : Fin (D + 1), (1 : ℝ) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ γ / (n + 1) / 2 := ⟨min 1 (γ / (n + 1) / 2), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, d0, fun Θ h0 h1 z z0 hz hp a c hc rel => ?_⟩
  by_contra k
  have k0 : (a, c) ≠ (0 : ℝ × (J → ℝ)) := fun q => k ⟨congrArg Prod.fst q, fun e => congrFun (congrArg Prod.snd q) e⟩
  have n1 : 0 < ‖z‖ := norm_pos_iff.2 z0
  have n2 : 0 < ‖(a, c)‖ := norm_pos_iff.2 k0
  obtain ⟨t, ht⟩ : ∃ t, t = ‖(a, c)‖⁻¹ := ⟨_, rfl⟩
  have m1 : ((Θ, ‖z‖⁻¹ • z, t • (a, c)) : XX D μ) ∈ K := by
    refine ⟨fun a r m => (h0 a r m).trans d1, h1, ?_, ?_, ?_, fun e => ?_, fun e => ?_, ?_⟩
    · show ‖‖z‖⁻¹ • z‖ = 1; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n1.ne']
    · show ‖t • (a, c)‖ = 1; rw [ht, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n2.ne']
    · show hw D ω ⬝ᵥ (‖z‖⁻¹ • z) = 0; rw [dotProduct_smul, hz, smul_zero]
    · show 0 ≤ lst q τ Θ e ⬝ᵥ (‖z‖⁻¹ • z); rw [dotProduct_smul]; exact mul_nonneg (inv_pos.2 n1).le (hp e)
    · show (t * c e) * (lst q τ Θ e ⬝ᵥ (‖z‖⁻¹ • z)) = 0
      by_cases q0 : lst q τ Θ e ⬝ᵥ z = 0
      · rw [dotProduct_smul, q0, smul_zero, mul_zero]
      · rw [hc e q0, mul_zero, zero_mul]
    · show (t * a) • hw D ω + ∑ e, (t * c e) • lst q τ Θ e = 0
      simp only [mul_smul]; rw [← Finset.smul_sum, ← smul_add, rel, smul_zero]
  have b1 := hγ _ m1
  have b2 : g (Θ, ‖z‖⁻¹ • z, t • (a, c)) ≤ n * δ := by
    rw [hn, Finset.sum_mul]; refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ => ?_
    rw [one_mul]; exact h0 a r m
  have b3 : n * (γ / (n + 1) / 2) < γ := by
    have : n * (γ / (n + 1) / 2) = γ * (n / (n + 1)) / 2 := by ring
    rw [this]
    have : n / (n + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  have b4 := mul_le_mul_of_nonneg_left d2 n0
  linarith

end corner

/-! ## 3. from "no violation at ε = 0" to a small function -/
section small

open PT4.Jc (Dn DF)

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {ι : Type} [Fintype ι]

/-- a term in y, ε and the bound variables q: continuous and definable over the real algebraic numbers -/
structure NF (g : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ) : Prop where
  c : Continuous fun x : Basic E0 H0 × ℝ × (ι → ℝ) => g x.1 x.2.1 x.2.2
  d : ∃ g' : ((σ ⊕ Unit) ⊕ ι → ℝ) → ℝ, DF g' ∧ ∀ y e q, g' (Sum.elim (Sum.elim y.1 fun _ => e) q) = g y e q

theorem NF.add {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : NF fun y e q => g y e q + g' y e q :=
  ⟨h.c.add h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.add b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem NF.mul {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : NF fun y e q => g y e q * g' y e q :=
  ⟨h.c.mul h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.mul b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem NF.sum {κ : Type} (S : Finset κ) {g : κ → Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : ∀ k, NF (g k)) : NF fun y e q => ∑ k ∈ S, g k y e q :=
  ⟨continuous_finsetSum _ fun k _ => (h k).c, by choose a a1 a2 using fun k => (h k).d; exact ⟨_, DF.sum S a1, fun y e q => by simp only [a2]⟩⟩

theorem NF.rat (r : ℚ) : NF fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => (r : ℝ) := ⟨continuous_const, _, DF.rat r, fun _ _ _ => rfl⟩

theorem NF.zero : NF fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => (0 : ℝ) := by simpa using NF.rat (E0 := E0) (H0 := H0) (ι := ι) 0

theorem NF.eps : NF fun (_ : Basic E0 H0) (e : ℝ) (_ : ι → ℝ) => e := ⟨by fun_prop, _, DF.crd (.inl (.inr ())), fun _ _ _ => rfl⟩

theorem NF.var (i : ι) : NF fun (_ : Basic E0 H0) (_ : ℝ) (q : ι → ℝ) => q i := ⟨by fun_prop, _, DF.crd (.inr i), fun _ _ _ => rfl⟩

theorem NF.reg {f : Basic E0 H0 → ℝ} (h : Reg E0 H0 f) : NF fun y (_ : ℝ) (_ : ι → ℝ) => f y := by
  refine ⟨(PT4.Jl.reg_cont h).comp continuous_fst, ?_⟩
  obtain ⟨f', h1, h2⟩ := PT4.Jc.expl_df (.reg h)
  exact ⟨fun z => f' fun i => z (.inl (.inl i)), h1.sub' fun i => Sum.inl (Sum.inl i), fun y e q => h2 y⟩

/-- the value of a regular form at the vector z of bound variables -/
theorem NF.dot {n : ℕ} {f : Basic E0 H0 → EV n} (h : ∀ a, Reg E0 H0 fun y => f y a) (k : Fin n → ι) : NF fun y (_ : ℝ) (q : ι → ℝ) => f y ⬝ᵥ fun i => q (k i) := by
  simp only [dotProduct]; exact NF.sum _ fun i => (NF.reg (h i)).mul (NF.var _)

/-- a violation: a closed definable condition on y, ε and the bound variables -/
structure VS (V : Basic E0 H0 → ℝ → (ι → ℝ) → Prop) : Prop where
  c : IsClosed {x : Basic E0 H0 × ℝ × (ι → ℝ) | V x.1 x.2.1 x.2.2}
  d : ∃ V' : ((σ ⊕ Unit) ⊕ ι → ℝ) → Prop, Dn V' ∧ ∀ y e q, V' (Sum.elim (Sum.elim y.1 fun _ => e) q) ↔ V y e q

theorem VS.le {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : VS fun y e q => g y e q ≤ g' y e q :=
  ⟨isClosed_le h.c h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, Dn.le a1 b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem VS.and {V V' : Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (h : VS V) (h' : VS V') : VS fun y e q => V y e q ∧ V' y e q :=
  ⟨h.c.inter h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.and b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem VS.fin {κ : Type} [Finite κ] {V : κ → Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (h : ∀ k, VS (V k)) : VS fun y e q => ∀ k, V k y e q :=
  ⟨by simp only [Set.ofPred_forall]; exact isClosed_iInter fun k => (h k).c, by choose a a1 a2 using fun k => (h k).d; exact ⟨_, Dn.fin a1, fun y e q => by simp only [a2]⟩⟩

theorem VS.triv (p : Prop) : VS fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => p := ⟨isClosed_const, _, Dn.triv p, fun _ _ _ => Iff.rfl⟩

/-- P holds for all ε below some small function -/
def Below (P : Basic E0 H0 → ℝ → Prop) : Prop := ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y : Basic E0 H0, ∀ e : ℝ, 0 < e → e ≤ 1 / ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N) → P y e

/-- finitely many closed definable violations with bounded variables, none at ε = 0: there is none below some small function. Near one y this is compactness (a limit of violations for y_k → y, ε_k → 0 is a violation at ε = 0); the rest is st:small -/
theorem below_of (cl : IsClosed (Basic E0 H0)) {J : Type} [Finite J] {V : J → Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (hV : ∀ j, VS (V j)) {R : ℝ} (bd : ∀ j y e q, V j y e q → ∀ i, |q i| ≤ R) (h0 : ∀ j y q, ¬ V j y 0 q) :
    Below fun (y : Basic E0 H0) e => ∀ j q, ¬ V j y e q := by
  classical
  choose V' d1 d2 using fun j => (hV j).d
  let G : Set (σ ⊕ Unit → ℝ) := {x | ∀ j, ∀ q : ι → ℝ, ¬ V' j (Sum.elim x q)}
  have sG : PT4.Jc.SAlg G := PT4.Jc.dn_to (Dn.fin fun j => ((d1 j).not).all)
  obtain ⟨C, N, C0, N0, h⟩ := PT4.Jl.smallFun σ _ cl (PT4.Jc.dn_to (PT4.Jc.basic_dn E0 H0)) G sG (fun y0 hy0 => by
    have loc : ∀ᶠ x : Basic E0 H0 × ℝ in 𝓝 (⟨y0, hy0⟩, 0), ∀ q ∈ Metric.closedBall (0 : ι → ℝ) (max R 0), ∀ j, ¬ V j x.1 x.2 q := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun q _ => eventually_all.2 fun j => ?_
      have cc : Continuous fun z : (Basic E0 H0 × ℝ) × (ι → ℝ) => (z.1.1, z.1.2, z.2) := by fun_prop
      exact (((hV j).c.preimage cc).isOpen_compl).mem_nhds (h0 j ⟨y0, hy0⟩ q)
    rw [nhds_prod_eq] at loc
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 loc
    obtain ⟨U, hU, hUA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
    obtain ⟨e0, p0, he⟩ := Metric.eventually_nhds_iff.1 hB
    refine ⟨U, hU, e0, p0, fun y hy e e1 e2 j q k => ?_⟩
    have k : V j ⟨y, hy.2⟩ e q := (d2 j ⟨y, hy.2⟩ e q).1 k
    refine hAB (x := ⟨y, hy.2⟩) (hUA hy.1) (y := e) (he (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)) q ?_ j k
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => (bd j _ e q k i).trans (le_max_left _ _))
  exact ⟨C, N, C0, N0, fun y e e0 e1 j q k => h y.1 y.2 e e0 e1 j q ((d2 j y e q).2 k)⟩

theorem Below.and {P Q : Basic E0 H0 → ℝ → Prop} (hP : Below P) (hQ : Below Q) : Below fun y e => P y e ∧ Q y e := by
  obtain ⟨C, N, C0, N0, h⟩ := hP
  obtain ⟨C', N', C0', N0', h'⟩ := hQ
  have le : ∀ (C N C' N' : ℕ), 0 < C → ∀ y : Basic E0 H0, 1 / (((C + C' : ℕ) : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ (N + N')) ≤ 1 / ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N) := fun C N C' N' C0 y => by
    have a : (1 : ℝ) ≤ 1 + ∑ i, y.1 i ^ 2 := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y.1 i); linarith
    have c0 : (0 : ℝ) < C := by exact_mod_cast C0
    refine one_div_le_one_div_of_le (mul_pos c0 (pow_pos (by linarith) _)) ?_
    push_cast
    exact mul_le_mul (by have : (0 : ℝ) ≤ C' := Nat.cast_nonneg _; linarith) (pow_le_pow_right₀ a (Nat.le_add_right _ _)) (pow_nonneg (by linarith) _) (by positivity)
  refine ⟨C + C', N + N', by omega, by omega, fun y e e0 he => ⟨h y e e0 (he.trans (le C N C' N' C0 y)), h' y e e0 (he.trans ?_)⟩⟩
  rw [add_comm C C', add_comm N N']; exact le C' N' C N C0' y

theorem Below.small {P : Basic E0 H0 → ℝ → Prop} (h : Below P) : ∃ ε : Basic E0 H0 → ℝ, Small ε ∧ ∀ y, P y (ε y) := by
  obtain ⟨C, N, C0, N0, h⟩ := h
  have s : Small (E0 := E0) (H0 := H0) fun y => ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N)⁻¹ := ⟨C, N, C0, N0, fun _ => rfl⟩
  exact ⟨_, s, fun y => h y _ (s.pos y) (by rw [one_div])⟩

end small

/-! ## 4. the violations of the claims, and none at ε = 0 -/
section viol

variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {th : L → EV (D + 2)}

/-- what a small ε gives at one point y; c stands for the numbers κη_r, all in [0, c1] -/
structure Cu (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (f : B → EV (D + 2)) (th : L → EV (D + 2)) (ω c1 t δ ε : ℝ) : Prop where
  e0 : 0 < ε
  /-- (2), (3): a point of X_y at which a cut of the edge l is ≤ 0 is near l -/
  near : ∀ l r c z, 0 ≤ c → c ≤ c1 → z ≠ 0 → (∀ n, 0 ≤ H n ⬝ᵥ z) → 0 ≤ ph ⬝ᵥ z → ∑ i, (T l r i : ℝ) * (H (C.tri l i) ⬝ᵥ z) ≤ ε * (s ⬝ᵥ z + c * (th l ⬝ᵥ z)) →
    0 < ph ⬝ᵥ z ∧ (∀ n, (¬ ∃ m, C.Hv (C.e0 l) m = n) → (¬ ∃ m, C.Hv (C.e1 l) m = n) → ω * (ε * (s ⬝ᵥ z)) < H n ⬝ᵥ z) ∧ -(t * (s ⬝ᵥ z)) < th l ⬝ᵥ z ∧ th l ⬝ᵥ z < (1 + t) * (s ⬝ᵥ z)
  /-- (c): U_v shrinks to v -/
  far : ∀ v z, z ≠ 0 → 0 ≤ s ⬝ᵥ z → (∀ m, 0 ≤ H (C.Hv v m) ⬝ᵥ z) → ∑ m, H (C.Hv v m) ⬝ᵥ z ≤ ω * (ε * (s ⬝ᵥ z)) →
    0 < s ⬝ᵥ z ∧ 0 < ph ⬝ᵥ z ∧ (∀ n, (¬ ∃ m, C.Hv v m = n) → ω * (ε * (s ⬝ᵥ z)) < H n ⬝ᵥ z) ∧
      ∀ l, (¬ ∀ i, ∃ m, C.Hv v m = C.tri l i) → ∀ r c, 0 ≤ c → c ≤ c1 → ε * (s ⬝ᵥ z + c * (th l ⬝ᵥ z)) < ∑ i, (T l r i : ℝ) * (H (C.tri l i) ⬝ᵥ z)
  /-- (1): the new forms are positive at the bottom vertices -/
  botE : ∀ b l r c, 0 ≤ c → c ≤ c1 → ε * (s ⬝ᵥ f b + c * (th l ⬝ᵥ f b)) < ∑ i, (T l r i : ℝ) * (H (C.tri l i) ⬝ᵥ f b)
  botC : ∀ b v, ω * (ε * (s ⬝ᵥ f b)) < ∑ m, H (C.Hv v m) ⬝ᵥ f b
  /-- (d): ε μ_H is small -/
  mu : ∀ v l (m : Fin (D + 1)), |ε * dc C H s v (th l) m.castSucc| < δ

theorem unit1 {n : ℕ} {z : EV n} (z0 : z ≠ 0) : ∃ a : ℝ, 0 < a ∧ (a • z) ⬝ᵥ (a • z) = 1 := by
  have p : 0 < z ⬝ᵥ z := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)) fun k => z0 (dotProduct_self_eq_zero.1 k.symm)
  refine ⟨(Real.sqrt (z ⬝ᵥ z))⁻¹, inv_pos.2 (Real.sqrt_pos.2 p), ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']

theorem coord1 {n : ℕ} {z : EV n} (h : z ⬝ᵥ z ≤ 1) (i : Fin n) : |z i| ≤ 1 := by
  have a : z i * z i ≤ z ⬝ᵥ z := Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg (z i)) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 (a.trans h)

/-- at ε = 0 a point of X_y with a cut of l at most 0 is on the edge l -/
theorem on_edge (R : Rlz C H ph s u f) (Tp : ∀ l r i, 0 < T l r i) {l : L} {r} {z : EV (D + 2)} (z0 : z ≠ 0) (h1 : ∀ n, 0 ≤ H n ⬝ᵥ z) (h2 : 0 ≤ ph ⬝ᵥ z) (h : ∑ i, (T l r i : ℝ) * (H (C.tri l i) ⬝ᵥ z) ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ ∀ t : EV (D + 2), t ⬝ᵥ z = a * (t ⬝ᵥ u (C.e0 l)) + b * (t ⬝ᵥ u (C.e1 l)) := by
  classical
  have Tp' : ∀ i, (0 : ℝ) < T l r i := fun i => by exact_mod_cast Tp l r i
  have nn : ∀ i, 0 ≤ (T l r i : ℝ) * (H (C.tri l i) ⬝ᵥ z) := fun i => mul_nonneg (Tp' i).le (h1 _)
  have ze : ∀ i, H (C.tri l i) ⬝ᵥ z = 0 := fun i =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 (le_antisymm h (Finset.sum_nonneg fun i _ => nn i)) i (Finset.mem_univ i))).resolve_left (Tp' i).ne'
  obtain ⟨cu, cf, u0, f0, hv⟩ := R.comp z h1 h2
  have s1 := fun i v (_ : v ∈ Finset.univ) => mul_nonneg (u0 v) (R.un (C.tri l i) v).1
  have s2 := fun i b (_ : b ∈ Finset.univ) => mul_nonneg (f0 b) (R.fn (C.tri l i) b).1
  have sp := fun i => (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (s1 i)) (Finset.sum_nonneg (s2 i))).1 ((Rlz.val hv _).symm.trans (ze i))
  have cu0 : ∀ v, v ≠ C.e0 l → v ≠ C.e1 l → cu v = 0 := fun v k0 k1 => by
    by_contra k
    rcases C.only l v fun i => (R.un _ _).2.1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (s1 i)).1 (sp i).1 v (Finset.mem_univ v))).resolve_left k) with q | q
    exacts [k0 q, k1 q]
  have cf0 : ∀ b, cf b = 0 := fun b => by
    by_contra k
    obtain ⟨i, hi⟩ := C.bz l b
    exact hi ((R.fn _ _).2.1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (s2 i)).1 (sp i).2 b (Finset.mem_univ b))).resolve_left k))
  have val : ∀ t : EV (D + 2), t ⬝ᵥ z = cu (C.e0 l) * (t ⬝ᵥ u (C.e0 l)) + cu (C.e1 l) * (t ⬝ᵥ u (C.e1 l)) := fun t => by
    rw [Rlz.val hv, Finset.sum_eq_zero (s := Finset.univ) (f := fun b => cf b * (t ⬝ᵥ f b)) fun b _ => by rw [cf0 b, zero_mul], add_zero]
    refine Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) (C.ne l) fun v _ hv => by rw [cu0 v hv.1 hv.2, zero_mul]
  refine ⟨_, _, u0 _, u0 _, ?_, val⟩
  have := val s
  rw [R.us, R.us, mul_one, mul_one] at this
  rw [← this]; exact R.s_pos h1 h2 z0

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)}

/-- the point z of the bound variables -/
abbrev pz (q : Fin (D + 2) ⊕ Unit → ℝ) : EV (D + 2) := fun i => q (.inl i)

/-- the limit argument along y_k → y^*, ε_k → 0, for all claims at once -/
theorem cu_below (cl : IsClosed (Basic E0 H0)) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y))
    (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (pr : ∀ a, Reg E0 H0 fun y => phy y a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (fr : ∀ b a, Reg E0 H0 fun y => fy y b a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (Tp : ∀ l r i, 0 < T l r i) (ω : ℕ) {c1 t δ : ℚ} (c10 : 0 ≤ c1) (tp : 0 < t) (dp : 0 < δ) :
    Below fun (y : Basic E0 H0) ε => 0 < ε → Cu C T (Hy y) (phy y) (sy y) (fy y) (ty y) ω c1 t δ ε := by
  classical
  let Q := Fin (D + 2) ⊕ Unit
  have c10' : (0 : ℝ) ≤ c1 := by exact_mod_cast c10
  have tp' : (0 : ℝ) < t := by exact_mod_cast tp
  have dp' : (0 : ℝ) < δ := by exact_mod_cast dp
  have nH : ∀ n, NF fun (y : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => Hy y n ⬝ᵥ pz q := fun n => NF.dot (Hr n) Sum.inl
  have np : NF fun (y : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => phy y ⬝ᵥ pz q := NF.dot pr Sum.inl
  have ns : NF fun (y : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => sy y ⬝ᵥ pz q := NF.dot sr Sum.inl
  have nt : ∀ l, NF fun (y : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => ty y l ⬝ᵥ pz q := fun l => NF.dot (tr l) Sum.inl
  have nz : NF fun (_ : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => pz q ⬝ᵥ pz q := by simp only [dotProduct]; exact NF.sum _ fun i => (NF.var _).mul (NF.var _)
  have n1 : NF fun (_ : Basic E0 H0) (_ : ℝ) (_ : Q → ℝ) => (1 : ℝ) := by simpa using NF.rat (E0 := E0) (H0 := H0) (ι := Q) 1
  have nc : NF fun (_ : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => q (.inr ()) := NF.var _
  have nS : ∀ l r, NF fun (y : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ pz q) := fun l r => NF.sum _ fun i => (NF.rat _).mul (nH _)
  have nE : ∀ l, NF fun (y : Basic E0 H0) (e : ℝ) (q : Q → ℝ) => e * (sy y ⬝ᵥ pz q + q (.inr ()) * (ty y l ⬝ᵥ pz q)) := fun l => NF.eps.mul (ns.add (nc.mul (nt l)))
  have nw : NF fun (y : Basic E0 H0) (e : ℝ) (q : Q → ℝ) => (ω : ℝ) * (e * (sy y ⬝ᵥ pz q)) := (by simpa using NF.rat (E0 := E0) (H0 := H0) (ι := Q) ω : NF fun _ _ _ => (ω : ℝ)).mul (NF.eps.mul ns)
  have vb : VS fun (_ : Basic E0 H0) (_ : ℝ) (q : Q → ℝ) => 0 ≤ q (.inr ()) ∧ q (.inr ()) ≤ c1 := (VS.le NF.zero nc).and (VS.le nc (NF.rat c1))
  have bd : ∀ q : Q → ℝ, pz q ⬝ᵥ pz q ≤ 1 → 0 ≤ q (.inr ()) → q (.inr ()) ≤ c1 → ∀ i, |q i| ≤ 1 + c1 := fun q h h1 h2 => by
    rintro (i | -)
    · have := coord1 h i; linarith
    · rw [abs_of_nonneg h1]; linarith
  have zn : ∀ {z : EV (D + 2)}, 1 ≤ z ⬝ᵥ z → z ≠ 0 := fun h k => by rw [k, dotProduct_zero] at h; linarith
  -- near an edge
  let A1 : L × (Fin 3 ⊕ μ) × Option (N ⊕ Bool) → Basic E0 H0 → ℝ → (Q → ℝ) → Prop := fun j y e q => ((1 ≤ pz q ⬝ᵥ pz q ∧ pz q ⬝ᵥ pz q ≤ 1) ∧ (0 ≤ q (.inr ()) ∧ q (.inr ()) ≤ c1)) ∧ ((∀ n, 0 ≤ Hy y n ⬝ᵥ pz q) ∧ 0 ≤ phy y ⬝ᵥ pz q) ∧
    ∑ i, (T j.1 j.2.1 i : ℝ) * (Hy y (C.tri j.1 i) ⬝ᵥ pz q) ≤ e * (sy y ⬝ᵥ pz q + q (.inr ()) * (ty y j.1 ⬝ᵥ pz q)) ∧
    match j.2.2 with
    | none => phy y ⬝ᵥ pz q ≤ 0
    | some (.inl n) => ((¬ ∃ m, C.Hv (C.e0 j.1) m = n) ∧ ¬ ∃ m, C.Hv (C.e1 j.1) m = n) ∧ Hy y n ⬝ᵥ pz q ≤ ω * (e * (sy y ⬝ᵥ pz q))
    | some (.inr true) => ty y j.1 ⬝ᵥ pz q ≤ ((-t : ℚ) : ℝ) * (sy y ⬝ᵥ pz q)
    | some (.inr false) => ((1 + t : ℚ) : ℝ) * (sy y ⬝ᵥ pz q) ≤ ty y j.1 ⬝ᵥ pz q
  have B1 := below_of cl (V := A1) (R := 1 + c1) (fun ⟨l, r, k⟩ => by
      refine (((VS.le n1 nz).and (VS.le nz n1)).and vb).and (((VS.fin fun n => VS.le NF.zero (nH n)).and (VS.le NF.zero np)).and ((VS.le (nS l r) (nE l)).and ?_))
      rcases k with _ | n | _ | _
      · exact VS.le np NF.zero
      · exact (VS.triv _).and (VS.le (nH n) nw)
      · exact VS.le ((NF.rat _).mul ns) (nt l)
      · exact VS.le (nt l) ((NF.rat _).mul ns)) (fun j y e q h => bd q h.1.1.2 h.1.2.1 h.1.2.2) (by
      rintro ⟨l, r, k⟩ y q ⟨⟨⟨a1, -⟩, -⟩, ⟨a2, a3⟩, a4, a5⟩
      have a4 : ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ pz q) ≤ 0 := by rwa [zero_mul] at a4
      obtain ⟨a, b, a0, b0, ab, val⟩ := on_edge (R y) Tp (zn a1) a2 a3 a4
      have vs := val (sy y)
      rw [(R y).us, (R y).us, mul_one, mul_one] at vs
      have vt := val (ty y l)
      rw [t0, t1, mul_zero, mul_one, zero_add] at vt
      have two : ∀ {x x' : ℝ}, 0 < x → 0 < x' → 0 < a * x + b * x' := fun {x x'} hx hx' => by
        rcases a0.eq_or_lt with k | k
        · have : 0 < b := by linarith
          rw [← k, zero_mul, zero_add]; exact mul_pos this hx'
        · exact add_pos_of_pos_of_nonneg (mul_pos k hx) (mul_nonneg b0 hx'.le)
      rcases k with _ | n | _ | _
      · have a5 : phy y ⬝ᵥ pz q ≤ 0 := a5
        rw [val] at a5; exact absurd (two ((R y).up _) ((R y).up _)) (not_lt.2 a5)
      · obtain ⟨⟨k0, k1⟩, a5⟩ := a5
        rw [zero_mul, mul_zero, val] at a5
        exact absurd (two (lt_of_le_of_ne ((R y).un n _).1 fun q => k0 (((R y).un n _).2.1 q.symm)) (lt_of_le_of_ne ((R y).un n _).1 fun q => k1 (((R y).un n _).2.1 q.symm))) (not_lt.2 a5)
      · have a5 : ((1 + t : ℚ) : ℝ) * (sy y ⬝ᵥ pz q) ≤ ty y l ⬝ᵥ pz q := a5
        rw [vs, vt] at a5; push_cast at a5; nlinarith [mul_pos tp' ab]
      · have a5 : ty y l ⬝ᵥ pz q ≤ ((-t : ℚ) : ℝ) * (sy y ⬝ᵥ pz q) := a5
        rw [vs, vt] at a5; push_cast at a5; nlinarith [mul_pos tp' ab])
  -- at a vertex
  let A2 : G × Option (Option (N ⊕ L × (Fin 3 ⊕ μ))) → Basic E0 H0 → ℝ → (Q → ℝ) → Prop := fun j y e q => ((1 ≤ pz q ⬝ᵥ pz q ∧ pz q ⬝ᵥ pz q ≤ 1) ∧ (0 ≤ q (.inr ()) ∧ q (.inr ()) ≤ c1)) ∧ (0 ≤ sy y ⬝ᵥ pz q ∧ ∀ m, 0 ≤ Hy y (C.Hv j.1 m) ⬝ᵥ pz q) ∧
    ∑ m, Hy y (C.Hv j.1 m) ⬝ᵥ pz q ≤ ω * (e * (sy y ⬝ᵥ pz q)) ∧
    match j.2 with
    | none => sy y ⬝ᵥ pz q ≤ 0
    | some none => phy y ⬝ᵥ pz q ≤ 0
    | some (some (.inl n)) => (¬ ∃ m, C.Hv j.1 m = n) ∧ Hy y n ⬝ᵥ pz q ≤ ω * (e * (sy y ⬝ᵥ pz q))
    | some (some (.inr (l, r))) => (¬ ∀ i, ∃ m, C.Hv j.1 m = C.tri l i) ∧ ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ pz q) ≤ e * (sy y ⬝ᵥ pz q + q (.inr ()) * (ty y l ⬝ᵥ pz q))
  have B2 := below_of cl (V := A2) (R := 1 + c1) (fun ⟨v, k⟩ => by
      refine (((VS.le n1 nz).and (VS.le nz n1)).and vb).and (((VS.le NF.zero ns).and (VS.fin fun m => VS.le NF.zero (nH _))).and ((VS.le (NF.sum _ fun m => nH _) nw).and ?_))
      rcases k with _ | _ | n | ⟨l, r⟩
      · exact VS.le ns NF.zero
      · exact VS.le np NF.zero
      · exact (VS.triv _).and (VS.le (nH n) nw)
      · exact (VS.triv _).and (VS.le (nS l r) (nE l))) (fun j y e q h => bd q h.1.1.2 h.1.2.1 h.1.2.2) (by
      rintro ⟨v, k⟩ y q ⟨⟨⟨a1, -⟩, -⟩, ⟨a2, a3⟩, a4, a5⟩
      have a4 : ∑ m, Hy y (C.Hv v m) ⬝ᵥ pz q ≤ 0 := by rwa [zero_mul, mul_zero] at a4
      have a6 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => a3 m).1 (le_antisymm a4 (Finset.sum_nonneg fun m _ => a3 m))
      obtain ⟨c, hc⟩ := (R y).uk v (pz q) fun m => a6 m (Finset.mem_univ m)
      have val : ∀ t : EV (D + 2), t ⬝ᵥ pz q = c * (t ⬝ᵥ uy y v) := fun t => by rw [hc, dotProduct_smul, smul_eq_mul]
      have c0 : 0 < c := by
        rw [val, (R y).us, mul_one] at a2
        exact lt_of_le_of_ne a2 fun k => zn a1 (by rw [hc, ← k, zero_smul])
      have up : ∀ n, (¬ ∃ m, C.Hv v m = n) → 0 < Hy y n ⬝ᵥ uy y v := fun n k => lt_of_le_of_ne ((R y).un n v).1 fun q => k (((R y).un n v).2.1 q.symm)
      rcases k with _ | _ | n | ⟨l, r⟩
      · have a5 : sy y ⬝ᵥ pz q ≤ 0 := a5
        rw [val, (R y).us, mul_one] at a5; linarith
      · have a5 : phy y ⬝ᵥ pz q ≤ 0 := a5
        rw [val] at a5; exact absurd (mul_pos c0 ((R y).up v)) (not_lt.2 a5)
      · obtain ⟨k, a5⟩ := a5
        rw [zero_mul, mul_zero, val] at a5; exact absurd (mul_pos c0 (up n k)) (not_lt.2 a5)
      · obtain ⟨k, a5⟩ := a5
        rw [zero_mul] at a5
        push Not at k; obtain ⟨i, hi⟩ := k
        refine absurd ?_ (not_lt.2 a5)
        have Tp' : ∀ i, (0 : ℝ) < T l r i := fun i => by exact_mod_cast Tp l r i
        refine Finset.sum_pos' (fun i _ => mul_nonneg (Tp' i).le (by rw [val]; exact mul_nonneg c0.le ((R y).un _ v).1)) ⟨i, Finset.mem_univ i, mul_pos (Tp' i) ?_⟩
        rw [val]; exact mul_pos c0 (up _ (by rintro ⟨m, hm⟩; exact hi m hm)))
  -- the bottom vertices
  let A3 : B × (G ⊕ L × (Fin 3 ⊕ μ)) → Basic E0 H0 → ℝ → (Q → ℝ) → Prop := fun j y e q => (pz q ⬝ᵥ pz q ≤ 1 ∧ (0 ≤ q (.inr ()) ∧ q (.inr ()) ≤ c1)) ∧
    match j.2 with
    | .inl v => ∑ m, Hy y (C.Hv v m) ⬝ᵥ fy y j.1 ≤ ω * (e * (sy y ⬝ᵥ fy y j.1))
    | .inr (l, r) => ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ fy y j.1) ≤ e * (sy y ⬝ᵥ fy y j.1 + q (.inr ()) * (ty y l ⬝ᵥ fy y j.1))
  have B3 := below_of cl (V := A3) (R := 1 + c1) (fun ⟨b, k⟩ => by
      have rs : NF fun (y : Basic E0 H0) (_ : ℝ) (_ : Q → ℝ) => sy y ⬝ᵥ fy y b := NF.reg (PT4.Fa.Reg.dot sr (fr b))
      refine ((VS.le nz n1).and vb).and ?_
      rcases k with v | ⟨l, r⟩
      · exact VS.le (NF.sum _ fun m => NF.reg (PT4.Fa.Reg.dot (Hr _) (fr b))) ((by simpa using NF.rat (E0 := E0) (H0 := H0) (ι := Q) ω : NF fun _ _ _ => (ω : ℝ)).mul (NF.eps.mul rs))
      · exact VS.le (NF.sum _ fun i => (NF.rat _).mul (NF.reg (PT4.Fa.Reg.dot (Hr _) (fr b)))) (NF.eps.mul (rs.add (nc.mul (NF.reg (PT4.Fa.Reg.dot (tr l) (fr b))))))) (fun j y e q h => bd q h.1.1 h.1.2.1 h.1.2.2) (by
      rintro ⟨b, k⟩ y q ⟨-, a5⟩
      rcases k with v | ⟨l, r⟩
      · have a5 : ∑ m, Hy y (C.Hv v m) ⬝ᵥ fy y b ≤ ω * (0 * (sy y ⬝ᵥ fy y b)) := a5
        rw [zero_mul, mul_zero] at a5
        have a6 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => ((R y).fn _ b).1).1 (le_antisymm a5 (Finset.sum_nonneg fun m _ => ((R y).fn _ b).1))
        obtain ⟨c, hc⟩ := (R y).uk v (fy y b) fun m => a6 m (Finset.mem_univ m)
        have p1 := (R y).fp b
        rw [hc, dotProduct_smul, smul_eq_mul, mul_eq_zero] at p1
        exact (R y).f_ne b (by rw [hc, p1.resolve_right ((R y).up v).ne', zero_smul])
      · have a5 : ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ fy y b) ≤ 0 * (sy y ⬝ᵥ fy y b + q (.inr ()) * (ty y l ⬝ᵥ fy y b)) := a5
        rw [zero_mul] at a5
        obtain ⟨i, hi⟩ := C.bz l b
        have Tp' : ∀ i, (0 : ℝ) < T l r i := fun i => by exact_mod_cast Tp l r i
        exact absurd (Finset.sum_pos' (fun i _ => mul_nonneg (Tp' i).le ((R y).fn _ b).1) ⟨i, Finset.mem_univ i, mul_pos (Tp' i) (lt_of_le_of_ne ((R y).fn _ b).1 fun q => hi (((R y).fn _ b).2.1 q.symm))⟩) (not_lt.2 a5))
  -- the numbers ε μ_H
  let A4 : (G × L × Fin (D + 1)) × Bool → Basic E0 H0 → ℝ → (Q → ℝ) → Prop := fun j y e q => (pz q ⬝ᵥ pz q ≤ 1 ∧ (0 ≤ q (.inr ()) ∧ q (.inr ()) ≤ c1)) ∧
    ((δ : ℚ) : ℝ) ≤ ((if j.2 then 1 else -1 : ℚ) : ℝ) * (e * dc C (Hy y) (sy y) j.1.1 (ty y j.1.2.1) j.1.2.2.castSucc)
  have B4 := below_of cl (V := A4) (R := 1 + c1) (fun ⟨⟨v, l, m⟩, k⟩ => ((VS.le nz n1).and vb).and (VS.le (NF.rat _) ((NF.rat _).mul (NF.eps.mul (NF.reg (PLM3.mu_reg R Hr sr tr v l _)))))) (fun j y e q h => bd q h.1.1 h.1.2.1 h.1.2.2) (by
      rintro j y q ⟨-, a5⟩
      rw [zero_mul, mul_zero] at a5; linarith)
  obtain ⟨C', N', C0, N0, h⟩ := (B1.and B2).and (B3.and B4)
  refine ⟨C', N', C0, N0, fun y ε e1 e2 e0 => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h y ε e1 e2
  have qz : ∀ (z : EV (D + 2)) (c : ℝ), pz (Sum.elim z fun _ => c : Q → ℝ) = z := fun z c => rfl
  refine ⟨e0, fun l r c z a1 a2 z0 b1 b2 b3 => ?_, fun v z z0 a1 a2 a3 => ?_, fun b l r c a1 a2 => ?_, fun b v => ?_, fun v l m => ?_⟩
  · obtain ⟨a, a0, ha⟩ := unit1 z0
    have sc : ∀ t : EV (D + 2), t ⬝ᵥ (a • z) = a * (t ⬝ᵥ z) := fun t => by rw [dotProduct_smul, smul_eq_mul]
    have base : ((1 ≤ (a • z) ⬝ᵥ (a • z) ∧ (a • z) ⬝ᵥ (a • z) ≤ 1) ∧ (0 ≤ c ∧ c ≤ c1)) ∧ ((∀ n, 0 ≤ Hy y n ⬝ᵥ (a • z)) ∧ 0 ≤ phy y ⬝ᵥ (a • z)) ∧
        ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ (a • z)) ≤ ε * (sy y ⬝ᵥ (a • z) + c * (ty y l ⬝ᵥ (a • z))) := by
      refine ⟨⟨⟨ha.ge, ha.le⟩, a1, a2⟩, ⟨fun n => by rw [sc]; exact mul_nonneg a0.le (b1 n), by rw [sc]; exact mul_nonneg a0.le b2⟩, ?_⟩
      have := mul_le_mul_of_nonneg_left b3 a0.le
      rw [Finset.mul_sum] at this
      simp only [sc]
      calc _ = ∑ i, a * ((T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ z)) := Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := this
        _ = _ := by ring
    have k := fun k => h1 (l, r, k) (Sum.elim (a • z) fun _ => c)
    refine ⟨?_, fun n n0 n1 => ?_, ?_, ?_⟩
    · by_contra q; exact k none ⟨base.1, base.2.1, base.2.2, by show phy y ⬝ᵥ (a • z) ≤ 0; rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 q)⟩
    · by_contra q; exact k (some (.inl n)) ⟨base.1, base.2.1, base.2.2, ⟨n0, n1⟩, by
        show Hy y n ⬝ᵥ (a • z) ≤ ω * (ε * (sy y ⬝ᵥ (a • z))); rw [sc, sc]
        have := mul_le_mul_of_nonneg_left (not_lt.1 q) a0.le; linarith⟩
    · by_contra q; exact k (some (.inr true)) ⟨base.1, base.2.1, base.2.2, by
        show ty y l ⬝ᵥ (a • z) ≤ ((-t : ℚ) : ℝ) * (sy y ⬝ᵥ (a • z)); rw [sc, sc]
        have := mul_le_mul_of_nonneg_left (not_lt.1 q) a0.le; push_cast; linarith⟩
    · by_contra q; exact k (some (.inr false)) ⟨base.1, base.2.1, base.2.2, by
        show ((1 + t : ℚ) : ℝ) * (sy y ⬝ᵥ (a • z)) ≤ ty y l ⬝ᵥ (a • z); rw [sc, sc]
        have := mul_le_mul_of_nonneg_left (not_lt.1 q) a0.le; push_cast; linarith⟩
  · obtain ⟨a, a0, ha⟩ := unit1 z0
    have sc : ∀ t : EV (D + 2), t ⬝ᵥ (a • z) = a * (t ⬝ᵥ z) := fun t => by rw [dotProduct_smul, smul_eq_mul]
    have base : (0 ≤ sy y ⬝ᵥ (a • z) ∧ ∀ m, 0 ≤ Hy y (C.Hv v m) ⬝ᵥ (a • z)) ∧ ∑ m, Hy y (C.Hv v m) ⬝ᵥ (a • z) ≤ ω * (ε * (sy y ⬝ᵥ (a • z))) := by
      refine ⟨⟨by rw [sc]; exact mul_nonneg a0.le a1, fun m => by rw [sc]; exact mul_nonneg a0.le (a2 m)⟩, ?_⟩
      simp only [sc]; rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left a3 a0.le; linarith
    have k := fun (k) (c : ℝ) => h2 (v, k) (Sum.elim (a • z) fun _ => c)
    refine ⟨?_, ?_, fun n n0 => ?_, fun l hl r c c0 c2 => ?_⟩
    · by_contra q; exact k none 0 ⟨⟨⟨ha.ge, ha.le⟩, le_rfl, c10'⟩, base.1, base.2, by show sy y ⬝ᵥ (a • z) ≤ 0; rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 q)⟩
    · by_contra q; exact k (some none) 0 ⟨⟨⟨ha.ge, ha.le⟩, le_rfl, c10'⟩, base.1, base.2, by show phy y ⬝ᵥ (a • z) ≤ 0; rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 q)⟩
    · by_contra q; exact k (some (some (.inl n))) 0 ⟨⟨⟨ha.ge, ha.le⟩, le_rfl, c10'⟩, base.1, base.2, n0, by
        show Hy y n ⬝ᵥ (a • z) ≤ ω * (ε * (sy y ⬝ᵥ (a • z))); rw [sc, sc]
        have := mul_le_mul_of_nonneg_left (not_lt.1 q) a0.le; linarith⟩
    · by_contra q; exact k (some (some (.inr (l, r)))) c ⟨⟨⟨ha.ge, ha.le⟩, c0, c2⟩, base.1, base.2, hl, by
        show ∑ i, (T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ (a • z)) ≤ ε * (sy y ⬝ᵥ (a • z) + c * (ty y l ⬝ᵥ (a • z)))
        have := mul_le_mul_of_nonneg_left (not_lt.1 q) a0.le
        rw [Finset.mul_sum] at this
        simp only [sc]
        calc _ = ∑ i, a * ((T l r i : ℝ) * (Hy y (C.tri l i) ⬝ᵥ z)) := Finset.sum_congr rfl fun i _ => by ring
          _ ≤ _ := this
          _ = _ := by ring⟩
  · by_contra q; exact h3 (b, .inr (l, r)) (Sum.elim 0 fun _ => c) ⟨⟨by rw [qz, dotProduct_zero]; exact zero_le_one, a1, a2⟩, not_lt.1 q⟩
  · by_contra q; exact h3 (b, .inl v) (Sum.elim 0 fun _ => 0) ⟨⟨by rw [qz, dotProduct_zero]; exact zero_le_one, le_rfl, c10'⟩, not_lt.1 q⟩
  · have k := fun k => h4 ((v, l, m), k) (Sum.elim 0 fun _ => 0)
    rw [abs_lt]; constructor
    · by_contra q; exact k false ⟨⟨by rw [qz, dotProduct_zero]; exact zero_le_one, le_rfl, c10'⟩, by
        show (δ : ℝ) ≤ ((if false = true then 1 else -1 : ℚ) : ℝ) * (ε * dc C (Hy y) (sy y) v (ty y l) m.castSucc)
        have := not_lt.1 q
        rw [ite_eq_right (by simp)]; push_cast; linarith⟩
    · by_contra q; exact k true ⟨⟨by rw [qz, dotProduct_zero]; exact zero_le_one, le_rfl, c10'⟩, by
        show (δ : ℝ) ≤ ((if true = true then 1 else -1 : ℚ) : ℝ) * (ε * dc C (Hy y) (sy y) v (ty y l) m.castSucc)
        have := not_lt.1 q
        rw [ite_eq_left rfl]; push_cast; linarith⟩

end viol

/-! ## 5. one point y -/
section point

variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {th : L → EV (D + 2)} {ε κ ω β a0 c1 t δ : ℝ} {w : μ → ℝ}

/-- the rational vectors as real vectors -/
abbrev TR (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) : L → (Fin 3 ⊕ μ) → Fin D → ℝ := fun l r i => (T' l r i : ℝ)

/-- the claims of `Cu` with the constants; κ is any number with 0 ≤ 4κ ≤ c1 -/
structure Da (C : Comb D G N L B) (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (f : B → EV (D + 2)) (th : L → EV (D + 2)) (ω c1 t δ ε κ : ℝ) (w : μ → ℝ) (a0 β : ℝ) : Prop where
  P : Cu C T' H ph s f th ω c1 t δ ε
  hw : ∀ m, |w m| ≤ 1
  k0 : 0 ≤ κ
  hκ : 4 * κ ≤ c1
  a00 : 0 < a0
  lo : ∀ l r i, a0 ≤ T' l r i
  b0 : 0 < β
  hβ : 1 + c1 * (1 + t) ≤ a0 * β
  om : 2 * β < ω
  t0 : 0 < t
  sT : ∀ l b, (∀ r, 1 - c1 * t ≤ b r ∧ b r ≤ 1 + c1 * (1 + t)) → Simp (TR T' l) b

theorem kf_dot (l : L) (r : Fin 3 ⊕ μ) (y : EV (D + 2)) : KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = ∑ i, (T' l r i : ℝ) * (H (C.tri l i) ⬝ᵥ y) - ε * (s ⬝ᵥ y + κ * eta w r * (th l ⬝ᵥ y)) := cut_dot _ _ _ _ _ _ _ _ _

theorem Da.c (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (r : Fin 3 ⊕ μ) : 0 ≤ κ * eta w r ∧ κ * eta w r ≤ c1 := by
  obtain ⟨n0, n4⟩ := eta_nn A.hw r
  have := mul_le_mul_of_nonneg_left n4 A.k0
  exact ⟨mul_nonneg A.k0 n0, by linarith [A.hκ]⟩

theorem near' (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (l : L) (r : Fin 3 ⊕ μ) {y : EV (D + 2)} (y0 : y ≠ 0) (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) (h2 : 0 ≤ ph ⬝ᵥ y) (h : KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y ≤ 0) :
    0 < ph ⬝ᵥ y ∧ (∀ n, (¬ ∃ m, C.Hv (C.e0 l) m = n) → (¬ ∃ m, C.Hv (C.e1 l) m = n) → ω * (ε * (s ⬝ᵥ y)) < H n ⬝ᵥ y) ∧ -(t * (s ⬝ᵥ y)) < th l ⬝ᵥ y ∧ th l ⬝ᵥ y < (1 + t) * (s ⬝ᵥ y) := by
  rw [kf_dot] at h
  exact A.P.near l r _ y (A.c r).1 (A.c r).2 y0 h1 h2 (by linarith)

/-- (eq:beta): a cut of the edge l that is ≤ 0 bounds the D coordinates of the edge by β -/
theorem sma (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (l : L) (r : Fin 3 ⊕ μ) {y : EV (D + 2)} (y0 : y ≠ 0) (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) (h2 : 0 ≤ ph ⬝ᵥ y) (h : KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y ≤ 0) (s0 : 0 < s ⬝ᵥ y) :
    ∑ i, H (C.tri l i) ⬝ᵥ y ≤ β * (ε * (s ⬝ᵥ y)) := by
  obtain ⟨-, -, -, q⟩ := near' A l r y0 h1 h2 h
  obtain ⟨c0, c2⟩ := A.c r
  rw [kf_dot] at h
  have es := mul_pos A.P.e0 s0
  have a1 : a0 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ ∑ i, (T' l r i : ℝ) * (H (C.tri l i) ⬝ᵥ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (A.lo l r i) (h1 _)
  have p : 0 ≤ (1 + t) * (s ⬝ᵥ y) := mul_nonneg (by linarith [A.t0]) s0.le
  have a2 : κ * eta w r * (th l ⬝ᵥ y) ≤ c1 * ((1 + t) * (s ⬝ᵥ y)) := (mul_le_mul_of_nonneg_left q.le c0).trans (mul_le_mul_of_nonneg_right c2 p)
  have a3 : ε * (s ⬝ᵥ y + κ * eta w r * (th l ⬝ᵥ y)) ≤ ε * (s ⬝ᵥ y + c1 * ((1 + t) * (s ⬝ᵥ y))) := mul_le_mul_of_nonneg_left (by linarith) A.P.e0.le
  have a4 := mul_le_mul_of_nonneg_right A.hβ es.le
  have a5 : a0 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ a0 * (β * (ε * (s ⬝ᵥ y))) := by nlinarith
  exact le_of_mul_le_mul_left a5 A.a00

/-- (2): in the coordinates H/ε the tight forms of l are the tight set of a point of the simple polyhedron T(ϑ); so there are at most D of them -/
theorem ti' (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (l : L) {y : EV (D + 2)} (y0 : y ≠ 0) (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) (h2 : 0 ≤ ph ⬝ᵥ y) (s0 : 0 < s ⬝ᵥ y) (hE : ∀ r, 0 ≤ KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y) (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)) (hY : Y.Nonempty)
    (hX : ∀ i ∈ X, H (C.tri l i) ⬝ᵥ y = 0) (hY' : ∀ r ∈ Y, KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = 0) : X.card + Y.card ≤ D := by
  classical
  have es : 0 < ε * (s ⬝ᵥ y) := mul_pos A.P.e0 s0
  have e0 := A.P.e0
  obtain ⟨r0, hr0⟩ := hY
  obtain ⟨-, -, t2, t3⟩ := near' A l r0 y0 h1 h2 (hY' r0 hr0).le
  let z : Fin D → ℝ := fun i => H (C.tri l i) ⬝ᵥ y / (ε * (s ⬝ᵥ y))
  let b : Fin 3 ⊕ μ → ℝ := fun r => 1 + κ * eta w r * (th l ⬝ᵥ y) / (s ⬝ᵥ y)
  have key : ∀ r, KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = (ε * (s ⬝ᵥ y)) * (∑ i, TR T' l r i * z i - b r) := fun r => by
    rw [kf_dot, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [z]; field_simp
    · simp only [b]; field_simp
  have bb : ∀ r, 1 - c1 * t ≤ b r ∧ b r ≤ 1 + c1 * (1 + t) := fun r => by
    obtain ⟨m0, m4⟩ := A.c r
    have q1 := mul_nonneg A.t0.le s0.le
    have q2 : 0 ≤ (1 + t) * (s ⬝ᵥ y) := mul_nonneg (by linarith [A.t0]) s0.le
    have g1 := mul_le_mul_of_nonneg_left t2.le m0
    have g2 := mul_le_mul_of_nonneg_left t3.le m0
    have g3 := mul_le_mul_of_nonneg_right m4 q1
    have g4 := mul_le_mul_of_nonneg_right m4 q2
    have g6 : -(c1 * t) ≤ κ * eta w r * (th l ⬝ᵥ y) / (s ⬝ᵥ y) := by rw [le_div_iff₀ s0]; linarith
    have g7 : κ * eta w r * (th l ⬝ᵥ y) / (s ⬝ᵥ y) ≤ c1 * (1 + t) := by rw [div_le_iff₀ s0]; linarith
    simp only [b]
    constructor <;> linarith
  have S := (simp_iff _ _).1 (A.sT l b bb) X Y ⟨z, fun i => div_nonneg (h1 _) es.le, fun r => by
      have := hE r; rw [key] at this
      linarith [nonneg_of_mul_nonneg_right this es], fun i hi => by simp only [z]; rw [hX i hi, zero_div], fun r hr => by
      have := hY' r hr; rw [key] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left es.ne')⟩
  have := S.fintype_card_le_finrank
  rwa [finrank_fin_fun, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at this

/-- (c) at one point -/
theorem far (_ : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (v : G) (y : EV (D + 2)) (y0 : y ≠ 0) (hh : cap C H s ω ε v ⬝ᵥ y ≤ 0) (hy : ∀ i, 0 ≤ KF C (TR T') H ph s th ε κ w (rrR C v i) ⬝ᵥ y) :
    0 < s ⬝ᵥ y ∧ (∀ p, (∀ i, rrR C v i ≠ p) → 0 < KF C (TR T') H ph s th ε κ w p ⬝ᵥ y) ∧ ∀ v', v' ≠ v → 0 < cap C H s ω ε v' ⬝ᵥ y := by
  have w0 : 0 < ω := by linarith [A.b0, A.om]
  have hv : ∀ m, 0 ≤ H (C.Hv v m) ⬝ᵥ y := fun m => hy (.inl m)
  rw [cap_dot] at hh
  have sn := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hv m
  have es0 : 0 ≤ ε * (s ⬝ᵥ y) := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ω * (ε * (s ⬝ᵥ y))) w0
  obtain ⟨s0, p0, h3, h4⟩ := A.P.far v y y0 (nonneg_of_mul_nonneg_right es0 A.P.e0) hv (by linarith)
  have oes := mul_pos w0 (mul_pos A.P.e0 s0)
  have h3' : ∀ n, (∀ m, C.Hv v m ≠ n) → 0 < H n ⬝ᵥ y := fun n k => oes.trans (h3 n fun ⟨m, hm⟩ => k m hm)
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => by
    by_cases k : ∃ m, C.Hv v m = n
    · obtain ⟨m, rfl⟩ := k; exact hv m
    · exact (h3' n fun m hm => k ⟨m, hm⟩).le
  refine ⟨s0, ?_, fun v' hw => ?_⟩
  · rintro ((_ | n) | ⟨l, r⟩) hp
    · exact p0
    · exact h3' n fun m k => hp (.inl m) (by rw [← k]; rfl)
    · have : ¬ ∀ i, ∃ m, C.Hv v m = C.tri l i := fun k => by
        obtain ⟨a, ha⟩ : ∃ a, C.ed v a = l := by
          rcases C.only l v k with k | k <;> rw [k]
          exacts [C.at0 l, C.at1 l]
        exact hp (.inr (a, r)) (by rw [← ha]; rfl)
      rw [kf_dot, sub_pos]; exact h4 l this r _ (A.c r).1 (A.c r).2
  · obtain ⟨m, hm⟩ : ∃ m, ∀ m', C.Hv v m' ≠ C.Hv v' m := by
      by_contra k; push Not at k; exact hw (C.inj v' v k)
    have a1 := h3 _ fun ⟨m', h'⟩ => hm m' h'
    have a2 : H (C.Hv v' m) ⬝ᵥ y ≤ ∑ m, H (C.Hv v' m) ⬝ᵥ y := Finset.single_le_sum (f := fun m => H (C.Hv v' m) ⬝ᵥ y) (fun m _ => h1 _) (Finset.mem_univ m)
    rw [cap_dot]; linarith

/-- (1) at the bottom vertices -/
theorem fzr (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (p : Option N ⊕ L × (Fin 3 ⊕ μ)) (b : B) :
    0 ≤ KF C (TR T') H ph s th ε κ w p ⬝ᵥ f b ∧ (KF C (TR T') H ph s th ε κ w p ⬝ᵥ f b = 0 ↔ zfR C p b) := by
  rcases p with (_ | n) | ⟨l, r⟩
  · exact ⟨(R.fp b).ge, iff_of_true (R.fp b) trivial⟩
  · exact R.fn n b
  · have : 0 < KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ f b := by rw [kf_dot, sub_pos]; exact A.P.botE b l r _ (A.c r).1 (A.c r).2
    exact ⟨this.le, iff_of_false this.ne' id⟩

theorem fhp (_ : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (v : G) (b : B) : 0 < cap C H s ω ε v ⬝ᵥ f b := by rw [cap_dot, sub_pos]; exact A.P.botC b v

/-- cases (1) - (3) for the vertices off the caps -/
theorem extr (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) {y : EV (D + 2)} (y0 : y ≠ 0) (hy : ∀ p, 0 ≤ KF C (TR T') H ph s th ε κ w p ⬝ᵥ y) (hh : ∀ v, 0 < cap C H s ω ε v ⬝ᵥ y)
    (hx : ∀ z, (∀ p, KF C (TR T') H ph s th ε κ w p ⬝ᵥ y = 0 → KF C (TR T') H ph s th ε κ w p ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y) : ∃ (b : B) (d : ℝ), 0 ≤ d ∧ y = d • f b := by
  classical
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => hy (.inl (some n))
  have h2 : 0 ≤ ph ⬝ᵥ y := hy (.inl none)
  have s0 := R.s_pos h1 h2 y0
  have es : 0 < ε * (s ⬝ᵥ y) := mul_pos A.P.e0 s0
  have bes := mul_pos A.b0 es
  have oes := mul_lt_mul_of_pos_right A.om es
  have oes' : β * (ε * (s ⬝ᵥ y)) < ω * (ε * (s ⬝ᵥ y)) := by linarith
  by_cases hE : ∃ l r, KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = 0
  · exfalso
    obtain ⟨l, r0, hr⟩ := hE
    obtain ⟨php, fr, -, -⟩ := near' A l r0 y0 h1 h2 hr.le
    have sm := sma A l r0 y0 h1 h2 hr.le s0
    have en : ∀ v a, C.ed v a = l → β * (ε * (s ⬝ᵥ y)) < H (C.Hv v a.castSucc) ⬝ᵥ y := fun v a h => by
      have := hh v
      rw [cap_dot, C.split v a (fun n => H n ⬝ᵥ y), h] at this
      linarith
    have off : ∀ n, (∀ i, C.tri l i ≠ n) → β * (ε * (s ⬝ᵥ y)) < H n ⬝ᵥ y := fun n hn => by
      have one : ∀ v a, C.ed v a = l → (∃ m, C.Hv v m = n) → β * (ε * (s ⬝ᵥ y)) < H n ⬝ᵥ y := by
        rintro v a h ⟨m, rfl⟩
        rcases C.cases v a m with rfl | ⟨i, rfl⟩
        · exact en v a h
        · exact absurd (by rw [C.qt, h]) (hn i)
      by_cases p0 : ∃ m, C.Hv (C.e0 l) m = n
      · obtain ⟨a, ha⟩ := C.at0 l; exact one _ a ha p0
      by_cases p1 : ∃ m, C.Hv (C.e1 l) m = n
      · obtain ⟨a, ha⟩ := C.at1 l; exact one _ a ha p1
      push Not at p0 p1
      exact oes'.trans (fr n (fun ⟨m, hm⟩ => p0 m hm) fun ⟨m, hm⟩ => p1 m hm)
    let g : Fin D ⊕ (Fin 3 ⊕ μ) → EV (D + 2) := Sum.elim (fun i => H (C.tri l i)) fun r => KF C (TR T') H ph s th ε κ w (.inr (l, r))
    let X := Finset.univ.filter fun i => g i ⬝ᵥ y = 0
    have cX : X.card ≤ D := by
      have four := ti' A l y0 h1 h2 s0 (fun r => hy _) (Finset.univ.filter fun i => H (C.tri l i) ⬝ᵥ y = 0) (Finset.univ.filter fun r => KF C (TR T') H ph s th ε κ w (.inr (l, r)) ⬝ᵥ y = 0)
        ⟨r0, by simp [hr]⟩ (fun i hi => (Finset.mem_filter.1 hi).2) (fun r hr => (Finset.mem_filter.1 hr).2)
      refine le_trans ?_ four
      rw [← Finset.card_disjSum]
      refine Finset.card_le_card fun i hi => ?_
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases i with i | r
      · rw [Finset.inl_mem_disjSum, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
    obtain ⟨z, z1, z2⟩ := moreB g X (by omega) y0
    have z1' : ∀ i, g i ⬝ᵥ y = 0 → g i ⬝ᵥ z = 0 := fun i hi => z1 i (by simp [X, hi])
    obtain ⟨d, hd⟩ := hx z (by
      rintro ((_ | n) | ⟨l', r⟩) hp
      · exact absurd hp php.ne'
      · by_cases k : ∃ i, C.tri l i = n
        · obtain ⟨i, rfl⟩ := k; exact z1' (.inl i) hp
        · push Not at k; have := off n k; have hp' : H n ⬝ᵥ y = 0 := hp; linarith
      · by_cases k : l' = l
        · subst k; exact z1' (.inr r) hp
        · obtain ⟨i, hi⟩ : ∃ i, ∀ i', C.tri l i' ≠ C.tri l' i := by
            by_contra hc; push Not at hc; exact k (C.other hc)
          have a1 := sma A l' r y0 h1 h2 hp.le s0
          have a2 := off _ hi
          have a3 := Finset.single_le_sum (f := fun i => H (C.tri l' i) ⬝ᵥ y) (fun i _ => h1 _) (Finset.mem_univ i)
          have a3 : H (C.tri l' i) ⬝ᵥ y ≤ ∑ i, H (C.tri l' i) ⬝ᵥ y := a3
          linarith)
    exact z2 d hd
  · push Not at hE
    obtain ⟨cu, cf, u0, f0, hv⟩ := R.comp y h1 h2
    have van : ∀ (z : EV (D + 2)), (∀ p : Option N, KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ y = 0 → KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y := fun z hz =>
      hx z (by rintro (p | ⟨l, r⟩) hp; exacts [hz p hp, absurd hp (hE l r)])
    have nu : ∀ (p : Option N) v, 0 ≤ KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ u v := by rintro (_ | n) v; exacts [(R.up v).le, (R.un n v).1]
    have nf : ∀ (p : Option N) v, 0 ≤ KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ f v := by rintro (_ | n) v; exacts [(R.fp v).ge, (R.fn n v).1]
    have zz : ∀ p : Option N, KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ y = 0 → (∀ v, cu v ≠ 0 → KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ u v = 0) ∧ ∀ b, cf b ≠ 0 → KF C (TR T') H ph s th ε κ w (.inl p) ⬝ᵥ f b = 0 := fun p hp => by
      rw [Rlz.val hv] at hp
      have s1 := fun v (_ : v ∈ Finset.univ) => mul_nonneg (u0 v) (nu p v)
      have s2 := fun v (_ : v ∈ Finset.univ) => mul_nonneg (f0 v) (nf p v)
      obtain ⟨p1, p2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg s1) (Finset.sum_nonneg s2)).1 hp
      exact ⟨fun v hv => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg s1).1 p1 v (Finset.mem_univ v))).resolve_left hv,
        fun v hv => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg s2).1 p2 v (Finset.mem_univ v))).resolve_left hv⟩
    by_cases k : ∃ v, cu v ≠ 0
    · exfalso
      obtain ⟨v, hv0⟩ := k
      obtain ⟨d, hd⟩ := van (u v) fun p hp => (zz p hp).1 v hv0
      have q1 : s ⬝ᵥ u v = d * (s ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      have q2 : cap C H s ω ε v ⬝ᵥ u v = d * (cap C H s ω ε v ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      rw [R.us] at q1
      rw [cap_dot, R.us, Finset.sum_eq_zero fun m _ => (R.un _ v).2.2 ⟨m, rfl⟩, mul_one] at q2
      have d0 : 0 < d := pos_of_mul_pos_left (by linarith) s0.le
      have := mul_pos d0 (hh v)
      have := mul_pos (show 0 < ω by linarith [A.b0, A.om]) A.P.e0
      linarith
    · push Not at k
      by_cases k' : ∃ b, cf b ≠ 0
      · obtain ⟨b, hb⟩ := k'
        obtain ⟨d, hd⟩ := van (f b) fun p hp => (zz p hp).2 b hb
        have q1 : s ⬝ᵥ f b = d * (s ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
        rw [R.fs] at q1
        have d0 : 0 < d := pos_of_mul_pos_left (by linarith) s0.le
        exact ⟨b, d⁻¹, (inv_pos.2 d0).le, by rw [hd, smul_smul, inv_mul_cancel₀ d0.ne', one_smul]⟩
      · push Not at k'
        exact absurd (by rw [hv]; simp [k, k']) y0

/-- the cone of K_y is generated by the bottom vertices and the P_v -/
theorem gen (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) : ∀ y, (∀ p, 0 ≤ KF C (TR T') H ph s th ε κ w p ⬝ᵥ y) → (∀ v, 0 ≤ cap C H s ω ε v ⬝ᵥ y) →
    ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, cap C H s ω ε v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ KF C (TR T') H ph s th ε κ w (rrR C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v := by
  classical
  intro y hA hh
  refine raysB (κ := (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ G) (Sum.elim (KF C (TR T') H ph s th ε κ w) (cap C H s ω ε)) ?_
    (fun y => ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, cap C H s ω ε v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ KF C (TR T') H ph s th ε κ w (rrR C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v)
    ?_ ?_ ?_ ?_ y (by rintro (p | v); exacts [hA p, hh v])
  · intro y hy
    by_contra y0
    have a1 : ∀ n, H n ⬝ᵥ y = 0 := fun n => hy (.inl (.inl (some n)))
    have a2 : ph ⬝ᵥ y = 0 := hy (.inl (.inl none))
    have b1 := R.s_pos (fun n => (a1 n).ge) a2.ge y0
    have b2 := R.s_pos (y := -y) (fun n => by rw [dotProduct_neg, a1, neg_zero]) (by rw [dotProduct_neg, a2, neg_zero]) (neg_ne_zero.2 y0)
    rw [dotProduct_neg] at b2; linarith
  · exact ⟨0, 0, fun _ => le_rfl, fun v => ⟨by simp, fun i => by simp⟩, by simp⟩
  · rintro y y' ⟨a, z, a0, hz, rfl⟩ ⟨a', z', a0', hz', rfl⟩
    refine ⟨a + a', z + z', fun b => add_nonneg (a0 b) (a0' b), fun v => ⟨by rw [Pi.add_apply, dotProduct_add, (hz v).1, (hz' v).1, add_zero], fun i => by
      rw [Pi.add_apply, dotProduct_add]; exact add_nonneg ((hz v).2 i) ((hz' v).2 i)⟩, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  · rintro t y t0 ⟨a, z, a0, hz, rfl⟩
    refine ⟨fun b => t * a b, fun v => t • z v, fun b => mul_nonneg t0 (a0 b), fun v => ⟨by rw [dotProduct_smul, (hz v).1, smul_zero], fun i => by
      rw [dotProduct_smul]; exact mul_nonneg t0 ((hz v).2 i)⟩, ?_⟩
    simp only [smul_add, Finset.smul_sum, smul_smul]
  · intro y y0 hy hx
    by_cases k : ∃ v, cap C H s ω ε v ⬝ᵥ y = 0
    · obtain ⟨v, hv⟩ := k
      refine ⟨0, Pi.single v y, fun _ => le_rfl, fun w => ?_, by simp⟩
      by_cases h : w = v
      · subst h; rw [Pi.single_eq_same]; exact ⟨hv, fun i => hy (.inl _)⟩
      · rw [Pi.single_eq_of_ne h]; simp
    · push Not at k
      obtain ⟨b, d, d0, h⟩ := extr R A y0 (fun p => hy (.inl p)) (fun v => lt_of_le_of_ne (hy (.inr v)) (k v).symm) fun z hz => hx z (by
        rintro (p | v) hp; exacts [hz p hp, absurd hp (k v)])
      refine ⟨Pi.single b d, 0, fun w => ?_, fun v => ⟨by simp, fun i => by simp⟩, ?_⟩
      · by_cases h : w = b
        · subst h; rw [Pi.single_eq_same]; exact d0
        · rw [Pi.single_eq_of_ne h]
      · rw [h, Finset.sum_eq_single b (fun w _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp)]; simp


/-- (b): the list at v is a star with the vertices of σ_v^0, by the path λκ, λ in [0,1] -/
theorem star_v (hD : 2 ≤ D) (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (t0 : ∀ l, th l ⬝ᵥ u (C.e0 l) = 0) (t1 : ∀ l, th l ⬝ᵥ u (C.e1 l) = 1) (v : G) (S0 : Star (hw D ω) (LSR (C.q v) fun a => TR T' (C.ed v a)))
    {δ' : ℝ} (hδ : c1 * δ ≤ δ') (ni : ∀ Θ : Fin D → (Fin 3 ⊕ μ) → EV (D + 2), (∀ a r (m : Fin (D + 1)), |Θ a r m.castSucc| ≤ δ') → (∀ a r, 0 ≤ Θ a r (Fin.last (D + 1)) ∧ Θ a r (Fin.last (D + 1)) ≤ c1) → Ind (hw D ω) (lst (C.q v) (fun a => TR T' (C.ed v a)) Θ)) :
    Star (hw D ω) (sg C (TR T') H s th ε κ w v) ∧ ∀ W, Vtx (hw D ω) (sg C (TR T') H s th ε κ w v) W ↔ Vtx (hw D ω) (LSR (C.q v) fun a => TR T' (C.ed v a)) W := by
  classical
  have w0 : 0 < ω := by linarith [A.b0, A.om]
  let Θ : unitInterval → Fin D → (Fin 3 ⊕ μ) → EV (D + 2) := fun x a r => (x.1 * (κ * eta w r)) • thc C H s ε v (th (C.ed v a))
  have e1 : lst (C.q v) (fun a => TR T' (C.ed v a)) (Θ 1) = sg C (TR T') H s th ε κ w v := by
    funext i; rcases i with m | ⟨a, r⟩
    · rfl
    · show _ - ((1 : unitInterval).1 * (κ * eta w r)) • _ = _
      rw [show ((1 : unitInterval).1 : ℝ) = 1 from rfl, one_mul]; rfl
  have e0 : lst (C.q v) (fun a => TR T' (C.ed v a)) (Θ 0) = LSR (C.q v) fun a => TR T' (C.ed v a) := by
    funext i; rcases i with m | ⟨a, r⟩
    · rfl
    · show LSR _ _ _ - ((0 : unitInterval).1 * (κ * eta w r)) • _ = _
      rw [show ((0 : unitInterval).1 : ℝ) = 0 from rfl, zero_mul, zero_smul, sub_zero]
  have c0 : 0 ≤ c1 := by linarith [A.k0, A.hκ]
  have cx : ∀ (x : unitInterval) r, 0 ≤ x.1 * (κ * eta w r) ∧ x.1 * (κ * eta w r) ≤ c1 := fun x r =>
    ⟨mul_nonneg x.2.1 (A.c r).1, (mul_le_of_le_one_left (A.c r).1 x.2.2).trans (A.c r).2⟩
  have := star_path (h := hw D ω) (p := fun x => lst (C.q v) (fun a => TR T' (C.ed v a)) (Θ x)) (by omega) (fun e => by
      rcases e with m | ⟨a, r⟩
      · exact continuous_const
      · show Continuous fun x : unitInterval => LSR _ _ _ - (x.1 * (κ * eta w r)) • thc C H s ε v (th (C.ed v a)); fun_prop) (by rw [e0]; exact S0) (fun x y => lst_pt w0 _ y) fun x => ni _ (fun a r m => ?_) fun a r => ?_
  · rwa [e1, e0] at this
  · show |(x.1 * (κ * eta w r)) * thc C H s ε v (th (C.ed v a)) m.castSucc| ≤ δ'
    simp only [thc, Fin.lastCases_castSucc]
    rw [abs_mul, abs_of_nonneg (cx x r).1]
    exact (mul_le_mul (cx x r).2 (A.P.mu v _ m).le (abs_nonneg _) c0).trans hδ
  · show 0 ≤ (x.1 * (κ * eta w r)) * thc C H s ε v (th (C.ed v a)) (Fin.last (D + 1)) ∧ (x.1 * (κ * eta w r)) * thc C H s ε v (th (C.ed v a)) (Fin.last (D + 1)) ≤ c1
    simp only [thc, Fin.lastCases_last]
    rw [dc_4 R]
    rcases C.ends v a with e | e
    · have k := t0 (C.ed v a); rw [← e] at k; rw [k, mul_zero]; exact ⟨le_rfl, c0⟩
    · have k := t1 (C.ed v a); rw [← e] at k; rw [k, mul_one]; exact cx x r

/-- (d): the coefficients of σ_v(y) differ from those of σ_v^0 by at most 4κ -/
theorem near_d (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) (t0 : ∀ l, th l ⬝ᵥ u (C.e0 l) = 0) (t1 : ∀ l, th l ⬝ᵥ u (C.e1 l) = 1) (d1 : δ ≤ 1) (v : G) (i j) : |sg C (TR T') H s th ε κ w v i j - LSR (C.q v) (fun a => TR T' (C.ed v a)) i j| ≤ 4 * κ := by
  have k0 := A.k0
  rcases i with m | ⟨a, r⟩
  · rw [show sg C (TR T') H s th ε κ w v (.inl m) j = LSR (C.q v) (fun a => TR T' (C.ed v a)) (.inl m) j from rfl, sub_self, abs_zero]; positivity
  · obtain ⟨n0, n4⟩ := eta_nn A.hw r
    show |(LSR (C.q v) (fun a => TR T' (C.ed v a)) (.inr (a, r)) j - (κ * eta w r) * thc C H s ε v (th (C.ed v a)) j) - LSR (C.q v) (fun a => TR T' (C.ed v a)) (.inr (a, r)) j| ≤ _
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg k0 n0)]
    have h : |thc C H s ε v (th (C.ed v a)) j| ≤ 1 := by
      refine Fin.lastCases ?_ (fun m => ?_) j
      · simp only [thc, Fin.lastCases_last]
        rw [dc_4 R]
        rcases C.ends v a with e | e
        · have := t0 (C.ed v a); rw [← e] at this; rw [this]; norm_num
        · have := t1 (C.ed v a); rw [← e] at this; rw [this]; norm_num
      · simp only [thc, Fin.lastCases_castSucc]
        exact (A.P.mu v _ m).le.trans d1
    have a1 := mul_le_mul_of_nonneg_left n4 k0
    have a2 := mul_le_mul_of_nonneg_left h (mul_nonneg k0 n0)
    linarith

set_option maxHeartbeats 4000000 in
/-- the claims (a), (b), (c) at one point from the parts -/
theorem shapeAt [Nonempty G] (hD : 2 ≤ D) (R : Rlz C H ph s u f) (A : Da C T' H ph s f th ω c1 t δ ε κ w a0 β) {εv : ℝ}
    (st : ∀ v, Star (hw D ω) (sg C (TR T') H s th ε κ w v) ∧ ∀ W, Vtx (hw D ω) (sg C (TR T') H s th ε κ w v) W ↔ Vtx (hw D ω) (LSR (C.q v) fun a => (TR T') (C.ed v a)) W)
    (nr : ∀ v i j, |sg C (TR T') H s th ε κ w v i j - LSR (C.q v) (fun a => (TR T') (C.ed v a)) i j| < εv) [Fintype (PV C (TR T') ω)] : ∃ x : B ⊕ PV C (TR T') ω → EV (D + 2), ShapeAt C (TR T') H ph s f th ε κ w ω εv x := by
  classical
  have e0 := A.P.e0
  have S : ∀ v, Star (cap C H s ω ε v) (fun i => KF C (TR T') H ph s th ε κ w (rrR C v i)) ∧ ∀ W, Vtx (cap C H s ω ε v) (fun i => KF C (TR T') H ph s th ε κ w (rrR C v i)) W ↔ Vtx (hw D ω) (LSR (C.q v) fun a => (TR T') (C.ed v a)) W := fun v => by
    obtain ⟨Λ, hΛ⟩ := Md_equiv R e0 v
    have a1 : ∀ z, cap C H s ω ε v ⬝ᵥ Λ z = ε * (hw D ω ⬝ᵥ z) := fun z => by rw [hw_Md R e0, hΛ]
    have a2 : ∀ i z, KF C (TR T') H ph s th ε κ w (rrR C v i) ⬝ᵥ Λ z = ε * (sg C (TR T') H s th ε κ w v i ⬝ᵥ z) := fun i z => by rw [sg_dot R e0, hΛ]
    exact ⟨star_map (st v).1 Λ e0 (b := fun _ => ε) (fun _ => e0) a1 a2, fun W => (vtx_map Λ e0 (b := fun _ => ε) (fun _ => e0) a1 a2 W).trans ((st v).2 W)⟩
  have ch : ∀ V : PV C (TR T') ω, ∃ y : EV (D + 2), y ≠ 0 ∧ cap C H s ω ε V.1 ⬝ᵥ y = 0 ∧ (∀ i, 0 ≤ KF C (TR T') H ph s th ε κ w (rrR C V.1 i) ⬝ᵥ y) ∧ ∀ i, KF C (TR T') H ph s th ε κ w (rrR C V.1 i) ⬝ᵥ y = 0 ↔ i ∈ V.2.1 := fun V => (((S V.1).2 V.2.1).2 V.2.2).2
  choose q q0 q1 q2 q3 using ch
  let x : B ⊕ PV C (TR T') ω → EV (D + 2) := Sum.elim f q
  have fr := fun V => far R A V.1 (q V) (q0 V) (q1 V).le (q2 V)
  have nn : ∀ o i, 0 ≤ KA C (TR T') H ph s th ε κ w ω o ⬝ᵥ x i := by
    rintro (p | v) (b | V)
    · exact (fzr R A p b).1
    · by_cases k : ∃ i, rrR C V.1 i = p
      · obtain ⟨i, rfl⟩ := k; exact q2 V i
      · push Not at k; exact ((fr V).2.1 p k).le
    · exact (fhp R A v b).le
    · by_cases k : v = V.1
      · subst k; exact (q1 V).ge
      · exact ((fr V).2.2 v k).le
  have tab : ∀ o i, KA C (TR T') H ph s th ε κ w ω o ⬝ᵥ x i = 0 ↔ Ztab C (TR T') ω o i := by
    rintro (p | v) (b | V)
    · exact (fzr R A p b).2
    · constructor
      · intro h
        by_cases k : ∃ i, rrR C V.1 i = p
        · obtain ⟨i, rfl⟩ := k; exact ⟨i, (q3 V i).1 h, rfl⟩
        · push Not at k; exact absurd h ((fr V).2.1 p k).ne'
      · rintro ⟨i, hi, rfl⟩; exact (q3 V i).2 hi
    · exact iff_of_false (fhp R A v b).ne' id
    · constructor
      · intro h; by_contra k; exact ((fr V).2.2 v k).ne' h
      · rintro rfl; exact q1 V
  have php : ∀ V, 0 < ph ⬝ᵥ q V := fun V => (fr V).2.1 (.inl none) (by rintro (m | ⟨a, r⟩) <;> simp [rrR])
  have sx : ∀ i, 0 < s ⬝ᵥ x i := by
    rintro (b | V)
    · show 0 < s ⬝ᵥ f b; rw [R.fs]; exact one_pos
    · exact (fr V).1
  have sp : ∀ v i, ∃ V : PV C (TR T') ω, V.1 = v ∧ i ∈ V.2.1 := fun v i => by
    obtain ⟨W, h1, h2⟩ := star_vtx (S v).1 (by omega) i
    exact ⟨⟨v, W, ((S v).2 W).1 h1⟩, rfl, h2⟩
  -- the tight forms at a vertex of P_v are independent
  have li : ∀ V : PV C (TR T') ω, LinearIndependent ℝ fun o' : {o' // KA C (TR T') H ph s th ε κ w ω o' ⬝ᵥ x (.inr V) = 0} => KA C (TR T') H ph s th ε κ w ω o'.1 := fun V => by
    have l0 := star_li (S V.1).1 (V := V.2.1) (q0 V) ⟨q1 V, q2 V, fun i hi => (q3 V i).2 hi⟩
    let nm : Option V.2.1 → (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ G := fun o => o.elim (.inr V.1) fun i => .inl (rrR C V.1 i.1)
    have hn : ∀ o' : {o' // KA C (TR T') H ph s th ε κ w ω o' ⬝ᵥ x (.inr V) = 0}, ∃ k, nm k = o'.1 := by
      rintro ⟨p | v, h⟩
      · obtain ⟨i, hi, e⟩ := (tab _ _).1 h; exact ⟨some ⟨i, hi⟩, congrArg Sum.inl e⟩
      · have : v = V.1 := (tab _ _).1 h; exact ⟨none, congrArg Sum.inr this.symm⟩
    choose g hg using hn
    have gi : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
    have := l0.comp g gi
    have e : (fun o' : {o' // KA C (TR T') H ph s th ε κ w ω o' ⬝ᵥ x (.inr V) = 0} => KA C (TR T') H ph s th ε κ w ω o'.1) = fam (cap C H s ω ε V.1) (fun i => KF C (TR T') H ph s th ε κ w (rrR C V.1 i)) V.2.1 ∘ g := funext fun o' => by
      show KA C (TR T') H ph s th ε κ w ω o'.1 = fam _ _ _ (g o')
      rw [← hg o']
      rcases g o' with _ | i <;> rfl
    rw [e]; exact this
  have pol : Pol x (KA C (TR T') H ph s th ε κ w ω) := by
    refine pol_of nn ⟨s, sx⟩ (fun y hy => ?_) ?_ ?_ (.inl (.inl none)) ?_ (fun y hy => R.k0 y fun b => hy (.inl b) (R.fp b)) ?_
    · obtain ⟨a, z, a0, hz, e⟩ := gen R A y (fun p => hy (.inl p)) fun v => hy (.inr v)
      have gz : ∀ v, ∃ c : PV C (TR T') ω → ℝ, (∀ V, 0 ≤ c V) ∧ z v = ∑ V, c V • q V := fun v => by
        letI : Fintype {W // Vtx (cap C H s ω ε v) (fun i => KF C (TR T') H ph s th ε κ w (rrR C v i)) W} := Fintype.ofFinite _
        obtain ⟨c, c0, hc⟩ := star_gen (S v).1 (fun W => q ⟨v, W.1, ((S v).2 _).1 W.2⟩) (fun W => ⟨q0 ⟨v, W.1, ((S v).2 _).1 W.2⟩, q1 ⟨v, W.1, ((S v).2 _).1 W.2⟩, q2 ⟨v, W.1, ((S v).2 _).1 W.2⟩, q3 ⟨v, W.1, ((S v).2 _).1 W.2⟩⟩) (z v) (hz v).1 (hz v).2
        let g : {W // Vtx (cap C H s ω ε v) (fun i => KF C (TR T') H ph s th ε κ w (rrR C v i)) W} → PV C (TR T') ω := fun W => ⟨v, W.1, ((S v).2 _).1 W.2⟩
        refine ⟨fun V => ∑ W, if g W = V then c W else 0, fun V => Finset.sum_nonneg fun W _ => by split_ifs; exacts [c0 W, le_rfl], ?_⟩
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm, hc]
        refine Finset.sum_congr rfl fun W _ => ?_
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl
      choose c c0 hc using gz
      refine ⟨Sum.elim a fun V => ∑ v, c v V, ?_, ?_⟩
      · rintro (b | V); exacts [a0 b, Finset.sum_nonneg fun v _ => c0 v V]
      · rw [Fintype.sum_sum_type, e]
        refine congrArg₂ _ rfl ?_
        simp only [Sum.elim_inr, x, Finset.sum_smul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => hc v
    · rintro (b | V) (b' | V') h
      · exact congrArg _ (C.fi b b' fun n hn => (tab (.inl (.inl (some n))) (.inl b')).1 (h _ ((tab (.inl (.inl (some n))) (.inl b)).2 hn)))
      · exact absurd (h (.inl (.inl none)) (R.fp b)) (php V').ne'
      · exact absurd (h (.inr V.1) (q1 V)) (fhp R A _ _).ne'
      · have e : V.1 = V'.1 := (tab (.inr V.1) (.inr V')).1 (h (.inr V.1) (q1 V))
        obtain ⟨v, W, hW⟩ := V
        obtain ⟨v', W', hW'⟩ := V'
        obtain rfl : v = v' := e
        have sub : W ⊆ W' := fun i hi => (q3 ⟨v, W', hW'⟩ i).1 (h (.inl (rrR C v i)) ((q3 ⟨v, W, hW⟩ i).2 hi))
        obtain rfl : W = W' := Finset.eq_of_subset_of_card_le sub (by have := hW.1; have := hW'.1; omega)
        rfl
    · rintro (b | V) y hy
      · exact R.fk b y fun n hn => hy (.inl (.inl (some n))) ((R.fn n b).2.2 hn)
      · exact star_line (S V.1).1 V.2.2.1 (q0 V) ⟨q1 V, q2 V, fun i hi => (q3 V i).2 hi⟩ (hy (.inr V.1) (q1 V)) fun i hi => hy (.inl (rrR C V.1 i)) ((q3 V i).2 hi)
    · obtain ⟨V, -⟩ := sp (Classical.arbitrary G) (.inl 0); exact ⟨.inr V, php V⟩
    · rintro (p | v) hp
      · obtain ⟨v, i, rfl⟩ : ∃ v i, rrR C v i = p := by
          rcases p with (_ | n) | ⟨l, r⟩
          · exact absurd rfl hp
          · obtain ⟨v, m, rfl⟩ := C.cov n; exact ⟨v, .inl m, rfl⟩
          · obtain ⟨a, ha⟩ := C.at0 l; exact ⟨C.e0 l, .inr (a, r), by simp only [rrR, ha]⟩
        obtain ⟨V, rfl, hi⟩ := sp v i
        exact ⟨.inr V, (q3 V i).2 hi, li V⟩
      · obtain ⟨V, rfl, -⟩ := sp v (.inl 0)
        exact ⟨.inr V, q1 V, li V⟩
  refine ⟨x, fun b => rfl, pol, tab, S, fun v => ⟨fun z z0 hz => (far R A v z z0 hz.1 hz.2).1, (S v).1.up⟩, fun v v' z hv h1 h2 => ?_, fun v z => ⟨fun h => ⟨le_antisymm h.1.1 (h.2 (.inr v)), h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, ?_⟩⟩, fun v z z0 hz => (far R A v z z0 hz.1 hz.2).2,
    fun v => ⟨hw_Md R e0 v, sg_dot R e0 v, nr v⟩⟩
  · by_contra z0; exact not_lt.2 h2.1 ((far R A v z z0 h1.1 h1.2).2.2 v' hv)
  · by_cases z0 : z = 0
    · intro o; rw [z0, dotProduct_zero]
    · obtain ⟨-, a1, a2⟩ := far R A v z z0 h.1.le h.2
      rintro (p | v')
      · by_cases k : ∃ i, rrR C v i = p
        · obtain ⟨i, rfl⟩ := k; exact h.2 i
        · push Not at k; exact (a1 p k).le
      · by_cases k : v' = v
        · subst k; exact h.1.ge
        · exact (a2 v' k).le

end point

end MarkedFacetsShort.SectionPolytope.Sh

namespace MarkedFacetsShort.SectionPolytope

open Sh
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PLM3

variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {β : ℝ}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem shape [Nonempty G] (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y))
    (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (pr : ∀ a, Reg E0 H0 fun y => phy y a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (_ur : ∀ v a, Reg E0 H0 fun y => uy y v a) (fr : ∀ b a, Reg E0 H0 fun y => fy y b a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (hw' : ∀ y m, |wy y m| ≤ 1)
    {T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {ω' : ℕ} {a0 κ0 : ℝ} (lo : ∀ l r i, a0 ≤ T' l r i) (_h01 : κ0 ≤ 1) (hκ0 : KapOK (fun l r i => (T' l r i : ℝ)) κ0) (β0 : 0 < β) (hβ : 1 + 4 * κ0 < a0 * β) (om : 2 * β < (ω' : ℝ))
    {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ κ0) {εv : ℝ} (hε : 8 * κ < εv) (gd : ∀ v, GoodWith εv (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) [Fintype (PV C (fun l r i => (T' l r i : ℝ)) (ω' : ℝ))] :
    ∃ ε : Basic E0 H0 → ℝ, Small ε ∧ ∀ y, ∃ x, ShapeAt C (fun l r i => (T' l r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ (wy y) ω' εv x := by
  classical
  obtain ⟨ρ, ρ0, sT⟩ := hκ0
  have a00 : 0 < a0 := pos_of_mul_pos_left (by linarith : 0 < a0 * β) β0.le
  have Tp : ∀ l r i, 0 < T' l r i := fun l r i => by have := a00.trans_le (lo l r i); exact_mod_cast this
  -- the rational numbers c1 and t
  obtain ⟨c1, c2, c3⟩ : ∃ c1 : ℚ, 4 * κ < c1 ∧ (c1 : ℝ) < 4 * κ + min (ρ / 2) ((a0 * β - (1 + 4 * κ0)) / 2) := exists_rat_btwn (by
    have : 0 < min (ρ / 2) ((a0 * β - (1 + 4 * κ0)) / 2) := lt_min (by linarith) (by linarith)
    linarith)
  have c4 : (c1 : ℝ) < 4 * κ + ρ / 2 := c3.trans_le (by linarith [min_le_left (ρ / 2) ((a0 * β - (1 + 4 * κ0)) / 2)])
  have c5 : (c1 : ℝ) < 4 * κ + (a0 * β - (1 + 4 * κ0)) / 2 := c3.trans_le (by linarith [min_le_right (ρ / 2) ((a0 * β - (1 + 4 * κ0)) / 2)])
  have c10 : (0 : ℝ) < c1 := by linarith
  obtain ⟨t, tp, t2⟩ : ∃ t : ℚ, (0 : ℝ) < t ∧ (t : ℝ) < min (ρ / 2) ((a0 * β - (1 + 4 * κ0)) / 2) / c1 := exists_rat_btwn (div_pos (lt_min (by linarith) (by linarith)) c10)
  rw [lt_div_iff₀ c10] at t2
  have t3 : (c1 : ℝ) * t < ρ / 2 := by rw [mul_comm]; exact t2.trans_le (min_le_left _ _)
  have t4 : (c1 : ℝ) * t < (a0 * β - (1 + 4 * κ0)) / 2 := by rw [mul_comm]; exact t2.trans_le (min_le_right _ _)
  have sT1 : ∀ l b, (∀ r, 1 - (c1 : ℝ) * t ≤ b r ∧ b r ≤ 1 + (c1 : ℝ) * (1 + t)) → Simp (TR T' l) b := fun l b hb => sT l b fun r => ⟨by linarith [(hb r).1], by have := (hb r).2; rw [mul_add, mul_one] at this; linarith⟩
  have p1 : (0 : ℝ) < (c1 : ℝ) * t := mul_pos c10 tp
  have hβ1 : 1 + (c1 : ℝ) * (1 + t) ≤ a0 * β := by rw [mul_add, mul_one]; linarith
  -- the number δ for all v
  have ni := fun v => near_ind (q := C.q v) (τ := fun a => TR T' (C.ed v a)) ⟨C.qi v, C.qa v⟩ a00 (fun a r i => lo _ r i) β0 (c1 := c1) (by rw [mul_add, mul_one] at hβ1; linarith) om fun a b hb => sT1 _ b fun r => ⟨by linarith [(hb r).1], by have := (hb r).2; rw [mul_add, mul_one]; linarith⟩
  choose δv d0 hδ using ni
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v, m ≤ δv v := by
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ δv Finset.univ_nonempty
    exact ⟨δv v, d0 v, fun v' => hv v' (Finset.mem_univ v')⟩
  obtain ⟨δ, d1, d2⟩ : ∃ δ : ℚ, (0 : ℝ) < δ ∧ (δ : ℝ) < min 1 (m / c1) := exists_rat_btwn (lt_min one_pos (div_pos m0 c10))
  have d3 : (c1 : ℝ) * δ ≤ m := by
    have := (d2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ c10] at this; linarith
  obtain ⟨ε, sε, hP⟩ := (cu_below cl R Hr pr sr fr tr t0 t1 Tp ω' (c1 := c1) (t := t) (δ := δ) (by exact_mod_cast c10.le) (by exact_mod_cast tp) (by exact_mod_cast d1)).small
  refine ⟨ε, sε, fun y => ?_⟩
  have A : Da C T' (Hy y) (phy y) (sy y) (fy y) (ty y) ω' c1 t δ (ε y) κ (wy y) a0 β := ⟨hP y (sε.pos y), hw' y, k0.le, c2.le, a00, lo, β0, hβ1, om, tp, sT1⟩
  have nr := near_d (R y) A (t0 y) (t1 y) (d2.trans_le (min_le_left _ _)).le
  exact shapeAt hD (R y) A (fun v => star_v hD (R y) A (t0 y) (t1 y) v (gd v).1 (d3.trans (hm v)) (hδ v)) fun v i j => (nr v i j).trans_lt (by linarith)

end MarkedFacetsShort.SectionPolytope
