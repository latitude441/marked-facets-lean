/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowStarA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `onf`: The vertex ν = f_ν is on the facet i: 1 + m^i·f_ν = 0. `IsVert`: f lists the vertices of the polytope Φ, each of them once. `IsVtx`: At the star m0 they list the vertices of Φ, and for m near m0 the point F m ν is on the facets i that contain ν at the star. `Frame`: B is the inverse of the map (c,f,t) ↦ e + h(e)u_0 + t u_0. hB: h∘B = -t. inn: the point c = 1, f = 0 is an inner point of Φ. cpos: Φ lies in c > 0. up: p_i(u_0) > 0. m1: the coefficient of p_i at f_1 is not 0.

=== STATEMENTS
* StarPoly.strict : The linear function n has its only minimum on the polytope at the vertex ν
* StarPoly.ran : The points f_ν are exactly the vertices (extreme points) of the polytope
* StarPoly.uniq : a vertex is the only point on its facets
* StarPoly.equiv : The facts do not depend on the names of the vertices
* vert_poly : The five facts at the star, for any list of the vertices
* vtx_poly : The five facts and the continuity of the vertices, for all m near the star
* Frame.coord : (eq:starcoord): in the coordinates the star is h = -t, p_i = a_i (c + m^i·f + s_i t) with a_i, s_i > 0
-/

/-! # Marked facet steps: window star b

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

section vtx

variable {r : ℕ} {I : Type}

theorem slice_convex (m : I → FV r) : Convex ℝ (slice m) := by
  intro f hf g hg a b ha hb hab i
  have h1 := mul_nonneg ha (hf i); have h2 := mul_nonneg hb (hg i)
  rw [dt_lin, map_add, map_smul, map_smul, ← dt_lin, ← dt_lin, smul_eq_mul, smul_eq_mul]
  have e : 1 + (a * dt (m i) f + b * dt (m i) g) = a * (1 + dt (m i) f) + b * (1 + dt (m i) g) := by linear_combination -hab
  rw [e]; exact add_nonneg h1 h2

variable {V : Type} [Fintype V] {m : I → FV r} {f : V → FV r} {inc : V → I → Prop}

theorem StarPoly.inj (P : StarPoly m f inc) : Function.Injective f := fun ν ν' e => by
  by_contra q
  obtain ⟨n, hn⟩ := P.vert ν
  have := hn ν' (Ne.symm q); rw [e] at this; exact lt_irrefl _ this

theorem StarPoly.mem (P : StarPoly m f inc) (ν : V) : f ν ∈ slice m := fun i => (P.tab i ν).1

/-- the linear function n has its only minimum on the polytope at the vertex ν -/
theorem StarPoly.strict (P : StarPoly m f inc) (ν : V) : ∃ n : FV r, ∀ x ∈ slice m, dt n (f ν) ≤ dt n x ∧ (dt n x = dt n (f ν) → x = f ν) := by
  obtain ⟨n, hn⟩ := P.vert ν
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨a, a0, a1, e⟩ := P.gen 1 x hx
  have le : ∀ ν', dt n (f ν) ≤ dt n (f ν') := fun ν' => by by_cases q : ν' = ν; exacts [q ▸ le_rfl, (hn ν' q).le]
  have d : dt n x - dt n (f ν) = ∑ ν', a ν' * (dt n (f ν') - dt n (f ν)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← a1, one_mul, e, dt_lin, map_sum]
    congr 1; exact Finset.sum_congr rfl fun ν' _ => by rw [map_smul]; rfl
  have nn : ∀ ν' ∈ Finset.univ, 0 ≤ a ν' * (dt n (f ν') - dt n (f ν)) := fun ν' _ => mul_nonneg (a0 ν') (sub_nonneg.2 (le ν'))
  refine ⟨sub_nonneg.1 (d ▸ Finset.sum_nonneg nn), fun q => ?_⟩
  rw [q, sub_self] at d
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 d.symm
  have z' : ∀ ν', ν' ≠ ν → a ν' = 0 := fun ν' h => (mul_eq_zero.1 (z ν' (Finset.mem_univ _))).resolve_right (sub_pos.2 (hn ν' h)).ne'
  have b1 : a ν = 1 := by rw [a1]; exact (Finset.sum_eq_single ν (fun ν' _ h => z' ν' h) fun h => absurd (Finset.mem_univ _) h).symm
  rw [e, Finset.sum_eq_single ν (fun ν' _ h => by rw [z' ν' h, zero_smul]) fun h => absurd (Finset.mem_univ _) h, b1, one_smul]

/-- the points f_ν are exactly the vertices (extreme points) of the polytope -/
theorem StarPoly.ran (P : StarPoly m f inc) : Set.range f = (slice m).extremePoints ℝ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ν, rfl⟩
    obtain ⟨n, hn⟩ := P.strict ν
    rw [mem_extremePoints]
    refine ⟨P.mem ν, fun x hx y hy hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    have e2 := congrArg (dtl n) e
    rw [map_add, map_smul, map_smul, ← dt_lin, ← dt_lin, ← dt_lin, smul_eq_mul, smul_eq_mul] at e2
    have h1 := (hn x hx).1; have h2 := (hn y hy).1
    have k1 := mul_nonneg a0.le (sub_nonneg.2 h1); have k2 := mul_nonneg b0.le (sub_nonneg.2 h2)
    have s : a * (dt n x - dt n (f ν)) + b * (dt n y - dt n (f ν)) = 0 := by linear_combination e2 - dt n (f ν) * ab
    refine ⟨(hn x hx).2 ?_, (hn y hy).2 ?_⟩
    · have := (mul_eq_zero.1 (by linarith : a * (dt n x - dt n (f ν)) = 0)).resolve_left a0.ne'; linarith
    · have := (mul_eq_zero.1 (by linarith : b * (dt n y - dt n (f ν)) = 0)).resolve_left b0.ne'; linarith
  · have e : slice m = convexHull ℝ (Set.range f) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨a, a0, a1, e⟩ := P.gen 1 x hx
        rw [e]
        exact (convex_convexHull ℝ _).sum_mem (fun ν _ => a0 ν) a1.symm fun ν _ => subset_convexHull ℝ _ ⟨ν, rfl⟩
      · exact convexHull_min (by rintro _ ⟨ν, rfl⟩; exact P.mem ν) (slice_convex m)
    rw [e]; exact extremePoints_convexHull_subset

/-- a vertex is the only point on its facets -/
theorem StarPoly.uniq [Finite I] (P : StarPoly m f inc) (ν : V) {g : FV r} (hg : ∀ i, inc ν i → 1 + dt (m i) g = 0) : g = f ν := by
  obtain ⟨n, hn⟩ := P.strict ν
  have v : ∀ i (τ : ℝ), 1 + dt (m i) (f ν + τ • (g - f ν)) = (1 - τ) * (1 + dt (m i) (f ν)) + τ * (1 + dt (m i) g) := fun i τ => by
    simp only [dt_lin, map_add, map_smul, map_sub, smul_eq_mul]; ring
  have E : ∀ᶠ τ : ℝ in 𝓝 0, f ν + τ • (g - f ν) ∈ slice m := by
    refine eventually_all.2 fun i => ?_
    by_cases q : inc ν i
    · exact Eventually.of_forall fun τ => by rw [v, hg i q, (P.tab i ν).2.2 q]; simp
    · have p := lt_of_le_of_ne (P.tab i ν).1 fun e => q ((P.tab i ν).2.1 e.symm)
      have c : Continuous fun τ : ℝ => (1 - τ) * (1 + dt (m i) (f ν)) + τ * (1 + dt (m i) g) := by fun_prop
      exact (c.continuousAt.eventually (lt_mem_nhds (by simpa using p))).mono fun τ h => by rw [v]; exact h.le
  obtain ⟨u, u0, hu⟩ := Metric.eventually_nhds_iff.1 E
  have a1 := hu (y := u / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have a2 := hu (y := -(u / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  have b1 := (hn _ a1).1; have b2 := (hn _ a2).1
  have w : ∀ τ : ℝ, dt n (f ν + τ • (g - f ν)) = dt n (f ν) + τ * dt n (g - f ν) := fun τ => by simp only [dt_lin, map_add, map_smul, smul_eq_mul]
  have z := (hn _ a1).2 (by rw [w] at b1 b2 ⊢; linarith)
  have := add_eq_left.1 z
  rw [smul_eq_zero, or_iff_right (by linarith : u / 2 ≠ 0 |> fun h => h)] at this
  exact sub_eq_zero.1 this

/-- the vertex ν = f_ν is on the facet i: 1 + m^i·f_ν = 0 -/
def onf {V : Type} (m : I → FV r) (f : V → FV r) (ν : V) (i : I) : Prop := 1 + dt (m i) (f ν) = 0

/-- the facts do not depend on the names of the vertices -/
theorem StarPoly.equiv {V' : Type} [Fintype V'] (P : StarPoly m f inc) (e : V' ≃ V) : StarPoly m (fun ν => f (e ν)) fun ν i => inc (e ν) i := by
  refine ⟨fun i ν => P.tab i (e ν), fun c g h => ?_, fun ν => ?_, fun i i' h => ?_, fun i ν => ?_⟩
  · obtain ⟨a, a0, a1, a2⟩ := P.gen c g h
    exact ⟨fun ν => a (e ν), fun ν => a0 _, by rw [a1]; exact (Equiv.sum_comp e a).symm, by rw [a2]; exact (Equiv.sum_comp e fun ν => a ν • f ν).symm⟩
  · obtain ⟨n, hn⟩ := P.vert (e ν); exact ⟨n, fun ν' h => hn _ fun q => h (e.injective q)⟩
  · obtain ⟨ν, h1, h2⟩ := P.apart i i' h; exact ⟨e.symm ν, by simpa using h1, by simpa using h2⟩
  · obtain ⟨ν', h1, h2⟩ := P.two i (e ν); exact ⟨e.symm ν', fun q => h1 (by rw [← q]; simp), by simpa using h2⟩

/-- f lists the vertices of the polytope Φ, each of them once -/
structure IsVert (m : I → FV r) (f : V → FV r) : Prop where
  inj : Function.Injective f
  ran : Set.range f = (slice m).extremePoints ℝ

/-- at the star m0 they list the vertices of Φ, and for m near m0 the point F m ν is on the facets i that contain ν at the star -/
structure IsVtx (m0 : I → FV r) (F : (I → FV r) → V → FV r) : Prop extends IsVert m0 (F m0) where
  near : ∀ᶠ m in 𝓝 m0, ∀ ν i, onf m0 (F m0) ν i → 1 + dt (m i) (F m ν) = 0

theorem IsVert.equiv {V0 : Type} [Fintype V0] {f0 : V0 → FV r} {inc0 : V0 → I → Prop} (P : StarPoly m f0 inc0) (H : IsVert m f) : ∃ e : V ≃ V0, ∀ ν, f0 (e ν) = f ν := by
  have h : ∀ ν, ∃ ν0, f0 ν0 = f ν := fun ν => by
    have : f ν ∈ Set.range f0 := by rw [P.ran, ← H.ran]; exact ⟨ν, rfl⟩
    exact this
  choose e he using h
  refine ⟨Equiv.ofBijective e ⟨fun a b q => H.inj (by rw [← he, ← he, q]), fun ν0 => ?_⟩, he⟩
  have : f0 ν0 ∈ Set.range f := by rw [H.ran, ← P.ran]; exact ⟨ν0, rfl⟩
  obtain ⟨ν, hν⟩ := this
  exact ⟨ν, P.inj (by rw [he, hν])⟩

/-- the five facts at the star, for any list of the vertices -/
theorem vert_poly [Fintype I] {s : I → ℝ} (S : StarCoord m s) (H : IsVert m f) : StarPoly m f (onf m f) := by
  obtain ⟨V0, _, inc0, F0, h⟩ := star_poly S
  have P := h.self_of_nhds.1
  obtain ⟨e, he⟩ := H.equiv P
  have Q := P.equiv e
  have e1 : (fun ν => F0 m (e ν)) = f := funext he
  have e2 : (fun ν i => inc0 (e ν) i) = onf m f := by funext ν i; rw [← eq_iff_iff.2 (P.tab i (e ν)).2, he]; rfl
  rw [e1, e2] at Q; exact Q

/-- the five facts and the continuity of the vertices, for all m near the star -/
theorem vtx_poly [Fintype I] {m0 : I → FV r} {s : I → ℝ} (S : StarCoord m0 s) {F : (I → FV r) → V → FV r} (H : IsVtx m0 F) :
    ∀ᶠ m in 𝓝 m0, StarPoly m (F m) (onf m0 (F m0)) ∧ ContinuousAt F m := by
  obtain ⟨V0, _, inc0, F0, h⟩ := star_poly S
  have P := h.self_of_nhds.1
  obtain ⟨e, he⟩ := H.toIsVert.equiv P
  have e2 : (fun ν i => inc0 (e ν) i) = onf m0 (F m0) := by funext ν i; rw [← eq_iff_iff.2 (P.tab i (e ν)).2, he]; rfl
  have k : ∀ᶠ m in 𝓝 m0, F m = fun ν => F0 m (e ν) := by
    filter_upwards [h, H.near] with m h1 h2
    funext ν
    exact h1.1.uniq (e ν) fun i hi => h2 ν i (by rw [← e2]; exact hi)
  filter_upwards [h, k, k.eventually_nhds] with m h1 h2 h3
  refine ⟨?_, ?_⟩
  · have Q := h1.1.equiv e
    rw [e2, ← h2] at Q; exact Q
  · have c : ContinuousAt (fun m ν => F0 m (e ν)) m := continuousAt_pi.2 fun ν => continuousAt_pi.1 h1.2 (e ν)
    exact c.congr (h3.mono fun _ h => h.symm)

end vtx

section frame

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Type} [Fintype I]

/-- B is the inverse of the map (c,f,t) ↦ e + h(e)u_0 + t u_0. hB: h∘B = -t. inn: the point c = 1, f = 0 is an inner point of Φ. cpos: Φ lies in c > 0. up: p_i(u_0) > 0. m1: the coefficient of p_i at f_1 is not 0. -/
structure Frame (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) (h : E →L[ℝ] ℝ) (p : I → E →L[ℝ] ℝ) : Prop where
  hB : ∀ v, h (B.symm v) = -v.2.2
  inn : ∀ i, 0 < p i (B.symm (1, 0, 0))
  cpos : ∀ y, y ≠ 0 → h y = 0 → (∀ i, 0 ≤ p i y) → 0 < (B y).1
  up : ∀ i, 0 < p i (B.symm (0, 0, 1))
  m1 : ∀ i, p i (B.symm (0, (Pi.single 0 1, 0), 0)) ≠ 0

theorem Frame.hz {B : E ≃ₗ[ℝ] ℝ × FV r × ℝ} {h : E →L[ℝ] ℝ} {p : I → E →L[ℝ] ℝ} (H : Frame B h p) : h = PaperM.hz B := by
  ext v; obtain ⟨w, rfl⟩ := B.symm.surjective v; rw [H.hB, hz_app]

/-- (eq:starcoord): in the coordinates the star is h = -t, p_i = a_i (c + m^i·f + s_i t) with a_i, s_i > 0 -/
theorem Frame.coord {B : E ≃ₗ[ℝ] ℝ × FV r × ℝ} {h : E →L[ℝ] ℝ} {p : I → E →L[ℝ] ℝ} (H : Frame B h p) (S : IsStar (h : E →ₗ[ℝ] ℝ) fun i => (p i : E →ₗ[ℝ] ℝ)) :
    StarCoord (fun i => (par B (p i)).1) fun i => (par B (p i)).2 := by
  have e1 : (h : E →ₗ[ℝ] ℝ) ∘ₗ B.symm.toLinearMap = hco := LinearMap.ext fun v => H.hB v
  have e2 : ∀ i, (p i : E →ₗ[ℝ] ℝ) ∘ₗ B.symm.toLinearMap = p i (B.symm (1, 0, 0)) • pco (par B (p i)).1 (par B (p i)).2 := fun i => LinearMap.ext fun v => by
    show p i (B.symm v) = _ * _
    conv_lhs => rw [← qf_par B (H.inn i).ne']
    rw [qf_app, pco_app]; congr 1; unfold dt; rw [Fin.sum_univ_three]; ring
  have S2 := isStar_comp B S
  rw [e1] at S2; simp only [e2] at S2
  refine ⟨isStar_scale H.inn S2, fun y y0 h1 h2 => ?_, fun i => div_pos (H.up i) (H.inn i), fun i => div_ne_zero (H.m1 i) (H.inn i).ne'⟩
  have := H.cpos (B.symm y) (by simpa using y0) (by rw [H.hB]; exact h1) fun i => by
    have := LinearMap.congr_fun (e2 i) y
    have e : p i (B.symm y) = p i (B.symm (1, 0, 0)) * pco (par B (p i)).1 (par B (p i)).2 y := this
    rw [e]; exact mul_nonneg (H.inn i).le (h2 i)
  simpa using this

end frame

end PaperM
