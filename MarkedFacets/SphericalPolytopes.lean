/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Hypersurfaces
public import MarkedFacets.MarkedPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A spherical d-polytope is K ∩ S^d for a pointed polyhedral cone K that spans ℝ^{d+1}. The non-zero generators of K have a convex hull without 0, since K is pointed. So a linear form h is positive on them. Complete h to a linear bijection T
with first coordinate h. The points (T a)_2 / h(a) for the generators a span a polytope; let u list its extreme points. By Krein and Milman K = {x | T x = t (1, y), t ≥ 0, y ∈ conv u}. This is `spherical_param`. Conversely the cone over a polytope is such a K (`sph_spherical`).
A linear form that is ≥ 0 on K is an affine function that is ≥ 0 at the points of u, and its zero set in K is the cone over the convex hull of the vertices where it is 0 (`hull_zero`). So the face lattices are isomorphic (`faceIso`).
An isomorphism of face lattices takes the atoms, which are the vertices, to the atoms, and it is given by the bijection of the vertices (`combIso_of_orderIso`).
A facet Z spans a space of dimension d: otherwise a form f' vanishes on Z and is no multiple of the form f of the facet; f' - c f, with c the least quotient f'/f at the other vertices, is ≥ 0 and vanishes at Z and at one more vertex, so it vanishes everywhere, a contradiction.
In the same way the least face Z' that contains a face Z properly has one dimension more than Z. So each vertex of a face F is in a face of F of each dimension up to that of F (`face_of_rank`).

=== FIDELITY
Printed (Chen and Padrol, Scribability problems for polytopes, arXiv:1508.03537v2, Section 2): "A convex cone is pointed if it does not contain any linear subspace"; "polyhedral if it is the conical hull of finitely many vectors"; "The light cone of L^{1,d} is the pointed convex cone
L := {x | ⟨x, x⟩ ≤ 0, x_0 ≥ 0}"; "S^d = {x ∈ R^{d+1} | ‖x‖_2 = 1}"; "Every pointed polyhedral cone K corresponds to a spherical polytope P given by P = K ∩ S^d, and every spherical polytope arises this way"; "The light cone appears as a spherical cap B := L ∩ S^d";
"hom(P) := {(λ, λx) | x ∈ P, λ ≥ 0}"; "K' is combinatorially equivalent to K if their face lattices are isomorphic. In this case, we also say that K' is a realization of K."
Lean: `IsPolyhedralCone`, `lightCone`, `sphere`, `ball`, `IsSphericalPolytope` (with a cone that spans the space, since a d-polytope is meant), `IsSphericalFace` (zero sets in P of the linear forms that are ≥ 0 on P; the empty face and P are faces), `SameType` (an order isomorphism of the face lattices).
Fidelity. The theorems of this file are steps of the proof: they carry a spherical polytope to a polytope in ℝ^d. They are no printed statements. The definitions were read together with the theorems of `Scribability.lean`.

=== STATEMENTS
`spherical_param` `sph_spherical` `faceIso` `combIso_of_orderIso` `finrank_facet` `finrank_step` `face_of_rank`
-/

open MarkedFacets.Challenge Module

namespace MarkedFacets.Marked

variable {d : ℕ}

/-! ## Definitions of Chen and Padrol -/

/-- The scalar product `⟨x, y⟩ = - x_0 y_0 + x_1 y_1 + ⋯ + x_d y_d`; the first factor of `ℝ × ℝ^d` holds `x_0`. -/
def lorentz (x y : ℝ × (Fin d → ℝ)) : ℝ := -(x.1 * y.1) + ∑ k, x.2 k * y.2 k

/-- the light cone -/
def lightCone (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := {x | lorentz x x ≤ 0 ∧ 0 ≤ x.1}

/-- the unit sphere `S^d` of `ℝ^{d+1}` -/
def sphere (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := {x | x.1 ^ 2 + ∑ k, x.2 k ^ 2 = 1}

/-- the spherical cap `B` -/
def ball (d : ℕ) : Set (ℝ × (Fin d → ℝ)) := lightCone d ∩ sphere d

/-- the conical hull of finitely many vectors -/
def IsPolyhedralCone (K : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ A : Finset (ℝ × (Fin d → ℝ)), K = {x | ∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a ∈ A, c a • a}

/-- A spherical `d`-polytope: the intersection of `S^d` with a pointed polyhedral cone that spans `ℝ^{d+1}`. -/
def IsSphericalPolytope (P : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ K, IsPolyhedralCone K ∧ (∀ x, x ∈ K → -x ∈ K → x = 0) ∧ Submodule.span ℝ K = ⊤ ∧ P = K ∩ sphere d

/-- The faces of a spherical polytope: a linear form is `≥ 0` on `P`, and the face is the set where it is `0`. The empty set and `P` are faces. -/
def IsSphericalFace (P F : Set (ℝ × (Fin d → ℝ))) : Prop := ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ g x) ∧ F = {x | x ∈ P ∧ g x = 0}

/-- The same combinatorial type: the face lattices, ordered by inclusion, are isomorphic. -/
def SameType (P Q : Set (ℝ × (Fin d → ℝ))) : Prop := Nonempty ({F // IsSphericalFace P F} ≃o {F // IsSphericalFace Q F})

/-! ## Forms on points and on the sphere -/

theorem one_comb (y z : Fin d → ℝ) {a b : ℝ} (h : a + b = 1) : ((1, a • y + b • z) : ℝ × (Fin d → ℝ)) = a • (1, y) + b • (1, z) := by
  refine Prod.ext ?_ rfl
  simp [h]

theorem form_coeff (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ) : ∃ (b : ℝ) (a : Fin d → ℝ), ∀ (t : ℝ) (y : Fin d → ℝ), g (t, y) = t * b + ∑ k, a k * y k := by
  refine ⟨g (1, 0), fun k => g (0, Pi.single k 1), fun t y => ?_⟩
  have h1 : ((t, y) : ℝ × (Fin d → ℝ)) = t • (1, 0) + ∑ k, y k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- the linear form of an affine function -/
def formOf (b : ℝ) (a : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := x.1 * b + ∑ k, a k * x.2 k
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]; congr 1; ring; exact Finset.sum_congr rfl fun k _ => by ring

theorem isFace_iff {V : Type} {u : V → Fin d → ℝ} {Z : Set V} : IsFace u Z ↔ ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, (∀ v, 0 ≤ g (1, u v)) ∧ Z = {v | g (1, u v) = 0} := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    exact ⟨formOf b a, fun v => by simpa [formOf] using h v, by simp [formOf]⟩
  · rintro ⟨g, h, rfl⟩
    obtain ⟨b, a, e⟩ := form_coeff g
    exact ⟨b, a, fun v => by simpa [e] using h v, by simp [e]⟩

theorem form_zero {V : Type} {u : V → Fin d → ℝ} (hu : affineSpan ℝ (Set.range u) = ⊤) {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ v, g (1, u v) = 0) : g = 0 := by
  have a : ∀ y, g (1, y) = 0 := fun y => by
    have m : y ∈ affineSpan ℝ (Set.range u) := by rw [hu]; trivial
    refine affineSpan_induction (p := fun y => g (1, y) = 0) m ?_ fun c x y z hx hy hz => ?_
    · rintro _ ⟨v, rfl⟩; exact h v
    · have : ((1, c • (x -ᵥ y) +ᵥ z) : ℝ × (Fin d → ℝ)) = c • ((1, x) - (1, y)) + (1, z) := by
        refine Prod.ext ?_ rfl
        simp
      show g (1, c • (x -ᵥ y) +ᵥ z) = 0
      rw [this, map_add, map_smul, map_sub, hx, hy, hz]; simp
  refine LinearMap.ext fun x => ?_
  have : x = (x.1 - 1) • ((1, 0) : ℝ × (Fin d → ℝ)) + (1, x.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [this, map_add, map_smul, a, a]; simp

/-- A form that is `≥ 0` at the points of `u` is `≥ 0` on their hull, and there it is `0` only on the hull of its zeros. -/
theorem hull_zero {V : Type} {u : V → Fin d → ℝ} {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ v, 0 ≤ g (1, u v)) {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (Set.range u)) :
    0 ≤ g (1, y) ∧ (g (1, y) = 0 → y ∈ convexHull ℝ (u '' {v | g (1, u v) = 0})) := by
  refine convexHull_min (t := {y | 0 ≤ g (1, y) ∧ (g (1, y) = 0 → y ∈ convexHull ℝ (u '' {v | g (1, u v) = 0}))}) ?_ ?_ hy
  · rintro _ ⟨v, rfl⟩
    exact ⟨h v, fun e => subset_convexHull ℝ _ ⟨v, e, rfl⟩⟩
  · intro y hy z hz a b a0 b0 ab
    have e : g (1, a • y + b • z) = a * g (1, y) + b * g (1, z) := by rw [one_comb y z ab, map_add, map_smul, map_smul]; rfl
    have p1 := mul_nonneg a0 hy.1
    have p2 := mul_nonneg b0 hz.1
    refine ⟨by rw [e]; exact add_nonneg p1 p2, fun h0 => ?_⟩
    rw [e] at h0
    have q1 : a * g (1, y) = 0 := by linarith
    have q2 : b * g (1, z) = 0 := by linarith
    rcases mul_eq_zero.1 q1 with a1 | y1
    · have b1 : b = 1 := by linarith
      subst a1 b1; rw [zero_smul, zero_add, one_smul]; exact hz.2 (by linarith)
    · rcases mul_eq_zero.1 q2 with b1 | z1
      · have a1 : a = 1 := by linarith
        subst a1 b1; rw [zero_smul, add_zero, one_smul]; exact hy.2 y1
      · exact convex_convexHull ℝ _ (hy.2 y1) (hz.2 z1) a0 b0 ab

theorem zero_on_hull {Q : Set (Fin d → ℝ)} {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ y ∈ Q, g (1, y) = 0) {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ Q) : g (1, y) = 0 := by
  refine convexHull_min (t := {y | g (1, y) = 0}) h ?_ hy
  intro y hy z hz a b _ _ ab
  show g (1, a • y + b • z) = 0
  rw [one_comb y z ab, map_add, map_smul, map_smul, show g (1, y) = 0 from hy, show g (1, z) = 0 from hz]; simp

theorem nn_pos {x : ℝ × (Fin d → ℝ)} (hx : x ≠ 0) : 0 < x.1 ^ 2 + ∑ k, x.2 k ^ 2 := by
  have s0 : 0 ≤ ∑ k, x.2 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) s0) fun h => hx ?_
  have h1 : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1]
  have h2 : ∑ k, x.2 k ^ 2 = 0 := by nlinarith [sq_nonneg x.1]
  refine Prod.ext (by simpa using h1) (funext fun k => ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x.2 k)).1 h2 k (Finset.mem_univ k)
  simpa using this

theorem to_sphere {x : ℝ × (Fin d → ℝ)} (hx : x ≠ 0) : ∃ t : ℝ, 0 < t ∧ t • x ∈ sphere d := by
  have p := nn_pos hx
  refine ⟨(Real.sqrt (x.1 ^ 2 + ∑ k, x.2 k ^ 2))⁻¹, inv_pos.2 (Real.sqrt_pos.2 p), ?_⟩
  show (_ * x.1) ^ 2 + ∑ k, (_ * x.2 k) ^ 2 = 1
  simp only [mul_pow, ← Finset.mul_sum]
  rw [← mul_add, inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']

theorem sphere_ne {x : ℝ × (Fin d → ℝ)} (hx : x ∈ sphere d) : x ≠ 0 := by
  rintro rfl
  simp [sphere] at hx

/-! ## The cone over a polytope in the coordinates `T` -/

/-- the cone of the vectors `x` with `T x = t (1, y)`, `t ≥ 0`, `y` in the convex hull of `Q` -/
def coneOver (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (Q : Set (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ Q, T x = t • ((1, y) : ℝ × (Fin d → ℝ))}

/-- the spherical polytope of this cone -/
def sph (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (Q : Set (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) := coneOver T Q ∩ sphere d

/-- The spherical polytope `hom(P) ∩ S^d` of a polytope in `ℝ^d`: here `hom(P)` is the set of the vectors `(λ, λ y)`, `λ ≥ 0`, `y ∈ P`. -/
def spherical {V : Type} (P : V → Fin d → ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (Set.range P), x = (t, t • y)} ∩ sphere d

theorem spherical_eq {V : Type} (P : V → Fin d → ℝ) : spherical P = sph (LinearEquiv.refl ℝ _) (Set.range P) := by
  have : ∀ (t : ℝ) (y : Fin d → ℝ), ((t, t • y) : ℝ × (Fin d → ℝ)) = t • (1, y) := fun t y => by refine Prod.ext ?_ rfl; simp
  unfold spherical sph coneOver
  simp only [this]; rfl

variable {T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))}

theorem cone_smul {Q : Set (Fin d → ℝ)} {x : ℝ × (Fin d → ℝ)} (h : x ∈ coneOver T Q) {c : ℝ} (hc : 0 ≤ c) : c • x ∈ coneOver T Q := by
  obtain ⟨t, t0, y, hy, e⟩ := h
  exact ⟨c * t, mul_nonneg hc t0, y, hy, by rw [map_smul, e, smul_smul]⟩

theorem cone_add {Q : Set (Fin d → ℝ)} {x z : ℝ × (Fin d → ℝ)} (h : x ∈ coneOver T Q) (h' : z ∈ coneOver T Q) : x + z ∈ coneOver T Q := by
  obtain ⟨t, t0, y, hy, e⟩ := h
  obtain ⟨s, s0, w, hw, e'⟩ := h'
  rcases eq_or_lt_of_le (add_nonneg t0 s0) with q | q
  · have t1 : t = 0 := by linarith
    have s1 : s = 0 := by linarith
    exact ⟨0, le_rfl, y, hy, by rw [map_add, e, e', t1, s1]; simp⟩
  · have ab : t / (t + s) + s / (t + s) = 1 := by rw [← add_div, div_self q.ne']
    refine ⟨t + s, q.le, _, convex_convexHull ℝ _ hy hw (div_nonneg t0 q.le) (div_nonneg s0 q.le) ab, ?_⟩
    rw [map_add, e, e', one_comb y w ab, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ q.ne', mul_div_cancel₀ _ q.ne']

theorem cone_point {Q : Set (Fin d → ℝ)} {y : Fin d → ℝ} (h : y ∈ convexHull ℝ Q) : T.symm (1, y) ∈ coneOver T Q := ⟨1, zero_le_one, y, h, by simp⟩

theorem symm_ne (y : Fin d → ℝ) : T.symm (1, y) ≠ 0 := fun h => by
  have := congrArg (fun x => (T x).1) h
  simp at this

/-- a vector of the sphere in the cone has a positive factor -/
theorem sph_factor {Q : Set (Fin d → ℝ)} {x : ℝ × (Fin d → ℝ)} (h : x ∈ sph T Q) : ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ Q, x = t • T.symm (1, y) := by
  obtain ⟨⟨t, t0, y, hy, e⟩, hx⟩ := h
  have e' : x = t • T.symm (1, y) := by rw [← map_smul, ← e, T.symm_apply_apply]
  refine ⟨t, lt_of_le_of_ne t0 fun q => sphere_ne hx ?_, y, hy, e'⟩
  rw [e', ← q, zero_smul]

theorem point_sph {Q : Set (Fin d → ℝ)} {y : Fin d → ℝ} (h : y ∈ convexHull ℝ Q) : ∃ t : ℝ, 0 < t ∧ t • T.symm (1, y) ∈ sph T Q := by
  obtain ⟨t, t0, ht⟩ := to_sphere (symm_ne (T := T) y)
  exact ⟨t, t0, cone_smul (cone_point h) t0.le, ht⟩

theorem sph_mono {Q Q' : Set (Fin d → ℝ)} (h : Q ⊆ Q') : sph T Q ⊆ sph T Q' := fun _ ⟨⟨t, t0, y, hy, e⟩, hx⟩ => ⟨⟨t, t0, y, convexHull_mono h hy, e⟩, hx⟩

section faces
variable {V : Type} {u : V → Fin d → ℝ}

theorem pos_vertices {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ x ∈ sph T (Set.range u), 0 ≤ g x) (v : V) : 0 ≤ (g ∘ₗ T.symm.toLinearMap) (1, u v) := by
  obtain ⟨t, t0, ht⟩ := point_sph (T := T) (subset_convexHull ℝ (Set.range u) ⟨v, rfl⟩)
  have := h _ ht
  rw [map_smul, smul_eq_mul] at this
  exact nonneg_of_mul_nonneg_right this t0

/-- the face of the spherical polytope with the vertices in a zero set -/
theorem sph_zero {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ v, 0 ≤ (g ∘ₗ T.symm.toLinearMap) (1, u v)) :
    sph T (u '' {v | (g ∘ₗ T.symm.toLinearMap) (1, u v) = 0}) = {x | x ∈ sph T (Set.range u) ∧ g x = 0} := by
  ext x; constructor
  · intro hx
    refine ⟨sph_mono (Set.image_subset_range _ _) hx, ?_⟩
    obtain ⟨t, -, y, hy, rfl⟩ := sph_factor hx
    have : (g ∘ₗ T.symm.toLinearMap) (1, y) = 0 := zero_on_hull (by rintro _ ⟨v, hv, rfl⟩; exact hv) hy
    rw [map_smul, show g (T.symm (1, y)) = 0 from this, smul_zero]
  · rintro ⟨hx, h0⟩
    obtain ⟨t, t0, y, hy, e⟩ := sph_factor hx
    have h1 : (g ∘ₗ T.symm.toLinearMap) (1, y) = 0 := by
      rw [e, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left t0.ne'
    exact ⟨⟨t, t0.le, y, (hull_zero h hy).2 h1, by rw [e, map_smul, T.apply_symm_apply]⟩, hx.2⟩

theorem sph_nonneg {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : ∀ v, 0 ≤ (g ∘ₗ T.symm.toLinearMap) (1, u v)) : ∀ x ∈ sph T (Set.range u), 0 ≤ g x := fun x hx => by
  obtain ⟨t, t0, y, hy, rfl⟩ := sph_factor hx
  rw [map_smul]
  exact mul_nonneg t0.le (hull_zero h hy).1

theorem face_form {Z : Set V} (h : IsFace u Z) : ∃ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, (∀ v, 0 ≤ (g ∘ₗ T.symm.toLinearMap) (1, u v)) ∧ Z = {v | (g ∘ₗ T.symm.toLinearMap) (1, u v) = 0} := by
  obtain ⟨g, h1, h2⟩ := isFace_iff.1 h
  have : (g ∘ₗ T.toLinearMap) ∘ₗ T.symm.toLinearMap = g := LinearMap.ext fun x => by simp
  exact ⟨g ∘ₗ T.toLinearMap, by rw [this]; exact h1, by rw [this]; exact h2⟩

theorem sph_face {Z : Set V} (h : IsFace u Z) : IsSphericalFace (sph T (Set.range u)) (sph T (u '' Z)) := by
  obtain ⟨g, h1, rfl⟩ := face_form (T := T) h
  exact ⟨g, sph_nonneg h1, sph_zero h1⟩

theorem sph_le {Z Z' : Set V} (h' : IsFace u Z') : sph T (u '' Z) ⊆ sph T (u '' Z') ↔ Z ⊆ Z' := by
  refine ⟨fun s v hv => ?_, fun s => sph_mono (Set.image_mono s)⟩
  obtain ⟨g, h1, rfl⟩ := face_form (T := T) h'
  obtain ⟨t, t0, ht⟩ := point_sph (T := T) (subset_convexHull ℝ (u '' Z) ⟨v, hv, rfl⟩)
  have := s ht
  rw [sph_zero h1] at this
  have := this.2
  rw [map_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left t0.ne'

/-- **The face lattice of the spherical polytope is the face lattice of the polytope.** -/
theorem faceIso (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (u : V → Fin d → ℝ) :
    ∃ Φ : {Z // IsFace u Z} ≃o {F // IsSphericalFace (sph T (Set.range u)) F}, ∀ Z, (Φ Z).1 = sph T (u '' Z.1) := by
  let f : {Z // IsFace u Z} ↪o {F // IsSphericalFace (sph T (Set.range u)) F} := OrderEmbedding.ofMapLEIff (fun Z => ⟨sph T (u '' Z.1), sph_face Z.2⟩) fun Z Z' => sph_le Z'.2
  refine ⟨RelIso.ofSurjective f ?_, fun Z => rfl⟩
  rintro ⟨F, g, h, rfl⟩
  have h1 := pos_vertices h
  exact ⟨⟨_, isFace_iff.2 ⟨_, h1, rfl⟩⟩, Subtype.ext (sph_zero h1)⟩

end faces

/-! ## Isomorphisms of face lattices and bijections of the vertices -/

theorem vertex_isFace {V : Type} [Finite V] {u : V → Fin d → ℝ} (h : ConvexIndependent ℝ u) (v : V) : IsFace u {v} := by
  obtain ⟨a, ha⟩ := rational_forms h v
  refine ⟨-∑ k, (a k : ℝ) * u v k, fun k => a k, fun i => ?_, ?_⟩
  · by_cases e : i = v
    · subst e; simp
    · have := ha i e; simp only [mul_sub, Finset.sum_sub_distrib] at this; linarith
  · ext i
    by_cases e : i = v
    · subst e; simp
    · have := ha i e; simp only [mul_sub, Finset.sum_sub_distrib] at this
      simp only [Set.mem_singleton_iff, e, Set.mem_ofPred_eq, false_iff]
      intro q; linarith

theorem empty_isFace {V : Type} (u : V → Fin d → ℝ) : IsFace u ∅ := ⟨1, 0, fun _ => by simp, by ext; simp⟩

theorem atom_to_atom {V W : Type} [Finite V] [Finite W] {p : V → Fin d → ℝ} {u : W → Fin d → ℝ} (hp : ConvexIndependent ℝ p) (hu : ConvexIndependent ℝ u)
    (φ : {Z // IsFace p Z} ≃o {Z // IsFace u Z}) (v : V) : ∃ w, φ ⟨{v}, vertex_isFace hp v⟩ = ⟨{w}, vertex_isFace hu w⟩ := by
  have ne : ∀ (X : Type) (x : X → Fin d → ℝ) (Y : Type) (y : Y → Fin d → ℝ) (ψ : {Z // IsFace x Z} ≃o {Z // IsFace y Z}) (Z : {Z // IsFace x Z}), Z.1.Nonempty → (ψ Z).1.Nonempty := fun X x Y y ψ Z hZ => by
    by_contra q
    have q := Set.not_nonempty_iff_eq_empty.1 q
    have : ψ Z ≤ ψ ⟨∅, empty_isFace x⟩ := by show (ψ Z).1 ⊆ _; rw [q]; exact Set.empty_subset _
    exact hZ.ne_empty (Set.subset_empty_iff.1 (ψ.le_iff_le.1 this))
  obtain ⟨w, hw⟩ := ne _ _ _ _ φ ⟨{v}, vertex_isFace hp v⟩ ⟨v, rfl⟩
  refine ⟨w, ?_⟩
  have h1 : (⟨{w}, vertex_isFace hu w⟩ : {Z // IsFace u Z}) ≤ φ ⟨{v}, vertex_isFace hp v⟩ := Set.singleton_subset_iff.2 hw
  have h2 : φ.symm ⟨{w}, vertex_isFace hu w⟩ ≤ ⟨{v}, vertex_isFace hp v⟩ := by rw [← φ.symm_apply_apply ⟨{v}, _⟩]; exact φ.symm.monotone h1
  have h3 : φ.symm ⟨{w}, vertex_isFace hu w⟩ = ⟨{v}, vertex_isFace hp v⟩ := Subtype.ext ((Set.subset_singleton_iff_eq.1 h2).resolve_left (ne _ _ _ _ φ.symm _ ⟨w, rfl⟩).ne_empty)
  rw [← h3, φ.apply_symm_apply]

/-- **An isomorphism of the face lattices is given by a bijection of the vertices.** -/
theorem combIso_of_orderIso {V W : Type} [Finite V] [Finite W] {p : V → Fin d → ℝ} {u : W → Fin d → ℝ} (hp : ConvexIndependent ℝ p) (hu : ConvexIndependent ℝ u)
    (φ : {Z // IsFace p Z} ≃o {Z // IsFace u Z}) : ∃ σ : V ≃ W, IsCombIso p u σ ∧ ∀ Z, (φ Z).1 = σ '' Z.1 := by
  choose s hs using atom_to_atom hp hu φ
  choose s' hs' using atom_to_atom hu hp φ.symm
  have e1 : ∀ v, s' (s v) = v := fun v => by
    have := hs' (s v)
    rw [← hs, φ.symm_apply_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  have e2 : ∀ w, s (s' w) = w := fun w => by
    have := hs (s' w)
    rw [← hs', φ.apply_symm_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  let σ : V ≃ W := ⟨s, s', e1, e2⟩
  have key : ∀ Z : {Z // IsFace p Z}, (φ Z).1 = σ '' Z.1 := fun Z => by
    ext w
    have h1 : w ∈ (φ Z).1 ↔ (⟨{w}, vertex_isFace hu w⟩ : {Z // IsFace u Z}) ≤ φ Z := Set.singleton_subset_iff.symm
    rw [h1, ← φ.symm_apply_le, hs', ← Subtype.coe_le_coe]
    show {s' w} ⊆ Z.1 ↔ _
    rw [Set.singleton_subset_iff]
    constructor
    · exact fun h => ⟨s' w, h, e2 w⟩
    · rintro ⟨v, hv, rfl⟩; show s' (s v) ∈ _; rwa [e1]
  refine ⟨σ, fun Z => ⟨fun h => by rw [← key ⟨Z, h⟩]; exact (φ _).2, fun h => ?_⟩, key⟩
  have := key (φ.symm ⟨σ '' Z, h⟩)
  rw [φ.apply_symm_apply] at this
  rw [(Set.image_injective.2 σ.injective) this]
  exact (φ.symm _).2

/-! ## Dimensions -/

theorem finrank_ker {g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h : g ≠ 0) : finrank ℝ (LinearMap.ker g) = d := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective h)] at h1
  simp at h1; omega

/-- a facet spans a hyperplane of `ℝ^{d+1}` -/
theorem finrank_facet {V : Type} [Finite V] {u : V → Fin d → ℝ} (hu : IsPolytope u) {Z : Set V} (hZ : IsFacet u Z) : finrank ℝ (Submodule.span ℝ (sph T (u '' Z))) = d := by
  obtain ⟨hF, hne, hmax⟩ := hZ
  obtain ⟨g, h1, e⟩ := face_form (T := T) hF
  let c : V → ℝ := fun v => (g ∘ₗ T.symm.toLinearMap) (1, u v)
  obtain ⟨v1, hv1⟩ := (Set.ne_univ_iff_exists_notMem Z).1 hne
  have g0 : g ≠ 0 := by rintro rfl; exact hv1 (by rw [e]; simp)
  have le : Submodule.span ℝ (sph T (u '' Z)) ≤ LinearMap.ker g := Submodule.span_le.2 fun x hx => by
    rw [e, sph_zero h1] at hx; exact hx.2
  suffices h : Submodule.span ℝ (sph T (u '' Z)) = LinearMap.ker g by rw [h, finrank_ker g0]
  refine le_antisymm le fun z hz => ?_
  by_contra hz'
  obtain ⟨f, fz, hf⟩ := Submodule.exists_le_ker_of_notMem hz'
  let f' : V → ℝ := fun v => (f ∘ₗ T.symm.toLinearMap) (1, u v)
  have fZ : ∀ v ∈ Z, f' v = 0 := fun v hv => by
    obtain ⟨t, t0, ht⟩ := point_sph (T := T) (subset_convexHull ℝ (u '' Z) ⟨v, hv, rfl⟩)
    have : f (t • T.symm (1, u v)) = 0 := hf (Submodule.subset_span ht)
    rw [map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  have cp : ∀ v, v ∉ Z → 0 < c v := fun v hv => lt_of_le_of_ne (h1 v) fun q => hv (by rw [e]; exact q.symm)
  have : Nonempty {v // v ∉ Z} := ⟨⟨v1, hv1⟩⟩
  obtain ⟨⟨m, hm⟩, hmin⟩ := Finite.exists_min fun v : {v // v ∉ Z} => f' v.1 / c v.1
  let r := f' m / c m
  let k := f - r • g
  have kv : ∀ v, (k ∘ₗ T.symm.toLinearMap) (1, u v) = f' v - r * c v := fun v => by simp [k, f', c]
  have k1 : ∀ v, 0 ≤ (k ∘ₗ T.symm.toLinearMap) (1, u v) := fun v => by
    rw [kv]
    by_cases hv : v ∈ Z
    · have : c v = 0 := by rw [e] at hv; exact hv
      rw [fZ v hv, this]; simp
    · have := hmin ⟨v, hv⟩
      have := (le_div_iff₀ (cp v hv)).1 this
      exact sub_nonneg.2 this
  have face : IsFace u {v | (k ∘ₗ T.symm.toLinearMap) (1, u v) = 0} := isFace_iff.2 ⟨_, k1, rfl⟩
  have km : (k ∘ₗ T.symm.toLinearMap) (1, u m) = 0 := by rw [kv]; show f' m - f' m / c m * c m = 0; rw [div_mul_cancel₀ _ (cp m hm).ne', sub_self]
  have sub : Z ⊆ {v | (k ∘ₗ T.symm.toLinearMap) (1, u v) = 0} := fun v hv => by
    show _ = _
    have : c v = 0 := by rw [e] at hv; exact hv
    rw [kv, fZ v hv, this]; simp
  rcases hmax _ face sub with q | q
  · exact hm (by rw [← q]; exact km)
  · have k0 : k ∘ₗ T.symm.toLinearMap = 0 := form_zero hu.1 fun v => by
      have : v ∈ (Set.univ : Set V) := trivial
      rw [← q] at this; exact this
    have := LinearMap.congr_fun k0 (T z)
    have gz : g z = 0 := hz
    simp [k, gz] at this
    exact fz this

/-! ## Faces of each dimension -/

/-- the vectors `(1, u v)` of the vertices in `Z` -/
def lifts {V : Type} (u : V → Fin d → ℝ) (Z : Set V) : Set (ℝ × (Fin d → ℝ)) := (fun v => ((1, u v) : ℝ × (Fin d → ℝ))) '' Z

theorem finrank_sph {V : Type} (u : V → Fin d → ℝ) (Z : Set V) : finrank ℝ (Submodule.span ℝ (sph T (u '' Z))) = finrank ℝ (Submodule.span ℝ (lifts u Z)) := by
  have : Submodule.span ℝ (sph T (u '' Z)) = (Submodule.span ℝ (lifts u Z)).map T.symm.toLinearMap := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨t, -, y, hy, rfl⟩ := sph_factor hx
      refine Submodule.smul_mem _ _ (convexHull_min (t := {y | T.symm (1, y) ∈ Submodule.span ℝ (T.symm.toLinearMap '' lifts u Z)}) ?_ ?_ hy)
      · rintro _ ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      · intro y hy z hz a b _ _ ab
        show T.symm (1, a • y + b • z) ∈ Submodule.span ℝ (T.symm.toLinearMap '' lifts u Z)
        rw [one_comb y z ab, map_add, map_smul, map_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hz)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨t, t0, ht⟩ := point_sph (T := T) (subset_convexHull ℝ (u '' Z) ⟨v, hv, rfl⟩)
      have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span (R := ℝ) ht)
      rwa [smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at this
  rw [this, LinearEquiv.finrank_map_eq T.symm]

/-- the next larger face has one dimension more -/
theorem finrank_step {V : Type} [Finite V] {u : V → Fin d → ℝ} {Z Z' : Set V} (h : IsFace u Z) (h' : IsFace u Z') (s : Z ⊂ Z') (min : ∀ Y, IsFace u Y → Z ⊂ Y → Y ⊆ Z' → Y = Z') :
    finrank ℝ (Submodule.span ℝ (lifts u Z')) = finrank ℝ (Submodule.span ℝ (lifts u Z)) + 1 := by
  obtain ⟨f, f0, fZ⟩ := isFace_iff.1 h
  obtain ⟨g, g0, gZ⟩ := isFace_iff.1 h'
  have fz : ∀ v, v ∈ Z ↔ f (1, u v) = 0 := fun v => by rw [fZ]; rfl
  have gz : ∀ v, v ∈ Z' ↔ g (1, u v) = 0 := fun v => by rw [gZ]; rfl
  obtain ⟨m0, m1, m2⟩ := Set.exists_of_ssubset s
  let W := Submodule.span ℝ (lifts u Z)
  let x0 : ℝ × (Fin d → ℝ) := (1, u m0)
  have x00 : x0 ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  have xW : x0 ∉ W := fun hx => m2 ((fz m0).2 (by
    have : W ≤ LinearMap.ker f := Submodule.span_le.2 (by rintro _ ⟨v, hv, rfl⟩; exact (fz v).1 hv)
    exact this hx))
  have dj : Disjoint W (Submodule.span ℝ {x0}) := (Submodule.disjoint_span_singleton' x00).2 xW
  have e : Submodule.span ℝ (lifts u Z') = W ⊔ Submodule.span ℝ {x0} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (Submodule.span_mono (Set.image_mono s.1)) (Submodule.span_le.2 ?_))
    · rintro _ ⟨v, hv, rfl⟩
      by_contra q
      obtain ⟨f', f'v, hf'⟩ := Submodule.exists_le_ker_of_notMem q
      have f'Z : ∀ w ∈ Z, f' (1, u w) = 0 := fun w hw => hf' (Submodule.mem_sup_left (Submodule.subset_span ⟨w, hw, rfl⟩))
      have f'0 : f' x0 = 0 := hf' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have fp : ∀ w, w ∉ Z → 0 < f (1, u w) := fun w hw => lt_of_le_of_ne (f0 w) fun q => hw ((fz w).2 q.symm)
      have gp : ∀ w, w ∉ Z' → 0 < g (1, u w) := fun w hw => lt_of_le_of_ne (g0 w) fun q => hw ((gz w).2 q.symm)
      have : Nonempty {w // w ∈ Z' ∧ w ∉ Z} := ⟨⟨m0, m1, m2⟩⟩
      obtain ⟨⟨m, hm, hm'⟩, hmin⟩ := Finite.exists_min fun w : {w // w ∈ Z' ∧ w ∉ Z} => f' (1, u w.1) / f (1, u w.1)
      let r := f' (1, u m) / f (1, u m)
      let k := f' - r • f
      have kv : ∀ w, k (1, u w) = f' (1, u w) - r * f (1, u w) := fun w => rfl
      have k1 : ∀ w ∈ Z', 0 ≤ k (1, u w) := fun w hw => by
        rw [kv]
        by_cases hz : w ∈ Z
        · rw [f'Z w hz, (fz w).1 hz]; simp
        · exact sub_nonneg.2 ((le_div_iff₀ (fp w hz)).1 (hmin ⟨w, hw, hz⟩))
      have km : k (1, u m) = 0 := by rw [kv]; show _ - f' (1, u m) / f (1, u m) * f (1, u m) = 0; rw [div_mul_cancel₀ _ (fp m hm').ne', sub_self]
      obtain ⟨c, hc⟩ := (Set.finite_range fun w => -k (1, u w) / g (1, u w)).bddAbove
      let K := k + (c + 1) • g
      have Kv : ∀ w, K (1, u w) = k (1, u w) + (c + 1) * g (1, u w) := fun w => rfl
      have K1 : ∀ w ∈ Z', K (1, u w) = k (1, u w) := fun w hw => by rw [Kv, (gz w).1 hw]; simp
      have K2 : ∀ w, w ∉ Z' → 0 < K (1, u w) := fun w hw => by
        have := (div_le_iff₀ (gp w hw)).1 (hc ⟨w, rfl⟩)
        have := gp w hw
        rw [Kv]; linarith
      have fY : IsFace u {w | K (1, u w) = 0} := isFace_iff.2 ⟨K, fun w => by
        by_cases hw : w ∈ Z'
        · rw [K1 w hw]; exact k1 w hw
        · exact (K2 w hw).le, rfl⟩
      have sY : {w | K (1, u w) = 0} ⊆ Z' := fun w hw => by
        by_contra q; exact (K2 w q).ne' hw
      have Zk : ∀ w ∈ Z, K (1, u w) = 0 := fun w hw => by rw [K1 w (s.1 hw), kv, f'Z w hw, (fz w).1 hw]; simp
      have eY := min _ fY ⟨Zk, fun q => hm' (q (show K (1, u m) = 0 by rw [K1 m hm, km]))⟩ sY
      have k0 : ∀ w ∈ Z', k (1, u w) = 0 := fun w hw => by rw [← K1 w hw]; rw [← eY] at hw; exact hw
      have r0 : r = 0 := by
        have := k0 m0 m1
        rw [kv, show f' (1, u m0) = 0 from f'0, zero_sub, neg_eq_zero] at this
        exact (mul_eq_zero.1 this).resolve_right (fp m0 m2).ne'
      have := k0 v hv
      rw [kv, r0, zero_mul, sub_zero] at this
      exact f'v this
    · rintro _ rfl; exact Submodule.subset_span ⟨m0, m1, rfl⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {x0})
  rw [dj.eq_bot, finrank_bot, add_zero, finrank_span_singleton x00] at this
  rw [e, this]

/-- **Faces of each dimension.** Let `v` be a vertex of a face `F` of a polytope. For each `k` less than the dimension of the span of `F` there is a face of `F` that contains `v` and whose span has dimension `k + 1`. -/
theorem face_of_rank {V : Type} [Finite V] {u : V → Fin d → ℝ} (hu : ConvexIndependent ℝ u) {F : Set V} (hF : IsFace u F) {v : V} (hv : v ∈ F) (k : ℕ) (hk : k + 1 ≤ finrank ℝ (Submodule.span ℝ (lifts u F))) :
    ∃ Z, IsFace u Z ∧ v ∈ Z ∧ Z ⊆ F ∧ finrank ℝ (Submodule.span ℝ (lifts u Z)) = k + 1 := by
  induction k with
  | zero =>
    refine ⟨{v}, vertex_isFace hu v, rfl, Set.singleton_subset_iff.2 hv, ?_⟩
    rw [lifts, Set.image_singleton, finrank_span_singleton fun e => one_ne_zero (congrArg Prod.fst e)]
  | succ k ih =>
    obtain ⟨Z, h1, h2, h3, h4⟩ := ih (by omega)
    have ne : Z ≠ F := by rintro rfl; omega
    obtain ⟨Z', ⟨m1, m2, m3⟩, m4⟩ := (Set.toFinite {Y : Set V | IsFace u Y ∧ Z ⊂ Y ∧ Y ⊆ F}).exists_minimal ⟨F, hF, h3.ssubset_of_ne ne, subset_rfl⟩
    refine ⟨Z', m1, m2.1 h2, m3, ?_⟩
    rw [finrank_step h1 m1 m2 fun Y a b c => Set.Subset.antisymm c (m4 ⟨a, b, c.trans m3⟩ c), h4]

theorem univ_isFace {V : Type} (u : V → Fin d → ℝ) : IsFace u Set.univ := isFace_iff.2 ⟨0, fun _ => le_rfl, by ext; simp⟩

theorem finrank_univ {V : Type} {u : V → Fin d → ℝ} (hu : IsPolytope u) : finrank ℝ (Submodule.span ℝ (lifts u Set.univ)) = d + 1 := by
  have : Submodule.span ℝ (lifts u Set.univ) = ⊤ := by
    by_contra q
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    exact f0 (form_zero hu.1 fun v => hf (Submodule.subset_span ⟨v, trivial, rfl⟩))
  rw [this, finrank_top]; simp [add_comm]

/-! ## Each spherical polytope is the cone over a polytope -/

theorem coords {h : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ} (h0 : h ≠ 0) : ∃ T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), ∀ x, (T x).1 = h x := by
  obtain ⟨z, hz⟩ := LinearMap.surjective h0 1
  let e : LinearMap.ker h ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_ker h0]; simp)
  let π : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] LinearMap.ker h := LinearMap.codRestrict _ (LinearMap.id - h.smulRight z) fun x => by simp [hz]
  let T0 : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := h.prod (e.toLinearMap ∘ₗ π)
  have inj : Function.Injective T0 := (injective_iff_map_eq_zero T0).2 fun x hx => by
    have a : h x = 0 := congrArg Prod.fst hx
    have b : e (π x) = 0 := congrArg Prod.snd hx
    have b := congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 b)
    have : x - h x • z = 0 := b
    rwa [a, zero_smul, sub_zero] at this
  exact ⟨LinearEquiv.ofInjectiveEndo T0 inj, fun x => rfl⟩

theorem pointed_form {A : Finset (ℝ × (Fin d → ℝ))} (pt : ∀ x, (∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a ∈ A, c a • a) → (∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ -x = ∑ a ∈ A, c a • a) → x = 0) :
    ∃ h : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ, ∀ a ∈ A, a ≠ 0 → 0 < h a := by
  classical
  let B := A.filter (· ≠ 0)
  have n0 : (0 : ℝ × (Fin d → ℝ)) ∉ convexHull ℝ (B : Set (ℝ × (Fin d → ℝ))) := fun m => by
    obtain ⟨w, w0, w1, w2⟩ := Finset.mem_convexHull'.1 m
    obtain ⟨b, hb, wb⟩ : ∃ b ∈ B, w b ≠ 0 := by
      by_contra q; push Not at q
      rw [Finset.sum_eq_zero q] at w1; exact zero_ne_one w1
    have hbA := (Finset.mem_filter.1 hb)
    have := pt (w b • b) ⟨fun a => if a = b then w b else 0, fun a => by dsimp only; split_ifs; exacts [w0 b hb, le_rfl], by simp [ite_smul, hbA.1]⟩
      ⟨fun a => if a ∈ B ∧ a ≠ b then w a else 0, fun a => by dsimp only; split_ifs with q; exacts [w0 a q.1, le_rfl], by
        rw [neg_eq_iff_add_eq_zero, ← w2, ← Finset.add_sum_erase B _ hb]
        congr 1
        simp only [ite_smul, zero_smul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp only [B, Finset.mem_filter, Finset.mem_erase]; tauto⟩
    exact hbA.2 ((smul_eq_zero.1 this).resolve_left wb)
  obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) (B.finite_toSet.isClosed_convexHull ℝ) n0
  refine ⟨f.toLinearMap, fun a ha a0 => ?_⟩
  have := h2 a (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha, a0⟩)))
  rw [map_zero] at h1
  exact h1.trans this

/-- **Each spherical polytope is the cone over a polytope in `ℝ^d`,** in suitable linear coordinates. -/
theorem spherical_param {P : Set (ℝ × (Fin d → ℝ))} (hP : IsSphericalPolytope P) :
    ∃ (W : Type) (_ : Fintype W) (u : W → Fin d → ℝ) (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), IsPolytope u ∧ P = sph T (Set.range u) := by
  classical
  obtain ⟨K, ⟨A, rfl⟩, pt, sp, rfl⟩ := hP
  obtain ⟨h, hh⟩ := pointed_form pt
  set K : Set (ℝ × (Fin d → ℝ)) := {x | ∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a ∈ A, c a • a} with hK
  have AK : ∀ a ∈ A, a ∈ K := fun a ha => ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num, by simp [ite_smul, ha]⟩
  obtain ⟨a0, ha0, a00⟩ : ∃ a ∈ A, a ≠ 0 := by
    by_contra q; push Not at q
    have : K ⊆ {0} := by rintro x ⟨c, -, rfl⟩; exact Finset.sum_eq_zero fun a ha => by rw [q a ha, smul_zero]
    have h1 := Submodule.span_mono (R := ℝ) this
    rw [sp, Submodule.span_zero_singleton] at h1
    have : ((1, 0) : ℝ × (Fin d → ℝ)) ∈ (⊥ : Submodule ℝ _) := h1 trivial
    simp at this
  have h0 : h ≠ 0 := by rintro rfl; exact lt_irrefl _ (hh a0 ha0 a00)
  obtain ⟨T, hT⟩ := coords h0
  let B := A.filter (· ≠ 0)
  let pp : ℝ × (Fin d → ℝ) → Fin d → ℝ := fun a => (h a)⁻¹ • (T a).2
  have Tpp : ∀ a ∈ A, a ≠ 0 → T a = h a • ((1, pp a) : ℝ × (Fin d → ℝ)) := fun a ha a1 => by
    refine Prod.ext ?_ ?_
    · rw [hT]; simp
    · show _ = h a • (h a)⁻¹ • (T a).2; rw [smul_smul, mul_inv_cancel₀ (hh a ha a1).ne', one_smul]
  let Q : Set (Fin d → ℝ) := pp '' (B : Set _)
  have fQ : Q.Finite := B.finite_toSet.image _
  let X : Set (Fin d → ℝ) := (convexHull ℝ Q).extremePoints ℝ
  have fX : X.Finite := fQ.subset extremePoints_convexHull_subset
  have hX : convexHull ℝ X = convexHull ℝ Q := by
    have := closure_convexHull_extremePoints (fQ.isCompact_convexHull ℝ) (convex_convexHull ℝ Q)
    rwa [(fX.isClosed_convexHull ℝ).closure_eq] at this
  have := fX.fintype
  have rg : Set.range (fun x : X => x.1) = X := Subtype.range_coe
  have ne : (pp a0) ∈ convexHull ℝ X := by rw [hX]; exact subset_convexHull ℝ _ ⟨a0, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha0, a00⟩), rfl⟩
  -- the cone `K` is the cone over `X`
  have KX : K = coneOver T X := by
    ext x; constructor
    · rintro ⟨c, c0, rfl⟩
      refine Finset.sum_induction _ (· ∈ coneOver T X) (fun _ _ => cone_add) ⟨0, le_rfl, _, ne, by simp⟩ fun a ha => ?_
      by_cases a1 : a = 0
      · rw [a1, smul_zero]; exact ⟨0, le_rfl, _, ne, by simp⟩
      · exact cone_smul ⟨h a, (hh a ha a1).le, pp a, by rw [hX]; exact subset_convexHull ℝ _ ⟨a, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha, a1⟩), rfl⟩, Tpp a ha a1⟩ (c0 a)
    · have Ksmul : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K := by
        rintro _ ⟨c, c0, rfl⟩ t t0
        exact ⟨fun a => t * c a, fun a => mul_nonneg t0 (c0 a), by rw [Finset.smul_sum]; simp only [smul_smul]⟩
      have Kadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
        rintro _ ⟨c, c0, rfl⟩ _ ⟨c', c0', rfl⟩
        exact ⟨fun a => c a + c' a, fun a => add_nonneg (c0 a) (c0' a), by rw [← Finset.sum_add_distrib]; simp only [add_smul]⟩
      rintro ⟨t, t0, y, hy, e⟩
      have : T.symm (1, y) ∈ K := by
        rw [hX] at hy
        refine convexHull_min (t := {y | T.symm (1, y) ∈ K}) ?_ ?_ hy
        · rintro _ ⟨a, ha, rfl⟩
          obtain ⟨ha, a1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
          have := Ksmul a (AK a ha) (h a)⁻¹ (inv_nonneg.2 (hh a ha a1).le)
          have e : T.symm (1, pp a) = (h a)⁻¹ • a := by
            rw [LinearEquiv.symm_apply_eq, map_smul, Tpp a ha a1, smul_smul, inv_mul_cancel₀ (hh a ha a1).ne', one_smul]
          show T.symm (1, pp a) ∈ K
          rwa [e]
        · intro y hy z hz a b a0 b0 ab
          show T.symm (1, a • y + b • z) ∈ K
          rw [one_comb y z ab, map_add, map_smul, map_smul]
          exact Kadd _ (Ksmul _ hy _ a0) _ (Ksmul _ hz _ b0)
      have e' : x = t • T.symm (1, y) := by rw [← map_smul, ← e, T.symm_apply_apply]
      rw [e']; exact Ksmul _ this _ t0
  have : Nonempty X := by
    by_contra q
    rw [Set.nonempty_coe_sort, Set.not_nonempty_iff_eq_empty] at q
    rw [q] at ne; simp at ne
  refine ⟨X, fX.fintype, fun x => x.1, T, ⟨span_top_of_forms fun b a hz => ?_, (convex_convexHull ℝ Q).convexIndependent_extremePoints⟩, by rw [rg, KX]; rfl⟩
  have z1 : ∀ x ∈ K, (formOf b a ∘ₗ T.toLinearMap) x = 0 := fun x hx => by
    rw [KX] at hx
    obtain ⟨t, -, y, hy, e⟩ := hx
    have : formOf b a (1, y) = 0 := zero_on_hull (fun y hy => by have := hz ⟨y, hy⟩; simpa [formOf, lf] using this) hy
    show formOf b a (T x) = 0
    rw [e, map_smul, this, smul_zero]
  have z2 : ∀ x, (formOf b a ∘ₗ T.toLinearMap) x = 0 := fun x => by
    have : Submodule.span ℝ K ≤ LinearMap.ker (formOf b a ∘ₗ T.toLinearMap) := Submodule.span_le.2 z1
    rw [sp] at this; exact this trivial
  funext k
  have := z2 (T.symm (0, Pi.single k 1))
  simpa [formOf, Pi.single_apply] using this

/-- **The cone over a polytope in `ℝ^d` gives a spherical polytope.** -/
theorem sph_spherical {V : Type} [Finite V] {u : V → Fin d → ℝ} (hu : IsPolytope u) : IsSphericalPolytope (spherical u) := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := by
    by_contra q; rw [not_nonempty_iff] at q
    have := hu.1; rw [Set.range_eq_empty, AffineSubspace.span_empty] at this; exact AffineSubspace.bot_ne_top ℝ _ _ this
  obtain ⟨v0⟩ := this
  have v0h : u v0 ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ ⟨v0, rfl⟩
  rw [spherical_eq]
  let T := LinearEquiv.refl ℝ (ℝ × (Fin d → ℝ))
  let A : Finset (ℝ × (Fin d → ℝ)) := Finset.univ.image fun v => (1, u v)
  refine ⟨coneOver T (Set.range u), ⟨A, ?_⟩, ?_, ?_, rfl⟩
  · ext x; constructor
    · rintro ⟨t, t0, y, hy, e⟩
      have : ∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ ((1, y) : ℝ × (Fin d → ℝ)) = ∑ a ∈ A, c a • a := by
        refine convexHull_min (t := {y | ∃ c : ℝ × (Fin d → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ ((1, y) : ℝ × (Fin d → ℝ)) = ∑ a ∈ A, c a • a}) ?_ ?_ hy
        · rintro _ ⟨v, rfl⟩
          exact ⟨fun b => if b = (1, u v) then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num, by simp [ite_smul, A]⟩
        · rintro y ⟨c, c0, hc⟩ z ⟨c', c0', hc'⟩ a b a0 b0 ab
          refine ⟨fun i => a * c i + b * c' i, fun i => add_nonneg (mul_nonneg a0 (c0 i)) (mul_nonneg b0 (c0' i)), ?_⟩
          rw [one_comb y z ab, hc, hc', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]
      obtain ⟨c, c0, hc⟩ := this
      refine ⟨fun a => t * c a, fun a => mul_nonneg t0 (c0 a), ?_⟩
      have : x = t • ((1, y) : ℝ × (Fin d → ℝ)) := e
      rw [this, hc, Finset.smul_sum]; simp only [smul_smul]
    · rintro ⟨c, c0, rfl⟩
      refine Finset.sum_induction _ (· ∈ coneOver T (Set.range u)) (fun _ _ => cone_add) ⟨0, le_rfl, _, v0h, by simp⟩ fun a ha => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
      exact cone_smul (cone_point (T := T) (Q := Set.range u) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (c0 _)
  · rintro x ⟨t, t0, y, hy, e⟩ ⟨s, s0, z, hz, e'⟩
    have e : x = t • ((1, y) : ℝ × (Fin d → ℝ)) := e
    have e' : -x = s • ((1, z) : ℝ × (Fin d → ℝ)) := e'
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.fst e'
    simp at h1 h2
    have : t = 0 := by linarith
    rw [e, this, zero_smul]
  · by_contra q
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    exact f0 (form_zero hu.1 fun v => hf (Submodule.subset_span (cone_point (T := T) (Q := Set.range u) (subset_convexHull ℝ _ ⟨v, rfl⟩))))

end MarkedFacets.Marked
