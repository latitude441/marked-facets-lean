/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Three marked facets with one common vertex

NOT PRINTED IN THE PAPER: "The first case is that of three marked facets of a 4-polytope with exactly one common vertex v. A linear bijection of ℝ⁵ that takes the three facets to three others also takes v to the corresponding vertex, up to a positive factor. So it induces a linear bijection of the quotients by the lines of these two vertices. Hence the joint position of the three facets determines the joint position of the three faces that they give in the vertex figure at v. A joint frame map for this case would have to take this into account."

HAND PROOF. The name v is in the lists, so T(1, w_v) = c (1, w'_v) with c > 0. So T maps the line of v onto the line of v, and induces a linear bijection T₀ of the quotients. If T(1, w_a) = c_a (1, w'_a) with c_a > 0, then T₀ takes the class of (1, w_a) to c_a times the class of (1, w'_a). The faces of the vertex figure at v that the facets give are the cones on these classes.

LEAN. `position_at_common_vertex` states this for any number of lists of names K_j with v in each, in any dimension d; the printed case is three lists and d = 4. It needs neither that v is the only common vertex nor that the lists are facets, so it is more general. The vertex figure is the quotient of ℝ × ℝ^d by the line of v with the images of the vectors of each list. `SamePosition` is the joint position of the lists. The last printed sentence is a remark about work that is not done; it is not stated.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `position_at_common_vertex` STRONGER: any dimension and any number of lists with a common vertex.

Reader, against the printed text: `position_at_common_vertex` DIFFERENT: the paper has no such passage.
-/

open Module MarkedFacets.Challenge

namespace MarkedFacets.Remarks

/-- The vector `(1, x)` of a point `x` of `ℝ^d`. -/
abbrev vec {d : ℕ} (x : Fin d → ℝ) : ℝ × (Fin d → ℝ) := (1, x)

/-- The lists `F j` of points of `ℝ^d` and the lists `F' j` have the same joint position: one linear bijection of `ℝ × ℝ^d` carries the vectors of all lists together to positive multiples of the vectors with the same names.
The names are elements of one set `V`; the list number `j` has the names in `K j`. -/
def SamePosition {V J : Type} {d : ℕ} (K : J → Set V) (w w' : V → Fin d → ℝ) : Prop :=
  ∃ T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), ∀ j, ∀ a ∈ K j, ∃ c : ℝ, 0 < c ∧ T (vec (w a)) = c • vec (w' a)

/-- The quotient of `ℝ × ℝ^d` by the line of the vertex `x`. The images of the edges at `x` are the extreme rays of the cone over the vertex figure at `x`. -/
abbrev AtVertex {d : ℕ} (x : Fin d → ℝ) : Type := (ℝ × (Fin d → ℝ)) ⧸ Submodule.span ℝ {vec x}

/-- **Three marked facets with one common vertex.** Let `T` carry the vectors with the names in the `K j` to positive multiples, and let the name `v` be in each `K j`. Then `T` carries the line of `v` to the line of `v`, and it induces one linear
bijection of the quotients that carries the image of each vector of each list to a positive multiple of the image with the same name. -/
theorem position_at_common_vertex {V J : Type} {d : ℕ} {K : J → Set V} {w w' : V → Fin d → ℝ} {v : V} (j₀ : J) (hv : ∀ j, v ∈ K j)
    {T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))} (hT : ∀ j, ∀ a ∈ K j, ∃ c : ℝ, 0 < c ∧ T (vec (w a)) = c • vec (w' a)) :
    (∃ c : ℝ, 0 < c ∧ T (vec (w v)) = c • vec (w' v)) ∧
    ∃ T₀ : AtVertex (w v) ≃ₗ[ℝ] AtVertex (w' v), (∀ x, T₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x)) ∧
      ∀ j, ∀ a ∈ K j, ∃ c : ℝ, 0 < c ∧ T₀ (Submodule.Quotient.mk (vec (w a))) = c • Submodule.Quotient.mk (vec (w' a)) := by
  obtain ⟨c, c0, hc⟩ := hT j₀ v (hv j₀)
  have e : (Submodule.span ℝ {vec (w v)}).map T.toLinearMap = Submodule.span ℝ {vec (w' v)} := by
    rw [Submodule.map_span, Set.image_singleton]
    show Submodule.span ℝ {T (vec (w v))} = _
    rw [hc]; exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 c0.ne') _
  refine ⟨⟨c, c0, hc⟩, Submodule.Quotient.equiv _ _ T e, fun x => rfl, fun j a ha => ?_⟩
  obtain ⟨b, b0, hb⟩ := hT j a ha
  refine ⟨b, b0, ?_⟩
  show Submodule.Quotient.mk (T (vec (w a))) = _
  rw [hb]; rfl

end MarkedFacets.Remarks
