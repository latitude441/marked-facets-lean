/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Dimension

/-!
# The lift lemma, and the connected shape space of a 3-polytope

The lift lemma goes back to the theorem of Steinitz on 3-polytopes. The proof below was written for this library. It uses no cited theorem.

=== STATEMENT
`lift` : let `x` be a 3-polytope with names `I`, and let `a b c` be a facet. The realizations `p` of `x` (same names, same faces) with `p a = (0,0,0)`, `p b = (1,0,0)`, `p c = (0,1,0)`, and with all other vertices strictly above the interior of this triangle, form a space homeomorphic to `ℝ^r`, where `r + 3` is the number of edges.
`three` : for each 3-polytope `x` the space of its realizations up to projective maps that keep the names is connected.

=== HAND PROOF
1. Web. For a polytope, give each directed edge `i → j` the facet `L i j` on its left. The facets at a vertex are in one cycle; an antisymmetric function on the edges with sum zero at each vertex is a difference of a function on the facets across the edges (sweep by a generic linear form); the graph is 3-connected (climb by a linear form); all facets are joined across edges. (Cone, Rotation, Sweep, Faces.)
2. From a realization to weights. In a lifted realization each facet other than the base is the graph of an affine function `l H`, and across an edge `l (L j i) - l (L i j) = s i j * D i j` with `D i j` the oriented area form of the edge in the projection. Convexity gives `s i j > 0` off the base triangle; the sum of the terms at a vertex is zero, so the projection is in equilibrium with the weights `s`. (Lift.)
3. From weights to a realization. Given positive weights on the edges that are not in the triangle, the equilibrium with fixed `a b c` has one solution, by the maximum principle; exactness gives the facet functions `l`. (Solve.)
4. The solution is a polytope with the right faces. No facet collapses: a flat part would give three disjoint connected sets that meet on three sides of one cycle, which the cyclic order forbids (Sides, Obstruction, Noncollapse). If all heights are weakly below all facet functions, then contact occurs only at the vertices of the facet (Contact, Exact). So the set of the good weights is open and closed; the weights are connected, and one good weight exists (Space).
5. Both maps are continuous, and they are inverse to each other: the lifted realizations are homeomorphic to the positive weights on the `r` edges, hence to `ℝ^r` (Homeo, Main, Dimension).
6. Normalization. With the forms `f1, f2, g` that expose the edges `ac`, `ab`, `bc`, and `β` that exposes the facet, the projective map `(f1, f2, β) / (f1 + f2 + g)` takes each realization to a lifted one (Main). So the shape space of a polytope with a triangular facet is connected (Shapes).
7. Polarity. If three facets meet at a vertex, the polar has a triangular facet, and the cross product of three vertices on a facet gives a continuous map from the lifted realizations of the polar onto the shape space (Polar, Valent).
8. Count. Exactness gives `E ≤ V + F - 1`. If each facet had four vertices and each vertex four facets, `E ≥ V + F`. So 6 or 7 applies to each 3-polytope (Count).

=== FIDELITY
* The definitions are restated here from Mathlib alone; they are those of `MarkedFacets/Challenge.lean`.
* `a b c` is a facet and not only a face; the three names are different. "Above the triangle" is part of the definition of the space.
* The space is not empty: `LiftLemma.normalize` gives a point. `r` is the number of edges minus three.
* NOT proved: that the realizations with four fixed points, affinely independent in each realization, form an open ball (Steinitz; Richter-Gebert and Ziegler, Realization spaces of 4-polytopes are universal, Bull. Amer. Math. Soc. 32 (1995), Section 2). The connected shape space does not need it: `three` proves this in another way.
* NOT proved: the rational form of the lift lemma (the two maps are given by regular functions over `ℚ`).
-/

@[expose] public section

namespace LiftStatement

def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- The realizations of `x`: polytopes with the same names and the same faces. -/
def Real {V : Type} {d : ℕ} (x : V → Fin d → ℝ) : Set (V → Fin d → ℝ) := {p | IsPolytope p ∧ ∀ Z, IsFace x Z ↔ IsFace p Z}

/-- The realizations over the triangle `a b c`. -/
def Lifted {I : Type} (x : I → Fin 3 → ℝ) (a b c : I) : Set (I → Fin 3 → ℝ) :=
  {p | p ∈ Real x ∧ (p a = 0 ∧ p b = ![1, 0, 0] ∧ p c = ![0, 1, 0]) ∧
    ∀ i, i ≠ a → i ≠ b → i ≠ c → 0 < p i 2 ∧ 0 < p i 0 ∧ 0 < p i 1 ∧ p i 0 + p i 1 < 1}

/-- Projective equivalence, vertex by vertex. -/
def Proj {V : Type} {d : ℕ} (v w : V → Fin d → ℝ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w i) : ℝ × (Fin d → ℝ))

theorem real_eq {V : Type} {d : ℕ} (x : V → Fin d → ℝ) : Real x = {p | LiftLemma.IsPolytope p ∧ LiftLemma.IsCombIso x p (Equiv.refl V)} := by
  ext p
  refine and_congr Iff.rfl (forall_congr' fun Z => ?_)
  rw [Equiv.coe_refl, Set.image_id]; rfl

/-- **The lift lemma.** -/
theorem lift {I : Type} [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) :
    ∃ r : ℕ, r + 3 = {z : Sym2 I | ∃ i j, z = s(i, j) ∧ i ≠ j ∧ IsFace x {i, j}}.ncard ∧ Nonempty (Lifted x a b c ≃ₜ (Fin r → ℝ)) := by
  have e : Lifted x a b c = LiftLemma.Lifted x a b c := by unfold Lifted LiftLemma.Lifted; rw [real_eq]; rfl
  rw [e]
  exact LiftLemma.lift_lemma_edges x P a b c ab ac bc f

/-- **The shape space of each `3`-polytope is connected.** -/
theorem three {I : Type} [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) : ConnectedSpace (Quot fun p q : Real x => Proj p.1 q.1) := by
  have hx : ConnectedSpace (LiftLemma.ShapeSpace x) := LiftLemma.shapes_connected x P
  let f : LiftLemma.ShapeSpace x → Quot fun p q : Real x => Proj p.1 q.1 :=
    Quot.lift (fun w => Quot.mk _ ⟨w.1, by rw [real_eq]; exact w.2⟩) fun w w' h => Quot.sound h
  have hc : @Continuous (LiftLemma.ShapeSpace x) _ _ _ f :=
    continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _))
  have hs : Function.Surjective f := fun z => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    exact ⟨Quot.mk _ ⟨p.1, (Set.ext_iff.1 (real_eq x) p.1).1 p.2⟩, rfl⟩
  exact hs.connectedSpace hc

end LiftStatement
