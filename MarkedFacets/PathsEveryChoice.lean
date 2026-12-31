/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.GradedDiagrams
public import MarkedFacets.Levels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The text on paths after Corollary 6.3, for every choice of the polytopes

PRINTED: "In the coordinates Θ_b and Θ_a the restriction map to this face is the composition of the maps f_{b_l,r_l}. So if two paths from b to a have the same composed map, then their restriction maps are equal, because Θ_a is injective, and in each realization of P_b the two faces at their ends have the same shape.
They need not be the same face: if a(b,1) = a(b,2) and f_{b,1} = f_{b,2}, the two marked facets are disjoint."

HAND PROOF. By `path_restriction` the restriction map along a path is, in the coordinates Θ, the composed map of the path. So for equal composed maps Θ_a takes the same value after both restriction maps, and Θ_a is injective. The shape of a marked face in a realization is the value of the restriction map (`same_shape_of_equal_maps`).
Two arrows from b belong to disjoint marked facets; a facet of this kind is not empty, because a polytope has a vertex. So the two faces are different.

FIDELITY. `equal_maps_equal_restrictions` is for all polytopes, coordinates and marked facets with the property of Corollary 6.3 for one step, not only for those that `graded_diagram` constructs. `one_step_faces_disjoint` is the last printed sentence, for every choice. `faces_need_not_agree` shows that the case of the last sentence occurs, for each non-empty basic set S and each regular f : S → S.
The first two printed sentences are `path_restriction` (file `GradedDiagrams`). Clean: only the three standard axioms. No cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `equal_maps_equal_restrictions` STRONGER: also for paths without a step. `one_step_faces_disjoint` SAME for the last sentence; the disjointness of the marked facets is its hypothesis, from Corollary 6.3.
* `faces_need_not_agree` WEAKER than the last sentence: it has examples with one set S and one map f : S → S only. `one_step_faces_disjoint` has the general case.
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

open GradedDiagram

/-- **Text after Corollary 6.3:** "if two paths from b to a have the same composed map, then their restriction maps are equal, because Θ_a is injective, and in each realization of P_b the two faces at their ends have the same shape."
Hand proof: `path_restriction` for both paths, and Θ_a is injective; then `same_shape_of_equal_maps`.
Fidelity: the same statement, for every choice of polytopes P, coordinates Θ, marked facets e and restriction maps ρ with the property of Corollary 6.3 for one step (the hypothesis `h`). Paths without a step are allowed too. -/
theorem equal_maps_equal_restrictions (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} [∀ i a, Fintype (V i a)] {P : ∀ i a, V i a → Fin (d + i) → ℝ} (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
    (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k)))
    (h : ∀ i b k, IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) {i j : ℕ} {b : D.Node i} {a : D.Node j}
    (π π' : D.Path b a) (q : π.map = π'.map) :
    π.res ρ = π'.res ρ ∧ ∀ w : Realization (P i b), (∃ G₁ : Realization (P j a), IsFaceWithShape G₁.1 w.1 (π.names e)) ∧ (∃ G₂ : Realization (P j a), IsFaceWithShape G₂.1 w.1 (π'.names e)) ∧
      ∀ G₁ G₂ : Realization (P j a), IsFaceWithShape G₁.1 w.1 (π.names e) → IsFaceWithShape G₂.1 w.1 (π'.names e) → IsProjIso G₁.1 G₂.1 (Equiv.refl _) := by
  have k := path_restriction D Θ e ρ h π
  have k' := path_restriction D Θ e ρ h π'
  have r : π.res ρ = π'.res ρ := funext fun c => (Θ j a).injective ((k.2 c).trans ((congrFun q _).trans (k'.2 c).symm))
  exact ⟨r, same_shape_of_equal_maps k.1 k'.1 r⟩

/-- **Text after Corollary 6.3:** "They need not be the same face: if a(b,1) = a(b,2) and f_{b,1} = f_{b,2}, the two marked facets are disjoint."
Hand proof: the marked facets of one node are pairwise disjoint, and a polytope has a vertex, so disjoint faces are different.
Fidelity: stronger; two different arrows k, k' from b always give disjoint and different faces, also with different ends or maps. The faces are those at the ends of the two paths with one step. -/
theorem one_step_faces_disjoint (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} {P : ∀ i a, V i a → Fin (d + i) → ℝ} (poly : ∀ i a, IsPolytope (P i a)) (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) {i : ℕ} (b : D.Node (i + 1))
    (pd : PairwiseDisjoint (e i b)) {k k' : D.Arrow i b} (ne : k ≠ k') :
    Disjoint (Set.range ((Path.cons b k (.nil _)).names e)) (Set.range ((Path.cons b k' (.nil _)).names e)) ∧
      Set.range ((Path.cons b k (.nil _)).names e) ≠ Set.range ((Path.cons b k' (.nil _)).names e) := by
  have D1 : Disjoint (Set.range ((Path.cons b k (.nil _)).names e)) (Set.range ((Path.cons b k' (.nil _)).names e)) := pd k k' ne
  refine ⟨D1, fun q => ?_⟩
  rw [← q] at D1
  have D1 := Set.range_eq_empty_iff.1 (disjoint_self.1 D1)
  have := (poly i (D.tgt i b k)).1
  rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
  exact AffineSubspace.bot_ne_top ℝ _ _ this

/-- The diagram with one node on each level, the same basic set `S` at each node, and two arrows from each node with the same map `f`. -/
abbrev twoArrows {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {f : S → S} (hf : IsRegularMap f) : GradedDiagram where
  Node := fun _ => Unit
  num := fun _ _ => n
  space := fun _ _ => S
  Arrow := fun _ _ => Fin 2
  tgt := fun _ _ _ => ()
  map := fun _ _ _ => f
  finite := fun _ _ => inferInstance
  basic := fun _ _ => hS
  nonempty := fun _ _ => ne
  regular := fun _ _ _ => hf

/-- **Text after Corollary 6.3:** "They need not be the same face". The case occurs: for each non-empty basic set S, each regular map f : S → S and d ≥ 4 there are polytopes P_i of dimension d + i with shape spaces S, each P_{i+1} with two marked facets of the type of P_i, both with the restriction map f; the two restriction maps are equal and the two facets are disjoint, so different.
Hand proof: `graded_diagram` for the diagram with one node on each level and two arrows with the same map f; then `one_step_faces_disjoint`.
Fidelity: an example for the printed sentence with a(b,1) = a(b,2) and f_{b,1} = f_{b,2} = f. -/
theorem faces_need_not_agree {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {f : S → S} (hf : IsRegularMap f) {d : ℕ} (hd : 4 ≤ d) :
    ∃ (V : ℕ → Type) (_ : ∀ i, Fintype (V i)) (P : ∀ i, V i → Fin (d + i) → ℝ) (Θ : ∀ i, ShapeSpace (P i) ≃ₜ S) (e : ∀ i, Fin 2 → V i → V (i + 1)) (ρ : ∀ i, Fin 2 → ShapeSpace (P (i + 1)) → ShapeSpace (P i)),
      (∀ i, IsPolytope (P i) ∧ IsBiregular (Θ i)) ∧
      (∀ i k, IsFacet (P (i + 1)) (Set.range (e i k)) ∧ IsRestrictionMap (P i) (P (i + 1)) (e i k) (ρ i k) ∧ ∀ c, Θ i (ρ i k c) = f (Θ (i + 1) c)) ∧
      ∀ i, ρ i 0 = ρ i 1 ∧ Disjoint (Set.range (e i 0)) (Set.range (e i 1)) ∧ Set.range (e i 0) ≠ Set.range (e i 1) := by
  obtain ⟨V, fV, P, Θ, e, ρ, h1, h2, h3, -, h5⟩ := graded_diagram (twoArrows hS ne hf) hd 0
  refine ⟨fun i => V i (), fun i => fV i (), fun i => P i (), fun i => Θ i (), fun i k => e i () k, fun i k => ρ i () k, fun i => ⟨(h1 i ()).1, (h1 i ()).2.2.2.1⟩, fun i k => h3 i () k, fun i => ⟨?_, ?_⟩⟩
  · let π : Fin 2 → (twoArrows hS ne hf).Path (i := i + 1) (j := i) () () := fun k => Path.cons (D := twoArrows hS ne hf) (i := i) () k (Path.nil (D := twoArrows hS ne hf) (i := i) ())
    exact h5 (π 0) (π 1) (funext fun _ => rfl)
  · exact one_step_faces_disjoint (twoArrows hS ne hf) (fun i a => (h1 i a).1) e (i := i) () (h2 i ()) (k := (0 : Fin 2)) (k' := (1 : Fin 2)) (show (0 : Fin 2) ≠ 1 by decide)

end MarkedFacets.Marked
