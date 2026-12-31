/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.GradedDiagrams
public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Level 0: Corollary 1.2 in dimension d without marked faces. From level i to level i+1: for each b apply Corollary 1.2 in dimension d+i+1 to S_b, to the types P_{a(b,r)}, to the coordinates Θ_{a(b,r)} and to the maps f_{b,r}. The nodes of one level are independent of each other, so a choice at each node is enough. A marked face of dimension d+i in a polytope of dimension d+i+1 is a facet. In Lean this is a case of
`graded_diagram`. The last sentence: if ρ = ρ', then the shapes of the two faces of w are ρ[w] = ρ'[w], one class of realizations of G, and two realizations in one class are projectively equivalent.

=== FIDELITY
Printed (Corollary 6.3): "Let d ≥ 4. Let A_0, A_1, A_2, … be pairwise disjoint sets, some of them possibly empty, and for each i ≥ 0 and each a ∈ A_i let S_a be a non-empty basic set. For each i ≥ 0 and each b ∈ A_{i+1} let finitely many regular maps f_{b,r}: S_b → S_{a(b,r)}, 1 ≤ r ≤ m_b, be given, with a(b,r) ∈ A_i; the numbers m_b ≥ 0 are arbitrary, and the a(b,r) need not be different.
There are, for all i and all a ∈ A_i, a polytope P_a of dimension d+i and a homeomorphism Θ_a: M(P_a) → S_a, regular in both directions, such that each P_b, b ∈ A_{i+1}, has pairwise disjoint marked facets e_{b,1}, …, e_{b,m_b} with the following property: e_{b,r} has the type of P_{a(b,r)}, and Θ_{a(b,r)} ∘ res_{e_{b,r}} = f_{b,r} ∘ Θ_b."
Lean: `levels`; the sets A_i are types, so they are disjoint; r runs from 0 to m_b - 1. That e_{b,r} has the type of P_{a(b,r)} is in `IsRestrictionMap`: in each realization the marked face is projectively equivalent, vertex by vertex, to a realization of P_{a(b,r)}.
Printed (after it): "if two paths from b to a have the same composed map, then in each realization of P_b the two faces at their ends have the same shape. They need not be the same face." Lean: `graded_diagram` (last two clauses) gives equal composed restriction maps, and `same_shape_of_equal_maps` gives the same shape. "They need not be the same face" is `one_step_faces_disjoint` (file `PathsEveryChoice`), and `equal_maps_equal_restrictions` there has the first sentence for every choice of the polytopes. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `levels` SAME as Corollary 6.3. `same_shape_of_equal_maps` SAME as "the two faces have the same shape", for any polytopes.

=== STATEMENTS
`levels` `same_shape_of_equal_maps`
-/

open MarkedFacets.Challenge MarkedFacets.Solution

namespace MarkedFacets.Marked

/-- **Diagrams with levels.** Let `d ≥ 4`. For each `i ≥ 0` let `A i` be a type of nodes, possibly empty, and for each `a` in `A i` let `S i a` be a non-empty basic set. For each `b` in `A (i + 1)` let finitely many regular maps `f i b r : S_b → S_{a(b, r)}` be given, `r < m i b`, with `a(b, r)` in `A i`.
There are for all `i` and all `a` in `A i` a polytope `P i a` of dimension `d + i` and a homeomorphism `Θ i a : M(P_a) → S_a`, regular in both directions, such that each `P_b`, `b` in `A (i + 1)`, has pairwise disjoint marked facets `e_{b, r}`, `r < m i b`, of the types of the `P_{a(b, r)}`, and
`Θ_{a(b, r)} ∘ res = f_{b, r} ∘ Θ_b` for the restriction map to `e_{b, r}`. -/
theorem levels {d : ℕ} (hd : 4 ≤ d) (A : ℕ → Type) (n : ∀ i, A i → ℕ) (S : ∀ i a, Set (Fin (n i a) → ℝ)) (hS : ∀ i a, IsBasic (S i a)) (ne : ∀ i a, (S i a).Nonempty)
    (m : ∀ i, A (i + 1) → ℕ) (a : ∀ i b, Fin (m i b) → A i) (f : ∀ i b r, S (i + 1) b → S i (a i b r)) (hf : ∀ i b r, IsRegularMap (f i b r)) :
    ∃ (V : ∀ i, A i → Type) (_ : ∀ i a, Fintype (V i a)) (P : ∀ i a, V i a → Fin (d + i) → ℝ) (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ S i a)
      (e : ∀ i b r, V i (a i b r) → V (i + 1) b) (res : ∀ i b r, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (a i b r))),
      (∀ i a, IsPolytope (P i a) ∧ IsBiregular (Θ i a)) ∧ (∀ i b, PairwiseDisjoint (e i b)) ∧
      ∀ i b r, IsFacet (P (i + 1) b) (Set.range (e i b r)) ∧ IsRestrictionMap (P i (a i b r)) (P (i + 1) b) (e i b r) (res i b r) ∧ ∀ c, Θ i (a i b r) (res i b r c) = f i b r (Θ (i + 1) b c) := by
  obtain ⟨V, fV, P, Θ, e, ρ, h1, h2, h3, -⟩ := graded_diagram ⟨A, n, S, fun i b => Fin (m i b), a, f, fun _ _ => inferInstance, hS, ne, hf⟩ hd 0
  exact ⟨V, fV, P, Θ, e, ρ, fun i a => ⟨(h1 i a).1, (h1 i a).2.2.2.1⟩, h2, h3⟩

/-- **The sentence after it.** Let two restriction maps of a polytope, to two marked faces of the type of one polytope `G`, be equal. Then in each realization the two marked faces have the same shape: the realizations of `G` that they give, name by name, are projectively equivalent. -/
theorem same_shape_of_equal_maps {I V : Type} {r d : ℕ} {G : I → Fin r → ℝ} {v : V → Fin d → ℝ} {e e' : I → V} {ρ ρ' : ShapeSpace v → ShapeSpace G} (h : IsRestrictionMap G v e ρ) (h' : IsRestrictionMap G v e' ρ') (q : ρ = ρ')
    (w : Realization v) : (∃ G₁ : Realization G, IsFaceWithShape G₁.1 w.1 e) ∧ (∃ G₂ : Realization G, IsFaceWithShape G₂.1 w.1 e') ∧
      ∀ G₁ G₂ : Realization G, IsFaceWithShape G₁.1 w.1 e → IsFaceWithShape G₂.1 w.1 e' → IsProjIso G₁.1 G₂.1 (Equiv.refl I) :=
  ⟨(h w).1, (h' w).1, fun G₁ G₂ h1 h2 => classOf_eq.1 (((h w).2 G₁ h1).symm.trans ((congrFun q _).trans ((h' w).2 G₂ h2)))⟩

end MarkedFacets.Marked
