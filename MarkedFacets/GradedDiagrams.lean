/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem C(i) in the sharper form without symmetries gives, for a basic set, regular maps from it into the shape spaces of finitely many polytopes of smaller dimension, and regular coordinates of these spaces, one polytope with pairwise disjoint marked faces of these types whose restriction maps
are the given maps. Go up level by level. At a node b of level i + 1 the polytopes at the ends of its finitely many arrows are already chosen, in dimension d + i; apply the statement in dimension d + i + 1 to the set at b and to all arrows of b together. A marked face of dimension d + i in a polytope of dimension
d + i + 1 is a facet. Paths: a marked face of a marked face is a marked face, and its shape is unique up to a projective map, so the composition of two restriction maps is the restriction map to the composed face (`restriction_comp`). By induction on the path the composed restriction map is, in the coordinates Θ, the composed
map of the diagram. The Θ are bijective, so equal composed maps give equal composed restriction maps.

=== FIDELITY
Printed (after Corollary 6.3): "A path from b to a consists of a sequence b = b_0, b_1, …, b_k = a, k ≥ 1, and of numbers r_0, …, r_{k-1} with b_{l+1} = a(b_l, r_l). It leads to a face of P_b of the type of P_a [...]. In the coordinates Θ_b and Θ_a the restriction map to this face is the composition of the maps f_{b_l, r_l}.
So if two paths from b to a have the same composed map, then their restriction maps are equal, because Θ_a is injective, and in each realization of P_b the two faces at their ends have the same shape. They need not be the same face [...]."
The first two sentences are `path_restriction`, for any polytopes with the property of Corollary 6.3 for one step; `Path` also has the path without a step. Corollary 6.3 is Corollary 1.2, used level by level from the bottom up; in the words of the paper it is `levels` in Levels.lean.
Lean: `graded_diagram`. The first dimension is any d ≥ 4. The diagram can have infinitely many nodes; only the arrows of one node are finitely many, so a finite diagram is a case (empty levels from some level on). Arrows go down by exactly one level. `Path` lists the arrows of a path; `Path.map`, `Path.res`, `Path.names`
are the compositions of the maps, of the restriction maps and of the marked faces. Commuting paths have equal composed restriction maps; nothing is said about the composed faces themselves. The theorem also says that the polytopes have no symmetry, and it has a clause on fields. The core is the library theorem PT4.Mp.every_map, part 7; new here
are the words of Challenge.lean, the facets, and all statements on paths. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `path_restriction` STRONGER than the first sentences on paths, for all polytopes with the property of Corollary 6.3 for one step. `graded_diagram` WEAKER than the sentence on two paths with the same composed map: it is only about the polytopes that it constructs. `equal_maps_equal_restrictions` (file `PathsEveryChoice`) has this sentence for every choice of the polytopes, and `one_step_faces_disjoint` there has the last printed sentence. `restriction_comp` and `restriction_refl` are steps.

=== STATEMENTS
`restriction_comp` `restriction_refl` `path_restriction` `graded_diagram`
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

/-- The polytope `v` has no symmetry: the identity is the only automorphism of its face lattice. -/
def HasNoSymmetry {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∀ σ : V ≃ V, IsCombIso v v σ → σ = Equiv.refl V

/-- A graded diagram of non-empty basic sets and regular maps: nodes on the levels `0, 1, 2, …`, a non-empty basic set at each node, and finitely many arrows from each node of the level `i + 1` to nodes of
the level `i`, each with a regular map. A finite diagram has finitely many nodes. -/
structure GradedDiagram where
  /-- the nodes of the level `i` -/
  Node : ℕ → Type
  /-- the number of the coordinates at a node -/
  num : ∀ i, Node i → ℕ
  /-- the basic set at a node -/
  space : ∀ i a, Set (Fin (num i a) → ℝ)
  /-- the arrows that start at a node of the level `i + 1` -/
  Arrow : ∀ i, Node (i + 1) → Type
  /-- the end of an arrow, a node of the level `i` -/
  tgt : ∀ i b, Arrow i b → Node i
  /-- the map of an arrow -/
  map : ∀ i b k, space (i + 1) b → space i (tgt i b k)
  finite : ∀ i b, Finite (Arrow i b)
  basic : ∀ i a, IsBasic (space i a)
  nonempty : ∀ i a, (space i a).Nonempty
  regular : ∀ i b k, IsRegularMap (map i b k)

namespace GradedDiagram
variable (D : GradedDiagram)

/-- The paths of arrows, from a node to a node of the same or a lower level. -/
inductive Path : ∀ {i j : ℕ}, D.Node i → D.Node j → Type
  | nil {i : ℕ} (a : D.Node i) : Path a a
  | cons {i j : ℕ} (b : D.Node (i + 1)) (k : D.Arrow i b) {a : D.Node j} (π : Path (D.tgt i b k) a) : Path b a

variable {D}

/-- The composition of the maps along a path. -/
def Path.map : ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → D.space i b → D.space j a
  | _, _, _, _, .nil _, y => y
  | _, _, _, _, .cons b k π, y => π.map (D.map _ b k y)

/-- The composition of the restriction maps `ρ` along a path. -/
def Path.res {d : ℕ} {V : ∀ i, D.Node i → Type} {P : ∀ i a, V i a → Fin (d + i) → ℝ} (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k))) :
    ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → ShapeSpace (P i b) → ShapeSpace (P j a)
  | _, _, _, _, .nil _, c => c
  | _, _, _, _, .cons b k π, c => π.res ρ (ρ _ b k c)

/-- The composition of the marked faces `e` along a path: the copy of the polytope at the end of the path as a face of the polytope at its start. -/
def Path.names {V : ∀ i, D.Node i → Type} (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) : ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j}, D.Path b a → V j a → V i b
  | _, _, _, _, .nil _, x => x
  | _, _, _, _, .cons b k π, x => e _ b k (π.names e x)

end GradedDiagram

/-- The restriction to a face of a marked face is the composition of the two restriction maps. -/
theorem restriction_comp {I J V : Type} [Finite V] {r s d : ℕ} {G : I → Fin r → ℝ} {H : J → Fin s → ℝ} {v : V → Fin d → ℝ} {e : I → J} {e' : J → V} {ρ : ShapeSpace H → ShapeSpace G} {ρ' : ShapeSpace v → ShapeSpace H}
    (h : IsRestrictionMap G H e ρ) (h' : IsRestrictionMap H v e' ρ') : IsRestrictionMap G v (fun x => e' (e x)) fun c => ρ (ρ' c) := fun w => by
  obtain ⟨⟨H', a1⟩, a2⟩ := h' w
  obtain ⟨⟨G', b1⟩, b2⟩ := h H'
  have t : IsFaceWithShape G'.1 w.1 fun x => e' (e x) := PT4.Fd.FaceAs.trans (ε := e) (e := e') b1 a1
  refine ⟨⟨G', t⟩, fun G'' h'' => ?_⟩
  show ρ (ρ' (classOf w)) = _
  rw [a2 H' a1, b2 G' b1]
  exact PT4.Mp.cl_of_face (q := G) t h''

/-- The identity is the restriction map to the whole polytope. -/
theorem restriction_refl {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : IsRestrictionMap v v (fun x => x) fun c => c := fun w => by
  have t : IsFaceWithShape w.1 w.1 fun x => x := ⟨fun _ _ h => h, ⟨0, 0, fun _ => by simp, by ext; simp⟩, LinearMap.id, fun _ => 1, fun _ _ h => h, fun i => ⟨one_pos, by simp⟩⟩
  exact ⟨⟨w, t⟩, fun G' h => PT4.Mp.cl_of_face (q := v) t h⟩

/-- Along each path the composition of the restriction maps is the restriction map to the composed face, and it is the composition of the maps of the diagram. -/
theorem path_restriction (D : GradedDiagram) {d : ℕ} {V : ∀ i, D.Node i → Type} [∀ i a, Fintype (V i a)] {P : ∀ i a, V i a → Fin (d + i) → ℝ} (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
    (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k)))
    (h : ∀ i b k, IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) {i j : ℕ} {b : D.Node i} {a : D.Node j} (π : D.Path b a) :
    IsRestrictionMap (P j a) (P i b) (π.names e) (π.res ρ) ∧ ∀ c, Θ j a (π.res ρ c) = π.map (Θ i b c) := by
  induction π with
  | nil a => exact ⟨restriction_refl _, fun c => rfl⟩
  | cons b k π ih =>
    refine ⟨restriction_comp ih.1 (h _ b k).1, fun c => ?_⟩
    show Θ _ _ (π.res ρ (ρ _ b k c)) = π.map (D.map _ b k (Θ _ b c))
    rw [ih.2, ← (h _ b k).2]

/-- **Graded diagrams of polytopes.** Let `d ≥ 4`, and let `D` be a graded diagram of non-empty basic sets and regular maps, with finitely many arrows from each node. There are polytopes `P i a`, one for each node
`a` of each level `i`, of dimension `d + i`, without a symmetry and with more than `N` vertices, and homeomorphisms `Θ i a` from their shape spaces onto the sets of the diagram, regular in both directions and compatible with
all subfields of `ℝ`. For each node `b` of level `i + 1` the arrows `k` of `b` belong to pairwise disjoint marked facets `e i b k` of `P (i + 1) b`, of the types of the polytopes at the ends of the arrows, and in these coordinates the restriction
map to `e i b k` is the map of the arrow. Along each path the composition of the restriction maps is the restriction map to the composed face, and it is the composition of the maps of the diagram. So two paths with the same ends and
the same composed map in the diagram have the same composed restriction map. -/
theorem graded_diagram (D : GradedDiagram) {d : ℕ} (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : ∀ i, D.Node i → Type) (_ : ∀ i a, Fintype (V i a)) (P : ∀ i a, V i a → Fin (d + i) → ℝ) (Θ : ∀ i a, ShapeSpace (P i a) ≃ₜ D.space i a)
      (e : ∀ i b k, V i (D.tgt i b k) → V (i + 1) b) (ρ : ∀ i b k, ShapeSpace (P (i + 1) b) → ShapeSpace (P i (D.tgt i b k))),
      (∀ i a, IsPolytope (P i a) ∧ N < Fintype.card (V i a) ∧ HasNoSymmetry (P i a) ∧ IsBiregular (Θ i a) ∧ ∀ c (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ i a c).1 k ∈ L) ∧
      (∀ i b, PairwiseDisjoint (e i b)) ∧
      (∀ i b k, IsFacet (P (i + 1) b) (Set.range (e i b k)) ∧ IsRestrictionMap (P i (D.tgt i b k)) (P (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (D.tgt i b k) (ρ i b k c) = D.map i b k (Θ (i + 1) b c)) ∧
      (∀ {i j : ℕ} {b : D.Node i} {a : D.Node j} (π : D.Path b a), IsRestrictionMap (P j a) (P i b) (π.names e) (π.res ρ) ∧ ∀ c, Θ j a (π.res ρ c) = π.map (Θ i b c)) ∧
      ∀ {i j : ℕ} {b : D.Node i} {a : D.Node j} (π π' : D.Path b a), π.map = π'.map → π.res ρ = π'.res ρ := by
  have := D.finite
  obtain ⟨V, fV, P, e, Θ, ρ, h1, h2, h3⟩ := (PT4.Mp.every_map.2.2.2.2.2.2 d).2 hd D.Node (fun i a => Fin (D.num i a)) D.space D.Arrow D.tgt D.map D.basic D.nonempty D.regular N
  have key := fun {i j : ℕ} {b : D.Node i} {a : D.Node j} (π : D.Path b a) => path_restriction D (P := P) Θ e ρ (fun i b k => h3 i b k) π
  refine ⟨V, fV, P, Θ, e, ρ, fun i a => ⟨(h1 i a).2.1, (h1 i a).1, (h1 i a).2.2.1, (h1 i a).2.2.2.1, (h1 i a).2.2.2.2⟩, h2, fun i b k => ⟨?_, h3 i b k⟩, key, fun π π' h => funext fun c => ?_⟩
  · obtain ⟨⟨G, hG⟩, -⟩ := (h3 i b k).1 (PT4.G.base (h1 (i + 1) b).2.1)
    exact (PT4.Hd.face_facet_dim G.2.1 (h1 (i + 1) b).2.1 hG).2.1
  · exact (Θ _ _).injective (((key π).2 c).trans ((congrFun h _).trans ((key π').2 c).symm))

end MarkedFacets.Marked
