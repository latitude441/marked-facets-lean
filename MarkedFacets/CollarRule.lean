/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CollarCoordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10: the rule for the collar

PRINTED (Section 10, "Collars"): "Let a cell C_j of our fans be the cone over a 3-polytope K that has triangles as 2-faces and an inner point c. Let the cells that meet K in a 2-face fill the homothetic collar between K and c+(1+ϱ)(K-c), ϱ(y)>0, with one frustum over each 2-face. We want to subdivide finely without dividing K. Let ϱ₀>0 be a constant smaller than all ϱ(y), and cut the collar at 1+ϱ₀. Divide the outer frusta into simplices by the order of the names, and take the edgewise subdivision outside the thin collar. In the thin collar do not divide K; divide the side e×[1,1+ϱ₀] over each edge e, with its top edge already divided, from the first vertex of e, and then divide each thin frustum from the mean of its vertices. This is one constant rule. In the use below Υ_y is linear on the cones over K and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one ϑ."

HAND PROOF. Put x_a = p_a - c for the vertices p_a of K. Each point x is c + Σ z_a x_a for exactly one list z ≥ 0 whose support is in a face of K (`phi_surj`, `phi_inj`): divide x - c by the greatest value M of the facet forms h_B on it; M > 0, because K is bounded; the point c + (x-c)/M is in the facet B. If two lists give one point, then the facet forms show that they have one sum and lie in one triangle, and there the vertices are affinely independent. Moreover x ∈ c + λ(K - c) exactly if Σ z_a ≤ λ. So the collar is the set 1 ≤ Σ z_a ≤ 1+ϱ, and all is a statement on lists of coordinates.
Uniqueness (`table_inj`, in the file `CollarCoordinates`). (1) Let a point of the walls have the weights α on the inner vertices and β on the outer ones, z = α + (1+ϱ)B, where B is the mixture of the places of the outer vertices with the weights β. The sum of z gives Σβ, so Σα. If Σβ = 0 or Σα = 0, the point is on the inner or outer boundary. Else it is in a side over an edge {a,b}, a < b, and α_b = max(0, z_b - (1+ϱ)Σβ): in a simplex of a∗τ we have α_b = 0 and B_b ≤ Σβ, and in the triangle a, b, b' we have B_b = Σβ. So z determines α, then B, then β, because the outer division is a division. If the point is over two edges, it is over one vertex, and this is clear. (2) Let z = z⁰ + s m, where m is the mean for the triangle A and z⁰ belongs to a point of the walls with the total weight 1 - s. One of the five inequalities of the frustum over A is an equality at z⁰, and it is strict at m. So s is the least possible weight of m, so it depends only on z, and then z⁰ is determined. A mixture with s > 0 has all three coordinates in A positive, so it determines A.
Covering (`table_cov`). A point over an edge with 1 < Σz < 1+ϱ is in the triangle a, b, b' if z_b ≥ (1+ϱ)t, t = (Σz-1)/ϱ, else in some a∗τ. For a point with three positive coordinates take the ray from the mean through the point: it leaves the frustum in a point of the walls.

FIDELITY. `Body3 p c T h`: K is the hull of the points p_a; T is the list of its 2-faces, all triangles; h_B is the form of the plane of B, normalized to 1 on B at the origin c; c is an inner point, because all h_B are 0 < 1 there; each vertex is on a 2-face; K is the intersection of the half-spaces of its 2-faces. These are the standard facts on a 3-polytope with an inner point, and they are the hypotheses. No dimension of the space is assumed. `tetrahedron_body`: a tetrahedron meets them. `faces T` is the list of all faces: the subsets of the triangles. `Outer …`: the outer boundary, the boundary of c+(1+ϱ)(K-c), is already divided, with the vertices q_u, u in U, and the table G; `car u` is the face of K below q_u; each vertex of K has its outer copy `top a` among the q_u; a simplex of G is in one face. `outer_exists`: such a division exists for each K.  "The top edge already divided" is the part of this division over the edge. The order of the names of the vertices is the order of V; the first vertex of e is its least one.
`Table (faces T) G car top` is the rule: a list of sets of names in which no position occurs, neither p, q, c nor ϱ; so it is one constant table for a family over S, if G and car are constant. The third kind of names is one name for each triangle, with the position `mid`, the mean of the six vertices of its frustum. A division is a table T with a position for each name such that each point has exactly one list of weights with support in the table (`collar_complex` gives the usual form: each simplex has affinely independent vertices, and two simplices meet in the simplex of their common names).
`collar_rule`: (i) parts of a simplex are simplices; (ii) each point has at most one list of weights; (iii) the simplices fill exactly the collar: the points x of c+(1+ϱ)(K-c) with h_B(x-c) ≥ 1 for some 2-face B, that is, x is not strictly inside all planes of K; (iv) over each face A of K the simplices carried by A fill the part of the collar over A: so the division of a side is the same from both frusta; (v) K is not divided: the simplices with inner names only are the faces of K; (vi) the outer division is not changed. ϱ is here the printed ϱ₀. NOT STATED HERE: the division of the outer frusta by the order of the names with its edgewise subdivision (the collar outside 1+ϱ₀; here it enters only through its trace on the outer boundary, the hypothesis `Outer`), and the last printed sentence on the maps Υ_y and the small cones. They are in `OuterFrusta.lean` and `SmallCones.lean`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `collar_rule` SAME, for the thin collar only: the printed rule (first vertex of each edge, then the mean of the six vertices) gives a complex with one table that fills the collar, also over each face, with K and the given outer division unchanged. `collar_complex` SAME, for the thin collar only: the parts are simplices, and two of them meet exactly in the simplex of their common names.
* Against the whole printed passage both are WEAKER. The outer frusta and the whole rule are in `OuterFrusta.lean`, where the hypothesis `Outer` is proved for the printed rule (`outer_of_edge`), and the last printed sentence is in `SmallCones.lean`.
* `phi_surj`, `phi_inj` WEAKER: steps: the cones over the faces of K cover the space, and they meet only in common faces. `outer_exists` and `tetrahedron_body` DIFFERENT: they are not printed claims; they show only that the hypotheses `Outer` and `Body3` can be met.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V] {U : Type} [Fintype U] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The faces of `K`: the sets of vertices contained in one of the triangles. -/
def faces (T : Set (Finset V)) : Set (Finset V) := {A | ∃ B ∈ T, A ⊆ B}

/-- `K` is the polytope with the vertices `p`, its 2-faces are the triangles `T`, and `c` is an inner point; `h B` is the form with the value `1` on the plane of `B`, for the origin `c`. -/
structure Body3 (p : V → E) (c : E) (T : Set (Finset V)) (h : Finset V → E →ₗ[ℝ] ℝ) : Prop where
  ne : T.Nonempty
  three : ∀ B ∈ T, B.card = 3
  vert : ∀ a, ∃ B ∈ T, a ∈ B
  form : ∀ B ∈ T, ∀ a, h B (p a - c) ≤ 1 ∧ (h B (p a - c) = 1 ↔ a ∈ B)
  tri : ∀ B ∈ T, AffineIndependent ℝ fun a : B => p a
  hull : ∀ x, x ∈ convexHull ℝ (Set.range p) ↔ ∀ B ∈ T, h B (x - c) ≤ 1

/-- the point of the cone from `c` with the coordinates `z` -/
noncomputable def phi (p : V → E) (c : E) (z : V → ℝ) : E := ∑ a, z a • (p a - c)

variable {p : V → E} {c : E} {T : Set (Finset V)} {h : Finset V → E →ₗ[ℝ] ℝ}

theorem h_phi (B : Finset V) (z : V → ℝ) : h B (phi p c z) = ∑ a, z a * h B (p a - c) := by simp [phi]

theorem h_le (K : Body3 p c T h) {B : Finset V} (hB : B ∈ T) {z : V → ℝ} (z0 : ∀ a, 0 ≤ z a) : h B (phi p c z) ≤ ∑ a, z a := by
  rw [h_phi]; exact Finset.sum_le_sum fun a _ => by nlinarith [(K.form B hB a).1, z0 a]

theorem h_eq (K : Body3 p c T h) {B : Finset V} (hB : B ∈ T) {z : V → ℝ} (s : supp z ⊆ B) : h B (phi p c z) = ∑ a, z a := by
  rw [h_phi]; exact Finset.sum_congr rfl fun a _ => by
    by_cases q : z a = 0
    · rw [q, zero_mul]
    · rw [(K.form B hB a).2.2 (s (mem_supp.2 q)), mul_one]

theorem phi_inj (K : Body3 p c T h) {z z' : V → ℝ} (z0 : ∀ a, 0 ≤ z a) (z0' : ∀ a, 0 ≤ z' a) (s : supp z ∈ faces T) (s' : supp z' ∈ faces T) (e : phi p c z = phi p c z') : z = z' := by
  obtain ⟨B, hB, s⟩ := s
  obtain ⟨B', hB', s'⟩ := s'
  have t : ∑ a, z a = ∑ a, z' a := le_antisymm (by rw [← h_eq K hB s, e]; exact h_le K hB z0') (by rw [← h_eq K hB' s', ← e]; exact h_le K hB' z0)
  have s2 : supp z' ⊆ B := fun a ha => by
    have q : ∑ a, z' a * (1 - h B (p a - c)) = 0 := by
      have := h_eq K hB s; rw [e, h_phi, t] at this
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [this, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (z0' a) (sub_nonneg.2 (K.form B hB a).1)).1 q a (mem_univ a)
    exact (K.form B hB a).2.1 (by linarith [(mul_eq_zero.1 this).resolve_left (mem_supp.1 ha)])
  have o : ∀ a, a ∉ B → z a - z' a = 0 := fun a ha => by
    have z1 : z a = 0 := by by_contra k; exact ha (s (mem_supp.2 k))
    have z2 : z' a = 0 := by by_contra k; exact ha (s2 (mem_supp.2 k))
    rw [z1, z2, sub_zero]
  have w0 : ∑ a : B, (z a - z' a) = 0 := by
    rw [Finset.sum_coe_sort B fun a => z a - z' a, Finset.sum_subset (subset_univ B) fun a _ ha => o a ha, Finset.sum_sub_distrib, t, sub_self]
  have w1 : ∑ a : B, (z a - z' a) • p a = 0 := by
    have e1 : ∑ a, (z a - z' a) • (p a - c) = 0 := by simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 e
    have e2 : ∑ a, (z a - z' a) • p a = 0 := by
      have : ∑ a, (z a - z' a) • (p a - c) = ∑ a, (z a - z' a) • p a - (∑ a, (z a - z' a)) • c := by rw [Finset.sum_smul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => smul_sub _ _ _
      rw [this, Finset.sum_sub_distrib, t, sub_self, zero_smul, sub_zero] at e1; exact e1
    rw [Finset.sum_coe_sort B fun a => (z a - z' a) • p a, Finset.sum_subset (subset_univ B) fun a _ ha => by rw [o a ha, zero_smul]]; exact e2
  have li := affineIndependent_iff.1 (K.tri B hB) univ (fun a => z a - z' a) w0 w1
  funext a
  by_cases ha : a ∈ B
  · exact sub_eq_zero.1 (li ⟨a, ha⟩ (mem_univ _))
  · exact sub_eq_zero.1 (o a ha)

omit [LinearOrder V] in
theorem hull_iff (x : E) : x ∈ convexHull ℝ (Set.range p) ↔ ∃ l : V → ℝ, (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ x = ∑ a, l a • p a := by
  constructor
  · intro hx
    refine convexHull_min (s := Set.range p) (t := {x | ∃ l : V → ℝ, (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ x = ∑ a, l a • p a}) ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      exact ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    · rintro x ⟨l, l0, l1, rfl⟩ y ⟨l', l0', l1', rfl⟩ s t hs ht st
      refine ⟨fun a => s * l a + t * l' a, fun a => add_nonneg (mul_nonneg hs (l0 a)) (mul_nonneg ht (l0' a)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l1, l1']; linarith
      · simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  · rintro ⟨l, l0, l1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun a _ => l0 a) l1 fun a _ => subset_convexHull ℝ _ ⟨a, rfl⟩

theorem phi_surj (K : Body3 p c T h) (x : E) : ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ∈ faces T ∧ x = c + phi p c z := by
  by_cases x0 : x - c = 0
  · obtain ⟨B, hB⟩ := K.ne
    exact ⟨fun _ => 0, fun _ => le_rfl, ⟨B, hB, by rw [supp_empty.2 fun _ => rfl]; exact empty_subset _⟩, by simp [phi, sub_eq_zero.1 x0]⟩
  obtain ⟨B, hB, mx⟩ := Set.exists_max_image T (fun B => h B (x - c)) (Set.toFinite T) K.ne
  have M0 : 0 < h B (x - c) := by
    by_contra k; push Not at k
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ E, f (x - c) ≠ 0 := by
      by_contra q; push Not at q; exact x0 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 q)
    -- the ray from c is in K, but K is bounded
    have ray : ∀ s : ℝ, 0 ≤ s → ∀ g : Module.Dual ℝ E, g c + s * g (x - c) ≤ ∑ a, |g (p a)| := fun s hs g => by
      have : c + s • (x - c) ∈ convexHull ℝ (Set.range p) := (K.hull _).2 fun B' hB' => by
        rw [add_sub_cancel_left, map_smul, smul_eq_mul]
        nlinarith [(mx B' hB').trans k]
      obtain ⟨l, l0, l1, e⟩ := (hull_iff _).1 this
      have e' : g c + s * g (x - c) = ∑ a, l a * g (p a) := by
        have := congrArg g e; simpa using this
      rw [e']
      refine Finset.sum_le_sum fun a _ => ?_
      have : l a ≤ 1 := l1 ▸ Finset.single_le_sum (fun a _ => l0 a) (mem_univ a)
      nlinarith [le_abs_self (g (p a)), abs_nonneg (g (p a)), l0 a]
    have two : ∀ g : Module.Dual ℝ E, 0 < g (x - c) → False := fun g hg => by
      have := ray ((∑ a, |g (p a)| + |g c| + 1) / g (x - c)) (div_nonneg (by positivity) hg.le) g
      rw [div_mul_cancel₀ _ hg.ne'] at this
      linarith [neg_abs_le (g c)]
    rcases lt_or_gt_of_ne hf with q | q
    · exact two (-f) (by simpa using q)
    · exact two f q
  have mem : c + (h B (x - c))⁻¹ • (x - c) ∈ convexHull ℝ (Set.range p) := (K.hull _).2 fun B' hB' => by
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_le_iff₀ M0, mul_one]; exact mx B' hB'
  obtain ⟨l, l0, l1, e⟩ := (hull_iff _).1 mem
  have e1 : (h B (x - c))⁻¹ • (x - c) = phi p c l := by
    unfold phi; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, l1, one_smul]
    rw [← e]; simp only [smul_sub]; abel
  refine ⟨fun a => h B (x - c) * l a, fun a => mul_nonneg M0.le (l0 a), ⟨B, hB, ?_⟩, ?_⟩
  · rw [supp_smul M0.ne']
    have q : ∑ a, l a * (1 - h B (p a - c)) = 0 := by
      have := congrArg (h B) e1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ M0.ne', h_phi] at this
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [← this, l1, sub_self]
    intro a ha
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (l0 a) (sub_nonneg.2 (K.form B hB a).1)).1 q a (mem_univ a)
    exact (K.form B hB a).2.1 (by linarith [(mul_eq_zero.1 this).resolve_left (mem_supp.1 ha)])
  · have : phi p c (fun a => h B (x - c) * l a) = h B (x - c) • phi p c l := by unfold phi; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _
    rw [this, ← e1, smul_smul, mul_inv_cancel₀ M0.ne', one_smul]; abel

/-- The outer boundary of the collar is already divided: the vertices `q u`, the table `G`; `car u` is the face of `K` below `q u`, `top a` the outer copy of `a`. -/
structure Outer (p : V → E) (c : E) (T : Set (Finset V)) (h : Finset V → E →ₗ[ℝ] ℝ) (ρ : ℝ) (q : U → E) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) : Prop where
  empty : ∅ ∈ G
  down : ∀ A ∈ G, ∀ B ⊆ A, B ∈ G
  /-- the vertex `q u` is in the open face `car u` of `c + (1 + ρ)(K - c)` -/
  place : ∀ u, ∃ m : V → ℝ, (∀ a, 0 ≤ m a) ∧ ∑ a, m a = 1 ∧ (∀ a, m a ≠ 0 ↔ a ∈ car u) ∧ q u = c + (1 + ρ) • (∑ a, m a • p a - c)
  /-- each simplex is in one face -/
  one : ∀ β ∈ G, ∃ A ∈ faces T, ∀ u ∈ β, car u ⊆ A
  copy : ∀ a, q (top a) = c + (1 + ρ) • (p a - c) ∧ car (top a) = {a} ∧ {top a} ∈ G
  /-- each point has at most one list of weights -/
  inj : ∀ β β' : U → ℝ, (∀ u, 0 ≤ β u) → (∀ u, 0 ≤ β' u) → ∑ u, β u = 1 → ∑ u, β' u = 1 → supp β ∈ G → supp β' ∈ G → ∑ u, β u • q u = ∑ u, β' u • q u → β = β'
  /-- the simplices cover the boundary of `c + (1 + ρ)(K - c)` -/
  cov : ∀ x, (∀ B ∈ T, h B (x - c) ≤ 1 + ρ) → (∃ B ∈ T, h B (x - c) = 1 + ρ) → ∃ β : U → ℝ, (∀ u, 0 ≤ β u) ∧ ∑ u, β u = 1 ∧ supp β ∈ G ∧ x = ∑ u, β u • q u

/-- The mean of the six vertices of the frustum over the triangle `A`. -/
noncomputable def mid (p : V → E) (q : U → E) (top : V → U) (A : Finset V) : E := (6 : ℝ)⁻¹ • (∑ a ∈ A, p a + ∑ a ∈ A, q (top a))

/-- The position of each name: a vertex of `K`, a vertex of the outer division, the mean of a frustum. -/
noncomputable def pos (p : V → E) (q : U → E) (top : V → U) : V ⊕ U ⊕ Finset V → E := Sum.elim p (Sum.elim q (mid p q top))

/-- The names of each kind with a weight that is not `0` are a simplex of the table. -/
def InTable (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (w : V ⊕ U ⊕ Finset V → ℝ) : Prop :=
  Table F G car top (supp fun a => w (.inl a)) (supp fun u => w (.inr (.inl u))) (supp fun A => w (.inr (.inr A)))

/-- `w` is a list of weights for the table. -/
structure Weights (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (w : V ⊕ U ⊕ Finset V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  tab : InTable F G car top w

variable {ρ : ℝ} {q : U → E} {G : Set (Finset U)} {car : U → Finset V} {top : V → U}

theorem q_phi {m : V → ℝ} (m1 : ∑ a, m a = 1) : ∑ a, m a • p a - c = phi p c m := by
  unfold phi; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, m1, one_smul]

theorem sum_phi {ι : Type} [Fintype ι] (l : ι → ℝ) (z : ι → V → ℝ) : ∑ i, l i • phi p c (z i) = phi p c fun a => ∑ i, l i * z i a := by
  unfold phi; simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem smul_phi (l : ℝ) (z : V → ℝ) : l • phi p c z = phi p c fun a => l * z a := by
  unfold phi; simp only [Finset.smul_sum, smul_smul]

theorem mid_phi (O : Outer p c T h ρ q G car top) {A : Finset V} (hA : A.card = 3) : mid p q top A - c = phi p c (mean ρ A) := by
  have e1 : ∑ a ∈ A, p a = ∑ a ∈ A, (p a - c) + (3 : ℝ) • c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hA, ← Nat.cast_smul_eq_nsmul ℝ]; push_cast; abel
  have e2 : ∑ a ∈ A, q (top a) = (1 + ρ) • ∑ a ∈ A, (p a - c) + (3 : ℝ) • c := by
    rw [Finset.sum_congr rfl fun a _ => (O.copy a).1, Finset.sum_add_distrib, Finset.sum_const, hA, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]; push_cast; abel
  have e3 : phi p c (mean ρ A) = ((1 + ρ / 2) / 3) • ∑ a ∈ A, (p a - c) := by
    unfold phi mean; simp only [ite_smul, zero_smul]; rw [Finset.sum_ite_mem, univ_inter, Finset.smul_sum]
  rw [e3]; unfold mid; rw [e1, e2]; module

/-- the data in coordinates -/
theorem data (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) : ∃ m : U → V → ℝ, Data (faces T) G car top m ∧ ∀ u, q u - c = phi p c fun a => (1 + ρ) * m u a := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  choose m m0 m1 mc hq using O.place
  have hq' : ∀ u, q u - c = phi p c fun a => (1 + ρ) * m u a := fun u => by rw [hq, q_phi (m1 u), add_sub_cancel_left, smul_phi]
  have key : ∀ β : U → ℝ, ∑ u, β u = 1 → ∑ u, β u • q u = c + phi p c fun a => (1 + ρ) * ∑ u, β u * m u a := fun β b1 => by
    have : ∑ u, β u • q u - c = ∑ u, β u • (q u - c) := by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, b1, one_smul]
    rw [← sub_eq_iff_eq_add', this]; simp only [hq']; rw [sum_phi]; congr 1; funext a; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  refine ⟨m, ⟨?_, ?_, ?_, O.empty, O.down, m0, m1, mc, fun a => (O.copy a).2, ?_, ?_⟩, hq'⟩
  · obtain ⟨B, hB⟩ := K.ne; exact ⟨B, hB, empty_subset _⟩
  · rintro A ⟨B, hB, s⟩ A' s'; exact ⟨B, hB, s'.trans s⟩
  · rintro A ⟨B, hB, s⟩; rw [← K.three B hB]; exact Finset.card_le_card s
  · intro β β' b0 b0' b1 b1' s s' e
    refine O.inj β β' b0 b0' b1 b1' s s' ?_
    rw [key β b1, key β' b1']; simp only [e]
  · intro η η0 η1 hs
    obtain ⟨B, hB, sB⟩ := hs
    have z0 : ∀ a, 0 ≤ (1 + ρ) * η a := fun a => mul_nonneg r1.le (η0 a)
    have zs : ∑ a, (1 + ρ) * η a = 1 + ρ := by rw [← Finset.mul_sum, η1, mul_one]
    obtain ⟨β, b0, b1, bG, e⟩ := O.cov (c + phi p c fun a => (1 + ρ) * η a) (fun B' hB' => by rw [add_sub_cancel_left]; exact (h_le K hB' z0).trans zs.le)
      ⟨B, hB, by rw [add_sub_cancel_left, h_eq K hB (by rwa [supp_smul r1.ne'])]; exact zs⟩
    refine ⟨β, b0, bG, ?_⟩
    rw [key β b1] at e
    -- the simplex is in one face
    obtain ⟨A, ⟨B', hB', sA⟩, hA⟩ := O.one _ bG
    have := phi_inj K z0 (fun a => mul_nonneg r1.le (Finset.sum_nonneg fun u _ => mul_nonneg (b0 u) (m0 u a))) ⟨B, hB, by rwa [supp_smul r1.ne']⟩ ⟨B', hB', fun a ha => ?_⟩ (add_left_cancel e)
    · intro a; exact (mul_left_cancel₀ r1.ne' (congrFun this a)).symm
    · rw [supp_smul r1.ne'] at ha
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mem_supp (f := fun a => ∑ u, β u * m u a).1 ha)
      exact sA (hA u (mem_supp.2 (left_ne_zero_of_mul hu)) ((mc u a).1 (right_ne_zero_of_mul hu)))

/-- the point with the weights `w` has the coordinates `pt` -/
theorem point (O : Outer p c T h ρ q G car top) {m : U → V → ℝ} (hm : ∀ u, q u - c = phi p c fun a => (1 + ρ) * m u a) {w : V ⊕ U ⊕ Finset V → ℝ} (W : Weights (faces T) G car top w) :
    ∑ i, w i • pos p q top i = c + phi p c (pt ρ m (fun a => w (.inl a)) (fun u => w (.inr (.inl u))) fun A => w (.inr (.inr A))) := by
  have e : ∑ i, w i • pos p q top i - c = ∑ i, w i • (pos p q top i - c) := by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W.one, one_smul]
  rw [← sub_eq_iff_eq_add', e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e3 : ∑ A, w (.inr (.inr A)) • (pos p q top (.inr (.inr A)) - c) = ∑ A, w (.inr (.inr A)) • phi p c (mean ρ A) := Finset.sum_congr rfl fun A _ => by
    by_cases k : w (.inr (.inr A)) = 0
    · rw [k, zero_smul, zero_smul]
    · rcases W.tab.2 with g | ⟨X, -, hX, g, -⟩
      · exact absurd (supp_empty.1 g A) k
      · have : A = X := mem_singleton.1 (g ▸ mem_supp.2 k)
        subst this
        show _ • (mid p q top A - c) = _; rw [mid_phi O hX]
  have e2 : ∑ u, w (.inr (.inl u)) • (pos p q top (.inr (.inl u)) - c) = ∑ u, w (.inr (.inl u)) • phi p c (fun a => (1 + ρ) * m u a) := Finset.sum_congr rfl fun u _ => by
    show _ • (q u - c) = _; rw [hm]
  rw [e2, e3, sum_phi, sum_phi]
  show phi p c (fun a => w (.inl a)) + (_ + _) = _
  unfold phi pt B
  simp only [add_smul, Finset.sum_add_distrib, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring

/-- the part of the collar over a face `A` of `K` -/
def Over (p : V → E) (c : E) (ρ : ℝ) (A : Finset V) : Set E := {x | ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ⊆ A ∧ 1 ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + ρ ∧ x = c + phi p c z}

/-- **Section 10, the rule for the collar.** -/
theorem collar_rule (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) :
    -- parts of a simplex are simplices
    (∀ α β μ, Table (faces T) G car top α β μ → ∀ α' ⊆ α, ∀ β' ⊆ β, ∀ μ' ⊆ μ, Table (faces T) G car top α' β' μ') ∧
    -- each point has at most one list of weights
    (∀ w w', Weights (faces T) G car top w → Weights (faces T) G car top w' → ∑ i, w i • pos p q top i = ∑ i, w' i • pos p q top i → w = w') ∧
    -- the simplices fill the collar between K and c + (1 + ρ)(K - c)
    (∀ x, (∃ w, Weights (faces T) G car top w ∧ x = ∑ i, w i • pos p q top i) ↔ x ∈ (fun k => c + (1 + ρ) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)) ∧
    -- over each face A the simplices carried by A fill the part over A
    (∀ A ∈ faces T, ∀ x, (∃ w, Weights (faces T) G car top w ∧ (∀ a, w (.inl a) ≠ 0 → a ∈ A) ∧ (∀ u, w (.inr (.inl u)) ≠ 0 → car u ⊆ A) ∧ (∀ X, w (.inr (.inr X)) ≠ 0 → X ⊆ A) ∧ x = ∑ i, w i • pos p q top i) ↔ x ∈ Over p c ρ A) ∧
    -- K is not divided, and the outer division is not changed
    (∀ α, Table (faces T) G car top α ∅ ∅ ↔ α ∈ faces T) ∧ ∀ β, Table (faces T) G car top ∅ β ∅ ↔ β ∈ G := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  obtain ⟨m, P, hm⟩ := data K ρ0 O
  have sums : ∀ w : V ⊕ U ⊕ Finset V → ℝ, ∑ i, w i = ∑ a, w (.inl a) + ∑ u, w (.inr (.inl u)) + ∑ A, w (.inr (.inr A)) := fun w => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  -- the coordinates of a point with weights
  have co : ∀ w, Weights (faces T) G car top w → let z := pt ρ m (fun a => w (.inl a)) (fun u => w (.inr (.inl u))) fun A => w (.inr (.inr A))
      (∀ a, 0 ≤ z a) ∧ supp z ∈ faces T ∧ 1 ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + ρ := by
    intro w W z
    have mn : ∀ (X : Finset V) a, 0 ≤ mean ρ X a := fun X a => by unfold mean; split_ifs; exacts [by positivity, le_rfl]
    have b0 : ∀ a, 0 ≤ B m (fun u => w (.inr (.inl u))) a := B_nn P fun u => W.nn _
    have z0 : ∀ a, 0 ≤ z a := fun a => add_nonneg (add_nonneg (W.nn _) (mul_nonneg r1.le (b0 a))) (Finset.sum_nonneg fun X _ => mul_nonneg (W.nn _) (mn X a))
    have carr : ∀ A, supp (fun a => w (.inl a)) ⊆ A → (∀ u ∈ supp fun u => w (.inr (.inl u)), car u ⊆ A) → (∀ X, w (.inr (.inr X)) ≠ 0 → X ⊆ A) → supp z ⊆ A := fun A h1 h2 h3 a ha => by
      by_contra k
      have e1 : w (.inl a) = 0 := by by_contra q; exact k (h1 (mem_supp.2 q))
      have e2 : ∑ X, w (.inr (.inr X)) * mean ρ X a = 0 := Finset.sum_eq_zero fun X _ => by
        by_cases q : w (.inr (.inr X)) = 0
        · rw [q, zero_mul]
        · unfold mean; rw [ite_eq_right fun r => k (h3 X q r), mul_zero]
      exact mem_supp.1 ha (by show w (.inl a) + (1 + ρ) * B m _ a + ∑ X, w (.inr (.inr X)) * mean ρ X a = 0; rw [e1, B_out P h2 k, e2]; ring)
    have tot := W.one
    rw [sums] at tot
    have gs : ∃ s, 0 ≤ s ∧ ∑ A, w (.inr (.inr A)) = s ∧ ∑ a, ∑ X, w (.inr (.inr X)) * mean ρ X a = s * (1 + ρ / 2) := by
      rcases W.tab.2 with g | ⟨X, -, hX, g, -⟩
      · have := supp_empty.1 g; exact ⟨0, le_rfl, by simp [this], by simp [this]⟩
      · refine ⟨w (.inr (.inr X)), W.nn _, (gam_one g).1, ?_⟩
        rw [← mean_sum ρ hX, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (gam_one g).2 fun Y => mean ρ Y a
    obtain ⟨s, s0, s1, s2⟩ := gs
    have zs : ∑ a, z a = ∑ a, w (.inl a) + (1 + ρ) * ∑ u, w (.inr (.inl u)) + s * (1 + ρ / 2) := by
      show ∑ a, (w (.inl a) + (1 + ρ) * B m _ a + ∑ X, w (.inr (.inr X)) * mean ρ X a) = _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, B_sum P, s2]
    have n1 : 0 ≤ ∑ a, w (.inl a) := Finset.sum_nonneg fun a _ => W.nn _
    have n2 : 0 ≤ ∑ u, w (.inr (.inl u)) := Finset.sum_nonneg fun a _ => W.nn _
    refine ⟨z0, ?_, by rw [zs]; rw [s1] at tot; nlinarith [mul_nonneg ρ0.le n2, mul_nonneg ρ0.le s0], by rw [zs]; rw [s1] at tot; nlinarith [mul_nonneg ρ0.le n1, mul_nonneg ρ0.le s0]⟩
    rcases W.tab.2 with g | ⟨X, hX, -, g, gα, gβ⟩
    · have g0 : ∀ A X, w (.inr (.inr X)) ≠ 0 → X ⊆ A := fun A X hX => absurd (supp_empty.1 g X) hX
      rcases W.tab.1 with ⟨e, hα⟩ | ⟨e, hβ⟩ | ⟨-, a, b, -, hab, hs⟩
      · exact P.Fd _ hα _ (carr _ subset_rfl (fun u hu => by rw [e] at hu; exact absurd hu (notMem_empty u)) (g0 _))
      · obtain ⟨A, hA, k⟩ := O.one _ hβ
        exact P.Fd _ hA _ (carr _ (by rw [e]; exact empty_subset _) k (g0 _))
      · refine P.Fd _ hab _ (carr _ ?_ ?_ (g0 _))
        · rcases hs with hs | hs
          · exact hs.1.trans (by simp)
          · exact hs.1
        · rcases hs with hs | hs
          · exact hs.2
          · intro u hu; rw [mem_singleton.1 (hs.2 hu), (P.tp b).1]; simp
    · refine P.Fd _ hX _ (carr _ gα gβ fun Y hY => ?_)
      have hY' : Y ∈ supp fun A => w (.inr (.inr A)) := mem_supp.2 hY
      rw [g] at hY'; rw [mem_singleton.1 hY']
  -- weights for given coordinates
  have back : ∀ z : V → ℝ, (∀ a, 0 ≤ z a) → supp z ∈ faces T → 1 ≤ ∑ a, z a → ∑ a, z a ≤ 1 + ρ → ∃ w, Weights (faces T) G car top w ∧ (∀ a, w (.inl a) ≠ 0 → a ∈ supp z) ∧ (∀ u, w (.inr (.inl u)) ≠ 0 → car u ⊆ supp z) ∧ (∀ X, w (.inr (.inr X)) ≠ 0 → X ⊆ supp z) ∧
      c + phi p c z = ∑ i, w i • pos p q top i := by
    intro z z0 zF z1 z2
    obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6⟩ := table_cov P ρ0 z0 zF z1 z2
    have W : Weights (faces T) G car top (Sum.elim α (Sum.elim β γ)) := ⟨by rintro (a | u | A); exacts [h1 a, h2 u, h3 A], by rw [sums]; exact h5, h4⟩
    obtain ⟨k1, k2, k3⟩ := carried P ρ0 h1 h2 h3 (A := supp z) fun a ha => mem_supp.2 (by rwa [h6] at ha)
    refine ⟨_, W, fun a ha => k1 (mem_supp.2 ha), fun u hu => k2 u (mem_supp.2 hu), fun X hX => k3 X (mem_supp.2 hX), ?_⟩
    rw [point O hm W]
    congr 2; funext a; exact (h6 a).symm
  have wd : ∀ {α : Finset V} {β : Finset U}, Wall (faces T) G car top α β → ∀ α' ⊆ α, ∀ β' ⊆ β, Wall (faces T) G car top α' β' := by
    intro α β w α' sα β' sβ
    rcases w with ⟨e, k⟩ | ⟨e, k⟩ | ⟨k, a, b, ab, hab, k'⟩
    · exact .inl ⟨subset_empty.1 (e ▸ sβ), P.Fd _ k _ sα⟩
    · exact .inr (.inl ⟨subset_empty.1 (e ▸ sα), P.Gd _ k _ sβ⟩)
    · refine .inr (.inr ⟨P.Gd _ k _ sβ, a, b, ab, hab, ?_⟩)
      rcases k' with k' | k'
      · exact .inl ⟨sα.trans k'.1, fun u hu => k'.2 u (sβ hu)⟩
      · exact .inr ⟨sα.trans k'.1, sβ.trans k'.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro α β μ ⟨w, g⟩ α' sα β' sβ μ' sμ
    refine ⟨wd w α' sα β' sβ, ?_⟩
    rcases g with g | ⟨A, hA, h3, g, gα, gβ⟩
    · exact .inl (subset_empty.1 (g ▸ sμ))
    · rcases subset_singleton_iff.1 (g ▸ sμ) with k | k
      · exact .inl k
      · exact .inr ⟨A, hA, h3, k, sα.trans gα, fun u hu => gβ u (sβ hu)⟩
  · intro w w' W W' e
    rw [point O hm W, point O hm W'] at e
    obtain ⟨a0, aF, -, -⟩ := co w W
    obtain ⟨a0', aF', -, -⟩ := co w' W'
    have e := phi_inj K a0 a0' aF aF' (add_left_cancel e)
    obtain ⟨k1, k2, k3⟩ := table_inj P ρ0 (fun a => W.nn _) (fun a => W'.nn _) (fun a => W.nn _) (fun a => W'.nn _) (fun a => W.nn _) (fun a => W'.nn _) W.tab W'.tab (by rw [← sums]; exact W.one) (by rw [← sums]; exact W'.one) fun a => congrFun e a
    funext i
    rcases i with a | u | A
    exacts [congrFun k1 a, congrFun k2 u, congrFun k3 A]
  · intro x
    constructor
    · rintro ⟨w, W, rfl⟩
      obtain ⟨z0, ⟨B, hB, sB⟩, z1, z2⟩ := co w W
      rw [point O hm W]
      set z := pt ρ m (fun a => w (.inl a)) (fun u => w (.inr (.inl u))) fun A => w (.inr (.inr A))
      refine ⟨⟨c + (1 + ρ)⁻¹ • phi p c z, (K.hull _).2 fun B' hB' => ?_, ?_⟩, B, hB, ?_⟩
      · rw [add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_le_iff₀ r1, mul_one]; exact (h_le K hB' z0).trans z2
      · show c + (1 + ρ) • (c + (1 + ρ)⁻¹ • phi p c z - c) = _
        rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ r1.ne', one_smul]
      · rw [add_sub_cancel_left, h_eq K hB sB]; exact z1
    · rintro ⟨⟨k, hk, rfl⟩, B, hB, h1⟩
      obtain ⟨z, z0, ⟨B', hB', sB'⟩, e⟩ := phi_surj K (c + (1 + ρ) • (k - c))
      have e : c + (1 + ρ) • (k - c) = c + phi p c z := e
      have h1 : 1 ≤ h B (c + (1 + ρ) • (k - c) - c) := h1
      obtain ⟨w, W, -, -, -, h2⟩ := back z z0 ⟨B', hB', sB'⟩ (by rw [e, add_sub_cancel_left] at h1; exact h1.trans (h_le K hB z0)) (by
        rw [← h_eq K hB' sB', ← add_left_cancel e, map_smul, smul_eq_mul]
        nlinarith [(K.hull k).1 hk B' hB'])
      exact ⟨w, W, by rw [← h2]; exact e⟩
  · intro A hA x
    constructor
    · rintro ⟨w, W, w1, w2, w3, rfl⟩
      obtain ⟨z0, -, z1, z2⟩ := co w W
      refine ⟨_, z0, fun a ha => ?_, z1, z2, point O hm W⟩
      by_contra k
      have e1 : w (.inl a) = 0 := by by_contra q; exact k (w1 a q)
      have e2 : ∑ X, w (.inr (.inr X)) * mean ρ X a = 0 := Finset.sum_eq_zero fun X _ => by
        by_cases q : w (.inr (.inr X)) = 0
        · rw [q, zero_mul]
        · unfold mean; rw [ite_eq_right fun r => k (w3 X q r), mul_zero]
      exact mem_supp.1 ha (by show w (.inl a) + (1 + ρ) * B m _ a + ∑ X, w (.inr (.inr X)) * mean ρ X a = 0; rw [e1, B_out P (fun u hu => w2 u ((mem_supp (f := fun u => w (.inr (.inl u)))).1 hu)) k, e2]; ring)
    · rintro ⟨z, z0, zA, z1, z2, rfl⟩
      obtain ⟨w, W, w1, w2, w3, e⟩ := back z z0 (P.Fd _ hA _ zA) z1 z2
      exact ⟨w, W, fun a ha => zA (w1 a ha), fun u hu => (w2 u hu).trans zA, fun X hX => (w3 X hX).trans zA, e⟩
  · intro α
    constructor
    · rintro ⟨⟨-, k⟩ | ⟨k, -⟩ | ⟨-, a, b, -, hab, k⟩, -⟩
      · exact k
      · rw [k]; exact P.F0
      · rcases k with k | k
        · exact P.Fd _ hab _ (k.1.trans (by simp))
        · exact P.Fd _ hab _ k.1
    · exact fun k => ⟨.inl ⟨rfl, k⟩, .inl rfl⟩
  · intro β
    exact ⟨fun k => wall_G P k.1, fun k => ⟨.inr (.inl ⟨rfl, k⟩), .inl rfl⟩⟩

/-- the set `σ` of names is a simplex of the division -/
def Simplex (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (σ : Finset (V ⊕ U ⊕ Finset V)) : Prop :=
  Table F G car top (univ.filter fun a => .inl a ∈ σ) (univ.filter fun u => .inr (.inl u) ∈ σ) (univ.filter fun A => .inr (.inr A) ∈ σ)

/-- weights on the vertices of a simplex -/
theorem weights_of (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) {σ : Finset (V ⊕ U ⊕ Finset V)} (hσ : Simplex (faces T) G car top σ) {w : V ⊕ U ⊕ Finset V → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (s : ∀ i, w i ≠ 0 → i ∈ σ) :
    Weights (faces T) G car top w :=
  ⟨w0, w1, (collar_rule K ρ0 O).1 _ _ _ hσ _ (fun _ ha => mem_filter.2 ⟨mem_univ _, s _ ((mem_supp (f := fun a => w (.inl a))).1 ha)⟩) _ (fun _ ha => mem_filter.2 ⟨mem_univ _, s _ ((mem_supp (f := fun u => w (.inr (.inl u)))).1 ha)⟩) _
    fun _ ha => mem_filter.2 ⟨mem_univ _, s _ ((mem_supp (f := fun A => w (.inr (.inr A)))).1 ha)⟩⟩

theorem hull_part {N : Type} [Fintype N] (P : N → E) (σ : Finset N) (x : E) : x ∈ convexHull ℝ (P '' σ) ↔ ∃ l : N → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ (∀ i, l i ≠ 0 → i ∈ σ) ∧ x = ∑ i, l i • P i := by
  have e : P '' (σ : Set N) = Set.range fun i : σ => P i := by ext y; simp
  rw [e, hull_iff]
  constructor
  · rintro ⟨l, l0, l1, rfl⟩
    refine ⟨fun i => if hi : i ∈ σ then l ⟨i, hi⟩ else 0, fun i => ?_, ?_, fun i hi => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [l0 _, le_rfl]
    · rw [← l1, ← Finset.sum_subset (subset_univ σ) (fun i _ hi => dite_eq_right hi), ← Finset.sum_coe_sort σ]
      exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2
    · by_contra k; exact hi (dite_eq_right k)
    · rw [← Finset.sum_subset (subset_univ σ) (fun i _ hi => by dsimp only; rw [dite_eq_right hi, zero_smul]), ← Finset.sum_coe_sort σ]
      exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [dite_eq_left i.2]
  · rintro ⟨l, l0, l1, ls, rfl⟩
    have o : ∀ i, i ∉ σ → l i = 0 := fun i hi => by by_contra k; exact hi (ls i k)
    refine ⟨fun i => l i, fun i => l0 _, ?_, ?_⟩
    · rw [Finset.sum_coe_sort σ l, ← l1]; exact Finset.sum_subset (subset_univ σ) fun i _ hi => o i hi
    · rw [Finset.sum_coe_sort σ fun i => l i • P i]; exact (Finset.sum_subset (subset_univ σ) fun i _ hi => by rw [o i hi, zero_smul]).symm

/-- **The division is a geometric simplicial complex**: the vertices of each simplex are affinely independent, and two simplices meet in the simplex of their common names. -/
theorem collar_complex (K : Body3 p c T h) (ρ0 : 0 < ρ) (O : Outer p c T h ρ q G car top) :
    (∀ σ, Simplex (faces T) G car top σ → AffineIndependent ℝ fun i : σ => pos p q top i) ∧
    ∀ σ σ', Simplex (faces T) G car top σ → Simplex (faces T) G car top σ' →
      convexHull ℝ (pos p q top '' σ) ∩ convexHull ℝ (pos p q top '' σ') = convexHull ℝ (pos p q top '' (σ ∩ σ' : Finset (V ⊕ U ⊕ Finset V))) := by
  have un := (collar_rule K ρ0 O).2.1
  constructor
  · intro σ hσ
    rw [affineIndependent_iff]
    intro s w w0 w1 i hi
    -- the weights, extended by 0
    let l : V ⊕ U ⊕ Finset V → ℝ := fun j => if hj : j ∈ σ then (if (⟨j, hj⟩ : σ) ∈ s then w ⟨j, hj⟩ else 0) else 0
    have ls : ∀ j, j ∉ σ → l j = 0 := fun j hj => dite_eq_right hj
    have lv : ∀ j : σ, l j = if j ∈ s then w j else 0 := fun j => dite_eq_left j.2
    have l0 : ∑ j, l j = 0 := by
      rw [← Finset.sum_subset (subset_univ σ) fun j _ hj => ls j hj, ← Finset.sum_coe_sort σ, ← w0]
      rw [Finset.sum_congr rfl fun j _ => lv j, Finset.sum_ite_mem, univ_inter]
    have l1 : ∑ j, l j • pos p q top j = 0 := by
      rw [← Finset.sum_subset (subset_univ σ) fun j _ hj => by rw [ls j hj, zero_smul], ← Finset.sum_coe_sort σ, ← w1]
      rw [Finset.sum_congr rfl fun j _ => by rw [lv j, ite_smul, zero_smul], Finset.sum_ite_mem, univ_inter]
    have n0 : 0 < (σ.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨_, i.2⟩
    set M := 1 + ∑ j, |l j| with hM
    have M0 : 0 < M := by have : 0 ≤ ∑ j, |l j| := Finset.sum_nonneg fun j _ => abs_nonneg _; linarith
    have lM : ∀ j, -M ≤ l j := fun j => by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (l j)) (mem_univ j); linarith [neg_abs_le (l j)]
    let f : ℝ → V ⊕ U ⊕ Finset V → ℝ := fun t j => (σ.card : ℝ)⁻¹ * (if j ∈ σ then 1 else 0) + t * l j
    have fs : ∀ t, ∑ j, f t j = 1 := fun t => by
      show ∑ j, (_ + _) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l0, Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ n0.ne', mul_zero, add_zero]
    have fp : ∀ t, ∑ j, f t j • pos p q top j = ∑ j, f 0 j • pos p q top j := fun t => by
      show ∑ j, (_ + _) • _ = ∑ j, (_ + _) • _
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, l1, smul_zero]
    have fo : ∀ t j, f t j ≠ 0 → j ∈ σ := fun t j hj => by
      by_contra k; exact hj (by show _ * _ + _ = _; rw [ite_eq_right k, ls j k]; ring)
    have fn : ∀ t, 0 ≤ t → t * M ≤ (σ.card : ℝ)⁻¹ → ∀ j, 0 ≤ f t j := fun t t0 t1 j => by
      show 0 ≤ _ * _ + _
      by_cases hj : j ∈ σ
      · rw [ite_eq_left hj]; nlinarith [mul_le_mul_of_nonneg_left (lM j) t0]
      · rw [ite_eq_right hj, ls j hj]; simp
    let t := (σ.card : ℝ)⁻¹ / M
    have t0 : 0 < t := div_pos (inv_pos.2 n0) M0
    have e := un _ _ (weights_of K ρ0 O hσ (fn t t0.le (div_mul_cancel₀ _ M0.ne').le) (fs t) (fo t)) (weights_of K ρ0 O hσ (fn 0 le_rfl (by rw [zero_mul]; exact (inv_pos.2 n0).le)) (fs 0) (fo 0)) (fp t)
    have e' : t * l i = 0 * l i := add_left_cancel (congrFun e i)
    rw [zero_mul] at e'
    have := (mul_eq_zero.1 e').resolve_left t0.ne'
    rwa [lv i, ite_eq_left hi] at this
  · intro σ σ' hσ hσ'
    ext x
    rw [Set.mem_inter_iff, hull_part, hull_part, hull_part]
    constructor
    · rintro ⟨⟨l, l0, l1, ls, e⟩, l', l0', l1', ls', e'⟩
      obtain rfl := un _ _ (weights_of K ρ0 O hσ l0 l1 ls) (weights_of K ρ0 O hσ' l0' l1' ls') (e.symm.trans e')
      exact ⟨l, l0, l1, fun i hi => mem_inter.2 ⟨ls i hi, ls' i hi⟩, e⟩
    · rintro ⟨l, l0, l1, ls, e⟩
      exact ⟨⟨l, l0, l1, fun i hi => (mem_inter.1 (ls i hi)).1, e⟩, l, l0, l1, fun i hi => (mem_inter.1 (ls i hi)).2, e⟩

/-- The hypotheses on the outer division can be met for each `K`: the outer boundary with its own faces, not divided further. -/
theorem outer_exists (K : Body3 p c T h) (ρ0 : 0 < ρ) : Outer p c T h ρ (fun a => c + (1 + ρ) • (p a - c)) (faces T) (fun a => {a}) id := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have key : ∀ β : V → ℝ, ∑ a, β a = 1 → ∑ a, β a • (c + (1 + ρ) • (p a - c)) = c + phi p c fun a => (1 + ρ) * β a := fun β b1 => by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, b1, one_smul]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
  have z0 : ∀ {β : V → ℝ}, (∀ a, 0 ≤ β a) → ∀ a, 0 ≤ (1 + ρ) * β a := fun h a => mul_nonneg r1.le (h a)
  refine ⟨?_, ?_, fun u => ?_, fun β hβ => ⟨β, hβ, fun u hu => singleton_subset_iff.2 hu⟩, fun a => ⟨rfl, rfl, ?_⟩, fun β β' b0 b0' b1 b1' s s' e => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := K.ne; exact ⟨B, hB, empty_subset _⟩
  · rintro A ⟨B, hB, s⟩ A' s'; exact ⟨B, hB, s'.trans s⟩
  · refine ⟨fun a => if a = u then 1 else 0, fun a => by dsimp only; split_ifs <;> norm_num, by simp, fun a => by simp, by simp⟩
  · obtain ⟨B, hB, ha⟩ := K.vert a; exact ⟨B, hB, singleton_subset_iff.2 ha⟩
  · rw [key β b1, key β' b1'] at e
    have := phi_inj K (z0 b0) (z0 b0') (by rwa [supp_smul r1.ne']) (by rwa [supp_smul r1.ne']) (add_left_cancel e)
    funext a; exact mul_left_cancel₀ r1.ne' (congrFun this a)
  · rintro x hx ⟨B, hB, hxB⟩
    obtain ⟨z, zn, ⟨B', hB', sB'⟩, rfl⟩ := phi_surj K x
    have zs : ∑ a, z a = 1 + ρ := le_antisymm (by have := hx B' hB'; rwa [add_sub_cancel_left, h_eq K hB' sB'] at this) (by rw [← hxB, add_sub_cancel_left]; exact h_le K hB zn)
    have b1 : ∑ a, (1 + ρ)⁻¹ * z a = 1 := by rw [← Finset.mul_sum, zs, inv_mul_cancel₀ r1.ne']
    refine ⟨fun a => (1 + ρ)⁻¹ * z a, fun a => mul_nonneg (inv_pos.2 r1).le (zn a), b1, by rw [supp_smul (inv_pos.2 r1).ne']; exact ⟨B', hB', sB'⟩, ?_⟩
    rw [key _ b1]; congr 2; funext a; rw [mul_inv_cancel_left₀ r1.ne']

/-- the vertices of a tetrahedron with the inner point `0` -/
def tetV (a : Fin 4) (i : Fin 3) : ℝ := if a = 3 then -1 else if a.val = i.val then 1 else 0

/-- the forms of its four planes -/
def tetH (B : Finset (Fin 4)) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin 3, (if i.castSucc ∈ B then (1 : ℝ) else -3) • LinearMap.proj i

theorem tetH_val (x : Fin 3 → ℝ) : tetH (univ.erase 0) x = -3 * x 0 + x 1 + x 2 ∧ tetH (univ.erase 1) x = x 0 - 3 * x 1 + x 2 ∧ tetH (univ.erase 2) x = x 0 + x 1 - 3 * x 2 ∧ tetH (univ.erase 3) x = x 0 + x 1 + x 2 := by
  have c0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have c1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have c2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tetH, Fin.sum_univ_three, c0, c1, c2, mem_erase, mem_univ, and_true] <;> simp <;> ring

theorem tetV_val : tetV 0 = ![1, 0, 0] ∧ tetV 1 = ![0, 1, 0] ∧ tetV 2 = ![0, 0, 1] ∧ tetV 3 = ![-1, -1, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [tetV]

/-- The hypotheses on `K` can be met: a tetrahedron. -/
theorem tetrahedron_body : Body3 tetV (0 : Fin 3 → ℝ) (Set.range fun j : Fin 4 => univ.erase j) tetH := by
  obtain ⟨v0, v1, v2, v3⟩ := tetV_val
  have hv := tetH_val
  have ind : AffineIndependent ℝ tetV := by
    rw [affineIndependent_iff_of_fintype]
    intro w w0 w1
    rw [Finset.weightedVSub_eq_linear_combination (hw := w0)] at w1
    have e0 := congrFun w1 0; have e1 := congrFun w1 1; have e2 := congrFun w1 2
    simp [Fin.sum_univ_four, v0, v1, v2, v3] at e0 e1 e2 w0
    intro i; fin_cases i <;> simp <;> linarith
  refine ⟨⟨_, 0, rfl⟩, ?_, fun a => ?_, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨j, rfl⟩; simp
  · fin_cases a
    exacts [⟨_, ⟨1, rfl⟩, by simp⟩, ⟨_, ⟨0, rfl⟩, by simp⟩, ⟨_, ⟨0, rfl⟩, by simp⟩, ⟨_, ⟨0, rfl⟩, by simp⟩]
  · rintro _ ⟨j, rfl⟩ a
    fin_cases j <;> fin_cases a <;> simp [hv, v0, v1, v2, v3] <;> norm_num
  · rintro _ ⟨j, rfl⟩; exact ind.comp_embedding (Function.Embedding.subtype _)
  · rw [hull_iff]
    constructor
    · rintro ⟨l, l0, l1, rfl⟩ _ ⟨j, rfl⟩
      have := l0 0; have := l0 1; have := l0 2; have := l0 3
      rw [Fin.sum_univ_four] at l1
      fin_cases j <;> simp [hv, Fin.sum_univ_four, v0, v1, v2, v3] <;> linarith
    · intro hx
      have h0 := hx _ ⟨0, rfl⟩; have h1 := hx _ ⟨1, rfl⟩; have h2 := hx _ ⟨2, rfl⟩; have h3 := hx _ ⟨3, rfl⟩
      simp [hv] at h0 h1 h2 h3
      refine ⟨![x 0 + (1 - x 0 - x 1 - x 2) / 4, x 1 + (1 - x 0 - x 1 - x 2) / 4, x 2 + (1 - x 0 - x 1 - x 2) / 4, (1 - x 0 - x 1 - x 2) / 4], fun a => ?_, ?_, ?_⟩
      · fin_cases a <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; ring
      · funext i; fin_cases i <;> simp [Fin.sum_univ_four, v0, v1, v2, v3]

end MarkedFacets.Remarks.Collar
