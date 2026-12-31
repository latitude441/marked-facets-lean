/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 3: the normalized matrix

PRINTED (between Steps 3.a and 3.b): "Consider the bipartite graph on V ⊔ 𝓕 with an edge ag for each pair with a ∉ g. Fix a spanning forest 𝒯 of it. In each class of matrices up to positive scaling there is exactly one matrix with the entry 1 at all edges of 𝒯: go through each tree of 𝒯 from a root in V. Each tree has a vertex in V, because no facet contains all vertices. The factor at the root is a free choice. Indeed, a change of the factor at the root of a tree by λ multiplies the factors r_a in its component by λ and the factors s_g by λ⁻¹, so the matrix does not change. Let a = a₀, g₀, a₁, g₁, …, a_k, g_k = g be the path in 𝒯 from a to g. It exists, because ag is an edge of the graph. The entry at ag of the normalized matrix m(w) is
M_w(a,g) ∏_{i=1}^k M_w(a_i,g_{i-1}) / ∏_{i=0}^k M_w(a_i,g_i). So w ↦ m(w) is regular on Real(P). Let S be the set of all real matrices m of the format V × 𝓕 with m(a,g) = 0 for a ∈ g, with m(a,g) = 1 for ag ∈ 𝒯, with m(a,g) > 0 for all other a ∉ g, and with rank at most d+1. The last condition says that all minors of size d+2 are 0. So S is a basic set. It contains all m(w), so it is not empty."

HAND PROOF. Existence: choose the exponents of the entries along 𝒯 (`exists_expo`: on a forest each antisymmetric function on the edges is a difference of values at the vertices) and scale by these monomials (`nrm`). Uniqueness: if r_a s_g M and r'_a s'_g M are both 1 on 𝒯, then r'_a/r_a = s_g/s'_g at each edge of 𝒯, so this number is constant on each tree, so r_a s_g = r'_a s'_g at each edge ag of the graph; all other entries are 0. The path: 𝒯 and the graph have the same components, so a and g are joined in 𝒯; the vertices of the path lie in V and in 𝓕 in turn. The formula: by induction on n, r(a₀) s(g_n) ∏_{i≤n} M(a_i,g_i) = ∏_{i<n} M(a_{i+1},g_i), since r(a_i) s(g_i) M(a_i,g_i) = 1 and r(a_{i+1}) s(g_i) M(a_{i+1},g_i) = 1. The matrix with polynomial entries of `slack_poly`, scaled by the monomials, gives the regular map m.

FIDELITY. `Fac v` is the set of facets of the polytope v, `Pos v M`: M is 0 at the incidences and positive elsewhere, `graph v` the bipartite graph, `SpanForest T (graph v)`: T is a subgraph without cycles with the same components; `NF v T` is the printed S; `Real v` is Real(P) and `cl w` the class of w. `IsSlack w M`: M(a,g) = k_a n_g(w_a) with k_a > 0 and linear forms n_g; the printed M_w is the case k = 1. `one_normalized_matrix`: the first printed sentence, for every matrix M with the printed pattern, with existence. `tree_meets_vertices`, `root_factor`: the two sentences on the roots. `path_exists`, `normalized_entry`: the path and the formula; the path is a path p of T, and its vertices 2i and 2i+1 are a_i and g_i; the formula holds for each walk. `normalized_map`: the map m with all its printed properties, with no hypothesis on exponents or on a chart; T is any spanning forest, and one exists (`PT4.GConv.exists_forest`).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `one_normalized_matrix`, `tree_meets_vertices`, `root_factor` SAME. `normalized_entry` SAME: the printed quotient of products, for each walk in the forest. `path_exists` STRONGER: the path exists, and it is the only one.
* `normalized_map` STRONGER: m(w) is regular on Real(P), S is basic by the minors of size d+2, and S is not empty; also the classes correspond one to one to the points of S.
-/

open Module MvPolynomial

namespace MarkedFacets.Remarks

open PT4.GConv
open PU6 (IsPolytope)
open PT4.G (Reg Basic Real coord Cls cl)

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)}

/-- `N` arises from `M` by positive scaling of rows and columns. -/
def Scaled (M N : V × Fac v → ℝ) : Prop := ∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, N (a, g) = r a * s g * M (a, g)

/-- `N` has the entry `1` at all edges of `T`. -/
def OneOn (T : SimpleGraph (V ⊕ Fac v)) (N : V × Fac v → ℝ) : Prop := ∀ a g, T.Adj (.inl a) (.inr g) → N (a, g) = 1

/-- "In each class of matrices up to positive scaling there is exactly one matrix with the entry `1` at all edges of `𝒯`." -/
theorem one_normalized_matrix (hT : SpanForest T (graph v)) {M : V × Fac v → ℝ} (hM : Pos v M) : ∃! N, Scaled M N ∧ OneOn T N := by
  obtain ⟨q, hq⟩ := exists_expo hT.2.1
  refine ⟨nrm q M, ⟨⟨fun a => mon M (q (.inl a)), fun g => mon M (-q (.inr g)), fun a => mon_pos hM _, fun g => mon_pos hM _, fun a g => ?_⟩, fun a g h => nrm_one hT.1 hq hM a g h⟩, ?_⟩
  · show mon M (q (.inl a)) * M (a, g) * mon M (-q (.inr g)) = _
    ring
  rintro N ⟨⟨r, s, r0, s0, h⟩, h1⟩
  have h' : ∀ a g, nrm q M (a, g) = mon M (q (.inl a)) * mon M (-q (.inr g)) * M (a, g) := fun a g => by
    show mon M (q (.inl a)) * M (a, g) * mon M (-q (.inr g)) = _
    ring
  have h1' : OneOn T (nrm q M) := fun a g h => nrm_one hT.1 hq hM a g h
  have r0' : ∀ a, 0 < mon M (q (.inl a)) := fun a => mon_pos hM _
  have s0' : ∀ g, 0 < mon M (-q (.inr g)) := fun g => mon_pos hM _
  have e : ∀ a g, T.Adj (.inl a) (.inr g) → mon M (q (.inl a)) / r a = s g / mon M (-q (.inr g)) := fun a g t => by
    have t1 := h1 a g t; have t2 := h1' a g t
    rw [h] at t1; rw [h'] at t2
    have m0 := hM.pos a g ((graph_adj a g).1 (hT.1 t))
    rw [div_eq_div_iff (r0 a).ne' (s0' g).ne']
    apply mul_right_cancel₀ m0.ne'
    rw [t2]; linarith
  have key := @forest_const _ _ _ _ hT (Sum.elim (fun a => mon M (q (.inl a)) / r a) fun g => s g / mon M (-q (.inr g))) (fun x y hxy => by
    rcases graph_cases (hT.1 hxy) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
    · exact e i Z hxy
    · exact (e i Z hxy.symm).symm)
  funext ⟨a, g⟩
  by_cases hi : a ∈ g.1
  · rw [h, h', hM.zero a g hi]; simp
  · have k : mon M (q (.inl a)) / r a = s g / mon M (-q (.inr g)) := key ((graph_adj a g).2 hi)
    rw [div_eq_div_iff (r0 a).ne' (s0' g).ne'] at k
    rw [h, h', k]; ring

omit [Finite V] in
/-- "Each tree has a vertex in `V`, because no facet contains all vertices." -/
theorem tree_meets_vertices (hT : SpanForest T (graph v)) (x : V ⊕ Fac v) : ∃ a : V, T.Reachable x (.inl a) := by
  rcases x with a | g
  · exact ⟨a, .refl _⟩
  · obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem g.1).1 g.2.2.1
    exact ⟨a, by rw [hT.2.2]; exact ((graph_adj a g).2 ha).symm.reachable⟩

omit [Finite V] in
/-- "The factor at the root is a free choice": a change of the factors by `λ` and `λ⁻¹` on the trees does not change the matrix. -/
theorem root_factor (hT : SpanForest T (graph v)) {M : V × Fac v → ℝ} (hM : Pos v M) (r : V → ℝ) (s : Fac v → ℝ) (c : V ⊕ Fac v → ℝ) (c0 : ∀ x, 0 < c x) (hc : ∀ x y, T.Reachable x y → c x = c y) (a : V) (g : Fac v) :
    c (.inl a) * r a * ((c (.inr g))⁻¹ * s g) * M (a, g) = r a * s g * M (a, g) := by
  by_cases hi : a ∈ g.1
  · rw [hM.zero a g hi]; simp
  · rw [hc (.inl a) (.inr g) (by rw [hT.2.2]; exact ((graph_adj a g).2 hi).reachable)]
    have := (c0 (.inr g)).ne'
    field_simp

omit [Finite V] in
/-- "The path in `𝒯` from `a` to `g` exists, because `ag` is an edge of the graph." -/
theorem path_exists (hT : SpanForest T (graph v)) {a : V} {g : Fac v} (h : a ∉ g.1) : ∃! p : T.Walk (.inl a) (.inr g), p.IsPath := by
  have : T.Reachable (.inl a) (.inr g) := by rw [hT.2.2]; exact ((graph_adj a g).2 h).reachable
  obtain ⟨p, hp⟩ := this.exists_isPath
  exact ⟨p, hp, fun p' hp' => congrArg Subtype.val ((hT.2.1.subsingleton_path _ _).elim ⟨p', hp'⟩ ⟨p, hp⟩)⟩

omit [Finite V] in
/-- The formula for the entry of the normalized matrix along the path `a = a₀, g₀, a₁, …, a_k, g_k = g`. -/
theorem normalized_entry (hT : T ≤ graph v) {M N : V × Fac v → ℝ} (hM : Pos v M) (hN : Scaled M N) (h1 : OneOn T N) {a : V} {g : Fac v} (p : T.Walk (.inl a) (.inr g)) :
    ∃ (k : ℕ) (x : ℕ → V) (y : ℕ → Fac v), p.length = 2 * k + 1 ∧ (∀ i ≤ k, p.getVert (2 * i) = .inl (x i) ∧ p.getVert (2 * i + 1) = .inr (y i)) ∧
      N (a, g) = M (a, g) * (∏ i ∈ Finset.range k, M (x (i + 1), y i)) / ∏ i ∈ Finset.range (k + 1), M (x i, y i) := by
  classical
  -- the vertices of the path lie in V and in 𝓕 in turn
  have alt : ∀ j, (2 * j ≤ p.length → ∃ b, p.getVert (2 * j) = .inl b) ∧ (2 * j + 1 ≤ p.length → ∃ b, p.getVert (2 * j + 1) = .inr b) := by
    have s1 : ∀ i, i + 1 ≤ p.length → ∀ b, p.getVert i = .inl b → ∃ b, p.getVert (i + 1) = .inr b := fun i hi b hb => by
      have A := hT (p.adj_getVert_succ (i := i) (by omega))
      rw [hb] at A
      rcases graph_cases A with ⟨i', Z, -, h, -⟩ | ⟨i', Z, -, h, -⟩
      · exact ⟨Z, h⟩
      · cases h
    have s2 : ∀ i, i + 1 ≤ p.length → ∀ b, p.getVert i = .inr b → ∃ b, p.getVert (i + 1) = .inl b := fun i hi b hb => by
      have A := hT (p.adj_getVert_succ (i := i) (by omega))
      rw [hb] at A
      rcases graph_cases A with ⟨i', Z, h, -, -⟩ | ⟨i', Z, h, -, -⟩
      · cases h
      · exact ⟨i', h⟩
    intro j
    induction j with
    | zero =>
      have e : ∃ b, p.getVert (2 * 0) = .inl b := ⟨a, by simp⟩
      exact ⟨fun _ => e, fun h => s1 _ h _ e.choose_spec⟩
    | succ j ih =>
      have e : 2 * (j + 1) ≤ p.length → ∃ b, p.getVert (2 * (j + 1)) = .inl b := fun h => by
        obtain ⟨b, hb⟩ := ih.2 (by omega)
        exact s2 (2 * j + 1) (by omega) b hb
      exact ⟨e, fun h => by obtain ⟨b, hb⟩ := e (by omega); exact s1 _ h b hb⟩
  obtain ⟨k, hk⟩ : ∃ k, p.length = 2 * k + 1 := by
    rcases Nat.even_or_odd' p.length with ⟨k, h | h⟩
    · obtain ⟨b, hb⟩ := (alt k).1 h.ge
      rw [← h, p.getVert_length] at hb; cases hb
    · exact ⟨k, h⟩
  let x : ℕ → V := fun i => if h : 2 * i ≤ p.length then ((alt i).1 h).choose else a
  let y : ℕ → Fac v := fun i => if h : 2 * i + 1 ≤ p.length then ((alt i).2 h).choose else g
  have hx : ∀ i ≤ k, p.getVert (2 * i) = .inl (x i) := fun i hi => by
    have h : 2 * i ≤ p.length := by omega
    show _ = Sum.inl (dite _ _ _); rw [dite_eq_left h]; exact ((alt i).1 h).choose_spec
  have hy : ∀ i ≤ k, p.getVert (2 * i + 1) = .inr (y i) := fun i hi => by
    have h : 2 * i + 1 ≤ p.length := by omega
    show _ = Sum.inr (dite _ _ _); rw [dite_eq_left h]; exact ((alt i).2 h).choose_spec
  have x0 : x 0 = a := by have := hx 0 (by omega); simp at this; exact this.symm
  have yk : y k = g := by have := hy k le_rfl; rw [← hk, p.getVert_length] at this; exact (Sum.inr.inj this).symm
  obtain ⟨r, s, r0, s0, h⟩ := hN
  have t1 : ∀ i ≤ k, T.Adj (.inl (x i)) (.inr (y i)) := fun i hi => by
    have := p.adj_getVert_succ (i := 2 * i) (by omega); rwa [hx i hi, hy i hi] at this
  have t2 : ∀ i, i + 1 ≤ k → T.Adj (.inl (x (i + 1))) (.inr (y i)) := fun i hi => by
    have := p.adj_getVert_succ (i := 2 * i + 1) (by omega)
    rw [hy i (by omega), show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hx (i + 1) hi] at this; exact this.symm
  have key : ∀ n ≤ k, r (x 0) * s (y n) * ∏ i ∈ Finset.range (n + 1), M (x i, y i) = ∏ i ∈ Finset.range n, M (x (i + 1), y i) := by
    intro n
    induction n with
    | zero => intro hn; have := h1 _ _ (t1 0 hn); rw [h] at this; simpa using this
    | succ n ih =>
      intro hn
      have i1 := ih (by omega)
      have u1 := h1 _ _ (t1 (n + 1) hn); have u2 := h1 _ _ (t2 n hn)
      rw [h] at u1 u2
      rw [Finset.prod_range_succ, Finset.prod_range_succ (fun i => M (x (i + 1), y i)), ← i1]
      have rn := (r0 (x (n + 1))).ne'
      apply mul_left_cancel₀ rn
      linear_combination (r (x 0) * ∏ i ∈ Finset.range (n + 1), M (x i, y i)) * u1 - (r (x 0) * ∏ i ∈ Finset.range (n + 1), M (x i, y i)) * u2
  refine ⟨k, x, y, hk, fun i hi => ⟨hx i hi, hy i hi⟩, ?_⟩
  have P0 : ∏ i ∈ Finset.range (k + 1), M (x i, y i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (hM.pos _ _ ((graph_adj _ _).1 (hT (t1 i (by have := Finset.mem_range.1 hi; omega))))).ne'
  rw [eq_div_iff P0, h, ← key k le_rfl, x0, yk]; ring

/-- **Section 3**, the map `m` from the realizations to `S`: for each spanning forest it exists, `m(w)` is the only matrix of `S` that is a slack matrix of `w`, it is the normalized matrix of each slack matrix of `w`, it is regular in `w`, it separates the classes, each matrix of `S` is some `m(w)`, and `S` is a basic set that is not empty. -/
theorem normalized_map (hv : IsPolytope v) (hT : SpanForest T (graph v)) :
    ∃ m : Real v → NF v T, (∀ (w : Real v) (N : NF v T), IsSlack w.1 N.1 ↔ N = m w) ∧ (∀ (w : Real v) (M : V × Fac v → ℝ), Pos v M → IsSlack w.1 M → Scaled M (m w).1) ∧
      (∀ p, Reg (coord (v := v)) fun w => (m w).1 p) ∧ (∀ w w' : Real v, cl w = cl w' ↔ m w = m w') ∧ Function.Surjective m ∧
      Basic (NF v T) ∧ (NF v T).Nonempty ∧ ∀ N : V × Fac v → ℝ, N ∈ NF v T ↔ Pos v N ∧ OneOn T N ∧ ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), ((Matrix.of fun i Z => N (i, Z)).submatrix a b).det = 0 := by
  classical
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨Θ, h1, -, -, -, h5⟩ := classes hv hT hz
  obtain ⟨q, hq⟩ := exists_expo hT.2.1
  refine ⟨fun w => Θ (cl w), fun w N => ⟨fun h => ((h1 w N).2 h).symm, fun h => (h1 w N).1 h.symm⟩, fun w M hM hs => ?_, h5.1, fun w w' => ⟨fun h => by show Θ (cl w) = Θ (cl w'); rw [h], fun h => Θ.injective h⟩, fun N => ?_, NF_basic v T, ⟨_, (Θ (cl (PT4.G.base hv))).2⟩, fun N => ?_⟩
  · have : Θ (cl w) = ⟨nrm q M, nrm_mem hT.1 hq hM hs⟩ := (h1 w _).2 (nrm_slack hM hs q)
    show Scaled M (Θ (cl w)).1
    rw [this]
    refine ⟨fun a => mon M (q (.inl a)), fun g => mon M (-q (.inr g)), fun a => mon_pos hM _, fun g => mon_pos hM _, fun a g => ?_⟩
    show mon M (q (.inl a)) * M (a, g) * mon M (-q (.inr g)) = _
    ring
  · obtain ⟨w, hw⟩ := PT4.G.cl_surj (Θ.symm N)
    exact ⟨w, by show Θ (cl w) = N; rw [hw, Equiv.apply_symm_apply]⟩
  · have := Fintype.ofFinite V
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, c, (rank_le_iff _ _).1 b⟩
    · rintro ⟨a, c, b⟩; exact ⟨a, (rank_le_iff _ _).2 b, c⟩

end MarkedFacets.Remarks
