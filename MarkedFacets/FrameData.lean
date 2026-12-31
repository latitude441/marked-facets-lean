/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FrameSmallerFaces
public import Library.FacetEveryDimension.PrismFlag
public import Library.Mirror.FinFold
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points
public import Library.FacetEveryDimension.Prism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Words: x_v are vectors with the names v in V. A face (`Vf x Z`) is a set Z of names with a linear form that is 0 on Z and positive at the other names. `rk x Z` is the dimension of the span of Z, so a face of dimension r has the rank r + 1.
(1) `linear_picks`. Take a chain of faces Z_0 < Z_1 < ... < Z_N of the ranks 0, ..., N. Z_1 has a new vertex a. For i > 0 the diamond property for {a} <= Z_i < Z_(i+1) gives an edge {a, b_i} in Z_(i+1) that meets Z_i in a only. In a relation of a, b_1, ..., b_(N-1) apply the form of Z_(N-1):
the last coefficient is 0, and so on down. This uses only the faces, so it holds for each list of vectors with the same faces.
(2) `facet_past`. Let K be a face and v0 a vertex outside K. Take a largest face G with K <= G and v0 not in G. If a face H lies strictly between G and the whole, then v0 is in H, and the diamond property gives a face H' > G with H and H' meeting in G only. Then v0 is in H' too, so in G. So there is no such H, and G is a facet.
(3) `reference_names`. Take a chain up to K = K_(j0) and go on inside the facet G of (2), where v0 is a vertex of another marked face. The first r + 1 vertices of (1) are in K, the n = d - 1 - r others are in G.
(4) `joint_frame_map_exists`. Each name is outside some K_j, because two of the K_j are disjoint. So sigma = sum l_j is positive on all vectors, and they can be scaled to sigma = 1. The form of G is 0 on K_(j0) and on the further vertices, and it is positive at v0.
So all data of `joint_frame_map` exist, and it gives the matrices. The names do not depend on y, because the faces do not.
(5) `system_frame_map_exists`. For a marked facet F_(j0) no further vertices are necessary. Use (1) in each list F_j, `frame_every_dimension` for each y, and `coord_continuous`.
(6) `realizations_are_families`. The vectors (1, w_v) of a d-polytope span R x R^d, and their faces are the faces of the polytope.

=== FIDELITY
Not printed in the paper: "Theorem D holds for all $d\ge4$, and a joint frame map can be defined for all $d\ge4$ and, with fewer columns, for marked faces of any dimensions."
The definition of the paper for d = 4 and facets (Section 8.2): scale to sigma = sum l_j = 1; c_j is the mean of F_j and p the mean of the c_j; M_j has the columns c_j - p and three edge vectors b - a at a vertex a of F_j; A_j is the matrix with M_j = M_1 A_j. The forms l_j are continuous data (definition of the joint frame map).
Lean, `joint_frame_map_exists`: S is a non-empty topological space, dim E = d + 1, and x y v are the vertex vectors of a family of d-polytopes, as cones in E, with one face lattice: they are continuous in y, span E, each name is a vertex, and the faces do not depend on y. This holds for each d, so for d >= 4.
K_j are at least two pairwise disjoint non-empty faces of any dimensions, with continuous forms l_j that are 0 on K_j and positive at the other vertices. These forms are data, as in the paper.
The theorem gives the frame data; it does not assume them:
- r_j = dim K_j: the rank of K_j is r_j + 1 for each y;
- r_j + 1 names in K_j, one vertex and r_j vertices that are joined to it by edges, independent for each y; for a facet of a 4-polytope these are three edges at one vertex, as in the paper;
- a facet G that contains K_(j0) and does not contain all marked faces, and n = d - 1 - r_(j0) further vertices of G, joined to the same vertex by edges. Such a G always exists, so there is no case in which each facet through K_(j0) contains all marked faces;
- the vectors B_y: the r_(j0) + 1 columns of K_(j0) and the n further edge vectors are a basis of ker sigma.
Then there is exactly one A_j(y) with M_j = B_y A_j(y). It has d rows and r_j + 1 columns, so fewer columns for smaller faces. It is continuous on S, its columns are independent, A_(j0) is the unit matrix over zeros, and the first columns have different directions.
If K_(j0) is a facet, then n = 0 and B_y = M_(j0), as in the paper.
`system_frame_map_exists`: the same for lists F_j alone, each with a fixed face list, when F_(j0) is a facet. This is the setting of Section 8, where no polytope with one face lattice is given. The other marked faces have any dimensions.
`realizations_are_families`: a continuous family of realizations of one d-polytope is a family as above, and its faces are the printed ones.
Choices that the paper leaves open: the completion of M_(j0) by further edge vectors when K_(j0) is not a facet. In dimension four a corner of the paper asks also that the second and the third edge are next to the first one in two 2-faces; here the second one is, and the third edge is only outside the 2-face of the first two.
Not here: lists F_j alone with no marked facet and no polytope family with one face lattice; there the further vertices have no names that serve for all y. The printed sentence does not say which families it means; the paper speaks of one face lattice or of systems of facets.
Also not here, and not stated: the independence of the choices, and a theorem like Theorem E. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `realizations_are_families` SAME; it is a supporting link, not a printed claim.
`joint_frame_map_exists` WEAKER, alone: it covers disjoint marked faces of any dimensions in a family of d-polytopes with one face lattice; missing are families that are given only by the lists F_j, where the lattice of the whole polytope can change.
`system_frame_map_exists` WEAKER, alone: it covers lists F_j when one of them is a facet; missing are lists with no marked facet.
So this sentence is covered if its marked faces are faces of one polytope or of polytopes with one face lattice, and for marked facets also for lists alone. Lists of lower faces with no marked facet and no common face lattice are not covered.
`facet_past` has no printed counterpart; it gives the facet G.

Reader, against the printed text: `joint_frame_map_exists`, `system_frame_map_exists`, `realizations_are_families` DIFFERENT: the paper has no such passage.
-/

open Module Matrix Filter Topology

namespace MarkedFacets.Remarks

open PT4.GConv (Vf rk)

section names
variable {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E}

omit [Finite V] in
/-- A vertex has the rank one. -/
theorem rank_vertex (h0 : Vf x ∅) (i : V) : rk x {i} = 1 := by
  have h1 := PT4.GConv.face_rk_lt h0 (Set.empty_ssubset.2 (Set.singleton_nonempty i))
  rw [PT4.GConv.rk_empty] at h1
  have h2 : rk x {i} ≤ 1 := by
    unfold PT4.GConv.rk; rw [Set.image_singleton]; exact (finrank_span_le_card _).trans (by simp)
  omega

/-- If each name is a vertex, a face of rank two with the vertex `a` is an edge `{a, b}`. -/
theorem edge_of_rank_two (h0 : Vf x ∅) (pt : ∀ i, Vf x {i}) {H : Set V} (hH : Vf x H) (r : rk x H = 2) {a : V} (ha : a ∈ H) : ∃ b, b ≠ a ∧ H = {a, b} := by
  have co : ∀ i ∈ H, PT4.Mk.Cov x {i} H := fun i hi => ⟨pt i, PT4.Dm.Prm.ssub (x := x) (by rw [rank_vertex h0, r]; omega) (Set.singleton_subset_iff.2 hi), by rw [rank_vertex h0, r]⟩
  obtain ⟨H', -, h2, -, h4⟩ := PT4.Dm.Prm.two_ex h0 hH (Set.empty_subset _) (by rw [PT4.GConv.rk_empty, r]) (co a ha) (Set.empty_subset _)
  obtain ⟨b, hb, hba⟩ := Set.exists_of_ssubset (co a ha).2.1
  have hba' : b ≠ a := hba
  refine ⟨b, hba', Set.Subset.antisymm (fun i hi => ?_) (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))⟩
  by_cases q : i = a
  · exact Or.inl q
  · refine Or.inr ?_
    have e1 := h4 {b} (co b hb) (Set.empty_subset _) fun q => hba' (Set.singleton_injective q)
    have e2 := h4 {i} (co i hi) (Set.empty_subset _) fun q' => q (Set.singleton_injective q')
    exact Set.singleton_injective (e2.trans e1.symm)

/-- One new vertex in each face of a chain of faces of the ranks `0, …, N`: these `N` vectors are linearly independent in each list of vectors with the same faces, and the first vertex is joined to each other one by an edge. -/
theorem linear_picks (h0 : Vf x ∅) (pt : ∀ i, Vf x {i}) {N : ℕ} {Z : ℕ → Set V} (c : PT4.Dm.Prm.Ch x N Z) :
    ∃ b : Fin N → V, (∀ i : Fin N, b i ∈ Z (i + 1)) ∧ (∀ i j : Fin N, (i : ℕ) = 0 → 0 < (j : ℕ) → Vf x {b i, b j}) ∧ ∀ z : V → E, (∀ A, Vf x A → Vf z A) → LinearIndependent ℝ (z ∘ b) := by
  have new : ∀ i, i < N → ∃ q, q ∈ Z (i + 1) ∧ q ∉ Z i := fun i hi => by
    by_contra q; push Not at q
    have : Z (i + 1) = Z i := le_antisymm q (c.2 i (i + 1) (by omega) (by omega))
    have h1 := (c.1 i (by omega)).2; have h2 := (c.1 (i + 1) (by omega)).2
    rw [this, h1] at h2; omega
  obtain ⟨b, b1, b0, be⟩ : ∃ b : Fin N → V, (∀ i : Fin N, b i ∈ Z (i + 1)) ∧ (∀ i : Fin N, b i ∉ Z i) ∧ ∀ i j : Fin N, (i : ℕ) = 0 → 0 < (j : ℕ) → Vf x {b i, b j} := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨a, a1, a0⟩ := new 0 hN
    have st : ∀ i : Fin N, ∃ q, q ∈ Z (i + 1) ∧ q ∉ Z i ∧ ((i : ℕ) = 0 → q = a) ∧ (0 < (i : ℕ) → Vf x {a, q}) := fun i => by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact ⟨a, by rw [h]; exact a1, by rw [h]; exact a0, fun _ => rfl, fun q => by omega⟩
      · obtain ⟨u, u1, u0⟩ := new i i.2
        have ai : a ∈ Z i := c.2 (0 + 1) i (by omega) (by omega) a1
        have ss : Z i ⊂ Z (i + 1) := ⟨c.2 i (i + 1) (by omega) (by omega), fun q => u0 (q u1)⟩
        obtain ⟨H, k1, k2, k3, k4, k5⟩ := PT4.GConv.diamond (pt a) (c.1 i (by omega)).1 (c.1 (i + 1) (by omega)).1 (Set.singleton_subset_iff.2 ai) ss
        obtain ⟨q, qa, rfl⟩ := edge_of_rank_two h0 pt k1 (by rw [k5, rank_vertex h0]) (k2.1 rfl)
        exact ⟨q, k3 (by simp), fun w => qa (k4 q (by simp) w), fun w => by omega, fun _ => k1⟩
    choose b b1 b0 b2 b3 using st
    exact ⟨b, b1, b0, fun i j hi hj => by rw [b2 i hi]; exact b3 j hj⟩
  refine ⟨b, b1, be, fun z hz => Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  have key : ∀ n : ℕ, ∀ i : Fin N, N - (i : ℕ) = n → g i = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      obtain ⟨f, f0, f1⟩ := hz _ (c.1 i (by omega)).1
      have := congrArg f hg
      simp only [map_sum, map_smul, smul_eq_mul, map_zero, Function.comp_apply] at this
      rw [Finset.sum_eq_single i] at this
      · exact (mul_eq_zero.1 this).resolve_right (f1 _ (b0 i)).ne'
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with h | h
        · have h' : (j : ℕ) < i := h
          rw [f0 _ (c.2 (j + 1) i (by omega) (by omega) (b1 j)), mul_zero]
        · have h' : (i : ℕ) < j := h
          rw [ih (N - j) (by omega) j rfl, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
  exact fun i => key _ i rfl

/-- Through a face `K` and past a vertex `v₀` outside `K` there is a facet: a face `G ⊇ K` without `v₀` whose rank is one less than the rank of the whole. -/
theorem facet_past {K : Set V} (hK : Vf x K) {v₀ : V} (h : v₀ ∉ K) : ∃ G, Vf x G ∧ K ⊆ G ∧ v₀ ∉ G ∧ rk x G + 1 = rk x Set.univ := by
  obtain ⟨G, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image {G | Vf x G ∧ K ⊆ G ∧ v₀ ∉ G} Set.ncard (Set.toFinite _) ⟨K, hK, le_rfl, h⟩
  have big : ∀ H, Vf x H → G ⊂ H → v₀ ∈ H := fun H hH hs => by
    by_contra q
    exact absurd (hmax H ⟨hH, h2.trans hs.1, q⟩) (not_le.2 (Set.ncard_lt_ncard hs (Set.toFinite _)))
  refine ⟨G, h1, h2, h3, ?_⟩
  have pr : G ⊂ Set.univ := lt_of_le_of_ne (Set.subset_univ _) fun q => h3 (by rw [q]; trivial)
  obtain ⟨H, a1, a2, -, a4⟩ := PT4.GConv.cover h1 _ Set.univ rfl (PT4.GConv.vf_univ x) pr
  by_cases e : H = Set.univ
  · rw [← a4, e]
  · obtain ⟨H', b1, b2, -, b3, -⟩ := PT4.GConv.diamond h1 a1 (PT4.GConv.vf_univ x) a2.1 (lt_of_le_of_ne (Set.subset_univ _) e)
    exact absurd (b3 v₀ (big H' b1 b2) (big H a1 a2)) h3

/-- A chain that ends in a face `K ⊆ G` goes on to the rank of `G`, inside `G`. -/
theorem chain_into {G : Set V} (hG : Vf x G) {N : ℕ} (hN : rk x G = N) : ∀ (k n : ℕ) (Z : ℕ → Set V), n + k = N → PT4.Dm.Prm.Ch x n Z → Z n ⊆ G →
    ∃ Z', PT4.Dm.Prm.Ch x N Z' ∧ (∀ i, i ≤ n → Z' i = Z i) ∧ Z' N ⊆ G := by
  intro k
  induction k with
  | zero => intro n Z h c s; obtain rfl : n = N := by omega
            exact ⟨Z, c, fun _ _ => rfl, s⟩
  | succ k ih =>
    intro n Z h c s
    obtain ⟨H, h1, h2, h3, h4⟩ := PT4.GConv.cover (c.1 n le_rfl).1 _ G rfl hG (PT4.Dm.Prm.ssub (x := x) (by rw [(c.1 n le_rfl).2, hN]; omega) s)
    obtain ⟨Z', c', e, t⟩ := ih (n + 1) _ (by omega) (c.ext h1 (by rw [h4, (c.1 n le_rfl).2]) h2.1) (by rw [PT4.Dm.Prm.ext_top]; exact h3)
    exact ⟨Z', c', fun i hi => by rw [e i (by omega), PT4.Dm.Prm.ext_le hi], t⟩

/-- `r + 1 = rk K` vectors of a face `K` that are independent in each list with the same faces. -/
theorem face_names (h0 : Vf x ∅) (pt : ∀ i, Vf x {i}) {K : Set V} (hK : Vf x K) (ne : K.Nonempty) :
    ∃ (r : ℕ) (c : Fin (r + 1) → K), rk x K = r + 1 ∧ (∀ i : Fin r, Vf x {(c 0).1, (c i.succ).1}) ∧ ∀ z : V → E, (∀ A, Vf x A → Vf z A) → LinearIndependent ℝ fun i => z (c i) := by
  have k1 := PT4.GConv.face_rk_lt h0 (Set.empty_ssubset.2 ne)
  rw [PT4.GConv.rk_empty] at k1
  obtain ⟨r, hr⟩ : ∃ r, rk x K = r + 1 := ⟨rk x K - 1, by omega⟩
  obtain ⟨Z, c, e⟩ := PT4.Dm.Prm.ch_down h0 _ K hK hr
  obtain ⟨b, b1, be, hb⟩ := linear_picks h0 pt c
  exact ⟨r, fun i => ⟨b i, by rw [← e]; exact c.2 _ _ (by omega) le_rfl (b1 i)⟩, hr, fun i => be 0 i.succ rfl (by simp), hb⟩

/-- The names for the reference face `K`: `r + 1 = rk K` vertices of `K`, a facet `G ⊇ K` without the given vertex `v₀`, and `n` further vertices of `G`. -/
theorem reference_names {d : ℕ} (hd : rk x Set.univ = d + 1) (h0 : Vf x ∅) (pt : ∀ i, Vf x {i}) {K : Set V} (hK : Vf x K) (ne : K.Nonempty) {v₀ : V} (h : v₀ ∉ K) :
    ∃ (r n : ℕ) (c : Fin (r + 1) → K) (e : Fin n → V) (G : Set V), rk x K = r + 1 ∧ r + n + 1 = d ∧ K ⊆ G ∧ Vf x G ∧ rk x G = d ∧ v₀ ∉ G ∧ (∀ i, e i ∈ G) ∧ (∀ i : Fin r, Vf x {(c 0).1, (c i.succ).1}) ∧ (∀ i, Vf x {(c 0).1, e i}) ∧
      ∀ z : V → E, (∀ A, Vf x A → Vf z A) → LinearIndependent ℝ (Sum.elim (fun i => z (c i)) fun i => z (e i) : Fin (r + 1) ⊕ Fin n → E) := by
  obtain ⟨G, g1, g2, g3, g4⟩ := facet_past hK h
  have k1 := PT4.GConv.face_rk_lt h0 (Set.empty_ssubset.2 ne)
  have k2 := PT4.GConv.rk_mono (x := x) g2
  rw [PT4.GConv.rk_empty] at k1
  obtain ⟨r, hr⟩ : ∃ r, rk x K = r + 1 := ⟨rk x K - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, r + n + 1 = d := ⟨d - 1 - r, by omega⟩
  obtain ⟨Z0, c0, e0⟩ := PT4.Dm.Prm.ch_down h0 _ K hK hr
  obtain ⟨Z, c, eq, s⟩ := chain_into g1 (N := d) (by omega) n (r + 1) Z0 (by omega) c0 (by rw [e0]; exact g2)
  have ZK : Z (r + 1) = K := by rw [eq _ le_rfl, e0]
  obtain ⟨b, b1, be, hb⟩ := linear_picks h0 pt c
  refine ⟨r, n, fun i => ⟨b ⟨i, by omega⟩, ?_⟩, fun i => b ⟨r + 1 + i, by omega⟩, G, hr, hn, g2, g1, by omega, g3, fun i => s ?_, fun i => be _ _ rfl (by simp), fun i => be _ _ rfl (by simp only []; omega), fun z hz => ?_⟩
  · have : b ⟨i, by omega⟩ ∈ Z (r + 1) := c.2 (i + 1) (r + 1) (by omega) (by omega) (b1 ⟨i, by omega⟩)
    rwa [ZK] at this
  · exact c.2 (r + 1 + i + 1) d (by omega) (by omega) (b1 ⟨r + 1 + i, by omega⟩)
  · let f : Fin (r + 1) ⊕ Fin n → Fin d := Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨r + 1 + i, by omega⟩
    have fi : Function.Injective f := by
      rintro (i | i) (j | j) q <;> have q := congrArg Fin.val q <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at q
      · exact congrArg _ (Fin.ext q)
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    convert (hb z hz).comp f fi using 1
    funext x; rcases x with x | x <;> rfl

end names

section maps
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A form and a vector that are continuous in `y` have a continuous product. -/
theorem form_continuous {f : S → E →ₗ[ℝ] ℝ} (fc : ∀ e, Continuous fun y => f y e) {u : S → E} (uc : Continuous u) : Continuous fun y => f y (u y) := by
  let B := finBasis ℝ E
  have : (fun y => f y (u y)) = fun y => ∑ i, B.repr (u y) i * f y (B i) := by
    funext y
    conv_lhs => rw [← B.sum_repr (u y), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [this]
  exact continuous_finsetSum _ fun i _ => (((B.coord i).continuous_of_finiteDimensional).comp uc).mul (fc _)

/-- The vector `u`, scaled to `σ = ∑ ℓ_k = 1`. -/
noncomputable def unitVec {J : Type} [Fintype J] (l : J → E →ₗ[ℝ] ℝ) (u : E) : E := (∑ k, l k u)⁻¹ • u

omit [FiniteDimensional ℝ E] in
theorem unitVec_sum {J : Type} [Fintype J] {l : J → E →ₗ[ℝ] ℝ} {u : E} (h : 0 < ∑ k, l k u) : ∑ k, l k (unitVec l u) = 1 := by
  simp only [unitVec, map_smul, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ h.ne'

omit [FiniteDimensional ℝ E] in
theorem unitVec_indep {J I : Type} [Fintype J] {l : J → E →ₗ[ℝ] ℝ} {u : I → E} (h : ∀ i, 0 < ∑ k, l k (u i)) (li : LinearIndependent ℝ u) : LinearIndependent ℝ fun i => unitVec l (u i) :=
  li.units_smul fun i => Units.mk0 _ (inv_pos.2 (h i)).ne'

theorem unitVec_continuous {J : Type} [Fintype J] {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) {u : S → E} (uc : Continuous u) (h : ∀ y, 0 < ∑ k, l y k (u y)) :
    Continuous fun y => unitVec (l y) (u y) :=
  ((continuous_finsetSum _ fun k _ => form_continuous (lc k) uc).inv₀ fun y => (h y).ne').smul uc

/-- **The joint frame map exists for all `d` and for marked faces of any dimensions, with all its frame data.**
`x y v`, `v ∈ V`, are the vertex vectors of a family of `d`-polytopes (cones in `E`, `dim E = d + 1`) with one face lattice; `K j` are at least two pairwise disjoint non-empty faces, cut out by the continuous forms `l y j`.
Then there are names of vertices, the same for all `y`: `r j + 1` vertices `c j` of `K j`, where `r j = dim K j`; a facet `G ⊇ K j₀` that does not contain all marked faces; and `n = d - 1 - r j₀` further vertices `e` of `G`.
The vectors are scaled to `σ = ∑ l = 1`. The columns of `K j₀` with the `n` vectors `e i - a` are a basis of `ker σ` for each `y`, and there is exactly one matrix `A y j` with `M_j = (M_(j₀), e_i - a) A_j`. It has `d` rows and `r j + 1` columns and is continuous in `y`. -/
theorem joint_frame_map_exists [Nonempty S] {V : Type} [Fintype V] {d : ℕ} (hd : finrank ℝ E = d + 1) {x : S → V → E} (xc : ∀ v, Continuous fun y => x y v) (sp : ∀ y, Submodule.span ℝ (Set.range (x y)) = ⊤)
    (ext : ∀ y v, Vf (x y) {v}) (lat : ∀ y y' Z, Vf (x y) Z ↔ Vf (x y') Z) {J : Type} [Fintype J] [Nontrivial J] {K : J → Set V} [∀ j, Fintype (K j)] (ne : ∀ j, (K j).Nonempty) (dis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j, ∀ v ∈ K j, l y j (x y v) = 0) (l1 : ∀ y j v, v ∉ K j → 0 < l y j (x y v)) (j₀ : J) :
    ∃ (r : J → ℕ) (n : ℕ) (c : ∀ j, Fin (r j + 1) → K j) (e : Fin n → V) (G : Set V),
      (∀ y j, rk (x y) (K j) = r j + 1) ∧ r j₀ + n + 1 = d ∧ K j₀ ⊆ G ∧ (∀ y, Vf (x y) G ∧ rk (x y) G = d) ∧ (∃ j, ¬ K j ⊆ G) ∧ (∀ i, e i ∈ G) ∧
      (∀ y j (i : Fin (r j)), Vf (x y) {(c j 0).1, (c j i.succ).1}) ∧ (∀ y i, Vf (x y) {(c j₀ 0).1, e i}) ∧
      (∀ y j, LinearIndependent ℝ fun i => x y (c j i)) ∧ (∀ y, LinearIndependent ℝ (Sum.elim (fun i => x y (c j₀ i)) fun i => x y (e i) : Fin (r j₀ + 1) ⊕ Fin n → E)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (B : S → Fin (r j₀ + 1) ⊕ Fin n → E) (A : S → ∀ j, Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ),
        (∀ y, M y = columns (fun j (v : K j) => unitVec (l y) (x y v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y, B y = Sum.elim (M y j₀) fun i => unitVec (l y) (x y (e i)) - unitVec (l y) (x y (c j₀ 0))) ∧
        (∀ y, LinearIndependent ℝ (B y) ∧ Submodule.span ℝ (Set.range (B y)) = LinearMap.ker (∑ k, l y k)) ∧
        (∀ y j i, M y j i = ∑ k, A y j k i • B y k) ∧
        (∀ y j (A' : Matrix (Fin (r j₀ + 1) ⊕ Fin n) (Fin (r j + 1)) ℝ), (∀ i, M y j i = ∑ k, A' k i • B y k) → A' = A y j) ∧
        (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = Matrix.fromRows 1 0) ∧
        ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0 := by
  classical
  let y0 : S := Classical.arbitrary S
  have ln : ∀ y j v, 0 ≤ l y j (x y v) := fun y j v => by by_cases h : v ∈ K j; exacts [(l0 y j v h).ge, (l1 y j v h).le]
  have out : ∀ v, ∃ j, v ∉ K j := fun v => by
    by_contra q; push Not at q
    obtain ⟨i, j, nij⟩ := exists_pair_ne J
    exact Set.disjoint_left.1 (dis i j nij) (q i) (q j)
  have spos : ∀ y v, 0 < ∑ k, l y k (x y v) := fun y v => by
    obtain ⟨j, hj⟩ := out v
    exact Finset.sum_pos' (fun k _ => ln y k v) ⟨j, Finset.mem_univ _, l1 y j v hj⟩
  have hK : ∀ y j, Vf (x y) (K j) := fun y j => ⟨l y j, l0 y j, l1 y j⟩
  have h0 : ∀ y, Vf (x y) ∅ := fun y => ⟨∑ k, l y k, fun _ h => h.elim, fun v _ => by rw [LinearMap.sum_apply]; exact spos y v⟩
  have ru : ∀ y, rk (x y) Set.univ = d + 1 := fun y => by unfold PT4.GConv.rk; rw [Set.image_univ, sp, finrank_top, hd]
  obtain ⟨j1, hj1⟩ := exists_ne j₀
  obtain ⟨v₀, hv₀⟩ := ne j1
  have hv0 : v₀ ∉ K j₀ := fun h => Set.disjoint_left.1 (dis j1 j₀ hj1) hv₀ h
  obtain ⟨r0, n, c0, e, G, a1, a2, a3, a4, a5, a6, a7, a9, a10, a8⟩ := reference_names (ru y0) (h0 y0) (ext y0) (hK y0 j₀) (ne j₀) hv0
  have oth := fun j => face_names (h0 y0) (ext y0) (hK y0 j) (ne j)
  -- the names of all faces, with the chosen ones at `j₀`
  have all : ∃ (r : J → ℕ) (c : ∀ j, Fin (r j + 1) → K j), (∀ j, rk (x y0) (K j) = r j + 1) ∧ (∀ j (z : V → E), (∀ A, Vf (x y0) A → Vf z A) → LinearIndependent ℝ fun i => z (c j i)) ∧ (∀ j (i : Fin (r j)), Vf (x y0) {(c j 0).1, (c j i.succ).1}) ∧ r j₀ + n + 1 = d ∧ (∀ i, Vf (x y0) {(c j₀ 0).1, e i}) ∧
      ∀ z : V → E, (∀ A, Vf (x y0) A → Vf z A) → LinearIndependent ℝ (Sum.elim (fun i => z (c j₀ i)) fun i => z (e i) : Fin (r j₀ + 1) ⊕ Fin n → E) := by
    have sel : ∀ j, ∃ p : Σ r : ℕ, Fin (r + 1) → K j, rk (x y0) (K j) = p.1 + 1 ∧ (∀ z : V → E, (∀ A, Vf (x y0) A → Vf z A) → LinearIndependent ℝ fun i => z (p.2 i)) ∧ (∀ i : Fin p.1, Vf (x y0) {(p.2 0).1, (p.2 i.succ).1}) ∧
        (j = j₀ → p.1 + n + 1 = d ∧ (∀ i, Vf (x y0) {(p.2 0).1, e i}) ∧ ∀ z : V → E, (∀ A, Vf (x y0) A → Vf z A) → LinearIndependent ℝ (Sum.elim (fun i => z (p.2 i)) fun i => z (e i) : Fin (p.1 + 1) ⊕ Fin n → E)) := fun j => by
      by_cases h : j = j₀
      · subst h
        exact ⟨⟨r0, c0⟩, a1, fun z hz => (a8 z hz).comp Sum.inl Sum.inl_injective, a9, fun _ => ⟨a2, a10, a8⟩⟩
      · obtain ⟨r, c, b1, be, b2⟩ := oth j
        exact ⟨⟨r, c⟩, b1, b2, be, fun q => absurd q h⟩
    choose p p1 p2 pe p3 using sel
    exact ⟨fun j => (p j).1, fun j => (p j).2, p1, p2, pe, (p3 j₀ rfl).1, (p3 j₀ rfl).2.1, (p3 j₀ rfl).2.2⟩
  obtain ⟨r, c, b1, b2, be, b3, be', b4⟩ := all
  have same : ∀ y A, Vf (x y0) A → Vf (x y) A := fun y A => (lat y0 y A).1
  have rke : ∀ y {Z}, Vf (x y0) Z → rk (x y) Z = rk (x y0) Z := fun y Z hZ => PT4.Dm.Prm.rk_eqB (lat y0 y) (h0 y0) hZ
  -- the form of the facet `G`
  have hG : ∀ y, Vf (x y) G := fun y => same y G a4
  choose g g0 g1 using hG
  have gn : ∀ y v, 0 ≤ g y (x y v) := fun y v => by by_cases h : v ∈ G; exacts [(g0 y v h).ge, (g1 y v h).le]
  have sc : ∀ y v (f : E →ₗ[ℝ] ℝ), f (unitVec (l y) (x y v)) = (∑ k, l y k (x y v))⁻¹ * f (x y v) := fun y v f => by simp [unitVec]
  have cons_eq : ∀ y j, (Fin.cons (unitVec (l y) (x y (c j 0))) fun i => unitVec (l y) (x y (c j i.succ)) : Fin (r j + 1) → E) = fun i => unitVec (l y) (x y (c j i)) := fun y j => by
    funext i; refine Fin.cases rfl (fun i => rfl) i
  obtain ⟨h1, A, h2, h3, h4, h5, h6, h7⟩ := joint_frame_map (S := S) (E := E) (J := J) (V := fun j => K j) (F := fun y j v => unitVec (l y) (x y v)) (fun j v => unitVec_continuous lc (xc v) fun y => spos y v) (l := l)
    (fun y j v => by rw [sc, l0 y j v v.2, mul_zero])
    (fun y i j nij v => by rw [sc]; exact mul_pos (inv_pos.2 (spos y v)) (l1 y i v fun h => Set.disjoint_left.1 (dis i j nij) h v.2))
    (fun y j v => unitVec_sum (spos y v)) r (fun j => c j 0) (fun j i => c j i.succ)
    (fun y j => by rw [cons_eq]; exact unitVec_indep (fun i => spos y _) (b2 j _ (same y)))
    j₀ (fun y i => unitVec (l y) (x y (e i))) (fun i => unitVec_continuous lc (xc _) fun y => spos y _) (fun y i => unitVec_sum (spos y _))
    (fun y => by
      rw [cons_eq]
      convert unitVec_indep (l := l y) (u := (Sum.elim (fun i => x y (c j₀ i)) fun i => x y (e i) : Fin (r j₀ + 1) ⊕ Fin n → E)) (fun i => by rcases i with i | i <;> exact spos y _) (b4 _ (same y)) using 1
      funext i; rcases i with i | i <;> rfl)
    g (fun y v => by rw [sc, g0 y v (a3 v.2), mul_zero]) (fun y i => by rw [sc, g0 y _ (a7 i), mul_zero])
    (fun y j v => by rw [sc]; exact mul_nonneg (inv_pos.2 (spos y v)).le (gn y v)) (fun y => ⟨j1, ⟨v₀, hv₀⟩, by rw [sc]; exact mul_pos (inv_pos.2 (spos y v₀)) (g1 y v₀ a6)⟩) (by omega)
  exact ⟨r, n, c, e, G, fun y j => by rw [rke y (hK y0 j), b1], b3, a3, fun y => ⟨same y G a4, by rw [rke y a4, a5]⟩, ⟨j1, fun h => a6 (h hv₀)⟩, a7, fun y j i => same y _ (be j i), fun y i => same y _ (be' i), fun y j => b2 j _ (same y), fun y => b4 _ (same y),
    fun y => columns (fun j (v : K j) => unitVec (l y) (x y v)) r (fun j => c j 0) fun j i => c j i.succ, _, A, fun y => rfl, fun y => rfl, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Systems with a marked facet.** Here only the lists `F_j` are given, each with a fixed face list, as in Section 8; no polytope with one face lattice contains them. `F_(j₀)` is a facet, the other marked faces have any dimensions `r j`.
There are names `c j` of `r j + 1` vertices, the same for all `y`, such that the joint frame map exists, is unique and is continuous. -/
theorem system_frame_map_exists [Nonempty S] {d : ℕ} (hd : finrank ℝ E = d + 1) {J : Type} [Fintype J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v)
    (ext : ∀ y j v, Vf (F y j) {v}) (lat : ∀ j y y' Z, Vf (F y j) Z ↔ Vf (F y' j) Z) {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j v, l y j (F y j v) = 0) (l1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v))
    (j₀ : J) (hf : ∀ y, rk (F y j₀) Set.univ = d) :
    ∃ (r : J → ℕ) (c : ∀ j, Fin (r j + 1) → V j), (∀ y j, rk (F y j) Set.univ = r j + 1) ∧ r j₀ + 1 = d ∧ (∀ y j (i : Fin (r j)), Vf (F y j) {c j 0, c j i.succ}) ∧ (∀ y j, LinearIndependent ℝ fun i => F y j (c j i)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (A : S → ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ),
        (∀ y, M y = columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y, LinearIndependent ℝ (M y j₀) ∧ Submodule.span ℝ (Set.range (M y j₀)) = LinearMap.ker (∑ k, l y k)) ∧
        (∀ y j i, M y j i = ∑ k, A y j k i • M y j₀ k) ∧
        (∀ y (A' : ∀ j, Matrix (Fin (r j₀ + 1)) (Fin (r j + 1)) ℝ), (∀ j i, M y j i = ∑ k, A' j k i • M y j₀ k) → A' = A y) ∧
        (∀ j, Continuous fun y => A y j) ∧ (∀ y j, LinearIndependent ℝ (A y j).col) ∧ (∀ y, A y j₀ = 1) ∧
        ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (A y i).col 0 ≠ t • (A y j).col 0 := by
  classical
  let y0 : S := Classical.arbitrary S
  have ln : ∀ y i j v, 0 ≤ l y i (F y j v) := fun y i j v => by by_cases h : i = j; exacts [by subst h; exact (l0 y i v).ge, (l1 y i j h v).le]
  have spos : ∀ y j v, 0 < ∑ k, l y k (F y j v) := fun y j v => by
    obtain ⟨i, hi⟩ := exists_ne j
    exact Finset.sum_pos' (fun k _ => ln y k j v) ⟨i, Finset.mem_univ _, l1 y i j hi v⟩
  have h0 : ∀ y j, Vf (F y j) ∅ := fun y j => ⟨∑ k, l y k, fun _ h => h.elim, fun v _ => by rw [LinearMap.sum_apply]; exact spos y j v⟩
  have oth := fun j => face_names (h0 y0 j) (ext y0 j) (PT4.GConv.vf_univ _) Set.univ_nonempty
  choose r c' b1 be b2' using oth
  let c : ∀ j, Fin (r j + 1) → V j := fun j i => (c' j i).1
  have b2 : ∀ j (z : V j → E), (∀ A, Vf (F y0 j) A → Vf z A) → LinearIndependent ℝ fun i => z (c j i) := b2'
  have li : ∀ y j, LinearIndependent ℝ fun i => F y j (c j i) := fun y j => b2 j _ fun A => (lat j y0 y A).1
  have rke : ∀ y j, rk (F y j) Set.univ = r j + 1 := fun y j => by rw [PT4.Dm.Prm.rk_eqB (lat j y0 y) (h0 y0 j) (PT4.GConv.vf_univ _), b1]
  have rd : r j₀ + 1 = d := by rw [← rke y0, hf]
  have cons_eq : ∀ y j, (Fin.cons (unitVec (l y) (F y j (c j 0))) fun i => unitVec (l y) (F y j (c j i.succ)) : Fin (r j + 1) → E) = fun i => unitVec (l y) (F y j (c j i)) := fun y j => by
    funext i; refine Fin.cases rfl (fun i => rfl) i
  have sc : ∀ y j v (f : E →ₗ[ℝ] ℝ), f (unitVec (l y) (F y j v)) = (∑ k, l y k (F y j v))⁻¹ * f (F y j v) := fun y j v f => by simp [unitVec]
  have old := fun y => frame_every_dimension (F := fun j v => unitVec (l y) (F y j v)) (l := l y) (fun j v => by rw [sc, l0, mul_zero]) (fun i j nij v => by rw [sc]; exact mul_pos (inv_pos.2 (spos y j v)) (l1 y i j nij v))
    (fun j v => unitVec_sum (spos y j v)) r (fun j => c j 0) (fun j i => c j i.succ) (fun j => by rw [cons_eq]; exact unitVec_indep (fun i => spos y j _) (li y j))
  have big := fun y => (old y).2.2 j₀ inferInstance (by omega)
  choose sp A h1 h2 h3 h4 h5 using big
  have uc : ∀ j v, Continuous fun y => unitVec (l y) (F y j v) := fun j v => unitVec_continuous lc (Fc j v) fun y => spos y j v
  have mc : ∀ j, Continuous fun y => faceMean (fun j v => unitVec (l y) (F y j v)) j := fun j => (continuous_finsetSum _ fun v _ => uc j v).const_smul _
  have pc : Continuous fun y => allMean (fun j v => unitVec (l y) (F y j v)) := (continuous_finsetSum _ fun j _ => mc j).const_smul _
  have cc : ∀ j i, Continuous fun y => columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) (fun j i => c j i.succ) j i := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [columns, Fin.cons_zero]; exact (mc j).sub pc
    · simp only [columns, Fin.cons_succ]; exact (uc j _).sub (uc j _)
  exact ⟨r, c, rke, rd, fun y j i => (lat j y0 y _).1 (be j i), li, fun y => columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ, A, fun y => rfl, fun y => ⟨(old y).2.1 j₀, sp y⟩, h1, h2,
    fun j => continuous_matrix fun k i => (continuous_apply k).comp (coord_continuous (cc j₀) (fun y => (old y).2.1 j₀) (cc j i) fun y => h1 y j i), h3, h4, h5⟩

open MarkedFacets.Challenge in
/-- A continuous family `w` of realizations of one `d`-polytope is a family as in `joint_frame_map_exists`, with the vectors `(1, w y v)` of `E = ℝ × ℝ^d`. -/
theorem realizations_are_families {V : Type} [Finite V] {d : ℕ} {p : V → Fin d → ℝ} {w : S → Realization p} (wc : Continuous w) :
    finrank ℝ (ℝ × (Fin d → ℝ)) = d + 1 ∧ (∀ v, Continuous fun y => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) ∧ (∀ y, Submodule.span ℝ (Set.range fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) = ⊤) ∧
      (∀ y i, Vf (fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) {i}) ∧
      ∀ y Z, Vf (fun v => ((1, (w y).1 v) : ℝ × (Fin d → ℝ))) Z ↔ IsFace p Z := by
  refine ⟨by simp [add_comm], fun v => continuous_const.prodMk ((continuous_apply v).comp (continuous_subtype_val.comp wc)), fun y => PT4Fin.span_of_affine _ (w y).2.1.1, fun y i => (PT4.GConv.isFace_vf (w y).1 _).1 (PT4Fin.face_vertex _ (w y).2.1.2 i), fun y Z => ?_⟩
  have := (w y).2.2 Z
  rw [Equiv.coe_refl, Set.image_id] at this
  exact (PT4.GConv.isFace_vf (w y).1 Z).symm.trans this.symm
end maps

end MarkedFacets.Remarks
