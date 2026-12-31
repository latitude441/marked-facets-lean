/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ConicDivisions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the fans of part (3) of the proof of (∗), and their cones outside the collars

PRINTED (end of part (3)): "This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices. … The resulting fans satisfy the conditions of a straight family for the systems (F'_1,…,F'_m), except that the frusta of the collars still have to be divided into simplices."

HAND PROOF. `CollarFan` is this printed property as a definition. Let a fan with it be given; a cell is the cone over K_j or the cone over one frustum of the collar of K_j.
(a) `low_point`, `shell_meet`, `shell_of`: a point of the hyperplane has one list of coordinates z ≥ 0 with support in a triangle of K; the sum of z is its level: K is the part with level ≤ 1, the collar the part with level between 1 and 1 + ϱ.
(b) `face_tri`: let a form be ≥ 0 on the vertices of K, zero exactly on the set A, and not zero on all vertices. If A is in no triangle, the mean m of A satisfies h_B(m) < 1 for each triangle B. Then m - ε(b - m) is in K for each vertex b and a small ε, and the form is ≤ 0 at b; so A has all vertices.
(c) `near_cell`: the points of level ≤ 1 + ϱ are in cells.
(d) `clean`: a cone t of full dimension that is not a cell has no vertex of a K_j. Let p be such a vertex in t and q the sum of the generators of t. For small ε the point p + εq is in a cell s, by (c), because the level of p is 1 < 1 + ϱ. It has positive coefficients at all generators of t, so t ⊆ s, and t = s, because t has full dimension (`top_max`).
(e) `old_div`: the cones without a vertex of a K_j are independent, since they are parts of a simplicial cone or of the outer triangle of a frustum; so with their faces they are a division in the sense of `CDiv`.
(f) `old_cell`: a point of such a cone that is also in a cell of the collar j has its support on the outer vertices over one face of K_j, by the intersection property of the fan; so it is on the outer boundary, level 1 + ϱ. `apart`: cells of different collars have no common name, so they meet in 0.

FIDELITY. In `CollarFan`, K_j has the vertices c_j + N_j(d_j a) in the hyperplane g_j = 1, with the inner point c_j; T_j is the list of its triangles, h_j the forms of its 2-faces. In the paper K_j is F'_j, the space has dimension 4, and the fan depends on y ∈ S; here y is fixed. The statement names no dimension, but K_j has triangles as 2-faces, so the conditions can hold only in dimension 4. `others` is the printed "conditions of a straight family except for the frusta": each cone of full dimension is the cone over a K_j, over a frustum of a collar, or simplicial. `names`: the vertices on the two levels of all collars have different names. That there are such fans is the content of part (3) and is not proved here; see `part_three` in the file `PartThree` and its hypotheses. An example by hand, not in Lean: one tetrahedron K in the hyperplane x₀ = 1 of ℝ⁴ with the inner point e₀, its collar with four frusta, and the four simplicial cones over the outer triangles and the vector -e₀; so the conditions can hold together. Clean: only the three standard axioms, no cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* This file has the definition `CollarFan` and steps; no theorem of it stands for a printed statement alone.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false

/-! ### The collar in its coordinates -/

section shells

variable {V : Type} [Fintype V] [LinearOrder V] {F : Type} [AddCommGroup F] [Module ℝ F] {d : V → F} {T : Set (Finset V)} {h : Finset V → F →ₗ[ℝ] ℝ} {s t s' t' : ℝ}

theorem phi_eq (z : V → ℝ) : (0 : F) + phi d 0 z = ∑ a, z a • d a := by simp [phi]

/-- A point has only one list of coordinates, so a common point of two shells is in both ranges. A step. -/
theorem shell_meet (K : Body3 d 0 T h) {x : F} (h1 : x ∈ Shell d 0 T s t) (h2 : x ∈ Shell d 0 T s' t') :
    ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ∈ faces T ∧ x = 0 + phi d 0 z ∧ 1 + s ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + t ∧ 1 + s' ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + t' := by
  obtain ⟨z, z0, z1, z2, z3, rfl⟩ := h1
  obtain ⟨z', z0', z1', z2', z3', e⟩ := h2
  obtain rfl := phi_inj K z0 z0' z1 z1' (add_left_cancel e)
  exact ⟨z, z0, z1, rfl, z2, z3, z2', z3'⟩

/-- The points below the level `1 + t` in all facet forms. A step. -/
theorem shell_of (K : Body3 d 0 T h) {x : F} (hx : ∀ B ∈ T, h B x ≤ 1 + t) : x ∈ Shell d 0 T (-1) t := by
  obtain ⟨z, z0, z1, rfl⟩ := phi_surj K x
  obtain ⟨B, hB, s⟩ := id z1
  refine ⟨z, z0, z1, by rw [add_neg_cancel]; exact Finset.sum_nonneg fun a _ => z0 a, ?_, rfl⟩
  have := hx B hB; rw [zero_add, h_eq K hB s] at this; exact this

theorem hull_shell (K : Body3 d 0 T h) {x : F} (hx : x ∈ convexHull ℝ (Set.range d)) : x ∈ Shell d 0 T (-1) 0 :=
  shell_of K fun B hB => by have := (K.hull x).1 hx B hB; rw [sub_zero] at this; linarith

/-- The points of the level `1 + s` are in the trace of the edgewise subdivision. A step. -/
theorem low_point [LinearOrder (Two V)] {r : ℕ} (K : Body3 d 0 T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) {z : V → ℝ} (z0 : ∀ a, 0 ≤ z a) (z1 : supp z ∈ faces T) (z2 : ∑ a, z a = 1 + s) :
    ∃ β : Low V r → ℝ, Wt (LowTable (faces T) r) β ∧ 0 + phi d 0 z = ∑ u, β u • place (level d 0 s t) u.1 := by
  have O := outer_of_edge K s0 st r0
  obtain ⟨B, hB, sB⟩ := id z1
  obtain ⟨β, b0, b1, b2, b3⟩ := O.cov (0 + phi d 0 z) (fun B' hB' => by rw [add_sub_cancel_left, ← z2]; exact h_le K hB' z0) ⟨B, hB, by rw [add_sub_cancel_left, ← z2]; exact h_eq K hB sB⟩
  exact ⟨β, ⟨b0, b1, b2⟩, b3⟩

/-- **The faces of `K`.** A form `≥ 0` on the vertices of `K` that is not `0` on all of them is `0` only on vertices of one triangle. A step. -/
theorem face_tri (K : Body3 d 0 T h) (α : ℝ) (l : F →ₗ[ℝ] ℝ) (nn : ∀ a, 0 ≤ α + l (d a)) {A : Finset V} (hA : ∀ a, a ∈ A ↔ α + l (d a) = 0) (ne : A ≠ univ) : A ∈ faces T := by
  rcases A.eq_empty_or_nonempty with z | z
  · obtain ⟨B, hB⟩ := K.ne; exact ⟨B, hB, by rw [z]; exact empty_subset _⟩
  by_contra q
  have q : ∀ B ∈ T, ∃ a ∈ A, a ∉ B := fun B hB => by by_contra k; push Not at k; exact q ⟨B, hB, k⟩
  have n0 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 z
  let m : F := (A.card : ℝ)⁻¹ • ∑ a ∈ A, d a
  have hm : ∀ B ∈ T, h B m < 1 := fun B hB => by
    obtain ⟨a, ha, hb⟩ := q B hB
    have v : ∀ a, h B (d a) ≤ 1 := fun a => by have := (K.form B hB a).1; rwa [sub_zero] at this
    have : ∑ a ∈ A, h B (d a) < ∑ a ∈ A, (1 : ℝ) := sum_lt_sum (fun a _ => v a) ⟨a, ha, lt_of_le_of_ne (v a) fun k => hb ((K.form B hB a).2.1 (by rw [sub_zero]; exact k))⟩
    show h B ((A.card : ℝ)⁻¹ • ∑ a ∈ A, d a) < 1
    rw [map_smul, map_sum, smul_eq_mul, inv_mul_lt_iff₀ n0, mul_one]; simpa using this
  have lm : α + l m = 0 := by
    show α + l ((A.card : ℝ)⁻¹ • ∑ a ∈ A, d a) = 0
    have : ∑ a ∈ A, (α + l (d a)) = 0 := sum_eq_zero fun a ha => (hA a).1 ha
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
    rw [map_smul, map_sum, smul_eq_mul]; field_simp; linarith
  clear_value m
  refine ne (eq_univ_of_forall fun b => (hA b).2 (le_antisymm ?_ (nn b)))
  -- the point m - ε (d b - m) is in K
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ B ∈ T, h B (m - ε • (d b - m)) ≤ 1 := by
    have fin := Set.toFinite T
    have : ∀ B ∈ T, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), h B (m - ε • (d b - m)) ≤ 1 := fun B hB => by
      have c : Continuous fun ε : ℝ => h B m - ε * h B (d b - m) := by fun_prop
      have := (c.tendsto 0).eventually (gt_mem_nhds (by simpa using hm B hB : h B m - 0 * h B (d b - m) < 1))
      refine (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε => ?_
      rw [map_sub, map_smul, smul_eq_mul]; exact hε.le
    obtain ⟨ε, h1, h2⟩ := (((Filter.eventually_all_finite fin).2 this).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have mem : m - ε • (d b - m) ∈ convexHull ℝ (Set.range d) := (K.hull _).2 fun B hB => by rw [sub_zero]; exact hε B hB
  obtain ⟨w, w0, w1, e⟩ := (hull_iff _).1 mem
  have k : 0 ≤ α + l (m - ε • (d b - m)) := by
    rw [e, map_sum]
    have : α + ∑ a, l (w a • d a) = ∑ a, w a * (α + l (d a)) := by simp only [mul_add, sum_add_distrib, ← sum_mul, w1, one_mul, map_smul, smul_eq_mul]
    rw [this]; exact sum_nonneg fun a _ => mul_nonneg (w0 a) (nn a)
  rw [map_sub, map_smul, map_sub, smul_eq_mul] at k
  have : ε * (α + l (d b)) ≤ 0 := by nlinarith
  nlinarith

end shells

/-! ### The fans of part (3) -/

section old

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)] {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {W : Type} [Fintype W]

/-- the names of the vertices on the two levels -/
def two {V W : Type} (e o : V → W) : Two V → W := Sum.elim e o

/-- the names of the vertices of the frustum over the triangle `B` -/
def Frustum {V W : Type} (e o : V → W) (B : Finset V) : Set W := {w | ∃ a ∈ B, w = e a ∨ w = o a}

/-- **A fan of part (3) of the proof of (∗).** `u` are the generators and `𝒦` is the table of a complete fan. `e j a` are the names of the vertices of the marked polytope `K_j`, which is `c_j + N_j(hull of the d_j a)` in the hyperplane `g_j = 1`;
`o j a` are the names of the vertices of `c_j + (1 + ϱ_j)(K_j - c_j)`. The cone over `K_j` is a cone of the fan and is not divided; the collar between the two polytopes is filled by one frustum over each 2-face of `K_j`; all other cones of full dimension are simplicial. -/
structure CollarFan (e o : ∀ j, V j → W) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) (u : W → E) (c : J → E) (g : J → E →ₗ[ℝ] ℝ) (N : ∀ j, F j →ₗ[ℝ] E) (d : ∀ j, V j → F j) (h : ∀ j, Finset (V j) → F j →ₗ[ℝ] ℝ) (ϱ : J → ℝ) : Prop where
  body : ∀ j, Body3 (d j) 0 (T j) (h j)
  ni : ∀ j, Function.Injective (N j)
  gc : ∀ j, g j (c j) = 1
  ker : ∀ j x, g j x = 0 ↔ ∃ z, N j z = x
  pos : ∀ j, 0 < ϱ j
  fan : PL.M6.Secant.IsFan u 𝒦
  inner : ∀ j a, u (e j a) = c j + N j (d j a)
  outer : ∀ j a, u (o j a) = c j + N j ((1 + ϱ j) • d j a)
  marked : ∀ j, Set.range (e j) ∈ 𝒦
  collar : ∀ j, ∀ B ∈ T j, Frustum (e j) (o j) B ∈ 𝒦
  names : Function.Injective fun x : Σ j, Two (V j) => two (e x.1) (o x.1) x.2
  others : ∀ t ∈ 𝒦, Submodule.span ℝ (u '' t) = ⊤ → (∃ j, t = Set.range (e j)) ∨ (∃ j, ∃ B ∈ T j, t = Frustum (e j) (o j) B) ∨ LinearIndependent ℝ fun i : t => u i

variable {e o : ∀ j, V j → W} {T : ∀ j, Set (Finset (V j))} {𝒦 : Set (Set W)} {u : W → E} {c : J → E} {g : J → E →ₗ[ℝ] ℝ} {N : ∀ j, F j →ₗ[ℝ] E} {d : ∀ j, V j → F j} {h : ∀ j, Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ : J → ℝ}

/-- the cone over `K_j` and the cones over the frusta of its collar -/
def IsCell (e o : ∀ j, V j → W) (T : ∀ j, Set (Finset (V j))) (j : J) (s : Set W) : Prop := s = Set.range (e j) ∨ ∃ B ∈ T j, s = Frustum (e j) (o j) B

/-- the simplicial cones outside the collars: the cones without a vertex of a `K_j` -/
def Others (e : ∀ j, V j → W) (𝒦 : Set (Set W)) : Set (Finset W) := {τ | ∃ t ∈ 𝒦, (τ : Set W) ⊆ t ∧ ∀ j a, e j a ∉ t}

variable (H : CollarFan e o T 𝒦 u c g N d h ϱ)

include H

theorem CollarFan.gn (j : J) (z : F j) : g j (N j z) = 0 := (H.ker j _).2 ⟨z, rfl⟩

theorem CollarFan.cell_mem {j : J} {s : Set W} (hs : IsCell e o T j s) : s ∈ 𝒦 := by
  rcases hs with rfl | ⟨B, hB, rfl⟩
  exacts [H.marked j, H.collar j B hB]

omit H in
theorem cell_names {j : J} {s : Set W} (hs : IsCell e o T j s) {w : W} (hw : w ∈ s) : ∃ i, two (e j) (o j) i = w := by
  rcases hs with rfl | ⟨B, hB, rfl⟩
  · obtain ⟨a, rfl⟩ := hw; exact ⟨inn a, rfl⟩
  · obtain ⟨a, -, rfl | rfl⟩ := hw; exacts [⟨inn a, rfl⟩, ⟨out a, rfl⟩]

theorem CollarFan.two_inj (j : J) : Function.Injective (two (e j) (o j)) := fun a b q => by
  have := H.names (a₁ := ⟨j, a⟩) (a₂ := ⟨j, b⟩) q; simpa using this

theorem CollarFan.ne_name {i j : J} (ij : i ≠ j) (a : Two (V i)) (b : Two (V j)) : two (e i) (o i) a ≠ two (e j) (o j) b := fun q => ij (congrArg Sigma.fst (H.names (a₁ := ⟨i, a⟩) (a₂ := ⟨j, b⟩) q))

/-- the cones of two different collars meet in 0 only. A step. -/
theorem CollarFan.apart {i j : J} (ij : i ≠ j) {s s' : Set W} (hs : IsCell e o T i s) (hs' : IsCell e o T j s') {x : E} (h1 : x ∈ cone u s) (h2 : x ∈ cone u s') : x = 0 := by
  have k := (H.fan.inter s (H.cell_mem hs) s' (H.cell_mem hs')).2
  have z : s ∩ s' = ∅ := Set.eq_empty_of_forall_notMem fun w ⟨a, b⟩ => by
    obtain ⟨i1, rfl⟩ := cell_names hs a
    obtain ⟨i2, q⟩ := cell_names hs' b
    exact H.ne_name ij i1 i2 q.symm
  rw [z] at k
  exact cone_empty (v := u) (by rw [← k]; exact ⟨h1, h2⟩)

/-- A generator of a cone of the fan in another cone is one of its generators. A step. -/
theorem CollarFan.gen_in {s t : Set W} (hs : s ∈ 𝒦) (ht : t ∈ 𝒦) {i : W} (hi : i ∈ s) (h1 : u i ∈ cone u t) : i ∈ t := by
  by_contra q
  have k : u i ∈ cone u ({i} : Set W) ∩ cone u t := ⟨gen_cone rfl, h1⟩
  rw [(H.fan.inter _ (H.fan.ray s hs i hi) t ht).2, Set.singleton_inter_eq_empty.2 q] at k
  exact H.fan.ne i (H.fan.ray s hs i hi) (cone_empty k)

theorem CollarFan.forms : ∀ s ∈ 𝒦, ∀ s' ∈ 𝒦, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ cone u s, 0 ≤ φ x) ∧ cone u s' = {x ∈ cone u s | φ x = 0} := fun s hs s' hs' sub => (H.fan.faces s hs _).2 ⟨s', hs', sub, rfl⟩

/-- a cone of full dimension is not a part of a larger one. A step. -/
theorem CollarFan.top_max {s t : Set W} (hs : s ∈ 𝒦) (ht : t ∈ 𝒦) (sub : t ⊆ s) (sp : Submodule.span ℝ (u '' t) = ⊤) : s = t := by
  obtain ⟨φ, -, h2⟩ := H.forms s hs t ht sub
  have z : φ = 0 := by
    refine LinearMap.ext_on sp ?_
    rintro _ ⟨i, hi, rfl⟩
    have : u i ∈ cone u t := gen_cone hi
    rw [h2] at this; exact this.2
  refine Set.Subset.antisymm (fun i hi => H.gen_in hs ht hi ?_) sub
  rw [h2]; exact ⟨gen_cone hi, by rw [z]; rfl⟩

/-- the points of the cone over `K_j` -/
theorem CollarFan.hull_con {A : Type} [Fintype A] {v : A → E} {j : J} {n : V j → A} (hn : ∀ a, v (n a) = c j + N j (d j a)) {x : E} (hx : x ∈ cone v (Set.range n)) : x ∈ Con (c j) (N j) (convexHull ℝ (Set.range (d j))) := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
  have key : ∀ i ∈ supp w, ∃ z ∈ convexHull ℝ (Set.range (d j)), v i = c j + N j z := fun i hi => by
    obtain ⟨a, rfl⟩ := w1 i hi; exact ⟨_, subset_convexHull ℝ _ ⟨a, rfl⟩, hn a⟩
  obtain ⟨z0, hz0⟩ : (convexHull ℝ (Set.range (d j))).Nonempty := ⟨0, ((H.body j).hull 0).2 fun B _ => by simp⟩
  choose! z hz ez using key
  rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => w0 i).eq_or_lt with q | q
  · left; rw [all_zero w0 q.symm]; simp
  · refine .inr ⟨_, q, ∑ i, ((∑ i, w i)⁻¹ * w i) • (if i ∈ supp w then z i else z0), (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_pos.2 q).le (w0 i)) (by rw [← mul_sum, inv_mul_cancel₀ q.ne']) fun i _ => by split_ifs with k; exacts [hz i k, hz0], ?_⟩
    simp only [mul_smul, ← smul_sum]
    rw [map_smul, smul_add, smul_smul, mul_inv_cancel₀ q.ne', one_smul, ← sum_chart]
    refine sum_congr rfl fun i _ => ?_
    by_cases k : i ∈ supp w
    · rw [ite_eq_left k, ez i k]
    · rw [show w i = 0 by by_contra l; exact k (mem_supp.2 l), zero_smul, zero_smul]

theorem CollarFan.con_hull {A : Type} [Fintype A] {v : A → E} {j : J} {n : V j → A} (hn : ∀ a, v (n a) = c j + N j (d j a)) {x : E} (hx : x ∈ Con (c j) (N j) (convexHull ℝ (Set.range (d j)))) : x ∈ cone v (Set.range n) := by
  have ad : ∀ {ι : Type} (s : Finset ι) (f : ι → E), (∀ i ∈ s, f i ∈ cone v (Set.range n)) → ∑ i ∈ s, f i ∈ cone v (Set.range n) := fun {ι} s f hf => by
    choose! w w0 w1 w2 using hf
    refine ⟨fun k => ∑ i ∈ s, w i k, fun k => sum_nonneg fun i hi => w0 i hi k, fun k hk => sum_eq_zero fun i hi => w1 i hi k hk, ?_⟩
    simp only [sum_smul]; rw [sum_comm]; exact sum_congr rfl fun i hi => w2 i hi
  rcases hx with rfl | ⟨t, t0, z, hz, rfl⟩
  · exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  · obtain ⟨l, l0, l1, rfl⟩ := (hull_iff _).1 hz
    have : t • (c j + N j (∑ a, l a • d j a)) = ∑ a, (t * l a) • v (n a) := by
      simp only [hn, mul_smul, ← smul_sum]; rw [sum_chart, l1, one_smul]
    rw [this]
    refine ad _ _ fun a _ => ?_
    obtain ⟨w, w0, w1, e⟩ := gen_cone (v := v) (Set.mem_range_self (f := n) a)
    exact ⟨fun k => t * l a * w k, fun k => mul_nonneg (mul_nonneg t0.le (l0 a)) (w0 k), fun k hk => by show t * l a * w k = 0; rw [w1 k hk, mul_zero], by rw [e, smul_sum]; exact sum_congr rfl fun k _ => by rw [smul_smul]⟩

/-- the points of the collar are in the frusta. A step. -/
theorem CollarFan.shell_cell [∀ j, LinearOrder (Two (V j))] {j : J} {x : E} (hx : x ∈ Con (c j) (N j) (Shell (d j) 0 (T j) 0 (ϱ j))) : ∃ s, IsCell e o T j s ∧ x ∈ cone u s := by
  rcases hx with rfl | ⟨t, t0, z, hz, rfl⟩
  · exact ⟨_, .inl rfl, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  · obtain ⟨w, hw, rfl⟩ := ((frusta_division (H.body j) (by norm_num) (H.pos j)).fill z).1 hz
    obtain ⟨B, hB, k⟩ := hw.tab.1
    refine ⟨_, .inr ⟨B, hB, rfl⟩, ?_⟩
    have p : ∀ i, u (two (e j) (o j) i) = c j + N j (level (d j) 0 0 (ϱ j) i) := by
      rintro (a | a)
      · show u (e j a) = c j + N j (0 + (1 + 0) • (d j a - 0)); rw [H.inner]; simp
      · show u (o j a) = c j + N j (0 + (1 + ϱ j) • (d j a - 0)); rw [H.outer]; simp
    have e : t • (c j + N j (∑ i, w i • level (d j) 0 0 (ϱ j) i)) = ∑ q, Function.extend (two (e j) (o j)) (fun i => t * w i) 0 q • u q := by
      rw [ext_sum (H.two_inj j)]; simp only [p, mul_smul, ← smul_sum]; rw [sum_chart, hw.one, one_smul]
    rw [e]
    refine mem_cone_of (ext_nn (H.two_inj j) fun i => mul_nonneg t0.le (hw.nn i)) fun q hq => ?_
    rw [ext_supp (H.two_inj j), supp_smul t0.ne', mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    rcases two_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨a, k (mem_under.2 (.inl hi)), .inl rfl⟩
    · exact ⟨a, k (mem_under.2 (.inr hi)), .inr rfl⟩

/-- `K_j` and its collar together. A step. -/
theorem CollarFan.near_cell [∀ j, LinearOrder (Two (V j))] {j : J} {t : ℝ} (t0 : 0 < t) {z : F j} (hz : ∀ B ∈ T j, h j B z ≤ 1 + ϱ j) : ∃ s, IsCell e o T j s ∧ t • (c j + N j z) ∈ cone u s := by
  obtain ⟨ζ, z0, z1, -, z3, rfl⟩ := shell_of (H.body j) hz
  by_cases q : 1 + 0 ≤ ∑ a, ζ a
  · exact H.shell_cell (.inr ⟨t, t0, _, ⟨ζ, z0, z1, q, z3, rfl⟩, rfl⟩)
  · refine ⟨_, .inl rfl, H.con_hull (H.inner j) (.inr ⟨t, t0, _, ((H.body j).hull _).2 fun B hB => ?_, rfl⟩)⟩
    rw [add_sub_cancel_left]; exact (h_le (H.body j) hB z0).trans (by linarith)

/-- **The other cones of full dimension have no vertex of a `K_j`.** Hand proof: let the cone t have the vertex p of K_j, and let q be the sum of its generators. The point p + εq is an inner point of t, and for small ε it is in the interior of the cone over the collar and K_j, so in one of their cells s. Then t ⊆ s, and t = s, because t has full dimension. -/
theorem CollarFan.clean [∀ j, LinearOrder (Two (V j))] {t : Set W} (ht : t ∈ 𝒦) (sp : Submodule.span ℝ (u '' t) = ⊤) (no : ∀ j, ¬ IsCell e o T j t) (j : J) (a : V j) : e j a ∉ t := fun ha => by
  let q : E := ∑ i, (if i ∈ t then (1 : ℝ) else 0) • u i
  obtain ⟨z, hz⟩ := (H.ker j (q - g j q • c j)).1 (by rw [map_sub, map_smul, H.gc]; simp)
  have hq : q = g j q • c j + N j z := by rw [hz]; abel
  set M := ∑ B : Finset (V j), |h j B z| + (1 + ϱ j) * |g j q| + 1 with hM
  have r0 := H.pos j
  have s0 : 0 ≤ ∑ B : Finset (V j), |h j B z| := sum_nonneg fun _ _ => abs_nonneg _
  have M0 : 0 < M := by positivity
  set ε := min (ϱ j) (1 / 2) / M with hε
  have ε0 : 0 < ε := div_pos (lt_min r0 (by norm_num)) M0
  have εM : ε * M = min (ϱ j) (1 / 2) := div_mul_cancel₀ _ M0.ne'
  have e1 : ε * M ≤ ϱ j := by rw [εM]; exact min_le_left _ _
  have e2 : ε * M ≤ 1 / 2 := by rw [εM]; exact min_le_right _ _
  have gM : |g j q| ≤ M := by nlinarith [abs_nonneg (g j q)]
  have tp : 0 < 1 + ε * g j q := by nlinarith [neg_abs_le (g j q), mul_le_mul_of_nonneg_left gM ε0.le]
  have x1 : u (e j a) + ε • q = (1 + ε * g j q) • (c j + N j ((1 + ε * g j q)⁻¹ • (d j a + ε • z))) := by
    rw [map_smul, smul_add, smul_smul, mul_inv_cancel₀ tp.ne', one_smul, H.inner]
    conv_lhs => rw [hq]
    rw [map_add, map_smul, smul_add, smul_smul, add_smul, one_smul]; abel
  obtain ⟨s, hs, hx⟩ := H.near_cell tp (z := (1 + ε * g j q)⁻¹ • (d j a + ε • z)) fun B hB => by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ tp, map_add, map_smul, smul_eq_mul]
    have k1 := ((H.body j).form B hB a).1; rw [sub_zero] at k1
    have k2 := single_le_sum (fun B _ => abs_nonneg (h j B z)) (mem_univ B)
    have k3 := le_abs_self (h j B z); have k4 := neg_abs_le (g j q)
    have k5 : ε * (h j B z - (1 + ϱ j) * g j q) ≤ ε * M := mul_le_mul_of_nonneg_left (by nlinarith) ε0.le
    nlinarith
  rw [← x1] at hx
  have ts : t ⊆ s := by
    refine inner_sub H.fan.ray H.fan.ne H.forms H.fan.inter ht (H.cell_mem hs) (w := fun i => (if i = e j a then 1 else 0) + ε * if i ∈ t then 1 else 0) (fun i => by split_ifs <;> positivity) (fun i => ?_) ?_
    · by_cases k : i ∈ t
      · simp only [k, ite_true, true_iff]; split_ifs <;> positivity
      · have : i ≠ e j a := fun l => k (l ▸ ha)
        simp [k, this]
    · have : ∑ i, ((if i = e j a then (1 : ℝ) else 0) + ε * if i ∈ t then 1 else 0) • u i = u (e j a) + ε • q := by
        simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]; simp [q]
      rw [this]; exact hx
  exact no j (H.top_max (H.cell_mem hs) ht ts sp ▸ hs)

/-- the generators of a cone without vertices of the `K_j` are independent. A step. -/
theorem CollarFan.other_li {t : Set W} (ht : t ∈ 𝒦) (no : ∀ j a, e j a ∉ t) {b : W → ℝ} (hb : ∀ i ∈ supp b, i ∈ t) (s : ∑ i, b i • u i = 0) : b = fun _ => 0 := by
  obtain ⟨t', ht', sub, sp⟩ := H.fan.top t ht
  have z : ∀ i, i ∉ t → b i = 0 := fun i hi => by by_contra q; exact hi (hb i (mem_supp.2 q))
  rcases H.others t' ht' sp with ⟨j, rfl⟩ | ⟨j, B, hB, rfl⟩ | li
  · funext i; exact z i fun hi => by obtain ⟨a, rfl⟩ := sub hi; exact no j a hi
  · have oi : Function.Injective (o j) := fun a a' q => out_inj.1 (H.two_inj j (a₁ := out a) (a₂ := out a') q)
    have zo : ∀ i, (∀ a ∈ B, o j a ≠ i) → b i = 0 := fun i hi => z i fun k => by
      obtain ⟨a, ha, rfl | rfl⟩ := sub k
      exacts [no j a k, hi a ha rfl]
    have s' : ∑ a, b (o j a) • (c j + N j ((1 + ϱ j) • d j a)) = 0 := by
      rw [← s]
      refine Fintype.sum_of_injective (o j) oi _ _ (fun i hi => ?_) fun a => by rw [H.outer]
      rw [zo i fun a _ q => hi ⟨a, q⟩, zero_smul]
    rw [sum_chart] at s'
    have t0 : ∑ a, b (o j a) = 0 := by have := congrArg (g j) s'; rw [map_add, map_smul, H.gc, H.gn] at this; simpa using this
    rw [t0, zero_smul, zero_add] at s'
    have s' := H.ni j (s'.trans (map_zero _).symm)
    have r1 : (1 + ϱ j) ≠ 0 := by have := H.pos j; positivity
    have s2 : ∑ a, b (o j a) • d j a = 0 := by
      simp only [smul_comm _ (1 + ϱ j), ← smul_sum] at s'; exact (smul_eq_zero.1 s').resolve_left r1
    have o0 : ∀ a, a ∉ B → b (o j a) = 0 := fun a ha => zo _ fun a' ha' q => ha (oi q ▸ ha')
    have k := affineIndependent_iff.1 ((H.body j).tri B hB) univ (fun a => b (o j a)) (by rw [sum_coe_sort B fun a => b (o j a), sum_subset (subset_univ B) fun a _ ha => o0 a ha, t0])
      (by rw [sum_coe_sort B fun a => b (o j a) • d j a, sum_subset (subset_univ B) fun a _ ha => by rw [o0 a ha, zero_smul], s2])
    funext i
    by_cases hi : ∃ a ∈ B, o j a = i
    · obtain ⟨a, ha, rfl⟩ := hi; exact k ⟨a, ha⟩ (mem_univ _)
    · push Not at hi; exact zo i hi
  · have k := Fintype.linearIndependent_iff.1 li (fun i => b i) (by
      rw [← s]
      exact Fintype.sum_of_injective (Subtype.val : t' → W) Subtype.val_injective _ _ (fun i hi => by rw [z i fun q => hi ⟨⟨i, sub q⟩, rfl⟩, zero_smul]) fun _ => rfl)
    funext i
    by_cases hi : i ∈ t
    · exact k ⟨i, sub hi⟩
    · exact z i hi

/-- the cones outside the collars are divided by themselves. A step. -/
theorem CollarFan.old_div [Nonempty J] : CDiv u (Others e 𝒦) {x | ∃ w, Cw (Others e 𝒦) w ∧ x = ∑ i, w i • u i} := by
  refine ⟨?_, fun A ⟨t, ht, a, b⟩ B hB => ⟨t, ht, (coe_subset.2 hB).trans a, b⟩, fun w w' ⟨w0, t, ht, a, b⟩ ⟨w0', t', ht', a', b'⟩ q => ?_, fun x => Iff.rfl⟩
  · obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨B, hB⟩ := (H.body j).ne
    obtain ⟨a1, -, a2, -, ne⟩ := one_lt_card.1 (by rw [(H.body j).three B hB]; norm_num : 1 < B.card)
    refine ⟨_, (H.fan.inter _ (H.fan.ray _ (H.marked j) _ ⟨a1, rfl⟩) _ (H.fan.ray _ (H.marked j) _ ⟨a2, rfl⟩)).1, by simp, fun k a ⟨h1, h2⟩ => ne ?_⟩
    exact inn_inj.1 (H.two_inj j (a₁ := inn a1) (a₂ := inn a2) (h1.symm.trans h2))
  · have m : ∑ i, w i • u i ∈ cone u (t ∩ t') := by
      rw [← (H.fan.inter t ht t' ht').2]; exact ⟨mem_cone_of w0 fun i hi => a hi, by rw [q]; exact mem_cone_of w0' fun i hi => a' hi⟩
    obtain ⟨c, -, c1, k⟩ := cone_supp m
    have diff : ∀ {w : W → ℝ} {t : Set W}, t ∈ 𝒦 → (∀ j a, e j a ∉ t) → (∀ i ∈ supp w, i ∈ t) → (∀ i ∈ supp c, i ∈ t) → ∑ i, w i • u i = ∑ i, c i • u i → w = c := fun {w t} ht no h1 h2 q => by
      have := H.other_li ht no (b := fun i => w i - c i) (fun i hi => by
        by_contra l
        exact mem_supp.1 hi (by rw [show w i = 0 by by_contra q; exact l (h1 i (mem_supp.2 q)), show c i = 0 by by_contra q; exact l (h2 i (mem_supp.2 q)), sub_zero])) (by simp only [sub_smul, sum_sub_distrib]; rw [q, sub_self])
      funext i; exact sub_eq_zero.1 (congrFun this i)
    rw [diff ht b (fun i hi => a hi) (fun i hi => (c1 i hi).1) k, diff ht' b' (fun i hi => a' hi) (fun i hi => (c1 i hi).2) (q ▸ k)]

/-- **A cone outside the collars meets a collar only in the outer boundary**: the coefficients are on the outer names of one face. A step. -/
theorem CollarFan.old_cell {w : W → ℝ} (hw : Cw (Others e 𝒦) w) {j : J} {s : Set W} (hs : IsCell e o T j s) (hx : ∑ i, w i • u i ∈ cone u s) :
    ∃ β : V j → ℝ, (∀ a, 0 ≤ β a) ∧ supp β ∈ faces (T j) ∧ w = Function.extend (o j) β 0 ∧ ∑ i, w i • u i ∈ Con (c j) (N j) (Shell (d j) 0 (T j) (ϱ j) (ϱ j)) := by
  obtain ⟨w0, t, ht, a, b⟩ := hw
  have oi : Function.Injective (o j) := fun a a' q => out_inj.1 (H.two_inj j (a₁ := out a) (a₂ := out a') q)
  have m : ∑ i, w i • u i ∈ cone u (t ∩ s) := by rw [← (H.fan.inter t ht s (H.cell_mem hs)).2]; exact ⟨mem_cone_of w0 fun i hi => a hi, hx⟩
  obtain ⟨c', c0, c1, k⟩ := cone_supp m
  have wc : w = c' := by
    have := H.other_li ht b (b := fun i => w i - c' i) (fun i hi => by
      by_contra l
      exact mem_supp.1 hi (by rw [show w i = 0 by by_contra q; exact l (a (mem_supp.2 q)), show c' i = 0 by by_contra q; exact l (c1 i (mem_supp.2 q)).1, sub_zero])) (by simp only [sub_smul, sum_sub_distrib]; rw [k, sub_self])
    funext i; exact sub_eq_zero.1 (congrFun this i)
  have on : ∃ B ∈ T j, ∀ i ∈ supp w, ∃ a ∈ B, o j a = i := by
    rcases hs with rfl | ⟨B, hB, rfl⟩
    · obtain ⟨B, hB⟩ := (H.body j).ne
      refine ⟨B, hB, fun i hi => ?_⟩
      rw [wc] at hi; obtain ⟨h1, a, rfl⟩ := c1 i hi; exact absurd h1 (b j a)
    · refine ⟨B, hB, fun i hi => ?_⟩
      rw [wc] at hi; obtain ⟨h1, a, ha, rfl | rfl⟩ := c1 i hi
      exacts [absurd h1 (b j a), ⟨a, ha, rfl⟩]
  obtain ⟨B, hB, on⟩ := on
  have ew : w = Function.extend (o j) (fun a => w (o j a)) 0 := by
    funext i
    by_cases q : ∃ a, o j a = i
    · obtain ⟨a, rfl⟩ := q; rw [oi.extend_apply]
    · rw [Function.extend_apply' _ _ _ q]; by_contra l
      obtain ⟨a, -, r⟩ := on i (mem_supp.2 l); exact q ⟨a, r⟩
  have sB : supp (fun a => w (o j a)) ⊆ B := fun a ha => by
    obtain ⟨a', h1, h2⟩ := on _ (mem_supp.2 ((mem_supp (f := fun a => w (o j a))).1 ha)); exact oi h2 ▸ h1
  refine ⟨fun a => w (o j a), fun a => w0 _, ⟨B, hB, sB⟩, ew, ?_⟩
  have e1 : ∑ i, w i • u i = ∑ a, w (o j a) • (c j + N j ((1 + ϱ j) • d j a)) := by
    conv_lhs => rw [ew]
    rw [ext_sum oi]; simp only [H.outer]
  rw [e1, sum_chart]
  rcases (Finset.sum_nonneg fun a (_ : a ∈ univ) => w0 (o j a)).eq_or_lt with q | q
  · have := all_zero (fun a => w0 (o j a)) q.symm
    left; rw [← q]; simp [show ∀ a, w (o j a) = 0 from fun a => congrFun this a]
  · have r1 : 0 < 1 + ϱ j := by have := H.pos j; positivity
    refine .inr ⟨_, q, _, ⟨fun a => ((1 + ϱ j) * (∑ a, w (o j a))⁻¹) * w (o j a), fun a => mul_nonneg (by positivity) (w0 _), ?_, ?_, ?_, rfl⟩, ?_⟩
    · rw [supp_smul (mul_pos r1 (inv_pos.2 q)).ne']; exact ⟨B, hB, sB⟩
    · rw [← mul_sum, mul_assoc, inv_mul_cancel₀ q.ne', mul_one]
    · rw [← mul_sum, mul_assoc, inv_mul_cancel₀ q.ne', mul_one]
    · rw [phi_eq, smul_add, ← map_smul, smul_sum]; congr 2
      refine sum_congr rfl fun a _ => ?_
      rw [smul_smul, smul_smul]; congr 1; field_simp

end old

end MarkedFacets.Remarks.Collar
