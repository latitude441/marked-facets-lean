/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.EdgewiseDivision

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, "Collars": the outer frusta, and the rule for the whole collar

PRINTED (Section 10, "Collars"): "Let a cell C_j of our fans be the cone over a 3-polytope K that has triangles as 2-faces and an inner point c. Let the cells that meet K in a 2-face fill the homothetic collar between K and c+(1+ϱ)(K-c), ϱ(y)>0, with one frustum over each 2-face. We want to subdivide finely without dividing K. Let ϱ₀>0 be a constant smaller than all ϱ(y), and cut the collar at 1+ϱ₀. Divide the outer frusta into simplices by the order of the names, and take the edgewise subdivision outside the thin collar. In the thin collar do not divide K; divide the side e×[1,1+ϱ₀] over each edge e, with its top edge already divided, from the first vertex of e, and then divide each thin frustum from the mean of its vertices. This is one constant rule."

HAND PROOF. A point of the collar is c + Σ z_a (p_a - c) for exactly one list z ≥ 0 with support in a face of K, and 1 ≤ Σz ≤ 1+ϱ (`phi_surj`, `phi_inj`, `collar_shell`).
(1) The outer frusta (`frusta_division`). The names are a (on the level 1+ϱ₀) and a' (on the level 1+ϱ). The side over an edge {a,b} is the quadrilateral a, b, a', b'. To divide it from its first vertex gives the diagonal {a, b'} if the first of the four names is a or b', and else {b, a'}. This is a linear order ≺ of the vertices of K: a ≺ b if the diagonal is {a, b'} (`pull_order`: first the vertices with a before a', in the order of a, then the others, in the inverse order of a'). A set of names is a simplex if it is over one face and if a ≼ b for all a, b' in it. Let z be given, Σz = (1+ϱ₀)(1-λ) + (1+ϱ)λ, T = (1+ϱ₀)(1-λ). The part α of z on the lower level has the sum T; in a simplex it fills the coordinates z_a in the order ≺ until the sum T is reached, so the partial sums of α are min(T, partial sums of z) (`stair_cum`). So α and z - α are determined, and they exist.
(2) The edgewise subdivision of this division is a division of the same set (`edgewise_division`).
(3) Its simplices on the level 1+ϱ₀ are a division of the outer boundary of the thin collar that meets the hypotheses `Outer` of the rule for the thin collar (`outer_of_edge`): at this level the total weight on the upper names is 0. So by `collar_rule` the thin collar is divided.
(4) The two parts meet in the level 1+ϱ₀, and there each point has a list of weights that is in both tables. So they are one division (`Division.glue`).

FIDELITY. `Body3 p c T h` (file `CollarRule`) are the standard facts on K: vertices p, 2-faces T, all triangles, inner point c, the form h_B with the value 1 on the plane of B for the origin c. "The order of the names" is ANY linear order on the names a, a' (instance on `Two V`); it is used for the frusta and for the edgewise subdivision. The order of the vertices of K for "the first vertex of e" in the thin collar is any linear order of V; the text has one order for all names, which is a special case. `Stair F` is the table of the frusta, `First a b` says that the side over {a,b} is divided by the diagonal {a, b'} because a or b' is its first vertex. r ≥ 1 is the number of parts of each edge. `Whole F r` is the table of the whole collar: names are the vertices of K, the lists (vertices of the edgewise subdivision; those on the level 1+ϱ₀ are the outer vertices of the thin collar), and one mean for each triangle. No position occurs in it (no p, c, ϱ₀, ϱ), so for a family over S with one list of faces it is one constant table: "This is one constant rule." `whole_collar_rule`: (i) for each position with 0 < ϱ₀ < ϱ this table is a division of exactly the collar, the points x of c+(1+ϱ)(K-c) with h_B(x-c) ≥ 1 for some 2-face B; (ii) K is not divided. `whole_over`: each simplex lies in the frustum over one face of K, so the frusta are subdivided. `whole_collar_complex`: the simplices have affinely independent vertices and meet in common faces. On the outer boundary 1+ϱ the division is the edgewise subdivision of the triangles (`edge_face`). For the last printed sentence see the file `SmallCones`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `whole_collar_rule` SAME: the whole rule, with one constant table. `frusta_division` SAME: the outer frusta are divided by the order of the names; that the table `Stair` is the rule "pull the first vertex" was compared by reading and is no theorem. `outer_of_edge` SAME: the outer boundary of the thin collar is divided.
* `whole_over` and `whole_collar_complex` WEAKER: parts of `whole_collar_rule`. `pull_order` is no printed statement.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Divisions: more names, and gluing -/

section push

variable {E : Type} [AddCommGroup E] [Module ℝ E] {N N' : Type} [Fintype N] [Fintype N'] {j : N → N'}

theorem ext_sum (hj : Function.Injective j) (w : N → ℝ) (f : N' → E) : ∑ q, Function.extend j w 0 q • f q = ∑ i, w i • f (j i) :=
  (Fintype.sum_of_injective j hj _ _ (fun q hq => by rw [Function.extend_apply' _ _ _ (by simpa using hq)]; simp) fun i => by rw [hj.extend_apply]).symm

theorem ext_one (hj : Function.Injective j) (w : N → ℝ) : ∑ q, Function.extend j w 0 q = ∑ i, w i :=
  (Fintype.sum_of_injective j hj _ _ (fun q hq => by rw [Function.extend_apply' _ _ _ (by simpa using hq)]; simp) fun i => by rw [hj.extend_apply]).symm

theorem ext_supp (hj : Function.Injective j) (w : N → ℝ) : supp (Function.extend j w 0) = (supp w).image j := by
  ext q
  rw [mem_supp, mem_image]
  by_cases h : ∃ i, j i = q
  · obtain ⟨i, rfl⟩ := h
    rw [hj.extend_apply]
    exact ⟨fun k => ⟨i, mem_supp.2 k, rfl⟩, fun ⟨i', k, e⟩ => by rw [← hj e]; exact mem_supp.1 k⟩
  · rw [Function.extend_apply' _ _ _ h]
    exact ⟨fun k => absurd rfl k, fun ⟨i, _, e⟩ => absurd ⟨i, e⟩ h⟩

theorem ext_nn (hj : Function.Injective j) {w : N → ℝ} (h : ∀ i, 0 ≤ w i) (q : N') : 0 ≤ Function.extend j w 0 q := by
  by_cases k : ∃ i, j i = q
  · obtain ⟨i, rfl⟩ := k; rw [hj.extend_apply]; exact h i
  · rw [Function.extend_apply' _ _ _ k]; exact le_rfl

/-- the table with the new names -/
def Rename (j : N → N') (𝒯 : Set (Finset N)) : Set (Finset N') := {σ | ∃ τ ∈ 𝒯, σ = τ.image j}

theorem rename_mem {𝒯 : Set (Finset N)} {σ : Finset N'} (h : σ ∈ Rename j 𝒯) : ∃ τ ∈ 𝒯, ∀ q, q ∈ σ ↔ ∃ i ∈ τ, j i = q := by
  obtain ⟨τ, hτ, rfl⟩ := h; exact ⟨τ, hτ, fun q => mem_image⟩

theorem rename_of {𝒯 : Set (Finset N)} {σ : Finset N'} {τ : Finset N} (h : τ ∈ 𝒯) (e : ∀ q, q ∈ σ ↔ ∃ i ∈ τ, j i = q) : σ ∈ Rename j 𝒯 := ⟨τ, h, by ext q; rw [e, mem_image]⟩

theorem ext_supp_mem (hj : Function.Injective j) (w : N → ℝ) (q : N') : q ∈ supp (Function.extend j w 0) ↔ ∃ i ∈ supp w, j i = q := by rw [ext_supp hj, mem_image]

theorem Wt.push (hj : Function.Injective j) {𝒯 : Set (Finset N)} {w : N → ℝ} (h : Wt 𝒯 w) : Wt (Rename j 𝒯) (Function.extend j w 0) :=
  ⟨ext_nn hj h.nn, by rw [ext_one hj, h.one], _, h.tab, ext_supp hj w⟩

theorem Wt.pull (hj : Function.Injective j) {𝒯 : Set (Finset N)} {w' : N' → ℝ} (h : Wt (Rename j 𝒯) w') : ∃ w, Wt 𝒯 w ∧ w' = Function.extend j w 0 := by
  obtain ⟨τ, hτ, e⟩ := h.tab
  have ee : w' = Function.extend j (fun i => w' (j i)) 0 := by
    funext q
    by_cases k : ∃ i, j i = q
    · obtain ⟨i, rfl⟩ := k; rw [hj.extend_apply]
    · rw [Function.extend_apply' _ _ _ k]
      by_contra z
      have : q ∈ supp w' := mem_supp.2 z
      rw [e] at this; obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact k ⟨i, hi⟩
  refine ⟨fun i => w' (j i), ⟨fun i => h.nn _, by rw [← ext_one hj, ← ee, h.one], ?_⟩, ee⟩
  have : supp (fun i => w' (j i)) = τ := by
    ext i
    rw [mem_supp, ← mem_supp (f := w'), e, mem_image]
    exact ⟨fun ⟨i', k, q⟩ => hj q ▸ k, fun k => ⟨i, k, rfl⟩⟩
  rw [this]; exact hτ

theorem Division.rename (hj : Function.Injective j) {P : N → E} {P' : N' → E} (hP : ∀ i, P' (j i) = P i) {𝒯 : Set (Finset N)} {X : Set E} (D : Division P 𝒯 X) : Division P' (Rename j 𝒯) X := by
  refine ⟨?_, fun w w' h h' e => ?_, fun x => ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩ B hB
    obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 hB
    exact ⟨s, D.down τ hτ s hs, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := h.pull hj
    obtain ⟨v', hv', rfl⟩ := h'.pull hj
    rw [ext_sum hj, ext_sum hj] at e; simp only [hP] at e
    rw [D.inj v v' hv hv' e]
  · rw [D.fill]
    constructor
    · rintro ⟨w, h, rfl⟩
      exact ⟨_, h.push hj, by rw [ext_sum hj]; simp only [hP]⟩
    · rintro ⟨w', h, rfl⟩
      obtain ⟨v, hv, rfl⟩ := h.pull hj
      exact ⟨v, hv, by rw [ext_sum hj]; simp only [hP]⟩

/-- Two divisions with the same names are one division if each common point has a list of weights in both tables. -/
theorem Division.glue {P : N → E} {𝒯 𝒯' : Set (Finset N)} {X X' : Set E} (D : Division P 𝒯 X) (D' : Division P 𝒯' X') (h : ∀ x ∈ X ∩ X', ∃ w, Wt 𝒯 w ∧ Wt 𝒯' w ∧ x = ∑ i, w i • P i) :
    Division P (𝒯 ∪ 𝒯') (X ∪ X') := by
  have cross : ∀ w w', Wt 𝒯 w → Wt 𝒯' w' → ∑ i, w i • P i = ∑ i, w' i • P i → w = w' := fun w w' hw hw' e => by
    obtain ⟨v, v1, v2, ev⟩ := h (∑ i, w i • P i) ⟨(D.fill _).2 ⟨w, hw, rfl⟩, (D'.fill _).2 ⟨w', hw', e⟩⟩
    rw [D.inj w v hw v1 ev, D'.inj w' v hw' v2 (e.symm.trans ev)]
  refine ⟨?_, ?_, ?_⟩
  · rintro A (hA | hA) B hB
    exacts [.inl (D.down A hA B hB), .inr (D'.down A hA B hB)]
  · rintro w w' ⟨a, b, c | c⟩ ⟨a', b', c' | c'⟩ e
    exacts [D.inj w w' ⟨a, b, c⟩ ⟨a', b', c'⟩ e, cross w w' ⟨a, b, c⟩ ⟨a', b', c'⟩ e, (cross w' w ⟨a', b', c'⟩ ⟨a, b, c⟩ e.symm).symm, D'.inj w w' ⟨a, b, c⟩ ⟨a', b', c'⟩ e]
  · intro x
    constructor
    · rintro (k | k)
      · obtain ⟨w, hw, e⟩ := (D.fill x).1 k; exact ⟨w, ⟨hw.nn, hw.one, .inl hw.tab⟩, e⟩
      · obtain ⟨w, hw, e⟩ := (D'.fill x).1 k; exact ⟨w, ⟨hw.nn, hw.one, .inr hw.tab⟩, e⟩
    · rintro ⟨w, ⟨a, b, c | c⟩, e⟩
      exacts [.inl ((D.fill x).2 ⟨w, ⟨a, b, c⟩, e⟩), .inr ((D'.fill x).2 ⟨w, ⟨a, b, c⟩, e⟩)]

end push

/-! ### The coordinates of a frustum -/

section stair

variable {V : Type} [Fintype V] [LinearOrder V]

/-- in a simplex the lower part has the partial sums `min(T, partial sums of z)` -/
theorem stair_cum {α β : V → ℝ} (a0 : ∀ v, 0 ≤ α v) (b0 : ∀ v, 0 ≤ β v) (o : ∀ a b, α a ≠ 0 → β b ≠ 0 → a ≤ b) (a : V) : cum α a = min (∑ v, α v) (cum (fun v => α v + β v) a) := by
  have s : cum (fun v => α v + β v) a = cum α a + cum β a := Finset.sum_add_distrib
  have n : 0 ≤ cum β a := Finset.sum_nonneg fun v _ => b0 v
  by_cases k : ∃ b ≤ a, β b ≠ 0
  · obtain ⟨b, ba, hb⟩ := k
    have : cum α a = ∑ v, α v := Finset.sum_subset (subset_univ _) fun v _ hv => by
      by_contra q
      exact hv (mem_filter.2 ⟨mem_univ v, (o v b q hb).trans ba⟩)
    rw [min_eq_left (by rw [s, ← this]; linarith), this]
  · push Not at k
    have z : cum β a = 0 := Finset.sum_eq_zero fun v hv => k v (mem_filter.1 hv).2
    rw [min_eq_right, s, z, add_zero]
    rw [s, z, add_zero]; exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => a0 v

theorem stair_unique {α β α' β' : V → ℝ} (a0 : ∀ v, 0 ≤ α v) (b0 : ∀ v, 0 ≤ β v) (a0' : ∀ v, 0 ≤ α' v) (b0' : ∀ v, 0 ≤ β' v) (o : ∀ a b, α a ≠ 0 → β b ≠ 0 → a ≤ b) (o' : ∀ a b, α' a ≠ 0 → β' b ≠ 0 → a ≤ b)
    (e : ∀ v, α v + β v = α' v + β' v) (t : ∑ v, α v = ∑ v, α' v) : α = α' ∧ β = β' := by
  have : α = α' := cum_inj fun a => by
    rw [stair_cum a0 b0 o, stair_cum a0' b0' o', t, show (fun v => α v + β v) = fun v => α' v + β' v from funext e]
  subst this
  exact ⟨rfl, funext fun v => add_left_cancel (e v)⟩

theorem stair_exists {z : V → ℝ} (z0 : ∀ v, 0 ≤ z v) {T : ℝ} (T0 : 0 ≤ T) (T1 : T ≤ ∑ v, z v) :
    ∃ α β : V → ℝ, (∀ v, 0 ≤ α v) ∧ (∀ v, 0 ≤ β v) ∧ (∀ v, α v + β v = z v) ∧ ∑ v, α v = T ∧ ∀ a b, α a ≠ 0 → β b ≠ 0 → a ≤ b := by
  have c : ∀ v, cum z v = cumlt z v + z v := cum_eq z
  refine ⟨fun v => min T (cum z v) - min T (cumlt z v), fun v => z v - (min T (cum z v) - min T (cumlt z v)), fun v => ?_, fun v => ?_, fun v => by ring, ?_, fun a b ha hb => ?_⟩
  · have := z0 v
    rw [sub_nonneg]; exact min_le_min_left _ (by rw [c]; linarith)
  · have := z0 v
    have := c v
    rcases min_cases T (cum z v) with ⟨k, l⟩ | ⟨k, l⟩ <;> rcases min_cases T (cumlt z v) with ⟨k', l'⟩ | ⟨k', l'⟩ <;> simp only [k, k'] <;> linarith
  · rw [telescope_all (fun s => min T s) z, min_eq_left T1, min_eq_right T0, sub_zero]
  · by_contra k; push Not at k
    have l : cum z b ≤ cumlt z a := Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2.trans_lt k⟩) fun v _ _ => z0 v
    have h1 : cumlt z a < T := by
      by_contra q; push Not at q
      exact ha (by dsimp only; rw [min_eq_left q, min_eq_left (q.trans (by rw [c]; linarith [z0 a])), sub_self])
    have h2 : T < cum z b := by
      by_contra q; push Not at q
      exact hb (by dsimp only; rw [min_eq_right q, min_eq_right ((show cumlt z b ≤ cum z b by rw [c]; linarith [z0 b]).trans q), c]; ring)
    linarith

end stair

/-! ### The names of the outer frusta -/

section frusta

variable {V : Type} [Fintype V] [LinearOrder V] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The names of the vertices of the outer frusta: `inn a` on the level `1 + ϱ₀`, `out a` on the level `1 + ϱ`, for the vertices `a` of `K`. -/
def Two (V : Type) : Type := V ⊕ V

instance : Fintype (Two V) := inferInstanceAs (Fintype (V ⊕ V))

def inn (a : V) : Two V := Sum.inl a
def out (a : V) : Two V := Sum.inr a

theorem two_cases (w : Two V) : (∃ a, w = inn a) ∨ ∃ a, w = out a := by
  rcases w with a | a
  exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]

theorem two_sum {M : Type} [AddCommMonoid M] (f : Two V → M) : ∑ w, f w = ∑ a, f (inn a) + ∑ a, f (out a) := Fintype.sum_sum_type f

theorem inn_out (a b : V) : inn a ≠ out b := Sum.inl_ne_inr
theorem inn_inj {a b : V} : inn a = inn b ↔ a = b := Sum.inl_injective.eq_iff
theorem out_inj {a b : V} : out a = out b ↔ a = b := Sum.inr_injective.eq_iff

/-- The first of the four vertices of the side over the edge `{a, b}` is `a` or `b'`: so the side is divided by the diagonal `{a, b'}`. -/
def First [LinearOrder (Two V)] (a b : V) : Prop :=
  (inn a < inn b ∧ inn a < out a ∧ inn a < out b) ∨ (out b < inn a ∧ out b < inn b ∧ out b < out a)

/-- the vertices of `K` below a set of names -/
noncomputable def under (σ : Finset (Two V)) : Finset V := univ.filter fun a => inn a ∈ σ ∨ out a ∈ σ

theorem mem_under {σ : Finset (Two V)} {a : V} : a ∈ under σ ↔ inn a ∈ σ ∨ out a ∈ σ := by simp [under]

/-- **The table of the outer frusta, divided by the order of the names.** -/
def Stair [LinearOrder (Two V)] (F : Set (Finset V)) : Set (Finset (Two V)) := {σ | under σ ∈ F ∧ ∀ a b, a ≠ b → inn a ∈ σ → out b ∈ σ → First a b}

/-- The diagonals from the first vertices are given by a linear order of the vertices of `K`. -/
theorem pull_order [o : LinearOrder (Two V)] : ∃ s : LinearOrder V, ∀ a b : V, a ≠ b → (First a b ↔ @LE.le V s.toLE a b) := by
  let κ : V → (Two V) ⊕ₗ (Two V)ᵒᵈ := fun a => if inn a < out a then toLex (.inl (inn a)) else toLex (.inr (OrderDual.toDual (out a)))
  have κi : Function.Injective κ := fun a b h => by
    simp only [κ] at h
    split_ifs at h
    · exact inn_inj.1 (Sum.inl_injective (toLex.injective h))
    · exact absurd (toLex.injective h) Sum.inl_ne_inr
    · exact absurd (toLex.injective h) Sum.inr_ne_inl
    · exact out_inj.1 (OrderDual.toDual.injective (Sum.inr_injective (toLex.injective h)))
  refine ⟨LinearOrder.lift' κ κi, fun a b ab => ?_⟩
  show First a b ↔ κ a ≤ κ b
  have n1 : inn a ≠ inn b := fun k => ab (inn_inj.1 k)
  have n2 : out a ≠ out b := fun k => ab (out_inj.1 k)
  have n3 := inn_out a a; have n4 := inn_out b b; have n5 := inn_out a b; have n6 := inn_out b a
  simp only [κ, First]
  by_cases h1 : inn a < out a <;> by_cases h2 : inn b < out b
  · rw [ite_eq_left h1, ite_eq_left h2, Sum.Lex.inl_le_inl_iff]
    constructor
    · rintro (h | h)
      · exact h.1.le
      · exact absurd h.2.1 (not_lt.2 h2.le)
    · intro h
      have h := lt_of_le_of_ne h n1
      exact .inl ⟨h, h1, h.trans h2⟩
  · rw [ite_eq_left h1, ite_eq_right h2]
    have h2 := lt_of_le_of_ne (not_lt.1 h2) n4.symm
    refine ⟨fun _ => Sum.Lex.inl_le_inr _ _, fun _ => ?_⟩
    rcases lt_or_gt_of_ne n5 with q | q
    · exact .inl ⟨q.trans h2, h1, q⟩
    · exact .inr ⟨q, h2, q.trans h1⟩
  · rw [ite_eq_right h1, ite_eq_left h2]
    have h1 := lt_of_le_of_ne (not_lt.1 h1) n3.symm
    refine ⟨fun h => ?_, fun h => absurd h Sum.Lex.not_inr_le_inl⟩
    rcases h with h | h
    · exact absurd h.2.1 (not_lt.2 h1.le)
    · exact absurd h.2.1 (not_lt.2 h2.le)
  · rw [ite_eq_right h1, ite_eq_right h2, Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le_toDual]
    have h1 := lt_of_le_of_ne (not_lt.1 h1) n3.symm
    have h2 := lt_of_le_of_ne (not_lt.1 h2) n4.symm
    constructor
    · rintro (h | h)
      · exact absurd h.2.1 (not_lt.2 h1.le)
      · exact h.2.2.le
    · intro h
      have h := lt_of_le_of_ne h n2.symm
      exact .inr ⟨h.trans h1, h2, h⟩

variable {p : V → E} {c : E} {T : Set (Finset V)} {h : Finset V → E →ₗ[ℝ] ℝ} {s t : ℝ}

/-- the positions on the two levels -/
def level (p : V → E) (c : E) (s t : ℝ) : Two V → E := Sum.elim (fun a => c + (1 + s) • (p a - c)) fun a => c + (1 + t) • (p a - c)

/-- The part of the collar between the levels `1 + s` and `1 + t`, in the coordinates of the faces. -/
def Shell (p : V → E) (c : E) (T : Set (Finset V)) (s t : ℝ) : Set E := {x | ∃ z : V → ℝ, (∀ a, 0 ≤ z a) ∧ supp z ∈ faces T ∧ 1 + s ≤ ∑ a, z a ∧ ∑ a, z a ≤ 1 + t ∧ x = c + phi p c z}

/-- the coordinates of a mixture of the vertices of the frusta -/
def mixz (s t : ℝ) (w : Two V → ℝ) (a : V) : ℝ := (1 + s) * w (inn a) + (1 + t) * w (out a)

theorem level_phi {w : Two V → ℝ} (w1 : ∑ i, w i = 1) : ∑ i, w i • level p c s t i = c + phi p c (mixz s t w) := by
  rw [two_sum] at w1
  rw [two_sum]
  show ∑ a, w (inn a) • (c + (1 + s) • (p a - c)) + ∑ a, w (out a) • (c + (1 + t) • (p a - c)) = _
  have e : (∑ a, w (inn a)) • c + (∑ a, w (out a)) • c = c := by rw [← add_smul, w1, one_smul]
  have f : phi p c (mixz s t w) = ∑ a, ((1 + s) * w (inn a)) • (p a - c) + ∑ a, ((1 + t) * w (out a)) • (p a - c) := by
    unfold phi mixz; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => add_smul _ _ _
  have g : ∀ (v : V → ℝ) (l : ℝ), ∑ a, v a • (c + l • (p a - c)) = (∑ a, v a) • c + ∑ a, (l * v a) • (p a - c) := fun v l => by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [smul_add, smul_smul, mul_comm]
  rw [f, g, g]
  nth_rewrite 5 [← e]
  abel

theorem mixz_sum (w : Two V → ℝ) : ∑ a, mixz s t w a = (1 + s) * ∑ a, w (inn a) + (1 + t) * ∑ a, w (out a) := by
  unfold mixz; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem mixz_supp (hs : 0 < 1 + s) (ht : 0 < 1 + t) {w : Two V → ℝ} (w0 : ∀ i, 0 ≤ w i) : supp (mixz s t w) = under (supp w) := by
  ext a
  rw [mem_supp, mem_under, mem_supp, mem_supp]
  have h1 := mul_nonneg hs.le (w0 (inn a)); have h2 := mul_nonneg ht.le (w0 (out a))
  constructor
  · intro k
    by_contra q; push Not at q
    exact k (by unfold mixz; rw [q.1, q.2]; ring)
  · intro k q
    unfold mixz at q
    have q1 : (1 + s) * w (inn a) = 0 := by linarith
    have q2 : (1 + t) * w (out a) = 0 := by linarith
    rcases k with k | k
    · exact k ((mul_eq_zero.1 q1).resolve_left hs.ne')
    · exact k ((mul_eq_zero.1 q2).resolve_left ht.ne')

/-- **The outer frusta, divided by the order of the names.** -/
theorem frusta_division [LinearOrder (Two V)] (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) : Division (level p c s t) (Stair (faces T)) (Shell p c T s t) := by
  have ht : 0 < 1 + t := by linarith
  obtain ⟨o, ho⟩ := pull_order (V := V)
  have od : ∀ {w : Two V → ℝ}, Wt (Stair (faces T)) w → ∀ a b, (1 + s) * w (inn a) ≠ 0 → (1 + t) * w (out b) ≠ 0 → @LE.le V o.toLE a b := fun {w} H a b ha hb => by
    by_cases ab : a = b
    · subst ab; exact @le_refl V o.toPreorder a
    · exact (ho a b ab).1 (H.tab.2 a b ab (mem_supp.2 (right_ne_zero_of_mul ha)) (mem_supp.2 (right_ne_zero_of_mul hb)))
  refine ⟨fun A hA B hB => ⟨?_, fun a b ab ha hb => hA.2 a b ab (hB ha) (hB hb)⟩, fun w w' H H' e => ?_, fun x => ?_⟩
  · obtain ⟨X, hX, k⟩ := hA.1
    exact ⟨X, hX, fun a ha => k (mem_under.2 ((mem_under.1 ha).imp (@hB _) (@hB _)))⟩
  · rw [level_phi H.one, level_phi H'.one] at e
    have z0 : ∀ {w : Two V → ℝ}, (∀ i, 0 ≤ w i) → ∀ a, 0 ≤ mixz s t w a := fun w0 a => add_nonneg (mul_nonneg hs.le (w0 _)) (mul_nonneg ht.le (w0 _))
    have e := phi_inj K (z0 H.nn) (z0 H'.nn) (by rw [mixz_supp hs ht H.nn]; exact H.tab.1) (by rw [mixz_supp hs ht H'.nn]; exact H'.tab.1) (add_left_cancel e)
    have tot : ∑ a, w (inn a) = ∑ a, w' (inn a) := by
      have k := congrArg (fun z => ∑ a, z a) e
      simp only [mixz_sum] at k
      have o1 := H.one; have o2 := H'.one
      rw [two_sum] at o1 o2
      have : (t - s) * (∑ a, w (inn a) - ∑ a, w' (inn a)) = 0 := by linear_combination -k + (1 + t) * o1 - (1 + t) * o2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
    obtain ⟨k1, k2⟩ := @stair_unique V _ o (fun a => (1 + s) * w (inn a)) (fun a => (1 + t) * w (out a)) (fun a => (1 + s) * w' (inn a)) (fun a => (1 + t) * w' (out a))
      (fun a => mul_nonneg hs.le (H.nn _)) (fun a => mul_nonneg ht.le (H.nn _)) (fun a => mul_nonneg hs.le (H'.nn _)) (fun a => mul_nonneg ht.le (H'.nn _)) (od H) (od H') (fun a => congrFun e a)
      (by rw [← Finset.mul_sum, ← Finset.mul_sum, tot])
    funext i
    rcases two_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact mul_left_cancel₀ hs.ne' (congrFun k1 a)
    · exact mul_left_cancel₀ ht.ne' (congrFun k2 a)
  · constructor
    · rintro ⟨z, z0, zF, z1, z2, rfl⟩
      -- the part of the sum on the lower level
      have d : 0 < t - s := by linarith
      set A := (1 + s) * ((1 + t - ∑ a, z a) / (t - s)) with hA
      have A0 : 0 ≤ A := mul_nonneg hs.le (div_nonneg (by linarith) d.le)
      have A1 : A ≤ ∑ a, z a := by
        rw [hA, ← mul_div_assoc, div_le_iff₀ d]; nlinarith
      obtain ⟨α, β, a0, b0, ab, aS, or⟩ := @stair_exists V _ o z z0 A A0 A1
      let w : Two V → ℝ := Sum.elim (fun a => (1 + s)⁻¹ * α a) fun a => (1 + t)⁻¹ * β a
      have wz : mixz s t w = z := funext fun a => by
        show (1 + s) * ((1 + s)⁻¹ * α a) + (1 + t) * ((1 + t)⁻¹ * β a) = _
        rw [mul_inv_cancel_left₀ hs.ne', mul_inv_cancel_left₀ ht.ne', ab]
      have w0 : ∀ i, 0 ≤ w i := by rintro (a | a); exacts [mul_nonneg (inv_pos.2 hs).le (a0 a), mul_nonneg (inv_pos.2 ht).le (b0 a)]
      have bS : ∑ a, β a = ∑ a, z a - A := by rw [← aS, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [← ab a]; ring
      have w1 : ∑ i, w i = 1 := by
        rw [two_sum]
        show ∑ a, (1 + s)⁻¹ * α a + ∑ a, (1 + t)⁻¹ * β a = 1
        rw [← Finset.mul_sum, ← Finset.mul_sum, aS, bS, hA]
        field_simp; ring
      refine ⟨w, ⟨w0, w1, by rw [← mixz_supp hs ht w0, wz]; exact zF, fun a b nab ha hb => (ho a b nab).2 (or a b (right_ne_zero_of_mul ((mem_supp (f := w)).1 ha)) (right_ne_zero_of_mul ((mem_supp (f := w)).1 hb)))⟩, by rw [level_phi w1, wz]⟩
    · rintro ⟨w, H, rfl⟩
      have o1 := H.one; rw [two_sum] at o1
      have n1 : 0 ≤ ∑ a, w (inn a) := Finset.sum_nonneg fun a _ => H.nn _
      have n2 : 0 ≤ ∑ a, w (out a) := Finset.sum_nonneg fun a _ => H.nn _
      refine ⟨mixz s t w, fun a => add_nonneg (mul_nonneg hs.le (H.nn _)) (mul_nonneg ht.le (H.nn _)), by rw [mixz_supp hs ht H.nn]; exact H.tab.1, ?_, ?_, level_phi H.one⟩
      · rw [mixz_sum]; nlinarith
      · rw [mixz_sum]; nlinarith

/-- the collar in coordinates -/
theorem collar_shell (K : Body3 p c T h) (ht : 0 < 1 + t) (x : E) : (x ∈ (fun k => c + (1 + t) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)) ↔ x ∈ Shell p c T 0 t := by
  constructor
  · rintro ⟨⟨k, hk, e⟩, B, hB, h1⟩
    obtain ⟨z, z0, ⟨B', hB', sB'⟩, rfl⟩ := phi_surj K x
    refine ⟨z, z0, ⟨B', hB', sB'⟩, ?_, ?_, rfl⟩
    · rw [add_sub_cancel_left] at h1; rw [add_zero]; exact h1.trans (h_le K hB z0)
    · rw [← h_eq K hB' sB', ← add_left_cancel e, map_smul, smul_eq_mul]
      nlinarith [(K.hull k).1 hk B' hB']
  · rintro ⟨z, z0, ⟨B, hB, sB⟩, z1, z2, rfl⟩
    refine ⟨⟨c + (1 + t)⁻¹ • phi p c z, (K.hull _).2 fun B' hB' => ?_, ?_⟩, B, hB, by rw [add_sub_cancel_left, h_eq K hB sB]; linarith⟩
    · rw [add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]; exact (h_le K hB' z0).trans z2
    · show c + (1 + t) • (c + (1 + t)⁻¹ • phi p c z - c) = _
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-! ### The outer boundary of the thin collar -/

variable [LinearOrder (Two V)] {r : ℕ}

/-- the vertices of the edgewise subdivision on the level `1 + ϱ₀` -/
abbrev Low (V : Type) [Fintype V] (r : ℕ) : Type := {n : Lists (Two V) r // ∀ a : V, n.at (out a) = 0}

/-- the face of `K` below such a vertex -/
noncomputable def lowCar (u : Low V r) : Finset V := univ.filter fun a => u.1.at (inn a) ≠ 0

theorem low_sum (u : Low V r) : ∑ a, u.1.at (inn a) = r := by
  have := u.1.2
  change ∑ w, u.1.at w = r at this
  rw [two_sum, Finset.sum_eq_zero fun a _ => u.2 a, add_zero] at this; exact this

/-- the copy of the vertex `a` of `K` -/
noncomputable def lowTop (a : V) : Low V r :=
  ⟨⟨fun w => if w = inn a then Fin.last r else 0, by
    rw [Finset.sum_eq_single (inn a) (fun w _ hw => by simp [hw]) (fun k => absurd (mem_univ _) k)]; simp⟩,
    fun b => by show ((if out b = inn a then Fin.last r else 0 : Fin (r + 1)) : ℕ) = 0; simp [(inn_out a b).symm]⟩

theorem lowTop_at (a : V) (w : Two V) : (lowTop (r := r) a).1.at w = if w = inn a then r else 0 := by
  show ((if w = inn a then Fin.last r else 0 : Fin (r + 1)) : ℕ) = _
  split_ifs <;> rfl

/-- the division of the outer boundary of the thin collar: the part of the edgewise subdivision on the level `1 + ϱ₀` -/
def LowTable (F : Set (Finset V)) (r : ℕ) : Set (Finset (Low V r)) := {β | β.image Subtype.val ∈ Edge (Stair F) r}

theorem low_one (r0 : 0 < r) (u : Low V r) : ∑ a, (u.1.at (inn a) : ℝ) / r = 1 := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  rw [← Finset.sum_div, div_eq_one_iff_eq r0]; exact_mod_cast low_sum u

theorem low_place (r0 : 0 < r) (u : Low V r) : place (level p c s t) u.1 = c + phi p c fun a => (1 + s) * ((u.1.at (inn a) : ℝ) / r) := by
  have o : ∀ a, (u.1.at (out a) : ℝ) / r = 0 := fun a => by rw [u.2 a]; simp
  have w1 : ∑ i, (u.1.at i : ℝ) / r = 1 := by rw [two_sum, low_one r0 u, Finset.sum_eq_zero fun a _ => o a, add_zero]
  unfold place
  rw [level_phi w1]
  congr 2; funext a
  show (1 + s) * ((u.1.at (inn a) : ℝ) / r) + (1 + t) * ((u.1.at (out a) : ℝ) / r) = _
  rw [o]; ring

/-- **The edgewise subdivision divides the outer boundary of the thin collar**, with one constant table, and it meets the hypotheses of the rule for the thin collar. -/
theorem outer_of_edge (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) : Outer p c T h s (fun u : Low V r => place (level p c s t) u.1) (LowTable (faces T) r) lowCar lowTop := by
  have r0' : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  have hs : 0 < 1 + s := by linarith
  have ht : 0 < 1 + t := by linarith
  have D0 := frusta_division K hs st
  have D := edgewise_division r0 D0
  have vi : Function.Injective (Subtype.val : Low V r → Lists (Two V) r) := Subtype.val_injective
  have up : ∀ β : Low V r → ℝ, (∀ u, 0 ≤ β u) → ∑ u, β u = 1 → supp β ∈ LowTable (faces T) r → Wt (Edge (Stair (faces T)) r) (Function.extend Subtype.val β 0) := fun β b0 b1 hβ =>
    ⟨ext_nn vi b0, by rw [ext_one vi, b1], by rw [ext_supp vi]; exact hβ⟩
  refine ⟨?_, fun A hA B hB => D.down _ hA _ (image_subset_image hB), fun u => ?_, fun β hβ => ?_, fun a => ⟨?_, ?_, ?_⟩, fun β β' b0 b0' b1 b1' hβ hβ' e => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨B, hB⟩ := K.ne
    show (∅ : Finset (Low V r)).image Subtype.val ∈ Edge (Stair (faces T)) r
    rw [image_empty]
    refine ⟨?_, fun n hn => absurd hn (notMem_empty n)⟩
    rw [biUnion_empty]
    exact ⟨⟨B, hB, fun a ha => by rcases mem_under.1 ha with k | k <;> exact absurd k (notMem_empty _)⟩, fun a b _ ha => absurd ha (notMem_empty _)⟩
  · refine ⟨fun a => (u.1.at (inn a) : ℝ) / r, fun a => by positivity, low_one r0 u, fun a => ?_, ?_⟩
    · simp [lowCar, r0']
    · rw [low_place r0, q_phi (low_one r0 u), smul_phi]
  · exact ⟨_, hβ.1.1, fun u hu a ha => mem_under.2 (.inl (mem_biUnion.2 ⟨u.1, mem_image_of_mem _ hu, mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩⟩))⟩
  · show place (level p c s t) (lowTop a).1 = _
    rw [low_place r0]; unfold phi
    rw [Finset.sum_eq_single a (fun b _ hb => by dsimp only; rw [lowTop_at, ite_eq_right fun k => hb (inn_inj.1 k)]; simp) (fun k => absurd (mem_univ _) k)]
    dsimp only
    rw [lowTop_at, ite_eq_left rfl, div_self r0', mul_one]
  · ext b
    rw [lowCar, mem_filter, lowTop_at, mem_singleton]
    constructor
    · rintro ⟨-, k⟩; by_contra q; exact k (ite_eq_right fun k' => q (inn_inj.1 k'))
    · rintro rfl; exact ⟨mem_univ b, by rw [ite_eq_left rfl]; exact r0.ne'⟩
  · obtain ⟨B, hB, aB⟩ := K.vert a
    show ({lowTop a} : Finset (Low V r)).image Subtype.val ∈ Edge (Stair (faces T)) r
    rw [image_singleton]
    have ca : ∀ w, w ∈ (lowTop (r := r) a).1.car → w = inn a := fun w hw => by
      have := (mem_filter.1 hw).2; rw [lowTop_at] at this; by_contra q; exact this (ite_eq_right q)
    refine ⟨?_, fun n hn n' hn' => ?_⟩
    · rw [singleton_biUnion]
      refine ⟨⟨B, hB, fun b hb => ?_⟩, fun b b' _ _ hb' => absurd (ca _ hb').symm (inn_out _ _)⟩
      rcases mem_under.1 hb with k | k
      · rw [inn_inj.1 (ca _ k)]; exact aB
      · exact absurd (ca _ k).symm (inn_out _ _)
    · rw [mem_singleton.1 hn, mem_singleton.1 hn']; exact .inl fun w => ⟨le_rfl, Nat.le_succ _⟩
  · have := D.inj _ _ (up β b0 b1 hβ) (up β' b0' b1' hβ') (by rw [ext_sum vi, ext_sum vi]; exact e)
    funext u; have := congrFun this u.1; rwa [vi.extend_apply, vi.extend_apply] at this
  · obtain ⟨B, hB, hxB⟩ := hx'
    obtain ⟨z, zn, ⟨B', hB', sB'⟩, rfl⟩ := phi_surj K x
    have zs : ∑ a, z a = 1 + s := le_antisymm (by have := hx B' hB'; rwa [add_sub_cancel_left, h_eq K hB' sB'] at this) (by rw [← hxB, add_sub_cancel_left]; exact h_le K hB zn)
    obtain ⟨γ, H, e⟩ := (D.fill _).1 ⟨z, zn, ⟨B', hB', sB'⟩, zs.ge, by rw [zs]; linarith, rfl⟩
    -- the weight on the upper names is 0
    have M := mix_wt r0 H D0.down
    have e' := e
    rw [mix_place, level_phi M.one] at e'
    have ez : z = mixz s t (mix γ) := phi_inj K zn (fun a => add_nonneg (mul_nonneg hs.le (M.nn _)) (mul_nonneg ht.le (M.nn _))) ⟨B', hB', sB'⟩ (show supp (mixz s t (mix γ)) ∈ faces T by rw [mixz_supp hs ht M.nn]; exact M.tab.1) (add_left_cancel e')
    have o1 := M.one; rw [two_sum] at o1
    have k := congrArg (fun z => ∑ a, z a) ez
    simp only [mixz_sum, zs] at k
    have o2 : ∑ a, mix γ (out a) = 0 := by
      have : (t - s) * ∑ a, mix γ (out a) = 0 := by linear_combination -k - (1 + s) * o1
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have o3 : ∀ n, γ n ≠ 0 → ∀ a : V, n.at (out a) = 0 := fun n hn a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => M.nn (out a)).1 o2 a (mem_univ a)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => mul_nonneg (H.nn n) (by positivity : (0 : ℝ) ≤ n.at (out a) / r)).1 this n (mem_univ n)
      have := (div_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left hn)).resolve_right r0'
      exact_mod_cast this
    have ee : γ = Function.extend Subtype.val (fun u : Low V r => γ u.1) 0 := by
      funext n
      by_cases q : ∃ u : Low V r, u.1 = n
      · obtain ⟨u, rfl⟩ := q; rw [vi.extend_apply]
      · rw [Function.extend_apply' _ _ _ q]; by_contra q'; exact q ⟨⟨n, o3 n q'⟩, rfl⟩
    refine ⟨fun u => γ u.1, fun u => H.nn _, by rw [← ext_one vi, ← ee, H.one], ?_, ?_⟩
    · show (supp fun u : Low V r => γ u.1).image Subtype.val ∈ Edge (Stair (faces T)) r; rw [← ext_supp vi, ← ee]; exact H.tab
    · rw [e]; conv_lhs => rw [ee]
      exact ext_sum vi _ _

/-! ### The whole collar -/

theorem simplex_iff {U : Type} [Fintype U] {F : Set (Finset V)} {G : Set (Finset U)} {car : U → Finset V} {top : V → U} {τ : Finset (V ⊕ U ⊕ Finset V)} {A : Finset V} {B : Finset U} {M : Finset (Finset V)}
    (hA : ∀ a, a ∈ A ↔ Sum.inl a ∈ τ) (hB : ∀ a, a ∈ B ↔ Sum.inr (Sum.inl a) ∈ τ) (hM : ∀ a, a ∈ M ↔ Sum.inr (Sum.inr a) ∈ τ) : Simplex F G car top τ ↔ Table F G car top A B M := by
  unfold Simplex
  constructor <;> intro h
  · convert h using 1 <;> ext a <;> simp [hA, hB, hM]
  · convert h using 1 <;> ext a <;> simp [hA, hB, hM]

/-- the thin collar as a division -/
theorem thin_division (K : Body3 p c T h) (s0 : 0 < s) {U : Type} [Fintype U] {q : U → E} {G : Set (Finset U)} {car : U → Finset V} {top : V → U} (O : Outer p c T h s q G car top) :
    Division (pos p q top) {σ | Simplex (faces T) G car top σ} (Shell p c T 0 s) := by
  obtain ⟨r1, r2, r3, -, -, -⟩ := collar_rule K s0 O
  have tr : ∀ w, Wt {σ | Simplex (faces T) G car top σ} w ↔ Weights (faces T) G car top w := fun w => by
    have k : supp w ∈ {σ | Simplex (faces T) G car top σ} ↔ InTable (faces T) G car top w :=
      simplex_iff (fun a => by rw [mem_supp, mem_supp]) (fun a => by rw [mem_supp, mem_supp]) (fun a => by rw [mem_supp, mem_supp])
    exact ⟨fun H => ⟨H.nn, H.one, k.1 H.tab⟩, fun H => ⟨H.nn, H.one, k.2 H.tab⟩⟩
  refine ⟨fun A hA B hB => r1 _ _ _ hA _ (monotone_filter_right _ fun a _ ha => hB ha) _ (monotone_filter_right _ fun a _ ha => hB ha) _ (monotone_filter_right _ fun a _ ha => hB ha), fun w w' H H' e => r2 w w' ((tr w).1 H) ((tr w').1 H') e, fun x => ?_⟩
  rw [← collar_shell K (by linarith), ← r3]
  exact exists_congr fun w => and_congr_left fun _ => (tr w).symm

/-- the names of the thin collar among all names -/
def thinName : V ⊕ Low V r ⊕ Finset V → V ⊕ Lists (Two V) r ⊕ Finset V := Sum.map id (Sum.map Subtype.val id)

/-- the names of the outer part among all names -/
def outerName : Lists (Two V) r → V ⊕ Lists (Two V) r ⊕ Finset V := fun n => .inr (.inl n)

/-- **THE RULE FOR THE COLLAR.** The names are the vertices of `K`, the vertices of the edgewise subdivision, and one mean for each triangle of `K`. The table has the simplices of the thin collar and those of the edgewise subdivision of the outer frusta. It depends on the list `F` of the faces of `K`, on the order of the names and on `r` only. -/
def Whole (F : Set (Finset V)) (r : ℕ) : Set (Finset (V ⊕ Lists (Two V) r ⊕ Finset V)) :=
  Rename thinName {σ | Simplex F (LowTable F r) lowCar lowTop σ} ∪ Rename outerName (Edge (Stair F) r)

/-- the position of each name -/
noncomputable def wholePos (p : V → E) (c : E) (s t : ℝ) (r : ℕ) : V ⊕ Lists (Two V) r ⊕ Finset V → E :=
  Sum.elim p (Sum.elim (place (level p c s t)) (mid p (fun u : Low V r => place (level p c s t) u.1) lowTop))

theorem thinName_inj : Function.Injective (thinName (V := V) (r := r)) := Function.injective_id.sumMap (Subtype.val_injective.sumMap Function.injective_id)

theorem outerName_inj : Function.Injective (outerName (V := V) (r := r)) := fun _ _ h => Sum.inl_injective (Sum.inr_injective h)

/-- **Section 10, the rule for the whole collar.** `s` is the constant `ϱ₀`, `t` is `ϱ(y)`. -/
theorem whole_collar_rule (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) :
    -- the constant table divides exactly the collar between K and c + (1 + ϱ)(K - c)
    Division (wholePos p c s t r) (Whole (faces T) r) {x | x ∈ (fun k => c + (1 + t) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)} ∧
    -- K is not divided
    ∀ α : Finset V, α.image Sum.inl ∈ Whole (V := V) (faces T) r ↔ α ∈ faces T := by
  have O := outer_of_edge K s0 st r0
  have ht : 0 < 1 + t := by linarith
  have D1 := (thin_division K s0 O).rename (P' := wholePos p c s t r) (j := thinName) thinName_inj (by rintro (a | u | A) <;> rfl)
  have D2 := (edgewise_division r0 (frusta_division K (by linarith) st)).rename (P' := wholePos p c s t r) (j := outerName) outerName_inj fun n => rfl
  obtain ⟨-, -, -, -, k5, k6⟩ := collar_rule K s0 O
  constructor
  · have X : {x | x ∈ (fun k => c + (1 + t) • (k - c)) '' convexHull ℝ (Set.range p) ∧ ∃ B ∈ T, 1 ≤ h B (x - c)} = Shell p c T 0 s ∪ Shell p c T s t := by
      ext x
      rw [Set.mem_ofPred_eq, collar_shell K ht]
      constructor
      · rintro ⟨z, z0, zF, z1, z2, e⟩
        rcases le_total (∑ a, z a) (1 + s) with q | q
        exacts [.inl ⟨z, z0, zF, z1, q, e⟩, .inr ⟨z, z0, zF, q, z2, e⟩]
      · rintro (⟨z, z0, zF, z1, z2, e⟩ | ⟨z, z0, zF, z1, z2, e⟩)
        exacts [⟨z, z0, zF, z1, by linarith, e⟩, ⟨z, z0, zF, by linarith, z2, e⟩]
    rw [X]
    refine D1.glue D2 ?_
    rintro x ⟨⟨z, z0, zF, z1, z2, rfl⟩, z', z0', zF', z1', z2', e⟩
    obtain rfl := phi_inj K z0 z0' zF zF' (add_left_cancel e)
    have zs := le_antisymm z2 z1'
    obtain ⟨B, hB, sB⟩ := id zF
    obtain ⟨β, b0, b1, bG, eβ⟩ := O.cov (c + phi p c z) (fun B' hB' => by rw [add_sub_cancel_left]; exact (h_le K hB' z0).trans z2) ⟨B, hB, by rw [add_sub_cancel_left, h_eq K hB sB]; exact zs⟩
    have vi : Function.Injective (Subtype.val : Low V r → Lists (Two V) r) := Subtype.val_injective
    have ji : Function.Injective fun u : Low V r => (Sum.inr (Sum.inl u) : V ⊕ Low V r ⊕ Finset V) := fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
    have ci : Function.Injective fun u : Low V r => outerName (V := V) u.1 := outerName_inj.comp vi
    refine ⟨Function.extend (fun u : Low V r => outerName (V := V) u.1) β 0, ⟨ext_nn ci b0, by rw [ext_one ci, b1], ?_⟩, ⟨ext_nn ci b0, by rw [ext_one ci, b1], ?_⟩, by rw [ext_sum ci]; exact eβ⟩
    · refine rename_of (τ := univ.filter fun i => ∃ u ∈ supp β, Sum.inr (Sum.inl u) = i) ?_ fun q => ?_
      · exact (simplex_iff (A := ∅) (B := supp β) (M := ∅) (fun a => ⟨fun k => absurd k (notMem_empty _), fun k => by obtain ⟨-, u, -, q⟩ := mem_filter.1 k; exact absurd q Sum.inr_ne_inl⟩)
          (fun a => ⟨fun k => mem_filter.2 ⟨mem_univ _, a, k, rfl⟩, fun k => by obtain ⟨-, u, hu, q⟩ := mem_filter.1 k; rwa [← Sum.inl_injective (Sum.inr_injective q)]⟩)
          (fun a => ⟨fun k => absurd k (notMem_empty _), fun k => by obtain ⟨-, u, -, q⟩ := mem_filter.1 k; exact absurd (Sum.inr_injective q) Sum.inl_ne_inr⟩)).2 ((k6 _).2 bG)
      · rw [ext_supp_mem ci]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨.inr (.inl u), mem_filter.2 ⟨mem_univ _, u, hu, rfl⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩; obtain ⟨-, u, hu, rfl⟩ := mem_filter.1 hi; exact ⟨u, hu, rfl⟩
    · refine rename_of (τ := (supp β).image Subtype.val) bG fun q => ?_
      rw [ext_supp_mem ci]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u.1, mem_image_of_mem _ hu, rfl⟩
      · rintro ⟨n, hn, rfl⟩; obtain ⟨u, hu, rfl⟩ := mem_image.1 hn; exact ⟨u, hu, rfl⟩
  · intro α
    constructor
    · rintro (h | h)
      · obtain ⟨τ, hτ, e⟩ := rename_mem h
        have no : ∀ i ∈ τ, ∃ a ∈ α, Sum.inl a = thinName i := fun i hi => mem_image.1 ((e _).2 ⟨i, hi, rfl⟩)
        have e1 : ∀ a, a ∈ α ↔ Sum.inl a ∈ τ := fun a => by
          constructor
          · intro ha
            obtain ⟨i, hi, q⟩ := (e (.inl a)).1 (mem_image.2 ⟨a, ha, rfl⟩)
            rwa [thinName_inj (q.trans (show _ = thinName (.inl a) from rfl))] at hi
          · intro ha
            obtain ⟨b, hb, q⟩ := no _ ha
            rwa [← Sum.inl_injective (q.trans (show thinName (.inl a) = .inl a from rfl))]
        refine (k5 α).1 ((simplex_iff e1 (fun u => ?_) fun A => ?_).1 hτ)
        · exact ⟨fun k => absurd k (notMem_empty _), fun k => by obtain ⟨a, -, q⟩ := no _ k; exact absurd q Sum.inl_ne_inr⟩
        · exact ⟨fun k => absurd k (notMem_empty _), fun k => by obtain ⟨a, -, q⟩ := no _ k; exact absurd q Sum.inl_ne_inr⟩
      · obtain ⟨τ, -, e⟩ := rename_mem h
        have : α = ∅ := by
          by_contra k
          obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 k
          obtain ⟨n, -, q⟩ := (e (.inl a)).1 (mem_image.2 ⟨a, ha, rfl⟩)
          exact Sum.inr_ne_inl q
        obtain ⟨B, hB⟩ := K.ne
        exact ⟨B, hB, by rw [this]; exact empty_subset _⟩
    · intro hα
      refine .inl (rename_of (τ := univ.filter fun i => ∃ a ∈ α, Sum.inl a = i) ((simplex_iff (A := α) (B := ∅) (M := ∅) (by simp) (by simp) (by simp)).2 ((k5 α).2 hα)) fun q => ?_)
      rw [mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨.inl a, mem_filter.2 ⟨mem_univ _, a, ha, rfl⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩; obtain ⟨-, a, ha, rfl⟩ := mem_filter.1 hi; exact ⟨a, ha, rfl⟩

/-- **It is a subdivision of the frusta**: each simplex lies in the frustum over one face of `K`. -/
theorem whole_over (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) {σ : Finset (V ⊕ Lists (Two V) r ⊕ Finset V)} (hσ : σ ∈ Whole (V := V) (faces T) r) :
    ∃ A ∈ faces T, convexHull ℝ (wholePos p c s t r '' σ) ⊆ Over p c t A := by
  have hs : 0 < 1 + s := by linarith
  have ht : 0 < 1 + t := by linarith
  have O := outer_of_edge K s0 st r0
  rcases hσ with hσ | hσ
  · obtain ⟨τ, hτ, e⟩ := rename_mem hσ
    have car : ∃ A ∈ faces T, (∀ a, .inl a ∈ τ → a ∈ A) ∧ (∀ u, .inr (.inl u) ∈ τ → lowCar u ⊆ A) ∧ ∀ X, .inr (.inr X) ∈ τ → X ⊆ A := by
      obtain ⟨W, k⟩ := (simplex_iff (A := univ.filter fun a => Sum.inl a ∈ τ) (B := univ.filter fun u => Sum.inr (Sum.inl u) ∈ τ) (M := univ.filter fun X => Sum.inr (Sum.inr X) ∈ τ) (by simp) (by simp) (by simp)).1 hτ
      rcases k with k | ⟨X, hX, -, k, k1, k2⟩
      · have k3 : ∀ A X, Sum.inr (Sum.inr X) ∈ τ → X ⊆ A := fun A X hX => absurd (mem_filter.2 ⟨mem_univ X, hX⟩) (by rw [k]; exact notMem_empty X)
        rcases W with ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨-, a, b, -, hab, w⟩
        · exact ⟨_, w2, fun a ha => mem_filter.2 ⟨mem_univ a, ha⟩, fun u hu => absurd (mem_filter.2 ⟨mem_univ u, hu⟩) (by rw [w1]; exact notMem_empty u), k3 _⟩
        · obtain ⟨A, hA, q⟩ := O.one _ w2
          exact ⟨A, hA, fun a ha => absurd (mem_filter.2 ⟨mem_univ a, ha⟩) (by rw [w1]; exact notMem_empty a), fun u hu => q u (mem_filter.2 ⟨mem_univ u, hu⟩), k3 _⟩
        · refine ⟨_, hab, fun x hx => ?_, fun u hu => ?_, k3 _⟩
          · have hx : x ∈ univ.filter fun a => Sum.inl a ∈ τ := mem_filter.2 ⟨mem_univ x, hx⟩
            rcases w with w | w
            · rw [mem_singleton.1 (w.1 hx)]; exact mem_insert_self _ _
            · exact w.1 hx
          · have hu : u ∈ univ.filter fun u => Sum.inr (Sum.inl u) ∈ τ := mem_filter.2 ⟨mem_univ u, hu⟩
            rcases w with w | w
            · exact w.2 u hu
            · rw [mem_singleton.1 (w.2 hu), (O.copy b).2.1]; simp
      · refine ⟨X, hX, fun a ha => k1 (mem_filter.2 ⟨mem_univ a, ha⟩), fun u hu => k2 u (mem_filter.2 ⟨mem_univ u, hu⟩), fun Y hY => ?_⟩
        have : Y ∈ univ.filter fun X => Sum.inr (Sum.inr X) ∈ τ := mem_filter.2 ⟨mem_univ Y, hY⟩
        rw [k] at this; rw [mem_singleton.1 this]
    obtain ⟨A, hA, c1, c2, c3⟩ := car
    refine ⟨A, hA, fun x hx => ?_⟩
    have im : wholePos p c s t r '' σ = pos p (fun u : Low V r => place (level p c s t) u.1) lowTop '' τ := by
      ext q; constructor
      · rintro ⟨i, hi, rfl⟩; obtain ⟨j, hj, rfl⟩ := (e i).1 hi; exact ⟨j, hj, by rcases j with a | u | A <;> rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨thinName j, (e _).2 ⟨j, hj, rfl⟩, by rcases j with a | u | A <;> rfl⟩
    rw [im, hull_part] at hx
    obtain ⟨l, l0, l1, ls, e⟩ := hx
    obtain ⟨z, z0, zA, z1, z2, e'⟩ := ((collar_rule K s0 O).2.2.2.1 A hA x).1 ⟨l, weights_of K s0 O hτ l0 l1 ls, fun a ha => c1 a (ls _ ha), fun u hu => c2 u (ls _ hu), fun X hX => c3 X (ls _ hX), e⟩
    exact ⟨z, z0, zA, z1, by linarith, e'⟩
  · obtain ⟨τ, hτ, e⟩ := rename_mem hσ
    refine ⟨_, hτ.1.1, fun x hx => ?_⟩
    have im : wholePos p c s t r '' σ = place (level p c s t) '' (τ : Set (Lists (Two V) r)) := by
      ext q; constructor
      · rintro ⟨i, hi, rfl⟩; obtain ⟨j, hj, rfl⟩ := (e i).1 hi; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨outerName j, (e _).2 ⟨j, hj, rfl⟩, rfl⟩
    rw [im, hull_part] at hx
    obtain ⟨l, l0, l1, ls, rfl⟩ := hx
    have su : supp l ⊆ τ := fun n hn => ls n (mem_supp.1 hn)
    have M := mix_wt r0 (𝒯 := Stair (faces T)) (γ := l) ⟨l0, l1, (edgewise_division r0 (frusta_division K hs st)).down _ hτ _ su⟩ (frusta_division K hs st).down
    have o1 := M.one; rw [two_sum] at o1
    have n1 : 0 ≤ ∑ a, mix l (inn a) := Finset.sum_nonneg fun a _ => M.nn _
    have n2 : 0 ≤ ∑ a, mix l (out a) := Finset.sum_nonneg fun a _ => M.nn _
    refine ⟨mixz s t (mix l), fun a => add_nonneg (mul_nonneg hs.le (M.nn _)) (mul_nonneg ht.le (M.nn _)), ?_, ?_, ?_, by rw [mix_place, level_phi M.one]⟩
    · rw [mixz_supp hs ht M.nn]
      have : ∀ w, w ∈ supp (mix l) → w ∈ τ.biUnion Lists.car := fun w hw => by
        obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mem_supp (f := mix l)).1 hw)
        exact mem_biUnion.2 ⟨n, ls n (left_ne_zero_of_mul hn), mem_filter.2 ⟨mem_univ _, fun k => hn (by rw [k]; simp)⟩⟩
      exact fun a ha => mem_under.2 ((mem_under.1 ha).imp (this _) (this _))
    · rw [mixz_sum]; nlinarith
    · rw [mixz_sum]; nlinarith

/-- The division of the collar is a geometric simplicial complex. -/
theorem whole_collar_complex (K : Body3 p c T h) (s0 : 0 < s) (st : s < t) (r0 : 0 < r) :
    (∀ σ ∈ Whole (V := V) (faces T) r, AffineIndependent ℝ fun i : σ => wholePos p c s t r i) ∧
    ∀ σ ∈ Whole (V := V) (faces T) r, ∀ σ' ∈ Whole (V := V) (faces T) r,
      convexHull ℝ (wholePos p c s t r '' σ) ∩ convexHull ℝ (wholePos p c s t r '' σ') = convexHull ℝ (wholePos p c s t r '' (σ ∩ σ' : Finset (V ⊕ Lists (Two V) r ⊕ Finset V))) :=
  by convert (whole_collar_rule K s0 st r0).1.complex

end frusta

end MarkedFacets.Remarks.Collar
