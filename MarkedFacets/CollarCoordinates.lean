/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The rule for the collar: the combinatorial table, and the proof in coordinates

This file has the definitions and the coordinate form of the argument. The theorem on the collar is in the file `CollarRule`; the hand proof is there.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `table_inj` WEAKER: a step in coordinates: each point has at most one list of weights. Missing: that the simplices fill the collar, and the positions in space (`collar_rule` has both).
* `table_cov` WEAKER: a step in coordinates: each point has a list of weights. Missing: that it is the only one (`table_inj`), and the positions in space (`collar_rule`).

HAND PROOF. A point of the collar at height between `1` and `1 + ρ` has coordinates `z_a ≥ 0`, with
the sum between `1` and `1 + ρ` and with the support in a face of `K`. A list of weights has a part
`α` on the vertices of `K`, a part `β` on the vertices of the outer division and a part `γ` on the
means. `B(β)_a` is the coordinate `a` of the outer part, and the sum of the `B(β)_a` is the sum of
`β`. The mean of the frustum over a triangle `A` has the coordinates `(1 + ρ/2)/3` on `A`, with the
sum `1 + ρ/2`.

(1) `wall_inj` (one list on the walls). The sum of the weights is `1` and the sum of the coordinates
is `∑ α + (1 + ρ) ∑ β`, so the point gives both `∑ α` and `∑ β`. If one of them is `0`, the other
part is given by the coordinates and by the uniqueness of the outer division. If both are positive,
the simplex is over an edge `a ≤ b`. For `a < b`, `side` gives `α_b = max(0, z_b - (1 + ρ) ∑ β)` in
both forms of a simplex over this edge: so `α_b`, then `α_a`, then `β` are given by the point. If
two edges carry the point and have at most one common vertex, the point has only one coordinate, and
`α` is given by its sum.

(2) `ray_le`: let a point be a mixture of a point of the walls and of the mean over `A`, with the
weight `s` of the mean, and also a mixture with the weight `s'` and with weights `≥ 0`. By
`wall_facet` a point of the walls has `∑ β = 0`, or `∑ α = 0`, or a coordinate `0` at some vertex of
`A`. In each case one linear equation gives `s' ≤ s`.

(3) `table_inj`: a point with a positive weight at a mean is not on the walls, by (2) with `s = 0`.
For two lists with means over `A` and `A'`, both triangles are the set of the positive coordinates,
so `A = A'`. By (2) in both directions the weights of the mean are equal, and (1) gives the rest.

(4) `wall_cov`: a point with the sum `1` is in `K`, and one with the sum `1 + ρ` is in the outer
division. Else let the support be in an edge `a ≤ b` and let `t = (∑ z - 1)/ρ`. If `(1 + ρ) t ≤
z_b`, take the outer weight `t` at the copy of `b` and the rest on `a`, `b`; else take the weight `1
- t` at `a` and the rest in the outer division.

(5) `table_cov`: for a point over a triangle that is not on the walls, let `t` be the largest number
such that the point minus `t` times the mean is in the cone of the frustum. Then `0 < t ≤ 1`. For `t
= 1` the point is the mean. For `t < 1` the rest, divided by `1 - t`, is on the boundary of the
frustum, and (4) applies to it. `carried`: all weights are on vertices whose carriers are in the
face of the point, because no term of a coordinate is negative.

FIDELITY. The file has the definitions `Wall` and `Table` of the rule for the collars in Section 10,
and the two steps `table_inj` and `table_cov` in coordinates. It does not state the printed sentence
as a whole: that the simplices fill the collar in space is in the file `CollarRule`.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V] {U : Type} [Fintype U]

/-- the names at which a list of numbers is not `0` -/
noncomputable def supp {ι : Type} [Fintype ι] (f : ι → ℝ) : Finset ι := univ.filter fun i => f i ≠ 0

theorem mem_supp {ι : Type} [Fintype ι] {f : ι → ℝ} {i : ι} : i ∈ supp f ↔ f i ≠ 0 := by simp [supp]

/-- **The walls.** `α` is a set of vertices of `K`, `β` a set of vertices of the division of the outer boundary. The simplices are: the faces of `K`, not divided; the simplices of the outer division; and over each edge `{a, b}` of `K`, `a ≤ b`, the parts of `a ∗ τ`, `τ` a simplex of the outer division over the edge, and of the triangle `a, b, b'`, where `b' = top b` is the outer copy of `b`. So the side over the edge is divided from its first vertex `a`. -/
def Wall (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (α : Finset V) (β : Finset U) : Prop :=
  (β = ∅ ∧ α ∈ F) ∨ (α = ∅ ∧ β ∈ G) ∨ (β ∈ G ∧ ∃ a b, a ≤ b ∧ ({a, b} : Finset V) ∈ F ∧ ((α ⊆ {a} ∧ ∀ u ∈ β, car u ⊆ {a, b}) ∨ (α ⊆ {a, b} ∧ β ⊆ {top b})))

/-- **The rule for the collar.** `μ` is a set of names of means. A simplex of the division is a simplex of the walls, or the join of the mean of the frustum over a triangle `A` of `K` with a simplex of the walls in the boundary of this frustum. -/
def Table (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (α : Finset V) (β : Finset U) (μ : Finset (Finset V)) : Prop :=
  Wall F G car top α β ∧ (μ = ∅ ∨ ∃ A ∈ F, A.card = 3 ∧ μ = {A} ∧ α ⊆ A ∧ ∀ u ∈ β, car u ⊆ A)

/-- The data that do not depend on the position: the faces of `K` and the outer division, with the place `m u` of the vertex `u` in the coordinates of its face. -/
structure Data (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) (m : U → V → ℝ) : Prop where
  F0 : ∅ ∈ F
  Fd : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F
  F3 : ∀ A ∈ F, A.card ≤ 3
  G0 : ∅ ∈ G
  Gd : ∀ A ∈ G, ∀ B ⊆ A, B ∈ G
  m0 : ∀ u a, 0 ≤ m u a
  m1 : ∀ u, ∑ a, m u a = 1
  mc : ∀ u a, m u a ≠ 0 ↔ a ∈ car u
  tp : ∀ a, car (top a) = {a} ∧ {top a} ∈ G
  /-- a point lies in one open simplex of the outer division, with one list of coordinates -/
  inj : ∀ β β' : U → ℝ, (∀ u, 0 ≤ β u) → (∀ u, 0 ≤ β' u) → ∑ u, β u = 1 → ∑ u, β' u = 1 → supp β ∈ G → supp β' ∈ G → (∀ a, ∑ u, β u * m u a = ∑ u, β' u * m u a) → β = β'
  /-- the outer division covers the outer boundary -/
  cov : ∀ η : V → ℝ, (∀ a, 0 ≤ η a) → ∑ a, η a = 1 → supp η ∈ F → ∃ β : U → ℝ, (∀ u, 0 ≤ β u) ∧ supp β ∈ G ∧ ∀ a, ∑ u, β u * m u a = η a

variable {F : Set (Finset V)} {G : Set (Finset U)} {car : U → Finset V} {top : V → U} {m : U → V → ℝ}

/-- the coordinate `a` of the outer part -/
noncomputable def B (m : U → V → ℝ) (β : U → ℝ) (a : V) : ℝ := ∑ u, β u * m u a

theorem B_nn (P : Data F G car top m) {β : U → ℝ} (h : ∀ u, 0 ≤ β u) (a : V) : 0 ≤ B m β a := Finset.sum_nonneg fun u _ => mul_nonneg (h u) (P.m0 u a)

theorem B_sum (P : Data F G car top m) (β : U → ℝ) : ∑ a, B m β a = ∑ u, β u := by
  unfold B; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, P.m1, mul_one]

theorem B_le (P : Data F G car top m) {β : U → ℝ} (h : ∀ u, 0 ≤ β u) (a : V) : B m β a ≤ ∑ u, β u := by
  rw [← B_sum P]; exact Finset.single_le_sum (fun a _ => B_nn P h a) (mem_univ a)

theorem B_out {β : U → ℝ} (P : Data F G car top m) {X : Finset V} (h : ∀ u ∈ supp β, car u ⊆ X) {a : V} (ha : a ∉ X) : B m β a = 0 :=
  Finset.sum_eq_zero fun u _ => by
    by_cases q : β u = 0
    · rw [q, zero_mul]
    · have : m u a = 0 := by by_contra k; exact ha (h u (mem_supp.2 q) ((P.mc u a).1 k))
      rw [this, mul_zero]

theorem B_pos (P : Data F G car top m) {β : U → ℝ} (h : ∀ u, 0 ≤ β u) {u : U} (hu : u ∈ supp β) {a : V} (ha : a ∈ car u) : 0 < B m β a := by
  refine Finset.sum_pos' (fun u _ => mul_nonneg (h u) (P.m0 u a)) ⟨u, mem_univ u, mul_pos (lt_of_le_of_ne (h u) (Ne.symm (mem_supp.1 hu))) (lt_of_le_of_ne (P.m0 u a) (Ne.symm ((P.mc u a).2 ha)))⟩

theorem top_val (P : Data F G car top m) (a c : V) : m (top a) c = if c = a then 1 else 0 := by
  have z : ∀ c, c ≠ a → m (top a) c = 0 := fun c h => by
    by_contra k; have := (P.mc _ _).1 k; rw [(P.tp a).1, mem_singleton] at this; exact h this
  split_ifs with h
  · subst h; have := P.m1 (top c); rwa [Finset.sum_eq_single c (fun d _ hd => z d hd) (fun h => absurd (mem_univ _) h)] at this
  · exact z c h

theorem B_top (P : Data F G car top m) {β : U → ℝ} {b : V} (h : supp β ⊆ {top b}) (c : V) : B m β c = if c = b then ∑ u, β u else 0 := by
  have z : ∀ u, u ≠ top b → β u = 0 := fun u hu => by by_contra k; exact hu (mem_singleton.1 (h (mem_supp.2 k)))
  unfold B
  rw [Finset.sum_eq_single (top b) (fun u _ hu => by rw [z u hu, zero_mul]) (fun h => absurd (mem_univ _) h), Finset.sum_eq_single (top b) (fun u _ hu => z u hu) (fun h => absurd (mem_univ _) h), top_val P]
  split_ifs <;> simp

theorem supp_smul {ι : Type} [Fintype ι] {f : ι → ℝ} {c : ℝ} (hc : c ≠ 0) : supp (fun i => c * f i) = supp f := by
  ext i; simp [mem_supp, hc]

theorem supp_empty {ι : Type} [Fintype ι] {f : ι → ℝ} : supp f = ∅ ↔ ∀ i, f i = 0 := by
  simp [Finset.ext_iff, mem_supp]

/-- the outer division: uniqueness for each total weight -/
theorem inj' (P : Data F G car top m) {β β' : U → ℝ} (h : ∀ u, 0 ≤ β u) (h' : ∀ u, 0 ≤ β' u) (s : supp β ∈ G) (s' : supp β' ∈ G) (e : ∀ a, B m β a = B m β' a) : β = β' := by
  have t : ∑ u, β u = ∑ u, β' u := by rw [← B_sum P, ← B_sum P]; exact Finset.sum_congr rfl fun a _ => e a
  rcases (Finset.sum_nonneg fun u _ => h u : 0 ≤ ∑ u, β u).eq_or_lt with z | z
  · have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => h u).1 z.symm
    have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => h' u).1 (t ▸ z.symm)
    funext u; rw [a1 u (mem_univ u), a2 u (mem_univ u)]
  · have i := inv_pos.2 z
    have := P.inj (fun u => (∑ u, β u)⁻¹ * β u) (fun u => (∑ u, β u)⁻¹ * β' u) (fun u => mul_nonneg i.le (h u)) (fun u => mul_nonneg i.le (h' u))
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ z.ne']) (by rw [← Finset.mul_sum, ← t, inv_mul_cancel₀ z.ne']) (by rwa [supp_smul i.ne']) (by rwa [supp_smul i.ne'])
      (fun a => by simp only [mul_assoc, ← Finset.mul_sum]; congr 1; exact e a)
    funext u; exact mul_left_cancel₀ i.ne' (congrFun this u)

/-- what is used of a simplex in a side -/
theorem side (P : Data F G car top m) {α : V → ℝ} {β : U → ℝ} (h2 : ∀ u, 0 ≤ β u) (w : Wall F G car top (supp α) (supp β)) (a0 : supp α ≠ ∅) (b0 : supp β ≠ ∅) {ρ : ℝ} (ρ0 : 0 < ρ) (h1 : ∀ a, 0 ≤ α a) :
    ∃ a b, a ≤ b ∧ (∀ c, α c ≠ 0 → c = a ∨ c = b) ∧ (∀ c, B m β c ≠ 0 → c = a ∨ c = b) ∧ (a < b → α b = max 0 (α b + (1 + ρ) * B m β b - (1 + ρ) * ∑ u, β u)) := by
  rcases w with w | w | ⟨-, a, b, ab, -, w⟩
  · exact absurd w.1 b0
  · exact absurd w.1 a0
  · refine ⟨a, b, ab, fun c hc => ?_, fun c hc => ?_, fun lt => ?_⟩
    · have : c ∈ ({a, b} : Finset V) := by
        rcases w with w | w
        · exact mem_insert.2 (.inl (mem_singleton.1 (w.1 (mem_supp.2 hc))))
        · exact w.1 (mem_supp.2 hc)
      simpa using this
    · by_contra q
      rcases w with w | w
      · exact hc (B_out P w.2 (by simpa using q))
      · rw [B_top P w.2] at hc
        push Not at q; exact hc (ite_eq_right q.2)
    · rcases w with w | w
      · have z : α b = 0 := by by_contra k; exact lt.ne' (mem_singleton.1 (w.1 (mem_supp.2 k)))
        rw [z, max_eq_left]; nlinarith [B_le P h2 b]
      · rw [B_top P w.2, ite_eq_left rfl, add_sub_cancel_right, max_eq_right (h1 b)]

theorem wall_G (P : Data F G car top m) {α : Finset V} {β : Finset U} (w : Wall F G car top α β) : β ∈ G := by
  rcases w with w | w | w
  exacts [w.1 ▸ P.G0, w.2, w.1]

theorem edge_eq {a b a' b' x y : V} (xy : x ≠ y) (ab : a ≤ b) (ab' : a' ≤ b') (x1 : x = a ∨ x = b) (y1 : y = a ∨ y = b) (x2 : x = a' ∨ x = b') (y2 : y = a' ∨ y = b') : a = a' ∧ b = b' ∧ a ≠ b := by
  rcases lt_or_gt_of_ne xy with h | h <;> grind

/-- a point of the walls has one list of coordinates -/
theorem wall_inj (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {α α' : V → ℝ} {β β' : U → ℝ} (h1 : ∀ a, 0 ≤ α a) (h1' : ∀ a, 0 ≤ α' a) (h2 : ∀ u, 0 ≤ β u) (h2' : ∀ u, 0 ≤ β' u)
    (w : Wall F G car top (supp α) (supp β)) (w' : Wall F G car top (supp α') (supp β')) (t : ∑ a, α a + ∑ u, β u = ∑ a, α' a + ∑ u, β' u)
    (e : ∀ a, α a + (1 + ρ) * B m β a = α' a + (1 + ρ) * B m β' a) : α = α' ∧ β = β' := by
  have e1 : ∑ a, α a + (1 + ρ) * ∑ u, β u = ∑ a, α' a + (1 + ρ) * ∑ u, β' u := by
    rw [← B_sum P, ← B_sum P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => e a
  have tb : ∑ u, β u = ∑ u, β' u := by
    have : ρ * (∑ u, β u - ∑ u, β' u) = 0 := by linear_combination e1 - t
    linarith [(mul_eq_zero.1 this).resolve_left ρ0.ne']
  have ta : ∑ a, α a = ∑ a, α' a := by linarith
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have zero : ∀ {ι : Type} [Fintype ι] {f : ι → ℝ}, (∀ i, 0 ≤ f i) → (supp f = ∅ ↔ ∑ i, f i = 0) := fun hf => by
    rw [supp_empty, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf i]; simp
  have ea : α = α' := by
    by_cases a0 : supp α = ∅
    · have a0' : supp α' = ∅ := (zero h1').2 (ta ▸ (zero h1).1 a0)
      funext a; rw [supp_empty.1 a0, supp_empty.1 a0']
    by_cases b0 : supp β = ∅
    · have b0' : supp β' = ∅ := (zero h2').2 (tb ▸ (zero h2).1 b0)
      have z : ∀ {β : U → ℝ}, supp β = ∅ → ∀ a, B m β a = 0 := fun h a => Finset.sum_eq_zero fun u _ => by rw [supp_empty.1 h, zero_mul]
      funext a; simpa [z b0, z b0'] using e a
    have a0' : supp α' ≠ ∅ := fun h => a0 ((zero h1).2 (ta ▸ (zero h1').1 h))
    have b0' : supp β' ≠ ∅ := fun h => b0 ((zero h2).2 (tb ▸ (zero h2').1 h))
    obtain ⟨a, b, ab, s1, s2, s3⟩ := side P h2 w a0 b0 ρ0 h1
    obtain ⟨a', b', ab', s1', s2', s3'⟩ := side P h2' w' a0' b0' ρ0 h1'
    -- the coordinates are in both edges
    have in1 : ∀ c, α' c ≠ 0 → c = a ∨ c = b := fun c hc => by
      by_contra q; push Not at q
      have z1 : α c = 0 := by by_contra k; rcases s1 c k with h | h; exacts [q.1 h, q.2 h]
      have z2 : B m β c = 0 := by by_contra k; rcases s2 c k with h | h; exacts [q.1 h, q.2 h]
      have := e c; rw [z1, z2] at this
      exact hc (le_antisymm (by nlinarith [mul_nonneg r1.le (B_nn P h2' c)]) (h1' c))
    have in2 : ∀ c, α c ≠ 0 → c = a' ∨ c = b' := fun c hc => by
      by_contra q; push Not at q
      have z1 : α' c = 0 := by by_contra k; rcases s1' c k with h | h; exacts [q.1 h, q.2 h]
      have z2 : B m β' c = 0 := by by_contra k; rcases s2' c k with h | h; exacts [q.1 h, q.2 h]
      have := e c; rw [z1, z2] at this
      exact hc (le_antisymm (by nlinarith [mul_nonneg r1.le (B_nn P h2 c)]) (h1 c))
    by_cases k : ∃ x y, x ≠ y ∧ (x = a ∨ x = b) ∧ (y = a ∨ y = b) ∧ (x = a' ∨ x = b') ∧ (y = a' ∨ y = b')
    · obtain ⟨x, y, xy, x1, y1, x2, y2⟩ := k
      have q : a = a' ∧ b = b' ∧ a ≠ b := by
        exact edge_eq xy ab ab' x1 y1 x2 y2
      obtain ⟨rfl, rfl, ne⟩ := q
      have lt := lt_of_le_of_ne ab ne
      have eb : α b = α' b := by rw [s3 lt, s3' lt, e, tb]
      have sm : ∀ {f : V → ℝ}, (∀ c, f c ≠ 0 → c = a ∨ c = b) → ∑ c, f c = f a + f b := fun {f} hf => by
        rw [← Finset.sum_subset (subset_univ {a, b}) (fun c _ hc => by by_contra k; exact hc (by simpa using hf c k)), Finset.sum_pair ne]
      have ea : α a = α' a := by have := sm s1; have := sm s1'; linarith
      funext c
      by_cases hc : c = a ∨ c = b
      · rcases hc with rfl | rfl; exacts [ea, eb]
      · have z1 : α c = 0 := by by_contra k; exact hc (s1 c k)
        have z2 : α' c = 0 := by by_contra k; exact hc (s1' c k)
        rw [z1, z2]
    · push Not at k
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 a0
      have hx := mem_supp.1 hx
      have o1 : ∀ c, c ≠ x → α c = 0 := fun c hc => by
        by_contra q
        rcases k c x hc (s1 c q) (s1 x hx) with h
        have := h (in2 c q); rcases in2 x hx with r | r; exacts [this.1 r, this.2 r]
      have o2 : ∀ c, c ≠ x → α' c = 0 := fun c hc => by
        by_contra q
        rcases k c x hc (in1 c q) (s1 x hx) with h
        have := h (s1' c q); rcases in2 x hx with r | r; exacts [this.1 r, this.2 r]
      rw [Finset.sum_eq_single x (fun c _ hc => o1 c hc) (fun h => absurd (mem_univ _) h), Finset.sum_eq_single x (fun c _ hc => o2 c hc) (fun h => absurd (mem_univ _) h)] at ta
      funext c
      by_cases hc : c = x
      · rw [hc, ta]
      · rw [o1 c hc, o2 c hc]
  refine ⟨ea, inj' P h2 h2' (wall_G P w) (wall_G P w') fun a => ?_⟩
  have := e a; rw [ea] at this
  exact mul_left_cancel₀ r1.ne' (add_left_cancel this)

/-- the coordinates of the mean of the frustum over `A` -/
noncomputable def mean (ρ : ℝ) (A : Finset V) (a : V) : ℝ := if a ∈ A then (1 + ρ / 2) / 3 else 0

theorem mean_sum (ρ : ℝ) {A : Finset V} (hA : A.card = 3) : ∑ a, mean ρ A a = 1 + ρ / 2 := by
  unfold mean; rw [Finset.sum_ite_mem, univ_inter, Finset.sum_const, hA]; norm_num; ring

/-- each point of the walls is on a facet of the frustum over `A`, or outside it -/
theorem wall_facet (P : Data F G car top m) {ρ : ℝ} {α : V → ℝ} {β : U → ℝ} (w : Wall F G car top (supp α) (supp β)) {A : Finset V} (hA : A.card = 3) :
    ∑ u, β u = 0 ∨ ∑ a, α a = 0 ∨ ∃ c ∈ A, α c + (1 + ρ) * B m β c = 0 := by
  rcases w with w | w | ⟨-, a, b, -, -, w⟩
  · left; exact Finset.sum_eq_zero fun u _ => supp_empty.1 w.1 u
  · right; left; exact Finset.sum_eq_zero fun u _ => supp_empty.1 w.1 u
  · right; right
    obtain ⟨c, hc, h⟩ : ∃ c ∈ A, c ∉ ({a, b} : Finset V) := by
      by_contra k; push Not at k
      have := Finset.card_le_card (show A ⊆ {a, b} from k)
      have := Finset.card_le_two (a := a) (b := b); omega
    refine ⟨c, hc, ?_⟩
    have z1 : α c = 0 := by
      by_contra k
      rcases w with w | w
      · exact h (mem_insert.2 (.inl (mem_singleton.1 (w.1 (mem_supp.2 k)))))
      · exact h (w.1 (mem_supp.2 k))
    have z2 : B m β c = 0 := by
      rcases w with w | w
      · exact B_out P w.2 h
      · rw [B_top P w.2]; exact ite_eq_right fun q => h (by simp [q])
    rw [z1, z2]; ring

/-- the weight of the mean is the least possible at a point that is a mixture of the mean and of a point of the walls -/
theorem ray_le (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {α α' : V → ℝ} {β β' : U → ℝ} (h1' : ∀ a, 0 ≤ α' a) (h2' : ∀ u, 0 ≤ β' u) (w : Wall F G car top (supp α) (supp β)) {A : Finset V} (hA : A.card = 3) {s s' : ℝ}
    (t : ∑ a, α a + ∑ u, β u + s = 1) (t' : ∑ a, α' a + ∑ u, β' u + s' = 1) (e : ∀ a, α a + (1 + ρ) * B m β a + s * mean ρ A a = α' a + (1 + ρ) * B m β' a + s' * mean ρ A a) : s' ≤ s := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have e1 : ∑ a, α a + (1 + ρ) * ∑ u, β u + s * (1 + ρ / 2) = ∑ a, α' a + (1 + ρ) * ∑ u, β' u + s' * (1 + ρ / 2) := by
    rw [← B_sum P, ← B_sum P, ← mean_sum ρ hA, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => e a
  have n1 : 0 ≤ ∑ a, α' a := Finset.sum_nonneg fun a _ => h1' a
  have n2 : 0 ≤ ∑ u, β' u := Finset.sum_nonneg fun a _ => h2' a
  rcases wall_facet P (ρ := ρ) w hA with q | q | ⟨c, hc, q⟩
  · have : ρ * (s - s') = 2 * ρ * ∑ u, β' u := by rw [q] at e1 t; linear_combination 2 * e1 - 2 * t + 2 * t'
    have : 0 ≤ ρ * (s - s') := by rw [this]; positivity
    linarith [nonneg_of_mul_nonneg_right this ρ0]
  · have : ρ * (s - s') = 2 * ρ * ∑ a, α' a := by rw [q] at e1 t; linear_combination (-2) * e1 + 2 * (1 + ρ) * t - 2 * (1 + ρ) * t'
    have : 0 ≤ ρ * (s - s') := by rw [this]; positivity
    linarith [nonneg_of_mul_nonneg_right this ρ0]
  · have ec := e c
    rw [q, mean, ite_eq_left hc] at ec
    have : 0 ≤ (1 + ρ / 2) / 3 * (s - s') := by
      have := add_nonneg (h1' c) (mul_nonneg r1.le (B_nn P h2' c)); linarith
    linarith [nonneg_of_mul_nonneg_right this (by positivity : 0 < (1 + ρ / 2) / 3)]

/-- the coordinate `a` of the point with the weights `α, β, γ` -/
noncomputable def pt (ρ : ℝ) (m : U → V → ℝ) (α : V → ℝ) (β : U → ℝ) (γ : Finset V → ℝ) (a : V) : ℝ := α a + (1 + ρ) * B m β a + ∑ A, γ A * mean ρ A a

theorem gam_one {γ : Finset V → ℝ} {A : Finset V} (h : supp γ = {A}) : (∑ X, γ X = γ A) ∧ ∀ f : Finset V → ℝ, ∑ X, γ X * f X = γ A * f A := by
  have z : ∀ X, X ≠ A → γ X = 0 := fun X hX => by by_contra k; have := mem_supp.2 k; rw [h, mem_singleton] at this; exact hX this
  exact ⟨Finset.sum_eq_single A (fun X _ hX => z X hX) (fun h => absurd (mem_univ _) h), fun f => Finset.sum_eq_single A (fun X _ hX => by rw [z X hX, zero_mul]) (fun h => absurd (mem_univ _) h)⟩

/-- **A point of the collar has one list of weights.** -/
theorem table_inj (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {α α' : V → ℝ} {β β' : U → ℝ} {γ γ' : Finset V → ℝ} (h1 : ∀ a, 0 ≤ α a) (h1' : ∀ a, 0 ≤ α' a) (h2 : ∀ u, 0 ≤ β u) (h2' : ∀ u, 0 ≤ β' u) (h3 : ∀ A, 0 ≤ γ A) (h3' : ∀ A, 0 ≤ γ' A)
    (w : Table F G car top (supp α) (supp β) (supp γ)) (w' : Table F G car top (supp α') (supp β') (supp γ')) (t : ∑ a, α a + ∑ u, β u + ∑ A, γ A = 1) (t' : ∑ a, α' a + ∑ u, β' u + ∑ A, γ' A = 1)
    (e : ∀ a, pt ρ m α β γ a = pt ρ m α' β' γ' a) : α = α' ∧ β = β' ∧ γ = γ' := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  -- no mixture with a mean is a point of the walls
  have no : ∀ {α α' : V → ℝ} {β β' : U → ℝ} {γ γ' : Finset V → ℝ} {A : Finset V}, (∀ a, 0 ≤ α' a) → (∀ u, 0 ≤ β' u) → (∀ A, 0 ≤ γ' A) → Wall F G car top (supp α) (supp β) → supp γ = ∅ → A.card = 3 → supp γ' = {A} →
      ∑ a, α a + ∑ u, β u + ∑ A, γ A = 1 → ∑ a, α' a + ∑ u, β' u + ∑ A, γ' A = 1 → (∀ a, pt ρ m α β γ a = pt ρ m α' β' γ' a) → False := by
    intro α α' β β' γ γ' A h1' h2' h3' w g hA g' t t' e
    have z := supp_empty.1 g
    have ne : γ' A ≠ 0 := mem_supp.1 (g' ▸ mem_singleton_self A)
    have := ray_le P ρ0 (s := 0) (s' := γ' A) h1' h2' w hA (by simpa [z] using t) (by rw [← (gam_one g').1]; exact t') (fun a => by
      have := e a; unfold pt at this; rw [(gam_one g').2 fun X => mean ρ X a] at this; simpa [z] using this)
    exact ne (le_antisymm this (h3' A))
  obtain ⟨w, g⟩ := w
  obtain ⟨w', g'⟩ := w'
  rcases g with g | ⟨A, -, hA, g, gα, gβ⟩ <;> rcases g' with g' | ⟨A', -, hA', g', gα', gβ'⟩
  · have z := supp_empty.1 g; have z' := supp_empty.1 g'
    obtain ⟨a, b⟩ := wall_inj P ρ0 h1 h1' h2 h2' w w' (by simp only [z, z', Finset.sum_const_zero, add_zero] at t t'; linarith) fun a => by simpa [pt, z, z'] using e a
    exact ⟨a, b, funext fun X => by rw [z, z']⟩
  · exact (no h1' h2' h3' w g hA' g' t t' e).elim
  · exact (no h1 h2 h3 w' g' hA g t' t fun a => (e a).symm).elim
  · have ne : 0 < γ A := lt_of_le_of_ne (h3 A) (Ne.symm (mem_supp.1 (g ▸ mem_singleton_self A)))
    have ne' : 0 < γ' A' := lt_of_le_of_ne (h3' A') (Ne.symm (mem_supp.1 (g' ▸ mem_singleton_self A')))
    -- the triangle is the set of the positive coordinates
    have tri : ∀ {α : V → ℝ} {β : U → ℝ} {γ : Finset V → ℝ} {A : Finset V}, (∀ a, 0 ≤ α a) → (∀ u, 0 ≤ β u) → supp γ = {A} → 0 < γ A → supp α ⊆ A → (∀ u ∈ supp β, car u ⊆ A) → ∀ a, a ∈ A ↔ pt ρ m α β γ a ≠ 0 := by
      intro α β γ A h1 h2 g ne gα gβ a
      unfold pt; rw [(gam_one g).2 fun X => mean ρ X a, mean]
      constructor
      · intro ha; rw [ite_eq_left ha]
        have := h1 a; have := mul_nonneg r1.le (B_nn P h2 a); have : 0 < γ A * ((1 + ρ / 2) / 3) := by positivity
        linarith
      · intro h; by_contra ha
        have z : α a = 0 := by by_contra k; exact ha (gα (mem_supp.2 k))
        exact h (by rw [ite_eq_right ha, z, B_out P gβ ha]; ring)
    obtain rfl : A = A' := by ext a; rw [tri h1 h2 g ne gα gβ, tri h1' h2' g' ne' gα' gβ', e]
    have e' : ∀ a, α a + (1 + ρ) * B m β a + γ A * mean ρ A a = α' a + (1 + ρ) * B m β' a + γ' A * mean ρ A a := fun a => by
      have := e a; unfold pt at this; rwa [(gam_one g).2 fun X => mean ρ X a, (gam_one g').2 fun X => mean ρ X a] at this
    rw [(gam_one g).1] at t; rw [(gam_one g').1] at t'
    have s : γ A = γ' A := le_antisymm (ray_le P ρ0 h1 h2 w' hA t' t fun a => (e' a).symm) (ray_le P ρ0 h1' h2' w hA t t' e')
    obtain ⟨a, b⟩ := wall_inj P ρ0 h1 h1' h2 h2' w w' (by linarith) fun a => by have := e' a; rw [s] at this; exact add_right_cancel this
    refine ⟨a, b, funext fun X => ?_⟩
    by_cases hX : X = A
    · rw [hX, s]
    · have z1 : γ X = 0 := by by_contra k; have := mem_supp.2 k; rw [g, mem_singleton] at this; exact hX this
      have z2 : γ' X = 0 := by by_contra k; have := mem_supp.2 k; rw [g', mem_singleton] at this; exact hX this
      rw [z1, z2]

/-- the outer division covers, for each total weight -/
theorem cov' (P : Data F G car top m) {η : V → ℝ} (h : ∀ a, 0 ≤ η a) (s : supp η ∈ F) (t : 0 < ∑ a, η a) : ∃ β : U → ℝ, (∀ u, 0 ≤ β u) ∧ supp β ∈ G ∧ ∀ a, B m β a = η a := by
  have i := inv_pos.2 t
  obtain ⟨β, h1, h2, h3⟩ := P.cov (fun a => (∑ a, η a)⁻¹ * η a) (fun a => mul_nonneg i.le (h a)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ t.ne']) (by rwa [supp_smul i.ne'])
  refine ⟨fun u => (∑ a, η a) * β u, fun u => mul_nonneg t.le (h1 u), by rwa [supp_smul t.ne'], fun a => ?_⟩
  unfold B; simp only [mul_assoc, ← Finset.mul_sum]; rw [h3, mul_inv_cancel_left₀ t.ne']

/-- the walls cover the points with two equal bounds or with at most two coordinates -/
theorem wall_cov (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {y : V → ℝ} (h : ∀ a, 0 ≤ y a) (s : supp y ∈ F) (l : 1 ≤ ∑ a, y a) (r : ∑ a, y a ≤ 1 + ρ) (q : ∑ a, y a = 1 ∨ ∑ a, y a = 1 + ρ ∨ (supp y).card ≤ 2) :
    ∃ (α : V → ℝ) (β : U → ℝ), (∀ a, 0 ≤ α a) ∧ (∀ u, 0 ≤ β u) ∧ Wall F G car top (supp α) (supp β) ∧ ∑ a, α a + ∑ u, β u = 1 ∧ ∀ a, α a + (1 + ρ) * B m β a = y a := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have se : supp (fun _ : U => (0 : ℝ)) = ∅ := supp_empty.2 fun _ => rfl
  by_cases q1 : ∑ a, y a = 1
  · exact ⟨y, fun _ => 0, h, fun _ => le_rfl, .inl ⟨se, s⟩, by simp [q1], fun a => by simp [B]⟩
  by_cases q2 : ∑ a, y a = 1 + ρ
  · obtain ⟨β, h1, h2, h3⟩ := cov' P (η := fun a => (1 + ρ)⁻¹ * y a) (fun a => mul_nonneg (inv_pos.2 r1).le (h a)) (by rwa [supp_smul (inv_pos.2 r1).ne']) (by rw [← Finset.mul_sum, q2, inv_mul_cancel₀ r1.ne']; exact one_pos)
    refine ⟨fun _ => 0, β, fun _ => le_rfl, h1, .inr (.inl ⟨supp_empty.2 fun _ => rfl, h2⟩), ?_, fun a => by rw [h3, zero_add, mul_inv_cancel_left₀ r1.ne']⟩
    rw [← B_sum P]; simp only [h3]; rw [← Finset.mul_sum, q2, inv_mul_cancel₀ r1.ne']; simp
  have q := (q.resolve_left q1).resolve_left q2
  have l := lt_of_le_of_ne l (Ne.symm q1)
  have r := lt_of_le_of_ne r q2
  -- the edge
  obtain ⟨a, b, ab, hs⟩ : ∃ a b, a ≤ b ∧ supp y = {a, b} := by
    have : (supp y).card ≠ 0 := fun k => by
      have := supp_empty.1 (card_eq_zero.1 k); simp [this] at l; linarith
    rcases (by omega : (supp y).card = 1 ∨ (supp y).card = 2) with k | k
    · obtain ⟨a, ha⟩ := card_eq_one.1 k; exact ⟨a, a, le_rfl, by rw [ha]; simp⟩
    · obtain ⟨a, b, -, hab⟩ := card_eq_two.1 k
      rcases le_total a b with h | h
      exacts [⟨a, b, h, hab⟩, ⟨b, a, h, by rw [hab, Finset.pair_comm]⟩]
  have out : ∀ c, c ≠ a → c ≠ b → y c = 0 := fun c h1 h2 => by by_contra k; have := mem_supp.2 k; rw [hs] at this; simp [h1, h2] at this
  set t := (∑ a, y a - 1) / ρ with ht
  have t0 : 0 < t := div_pos (by linarith) ρ0
  have t1 : t < 1 := (div_lt_one ρ0).2 (by linarith)
  have st : ∑ a, y a = 1 + ρ * t := by rw [ht]; field_simp; ring
  by_cases k : (1 + ρ) * t ≤ y b
  · refine ⟨fun c => y c - if c = b then (1 + ρ) * t else 0, fun u => if u = top b then t else 0, fun c => ?_, fun u => ?_, .inr (.inr ⟨?_, a, b, ab, hs ▸ s, .inr ⟨fun c hc => ?_, fun u hu => ?_⟩⟩), ?_, fun c => ?_⟩
    · dsimp only; split_ifs with hc
      · rw [hc]; linarith
      · rw [sub_zero]; exact h c
    · dsimp only; split_ifs; exacts [t0.le, le_rfl]
    · refine P.Gd _ (P.tp b).2 _ fun u hu => ?_
      by_contra q; exact mem_supp.1 hu (ite_eq_right (by simpa using q))
    · by_contra q; simp at q
      exact mem_supp.1 hc (by show y c - _ = 0; rw [out c q.1 q.2, ite_eq_right q.2, sub_zero])
    · by_contra q; exact mem_supp.1 hu (ite_eq_right (by simpa using q))
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; rw [st]; ring
    · have : B m (fun u => if u = top b then t else 0) c = if c = b then t else 0 := by
        rw [B_top P (b := b) fun u hu => by by_contra q; exact mem_supp.1 hu (ite_eq_right (by simpa using q)), Finset.sum_ite_eq']; simp
      show y c - _ + (1 + ρ) * B m _ c = y c
      rw [this]; split_ifs <;> ring
  · push Not at k
    have ne : a ≠ b := by
      rintro rfl
      rw [Finset.sum_eq_single a (fun c _ hc => out c hc hc) (fun h => absurd (mem_univ _) h)] at st
      nlinarith
    have sm : ∑ c, y c = y a + y b := by
      rw [← Finset.sum_subset (subset_univ {a, b}) (fun c _ hc => by simp at hc; exact out c hc.1 hc.2), Finset.sum_pair ne]
    have rt : 0 < (1 + ρ) * t := mul_pos r1 t0
    let η : V → ℝ := fun c => (1 + ρ)⁻¹ * (y c - if c = a then 1 - t else 0)
    have η0 : ∀ c, 0 ≤ η c := fun c => mul_nonneg (inv_pos.2 r1).le (by
      split_ifs with hc
      · rw [hc]; nlinarith
      · rw [sub_zero]; exact h c)
    have ηs : ∑ c, η c = t := by
      show ∑ c, (1 + ρ)⁻¹ * _ = t
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', st, inv_mul_eq_iff_eq_mul₀ r1.ne']; simp; ring
    have ηu : supp η ⊆ {a, b} := fun c hc => by
      by_contra q; simp at q
      exact mem_supp.1 hc (by show _ * (y c - _) = 0; rw [out c q.1 q.2, ite_eq_right q.1]; ring)
    obtain ⟨β, h1, h2, h3⟩ := cov' P η0 (P.Fd _ s _ (hs ▸ ηu)) (by rw [ηs]; exact t0)
    refine ⟨fun c => if c = a then 1 - t else 0, β, fun c => ?_, h1, .inr (.inr ⟨h2, a, b, ab, hs ▸ s, .inl ⟨fun c hc => ?_, fun u hu c hc => ?_⟩⟩), ?_, fun c => ?_⟩
    · dsimp only; split_ifs; exacts [by linarith, le_rfl]
    · by_contra q; exact mem_supp.1 hc (ite_eq_right (by simpa using q))
    · exact ηu (mem_supp.2 (by rw [← h3]; exact (B_pos P h1 hu hc).ne'))
    · rw [← B_sum P]; simp only [h3]; rw [ηs, Finset.sum_ite_eq']; simp
    · show _ + (1 + ρ) * B m β c = y c
      rw [h3, mul_inv_cancel_left₀ r1.ne']; ring

/-- **The simplices cover the collar**, and the simplices that meet the part over a face are carried by this face. -/
theorem table_cov (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {z : V → ℝ} (h : ∀ a, 0 ≤ z a) (s : supp z ∈ F) (l : 1 ≤ ∑ a, z a) (r : ∑ a, z a ≤ 1 + ρ) :
    ∃ (α : V → ℝ) (β : U → ℝ) (γ : Finset V → ℝ), (∀ a, 0 ≤ α a) ∧ (∀ u, 0 ≤ β u) ∧ (∀ A, 0 ≤ γ A) ∧ Table F G car top (supp α) (supp β) (supp γ) ∧ ∑ a, α a + ∑ u, β u + ∑ A, γ A = 1 ∧ ∀ a, pt ρ m α β γ a = z a := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have se : supp (fun _ : Finset V => (0 : ℝ)) = ∅ := supp_empty.2 fun _ => rfl
  by_cases q : ∑ a, z a = 1 ∨ ∑ a, z a = 1 + ρ ∨ (supp z).card ≤ 2
  · obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := wall_cov P ρ0 h s l r q
    exact ⟨α, β, fun _ => 0, h1, h2, fun _ => le_rfl, ⟨h3, .inl se⟩, by simpa using h4, fun a => by simpa [pt] using h5 a⟩
  push Not at q
  obtain ⟨q1, q2, q3⟩ := q
  have hA : (supp z).card = 3 := le_antisymm (P.F3 _ s) q3
  set A := supp z with hAz
  have l := lt_of_le_of_ne l (Ne.symm q1)
  have r := lt_of_le_of_ne r q2
  have zA : ∀ a ∈ A, 0 < z a := fun a ha => lt_of_le_of_ne (h a) (Ne.symm (mem_supp.1 ha))
  have zO : ∀ a, a ∉ A → z a = 0 := fun a ha => by by_contra k; exact ha (mem_supp.2 k)
  have M0 : 0 < (1 + ρ / 2) / 3 := by positivity
  -- the ray from the mean through the point
  let X : Finset ℝ := A.image (fun a => z a / ((1 + ρ / 2) / 3)) ∪ {(∑ a, z a - 1) / (ρ / 2), (1 + ρ - ∑ a, z a) / (ρ / 2)}
  have Xne : X.Nonempty := ⟨(∑ a, z a - 1) / (ρ / 2), by simp [X]⟩
  set t := X.min' Xne with ht
  have b1 : ∀ a ∈ A, t * ((1 + ρ / 2) / 3) ≤ z a := fun a ha => (le_div_iff₀ M0).1 (X.min'_le _ (mem_union_left _ (mem_image_of_mem _ ha)))
  have b2 : t * (ρ / 2) ≤ ∑ a, z a - 1 := (le_div_iff₀ (by positivity)).1 (X.min'_le _ (by simp [X]))
  have b3 : t * (ρ / 2) ≤ 1 + ρ - ∑ a, z a := (le_div_iff₀ (by positivity)).1 (X.min'_le _ (by simp [X]))
  have eq : (∃ a ∈ A, z a = t * ((1 + ρ / 2) / 3)) ∨ ∑ a, z a - 1 = t * (ρ / 2) ∨ 1 + ρ - ∑ a, z a = t * (ρ / 2) := by
    have := X.min'_mem Xne
    rw [← ht] at this
    simp only [X, mem_union, mem_image, mem_insert, mem_singleton] at this
    rcases this with ⟨a, ha, k⟩ | k | k
    · left; exact ⟨a, ha, by rw [← k]; field_simp⟩
    · right; left; rw [k]; field_simp
    · right; right; rw [k]; field_simp
  have t0 : 0 < t := by
    rcases eq with ⟨a, ha, k⟩ | k | k
    · exact pos_of_mul_pos_left (k ▸ zA a ha) M0.le
    · exact pos_of_mul_pos_left (show 0 < t * (ρ / 2) by linarith) (by positivity)
    · exact pos_of_mul_pos_left (show 0 < t * (ρ / 2) by linarith) (by positivity)
  have t1 : t ≤ 1 := by nlinarith
  have ms := mean_sum ρ hA
  have gs : supp (fun X : Finset V => if X = A then t else 0) = {A} := by
    ext Y; rw [mem_supp, mem_singleton]; by_cases k : Y = A <;> simp [k, t0.ne']
  have g0 : ∀ Y : Finset V, 0 ≤ (if Y = A then t else 0 : ℝ) := fun Y => by split_ifs; exacts [t0.le, le_rfl]
  have zm : ∀ a, t * mean ρ A a ≤ z a := fun a => by
    unfold mean; split_ifs with ha
    · exact b1 a ha
    · rw [mul_zero]; exact h a
  rcases t1.eq_or_lt with t1 | t1
  · -- the point is the mean
    have sz : ∑ a, z a = 1 + ρ / 2 := by rw [t1] at b2 b3; linarith
    have ez : ∀ a, z a = mean ρ A a := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := fun a => z a - mean ρ A a) fun a _ => by have := zm a; rw [t1, one_mul] at this; linarith).1 (by rw [Finset.sum_sub_distrib, sz, ms, sub_self])
      exact fun a => sub_eq_zero.1 (this a (mem_univ a))
    refine ⟨fun _ => 0, fun _ => 0, fun X => if X = A then t else 0, fun _ => le_rfl, fun _ => le_rfl, g0, ⟨.inl ⟨supp_empty.2 fun _ => rfl, by rw [supp_empty.2 fun _ => rfl]; exact P.F0⟩, .inr ⟨A, s, hA, gs, ?_, fun u hu => absurd rfl ((mem_supp (f := fun _ : U => (0 : ℝ))).1 hu)⟩⟩, ?_, fun a => ?_⟩
    · rw [supp_empty.2 fun _ => rfl]; exact empty_subset _
    · rw [(gam_one gs).1]; simp [t1]
    · unfold pt; rw [(gam_one gs).2 fun X => mean ρ X a]; simp [B, t1, ez]
  · have o1 : 0 < 1 - t := by linarith
    let y : V → ℝ := fun a => (1 - t)⁻¹ * (z a - t * mean ρ A a)
    have y0 : ∀ a, 0 ≤ y a := fun a => mul_nonneg (inv_pos.2 o1).le (by linarith [zm a])
    have ys : (1 - t) * ∑ a, y a = ∑ a, z a - t * (1 + ρ / 2) := by
      show (1 - t) * ∑ a, (1 - t)⁻¹ * _ = _
      rw [← Finset.mul_sum, mul_inv_cancel_left₀ o1.ne', Finset.sum_sub_distrib, ← Finset.mul_sum, ms]
    have yA : supp y ⊆ A := fun a ha => by
      by_contra k; exact mem_supp.1 ha (by show _ * (z a - t * mean ρ A a) = 0; rw [zO a k, mean, ite_eq_right k]; ring)
    obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := wall_cov P ρ0 y0 (P.Fd _ s _ yA) (by by_contra k; push Not at k; nlinarith) (by by_contra k; push Not at k; nlinarith) (by
      rcases eq with ⟨a, ha, k⟩ | k | k
      · right; right
        have : supp y ⊂ A := (Finset.ssubset_iff_of_subset yA).2 ⟨a, ha, fun q => mem_supp.1 q (by show _ * (z a - t * mean ρ A a) = 0; rw [mean, ite_eq_left ha, k]; ring)⟩
        have := Finset.card_lt_card this; omega
      · left; apply mul_left_cancel₀ o1.ne'; rw [ys]; linarith
      · right; left; apply mul_left_cancel₀ o1.ne'; rw [ys]; linarith)
    refine ⟨fun a => (1 - t) * α a, fun u => (1 - t) * β u, fun X => if X = A then t else 0, fun a => mul_nonneg o1.le (h1 a), fun u => mul_nonneg o1.le (h2 u), g0, ⟨by rwa [supp_smul o1.ne', supp_smul o1.ne'], .inr ⟨A, s, hA, gs, ?_, ?_⟩⟩, ?_, fun a => ?_⟩
    · rw [supp_smul o1.ne']
      refine fun a ha => yA (mem_supp.2 ?_)
      have := lt_of_le_of_ne (h1 a) (Ne.symm (mem_supp.1 ha)); have := mul_nonneg r1.le (B_nn P h2 a); rw [← h5]; linarith
    · rw [supp_smul o1.ne']
      refine fun u hu a ha => yA (mem_supp.2 ?_)
      have := h1 a; have := mul_pos r1 (B_pos P h2 hu ha); rw [← h5]; linarith
    · rw [(gam_one gs).1, ← Finset.mul_sum, ← Finset.mul_sum]; simp; linear_combination (1 - t) * h4
    · unfold pt; rw [(gam_one gs).2 fun X => mean ρ X a]
      have b : B m (fun u => (1 - t) * β u) a = (1 - t) * B m β a := by unfold B; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      have k := h5 a
      have k' : (1 - t) * y a = z a - t * mean ρ A a := mul_inv_cancel_left₀ o1.ne' _
      rw [b, ite_eq_left rfl]; linear_combination (1 - t) * k + k'

/-- the simplices that a point needs are carried by the face of the point -/
theorem carried (P : Data F G car top m) {ρ : ℝ} (ρ0 : 0 < ρ) {α : V → ℝ} {β : U → ℝ} {γ : Finset V → ℝ} (h1 : ∀ a, 0 ≤ α a) (h2 : ∀ u, 0 ≤ β u) (h3 : ∀ A, 0 ≤ γ A) {A : Finset V} (hA : ∀ a, pt ρ m α β γ a ≠ 0 → a ∈ A) :
    supp α ⊆ A ∧ (∀ u ∈ supp β, car u ⊆ A) ∧ ∀ X ∈ supp γ, X ⊆ A := by
  have r1 : (0 : ℝ) < 1 + ρ := by linarith
  have mn : ∀ (X : Finset V) a, 0 ≤ mean ρ X a := fun X a => by unfold mean; split_ifs; exacts [by positivity, le_rfl]
  have g : ∀ a, 0 ≤ ∑ X, γ X * mean ρ X a := fun a => Finset.sum_nonneg fun X _ => mul_nonneg (h3 X) (mn X a)
  have b := fun a => mul_nonneg r1.le (B_nn P h2 a)
  refine ⟨fun a ha => hA a ?_, fun u hu a ha => hA a ?_, fun X hX a ha => hA a ?_⟩ <;> unfold pt
  · have := lt_of_le_of_ne (h1 a) (Ne.symm (mem_supp.1 ha)); linarith [b a, g a]
  · linarith [h1 a, mul_pos r1 (B_pos P h2 hu ha), g a]
  · have mp : 0 < mean ρ X a := by unfold mean; rw [ite_eq_left ha]; positivity
    have : 0 < ∑ X, γ X * mean ρ X a := Finset.sum_pos' (fun X _ => mul_nonneg (h3 X) (mn X a)) ⟨X, mem_univ X, mul_pos (lt_of_le_of_ne (h3 X) (Ne.symm (mem_supp.1 hX))) mp⟩
    linarith [h1 a, b a]

end MarkedFacets.Remarks.Collar
