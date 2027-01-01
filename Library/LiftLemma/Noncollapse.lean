/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Obstruction

/-!
# Positive weights never collapse a facet

=== HAND PROOF
The obstruction is in `Library/LiftLemma/Obstruction.lean`. Let `f` be harmonic for positive weights at all vertices outside the triangle `t`, and not zero on all of `t`.
(1) Each vertex with `f > 0` is joined inside `P = {f > 0}` to a vertex of `t` (maximum principle); the three vertices of `t` are adjacent, so `P` is joined. The same for `N = {f < 0}`.
(2) If `f >= 0`, a zero outside `t` forces all its neighbours to be zero; after deletion of the at most two zeros in `t` the graph is joined, so `f` would be zero at a vertex of `t` where it is not.
(3) If `P` and `N` are not empty, a zero with a neighbour that is not zero has neighbours in `P` and in `N`. A component `B` of the other zeros has at least three outer neighbours (three-connected), which contradicts `no_three_sets`. So all
zeros have neighbours in `P` and in `N`, and three zeros in one facet contradict `no_facet_triple`.
-/

@[expose] public section

open Relation Finset

namespace LiftLemma

variable {I Φ : Type} {W : Web I Φ}

/-- The graph stays joined when at most two vertices are removed. -/
def Web.ThreeConnected (W : Web I Φ) : Prop := ∀ S : Finset I, S.card ≤ 2 → ∀ a b, a ∉ S → b ∉ S → W.Joined {x | x ∉ S} a b

/-- Positive symmetric weights on the edges. -/
structure Web.Weight (W : Web I Φ) (w : I → I → ℝ) : Prop where
  symm : ∀ i j, w i j = w j i
  pos : ∀ i j, W.Adj i j → 0 < w i j
  zero : ∀ i j, ¬ W.Adj i j → w i j = 0

/-- `f` is harmonic at all vertices outside `t`. -/
def Harm [Fintype I] (w : I → I → ℝ) (t : Fin 3 → I) (f : I → ℝ) : Prop := ∀ i, (∀ d, i ≠ t d) → ∑ j, w i j * (f j - f i) = 0

theorem Joined.symm {P : Set I} {a b : I} (ha : a ∈ P) (h : W.Joined P a b) : W.Joined P b a ∧ b ∈ P := by
  induction h with
  | refl => exact ⟨.refl, ha⟩
  | tail _ s ih => exact ⟨ReflTransGen.head ⟨W.symm s.1, ih.2⟩ ih.1, s.2⟩

theorem Joined.trans {P : Set I} {a b c : I} (h : W.Joined P a b) (h' : W.Joined P b c) : W.Joined P a c := ReflTransGen.trans h h'

section

variable [Fintype I] {w : I → I → ℝ} (hw : W.Weight w) {t : Fin 3 → I} {f : I → ℝ}

include hw

theorem max_nbr {i : I} (h : ∑ j, w i j * (f j - f i) = 0) (m : ∀ j, W.Adj i j → f j ≤ f i) : ∀ j, W.Adj i j → f j = f i := fun j hj => by
  have le : ∀ j ∈ univ, w i j * (f j - f i) ≤ 0 := fun j _ => by
    by_cases a : W.Adj i j
    · exact mul_nonpos_of_nonneg_of_nonpos (hw.pos i j a).le (sub_nonpos.2 (m j a))
    · rw [hw.zero i j a, zero_mul]
  have := (sum_eq_zero_iff_of_nonpos le).1 h j (mem_univ j)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hw.pos i j hj).ne'
  · linarith

theorem min_nbr {i : I} (h : ∑ j, w i j * (f j - f i) = 0) (m : ∀ j, W.Adj i j → f i ≤ f j) : ∀ j, W.Adj i j → f j = f i := fun j hj => by
  have := max_nbr hw (f := fun x => - f x) (i := i) (by
    have e : ∀ j, w i j * (- f j - - f i) = - (w i j * (f j - f i)) := fun j => by ring
    simp only [e, sum_neg_distrib, h, neg_zero]) (fun j hj => neg_le_neg (m j hj)) j hj
  linarith

omit hw in
theorem Harm.neg (h : Harm w t f) : Harm w t fun x => - f x := fun i hi => by
  have e : ∀ j, w i j * (- f j - - f i) = - (w i j * (f j - f i)) := fun j => by ring
  simp only [e, sum_neg_distrib, h i hi, neg_zero]

variable (c3 : W.ThreeConnected)

include c3

theorem pos_reaches (h : Harm w t f) {i : I} (hi : 0 < f i) : ∃ d, 0 < f (t d) ∧ W.Joined {x | 0 < f x} i (t d) := by
  classical
  let C : Finset I := univ.filter fun j => 0 < f j ∧ W.Joined {x | 0 < f x} i j
  obtain ⟨m, hm, mx⟩ := exists_max_image C f ⟨i, by simp [C, hi]; exact .refl⟩
  simp only [C, mem_filter, mem_univ, true_and] at hm mx
  by_contra n; push Not at n
  have key : ∀ y, W.Joined {x | x ∉ (∅ : Finset I)} m y → f y = f m ∧ W.Joined {x | 0 < f x} i y := fun y hy => by
    induction hy with
    | refl => exact ⟨rfl, hm.2⟩
    | @tail x y _ s ih =>
      have xp : 0 < f x := ih.1 ▸ hm.1
      have xt : ∀ d, x ≠ t d := fun d e => n d (e ▸ xp) (e ▸ ih.2)
      have up : ∀ j, W.Adj x j → f j ≤ f x := fun j hj => by
        by_cases q : 0 < f j
        · rw [ih.1]; exact mx j ⟨q, ih.2.tail ⟨hj, q⟩⟩
        · linarith
      have e := max_nbr hw (h x xt) up y s.1
      exact ⟨e.trans ih.1, ih.2.tail ⟨s.1, show 0 < f y by rw [e]; exact xp⟩⟩
  have := key (t 0) (c3 ∅ (by simp) m (t 0) (by simp) (by simp))
  exact n 0 (this.1 ▸ hm.1) this.2

variable (ta : ∀ d e, d ≠ e → W.Adj (t d) (t e))

include ta

theorem pos_conn (h : Harm w t f) : W.Conn {x | 0 < f x} := fun i hi j hj => by
  obtain ⟨d, hd, pd⟩ := pos_reaches hw c3 h hi
  obtain ⟨e, he, pe⟩ := pos_reaches hw c3 h hj
  have pe := (Joined.symm hj pe).1
  by_cases de : d = e
  · subst de; exact Joined.trans pd pe
  · exact Joined.trans (pd.tail ⟨ta d e de, he⟩) pe

omit ta in
theorem nonneg_of (h : Harm w t f) (ht : ∀ d, 0 ≤ f (t d)) (i : I) : 0 ≤ f i := by
  by_contra n; push Not at n
  obtain ⟨d, hd, _⟩ := pos_reaches hw c3 h.neg (i := i) (by simpa using n)
  have hd' : 0 < - f (t d) := hd; linarith [ht d]

omit ta in
theorem pos_of (h : Harm w t f) (ht : ∀ d, 0 ≤ f (t d)) (hn : ∃ d, f (t d) ≠ 0) {i : I} (hi : ∀ d, i ≠ t d) : 0 < f i := by
  classical
  have nn := nonneg_of hw c3 h ht
  refine lt_of_le_of_ne (nn i) fun z => ?_
  obtain ⟨d, hd⟩ := hn
  let S : Finset I := (univ.filter fun e => f (t e) = 0).image t
  have cS : S.card ≤ 2 := by
    refine card_image_le.trans ?_
    have : (univ.filter fun e => f (t e) = 0) ⊆ univ.erase d := fun e he => by
      rw [mem_filter] at he
      exact mem_erase.2 ⟨fun q => hd (q ▸ he.2), mem_univ _⟩
    exact (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ _)]; simp)
  have iS : i ∉ S := fun q => by obtain ⟨e, _, he⟩ := mem_image.1 q; exact hi e he.symm
  have dS : t d ∉ S := fun q => by
    obtain ⟨e, h1, he⟩ := mem_image.1 q
    exact hd (he ▸ (mem_filter.1 h1).2)
  have key : ∀ y, W.Joined {x | x ∉ S} i y → f y = 0 ∧ y ∉ S := fun y hy => by
    induction hy with
    | refl => exact ⟨z.symm, iS⟩
    | @tail x y _ s ih =>
      refine ⟨?_, s.2⟩
      rw [min_nbr hw (h x fun e q => ih.2 (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, q ▸ ih.1⟩, q.symm⟩)) (fun j _ => by rw [ih.1]; exact nn j) y s.1, ih.1]
  exact hd (key _ (c3 S cS i (t d) iS dS)).1

variable (S : W.Spherical) (deg : ∀ b, ∃ a c, W.Adj b a ∧ W.Adj b c ∧ a ≠ c)

include S deg

/-- **No facet triple collapses.** -/
theorem noncollapse (h : Harm w t f) (hn : ∃ d, f (t d) ≠ 0) {z : Fin 3 → I} (zi : Function.Injective z) {H : Φ} (zH : ∀ j, W.At (z j) H) : ∃ j, f (z j) ≠ 0 := by
  classical
  by_contra zz; push Not at zz
  -- one sign
  have one : ∀ f' : I → ℝ, Harm w t f' → (∀ d, 0 ≤ f' (t d)) → (∃ d, f' (t d) ≠ 0) → (∀ j, f' (z j) = 0) → False := fun f' h' p' n' z' => by
    have : ∀ j, ∃ d, z j = t d := fun j => by
      by_contra q; push Not at q
      exact (pos_of hw c3 h' p' n' q).ne' (z' j)
    choose σ hσ using this
    have σi : Function.Injective σ := fun x y e => zi (by rw [hσ, hσ, e])
    obtain ⟨d, hd⟩ := n'
    obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 σi d
    exact hd (by rw [← hσ]; exact z' j)
  by_cases hP : ∀ d, f (t d) ≤ 0
  · exact one _ h.neg (fun d => by simpa using hP d) (by simpa using hn) (by simpa using zz)
  by_cases hN : ∀ d, 0 ≤ f (t d)
  · exact one _ h hN hn zz
  push Not at hP hN
  obtain ⟨dp, hdp⟩ := hP
  obtain ⟨dn, hdn⟩ := hN
  have cP := pos_conn hw c3 ta h
  have cN : W.Conn {x | f x < 0} := by have := pos_conn hw c3 ta h.neg; simpa using this
  have dj : Disjoint {x | 0 < f x} {x | f x < 0} := Set.disjoint_left.2 fun x (h1 : 0 < f x) (h2 : f x < 0) => lt_asymm h1 h2
  -- active zeros
  have act : ∀ x, f x = 0 → (∃ y, W.Adj x y ∧ f y ≠ 0) → (∃ p, 0 < f p ∧ W.Adj x p) ∧ ∃ q, f q < 0 ∧ W.Adj x q := fun x hx ⟨y, xy, hy⟩ => by
    by_cases xt : ∃ d, x = t d
    · obtain ⟨d, rfl⟩ := xt
      exact ⟨⟨t dp, hdp, ta _ _ fun e => by rw [e] at hx; linarith⟩, ⟨t dn, hdn, ta _ _ fun e => by rw [e] at hx; linarith⟩⟩
    · push Not at xt
      constructor
      · by_contra n; push Not at n
        exact hy ((max_nbr hw (h x xt) (fun j hj => by rw [hx]; by_contra q; push Not at q; exact n j q hj) y xy).trans hx)
      · by_contra n; push Not at n
        exact hy ((min_nbr hw (h x xt) (fun j hj => by rw [hx]; by_contra q; push Not at q; exact n j q hj) y xy).trans hx)
  have all : ∀ x, f x = 0 → ∃ y, W.Adj x y ∧ f y ≠ 0 := fun x0 hx0 => by
    by_contra n0; push Not at n0
    let Z : Set I := {x | f x = 0 ∧ ∀ y, W.Adj x y → f y = 0}
    let B : Set I := {x | W.Joined Z x0 x}
    have x0Z : x0 ∈ Z := ⟨hx0, n0⟩
    have BZ : ∀ x ∈ B, x ∈ Z := fun x hx => (Joined.symm x0Z hx).2
    let O : Finset I := univ.filter fun y => y ∉ B ∧ ∃ x ∈ B, W.Adj x y
    have cO : 2 < O.card := by
      by_contra q; push Not at q
      have s1 : x0 ∉ O := fun r => (mem_filter.1 r).2.1 .refl
      have s2 : t dp ∉ O := fun r => by
        obtain ⟨_, _, x, hx, xy⟩ := mem_filter.1 r
        have := (BZ x hx).2 _ xy; linarith
      have key : ∀ y, W.Joined {x | x ∉ O} x0 y → y ∈ B := fun y hy => by
        induction hy with
        | refl => exact .refl
        | @tail x y _ s ih =>
          by_contra r
          exact s.2 (mem_filter.2 ⟨mem_univ _, r, x, ih, s.1⟩)
      have := (BZ _ (key _ (c3 O q x0 (t dp) s1 s2))).1
      linarith
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.1 cO
    have hz : ∀ j, (![a, b, c] : Fin 3 → I) j ∈ O := fun j => by fin_cases j; exacts [ha, hb, hc]
    have zj : Function.Injective (![a, b, c] : Fin 3 → I) := fun i j e => by
      fin_cases i <;> fin_cases j <;> simp_all
    have info : ∀ y ∈ O, f y = 0 ∧ y ∉ B ∧ (∃ x ∈ B, W.Adj y x) ∧ (∃ p, 0 < f p ∧ W.Adj y p) ∧ ∃ q, f q < 0 ∧ W.Adj y q := fun y hy => by
      obtain ⟨_, yB, x, hx, xy⟩ := mem_filter.1 hy
      have y0 := (BZ x hx).2 y xy
      have : ∃ u, W.Adj y u ∧ f u ≠ 0 := by
        by_contra r; push Not at r
        exact yB (ReflTransGen.tail hx ⟨xy, y0, r⟩)
      exact ⟨y0, yB, ⟨x, hx, W.symm xy⟩, act y y0 this⟩
    choose i1 i2 i3 i4 i5 using fun j => info _ (hz j)
    choose b1 b2 b3 using i3
    choose p1 p2 p3 using i4
    choose q1 q2 q3 using i5
    have cB : W.Conn B := by
      have up : ∀ x, W.Joined Z x0 x → W.Joined B x0 x := fun x hx => by
        induction hx with
        | refl => exact .refl
        | tail r s ih => exact ih.tail ⟨s.1, ReflTransGen.tail r s⟩
      exact fun x hx y hy => Joined.trans (Joined.symm (show x0 ∈ B from ReflTransGen.refl) (up x hx)).1 (up y hy)
    exact no_three_sets S deg dj (Set.disjoint_left.2 fun x hx h1 => by have := (BZ x hx).1; simp only [Set.mem_ofPred_eq] at h1; linarith)
      (Set.disjoint_left.2 fun x hx h1 => by have := (BZ x hx).1; simp only [Set.mem_ofPred_eq] at h1; linarith) cP cN cB zj
      (fun j => ⟨fun h1 => by have := i1 j; simp only [Set.mem_ofPred_eq] at h1; linarith, fun h1 => by have := i1 j; simp only [Set.mem_ofPred_eq] at h1; linarith⟩) i2
      (fun j => ⟨p2 j, p3 j⟩) (fun j => ⟨q2 j, q3 j⟩) (fun j => ⟨b2 j, b3 j⟩)
  have info := fun j => act _ (zz j) (all _ (zz j))
  choose i4 i5 using info
  choose p1 p2 p3 using i4
  choose q1 q2 q3 using i5
  exact no_facet_triple S dj cP cN zi (fun j => ⟨fun h1 => by have := zz j; simp only [Set.mem_ofPred_eq] at h1; linarith, fun h1 => by have := zz j; simp only [Set.mem_ofPred_eq] at h1; linarith⟩)
    (fun j => ⟨p2 j, p3 j⟩) (fun j => ⟨q2 j, q3 j⟩) zH

end

end LiftLemma
