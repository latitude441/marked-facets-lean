/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Contact

/-!
# The supporting planes touch exactly their facets

Hand proof and fidelity: parts (3) and (4) in `Library/LiftLemma/Contact.lean`.
-/

@[expose] public section

open Relation Finset

namespace LiftLemma

variable {I Φ : Type} {W : Web I Φ} {F0 : Φ} {X Y h : I → ℝ} {l : Φ → Fin 3 → ℝ} {s : I → I → ℝ} (C : W.Cycles F0) (G : Fig W F0 X Y h l s)

include C G

/-- The heights off the base facet are positive. -/
theorem height_pos [Finite I] {v : I} (vF : ¬ W.At v F0) : 0 < h v := by
  refine lt_of_le_of_ne (G.low v) fun hz => ?_
  obtain ⟨K0, hK0⟩ := C.some v
  refine not_same C G 0 vF hK0 fun K hK => ?_
  have KF : K ≠ F0 := fun e => vF (e ▸ hK)
  obtain ⟨i, hi, mn⟩ := Set.exists_min_image {v | W.At v F0} (fun v => ev (l K) (X v) (Y v)) (Set.toFinite _) C.base0
  obtain ⟨m, j, h1, h2, h3, h4, mj, hm, hj⟩ := ends C hi
  have dd : 0 < D X Y i m (X j) (Y j) := lt_of_le_of_ne (G.out i m j (W.symm h1) h2) (Ne.symm (G.tri F0 i m j hi hm hj (W.ne h1).symm (W.ne h3) mj))
  have d1 : 0 < D X Y j i (X v) (Y v) := G.out' j i v (W.symm h3) h4 vF
  have d2 : 0 < D X Y i m (X v) (Y v) := G.out' i m v (W.symm h1) h2 vF
  obtain ⟨a, b, a0, b0, x1, x2, x3, x4⟩ := sector dd d1.le d2.le
  have ap : 0 < a := by rw [← x3] at d1; exact pos_of_mul_pos_left d1 dd.le
  have bp : 0 < b := by rw [← x4] at d2; exact pos_of_mul_pos_left d2 dd.le
  have c := ev_comb (l := l K) x1 x2
  rw [← G.inc v K hK, ← hz] at c
  have q1 := mul_nonneg a0 (sub_nonneg.2 (mn m hm))
  have q2 := mul_nonneg b0 (sub_nonneg.2 (mn j hj))
  have q0 := (G.low i).trans (G.up K i KF)
  have i0 : ev (l K) (X i) (Y i) = 0 := by linarith
  have m0 : a * (ev (l K) (X m) (Y m) - ev (l K) (X i) (Y i)) = 0 := by linarith
  have j0 : b * (ev (l K) (X j) (Y j) - ev (l K) (X i) (Y i)) = 0 := by linarith
  have m1 := (mul_eq_zero.1 m0).resolve_left ap.ne'
  have j1 := (mul_eq_zero.1 j0).resolve_left bp.ne'
  exact ev_zero dd.ne' i0 (by linarith) (by linarith)

theorem base_only [Finite I] {K : Φ} (e : l K = 0) : K = F0 := by
  by_contra n
  obtain ⟨v, hv, vF⟩ := C.other K n
  have := height_pos C G vF
  rw [G.inc v K hv, e] at this
  simp [ev] at this

/-- A vertex of the base facet is alone at its place. -/
theorem base_place {i k : I} (hi : W.At i F0) (e1 : X i = X k) (e2 : Y i = Y k) : i = k := by
  by_cases hk : W.At k F0
  · exact apart C G hi hk e1 e2
  · obtain ⟨j, h3, h4⟩ := hi
    have := G.out' j i k (W.symm h3) h4 hk
    rw [← e1, ← e2, D_self.2] at this
    exact absurd this (lt_irrefl _)

theorem nonempty_facet (F : Φ) : ∃ v, W.At v F := by
  by_cases e : F = F0
  · exact e ▸ C.base0
  · obtain ⟨v, hv, _⟩ := C.other F e; exact ⟨v, hv⟩

/-- Different facets have different functions. -/
theorem inj [Finite I] (F : Φ) : ∀ F', l F' = l F → F' = F := by
  have dual := C.dual F
  induction dual with
  | refl => exact fun F' e => base_only C G (e.trans G.base)
  | @tail F K _ st ih =>
    obtain ⟨i, j, a, eF, eK⟩ := st
    intro K' e
    by_cases KF : K = F0
    · subst KF; exact base_only C G (e.trans G.base)
    have KF' : K' ≠ F0 := fun q => KF (base_only C G (by rw [← e, q, G.base]))
    obtain ⟨v', hv'⟩ := nonempty_facet C G K'
    obtain ⟨v, hv⟩ := nonempty_facet C G K
    have a' := W.symm a
    have iK : W.At i K := eK ▸ C.next a'
    have jK : W.At j K := ⟨i, a', eK⟩
    obtain ⟨i', hi', i1, i2⟩ := touch C G KF' hv' (k := i) (by rw [e]; exact G.inc i K iK)
    obtain ⟨j', hj', j1, j2⟩ := touch C G KF' hv' (k := j) (by rw [e]; exact G.inc j K jK)
    have ij' : i' ≠ j' := fun q => W.ne a (apart C G iK jK (by rw [← i1, q, j1]) (by rw [← i2, q, j2]))
    -- the edge `j' → i'` of `K'`
    obtain ⟨m, b1, b2⟩ := hj'
    have hj' : W.At j' K' := ⟨m, b1, b2⟩
    have hm : W.At m K' := b2 ▸ C.next b1
    have mi : m = i' := by
      by_contra n
      obtain ⟨u, hu, u1, u2⟩ := touch C G KF hv (k := m) (by rw [← e]; exact G.inc m K' hm)
      have p1 := G.ori j i u a' (eK ▸ KF) (eK.symm ▸ hu)
      have p2 := G.ori j' m i' b1 (b2 ▸ KF') (b2.symm ▸ hi')
      have p3 := G.tri K' j' m i' hj' hm hi' (W.ne b1) ij'.symm n
      refine p3 (le_antisymm ?_ p2)
      have : D X Y j' m (X i') (Y i') = - D X Y j i (X u) (Y u) := by unfold D; rw [i1, i2, j1, j2, u1, u2]; ring
      rw [this]; linarith
    subst mi
    have Dq : ∀ x y, D X Y m j' x y = D X Y i j x y := fun x y => by unfold D; rw [i1, i2, j1, j2]
    -- the facet across
    have key : W.L m j' = F := by
      by_cases F1 : W.L m j' = F0
      · have h1 := base_place C G (⟨j', W.symm b1, F1⟩ : W.At m F0) i1 i2
        have h2 := base_place C G (F1 ▸ C.next (W.symm b1) : W.At j' F0) j1 j2
        rw [h1, h2, eF]
      by_cases F2 : F = F0
      · have h1 := base_place C G (F2 ▸ ⟨j, a, eF⟩ : W.At i F0) i1.symm i2.symm
        have h2 := base_place C G (F2 ▸ eF ▸ C.next a : W.At j F0) j1.symm j2.symm
        rw [← h1, ← h2, eF]
      refine ih _ ?_
      have g1 := G.jump i j a
      have g2 := G.jump m j' (W.symm b1)
      rw [eK, eF] at g1
      rw [b2, e] at g2
      obtain ⟨v1, w1, n1, n2⟩ := third C G a
      obtain ⟨v2, w2, n3, n4⟩ := third C G (W.symm b1)
      have s1 := strict C G a (eF ▸ F2) w1 n1 n2
      have s2 := strict C G (W.symm b1) F1 w2 n3 n4
      rw [Dq] at s2
      have t1 := G.up _ v1 F1
      have t2 := G.up F v2 F2
      rw [G.inc v1 F (eF ▸ w1)] at t1
      rw [G.inc v2 _ w2] at t2
      have g11 := g1 (X v1) (Y v1); have g12 := g1 (X v2) (Y v2)
      have g21 := g2 (X v1) (Y v1); have g22 := g2 (X v2) (Y v2)
      rw [Dq] at g21 g22
      have le1 : s m j' ≤ s i j := by
        by_contra q; push Not at q
        nlinarith [mul_pos (sub_pos.2 q) s1]
      have le2 : s i j ≤ s m j' := by
        by_contra q; push Not at q
        nlinarith [mul_pos (sub_pos.2 q) s2]
      have se := le_antisymm le1 le2
      have all : ∀ x y, ev (l (W.L m j')) x y = ev (l F) x y := fun x y => by
        have := g1 x y; have q := g2 x y
        rw [Dq, se] at q; linarith
      have := all 0 0; have q1 := all 1 0; have q2 := all 0 1
      unfold ev at this q1 q2
      funext x; fin_cases x
      · simpa using this
      · simp at this q1 ⊢; linarith
      · simp at this q2 ⊢; linarith
    have hm' : W.At m F := ⟨j', W.symm b1, key⟩
    have hj'' : W.At j' F := key ▸ C.next (W.symm b1)
    have h1 := apart C G hm' (⟨j, a, eF⟩ : W.At i F) i1 i2
    have h2 := apart C G hj'' (eF ▸ C.next a : W.At j F) j1 j2
    rw [← b2, h1, h2, eK]

/-- A direction in which different functions that agree at a point do not agree. -/
theorem generic [Finite Φ] (x y : ℝ) : ∃ n : ℝ, ∀ K H : Φ, ev (l K) x y = ev (l H) x y → ev (l K) (x + 1) (y + n) = ev (l H) (x + 1) (y + n) → l K = l H := by
  classical
  obtain ⟨n, hn⟩ := (Set.toFinite (Set.range fun p : Φ × Φ => -(l p.1 1 - l p.2 1) / (l p.1 2 - l p.2 2))).infinite_compl.nonempty
  refine ⟨n, fun K H e1 e2 => ?_⟩
  unfold ev at e1 e2
  have e3 : (l K 1 - l H 1) + (l K 2 - l H 2) * n = 0 := by linear_combination e2 - e1
  have z : l K 2 - l H 2 = 0 := by
    by_contra q
    refine hn ⟨(K, H), ?_⟩
    show -(l K 1 - l H 1) / (l K 2 - l H 2) = n
    rw [div_eq_iff q]; linarith
  rw [z] at e3
  have a1 : l K 1 = l H 1 := by linarith
  have a2 : l K 2 = l H 2 := by linarith
  have a0 : l K 0 = l H 0 := by rw [a1, a2] at e1; linarith
  funext i; fin_cases i; exacts [a0, a1, a2]

/-- In each direction some facet at `k` has the least value among all supporting functions at the place of `k`. -/
theorem least [Finite Φ] {k : I} (kF : ¬ W.At k F0) (x y : ℝ) : ∃ K, W.At k K ∧ ∀ H, H ≠ F0 → ev (l H) (X k) (Y k) = h k → ev (l K) x y ≤ ev (l H) x y := by
  obtain ⟨K, hK, mn⟩ := Set.exists_min_image {K | W.At k K} (fun K => ev (l K) x y) (Set.toFinite _) (C.some k)
  refine ⟨K, hK, fun H HF t => ?_⟩
  have KF : K ≠ F0 := fun e => kF (e ▸ hK)
  obtain ⟨m, j, h1, h2, h3, h4, mj, hm, hj⟩ := ends C hK
  have a1 : W.At k (W.L j k) := C.next (W.symm h3)
  have a2 : W.At k (W.L k m) := ⟨m, W.symm h1, rfl⟩
  have dd : 0 < D X Y k j (X m) (Y m) := strict C G h3 (h4 ▸ KF) (h4.symm ▸ hm) (W.ne h1) mj
  have d2 : 0 ≤ D X Y k j x y := by
    have g := G.jump k j h3 x y
    rw [h4] at g
    have := mn _ a1
    have g' : 0 ≤ s k j * D X Y k j x y := by rw [← g]; exact sub_nonneg.2 this
    exact nonneg_of_mul_nonneg_right g' (G.spos k j h3 (h4 ▸ KF) fun e => kF (e ▸ a1))
  have d1 : 0 ≤ D X Y m k x y := by
    have g := G.jump m k h1 x y
    rw [h2] at g
    have := mn _ a2
    have g' : 0 ≤ s m k * D X Y m k x y := by rw [← g]; exact sub_nonneg.2 this
    exact nonneg_of_mul_nonneg_right g' (G.spos m k h1 (h2 ▸ KF) fun e => kF (e ▸ a2))
  obtain ⟨a, b, a0, b0, x1, x2, _, _⟩ := sector dd d1 d2
  have c1 := ev_comb (l := l K) x1 x2
  have c2 := ev_comb (l := l H) x1 x2
  rw [← G.inc j K hj, ← G.inc m K hm, ← G.inc k K hK] at c1
  rw [t] at c2
  have q1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (G.up H j HF) (h k)) a0
  have q2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (G.up H m HF) (h k)) b0
  linarith

/-- **The contact sets are exactly the facets.** -/
theorem contact [Finite I] [Finite Φ] {F : Φ} (hF : F ≠ F0) {k : I} (t : h k = ev (l F) (X k) (Y k)) : W.At k F := by
  obtain ⟨v0, hv0⟩ := nonempty_facet C G F
  by_cases kF : W.At k F0
  · exact corner C G hF hv0 t kF
  obtain ⟨i, hi, e1, e2⟩ := touch C G hF hv0 t
  have iF : ¬ W.At i F0 := fun q => kF (base_place C G q e1 e2 ▸ q)
  have hh : h i = h k := by rw [G.inc i F hi, t, e1, e2]
  obtain ⟨n, hn⟩ := generic C G (X k) (Y k)
  obtain ⟨K, hK, lK⟩ := least C G kF (X k + 1) (Y k + n)
  obtain ⟨H, hH, lH⟩ := least C G iF (X k + 1) (Y k + n)
  have vK : ev (l K) (X k) (Y k) = h k := (G.inc k K hK).symm
  have vH : ev (l H) (X k) (Y k) = h k := by rw [← hh, ← e1, ← e2]; exact (G.inc i H hH).symm
  have KF : K ≠ F0 := fun e => kF (e ▸ hK)
  have HF : H ≠ F0 := fun e => iF (e ▸ hH)
  have le1 := lK H HF vH
  have le2 := lH K KF (by rw [e1, e2, vK, hh])
  have e := inj C G H K (hn K H (vK.trans vH.symm) (le_antisymm le1 le2))
  have := apart C G (e ▸ hH : W.At i K) hK e1 e2
  exact this ▸ hi

end LiftLemma
