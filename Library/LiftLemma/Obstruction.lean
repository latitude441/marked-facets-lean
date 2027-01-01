/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Sides

/-!
# No three sets, and no facet triple

Hand proof and fidelity: see part (2) in `Library/LiftLemma/Sides.lean`.
-/

@[expose] public section

open Relation Finset

namespace LiftLemma

variable {I Φ : Type} {W : Web I Φ}

/-- A cyclic list as a map on `ZMod n`. -/
def cyc (l : List I) (h : 0 < l.length) (k : ZMod l.length) : I := haveI : NeZero l.length := ⟨h.ne'⟩; l[k.val]'(ZMod.val_lt k)

theorem cyc_cast (l : List I) (h : 0 < l.length) (m : ℕ) (hm : m < l.length) : cyc l h (m : ZMod l.length) = l[m] := by
  have : NeZero l.length := ⟨h.ne'⟩
  unfold cyc; congr 1; exact ZMod.val_natCast_of_lt hm

theorem cyc_inj (l : List I) (h : 0 < l.length) (nd : l.Nodup) : Function.Injective (cyc l h) := fun a b e => by
  have : NeZero l.length := ⟨h.ne'⟩
  unfold cyc at e
  exact ZMod.val_injective _ ((List.Nodup.getElem_inj_iff nd).1 e)

theorem cyc_mem (l : List I) (h : 0 < l.length) (k) : cyc l h k ∈ l := by unfold cyc; exact List.getElem_mem _

theorem cyc_adj (l : List I) (h : 0 < l.length) (ch : l.IsChain W.Adj) (cl : W.Adj (l[l.length - 1]) (l[0])) (k) : W.Adj (cyc l h k) (cyc l h (k + 1)) := by
  have : NeZero l.length := ⟨h.ne'⟩
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m < l.length ∧ k = (m : ZMod l.length) := ⟨k.val, ZMod.val_lt k, (ZMod.natCast_zmod_val k).symm⟩
  rw [cyc_cast l h m hm]
  by_cases h1 : m + 1 < l.length
  · have := cyc_cast l h (m + 1) h1
    push_cast at this; rw [this]
    exact List.isChain_iff_getElem.1 ch m h1
  · have e : m = l.length - 1 := by omega
    have : ((m : ZMod l.length) + 1) = ((0 : ℕ) : ZMod l.length) := by
      have : ((m + 1 : ℕ) : ZMod l.length) = 0 := by rw [show m + 1 = l.length by omega]; exact ZMod.natCast_self _
      push_cast at this; rw [this]; simp
    rw [this, cyc_cast l h 0 h]; subst e; exact cl

/-- `P` is joined. -/
def Web.Conn (W : Web I Φ) (P : Set I) : Prop := ∀ a ∈ P, ∀ b ∈ P, W.Joined P a b

/-- Along a cycle through `P` and `N` the sides at the two turning points are opposite. -/
theorem sides_opposite [Fintype I] (S : W.Spherical) {P N : Set I} (dj : Disjoint P N) (cP : W.Conn P) (cN : W.Conn N) {z z' p p' q q' : I} (zz : z ≠ z')
    (hz : z ∉ P ∧ z ∉ N) (hz' : z' ∉ P ∧ z' ∉ N) (hp : p ∈ P) (hp' : p' ∈ P) (hq : q ∈ N) (hq' : q' ∈ N)
    (ap : W.Adj z p) (ap' : W.Adj z' p') (aq : W.Adj z q) (aq' : W.Adj z' q') {H H' : Φ} (aH : W.At z H) (aH' : W.At z' H')
    (same : ∀ g : Φ → ℝ, (∀ x y, W.Adj x y → x ∉ P → x ∉ N → x ≠ z → x ≠ z' → g (W.L x y) = g (W.L y x)) → g H = g H') :
    W.Left z q p H ↔ ¬ W.Left z' q' p' H' := by
  obtain ⟨s, nd1, ch1, in1, la1⟩ := exists_path hp (cP p hp p' hp')
  obtain ⟨t, nd2, ch2, in2, la2⟩ := exists_path hq' (cN q' hq' q hq)
  set l : List I := (z :: p :: s) ++ (z' :: q' :: t) with hl
  have len : l.length = s.length + t.length + 4 := by simp [hl]; omega
  have pos : 0 < l.length := by omega
  have nd : l.Nodup := by
    rw [hl, List.nodup_append]
    refine ⟨List.nodup_cons.2 ⟨fun h => hz.1 (in1 _ h), nd1⟩, List.nodup_cons.2 ⟨fun h => hz'.2 (in2 _ h), nd2⟩, fun x hx y hy e => ?_⟩
    subst e
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hy with h | hy
      exacts [zz h, hz.2 (in2 _ hy)]
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hz'.1 (in1 _ hx), Set.disjoint_left.1 dj (in1 _ hx) (in2 _ hy)]
  have g0 : l[0] = z := by simp [hl]
  have g1 : l[1] = p := by simp [hl]
  have g2 : l[s.length + 1] = p' := by
    rw [← la1, List.getLast_eq_getElem]
    simp only [hl]
    rw [List.getElem_append_left (by simp)]
    simp
  have g3 : l[s.length + 2] = z' := by
    simp only [hl]
    rw [List.getElem_append_right (by simp)]
    simp
  have g4 : l[s.length + 3] = q' := by
    simp only [hl]
    rw [List.getElem_append_right (by simp)]
    simp
  have g5 : l[l.length - 1] = q := by
    rw [← la2, ← List.getLast_eq_getElem (by rw [← List.length_pos_iff]; exact pos)]
    simp [hl]
  have ch : l.IsChain W.Adj := by
    rw [hl, List.isChain_append]
    refine ⟨List.isChain_cons_cons.2 ⟨ap, ch1⟩, List.isChain_cons_cons.2 ⟨aq', ch2⟩, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp), Option.mem_def, Option.some.injEq, List.getLast_cons (by simp), la1] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact W.symm ap'
  have ad := cyc_adj (W := W) l pos ch (by rw [g5, g0]; exact W.symm aq)
  have inj := cyc_inj l pos nd
  have n3 : 3 ≤ l.length := by omega
  obtain ⟨g, hg⟩ := exists_jump S n3 inj ad
  have ee : g H = g H' := same g fun x y xy x1 x2 x3 x4 => by
    have := hg x y xy
    rw [flow_off fun k e => ?_] at this
    · linarith
    · have m := cyc_mem l pos k
      rw [← e, hl, List.mem_append] at m
      rcases m with m | m
      · rcases List.mem_cons.1 m with m | m
        exacts [x3 m, x1 (in1 _ m)]
      · rcases List.mem_cons.1 m with m | m
        exacts [x4 m, x2 (in2 _ m)]
  have c0 : cyc l pos ((0 : ℕ) : ZMod l.length) = z := by rw [cyc_cast l pos 0 pos, g0]
  have c1 : cyc l pos (((0 : ℕ) : ZMod l.length) + 1) = p := by
    have := cyc_cast l pos 1 (by omega); rw [g1] at this; simpa using this
  have c2 : cyc l pos (((0 : ℕ) : ZMod l.length) - 1) = q := by
    have := cyc_cast l pos (l.length - 1) (by omega)
    rw [g5, Nat.cast_sub (by omega)] at this; simpa using this
  have d0 : cyc l pos ((s.length + 2 : ℕ) : ZMod l.length) = z' := by rw [cyc_cast l pos _ (by omega), g3]
  have d1 : cyc l pos (((s.length + 2 : ℕ) : ZMod l.length) + 1) = q' := by
    have := cyc_cast l pos (s.length + 3) (by omega)
    rw [g4] at this; rw [← this]; congr 1; push_cast; ring
  have d2 : cyc l pos (((s.length + 2 : ℕ) : ZMod l.length) - 1) = p' := by
    have := cyc_cast l pos (s.length + 1) (by omega)
    rw [g2] at this; rw [← this]; congr 1; push_cast; ring
  have L0 := fun h => side_left S n3 inj ad hg ((0 : ℕ) : ZMod l.length) (H := H) h
  have R0 := fun h => side_right S n3 inj ad hg ((0 : ℕ) : ZMod l.length) (H := H) h
  have L1 := fun h => side_left S n3 inj ad hg ((s.length + 2 : ℕ) : ZMod l.length) (H := H') h
  have R1 := fun h => side_right S n3 inj ad hg ((s.length + 2 : ℕ) : ZMod l.length) (H := H') h
  rw [c0, c1, c2] at L0 R0
  rw [d0, d1, d2] at L1 R1
  have pq : q ≠ p := fun h => Set.disjoint_left.1 dj hp (h ▸ hq)
  have pq' : q' ≠ p' := fun h => Set.disjoint_left.1 dj hp' (h ▸ hq')
  constructor
  · intro h h'
    have := L0 h; have := R1 h'; linarith
  · intro h
    rcases S.star aq ap pq aH with h1 | h1
    · exact h1
    · rcases S.star aq' ap' pq' aH' with h2 | h2
      · exact absurd h2 h
      · have := R0 h1; have := L1 h2; linarith

/-- Three vertices with neighbours in two disjoint joined sets have no common third side. -/
theorem no_three [Fintype I] (S : W.Spherical) {P N : Set I} (dj : Disjoint P N) (cP : W.Conn P) (cN : W.Conn N) {z p q : Fin 3 → I} (zi : Function.Injective z)
    (hz : ∀ j, z j ∉ P ∧ z j ∉ N) (hp : ∀ j, p j ∈ P ∧ W.Adj (z j) (p j)) (hq : ∀ j, q j ∈ N ∧ W.Adj (z j) (q j)) {H : Fin 3 → Φ} (aH : ∀ j, W.At (z j) (H j))
    (same : ∀ j k, ∀ g : Φ → ℝ, (∀ x y, W.Adj x y → x ∉ P → x ∉ N → x ≠ z j → x ≠ z k → g (W.L x y) = g (W.L y x)) → g (H j) = g (H k)) : False := by
  have k := fun j k (h : j ≠ k) => sides_opposite S dj cP cN (fun e => h (zi e)) (hz j) (hz k) (hp j).1 (hp k).1 (hq j).1 (hq k).1 (hp j).2 (hp k).2 (hq j).2 (hq k).2 (aH j) (aH k) (same j k)
  have a := k 0 1 (by decide); have b := k 1 2 (by decide); have c := k 0 2 (by decide)
  tauto

/-- Three vertices of one facet do not all have neighbours in two disjoint joined sets that avoid them. -/
theorem no_facet_triple [Fintype I] (S : W.Spherical) {P N : Set I} (dj : Disjoint P N) (cP : W.Conn P) (cN : W.Conn N) {z p q : Fin 3 → I} (zi : Function.Injective z)
    (hz : ∀ j, z j ∉ P ∧ z j ∉ N) (hp : ∀ j, p j ∈ P ∧ W.Adj (z j) (p j)) (hq : ∀ j, q j ∈ N ∧ W.Adj (z j) (q j)) {H : Φ} (aH : ∀ j, W.At (z j) H) : False :=
  no_three S dj cP cN zi hz hp hq aH fun _ _ _ _ => rfl

theorem at_value [Fintype I] (S : W.Spherical) {g : Φ → ℝ} {b a c : I} (ha : W.Adj b a) (hc : W.Adj b c) (ac : a ≠ c)
    (h : ∀ y, W.Adj b y → g (W.L b y) = g (W.L y b)) {H : Φ} (aH : W.At b H) : g H = g (W.L b c) := by
  rcases S.star ha hc ac aH with l | l
  · exact left_value (fun y hy _ _ => h y hy) l
  · rw [left_value (fun y hy _ _ => h y hy) l, h a ha]
    exact left_value (fun y hy _ _ => h y hy) (S.through ha hc ac)

/-- Three vertices do not all have neighbours in three disjoint joined sets that avoid them. -/
theorem no_three_sets [Fintype I] (S : W.Spherical) (deg : ∀ b, ∃ a c, W.Adj b a ∧ W.Adj b c ∧ a ≠ c) {P N B : Set I} (dj : Disjoint P N) (dP : Disjoint B P) (dN : Disjoint B N)
    (cP : W.Conn P) (cN : W.Conn N) (cB : W.Conn B) {z p q b : Fin 3 → I} (zi : Function.Injective z)
    (hz : ∀ j, z j ∉ P ∧ z j ∉ N) (hzB : ∀ j, z j ∉ B) (hp : ∀ j, p j ∈ P ∧ W.Adj (z j) (p j)) (hq : ∀ j, q j ∈ N ∧ W.Adj (z j) (q j)) (hb : ∀ j, b j ∈ B ∧ W.Adj (z j) (b j)) : False := by
  refine no_three S dj cP cN zi hz hp hq (H := fun j => W.L (z j) (b j)) (fun j => ⟨b j, (hb j).2, rfl⟩) fun j k g hg => ?_
  have fl : ∀ x ∈ B, ∀ y, W.Adj x y → g (W.L x y) = g (W.L y x) := fun x hx y xy =>
    hg x y xy (Set.disjoint_left.1 dP hx) (Set.disjoint_left.1 dN hx) (fun e => hzB j (e ▸ hx)) (fun e => hzB k (e ▸ hx))
  have at1 : ∀ x ∈ B, ∀ H H', W.At x H → W.At x H' → g H = g H' := fun x hx H H' h h' => by
    obtain ⟨a, c, ha, hc, ac⟩ := deg x
    rw [at_value S ha hc ac (fl x hx) h, at_value S ha hc ac (fl x hx) h']
  have key : ∀ y, W.Joined B (b j) y → y ∈ B ∧ ∀ H H', W.At (b j) H → W.At y H' → g H = g H' := fun y hy => by
    induction hy with
    | refl => exact ⟨(hb j).1, at1 _ (hb j).1⟩
    | @tail x y _ s ih =>
      refine ⟨s.2, fun H H' h h' => ?_⟩
      rw [ih.2 H (W.L x y) h ⟨y, s.1, rfl⟩, fl x ih.1 y s.1]
      exact at1 y s.2 _ _ ⟨x, W.symm s.1, rfl⟩ h'
  show g (W.L (z j) (b j)) = g (W.L (z k) (b k))
  rw [← fl _ (hb j).1 _ (W.symm (hb j).2), ← fl _ (hb k).1 _ (W.symm (hb k).2)]
  exact (key _ (cB _ (hb j).1 _ (hb k).1)).2 _ _ ⟨_, W.symm (hb j).2, rfl⟩ ⟨_, W.symm (hb k).2, rfl⟩

end LiftLemma
