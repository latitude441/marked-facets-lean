/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallCones

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, "Fine subdivisions": r³ small simplices, and finitely many shapes

PRINTED (Section 10): "The edgewise subdivision of a simplex into r³ small simplices is given by an order of the names of the vertices. It agrees on common faces, and its simplices have only finitely many shapes, up to scale and for all r together [Edelsbrunner and Grayson]."

HAND PROOF. Count (`edge_count`). Let the simplex have the names w_0 < … < w_d. A vertex of the subdivision is a list n with the sum r; let N(0) ≤ … ≤ N(d) = r be its partial sums. A small simplex of dimension d is a set of d+1 such lists of which any two satisfy N ≤ N' ≤ N + 1 or the converse. The sizes ΣN of its lists are different and between the least size s and s + d, so they are s, …, s+d. So the lists are a chain c_0 > c_1 > … > c_d in which each step lowers one coordinate i < d by 1. Let π(i) be the number t of the step from c_t to c_{t+1} that lowers i, and a = c_d. Then c_t(i) = a(i) + [t ≤ π(i)]. The word u with u(π(i)) = a(i) has d letters in {0, …, r-1}, because a(i) + 1 = c_0(i) ≤ r. All c_t are monotone exactly if a is monotone and π(i) < π(j) for i < j with a(i) = a(j). This says that π is the permutation that sorts u, without a change of the order of equal letters. So u determines the simplex, each word occurs, and there are r^d words.
Shapes (`finitely_many_shapes`). Let n₀ be one list of a small simplex σ. For n in σ the differences n(w) - n₀(w) are integers between -2 and 2, because the partial sums differ by at most 1. The position of n is P(n₀) + (1/r) Σ (n(w) - n₀(w)) P_w. So σ is a translate of (1/r) times the simplex with the vertices Σ m(w) P_w, m in Q, where Q is a set of lists of integers between -2 and 2. There are finitely many sets Q, and they depend on the names only.

FIDELITY. `Edge 𝒯 r` is the table of the edgewise subdivision (file `EdgewiseDivision`); for one simplex with the names W the table 𝒯 is `Set.univ` (all sets of names). `edge_count` counts the simplices with d+1 vertices, for each dimension d and each r; `edge_count_three` is the printed case d = 3. Smaller simplices of the table are faces and are not counted. `finitely_many_shapes`: one finite list 𝒬, chosen before r, before the table, and before the positions P of the vertices, such that each simplex σ is v + (1/r)·Q(P) for some Q in 𝒬. "Up to scale" is the factor 1/r; the copies are translates. The printed source is cited in the paper; here both facts are proved and nothing is cited.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `edge_count` STRONGER: `r^d` for each dimension. `edge_count_three` SAME. Both are the number only; that the simplices divide the simplex is in `EdgewiseDivision.lean`. `finitely_many_shapes` STRONGER: one list for each dimension and all positions of the vertices.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

section shapes

variable {W : Type} [Fintype W] [LinearOrder W]

/-- **"its simplices have only finitely many shapes, up to scale and for all r together."** -/
theorem finitely_many_shapes (W : Type) [Fintype W] [LinearOrder W] : ∃ 𝒬 : Finset (Finset (W → ℤ)), ∀ r : ℕ, 0 < r → ∀ (𝒯 : Set (Finset W)), ∀ σ ∈ Edge 𝒯 r, ∃ Q ∈ 𝒬, Q.card = σ.card ∧
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (P : W → E), ∃ v : E, place P '' (σ : Set (Lists W r)) = (fun m : W → ℤ => v + (1 / (r : ℝ)) • ∑ w, (m w : ℝ) • P w) '' (Q : Set (W → ℤ)) := by
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-2 : ℤ) 2).powerset, fun r r0 𝒯 σ hσ => ?_⟩
  rcases σ.eq_empty_or_nonempty with rfl | ⟨n0, h0⟩
  · exact ⟨∅, mem_powerset.2 (empty_subset _), rfl, fun E _ _ P => ⟨0, by simp⟩⟩
  let f : Lists W r → W → ℤ := fun n w => (n.at w : ℤ) - n0.at w
  have fi : Function.Injective f := fun n n' h => Lists.ext' fun w => by have := congrFun h w; simp only [f] at this; omega
  refine ⟨σ.image f, mem_powerset.2 fun m hm => ?_, card_image_of_injective _ fi, fun E _ _ P => ⟨place P n0, ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
    refine Fintype.mem_piFinset.2 fun w => ?_
    have := abs_le.1 (at_diff (hσ.2 n hn n0 h0) w)
    rw [Finset.mem_Icc]
    constructor
    · have := this.1; simp only [f]; exact_mod_cast this
    · have := this.2; simp only [f]; exact_mod_cast this
  · rw [coe_image, Set.image_image]
    refine Set.image_congr fun n _ => ?_
    unfold place
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [f]; push_cast
    rw [smul_smul, ← add_smul]; congr 1; ring

end shapes

section count

variable {W : Type} [Fintype W] [LinearOrder W] {r : ℕ}

theorem cum_mono (x : W → ℕ) : Monotone (cum x) := fun v w h => Finset.sum_le_sum_of_subset fun _ hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.trans h⟩

/-- each monotone list that ends with `r` is a list of partial sums -/
theorem cum_exists [Nonempty W] {c : W → ℕ} (m : Monotone c) (l : ∀ w, (∀ v, v ≤ w) → c w = r) : ∃ n : Lists W r, cum n.at = c := by
  let x : W → ℕ := fun w => c w - (univ.filter (· < w)).sup c
  have cx : ∀ w, cum x w = c w := fun w => by
    induction w using WellFoundedLT.induction with
    | ind w ih =>
      have s : cumlt x w = (univ.filter (· < w)).sup c := by
        rcases (univ.filter (· < w)).eq_empty_or_nonempty with z | z
        · unfold cumlt; rw [z]; simp
        · obtain ⟨v, hv, mv⟩ := exists_max_image _ id z
          have vw := (mem_filter.1 hv).2
          have e : univ.filter (· < w) = univ.filter (· ≤ v) := by
            ext u; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun k => mv u (mem_filter.2 ⟨mem_univ u, k⟩), fun k => k.trans_lt vw⟩
          have e1 : cumlt x w = cum x v := by unfold cumlt cum; rw [e]
          rw [e1, ih v vw]
          exact le_antisymm (le_sup hv) (Finset.sup_le fun u hu => m (mv u hu))
      have k : (univ.filter (· < w)).sup c ≤ c w := Finset.sup_le fun u hu => m (mem_filter.1 hu).2.le
      rw [cum_eq, s]; exact Nat.add_sub_cancel' k
  obtain ⟨w, hw⟩ := last_exists (W := W)
  have b : ∀ v, x v < r + 1 := fun v => Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((m (hw v)).trans (l w hw).le))
  refine ⟨⟨fun v => ⟨x v, b v⟩, ?_⟩, funext cx⟩
  show ∑ v, x v = r
  rw [← cum_last x hw, cx, l w hw]

variable {d : ℕ}

/-- the list number `t` of the chain of the word `u`: the letters in their order, and one more where the letter is at a place `≥ t` -/
def stage (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) (t : Fin (d + 1)) (w : W) : ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) r (fun i => (u (Tuple.sort u i) : ℕ) + if t.val ≤ (Tuple.sort u i).val then 1 else 0) (e.symm w)

theorem stage_last (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) (t : Fin (d + 1)) : stage e u t (e (Fin.last d)) = r := by simp [stage]

theorem stage_at (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) (t : Fin (d + 1)) (i : Fin d) : stage e u t (e i.castSucc) = (u (Tuple.sort u i) : ℕ) + if t.val ≤ (Tuple.sort u i).val then 1 else 0 := by simp [stage]

theorem all_names (e : Fin (d + 1) ≃o W) {p : W → Prop} (h : p (e (Fin.last d))) (h' : ∀ i : Fin d, p (e i.castSucc)) (w : W) : p w := by
  rw [← e.apply_symm_apply w]
  exact Fin.lastCases (motive := fun i => p (e i)) h h' (e.symm w)

theorem size_names (e : Fin (d + 1) ≃o W) (c : W → ℕ) : size c = ∑ i : Fin d, c (e i.castSucc) + c (e (Fin.last d)) := by
  unfold size; rw [← e.toEquiv.sum_comp c, Fin.sum_univ_castSucc]; rfl

theorem stage_mono (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) (t : Fin (d + 1)) : Monotone (stage e u t) := by
  have s := (Tuple.eq_sort_iff (f := u) (σ := Tuple.sort u)).1 rfl
  intro v w
  refine all_names e (p := fun w => v ≤ w → stage e u t v ≤ stage e u t w) (fun _ => ?_) (fun j => ?_) w
  · rw [stage_last]
    refine all_names e (p := fun v => stage e u t v ≤ r) (stage_last e u t).le (fun i => ?_) v
    rw [stage_at]; have := (u (Tuple.sort u i)).2; split_ifs <;> omega
  · refine all_names e (p := fun v => v ≤ e j.castSucc → stage e u t v ≤ stage e u t (e j.castSucc)) (fun h => ?_) (fun i h => ?_) v
    · exact absurd (e.le_iff_le.1 h) (not_le.2 (Fin.castSucc_lt_last j))
    · have h : i ≤ j := by simpa using h
      rcases h.lt_or_eq with h | rfl
      · rw [stage_at, stage_at]
        have h1 : u (Tuple.sort u i) ≤ u (Tuple.sort u j) := s.1 h.le
        rcases h1.lt_or_eq with h1 | h1
        · have : (u (Tuple.sort u i) : ℕ) < u (Tuple.sort u j) := h1
          split_ifs <;> omega
        · have h2 : (Tuple.sort u i).val < (Tuple.sort u j).val := lt_of_le_of_ne (s.2 h.le h1) fun k => h.ne ((Tuple.sort u).injective (Fin.ext k))
          rw [h1]; split_ifs <;> omega
      · exact le_rfl

theorem stage_step (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) {t t' : Fin (d + 1)} (h : t ≤ t') (w : W) : stage e u t' w ≤ stage e u t w ∧ stage e u t w ≤ stage e u t' w + 1 := by
  have h : t.val ≤ t'.val := h
  refine all_names e (p := fun w => stage e u t' w ≤ stage e u t w ∧ stage e u t w ≤ stage e u t' w + 1) ?_ (fun i => ?_) w
  · rw [stage_last, stage_last]; omega
  · rw [stage_at, stage_at]; split_ifs <;> omega

theorem stage_strict (e : Fin (d + 1) ≃o W) (u : Fin d → Fin r) : StrictMono fun t => OrderDual.toDual (stage e u t) := by
  intro t t' h
  have h' : t.val < t'.val := h
  refine lt_of_le_of_ne (fun w => (stage_step e u h.le w).1) fun k => ?_
  have k : stage e u t = stage e u t' := OrderDual.toDual.injective k
  let s : Fin d := ⟨t.val, by have := t'.2; omega⟩
  have := congrFun k (e ((Tuple.sort u).symm s).castSucc)
  rw [stage_at, stage_at, Equiv.apply_symm_apply, ite_eq_left (show t.val ≤ s.val from le_rfl), ite_eq_right (show ¬ t'.val ≤ s.val from not_le.2 h')] at this
  omega

/-- **The number of the small simplices**: the edgewise subdivision of a simplex of dimension `d` has `r ^ d` simplices of dimension `d`. -/
theorem edge_count (hW : Fintype.card W = d + 1) (r : ℕ) : {σ : Finset (Lists W r) | σ ∈ Edge Set.univ r ∧ σ.card = d + 1}.ncard = r ^ d := by
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  let e : Fin (d + 1) ≃o W := Fintype.orderIsoFinOfCardEq W hW
  have le_last : ∀ w, w ≤ e (Fin.last d) := fun w => by rw [← e.apply_symm_apply w]; exact e.monotone (Fin.le_last _)
  have lastr : ∀ n : Lists W r, cum n.at (e (Fin.last d)) = r := fun n => by rw [cum_last _ le_last]; exact n.2
  have ex : ∀ (u : Fin d → Fin r) t, ∃ n : Lists W r, cum n.at = stage e u t := fun u t => cum_exists (stage_mono e u t) fun w hw => by rw [le_antisymm (le_last w) (hw _), stage_last]
  choose N hN using ex
  have Ni : ∀ u, Function.Injective (N u) := fun u t t' h => (stage_strict e u).injective (by show OrderDual.toDual _ = OrderDual.toDual _; rw [← hN, ← hN, h])
  let Top : (Fin d → Fin r) → Finset (Lists W r) := fun u => univ.image (N u)
  have Tc : ∀ u, (Top u).card = d + 1 := fun u => by rw [card_image_of_injective _ (Ni u), card_univ, Fintype.card_fin]
  have Tm : ∀ u, Top u ∈ Edge (W := W) Set.univ r := fun u => ⟨trivial, fun n hn n' hn' => by
    obtain ⟨t, -, rfl⟩ := mem_image.1 hn; obtain ⟨t', -, rfl⟩ := mem_image.1 hn'
    rw [hN, hN]
    rcases le_total t t' with h | h
    · exact .inr fun w => stage_step e u h w
    · exact .inl fun w => stage_step e u h w⟩
  have Ti : Function.Injective Top := fun u u' h => by
    have rg : ∀ u, Set.range (fun t => OrderDual.toDual (stage e u t)) = (fun n : Lists W r => OrderDual.toDual (cum n.at)) '' (Top u : Set (Lists W r)) := fun u => by
      rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp]; congr 1; funext t; show _ = OrderDual.toDual (cum _); rw [hN]
    have k := ((stage_strict e u).range_inj (stage_strict e u')).1 (by rw [rg, rg, h])
    have k : ∀ t w, stage e u t w = stage e u' t w := fun t w => congrFun (OrderDual.toDual.injective (congrFun k t)) w
    have v : ∀ i, (u (Tuple.sort u i) : ℕ) = u' (Tuple.sort u' i) := fun i => by
      have := k (Fin.last d) (e i.castSucc)
      rw [stage_at, stage_at, ite_eq_right (by have := (Tuple.sort u i).2; simp only [Fin.val_last]; omega), ite_eq_right (by have := (Tuple.sort u' i).2; simp only [Fin.val_last]; omega)] at this
      exact this
    have s : ∀ i, Tuple.sort u i = Tuple.sort u' i := fun i => Fin.ext (by
      have k1 := k (Tuple.sort u i).castSucc (e i.castSucc)
      have k2 := k (Tuple.sort u' i).castSucc (e i.castSucc)
      rw [stage_at, stage_at, v] at k1 k2
      simp only [Fin.val_castSucc, le_refl, ite_true] at k1 k2
      split_ifs at k1 k2 <;> omega)
    funext j
    have := v ((Tuple.sort u).symm j)
    rw [← s, Equiv.apply_symm_apply] at this
    exact Fin.ext this
  have surj : ∀ σ : Finset (Lists W r), σ ∈ Edge Set.univ r → σ.card = d + 1 → ∃ u, Top u = σ := fun σ hσ card => by
    have near := hσ.2
    have si : Set.InjOn (fun n : Lists W r => size (cum n.at)) σ := fun n hn n' hn' g => lists_inj (funext fun w =>
      le_antisymm (near_le (near n hn n' hn') (le_of_eq g) w).1 (near_le (near n' hn' n hn) (ge_of_eq g) w).1)
    obtain ⟨m, hm, mm⟩ := σ.exists_min_image (fun n => size (cum n.at)) (card_pos.1 (by omega))
    have up : ∀ n ∈ σ, size (cum n.at) ≤ size (cum m.at) + d := fun n hn => by
      rw [size_names e, size_names e, lastr, lastr]
      have : ∑ i : Fin d, cum n.at (e i.castSucc) ≤ ∑ i : Fin d, (cum m.at (e i.castSucc) + 1) := Finset.sum_le_sum fun i _ => (near_le (near m hm n hn) (mm n hn) _).2
      rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    have all : σ.image (fun n => size (cum n.at)) = Finset.Icc (size (cum m.at)) (size (cum m.at) + d) :=
      eq_of_subset_of_card_le (fun s hs => by obtain ⟨n, hn, rfl⟩ := mem_image.1 hs; exact Finset.mem_Icc.2 ⟨mm n hn, up n hn⟩) (by rw [card_image_of_injOn si, card, Nat.card_Icc]; omega)
    have ch : ∀ t : Fin (d + 1), ∃ n ∈ σ, size (cum n.at) = size (cum m.at) + (d - t.val) := fun t => by
      have : size (cum m.at) + (d - t.val) ∈ σ.image fun n => size (cum n.at) := by rw [all, Finset.mem_Icc]; omega
      exact mem_image.1 this
    choose n hn sn using ch
    let c : Fin (d + 1) → W → ℕ := fun t => cum (n t).at
    have step : ∀ {t t' : Fin (d + 1)}, t ≤ t' → ∀ w, c t' w ≤ c t w ∧ c t w ≤ c t' w + 1 := fun {t t'} h w => near_le (near _ (hn t') _ (hn t)) (by rw [sn, sn]; have h : t.val ≤ t'.val := h; omega) w
    let a : Fin d → ℕ := fun i => c (Fin.last d) (e i.castSucc)
    have two : ∀ t i, a i ≤ c t (e i.castSucc) ∧ c t (e i.castSucc) ≤ a i + 1 := fun t i => step (Fin.le_last t) _
    have sz : ∀ t, ∑ i : Fin d, c t (e i.castSucc) = ∑ i, a i + (d - t.val) := fun t => by
      have h1 := sn t; have h2 := sn (Fin.last d)
      rw [size_names e, lastr] at h1 h2
      simp only [Fin.val_last] at h2
      show ∑ i : Fin d, cum (n t).at (e i.castSucc) = ∑ i : Fin d, cum (n (Fin.last d)).at (e i.castSucc) + _
      omega
    have c0 : ∀ i, c 0 (e i.castSucc) = a i + 1 := by
      have := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ (univ : Finset (Fin d))) => (two 0 i).2).1 (by rw [sz, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin]; simp)
      exact fun i => this i (mem_univ i)
    -- the step that lowers the coordinate i
    have pe : ∀ i : Fin d, ∃ s : Fin d, ∀ t : Fin (d + 1), c t (e i.castSucc) = a i + if t.val ≤ s.val then 1 else 0 := fun i => by
      obtain ⟨s, hs, ms⟩ := (univ.filter fun t => c t (e i.castSucc) = a i + 1).exists_max_image id ⟨0, mem_filter.2 ⟨mem_univ _, c0 i⟩⟩
      have hs := (mem_filter.1 hs).2
      have sl : s.val < d := by
        rcases (Fin.le_last s).lt_or_eq with q | q
        · exact q
        · rw [q] at hs; exact absurd hs (Nat.succ_ne_self _).symm
      refine ⟨⟨s.val, sl⟩, fun t => ?_⟩
      split_ifs with q
      · exact le_antisymm (two t i).2 (hs ▸ (step (show t ≤ s from q) _).1)
      · have h1 := two t i
        have h2 : c t (e i.castSucc) ≠ a i + 1 := fun k => q (ms t (mem_filter.2 ⟨mem_univ t, k⟩))
        omega
    choose π hπ using pe
    have πi : Function.Injective π := fun i i' h => by
      by_contra ii
      have h1 := sz (π i).castSucc; have h2 := sz (π i).succ
      have lt : ∑ j : Fin d, (c (π i).succ (e j.castSucc) + ((if j = i then 1 else 0) + if j = i' then 1 else 0)) ≤ ∑ j : Fin d, c (π i).castSucc (e j.castSucc) := Finset.sum_le_sum fun j _ => by
        have h3 := hπ j (π i).castSucc; have h4 := hπ j (π i).succ
        simp only [Fin.val_castSucc, Fin.val_succ] at h3 h4
        rw [h3, h4]
        by_cases q : j = i
        · subst q; rw [ite_eq_left rfl, ite_eq_right ii, ite_eq_left le_rfl, ite_eq_right (by omega)]
        · by_cases q' : j = i'
          · subst q'; rw [ite_eq_right q, ite_eq_left rfl, h, ite_eq_left le_rfl, ite_eq_right (by omega)]
          · rw [ite_eq_right q, ite_eq_right q']; split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq', ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), h1, h2] at lt
      simp only [Fin.val_castSucc, Fin.val_succ] at lt
      have := (π i).2; omega
    let p : Equiv.Perm (Fin d) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 πi)
    have ar : ∀ i, a i < r := fun i => by have := cum_le_r (n 0) (e i.castSucc); have k : cum (n 0).at (e i.castSucc) = a i + 1 := c0 i; omega
    let u : Fin d → Fin r := fun j => ⟨a (p.symm j), ar _⟩
    have up' : ∀ i, u (p i) = ⟨a i, ar i⟩ := fun i => Fin.ext (by show a (p.symm (p i)) = a i; rw [Equiv.symm_apply_apply])
    have ps : p = Tuple.sort u := Tuple.eq_sort_iff.2 ⟨fun i j h => by
        show u (p i) ≤ u (p j); rw [up', up']
        exact cum_mono _ (e.monotone (Fin.castSucc_le_castSucc_iff.2 h)), fun i j h q => by
        rw [up', up'] at q
        have q : a i = a j := congrArg Fin.val q
        have h1 := hπ i (π i).castSucc; have h2 := hπ j (π i).castSucc
        have h3 : c (π i).castSucc (e i.castSucc) ≤ c (π i).castSucc (e j.castSucc) := cum_mono _ (e.monotone (Fin.castSucc_le_castSucc_iff.2 h))
        simp only [Fin.val_castSucc, le_refl, ite_true] at h1 h2
        have h4 : (π i).val ≤ (π j).val := by by_contra k; rw [ite_eq_right k] at h2; omega
        exact h4⟩
    refine ⟨u, eq_of_subset_of_card_le (fun l hl => ?_) (by rw [Tc, card])⟩
    obtain ⟨t, -, rfl⟩ := mem_image.1 hl
    have : N u t = n t := lists_inj (by
      show cum (N u t).at = c t
      rw [hN]
      refine funext (all_names e (p := fun w => stage e u t w = c t w) ?_ fun i => ?_)
      · rw [stage_last]; exact (lastr (n t)).symm
      · rw [stage_at, ← ps, up', hπ]; rfl)
    rw [this]; exact hn t
  have : {σ : Finset (Lists W r) | σ ∈ Edge Set.univ r ∧ σ.card = d + 1} = Set.range Top := by
    ext σ; constructor
    · rintro ⟨h1, h2⟩; exact surj σ h1 h2
    · rintro ⟨u, rfl⟩; exact ⟨Tm u, Tc u⟩
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ Ti, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **"The edgewise subdivision of a simplex into r³ small simplices"**: a simplex of dimension 3 has four names. -/
theorem edge_count_three (hW : Fintype.card W = 4) (r : ℕ) : {σ : Finset (Lists W r) | σ ∈ Edge Set.univ r ∧ σ.card = 4}.ncard = r ^ 3 := edge_count hW r

end count

end MarkedFacets.Remarks.Collar
