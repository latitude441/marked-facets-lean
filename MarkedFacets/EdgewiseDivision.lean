/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CollarRule

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, "Fine subdivisions": the edgewise subdivision of a complex with ordered names

PRINTED (Section 10): "The edgewise subdivision of a simplex into r³ small simplices is given by an order of the names of the vertices. It agrees on common faces, […]" and (in "Collars") "take the edgewise subdivision outside the thin collar".

HAND PROOF. Let x be the list of barycentric coordinates of a point, for the ordered names W, and s_w = r Σ_{v ≤ w} x_v. For 0 < t ≤ 1 let N_t(w) = ⌊s_w + 1 - t⌋. These are the partial sums of a list n_t of numbers in {0, …, r} with the sum r, and n_t is 0 where x is 0. We have N_t(w) = ⌊s_w⌋ + 1 if t ≤ frac s_w, else ⌊s_w⌋. So for t' ≤ t we have N_t ≤ N_{t'} ≤ N_t + 1: the lists n_t are a simplex of the table. The integral of N_t(w) over t is s_w. So x is the mixture of the points n_t/r, where the weight of n is the length of {t : n_t = n} (`mix_exists`).
Uniqueness. Let two mixtures γ, γ' of simplices of the table have one point. The coordinates x of the old simplex are determined, so s is determined. All partial sums N(w) of the lists in γ are in {⌊s_w⌋, ⌊s_w⌋ + 1}, because the least one has a positive weight; also for γ'. If n is in γ, and N(w) = ⌊s_w⌋ + 1, N(v) = ⌊s_v⌋, then frac s_v < frac s_w: each list of γ that is greater at v is greater than n, so it is greater at w, and n is greater at w only. So a list of γ and a list of γ' are comparable. In a chain with differences 0 and 1 take the greatest list n with a weight in γ - γ' and the next one n'; at a place w with N'(w) < N(w) all other lists have the value N(w) - 1; so the weight of n in γ - γ' is 0 (`chain_zero`).

FIDELITY. `Division P 𝒯 X`: 𝒯 is a table (a list of sets of names) and P gives the positions; parts of simplices are simplices, each point has at most one list of weights with support in the table, and the simplices fill exactly X. `Division.complex` gives the usual form: the vertices of a simplex are affinely independent, two simplices meet in the simplex of their common names. `Lists W r` are the names of the new vertices: lists n of numbers ≥ 0 with the sum r; the position is Σ (n_w/r) P_w. `Edge 𝒯 r` is the table of the edgewise subdivision: sets of lists whose old names are together in one simplex of 𝒯 and such that for any two of them the partial sums satisfy N ≤ N' ≤ N + 1, or the same with N and N' exchanged. This is the definition by Edelsbrunner and Grayson in the form of partial sums. No position occurs in `Edge`, so it is one constant table. `edgewise_division`: it is a division of the same set X; because one table is used for the whole complex, "it agrees on common faces" is part of the statement (and `edge_face`: over a face the subdivision is that of the face). The number r³ of the simplices is not stated here.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `edgewise_division` WEAKER: the subdivision is a triangulation of the same set. Missing: the number r³ of the simplices, and that they have finitely many shapes. `edge_face` SAME: it agrees on common faces. `Division.complex` is no printed statement; it says that a division is a simplicial complex in the usual sense.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Chains of integer lists -/

section chain

variable {I W : Type} [Fintype I] [Fintype W] {c : I → W → ℕ}

/-- two lists of partial sums are neighbours -/
def Near (a b : W → ℕ) : Prop := (∀ w, a w ≤ b w ∧ b w ≤ a w + 1) ∨ ∀ w, b w ≤ a w ∧ a w ≤ b w + 1

/-- the size of a list -/
def size (a : W → ℕ) : ℕ := ∑ w, a w

theorem near_le {a b : W → ℕ} (h : Near a b) (s : size a ≤ size b) : ∀ w, a w ≤ b w ∧ b w ≤ a w + 1 := by
  rcases h with h | h
  · exact h
  · have e : size b ≤ size a := Finset.sum_le_sum fun w _ => (h w).1
    have := (Finset.sum_eq_sum_iff_of_le fun w _ => (h w).1).1 (le_antisymm e s)
    intro w; have := this w (mem_univ w); omega

/-- In a chain: a list that is not the least one is separated from all smaller ones at one place. -/
theorem separate (ci : Function.Injective c) {A : Finset I} (h : ∀ i ∈ A, ∀ j ∈ A, Near (c i) (c j)) {n : I} (hn : n ∈ A) (l : ∃ i ∈ A, size (c i) < size (c n)) :
    ∃ w, ∀ i ∈ A, (size (c n) ≤ size (c i) → c i w = c n w) ∧ (size (c i) < size (c n) → c i w + 1 = c n w) := by
  obtain ⟨i0, h0, l0⟩ := l
  obtain ⟨k, hk, mk⟩ := (A.filter fun i => size (c i) < size (c n)).exists_max_image (fun i => size (c i)) ⟨i0, mem_filter.2 ⟨h0, l0⟩⟩
  obtain ⟨kA, kl⟩ := mem_filter.1 hk
  obtain ⟨w, hw⟩ : ∃ w, c k w < c n w := by
    by_contra q; push Not at q
    exact absurd (Finset.sum_le_sum fun w _ => q w : size (c n) ≤ size (c k)) (not_le.2 kl)
  refine ⟨w, fun i hi => ⟨fun g => ?_, fun g => ?_⟩⟩
  · have a := near_le (h n hn i hi) g w
    have b := near_le (h k kA i hi) (kl.le.trans g) w
    omega
  · have a := near_le (h i hi k kA) (mk i (mem_filter.2 ⟨hi, g⟩)) w
    have b := near_le (h i hi n hn) g.le w
    omega

theorem chain_zero (ci : Function.Injective c) {A : Finset I} (h : ∀ i ∈ A, ∀ j ∈ A, Near (c i) (c j)) {δ : I → ℝ} (s : supp δ ⊆ A) (d0 : ∑ i, δ i = 0) (d1 : ∀ w, ∑ i, δ i * c i w = 0) : ∀ i, δ i = 0 := by
  by_contra q; push Not at q
  obtain ⟨i0, h0⟩ := q
  obtain ⟨n, hn, mn⟩ := (supp δ).exists_max_image (fun i => size (c i)) ⟨i0, mem_supp.2 h0⟩
  refine mem_supp.1 hn ?_
  have top : ∀ i ∈ supp δ, size (c n) ≤ size (c i) → i = n := fun i hi g => ci (funext fun w =>
    le_antisymm (near_le (h i (s hi) n (s hn)) (mn i hi) w).1 (near_le (h n (s hn) i (s hi)) g w).1)
  by_cases l : ∃ i ∈ supp δ, size (c i) < size (c n)
  · obtain ⟨w, hw⟩ := separate ci (fun i hi j hj => h i (s hi) j (s hj)) hn l
    have e : ∑ i, δ i * ((c i w : ℝ) - (c n w - 1)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, d0, d1]; ring
    rw [Finset.sum_eq_single n (fun i _ hi => ?_) (fun k => absurd (mem_univ _) k)] at e
    · linarith
    · by_cases z : δ i = 0
      · rw [z, zero_mul]
      · have g : size (c i) < size (c n) := by
          by_contra k; exact hi (top i (mem_supp.2 z) (not_lt.1 k))
        have : (c i w : ℝ) + 1 = c n w := by exact_mod_cast (hw i (mem_supp.2 z)).2 g
        rw [← this]; ring
  · push Not at l
    rw [Finset.sum_eq_single n (fun i _ hi => ?_) (fun k => absurd (mem_univ _) k)] at d0
    · exact d0
    · by_contra z; exact hi (top i (mem_supp.2 z) (l i (mem_supp.2 z)))

/-- the values of the lists of a mixture are the integer part of the value of the mixture, or one more -/
theorem floor_or {γ : I → ℝ} (g0 : ∀ i, 0 ≤ γ i) (g1 : ∑ i, γ i = 1) (h : ∀ i ∈ supp γ, ∀ j ∈ supp γ, Near (c i) (c j)) (w : W) {i : I} (hi : i ∈ supp γ) :
    (c i w : ℤ) = ⌊∑ i, γ i * c i w⌋ ∨ (c i w : ℤ) = ⌊∑ i, γ i * c i w⌋ + 1 := by
  obtain ⟨n, hn, mn⟩ := (supp γ).exists_min_image (fun i => size (c i)) ⟨i, hi⟩
  have v : ∀ j ∈ supp γ, c n w ≤ c j w ∧ c j w ≤ c n w + 1 := fun j hj => near_le (h n hn j hj) (mn j hj) w
  have e : ∑ i, γ i * c i w = c n w + ∑ i, γ i * ((c i w : ℝ) - c n w) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g1]; ring
  have t : ∀ j, 0 ≤ γ j * ((c j w : ℝ) - c n w) ∧ γ j * ((c j w : ℝ) - c n w) ≤ γ j := fun j => by
    by_cases z : γ j = 0
    · simp [z]
    · have a := v j (mem_supp.2 z)
      have a1 : (c n w : ℝ) ≤ c j w := by exact_mod_cast a.1
      have a2 : (c j w : ℝ) ≤ c n w + 1 := by exact_mod_cast a.2
      constructor
      · exact mul_nonneg (g0 j) (by linarith)
      · nlinarith [g0 j]
  have f : ⌊∑ i, γ i * c i w⌋ = (c n w : ℤ) := by
    rw [Int.floor_eq_iff, e]
    constructor
    · have : 0 ≤ ∑ i, γ i * ((c i w : ℝ) - c n w) := Finset.sum_nonneg fun j _ => (t j).1
      push_cast; linarith
    · have : ∑ i, γ i * ((c i w : ℝ) - c n w) < ∑ i, γ i := Finset.sum_lt_sum (fun j _ => (t j).2) ⟨n, mem_univ n, by
        rw [sub_self, mul_zero]; exact lt_of_le_of_ne (g0 n) (Ne.symm (mem_supp.1 hn))⟩
      push_cast; linarith
  have := v i hi
  rw [f]; omega

theorem frac_lt {γ : I → ℝ} (g0 : ∀ i, 0 ≤ γ i) (g1 : ∑ i, γ i = 1) (h : ∀ i ∈ supp γ, ∀ j ∈ supp γ, Near (c i) (c j)) {n : I} (hn : n ∈ supp γ) {v w : W}
    (hw : (c n w : ℤ) = ⌊∑ i, γ i * c i w⌋ + 1) (hv : (c n v : ℤ) = ⌊∑ i, γ i * c i v⌋) : Int.fract (∑ i, γ i * c i v) < Int.fract (∑ i, γ i * c i w) := by
  have e : ∀ u, Int.fract (∑ i, γ i * c i u) = ∑ i, γ i * ((c i u : ℝ) - ⌊∑ i, γ i * c i u⌋) := fun u => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g1, one_mul]; rfl
  rw [e, e]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨n, mem_univ n, ?_⟩
  · by_cases z : γ j = 0
    · simp [z]
    · have hj := mem_supp.2 z
      refine mul_le_mul_of_nonneg_left ?_ (g0 j)
      have a := floor_or g0 g1 h v hj
      have b := floor_or g0 g1 h w hj
      have k : (c j v : ℤ) - ⌊∑ i, γ i * c i v⌋ ≤ (c j w : ℤ) - ⌊∑ i, γ i * c i w⌋ := by
        rcases h n hn j hj with q | q
        · have := q v; have := q w; omega
        · have := q v; have := q w; omega
      exact_mod_cast k
  · have a1 : (c n w : ℝ) = ⌊∑ i, γ i * c i w⌋ + 1 := by exact_mod_cast hw
    have a2 : (c n v : ℝ) = ⌊∑ i, γ i * c i v⌋ := by exact_mod_cast hv
    rw [a1, a2]
    have : 0 < γ n := lt_of_le_of_ne (g0 n) (Ne.symm (mem_supp.1 hn))
    nlinarith

/-- **A point has one mixture of a chain.** -/
theorem chain_unique (ci : Function.Injective c) {γ γ' : I → ℝ} (g0 : ∀ i, 0 ≤ γ i) (g0' : ∀ i, 0 ≤ γ' i) (g1 : ∑ i, γ i = 1) (g1' : ∑ i, γ' i = 1)
    (h : ∀ i ∈ supp γ, ∀ j ∈ supp γ, Near (c i) (c j)) (h' : ∀ i ∈ supp γ', ∀ j ∈ supp γ', Near (c i) (c j)) (e : ∀ w, ∑ i, γ i * c i w = ∑ i, γ' i * c i w) : γ = γ' := by
  have cross : ∀ i ∈ supp γ, ∀ j ∈ supp γ', Near (c i) (c j) := fun i hi j hj => by
    have a := fun w => floor_or g0 g1 h w hi
    have b := fun w => floor_or g0' g1' h' w hj
    by_contra q
    unfold Near at q; push Not at q
    obtain ⟨⟨w, hw⟩, v, hv⟩ := q
    have aw := a w; have bw := b w; have av := a v; have bv := b v
    rw [← e] at bw bv
    have k1 : c j w < c i w := by
      by_contra k; have := hw (not_lt.1 k); omega
    have k2 : c i v < c j v := by
      by_contra k; have := hv (not_lt.1 k); omega
    have r1 := frac_lt g0 g1 h hi (v := v) (w := w) (by omega) (by omega)
    have r2 := frac_lt g0' g1' h' hj (v := w) (w := v) (by rw [← e]; omega) (by rw [← e]; omega)
    rw [← e, ← e] at r2
    exact lt_asymm r1 r2
  have sym : ∀ {a b : W → ℕ}, Near a b → Near b a := fun h => h.symm
  have := chain_zero ci (A := supp γ ∪ supp γ') (δ := fun i => γ i - γ' i) (fun i hi j hj => by
      rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hj with hj | hj
      exacts [h i hi j hj, cross i hi j hj, sym (cross j hj i hi), h' i hi j hj])
    (fun i hi => by
      by_contra k; rw [mem_union, not_or, mem_supp, mem_supp, not_not, not_not] at k
      exact mem_supp.1 hi (by rw [k.1, k.2, sub_zero]))
    (by rw [Finset.sum_sub_distrib, g1, g1', sub_self]) (fun w => by simp only [sub_mul, Finset.sum_sub_distrib]; rw [e, sub_self])
  funext i; exact sub_eq_zero.1 (this i)

end chain

/-! ### Partial sums -/

section cum

variable {W : Type} [Fintype W] [LinearOrder W]

/-- the partial sum up to `w` -/
noncomputable def cum {M : Type} [AddCommMonoid M] (x : W → M) (w : W) : M := ∑ v ∈ univ.filter (· ≤ w), x v

/-- the partial sum before `w` -/
noncomputable def cumlt {M : Type} [AddCommMonoid M] (x : W → M) (w : W) : M := ∑ v ∈ univ.filter (· < w), x v

theorem cum_eq {M : Type} [AddCommMonoid M] (x : W → M) (w : W) : cum x w = cumlt x w + x w := by
  have : univ.filter (· ≤ w) = insert w (univ.filter (· < w)) := by ext v; simp [le_iff_eq_or_lt]
  unfold cum cumlt; rw [this, Finset.sum_insert (by simp), add_comm]

theorem cum_inj {M : Type} [AddCommGroup M] {x y : W → M} (h : ∀ w, cum x w = cum y w) : x = y := by
  funext w
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    have e : cumlt x w = cumlt y w := Finset.sum_congr rfl fun v hv => ih v (mem_filter.1 hv).2
    have := h w
    rw [cum_eq, cum_eq, e] at this
    exact add_left_cancel this

/-- a telescope over an ordered set -/
theorem telescope {M : Type} [AddCommGroup M] (F : ℝ → M) (x : W → ℝ) (w : W) : ∑ v ∈ univ.filter (· ≤ w), (F (cum x v) - F (cumlt x v)) = F (cum x w) - F 0 := by
  have key : ∀ s : Finset W, ∑ v ∈ s, (F (∑ u ∈ s.filter (· ≤ v), x u) - F (∑ u ∈ s.filter (· < v), x u)) = F (∑ u ∈ s, x u) - F 0 := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s h ih =>
      have as : a ∉ s := fun k => lt_irrefl _ (h a k)
      rw [Finset.sum_insert as]
      have e1 : (insert a s).filter (· ≤ a) = insert a s := filter_true_of_mem fun u hu => by
        rcases mem_insert.1 hu with rfl | hu
        exacts [le_rfl, (h u hu).le]
      have e2 : (insert a s).filter (· < a) = s := by
        rw [filter_insert, ite_eq_right (lt_irrefl a)]; exact filter_true_of_mem fun u hu => h u hu
      have e3 : ∑ v ∈ s, (F (∑ u ∈ (insert a s).filter (· ≤ v), x u) - F (∑ u ∈ (insert a s).filter (· < v), x u)) = ∑ v ∈ s, (F (∑ u ∈ s.filter (· ≤ v), x u) - F (∑ u ∈ s.filter (· < v), x u)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [filter_insert, filter_insert, ite_eq_right (not_le.2 (h v hv)), ite_eq_right (not_lt.2 (h v hv).le)]
      rw [e1, e2, e3, ih]; abel
  have := key (univ.filter (· ≤ w))
  rw [show cum x w = ∑ u ∈ univ.filter (· ≤ w), x u from rfl, ← this]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := (mem_filter.1 hv).2
  have e1 : (univ.filter (· ≤ w)).filter (· ≤ v) = univ.filter (· ≤ v) := by
    ext u; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun k => k.2, fun k => ⟨k.trans hv, k⟩⟩
  have e2 : (univ.filter (· ≤ w)).filter (· < v) = univ.filter (· < v) := by
    ext u; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun k => k.2, fun k => ⟨k.le.trans hv, k⟩⟩
  rw [e1, e2]; rfl

theorem cum_last {M : Type} [AddCommMonoid M] (x : W → M) {w : W} (h : ∀ v, v ≤ w) : cum x w = ∑ v, x v := by
  unfold cum; rw [filter_true_of_mem fun v _ => h v]

theorem last_exists [Nonempty W] : ∃ w : W, ∀ v, v ≤ w := by
  obtain ⟨w, -, h⟩ := (univ : Finset W).exists_max_image id univ_nonempty
  exact ⟨w, fun v => h v (mem_univ v)⟩

theorem telescope_all {M : Type} [AddCommGroup M] (F : ℝ → M) (x : W → ℝ) : ∑ v, (F (cum x v) - F (cumlt x v)) = F (∑ v, x v) - F 0 := by
  rcases isEmpty_or_nonempty W with e | e
  · simp
  · obtain ⟨w, hw⟩ := last_exists (W := W)
    have := telescope F x w
    rwa [filter_true_of_mem fun v _ => hw v, cum_last x hw] at this

end cum

/-! ### Divisions -/

section division

variable {E : Type} [AddCommGroup E] [Module ℝ E] {N : Type} [Fintype N]

/-- a list of weights with support in the table -/
structure Wt (𝒯 : Set (Finset N)) (w : N → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  tab : supp w ∈ 𝒯

/-- **A division of the set `X`** with the table `𝒯` and the positions `P`: parts of simplices are simplices, each point has at most one list of weights, and the simplices fill `X`. -/
structure Division (P : N → E) (𝒯 : Set (Finset N)) (X : Set E) : Prop where
  down : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯
  inj : ∀ w w', Wt 𝒯 w → Wt 𝒯 w' → ∑ i, w i • P i = ∑ i, w' i • P i → w = w'
  fill : ∀ x, x ∈ X ↔ ∃ w, Wt 𝒯 w ∧ x = ∑ i, w i • P i

/-- **A division is a geometric simplicial complex**: the vertices of each simplex are affinely independent, and two simplices meet in the simplex of their common names. -/
theorem Division.complex {P : N → E} {𝒯 : Set (Finset N)} {X : Set E} (D : Division P 𝒯 X) :
    (∀ σ ∈ 𝒯, AffineIndependent ℝ fun i : σ => P i) ∧
    ∀ σ ∈ 𝒯, ∀ σ' ∈ 𝒯, convexHull ℝ (P '' σ) ∩ convexHull ℝ (P '' σ') = convexHull ℝ (P '' (σ ∩ σ' : Finset N)) := by
  have wo : ∀ σ ∈ 𝒯, ∀ w : N → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, w i ≠ 0 → i ∈ σ) → Wt 𝒯 w := fun σ hσ w w0 w1 s =>
    ⟨w0, w1, D.down σ hσ _ fun i hi => s i (mem_supp.1 hi)⟩
  constructor
  · intro σ hσ
    rw [affineIndependent_iff]
    intro s w w0 w1 i hi
    let l : N → ℝ := fun j => if hj : j ∈ σ then (if (⟨j, hj⟩ : σ) ∈ s then w ⟨j, hj⟩ else 0) else 0
    have ls : ∀ j, j ∉ σ → l j = 0 := fun j hj => dite_eq_right hj
    have lv : ∀ j : σ, l j = if j ∈ s then w j else 0 := fun j => dite_eq_left j.2
    have l0 : ∑ j, l j = 0 := by
      rw [← Finset.sum_subset (subset_univ σ) fun j _ hj => ls j hj, ← Finset.sum_coe_sort σ, ← w0]
      rw [Finset.sum_congr rfl fun j _ => lv j, Finset.sum_ite_mem, univ_inter]
    have l1 : ∑ j, l j • P j = 0 := by
      rw [← Finset.sum_subset (subset_univ σ) fun j _ hj => by rw [ls j hj, zero_smul], ← Finset.sum_coe_sort σ, ← w1]
      rw [Finset.sum_congr rfl fun j _ => by rw [lv j, ite_smul, zero_smul], Finset.sum_ite_mem, univ_inter]
    have n0 : 0 < (σ.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨_, i.2⟩
    set M := 1 + ∑ j, |l j| with hM
    have M0 : 0 < M := by have : 0 ≤ ∑ j, |l j| := Finset.sum_nonneg fun j _ => abs_nonneg _; linarith
    have lM : ∀ j, -M ≤ l j := fun j => by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (l j)) (mem_univ j); linarith [neg_abs_le (l j)]
    let f : ℝ → N → ℝ := fun t j => (σ.card : ℝ)⁻¹ * (if j ∈ σ then 1 else 0) + t * l j
    have fs : ∀ t, ∑ j, f t j = 1 := fun t => by
      show ∑ j, (_ + _) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l0, Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ n0.ne', mul_zero, add_zero]
    have fp : ∀ t, ∑ j, f t j • P j = ∑ j, f 0 j • P j := fun t => by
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
    have e := D.inj _ _ (wo σ hσ _ (fn t t0.le (div_mul_cancel₀ _ M0.ne').le) (fs t) (fo t)) (wo σ hσ _ (fn 0 le_rfl (by rw [zero_mul]; exact (inv_pos.2 n0).le)) (fs 0) (fo 0)) (fp t)
    have e' : t * l i = 0 * l i := add_left_cancel (congrFun e i)
    rw [zero_mul] at e'
    have := (mul_eq_zero.1 e').resolve_left t0.ne'
    rwa [lv i, ite_eq_left hi] at this
  · intro σ hσ σ' hσ'
    ext x
    rw [Set.mem_inter_iff, hull_part, hull_part, hull_part]
    constructor
    · rintro ⟨⟨l, l0, l1, ls, e⟩, l', l0', l1', ls', e'⟩
      obtain rfl := D.inj _ _ (wo σ hσ l l0 l1 ls) (wo σ' hσ' l' l0' l1' ls') (e.symm.trans e')
      exact ⟨l, l0, l1, fun i hi => mem_inter.2 ⟨ls i hi, ls' i hi⟩, e⟩
    · rintro ⟨l, l0, l1, ls, e⟩
      exact ⟨⟨l, l0, l1, fun i hi => (mem_inter.1 (ls i hi)).1, e⟩, l, l0, l1, fun i hi => (mem_inter.1 (ls i hi)).2, e⟩

end division

/-! ### The edgewise subdivision -/

section edgewise

variable {E : Type} [AddCommGroup E] [Module ℝ E] {W : Type} [Fintype W] [LinearOrder W]

/-- The names of the vertices of the edgewise subdivision into parts of the size `1/r`: the lists of numbers `≥ 0` with the sum `r`. -/
def Lists (W : Type) [Fintype W] (r : ℕ) : Type := {n : W → Fin (r + 1) // ∑ w, (n w : ℕ) = r}

noncomputable instance (r : ℕ) : Fintype (Lists W r) := Subtype.fintype _

/-- the number at the old name `w` -/
def Lists.at {r : ℕ} (n : Lists W r) (w : W) : ℕ := (n.1 w : ℕ)

/-- the old names that a list uses -/
noncomputable def Lists.car {r : ℕ} (n : Lists W r) : Finset W := univ.filter fun w => n.at w ≠ 0

/-- **The table of the edgewise subdivision.** -/
def Edge (𝒯 : Set (Finset W)) (r : ℕ) : Set (Finset (Lists W r)) :=
  {σ | σ.biUnion Lists.car ∈ 𝒯 ∧ ∀ n ∈ σ, ∀ n' ∈ σ, Near (cum n.at) (cum n'.at)}

/-- the position of a new vertex -/
noncomputable def place (P : W → E) {r : ℕ} (n : Lists W r) : E := ∑ w, ((n.at w : ℝ) / r) • P w

variable {r : ℕ}

theorem Lists.ext' {n n' : Lists W r} (h : ∀ w, n.at w = n'.at w) : n = n' := Subtype.ext (funext fun w => Fin.ext (h w))

theorem cum_cast (n : Lists W r) (w : W) : ((cum n.at w : ℕ) : ℝ) = cum (fun v => (n.at v : ℝ)) w := by unfold cum; push_cast; rfl

theorem lists_inj : Function.Injective fun n : Lists W r => cum n.at := fun n n' h => by
  have : (fun v => (n.at v : ℝ)) = fun v => (n'.at v : ℝ) := cum_inj fun w => by rw [← cum_cast, ← cum_cast]; exact_mod_cast congrFun h w
  exact Lists.ext' fun w => by exact_mod_cast congrFun this w

/-- the coordinates of a mixture of lists -/
noncomputable def mix (γ : Lists W r → ℝ) (w : W) : ℝ := ∑ n, γ n * (n.at w / r)

theorem mix_place (P : W → E) (γ : Lists W r → ℝ) : ∑ n, γ n • place P n = ∑ w, mix γ w • P w := by
  unfold place mix; simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem mix_cum (r0 : 0 < r) (γ : Lists W r → ℝ) (w : W) : ∑ n, γ n * (cum n.at w : ℕ) = r * cum (mix γ) w := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  unfold mix
  simp only [cum_cast]; unfold cum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n _ => by field_simp

theorem mix_wt (r0 : 0 < r) {𝒯 : Set (Finset W)} {γ : Lists W r → ℝ} (h : Wt (Edge 𝒯 r) γ) (d : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) : Wt 𝒯 (mix γ) := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  refine ⟨fun w => Finset.sum_nonneg fun n _ => mul_nonneg (h.nn n) (by positivity), ?_, d _ h.tab.1 _ fun w hw => ?_⟩
  · unfold mix; rw [Finset.sum_comm, ← h.one]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have : ∑ w, (n.at w : ℝ) = r := by exact_mod_cast n.2
    rw [this, div_self r0, mul_one]
  · obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mem_supp (f := mix γ)).1 hw)
    refine mem_biUnion.2 ⟨n, mem_supp.2 (left_ne_zero_of_mul hn), mem_filter.2 ⟨mem_univ _, fun k => hn ?_⟩⟩
    rw [k]; simp

open MeasureTheory Set in
/-- **Each list of coordinates is a mixture of a simplex of the edgewise subdivision.** -/
theorem mix_exists (r0 : 0 < r) {x : W → ℝ} (x0 : ∀ w, 0 ≤ x w) (x1 : ∑ w, x w = 1) :
    ∃ γ : Lists W r → ℝ, (∀ n, 0 ≤ γ n) ∧ ∑ n, γ n = 1 ∧ (∀ n ∈ supp γ, n.car ⊆ supp x) ∧ (∀ n ∈ supp γ, ∀ n' ∈ supp γ, Near (cum n.at) (cum n'.at)) ∧ mix γ = x := by
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  let F : ℝ → ℝ → ℤ := fun t s => ⌊r * s + 1 - t⌋
  let d : ℝ → W → ℤ := fun t w => F t (cum x w) - F t (cumlt x w)
  have F0 : ∀ t ∈ Ioc (0 : ℝ) 1, F t 0 = 0 := fun t ht => by
    show ⌊r * 0 + 1 - t⌋ = 0
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.1, ht.2]
  have F1 : ∀ t ∈ Ioc (0 : ℝ) 1, F t 1 = r := fun t ht => by
    show ⌊r * 1 + 1 - t⌋ = _
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.1, ht.2]
  have d0 : ∀ t w, 0 ≤ d t w := fun t w => sub_nonneg.2 (Int.floor_le_floor (by
    have : cumlt x w ≤ cum x w := by rw [cum_eq]; linarith [x0 w]
    nlinarith))
  have dc : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ w, ∑ v ∈ univ.filter (· ≤ w), d t v = F t (cum x w) := fun t ht w => by
    rw [telescope (F t) x w, F0 t ht, sub_zero]
  have d1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∑ v, d t v = r := fun t ht => by
    rw [telescope_all (F t) x, F0 t ht, sub_zero, x1, F1 t ht]
  have dl : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ w, (d t w).toNat < r + 1 := fun t ht w => by
    have := Finset.single_le_sum (fun v _ => d0 t v) (Finset.mem_univ w); rw [d1 t ht] at this; omega
  have ln : ∀ t : Ioc (0 : ℝ) 1, ∑ w, (d t w).toNat = r := fun t => by
    have : ((∑ w, (d t w).toNat : ℕ) : ℤ) = r := by
      push_cast; rw [← d1 t t.2]; exact Finset.sum_congr rfl fun w _ => by rw [Int.ofNat_toNat, max_eq_left (d0 t w)]
    exact_mod_cast this
  let L : Ioc (0 : ℝ) 1 → Lists W r := fun t => ⟨fun w => ⟨(d t w).toNat, dl t t.2 w⟩, ln t⟩
  have La : ∀ t w, ((L t).at w : ℤ) = d t w := fun t w => Int.toNat_of_nonneg (d0 t w)
  have Lc : ∀ t w, ((cum (L t).at w : ℕ) : ℤ) = F t (cum x w) := fun t w => by
    rw [← dc t t.2 w]; unfold cum; push_cast; exact Finset.sum_congr rfl fun v _ => La t v
  -- the two values
  have Fv : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s, F t s = ⌊r * s⌋ + if t ≤ Int.fract (r * s) then 1 else 0 := fun t ht s => by
    show ⌊r * s + 1 - t⌋ = _
    have a := Int.floor_add_fract (r * s); have b := Int.fract_nonneg (r * s); have c := Int.fract_lt_one (r * s)
    rw [Int.floor_eq_iff]
    split_ifs with q
    · push_cast; constructor <;> linarith [ht.1, ht.2]
    · push_cast; constructor <;> linarith [ht.1, ht.2]
  -- the weights
  have ms : ∀ n, MeasurableSet {t : Ioc (0 : ℝ) 1 | L t = n} := fun n => by
    have : {t : Ioc (0 : ℝ) 1 | L t = n} = ⋂ w, {t : Ioc (0 : ℝ) 1 | d t w = n.at w} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h w => by rw [← La, h], fun h => Lists.ext' fun w => by have := La t w; rw [h w] at this; exact_mod_cast this⟩
    rw [this]
    refine MeasurableSet.iInter fun w => ?_
    have m : Measurable fun t : Ioc (0 : ℝ) 1 => d t w :=
      (Int.measurable_floor.comp (measurable_const.sub measurable_subtype_coe)).sub (Int.measurable_floor.comp (measurable_const.sub measurable_subtype_coe))
    exact m (measurableSet_singleton _)
  let μ : Measure (Ioc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have μa : ∀ s, μ s = volume (Subtype.val '' s) := fun s => (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply volume s
  have μu : μ univ = 1 := by rw [μa, image_univ, Subtype.range_coe, Real.volume_Ioc]; simp
  have vol : μ.real univ = 1 := by rw [measureReal_def, μu]; simp
  haveI fin : IsFiniteMeasure μ := ⟨by rw [μu]; exact ENNReal.one_lt_top⟩
  let γ : Lists W r → ℝ := fun n => μ.real {t | L t = n}
  have int : ∀ φ : Lists W r → ℝ, ∑ n, γ n * φ n = ∫ t, φ (L t) ∂μ := fun φ => by
    have e : ∀ t, φ (L t) = ∑ n, ({t | L t = n} : Set (Ioc (0 : ℝ) 1)).indicator (fun _ => φ n) t := fun t => by
      rw [Finset.sum_eq_single (L t) (fun n _ hn => indicator_of_notMem (fun k : L t = n => hn k.symm) _) (fun k => absurd (Finset.mem_univ _) k)]
      exact (indicator_of_mem (show t ∈ ({t' | L t' = L t} : Set (Ioc (0 : ℝ) 1)) from rfl) fun _ => φ (L t)).symm
    simp only [e]
    rw [integral_finsetSum _ fun n _ => (integrable_const _).indicator (ms n)]
    exact Finset.sum_congr rfl fun n _ => by rw [integral_indicator_const _ (ms n), smul_eq_mul]
  have ex : ∀ n ∈ supp γ, ∃ t, L t = n := fun n hn => by
    by_contra k; push Not at k
    refine mem_supp.1 hn ?_
    show μ.real {t | L t = n} = 0
    rw [show {t | L t = n} = (∅ : Set (Ioc (0 : ℝ) 1)) from eq_empty_of_forall_notMem fun t ht => k t ht]; simp
  have g1 : ∑ n, γ n = 1 := by
    have := int fun _ => 1
    simp only [mul_one] at this
    rw [this, integral_const, vol]; simp
  refine ⟨γ, fun n => measureReal_nonneg, g1, ?_, ?_, ?_⟩
  · intro n hn w hw
    obtain ⟨t, rfl⟩ := ex n hn
    refine mem_supp.2 fun k => (Finset.mem_filter.1 hw).2 ?_
    have : d t w = 0 := by show F _ _ - F _ _ = 0; rw [cum_eq, k, add_zero, sub_self]
    have q := La t w; rw [this] at q; exact_mod_cast q
  · intro n hn n' hn'
    obtain ⟨t, rfl⟩ := ex n hn
    obtain ⟨t', rfl⟩ := ex n' hn'
    have a := fun w => Lc t w; have a' := fun w => Lc t' w
    rcases le_total (t : ℝ) t' with q | q
    · refine .inr fun w => ?_
      have b := a w; have b' := a' w
      rw [Fv t t.2] at b; rw [Fv t' t'.2] at b'
      by_cases k : (t : ℝ) ≤ Int.fract (r * cum x w) <;> by_cases k' : (t' : ℝ) ≤ Int.fract (r * cum x w)
      · rw [ite_eq_left k] at b; rw [ite_eq_left k'] at b'; omega
      · rw [ite_eq_left k] at b; rw [ite_eq_right k'] at b'; omega
      · exact absurd (q.trans k') k
      · rw [ite_eq_right k] at b; rw [ite_eq_right k'] at b'; omega
    · refine .inl fun w => ?_
      have b := a w; have b' := a' w
      rw [Fv t t.2] at b; rw [Fv t' t'.2] at b'
      by_cases k : (t : ℝ) ≤ Int.fract (r * cum x w) <;> by_cases k' : (t' : ℝ) ≤ Int.fract (r * cum x w)
      · rw [ite_eq_left k] at b; rw [ite_eq_left k'] at b'; omega
      · exact absurd (q.trans k) k'
      · rw [ite_eq_right k] at b; rw [ite_eq_left k'] at b'; omega
      · rw [ite_eq_right k] at b; rw [ite_eq_right k'] at b'; omega
  · refine cum_inj fun w => ?_
    have e := mix_cum r0 γ w
    rw [int fun n => ((cum n.at w : ℕ) : ℝ)] at e
    have v : ∀ t : Ioc (0 : ℝ) 1, ((cum (L t).at w : ℕ) : ℝ) = ⌊r * cum x w⌋ + ({t | (t : ℝ) ≤ Int.fract (r * cum x w)} : Set (Ioc (0 : ℝ) 1)).indicator (fun _ => (1 : ℝ)) t := fun t => by
      have := Lc t w; rw [Fv t t.2] at this
      have : ((cum (L t).at w : ℕ) : ℝ) = ((⌊r * cum x w⌋ + if (t : ℝ) ≤ Int.fract (r * cum x w) then 1 else 0 : ℤ) : ℝ) := by exact_mod_cast this
      rw [this]; unfold indicator; simp only [mem_ofPred_eq]; push_cast; rfl
    have mI : MeasurableSet ({t | (t : ℝ) ≤ Int.fract (r * cum x w)} : Set (Ioc (0 : ℝ) 1)) := measurableSet_le measurable_subtype_coe measurable_const
    have vI : μ.real {t | (t : ℝ) ≤ Int.fract (r * cum x w)} = Int.fract (r * cum x w) := by
      rw [measureReal_def, μa]
      have : Subtype.val '' ({t | (t : ℝ) ≤ Int.fract (r * cum x w)} : Set (Ioc (0 : ℝ) 1)) = Ioc 0 (Int.fract (r * cum x w)) := by
        ext s; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t.2.1, ht⟩
        · intro hs; exact ⟨⟨s, hs.1, hs.2.trans (Int.fract_lt_one _).le⟩, hs.2, rfl⟩
      rw [this, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (Int.fract_nonneg _)]
    simp only [v] at e
    rw [integral_add (integrable_const _) ((integrable_const _).indicator mI), integral_const, vol, integral_indicator_const _ mI, vI, one_smul, smul_eq_mul, mul_one, Int.floor_add_fract] at e
    exact (mul_left_cancel₀ r0'.ne' e).symm

/-- **The edgewise subdivision is a division of the same set.** -/
theorem edgewise_division (r0 : 0 < r) {P : W → E} {𝒯 : Set (Finset W)} {X : Set E} (D : Division P 𝒯 X) : Division (place P) (Edge 𝒯 r) X := by
  refine ⟨fun A hA B hB => ⟨D.down _ hA.1 _ (biUnion_subset_biUnion_of_subset_left _ hB), fun n hn n' hn' => hA.2 n (hB hn) n' (hB hn')⟩, fun γ γ' h h' e => ?_, fun x => ?_⟩
  · rw [mix_place, mix_place] at e
    have e := D.inj _ _ (mix_wt r0 h D.down) (mix_wt r0 h' D.down) e
    exact chain_unique lists_inj h.nn h'.nn h.one h'.one h.tab.2 h'.tab.2 fun w => by
      show ∑ n, γ n * (cum n.at w : ℕ) = ∑ n, γ' n * (cum n.at w : ℕ)
      rw [mix_cum r0, mix_cum r0, e]
  · rw [D.fill]
    constructor
    · rintro ⟨w, h, rfl⟩
      obtain ⟨γ, g0, g1, g2, g3, g4⟩ := mix_exists r0 h.nn h.one
      exact ⟨γ, ⟨g0, g1, D.down _ h.tab _ (biUnion_subset.2 g2), g3⟩, by rw [mix_place, g4]⟩
    · rintro ⟨γ, h, rfl⟩
      exact ⟨mix γ, mix_wt r0 h D.down, mix_place P γ⟩

/-- It agrees on faces: the simplices that use only names of the set `A` are the simplices of the edgewise subdivision of the part of the table in `A`. -/
theorem edge_face (𝒯 : Set (Finset W)) (A : Finset W) (σ : Finset (Lists W r)) : σ ∈ Edge {B | B ∈ 𝒯 ∧ B ⊆ A} r ↔ σ ∈ Edge 𝒯 r ∧ ∀ n ∈ σ, n.car ⊆ A :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun _ hn => (subset_biUnion_of_mem _ hn).trans h.1.2⟩, fun h => ⟨⟨h.1.1, biUnion_subset.2 h.2⟩, h.1.2⟩⟩

end edgewise

end MarkedFacets.Remarks.Collar
