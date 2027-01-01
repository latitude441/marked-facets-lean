/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Noncollapse

/-!
# Weak supporting planes touch exactly their facets

=== HAND PROOF
A `Fig` is a limit of lifted polytopes: planar points `(X i, Y i)`, heights `h i`, an affine function `l F` for each facet with `h = l F` on `F`, the jump rule `l (L j i) - l (L i j) = s i j * D i j`, positive `s` off the base
triangle, three vertices of a facet never collinear, and only weak inequalities `h <= l F`, `0 <= h`, `0 <= D i j` on the facet on the left of `i -> j`. Claim (`contact`): `h k = l F (q k)` only for `k` in `F`, and `h k > 0` off the base facet.
(1) `sector`: if `d` is on the left of `m -> i` and of `i -> j` then `d - q_i` is a combination of `q_j - q_i` and `q_m - q_i` with coefficients `>= 0`.
(2) Let `F` touch `k`, `k` not in the base. All neighbours of `F` are `>= h k` at `q_k`, so by the jump rule `q_k` is on the left of all edges of `F`. Each facet `K` at `k` is `>= l F` on the vertices of `F` and equal at `q_k`. If `q_k` is inside `F`, all
`l K` are `l F`, against the jump at an edge at `k`. If `q_k` is inside an edge of `F`, all `l K` agree with `l F` on this edge, so by the jump rule all neighbours of `k` are on its line; two neighbours in one facet contradict this. So `q_k = q_i` for a vertex `i` of `F` (`touch`).
(3) `l` is injective on the facets (`inj`): the base function belongs to the base only. If this holds for `F` and `K` is across the edge `ij`, and `l K' = l K`, then by (2) `K'` has the edge at the same place; the facet across it has the same function
as `F`, because both functions support and touch on both sides; so it is `F`, and `K' = K`.
(4) If `q_k = q_i`, take a direction `d` in which no two different functions agree. The facet at `k` with the least value in direction `d` has `d` in its sector, so it is least among all supporting functions; the same at `i`. So a facet at `k` and a facet at `i` have the same function,
by (3) they are one facet, and `k = i`.

=== FIDELITY
This is used for the two facts that the set of the good weights is open and that it is closed. The proof uses no Euler relation and no face lattice of the limit.
-/

@[expose] public section

open Relation Finset

namespace LiftLemma

variable {I Φ : Type} {W : Web I Φ}

/-- `det (q_j - q_i, (x, y) - q_i)`. -/
def D (X Y : I → ℝ) (i j : I) (x y : ℝ) : ℝ := (X j - X i) * (y - Y i) - (Y j - Y i) * (x - X i)

/-- The value of an affine function. -/
def ev (l : Fin 3 → ℝ) (x y : ℝ) : ℝ := l 0 + l 1 * x + l 2 * y

/-- More incidence facts: facets are cycles, the facets are joined across edges, and each facet other than `F0` has a vertex outside `F0`. -/
structure Web.Cycles (W : Web I Φ) (F0 : Φ) : Prop where
  prev : ∀ {v H}, W.At v H → ∃ m, W.Adj m v ∧ W.L m v = H
  next : ∀ {i j}, W.Adj i j → W.At j (W.L i j)
  split : ∀ {i j}, W.Adj i j → W.L i j ≠ W.L j i
  dual : ∀ F, ReflTransGen (fun F F' => ∃ i j, W.Adj i j ∧ W.L i j = F ∧ W.L j i = F') F0 F
  some : ∀ v, ∃ H, W.At v H
  base0 : ∃ v, W.At v F0
  other : ∀ K, K ≠ F0 → ∃ v, W.At v K ∧ ¬ W.At v F0

/-- A lifted drawing with weak inequalities. -/
structure Fig (W : Web I Φ) (F0 : Φ) (X Y h : I → ℝ) (l : Φ → Fin 3 → ℝ) (s : I → I → ℝ) : Prop where
  jump : ∀ i j, W.Adj i j → ∀ x y, ev (l (W.L j i)) x y - ev (l (W.L i j)) x y = s i j * D X Y i j x y
  inc : ∀ i H, W.At i H → h i = ev (l H) (X i) (Y i)
  base : l F0 = 0
  spos : ∀ i j, W.Adj i j → W.L i j ≠ F0 → W.L j i ≠ F0 → 0 < s i j
  out : ∀ i j k, W.Adj i j → W.L j i = F0 → 0 ≤ D X Y i j (X k) (Y k)
  out' : ∀ i j k, W.Adj i j → W.L j i = F0 → ¬ W.At k F0 → 0 < D X Y i j (X k) (Y k)
  tri : ∀ H i j k, W.At i H → W.At j H → W.At k H → i ≠ j → i ≠ k → j ≠ k → D X Y i j (X k) (Y k) ≠ 0
  ori : ∀ i j k, W.Adj i j → W.L i j ≠ F0 → W.At k (W.L i j) → 0 ≤ D X Y i j (X k) (Y k)
  up : ∀ F k, F ≠ F0 → h k ≤ ev (l F) (X k) (Y k)
  low : ∀ k, 0 ≤ h k

theorem sector {X Y : I → ℝ} {i j m : I} {x y : ℝ} (d : 0 < D X Y i j (X m) (Y m)) (d1 : 0 ≤ D X Y m i x y) (d2 : 0 ≤ D X Y i j x y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - X i = a * (X j - X i) + b * (X m - X i) ∧ y - Y i = a * (Y j - Y i) + b * (Y m - Y i) ∧ a * D X Y i j (X m) (Y m) = D X Y m i x y ∧ b * D X Y i j (X m) (Y m) = D X Y i j x y := by
  refine ⟨D X Y m i x y / D X Y i j (X m) (Y m), D X Y i j x y / D X Y i j (X m) (Y m), div_nonneg d1 d.le, div_nonneg d2 d.le, ?_, ?_, div_mul_cancel₀ _ d.ne', div_mul_cancel₀ _ d.ne'⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d.ne']; unfold D; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d.ne']; unfold D; ring

theorem ev_comb {l : Fin 3 → ℝ} {X Y : I → ℝ} {i j m : I} {x y a b : ℝ} (e1 : x - X i = a * (X j - X i) + b * (X m - X i)) (e2 : y - Y i = a * (Y j - Y i) + b * (Y m - Y i)) :
    ev l x y - ev l (X i) (Y i) = a * (ev l (X j) (Y j) - ev l (X i) (Y i)) + b * (ev l (X m) (Y m) - ev l (X i) (Y i)) := by
  have h1 : x = X i + (a * (X j - X i) + b * (X m - X i)) := by linarith
  have h2 : y = Y i + (a * (Y j - Y i) + b * (Y m - Y i)) := by linarith
  rw [h1, h2]; unfold ev; ring

/-- An affine function with three zeros that are not collinear is zero. -/
theorem ev_zero {l : Fin 3 → ℝ} {X Y : I → ℝ} {i j m : I} (d : D X Y i j (X m) (Y m) ≠ 0) (h1 : ev l (X i) (Y i) = 0) (h2 : ev l (X j) (Y j) = 0) (h3 : ev l (X m) (Y m) = 0) : l = 0 := by
  have a1 : l 1 * D X Y i j (X m) (Y m) = 0 := by
    have : l 1 * D X Y i j (X m) (Y m) = (ev l (X j) (Y j) - ev l (X i) (Y i)) * (Y m - Y i) - (ev l (X m) (Y m) - ev l (X i) (Y i)) * (Y j - Y i) := by unfold ev D; ring
    rw [this, h1, h2, h3]; ring
  have a2 : l 2 * D X Y i j (X m) (Y m) = 0 := by
    have : l 2 * D X Y i j (X m) (Y m) = (ev l (X m) (Y m) - ev l (X i) (Y i)) * (X j - X i) - (ev l (X j) (Y j) - ev l (X i) (Y i)) * (X m - X i) := by unfold ev D; ring
    rw [this, h1, h2, h3]; ring
  have b1 := (mul_eq_zero.1 a1).resolve_right d
  have b2 := (mul_eq_zero.1 a2).resolve_right d
  have b0 : l 0 = 0 := by unfold ev at h1; rw [b1, b2] at h1; linarith
  funext x; fin_cases x; exacts [b0, b1, b2]

theorem ev_sub (l l' : Fin 3 → ℝ) (x y : ℝ) : ev (l - l') x y = ev l x y - ev l' x y := by unfold ev; simp; ring

theorem D_swap {X Y : I → ℝ} {i j : I} {x y : ℝ} : D X Y j i x y = - D X Y i j x y := by unfold D; ring

theorem D_rot {X Y : I → ℝ} {i j k : I} : D X Y i j (X k) (Y k) = D X Y k i (X j) (Y j) := by unfold D; ring

theorem D_self {X Y : I → ℝ} {i j : I} : D X Y i j (X i) (Y i) = 0 ∧ D X Y i j (X j) (Y j) = 0 := by unfold D; constructor <;> ring

section

variable {F0 : Φ} {X Y h : I → ℝ} {l : Φ → Fin 3 → ℝ} {s : I → I → ℝ} (C : W.Cycles F0) (G : Fig W F0 X Y h l s)

include C

/-- The two edges of a facet at a vertex. -/
theorem ends {v : I} {H : Φ} (a : W.At v H) : ∃ m j, W.Adj m v ∧ W.L m v = H ∧ W.Adj v j ∧ W.L v j = H ∧ m ≠ j ∧ W.At m H ∧ W.At j H := by
  obtain ⟨m, h1, h2⟩ := C.prev a
  obtain ⟨j, h3, h4⟩ := a
  refine ⟨m, j, h1, h2, h3, h4, ?_, ⟨v, h1, h2⟩, h4 ▸ C.next h3⟩
  rintro rfl
  exact C.split h1 (h2.trans h4.symm)

include G

theorem apart {H : Φ} {i j : I} (hi : W.At i H) (hj : W.At j H) (e1 : X i = X j) (e2 : Y i = Y j) : i = j := by
  by_contra n
  obtain ⟨m, k, h1, _, h3, _, mk, hm, hk⟩ := ends C hi
  have : ∃ v, W.At v H ∧ v ≠ i ∧ v ≠ j := by
    by_cases q : m = j
    · exact ⟨k, hk, (W.ne h3).symm, fun e => mk (q.trans e.symm)⟩
    · exact ⟨m, hm, W.ne h1, q⟩
  obtain ⟨v, hv, v1, v2⟩ := this
  exact G.tri H i j v hi hj hv n v1.symm v2.symm (by unfold D; rw [e1, e2]; ring)

theorem strict {i j k : I} (a : W.Adj i j) (n : W.L i j ≠ F0) (hk : W.At k (W.L i j)) (k1 : k ≠ i) (k2 : k ≠ j) : 0 < D X Y i j (X k) (Y k) :=
  lt_of_le_of_ne (G.ori i j k a n hk) (Ne.symm (G.tri _ i j k ⟨j, a, rfl⟩ (C.next a) hk (W.ne a) k1.symm k2.symm))

theorem third {i j : I} (a : W.Adj i j) : ∃ k, W.At k (W.L i j) ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨m, h1, h2⟩ := C.prev (⟨j, a, rfl⟩ : W.At i (W.L i j))
  exact ⟨m, ⟨i, h1, h2⟩, W.ne h1, fun e => C.split a (by rw [← h2, e])⟩

/-- A point on the left of all edges of `F`: an affine function that is `≥ 0` on `F` is there `≥` its value at some vertex. -/
theorem hull [Finite I] {F : Φ} (hF : F ≠ F0) {x y : ℝ} (d : ∀ i j, W.Adj i j → W.L i j = F → 0 ≤ D X Y i j x y) {v0 : I} (hv0 : W.At v0 F) (e : Fin 3 → ℝ) :
    ∃ m i j, W.Adj m i ∧ W.L m i = F ∧ W.Adj i j ∧ W.L i j = F ∧ (∀ v, W.At v F → ev e (X i) (Y i) ≤ ev e (X v) (Y v)) ∧ 0 < D X Y i j (X m) (Y m) ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - X i = a * (X j - X i) + b * (X m - X i) ∧ y - Y i = a * (Y j - Y i) + b * (Y m - Y i) ∧ a * D X Y i j (X m) (Y m) = D X Y m i x y ∧ b * D X Y i j (X m) (Y m) = D X Y i j x y := by
  classical
  obtain ⟨i, hi, mn⟩ := Set.exists_min_image {v | W.At v F} (fun v => ev e (X v) (Y v)) (Set.toFinite _) ⟨v0, hv0⟩
  obtain ⟨m, j, h1, h2, h3, h4, mj, hm, hj⟩ := ends C hi
  have dd : 0 < D X Y i j (X m) (Y m) := strict C G h3 (h4 ▸ hF) (h4.symm ▸ hm) (W.ne h1) mj
  exact ⟨m, i, j, h1, h2, h3, h4, mn, dd, sector dd (d m i h1 h2) (d i j h3 h4)⟩

theorem left_all {F : Φ} (hF : F ≠ F0) {k : I} (t : h k = ev (l F) (X k) (Y k)) (i j : I) (a : W.Adj i j) (e : W.L i j = F) : 0 ≤ D X Y i j (X k) (Y k) := by
  by_cases n : W.L j i = F0
  · exact G.out i j k a n
  · have j1 := G.jump i j a (X k) (Y k)
    have u := G.up _ k n
    rw [e, ← t] at j1
    have : 0 ≤ s i j * D X Y i j (X k) (Y k) := by linarith
    exact nonneg_of_mul_nonneg_right this (G.spos i j a (e ▸ hF) n)

/-- All facets at `k` cannot have the same function. -/
theorem not_same {k : I} (l0 : Fin 3 → ℝ) (kF : ¬ W.At k F0) {K : Φ} (hK : W.At k K) (al : ∀ K, W.At k K → l K = l0) : False := by
  obtain ⟨c, hc, rfl⟩ := hK
  have a2 : W.At k (W.L c k) := C.next (W.symm hc)
  obtain ⟨v, hv, v1, v2⟩ := third C G hc
  have j1 := G.jump k c hc (X v) (Y v)
  rw [al _ ⟨c, hc, rfl⟩, al _ a2, sub_self] at j1
  have := (mul_eq_zero.1 j1.symm).resolve_left (G.spos k c hc (fun e => kF ⟨c, hc, e⟩) (fun e => kF (e ▸ a2))).ne'
  exact G.tri _ k c v ⟨c, hc, rfl⟩ (C.next hc) hv (W.ne hc) v1.symm v2.symm this

theorem corner [Finite I] {F : Φ} (hF : F ≠ F0) {v0 : I} (hv0 : W.At v0 F) {k : I} (t : h k = ev (l F) (X k) (Y k)) (kF : W.At k F0) : W.At k F := by
  obtain ⟨m, j, h1, h2, h3, h4, mj, hm, hj⟩ := ends C kF
  -- `D k m + D j k` is zero at `k` and positive at all other vertices
  let e : Fin 3 → ℝ := ![-(X m - X k) * Y k + (Y m - Y k) * X k - (X k - X j) * Y j + (Y k - Y j) * X j, -(Y m - Y k) - (Y k - Y j), (X m - X k) + (X k - X j)]
  have he : ∀ x y, ev e x y = D X Y k m x y + D X Y j k x y := fun x y => by simp only [e, ev, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨m', i, j', _, _, a3, a4, mn, _, a, b, a0, b0, x1, x2, _, _⟩ := hull C G hF (left_all C G hF t) hv0 e
  have c := ev_comb (l := e) x1 x2
  have p1 : ∀ v, 0 ≤ D X Y k m (X v) (Y v) := fun v => G.out k m v (W.symm h1) h2
  have p2 : ∀ v, 0 ≤ D X Y j k (X v) (Y v) := fun v => G.out j k v (W.symm h3) h4
  have z : ev e (X k) (Y k) = 0 := by rw [he]; unfold D; ring
  have iz : D X Y k m (X i) (Y i) = 0 ∧ D X Y j k (X i) (Y i) = 0 := by
    have q1 := mn j' (a4 ▸ C.next a3)
    have q2 := mn m' ⟨i, by assumption, by assumption⟩
    have q3 := mul_nonneg a0 (sub_nonneg.2 q1)
    have q4 := mul_nonneg b0 (sub_nonneg.2 q2)
    have q5 : ev e (X i) (Y i) ≤ 0 := by linarith
    rw [he] at q5
    have := p1 i; have := p2 i
    constructor <;> linarith
  have iF : W.At i F0 := by
    by_contra n
    exact (G.out' k m i (W.symm h1) h2 n).ne' iz.1
  by_cases ik : i = k
  · exact ik ▸ ⟨j', a3, a4⟩
  by_cases im : i = m
  · subst im
    exact absurd iz.2 (G.tri F0 j k i hj kF hm (W.ne h3).symm mj.symm (W.ne h1).symm)
  · exact absurd iz.1 (G.tri F0 k m i kF hm iF (W.ne h1).symm (Ne.symm ik) (Ne.symm im))

/-- A facet touches only at the places of its own vertices. -/
theorem touch [Finite I] {F : Φ} (hF : F ≠ F0) {v0 : I} (hv0 : W.At v0 F) {k : I} (t : h k = ev (l F) (X k) (Y k)) : ∃ i, W.At i F ∧ X i = X k ∧ Y i = Y k := by
  by_cases kF : W.At k F0
  · exact ⟨k, corner C G hF hv0 t kF, rfl, rfl⟩
  by_contra non; push Not at non
  have lf := left_all C G hF t
  -- functions at `k`
  have ge : ∀ K, W.At k K → (∀ v, W.At v F → 0 ≤ ev (l K - l F) (X v) (Y v)) ∧ ev (l K - l F) (X k) (Y k) = 0 := fun K hK => by
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [ev_sub, ← G.inc v F hv]; exact sub_nonneg.2 (G.up K v fun e => kF (e ▸ hK))
    · rw [ev_sub, ← t, ← G.inc k K hK, sub_self]
  obtain ⟨K0, hK0⟩ := C.some k
  by_cases all : ∀ i j, W.Adj i j → W.L i j = F → 0 < D X Y i j (X k) (Y k)
  · refine not_same C G (l F) kF hK0 fun K hK => ?_
    obtain ⟨nn, z⟩ := ge K hK
    obtain ⟨m, i, j, a1, a2, a3, a4, mn, dd, a, b, a0, b0, x1, x2, x3, x4⟩ := hull C G hF lf hv0 (l K - l F)
    have hi : W.At i F := ⟨j, a3, a4⟩
    have hj : W.At j F := a4 ▸ C.next a3
    have hm : W.At m F := ⟨i, a1, a2⟩
    have c := ev_comb (l := l K - l F) x1 x2
    have ap : 0 < a := by
      have := all m i a1 a2
      rw [← x3] at this; exact pos_of_mul_pos_left this dd.le
    have bp : 0 < b := by
      have := all i j a3 a4
      rw [← x4] at this; exact pos_of_mul_pos_left this dd.le
    have q1 := mul_nonneg a0 (sub_nonneg.2 (mn j hj))
    have q2 := mul_nonneg b0 (sub_nonneg.2 (mn m hm))
    have q0 := nn i hi
    have i0 : ev (l K - l F) (X i) (Y i) = 0 := by linarith
    have j0 : a * (ev (l K - l F) (X j) (Y j) - ev (l K - l F) (X i) (Y i)) = 0 := by linarith
    have m0 : b * (ev (l K - l F) (X m) (Y m) - ev (l K - l F) (X i) (Y i)) = 0 := by linarith
    have j1 := (mul_eq_zero.1 j0).resolve_left ap.ne'
    have m1 := (mul_eq_zero.1 m0).resolve_left bp.ne'
    exact sub_eq_zero.1 (ev_zero dd.ne' i0 (by linarith) (by linarith))
  · push Not at all
    obtain ⟨i, j, a3, a4, dn⟩ := all
    have d0 : D X Y i j (X k) (Y k) = 0 := le_antisymm dn (lf i j a3 a4)
    have hi : W.At i F := ⟨j, a3, a4⟩
    have hj : W.At j F := a4 ▸ C.next a3
    obtain ⟨m, a1, a2⟩ := C.prev hi
    have hm : W.At m F := ⟨i, a1, a2⟩
    obtain ⟨j', b1, b2⟩ := hj
    have hj : W.At j F := ⟨j', b1, b2⟩
    have hj' : W.At j' F := b2 ▸ C.next b1
    have mj : m ≠ j := fun e => C.split a1 (by rw [a2, e, a4])
    have ij' : i ≠ j' := fun e => C.split b1 (by rw [b2, ← e, a4])
    have dd1 : 0 < D X Y i j (X m) (Y m) := strict C G a3 (a4 ▸ hF) (a4.symm ▸ hm) (W.ne a1) mj
    have dd2 : 0 < D X Y j j' (X i) (Y i) := strict C G b1 (b2 ▸ hF) (b2.symm ▸ hi) (W.ne a3) ij'
    obtain ⟨a, b, a0, b0, x1, x2, x3, x4⟩ := sector dd1 (lf m i a1 a2) (lf i j a3 a4)
    obtain ⟨a', b', a0', b0', x1', x2', x3', x4'⟩ := sector dd2 (lf i j a3 a4) (lf j j' b1 b2)
    have bz : b = 0 := (mul_eq_zero.1 (x4.trans d0)).resolve_right dd1.ne'
    have az : a' = 0 := (mul_eq_zero.1 (x3'.trans d0)).resolve_right dd2.ne'
    rw [bz] at x1 x2; rw [az] at x1' x2'
    have ap : 0 < a := lt_of_le_of_ne a0 fun e => by rw [← e] at x1 x2; exact non i hi (by linarith) (by linarith)
    have bp : 0 < b' := lt_of_le_of_ne b0' fun e => by rw [← e] at x1' x2'; exact non j hj (by linarith) (by linarith)
    have zero : ∀ K, W.At k K → ev (l K - l F) (X i) (Y i) = 0 ∧ ev (l K - l F) (X j) (Y j) = 0 := fun K hK => by
      obtain ⟨nn, z⟩ := ge K hK
      have c1 := ev_comb (l := l K - l F) (m := m) (b := 0) x1 x2
      have c2 := ev_comb (l := l K - l F) (j := j') (a := 0) x1' x2'
      have n1 := nn i hi; have n2 := nn j hj
      rw [z] at c1 c2
      have e1 : ev (l K - l F) (X i) (Y i) ≤ ev (l K - l F) (X j) (Y j) := by
        by_contra q; push Not at q
        have : b' * (ev (l K - l F) (X i) (Y i) - ev (l K - l F) (X j) (Y j)) > 0 := mul_pos bp (by linarith)
        linarith
      have e2 : ev (l K - l F) (X j) (Y j) ≤ ev (l K - l F) (X i) (Y i) := by
        by_contra q; push Not at q
        have : a * (ev (l K - l F) (X j) (Y j) - ev (l K - l F) (X i) (Y i)) > 0 := mul_pos ap (by linarith)
        linarith
      have e3 : ev (l K - l F) (X j) (Y j) - ev (l K - l F) (X i) (Y i) = 0 := by linarith
      rw [e3] at c1
      constructor <;> linarith
    -- all neighbours of `k` are on the line
    have line : ∀ c, W.Adj k c → D X Y k c (X i) (Y i) = 0 := fun c hc => by
      have h1 := (zero _ (⟨c, hc, rfl⟩ : W.At k _)).1
      have h2 := (zero _ (C.next (W.symm hc))).1
      have jj := G.jump k c hc (X i) (Y i)
      rw [ev_sub] at h1 h2
      exact (mul_eq_zero.1 (by rw [← jj]; linarith)).resolve_left (G.spos k c hc (fun e => kF ⟨c, hc, e⟩) (fun e => kF (e ▸ C.next (W.symm hc)))).ne'
    obtain ⟨m', c, c1, _, c3, _, mc, hm', hc⟩ := ends C hK0
    have l1 := line c c3
    have l2 := line m' (W.symm c1)
    refine G.tri K0 k c m' hK0 hc hm' (W.ne c3) (W.ne c1).symm mc.symm ?_
    by_cases q : X i = X k
    · have q' : Y i - Y k ≠ 0 := fun e => non i hi q (by linarith)
      unfold D at l1 l2 ⊢
      rw [q, sub_self, mul_zero, sub_zero] at l1 l2
      rw [(mul_eq_zero.1 l1).resolve_right q', (mul_eq_zero.1 l2).resolve_right q']; ring
    · have q' : X i - X k ≠ 0 := sub_ne_zero.2 q
      refine (mul_eq_zero.1 (?_ : (X i - X k) * _ = 0)).resolve_left q'
      unfold D at l1 l2 ⊢
      linear_combination (X m' - X k) * l1 - (X c - X k) * l2

end

end LiftLemma
