/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Sides of a cycle in a spherical map, and the obstruction behind the lift lemma

=== HAND PROOF
`Web` is the vertex-edge graph of a 3-polytope; `L i j` is the facet on the left of the directed edge `i -> j`. Only three facts are used. `through`, `star`: if `a`, `c` are two
neighbours of `v`, the facets at `v` fall into the two arcs between the edges `va` and `vc`. `exact`: a flow on the edges without sources is the jump of a function on the facets.
(1) Let `u` be a simple cycle and `g` a function on the facets whose jump is the unit flow along `u`. At each vertex of `u` the function `g` has one value on the left arc and, by
`through`, this value is the same at the next vertex. So `g = A` on all left arcs and `g = A - 1` on all right arcs (`left_const`, `side_left`, `side_right`).
(2) Let `P`, `N` be disjoint connected sets, `z_0, z_1, z_2` three other vertices, each with a neighbour `p_j` in `P` and `n_j` in `N`, and `H_j` a facet at `z_j`, such that the `H_j` are
joined without crossing an edge that has both ends in `P`, `N` and the two `z` in question. For `j ≠ k` take the cycle `z_j, P, z_k, N`. By (1) `H_j` and `H_k` are on the same side of it. The cycle
runs `n_j, z_j, p_j` at one and `p_k, z_k, n_k` at the other vertex. So with `s_j` = "`H_j` is on the left of `n_j, z_j, p_j`" we get `s_j = not s_k` for all `j ≠ k`; this is impossible for three signs.

=== FIDELITY
This takes the place of the count 20 > 18 for a subdivision of K_{3,3}; `no_facet_triple` is the case of an extra vertex in a facet, `no_three_sets` the
case of a third connected set. Both are statements about a `Web`, not yet about a polytope.
-/

@[expose] public section

open Relation Finset

namespace LiftLemma

/-- A graph on `I` with a facet on the left of each directed edge. -/
structure Web (I Φ : Type) where
  Adj : I → I → Prop
  symm : ∀ {i j}, Adj i j → Adj j i
  ne : ∀ {i j}, Adj i j → i ≠ j
  L : I → I → Φ

variable {I Φ : Type} (W : Web I Φ)

/-- `H` is a facet at the vertex `v`. -/
def Web.At (v : I) (H : Φ) : Prop := ∃ c, W.Adj v c ∧ W.L v c = H

/-- One step between facets at `v`, across an edge at `v` other than `va` and `vc`. -/
def Web.Turn (v a c : I) (H H' : Φ) : Prop := ∃ b, W.Adj v b ∧ b ≠ a ∧ b ≠ c ∧ ((H = W.L v b ∧ H' = W.L b v) ∨ (H = W.L b v ∧ H' = W.L v b))

/-- `H` is at `v` on the left of the path `a, v, c`. -/
def Web.Left (v a c : I) (H : Φ) : Prop := ReflTransGen (W.Turn v a c) (W.L v c) H

/-- The incidence facts of the boundary of a 3-polytope that the proof uses. -/
structure Web.Spherical [Fintype I] : Prop where
  through : ∀ {v a c}, W.Adj v a → W.Adj v c → a ≠ c → W.Left v a c (W.L a v)
  star : ∀ {v a c H}, W.Adj v a → W.Adj v c → a ≠ c → W.At v H → W.Left v a c H ∨ W.Left v c a H
  exact : ∀ f : I → I → ℝ, (∀ i j, f j i = - f i j) → (∀ i j, ¬ W.Adj i j → f i j = 0) → (∀ i, ∑ j, f i j = 0) →
    ∃ g : Φ → ℝ, ∀ i j, W.Adj i j → g (W.L i j) - g (W.L j i) = f i j

variable {W}

/-- A function without a jump at `v` outside `va`, `vc` is constant on an arc. -/
theorem left_value {v a c : I} {H : Φ} {g : Φ → ℝ} (h : ∀ b, W.Adj v b → b ≠ a → b ≠ c → g (W.L v b) = g (W.L b v)) (l : W.Left v a c H) : g H = g (W.L v c) := by
  induction l with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨b, hb, ba, bc, ⟨r, r'⟩ | ⟨r, r'⟩⟩ := s
    · rw [r', ← h b hb ba bc, ← r, ih]
    · rw [r', h b hb ba bc, ← r, ih]

/-! ## The flow along a cycle -/

section Cycle

variable {n : ℕ} {u : ZMod n → I}

open Classical in
/-- The unit flow along `u`. -/
noncomputable def flow (u : ZMod n → I) (i j : I) : ℝ := (if ∃ k, i = u k ∧ j = u (k + 1) then 1 else 0) - (if ∃ k, j = u k ∧ i = u (k + 1) then 1 else 0)

theorem flow_neg (i j : I) : flow u j i = - flow u i j := by unfold flow; ring

theorem two_ne (hn : 3 ≤ n) (k : ZMod n) : k + 1 + 1 ≠ k := fun h => by
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : k + 1 + 1 = k + 2 := by ring
    rw [this] at h; push_cast; simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)

open Classical in
theorem flow_at (hn : 3 ≤ n) (hu : Function.Injective u) (k : ZMod n) (j : I) : flow u (u k) j = (if j = u (k + 1) then 1 else 0) - (if j = u (k - 1) then 1 else 0) := by
  unfold flow
  have e1 : (∃ l, u k = u l ∧ j = u (l + 1)) ↔ j = u (k + 1) := ⟨fun ⟨l, h, h'⟩ => by rw [hu h]; exact h', fun h => ⟨k, rfl, h⟩⟩
  have e2 : (∃ l, j = u l ∧ u k = u (l + 1)) ↔ j = u (k - 1) := ⟨fun ⟨l, h, h'⟩ => by rw [hu h', add_sub_cancel_right]; exact h, fun h => ⟨k - 1, h, by rw [sub_add_cancel]⟩⟩
  simp only [e1, e2]

theorem flow_off {i j : I} (h : ∀ k, i ≠ u k) : flow u i j = 0 := by
  unfold flow
  rw [if_neg (fun ⟨k, e, _⟩ => h k e), if_neg (fun ⟨k, _, e⟩ => h _ e), sub_zero]

variable [Fintype I] (S : W.Spherical) (hn : 3 ≤ n) (hu : Function.Injective u) (ad : ∀ k, W.Adj (u k) (u (k + 1)))

include S hn hu ad

theorem exists_jump : ∃ g : Φ → ℝ, ∀ i j, W.Adj i j → g (W.L i j) - g (W.L j i) = flow u i j := by
  classical
  refine S.exact _ flow_neg (fun i j h => ?_) fun i => ?_
  · unfold flow
    rw [if_neg (fun ⟨k, e, e'⟩ => h (by rw [e, e']; exact ad k)), if_neg (fun ⟨k, e, e'⟩ => h (by rw [e, e']; exact W.symm (ad k))), sub_zero]
  · by_cases h : ∃ k, i = u k
    · obtain ⟨k, rfl⟩ := h
      simp only [flow_at hn hu, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sub_self]
    · push Not at h
      exact sum_eq_zero fun j _ => flow_off h

variable {g : Φ → ℝ} (hg : ∀ i j, W.Adj i j → g (W.L i j) - g (W.L j i) = flow u i j)

include hg

theorem no_jump (k : ZMod n) (b : I) (hb : W.Adj (u k) b) (b1 : b ≠ u (k - 1)) (b2 : b ≠ u (k + 1)) : g (W.L (u k) b) = g (W.L b (u k)) := by
  classical
  have := hg _ _ hb
  rw [flow_at hn hu, if_neg b2, if_neg b1] at this
  linarith

theorem adj_prev (k : ZMod n) : W.Adj (u k) (u (k - 1)) := by
  have := ad (k - 1); rw [sub_add_cancel] at this; exact W.symm this

theorem prev_ne (k : ZMod n) : u (k - 1) ≠ u (k + 1) := fun h => by
  have := hu h
  exact two_ne hn (k - 1) (by rw [sub_add_cancel]; exact this.symm)

theorem left_step (k : ZMod n) : g (W.L (u (k - 1)) (u k)) = g (W.L (u k) (u (k + 1))) :=
  left_value (fun b hb b1 b2 => no_jump S hn hu ad hg k b hb b1 b2) (S.through (adj_prev S hn hu ad hg k) (ad k) (prev_ne S hn hu ad hg k))

theorem left_const (k : ZMod n) : g (W.L (u k) (u (k + 1))) = g (W.L (u 0) (u (0 + 1))) := by
  have : NeZero n := ⟨by omega⟩
  have key : ∀ m : ℕ, g (W.L (u (m : ZMod n)) (u ((m : ZMod n) + 1))) = g (W.L (u 0) (u (0 + 1))) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := left_step S hn hu ad hg ((m : ZMod n) + 1)
      rw [add_sub_cancel_right] at this
      push_cast
      rw [← this, ih]
  have := key k.val
  rwa [ZMod.natCast_zmod_val] at this

theorem side_left (k : ZMod n) {H : Φ} (h : W.Left (u k) (u (k - 1)) (u (k + 1)) H) : g H = g (W.L (u 0) (u (0 + 1))) := by
  rw [← left_const S hn hu ad hg k]
  exact left_value (fun b hb b1 b2 => no_jump S hn hu ad hg k b hb b1 b2) h

theorem side_right (k : ZMod n) {H : Φ} (h : W.Left (u k) (u (k + 1)) (u (k - 1)) H) : g H = g (W.L (u 0) (u (0 + 1))) - 1 := by
  classical
  rw [left_value (fun b hb b1 b2 => no_jump S hn hu ad hg k b hb b2 b1) h]
  have j := hg _ _ (adj_prev S hn hu ad hg k)
  rw [flow_at hn hu, if_neg (prev_ne S hn hu ad hg k), if_pos rfl, left_step S hn hu ad hg k, left_const S hn hu ad hg k] at j
  linarith

end Cycle

/-! ## Simple paths -/

/-- `a` and `b` are joined inside `P`. -/
def Web.Joined (W : Web I Φ) (P : Set I) (a b : I) : Prop := ReflTransGen (fun x y => W.Adj x y ∧ y ∈ P) a b

theorem exists_path {P : Set I} {a b : I} (ha : a ∈ P) (h : W.Joined P a b) :
    ∃ l : List I, (a :: l).Nodup ∧ (a :: l).IsChain W.Adj ∧ (∀ x ∈ a :: l, x ∈ P) ∧ (a :: l).getLast (by simp) = b := by
  induction h with
  | refl => exact ⟨[], by simp, by simp, by simpa using ha, rfl⟩
  | @tail x y _ s ih =>
    obtain ⟨l, nd, ch, inP, la⟩ := ih
    by_cases hy : y ∈ a :: l
    · obtain ⟨s', t, e⟩ := List.append_of_mem hy
      cases s' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        exact ⟨[], by simp, by simp, by simpa using ha, by simpa using e.1⟩
      | cons c s' =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have e : a :: (s' ++ y :: t) = (a :: (s' ++ [y])) ++ t := by simp
        refine ⟨s' ++ [y], ?_, ?_, ?_, by simp⟩
        · rw [e] at nd; exact (List.nodup_append.1 nd).1
        · rw [e] at ch; exact ch.left_of_append
        · intro x hx; exact inP x (by rw [e]; exact List.mem_append_left _ hx)
    · refine ⟨l ++ [y], ?_, ?_, ?_, by simp⟩
      · rw [← List.cons_append, List.nodup_append]
        exact ⟨nd, by simp, fun x hx z hz => by simp only [List.mem_singleton] at hz; rintro rfl; exact hy (hz ▸ hx)⟩
      · rw [← List.cons_append, List.isChain_append]
        refine ⟨ch, by simp, fun x hx z hz => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp), Option.mem_def, Option.some.injEq, la] at hx
        rw [← hx, ← hz]; exact s.1
      · intro x hx
        rw [← List.cons_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with h | rfl
        exacts [inP x h, s.2]

end LiftLemma
