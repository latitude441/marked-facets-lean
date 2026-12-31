/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowList
public import Library.FacetEveryDimension.Thin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `LD.Fix`: THE FIXED CHOICES of the paper for the pins: n_*, H_0 >= 1, K > 0; n_* x_0 is an integer, the numbers x_0 of two pins differ by at least 3/n_*, and the rim columns of all pins are inside of [-H_0, H_0]. `LD.Rim`: THE RIM COLUMNS at the heights Z: the function c_i of the height is defined, the rim columns of a pin are strictly between x_0 and x_0 + 1/n_*, and they are pairwise different.

=== STATEMENTS
* Rim_near : Near Z the rim columns stay good
* order_near : Near Z the order of the local columns is constant
* side_two : Each side is given by two columns, with names that do not depend on the heights near Z
* core_cont : The sides, s_j, 1 - s_j and the steep caps are continuous functions of the heights
* side_pin : The value of a side at a column pt(x_0) of a pin
* side_pin_iff : The zeros of the point pt(x_0) of a pin among the sides do not change near Z
* one_pin : PART (i) OF THE PROOF of st:thin: at a point with X >= x^2 the sides and the steep caps that are 0 depend on the height of one pin only. `w4` is (W4) of the paper.
-/

/-! # Marked facet steps: window thin a

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section cols

variable {r : ℕ} {B J : Type}

/-- THE FIXED CHOICES of the paper for the pins: n_*, H_0 >= 1, K > 0; n_* x_0 is an integer, the numbers x_0 of two pins differ by at least 3/n_*, and the rim columns of all pins are inside of [-H_0, H_0] -/
structure LD.Fix (D : LD r B J) : Prop where
  hn : 1 ≤ D.n
  hH : 1 ≤ D.H0
  hK : 0 < D.K
  int : ∀ j, ∃ m : ℤ, D.x0 j = m / D.n
  dist : ∀ j j', j ≠ j' → 3 / (D.n : ℝ) ≤ |D.x0 j - D.x0 j'|
  ins : ∀ j, |D.x0 j| + 1 / D.n ≤ D.H0

/-- THE RIM COLUMNS at the heights Z: the function c_i of the height is defined, the rim columns of a pin are strictly between x_0 and x_0 + 1/n_*, and they are pairwise different -/
structure LD.Rim (D : LD r B J) (Z : J → ℝ) : Prop where
  sm : ∀ j i, ∑ k, mu D.R (D.z0 j) (Z j) (D.s0 j) k * D.ξ j i k ≠ 0
  btw : ∀ j i k, 0 < D.rn j i (Z j) k / D.K ∧ D.rn j i (Z j) k / D.K < 1 / D.n
  inj : ∀ j i k i' k', D.rn j i (Z j) k = D.rn j i' (Z j) k' → i = i' ∧ k = k'

variable {D : LD r B J}

theorem LD.Fix.n0 (h : D.Fix) : (0 : ℝ) < D.n := by exact_mod_cast h.hn

theorem LD.Fix.x0_mem (h : D.Fix) (j : J) : ∃ a : Gr D, ∀ Z, D.col Z (.inl a) = D.x0 j := by
  obtain ⟨m, hm⟩ := h.int j
  have n0 := h.n0
  have k := h.ins j
  have e : |(m : ℝ)| ≤ D.n * D.H0 := by
    have : |D.x0 j| ≤ D.H0 := by have := one_div_pos.2 n0; linarith
    rw [hm, abs_div, abs_of_pos n0, div_le_iff₀ n0] at this; linarith
  have e' := abs_le.1 e
  exact ⟨⟨m, by constructor <;> [exact_mod_cast e'.1; exact_mod_cast e'.2]⟩, fun Z => hm.symm⟩

theorem col_ne (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) (j : J) (t) : D.col Z (.inr t) ≠ D.x0 j := by
  obtain ⟨j', i, k⟩ := t
  intro e
  have e : D.x0 j' + D.rn j' i (Z j') k / D.K = D.x0 j := e
  obtain ⟨b1, b2⟩ := g.btw j' i k
  have n0 := h.n0
  by_cases q : j' = j
  · subst q; linarith
  · have := h.dist j' j q
    rw [show D.x0 j' - D.x0 j = -(D.rn j' i (Z j') k / D.K) by linarith, abs_neg, abs_of_pos b1] at this
    have : 1 / (D.n : ℝ) < 3 / D.n := by gcongr; norm_num
    linarith

theorem col_inj (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) : Function.Injective (D.col Z) := by
  have n0 := h.n0
  have key : ∀ (i : Gr D) t, D.col Z (.inl i) ≠ D.col Z (.inr t) := by
    rintro ⟨i, hi⟩ ⟨j, l, k⟩ e
    have e : (i : ℝ) / D.n = D.x0 j + D.rn j l (Z j) k / D.K := e
    obtain ⟨m, hm⟩ := h.int j
    obtain ⟨b1, b2⟩ := g.btw j l k
    rw [hm] at e
    have e1 : (m : ℝ) < i := by
      have : (m : ℝ) / D.n < i / D.n := by linarith
      exact (div_lt_div_iff_of_pos_right n0).1 this
    have e2 : (i : ℝ) < m + 1 := by
      have : (i : ℝ) / D.n < (m + 1) / D.n := by rw [add_div]; linarith
      exact (div_lt_div_iff_of_pos_right n0).1 this
    have e1 : m < i := by exact_mod_cast e1
    have e2 : i < m + 1 := by exact_mod_cast e2
    omega
  rintro (i | ⟨j, i, k⟩) (i' | ⟨j', i', k'⟩) e
  · have e : ((i : ℤ) : ℝ) / D.n = ((i' : ℤ) : ℝ) / D.n := e
    have := (div_left_inj' n0.ne').1 e
    exact congrArg _ (Subtype.ext (by exact_mod_cast this))
  · exact absurd e (key _ _)
  · exact absurd e.symm (key _ _)
  · have e : D.x0 j + D.rn j i (Z j) k / D.K = D.x0 j' + D.rn j' i' (Z j') k' / D.K := e
    obtain ⟨b1, b2⟩ := g.btw j i k
    obtain ⟨b3, b4⟩ := g.btw j' i' k'
    by_cases q : j = j'
    · subst q
      have := g.inj j i k i' k' ((div_left_inj' h.hK.ne').1 (by linarith))
      rw [this.1, this.2]
    · exfalso
      have := h.dist j j' q
      have a : |D.x0 j - D.x0 j'| < 1 / D.n := by rw [abs_lt]; constructor <;> linarith
      have : 1 / (D.n : ℝ) < 3 / D.n := by gcongr; norm_num
      linarith

theorem mu_contZ (R : RP r → ℝ) (z0 : ℝ) (s0 : Fin r → ℝ) (k : RP r) : Continuous fun Z => mu R z0 Z s0 k := by
  rcases k with m | j
  · show Continuous fun Z => ell R m z0 Z - ∑ j, s0 j * ell R m (R (.inr j)) (R (.inr j) ^ 2)
    unfold ell; fun_prop
  · exact continuous_const

theorem sum_contZ (R : RP r → ℝ) (z0 : ℝ) (s0 : Fin r → ℝ) (g : RP r → ℝ) : Continuous fun Z => ∑ k, mu R z0 Z s0 k * g k :=
  continuous_finsetSum _ fun k _ => (mu_contZ R z0 s0 k).mul continuous_const

theorem cX_contZ {R : RP r → ℝ} {z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} {Z : ℝ} (h : ∑ k, mu R z0 Z s0 k * ξ k ≠ 0) : ContinuousAt (fun Z => cX R z0 Z s0 ξ) Z := by
  unfold cX
  exact (sum_contZ R z0 s0 fun k => ξ k ^ 2).continuousAt.div (continuous_const.mul (sum_contZ R z0 s0 ξ)).continuousAt (mul_ne_zero two_ne_zero h)

theorem pX_contZ {R : RP r → ℝ} {z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} {Z : ℝ} (h : ∑ k, mu R z0 Z s0 k * ξ k ≠ 0) : ContinuousAt (fun Z => pX R z0 Z s0 ξ) Z := by
  have c := cX_contZ h
  have cI : Continuous fun x : ℝ => ((x, inv R fun k => 2 * x * ξ k - ξ k ^ 2) : SP r) := by
    unfold inv; fun_prop
  exact cI.continuousAt.comp (f := fun Z => cX R z0 Z s0 ξ) c

theorem rn_contZ {Z : J → ℝ} (g : D.Rim Z) (j : J) (i : Fin (r + 2)) (k) : ContinuousAt (fun Z : J → ℝ => D.rn j i (Z j) k) Z := by
  rcases k with _ | k
  · have c : ContinuousAt (fun Z => (D.par j i Z).1) (Z j) := cX_contZ (g.sm j i)
    exact (continuousAt_const.mul (c.comp (f := fun Z : J → ℝ => Z j) (continuous_apply j).continuousAt)).sub continuousAt_const
  · exact continuousAt_const

theorem col_cont {Z : J → ℝ} (g : D.Rim Z) (a : Cn D) : ContinuousAt (fun Z => D.col Z a) Z := by
  rcases a with i | ⟨j, i, k⟩
  · exact continuousAt_const
  · exact continuousAt_const.add ((rn_contZ g j i k).div_const _)

variable [Finite J]

/-- near Z the rim columns stay good -/
theorem Rim_near (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) : ∀ᶠ Z' in 𝓝 Z, D.Rim Z' := by
  have e1 : ∀ᶠ Z' in 𝓝 Z, ∀ j i, ∑ k, mu D.R (D.z0 j) (Z' j) (D.s0 j) k * D.ξ j i k ≠ 0 := eventually_all.2 fun j => eventually_all.2 fun i =>
    ((sum_contZ D.R (D.z0 j) (D.s0 j) (D.ξ j i)).comp (show Continuous fun Z : J → ℝ => Z j from continuous_apply j)).continuousAt.eventually (isOpen_ne.mem_nhds (g.sm j i))
  have c := fun j i k => (rn_contZ g j i k).div_const D.K
  have e2 : ∀ᶠ Z' in 𝓝 Z, ∀ j i k, 0 < D.rn j i (Z' j) k / D.K ∧ D.rn j i (Z' j) k / D.K < 1 / D.n := eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun k =>
    ((c j i k).eventually (lt_mem_nhds (g.btw j i k).1)).and ((c j i k).eventually (gt_mem_nhds (g.btw j i k).2))
  have e3 : ∀ᶠ Z' in 𝓝 Z, ∀ j i k i' k', D.rn j i (Z' j) k = D.rn j i' (Z' j) k' → i = i' ∧ k = k' := eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun i' => eventually_all.2 fun k' => by
    by_cases q : i = i' ∧ k = k'
    · exact Eventually.of_forall fun _ _ => q
    · have ne : D.rn j i (Z j) k - D.rn j i' (Z j) k' ≠ 0 := fun e => q (g.inj j i k i' k' (sub_eq_zero.1 e))
      exact (((rn_contZ g j i k).sub (rn_contZ g j i' k')).eventually (isOpen_ne.mem_nhds ne)).mono fun Z' h e => absurd (sub_eq_zero.2 e) h
  filter_upwards [e1, e2, e3] with Z' a b c using ⟨a, b, c⟩

/-- near Z the order of the local columns is constant -/
theorem order_near (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) : ∀ᶠ Z' in 𝓝 Z, ∀ a b, D.col Z' a < D.col Z' b ↔ D.col Z a < D.col Z b := by
  have e : ∀ᶠ Z' in 𝓝 Z, ∀ a b, D.col Z a < D.col Z b → D.col Z' a < D.col Z' b := eventually_all.2 fun a => eventually_all.2 fun b => by
    by_cases q : D.col Z a < D.col Z b
    · exact (((col_cont g b).sub (col_cont g a)).eventually (lt_mem_nhds (sub_pos.2 q))).mono fun _ h _ => sub_pos.1 h
    · exact Eventually.of_forall fun _ h => absurd h q
  filter_upwards [e] with Z' k a b
  refine ⟨fun q => ?_, k a b⟩
  rcases lt_trichotomy (D.col Z a) (D.col Z b) with w | w | w
  · exact w
  · rw [col_inj h g w] at q; exact absurd q (lt_irrefl _)
  · exact absurd q (not_lt.2 (k b a w).le)

omit [Finite J] in
theorem Nx_iff {Z Z' : J → ℝ} (o : ∀ a b, D.col Z' a < D.col Z' b ↔ D.col Z a < D.col Z b) (a b : Cn D) : Nx (D.col Z') a b ↔ Nx (D.col Z) a b := by
  unfold Nx; simp only [← not_lt, o]

/-- each side is given by two columns, with names that do not depend on the heights near Z -/
theorem side_two (h : D.Fix) (Z : J → ℝ) (a : Cn D) :
    (∃ b, Nx (D.col Z) a b ∧ ∀ Z', (∀ a b, D.col Z' a < D.col Z' b ↔ D.col Z a < D.col Z b) → sdc (D.col Z') a = ![D.col Z' a * D.col Z' b, -(D.col Z' a + D.col Z' b), 1]) ∨
    ∃ m, ((∀ b, D.col Z b ≤ D.col Z a) ∧ ∀ b, D.col Z m ≤ D.col Z b) ∧ ∀ Z', (∀ a b, D.col Z' a < D.col Z' b ↔ D.col Z a < D.col Z b) → sdc (D.col Z') a = ![-(D.col Z' a * D.col Z' m), D.col Z' a + D.col Z' m, -1] := by
  by_cases q : ∃ b, D.col Z a < D.col Z b
  · obtain ⟨b, hb⟩ := q
    obtain ⟨m, hm⟩ := nx_ex _ hb
    exact .inl ⟨m, hm, fun Z' o => sdc_nx ((Nx_iff o a m).2 hm)⟩
  · push Not at q
    haveI : Nonempty (Cn D) := ⟨a⟩
    obtain ⟨m, hm⟩ := Finite.exists_min (D.col Z)
    refine .inr ⟨m, ⟨q, hm⟩, fun Z' o => sdc_last (fun b => ?_) fun b => ?_⟩
    · rw [← not_lt, o]; exact not_lt.2 (q b)
    · rw [← not_lt, o]; exact not_lt.2 (hm b)

theorem Yc_cont (K x0 z0 : ℝ) (s0 : Fin r → ℝ) : Continuous fun y : ℝ × SP r => Yc K x0 z0 y.1 s0 y.2 := by
  unfold Yc
  refine Continuous.prodMk (continuous_pi fun k => ?_) (by fun_prop)
  fin_cases k <;> simp <;> fun_prop

/-- the sides, s_j, 1 - s_j and the steep caps are continuous functions of the heights -/
theorem core_cont (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) (k : Kn D) : ContinuousAt (fun Z => D.core Z k) Z := by
  rcases k with a | a | ⟨j, _ | _⟩ | ⟨j, i⟩
  · have cs : Continuous (sA (r := r)) := by unfold sA; refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const; fin_cases k <;> simp <;> fun_prop
    have o := order_near h g
    refine cs.continuousAt.comp (f := fun Z => sdc (D.col Z) a) ?_
    have ca := col_cont g a
    rcases side_two h Z a with ⟨b, -, e⟩ | ⟨b, -, e⟩
    · have cb := col_cont g b
      refine ContinuousAt.congr (f := fun Z' => ![D.col Z' a * D.col Z' b, -(D.col Z' a + D.col Z' b), 1]) (continuousAt_pi.2 fun k => ?_) (o.mono fun Z' q => (e Z' q).symm)
      fin_cases k
      · exact ca.mul cb
      · exact (ca.add cb).neg
      · exact continuousAt_const
    · have cb := col_cont g b
      refine ContinuousAt.congr (f := fun Z' => ![-(D.col Z' a * D.col Z' b), D.col Z' a + D.col Z' b, -1]) (continuousAt_pi.2 fun k => ?_) (o.mono fun Z' q => (e Z' q).symm)
      fin_cases k
      · exact (ca.mul cb).neg
      · exact ca.add cb
      · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · have c : ContinuousAt (fun Z => D.par j i Z) (Z j) := pX_contZ (g.sm j i)
    have p : ContinuousAt (fun Z : J → ℝ => Z j) Z := (continuous_apply j).continuousAt
    exact (Yc_cont D.K (D.x0 j) (D.z0 j) (D.s0 j)).continuousAt.comp (f := fun Z : J → ℝ => (Z j, D.par j i (Z j))) (p.prodMk (c.comp (f := fun Z : J → ℝ => Z j) p))

/-- the value of a side at a column pt(x_0) of a pin -/
theorem side_pin (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) (j : J) (a : Cn D) : 0 ≤ sv3 (sdc (D.col Z) a) 1 (D.x0 j) (D.x0 j ^ 2) := by
  obtain ⟨w, hw⟩ := h.x0_mem j
  rcases side_two h Z a with ⟨b, n, e⟩ | ⟨b, ⟨m1, m2⟩, e⟩
  · rw [e Z fun _ _ => Iff.rfl]
    have : 0 ≤ (D.x0 j - D.col Z a) * (D.x0 j - D.col Z b) := by
      rcases le_or_gt (D.x0 j) (D.col Z a) with q | q
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [n.1])
      · have := n.2 (.inl w) (by rw [hw]; exact q)
        rw [hw] at this
        exact mul_nonneg (by linarith) (by linarith)
    simp [sv3]; nlinarith
  · rw [e Z fun _ _ => Iff.rfl]
    have k1 := m1 (.inl w); have k2 := m2 (.inl w)
    rw [hw] at k1 k2
    have := mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)
    simp [sv3]; nlinarith

/-- the zeros of the point pt(x_0) of a pin among the sides do not change near Z -/
theorem side_pin_iff (h : D.Fix) {Z Z' : J → ℝ} (g : D.Rim Z) (g' : D.Rim Z') (o : ∀ a b, D.col Z' a < D.col Z' b ↔ D.col Z a < D.col Z b) (j : J) (a : Cn D) :
    sv3 (sdc (D.col Z') a) 1 (D.x0 j) (D.x0 j ^ 2) = 0 ↔ sv3 (sdc (D.col Z) a) 1 (D.x0 j) (D.x0 j ^ 2) = 0 := by
  have key : ∀ b, D.col Z' b = D.x0 j ↔ D.col Z b = D.x0 j := by
    rintro (i | t)
    · exact Iff.rfl
    · exact ⟨fun e => absurd e (col_ne h g' j t), fun e => absurd e (col_ne h g j t)⟩
  have p1 : ∀ x y : ℝ, sv3 ![x * y, -(x + y), 1] 1 (D.x0 j) (D.x0 j ^ 2) = 0 ↔ x = D.x0 j ∨ y = D.x0 j := fun x y => by
    rw [show sv3 ![x * y, -(x + y), 1] 1 (D.x0 j) (D.x0 j ^ 2) = (x - D.x0 j) * (y - D.x0 j) by simp [sv3]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have p2 : ∀ x y : ℝ, sv3 ![-(x * y), x + y, -1] 1 (D.x0 j) (D.x0 j ^ 2) = 0 ↔ x = D.x0 j ∨ y = D.x0 j := fun x y => by
    rw [show sv3 ![-(x * y), x + y, -1] 1 (D.x0 j) (D.x0 j ^ 2) = -((x - D.x0 j) * (y - D.x0 j)) by simp [sv3]; ring, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rcases side_two h Z a with ⟨b, n, e⟩ | ⟨b, -, e⟩
  · rw [e Z' o, e Z fun _ _ => Iff.rfl, p1, p1, key, key]
  · rw [e Z' o, e Z fun _ _ => Iff.rfl, p2, p2, key, key]

/-- PART (i) OF THE PROOF of st:thin: at a point with X >= x^2 the sides and the steep caps that are 0 depend on the height of one pin only. `w4` is (W4) of the paper. -/
theorem one_pin (h : D.Fix) [Nonempty J] {Z : J → ℝ} (g : D.Rim Z) {x X z Z' : ℝ} {s : Fin r → ℝ} (hx : x ^ 2 ≤ X)
    (hc : ∃ a b, Nx (D.col Z) a b ∧ D.col Z a ≤ x ∧ x ≤ D.col Z b)
    (w4 : ∀ j i, ev x X z Z' s (D.core Z (.inr (.inr (.inr (j, i))))) ≤ 0 → |x - D.x0 j| < 1 / D.n) :
    ∃ j0, ∀ k, ev x X z Z' s (D.core Z k) = 0 → ∀ H H' : J → ℝ, (∀ a b, D.col H a < D.col H b ↔ D.col Z a < D.col Z b) → (∀ a b, D.col H' a < D.col H' b ↔ D.col Z a < D.col Z b) → H j0 = H' j0 → D.core H k = D.core H' k := by
  classical
  have n0 := h.n0
  -- the columns uses the pin j
  let use : Cn D → J → Prop := fun c j => ∃ i k, c = .inr (j, i, k)
  have col_eq : ∀ c H H', (∀ j, use c j → H j = H' j) → D.col H c = D.col H' c := by
    rintro (i | ⟨j, i, k⟩) H H' q
    · rfl
    · show D.x0 j + D.rn j i (H j) k / D.K = D.x0 j + D.rn j i (H' j) k / D.K
      rw [q j ⟨i, k, rfl⟩]
  have mesh : ∀ a b, Nx (D.col Z) a b → D.col Z b - D.col Z a ≤ 1 / D.n := by
    intro a b n
    by_contra q
    push Not at q
    -- the next multiple of 1/n after a
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u = ⌊D.col Z a * D.n⌋ + 1 := ⟨_, rfl⟩
    have u1 : D.col Z a * D.n < u := by rw [hu]; push_cast; exact Int.lt_floor_add_one _
    have u2 : (u : ℝ) ≤ D.col Z a * D.n + 1 := by rw [hu]; push_cast; linarith [Int.floor_le (D.col Z a * D.n)]
    have u3 : D.col Z a < u / D.n := by rw [lt_div_iff₀ n0]; exact u1
    have u4 : (u : ℝ) / D.n ≤ D.col Z a + 1 / D.n := by rw [div_le_iff₀ n0, add_mul, one_div, inv_mul_cancel₀ n0.ne']; exact u2
    have bd : ∀ c, |D.col Z c| ≤ D.H0 := by
      rintro (⟨i, hi⟩ | ⟨j, i, k⟩)
      · show |(i : ℝ) / D.n| ≤ _
        rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]
        have e1 : (-((D.n * D.H0 : ℕ) : ℤ) : ℝ) ≤ i := by exact_mod_cast hi.1
        have e2 : (i : ℝ) ≤ ((D.n * D.H0 : ℕ) : ℤ) := by exact_mod_cast hi.2
        push_cast at e1 e2
        constructor <;> linarith
      · have b := g.btw j i k
        have := h.ins j
        have a1 := neg_abs_le (D.x0 j); have a2 := le_abs_self (D.x0 j)
        show |D.x0 j + D.rn j i (Z j) k / D.K| ≤ _
        rw [abs_le]; constructor <;> linarith
    have m : u ∈ Gr D := by
      have b1 := abs_le.1 (bd a); have b2 := abs_le.1 (bd b)
      have c1 : (u : ℝ) / D.n < D.H0 := by linarith
      have c2 : -(D.H0 : ℝ) < u / D.n := by linarith
      rw [div_lt_iff₀ n0] at c1
      rw [lt_div_iff₀ n0] at c2
      constructor
      · have : (-((D.n * D.H0 : ℕ) : ℤ) : ℝ) < u := by push_cast; linarith
        exact_mod_cast this.le
      · have : (u : ℝ) < ((D.n * D.H0 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this.le
    have := n.2 (.inl ⟨u, m⟩) u3
    have : D.col Z b ≤ (u : ℝ) / D.n := this
    linarith
  -- a zero of a side: x is between its two columns, or both columns are fixed
  have hs : ∀ a, sv3 (sdc (D.col Z) a) 1 x X = 0 → ∃ (b : Cn D) (f : ℝ → ℝ → Fin 3 → ℝ), (∀ H, (∀ a b, D.col H a < D.col H b ↔ D.col Z a < D.col Z b) → sdc (D.col H) a = f (D.col H a) (D.col H b)) ∧
      ∀ c, (c = a ∨ c = b) → ∀ j, use c j → -(1 / D.n) < x - D.x0 j ∧ x - D.x0 j < 2 / D.n := by
    intro a e
    rcases side_two h Z a with ⟨b, n, q⟩ | ⟨b, ⟨m1, m2⟩, q⟩
    · refine ⟨b, fun u v => ![u * v, -(u + v), 1], q, fun c hcc j hj => ?_⟩
      rw [q Z fun _ _ => Iff.rfl] at e
      have e : D.col Z a * D.col Z b - (D.col Z a + D.col Z b) * x + X = 0 := by simp [sv3] at e; linarith
      have p : 0 ≤ (x - D.col Z a) * (D.col Z b - x) := by nlinarith
      have p1 : D.col Z a ≤ x ∧ x ≤ D.col Z b := by
        rcases mul_nonneg_iff.1 p with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso; have := n.1; linarith
      have ms := mesh a b n
      have cc : |x - D.col Z c| ≤ 1 / D.n := by rw [abs_le]; rcases hcc with rfl | rfl <;> constructor <;> linarith
      obtain ⟨i, k, rfl⟩ := hj
      have b := g.btw j i k
      have cc := abs_le.1 cc
      have v : D.col Z (.inr (j, i, k)) = D.x0 j + D.rn j i (Z j) k / D.K := rfl
      rw [v] at cc
      rw [show (2 : ℝ) / D.n = 1 / D.n + 1 / D.n by ring]
      constructor <;> linarith
    · refine ⟨b, fun u v => ![-(u * v), u + v, -1], q, fun c hcc j hj => ?_⟩
      exfalso
      have ed : (((D.n * D.H0 : ℕ) : ℤ) : ℝ) / D.n = D.H0 := by push_cast; field_simp
      have v1 := m1 (.inl ⟨((D.n * D.H0 : ℕ) : ℤ), by constructor <;> [exact le_trans (neg_nonpos.2 (Int.natCast_nonneg _)) (Int.natCast_nonneg _); exact le_rfl]⟩)
      have v2 := m2 (.inl ⟨-((D.n * D.H0 : ℕ) : ℤ), by constructor <;> [exact le_rfl; exact le_trans (neg_nonpos.2 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)]⟩)
      have v1 : (((D.n * D.H0 : ℕ) : ℤ) : ℝ) / D.n ≤ D.col Z a := v1
      have v2 : D.col Z b ≤ ((-((D.n * D.H0 : ℕ) : ℤ) : ℤ) : ℝ) / D.n := v2
      rw [ed] at v1
      rw [Int.cast_neg, neg_div, ed] at v2
      obtain ⟨i, k, e⟩ := hj
      have bb := g.btw j i k
      have := h.ins j
      have a1 := neg_abs_le (D.x0 j); have a2 := le_abs_self (D.x0 j)
      have v : D.col Z c = D.x0 j + D.rn j i (Z j) k / D.K := by rw [e]; rfl
      rcases hcc with rfl | rfl <;> linarith
  -- the pin
  let P : J → Prop := fun j => -(1 / (D.n : ℝ)) < x - D.x0 j ∧ x - D.x0 j < 2 / D.n
  have uq : ∀ j j', P j → P j' → j = j' := fun j j' a b => by
    by_contra q
    have := h.dist j j' q
    have : |D.x0 j - D.x0 j'| < 3 / D.n := by
      rw [show (3 : ℝ) / D.n = 1 / D.n + 2 / D.n by ring, abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith
  obtain ⟨j0, hj0⟩ : ∃ j0, ∀ j, P j → j = j0 := by
    by_cases q : ∃ j, P j
    · obtain ⟨j, hj⟩ := q; exact ⟨j, fun j' h' => uq _ _ h' hj⟩
    · exact ⟨Classical.arbitrary J, fun j hj => absurd ⟨j, hj⟩ q⟩
  refine ⟨j0, fun k hk H H' o o' e => ?_⟩
  rcases k with a | a | ⟨j, _ | _⟩ | ⟨j, i⟩
  · have hk : ev x X z Z' s (sA (sdc (D.col Z) a)) = 0 := hk
    rw [ev_sA] at hk
    obtain ⟨b, f, q, u⟩ := hs a hk
    show sA (sdc (D.col H) a) = sA (sdc (D.col H') a)
    rw [q H o, q H' o', col_eq a H H' fun j hj => by rw [hj0 j (u a (.inl rfl) j hj)]; exact e, col_eq b H H' fun j hj => by rw [hj0 j (u b (.inr rfl) j hj)]; exact e]
  · rfl
  · rfl
  · rfl
  · have w := abs_lt.1 (w4 j i hk.le)
    have : j = j0 := hj0 j ⟨w.1, by have : (1 : ℝ) / D.n < 2 / D.n := by gcongr; norm_num
                                    linarith [w.2]⟩
    subst this
    show Yc D.K (D.x0 j) (D.z0 j) (H j) (D.s0 j) (D.par j i (H j)) = Yc D.K (D.x0 j) (D.z0 j) (H' j) (D.s0 j) (D.par j i (H' j))
    rw [e]

end cols

end PaperM
