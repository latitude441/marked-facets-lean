/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowNearA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
win_start. The chord between two consecutive columns or rows is at most 1/(4 n_*²) ≤ 1/16 above the parabola, and the last side is positive below H_0². So the sides are positive at q_0, at the r_i and, in (z,Z), at the pins (`col_in`, `row_in`). The term K² (X - 2 x_0 x + x_0²) of a steep cap has a positive factor at q_0, at the r_i (near q_0) and over another pin column, so the cap is positive there for large K (`quad_top`). (W4) is st:steep (e): K |x - x_0| < H_0, and K ≥ n_* H_0. The rim columns x_0 + ξ/K are in (x_0, x_0 + 1/n_*) for large K, because the rim numbers are positive.

Definitions. `LD.wK`: The data D with another steepness K. `PinsOK`: THE CHOICE OF THE PINS at the start values b of the list B: All n_* x_0 are integers, and the numbers x_0 of two pins differ by at least 3/n_*. `EP`: The claim of st:steep (e) on the steep caps for the number H_0. `XiOK`: The conditions on the rational rim numbers ξ of a pin, at the height Z.

=== STATEMENTS
* LL_near : If b is near w_0, then L_b is near 1 at the places of the pins
* quad_top : a quadratic function of K with a positive first coefficient is positive for large K
* Yc_top : a steep cap is positive for large K at each point with X - 2 x_0 x + x_0² > 0
* w4_of : (W4) for one steep cap
* win_open : The window facts are open: they hold for all (λ,G) near a point where they hold
-/

/-! # Marked facet steps: window near b

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section win

variable {r : ℕ} {I V J : Type}

/-- the data D with another steepness K -/
def LD.wK {B : Type} (D : LD r B J) (K : ℝ) : LD r B J := { D with K := K }

/-- THE CHOICE OF THE PINS at the start values b of the list B:
all n_* x_0 are integers, and the numbers x_0 of two pins differ by at least 3/n_* -/
structure PinsOK (ε : ℝ) (n : ℕ) (q : J → V ⊕ I) (x0 z0 : J → ℝ) (s0 : J → Fin r → ℝ) (b : V ⊕ I → FF r) : Prop where
  cl : ∀ j, |(|x0 j|) - 1| < ε ∧ |z0 j| < ε ∧ ∀ l, |s0 j l - 1 / 2| < ε
  own : ∀ j a, a ≠ q j → LL (b a) (x0 j) (z0 j) (s0 j) < LL (b (q j)) (x0 j) (z0 j) (s0 j)
  up : ∀ j, z0 j ^ 2 + 1 / 2 < LL (b (q j)) (x0 j) (z0 j) (s0 j)
  int : ∀ j, ∃ m : ℤ, x0 j = m / n
  dist : ∀ j j', j ≠ j' → 3 / (n : ℝ) ≤ |x0 j - x0 j'|

/-- the claim of st:steep (e) on the steep caps for the number H_0 -/
def EP (r : ℕ) (ρ : ℝ) (H0 : ℕ) : Prop := ∀ (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
  ∀ (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ), 1 ≤ K → |x0| ≤ 2 → |z0| ≤ 1 → |Z0| ≤ 2 → (∀ j, |s0 j| ≤ 1) → ∀ (i : Fin (r + 2)) (p : SP r), ‖p - p0 ρ z0 i‖ ≤ 1 / 2 → ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0 →
    (|x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧ K * |x - x0| < H0

theorem EP_ex (r : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ H0 : ℕ, 3 ≤ H0 ∧ EP r ρ H0 := by
  obtain ⟨H, ε, h0, -, h⟩ := st_steep_e r ρ hρ
  refine ⟨H + 3, by omega, fun x X z Z s h1 h2 h3 K x0 z0 Z0 s0 a1 a2 a3 a4 a5 i p a6 a7 => ?_⟩
  obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := (h x X z Z s h1 h2 h3).2 K x0 z0 Z0 s0 a1 a2 a3 a4 a5 i p a6 a7
  have c : (H : ℝ) < ((H + 3 : ℕ) : ℝ) := by push_cast; linarith
  have c2 : (H : ℝ) ^ 2 ≤ ((H + 3 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) c.le 2
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- if b is near w_0, then L_b is near 1 at the places of the pins -/
theorem LL_near (r : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (b : FF r) (x z : ℝ) (s : Fin r → ℝ), (∀ k, |b.1 k - (w0 (r := r)).1 k| < ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| < ε) → |(|x|) - 1| < ε → |z| < ε → (∀ l, |s l - 1 / 2| < ε) →
    |LL b x z s - 1| < 1 / 16 := by
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ (b : FF r) (x z : ℝ) (s : Fin r → ℝ), (∀ k, |b.1 k - (w0 (r := r)).1 k| < ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| < ε) → |x - σ| < ε → |z| < ε → (∀ l, |s l - 1 / 2| < ε) → |LL b x z s - 1| < 1 / 16 := by
    intro σ hσ
    have v : LL (w0 (r := r)) σ 0 (fun _ => 1 / 2) = 1 := by unfold LL w0; simp [hσ]; norm_num
    have c : ContinuousAt (fun y : FF r × ℝ × ℝ × (Fin r → ℝ) => LL y.1 y.2.1 y.2.2.1 y.2.2.2) (w0, σ, 0, fun _ => 1 / 2) := by
      unfold LL
      refine ContinuousAt.div ?_ ?_ (by simp [w0])
      · have : Continuous fun y : FF r × ℝ × ℝ × (Fin r → ℝ) => -(y.1.1 0 + y.1.1 1 * y.2.1 + y.1.1 2 * y.2.1 ^ 2 + y.1.1 3 * y.2.2.1 + ∑ j, y.1.2 j * y.2.2.2 j) := by fun_prop
        exact this.continuousAt
      · have : Continuous fun y : FF r × ℝ × ℝ × (Fin r → ℝ) => y.1.1 4 := by fun_prop
        exact this.continuousAt
    obtain ⟨ε, h0, h⟩ := Metric.continuousAt_iff.1 c (1 / 16) (by norm_num)
    refine ⟨ε, h0, fun b x z s h1 h2 h3 h4 h5 => ?_⟩
    have d : dist (b, x, z, s) ((w0 : FF r), σ, (0 : ℝ), fun _ : Fin r => (1 : ℝ) / 2) < ε := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt (max_lt ((dist_pi_lt_iff h0).2 h1) ((dist_pi_lt_iff h0).2 h2)) (max_lt h3 (max_lt ?_ ((dist_pi_lt_iff h0).2 h5)))
      simpa [Real.dist_eq] using h4
    have := h d
    rw [Real.dist_eq] at this
    simp only [v] at this
    exact this
  obtain ⟨e1, a1, b1⟩ := key 1 (by norm_num)
  obtain ⟨e2, a2, b2⟩ := key (-1) (by norm_num)
  refine ⟨min e1 e2, lt_min a1 a2, fun b x z s h1 h2 h3 h4 h5 => ?_⟩
  rcases le_total 0 x with q | q
  · rw [abs_of_nonneg q] at h3
    exact b1 b x z s (fun k => (h1 k).trans_le (min_le_left _ _)) (fun k => (h2 k).trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _)) (h4.trans_le (min_le_left _ _)) fun k => (h5 k).trans_le (min_le_left _ _)
  · rw [abs_of_nonpos q] at h3
    exact b2 b x z s (fun k => (h1 k).trans_le (min_le_right _ _)) (fun k => (h2 k).trans_le (min_le_right _ _)) (by rw [← abs_neg, show -(x - -1) = -x - 1 by ring]; exact h3.trans_le (min_le_right _ _)) (h4.trans_le (min_le_right _ _))
      fun k => (h5 k).trans_le (min_le_right _ _)

/-- a quadratic function of K with a positive first coefficient is positive for large K -/
theorem quad_top (μ c a d : ℝ) (h : 0 < μ) : ∀ᶠ K : ℝ in atTop, 0 < K ^ 2 * μ - 2 * c * (K * a) + d := by
  filter_upwards [eventually_ge_atTop (max 1 ((2 * |c * a| + |d| + 1) / μ))] with K hK
  have k1 : 1 ≤ K := (le_max_left _ _).trans hK
  have k2 : 2 * |c * a| + |d| + 1 ≤ K * μ := by rw [← div_le_iff₀ h]; exact (le_max_right _ _).trans hK
  have a1 := le_abs_self (c * a); have a2 := neg_abs_le d
  have a3 : K * (2 * |c * a| + |d| + 1) ≤ K * (K * μ) := mul_le_mul_of_nonneg_left k2 (by linarith)
  have a4 : K * (c * a) ≤ K * |c * a| := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a5 : |d| ≤ K * |d| := le_mul_of_one_le_left (abs_nonneg _) k1
  nlinarith

/-- a steep cap is positive for large K at each point with X - 2 x_0 x + x_0² > 0 -/
theorem Yc_top (x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (x X z Z : ℝ) (s : Fin r → ℝ) (h : 0 < X - 2 * x0 * x + x0 ^ 2) : ∀ᶠ K : ℝ in atTop, 0 < ev x X z Z s (Yc K x0 z0 Z0 s0 p) :=
  (quad_top _ p.1 (x - x0) (Dl z0 Z0 s0 p z Z s) h).mono fun K h => by rw [ev_Yc]; exact h

/-- (W4) for one steep cap -/
theorem w4_of {D : LD r (V ⊕ I) J} (hn : 1 ≤ D.n) {ρ : ℝ} (HE : EP r ρ D.H0) (k1 : 1 ≤ D.K) (k2 : (D.n : ℝ) * D.H0 ≤ D.K) {Z : J → ℝ} (j : J) (i : Fin (r + 2)) (a2 : |D.x0 j| ≤ 2) (a3 : |D.z0 j| ≤ 1) (a4 : |Z j| ≤ 2) (a5 : ∀ l, |D.s0 j l| ≤ 1)
    (a6 : ‖D.par j i (Z j) - p0 ρ (D.z0 j) i‖ ≤ 1 / 2) (x X z Z' : ℝ) (s : Fin r → ℝ) (h1 : x ^ 2 ≤ X) (h2 : z ^ 2 ≤ Z') (h3 : ∀ l, 0 ≤ s l ∧ s l ≤ 1) (h : ev x X z Z' s (D.core Z (.inr (.inr (.inr (j, i))))) ≤ 0) : |x - D.x0 j| < 1 / D.n := by
  have b := (HE x X z Z' s h1 h2 h3 D.K (D.x0 j) (D.z0 j) (Z j) (D.s0 j) k1 a2 a3 a4 a5 i (D.par j i (Z j)) a6 h).2
  have n0 : (0 : ℝ) < D.n := by exact_mod_cast hn
  rw [lt_div_iff₀ n0]
  have H : (0 : ℝ) < D.H0 := lt_of_le_of_lt (mul_nonneg (by linarith) (abs_nonneg _)) b
  by_contra q
  have q := not_lt.1 q
  have : (D.n : ℝ) * D.H0 * |x - D.x0 j| ≤ D.K * |x - D.x0 j| := mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
  nlinarith

/-- the conditions on the rational rim numbers ξ of a pin, at the height Z -/
structure XiOK (D : LD r (V ⊕ I) J) (ρ : ℝ) (Z : J → ℝ) : Prop where
  sm : ∀ j i, ∑ k, mu D.R (D.z0 j) (Z j) (D.s0 j) k * D.ξ j i k ≠ 0
  cl : ∀ j i, ‖D.par j i (Z j) - p0 ρ (D.z0 j) i‖ < 1 / 4
  pos : ∀ j i k, 0 < D.rn j i (Z j) k
  inj : ∀ j i k i' k', D.rn j i (Z j) k = D.rn j i' (Z j) k' → i = i' ∧ k = k'

variable [Fintype V] [Finite I] [Finite J]

/--
SOURCE. the facts (W1), (W2), (W4) "for large K, at and near the start values".
HAND PROOF. The chord between two consecutive columns or rows is at most 1/(4 n_*²) ≤ 1/16 above the parabola, and the last side is positive below H_0². So the sides are positive at q_0, at the r_i and, in (z,Z), at the pins (`col_in`, `row_in`). The term K² (X - 2 x_0 x + x_0²) of a steep cap has a positive factor at q_0, at the r_i (near q_0) and over another pin column, so the cap is positive there for large K (`quad_top`). (W4) is st:steep (e): K |x - x_0| < H_0, and K ≥ n_* H_0. The rim columns x_0 + ξ/K are in (x_0, x_0 + 1/n_*) for large K, because the rim numbers are positive.
FIDELITY. All facts are for the list b = BB of the start values, which satisfy st:start (`StartOK`). (W3) is not used in the proof of st:thin and is not stated. -/
theorem win_start (D : LD r (V ⊕ I) J) (hn : 2 ≤ D.n) (hH : 3 ≤ D.H0) {ρ : ℝ} (HE : EP r ρ D.H0) {inc : V → I → Prop} {m : I → FV r} {s : I → ℝ} {f : V → FV r} {ε γ : ℝ} (hε : ε ≤ 1 / 16) {b : V ⊕ I → FF r}
    (SO : StartOK ε D.ka D.δ D.K0 γ inc m s f b) (P : PinsOK ε D.n D.q D.x0 D.z0 D.s0 b) (hZ : ∀ j, |D.ht b j - 1| < 1 / 16) (X : XiOK D ρ (D.ht b)) :
    ∀ᶠ K : ℝ in atTop, (D.wK K).Fix ∧ 1 ≤ K ∧ (D.n : ℝ) * D.H0 ≤ K ∧ WinAt (D.wK K) (fun i => (m i, s i)) b := by
  have n2 : (2 : ℝ) ≤ D.n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < D.n := by linarith
  have H3 : (3 : ℝ) ≤ D.H0 := by exact_mod_cast hH
  have H9 : (9 : ℝ) ≤ (D.H0 : ℝ) ^ 2 := by nlinarith
  have nn : 1 / (D.n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos n2
  have nn2 : (1 / (D.n : ℝ)) ^ 2 / 4 ≤ 1 / 16 := by have : (0 : ℝ) < 1 / D.n := by positivity
                                                    nlinarith
  have xb : ∀ j, 15 / 16 < |D.x0 j| ∧ |D.x0 j| < 17 / 16 := fun j => by have := abs_lt.1 (P.cl j).1; constructor <;> linarith
  have zb : ∀ j, |D.z0 j| < 1 / 16 := fun j => (P.cl j).2.1.trans_le hε
  have sb : ∀ j l, 0 < D.s0 j l ∧ D.s0 j l < 1 := fun j l => by have := abs_lt.1 ((P.cl j).2.2 l); constructor <;> linarith
  -- the points r_i
  let xi (i : I) : ℝ := 1 / (D.K0 + s i) * ((m i).1 0 / D.δ)
  let Xi (i : I) : ℝ := 1 + 1 / (D.K0 + s i) * (1 + D.ka * (m i).1 1 / D.δ)
  let zi (i : I) : ℝ := 1 / (D.K0 + s i) * (D.ka * (m i).1 2 / D.δ)
  let Zi (i : I) : ℝ := 1 + 1 / (D.K0 + s i) * (1 - D.ka * (m i).1 1 / D.δ)
  let si (i : I) : Fin r → ℝ := fun j => 1 / 2 + 1 / (D.K0 + s i) * (D.ka * (m i).2 j / D.δ)
  have er : ∀ i (w : FF r), evr D.ka D.δ D.K0 (m i, s i) w = ev (xi i) (Xi i) (zi i) (Zi i) (si i) w := fun i w => rfl
  have rb : ∀ i, |xi i| < 1 / 16 ∧ |Xi i - 1| < 1 / 16 ∧ |zi i| < 1 / 16 ∧ |Zi i - 1| < 1 / 16 ∧ ∀ j, |si i j - 1 / 2| < 1 / 16 := fun i => by
    obtain ⟨h0, h⟩ := SO.seg i
    obtain ⟨h1, h2, h3, h4, h5⟩ := h _ (one_div_pos.2 h0).le le_rfl
    refine ⟨h1.trans_le hε, ?_, h3.trans_le hε, ?_, fun j => ?_⟩
    · show |1 + _ - 1| < _; rw [add_sub_cancel_left]; exact h2.trans_le hε
    · show |1 + _ - 1| < _; rw [add_sub_cancel_left]; exact h4.trans_le hε
    · show |1 / 2 + _ - 1 / 2| < _; rw [add_sub_cancel_left]; exact (h5 j).trans_le hε
  -- the steep caps
  have E1 : ∀ᶠ K : ℝ in atTop, ∀ j i, 0 < evq (Yc K (D.x0 j) (D.z0 j) (D.ht b j) (D.s0 j) (D.par j i (D.ht b j))) := eventually_all.2 fun j => eventually_all.2 fun i => by
    unfold evq; exact Yc_top _ _ _ _ _ _ _ _ _ _ (by nlinarith [sq_nonneg (D.x0 j)])
  have E2 : ∀ᶠ K : ℝ in atTop, ∀ i' j i, 0 < evr D.ka D.δ D.K0 (m i', s i') (Yc K (D.x0 j) (D.z0 j) (D.ht b j) (D.s0 j) (D.par j i (D.ht b j))) := eventually_all.2 fun i' => eventually_all.2 fun j => eventually_all.2 fun i => by
    simp only [er]
    refine Yc_top _ _ _ _ _ _ _ _ _ _ ?_
    obtain ⟨h1, h2, -⟩ := rb i'
    have a := abs_lt.1 h2
    have c : |D.x0 j * xi i'| ≤ 17 / 16 * (1 / 16) := by rw [abs_mul]; exact mul_le_mul (xb j).2.le h1.le (abs_nonneg _) (by norm_num)
    have c := abs_le.1 c
    nlinarith [sq_nonneg (D.x0 j)]
  have E3 : ∀ᶠ K : ℝ in atTop, ∀ j j' i, j' ≠ j → 0 < D.pin (D.ht b) j (Yc K (D.x0 j') (D.z0 j') (D.ht b j') (D.s0 j') (D.par j' i (D.ht b j'))) := eventually_all.2 fun j => eventually_all.2 fun j' => eventually_all.2 fun i => by
    by_cases q : j' = j
    · exact Eventually.of_forall fun _ h => absurd q h
    · have ne : D.x0 j - D.x0 j' ≠ 0 := fun e => by
        have := P.dist j j' (Ne.symm q); rw [e, abs_zero] at this
        exact absurd this (not_le.2 (by positivity))
      unfold LD.pin
      exact (Yc_top _ _ _ _ _ _ _ _ _ _ (by have := pow_pos (abs_pos.2 ne) 2; rw [sq_abs] at this; nlinarith)).mono fun K h _ => h
  have E4 : ∀ᶠ K : ℝ in atTop, ∀ j i k, D.n * D.rn j i (D.ht b j) k < K := eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun k => eventually_gt_atTop _
  filter_upwards [E1, E2, E3, E4, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((D.n : ℝ) * D.H0)] with K F1 F2 F3 F4 k1 k2
  have K0 : 0 < K := by linarith
  have hf : (D.wK K).Fix := ⟨by show 1 ≤ D.n; omega, by show 1 ≤ D.H0; omega, K0, P.int, P.dist, fun j => by show |D.x0 j| + 1 / D.n ≤ D.H0; linarith [(xb j).2]⟩
  have hr : (D.wK K).Rim ((D.wK K).ht b) := ⟨X.sm, fun j i k => ⟨div_pos (X.pos j i k) K0, by
    show D.rn j i (D.ht b j) k / K < 1 / D.n
    rw [div_lt_div_iff₀ K0 n0]; linarith [F4 j i k]⟩, X.inj⟩
  have hb : ∀ j, |D.x0 j| ≤ 2 ∧ |D.z0 j| ≤ 1 ∧ |D.ht b j| ≤ 2 ∧ ∀ l, |D.s0 j l| ≤ 1 := fun j => ⟨by linarith [(xb j).2], by linarith [zb j], by have := abs_lt.1 (hZ j); rw [abs_le]; constructor <;> linarith, fun l => by
    have := sb j l; rw [abs_le]; constructor <;> linarith⟩
  -- the sides, s_j, 1 - s_j at a point near q_0
  have ins : ∀ (x X' z Z' : ℝ) (t : Fin r → ℝ), |x| < 1 / 16 → |X' - 1| < 1 / 16 → |z| < 1 / 16 → |Z' - 1| < 1 / 16 → (∀ j, |t j - 1 / 2| < 1 / 16) → (∀ j i, 0 < ev x X' z Z' t (Yc K (D.x0 j) (D.z0 j) (D.ht b j) (D.s0 j) (D.par j i (D.ht b j)))) →
      ∀ k, 0 < ev x X' z Z' t ((D.wK K).core ((D.wK K).ht b) k) := by
    intro x X' z Z' t h1 h2 h3 h4 h5 h6 k
    have a1 : x ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have a3 : z ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    have a2 := abs_lt.1 h2; have a4 := abs_lt.1 h4
    rcases k with a | a | ⟨l, _ | _⟩ | ⟨j, i⟩
    · show 0 < ev _ _ _ _ _ (sA _); rw [ev_sA]
      exact col_in hf hr (by show x ^ 2 + (1 / (D.n : ℝ)) ^ 2 / 4 < X'; linarith) (by show X' < (D.H0 : ℝ) ^ 2; linarith) a
    · show 0 < ev _ _ _ _ _ (sB _); rw [ev_sB]
      exact row_in hf (by show z ^ 2 + (1 / (D.n : ℝ)) ^ 2 / 4 < Z'; linarith) (by show Z' < (D.H0 : ℝ) ^ 2; linarith) a
    · show 0 < ev _ _ _ _ _ (sJ l); rw [ev_sJ]; have := abs_lt.1 (h5 l); linarith
    · show 0 < ev _ _ _ _ _ (one1 - sJ l); rw [map_sub, ev_one, ev_sJ]; have := abs_lt.1 (h5 l); linarith
    · exact h6 j i
  refine ⟨hf, k1, k2, hr, SO.zpos, ?_, fun i k => ?_, fun j => ⟨fun a => ?_, sb j⟩, F3, fun j a ha => ?_, fun j i => ?_, SO.atq.2, fun i i' h => (SO.atr i).2.2 i' h⟩
  · exact ins 0 1 0 1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j => by norm_num) F1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := rb i
    exact ins _ _ _ _ _ h1 h2 h3 h4 h5 (F2 i) k
  · show 0 < ev _ _ _ _ _ (sB _); rw [ev_sB]
    have a4 := abs_lt.1 (hZ j)
    exact row_in hf (by show D.z0 j ^ 2 + (1 / (D.n : ℝ)) ^ 2 / 4 < D.ht b j; have : D.z0 j ^ 2 + 1 / 2 < D.ht b j := P.up j
                        linarith) (by show D.ht b j < (D.H0 : ℝ) ^ 2; linarith) a
  · show 0 < ev _ _ _ _ _ (b a)
    refine (ev_LL (SO.zpos a).ne' (D.x0 j) (D.z0 j) (D.ht b j) (D.s0 j)).symm ▸ ?_
    exact mul_pos (SO.zpos a) (sub_pos.2 (P.own j a ha))
  · obtain ⟨h1, h2, h3, h4⟩ := hb j
    exact w4_of (D := D.wK K) (by show 1 ≤ D.n; omega) HE k1 k2 j i h1 h2 h3 h4 (by have := X.cl j i; exact this.le.trans (by norm_num))

/-- the window facts are open: they hold for all (λ,G) near a point where they hold -/
theorem win_open (D : LD r (V ⊕ I) J) (hf : D.Fix) {ρ : ℝ} (HE : EP r ρ D.H0) (k1 : 1 ≤ D.K) (k2 : (D.n : ℝ) * D.H0 ≤ D.K) {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ} {G : I → FF r} (hF : ContinuousAt F fun i => (la i).1) (hs : ∀ i, 0 < D.K0 + (la i).2)
    (W : WinAt D la (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G)) (hx : ∀ j, |D.x0 j| ≤ 2) (hz : ∀ j, |D.z0 j| ≤ 1) (hZ : ∀ j, |D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j| < 2) (X : ∀ j i, ‖D.par j i (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j) - p0 ρ (D.z0 j) i‖ < 1 / 2) :
    ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G), WinAt D x.1 (BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2) := by
  obtain ⟨b, hb⟩ : ∃ b : (I → FV r × ℝ) × (I → FF r) → V ⊕ I → FF r, b = fun x => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 := ⟨_, rfl⟩
  have hb0 : BB D.ka D.δ D.K0 (F fun i => (la i).1) la G = b (la, G) := by rw [hb]
  rw [hb0] at W hZ X
  have ne : ∀ i, D.K0 + (la i).2 ≠ 0 := fun i => (hs i).ne'
  have cb : ContinuousAt b (la, G) := by rw [hb]; exact continuousAt_pi.2 fun a => BB_cont hF ne a
  have cba : ∀ a, ContinuousAt (fun x => b x a) (la, G) := fun a => continuousAt_pi.1 cb a
  have cH : ContinuousAt (fun x => D.ht (b x)) (la, G) := ContinuousAt.comp (g := D.ht) (f := b) (ht_cont D fun j => (W.z4 _).ne') cb
  have cHj : ∀ j, ContinuousAt (fun x => D.ht (b x) j) (la, G) := fun j => continuousAt_pi.1 cH j
  have cc : ∀ k, ContinuousAt (fun x => D.core (D.ht (b x)) k) (la, G) := fun k => ContinuousAt.comp (g := fun Z => D.core Z k) (f := fun x => D.ht (b x)) (core_cont hf W.rim k) cH
  have cev : ∀ {w : (I → FV r × ℝ) × (I → FF r) → FF r}, ContinuousAt w (la, G) → ContinuousAt (fun x => evq (w x)) (la, G) := fun {w} hw => by
    have : Continuous fun w : FF r => evq w := by unfold evq; simp only [ev_app]; fun_prop
    exact this.continuousAt.comp hw
  have cer : ∀ (i : I) {w : (I → FV r × ℝ) × (I → FF r) → FF r}, ContinuousAt w (la, G) → ContinuousAt (fun x => evr D.ka D.δ D.K0 (x.1 i) (w x)) (la, G) := fun i {w} hw =>
    ContinuousAt.comp (g := fun y : (FV r × ℝ) × FF r => evr D.ka D.δ D.K0 y.1 y.2) (f := fun x : (I → FV r × ℝ) × (I → FF r) => (x.1 i, w x)) (evr_cont (ne i) _) (((continuous_apply i).comp continuous_fst).continuousAt.prodMk hw)
  have L : ∀ {φ : (I → FV r × ℝ) × (I → FF r) → ℝ}, ContinuousAt φ (la, G) → 0 < φ (la, G) → ∀ᶠ x in 𝓝 (la, G), 0 < φ x := fun h h0 => h.eventually (lt_mem_nhds h0)
  have e1 : ∀ᶠ x in 𝓝 (la, G), ∀ a, 0 < (b x a).1 4 := eventually_all.2 fun a => L (((continuous_apply (4 : Fin 5)).comp continuous_fst).continuousAt.comp (cba a)) (W.z4 a)
  have e2 : ∀ᶠ x in 𝓝 (la, G), ∀ k, 0 < evq (D.core (D.ht (b x)) k) := eventually_all.2 fun k => L (cev (cc k)) (W.w1q k)
  have e3 : ∀ᶠ x in 𝓝 (la, G), ∀ i k, 0 < evr D.ka D.δ D.K0 (x.1 i) (D.core (D.ht (b x)) k) := eventually_all.2 fun i => eventually_all.2 fun k => L (cer i (cc k)) (W.w1r i k)
  have e4 : ∀ᶠ x in 𝓝 (la, G), ∀ j a, 0 < D.pin (D.ht (b x)) j (sB (sdc D.row a)) := eventually_all.2 fun j => eventually_all.2 fun a => L (pin_cont D j cH continuousAt_const) ((W.w1p j).1 a)
  have e5 : ∀ᶠ x in 𝓝 (la, G), ∀ j j' i, j' ≠ j → 0 < D.pin (D.ht (b x)) j (D.core (D.ht (b x)) (.inr (.inr (.inr (j', i))))) := eventually_all.2 fun j => eventually_all.2 fun j' => eventually_all.2 fun i => by
    by_cases q : j' = j
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact (L (pin_cont D j cH (cc _)) (W.w2y j j' i q)).mono fun _ h _ => h
  have e6 : ∀ᶠ x in 𝓝 (la, G), ∀ j a, a ≠ D.q j → 0 < D.pin (D.ht (b x)) j (b x a) := eventually_all.2 fun j => eventually_all.2 fun a => by
    by_cases q : a = D.q j
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact (L (pin_cont D j cH (cba a)) (W.w2b j a q)).mono fun _ h _ => h
  have e7 : ∀ᶠ x in 𝓝 (la, G), ∀ i, 0 < evq (b x (.inr i)) := eventually_all.2 fun i => L (cev (cba _)) (W.gq i)
  have e8 : ∀ᶠ x in 𝓝 (la, G), ∀ i i', i' ≠ i → 0 < evr D.ka D.δ D.K0 (x.1 i) (b x (.inr i')) := eventually_all.2 fun i => eventually_all.2 fun i' => by
    by_cases q : i' = i
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact (L (cer i (cba _)) (W.gr i i' q)).mono fun _ h _ => h
  have e9 : ∀ᶠ x in 𝓝 (la, G), ∀ j, |D.ht (b x) j| < 2 := eventually_all.2 fun j => (cHj j).abs.eventually (gt_mem_nhds (hZ j))
  have e10 : ∀ᶠ x in 𝓝 (la, G), ∀ j i, ‖D.par j i (D.ht (b x) j) - p0 ρ (D.z0 j) i‖ < 1 / 2 := eventually_all.2 fun j => eventually_all.2 fun i => by
    have c1 : ContinuousAt (fun Z => D.par j i Z) (D.ht (b (la, G)) j) := pX_contZ (W.rim.sm j i)
    have c2 : ContinuousAt (fun x => D.par j i (D.ht (b x) j)) (la, G) := ContinuousAt.comp (g := fun Z => D.par j i Z) (f := fun x => D.ht (b x) j) c1 (cHj j)
    exact (c2.sub continuousAt_const).norm.eventually (gt_mem_nhds (X j i))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, cH.eventually (Rim_near hf W.rim)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hbx : BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 = b x := by rw [hb]
  rw [hbx]
  exact ⟨h11, h1, h2, h3, fun j => ⟨h4 j, (W.w1p j).2⟩, h5, h6, fun j i => w4_of hf.hn HE k1 k2 j i (hx j) (hz j) (h9 j).le (fun l => by have := (W.w1p j).2 l; rw [abs_le]; constructor <;> linarith) (h10 j i).le, h7, h8⟩

end win

end PaperM
