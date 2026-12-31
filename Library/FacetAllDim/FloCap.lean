/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.FloPin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The flower in coordinates: vertices C_i in R^(3+r), for each facet R the function n_R(p) = m0_R + m_R.p, >= 0 at all C_i, 0 exactly at the vertices of R, and the first coordinate of m_R is not 0. For numbers de, et > 0 let `P n0 n` = q0 + (de n_1, de^2 n0 + de n_2, de n_3, de^2 n0 - de n_2; et n_4, ..), q0 = (0,1,0,1;1/2,..), and let `W a t p` be the cap of (4.1). Then (`ev_PW`) W(a,t,p) has at P(n0,n) the value de^2 (a + n0 t + n.p). So the cap w_i = W(0,1,C_i) has the value de^2 (n0 + n.C_i): the sign of the function (n0,n) at the vertex i. q_R = P(m0_R, m_R).  w'_R = 1 - x/(de m_R1) + K sum of the w_i, i in R.
(1) de small: the coefficients (1 +- de C_i2)/2 at X, Z are > 0 and q_R is in the interior of KK (for et small also in the cube).
(2) `exit`: a function a + b t - c^2 t^2, c /= 0, and a continuous one, both > 0 at t_0: at some t > t_0 both are >= 0 and one is 0 (intermediate value theorem for the minimum).
(3) The point y_i for w_i: a facet R at i, a function n >= 0 with the only zero C_i, ep small: the ray of n_R + ep n has the first coordinate /= 0, so it leaves KK; there w_i = 0 and w_j > 0 for j /= i; w'_R' > 0 for K large, because R' has a vertex j /= i.
(4) The point y_R for w'_R: the points P(t m0_R + u, t m_R), t >= 1, u = (t-1)/(K de^2 |R|). There w'_R = 1 - t + K de^2 |R| u = 0 and w_j = de^2 (t n_R(C_j) + u) > 0 for t > 1. At t = 1 it is q_R, an interior point; so the line leaves KK at some t > 1. There (t de m_R1)^2 <= X <= t (2 + A), so t <= B_R, a number that does not depend on K >= 1. For R' /= R there is a vertex j of R' that is not in R, so w'_R' >= 1 - B_R |m_R1/m_R'1| + K de^2 n_R(C_j) > 0 for K large.
(5) The parts (x,X,z,Z) of the finitely many points do not depend on et, and the s-part is 1/2 + et (fixed number); so for et small all s are in (0,1).

2. Take a rational o' with h(o') > 0 and all g_R(o') > 0 (near the sum of the vertices). Each e is a o' + phi(s,p). J(e) = de^2 a + s (X+Z-2)/2 + de (p_0 x + p_1 (X-Z)/2 + p_2 z) + (de^2/et) sum_j p_(3+j) (s_j - 1/2). The point P(n0,n) of a function n0 s + n.p has T(P) J(e) = de^2 (a + n0 s + n.p). So q0 = P(0,0), and q_R = P(H_R / g_R(o')). The points q_R are inner points for de, et small.
3. EXIT. On a line with x-part not 0, X - x^2 has a negative square term. So the minimum of X - x^2 and Z - z^2 becomes 0 at some later place (intermediate value theorem).
4. SECOND CAPS. w'_R = 1 - x/x(q_R) + K sum_(i in R) w_i.
For w_i: take the ray of H_R + ep n, R a facet at i, n >= 0 with the only zero i. At the exit point w_i = 0 and w_j > 0 for j /= i. Each facet has a vertex j /= i, so w'_R > 0 for K large. For w'_R: take the line of the points P(t H_R + u), u = (t-1)/(K de^2 |R|), t >= 1. On it w'_R = 0 and, for t > 1, all w_j > 0. It starts at the inner point q_R, so it has an exit point with t > 1. There t <= B_R, and B_R does not depend on K >= 1. So one K makes w'_R' > 0 for all R' /= R. et comes last: the parts (x,X,z,Z) of the finitely many points do not depend on et.

Notes on the statements. No realization occurs here. No cited theorem.

=== STATEMENTS
* Flw, cap, cap', Num, exists_num, caps_pins : Words. A flower in coordinates (`Flw`): points C_i of R^(3+r) and for each facet R an affine function m0_R + m_R.p that is >= 0 at the C_i and 0 exactly at the C_i, i in R, with the first coordinate of m_R not 0, with the elementary facts on facets that the proof uses. `cap C de et i` and `cap' C m0 m de et K R` are the first and the second caps, explicit elements of FF r with three real parameters.
* big : a large number K for finitely many conditions a + K b > 0
-/

/-! # Facet all dim: flo cap

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Dim.Flo

open Module Filter Topology

variable {r : ℕ} {I ρ : Type}

/-- the index 3 + j -/
def u3 {r : ℕ} (j : Fin r) : Fin (r + 3) := j.succ.succ.succ

theorem sum3 (f : Fin (r + 3) → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + ∑ j, f (u3 j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  show f 0 + (f 1 + (f 2 + ∑ j, f (u3 j))) = _
  ring

/-- the affine function (n0,n) at p -/
noncomputable def fm (n0 : ℝ) (n p : Fin (r + 3) → ℝ) : ℝ := n0 + ∑ k, n k * p k

/-- the point of the form with the coordinates (n0,n) -/
noncomputable def P (de et n0 : ℝ) (n : Fin (r + 3) → ℝ) : Pt r :=
  (![de * n 0, 1 + (de ^ 2 * n0 + de * n 1), de * n 2, 1 + (de ^ 2 * n0 - de * n 1)], fun j => 1 / 2 + et * n (u3 j))

/-- the cap of the vector with the coordinates (a,t,p) -/
noncomputable def W (de et a t : ℝ) (p : Fin (r + 3) → ℝ) : FF r :=
  (![de ^ 2 * a - t - ∑ j : Fin r, de ^ 2 / et * p (u3 j) / 2, de * p 0, t / 2 + de * p 1 / 2, de * p 2, t / 2 - de * p 1 / 2], fun j => de ^ 2 / et * p (u3 j))

theorem ev_PW {de et : ℝ} (het : et ≠ 0) (n0 : ℝ) (n : Fin (r + 3) → ℝ) (a t : ℝ) (p : Fin (r + 3) → ℝ) :
    ev (P de et n0 n) (W de et a t p) = de ^ 2 * (a + (n0 * t + ∑ k, n k * p k)) := by
  rw [ev_apply, sum3]
  simp only [P, W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e : ∑ j : Fin r, (1 / 2 + et * n (u3 j)) * (de ^ 2 / et * p (u3 j)) = ∑ j : Fin r, de ^ 2 / et * p (u3 j) / 2 + de ^ 2 * ∑ j : Fin r, n (u3 j) * p (u3 j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e]
  ring

/-- the flower in coordinates -/
structure Flw (C : I → Fin (r + 3) → ℝ) (m0 : ρ → ℝ) (m : ρ → Fin (r + 3) → ℝ) : Prop where
  nn : ∀ R i, 0 ≤ fm (m0 R) (m R) (C i)
  hx : ∀ R, m R 0 ≠ 0
  /-- each vertex is in a facet -/
  F1 : ∀ i, ∃ R, fm (m0 R) (m R) (C i) = 0
  /-- a facet has a second vertex -/
  F2 : ∀ i R, ∃ j, j ≠ i ∧ fm (m0 R) (m R) (C j) = 0
  /-- no facet is in another one -/
  F3 : ∀ R R', R' ≠ R → ∃ j, fm (m0 R') (m R') (C j) = 0 ∧ 0 < fm (m0 R) (m R) (C j)
  /-- vertices -/
  F4 : ∀ i, ∃ n0 n, ∀ j, 0 ≤ fm n0 n (C j) ∧ (fm n0 n (C j) = 0 ↔ j = i)

/-! ## 1. Choices -/
/-- (2) -/
theorem exit {a b c t0 : ℝ} (hc : c ≠ 0) (g : ℝ → ℝ) (hg : Continuous g) (h1 : 0 < a + b * t0 - (c * t0) ^ 2) (h2 : 0 < g t0) :
    ∃ t, t0 < t ∧ 0 ≤ a + b * t - (c * t) ^ 2 ∧ 0 ≤ g t ∧ (a + b * t - (c * t) ^ 2 = 0 ∨ g t = 0) := by
  let f : ℝ → ℝ := fun t => min (a + b * t - (c * t) ^ 2) (g t)
  have cf : Continuous f := (by fun_prop : Continuous fun t : ℝ => a + b * t - (c * t) ^ 2).min hg
  have c2 : 0 < c ^ 2 := by positivity
  let T : ℝ := max t0 ((|a| + |b|) / c ^ 2 + 1)
  have T0 : t0 ≤ T := le_max_left _ _
  have T1 : (|a| + |b|) / c ^ 2 + 1 ≤ T := le_max_right _ _
  have T2 : 1 ≤ T := le_trans (by have : 0 ≤ (|a| + |b|) / c ^ 2 := by positivity
                                  linarith) T1
  have fT : f T ≤ 0 := by
    refine (min_le_left _ _).trans ?_
    have e : (|a| + |b|) / c ^ 2 * c ^ 2 = |a| + |b| := by field_simp
    have q1 : (|a| + |b|) + c ^ 2 ≤ c ^ 2 * T := by nlinarith [mul_le_mul_of_nonneg_left T1 c2.le]
    have q2 : ((|a| + |b|) + c ^ 2) * T ≤ c ^ 2 * T * T := mul_le_mul_of_nonneg_right q1 (by linarith)
    have q3 : a ≤ |a| * T := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg _) T2)
    have q4 : b * T ≤ |b| * T := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
    nlinarith [mul_nonneg c2.le (by linarith : 0 ≤ T)]
  have f0 : 0 < f t0 := lt_min h1 h2
  obtain ⟨t, ⟨ht, -⟩, h⟩ := intermediate_value_Icc' T0 cf.continuousOn ⟨fT, f0.le⟩
  have h' : min (a + b * t - (c * t) ^ 2) (g t) = 0 := h
  refine ⟨t, lt_of_le_of_ne ht fun e => ?_, h'.ge.trans (min_le_left _ _), h'.ge.trans (min_le_right _ _), ?_⟩
  · rw [← e] at h; linarith
  · rcases min_choice (a + b * t - (c * t) ^ 2) (g t) with q | q
    · left; rw [← q, h']
    · right; rw [← q, h']

/-- a large number K for finitely many conditions a + K b > 0 -/
theorem big {A : Type} [Finite A] (a b : A → ℝ) (hb : ∀ x, 0 < b x) : ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K → ∀ x, 0 < a x + K * b x := by
  have : ∀ᶠ K : ℕ in atTop, ∀ x, 0 < a x + K * b x := by
    rw [eventually_all]
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (-a x / b x)
    refine (eventually_ge_atTop N).mono fun K hK => ?_
    have h1 : -a x / b x < K := hN.trans_le (by exact_mod_cast hK)
    rw [div_lt_iff₀ (hb x)] at h1
    linarith
  obtain ⟨K0, h⟩ := eventually_atTop.1 this
  exact ⟨max 1 K0, le_max_left _ _, fun K hK => h K ((le_max_right _ _).trans hK)⟩

/-- a small rational number -/
theorem small {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), p t) : ∃ q : ℚ, 0 < q ∧ p q := by
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn hη
  exact ⟨q, by exact_mod_cast q1, H (by rw [Real.dist_eq, sub_zero, abs_of_pos q1]; exact q2)⟩

theorem ev_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
  (hf.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds h)).mono fun _ q => q

section

variable [Fintype I] (C : I → Fin (r + 3) → ℝ) (m0 : ρ → ℝ) (m : ρ → Fin (r + 3) → ℝ)

/-- the first caps w_f -/
noncomputable def cap (de et : ℝ) (i : I) : FF r := W de et 0 1 (C i)

open Classical in
/-- the vertices of the facet R -/
noncomputable def S (R : ρ) : Finset I := Finset.univ.filter fun i => fm (m0 R) (m R) (C i) = 0

/-- the second caps w'_R -/
noncomputable def cap' (de et K : ℝ) (R : ρ) : FF r := (![1, -1 / (de * m R 0), 0, 0, 0], 0) + K • ∑ i ∈ S C m0 m R, cap C de et i

/-- the value of the second cap at the form (n0,n) -/
noncomputable def val' (de K : ℝ) (R : ρ) (n0 : ℝ) (n : Fin (r + 3) → ℝ) : ℝ := 1 - n 0 / m R 0 + K * ∑ i ∈ S C m0 m R, de ^ 2 * fm n0 n (C i)

variable {C m0 m}

theorem mem_S {R : ρ} {i : I} : i ∈ S C m0 m R ↔ fm (m0 R) (m R) (C i) = 0 := by simp [S]

omit [Fintype I] in
theorem ev_cap {de et : ℝ} (het : et ≠ 0) (n0 : ℝ) (n : Fin (r + 3) → ℝ) (i : I) : ev (P de et n0 n) (cap C de et i) = de ^ 2 * fm n0 n (C i) := by
  rw [cap, ev_PW het, fm]; ring

theorem ev_cap' {de et : ℝ} (hde : de ≠ 0) (het : et ≠ 0) (K : ℝ) (R : ρ) (n0 : ℝ) (n : Fin (r + 3) → ℝ) :
    ev (P de et n0 n) (cap' C m0 m de et K R) = val' C m0 m de K R n0 n := by
  have e : ev (P de et n0 n) ((![1, -1 / (de * m R 0), 0, 0, 0], 0) : FF r) = 1 - n 0 / m R 0 := by
    rw [ev_apply]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : m R 0 = 0
    · simp [h]
    · field_simp
      ring
  rw [cap', map_add, e, map_smul, map_sum, val', smul_eq_mul]
  simp only [ev_cap het]

omit [Fintype I] in
theorem cap_coef {de et : ℝ} (i : I) (h : |de * C i 1| < 1) : 0 < (cap C de et i).1 2 ∧ 0 < (cap C de et i).1 4 := by
  have := abs_lt.1 h
  constructor
  · show 0 < (1 : ℝ) / 2 + de * C i 1 / 2; linarith
  · show 0 < (1 : ℝ) / 2 - de * C i 1 / 2; linarith

theorem cap'_coef (hF : Flw C m0 m) [Nonempty I] {de et K : ℝ} (hK : 0 < K) (h : ∀ i, |de * C i 1| < 1) (R : ρ) :
    0 < (cap' C m0 m de et K R).1 2 ∧ 0 < (cap' C m0 m de et K R).1 4 := by
  obtain ⟨j, -, hj⟩ := hF.F2 (Classical.arbitrary I) R
  have ne : (S C m0 m R).Nonempty := ⟨j, mem_S.2 hj⟩
  have e : ∀ a : Fin 5, (cap' C m0 m de et K R).1 a = (![1, -1 / (de * m R 0), 0, 0, 0] : Fin 5 → ℝ) a + K * ∑ i ∈ S C m0 m R, (cap C de et i).1 a := by
    intro a
    simp only [cap', Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Finset.sum_apply]
  constructor
  · rw [e]
    have := Finset.sum_pos (fun i (_ : i ∈ S C m0 m R) => (cap_coef (et := et) i (h i)).1) ne
    simpa using mul_pos hK this
  · rw [e]
    have := Finset.sum_pos (fun i (_ : i ∈ S C m0 m R) => (cap_coef (et := et) i (h i)).2) ne
    simpa using mul_pos hK this

theorem fib_neg {w : FF r} (h2 : 0 < w.1 2) (h4 : 0 < w.1 4) {y : Pt r} (hy : Inner y) (h : ev y w = 0) : fib w (y.1 0) (y.1 2) y.2 < 0 := by
  rw [ev_apply] at h
  have a1 := mul_pos (sub_pos.2 hy.1) h2
  have a2 := mul_pos (sub_pos.2 hy.2.1) h4
  unfold fib
  linarith

/-! ## 3. The numbers -/
/-- the part (x,X,z,Z) of the point is in the boundary of KK -/
def BD (de n0 : ℝ) (n : Fin (r + 3) → ℝ) : Prop :=
  0 ≤ 1 + (de ^ 2 * n0 + de * n 1) - (de * n 0) ^ 2 ∧ 0 ≤ 1 + (de ^ 2 * n0 - de * n 1) - (de * n 2) ^ 2 ∧
    (1 + (de ^ 2 * n0 + de * n 1) - (de * n 0) ^ 2 = 0 ∨ 1 + (de ^ 2 * n0 - de * n 1) - (de * n 2) ^ 2 = 0)

/-- (1) -/
theorem choose_de [Finite ρ] (C : I → Fin (r + 3) → ℝ) (m0 : ρ → ℝ) (m : ρ → Fin (r + 3) → ℝ) : ∃ de : ℚ, 0 < de ∧ (∀ i, |(de : ℝ) * C i 1| < 1) ∧
    ∀ R, 0 < 1 + ((de : ℝ) ^ 2 * m0 R + de * m R 1) - (de * m R 0) ^ 2 ∧ 0 < 1 + ((de : ℝ) ^ 2 * m0 R - de * m R 1) - (de * m R 2) ^ 2 := by
  refine small (p := fun de => (∀ i, |de * C i 1| < 1) ∧ ∀ R, 0 < 1 + (de ^ 2 * m0 R + de * m R 1) - (de * m R 0) ^ 2 ∧ 0 < 1 + (de ^ 2 * m0 R - de * m R 1) - (de * m R 2) ^ 2) ?_
  refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun R => (ev_pos (by fun_prop) (by simp)).and (ev_pos (by fun_prop) (by simp)))
  exact (ev_pos (f := fun de => 1 - |de * C i 1|) (by fun_prop) (by simp)).mono fun _ q => by simpa using q

theorem fm_comb (a b n0 k0 : ℝ) (n k p : Fin (r + 3) → ℝ) : fm (a * n0 + b * k0) (fun x => a * n x + b * k x) p = a * fm n0 n p + b * fm k0 k p := by
  simp only [fm, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  ring

omit [Fintype I] in
/-- (3): the point for w_i -/
theorem point_one (hF : Flw C m0 m) {de : ℝ} (hde : 0 < de) (i : I) : ∃ n0 n, BD de n0 n ∧ ∀ j, 0 ≤ fm n0 n (C j) ∧ (fm n0 n (C j) = 0 ↔ j = i) := by
  obtain ⟨R, hR⟩ := hF.F1 i
  obtain ⟨k0, k, hk⟩ := hF.F4 i
  obtain ⟨ε, ε0, hε⟩ := small (p := fun e => 0 < (m R 0 + e * k 0) ^ 2) (ev_pos (by fun_prop) (by have := hF.hx R; simp only [zero_mul, add_zero]; positivity))
  have ε0' : (0 : ℝ) < ε := by exact_mod_cast ε0
  have hc : de * (m R 0 + ε * k 0) ≠ 0 := mul_ne_zero hde.ne' fun q => by rw [q] at hε; norm_num at hε
  let N0 : ℝ := 1 * m0 R + ε * k0
  let N : Fin (r + 3) → ℝ := fun x => 1 * m R x + ε * k x
  obtain ⟨t, t0, h1, h2, h3⟩ := exit (a := 1) (b := de ^ 2 * N0 + de * N 1) (t0 := 0) hc (fun t => 1 + (de ^ 2 * N0 - de * N 1) * t - (de * N 2 * t) ^ 2) (by fun_prop) (by simp) (by simp)
  have e : ∀ j, fm (t * N0 + 0 * 0) (fun x => t * N x + 0 * 0) (C j) = t * (1 * fm (m0 R) (m R) (C j) + ε * fm k0 k (C j)) := fun j => by
    have := fm_comb t 0 N0 0 N (fun _ => 0) (C j)
    rw [this, fm_comb]; ring
  have e1 : 1 + (de ^ 2 * (t * N0 + 0 * 0) + de * (t * N 1 + 0 * 0)) - (de * (t * N 0 + 0 * 0)) ^ 2 = 1 + (de ^ 2 * N0 + de * N 1) * t - (de * (m R 0 + ε * k 0) * t) ^ 2 := by
    simp only [N]; ring
  have e2 : 1 + (de ^ 2 * (t * N0 + 0 * 0) - de * (t * N 1 + 0 * 0)) - (de * (t * N 2 + 0 * 0)) ^ 2 = 1 + (de ^ 2 * N0 - de * N 1) * t - (de * N 2 * t) ^ 2 := by ring
  refine ⟨t * N0 + 0 * 0, fun x => t * N x + 0 * 0, ⟨?_, ?_, ?_⟩, fun j => ?_⟩
  · exact e1 ▸ h1
  · exact e2 ▸ h2
  · rcases h3 with q | q
    · left; exact e1.trans q
    · right; exact e2.trans q
  · rw [e]
    have a1 := hF.nn R j
    obtain ⟨a2, a3⟩ := hk j
    have a4 : 0 ≤ (ε : ℝ) * fm k0 k (C j) := mul_nonneg ε0'.le a2
    refine ⟨mul_nonneg t0.le (by linarith), fun q => a3.1 ?_, fun q => ?_⟩
    · have q1 := (mul_eq_zero.1 q).resolve_left t0.ne'
      have q2 : (ε : ℝ) * fm k0 k (C j) = 0 := by linarith
      exact (mul_eq_zero.1 q2).resolve_left ε0'.ne'
    · subst q
      rw [hR, a3.2 rfl]; ring

/-- (4): the point for w'_R -/
theorem point_two {de : ℝ} (hde : 0 < de) (R : ρ) (hx : m R 0 ≠ 0)
    (q1 : 0 < 1 + (de ^ 2 * m0 R + de * m R 1) - (de * m R 0) ^ 2) (q2 : 0 < 1 + (de ^ 2 * m0 R - de * m R 1) - (de * m R 2) ^ 2) {κ : ℝ} (κ1 : de ^ 2 * κ ≤ 1) :
    ∃ t, 1 < t ∧ t ≤ (2 + |de ^ 2 * m0 R + de * m R 1|) / (de * m R 0) ^ 2 ∧ BD de (t * m0 R + (t - 1) * κ) (fun x => t * m R x) := by
  have hc : de * m R 0 ≠ 0 := mul_ne_zero hde.ne' hx
  obtain ⟨t, t0, h1, h2, h3⟩ := exit (a := 1 - de ^ 2 * κ) (b := de ^ 2 * m0 R + de * m R 1 + de ^ 2 * κ) (t0 := 1) hc
    (fun t => 1 + (de ^ 2 * (t * m0 R + (t - 1) * κ) - de * (t * m R 1)) - (de * (t * m R 2)) ^ 2) (by fun_prop) (by linarith) (by
      show 0 < 1 + (de ^ 2 * (1 * m0 R + (1 - 1) * κ) - de * (1 * m R 1)) - (de * (1 * m R 2)) ^ 2
      have : 1 + (de ^ 2 * (1 * m0 R + (1 - 1) * κ) - de * (1 * m R 1)) - (de * (1 * m R 2)) ^ 2 = 1 + (de ^ 2 * m0 R - de * m R 1) - (de * m R 2) ^ 2 := by ring
      rw [this]; exact q2)
  have e1 : 1 + (de ^ 2 * (t * m0 R + (t - 1) * κ) + de * (t * m R 1)) - (de * (t * m R 0)) ^ 2 = 1 - de ^ 2 * κ + (de ^ 2 * m0 R + de * m R 1 + de ^ 2 * κ) * t - (de * m R 0 * t) ^ 2 := by ring
  refine ⟨t, t0, ?_, by rw [← e1] at h1; exact h1, h2, by rw [← e1] at h3; exact h3⟩
  have c2 : 0 < (de * m R 0) ^ 2 := by positivity
  rw [le_div_iff₀ c2]
  have t1 : 0 < t := by linarith
  apply le_of_mul_le_mul_right _ t1
  have a1 : (de ^ 2 * m0 R + de * m R 1) * t ≤ |de ^ 2 * m0 R + de * m R 1| * t := mul_le_mul_of_nonneg_right (le_abs_self _) t1.le
  have a2 : de ^ 2 * κ * (t - 1) ≤ 1 * (t - 1) := mul_le_mul_of_nonneg_right κ1 (by linarith)
  nlinarith

/-- THE NUMBERS de, et, K with all the inequalities of (4.1) to (4.3) -/
structure Num (C : I → Fin (r + 3) → ℝ) (m0 : ρ → ℝ) (m : ρ → Fin (r + 3) → ℝ) (de et K : ℝ) : Prop where
  hde : 0 < de
  het : 0 < et
  hK : 0 < K
  a1 : ∀ i, |de * C i 1| < 1
  a2 : ∀ R, Inner (P de et (m0 R) (m R))
  a3 : ∀ R R', R' ≠ R → 0 < val' C m0 m de K R' (m0 R) (m R)
  a4 : ∀ i, ∃ n0 n, BD de n0 n ∧ (∀ j, |et * n (u3 j)| < 1 / 2) ∧ (∀ j, 0 ≤ fm n0 n (C j) ∧ (fm n0 n (C j) = 0 ↔ j = i)) ∧ ∀ R, 0 < val' C m0 m de K R n0 n
  a5 : ∀ R, ∃ n0 n, BD de n0 n ∧ (∀ j, |et * n (u3 j)| < 1 / 2) ∧ (∀ j, 0 < fm n0 n (C j)) ∧ val' C m0 m de K R n0 n = 0 ∧ ∀ R', R' ≠ R → 0 < val' C m0 m de K R' n0 n

theorem sum_S_pos {de : ℝ} (hde : 0 < de) (R : ρ) (n0 : ℝ) (n : Fin (r + 3) → ℝ) (h : ∀ j, 0 ≤ fm n0 n (C j)) (j : I) (hj : j ∈ S C m0 m R) (hp : 0 < fm n0 n (C j)) :
    0 < ∑ i ∈ S C m0 m R, de ^ 2 * fm n0 n (C i) :=
  Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (h i)) ⟨j, hj, by positivity⟩

/-- (1) to (5) -/
theorem exists_num [Finite ρ] [Nonempty I] (hF : Flw C m0 m) : ∃ (de et : ℚ) (K : ℕ), Num C m0 m de et K := by
  obtain ⟨de, d0, d1, d2⟩ := choose_de C m0 m
  have d0' : (0 : ℝ) < de := by exact_mod_cast d0
  choose n0 n b1 b2 using fun i => point_one hF d0' i
  let B : ρ → ℝ := fun R => (2 + |(de : ℝ) ^ 2 * m0 R + de * m R 1|) / (de * m R 0) ^ 2
  -- K
  obtain ⟨K1, k1, k2⟩ := big (A := I × ρ) (fun p => 1 - n p.1 0 / m p.2 0) (fun p => ∑ i ∈ S C m0 m p.2, (de : ℝ) ^ 2 * fm (n0 p.1) (n p.1) (C i)) (by
    rintro ⟨i, R⟩
    obtain ⟨j, j1, j2⟩ := hF.F2 i R
    exact sum_S_pos d0' R _ _ (fun j => (b2 i j).1) j (mem_S.2 j2) (lt_of_le_of_ne (b2 i j).1 fun q => j1 ((b2 i j).2.1 q.symm)))
  obtain ⟨K2, k3, k4⟩ := big (A := {p : ρ × ρ // p.2 ≠ p.1}) (fun p => 1 - (B p.1.1 + 1) * |m p.1.1 0 / m p.1.2 0|) (fun p => ∑ i ∈ S C m0 m p.1.2, (de : ℝ) ^ 2 * fm (m0 p.1.1) (m p.1.1) (C i)) (by
    rintro ⟨⟨R, R'⟩, h⟩
    obtain ⟨j, j1, j2⟩ := hF.F3 R R' h
    exact sum_S_pos d0' R' _ _ (fun j => hF.nn R j) j (mem_S.2 j1) j2)
  let K : ℕ := max K1 K2
  have K0 : (1 : ℝ) ≤ K := by exact_mod_cast k1.trans (le_max_left _ _)
  -- the points for the second caps
  let c : ρ → ℝ := fun R => ((S C m0 m R).card : ℝ)
  have c1 : ∀ R, 1 ≤ c R := fun R => by
    obtain ⟨j, -, hj⟩ := hF.F2 (Classical.arbitrary I) R
    have : 0 < (S C m0 m R).card := Finset.card_pos.2 ⟨j, mem_S.2 hj⟩
    show (1 : ℝ) ≤ ((S C m0 m R).card : ℝ)
    exact_mod_cast this
  have d2' : (0 : ℝ) < (de : ℝ) ^ 2 := by positivity
  let κ : ρ → ℝ := fun R => 1 / (K * ((de : ℝ) ^ 2 * c R))
  have kc : ∀ R, 0 < K * ((de : ℝ) ^ 2 * c R) := fun R => mul_pos (by linarith) (mul_pos d2' (by linarith [c1 R]))
  have κ0 : ∀ R, 0 < κ R := fun R => one_div_pos.2 (kc R)
  have κe : ∀ R, K * ((de : ℝ) ^ 2 * c R) * κ R = 1 := fun R => mul_one_div_cancel (kc R).ne'
  have κ1 : ∀ R, (de : ℝ) ^ 2 * κ R ≤ 1 := fun R => by
    have h1 : (1 : ℝ) ≤ K * c R := by nlinarith [c1 R]
    have h2 : (de : ℝ) ^ 2 * κ R * (K * c R) = 1 := by rw [← κe R]; ring
    have h3 : 0 < (de : ℝ) ^ 2 * κ R := mul_pos d2' (κ0 R)
    nlinarith
  choose t t0 t1 t2 using fun R => point_two (m0 := m0) (m := m) d0' R (hF.hx R) (d2 R).1 (d2 R).2 (κ1 R)
  have key : ∀ R R', R' ≠ R → ∀ s, 1 ≤ s → s ≤ B R + 1 → ∀ u, 0 ≤ u → 0 < val' C m0 m de K R' (s * m0 R + u) (fun x => s * m R x) := by
    intro R R' h s s1 s2 u u0
    have h1 := k4 K (le_max_right _ _) ⟨(R, R'), h⟩
    simp only at h1
    have h2 : s * m R 0 / m R' 0 ≤ (B R + 1) * |m R 0 / m R' 0| := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul_of_nonneg_right s2 (abs_nonneg _))
    have h3 : ∑ i ∈ S C m0 m R', (de : ℝ) ^ 2 * fm (m0 R) (m R) (C i) ≤ ∑ i ∈ S C m0 m R', (de : ℝ) ^ 2 * fm (s * m0 R + u) (fun x => s * m R x) (C i) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ d2'.le
      have e : fm (s * m0 R + u) (fun x => s * m R x) (C i) = s * fm (m0 R) (m R) (C i) + u := by
        have := fm_comb s u (m0 R) 1 (m R) (fun _ => 0) (C i)
        simp only [mul_one, mul_zero, add_zero] at this
        rw [this]; simp [fm]
      rw [e]
      nlinarith [hF.nn R i]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ K)
    unfold val'
    linarith
  -- et
  obtain ⟨et, e0, e1, e2, e3⟩ := small (p := fun e => (∀ i j, |e * n i (u3 j)| < 1 / 2) ∧ (∀ R j, |e * (t R * m R (u3 j))| < 1 / 2) ∧ ∀ R j, |e * m R (u3 j)| < 1 / 2) (by
    have : ∀ x : ℝ, ∀ᶠ e in 𝓝 (0 : ℝ), |e * x| < 1 / 2 := fun x =>
      (ev_pos (f := fun e => 1 / 2 - |e * x|) (by fun_prop) (by simp)).mono fun _ q => by simpa using q
    exact (eventually_all.2 fun i => eventually_all.2 fun j => this _).and ((eventually_all.2 fun i => eventually_all.2 fun j => this _).and
      (eventually_all.2 fun i => eventually_all.2 fun j => this _)))
  refine ⟨de, et, K, d0', by exact_mod_cast e0, by linarith, d1, fun R => ⟨?_, ?_, fun j => ?_⟩, fun R R' h => ?_, fun i => ⟨n0 i, n i, b1 i, e1 i, b2 i, fun R => k2 K (le_max_left _ _) (i, R)⟩,
    fun R => ⟨t R * m0 R + (t R - 1) * κ R, fun x => t R * m R x, t2 R, e2 R, fun j => ?_, ?_, fun R' h => ?_⟩⟩
  · show ((de : ℝ) * m R 0) ^ 2 < 1 + ((de : ℝ) ^ 2 * m0 R + de * m R 1)
    linarith [(d2 R).1]
  · show ((de : ℝ) * m R 2) ^ 2 < 1 + ((de : ℝ) ^ 2 * m0 R - de * m R 1)
    linarith [(d2 R).2]
  · show 0 < 1 / 2 + (et : ℝ) * m R (u3 j) ∧ 1 / 2 + (et : ℝ) * m R (u3 j) < 1
    have := abs_lt.1 (e3 R j)
    constructor <;> linarith
  · have B0 : 0 ≤ B R := by positivity
    have := key R R' h 1 le_rfl (by linarith) 0 le_rfl
    simpa using this
  · have e : fm (t R * m0 R + (t R - 1) * κ R) (fun x => t R * m R x) (C j) = t R * fm (m0 R) (m R) (C j) + (t R - 1) * κ R := by
      have := fm_comb (t R) ((t R - 1) * κ R) (m0 R) 1 (m R) (fun _ => 0) (C j)
      simp only [mul_one, mul_zero, add_zero] at this
      rw [this]; simp [fm]
    rw [e]
    have a1 := mul_nonneg (by linarith [t0 R] : 0 ≤ t R) (hF.nn R j)
    have a2 := mul_pos (sub_pos.2 (t0 R)) (κ0 R)
    linarith
  · have e : ∀ j ∈ S C m0 m R, (de : ℝ) ^ 2 * fm (t R * m0 R + (t R - 1) * κ R) (fun x => t R * m R x) (C j) = (de : ℝ) ^ 2 * ((t R - 1) * κ R) := by
      intro j hj
      have := fm_comb (t R) ((t R - 1) * κ R) (m0 R) 1 (m R) (fun _ => 0) (C j)
      simp only [mul_one, mul_zero, add_zero] at this
      rw [this, mem_S.1 hj]; simp [fm]
    unfold val'
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_div_assoc, div_self (hF.hx R)]
    have := κe R
    simp only [c] at this
    linear_combination (t R - 1) * this
  · exact key R R' h (t R) (t0 R).le ((t1 R).trans (by linarith)) _ (mul_nonneg (sub_pos.2 (t0 R)).le (κ0 R).le)

/-! ## 4. The pins of the caps -/
theorem P_zero (de et : ℝ) : P de et 0 (0 : Fin (r + 3) → ℝ) = (![0, 1, 0, 1], fun _ => 1 / 2) := by
  simp [P]

theorem inner_zero (de et : ℝ) : Inner (P de et 0 (0 : Fin (r + 3) → ℝ)) := by
  rw [P_zero]
  refine ⟨?_, ?_, fun j => ?_⟩
  · show (0 : ℝ) ^ 2 < 1; norm_num
  · show (0 : ℝ) ^ 2 < 1; norm_num
  · show (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1; norm_num

theorem self' (hF : Flw C m0 m) {de K : ℝ} (R : ρ) : val' C m0 m de K R (m0 R) (m R) = 0 := by
  unfold val'
  rw [Finset.sum_eq_zero fun i hi => by rw [mem_S.1 hi, mul_zero], div_self (hF.hx R)]; ring

/-- D6 and D7 for the flower in coordinates -/
theorem caps_pins [Finite ρ] [Nonempty I] (hF : Flw C m0 m) {de et K : ℝ} (N : Num C m0 m de et K)
    (hA : ∀ c, AlgFF (Sum.elim (cap C de et) (cap' C m0 m de et K) c)) :
    ∃ p : Pins (Sum.elim (cap C de et) (cap' C m0 m de et K)), ∀ c a, ∃ q : ℚ, tag (p.ty c) (p.pin c a) = q := by
  have t0 := N.het.ne'
  have d0 := N.hde.ne'
  have d2 : 0 < de ^ 2 := by have := N.hde; positivity
  have hp : ∀ c, 0 < (Sum.elim (cap C de et) (cap' C m0 m de et K) c).1 2 ∧ 0 < (Sum.elim (cap C de et) (cap' C m0 m de et K) c).1 4 := by
    rintro (i | R)
    · exact cap_coef i (N.a1 i)
    · exact cap'_coef hF N.hK N.a1 R
  have bd : ∀ (n0 : ℝ) (n : Fin (r + 3) → ℝ), BD de n0 n → (∀ j, |et * n (u3 j)| < 1 / 2) → (P de et n0 n).1 0 ^ 2 ≤ (P de et n0 n).1 1 ∧ (P de et n0 n).1 2 ^ 2 ≤ (P de et n0 n).1 3 ∧
      ((P de et n0 n).1 1 = (P de et n0 n).1 0 ^ 2 ∨ (P de et n0 n).1 3 = (P de et n0 n).1 2 ^ 2) ∧ ∀ j, 0 < (P de et n0 n).2 j ∧ (P de et n0 n).2 j < 1 := by
    intro n0 n h1 h2
    refine ⟨sub_nonneg.1 h1.1, sub_nonneg.1 h1.2.1, h1.2.2.imp sub_eq_zero.1 sub_eq_zero.1, fun j => ?_⟩
    have := abs_lt.1 (h2 j)
    show 0 < 1 / 2 + et * n (u3 j) ∧ 1 / 2 + et * n (u3 j) < 1
    constructor <;> linarith
  refine exists_pins _ hp hA ?_ ?_
  · rintro (i | R)
    · obtain ⟨n0, n, b1, b2, b3, b4⟩ := N.a4 i
      obtain ⟨c1, c2, c3, c4⟩ := bd n0 n b1 b2
      refine ⟨P de et n0 n, c1, c2, c3, c4, ?_, ?_⟩
      · show ev _ (cap C de et i) = 0
        rw [ev_cap t0, (b3 i).2.2 rfl, mul_zero]
      · rintro (j | R) h
        · show 0 < ev _ (cap C de et j)
          rw [ev_cap t0]
          exact mul_pos d2 (lt_of_le_of_ne (b3 j).1 fun q => h (congrArg Sum.inl ((b3 j).2.1 q.symm)))
        · show 0 < ev _ (cap' C m0 m de et K R)
          rw [ev_cap' d0 t0]; exact b4 R
    · obtain ⟨n0, n, b1, b2, b3, b4, b5⟩ := N.a5 R
      obtain ⟨c1, c2, c3, c4⟩ := bd n0 n b1 b2
      refine ⟨P de et n0 n, c1, c2, c3, c4, ?_, ?_⟩
      · show ev _ (cap' C m0 m de et K R) = 0
        rw [ev_cap' d0 t0, b4]
      · rintro (j | R') h
        · show 0 < ev _ (cap C de et j)
          rw [ev_cap t0]; exact mul_pos d2 (b3 j)
        · show 0 < ev _ (cap' C m0 m de et K R')
          rw [ev_cap' d0 t0]; exact b5 R' fun q => h (congrArg Sum.inr q)
  · rintro (i | R)
    · refine ⟨_, _, _, fib_neg (hp (.inl i)).1 (hp (.inl i)).2 (inner_zero de et) ?_⟩
      show ev _ (cap C de et i) = 0
      rw [ev_cap t0]; simp [fm]
    · refine ⟨_, _, _, fib_neg (hp (.inr R)).1 (hp (.inr R)).2 (N.a2 R) ?_⟩
      show ev _ (cap' C m0 m de et K R) = 0
      rw [ev_cap' d0 t0, self' hF]

end

end PT4.Dim.Flo
