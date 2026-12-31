/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.FloDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let c have positive coefficients al, be at X and Z.
(1) `near_pin`. Let y be a point of the boundary of KK_r with s in (0,1)^r, c(y) = 0 and c'(y) > 0 for the other c'. If y is of type 1 or 2 there is nothing to do. If X = x^2 and Z = z^2, let ph(x,z,s) = c at the fibre point; ph is convex, ph = 0 at y, and ph < 0 at some p1. So ph < 0 on the segment from y to p1, y excluded, and the point (x, x^2, z, z^2 - ph/be, s) over a place of the segment near y is of type 1, c is 0 there and c' > 0.
(2) `near_open`. The point `up c x z s` = (x, x^2, z, z^2 - ph/be, s) depends continuously on (x,z,s), so all conditions hold for (x,z,s) in a small cube.
(3) `pins_one`. In this cube take rational numbers: x = t_0, .., t_(3+r), all different, one z, one s, a step ep: the points (t_0,z,s), (t_1,z,s), (t_2,z,s), (t_3,z+ep,s), (t_(4+j),z,s+ep e_j). If g is 0 at the d = 4 + r points, subtract the multiple of c that removes Z: g' = A + b x + c x^2 + (terms in z, s). Three different x give b = c = 0 and the value 0 at (z,s); the steps give the coefficients 0 at z and at each s_j. So g' = 0. Type 2: exchange the factors (`sw`).
(4) `exists_pins`. The numbers t of all pins are chosen rational and different (Hall, `PT4.Lock.inj_choice`); they are the tags: x for type 1, z for type 2.

5. A POINT OF ONE TYPE. If the exit point y has X = x^2 and Z = z^2, let ph be c on the fibre points. ph is convex, ph(y) = 0, and ph < 0 at some place (below an inner point where c = 0). So ph < 0 on the segment from y to that place, without y. Near y this gives a point of type 1 with c = 0 and c' > 0.
6. PINS. In a small cube: (t_0,z,s), (t_1,z,s), (t_2,z,s), (t_3,z+ep,s), (t_(4+j),z,s+ep e_j), all numbers rational, Z from c = 0. If g is 0 at them, subtract the multiple of c that removes Z. Three different x remove x and x^2; the steps remove z and each s_j; then the constant is 0. Type 2: exchange the factors.

Notes on the statements. No cited theorem.

=== STATEMENTS
* exists_pins : Let LA be a finite list of caps of FF r with algebraic coefficients that are > 0 at X and Z. Suppose that for each cap c there is a boundary point y with X = x^2 or Z = z^2, X >= x^2, Z >= z^2, 0 < s_j < 1, at which c is 0 and the other caps are > 0, and that c is negative at some point (x,x^2,z,z^2;s). Then LA has pins, and all their tags are rational.
* ev_red : a value at a point `up`, after the coefficient at Z is removed
* rank_pts : (3): the d points and their common kernel
-/

/-! # Facet all dim: flo pin

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Dim.Flo

open Module Filter Topology

variable {r : ℕ}

/-! ## 1. Continuity -/
theorem ev_cont (w : FF r) : Continuous fun y : Pt r => ev y w := by
  simp only [ev_apply]
  fun_prop

theorem vec4_cont {A : Type} [TopologicalSpace A] {a b c d : A → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun t => (![a t, b t, c t, d t] : Fin 4 → ℝ) :=
  continuous_pi fun i => by fin_cases i <;> simpa

/-- the value at a fibre point -/
noncomputable def fib (w : FF r) (x z : ℝ) (s : Fin r → ℝ) : ℝ := w.1 0 + x * w.1 1 + x ^ 2 * w.1 2 + z * w.1 3 + z ^ 2 * w.1 4 + ∑ j, s j * w.2 j

/-- the point of type 1 over (x,z,s) on the hyperplane of w -/
noncomputable def up (w : FF r) (p : ℝ × ℝ × (Fin r → ℝ)) : Pt r := (![p.1, p.1 ^ 2, p.2.1, p.2.1 ^ 2 - fib w p.1 p.2.1 p.2.2 / w.1 4], p.2.2)

theorem ev_up {w : FF r} (hw : 0 < w.1 4) (p : ℝ × ℝ × (Fin r → ℝ)) : ev (up w p) w = 0 := by
  rw [ev_apply]
  simp only [up, fib, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem up_cont (w : FF r) : Continuous (up w) := by
  have h : Continuous fun p : ℝ × ℝ × (Fin r → ℝ) => fib w p.1 p.2.1 p.2.2 := by unfold fib; fun_prop
  exact (vec4_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (by fun_prop)

theorem up_self {w : FF r} (hw : 0 < w.1 4) {y : Pt r} (h1 : y.1 1 = y.1 0 ^ 2) (h : ev y w = 0) : up w (y.1 0, y.1 2, y.2) = y := by
  rw [ev_apply, h1] at h
  refine Prod.ext (funext fun i => ?_) rfl
  have e : y.1 2 ^ 2 - fib w (y.1 0) (y.1 2) y.2 / w.1 4 = y.1 3 := by
    unfold fib
    field_simp
    linarith
  fin_cases i
  · rfl
  · exact h1.symm
  · rfl
  · exact e

/-! ## 2. A point of type 1 or 2 -/
theorem fib_seg (w : FF r) (x z x' z' : ℝ) (s s' : Fin r → ℝ) (t : ℝ) : fib w (x + t * (x' - x)) (z + t * (z' - z)) (s + t • (s' - s)) =
    (1 - t) * fib w x z s + t * fib w x' z' s' - t * (1 - t) * (w.1 2 * (x' - x) ^ 2 + w.1 4 * (z' - z) ^ 2) := by
  have e : ∑ j, (s + t • (s' - s)) j * w.2 j = (1 - t) * ∑ j, s j * w.2 j + t * ∑ j, s' j * w.2 j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  unfold fib
  rw [e]
  ring

/-- (1) -/
theorem near_pin {C : Type} [Finite C] (LA : C → FF r) (c : C) (h2 : 0 < (LA c).1 2) (h4 : 0 < (LA c).1 4) (y : Pt r) (k1 : y.1 0 ^ 2 ≤ y.1 1) (k2 : y.1 2 ^ 2 ≤ y.1 3)
    (kb : y.1 1 = y.1 0 ^ 2 ∨ y.1 3 = y.1 2 ^ 2) (ks : ∀ j, 0 < y.2 j ∧ y.2 j < 1) (z : ev y (LA c) = 0) (p : ∀ c', c' ≠ c → 0 < ev y (LA c'))
    (x1 z1 : ℝ) (s1 : Fin r → ℝ) (hn : fib (LA c) x1 z1 s1 < 0) : ∃ b y', Pin b y' ∧ ev y' (LA c) = 0 ∧ ∀ c', c' ≠ c → 0 < ev y' (LA c') := by
  rcases k2.lt_or_eq with q2 | q2
  · rcases k1.lt_or_eq with q1 | q1
    · rcases kb with e | e
      · exact absurd e q1.ne'
      · exact absurd e q2.ne'
    · exact ⟨true, y, ⟨fun _ => ⟨q1.symm, q2⟩, fun h => (Bool.noConfusion h), ks⟩, z, p⟩
  rcases k1.lt_or_eq with q1 | q1
  · exact ⟨false, y, ⟨fun h => (Bool.noConfusion h), fun _ => ⟨q2.symm, q1⟩, ks⟩, z, p⟩
  have f0 : fib (LA c) (y.1 0) (y.1 2) y.2 = 0 := by rw [ev_apply, ← q1, ← q2] at z; exact z
  let P : ℝ → ℝ × ℝ × (Fin r → ℝ) := fun t => (y.1 0 + t * (x1 - y.1 0), y.1 2 + t * (z1 - y.1 2), y.2 + t • (s1 - y.2))
  have cP : Continuous P := by fun_prop
  have cY : Continuous fun t => up (LA c) (P t) := (up_cont _).comp cP
  have e0 : up (LA c) (P 0) = y := by
    have : P 0 = (y.1 0, y.1 2, y.2) := by simp [P]
    rw [this]; exact up_self h4 q1.symm z
  have neg : ∀ t, 0 < t → t < 1 → fib (LA c) (P t).1 (P t).2.1 (P t).2.2 < 0 := by
    intro t t0 t1
    simp only [P]
    rw [fib_seg, f0]
    have a1 := mul_pos t0 (neg_pos.2 hn)
    have a2 : 0 ≤ t * (1 - t) * ((LA c).1 2 * (x1 - y.1 0) ^ 2 + (LA c).1 4 * (z1 - y.1 2) ^ 2) :=
      mul_nonneg (mul_nonneg t0.le (by linarith)) (add_nonneg (mul_nonneg h2.le (sq_nonneg _)) (mul_nonneg h4.le (sq_nonneg _)))
    linarith
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c', c' ≠ c → 0 < ev (up (LA c) (P t)) (LA c') := by
    rw [eventually_all]
    intro c'
    by_cases h : c' = c
    · exact Eventually.of_forall fun _ q => absurd h q
    · refine (((ev_cont (LA c')).comp cY).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (?_ : (0 : ℝ) < _))).mono fun t q _ => q
      show 0 < ev (up (LA c) (P 0)) (LA c')
      rw [e0]; exact p c' h
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < (P t).2.2 j ∧ (P t).2.2 j < 1 := by
    rw [eventually_all]
    intro j
    have cj : Continuous fun t => (P t).2.2 j := by fun_prop
    refine (cj.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (?_ : (P 0).2.2 j ∈ Set.Ioo (0 : ℝ) 1))).mono fun t q => q
    have : (P 0).2.2 j = y.2 j := by simp [P]
    rw [this]; exact ks j
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds one_pos
  obtain ⟨t, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (((ev1.and ev2).and ev3).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  refine ⟨true, up (LA c) (P t), ⟨fun _ => ⟨rfl, ?_⟩, fun h => (Bool.noConfusion h), a2⟩, ev_up h4 _, a1⟩
  show (P t).2.1 ^ 2 < (P t).2.1 ^ 2 - fib (LA c) (P t).1 (P t).2.1 (P t).2.2 / (LA c).1 4
  have := div_neg_of_neg_of_pos (neg t a4 a3) h4
  linarith

/-- (2) -/
theorem near_open {C : Type} [Finite C] (LA : C → FF r) (c : C) (h4 : 0 < (LA c).1 4) (y : Pt r) (hy : Pin true y) (z : ev y (LA c) = 0)
    (p : ∀ c', c' ≠ c → 0 < ev y (LA c')) : ∃ η : ℝ, 0 < η ∧ ∀ x z' s, |x - y.1 0| < η → |z' - y.1 2| < η → (∀ j, |s j - y.2 j| < η) →
      Pin true (up (LA c) (x, z', s)) ∧ ∀ c', c' ≠ c → 0 < ev (up (LA c) (x, z', s)) (LA c') := by
  obtain ⟨b1, -, b3⟩ := hy
  obtain ⟨b1, b2⟩ := b1 rfl
  have e0 := up_self h4 b1 z
  have cU := up_cont (LA c)
  have ev1 : ∀ᶠ q in 𝓝 ((y.1 0, y.1 2, y.2) : ℝ × ℝ × (Fin r → ℝ)), ∀ c', c' ≠ c → 0 < ev (up (LA c) q) (LA c') := by
    rw [eventually_all]
    intro c'
    by_cases h : c' = c
    · exact Eventually.of_forall fun _ q => absurd h q
    · refine (((ev_cont (LA c')).comp cU).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (?_ : (0 : ℝ) < _))).mono fun t q _ => q
      show 0 < ev (up (LA c) (y.1 0, y.1 2, y.2)) (LA c')
      rw [e0]; exact p c' h
  have ev2 : ∀ᶠ q in 𝓝 ((y.1 0, y.1 2, y.2) : ℝ × ℝ × (Fin r → ℝ)), ∀ j, 0 < q.2.2 j ∧ q.2.2 j < 1 := by
    rw [eventually_all]
    intro j
    have cj : Continuous fun q : ℝ × ℝ × (Fin r → ℝ) => q.2.2 j := by fun_prop
    exact (cj.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (show ((y.1 0, y.1 2, y.2) : ℝ × ℝ × (Fin r → ℝ)).2.2 j ∈ Set.Ioo (0 : ℝ) 1 from b3 j))).mono fun t q => q
  have ev3 : ∀ᶠ q in 𝓝 ((y.1 0, y.1 2, y.2) : ℝ × ℝ × (Fin r → ℝ)), 0 < (up (LA c) q).1 3 - q.2.1 ^ 2 := by
    have cj : Continuous fun q : ℝ × ℝ × (Fin r → ℝ) => (up (LA c) q).1 3 - q.2.1 ^ 2 :=
      ((continuous_apply (3 : Fin 4)).comp (continuous_fst.comp cU)).sub (by fun_prop)
    refine (cj.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (?_ : (0 : ℝ) < _))).mono fun t q => q
    show 0 < (up (LA c) (y.1 0, y.1 2, y.2)).1 3 - y.1 2 ^ 2
    rw [e0]; linarith
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 ((ev1.and ev2).and ev3)
  refine ⟨η, hη, fun x z' s c1 c2 c3 => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := H (y := (x, z', s)) (by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by rwa [Real.dist_eq]) (max_lt (by rwa [Real.dist_eq]) ((dist_pi_lt_iff hη).2 fun j => by rw [Real.dist_eq]; exact c3 j)))
  exact ⟨⟨fun _ => ⟨rfl, sub_pos.1 a3⟩, fun h => (Bool.noConfusion h), a2⟩, a1⟩

/-! ## 3. The rank -/
/-- a value at a point `up`, after the coefficient at Z is removed -/
theorem ev_red {w : FF r} (hw : 0 < w.1 4) (g : FF r) (p : ℝ × ℝ × (Fin r → ℝ)) : ev (up w p) g = (g.1 0 - g.1 4 / w.1 4 * w.1 0) + p.1 * (g.1 1 - g.1 4 / w.1 4 * w.1 1) +
    p.1 ^ 2 * (g.1 2 - g.1 4 / w.1 4 * w.1 2) + p.2.1 * (g.1 3 - g.1 4 / w.1 4 * w.1 3) + ∑ j, p.2.2 j * (g.2 j - g.1 4 / w.1 4 * w.2 j) := by
  have e : ev (up w p) g = ev (up w p) (g - (g.1 4 / w.1 4) • w) := by rw [map_sub, map_smul, ev_up hw, smul_zero, sub_zero]
  have e4 : g.1 4 - g.1 4 / w.1 4 * w.1 4 = 0 := by field_simp; ring
  rw [e, ev_apply]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [e4]
  simp [up]

/-- (3): the d points and their common kernel -/
theorem rank_pts {w : FF r} (hw : 0 < w.1 4) (t : Fin 4 ⊕ Fin r → ℝ) (ht : Function.Injective t) (z ε : ℝ) (s : Fin r → ℝ) (hε : ε ≠ 0) (g : FF r)
    (h : ∀ a, ev (up w (t a, z + (if a = .inl 3 then ε else 0), fun j => s j + if a = .inr j then ε else 0)) g = 0) : ∃ k : ℝ, g = k • w := by
  set k := g.1 4 / w.1 4 with hk
  set A := (g.1 0 - k * w.1 0) + z * (g.1 3 - k * w.1 3) + ∑ j, s j * (g.2 j - k * w.2 j) with hA
  have m : ∀ i : Fin 4, i ≠ 3 → A + t (.inl i) * (g.1 1 - k * w.1 1) + t (.inl i) ^ 2 * (g.1 2 - k * w.1 2) = 0 := by
    intro i hi
    have h1 := h (.inl i)
    rw [ev_red hw] at h1
    simp only [Sum.inl.injEq, hi, ite_false, reduceCtorEq, add_zero] at h1
    rw [hA]; linarith
  have n01 : t (.inl 0) - t (.inl 1) ≠ 0 := sub_ne_zero.2 fun e => by have := ht e; simp at this
  have n02 : t (.inl 0) - t (.inl 2) ≠ 0 := sub_ne_zero.2 fun e => by have := ht e; simp at this
  have n12 : t (.inl 1) - t (.inl 2) ≠ 0 := sub_ne_zero.2 fun e => by have := ht e; simp at this
  have m0 := m 0 (by decide)
  have m1 := m 1 (by decide)
  have m2 := m 2 (by decide)
  have u1 : (g.1 1 - k * w.1 1) + (t (.inl 0) + t (.inl 1)) * (g.1 2 - k * w.1 2) = 0 := mul_left_cancel₀ n01 (by linear_combination m0 - m1)
  have u2 : (g.1 1 - k * w.1 1) + (t (.inl 0) + t (.inl 2)) * (g.1 2 - k * w.1 2) = 0 := mul_left_cancel₀ n02 (by linear_combination m0 - m2)
  have g2 : g.1 2 - k * w.1 2 = 0 := mul_left_cancel₀ n12 (by linear_combination u1 - u2)
  have g1 : g.1 1 - k * w.1 1 = 0 := by rw [g2] at u1; linarith
  have A0 : A = 0 := by rw [g1, g2] at m0; linarith
  have g3 : g.1 3 - k * w.1 3 = 0 := by
    have h1 := h (.inl 3)
    rw [ev_red hw] at h1
    simp only [ite_true, reduceCtorEq, ite_false, add_zero] at h1
    rw [← hk, g1, g2] at h1
    exact mul_left_cancel₀ hε (by linear_combination h1 - A0 + hA)
  have gs : ∀ j, g.2 j - k * w.2 j = 0 := by
    intro j
    have h1 := h (.inr j)
    rw [ev_red hw] at h1
    simp only [Sum.inr.injEq, reduceCtorEq, ite_false, add_zero] at h1
    rw [← hk, g1, g2, g3] at h1
    have e : ∑ i, (s i + if j = i then ε else 0) * (g.2 i - k * w.2 i) = ∑ i, s i * (g.2 i - k * w.2 i) + ε * (g.2 j - k * w.2 j) := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e] at h1
    rw [g3] at hA
    exact mul_left_cancel₀ hε (by linear_combination h1 - A0 + hA)
  have g0 : g.1 0 - k * w.1 0 = 0 := by
    rw [A0, g3] at hA
    simp only [gs, mul_zero, Finset.sum_const_zero, add_zero] at hA
    exact hA.symm
  have g4 : g.1 4 - k * w.1 4 = 0 := by rw [hk]; field_simp; ring
  refine ⟨k, Prod.ext (funext fun i => ?_) (funext fun j => sub_eq_zero.1 (gs j))⟩
  show g.1 i = k * w.1 i
  apply sub_eq_zero.1
  fin_cases i <;> assumption

/-! ## 4. The exchange of the factors -/
/-- the exchange of (x,X) and (z,Z), on the caps -/
def sw (w : FF r) : FF r := (![w.1 0, w.1 3, w.1 4, w.1 1, w.1 2], w.2)

/-- the exchange of (x,X) and (z,Z), on the points -/
def sp (y : Pt r) : Pt r := (![y.1 2, y.1 3, y.1 0, y.1 1], y.2)

theorem ev_sw (y : Pt r) (w : FF r) : ev (sp y) (sw w) = ev y w := by
  rw [ev_apply, ev_apply]
  simp only [sw, sp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem sw_sw (w : FF r) : sw (sw w) = w := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

theorem sp_sp (y : Pt r) : sp (sp y) = y := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

theorem pin_sp {y : Pt r} (h : Pin false y) : Pin true (sp y) := ⟨fun _ => h.2.1 rfl, fun q => Bool.noConfusion q, h.2.2⟩

theorem pin_sp' {y : Pt r} (h : Pin true y) : Pin false (sp y) := ⟨fun q => Bool.noConfusion q, fun _ => h.1 rfl, h.2.2⟩

theorem sw_smul (k : ℝ) (w : FF r) : sw (k • w) = k • sw w := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

theorem alg_sw {w : FF r} (h : AlgFF w) : AlgFF (sw w) := ⟨fun m => by fin_cases m <;> exact h.1 _, h.2⟩

theorem alg_sp {y : Pt r} (h : AlgPt y) : AlgPt (sp y) := ⟨fun m => by fin_cases m <;> exact h.1 _, h.2⟩

/-! ## 5. The pins -/
theorem sum_alg {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ a, IsAlgebraic ℚ (f a)) : IsAlgebraic ℚ (∑ a, f a) :=
  mem_algebraicClosure_iff.1 (sum_mem fun a _ => mem_algebraicClosure_iff.2 (h a))

theorem ratA (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := mem_algebraicClosure_iff.1 (Lock.rat_alg q)

theorem alg_up {w : FF r} (hw : AlgFF w) {p : ℝ × ℝ × (Fin r → ℝ)} (h1 : IsAlgebraic ℚ p.1) (h2 : IsAlgebraic ℚ p.2.1) (h3 : ∀ j, IsAlgebraic ℚ (p.2.2 j)) :
    AlgPt (up w p) := by
  refine ⟨fun m => ?_, h3⟩
  have f : IsAlgebraic ℚ (fib w p.1 p.2.1 p.2.2) :=
    ((((((hw.1 0).add (h1.mul (hw.1 1))).add ((h1.pow 2).mul (hw.1 2))).add (h2.mul (hw.1 3))).add ((h2.pow 2).mul (hw.1 4))).add (sum_alg fun j => (h3 j).mul (hw.2 j)))
  fin_cases m
  · exact h1
  · exact h1.pow 2
  · exact h2
  · show IsAlgebraic ℚ (p.2.1 ^ 2 - fib w p.1 p.2.1 p.2.2 / w.1 4)
    rw [div_eq_mul_inv]
    exact (h2.pow 2).sub (f.mul (hw.1 4).inv)

/-- the pins of one cap with prescribed tags -/
def Good {C : Type} (LA : C → FF r) (c : C) (b : Bool) (t : Fin 4 ⊕ Fin r → ℝ) (pin : Fin 4 ⊕ Fin r → Pt r) : Prop :=
  (∀ a, Pin b (pin a) ∧ ev (pin a) (LA c) = 0 ∧ (∀ c', c' ≠ c → 0 < ev (pin a) (LA c')) ∧ AlgPt (pin a) ∧ tag b (pin a) = t a) ∧
    ∀ g : FF r, (∀ a, ev (pin a) g = 0) → ∃ k : ℝ, g = k • LA c

/-- (3), type 1 -/
theorem pins_one {C : Type} [Finite C] (LA : C → FF r) (c : C) (h4 : 0 < (LA c).1 4) (hA : AlgFF (LA c)) (y : Pt r) (hy : Pin true y) (z : ev y (LA c) = 0)
    (p : ∀ c', c' ≠ c → 0 < ev y (LA c')) : ∃ x0 η : ℝ, 0 < η ∧ ∀ t : Fin 4 ⊕ Fin r → ℚ, Function.Injective t → (∀ a, |(t a : ℝ) - x0| < η) →
      ∃ pin, Good LA c true (fun a => t a) pin := by
  obtain ⟨η, hη, H⟩ := near_open LA c h4 y hy z p
  refine ⟨y.1 0, η, hη, fun t ht hx => ?_⟩
  have near : ∀ x : ℝ, ∃ q : ℚ, |(q : ℝ) - x| < η / 2 := fun x => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < x + η / 2 by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  obtain ⟨z', hz'⟩ := near (y.1 2)
  choose s' hs' using fun j => near (y.2 j)
  obtain ⟨ε, ε0, ε1⟩ := exists_rat_btwn (show (0 : ℝ) < η / 2 by linarith)
  have add : ∀ (u v : ℝ) (P : Prop) [Decidable P], |u - v| < η / 2 → |u + (if P then (ε : ℝ) else 0) - v| < η := by
    intro u v P _ q
    rw [abs_lt] at q ⊢
    split_ifs <;> constructor <;> linarith [q.1, q.2]
  have e : ∀ (P : Prop) [Decidable P], (if P then (ε : ℝ) else 0) = ((if P then ε else 0 : ℚ) : ℝ) := fun P _ => by split_ifs <;> simp
  refine ⟨fun a => up (LA c) (t a, z' + (if a = .inl 3 then (ε : ℝ) else 0), fun j => s' j + if a = .inr j then (ε : ℝ) else 0), fun a => ?_,
    rank_pts h4 (fun a => (t a : ℝ)) (fun a b q => ht (Rat.cast_injective (α := ℝ) q)) z' ε (fun j => s' j) ε0.ne'⟩
  obtain ⟨a1, a2⟩ := H (t a) (z' + (if a = .inl 3 then (ε : ℝ) else 0)) (fun j => s' j + if a = .inr j then (ε : ℝ) else 0) (hx a) (add _ _ _ hz') fun j => add _ _ _ (hs' j)
  refine ⟨a1, ev_up h4 _, a2, alg_up hA (ratA _) ?_ fun j => ?_, rfl⟩
  · show IsAlgebraic ℚ ((z' : ℝ) + (if a = .inl 3 then (ε : ℝ) else 0))
    rw [e]; exact (ratA _).add (ratA _)
  · show IsAlgebraic ℚ ((s' j : ℝ) + if a = .inr j then (ε : ℝ) else 0)
    rw [e]; exact (ratA _).add (ratA _)

/-- (3), both types -/
theorem pins_any {C : Type} [Finite C] (LA : C → FF r) (c : C) (h2 : 0 < (LA c).1 2) (h4 : 0 < (LA c).1 4) (hA : AlgFF (LA c)) (b : Bool) (y : Pt r) (hy : Pin b y)
    (z : ev y (LA c) = 0) (p : ∀ c', c' ≠ c → 0 < ev y (LA c')) : ∃ x0 η : ℝ, 0 < η ∧ ∀ t : Fin 4 ⊕ Fin r → ℚ, Function.Injective t → (∀ a, |(t a : ℝ) - x0| < η) →
      ∃ pin, Good LA c b (fun a => t a) pin := by
  cases b with
  | true => exact pins_one LA c h4 hA y hy z p
  | false =>
    obtain ⟨x0, η, hη, H⟩ := pins_one (fun c => sw (LA c)) c h2 (alg_sw hA) (sp y) (pin_sp hy) (by rw [ev_sw]; exact z) fun c' h => by rw [ev_sw]; exact p c' h
    refine ⟨x0, η, hη, fun t ht hx => ?_⟩
    obtain ⟨pin, g1, g2⟩ := H t ht hx
    have es : ∀ a g, ev (sp (pin a)) g = ev (pin a) (sw g) := fun a g => by rw [← ev_sw (sp (pin a)) g, sp_sp]
    refine ⟨fun a => sp (pin a), fun a => ?_, fun g hg => ?_⟩
    · obtain ⟨q1, q2, q3, q4, q5⟩ := g1 a
      exact ⟨pin_sp' q1, by rw [es]; exact q2, fun c' h => by rw [es]; exact q3 c' h, alg_sp q4, q5⟩
    · obtain ⟨k, hk⟩ := g2 (sw g) fun a => by rw [← es]; exact hg a
      exact ⟨k, by rw [← sw_sw g, hk, sw_smul, sw_sw]⟩

/-- (4.4): THE PINS. For each cap c a point y_c of the boundary with c = 0 and c' > 0, and a fibre point with c < 0, are given. -/
theorem exists_pins {C : Type} [Finite C] (LA : C → FF r) (hp : ∀ c, 0 < (LA c).1 2 ∧ 0 < (LA c).1 4) (hA : ∀ c, AlgFF (LA c))
    (hy : ∀ c, ∃ y : Pt r, y.1 0 ^ 2 ≤ y.1 1 ∧ y.1 2 ^ 2 ≤ y.1 3 ∧ (y.1 1 = y.1 0 ^ 2 ∨ y.1 3 = y.1 2 ^ 2) ∧ (∀ j, 0 < y.2 j ∧ y.2 j < 1) ∧ ev y (LA c) = 0 ∧
      ∀ c', c' ≠ c → 0 < ev y (LA c')) (hn : ∀ c, ∃ x z s, fib (LA c) x z s < 0) :
    ∃ p : Pins LA, ∀ c a, ∃ q : ℚ, tag (p.ty c) (p.pin c a) = q := by
  have key : ∀ c, ∃ (b : Bool) (x0 η : ℝ), 0 < η ∧ ∀ t : Fin 4 ⊕ Fin r → ℚ, Function.Injective t → (∀ a, |(t a : ℝ) - x0| < η) → ∃ pin, Good LA c b (fun a => t a) pin := by
    intro c
    obtain ⟨y, k1, k2, kb, ks, z, p⟩ := hy c
    obtain ⟨x1, z1, s1, n⟩ := hn c
    obtain ⟨b, y', a1, a2, a3⟩ := near_pin LA c (hp c).1 (hp c).2 y k1 k2 kb ks z p x1 z1 s1 n
    exact ⟨b, pins_any LA c (hp c).1 (hp c).2 (hA c) b y' a1 a2 a3⟩
  choose b x0 η hη H using key
  obtain ⟨t, t1, t2⟩ := Lock.inj_choice (I := C × (Fin 4 ⊕ Fin r)) (fun p => {q : ℚ | |(q : ℝ) - x0 p.1| < η p.1} \ ((∅ : Finset ℚ) : Set ℚ)) fun p => Lock.rat_infinite (hη p.1) ∅
  choose pin g1 g2 using fun c => H c (fun a => t (c, a)) (fun a a' e => (Prod.mk.inj (t1 e)).2) fun a => (t2 (c, a)).1
  refine ⟨⟨b, pin, fun c a => (g1 c a).1, fun c a => (g1 c a).2.1, fun c a => (g1 c a).2.2.1, fun c a => (g1 c a).2.2.2.1, g2, fun p q e => ?_⟩, fun c a => ⟨t (c, a), (g1 c a).2.2.2.2⟩⟩
  simp only [(g1 _ _).2.2.2.2] at e
  exact t1 (by exact_mod_cast e)

end PT4.Dim.Flo
