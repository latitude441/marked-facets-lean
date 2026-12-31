/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.ImplicitFunction
public import Library.TwoPolygonsJointAll.JumpCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A semialgebraic function is a root of finitely many polynomials with signs of the derivatives.
The graph of f is decided by the signs of finitely many polynomials. If at (y, f(y)) each of them is 0 for all t or not 0 at t = f(y), then no sign changes near t = f(y), so (y, t) is in the graph for t near f(y): a contradiction. For `cover`: among the derivatives of one polynomial c(y, .) that are not the zero polynomial and vanish at f(y) take the last one, Q; it has degree d >= 1, and its derivatives 1, .., d are not 0 at f(y). The indices are: c, the number of the derivative, d, and the signs. The coefficients of Q are polynomials in y with real algebraic coefficients, so explicit.

Notes on the statements. No cited theorem.

=== STATEMENTS
* roots_ex, cover : A semialgebraic function is a root of finitely many polynomials with signs of the derivatives.
-/

/-! # Marked facets exact: root cover

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Polynomial Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cx

open PT4.Fp PT4.Jc PT4.Jm PT4.Sa

open PT4.Jl (cf)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem same_near (p : ℝ[X]) {x : ℝ} (h : p ≠ 0 → p.eval x ≠ 0) : ∀ᶠ w in 𝓝 x, Same (p.eval x) (p.eval w) := by
  by_cases p0 : p = 0
  · subst p0; exact Eventually.of_forall fun w => ⟨by simp, by simp⟩
  rcases lt_or_gt_of_ne (h p0) with q | q
  · filter_upwards [p.continuous.continuousAt.eventually_lt_const q] with w hw
    exact ⟨iff_of_false q.ne hw.ne, iff_of_false q.not_gt hw.not_gt⟩
  · filter_upwards [p.continuous.continuousAt.eventually_const_lt q] with w hw
    exact ⟨iff_of_false q.ne' hw.ne', iff_of_true q hw⟩

theorem roots_ex {f : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) : ∃ D : Finset (MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ), ∀ y : Basic E H, ∃ c ∈ D, pt1 c y.1 ≠ 0 ∧ (pt1 c y.1).eval (f y) = 0 := by
  obtain ⟨-, f', ⟨T, hT, hP⟩, e⟩ := hf
  obtain ⟨C, hC⟩ := sa_det hT
  refine ⟨C, fun y => ?_⟩
  by_contra k; push Not at k
  have ev1 : ∀ᶠ w in 𝓝 (f y), ∀ c ∈ C, Same ((pt1 c y.1).eval (f y)) ((pt1 c y.1).eval w) := by
    rw [Filter.eventually_all_finset]; exact fun c hc => same_near _ (k c hc)
  obtain ⟨w, hw, ne⟩ := ((ev1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] f y, w ∈ ({f y}ᶜ : Set ℝ))).exists
  have h1 := (hP (Sum.elim y.1 fun _ => f y)).1 (e y).symm
  have h2 := hC _ (Sum.elim (Sum.elim y.1 fun _ => w) cf) (fun c hc => by rw [← pt1_eval, ← pt1_eval]; exact hw c hc) h1
  have h3 : w = f' y.1 := (hP (Sum.elim y.1 fun _ => w)).2 h2
  exact ne (h3.trans (e y))

/-! ## The coefficients -/
theorem coe_expl (c : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ) : ∀ m, Expl E H fun y => (pt1 c y.1).coeff m := by
  have ze : Expl E H fun _ => (0 : ℝ) := .con isAlgebraic_zero
  induction c using MvPolynomial.induction_on with
  | C a =>
    intro m
    have : ∀ y : s → ℝ, pt1 (MvPolynomial.C a) y = Polynomial.C (a : ℝ) := fun y => by
      simp [pt1, Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℚ ℝ (Polynomial ℝ)]
    simp only [this, coeff_C]
    split_ifs
    · exact .reg (Reg.const a)
    · exact ze
  | add p q hp hq =>
    intro m
    have : ∀ y : s → ℝ, pt1 (p + q) y = pt1 p y + pt1 q y := fun y => by simp [pt1]
    simp only [this, coeff_add]; exact (hp m).add (hq m)
  | mul_X p i hp =>
    intro m
    rcases i with (i | i) | i
    · have : ∀ y : s → ℝ, pt1 (p * MvPolynomial.X (.inl (.inl i))) y = pt1 p y * Polynomial.C (y i) := fun y => by simp [pt1]
      simp only [this, coeff_mul_C]; exact (hp m).mul (.reg (Reg.coord i))
    · have : ∀ y : s → ℝ, pt1 (p * MvPolynomial.X (.inl (.inr i))) y = pt1 p y * Polynomial.X := fun y => by simp [pt1]
      simp only [this]
      cases m with
      | zero => simpa using ze
      | succ m => simp only [coeff_mul_X]; exact hp m
    · have : ∀ y : s → ℝ, pt1 (p * MvPolynomial.X (.inr i)) y = pt1 p y * Polynomial.C (i : ℝ) := fun y => by simp [pt1, cf]
      simp only [this, coeff_mul_C]; exact (hp m).mul (.con (mem_algebraicClosure_iff.1 i.2))

theorem dv_expl {p : Basic E H → ℝ[X]} (h : ∀ m, Expl E H fun y => (p y).coeff m) : ∀ j m, Expl E H fun y => (dv (p y) j).coeff m := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro m
    simp only [← dv_succ, coeff_derivative]
    have := (ih (m + 1)).mul (.reg (Reg.const ((m : ℚ) + 1)))
    simpa using this

theorem dv_ne {Q : ℝ[X]} : ∀ k, k ≤ Q.natDegree → (dv Q k).natDegree = Q.natDegree - k := by
  intro k
  induction k with
  | zero => simp [dv]
  | succ k ih =>
    intro hk
    rw [← dv_succ, natDegree_eq_of_degree_eq_some (degree_derivative_eq _ (by rw [ih (by omega)]; omega)), ih (by omega)]; omega

theorem dv_ne0 {Q : ℝ[X]} (Q0 : Q ≠ 0) {k : ℕ} (hk : k ≤ Q.natDegree) : dv Q k ≠ 0 := by
  cases k with
  | zero => exact Q0
  | succ k =>
    rw [← dv_succ]
    intro h
    have := derivative_eq_zero.1 h
    rw [dv_ne k (by omega)] at this; omega

theorem dv_dv (P : ℝ[X]) (j k : ℕ) : dv (dv P j) k = dv P (k + j) := (Function.iterate_add_apply _ _ _ _).symm

/-- the last derivative that vanishes -/
theorem last_dv {p : ℝ[X]} (p0 : p ≠ 0) {x : ℝ} (h : p.eval x = 0) : ∃ j, j ≤ p.natDegree ∧ dv p j ≠ 0 ∧ (dv p j).eval x = 0 ∧ 1 ≤ (dv p j).natDegree ∧ (dv p j).natDegree ≤ p.natDegree ∧ ∀ k, 1 ≤ k → k ≤ (dv p j).natDegree → (dv (dv p j) k).eval x ≠ 0 := by
  classical
  let G : ℕ → Prop := fun j => dv p j ≠ 0 ∧ (dv p j).eval x = 0
  have g0 : G 0 := ⟨p0, h⟩
  let j := Nat.findGreatest G p.natDegree
  have hj : G j := Nat.findGreatest_spec (P := G) (Nat.zero_le _) g0
  have jd : j ≤ p.natDegree := Nat.findGreatest_le _
  have dg := dv_ne j jd
  refine ⟨j, jd, hj.1, hj.2, ?_, by omega, fun k k1 kd q => ?_⟩
  · by_contra q
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 (show (dv p j).natDegree = 0 by omega)
    have := hj.2
    rw [← hc, eval_C] at this
    exact hj.1 (by rw [← hc, this, C_0])
  · have a1 : G (k + j) := by
      refine ⟨?_, by rw [← dv_dv]; exact q⟩
      rw [← dv_dv]; exact dv_ne0 hj.1 kd
    have := Nat.le_findGreatest (P := G) (show k + j ≤ p.natDegree by omega) a1
    omega

theorem pl_self (Q : ℝ[X]) : pl (fun j => Q.coeff j) Q.natDegree = Q := Q.as_sum_range_C_mul_X_pow.symm

/-- **THE COVER** -/
theorem cover {f : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) : ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (e : ι → ℕ → ℝ) (a : ι → ℕ → Basic E H → ℝ), (∀ i, 1 ≤ d i) ∧ (∀ i k, e i k = 1 ∨ e i k = -1) ∧ (∀ i j, Expl E H (a i j)) ∧
    ∀ y, ∃ i, pe (fun j => a i j y) (d i) 0 (f y) = 0 ∧ f y ∈ Tm (pl (fun j => a i j y) (d i)) (e i) (d i) := by
  classical
  obtain ⟨D, hD⟩ := roots_ex hf
  let N : ℕ := ∑ c ∈ D, (MvPolynomial.map (algebraMap ℚ ℝ) c).totalDegree
  have dN : ∀ c ∈ D, ∀ y : s → ℝ, (pt1 c y).natDegree ≤ N := fun c hc y => (pt1_deg c y).trans (Finset.single_le_sum (f := fun c => (MvPolynomial.map (algebraMap ℚ ℝ) c).totalDegree) (fun _ _ => Nat.zero_le _) hc)
  refine ⟨D × Fin (N + 1) × Fin (N + 1) × (Fin (N + 2) → Bool), inferInstance, fun i => i.2.2.1 + 1, fun i k => if h : k < N + 2 then (if i.2.2.2 ⟨k, h⟩ then 1 else -1) else 1, fun i m y => (dv (pt1 i.1.1 y.1) i.2.1).coeff m,
    fun i => Nat.le_add_left 1 _, fun i k => by dsimp only; split_ifs <;> simp, fun i m => dv_expl (coe_expl i.1.1) _ m, fun y => ?_⟩
  obtain ⟨c, hc, p0, h⟩ := hD y
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := last_dv p0 h
  have dn := dN c hc y.1
  set Q := dv (pt1 c y.1) j
  let sg : Fin (N + 2) → Bool := fun k => decide (0 < (dv Q k).eval (f y))
  have dd : Q.natDegree - 1 + 1 = Q.natDegree := by omega
  refine ⟨⟨⟨c, hc⟩, ⟨j, by omega⟩, ⟨Q.natDegree - 1, by omega⟩, sg⟩, ?_, ?_⟩
  · show pe (fun m => Q.coeff m) (Q.natDegree - 1 + 1) 0 (f y) = 0
    rw [dd, ← pl_dv, pl_self]; exact j3
  · show f y ∈ Tm (pl (fun m => Q.coeff m) (Q.natDegree - 1 + 1)) _ (Q.natDegree - 1 + 1)
    rw [dd, pl_self]
    intro k k1 kd
    have kN : k < N + 2 := by omega
    have ne := j6 k k1 kd
    simp only [kN, dite_true, sg]
    by_cases q : 0 < (dv Q k).eval (f y)
    · simp [q]
    · have : (dv Q k).eval (f y) < 0 := lt_of_le_of_ne (not_lt.1 q) ne
      simp [q, this]

end PT4.Cx
