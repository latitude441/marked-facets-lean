/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.MeanAbsoluteValue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The fixed arrangement and the bend at one wall (Lemma 3.1, (M3), (M4), (M5) for one pair of cones).
X_e(x) = c + sum (+-) y_b with y_b = a_b x_b, and the set of the lists with positive weight is read from the classes. A covariance is at most the product of the standard deviations, and that of a sign is at most 1. In case 1 each X_e(w) is not 0, so M has the derivative E(sgn X(w) X(u)); a ray that is not in the wall is independent of sgn X(w). In case 2 M is 0 on the wall and the bend is a mean of absolute values.

Notes on the statements. One-sided derivatives are the derivatives of the linear forms on the two sides. `bend_two` keeps the stronger bound abs(bend lam) for one wall.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `Pat tau lam a`: the choice of a for the classes pos, neg, zero (sure) and any (unsure).
* `Pat.ok`: a sign list has positive weight exactly if it has the sure signs.
* `cov_abs`: abs(Cov(P, eps_b a_b)) <= sqrt(a_b^2 - lam_b^2) for a sign P.
* `Cl`: the class of an unmarked ray: sure with lam > 0, sure with lam < 0, sure with lam = 0, unsure
* `Ok`: the sign lists that the classes allow
* `sn`: the sign as a real number
* `T`: t = E sgn X(w)
* `Lv`: the value of the linear form lam
* `cov_zero`: a ray that is not in the wall is not correlated with the sign of X(w)
* `slope`: the derivative of M at a generic point, in formula: E(sgn X(w) X(u)) = t lam(u) + sum u_b Cov_b
-/

/-! # Cut lemma: wall bend

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Topology

set_option linter.unusedSectionVars false

namespace PT4.Ca

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## The classes of the rays and the fixed arrangement -/
/-- the class of an unmarked ray: sure with lam > 0, sure with lam < 0, sure with lam = 0, unsure -/
inductive Cl | pos | neg | zero | any

/-- the numbers `lam`, `a` have the classes `τ`: a = abs(lam) at the sure rays, a > abs(lam) at the unsure rays -/
def Pat (τ : B → Cl) (lam a : B → ℝ) : Prop := ∀ b, match τ b with
  | .pos => 0 < lam b ∧ a b = lam b
  | .neg => lam b < 0 ∧ a b = -lam b
  | .zero => lam b = 0 ∧ a b = 0
  | .any => |lam b| < a b

/-- the sign lists that the classes allow -/
def Ok (τ : B → Cl) (e : B → Bool) : Prop := ∀ b, (τ b = .pos → e b = true) ∧ (τ b = .neg → e b = false)

variable {lam a : B → ℝ} {τ : B → Cl}

theorem Pat.adm (h : Pat τ lam a) : Adm lam a := fun b => by
  have := h b
  cases q : τ b <;> rw [q] at this <;> dsimp only at this
  · rw [abs_of_pos this.1, this.2]
  · rw [abs_of_neg this.1, this.2]
  · rw [this.1, this.2, abs_zero]
  · exact this.le

theorem Pat.ok (h : Pat τ lam a) (e : B → Bool) : 0 < pr lam a e ↔ Ok τ e := by
  rw [pr_pos h.adm]
  refine forall_congr' fun b => ?_
  have := h b
  cases q : τ b <;> rw [q] at this <;> dsimp only at this
  · obtain ⟨p, r⟩ := this
    have a0 : a b ≠ 0 := by rw [r]; exact p.ne'
    exact ⟨fun H => ⟨fun _ => (H a0).1 r.symm, fun k => (nomatch k)⟩, fun H _ => ⟨fun _ => H.1 rfl, fun k => by linarith⟩⟩
  · obtain ⟨p, r⟩ := this
    have a0 : a b ≠ 0 := by rw [r]; exact (neg_pos.2 p).ne'
    exact ⟨fun H => ⟨fun k => (nomatch k), fun _ => (H a0).2 (by linarith)⟩, fun H _ => ⟨fun k => by linarith, fun _ => H.2 rfl⟩⟩
  · exact ⟨fun _ => ⟨fun k => (nomatch k), fun k => (nomatch k)⟩, fun _ q => absurd this.2 q⟩
  · have := abs_lt.1 this
    exact ⟨fun _ => ⟨fun k => (nomatch k), fun k => (nomatch k)⟩, fun _ _ => ⟨fun k => by linarith, fun k => by linarith⟩⟩

/-! ## The bend at a wall -/
/-- the sign as a real number -/
noncomputable def sn (t : ℝ) : ℝ := ((SignType.sign t : SignType) : ℝ)

theorem sn_abs (t : ℝ) : |sn t| ≤ 1 := by
  unfold sn; rcases lt_trichotomy t 0 with h | h | h <;> simp [h]

/-- t = E sgn X(w) -/
noncomputable def T (lam a : B → ℝ) (c : ℝ) (w : B → ℝ) : ℝ := Ex lam a fun e => sn (X a e c w)

/-- Cov(sgn X(w), e_b a_b); the mean of e_b a_b is lam_b -/
noncomputable def Cov (lam a : B → ℝ) (c : ℝ) (w : B → ℝ) (b : B) : ℝ := Ex lam a fun e => sn (X a e c w) * (sg (e b) * a b - lam b)

/-- the value of the linear form lam -/
def Lv (lam : B → ℝ) (c : ℝ) (x : B → ℝ) : ℝ := c + ∑ b, lam b * x b

theorem T_abs (h : Adm lam a) (c : ℝ) (w : B → ℝ) : |T lam a c w| ≤ 1 := by
  refine (ex_abs h _).trans ((ex_mono h (g := fun _ => 1) fun e _ => sn_abs _).trans_eq (ex_const 1))

theorem cov_abs (h : Adm lam a) (c : ℝ) (w : B → ℝ) (b : B) : |Cov lam a c w b| ≤ Real.sqrt (a b ^ 2 - lam b ^ 2) := by
  refine (ex_abs h _).trans ((ex_mono h fun e _ => ?_).trans (dev h b))
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (sn_abs _)

/-- a ray that is not in the wall is not correlated with the sign of X(w) -/
theorem cov_zero (h : Adm lam a) {c : ℝ} {w : B → ℝ} {b : B} (w0 : w b = 0) : Cov lam a c w b = 0 := by
  have H : ∀ e, X a (fl b e) c w = X a e c w := fun e => by
    simp only [X]; congr 1; refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases q : b' = b
    · subst q; rw [w0, mul_zero, mul_zero]
    · rw [fl_ne q]
  have := indep lam a b (fun e => sn (X a e c w)) fun e => by rw [H]
  have q : (fun e : B → Bool => sn (X a e c w) * (sg (e b) * a b - lam b)) = fun e => a b * (sn (X a e c w) * (sg (e b) - lam b / a b)) := funext fun e => by
    linear_combination (sn (X a e c w)) * rho_mul h b
  rw [Cov, q, ex_mul, this, mul_zero]

/-- the derivative of M at a generic point, in formula: E(sgn X(w) X(u)) = t lam(u) + sum u_b Cov_b -/
theorem slope (h : Adm lam a) (c : ℝ) (w : B → ℝ) (cu : ℝ) (u : B → ℝ) :
    Ex lam a (fun e => sn (X a e c w) * X a e cu u) = T lam a c w * Lv lam cu u + ∑ b, u b * Cov lam a c w b := by
  have : (fun e : B → Bool => sn (X a e c w) * X a e cu u) = fun e => Lv lam cu u * sn (X a e c w) + ∑ b, u b * (sn (X a e c w) * (sg (e b) * a b - lam b)) := funext fun e => by
    have q : X a e cu u = Lv lam cu u + ∑ b, u b * (sg (e b) * a b - lam b) := by
      simp only [X, Lv, add_assoc, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun b _ => by ring
    rw [q, mul_add, Finset.mul_sum, mul_comm]; congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  rw [this, ex_add, ex_mul, ex_sum, mul_comm]; congr 1; exact Finset.sum_congr rfl fun b _ => by rw [ex_mul]; rfl

end PT4.Ca
