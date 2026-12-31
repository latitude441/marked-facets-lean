/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The averaged absolute value on one cone (Lemma 3.1, (M2), convexity, domains of linearity).
The weights are >= 0 and have the sum 1, because each factor has the sum 1 over the two signs. E eps_b a_b = lam_b, so E X = lam and abs(E X) <= E abs(X). For the upper bound use abs(X) <= abs(lam) + sum x_b abs(eps_b a_b - lam_b) and E abs(Y) <= sqrt(E Y^2), with E (eps_b a_b - lam_b)^2 = a_b^2 - lam_b^2. A mean of functions abs(linear) is convex. Equality in abs(p + q) <= abs(p) + abs(q) holds exactly if p q >= 0; a sum of terms >= 0 with positive weights is 0 exactly if each term is 0.

Notes on the statements. c is lam(x_R), the part of the marked face; it has no random sign. The product weights stand for independent signs. For a_b = 0 the quotient lam_b/a_b is 0 in Lean; this sign does not matter. No measure theory.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `M lam a c x` = E abs(c + sum eps_b a_b x_b), a finite sum over the sign lists e with the weights `pr` = prod (1 + sg(e_b) lam_b/a_b)/2.
* `mean`: E eps_b a_b = lam_b.
* `M_ge`, `M_le`: abs(lam x) <= M <= abs(lam x) + sum x_b sqrt(a_b^2 - lam_b^2) for x >= 0.
* `Ex`: the mean over all sign lists: a finite sum
* `X`: the random linear form X(c, x) = c + sum_b e_b a_b x_b; c is the value of lam at the part in the marked cell
* `Adm`: `a` is admissible for `lam`
* `fl`: change the sign of the place `b`
* `indep`: INDEPENDENCE: a quantity that does not see the sign at `b` is not correlated with this sign
* `dev`: the mean distance of `sg (e b) * a b` from its mean is at most the standard deviation
* `pr_pos`: THE POSSIBLE SIGN LISTS: a sign list has positive probability exactly if it is right at the sure places
-/

/-! # Cut lemma: mean absolute value

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset

set_option linter.unusedSectionVars false

namespace PT4.Ca

variable {B : Type} [Fintype B] [DecidableEq B]

/-- the sign of a truth value: `true` is +1, `false` is -1 -/
def sg (t : Bool) : ℝ := if t then 1 else -1

/-- the probability of the sign list `e`: the signs are independent, and P(e b = +1) = (a b + lam b)/(2 a b) (1/2 for a b = 0) -/
noncomputable def pr (lam a : B → ℝ) (e : B → Bool) : ℝ := ∏ b, (1 + sg (e b) * (lam b / a b)) / 2

/-- the mean over all sign lists: a finite sum -/
noncomputable def Ex (lam a : B → ℝ) (f : (B → Bool) → ℝ) : ℝ := ∑ e, pr lam a e * f e

/-- the random linear form X(c, x) = c + sum_b e_b a_b x_b; c is the value of lam at the part in the marked cell -/
def X (a : B → ℝ) (e : B → Bool) (c : ℝ) (x : B → ℝ) : ℝ := c + ∑ b, sg (e b) * a b * x b

/-- the averaged absolute value M(c, x) = E abs(X(c, x)) -/
noncomputable def M (lam a : B → ℝ) (c : ℝ) (x : B → ℝ) : ℝ := Ex lam a fun e => |X a e c x|

/-- `a` is admissible for `lam` -/
def Adm (lam a : B → ℝ) : Prop := ∀ b, |lam b| ≤ a b

/-- change the sign of the place `b` -/
def fl (b : B) (e : B → Bool) : B → Bool := Function.update e b (!e b)

theorem sg_not (t : Bool) : sg (!t) = -sg t := by cases t <;> simp [sg]

theorem sg_sq (t : Bool) : sg t * sg t = 1 := by cases t <;> simp [sg]

theorem fl_same (b : B) (e : B → Bool) : fl b e b = !e b := by simp [fl]

theorem fl_ne {b b' : B} (h : b' ≠ b) (e : B → Bool) : fl b e b' = e b' := by simp [fl, h]

theorem fl_fl (b : B) (e : B → Bool) : fl b (fl b e) = e := by
  funext b'
  by_cases h : b' = b
  · subst h; rw [fl_same, fl_same, Bool.not_not]
  · rw [fl_ne h, fl_ne h]

theorem sum_fl (b : B) (f : (B → Bool) → ℝ) : ∑ e, f (fl b e) = ∑ e, f e :=
  Equiv.sum_comp ⟨fl b, fl b, fl_fl b, fl_fl b⟩ f

section

variable {lam a : B → ℝ}

theorem Adm.nn (h : Adm lam a) (b : B) : 0 ≤ a b := (abs_nonneg _).trans (h b)

theorem rho (h : Adm lam a) (b : B) : |lam b / a b| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (h.nn b)]; exact div_le_one_of_le₀ (h b) (h.nn b)

theorem rho_mul (h : Adm lam a) (b : B) : a b * (lam b / a b) = lam b := by
  by_cases q : a b = 0
  · have := h b; rw [q] at this ⊢; rw [abs_nonpos_iff.1 this]; simp
  · field_simp

theorem fac_nn (h : Adm lam a) (b : B) (t : Bool) : 0 ≤ (1 + sg t * (lam b / a b)) / 2 := by
  have := abs_le.1 (rho h b)
  cases t <;> simp only [sg] <;> norm_num <;> linarith

theorem pr_nn (h : Adm lam a) (e : B → Bool) : 0 ≤ pr lam a e := Finset.prod_nonneg fun b _ => fac_nn h b _

theorem pr_sum (lam a : B → ℝ) : ∑ e, pr lam a e = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : B => (Finset.univ : Finset Bool)) fun b t => (1 + sg t * (lam b / a b)) / 2).symm
  rw [Fintype.piFinset_univ] at h
  refine h.trans (Finset.prod_eq_one fun b _ => ?_)
  rw [Fintype.sum_bool]; simp only [sg]; norm_num; ring

theorem ex_add (f g : (B → Bool) → ℝ) : Ex lam a (fun e => f e + g e) = Ex lam a f + Ex lam a g := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

theorem ex_mul (t : ℝ) (f : (B → Bool) → ℝ) : Ex lam a (fun e => t * f e) = t * Ex lam a f := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring

theorem ex_sum {ι : Type} (I : Finset ι) (f : ι → (B → Bool) → ℝ) : Ex lam a (fun e => ∑ i ∈ I, f i e) = ∑ i ∈ I, Ex lam a (f i) := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_comm

theorem ex_const (t : ℝ) : Ex lam a (fun _ => t) = t := by
  simp only [Ex, ← Finset.sum_mul, pr_sum, one_mul]

theorem ex_mono (h : Adm lam a) {f g : (B → Bool) → ℝ} (H : ∀ e, 0 < pr lam a e → f e ≤ g e) : Ex lam a f ≤ Ex lam a g :=
  Finset.sum_le_sum fun e _ => by
    rcases (pr_nn h e).eq_or_lt with q | q
    · rw [← q, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (H e q) q.le

theorem ex_abs (h : Adm lam a) (f : (B → Bool) → ℝ) : |Ex lam a f| ≤ Ex lam a fun e => |f e| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => by rw [abs_mul, abs_of_nonneg (pr_nn h e)])

/-- INDEPENDENCE: a quantity that does not see the sign at `b` is not correlated with this sign -/
theorem indep (lam a : B → ℝ) (b : B) (φ : (B → Bool) → ℝ) (H : ∀ e, φ (fl b e) = φ e) : Ex lam a (fun e => φ e * (sg (e b) - lam b / a b)) = 0 := by
  have h1 : ∀ e, pr lam a e = (1 + sg (e b) * (lam b / a b)) / 2 * ∏ b' ∈ univ.erase b, (1 + sg (e b') * (lam b' / a b')) / 2 := fun e => (Finset.mul_prod_erase univ _ (mem_univ b)).symm
  have h2 : ∀ e : B → Bool, ∏ b' ∈ univ.erase b, (1 + sg (fl b e b') * (lam b' / a b')) / 2 = ∏ b' ∈ univ.erase b, (1 + sg (e b') * (lam b' / a b')) / 2 := fun e =>
    Finset.prod_congr rfl fun b' hb' => by rw [fl_ne (Finset.ne_of_mem_erase hb')]
  have h3 : ∀ e, pr lam a (fl b e) * (φ (fl b e) * (sg (fl b e b) - lam b / a b)) = -(pr lam a e * (φ e * (sg (e b) - lam b / a b))) := fun e => by
    rw [h1, h1 e, h2, H, fl_same, sg_not]
    have := sg_sq (e b)
    linear_combination (φ e * (∏ b' ∈ univ.erase b, (1 + sg (e b') * (lam b' / a b')) / 2) * (lam b / a b)) * this
  have h4 := sum_fl b fun e => pr lam a e * (φ e * (sg (e b) - lam b / a b))
  simp only [h3, Finset.sum_neg_distrib] at h4
  show ∑ e, _ = _
  linarith

/-- the mean of `sg (e b) * a b` is `lam b` -/
theorem mean (h : Adm lam a) (b : B) : Ex lam a (fun e => sg (e b) * a b) = lam b := by
  have := indep lam a b (fun _ => 1) fun _ => rfl
  have q : Ex lam a (fun e => sg (e b) * a b) = Ex lam a (fun e => a b * (1 * (sg (e b) - lam b / a b)) + lam b) :=
    congrArg _ (funext fun e => by have := rho_mul h b; linear_combination this)
  rw [q, ex_add, ex_mul, this, ex_const]; ring

/-- the mean distance of `sg (e b) * a b` from its mean is at most the standard deviation -/
theorem dev (h : Adm lam a) (b : B) : Ex lam a (fun e => |sg (e b) * a b - lam b|) ≤ Real.sqrt (a b ^ 2 - lam b ^ 2) := by
  have r := abs_le.1 (rho h b)
  have a0 := h.nn b
  have rm := rho_mul h b
  have key : ∀ e : B → Bool, |sg (e b) * a b - lam b| = a b * (1 - (lam b / a b) ^ 2) + (-lam b) * (1 * (sg (e b) - lam b / a b)) := fun e => by
    have : sg (e b) * a b - lam b = a b * (sg (e b) - lam b / a b) := by linear_combination rm
    rw [this, abs_mul, abs_of_nonneg a0]
    have : |sg (e b) - lam b / a b| = 1 - sg (e b) * (lam b / a b) := by
      cases e b
      · simp only [sg]; norm_num; rw [abs_of_nonpos (by linarith)]; ring
      · simp only [sg]; norm_num; linarith [r.2]
    rw [this]; linear_combination (lam b / a b - sg (e b)) * rm
  simp only [key]
  rw [ex_add, ex_const, ex_mul, indep lam a b (fun _ => 1) fun _ => rfl, mul_zero, add_zero]
  apply Real.le_sqrt_of_sq_le
  have h1 : a b ^ 2 - lam b ^ 2 = a b ^ 2 * (1 - (lam b / a b) ^ 2) := by rw [mul_sub, ← mul_pow, rm, mul_one]
  have h2 : (lam b / a b) ^ 2 ≤ 1 := by nlinarith [r.1, r.2]
  rw [h1, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (lam b / a b)]) (sq_nonneg _)

theorem ex_X (h : Adm lam a) (c : ℝ) (x : B → ℝ) : Ex lam a (fun e => X a e c x) = c + ∑ b, lam b * x b := by
  have q : (fun e => X a e c x) = fun e : B → Bool => c + ∑ b, x b * (sg (e b) * a b) := funext fun e => by
    simp only [X]; congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  rw [q, ex_add, ex_const, ex_sum]
  congr 1; exact Finset.sum_congr rfl fun b _ => by rw [ex_mul, mean h, mul_comm]

/-- (M2), lower bound -/
theorem M_ge (h : Adm lam a) (c : ℝ) (x : B → ℝ) : |c + ∑ b, lam b * x b| ≤ M lam a c x := by
  rw [← ex_X h]; exact ex_abs h _

/-- (M2), upper bound -/
theorem M_le (h : Adm lam a) (c : ℝ) {x : B → ℝ} (x0 : ∀ b, 0 ≤ x b) : M lam a c x ≤ |c + ∑ b, lam b * x b| + ∑ b, x b * Real.sqrt (a b ^ 2 - lam b ^ 2) := by
  have h1 : M lam a c x ≤ Ex lam a fun e => |c + ∑ b, lam b * x b| + ∑ b, x b * |sg (e b) * a b - lam b| := ex_mono h fun e _ => by
    have : X a e c x = (c + ∑ b, lam b * x b) + ∑ b, x b * (sg (e b) * a b - lam b) := by
      simp only [X, mul_sub, Finset.sum_sub_distrib]
      have : ∀ b, sg (e b) * a b * x b = x b * (sg (e b) * a b) := fun b => by ring
      have q : ∀ b, lam b * x b = x b * lam b := fun b => by ring
      simp only [this, q]; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)) _)
    rw [abs_mul, abs_of_nonneg (x0 b)]
  refine h1.trans ?_
  rw [ex_add, ex_const, ex_sum]
  exact add_le_add_right (Finset.sum_le_sum fun b _ => by rw [ex_mul]; exact mul_le_mul_of_nonneg_left (dev h b) (x0 b)) _

/-- THE POSSIBLE SIGN LISTS: a sign list has positive probability exactly if it is right at the sure places -/
theorem pr_pos (h : Adm lam a) (e : B → Bool) : 0 < pr lam a e ↔ ∀ b, a b ≠ 0 → (lam b = a b → e b = true) ∧ (lam b = -a b → e b = false) := by
  rw [(pr_nn h e).lt_iff_ne, ne_comm, pr, Finset.prod_ne_zero_iff]
  refine forall_congr' fun b => ⟨fun H q => ?_, fun H _ => ?_⟩
  · have H := H (mem_univ b)
    refine ⟨fun r => ?_, fun r => ?_⟩
    · cases k : e b
      · exact absurd (by rw [k, r, div_self q]; simp [sg]) H
      · rfl
    · cases k : e b
      · rfl
      · exact absurd (by rw [k, r, neg_div, div_self q]; simp [sg]) H
  · by_cases q : a b = 0
    · rw [q, div_zero, mul_zero]; norm_num
    · obtain ⟨h1, h2⟩ := H q
      intro z
      have z : sg (e b) * lam b = -a b := by
        have : 1 + sg (e b) * (lam b / a b) = 0 := by linarith
        field_simp at this; linarith
      cases k : e b
      · rw [k] at z; have := h1 (by simp only [sg] at z; norm_num at z; linarith); rw [k] at this; exact absurd this (by decide)
      · rw [k] at z; have := h2 (by simp only [sg] at z; norm_num at z; linarith); rw [k] at this; exact absurd this (by decide)

end

end PT4.Ca
