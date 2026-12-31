/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.RefinedFan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The function M on the refined fan.
On the piece with the signs Theta the form of M is sum pr(e) sg(Theta_e) xi_e. `b3`: abs(xi) - sg(Theta) xi >= 0, and it is > 0 for some e if the point is not in the piece. `b4`: let z0 be the sum of the common rays. If no possible X_e is 0 at z0, the signs on both sides are sgn X_e(z0), and the bend is E(sgn X(z0) X(u' - sum E_b v_b)) = t bend(lam) - sum E_b Cov. If some possible X_e is 0 at z0, it is 0 on the wall, so all rays of the wall have the class zero; then all forms are 0 on the wall and M has a bend >= 0. `b5`: all forms have the value lam(x) at x, so all have one sign, and E xi_e = lam.

Notes on the statements. See notes (6) and (7) in `Library/CutLemma/Definitions.lean`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `mabs`: (M1).
* `b3`: positive bend inside an old cell.
* `b4`: (M4) at a piece of an old wall.
* `b5`: (M5).
* `okv`: the possible sign list with the same form
* `kh_ok`: a chamber is known from the possible sign lists
* `mK`: the linear form of M on the piece (A, Θ)
* `Dat.xb`: a possible form at a vector with the coordinates b
* `Dat.mabs`: (M1) M = E abs(X) on the piece
* `Dat.b3`: (M3) the bend inside an old cell
* `Dat.b5`: (M5)
* `Dat.b4`: (M4) the bend at a piece of an old wall; `z0` is an inner point of the piece, H its span
-/

/-! # Cut lemma: mean on the fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {p : S → Finset W → EV n} {lam a : S → W → ℝ} {τ : W → Cl}

export PT4.Jl (cls_prod)

theorem Dat.prF (D : Dat F v C c p lam a τ) (e : W → Bool) : (fun y => pr (lam y) (a y) e) ∈ F := by
  refine PT4.Jl.cls_prod D.hF _ _ fun w _ => ?_
  have h2 : (fun _ : S => (1 / 2 : ℝ)) ∈ F := D.hF.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 2))
  have h : (fun y => lam y w / a y w) ∈ F := by
    by_cases q : τ w = .zero
    · have : (fun y => lam y w / a y w) = fun _ => 0 := funext fun y => by have := D.pat y w; rw [q] at this; dsimp only at this; rw [this.1, zero_div]
      rw [this]; exact cls_zero D.hF
    · simp only [div_eq_mul_inv]
      refine D.hF.mul _ (D.lF w) _ (D.hF.inv _ (D.aF w) fun y => ?_)
      have := D.pat y w
      cases r : τ w <;> rw [r] at this <;> dsimp only at this
      · rw [this.2]; exact this.1.ne'
      · rw [this.2]; exact (neg_pos.2 this.1).ne'
      · exact absurd r q
      · exact ((abs_nonneg _).trans_lt this).ne'
  have : (fun y => (1 + sg (e w) * (lam y w / a y w)) / 2) = fun y => (1 + sg (e w) * (lam y w / a y w)) * (1 / 2) := funext fun y => by ring
  rw [this]
  exact D.hF.mul _ (D.hF.add _ (cls_one D.hF) _ (D.hF.mul _ (D.hF.con _ (co_alg .any _)) _ h)) _ h2

/-- the possible sign list with the same form -/
def okv (τ : W → Cl) (e : W → Bool) : W → Bool := fun w => match τ w with
  | .pos => true
  | .neg => false
  | _ => e w

theorem okv_ok (τ : W → Cl) (e : W → Bool) : Ok τ (okv τ e) := fun w => ⟨fun h => by simp [okv, h], fun h => by simp [okv, h]⟩

theorem okv_yh (τ : W → Cl) (e : W → Bool) : yh τ (okv τ e) = yh τ e := funext fun w => by
  unfold yh okv; cases τ w <;> rfl

/-- a chamber is known from the possible sign lists -/
theorem kh_ok {A : Finset W} {Θ : (W → Bool) → Bool} {d r : W → ℝ} (hd : Wt τ A Θ d) (r0 : ∀ w, 0 ≤ r w) (rA : ∀ w, r w ≠ 0 → w ∈ A) (h : ∀ e, Ok τ e → 0 ≤ sg (Θ e) * (yh τ e ⬝ᵥ r)) : Kh τ A Θ r := by
  refine ⟨r0, rA, fun e => ?_⟩
  have h1 := h _ (okv_ok τ e)
  rw [okv_yh] at h1
  by_cases q : ∀ w ∈ A, co (τ w) (e w) = 0
  · have : yh τ e ⬝ᵥ r = 0 := Finset.sum_eq_zero fun w _ => by
      by_cases k : r w = 0
      · rw [k, mul_zero]
      · show co (τ w) (e w) * r w = 0; rw [q w (rA w k), zero_mul]
    rw [this, mul_zero]
  · have d1 := (hd.2.2 e).resolve_left q
    have d2 := (hd.2.2 (okv τ e)).resolve_left fun q' => q fun w hw => (congrFun (okv_yh τ e) w).symm.trans (q' w hw)
    rw [okv_yh] at d2
    cases h2 : Θ e <;> cases h3 : Θ (okv τ e) <;> rw [h2] at d1 <;> rw [h3] at d2 h1
    · exact h1
    · simp [sg] at d1 d2; linarith
    · simp [sg] at d1 d2; linarith
    · exact h1

/-- the linear form of M on the piece (A, Θ) -/
noncomputable def mK (lam a : S → W → ℝ) (ξ : Finset W → S → (W → Bool) → EV n) (A : Finset W) (Θ : (W → Bool) → Bool) (y : S) : EV n := ∑ e, (pr (lam y) (a y) e * sg (Θ e)) • ξ A y e

theorem mK_dot (ξ : Finset W → S → (W → Bool) → EV n) (A : Finset W) (Θ : (W → Bool) → Bool) (y : S) (z : EV n) : mK lam a ξ A Θ y ⬝ᵥ z = Ex (lam y) (a y) fun e => sg (Θ e) * (ξ A y e ⬝ᵥ z) := by
  unfold mK Ex; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun e _ => by rw [smul_dotProduct, smul_eq_mul, mul_assoc]

theorem sg_abs {t : Bool} {u : ℝ} (h : 0 ≤ sg t * u) : sg t * u = |u| := by
  rw [← abs_of_nonneg h, abs_mul]; cases t <;> simp [sg]

theorem sg_le (t : Bool) (u : ℝ) : sg t * u ≤ |u| := by
  cases t <;> simp only [sg] <;> norm_num
  · exact neg_le_abs u
  · exact le_abs_self u

variable {ξ : Finset W → S → (W → Bool) → EV n} (X : ∀ A ∈ C, ∀ y e, ∀ w ∈ A, ξ A y e ⬝ᵥ v y w = co (τ w) (e w) * kap τ a y w)

include X

/-- a possible form at a vector with the coordinates b -/
theorem Dat.xb (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {e : W → Bool} (he : Ok τ e) {b : W → ℝ} (bA : ∀ w, b w ≠ 0 → w ∈ A) : ξ A y e ⬝ᵥ ∑ w, b w • v y w = PT4.Ca.X (a y) e 0 b := by
  unfold PT4.Ca.X
  rw [dotProduct_sum, zero_add]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases k : b w = 0
  · rw [k, zero_mul, mul_zero]
  · rw [X A hA y e w (bA w k), D.ck y w he, mul_comm]

theorem Dat.lb (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {b : W → ℝ} (bA : ∀ w, b w ≠ 0 → w ∈ A) : p y A ⬝ᵥ ∑ w, b w • v y w = Lv (lam y) 0 b := by
  unfold Lv
  rw [dotProduct_sum, zero_add]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases k : b w = 0
  · rw [k, zero_mul, mul_zero]
  · rw [D.V y A hA w (bA w k), mul_comm]

theorem Dat.xT (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {Θ : (W → Bool) → Bool} {r : W → ℝ} (h : Kh τ A Θ r) (e : W → Bool) : ξ A y e ⬝ᵥ TT v τ a y r = yh τ e ⬝ᵥ r := D.dotT (κ := yh τ e) (X A hA y e) h.2.1

/-- (M1) M = E abs(X) on the piece -/
theorem Dat.mabs (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {Θ : (W → Bool) → Bool} {r : W → ℝ} (h : Kh τ A Θ r) : mK lam a ξ A Θ y ⬝ᵥ TT v τ a y r = Ex (lam y) (a y) fun e => |ξ A y e ⬝ᵥ TT v τ a y r| := by
  rw [mK_dot]; congr 1; funext e
  exact sg_abs (by rw [D.xT X y hA h]; exact h.2.2 e)

theorem ex_ok (D : Dat F v C c p lam a τ) (y : S) {f g : (W → Bool) → ℝ} (h : ∀ e, Ok τ e → f e = g e) : Ex (lam y) (a y) f = Ex (lam y) (a y) g :=
  le_antisymm (ex_mono (D.pat y).adm fun e q => (h e (((D.pat y).ok e).1 q)).le) (ex_mono (D.pat y).adm fun e q => (h e (((D.pat y).ok e).1 q)).ge)

/-- (M3) the bend inside an old cell -/
theorem Dat.b3 (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {Θ Θ' : (W → Bool) → Bool} {d r : W → ℝ} (hd : Wt τ A Θ d) (h : Kh τ A Θ' r) (no : ¬ Kh τ A Θ r) :
    0 < (mK lam a ξ A Θ' y - mK lam a ξ A Θ y) ⬝ᵥ TT v τ a y r := by
  have ad := (D.pat y).adm
  rw [sub_dotProduct, D.mabs X y hA h, mK_dot]
  have e1 : (Ex (lam y) (a y) fun e => |ξ A y e ⬝ᵥ TT v τ a y r|) - Ex (lam y) (a y) (fun e => sg (Θ e) * (ξ A y e ⬝ᵥ TT v τ a y r)) = ∑ e, pr (lam y) (a y) e * (|ξ A y e ⬝ᵥ TT v τ a y r| - sg (Θ e) * (ξ A y e ⬝ᵥ TT v τ a y r)) := by
    simp only [Ex, mul_sub, Finset.sum_sub_distrib]
  rw [e1]
  have nn : ∀ e ∈ (univ : Finset (W → Bool)), 0 ≤ pr (lam y) (a y) e * (|ξ A y e ⬝ᵥ TT v τ a y r| - sg (Θ e) * (ξ A y e ⬝ᵥ TT v τ a y r)) := fun e _ => mul_nonneg (pr_nn ad e) (sub_nonneg.2 (sg_le _ _))
  refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun q => no (kh_ok hd h.1 h.2.1 fun e he => ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 q.symm e (mem_univ e)
  have h2 := (mul_eq_zero.1 h1).resolve_left (((D.pat y).ok e).2 he).ne'
  rw [← D.xT X y hA h e, ← sub_eq_zero.1 h2]; exact abs_nonneg _

/-- (M5) -/
theorem Dat.b5 (D : Dat F v C c p lam a τ) (y : S) {A : Finset W} (hA : A ∈ C) {Θ : (W → Bool) → Bool} {b r : W → ℝ} (bA : ∀ w, b w ≠ 0 → w ∈ A ∧ τ w ≠ .any) (h : Kh τ A Θ r) (e : ∑ w, b w • v y w = TT v τ a y r) :
    (0 < p y A ⬝ᵥ ∑ w, b w • v y w → mK lam a ξ A Θ y = p y A) ∧ (p y A ⬝ᵥ ∑ w, b w • v y w < 0 → mK lam a ξ A Θ y = -p y A) := by
  have ad := (D.pat y).adm
  have h1 : ∀ e', Ok τ e' → ξ A y e' ⬝ᵥ TT v τ a y r = p y A ⬝ᵥ ∑ w, b w • v y w := fun e' he => by
    rw [← e, dotProduct_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases k : b w = 0
    · rw [k, zero_smul, dotProduct_zero, dotProduct_zero]
    · rw [dotProduct_smul, dotProduct_smul, X A hA y e' w (bA w k).1, D.V y A hA w (bA w k).1, D.cl y w e' (bA w k).2]
  have h2 : ∀ (t : ℝ), (∀ e', Ok τ e' → sg (Θ e') = t) → mK lam a ξ A Θ y = t • p y A := fun t ht => D.T.ext y hA fun w hw => by
    rw [mK_dot, smul_dotProduct, D.V y A hA w hw, ← mean ad w, smul_eq_mul, ← ex_mul]
    exact ex_ok X D y fun e' he => by rw [ht e' he, X A hA y e' w hw, D.ck y w he]
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [h2 1 fun e' he => ?_, one_smul]
    have := h.2.2 e'
    rw [← D.xT X y hA h e', h1 e' he] at this
    cases k : Θ e' <;> rw [k] at this <;> simp [sg] at this ⊢; linarith
  · rw [h2 (-1) fun e' he => ?_, neg_one_smul]
    have := h.2.2 e'
    rw [← D.xT X y hA h e', h1 e' he] at this
    cases k : Θ e' <;> rw [k] at this <;> simp [sg] at this ⊢; linarith

/-- (M4) the bend at a piece of an old wall; `z0` is an inner point of the piece, H its span -/
theorem Dat.b4 (D : Dat F v C c p lam a τ) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (ne : A ≠ A') {Θ Θ' : (W → Bool) → Bool} {d d' : W → ℝ} (hd : Wt τ A Θ d) (hd' : Wt τ A' Θ' d')
    {ι : Type} (I : Finset ι) (x : ι → EV n) (rk : finrank ℝ (Submodule.span ℝ (x '' {i | i ∈ I})) + 1 = n) (i1 : ∀ i ∈ I, ∃ r, Kh τ A Θ r ∧ x i = TT v τ a y r) (i2 : ∀ i ∈ I, ∃ r, Kh τ A' Θ' r ∧ x i = TT v τ a y r) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ w ∈ A', w ∉ A → ∀ E : W → ℝ, (∀ b, E b ≠ 0 → b ∈ A) → v y w = ∑ b, E b • v y b →
      t * ((p y A' - p y A) ⬝ᵥ v y w) - ∑ b, |E b| * Real.sqrt (a y b ^ 2 - lam y b ^ 2) ≤ (mK lam a ξ A' Θ' y - mK lam a ξ A Θ y) ⬝ᵥ v y w := by
  have ad := (D.pat y).adm
  have c1 : ∀ i ∈ I, InS (v y) A (x i) := fun i hi => by obtain ⟨r, h, e⟩ := i1 i hi; exact (D.inS y A _).2 ⟨r, h.1, h.2.1, e⟩
  have c2 : ∀ i ∈ I, InS (v y) A' (x i) := fun i hi => by obtain ⟨r, h, e⟩ := i2 i hi; exact (D.inS y A' _).2 ⟨r, h.1, h.2.1, e⟩
  have s1 : ∀ i ∈ I, ∀ e, 0 ≤ sg (Θ e) * (ξ A y e ⬝ᵥ x i) := fun i hi e => by obtain ⟨r, h, k⟩ := i1 i hi; rw [k, D.xT X y hA h]; exact h.2.2 e
  have s2 : ∀ i ∈ I, ∀ e, 0 ≤ sg (Θ' e) * (ξ A' y e ⬝ᵥ x i) := fun i hi e => by obtain ⟨r, h, k⟩ := i2 i hi; rw [k, D.xT X y hA' h]; exact h.2.2 e
  have ag : ∀ i ∈ I, ∀ e, ξ A y e ⬝ᵥ x i = ξ A' y e ⬝ᵥ x i := fun i hi e => D.agree X y hA hA' (c1 i hi) (c2 i hi) e
  let z0 : EV n := ∑ i ∈ I, x i
  obtain ⟨β, β0, βA, hβ⟩ := D.T.ftf y A hA A' hA' z0 (InS.sum _ c1) (InS.sum _ c2)
  have j1 : ∀ w ∈ A', w ∉ A → ∀ E : W → ℝ, (∀ b, E b ≠ 0 → b ∈ A) → v y w = ∑ b, E b • v y b → (p y A' - p y A) ⬝ᵥ v y w = lam y w - Lv (lam y) 0 E := fun w hw hw' E hE e => by
    rw [sub_dotProduct, D.V y A' hA' w hw]; congr 1; rw [e]; exact D.lb X y hA hE
  by_cases gen : ∀ e, Ok τ e → ξ A y e ⬝ᵥ z0 ≠ 0
  · -- case 1
    refine ⟨PT4.Ca.T (lam y) (a y) 0 β, T_abs ad _ _, fun w hw hw' E hE e => ?_⟩
    have η : ∀ e', Ok τ e' → ξ A y e' ⬝ᵥ z0 = PT4.Ca.X (a y) e' 0 β := fun e' he => by
      rw [hβ]; exact D.xb X y hA he fun w h => (Finset.mem_inter.1 (βA w h)).1
    have sn1 : ∀ {t : Bool} {u : ℝ}, 0 ≤ sg t * u → u ≠ 0 → sg t = sn u := fun {t u} h h0 => by
      unfold sn; rcases lt_or_gt_of_ne h0 with q | q
      · rw [sign_neg q]; cases t <;> simp [sg] at h ⊢; linarith
      · rw [sign_pos q]; cases t <;> simp [sg] at h ⊢; linarith
    have sum1 : ∀ (t : Bool) (q : EV n), (∀ i ∈ I, 0 ≤ sg t * (q ⬝ᵥ x i)) → 0 ≤ sg t * (q ⬝ᵥ z0) := fun t q h => by
      show 0 ≤ sg t * (q ⬝ᵥ ∑ i ∈ I, x i); rw [dotProduct_sum, Finset.mul_sum]; exact Finset.sum_nonneg h
    have ag0 : ∀ e', ξ A y e' ⬝ᵥ z0 = ξ A' y e' ⬝ᵥ z0 := fun e' => by
      show ξ A y e' ⬝ᵥ ∑ i ∈ I, x i = ξ A' y e' ⬝ᵥ ∑ i ∈ I, x i; rw [dotProduct_sum, dotProduct_sum]; exact Finset.sum_congr rfl fun i hi => ag i hi e'
    let u : W → ℝ := Pi.single w 1 - E
    have key : (mK lam a ξ A' Θ' y - mK lam a ξ A Θ y) ⬝ᵥ v y w = Ex (lam y) (a y) fun e' => sn (PT4.Ca.X (a y) e' 0 β) * PT4.Ca.X (a y) e' 0 u := by
      rw [sub_dotProduct, mK_dot, mK_dot]
      have : ∀ f g : (W → Bool) → ℝ, Ex (lam y) (a y) f - Ex (lam y) (a y) g = Ex (lam y) (a y) fun e => f e - g e := fun f g => by simp only [Ex, mul_sub, Finset.sum_sub_distrib]
      rw [this]
      refine ex_ok X D y fun e' he => ?_
      have g0 := gen e' he
      have t1 := sn1 (sum1 _ _ fun i hi => s1 i hi e') g0
      have t2 := sn1 (sum1 _ _ fun i hi => s2 i hi e') (by rw [← ag0]; exact g0)
      rw [t1, t2, ← ag0, η e' he, ← mul_sub]; congr 1
      have r1 : ξ A' y e' ⬝ᵥ v y w = sg (e' w) * a y w := by rw [X A' hA' y e' w hw, D.ck y w he]
      have r2 : ξ A y e' ⬝ᵥ v y w = PT4.Ca.X (a y) e' 0 E := by rw [e]; exact D.xb X y hA he hE
      rw [r1, r2]
      simp only [PT4.Ca.X, u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, zero_add]
      congr 1
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, mul_zero]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, mul_one]
    rw [key, slope ad, j1 w hw hw' E hE e]
    have l1 : Lv (lam y) 0 u = lam y w - Lv (lam y) 0 E := by
      simp only [Lv, u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, zero_add]
      congr 1
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, mul_zero]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, mul_one]
    have βw : β w = 0 := by by_contra q; exact hw' (Finset.mem_inter.1 (βA w q)).1
    have l2 : ∑ b, u b * Cov (lam y) (a y) 0 β b = -∑ b, E b * Cov (lam y) (a y) 0 β b := by
      simp only [u, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_mul]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, one_mul, cov_zero ad βw, zero_sub]
    have l3 : ∑ b, E b * Cov (lam y) (a y) 0 β b ≤ ∑ b, |E b| * Real.sqrt (a y b ^ 2 - lam y b ^ 2) := Finset.sum_le_sum fun b _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cov_abs ad _ _ _) (abs_nonneg _))
    rw [l1, l2]; linarith
  · -- case 2
    push Not at gen
    obtain ⟨e0, he0, h0⟩ := gen
    obtain ⟨q, q0, hq, u0, hu0, pu0⟩ := D.T.fac' y hA hA' ne
    obtain ⟨q', q0', hq', u0', hu0', pu0'⟩ := D.T.fac' y hA' hA ne.symm
    have on : ∀ g : EV n, (∀ i ∈ I, g ⬝ᵥ x i = 0) → ∀ z ∈ Submodule.span ℝ (x '' {i | i ∈ I}), g ⬝ᵥ z = 0 := fun g hg z hz =>
      (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hg i hi) : _ ≤ LinearMap.ker (vd g)) hz
    -- a form that is 0 on the old common rays is 0 on the piece
    have cm : ∀ g : EV n, (∀ w ∈ A, w ∈ A' → g ⬝ᵥ v y w = 0) → ∀ i ∈ I, g ⬝ᵥ x i = 0 := fun g hg i hi => by
      obtain ⟨b, -, bA, e⟩ := D.T.ftf y A hA A' hA' _ (c1 i hi) (c2 i hi)
      rw [e, dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
      by_cases k : b w = 0
      · rw [k, zero_smul, dotProduct_zero]
      · rw [dotProduct_smul, hg w (Finset.mem_inter.1 (bA w k)).1 (Finset.mem_inter.1 (bA w k)).2, smul_zero]
    have qI := on q (cm q fun w h h' => (hq w h).2.2 h')
    have qI' := on q' (cm q' fun w h h' => (hq' w h').2.2 h)
    have z1 : ∀ i ∈ I, ξ A y e0 ⬝ᵥ x i = 0 := fun i hi => by
      have h1 : ∑ i ∈ I, sg (Θ e0) * (ξ A y e0 ⬝ᵥ x i) = 0 := by rw [← Finset.mul_sum, ← dotProduct_sum]; exact mul_eq_zero_of_right _ h0
      refine (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i hi => s1 i hi e0).1 h1 i hi)).resolve_left ?_
      cases Θ e0 <;> simp [sg]
    obtain ⟨t0, ht0⟩ := two_on' rk q0 qI (on _ z1)
    have zc : ∀ w ∈ A, w ∈ A' → ∀ e : W → Bool, co (τ w) (e w) = 0 := fun w h h' e => by
      have h1 := X A hA y e0 w h
      rw [ht0, smul_dotProduct, (hq w h).2.2 h', smul_zero] at h1
      have h2 := (mul_eq_zero.1 h1.symm).resolve_right (D.kp y w).ne'
      cases r : τ w <;> rw [r] at h2 <;> simp [co] at h2 ⊢
      cases k : e0 w <;> rw [k] at h2 <;> simp [sg] at h2
    -- the span of the old wall
    have rk' : finrank ℝ (Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'})) + 1 = n := by
      have le1 : Submodule.span ℝ (x '' {i | i ∈ I}) ≤ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}) := Submodule.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨b, -, bA, e⟩ := D.T.ftf y A hA A' hA' _ (c1 i hi) (c2 i hi)
        rw [e]; refine Submodule.sum_mem _ fun w _ => ?_
        by_cases k : b w = 0
        · rw [k, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, Finset.mem_inter.1 (bA w k), rfl⟩))
      have le2 : Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}) ≤ LinearMap.ker (vd q) := Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact (hq w hw.1).2.2 hw.2)
      have lt : finrank ℝ (LinearMap.ker (vd q)) < n := by
        have := Submodule.finrank_lt (s := LinearMap.ker (vd q)) fun r => q0 (dotProduct_self_eq_zero.1 (show vd q q = 0 from LinearMap.mem_ker.1 (r ▸ Submodule.mem_top)))
        rwa [finrank_fin_fun] at this
      have := Submodule.finrank_mono le1; have := Submodule.finrank_mono le2; omega
    -- each form is a multiple of the wall form with the right sign
    have side : ∀ {A A' : Finset W} {Θ : (W → Bool) → Bool} {d : W → ℝ} (hA : A ∈ C) (hd : Wt τ A Θ d) {q : EV n} (q0 : q ≠ 0) (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ A')) {u0 : W} (hu0 : u0 ∈ A) (pu0 : 0 < q ⬝ᵥ v y u0)
        (qI : ∀ z ∈ Submodule.span ℝ (x '' {i | i ∈ I}), q ⬝ᵥ z = 0) (e : W → Bool) (hz : ∀ i ∈ I, ξ A y e ⬝ᵥ x i = 0), ∃ t : ℝ, 0 ≤ t ∧ ∀ z, sg (Θ e) * (ξ A y e ⬝ᵥ z) = t * (q ⬝ᵥ z) := fun {A A' Θ d} hA hd {q} q0 hq {u0} hu0 pu0 qI e hz => by
      obtain ⟨t, ht⟩ := two_on' rk q0 qI (on _ hz)
      have h1 := hd.kh.2.2 e
      rw [← D.xT X y hA hd.kh e, ht, smul_dotProduct, smul_eq_mul, ← mul_assoc] at h1
      have h2 : 0 < q ⬝ᵥ TT v τ a y d := lt_of_le_of_ne (D.TT_nn (fun w hw => (hq w hw).1) hd.1 hd.kh.2.1) fun r => pu0.ne' ((D.TT_z (fun w hw => (hq w hw).1) hd.1 hd.kh.2.1).1 r.symm u0 ((hd.2.1 u0).2 hu0))
      exact ⟨sg (Θ e) * t, nonneg_of_mul_nonneg_left h1 h2, fun z => by rw [ht, smul_dotProduct, smul_eq_mul, mul_assoc]⟩
    refine ⟨0, by norm_num, fun w hw hw' E hE e => ?_⟩
    have J0 : 0 ≤ (mK lam a ξ A' Θ' y - mK lam a ξ A Θ y) ⬝ᵥ v y w := by
      rw [sub_dotProduct, mK_dot, mK_dot]
      refine sub_nonneg.2 (ex_mono ad fun e' _ => ?_)
      have g1 : ∀ i ∈ I, ξ A y e' ⬝ᵥ x i = 0 := cm _ fun w h h' => by rw [X A hA y e' w h, zc w h h' e', zero_mul]
      obtain ⟨t, t0, ht⟩ := side hA hd q0 hq hu0 pu0 qI e' g1
      obtain ⟨t', t0', ht'⟩ := side hA' hd' q0' hq' hu0' pu0' qI' e' fun i hi => by rw [← ag i hi]; exact g1 i hi
      rw [ht, ht']
      exact (mul_nonpos_of_nonneg_of_nonpos t0 (D.T.opp y hA hA' rk' q0 hq hw)).trans (mul_nonneg t0' (hq' w hw).1)
    have : 0 ≤ ∑ b, |E b| * Real.sqrt (a y b ^ 2 - lam y b ^ 2) := Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [zero_mul]; linarith

end

end PT4.Ca
