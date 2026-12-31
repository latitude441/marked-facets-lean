/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Walls

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The scaled coordinates.
xi_e = p + sum over the unsure rays of (sg(e_w) a_w - lam_w) times the dual form. At the sure rays sg(e_w) a_w = lam_w.

Notes on the statements. xi_e is the random form X_eps on the cone R + Delta. The coordinates are r_w = a_w x_w (x_w for the class zero), so all rays of a marked cell have coordinates.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `Dat` is the list of the hypotheses of Lemma 3.1 on the whole fan.
* `Dat.xi`: on each cell there are forms xi_e in the class F with the value (+-) a_w (or lam_w) at the ray w.
* `Dat.agree`: they agree on common points of two cells.
* `kap`: the scale of a ray: a_w, and 1 for a ray with lam = 0
* `TT`: the vector with the scaled coordinates r
* `Dat.move`: a vector of the constant model that gives a multiple of a vector of a chamber is in this chamber
-/

/-! # Cut lemma: scaled coordinates

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

/-- the scale of a ray: a_w, and 1 for a ray with lam = 0 -/
noncomputable def kap {S W : Type} (τ : W → Cl) (a : S → W → ℝ) (y : S) (w : W) : ℝ := match τ w with
  | .zero => 1
  | _ => a y w

section

variable {S : Type} {n : ℕ} {W : Type} [Fintype W]

/-- the vector with the scaled coordinates r -/
noncomputable def TT (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (r : W → ℝ) : EV n := ∑ w, (r w * (kap τ a y w)⁻¹) • v y w

end

section

variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

/-- the hypotheses of Lemma 3.1 on the whole fan -/
structure Dat (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (p : S → Finset W → EV n) (lam a : S → W → ℝ) (τ : W → Cl) : Prop where
  hF : FunCls F
  T : TFan F v C
  K : Mrk C c
  Q : CSi v C c
  P : PLf F v C p
  V : Vl v C p lam
  k : Kl τ lam
  m : Mc τ c
  lF : ∀ w, (fun y => lam y w) ∈ F
  aF : ∀ w, (fun y => a y w) ∈ F
  pat : ∀ y, Pat τ (lam y) (a y)

variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {p : S → Finset W → EV n} {lam a : S → W → ℝ} {τ : W → Cl}

theorem Dat.kp (D : Dat F v C c p lam a τ) (y : S) (w : W) : 0 < kap τ a y w := by
  have := D.pat y w
  unfold kap
  cases q : τ w <;> rw [q] at this <;> dsimp only at this ⊢
  · rw [this.2]; exact this.1
  · rw [this.2]; exact neg_pos.2 this.1
  · exact one_pos
  · exact (abs_nonneg _).trans_lt this

theorem Dat.kF (D : Dat F v C c p lam a τ) (w : W) : (fun y => kap τ a y w) ∈ F := by
  unfold kap
  cases q : τ w <;> dsimp only
  · exact D.aF w
  · exact D.aF w
  · exact cls_one D.hF
  · exact D.aF w

theorem Dat.ck (D : Dat F v C c p lam a τ) (y : S) (w : W) {e : W → Bool} (h : Ok τ e) : co (τ w) (e w) * kap τ a y w = sg (e w) * a y w := by
  have := D.pat y w
  have h := h w
  unfold kap
  cases q : τ w <;> rw [q] at this h <;> dsimp only [co] at this ⊢
  · rw [h.1 rfl]; simp [sg]
  · rw [h.2 rfl]; simp [sg]
  · rw [this.2]; simp

theorem Dat.cl (D : Dat F v C c p lam a τ) (y : S) (w : W) (e : W → Bool) (h : τ w ≠ .any) : co (τ w) (e w) * kap τ a y w = lam y w := by
  have := D.pat y w
  unfold kap
  cases q : τ w <;> rw [q] at this h <;> dsimp only [co] at this ⊢
  · rw [this.2, one_mul]
  · rw [this.2]; ring
  · rw [this.1, zero_mul]
  · exact absurd rfl h

theorem Dat.um (D : Dat F v C c p lam a τ) {w : W} (h : τ w = .any) (j : J) : w ∉ c j := fun q => by
  rcases D.m j with k | k <;> rcases k w q with r | r <;> rw [h] at r <;> exact absurd r (by simp)

/-- THE FORMS X_e on a cell, in the class F -/
theorem Dat.xi [Nonempty S] (D : Dat F v C c p lam a τ) : ∃ ξ : Finset W → S → (W → Bool) → EV n, (∀ A ∈ C, ∀ e, CV F fun y => ξ A y e) ∧ ∀ A ∈ C, ∀ y e, ∀ w ∈ A, ξ A y e ⬝ᵥ v y w = co (τ w) (e w) * kap τ a y w := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have H : ∀ (A : Finset W) (w : W), ∃ d : S → EV n, CV F d ∧ (A ∈ C → w ∈ A → τ w = .any → ∀ y, ∀ w' ∈ A, d y ⬝ᵥ v y w' = if w' = w then 1 else 0) := fun A w => by
    by_cases h : A ∈ C ∧ w ∈ A ∧ τ w = .any
    · obtain ⟨d, h1, h2⟩ := D.T.dual D.hF D.Q y0 h.1 h.2.1 (D.um h.2.2); exact ⟨d, h1, fun _ _ _ => h2⟩
    · exact ⟨fun _ => 0, CV.zero D.hF, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose d d1 d2 using H
  let t : Finset W → S → (W → Bool) → W → ℝ := fun A y e w => if w ∈ A ∧ τ w = .any then sg (e w) * a y w - lam y w else 0
  refine ⟨fun A y e => p y A + ∑ w, t A y e w • d A w y, fun A hA e => CV.add D.hF (D.P.cv A hA) (CV.sum D.hF fun w => CV.smul D.hF ?_ (d1 A w)), fun A hA y e w hw => ?_⟩
  · by_cases h : w ∈ A ∧ τ w = .any
    · simp only [t, h, and_self, if_true]
      have : (fun y => sg (e w) * a y w - lam y w) = fun y => sg (e w) * a y w + (-1) * lam y w := funext fun y => by ring
      rw [this]
      have al : IsAlgebraic ℚ (sg (e w)) := co_alg .any _
      exact D.hF.add _ (D.hF.mul _ (D.hF.con _ al) _ (D.aF w)) _ (D.hF.mul _ (D.hF.con _ (isAlgebraic_one (R := ℚ) (A := ℝ)).neg) _ (D.lF w))
    · simp only [t, h, if_false]; exact cls_zero D.hF
  · rw [add_dotProduct, sum_dotProduct, Finset.sum_eq_single w, D.V y A hA w hw]
    · by_cases h : τ w = .any
      · simp only [t, hw, h, and_self, if_true]
        rw [smul_dotProduct, d2 A w hA hw h y w hw, ite_eq_left rfl]
        unfold kap; rw [h]; simp only [co, smul_eq_mul]; ring
      · simp only [t, h, and_false, if_false]; rw [zero_smul, zero_dotProduct, add_zero, D.cl y w e h]
    · intro w' _ q
      by_cases h : w' ∈ A ∧ τ w' = .any
      · rw [smul_dotProduct, d2 A w' hA h.1 h.2 y w hw, ite_eq_right (Ne.symm q), smul_zero]
      · simp only [t, h, if_false]; rw [zero_smul, zero_dotProduct]
    · exact fun q => absurd (mem_univ w) q

theorem Dat.dotT (D : Dat F v C c p lam a τ) {y : S} {A : Finset W} {q : EV n} {κ : W → ℝ} (h : ∀ w ∈ A, q ⬝ᵥ v y w = κ w * kap τ a y w) {r : W → ℝ} (hr : ∀ w, r w ≠ 0 → w ∈ A) : q ⬝ᵥ TT v τ a y r = κ ⬝ᵥ r := by
  unfold TT
  rw [dotProduct_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases k : r w = 0
  · rw [k]; ring
  · rw [h w (hr w k)]; have := (D.kp y w).ne'; field_simp

theorem Dat.inS (D : Dat F v C c p lam a τ) (y : S) (A : Finset W) (z : EV n) : InS (v y) A z ↔ ∃ r : W → ℝ, (∀ w, 0 ≤ r w) ∧ (∀ w, r w ≠ 0 → w ∈ A) ∧ z = TT v τ a y r := by
  constructor
  · rintro ⟨b, b0, bA, rfl⟩
    exact ⟨fun w => b w * kap τ a y w, fun w => mul_nonneg (b0 w) (D.kp y w).le, fun w q => bA w (left_ne_zero_of_mul q), Finset.sum_congr rfl fun w _ => by rw [mul_assoc, mul_inv_cancel₀ (D.kp y w).ne', mul_one]⟩
  · rintro ⟨r, r0, rA, rfl⟩
    exact ⟨fun w => r w * (kap τ a y w)⁻¹, fun w => mul_nonneg (r0 w) (inv_pos.2 (D.kp y w)).le, fun w q => rA w (left_ne_zero_of_mul q), rfl⟩

theorem TT_sum (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (R : Finset (W → ℝ)) (b : (W → ℝ) → ℝ) : TT v τ a y (∑ r ∈ R, b r • r) = ∑ r ∈ R, b r • TT v τ a y r := by
  simp only [TT, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_smul]; exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem TT_add (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (r r' : W → ℝ) : TT v τ a y (r + r') = TT v τ a y r + TT v τ a y r' := by
  simp only [TT, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => by rw [← add_smul, Pi.add_apply, add_mul]

theorem TT_smul (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (t : ℝ) (r : W → ℝ) : TT v τ a y (t • r) = t • TT v τ a y r := by
  simp only [TT, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem TT_single (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (w : W) : TT v τ a y (Pi.single w 1) = (kap τ a y w)⁻¹ • v y w := by
  unfold TT; rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_mul, zero_smul]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, one_mul]

/-- a vector of the constant model that gives a multiple of a vector of a chamber is in this chamber -/
theorem Dat.move (D : Dat F v C c p lam a τ) {ξ : Finset W → S → (W → Bool) → EV n} (X : ∀ A ∈ C, ∀ y e, ∀ w ∈ A, ξ A y e ⬝ᵥ v y w = co (τ w) (e w) * kap τ a y w) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {Θ Θ' : (W → Bool) → Bool} {r r' : W → ℝ}
    (h : Kh τ A Θ r) (h' : Kh τ A' Θ' r') {t : ℝ} (t0 : 0 < t) (e : TT v τ a y r' = t • TT v τ a y r) : Kh τ A Θ r' := by
  have s : ∀ w, r' w ≠ 0 → w ∈ A := fun w q => by
    refine D.T.supp y hA' hA (b := fun w => r' w * (kap τ a y w)⁻¹) (fun w => mul_nonneg (h'.1 w) (inv_pos.2 (D.kp y w)).le) (fun w q => h'.2.1 w (left_ne_zero_of_mul q)) ?_ w (mul_ne_zero q (inv_pos.2 (D.kp y w)).ne')
    show InS (v y) A (TT v τ a y r')
    rw [e]; exact ((D.inS y A _).2 ⟨r, h.1, h.2.1, rfl⟩).smul t0.le
  refine ⟨h'.1, s, fun e' => ?_⟩
  have h1 := D.dotT (κ := yh τ e') (X A hA y e') s
  have h2 := D.dotT (κ := yh τ e') (X A hA y e') h.2.1
  rw [← h1, e, dotProduct_smul, h2, smul_eq_mul]
  have := mul_nonneg t0.le (h.2.2 e'); linarith

/-- the same vector in two cells: the forms agree -/
theorem Dat.agree (D : Dat F v C c p lam a τ) {ξ : Finset W → S → (W → Bool) → EV n} (X : ∀ A ∈ C, ∀ y e, ∀ w ∈ A, ξ A y e ⬝ᵥ v y w = co (τ w) (e w) * kap τ a y w) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {z : EV n} (h : InS (v y) A z) (h' : InS (v y) A' z) (e : W → Bool) :
    ξ A y e ⬝ᵥ z = ξ A' y e ⬝ᵥ z := by
  obtain ⟨b, -, b1, rfl⟩ := D.T.ftf y A hA A' hA' z h h'
  rw [dotProduct_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  by_cases k : b w = 0
  · rw [k, zero_smul, dotProduct_zero, dotProduct_zero]
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (b1 w k)
    rw [dotProduct_smul, dotProduct_smul, X A hA y e w h1, X A' hA' y e w h2]

end

end PT4.Ca
