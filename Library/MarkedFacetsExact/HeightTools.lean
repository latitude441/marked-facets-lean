/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Tools for the heights lemma: interpolation on a C-simplicial fan, points of a cone, margins.
`interp`: in a cell take the form of the one marked cell that has a ray in it (or 0), and correct the values at the unmarked rays with the dual forms (`duals`). Two cells agree at a common ray, since the values depend on the ray only. `marg`: take e (1 + v.v) <= form(v)/1 at the finitely many rays, use abs(sum b v) <= sum b abs(v), and divide e by 2.

Notes on the statements. F is any class with `FunCls`. All statements are for each parameter y; no bound over S is used.

=== STATEMENTS
* `interp`: on a C-simplicial fan there is a function with given linear forms on the marked cells and given values at the unmarked rays.
* `vl_of`: the values of a function at the rays.
* `pos_cone`: a form that is > 0 at the rays of a cone is > 0 at each point off 0.
* `marg`: for finitely many forms that are > 0 at the rays of a cell, one number e of the class with e abs(x) < form on these cells off 0.
* `Tc`: the cell A has a ray of the marked cell j
-/

/-! # Marked facets exact: height tools

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ch

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W}

/-- the cell A has a ray of the marked cell j -/
def Tc (c : J → Finset W) (A : Finset W) (j : J) : Prop := ∃ w ∈ A, w ∈ c j

theorem cq (hF : FunCls F) (r : ℚ) : (fun _ : S => (r : ℝ)) ∈ F := hF.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)

theorem ray_ne (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) : v y w ≠ 0 := fun h => by
  obtain ⟨l, hl⟩ := T.pos y hA
  have := hl w hw; rw [h, dotProduct_zero] at this; exact lt_irrefl _ this

theorem cell_ne (T : TFan F v C) (n0 : 0 < n) (y : S) {A : Finset W} (hA : A ∈ C) : A.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have e : (Pi.single ⟨0, n0⟩ 1 : EV n) = 0 := T.ext y hA fun w hw => absurd hw (by rw [h]; exact Finset.notMem_empty _)
  have := congrFun e ⟨0, n0⟩
  rw [Pi.single_eq_same] at this; exact one_ne_zero this

/-- a form that is > 0 at the rays is > 0 at each point off 0 -/
theorem pos_cone {u : W → EV n} {A : Finset W} {q x : EV n} (hq : ∀ w ∈ A, 0 < q ⬝ᵥ u w) (h : InS u A x) (x0 : x ≠ 0) : 0 < q ⬝ᵥ x := by
  refine lt_of_le_of_ne (h.dot fun w hw => (hq w hw).le) fun z => x0 ?_
  have := h.face (A' := ∅) (fun w hw => (hq w hw).le) (fun w hw r => absurd r (hq w hw).ne') z.symm
  obtain ⟨b, -, bA, e⟩ := this
  rw [e]; exact Finset.sum_eq_zero fun w _ => by
    by_cases k : b w = 0
    · rw [k, zero_smul]
    · exact absurd (bA w k) (Finset.notMem_empty _)

/-- the values of a function at the rays -/
theorem vl_of {p : S → Finset W → EV n} (P : PLf F v C p) : ∃ φ : S → W → ℝ, Vl v C p φ := by
  classical
  refine ⟨fun y w => if h : ∃ A ∈ C, w ∈ A then p y h.choose ⬝ᵥ v y w else 0, fun y A hA w hw => ?_⟩
  have h : ∃ A ∈ C, w ∈ A := ⟨A, hA, hw⟩
  show _ = if h : ∃ A ∈ C, w ∈ A then p y h.choose ⬝ᵥ v y w else 0
  rw [dite_eq_left h]; exact P.ag y A hA _ h.choose_spec.1 w hw h.choose_spec.2

/-- INTERPOLATION: a function with given forms at the marked cells and given values at the unmarked rays -/
theorem interp [Nonempty S] (hF : FunCls F) (T : TFan F v C) (Q : CSi v C c) (ν : J → S → EV n) (hν : ∀ j, CV F (ν j)) (φ : W → S → ℝ) (hφ : ∀ A ∈ C, ∀ w ∈ A, φ w ∈ F) :
    ∃ p : S → Finset W → EV n, PLf F v C p ∧ (∀ y, ∀ A ∈ C, ∀ j, ∀ w ∈ A, w ∈ c j → p y A ⬝ᵥ v y w = ν j y ⬝ᵥ v y w) ∧ ∀ y, ∀ A ∈ C, ∀ w ∈ A, (∀ j, w ∉ c j) → p y A ⬝ᵥ v y w = φ w y := by
  classical
  obtain ⟨d, d1, d2⟩ := duals hF T Q
  let β : Finset W → S → EV n := fun A => if h : ∃ j, Tc c A j then ν h.choose else fun _ => 0
  have β1 : ∀ A ∈ C, ∀ j, Tc c A j → β A = ν j := fun A hA j hj => by
    have h : ∃ j, Tc c A j := ⟨j, hj⟩
    have e : β A = ν h.choose := dite_eq_left h
    obtain ⟨w, hw, h1⟩ := h.choose_spec
    obtain ⟨w', hw', h2⟩ := hj
    rw [e, (Q A hA).1 _ j w hw h1 w' hw' h2]
  have βF : ∀ A, CV F (β A) := fun A => by
    by_cases h : ∃ j, Tc c A j
    · have e : β A = ν h.choose := dite_eq_left h
      rw [e]; exact hν _
    · have e : β A = fun _ => 0 := dite_eq_right h
      rw [e]; exact CV.zero hF
  let p : S → Finset W → EV n := fun y A => β A y + ∑ w, (if w ∈ A ∧ ∀ j, w ∉ c j then φ w y - β A y ⬝ᵥ v y w else 0) • d A w y
  have val : ∀ y, ∀ A ∈ C, ∀ w ∈ A, p y A ⬝ᵥ v y w = β A y ⬝ᵥ v y w + if ∀ j, w ∉ c j then φ w y - β A y ⬝ᵥ v y w else 0 := fun y A hA w hw => by
    show (β A y + ∑ w, _) ⬝ᵥ _ = _
    rw [add_dotProduct, sum_dotProduct]
    congr 1
    rw [Finset.sum_eq_single w]
    · by_cases h : ∀ j, w ∉ c j
      · rw [ite_eq_left (⟨hw, h⟩ : w ∈ A ∧ ∀ j, w ∉ c j), ite_eq_left h, smul_dotProduct, d2 A hA w hw h y w hw, ite_eq_left rfl, smul_eq_mul, mul_one]
      · rw [ite_eq_right fun q : w ∈ A ∧ ∀ j, w ∉ c j => h q.2, ite_eq_right h, zero_smul, zero_dotProduct]
    · intro w' _ q
      by_cases h : w' ∈ A ∧ ∀ j, w' ∉ c j
      · rw [smul_dotProduct, d2 A hA w' h.1 h.2 y w hw, ite_eq_right (Ne.symm q), smul_zero]
      · rw [ite_eq_right h, zero_smul, zero_dotProduct]
    · exact fun q => absurd (mem_univ w) q
  have v1 : ∀ y, ∀ A ∈ C, ∀ j, ∀ w ∈ A, w ∈ c j → p y A ⬝ᵥ v y w = ν j y ⬝ᵥ v y w := fun y A hA j w hw hj => by
    rw [val y A hA w hw, ite_eq_right fun h : ∀ j, w ∉ c j => h j hj, add_zero, β1 A hA j ⟨w, hw, hj⟩]
  have v0 : ∀ y, ∀ A ∈ C, ∀ w ∈ A, (∀ j, w ∉ c j) → p y A ⬝ᵥ v y w = φ w y := fun y A hA w hw h => by
    rw [val y A hA w hw, ite_eq_left h]; ring
  refine ⟨p, ⟨fun A hA => ?_, fun y A hA A' hA' w hw hw' => ?_⟩, v1, v0⟩
  · refine CV.add hF (βF A) (CV.sum hF fun w => CV.smul hF ?_ (d1 A w))
    by_cases h : w ∈ A ∧ ∀ j, w ∉ c j
    · simp only [h, implies_true, and_self, ite_true, not_false_eq_true]; exact cls_sub hF (hφ A hA w h.1) ((βF A).dot hF (T.xF hA h.1))
    · simp only [h, ite_false]; exact cls_zero hF
  · by_cases h : ∀ j, w ∉ c j
    · rw [v0 y A hA w hw h, v0 y A' hA' w hw' h]
    · push Not at h; obtain ⟨j, hj⟩ := h
      rw [v1 y A hA j w hw hj, v1 y A' hA' j w hw' hj]

theorem len_lt (x : EV n) : len x < 1 + x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [len, Real.sqrt_lt' (by linarith)]; nlinarith

theorem dot_ll (x z : EV n) : x ⬝ᵥ z ≤ len x * len z := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (x ⬝ᵥ z) ^ 2 ≤ (x ⬝ᵥ x) * (z ⬝ᵥ z) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) x z
    simpa only [dotProduct, ← pow_two] using this
  rw [len, len, ← Real.sqrt_mul h0]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1)

theorem len_sum {ι : Type} (x : ι → EV n) (I : Finset ι) (b : ι → ℝ) (b0 : ∀ i, 0 ≤ b i) : len (∑ i ∈ I, b i • x i) ≤ ∑ i ∈ I, b i * len (x i) := by
  set z := ∑ i ∈ I, b i • x i with hz
  have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : z ⬝ᵥ z ≤ (∑ i ∈ I, b i * len (x i)) * len z := by
    conv_lhs => rw [hz]
    rw [sum_dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (dot_ll _ _) (b0 i)
  have h2 : len z * len z = z ⬝ᵥ z := Real.mul_self_sqrt h0
  have h3 : 0 ≤ ∑ i ∈ I, b i * len (x i) := Finset.sum_nonneg fun i _ => mul_nonneg (b0 i) (len_nn _)
  by_contra q; push Not at q
  have := mul_lt_mul_of_pos_right q (h3.trans_lt q)
  linarith

/-- MARGINS: finitely many forms, each > 0 at the rays of a cell; one small number e with e abs(x) < form at the points of the cell -/
theorem marg (hF : FunCls F) (T : TFan F v C) {ι : Type} [Fintype ι] (P : ι → Prop) (B : ι → Finset W) (φ : ι → S → EV n) (hB : ∀ i, P i → B i ∈ C) (cF : ∀ i, P i → CV F (φ i)) (p0 : ∀ i, P i → ∀ y, ∀ w ∈ B i, 0 < φ i y ⬝ᵥ v y w) :
    ∃ e ∈ F, (∀ y, 0 < e y) ∧ ∀ i, P i → ∀ y x, InS (v y) (B i) x → x ≠ 0 → e y * len x < φ i y ⬝ᵥ x := by
  obtain ⟨e, eF, e0, he⟩ := small_F' hF (fun k : ι × W => P k.1 ∧ k.2 ∈ B k.1) (a := fun k y => φ k.1 y ⬝ᵥ v y k.2) (b := fun k y => 1 + v y k.2 ⬝ᵥ v y k.2)
    (fun k h => (cF _ h.1).dot hF (T.xF (hB _ h.1) h.2)) (fun k h => hF.add _ (cls_one hF) _ ((T.xF (hB _ h.1) h.2).dot hF (T.xF (hB _ h.1) h.2))) fun k h y => p0 _ h.1 y _ h.2
  refine ⟨fun y => ((1 / 2 : ℚ) : ℝ) * e y, hF.mul _ (cq hF _) _ eF, fun y => mul_pos (by norm_num) (e0 y), fun i hi y x hx x0 => ?_⟩
  have p := pos_cone (p0 i hi y) hx x0
  obtain ⟨b, b0, bA, ex⟩ := hx
  have h1 : e y * len x ≤ φ i y ⬝ᵥ x := by
    rw [ex, dotProduct_sum]
    refine (mul_le_mul_of_nonneg_left (len_sum _ _ _ b0) (e0 y).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k]; simp
    · have h2 := he (i, w) ⟨hi, bA w k⟩ y
      dsimp only at h2
      have h3 := len_lt (v y w)
      rw [abs_of_pos (by linarith [len_nn (v y w)])] at h2
      have h4 := mul_le_mul_of_nonneg_left h3.le (e0 y).le
      have h5 := mul_le_mul_of_nonneg_left (h4.trans h2) (b0 w)
      linarith
  push_cast; linarith

end

end PT4.Ch
