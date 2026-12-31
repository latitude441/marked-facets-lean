/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The uniform weights of a curve that avoids the marked cells, every n.
For a cell A and the vector p, d_A = the sum over the facet forms m of A of max(-m(p), 0); it is 0 exactly if p is in A. For an unmarked ray w, b_w = the product of the d_A over the cells A without w; for a marked ray b_w = 0. So b_w(y) is not 0 exactly if w is unmarked and in each cell that contains p(y). Such a ray exists (`free_ray`): p(y) = sum t_w v_w over a cell A; if all w with t_w not 0 are marked, they are in one marked cell c_j (first half of `CSi`), so p(y) is in c_j, against the hypothesis; so some unmarked w has t_w > 0, and it is in each cell that contains p(y). Divide by the sum of the b_w.

Notes on the statements. `HatWN n` is a statement of this file only; it is used in `Library/MarkedFacesEveryDim/FreeSystem.lean`. It holds for every n, with no input.

=== STATEMENTS
* `HatWN`
* `cell_dst`
* `free_ray`
* `hatWN`
-/

/-! # Marked faces every dim: uniform weights

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb PT4.Cbf

def HatWN (n : ℕ) : Prop := ∀ (s : Type) [Fintype s] (W : Type) [Fintype W] [DecidableEq W] (J : Type) [Fintype J] (v : Rn s → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (p : Rn s → EV n),
  TFan (Cu s) v C → Mrk C c → CSi v C c → CV (Cu s) p → (∀ y, p y ≠ 0) → (∀ y j, ¬ InS (v y) (c j) (p y)) →
  ∃ G : W → Rn s → ℝ, (∀ w, G w ∈ Cu s) ∧ (∀ w y, 0 ≤ G w y) ∧ (∀ y, ∑ w, G w y = 1) ∧ (∀ w y, G w y ≠ 0 → ∀ j, w ∉ c j) ∧ ∀ y, ∀ A ∈ C, InS (v y) A (p y) → ∀ w, G w y ≠ 0 → w ∈ A

section

variable {n : ℕ} {s : Type} [Fintype s] {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)}

theorem cell_dst (T : TFan (Cu s) v C) {p : Rn s → EV n} (hp : CV (Cu s) p) {A : Finset W} (hA : A ∈ C) :
    ∃ d ∈ Cu s, (∀ y, 0 ≤ d y) ∧ ∀ y, d y = 0 ↔ InS (v y) A (p y) := by
  obtain ⟨Φ, _, m, Z, P⟩ := T.cell A hA
  have nn : ∀ y f, 0 ≤ max (0 - m y f ⬝ᵥ p y) 0 := fun y f => le_max_right _ _
  refine ⟨fun y => ∑ f, max (0 - m y f ⬝ᵥ p y) 0, cls_sum cu_cls _ _ fun f _ => cu_pp (cls_sub cu_cls (cls_zero cu_cls) (CV.dot cu_cls (P.lr f) hp)), fun y => Finset.sum_nonneg fun f _ => nn y f, fun y => ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun f _ => nn y f]
  constructor
  · intro h
    obtain ⟨b, b0, hb⟩ := (P.pol y).comp (p y) fun f => by
      have := h f (Finset.mem_univ f)
      have h1 := le_max_left (0 - m y f ⬝ᵥ p y) 0
      linarith
    rw [hb]
    exact InS.sum _ fun w _ => InS.smul (b0 w) (InS.ray w.2)
  · rintro ⟨b, b0, bA, e⟩ f -
    refine max_eq_right ?_
    have : 0 ≤ m y f ⬝ᵥ p y := InS.dot ⟨b, b0, bA, e⟩ fun w hw => (P.pol y).nn f ⟨w, hw⟩
    linarith

theorem free_ray {S : Type} {F : Set (S → ℝ)} {v : S → W → EV n} {J : Type} {c : J → Finset W} (T : TFan F v C) (K : CSi v C c) {y : S} {q : EV n} (q0 : q ≠ 0) (hq : ∀ j, ¬ InS (v y) (c j) q) :
    ∃ w, (∀ j, w ∉ c j) ∧ ∀ A ∈ C, InS (v y) A q → w ∈ A := by
  obtain ⟨A, hA, t, t0, tA, e⟩ := T.cov y q
  obtain ⟨w, hw, hw'⟩ : ∃ w, t w ≠ 0 ∧ ∀ j, w ∉ c j := by
    by_contra k
    push Not at k
    obtain ⟨w, hw⟩ : ∃ w, t w ≠ 0 := by
      by_contra k'
      push Not at k'
      exact q0 (by rw [e]; exact Finset.sum_eq_zero fun w _ => by rw [k' w, zero_smul])
    obtain ⟨j, hj⟩ := k w hw
    refine hq j ⟨t, t0, fun w' hw' => ?_, e⟩
    obtain ⟨j', hj'⟩ := k w' hw'
    obtain rfl := (K A hA).1 j j' w (tA w hw) hj w' (tA w' hw') hj'
    exact hj'
  exact ⟨w, hw', fun A' hA' h => T.supp y hA hA' t0 tA (by rw [← e]; exact h) w hw⟩

end

theorem hatWN (n : ℕ) : HatWN n := by
  classical
  intro s _ W _ _ J _ v C c p T _ K hp p0 pc
  choose! d d1 d2 d3 using fun A (hA : A ∈ C) => cell_dst T hp hA
  let N : W → Finset {A // A ∈ C} := fun w => Finset.univ.filter fun A => w ∉ A.1
  let b : W → Rn s → ℝ := fun w y => if ∃ j, w ∈ c j then 0 else ∏ A ∈ N w, d A.1 y
  have e1 : ∀ w y, (∃ j, w ∈ c j) → b w y = 0 := fun w y h => ite_eq_left h
  have e2 : ∀ w y, (¬ ∃ j, w ∈ c j) → b w y = ∏ A ∈ N w, d A.1 y := fun w y h => ite_eq_right h
  have bc : ∀ w, b w ∈ Cu s := fun w => by
    by_cases h : ∃ j, w ∈ c j
    · have e : b w = fun _ => 0 := funext fun y => e1 w y h
      rw [e]; exact cls_zero cu_cls
    · have e : b w = fun y => ∏ A ∈ N w, d A.1 y := funext fun y => e2 w y h
      rw [e]; exact cu_prod _ fun A => d1 A.1 A.2
  have b0 : ∀ w y, 0 ≤ b w y := fun w y => by
    by_cases h : ∃ j, w ∈ c j
    · rw [e1 w y h]
    · rw [e2 w y h]; exact Finset.prod_nonneg fun A _ => d2 A.1 A.2 y
  have b1 : ∀ w y, b w y ≠ 0 → ∀ j, w ∉ c j := fun w y h j hj => h (e1 w y ⟨j, hj⟩)
  have b2 : ∀ w y, b w y ≠ 0 → ∀ A ∈ C, InS (v y) A (p y) → w ∈ A := fun w y h A hA hi => by
    by_contra q
    refine h ?_
    rw [e2 w y fun ⟨j, hj⟩ => b1 w y h j hj]
    exact Finset.prod_eq_zero (i := ⟨A, hA⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩) ((d3 A hA y).2 hi)
  have sp : ∀ y, 0 < ∑ w, b w y := fun y => by
    obtain ⟨w, w1, w2⟩ := free_ray T K (p0 y) (pc y)
    refine Finset.sum_pos' (fun w _ => b0 w y) ⟨w, Finset.mem_univ _, lt_of_le_of_ne (b0 w y) (Ne.symm ?_)⟩
    rw [e2 w y fun ⟨j, hj⟩ => w1 j hj]
    exact Finset.prod_ne_zero_iff.2 fun A hA h => (Finset.mem_filter.1 hA).2 (w2 A.1 A.2 ((d3 A.1 A.2 y).1 h))
  have sc : (fun y => ∑ w, b w y) ∈ Cu s := cls_sum cu_cls _ _ fun w _ => bc w
  have nz : ∀ w y, b w y * (∑ w, b w y)⁻¹ ≠ 0 → b w y ≠ 0 := fun w y h => left_ne_zero_of_mul h
  refine ⟨fun w y => b w y * (∑ w, b w y)⁻¹, fun w => cu_cls.mul _ (bc w) _ (cu_cls.inv _ sc fun y => (sp y).ne'), fun w y => mul_nonneg (b0 w y) (inv_pos.2 (sp y)).le, fun y => ?_,
    fun w y h => b1 w y (nz w y h), fun y A hA hi w h => b2 w y (nz w y h) A hA hi⟩
  rw [← Finset.sum_mul]; exact mul_inv_cancel₀ (sp y).ne'

end PT4.Dg
