/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.SameFormsStep
public import Library.MarkedFacetsExact.MovingCone
public import Library.MarkedFacetsExact.UniformPartition

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The move lemma.
`move`: make the cone round z small, so that (P) holds; use the step lemma. `move_fan`: g_A is the form of g on the cell A; at a point of A it is the greatest of all these forms, and greater than g_B if the point is not in B. Let m be the mean of all g_A; so g_A > m at each point of A that is not 0. For each y the forms g_A with g_A > m and g_A > g_(a_j) for all j, at z(y) and at z'(y), are not an empty set. The weights rho_A = product of the positive parts of these differences are continuous and semialgebraic, and theta = the mean of the g_A with the weights rho_A has the same properties. On the cell a_j: theta <= g_(a_j). Let l_j satisfy (P) for a. The forms g_(a_j) - m + k l_j, k > 0 small, and theta - m do what `move` asks.

Notes on the statements. The weights are explicit, so no selection is used, and no lower bound for a size.

=== STATEMENTS
* `lt_max`: the form of a cell that contains a is greater at a than the form of a cell that does not
* `some_out`: a vector that is not 0 is outside of some cell
-/

/-! # Marked facets exact: move lemma

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)} {g : S → Finset W → EV n}

/-- the form of a cell that contains a is greater at a than the form of a cell that does not -/
theorem lt_max (T : TFan F v C) (Pg : PLf F v C g) (G : SC v C g) (y : S) {B D : Finset W} (hB : B ∈ C) (hD : D ∈ C) {a : EV n} (ha : InS (v y) B a) (hn : ¬ InS (v y) D a) : g y D ⬝ᵥ a < g y B ⬝ᵥ a := by
  obtain ⟨E, hE, h⟩ := exit T Pg G y hD hn
  exact h.trans_le (le_max T Pg G y hB hE ha)

/-- a vector that is not 0 is outside of some cell -/
theorem some_out (T : TFan F v C) (y : S) {a : EV n} (a0 : a ≠ 0) : ∃ B ∈ C, ¬ InS (v y) B a := by
  by_contra q; push Not at q
  obtain ⟨B, hB, h⟩ := T.cov y (-a)
  obtain ⟨l, hl⟩ := T.pos y hB
  obtain ⟨b, b0, bA, e⟩ := q B hB
  have t0 : ∀ w, 0 ≤ l ⬝ᵥ (b w • v y w) := fun w => by
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 w) (hl w (bA w k)).le
  have h1 : 0 ≤ l ⬝ᵥ (-a) := h.dot fun w hw => (hl w hw).le
  rw [dotProduct_neg] at h1
  have h2 : l ⬝ᵥ a = 0 := le_antisymm (by linarith) (by rw [e, dotProduct_sum]; exact Finset.sum_nonneg fun w _ => t0 w)
  rw [e, dotProduct_sum] at h2
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => t0 w).1 h2
  refine a0 (e.trans (Finset.sum_eq_zero fun w _ => ?_))
  by_cases k : b w = 0
  · rw [k, zero_smul]
  · have := z w (mem_univ w); rw [dotProduct_smul, smul_eq_mul] at this
    exact absurd ((mul_eq_zero.1 this).resolve_left k) (hl w (bA w k)).ne'

end

section

variable {W : Type} [DecidableEq W] {n : ℕ}

noncomputable def wm (C : Finset (Finset W)) (ρ : Finset W → ℝ) (g : Finset W → EV n) : EV n := (∑ A ∈ C, ρ A)⁻¹ • ∑ A ∈ C, ρ A • g A

variable {C : Finset (Finset W)} {ρ : Finset W → ℝ} {g : Finset W → EV n}

theorem wm_dot (x : EV n) : wm C ρ g ⬝ᵥ x = (∑ A ∈ C, ρ A)⁻¹ * ∑ A ∈ C, ρ A * (g A ⬝ᵥ x) := by
  rw [wm, smul_dotProduct, smul_eq_mul, sum_dotProduct]; congr 1; exact Finset.sum_congr rfl fun A _ => by rw [smul_dotProduct, smul_eq_mul]

theorem wm_sub (h : 0 < ∑ A ∈ C, ρ A) (x : EV n) (r : ℝ) : wm C ρ g ⬝ᵥ x - r = (∑ A ∈ C, ρ A)⁻¹ * ∑ A ∈ C, ρ A * (g A ⬝ᵥ x - r) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [wm_dot, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

theorem wm_lt (ρ0 : ∀ A ∈ C, 0 ≤ ρ A) (h : ∃ A ∈ C, 0 < ρ A) {x : EV n} {r : ℝ} (H : ∀ A ∈ C, 0 < ρ A → r < g A ⬝ᵥ x) : r < wm C ρ g ⬝ᵥ x := by
  obtain ⟨A0, hA0, p0⟩ := h
  have s0 : 0 < ∑ A ∈ C, ρ A := Finset.sum_pos' ρ0 ⟨A0, hA0, p0⟩
  rw [← sub_pos, wm_sub s0]
  refine mul_pos (inv_pos.2 s0) (Finset.sum_pos' (fun A hA => ?_) ⟨A0, hA0, mul_pos p0 (sub_pos.2 (H A0 hA0 p0))⟩)
  rcases (ρ0 A hA).eq_or_lt with q | q
  · rw [← q, zero_mul]
  · exact mul_nonneg q.le (sub_pos.2 (H A hA q)).le

theorem wm_le (ρ0 : ∀ A ∈ C, 0 ≤ ρ A) (h : ∃ A ∈ C, 0 < ρ A) {x : EV n} {r : ℝ} (H : ∀ A ∈ C, g A ⬝ᵥ x ≤ r) : wm C ρ g ⬝ᵥ x ≤ r := by
  obtain ⟨A0, hA0, p0⟩ := h
  have s0 : 0 < ∑ A ∈ C, ρ A := Finset.sum_pos' ρ0 ⟨A0, hA0, p0⟩
  rw [← sub_nonpos, wm_sub s0]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 s0).le (Finset.sum_nonpos fun A hA => mul_nonpos_of_nonneg_of_nonpos (ρ0 A hA) (sub_nonpos.2 (H A hA)))

theorem wm_cv {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {ρ : S → Finset W → ℝ} {g : S → Finset W → EV n} (hρ : ∀ A ∈ C, (fun y => ρ y A) ∈ F) (hg : ∀ A ∈ C, CV F fun y => g y A) (s0 : ∀ y, 0 < ∑ A ∈ C, ρ y A) : CV F fun y => wm C (ρ y) (g y) := fun a => by
  have h1 : (fun y => ∑ A ∈ C, ρ y A) ∈ F := cls_sum hF C _ hρ
  have h2 : (fun y => ∑ A ∈ C, ρ y A * g y A a) ∈ F := cls_sum hF C (fun A y => ρ y A * g y A a) fun A hA => hF.mul _ (hρ A hA) _ (hg A hA a)
  have := hF.mul _ (hF.inv _ h1 fun y => (s0 y).ne') _ h2
  have e : (fun y => wm C (ρ y) (g y) a) = fun y => (∑ A ∈ C, ρ y A)⁻¹ * ∑ A ∈ C, ρ y A * g y A a := funext fun y => by
    simp only [wm, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [e]; exact this

end

end PT4.Cbf
