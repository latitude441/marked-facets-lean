/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity
public import Library.CutLemma.ConvexSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The empty system is good.
The rays are e_i and -e_i; the facet forms of a cell are its own rays. At a wall the new ray is -e_i for a ray e_i of the old cell, so the bend is 2.

Notes on the statements. No cited theorem.

=== STATEMENTS
* `ort_fan`: the fan of the 2^n orthants is a one-table fan in each class F with `FunCls F`.
* `ort_sc`: the sum of the absolute values is strictly convex on it.
* `gd_empty`: a system without cells is good.
* `ort_plf`: the form of the sum of the absolute values on the orthant A
-/

/-! # Marked facets exact: orthants

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

variable {S : Type} {F : Set (S → ℝ)}

theorem wv_cv (hF : FunCls F) {n : ℕ} (w : Fin n × Bool) : CV F fun _ : S => wv (n := n) w := fun a => hF.con _ (by
  unfold wv
  by_cases q : a = w.1
  · subst q; rw [Pi.single_eq_same]; cases w.2 <;> simp only [PT4.Ca.sg] <;> first | exact isAlgebraic_one | exact (isAlgebraic_one).neg
  · rw [Pi.single_eq_of_ne q]; exact isAlgebraic_zero)

/-- the orthant fan is a one-table fan in each class -/
theorem ort_fan (hF : FunCls F) (n : ℕ) : TFan F (fun _ : S => wv (n := n)) wC := by
  have T := wT (n := n) S
  refine ⟨fun A hA => ?_, T.cov, T.fac, T.ftf⟩
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hA
  -- the facet forms of the cell are the rays themselves
  have val : ∀ (f : Fin n) (w : {w // w ∈ wA σ}), (wv (f, σ f) : EV n) ⬝ᵥ wv w.1 = if w.1.1 = f then 1 else 0 := fun f w => by
    rw [PT4.Ca.dv, mA.1 w.2]; simp only [wv]; split_ifs with q
    · subst q; rw [Pi.single_eq_same, sgsg]
    · rw [Pi.single_eq_of_ne q, zero_mul]
  have co : ∀ (f : Fin n) (y : EV n), (wv (f, σ f) : EV n) ⬝ᵥ y = PT4.Ca.sg (σ f) * y f := fun f y => by simp [wv]
  have s0 : ∀ b : Bool, PT4.Ca.sg b ≠ 0 := fun b h => by have := sgsg b; rw [h, zero_mul] at this; exact zero_ne_one this
  refine ⟨Fin n, inferInstance, fun _ f => wv (f, σ f), fun f w => w.1.1 ≠ f, fun y => ⟨fun f w => ?_, ⟨fun i => PT4.Ca.sg (σ i), fun w => ?_⟩, fun f => ⟨⟨(f, σ f), mA.2 rfl⟩, ?_⟩, fun w u hu => ?_, fun f u hu => ?_, fun w w' t e => ?_, fun f g t e => ?_, fun u hu => ?_⟩, fun y f w => ?_, fun w => wv_cv hF _, fun f => wv_cv hF _⟩
  · rw [val]; split_ifs <;> norm_num
  · rw [PT4.Ca.dv, mA.1 w.2, sgsg]; norm_num
  · rw [val, ite_eq_left rfl]; norm_num
  · refine ⟨PT4.Ca.sg (σ w.1.1) * u w.1.1, funext fun j => ?_⟩
    have hw := mA.1 w.2
    by_cases q : j = w.1.1
    · subst q; simp only [wv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hw]; rw [mul_comm (PT4.Ca.sg _) (u _), mul_assoc, sgsg, mul_one]
    · have := hu j (by rw [val, ite_eq_right (Ne.symm q)])
      rw [co] at this
      simp only [wv, Pi.smul_apply]; rw [Pi.single_eq_of_ne q, smul_zero]; exact (mul_eq_zero.1 this).resolve_left (s0 _)
  · refine ⟨PT4.Ca.sg (σ f) * u f, funext fun j => ?_⟩
    by_cases q : j = f
    · subst q; simp only [wv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; rw [mul_comm (PT4.Ca.sg _) (u _), mul_assoc, sgsg, mul_one]
    · have := hu ⟨(j, σ j), mA.2 rfl⟩ (by rw [val, ite_eq_right q])
      rw [PT4.Ca.dv] at this
      simp only [wv, Pi.smul_apply]; rw [Pi.single_eq_of_ne q, smul_zero]; exact (mul_eq_zero.1 this).resolve_right (s0 _)
  · have h1 : w'.1.1 = w.1.1 := by
      by_contra q
      have := congrFun e w'.1.1
      simp only [wv, Pi.smul_apply, Pi.single_eq_same] at this
      rw [Pi.single_eq_of_ne q, smul_zero] at this; exact s0 _ this
    exact Subtype.ext (Prod.ext h1 (by rw [mA.1 w'.2, mA.1 w.2, h1]))
  · by_contra q
    have := congrFun e g
    simp only [wv, Pi.smul_apply, Pi.single_eq_same] at this
    rw [Pi.single_eq_of_ne q, smul_zero] at this; exact s0 _ this
  · exact InS.sub.1 (wIn (fun i => by have := hu i; rwa [co] at this) fun i _ => mA.2 rfl)
  · rw [val]; split_ifs with q
    · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd q h⟩
    · exact ⟨fun _ => q, fun _ => rfl⟩

/-- the form of the sum of the absolute values on the orthant A -/
theorem ort_plf (hF : FunCls F) (n : ℕ) : PLf F (fun _ : S => wv (n := n)) wC fun _ => wp fun _ => 1 :=
  ⟨fun A _ a => hF.con _ (by unfold wp; split_ifs; exacts [isAlgebraic_one, isAlgebraic_one.neg]), (wpP (S := S) fun _ _ => 1).ag⟩

theorem ort_sc (n : ℕ) : SC (fun _ : S => wv (n := n)) wC fun _ => wp fun _ => 1 := fun y A A' h w hw hw' => by
  rw [Jp_eq, wpv _ h.2.1 hw]
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 h.1
  have h1 : (w.1, !w.2) ∈ wA σ := mA.2 (by have : ¬ w.2 = σ w.1 := fun r => hw' (mA.2 r); revert this; cases w.2 <;> cases σ w.1 <;> simp)
  have h2 := wpv (fun _ => 1) h.1 h1
  have h3 : wv (n := n) w = -wv (w.1, !w.2) := by
    funext j; by_cases q : j = w.1
    · subst q; simp only [wv, Pi.neg_apply, Pi.single_eq_same]; rw [sg_not, neg_neg]
    · simp only [wv, Pi.neg_apply]; rw [Pi.single_eq_of_ne q, Pi.single_eq_of_ne q, neg_zero]
  show 0 < 1 - wp (fun _ => 1) (wA σ) ⬝ᵥ wv w
  rw [h3, dotProduct_neg, h2]; norm_num

/-- the empty system is good -/
theorem gd_empty (hF : FunCls F) {n : ℕ} {J : Type} [IsEmpty J] {U : J → Type} [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) : Gd F q :=
  ⟨Fin n × Bool, inferInstance, inferInstance, fun _ => wv, wC, fun _ => wp fun _ => 1, fun j => isEmptyElim j, ort_fan hF n, ort_plf hF n, ort_sc n, ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩, fun j => isEmptyElim j⟩

end PT4.Cbf
