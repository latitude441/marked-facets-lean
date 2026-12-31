/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example after Step 4.g: the numbers 7/2 and 7/10

PRINTED (after Step 4.g): "Example. We follow one coordinate. Suppose that u₁(y) = 0. Then η₄(y) = 7/2 by (4.4), and (4.9) gives χ₄ = 7/10 at each edge l of Γ₀. Conversely, let χ₄ = 7/10 be computed from the forms of the facets H₁, …, H_D, E¹_l, …, E⁴_l in a realization. Then η₄ = (7/5)/(2/5) = 7/2 and u₁ = 2η₄ - 7 = 0. The number χ₄ does not change if a form is multiplied by a positive number or if all forms are changed by one linear bijection. Moreover these facets are seen from both ends of l. This is how the hosts at the two ends will agree on u₁ (Step 4.j)."

HAND PROOF. By (4.4) η = (u + 7)/2, so u = 0 gives 7/2. By (4.9), which is the library theorem `frame_cross` on the brackets of the cuts, χ is an explicit function of η. At η = 7/2 it is 7/10. If it is 7/10, solving for η gives (7/5)/(2/5) = 7/2, and u = 2η - 7 = 0. If the forms are carried by a linear bijection g and multiplied by l_s, a, b, then a bracket is multiplied by (∏ l_s) a b / det g. In χ each of the four forms and the common factor occur as often above as below, so χ does not change.

LEAN. `crossRatio` is the printed quotient of brackets, a bracket being the determinant of H₁, …, H_D and two more forms. `crossRatio_invariant` is the sentence on positive factors and one linear bijection. `crossRatio_seven_tenths` has the forms of the four cuts at an edge from the library (`cut`, with the data `EdgeForms`): u = 0 gives η = 7/2 and χ = 7/10; and for all forms H', e' that arise from them by one linear bijection and positive factors, χ = 7/10 gives η = (7/5)/(2/5) = 7/2 and u = 2η - 7 = 0. The forms of the same facets in a realization arise in this way in the proof of Step 4.i. The last two printed sentences announce Step 4.j, which is the theorem `MarkedFacets.ev2`; they are not stated here.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `crossRatio_invariant` SAME. `crossRatio_seven_tenths` WEAKER: the first half is as printed; the converse is only for forms that arise from the forms at y by one linear bijection and positive factors. Missing: that the forms of each realization are of this kind (a part of Step 4.i). `bracket_change` WEAKER: the rule for one bracket, a step for `crossRatio_invariant`.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open PLM3 PT4.Dm PT4.Fp PT4.Fdm

/-- `χ` of the forms `H_1, …, H_D` and the four forms `E¹, E², E³, Eʳ`: `[E¹,Eʳ][E²,E³] / ([E²,Eʳ][E¹,E³])`, where `[p,p'] = det(H_1, …, H_D, p, p')`. -/
noncomputable def crossRatio {D : ℕ} (H : Fin D → EV (D + 2)) (e₁ e₂ e₃ e : EV (D + 2)) : ℝ :=
  brk H e₁ e * brk H e₂ e₃ / (brk H e₂ e * brk H e₁ e₃)

/-- `[p, p']` when the forms are carried by one linear bijection and multiplied by numbers. -/
theorem bracket_change {D : ℕ} {H H' : Fin D → EV (D + 2)} {p p' q q' : EV (D + 2)} (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) {l : Fin D → ℝ} {a b : ℝ}
    (hH : ∀ s y, H' s ⬝ᵥ g y = l s * (H s ⬝ᵥ y)) (hp : ∀ y, q ⬝ᵥ g y = a * (p ⬝ᵥ y)) (hp' : ∀ y, q' ⬝ᵥ g y = b * (p' ⬝ᵥ y)) :
    brk H' q q' * LinearMap.det g.toLinearMap = (∏ s, l s) * a * b * brk H p p' := by
  unfold brk
  rw [← bk_prod]
  refine br_scale g (bk_all (P := fun i u => ∀ y, u ⬝ᵥ g y = bk l a b i * (bk H p p' i ⬝ᵥ y)) (fun s y => ?_) (fun y => ?_) fun y => ?_)
  · simpa [bk, Fin.snoc_castSucc] using hH s y
  · simpa [bk, Fin.snoc_castSucc, Fin.snoc_last] using hp y
  · simpa [bk, Fin.snoc_last] using hp' y

/-- **After Step 4.g.** "The number `χ₄` does not change if a form is multiplied by a positive number or if all forms are changed by one linear bijection." -/
theorem crossRatio_invariant {D : ℕ} {H H' : Fin D → EV (D + 2)} {e e' : Fin 4 → EV (D + 2)} (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) {l : Fin D → ℝ} {c : Fin 4 → ℝ}
    (hl : ∀ s, 0 < l s) (hc : ∀ i, 0 < c i) (hH : ∀ s y, H' s ⬝ᵥ g y = l s * (H s ⬝ᵥ y)) (he : ∀ i y, e' i ⬝ᵥ g y = c i * (e i ⬝ᵥ y)) :
    crossRatio H' (e' 0) (e' 1) (e' 2) (e' 3) = crossRatio H (e 0) (e 1) (e 2) (e 3) := by
  have d0 : LinearMap.det g.toLinearMap ≠ 0 := g.isUnit_det'.ne_zero
  have L : (∏ s, l s) ≠ 0 := (Finset.prod_pos fun s _ => hl s).ne'
  have k : ∀ i j, brk H' (e' i) (e' j) = (∏ s, l s) * c i * c j * brk H (e i) (e j) / LinearMap.det g.toLinearMap := fun i j => by
    rw [eq_div_iff d0]; exact bracket_change g hH (he i) (he j)
  have c0 := (hc 0).ne'; have c1 := (hc 1).ne'; have c2 := (hc 2).ne'; have c3 := (hc 3).ne'
  unfold crossRatio
  rw [k 0 3, k 1 2, k 1 3, k 0 2]
  rw [show (∏ s, l s) * c 0 * c 3 * brk H (e 0) (e 3) / LinearMap.det g.toLinearMap * ((∏ s, l s) * c 1 * c 2 * brk H (e 1) (e 2) / LinearMap.det g.toLinearMap)
      = ((∏ s, l s) ^ 2 * c 0 * c 1 * c 2 * c 3 / LinearMap.det g.toLinearMap ^ 2) * (brk H (e 0) (e 3) * brk H (e 1) (e 2)) by ring,
    show (∏ s, l s) * c 1 * c 3 * brk H (e 1) (e 3) / LinearMap.det g.toLinearMap * ((∏ s, l s) * c 0 * c 2 * brk H (e 0) (e 2) / LinearMap.det g.toLinearMap)
      = ((∏ s, l s) ^ 2 * c 0 * c 1 * c 2 * c 3 / LinearMap.det g.toLinearMap ^ 2) * (brk H (e 1) (e 3) * brk H (e 0) (e 2)) by ring]
  exact mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ L) c0) c1) c2) c3) (pow_ne_zero _ d0))

variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)} {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- **After Step 4.g**, the example, for the forms of the cuts and for all forms that arise from them by one linear bijection and positive factors. -/
theorem crossRatio_seven_tenths (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    (u m = 0 → eta u (.inr m) = 7 / 2 ∧ crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) = 7 / 10) ∧
    ∀ (H' : Fin D → EV (D + 2)) (e' : Fin 4 → EV (D + 2)) (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (l : Fin D → ℝ) (c : Fin 4 → ℝ), (∀ s, 0 < l s) → (∀ i, 0 < c i) →
      (∀ s y, H' s ⬝ᵥ g y = l s * (H s ⬝ᵥ y)) → (∀ i y, e' i ⬝ᵥ g y = c i * (![E (.inl 0), E (.inl 1), E (.inl 2), E (.inr m)] i ⬝ᵥ y)) →
      crossRatio H' (e' 0) (e' 1) (e' 2) (e' 3) = 7 / 10 → eta u (.inr m) = (7 / 5) / (2 / 5) ∧ eta u (.inr m) = 7 / 2 ∧ u m = 2 * eta u (.inr m) - 7 ∧ u m = 0 := by
  intro E
  obtain ⟨-, -, h1, -, h2⟩ := frame_cross (a := a) F e0 k0 m hu
  have h1 : crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) = eta u (.inr m) / (2 * (eta u (.inr m) - 1)) := h1
  have h2 : eta u (.inr m) = 2 * crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) / (2 * crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) - 1) := h2
  have h3 : eta u (.inr m) = 3 + (u m + 1) / 2 := rfl
  refine ⟨fun h => ?_, fun H' e' g l c hl hc hH he h => ?_⟩
  · have e : eta u (.inr m) = 7 / 2 := by rw [h3, h]; norm_num
    exact ⟨e, by rw [h1, e]; norm_num⟩
  · have := crossRatio_invariant g hl hc hH he
    rw [h] at this
    have this : crossRatio H (E (.inl 0)) (E (.inl 1)) (E (.inl 2)) (E (.inr m)) = 7 / 10 := this.symm
    rw [this] at h2
    have e : eta u (.inr m) = 7 / 2 := by rw [h2]; norm_num
    exact ⟨by rw [e]; norm_num, e, by rw [h3]; ring, by linarith⟩

end MarkedFacets.Remarks
