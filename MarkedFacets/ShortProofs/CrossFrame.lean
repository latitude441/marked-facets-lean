/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.StarFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. l is an edge of Γ_0 with ends v, w, and [p, p'] = det(H_1, …, H_D, p, p') for two forms p, p' on E. Then [E^r, E^(r')] = λ (η_(r') - η_r)
with a number λ ≠ 0 that does not depend on r, r'. So for r > 3 the cross-ratio χ_r is η_r / (2(η_r - 1)), and η_r = 2χ_r / (2χ_r - 1). A linear
bijection of E* for which all H_s and all E^r are eigenvectors is a multiple of the identity.

The bracket. The forms H_1, …, H_D are independent and are 0 at v and w. The forms 1 and θ have the values (1, 1) and (0, 1) at (v, w). So H_1, …,
H_D, 1, θ are independent, and [1, θ] ≠ 0. The bracket is linear in each entry, it is alternating, and it is 0 if an entry is one of the H_s. The cut
is E^r = Σ_s a^r_s H_s - ε(1 + κ η_r θ). Put this in: only the terms with 1 and θ stay, and [E^r, E^(r')] = ε² κ [1, θ] (η_(r') - η_r). So λ = ε² κ
[1, θ], and λ ≠ 0.

The cross-ratio. By construction η_1, η_2, η_3 are 0, 1, 2. So χ_r = (η_r · 1) / ((η_r - 1) · 2); the factor λ² cancels. Here η_r ≥ 3 for r > 3, so
all denominators are not 0. Solve for η_r: 2χ_r - 1 = 1/(η_r - 1) ≠ 0, and η_r = 2χ_r/(2χ_r - 1).

The bijection. The forms H_1, …, H_D, E^1, E^2 are a basis of E*, because [E^1, E^2] = λ ≠ 0. As η_1, η_2, η_3 are 0, 1, 2, the parts with 1 and θ
cancel in E^3 - 2E^2 + E^1, and E^3 = 2E^2 - E^1 + Σ_s (a^3_s - 2a^2_s + a^1_s) H_s. By condition (B) of Step 4.d no coordinate of E^3 in this basis
is 0. Let the bijection have the eigenvalue c on E^3 and c_i on the i-th basis vector. Compare the coordinates of the image of E^3: c_i times the
coordinate is c times the coordinate, so c_i = c for all i. So the bijection is c times the identity.

=== STATEMENTS
* frame_bracket_short : for the forms of an edge (`EdgeForms`: D independent forms that are 0 at v and w, the form 1, and θ with θ(v) = 0, θ(w) = 1),
  ε > 0 and κ > 0 there is λ ≠ 0 with [E^r, E^(r')] = λ (η_(r') - η_r) for all r, r'. First sentence of the paper's step, no difference.
* frame_cross_short : for r > 3 and the paper's bound -1 ≤ u_m, the printed formula (4.9) in both directions; the denominators are proved to be not 0.
  No difference.
* st_frame_eigen : if no a^1_s - 2a^2_s + a^3_s is 0 and all H_s and E^r are eigenvectors of a linear bijection of the space of forms, the bijection
  is a multiple of the identity. Condition (B) of Step 4.d is written as a hypothesis, as the paper uses it. No other difference.
* st_frame : the first two sentences together, a step to the first two theorems.
-/

open Module Matrix PT4.Dm PT4.Fp PT4.Fdm PLM3

namespace MarkedFacetsShort.CrossFrame

variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- the bracket is 0 if the second form is one of the `H_s` -/
theorem brk_H (p : EV (D + 2)) (s : Fin D) : brk H p (H s) = 0 := by
  unfold brk br
  refine Matrix.det_zero_of_row_eq (i := s.castSucc.castSucc) (j := Fin.last (D + 1)) (Fin.castSucc_lt_last _).ne ?_
  funext j; simp [bk]

/-- the bracket as a linear form in its second entry -/
theorem brk_lin (p : EV (D + 2)) (d : Fin D → ℝ) (q q' : EV (D + 2)) (e k : ℝ) :
    brk H p (∑ s, d s • H s - e • (q + k • q')) = -e * (brk H p q + k * brk H p q') := by
  have z : ∀ s, aF (Fin.snoc H p) ⬝ᵥ H s = 0 := fun s => by rw [← bk_lin]; exact brk_H p s
  unfold brk
  simp only [bk_lin, dotProduct_sub, dotProduct_sum, dotProduct_smul, dotProduct_add, z, smul_eq_mul, mul_zero, Finset.sum_const_zero]
  ring

theorem brk_swap (p q : EV (D + 2)) : brk H q p = -brk H p q := bk_swap H p q

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_frame (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) :
    (∃ lam : ℝ, lam ≠ 0 ∧ ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = lam * (eta u r' - eta u r)) ∧
    ∀ m : μ, -1 ≤ u m →
      let E := cut a ε κ u H S θ
      let χ := brk H (E (.inl 0)) (E (.inr m)) * brk H (E (.inl 1)) (E (.inl 2)) / (brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)))
      let η := eta u (.inr m)
      brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 ∧ 2 * (η - 1) ≠ 0 ∧ χ = η / (2 * (η - 1)) ∧ 2 * χ - 1 ≠ 0 ∧ η = 2 * χ / (2 * χ - 1) := by
  have key : ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = ε ^ 2 * κ * brk H S θ * (eta u r' - eta u r) := fun r r' => by
    have z : ∀ p, brk H p p = 0 := fun p => by have := brk_swap (H := H) p p; linarith
    have c2 : ∀ p r, brk H p (cut a ε κ u H S θ r) = -ε * (brk H p S + κ * eta u r * brk H p θ) := fun p r => brk_lin _ _ _ _ _ _
    rw [c2, brk_swap S, brk_swap θ, c2, c2, z, z, brk_swap S θ]; ring
  have ln : ε ^ 2 * κ * brk H S θ ≠ 0 := mul_ne_zero (by positivity) F.br_ne
  refine ⟨⟨_, ln, key⟩, fun m hu => ?_⟩
  intro E χ η
  have h3 : 3 ≤ η := by show 3 ≤ 3 + (u m + 1) / 2; linarith
  have q0 : eta u (.inl 0) = 0 := rfl
  have q1 : eta u (.inl 1) = 1 := rfl
  have q2 : eta u (.inl 2) = 2 := rfl
  have n1 : η - 1 ≠ 0 := by intro k; linarith
  generalize ε ^ 2 * κ * brk H S θ = l at key ln
  have b1 : brk H (E (.inl 0)) (E (.inr m)) = l * η := by rw [key, q0, sub_zero]
  have b2 : brk H (E (.inl 1)) (E (.inl 2)) = l := by rw [key, q1, q2]; ring
  have b3 : brk H (E (.inl 1)) (E (.inr m)) = l * (η - 1) := by rw [key, q1]
  have b4 : brk H (E (.inl 0)) (E (.inl 2)) = l * 2 := by rw [key, q0, q2]; ring
  have c : χ = η / (2 * (η - 1)) := by
    show _ * _ / (_ * _) = _
    rw [b1, b2, b3, b4]; field_simp
  have d : 2 * χ - 1 = 1 / (η - 1) := by rw [c]; field_simp; ring
  refine ⟨by rw [b3, b4]; exact mul_ne_zero (mul_ne_zero ln n1) (mul_ne_zero ln two_ne_zero), mul_ne_zero two_ne_zero n1, c, by rw [d]; exact one_div_ne_zero n1, ?_⟩
  rw [d, c]; field_simp

/-- the eigenbasis `H_1, .., H_D, E^1, E^2` -/
theorem eig_ind (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) {d : Fin D → ℝ} {x y : ℝ}
    (h : ∑ s, d s • H s + x • cut a ε κ u H S θ (.inl 0) + y • cut a ε κ u H S θ (.inl 1) = 0) : d = 0 ∧ x = 0 ∧ y = 0 := by
  have q0 : eta u (.inl 0) = 0 := rfl
  have q1 : eta u (.inl 1) = 1 := rfl
  have a1 := congrArg (· ⬝ᵥ v) h
  have a2 := congrArg (· ⬝ᵥ w) h
  simp only [cut, q0, q1, add_dotProduct, sub_dotProduct, sum_dotProduct, smul_dotProduct, F.hv, F.hw, F.Sv, F.Sw, F.tv, F.tw, zero_dotProduct, smul_eq_mul, mul_zero, Finset.sum_const_zero, mul_one, zero_add, add_zero, zero_sub, mul_neg] at a1 a2
  have y0 : y = 0 := by
    have : y * (ε * κ) = 0 := by linear_combination a1 - a2
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  subst y0
  have x0 : x = 0 := by
    have : x * ε = 0 := by linear_combination -a1
    exact (mul_eq_zero.1 this).resolve_right e0.ne'
  subst x0
  exact ⟨F.ind d (by simpa using h), rfl, rfl⟩

theorem eig_span (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (z : EV (D + 2)) :
    ∃ (d : Fin D → ℝ) (x y : ℝ), z = ∑ s, d s • H s + x • cut a ε κ u H S θ (.inl 0) + y • cut a ε κ u H S θ (.inl 1) := by
  let g : Option (Option (Fin D)) → EV (D + 2) := fun o => o.elim (cut a ε κ u H S θ (.inl 1)) fun o => o.elim (cut a ε κ u H S θ (.inl 0)) H
  have li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fintype.sum_option, g, Option.elim] at hc
    obtain ⟨a1, a2, a3⟩ := eig_ind (a := a) (u := u) F e0 k0 (d := fun s => c (some (some s))) (x := c (some none)) (y := c none) (by rw [← hc]; abel)
    rintro (_ | _ | s)
    exacts [a3, a2, congrFun a1 s]
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℝ (Set.range g) := by rw [sp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  refine ⟨fun s => c (some (some s)), c (some none), c none, ?_⟩
  rw [← hc]; simp only [Fintype.sum_option, g, Option.elim]; abel

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_frame_eigen (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (hB : ∀ s, a (.inl 0) s - 2 * a (.inl 1) s + a (.inl 2) s ≠ 0) (A : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h1 : ∀ s, ∃ c : ℝ, A (H s) = c • H s) (h2 : ∀ r, ∃ c : ℝ, A (cut a ε κ u H S θ r) = c • cut a ε κ u H S θ r) : ∃ c : ℝ, ∀ z, A z = c • z := by
  choose c hc using h1
  choose m hm using h2
  set E := cut a ε κ u H S θ with hE
  have q0 : eta u (.inl 0) = 0 := rfl
  have q1 : eta u (.inl 1) = 1 := rfl
  have q2 : eta u (.inl 2) = 2 := rfl
  have e3 : E (.inl 2) = ∑ s, (a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) • H s + (-1 : ℝ) • E (.inl 0) + (2 : ℝ) • E (.inl 1) := by
    have : ∑ s, (a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) • H s = ∑ s, a (.inl 2) s • H s - (2 : ℝ) • ∑ s, a (.inl 1) s • H s + ∑ s, a (.inl 0) s • H s := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by module
    rw [this]; simp only [hE, cut, q0, q1, q2]; module
  have k := hm (.inl 2)
  have cmp : ∑ s, ((a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) * (c s - m (.inl 2))) • H s + (-1 * (m (.inl 0) - m (.inl 2))) • E (.inl 0) + (2 * (m (.inl 1) - m (.inl 2))) • E (.inl 1) = 0 := by
    have k' := k
    rw [e3, map_add, map_add, map_sum, map_smul, map_smul, hm, hm] at k'
    simp only [map_smul, hc] at k'
    have : ∑ s, ((a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) * (c s - m (.inl 2))) • H s =
        ∑ s, (a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) • c s • H s - m (.inl 2) • ∑ s, (a (.inl 2) s - 2 * a (.inl 1) s + a (.inl 0) s) • H s := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by module
    rw [this]; linear_combination (norm := module) k'
  obtain ⟨b1, b2, b3⟩ := eig_ind F e0 k0 cmp
  have m0 : m (.inl 0) = m (.inl 2) := by linarith
  have m1 : m (.inl 1) = m (.inl 2) := by linarith
  have cs : ∀ s, c s = m (.inl 2) := fun s => by
    have := congrFun b1 s
    linarith [(mul_eq_zero.1 this).resolve_left (by have := hB s; intro k; apply this; linarith)]
  refine ⟨m (.inl 2), fun z => ?_⟩
  obtain ⟨d, x, y, hz⟩ := eig_span (a := a) (u := u) F e0 k0 z
  rw [hz, map_add, map_add, map_sum, map_smul, map_smul, ← hE, hm, hm, m0, m1, smul_add, smul_add, Finset.smul_sum]
  simp only [map_smul, hc, cs, smul_comm _ (m (.inl 2))]

/-- the bracket, first sentence -/
theorem frame_bracket_short (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = lam * (eta u r' - eta u r) :=
  (st_frame F e0 k0).1

/-- the cross-ratio, second sentence -/
theorem frame_cross_short (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    let χ := brk H (E (.inl 0)) (E (.inr m)) * brk H (E (.inl 1)) (E (.inl 2)) / (brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)))
    let η := eta u (.inr m)
    brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 ∧ 2 * (η - 1) ≠ 0 ∧ χ = η / (2 * (η - 1)) ∧ 2 * χ - 1 ≠ 0 ∧ η = 2 * χ / (2 * χ - 1) :=
  (st_frame (a := a) F e0 k0).2 m hu

end MarkedFacetsShort.CrossFrame
