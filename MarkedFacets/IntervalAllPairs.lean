/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.IntervalReason

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) With u = (c, 0, 0) and |q_v|^2 = 3 the value of l_2 at the vertex (u + q_v/10, 1 + <u, q_v>/5) of F_2(u) is 1 + <u, q_v>/5 - 2|u|^2 - <u, q_v>/5 + 2|u|^2 - 1 = 0 (`second_form`).
(2) c_0 = (1 + sqrt 201)/20 is the root of 10c^2 - c - 5 between 3/4 and 4/5, and 10c^2 - c - 5 = (c - c_0)(10(c + c_0) - 1); so the interval is c_0 < c < 2.
(3) On F_1 the form l_0 is 4 and l_2 is 2c^2 - 1 - c/5 at the vertices 0, 1 and 2c^2 - 1 + c/5 at the vertices 2, 3. At c_0 the first number is 0 and the second is positive.
(4) For a in {0, 1} and b in {2, 3} the number l_2(a)l_0(b)/(l_2(b)l_0(a)) is (2c^2 - 1 - c/5)/(2c^2 - 1 + c/5), at most 13(c - c_0), for one choice of the forms, so for each choice (`ratio_invariant`). It tends to 0.
(5) That the family is regular and not bounded is `interval_not_bounded` in Definitions.lean; its proof is this reason together with the lower bound on a compact set.

=== FIDELITY
Printed: "An example of a family that is not bounded is the family $F_0,F_1,F_2(u)$ of \eqref{eq:ex2} with $u=(c,0,0)$ over the interval on which $10c^2-c-5>0$ and $0<c<2$. Here $\ell_2=t-2\langle u,x\rangle+2|u|^2-1$ is the form
that vanishes on $F_2(u)$. At the vertices of $F_1$ it is $2c^2-1\pm\frac c5$. So the condition $10c^2-c-5>0$ says that $\ell_2$ is positive on $F_1$, and at the left end of the interval the hyperplane of $F_2(u)$ reaches an edge of $F_1$. For a vertex $a$ on this edge and a vertex $b$ off it the
number $\ell_2(a)\ell_0(b)/(\ell_2(b)\ell_0(a))$ tends to $0$. It does not change under linear bijections and positive factors, and on a compact set of systems it has a positive lower bound."
Lean: `second_form`: l_2 has the printed formula and is 0 on F_2(u), for every real c. `interval_reason_all_pairs`: the interval is c_0 < c < 2; for each c of it the three tetrahedra are a system and l_0, l_1, l_2 are its position
forms; at c_0 the form l_2 is 0 at exactly the vertices 0, 1 of the
tetrahedron F_1, the ends of an edge, and is not negative on F_1; for all four pairs (a, b), a on the edge and b off it, and each choice of the position forms the number is in (0, delta) for all c of the interval near c_0; and the
family is not bounded. The values 2c^2 - 1 -+ c/5 are `ray_values`, the invariance
is `ratio_invariant` and the lower bound is `ratio_bound`, all in IntervalReason.lean. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `second_form` SAME. `interval_reason_all_pairs` SAME; the invariance and
the lower bound are not in it, they are `ratio_invariant` and `ratio_bound`.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Definitions

/-- `ℓ₂(1, x, t) = t - 2⟨u, x⟩ + 2|u|² - 1` with `u = (c, 0, 0)`, and it is `0` at each vertex of `F₂(u)`, for every `c`. -/
theorem second_form (c : ℝ) : (∀ (x : Fin 3 → ℝ) (t : ℝ), rayForms c 2 ⬝ᵥ hom ![x 0, x 1, x 2, t] = t - 2 * (![c, 0, 0] ⬝ᵥ x) + 2 * (![c, 0, 0] ⬝ᵥ ![c, 0, 0]) - 1) ∧
    ∀ v, rayForms c 2 ⬝ᵥ three ![c, 0, 0] 2 v = 0 := by
  constructor
  · intro x t; simp [rayForms, hom, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]; ring
  · intro v; fin_cases v <;> simp [rayForms, three, threePoints, hom, q, uq, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three] <;> ring

/-- **Section 11, the family that is not bounded, with the printed reason, for all vertex pairs.** -/
theorem interval_reason_all_pairs : let c₀ : ℝ := (1 + √201) / 20
    let N : ℝ → (Fin 3 → Fin 5 → ℝ) → Fin 4 → Fin 4 → ℝ := fun c l a b => l 2 ⬝ᵥ three ![c, 0, 0] 1 a * l 0 ⬝ᵥ three ![c, 0, 0] 1 b / (l 2 ⬝ᵥ three ![c, 0, 0] 1 b * l 0 ⬝ᵥ three ![c, 0, 0] 1 a)
    (∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval ↔ c₀ < c ∧ c < 2) ∧
    (∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval → IsSystem allFaces (three ![c, 0, 0]) ∧ ArePositionForms (three ![c, 0, 0]) (rayForms c)) ∧
    (∀ v, rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 v = 0 ↔ v = 0 ∨ v = 1) ∧ (∀ v, 0 ≤ rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 v) ∧
    (∀ δ : ℝ, 0 < δ → ∃ c₁, c₀ < c₁ ∧ ∀ c, c₀ < c → c < c₁ → (fun _ : Fin 1 => c) ∈ interval ∧ ∀ l, ArePositionForms (three ![c, 0, 0]) l →
      ∀ a b : Fin 4, (a = 0 ∨ a = 1) → ¬ (b = 0 ∨ b = 1) → 0 < N c l a b ∧ N c l a b < δ) ∧
    ¬ IsBounded (S := interval) allFaces fun c => three ![c.1 0, 0, 0] := by
  intro c₀ N
  have r2 : √201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ √201 := Real.sqrt_nonneg _
  have r1 : 14 < √201 := by nlinarith
  have r3 : √201 < 15 := by nlinarith
  have hc : 10 * c₀ ^ 2 - c₀ - 5 = 0 := by simp only [c₀]; linear_combination r2 / 40
  have a0 : 3 / 4 ≤ c₀ := by simp only [c₀]; linarith
  have a1 : c₀ ≤ 4 / 5 := by simp only [c₀]; linarith
  have fac : ∀ c, 10 * c ^ 2 - c - 5 = (c - c₀) * (10 * (c + c₀) - 1) := fun c => by linear_combination hc
  have side : ∀ c, 0 < c → (0 < 10 * c ^ 2 - c - 5 ↔ c₀ < c) := fun c h => by
    have : 0 < 10 * (c + c₀) - 1 := by linarith
    rw [fac, mul_pos_iff_of_pos_right this, sub_pos]
  have mem : ∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval ↔ c₀ < c ∧ c < 2 := fun c => by
    show (0 < 10 * c ^ 2 - c - 5 ∧ 0 < c ∧ c < 2) ↔ _
    exact ⟨fun h => ⟨(side c h.2.1).1 h.1, h.2.2⟩, fun h => ⟨(side c (by linarith [h.1])).2 h.1, by linarith [h.1], h.2⟩⟩
  have sys : ∀ c : ℝ, (fun _ : Fin 1 => c) ∈ interval → IsSystem allFaces (three ![c, 0, 0]) ∧ ArePositionForms (three ![c, 0, 0]) (rayForms c) := fun c h =>
    ⟨interval_not_bounded.1.2 ⟨fun _ => c, h⟩, ray_forms h⟩
  obtain ⟨-, v2⟩ := ray_values c₀
  have p : 0 < 2 * c₀ ^ 2 - 1 + c₀ / 5 := by linarith
  have z : 2 * c₀ ^ 2 - 1 - c₀ / 5 = 0 := by linarith
  refine ⟨mem, sys, fun v => ?_, fun v => ?_, fun δ δ0 => ⟨min 1 (c₀ + δ / 100), lt_min (by linarith) (by linarith), fun c h1 h2 => ?_⟩, interval_not_bounded.2⟩
  · rw [v2]; fin_cases v <;> simp [z, p.ne']
  · rw [v2]; fin_cases v <;> simp [z, p.le]
  have c1 : c < 1 := h2.trans_le (min_le_left _ _)
  have c2 : c - c₀ < δ / 100 := by have := h2.trans_le (min_le_right _ _); linarith
  have cm := (mem c).2 ⟨h1, by linarith⟩
  have cm' : 0 < 10 * c ^ 2 - c - 5 := cm.1
  refine ⟨cm, fun l hl a b ha hb => ?_⟩
  obtain ⟨sy, rF⟩ := sys c cm
  have := ratio_invariant sy hl rF (LinearEquiv.refl ℝ _) (fun _ _ => 1) (fun j v => ⟨one_pos, by simp⟩) (i := 1) (j := 2) (k := 0) (by decide) (by decide) a b
  simp only [N]
  rw [this]
  obtain ⟨w0, w2⟩ := ray_values c
  have ea : rayForms c 2 ⬝ᵥ three ![c, 0, 0] 1 a = 2 * c ^ 2 - 1 - c / 5 := by rw [w2]; rcases ha with rfl | rfl <;> rfl
  have eb : rayForms c 2 ⬝ᵥ three ![c, 0, 0] 1 b = 2 * c ^ 2 - 1 + c / 5 := by
    rw [w2]; fin_cases b
    · exact absurd (.inl rfl) hb
    · exact absurd (.inr rfl) hb
    · rfl
    · rfl
  rw [w0, w0, ea, eb]
  have n1 : 0 < 2 * c ^ 2 - 1 - c / 5 := by linarith
  have n2 : 3 / 10 ≤ 2 * c ^ 2 - 1 + c / 5 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [mul_div_mul_right _ _ (by norm_num : (4 : ℝ) ≠ 0), div_lt_iff₀ (by linarith)]
  have f := fac c
  have : 10 * c ^ 2 - c - 5 ≤ (c - c₀) * 19 := by rw [f]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left n2 δ0.le]

end MarkedFacets.Remarks
