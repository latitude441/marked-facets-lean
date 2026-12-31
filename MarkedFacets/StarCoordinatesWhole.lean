/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StarCoordinatesRegular

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A.5, coordinates for stars: the whole passage in one theorem

`star_coordinates_whole` states in one theorem what `star_coordinates_near` (StarCoordinatesRational.lean) and `star_coordinates_regular` (StarCoordinatesRegular.lean) state apart, for one and the same choice of the rational coordinates, and it adds the last printed sentence: a multiple of `h` added to `p_i` changes only `s_i`.

The definitions and the steps up to `lambda_regular` are in StarCoordinatesRegular.lean.
"Regular" is stated as: a quotient of two polynomials with rational coefficients whose denominator is not `0`.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `star_coordinates_whole` STRONGER: every clause of the passage. `add_multiple` SAME as its sentence.
-/

open Module Matrix Topology Filter PaperM MvPolynomial

namespace MarkedFacets.Marked

variable {r : ℕ} {I : Type}

/-- **A multiple of `h` added to `p_i` changes only `s_i`.** Let `B` be a linear bijection onto `ℝ^{r+5}` with `h(B(c,f,t)) = -t·e`, and `p ∘ B = a (c + m·f + s t)` with `a ≠ 0`. For each number `k`, `(p + k h) ∘ B = a (c + m·f + (s - k e/a) t)`, and `a`, `m`, `s - k e/a` are the only numbers with this property.

Printed: "If we add a multiple of `h` to `p_i`, only `s_i°` changes."
Hand proof: `k h(B(c,f,t)) = -k e t = a (-k e/a) t`. For the uniqueness take the values at `(1,0,0)`, at the unit vectors of `f` and at `(0,0,1)`.
Fidelity: a step for `star_coordinates_whole`, where `e = -h(u₀) > 0`; for `h` scaled by `h(u₀) = -1`, `e = 1`. -/
theorem add_multiple {h p : Sp r →L[ℝ] ℝ} {B : ℝ × FV r × ℝ → Sp r} {e a s : ℝ} {m : FV r} (hB : ∀ v, h (B v) = -v.2.2 * e) (a0 : a ≠ 0)
    (hp : ∀ v, p (B v) = a * (v.1 + dt m v.2.1 + s * v.2.2)) (k : ℝ) :
    (∀ v, (p + k • h) (B v) = a * (v.1 + dt m v.2.1 + (s - k * e / a) * v.2.2)) ∧
      ∀ (a' : ℝ) (m' : FV r) (s' : ℝ), (∀ v, (p + k • h) (B v) = a' * (v.1 + dt m' v.2.1 + s' * v.2.2)) → a' = a ∧ m' = m ∧ s' = s - k * e / a := by
  have main : ∀ v, (p + k • h) (B v) = a * (v.1 + dt m v.2.1 + (s - k * e / a) * v.2.2) := fun v => by
    have : (p + k • h) (B v) = p (B v) + k * h (B v) := rfl
    rw [this, hB, hp]; field_simp; ring
  refine ⟨main, fun a' m' s' q => ?_⟩
  have z : ∀ n : FV r, dt n 0 = 0 := fun n => by simp [dt]
  have E : ∀ v : ℝ × FV r × ℝ, a' * (v.1 + dt m' v.2.1 + s' * v.2.2) = a * (v.1 + dt m v.2.1 + (s - k * e / a) * v.2.2) := fun v => (q v).symm.trans (main v)
  have aa : a' = a := by have := E (1, 0, 0); simpa [z] using this
  subst aa
  have E' : ∀ v : ℝ × FV r × ℝ, v.1 + dt m' v.2.1 + s' * v.2.2 = v.1 + dt m v.2.1 + (s - k * e / a') * v.2.2 := fun v => mul_left_cancel₀ a0 (E v)
  refine ⟨rfl, Prod.ext (funext fun l => ?_) (funext fun j => ?_), ?_⟩
  · have d : ∀ n : FV r, dt n (Pi.single l 1, 0) = n.1 l := fun n => by fin_cases l <;> simp [dt]
    have := E' (0, (Pi.single l 1, 0), 0)
    simpa [d] using this
  · have d : ∀ n : FV r, dt n (0, Pi.single j 1) = n.2 j := fun n => by simp [dt, Pi.single_apply]
    have := E' (0, (0, Pi.single j 1), 0)
    simpa [d] using this
  · have := E' (0, 0, 1); simpa [z] using this

/-- **Coordinates for stars, the whole passage.** Let `(h⁰; p¹)` be a star in `ℝ^{r+5}`. There are rational columns `g` (the vector `u₀ = g (inl 1)` and the coordinates `(c, f)` of `E₀`) and polynomials with rational coefficients, chosen once, such that for all lists of forms `(h; p)` near `(h⁰; p¹)`:
(1) `h(u₀) < 0`, `p_i(u₀) > 0` and `u₀ ∉ E₀`; (2) the entries of `B_h` are `P/Q` with `Q = -h(u₀) ≠ 0`; (3) `B_h` is a linear bijection, `h ∘ B_h = -t` for `h` scaled by `h(u₀) = -1`, and `p_i ∘ B_h = a_i (c + m^i·f + s_i t)` with `a_i > 0`, `s_i > 0`, `m^i_1 ≠ 0`;
(4) each point `y ≠ 0` of the cone `Φ = {h = 0, p ≥ 0}` has `c(y) > 0`, and the point `c = 1, f = 0` is in the interior of `Φ` in `ker h`; (5) `m^i`, `s_i` are quotients of polynomials in the coefficients of `h`, `p` with a denominator that is not `0`;
(6) for all numbers `k_i`, the forms `p_i + k_i h` have in the same coordinates the same `a_i`, `m^i`, and `s_i + k_i h(u₀)/a_i` in place of `s_i`.

Printed: "Choose a vector `u₀ ∈ E` with rational coordinates, `h⁰(u₀) < 0` and `p¹_i(u₀) > 0`, and a rational hyperplane `E₀` of `E` with `u₀ ∉ E₀`. By the definition of a star some vector satisfies these inequalities, and they are strict, so a rational one does too. For `h` near `h⁰`, scaled by `h(u₀) = -1`, the map `e ↦ e + h(e)u₀` takes `E₀` to `ker h`. On `E₀` we take rational linear coordinates `(c,f)`, `f ∈ ℝ^{r+3}`, such that for `h⁰` the cone `Φ` lies in `c > 0` apart from its apex and contains the point `c=1, f=0` in its interior. Let `e ∈ E₀` be the point with the coordinates `(c,f)`. Then `B_h(c,f,t) = e + h(e)u₀ + tu₀` is a linear bijection `ℝ × ℝ^{r+3} × ℝ → E` that depends regularly on `h`, and for a star `(h;p)` near `(h⁰;p¹)`, with a suitable positive factor at each `p_i`, `h ∘ B_h = -t`, `p_i ∘ B_h = c + m^i·f + s_i° t`, `m^i ∈ ℝ^{r+3}`, `s_i° > 0`. After a rational linear change of `f` we have `m^i_1 ≠ 0` for all `i`. So the star is given by `h` and `λ = (m^i, s_i°)`, up to positive factors, and `λ` is a regular function of the coefficients. Let `λ¹` belong to `(h⁰;p¹)`. If we add a multiple of `h` to `p_i`, only `s_i°` changes."

Hand proof: `star_coordinates_near` gives rational columns `g` with (1), (3) and (4), where the point `c = 1, f = 0` is `y₁ = B(1,0,0) ∈ ker h` with `p_i(y₁) > 0` for all `i`. The set of `y ∈ ker h` with all `p_i(y) > 0` is open (finitely many continuous forms), contains `y₁` and is in `Φ`; so `y₁` is an interior point. (2) and (5) are `Bh_regular` and `lambda_regular` for these columns. (6) is `add_multiple` with `e = -h(u₀)`.

Fidelity:
* `E` is `ℝ^{r+5}`, a rational point has rational coordinates, and the coefficients of a form are its values at the standard basis. `Bh` is the printed formula with `h` divided by `-h(u₀)`, so `h` itself is not scaled.
* the star is any star with `d = r + 4` (`IsStar`), not only the star of the host theorem; the finite set `I` names its forms. The conclusions hold for all lists of forms near `(h⁰; p¹)`, also those that are not stars, and the two clauses on `Φ` for all of them, so in particular for `h⁰` with `p¹`.
* "apart from its apex": `y ≠ 0`. `c(y)` is the first coordinate of `B_h⁻¹(y)`; on `ker h` the coordinate `t` is `0`, so `(c, f)` are the coordinates of `E₀` moved by `e ↦ e + h(e)u₀`. "Interior": the topological interior in the space `ker h`, in which the cone `Φ` lies.
* "regular" is a quotient of polynomials with rational coefficients with a denominator that is not `0`; for `B_h` it is stated for the matrix entries in the basis `bas` and the standard basis.
* the printed "suitable positive factor" is `1/a_i`. The linear change of `f` that gives `m^i_1 ≠ 0` is part of the choice of `g`.
* "only `s_i°` changes": clause (6) gives the new numbers and says that they are the only ones; `B_h` does not change because `h` does not. With `k = 0` it says that `λ` is determined by `(h; p)`.
* that `λ` with `h` gives back the star up to positive factors is read from the formula for `p_i ∘ B_h`, as `B_h` is a bijection. The next printed sentences (the vertices `f_ν`) are not stated here. -/
theorem star_coordinates_whole [Fintype I] {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ) (N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ),
        ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1),
          (x.1 (g (.inl 1)) < 0 ∧ (∀ i, 0 < x.2 i (g (.inl 1))) ∧ g (.inl 1) ∉ Set.range (iot g)) ∧
          (aeval (coef x.1) Q = -x.1 (g (.inl 1)) ∧ aeval (coef x.1) Q ≠ 0 ∧ ∀ c j, Bh x.1 g (bas c) j = aeval (coef x.1) (P c j) / aeval (coef x.1) Q) ∧
          ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ),
            ((∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
              (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ ∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
            ((∀ y, y ≠ 0 → x.1 y = 0 → (∀ i, 0 ≤ x.2 i y) → 0 < (B.symm y).1) ∧
              ∃ k1 : B (1, 0, 0) ∈ LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ), (⟨B (1, 0, 0), k1⟩ : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ)) ∈ interior {y : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ) | ∀ i, 0 ≤ x.2 i (y : Sp r)}) ∧
            (∀ i, aeval (coefs x.1 x.2) (N i (.inl 0)) ≠ 0 ∧
              (∀ k, (m i).1 k = aeval (coefs x.1 x.2) (N i (.inr (.inl k))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              (∀ j, (m i).2 j = aeval (coefs x.1 x.2) (N i (.inr (.inr j))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              s i = aeval (coefs x.1 x.2) (N i (.inl 1)) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
            ∀ (k : I → ℝ) (i : I), (∀ v, (x.2 i + k i • x.1) (B v) = a i * (v.1 + dt (m i) v.2.1 + (s i + k i * x.1 (g (.inl 1)) / a i) * v.2.2)) ∧
              ∀ (a' : ℝ) (m' : FV r) (s' : ℝ), (∀ v, (x.2 i + k i • x.1) (B v) = a' * (v.1 + dt m' v.2.1 + s' * v.2.2)) →
                a' = a i ∧ m' = m i ∧ s' = s i + k i * x.1 (g (.inl 1)) / a i := by
  obtain ⟨q, g, hg, ev⟩ := star_coordinates_near S
  obtain ⟨P, Q, hPQ⟩ := Bh_regular q g hg
  obtain ⟨N, hN⟩ := lambda_regular (I := I) q g hg
  refine ⟨q, g, hg, P, Q, N, ev.mono fun x hx => ?_⟩
  obtain ⟨c1, c2, c3, B, a, m, s, B1, B2, B3, B4, B5, B6, B7⟩ := hx
  obtain ⟨Qv, Pv⟩ := hPQ x.1
  have q0 : aeval (coef x.1) Q ≠ 0 := by rw [Qv]; exact neg_ne_zero.2 c1.ne
  refine ⟨⟨c1, c2, c3⟩, ⟨Qv, q0, Pv q0⟩, B, a, m, s, ⟨B1, B2, B3, B4⟩, ⟨B5, B6, ?_⟩, hN x.1 x.2 B a m s c1.ne B1 B3 fun i => (B4 i).1.ne', fun k i => ?_⟩
  · have o : IsOpen {y : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ) | ∀ i, 0 < x.2 i (y : Sp r)} := by
      have : {y : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ) | ∀ i, 0 < x.2 i (y : Sp r)} = ⋂ i, {y : LinearMap.ker (x.1 : Sp r →ₗ[ℝ] ℝ) | 0 < x.2 i (y : Sp r)} := by ext y; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((x.2 i).continuous.comp continuous_subtype_val)
    refine mem_interior.2 ⟨_, ?_, o, by rw [Set.mem_ofPred_eq]; exact B7⟩
    intro y hy
    rw [Set.mem_ofPred_eq] at hy ⊢
    exact fun i => (hy i).le
  · have hB : ∀ v, x.1 (B v) = -v.2.2 * -x.1 (g (.inl 1)) := fun v => (div_eq_iff (neg_ne_zero.2 c1.ne)).1 (B2 v)
    have := add_multiple hB (B4 i).1.ne' (B3 i) (k i)
    rwa [show s i - k i * -x.1 (g (.inl 1)) / a i = s i + k i * x.1 (g (.inl 1)) / a i by ring] at this

end MarkedFacets.Marked
