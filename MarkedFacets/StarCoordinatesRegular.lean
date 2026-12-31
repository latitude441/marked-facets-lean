/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StarCoordinatesRational

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A.5, coordinates for stars: `B_h` and `λ` are regular

Printed: "`B_h(c,f,t) = e + h(e)u₀ + t u₀` is a linear bijection ... that depends regularly on `h`" and "the star is given by `h` and
`λ = (m^i, s_i°)_{i∈I}`, up to positive factors, and `λ` is a regular function of the coefficients."

"Regular" is stated as: a quotient of two polynomials with rational coefficients whose denominator is not `0`.
The coefficients of a form `h` are its values `h(e_k)` at the standard basis of `ℝ^{r+5}`.
The statements and the hand proofs are at each theorem; the fidelity statement is at `star_coordinates_regular`.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `Bh_regular` and `lambda_regular` SAME, each for its sentence. `star_coordinates_regular` has all but the last sentence of the passage; `star_coordinates_whole` in StarCoordinatesWhole.lean has all of it.
-/

open Module Matrix Topology Filter PaperM MvPolynomial

namespace MarkedFacets.Marked

variable {r : ℕ} {I : Type}

/-- the basis of `ℝ × ℝ^{r+3} × ℝ`, with the names of `Col r`: `inl 0` is `c`, `inl 1` is `t`, the others are the `f_k` -/
def bas : Col r → ℝ × FV r × ℝ :=
  Sum.elim ![(1, 0, 0), (0, 0, 1)] (Sum.elim (fun k => (0, (Pi.single k 1, 0), 0)) fun j => (0, (0, Pi.single j 1), 0))

/-- the coefficients of a form -/
def coef (h : Sp r →L[ℝ] ℝ) : Fin (r + 5) → ℝ := fun k => h (Pi.single k 1)

/-- the coefficients of a form `h` and of the forms `p` -/
def coefs (h : Sp r →L[ℝ] ℝ) (p : I → Sp r →L[ℝ] ℝ) : Fin (r + 5) ⊕ I × Fin (r + 5) → ℝ :=
  Sum.elim (coef h) fun ik => p ik.1 (Pi.single ik.2 1)

/-- A linear form is the sum of the coordinates times its coefficients. Hand proof: write y in the standard basis and use linearity. -/
theorem form_sum (h : Sp r →L[ℝ] ℝ) (y : Fin (r + 5) → ℝ) : h y = ∑ k, y k * coef h k := by
  conv_lhs => rw [pi_eq_sum_univ' y]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, coef]

/-- the part in `E₀` of the basis vector `c`, a rational vector -/
def wq (q : Col r → Fin (r + 5) → ℚ) (c : Col r) : Fin (r + 5) → ℚ := if c = .inl 1 then 0 else q c

/-- the coordinate `t` of the basis vector `c` -/
def tq (c : Col r) : ℚ := if c = .inl 1 then 1 else 0

/-- The coordinate t of a basis vector is 1 for the vector t and 0 for the others. Hand proof: go through the names of the basis vectors. -/
theorem bas_t (c : Col r) : (bas c).2.2 = (tq c : ℝ) := by
  rcases c with a | k | j
  · fin_cases a <;> simp [bas, tq]
  · simp [bas, tq]
  · simp [bas, tq]

/-- The part in E₀ of a basis vector is the rational vector `wq`. Hand proof: go through the names; the vector t has the part 0, each other one goes to its rational image. -/
theorem bas_iot (q : Col r → Fin (r + 5) → ℚ) (g : Col r → Sp r) (hg : g = fun c i => (q c i : ℝ)) (c : Col r) :
    iot g ((bas c).1, (bas c).2.1) = fun i => (wq q c i : ℝ) := by
  have e : iot g ((bas c).1, (bas c).2.1) = if c = .inl 1 then 0 else g c := by
    rcases c with a | k | j
    · fin_cases a <;> simp [bas, iot]
    · simp [bas, iot, Pi.single_apply, ite_smul]
    · simp [bas, iot, Pi.single_apply, ite_smul]
  rw [e, hg]; unfold wq
  split <;> funext i <;> simp

/-- the value of a form with the variables `v` at the rational vector `y`, as a polynomial -/
noncomputable def lp {σ : Type} (v : Fin (r + 5) → σ) (y : Fin (r + 5) → ℚ) : MvPolynomial σ ℚ := ∑ k, C (y k) * X (v k)

/-- The linear polynomial of a rational vector y, evaluated at the coefficients of h, is h(y). Hand proof: `form_sum`. -/
theorem lp_app {σ : Type} (v : Fin (r + 5) → σ) (y : Fin (r + 5) → ℚ) (z : σ → ℝ) (h : Sp r →L[ℝ] ℝ) (hz : ∀ k, z (v k) = coef h k) :
    aeval z (lp v y) = h fun i => (y i : ℝ) := by
  rw [form_sum h]; simp [lp, hz]

/-- **`B_h` depends regularly on `h`.** Let the columns `g` be rational. There are polynomials `P_{c,j}` and `Q = -h(u₀)` with rational coefficients in the `r + 5` coefficients of `h` such that, for each form `h` with `Q ≠ 0`, the entry `j` of the image of the basis vector `c` under `B_h` is `P_{c,j}/Q`.

Printed: "`B_h` ... depends regularly on `h`".
Hand proof: a basis vector `c` is `(e, t)` with `e = w_c ∈ E₀` rational and `t = t_c ∈ {0, 1}`. So `B_h(e, t) = w + h(w)/Q · u₀ + t u₀`, `Q = -h(u₀)`. The numbers `h(w)` and `Q` are linear in the coefficients of `h` with rational coefficients. So `P = w_j Q + h(w) u₀_j + t u₀_j Q`.
Fidelity: see `star_coordinates_regular`. -/
theorem Bh_regular (q : Col r → Fin (r + 5) → ℚ) (g : Col r → Sp r) (hg : g = fun c i => (q c i : ℝ)) :
    ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ), ∀ h : Sp r →L[ℝ] ℝ,
      aeval (coef h) Q = -h (g (.inl 1)) ∧ (aeval (coef h) Q ≠ 0 → ∀ c j, Bh h g (bas c) j = aeval (coef h) (P c j) / aeval (coef h) Q) := by
  refine ⟨fun c j => C (wq q c j) * (-lp id (q (.inl 1))) + lp id (wq q c) * C (q (.inl 1) j) + C (tq c) * C (q (.inl 1) j) * (-lp id (q (.inl 1))),
    -lp id (q (.inl 1)), fun h => ?_⟩
  have u : (fun i => (q (.inl 1) i : ℝ)) = g (.inl 1) := by rw [hg]
  have Qv : aeval (coef h) (-lp id (q (.inl 1))) = -h (g (.inl 1)) := by
    rw [map_neg, lp_app id _ (coef h) h fun _ => rfl, u]
  refine ⟨Qv, fun q0 c j => ?_⟩
  rw [Qv] at q0 ⊢
  have uj : (q (.inl 1) j : ℝ) = g (.inl 1) j := congrFun u j
  have e : Bh h g (bas c) j = (wq q c j : ℝ) + h (fun i => (wq q c i : ℝ)) / -h (g (.inl 1)) * g (.inl 1) j + (tq c : ℝ) * g (.inl 1) j := by
    unfold Bh; rw [bas_iot q g hg, bas_t]; simp
  rw [e, eq_div_iff q0, map_add, map_add, map_mul, map_mul, map_mul, map_mul, Qv, lp_app id _ (coef h) h fun _ => rfl]
  simp only [aeval_C, eq_ratCast]
  rw [uj]
  have n : h (g (.inl 1)) ≠ 0 := neg_ne_zero.1 q0
  field_simp
  ring

/-- **`λ = (m^i, s_i)` is a regular function of the coefficients.** Let the columns `g` be rational. There are polynomials `N_{i,c}` with rational coefficients in the coefficients of `h` and of the `p_i` such that, whenever `h(u₀) ≠ 0` and `p_i ∘ B_h = a_i (c + m^i·f + s_i t)` with `a_i ≠ 0`, the denominator `N_{i,c}` (at the coordinate `c`) is not `0`, and `m^i_k`, `s_i` are the quotients of `N_{i,·}` by it.

Printed: "`λ` is a regular function of the coefficients".
Hand proof: put `Q = -h(u₀)` and `N_{i,v} = Q p_i(B_h v) = p_i(w) Q + h(w) p_i(u₀) + t p_i(u₀) Q` for a basis vector `v = (w, t)`; this is a polynomial. At the basis vector of `c`, `p_i ∘ B_h` is `a_i`; at that of `f_k` it is `a_i m^i_k`; at that of `t` it is `a_i s_i`. So `m^i_k = N_{i,f_k}/N_{i,c}` and `s_i = N_{i,t}/N_{i,c}`.
Fidelity: see `star_coordinates_regular`. -/
theorem lambda_regular (q : Col r → Fin (r + 5) → ℚ) (g : Col r → Sp r) (hg : g = fun c i => (q c i : ℝ)) :
    ∃ N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ,
      ∀ (h : Sp r →L[ℝ] ℝ) (p : I → Sp r →L[ℝ] ℝ) (B : ℝ × FV r × ℝ → Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ),
        h (g (.inl 1)) ≠ 0 → (∀ v, B v = Bh h g v) → (∀ i v, p i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) → (∀ i, a i ≠ 0) →
          ∀ i, aeval (coefs h p) (N i (.inl 0)) ≠ 0 ∧
            (∀ k, (m i).1 k = aeval (coefs h p) (N i (.inr (.inl k))) / aeval (coefs h p) (N i (.inl 0))) ∧
            (∀ j, (m i).2 j = aeval (coefs h p) (N i (.inr (.inr j))) / aeval (coefs h p) (N i (.inl 0))) ∧
            s i = aeval (coefs h p) (N i (.inl 1)) / aeval (coefs h p) (N i (.inl 0)) := by
  let vh : Fin (r + 5) → Fin (r + 5) ⊕ I × Fin (r + 5) := Sum.inl
  let vp : I → Fin (r + 5) → Fin (r + 5) ⊕ I × Fin (r + 5) := fun i k => Sum.inr (i, k)
  refine ⟨fun i c => lp (vp i) (wq q c) * (-lp vh (q (.inl 1))) + lp vh (wq q c) * lp (vp i) (q (.inl 1)) + C (tq c) * lp (vp i) (q (.inl 1)) * (-lp vh (q (.inl 1))),
    fun h p B a m s n hB hp a0 i => ?_⟩
  have u : (fun i => (q (.inl 1) i : ℝ)) = g (.inl 1) := by rw [hg]
  have Hv : ∀ y : Fin (r + 5) → ℚ, aeval (coefs h p) (lp vh y) = h fun i => (y i : ℝ) := fun y => lp_app vh y _ h fun _ => rfl
  have Pv : ∀ y : Fin (r + 5) → ℚ, aeval (coefs h p) (lp (vp i) y) = p i fun i => (y i : ℝ) := fun y => lp_app (vp i) y _ (p i) fun _ => rfl
  have n' : -h (g (.inl 1)) ≠ 0 := neg_ne_zero.2 n
  have key : ∀ c : Col r, aeval (coefs h p) (lp (vp i) (wq q c) * (-lp vh (q (.inl 1))) + lp vh (wq q c) * lp (vp i) (q (.inl 1)) + C (tq c) * lp (vp i) (q (.inl 1)) * (-lp vh (q (.inl 1))))
      = -h (g (.inl 1)) * p i (B (bas c)) := fun c => by
    have e : p i (B (bas c)) = p i (fun i => (wq q c i : ℝ)) + h (fun i => (wq q c i : ℝ)) / -h (g (.inl 1)) * p i (g (.inl 1)) + (tq c : ℝ) * p i (g (.inl 1)) := by
      rw [hB]; unfold Bh; rw [bas_iot q g hg, bas_t, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_neg, Hv, Hv, Pv, Pv, u, aeval_C, eq_ratCast]
    field_simp
    ring
  have z : dt (m i) 0 = 0 := by simp [dt]
  have v0 : p i (B (bas (.inl 0))) = a i := by
    rw [hp, show (bas (r := r) (.inl 0)) = (1, 0, 0) from rfl]; simp [z]
  have quo : ∀ (c : Col r) (x : ℝ), p i (B (bas c)) = a i * x →
      x = aeval (coefs h p) (lp (vp i) (wq q c) * (-lp vh (q (.inl 1))) + lp vh (wq q c) * lp (vp i) (q (.inl 1)) + C (tq c) * lp (vp i) (q (.inl 1)) * (-lp vh (q (.inl 1))))
        / aeval (coefs h p) (lp (vp i) (wq q (.inl 0)) * (-lp vh (q (.inl 1))) + lp vh (wq q (.inl 0)) * lp (vp i) (q (.inl 1)) + C (tq (.inl 0)) * lp (vp i) (q (.inl 1)) * (-lp vh (q (.inl 1)))) := fun c x hx => by
    rw [key, key, v0, hx, mul_div_mul_left _ _ n', mul_div_cancel_left₀ _ (a0 i)]
  refine ⟨by rw [key, v0]; exact mul_ne_zero n' (a0 i), fun k => quo _ _ ?_, fun j => quo _ _ ?_, quo _ _ ?_⟩
  · rw [hp, show (bas (r := r) (.inr (.inl k))) = (0, (Pi.single k 1, 0), 0) from rfl]
    have : dt (m i) (Pi.single k 1, 0) = (m i).1 k := by fin_cases k <;> simp [dt]
    simp [this]
  · rw [hp, show (bas (r := r) (.inr (.inr j))) = (0, (0, Pi.single j 1), 0) from rfl]
    have : dt (m i) (0, Pi.single j 1) = (m i).2 j := by simp [dt, Pi.single_apply]
    simp [this]
  · rw [hp, show (bas (r := r) (.inl 1)) = (0, 0, 1) from rfl]; simp [z]

/-- **Coordinates for stars with regular dependence.** Let `(h⁰; p¹)` be a star in `ℝ^{r+5}`. There are rational columns `g` (the vector `u₀ = g (inl 1)` and the coordinates of `E₀`) and polynomials with rational coefficients, chosen once, such that for all lists of forms `(h; p)` near `(h⁰; p¹)`: `h(u₀) < 0`; the entries of `B_h` are `P/Q` with `Q = -h(u₀) ≠ 0`; `B_h` is a linear bijection; `p_i ∘ B_h = a_i (c + m^i·f + s_i t)` with `a_i > 0`, `s_i > 0`, `m^i_1 ≠ 0`; and `m^i`, `s_i` are quotients of polynomials in the coefficients of `h`, `p` whose denominator is not `0`.

Printed: "Then `B_h(c,f,t) = e + h(e)u₀ + tu₀` is a linear bijection `ℝ × ℝ^{r+3} × ℝ → E` that depends regularly on `h`, and for a star `(h;p)` near `(h⁰;p¹)`, with a suitable positive factor at each `p_i`, `h ∘ B_h = -t`, `p_i ∘ B_h = c + m^i·f + s_i° t` ... So the star is given by `h` and `λ = (m^i, s_i°)`, up to positive factors, and `λ` is a regular function of the coefficients."

Hand proof: the data and the properties are `star_coordinates_near`. Near `(h⁰; p¹)`, `h(u₀) < 0`, so `Q ≠ 0` (`Bh_regular`), and `a_i > 0` (`lambda_regular`).

Fidelity:
* `E` is `ℝ^{r+5}`; the coefficients of a form are its values at the standard basis.
* "regular" is stated as a quotient of polynomials with rational coefficients with a denominator that is not `0` (this gives regularity near `(h⁰; p¹)`).
* "`B_h` depends regularly on `h`" is stated for the matrix entries of `B_h` in the basis `bas` of `ℝ × ℝ^{r+3} × ℝ` and the standard basis of `ℝ^{r+5}`. `h` is scaled by `h(u₀) = -1` inside `Bh`, so the entries are regular in the unscaled coefficients.
* the printed "suitable positive factor" is `1/a_i`; `s_i` is the printed `s_i°`.
* the printed rational linear change of `f` that gives `m^i_1 ≠ 0` is part of the choice of the columns `g`.
* the other clauses of the printed paragraph (the cone `Φ`) are in `star_coordinates_near`; the vertices `f_ν` are not stated here. -/
theorem star_coordinates_regular [Fintype I] {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∃ (P : Col r → Fin (r + 5) → MvPolynomial (Fin (r + 5)) ℚ) (Q : MvPolynomial (Fin (r + 5)) ℚ) (N : I → Col r → MvPolynomial (Fin (r + 5) ⊕ I × Fin (r + 5)) ℚ),
        ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1), x.1 (g (.inl 1)) < 0 ∧
          aeval (coef x.1) Q = -x.1 (g (.inl 1)) ∧ aeval (coef x.1) Q ≠ 0 ∧ (∀ c j, Bh x.1 g (bas c) j = aeval (coef x.1) (P c j) / aeval (coef x.1) Q) ∧
          ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ), (∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
            (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ (∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
            ∀ i, aeval (coefs x.1 x.2) (N i (.inl 0)) ≠ 0 ∧
              (∀ k, (m i).1 k = aeval (coefs x.1 x.2) (N i (.inr (.inl k))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              (∀ j, (m i).2 j = aeval (coefs x.1 x.2) (N i (.inr (.inr j))) / aeval (coefs x.1 x.2) (N i (.inl 0))) ∧
              s i = aeval (coefs x.1 x.2) (N i (.inl 1)) / aeval (coefs x.1 x.2) (N i (.inl 0)) := by
  obtain ⟨q, g, hg, ev⟩ := star_coordinates_near S
  obtain ⟨P, Q, hPQ⟩ := Bh_regular q g hg
  obtain ⟨N, hN⟩ := lambda_regular (I := I) q g hg
  refine ⟨q, g, hg, P, Q, N, ev.mono fun x hx => ?_⟩
  obtain ⟨c1, -, -, B, a, m, s, B1, B2, B3, B4, -⟩ := hx
  obtain ⟨Qv, Pv⟩ := hPQ x.1
  have q0 : aeval (coef x.1) Q ≠ 0 := by rw [Qv]; exact neg_ne_zero.2 c1.ne
  exact ⟨c1, Qv, q0, Pv q0, B, a, m, s, B1, B2, B3, B4, hN x.1 x.2 B a m s c1.ne B1 B3 fun i => (B4 i).1.ne'⟩

end MarkedFacets.Marked
