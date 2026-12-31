/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Definitions
public import MarkedFacets.Solution
public import Library.MarkedFacetsExact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
First part. Apply the approximation on a model of the library (`PT4.Cx.apxN`, proved there without a cited theorem) to the k coordinates f_i and the positive function ε/(k+1). It gives one model θ and regular functions g_i with |g_i - f_i ∘ θ| ≤ (ε ∘ θ)/(k+1). The length of g - f ∘ θ is at most the sum of the |g_i - f_i ∘ θ|, so at most ε ∘ θ.
Second part. The polynomials with rational coefficients are dense in the continuous functions on a compact set (Stone and Weierstrass; `PT4.Jc.poly_near`). Take g_i with |g_i - f_i| < ε/(k+1).
`regular_semialgebraic`: a regular function on a basic set is continuous and its graph is semialgebraic.

=== FIDELITY
Printed (Step 7.c(c)): "Let S ⊂ ℝ^n be a closed basic set, let f: S → ℝ^k be continuous and semialgebraic, with real algebraic coefficients, and let ε be a small function. There are a model θ: S' → S and a map g: S' → ℝ^k, regular on S', with |g(y') - f(θ(y'))| ≤ ε(θ(y')) for all y' ∈ S'. If S is compact, this holds for each continuous f and each constant ε > 0,
with S' = S and with polynomials g over ℚ." Lean: `approximation_on_a_model` and `approximation_compact`. ε is any positive continuous semialgebraic function; a small function 1/(C(1+|y|²)^N) of the paper is regular and positive, so by `regular_semialgebraic` it is a case. `SemialgebraicFunctions` (Challenge.lean) are the continuous functions with a semialgebraic graph,
with real algebraic coefficients. The bars are the Euclidean length. S can be empty. The print cites theorems of real algebraic geometry; this proof cites none. Clean: only the three standard axioms.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `approximation_on_a_model` STRONGER than the first part of Step 7.c(c), `approximation_compact` SAME as the second part. `regular_semialgebraic` STRONGER than "a small function is a case".

=== STATEMENTS
`length_le` `approximation_on_a_model` `regular_semialgebraic` `approximation_compact`
-/

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Definitions
open PT4.Ari (Basic)

namespace MarkedFacets.Marked

/-- the length of a vector is at most the sum of the absolute values, so it is at most `ε` if each coordinate is at most `ε/(k+1)` -/
theorem length_le {k : ℕ} {x : Fin k → ℝ} {ε : ℝ} (e0 : 0 < ε) (h : ∀ i, |x i| ≤ ε * ((((k : ℚ) + 1)⁻¹ : ℚ) : ℝ)) : √(∑ i, x i ^ 2) ≤ ε := by
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have c : (((((k : ℚ) + 1)⁻¹ : ℚ)) : ℝ) = ((k : ℝ) + 1)⁻¹ := by push_cast; rfl
  rw [c] at h
  have s : ∑ i, |x i| ≤ ε := by
    calc ∑ i, |x i| ≤ ∑ _i : Fin k, ε * ((k : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun i _ => h i
      _ = ε * (k * ((k : ℝ) + 1)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ e0.le
        rw [← div_eq_mul_inv, div_le_one k0]; linarith
      _ = ε := mul_one _
  refine Real.sqrt_le_iff.2 ⟨e0.le, ?_⟩
  calc ∑ i, x i ^ 2 = ∑ i, |x i| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ i, |x i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) s 2

/-- **Step 7.c(c), the first part.** Let `S` be a closed basic set, `f : S → ℝ^k` a continuous semialgebraic map and `ε` a positive continuous semialgebraic function on `S`. There are a model `θ : S' → S` and a map `g : S' → ℝ^k`,
regular on `S'`, with `|g(y') - f(θ(y'))| ≤ ε(θ(y'))` for all `y'` in `S'`. The bars are the Euclidean length. -/
theorem approximation_on_a_model {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (cS : IsClosed S) {k : ℕ} (f : S → Fin k → ℝ) (hf : ∀ i, (fun y => f y i) ∈ SemialgebraicFunctions S)
    (ε : S → ℝ) (hε : ε ∈ SemialgebraicFunctions S) (ε0 : ∀ y, 0 < ε y) :
    ∃ (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (g : S' → Fin k → ℝ), IsModel θ ∧ (∀ i, IsRegularOn S' fun y => g y i) ∧ ∀ y, √(∑ i, (g y i - f (θ y) i) ^ 2) ≤ ε (θ y) := by
  obtain ⟨E, H, rfl⟩ := hS
  have q : ∀ {f : Basic E H → ℝ}, f ∈ SemialgebraicFunctions (Basic E H) → f ∈ PT4.Jc.CD (Basic E H) := fun {f} h => by
    have h' : f ∈ PT4.Jf.CsF (Basic E H) := h
    rwa [PT4.Jf.csF_eq (PT4.Jc.basic_dn E H)] at h'
  have q0 : (0 : ℚ) < ((k : ℚ) + 1)⁻¹ := by positivity
  obtain ⟨s', fs, E', H', θ, hθ, p, p1, p2⟩ := PT4.Cx.apxN ν E H cS (Fin k) (fun i y => f y i) (fun y => ε y * ((((k : ℚ) + 1)⁻¹ : ℚ) : ℝ)) (fun i => q (hf i))
    (PT4.Cx.cd_mul (q hε) (PT4.Cx.cd_rat _)) fun y => mul_pos (ε0 y) (by exact_mod_cast q0)
  exact ⟨s', fs, Basic E' H', θ, fun y i => p i y, ⟨⟨E', H', rfl⟩, hθ⟩, p1, fun y => length_le (ε0 _) fun i => p2 i y⟩

/-- a regular function is continuous and semialgebraic; so a small function `1/(C(1+|y|²)^N)` of the paper can be used for `ε` -/
theorem regular_semialgebraic {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) {f : S → ℝ} (hf : IsRegularOn S f) : f ∈ SemialgebraicFunctions S := by
  obtain ⟨E, H, rfl⟩ := hS
  have h : f ∈ PT4.Jc.CD (Basic E H) := PT4.Jc.expl_cd (.reg hf)
  rwa [← PT4.Jf.csF_eq (PT4.Jc.basic_dn E H)] at h

/-- **Step 7.c(c), the second part.** Let `S` be a compact basic set, `f : S → ℝ^k` a continuous map and `ε > 0` a number. There are polynomials `g_1, …, g_k` with rational coefficients with `|g(y) - f(y)| ≤ ε` for all `y` in `S`. -/
theorem approximation_compact {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (cS : IsCompact S) {k : ℕ} (f : S → Fin k → ℝ) (hf : Continuous f) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ g : Fin k → MvPolynomial ν ℚ, ∀ y : S, √(∑ i, (MvPolynomial.aeval y.1 (g i) - f y i) ^ 2) ≤ ε := by
  obtain ⟨E, H, rfl⟩ := hS
  have q0 : (0 : ℚ) < ((k : ℚ) + 1)⁻¹ := by positivity
  have h : ∀ i, ∃ p : MvPolynomial ν ℚ, ∀ y : Basic E H, |MvPolynomial.aeval y.1 p - f y i| < ε * ((((k : ℚ) + 1)⁻¹ : ℚ) : ℝ) := fun i =>
    PT4.Jc.poly_near cS ((continuous_apply i).comp hf) (mul_pos ε0 (by exact_mod_cast q0))
  choose g hg using h
  exact ⟨g, fun y => length_le ε0 fun i => (hg i y).le⟩

end MarkedFacets.Marked
