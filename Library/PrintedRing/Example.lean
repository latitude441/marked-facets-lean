/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PrintedRing.Laurent

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example after Theorem J, by the printed argument

=== SOURCE
The example after Theorem J: "let I = (y^m) in ℚ[y], m ≥ 1. The only real zero is 0, and a polynomial that is not 0 there is already a unit modulo y^m. So for each d ≥ 4 there is a projectively unique d-polytope P with A_P ≅ ℚ[y]/(y^m): the equations of P have exactly one real solution whose entries are positive outside the prescribed zeros, and it has the multiplicity m. This polytope has a realization with rational coordinates, because M(P) is one point that corresponds to the rational point 0. For m ≥ 2 the element y of ℚ[y]/(y^m) is nilpotent and not 0. If the slack ideal of P were radical, A_P would have no such element. […] Hence the slack ideal is not radical."

=== HAND PROOF
Take the polytope P of Theorem J for I = (y^m) and N.
(1) The set S of the real zeros of I is {0}. By Theorem J for the classes (`theorem_J_shape`) the realizations of P have only one projective class, so P is projectively unique.
(2) Theorem J gives a realization of P for each point y of S whose coordinates are quotients of polynomials over ℚ at y. At y = 0 these are rational numbers.
(3) One class gives one normalized slack matrix (`one_matrix`). A_P ≅ B_I by Theorem J, and B_I ≅ ℚ[y]/(y^m), because a polynomial that is not 0 at 0 is a unit modulo y^m (`bi_pow`).
(4) Let m ≥ 2. If the slack ideal over ℚ is radical, the ring of Laurent polynomials has no nilpotent element but 0, and so its ring of coefficients and the localization A_P of that ring have none (`radical_reduced_laurent`). But y is one in ℚ[y]/(y^m) (`trunc_nil`). A radical slack ideal over a field of characteristic 0 gives a radical one over ℚ (`radical_descends`).

=== STATEMENTS
**`example_printed`**.
FIDELITY. For every d ≥ 4, m ≥ 1 and N: a list v of points of ℝ^d that is a d-polytope with more than N vertices, each listed once; it is projectively unique; it has a realization w (a polytope with the same names of the vertices and the same faces) with rational coordinates; for each spanning forest T there is exactly one normalized slack matrix, and A_P ≅ ℚ[y]/(y^m) and A_P ≅ B_I as ℚ-algebras; and for m ≥ 2 the slack ideal is not radical, over each field K of characteristic 0. `example_pow` and `example_not_radical` in `Library/SlackRing/` say the same for another polytope whose vertices v are rational themselves.
-/

open Module MvPolynomial PT4.GConv PT4.LocSch PT4.SlackRing
open PU6 (IsPolytope IsFace ProjectivelyUnique)

namespace PT4.PrintedJ

/-- **The example after Theorem J**, by the printed argument, for I = (y^m): the polytope of Theorem J is projectively unique, it has a realization with rational coordinates, it has exactly one normalized slack matrix, A_P ≅ ℚ[y]/(y^m) ≅ B_I, and for m ≥ 2 its slack ideal is not radical -/
theorem example_printed {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∃ w : PT4.G.Real v, ∀ i k, ∃ q : ℚ, w.1 i k = q) ∧
      (∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → (∃! M, M ∈ NF v T) ∧
        Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) ∧ Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}))) ∧
      (2 ≤ m → ∀ (K : Type) [Field K] [CharZero K], ¬ (slackIdeal K v).IsRadical) := by
  have h0 : ∀ f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}, aeval (fun _ => (0 : ℝ)) f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    rw [map_mul, map_pow, aeval_X, zero_pow (by omega), zero_mul]
  obtain ⟨V, fV, v, h1, h2, h3⟩ := theorem_J_shape hd (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}) ⟨_, h0⟩ N
  obtain ⟨T, hT⟩ := forest_ex v
  obtain ⟨φ, Θ, -, -, W, -, hW⟩ := h3 T hT
  -- the set of the real zeros is one point
  have s0 : Subsingleton {y : Fin 1 → ℝ | ∀ f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}, aeval y f = 0} := by
    have z : ∀ y : {y : Fin 1 → ℝ | ∀ f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m}, aeval y f = 0}, y.1 = fun _ => 0 := fun y => by
      have h := y.2 _ (Ideal.mem_span_singleton_self _)
      rw [map_pow, aeval_X] at h
      funext i
      rw [Subsingleton.elim i 0]
      exact pow_eq_zero_iff (by omega : m ≠ 0) |>.1 h
    exact ⟨fun a b => Subtype.ext ((z a).trans (z b).symm)⟩
  have s1 : Subsingleton (PT4.G.Cls v) := Θ.injective.subsingleton
  have hu : ProjectivelyUnique v := PT4.Dim3.pu_of_refl _ fun w hw hc => PT4.G.cl_eq.1 (Subsingleton.elim (PT4.G.cl (PT4.G.base h2)) (PT4.G.cl ⟨w, hw, hc⟩))
  obtain ⟨e⟩ := bi_pow m hm
  have ring : ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m})) := fun T hT => by
    obtain ⟨φ, -⟩ := h3 T hT; exact ⟨φ⟩
  refine ⟨V, fV, v, h1, h2, hu, ⟨W ⟨_, h0⟩, fun i k => ?_⟩, fun T hT => ⟨one_matrix h2 hu hT, (ring T hT).map fun f => f.trans e, ring T hT⟩, fun h2m K _ _ h => ?_⟩
  · -- the realization of the rational point 0
    obtain ⟨p, q, h⟩ := hW i k
    have r : ∀ f : MvPolynomial (Fin 1) ℚ, aeval (fun _ => (0 : ℝ)) f = ((aeval (fun _ => (0 : ℚ)) f : ℚ) : ℝ) := fun f => by simp
    refine ⟨aeval (fun _ => (0 : ℚ)) p / aeval (fun _ => (0 : ℚ)) q, (h ⟨_, h0⟩).2.trans ?_⟩
    show aeval (fun _ => (0 : ℝ)) p / aeval (fun _ => (0 : ℝ)) q = _
    rw [r, r, Rat.cast_div]
  · exact trunc_nil h2m (φ.trans e) (radical_reduced_laurent hT (radical_descends h))

end PT4.PrintedJ
