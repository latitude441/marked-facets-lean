/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
The example after Theorem J of the paper, the ring ℚ[y]/(y^m), for d = 4: the last step.

=== HAND PROOF
Let A be a commutative algebra over a field F and S in A with S^m = 0, S^(m-1) ≠ 0, m ≥ 1, such that each a in A is q + b S with q in F and b in A. Then A is F[X]/(X^m).
The homomorphism X ↦ S is onto: by induction on k each a is P(S) + b S^k for a polynomial P; take k = m.
Its kernel is (X^m): let P(S) = 0 and suppose that the coefficients of P below d are 0, d < m. Then P = X^d Q, and 0 = S^(m-1-d) P(S) = S^(m-1) Q(S) = Q(0) S^(m-1), since S^m = 0. So Q(0) = 0, and this is the coefficient of P at d.

=== STATEMENTS
`trunc_iso`.
FIDELITY. The generator S and the relation S^m = 0 are given, so neither a count of dimensions nor Nakayama's lemma is needed.
-/

open Polynomial
namespace PT4.SlackRing

/-- an algebra with a generator S of the complement of the constants, S^m = 0 and S^(m-1) ≠ 0, is F[X]/(X^m) -/
theorem trunc_iso {F A : Type*} [Field F] [CommRing A] [Algebra F A] {m : ℕ} (hm : 1 ≤ m) {S : A} (h0 : S ^ m = 0) (h1 : S ^ (m - 1) ≠ 0)
    (hg : ∀ a : A, ∃ (q : F) (b : A), a = algebraMap F A q + b * S) : Nonempty (A ≃ₐ[F] (F[X] ⧸ Ideal.span {(X : F[X]) ^ m})) := by
  have onto : ∀ (k : ℕ) (a : A), ∃ (P : F[X]) (b : A), a = aeval S P + b * S ^ k := by
    intro k
    induction k with
    | zero => exact fun a => ⟨0, a, by simp⟩
    | succ k ih =>
      intro a
      obtain ⟨P, b, e⟩ := ih a
      obtain ⟨q, c, e'⟩ := hg b
      refine ⟨P + C q * X ^ k, c, ?_⟩
      rw [e, e', map_add, map_mul, map_pow, aeval_X, aeval_C]; ring
  have surj : Function.Surjective (aeval S : F[X] →ₐ[F] A) := fun a => by
    obtain ⟨P, b, e⟩ := onto m a
    exact ⟨P, by rw [e, h0, mul_zero, add_zero]⟩
  have ker : RingHom.ker (aeval S : F[X] →ₐ[F] A) = Ideal.span {(X : F[X]) ^ m} := by
    ext P
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hP
      rw [X_pow_dvd_iff]
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        obtain ⟨Q, rfl⟩ := X_pow_dvd_iff.2 fun e he => ih e he (he.trans hd)
        have e2 : aeval S Q = algebraMap F A (Q.coeff 0) + S * aeval S Q.divX := by
          conv_lhs => rw [← divX_mul_X_add Q]
          rw [map_add, map_mul, aeval_X, aeval_C]; ring
        have e3 : S ^ (m - 1) * algebraMap F A (Q.coeff 0) = 0 := by
          have a1 : S ^ (m - 1 - d) * (S ^ d * aeval S Q) = 0 := by
            rw [map_mul, map_pow, aeval_X] at hP; rw [hP, mul_zero]
          have a2 : S ^ (m - 1 - d) * S ^ d = S ^ (m - 1) := by rw [← pow_add]; congr 1; omega
          have a3 : S ^ (m - 1) * S = 0 := by rw [← pow_succ, show m - 1 + 1 = m by omega, h0]
          rw [e2] at a1
          linear_combination a1 - (algebraMap F A (Q.coeff 0) + S * aeval S Q.divX) * a2 - aeval S Q.divX * a3
        have e4 : Q.coeff 0 = 0 := by
          by_contra hq
          refine h1 ?_
          have := congrArg (fun z => z * algebraMap F A (Q.coeff 0)⁻¹) e3
          simp only [zero_mul] at this
          rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, mul_one] at this
        have := coeff_X_pow_mul Q d 0
        rw [zero_add] at this
        rw [this, e4]
    · rintro ⟨Q, rfl⟩
      rw [map_mul, map_pow, aeval_X, h0, zero_mul]
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective surj).symm.trans (Ideal.quotientEquivAlgOfEq F ker)⟩

end PT4.SlackRing
