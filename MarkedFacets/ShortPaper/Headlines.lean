/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.Definitions
public import MarkedFacets.ShortPaper.ListTheorem
public import MarkedFacets.Solution
public import AuditExtra.Solution
public import Library.SlackRing.SlackIdealNotRadical

@[expose] public section

/-!
# Theorems 1 and 2 and Corollary 3 of "Realization spaces of four-dimensional polytopes"

=== HAND PROOF
Theorem 1 (i). For `d = 4` this is `PT4.Topo.basic_is_space`: the one list of caps of the paper. For `d > 4` it is Theorem C (i) of the longer paper with no marked face (`MarkedFacets.Solution.theorem_C`).
Theorem 1 (ii). This is Theorem C (ii) of the longer paper with no marked face. The sentence on subfields follows from "regular in both directions" (`PT4.G.Biregular.fields`): a class over `L` has a realization with
coordinates in `L`, and the point is a rational function of them with rational coefficients; in the other direction the chosen realization is a rational function of the point.
Theorem 2 is `AuditExtra.Solution.theorem_J`.
Corollary 3 is `PT4.SlackRing.example_not_radical` for the ideal `(y^2)`. The slack ideal there is saturated by the powers of the product of all unknowns. A monomial with the exponents `m` divides the power of the product with
the exponent `∑ m`, and each power of the product is a monomial. So it is the same ideal (`slackIdeal_eq`).

=== STATEMENTS
`theorem_1`, `theorem_2`, `corollary_3`, as printed. FIDELITY. The vertices of a polytope are a finite family of points with names in a type `V`. A basic set is a subset of `ℝ^n`, with `n = 0` allowed. In Theorem 2 the
isomorphism exists for each choice of the spanning forest. In Corollary 3 the field `K` is in any universe.
-/

namespace RealizationSpaces

open MvPolynomial

universe u

/-- The product of the unknowns to the power `k` is a monomial. -/
theorem prod_pow_eq {σ : Type} {K : Type u} [Fintype σ] [Field K] (k : ℕ) : (∏ q : σ, (X q : MvPolynomial σ K)) ^ k = monomial (Finsupp.equivFunOnFinite.symm fun _ => k) 1 := by
  classical
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_one, one_mul, ← Finset.prod_pow]
  rfl

/-- Some monomial takes `f` into the ideal `J` if and only if some power of the product of all unknowns does. -/
theorem exists_monomial_iff {σ : Type} {K : Type u} [Fintype σ] [Field K] (J : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    (∃ m : σ →₀ ℕ, monomial m 1 * f ∈ J) ↔ ∃ k : ℕ, (∏ q : σ, (X q : MvPolynomial σ K)) ^ k * f ∈ J := by
  constructor
  · rintro ⟨m, hm⟩
    have le : m ≤ Finsupp.equivFunOnFinite.symm fun _ : σ => ∑ i, m i := fun q => Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    refine ⟨∑ i, m i, ?_⟩
    have e : (monomial (Finsupp.equivFunOnFinite.symm fun _ : σ => ∑ i, m i) (1 : K)) = monomial ((Finsupp.equivFunOnFinite.symm fun _ : σ => ∑ i, m i) - m) 1 * monomial m 1 := by
      rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le le]
    rw [prod_pow_eq, e, mul_assoc]
    exact J.mul_mem_left _ hm
  · rintro ⟨k, hk⟩
    rw [prod_pow_eq] at hk
    exact ⟨_, hk⟩

theorem mem_library_iff (K : Type u) [Field K] {V : Type} [Finite V] {d : ℕ} (P : V → Fin d → ℝ) (f : MvPolynomial (PT4.SlackRing.Off P) K) :
    f ∈ PT4.SlackRing.slackIdeal K P ↔ ∃ m : PT4.SlackRing.Off P →₀ ℕ, monomial m 1 * f ∈ PT4.SlackRing.minorIdeal K P :=
  (exists_monomial_iff (PT4.SlackRing.minorIdeal K P) f).symm

theorem slackIdeal_eq (K : Type u) [Field K] {V : Type} [Finite V] {d : ℕ} (P : V → Fin d → ℝ) : slackIdeal K P = PT4.SlackRing.slackIdeal K P := by
  have key : {f : MvPolynomial (PT4.SlackRing.Off P) K | ∃ m : PT4.SlackRing.Off P →₀ ℕ, monomial m 1 * f ∈ PT4.SlackRing.minorIdeal K P} = (PT4.SlackRing.slackIdeal K P : Set (MvPolynomial (PT4.SlackRing.Off P) K)) :=
    Set.ext fun f => (mem_library_iff K P f).symm
  exact (congrArg Ideal.span key).trans (Ideal.span_eq _)

/-- The elements of the slack ideal are the polynomials that lie, after multiplication by some monomial, in the ideal of the minors. -/
theorem mem_slackIdeal (K : Type u) [Field K] {V : Type} [Finite V] {d : ℕ} (P : V → Fin d → ℝ) (f : MvPolynomial (OffPlace P) K) :
    f ∈ slackIdeal K P ↔ ∃ m : OffPlace P →₀ ℕ, monomial m 1 * f ∈ minorIdeal K P := by
  rw [slackIdeal_eq]
  exact mem_library_iff K P f

/-- The sentence on subfields follows from "regular in both directions". -/
theorem over_iff {V ν : Type} {d : ℕ} {P : V → Fin d → ℝ} {S : Set (ν → ℝ)} {Θ : ShapeSpace P ≃ₜ S} (h : IsBiregular Θ) (c : ShapeSpace P) (L : Subfield ℝ) :
    IsOver c L ↔ ∀ k, (Θ c).1 k ∈ L :=
  PT4.G.Biregular.fields (Θ := Θ.toEquiv) h c L

/-- **Theorem 1.** Let `d ≥ 4`. (i) Let `S ⊆ ℝ^n` be a non-empty basic set, for any `n`, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices and a homeomorphism `Θ` from its projective realization
space onto `S`, regular in both directions. (ii) Let `P` be a `d`-polytope. There are a non-empty basic set `S` and a homeomorphism `Θ` from the projective realization space of `P` onto `S`, regular in both directions.
In both parts, for each subfield `L` of `ℝ`, a class is over `L` if and only if its image under `Θ` has all coordinates in `L`. -/
theorem theorem_1 :
    ∀ d : ℕ, 4 ≤ d →
      (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsBasic S → S.Nonempty → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
          ∀ (c : ShapeSpace P) (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ c).1 k ∈ L) ∧
      ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ), IsPolytope P →
        ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (Θ : ShapeSpace P ≃ₜ S), IsBasic S ∧ S.Nonempty ∧ IsBiregular Θ ∧
          ∀ (c : ShapeSpace P) (L : Subfield ℝ), IsOver c L ↔ ∀ k, (Θ c).1 k ∈ L := by
  intro d hd
  refine ⟨fun n S hS hne N => ?_, fun V _ P hP => ?_⟩
  · rcases Nat.lt_or_ge 4 d with h | h
    · obtain ⟨V, fV, P, -, Θ, h1, h2, -, h3, -⟩ := (MarkedFacets.Solution.theorem_C.1 d hd).1 0 (fun _ => Empty) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) n S hS hne (fun j => j.elim0)
        (fun j => j.elim0) N
      exact ⟨V, fV, P, Θ, h1, h2, h3, over_iff h3⟩
    · obtain rfl : d = 4 := le_antisymm h hd
      obtain ⟨V, fV, P, Θ, h1, h2, h3, h4⟩ := PT4.Topo.basic_is_space hS hne N
      exact ⟨V, fV, P, Θ, h2, h1, h3, h4⟩
  · obtain ⟨n, S, -, Θ, h1, h2, -, h3, -⟩ := (MarkedFacets.Solution.theorem_C.1 d hd).2 0 (fun _ => Empty) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) V P (fun j => j.elim0) hP (fun j => j.elim0)
    exact ⟨n, S, Θ, h1, h2, h3, over_iff h3⟩

/-- The value of an unknown under `evalAt` is its coordinate. -/
theorem evalAt_X {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) (Z : Set (σ → ℝ)) (x : σ → ℝ) (hx : x ∈ Z) (hI : ∀ p ∈ I, aeval x p = (0 : ℝ)) (s : σ) :
    AuditExtra.Challenge.evalAt I Z x hx hI (algebraMap (MvPolynomial σ ℚ ⧸ I) (AuditExtra.Challenge.RingAt I Z) (Ideal.Quotient.mk I (X s))) = x s := by
  unfold AuditExtra.Challenge.evalAt
  rw [IsLocalization.lift_eq]
  exact aeval_X x s

/-- **Theorem 2.** Let `d ≥ 4`, let `I` be an ideal of `ℚ[y_1, …, y_n]` whose set `S` of real zeros is not empty, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices and, for each
choice of the spanning forest `T` in the definition of `A_P` (`P` does not depend on `T`), an isomorphism `φ : A_P ≅ B_I` of `ℚ`-algebras that induces a homeomorphism `Θ` from the projective realization space of `P` onto `S`, regular in both
directions. The last clause says what "induces" means: the value of `φ x` at the point `Θ [w]` is the value of `x` at the normalized slack matrix `m` of `w`. Here `α` is the evaluation at `m` and `β` is the evaluation at
`Θ [w]`; a ring homomorphism to `ℝ` is determined by its values at the unknowns. -/
theorem theorem_2 :
    ∀ d : ℕ, 4 ≤ d → ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)), (realZeros I).Nonempty → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ N < Fintype.card V ∧
        ∀ T : SimpleGraph (V ⊕ Facet P), IsSpanningForest P T →
          ∃ (φ : PolytopeRing P T ≃ₐ[ℚ] IdealRing I) (Θ : ShapeSpace P ≃ₜ realZeros I), IsBiregular Θ ∧
            ∀ w : Realization P, ∃ m ∈ normalizedSlack P T, IsSlackOf P w.1 m ∧
              ∃ (α : PolytopeRing P T →+* ℝ) (β : IdealRing I →+* ℝ),
                (∀ s, α (algebraMap (MvPolynomial (V × Facet P) ℚ ⧸ normalizedSlackIdeal P T) (PolytopeRing P T) (Ideal.Quotient.mk (normalizedSlackIdeal P T) (X s))) = m s) ∧
                (∀ k, β (algebraMap (MvPolynomial (Fin n) ℚ ⧸ I) (IdealRing I) (Ideal.Quotient.mk I (X k))) = (Θ (classOf w)).1 k) ∧
                ∀ x : PolytopeRing P T, β (φ x) = α x := by
  intro d hd n I hI N
  obtain ⟨V, fV, P, h1, h2, h3⟩ := AuditExtra.Solution.theorem_J d hd n I hI N
  refine ⟨V, fV, P, h1, h2, fun T hT => ?_⟩
  obtain ⟨φ, Θ, h4, h5⟩ := h3 T ⟨hT.le, hT.acyclic, hT.spanning⟩
  refine ⟨φ, Θ, h4, fun w => ?_⟩
  obtain ⟨m, hm, h6, h7⟩ := h5 w
  exact ⟨m, hm, h6, AuditExtra.Challenge.evalAt (AuditExtra.Challenge.slackIdeal P T) (AuditExtra.Challenge.normalizedSlack P T) m hm (AuditExtra.Challenge.slackIdeal_zero hm),
    AuditExtra.Challenge.evalAt I (AuditExtra.Challenge.realZeros I) (Θ (classOf w)).1 (Θ (classOf w)).2 (Θ (classOf w)).2, fun s => evalAt_X _ _ _ _ _ s, fun k => evalAt_X _ _ _ _ _ k, h7⟩

/-- **Corollary 3.** For each `d ≥ 4` there is a `d`-polytope with rational vertices, unique up to projective maps, whose slack ideal is not radical, over any field of characteristic `0`. In Lean: one polytope `P` serves for
all fields `K` of characteristic `0` in the universe `u`, and `u` is arbitrary. This answers a question of Gouveia, Macchia, Thomas and Wiebe, whether slack ideals are always radical. -/
theorem corollary_3 :
    ∀ d : ℕ, 4 ≤ d → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), IsPolytope P ∧ (∀ a k, ∃ q : ℚ, P a k = q) ∧ ProjectivelyUnique P ∧
      ∀ (K : Type u) [Field K] [CharZero K], ¬ (slackIdeal K P).IsRadical := by
  intro d hd
  obtain ⟨V, fV, P, -, h1, h2, h3, -, h4⟩ := PT4.SlackRing.example_not_radical hd 2 le_rfl 0
  refine ⟨V, fV, P, h1, h3, h2, fun K _ _ h => h4 K ?_⟩
  rw [slackIdeal_eq] at h
  exact h

end RealizationSpaces
