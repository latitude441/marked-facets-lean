/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.Recognition

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the ring of an ideal and the ring of the step system of the ideal are isomorphic.

=== HAND PROOF
Let R be the polynomials over ℚ modulo W, localized at the elements without a zero on a set S of real points, and let R' be the ring `BI` of an ideal J with the names y_j. Let G_j be elements of R with:
(a) at each test ring near a point of S, the images of the G_j are a zero of J;
(b) each zero of J over a test ring near a real zero of J is the image of the G_j at a solution of W near a point of S;
(c) each name of W is in each ℚ-subalgebra of R that contains the G_j and the inverses of its units of R.
Then y_j ↦ G_j gives an isomorphism R' ≅ R that takes the points of S to the real zeros of J, all of them (`PtIso`; use (a) and (b) for the test ring ℝ).
Proof. f(G) = 0 for f in J by (a) and `local_global`. If f has no real zero on V(J), then f(G) is not 0 at each point of S by (a) for the test ring ℝ, so f(G) is a unit of R. So there is Φ : R' → R. By (b), each homomorphism of R' to a test ring that is given by a zero is χ' ∘ Φ. So Φ is injective by `local_global` and it reflects units. So the image is a subalgebra as in (c). It contains the names, so Φ is surjective (`at_surj`).

=== STATEMENTS
`ring_iso`.
FIDELITY. R' is `BI (Ideal.span W')`: J is given by a set W' of polynomials. The hypotheses are over all test rings `Loc A`.
-/

open MvPolynomial PT4.LocSch PT4.Ger
namespace PT4.SlackRing

section

variable {σ τ : Type} {W : Set (MvPolynomial σ ℚ)} {W' : Set (MvPolynomial τ ℚ)} {S : Set (CW W →ₐ[ℚ] ℝ)}

/-- homomorphisms of the polynomials over ℚ commute with the values -/
theorem evq_hom {R A : Type} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℝ A] (χ : R →+* A) (G : τ → R) (f : MvPolynomial τ ℚ) : χ (aeval G f) = evq (fun j => χ (G j)) f := by
  have : (χ.comp (aeval G : MvPolynomial τ ℚ →ₐ[ℚ] R).toRingHom) = evq fun j => χ (G j) := MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun j => by
    show χ (aeval G (X j)) = evq _ (X j)
    rw [aeval_X, evq_X]
  exact congrArg (fun φ : MvPolynomial τ ℚ →+* A => φ f) this

/-- THE RING OF AN IDEAL FROM ITS POINTS OVER ALL TEST RINGS -/
theorem ring_iso [Finite σ] [Finite τ] (hS : S.Nonempty) (G : τ → At S)
    (ha : ∀ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A) (χ : At S →+* A), Sol x L z χ → ∀ f ∈ W', evq (fun j => χ (G j)) f = 0)
    (hb : ∀ (y0 : τ → ℝ), (∀ f ∈ W', evq y0 f = 0) → ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : τ → A), (∀ j, L.π (y j) = y0 j) → (∀ f ∈ W', evq y f = 0) →
      ∃ x ∈ S, ∃ z : σ → A, (∀ i, L.π (z i) = x (mkW W (X i))) ∧ (∀ f ∈ W, evq z f = 0) ∧ ∀ χ : At S →+* A, Sol x L z χ → ∀ j, χ (G j) = y j)
    (hc : ∀ P : Subalgebra ℚ (At S), (∀ j, G j ∈ P) → (∀ u ∈ P, ∀ n, u * n = 1 → n ∈ P) → ∀ i, algebraMap (CW W) (At S) (mkW W (X i)) ∈ P) :
    ∃ φ : BI (Ideal.span W') ≃ₐ[ℚ] At S, PtIso φ := by
  have h0 : ∀ f ∈ W', aeval G f = 0 := fun f hf => local_global _ fun x hx A _ _ L z r0 r1 χ hχ => by
    rw [evq_hom]; exact ha x hx A L z χ ⟨r0, r1, hχ⟩ f hf
  let g : CW W' →ₐ[ℚ] At S := Ideal.Quotient.liftₐ _ (aeval G) fun f hf => by
    have : Ideal.span W' ≤ RingHom.ker (aeval G : MvPolynomial τ ℚ →ₐ[ℚ] At S) := Ideal.span_le.2 h0
    exact this hf
  let U : Set (CW W' →ₐ[ℚ] ℝ) := Set.univ
  let Φ : At U →+* At S := IsLocalization.lift (M := NoZero U) (g := g.toRingHom) fun y => at_unit hS fun x hx =>
    y.2 ((atPt S x hx).toRatAlgHom.comp g) (Set.mem_univ _)
  have Φm : ∀ f, Φ (algebraMap (CW W') (At U) (mkW W' f)) = aeval G f := fun f => IsLocalization.lift_eq _ _
  have back : ∀ (p : CW W' →ₐ[ℚ] ℝ) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : τ → A), (∀ j, L.π (y j) = p (mkW W' (X j))) → (∀ f ∈ W', evq y f = 0) →
      ∀ χ : At U →+* A, (∀ f, χ (algebraMap (CW W') (At U) (mkW W' f)) = evq y f) → ∃ x ∈ S, ∃ (z : σ → A) (χ' : At S →+* A), Sol x L z χ' ∧ χ'.comp Φ = χ := fun p A _ _ L y r0 r1 χ hχ => by
    obtain ⟨x, hx, z, z0, z1, z2⟩ := hb (fun j => p (mkW W' (X j))) (fun f hf => by rw [evq_real, ← pt_val, mkW_zero.2 (Ideal.subset_span hf), map_zero]) A L y r0 r1
    obtain ⟨χ', hχ'⟩ := hom_ex (S := S) L hx z0 z1
    have t := z2 χ' ⟨z0, z1, hχ'⟩
    refine ⟨x, hx, z, χ', ⟨z0, z1, hχ'⟩, at_ext fun f => ?_⟩
    show χ' (Φ _) = _
    rw [Φm, hχ, evq_hom, funext t]
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun r hr => local_global (S := U) r fun p _ A _ _ L y r0 r1 χ hχ => by
    obtain ⟨-, -, -, χ', -, e⟩ := back p A L y r0 r1 χ hχ
    rw [← e]; show χ' (Φ r) = 0; rw [hr, map_zero]
  have hU : U.Nonempty := by obtain ⟨x, hx⟩ := hS; exact ⟨(atPt S x hx).toRatAlgHom.comp g, Set.mem_univ _⟩
  have refl : ∀ r, IsUnit (Φ r) → IsUnit r := fun r hr => at_unit hU fun p hp => by
    have hs := atpt_sol (S := U) hp
    obtain ⟨-, -, -, χ', -, e⟩ := back p ℝ locR _ hs.res hs.zero _ hs.val
    have : atPt U p hp r = χ' (Φ r) := by rw [← e]; rfl
    rw [this]; exact (hr.map χ').ne_zero
  have surj := at_surj Φ refl fun i => hc Φ.toRatAlgHom.range (fun j => ⟨algebraMap (CW W') (At U) (mkW W' (X j)), by show Φ _ = _; rw [Φm, aeval_X]⟩) (by
    rintro _ ⟨r, rfl⟩ n hn
    obtain ⟨m, hm⟩ := (refl r (IsUnit.of_mul_eq_one n hn)).exists_right_inv
    refine ⟨m, ?_⟩
    have k := congrArg Φ hm
    rw [map_mul, map_one] at k
    show Φ m = n
    have hn' : Φ r * n = 1 := hn
    linear_combination n * k - Φ m * hn') i
  refine ⟨AlgEquiv.ofBijective Φ.toRatAlgHom ⟨inj, surj⟩, fun x hx => ⟨(atPt S x hx).toRatAlgHom.comp g, Set.mem_univ _, fun r => ?_⟩, fun p hp => ?_⟩
  · have : (atPt S x hx).comp Φ = atPt U ((atPt S x hx).toRatAlgHom.comp g) (Set.mem_univ _) := at_ext fun f => by
      rw [atPt_alg]
      exact congrArg (atPt S x hx) (Φm f)
    exact congrArg (fun φ : At U →+* ℝ => φ r) this
  · have hs := atpt_sol (S := U) hp
    obtain ⟨x, hx, z, χ', hs', e⟩ := back p ℝ locR _ hs.res hs.zero _ hs.val
    have hz : z = fun i => x (mkW W (X i)) := funext hs'.res
    have e' : χ' = atPt S x hx := at_ext fun f => by rw [hs'.val, (atpt_sol hx).val, hz]
    refine ⟨x, hx, fun r => ?_⟩
    show _ = atPt U p hp r
    rw [← e, e']; rfl

end

end PT4.SlackRing
