/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.Definitions
public import Library.SlackRing.Descent
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4. Section A.10 computes in the ring A_P itself; this file has the step that allows computations in the local rings over ℝ at all real points instead.

=== HAND PROOF
Let W be a set of polynomials over ℚ in finitely many names, C the ring of the polynomials modulo W, S a set of real points of C, and R = `At S` (all elements inverted that have no zero on S).
(1) `hom_ex`. Let A be a test ring over ℝ (`Loc`), x in S, and z a solution of W over A with the residue x. Then there is one homomorphism χ : R → A with χ(f) = f(z), and its residue is the value at x: if s has no zero on S, then s(z) has the residue s(x) ≠ 0, so it is a unit.
(2) `descent_real`. Let a be a polynomial over ℚ that is 0 in the local ring over ℝ at the real point p. Then u a is in the ideal of W for a polynomial u over ℚ with u(p) ≠ 0. Proof: c a is in the ideal of W over ℝ for a polynomial c over ℝ with c(p) ≠ 0. Write the coefficients of c in a basis b_i of ℝ over ℚ: c = Σ b_i c_i with c_i over ℚ.
So c_i(p) ≠ 0 for some i, and c_i a is in the ideal of W, since the ideal over ℝ is taken to the ideal over ℚ by each ℚ-linear map ℝ → ℚ on the coefficients.
(3) `local_global`. An element b of R that is 0 under each χ of (1) is 0. Proof: b = a/s. Let J be the ideal of all u with u a in the ideal of W. By (2), for A the local ring at x, J has an element that is not 0 at x, for each x in S. J has finitely many generators u_1, .., u_k, and q = Σ u_i² is in J and has no zero on S. So q is a unit of R and q a = 0, so a = 0.

=== STATEMENTS
`mkW`, `evq`, `hom_ex`, `descent_real`, `local_global`, `local_eq`.
FIDELITY. R is `At S` of `Library/SlackRing/Definitions.lean`. In (3) the hypothesis is over all test rings, all solutions and all χ; the proof uses the local rings at the points of S only.
-/

open MvPolynomial PT4.LocSch PT4.Ger
namespace PT4.SlackRing

section

variable {σ : Type}

/-- the polynomials over ℚ modulo W -/
abbrev CW (W : Set (MvPolynomial σ ℚ)) : Type := MvPolynomial σ ℚ ⧸ Ideal.span W

/-- the class of a polynomial -/
noncomputable def mkW (W : Set (MvPolynomial σ ℚ)) : MvPolynomial σ ℚ →ₐ[ℚ] CW W := Ideal.Quotient.mkₐ ℚ _

/-- the value of a polynomial over ℚ at a point over an ℝ-algebra -/
noncomputable def evq {A : Type} [CommRing A] [Algebra ℝ A] (z : σ → A) : MvPolynomial σ ℚ →+* A := (aeval z : MvPolynomial σ ℝ →ₐ[ℝ] A).toRingHom.comp (map (algebraMap ℚ ℝ))

theorem evq_def {A : Type} [CommRing A] [Algebra ℝ A] (z : σ → A) (f : MvPolynomial σ ℚ) : evq z f = aeval z (map (algebraMap ℚ ℝ) f) := rfl

theorem evq_X {A : Type} [CommRing A] [Algebra ℝ A] (z : σ → A) (i : σ) : evq z (X i) = z i := by rw [evq_def, map_X, aeval_X]

theorem evq_C {A : Type} [CommRing A] [Algebra ℝ A] (z : σ → A) (q : ℚ) : evq z (C q) = algebraMap ℝ A (q : ℝ) := by rw [evq_def, map_C, aeval_C]; rfl

theorem evq_real (y : σ → ℝ) (f : MvPolynomial σ ℚ) : evq y f = aeval y f := by rw [evq_def, aeval_map_algebraMap]

theorem evq_pi {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {z : σ → A} {y : σ → ℝ} (h : ∀ i, L.π (z i) = y i) (f : MvPolynomial σ ℚ) : L.π (evq z f) = aeval y f := by
  rw [evq_def, ← hom_aeval, funext h, ← evq_def, evq_real]

variable {W : Set (MvPolynomial σ ℚ)}

theorem mkW_surj (c : CW W) : ∃ f, mkW W f = c := Ideal.Quotient.mk_surjective c

theorem mkW_zero {f : MvPolynomial σ ℚ} : mkW W f = 0 ↔ f ∈ Ideal.span W := Ideal.Quotient.eq_zero_iff_mem

/-- a point is given by its coordinates -/
theorem pt_val (x : CW W →ₐ[ℚ] ℝ) (f : MvPolynomial σ ℚ) : x (mkW W f) = aeval (fun i => x (mkW W (X i))) f := by
  have : x.comp (mkW W) = aeval (fun i => x (mkW W (X i))) := MvPolynomial.algHom_ext fun q => by simp
  exact congrArg (fun g : MvPolynomial σ ℚ →ₐ[ℚ] ℝ => g f) this

theorem evq_ideal {A : Type} [CommRing A] [Algebra ℝ A] {z : σ → A} (h : ∀ f ∈ W, evq z f = 0) {f : MvPolynomial σ ℚ} (hf : f ∈ Ideal.span W) : evq z f = 0 := by
  have : Ideal.span W ≤ RingHom.ker (evq z) := Ideal.span_le.2 h
  exact this hf

/-- two homomorphisms from the localized ring that agree on the polynomials are equal -/
theorem at_ext {S : Set (CW W →ₐ[ℚ] ℝ)} {A : Type} [CommRing A] {χ χ' : At S →+* A} (h : ∀ f, χ (algebraMap _ _ (mkW W f)) = χ' (algebraMap _ _ (mkW W f))) : χ = χ' :=
  IsLocalization.ringHom_ext (NoZero S) (RingHom.ext fun c => by obtain ⟨f, rfl⟩ := mkW_surj c; exact h f)

/-- the homomorphism to a test ring that is given by a solution near a point of S -/
theorem hom_ex {S : Set (CW W →ₐ[ℚ] ℝ)} {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {x : CW W →ₐ[ℚ] ℝ} (hx : x ∈ S) {z : σ → A} (hz : ∀ i, L.π (z i) = x (mkW W (X i)))
    (h0 : ∀ f ∈ W, evq z f = 0) : ∃ χ : At S →+* A, ∀ f, χ (algebraMap _ _ (mkW W f)) = evq z f := by
  let g : CW W →+* A := Ideal.Quotient.lift _ (evq z) fun f hf => evq_ideal h0 hf
  have hg : ∀ f, g (mkW W f) = evq z f := fun f => rfl
  refine ⟨IsLocalization.lift (M := NoZero S) (g := g) fun y => ?_, fun f => (IsLocalization.lift_eq _ _).trans (hg f)⟩
  obtain ⟨f, hf⟩ := mkW_surj y.1
  rw [← hf, hg]
  refine L.unit ?_
  rw [evq_pi L hz, ← pt_val, hf]
  exact y.2 x hx

/-- the residue of χ is the value at the point -/
theorem hom_res {S : Set (CW W →ₐ[ℚ] ℝ)} {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {x : CW W →ₐ[ℚ] ℝ} (hx : x ∈ S) {z : σ → A} (hz : ∀ i, L.π (z i) = x (mkW W (X i)))
    {χ : At S →+* A} (hχ : ∀ f, χ (algebraMap _ _ (mkW W f)) = evq z f) (b : At S) : L.π (χ b) = atPt S x hx b := by
  have : (L.π : A →+* ℝ).comp χ = atPt S x hx := at_ext fun f => by
    rw [atPt_alg, pt_val]
    show L.π (χ _) = _
    rw [hχ, evq_pi L hz]
  exact congrArg (fun g : At S →+* ℝ => g b) this

/-! ## Descent at a real point -/

/-- a polynomial over ℝ with a value that is not 0 has a ℚ-linear image with a value that is not 0 -/
theorem exists_lam_real {c : MvPolynomial σ ℝ} {p : σ → ℝ} (hc : aeval p c ≠ 0) : ∃ l : ℝ →ₗ[ℚ] ℚ, aeval p (La l c) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  refine hc ?_
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := c.support.biUnion fun m => (b.repr (c.coeff m)).support
  have e : c = ∑ i ∈ s, C (b i) * map (algebraMap ℚ ℝ) (La (b.coord i) c) := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, La_coeff]
    by_cases hm : m ∈ c.support
    · have k := b.linearCombination_repr (c.coeff m)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun m => (b.repr (c.coeff m)).support) hm) (fun i a => a • b i) (fun i _ => zero_smul _ _)] at k
      refine k.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Algebra.smul_def, mul_comm]; rfl
    · rw [notMem_support_iff.1 hm]; simp
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, aeval_map_algebraMap, h, mul_zero]

theorem range_val (W : Set (MvPolynomial σ ℚ)) : Set.range (Subtype.val : W → MvPolynomial σ ℚ) = W := Subtype.range_val

/-- a polynomial over ℚ that is 0 in the local ring over ℝ at p is killed by a polynomial over ℚ that is not 0 at p -/
theorem descent_real {p : σ → ℝ} (hp : ∀ k, aeval p (GR (Subtype.val : W → MvPolynomial σ ℚ) k) = 0) {a : MvPolynomial σ ℚ} (ha : evq (xi hp) a = 0) : ∃ u, aeval p u ≠ 0 ∧ u * a ∈ Ideal.span W := by
  rw [evq_def, aeval_xi] at ha
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (Sp0 hp) (Ol hp) _).1 ha
  obtain ⟨c', hc'⟩ := mq_surj (c : Rq (GR (Subtype.val : W → MvPolynomial σ ℚ)))
  have c0 : aeval p c' ≠ 0 := by have := (mem_S hp _).1 c.2; rwa [← hc', qv_mk] at this
  rw [← hc', ← map_mul] at hc
  have hI : c' * map (algebraMap ℚ ℝ) a ∈ Ideal.span (Set.range (GR (Subtype.val : W → MvPolynomial σ ℚ))) := Ideal.Quotient.eq_zero_iff_mem.1 hc
  obtain ⟨l, hl⟩ := exists_lam_real c0
  have := La_ideal _ l hI
  rw [La_mul, range_val] at this
  exact ⟨_, hl, this⟩

/-- FROM THE LOCAL RINGS TO THE RING: an element of the localized ring that is 0 in each test ring at each point of S is 0 -/
theorem local_global [Finite σ] {S : Set (CW W →ₐ[ℚ] ℝ)} (b : At S)
    (h : ∀ (x : CW W →ₐ[ℚ] ℝ), x ∈ S → ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A), (∀ i, L.π (z i) = x (mkW W (X i))) → (∀ f ∈ W, evq z f = 0) →
      ∀ χ : At S →+* A, (∀ f, χ (algebraMap _ _ (mkW W f)) = evq z f) → χ b = 0) : b = 0 := by
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (NoZero S) b
  obtain ⟨a, rfl⟩ := mkW_surj r
  have hs : IsUnit (algebraMap (CW W) (At S) s) := IsLocalization.map_units (At S) s
  suffices H : algebraMap (CW W) (At S) (mkW W a) = 0 by
    have e' : b * algebraMap (CW W) (At S) s = 0 := e.trans H
    exact hs.mul_left_eq_zero.1 e'
  let J : Ideal (MvPolynomial σ ℚ) := LinearMap.ker ((Ideal.Quotient.mkₐ (MvPolynomial σ ℚ) (Ideal.span W)).toLinearMap ∘ₗ LinearMap.mulRight (MvPolynomial σ ℚ) a)
  have hJ : ∀ u, u ∈ J ↔ u * a ∈ Ideal.span W := fun u => by
    rw [LinearMap.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨g, hg⟩ := IsNoetherian.noetherian J
  let q := ∑ u ∈ g, u ^ 2
  have hq : q ∈ J := Ideal.sum_mem _ fun u hu => by
    rw [pow_two]; exact Ideal.mul_mem_left _ _ (hg ▸ Submodule.subset_span hu)
  have q0 : mkW W q ∈ NoZero S := fun x hx k => by
    have hp : ∀ k, aeval (fun i => x (mkW W (X i))) (GR (Subtype.val : W → MvPolynomial σ ℚ) k) = 0 := fun k => by
      show evq _ k.1 = 0
      rw [evq_real, ← pt_val, mkW_zero.2 (Ideal.subset_span k.2), map_zero]
    have hz : ∀ i, (LO hp).π (xi hp i) = x (mkW W (X i)) := (xiZ hp).2.1
    have h0 : ∀ f ∈ W, evq (xi hp) f = 0 := fun f hf => (xiZ hp).2.2 ⟨f, hf⟩
    obtain ⟨χ, hχ⟩ := hom_ex (S := S) (LO hp) hx hz h0
    have hb := h x hx _ (LO hp) (xi hp) hz h0 χ hχ
    have ha : evq (xi hp) a = 0 := by
      rw [← hχ, ← e, map_mul, hb, zero_mul]
    obtain ⟨u, u0, hu⟩ := descent_real hp ha
    refine u0 ?_
    rw [pt_val, map_sum] at k
    have k1 : ∀ w ∈ g, aeval (fun i => x (mkW W (X i))) w = 0 := fun w hw => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by rw [map_pow]; positivity).1 k w hw
      rw [map_pow] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have k2 : J ≤ RingHom.ker (aeval (fun i => x (mkW W (X i))) : MvPolynomial σ ℚ →ₐ[ℚ] ℝ) := by
      rw [← hg]; exact Submodule.span_le.2 k1
    exact k2 ((hJ u).2 hu)
  have hu : IsUnit (algebraMap (CW W) (At S) (mkW W q)) := IsLocalization.map_units (At S) (⟨_, q0⟩ : NoZero S)
  refine hu.mul_right_eq_zero.1 ?_
  rw [← map_mul, ← map_mul, mkW_zero.2 ((hJ q).1 hq), map_zero]

/-- two elements that agree in each test ring at each point of S are equal -/
theorem local_eq [Finite σ] {S : Set (CW W →ₐ[ℚ] ℝ)} {b b' : At S}
    (h : ∀ (x : CW W →ₐ[ℚ] ℝ), x ∈ S → ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A), (∀ i, L.π (z i) = x (mkW W (X i))) → (∀ f ∈ W, evq z f = 0) →
      ∀ χ : At S →+* A, (∀ f, χ (algebraMap _ _ (mkW W f)) = evq z f) → χ b = χ b') : b = b' :=
  sub_eq_zero.1 (local_global _ fun x hx A _ _ L z hz h0 χ hχ => by rw [map_sub, h x hx A L z hz h0 χ hχ, sub_self])

end

end PT4.SlackRing
