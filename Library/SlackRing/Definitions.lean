/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.CyclicIdentity
public import Library.LocalStructure.NormalizedSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
The rings A_P and B_I before Theorem J of the paper, with the normalized slack matrices of Section 3.

=== HAND PROOF
P is a d-polytope with the vertices v, V its vertex names, `Fac v` its facets, T a spanning forest of the graph of the pairs (a, g) with a not on g.
C_P is the ring of the polynomials over ℚ in the names m(a,g), modulo: m(a,g) for a on g; m(a,g) - 1 for the edges of T; all minors of size d + 2.
A real point of a ℚ-algebra C is a homomorphism of ℚ-algebras C → ℝ. For a set S of real points, `At S` is C with all elements inverted that have no zero on S. If C is the ring of the polynomials modulo I, then the real points of C are the real zeros of I.
M(P) is the set of the real points of C_P with m(a,g) > 0 for each a not on g. A_P is `At (MP v T)`. B_I is `At` of the polynomials modulo I at the set of all real points.
`slackEqs_iff`: a point with coordinates x is a zero of the equations if and only if x is 0 at the incidences, 1 on T, and all minors of size d + 2 are 0; the value of a determinant is the determinant of the values.
`mp_nf`: the coordinates of the points of M(P) are the matrices of `NF v T` (zero pattern, positive elsewhere, 1 on T, rank at most d + 1), since the rank is at most d + 1 if and only if all minors of size d + 2 are 0 (`rank_le_iff`).
`at_realPointed`: a fraction a/s is a unit of `At S` if a has no zero on S.

=== STATEMENTS
The definitions `NoZero`, `At`, `slackEqs`, `CP`, `MP`, `AP`, `BI`, and the three facts above.
FIDELITY. In the paper the entries are 1 at the edges of a spanning forest, and all elements without a zero on M(P) are inverted; this is the definition here, with no saturation. The minors are given by all maps from d + 2 row and column numbers; a map with a repeated value gives the equation 0 = 0 and a permutation changes the sign only, so the ideal is the printed one.
-/

open MvPolynomial Matrix
namespace PT4.SlackRing

open PT4.GConv PT4.LocSch
open PU6 (IsPolytope ProjectivelyUnique)

section general

variable {C : Type} [CommRing C] [Algebra ℚ C]

/-- the elements without a zero on S -/
def NoZero (S : Set (C →ₐ[ℚ] ℝ)) : Submonoid C where
  carrier := {a | ∀ p ∈ S, p a ≠ 0}
  mul_mem' ha hb p hp := by rw [map_mul]; exact mul_ne_zero (ha p hp) (hb p hp)
  one_mem' p _ := by rw [map_one]; exact one_ne_zero

theorem mem_noZero {S : Set (C →ₐ[ℚ] ℝ)} {a : C} : a ∈ NoZero S ↔ ∀ p ∈ S, p a ≠ 0 := Iff.rfl

/-- C with all elements inverted that have no zero on S -/
abbrev At (S : Set (C →ₐ[ℚ] ℝ)) : Type := Localization (NoZero S)

/-- the point p of S as a homomorphism of the localized ring -/
noncomputable def atPt (S : Set (C →ₐ[ℚ] ℝ)) (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S) : At S →+* ℝ :=
  IsLocalization.lift (M := NoZero S) (g := p.toRingHom) fun y => isUnit_iff_ne_zero.2 (y.2 p hp)

theorem atPt_alg (S : Set (C →ₐ[ℚ] ℝ)) (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S) (a : C) : atPt S p hp (algebraMap C (At S) a) = p a :=
  IsLocalization.lift_eq _ a

/-- the localized ring with the points of S is real-pointed -/
theorem at_realPointed (S : Set (C →ₐ[ℚ] ℝ)) (hS : S.Nonempty) : RealPointed (At S) {q | ∃ (p : C →ₐ[ℚ] ℝ) (hp : p ∈ S), q = atPt S p hp} := by
  obtain ⟨p0, h0⟩ := hS
  refine ⟨⟨_, p0, h0, rfl⟩, fun r hr => ?_⟩
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (NoZero S) r
  have ha : a ∈ NoZero S := fun p hp q => by
    have k := congrArg (atPt S p hp) e
    rw [map_mul, atPt_alg, atPt_alg] at k
    have := mul_ne_zero (hr _ ⟨p, hp, rfl⟩) (s.2 p hp)
    exact this (k.trans q)
  have hu : IsUnit (algebraMap C (At S) a) := IsLocalization.map_units (At S) (⟨a, ha⟩ : NoZero S)
  rw [← e] at hu
  exact isUnit_of_mul_isUnit_left hu

end general

/-- the ring B_I of Theorem J for an ideal I: the polynomials modulo I, with all elements inverted that have no zero on the real zeros of I -/
abbrev BI {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) : Type := At (Set.univ : Set ((MvPolynomial σ ℚ ⧸ I) →ₐ[ℚ] ℝ))

section slack

variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v))

/-- the equations of the normalized slack matrices: 0 at the incidences, 1 on the forest, all minors of size d + 2 -/
def slackEqs : Set (MvPolynomial (V × Fac v) ℚ) :=
  {f | ∃ i, ∃ Z : Fac v, i ∈ Z.1 ∧ f = X (i, Z)} ∪ {f | ∃ i, ∃ Z : Fac v, T.Adj (.inl i) (.inr Z) ∧ f = X (i, Z) - 1} ∪
    {f | ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), f = (Matrix.of fun s l => (X (a s, b l) : MvPolynomial (V × Fac v) ℚ)).det}

/-- C_P -/
abbrev CP : Type := MvPolynomial (V × Fac v) ℚ ⧸ Ideal.span (slackEqs v T)

/-- the class of a polynomial in C_P -/
noncomputable def mk : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] CP v T := Ideal.Quotient.mkₐ ℚ _

/-- M(P): the real points of C_P with all entries off the incidences positive -/
def MP : Set (CP v T →ₐ[ℚ] ℝ) := {p | ∀ i, ∀ Z : Fac v, i ∉ Z.1 → 0 < p (mk v T (X (i, Z)))}

/-- A_P: C_P with all elements inverted that have no zero on M(P) -/
abbrev AP : Type := At (MP v T)

variable {v T}

theorem slackEqs_iff {A : Type} [CommRing A] [Algebra ℚ A] (x : V × Fac v → A) : (∀ f ∈ slackEqs v T, aeval x f = 0) ↔
    (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) ∧ (∀ i Z, T.Adj (.inl i) (.inr Z) → x (i, Z) = 1) ∧
      ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => x (a s, b l)).det = 0 := by
  have hd : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), aeval x (Matrix.of fun s l => (X (a s, b l) : MvPolynomial (V × Fac v) ℚ)).det = (Matrix.of fun s l => x (a s, b l)).det := fun a b => by
    rw [AlgHom.map_det]; congr 1; ext s l; simp
  constructor
  · intro h
    refine ⟨fun i Z hi => ?_, fun i Z ht => ?_, fun a b => ?_⟩
    · have := h _ (Or.inl (Or.inl ⟨i, Z, hi, rfl⟩)); rwa [aeval_X] at this
    · have := h _ (Or.inl (Or.inr ⟨i, Z, ht, rfl⟩)); rw [map_sub, aeval_X, map_one] at this; exact sub_eq_zero.1 this
    · have := h _ (Or.inr ⟨a, b, rfl⟩); rwa [hd] at this
  · rintro ⟨h1, h2, h3⟩ f ((⟨i, Z, hi, rfl⟩ | ⟨i, Z, ht, rfl⟩) | ⟨a, b, rfl⟩)
    · rw [aeval_X]; exact h1 i Z hi
    · rw [map_sub, aeval_X, map_one, h2 i Z ht, sub_self]
    · rw [hd]; exact h3 a b

/-- a homomorphism of C_P is given by its values on the entries -/
theorem cp_hom (p : CP v T →ₐ[ℚ] ℝ) (f : MvPolynomial (V × Fac v) ℚ) : p (mk v T f) = aeval (fun q => p (mk v T (X q))) f := by
  have : p.comp (mk v T) = aeval (fun q => p (mk v T (X q))) := MvPolynomial.algHom_ext fun q => by simp
  exact congrArg (fun g : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ => g f) this

theorem mk_zero {f : MvPolynomial (V × Fac v) ℚ} (h : f ∈ slackEqs v T) : mk v T f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

/-- the points of M(P) are the normal forms of the slack matrices -/
theorem mp_nf [Fintype V] {p : CP v T →ₐ[ℚ] ℝ} (hp : p ∈ MP v T) : (fun q => p (mk v T (X q))) ∈ NF v T := by
  obtain ⟨h1, h2, h3⟩ := (slackEqs_iff (T := T) (fun q => p (mk v T (X q)))).1 fun f hf => by rw [← cp_hom, mk_zero hf, map_zero]
  exact ⟨⟨h1, hp⟩, (rank_le_iff _ _).2 fun a b => h3 a b, h2⟩

/-- each normal form is a point of M(P) -/
theorem nf_mp [Fintype V] {x : V × Fac v → ℝ} (hx : x ∈ NF v T) : ∃ p ∈ MP v T, ∀ f, p (mk v T f) = aeval x f := by
  have h0 : ∀ f ∈ Ideal.span (slackEqs v T), (aeval x : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ) f = 0 := fun f hf => by
    have : Ideal.span (slackEqs v T) ≤ RingHom.ker (aeval x : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ) :=
      Ideal.span_le.2 ((slackEqs_iff x).2 ⟨hx.1.zero, hx.2.2, fun a b => (rank_le_iff _ _).1 hx.2.1 a b⟩)
    exact this hf
  refine ⟨Ideal.Quotient.liftₐ _ (aeval x) h0, fun i Z hi => ?_, fun f => rfl⟩
  show 0 < (aeval x : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ) (X (i, Z))
  rw [aeval_X]; exact hx.1.pos i Z hi

end slack

end PT4.SlackRing
