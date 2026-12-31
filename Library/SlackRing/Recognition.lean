/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.LocalGlobal
public import Library.SlackRing.SlackMinors
public import Library.SlackRing.TruncatedRing
public import Library.SlackRing.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the step from the realizations over test rings to the ring A_P, in a form that does not use the construction of the polytope. It takes the place of (R2) and of the paragraph "The isomorphism" in Section A.10.

=== HAND PROOF
Let v be a d-polytope. Let R = `At S` be the polynomials over ℚ modulo W, localized at the elements without a zero on the set S of real points. Let g_i, i a vertex, be vectors over R (`Rep`) such that
(real) at each test ring near a point of S, the images of the g_i are equivalent to a realization of v over the test ring;
(all) each class of real realizations of v has a member w and a point x of S such that each realization over a test ring near w is equivalent to the images of the g_i at a solution near x;
(gen) for each name t of W there are two vertices i0, i1 and two facets Z, Z' such that the values a0, a1 of a form of Z at g_(i0), g_(i1) and the values b0, b1 of a form of Z' satisfy (t + h)(r a0 b1 + r' a1 b0) = r'' a0 b1 with integers h, r, r', r'', and r a0 b1 + r' a1 b0 is a unit, at each test ring.
Then there is an isomorphism of A_P and R over ℚ, for each spanning forest T, that takes the points of S to the points of M(P), all of them (`PtIso`).
(1) The determinants D(i,Z) = det(g(j_1), .., g(j_d), g_i), with d vertices j on Z, are units of R off the incidences, since they are not 0 at the points of S, and are 0 at the incidences by `local_global`. Scale them by units to 1 on T. This gives a table m(i,Z) over R. All minors of size d + 2 are 0, since D(i,Z) is a linear form of Z at g_i. So there is α : C_P → R with α(X(i,Z)) = m(i,Z).
(2) At each test ring near a point of S the image of m is the normalized slack matrix of the realization (`table_eq`). So the points of S go to points of M(P), and α extends to A_P.
(3) By (all), each homomorphism χ from A_P to a test ring near a point of M(P) that is given by a matrix is χ' ∘ α for a χ' from R. So α is injective by `local_global`, and an element of A_P is a unit if its image is a unit.
(4) By (gen) and `local_eq`, (t + h) α(e) = r'' α(..) with α(e) a unit, so t is in the image. An element of R is a quotient of polynomials in the names, so α is surjective.
(5) By (2) the points of S go to points of M(P). By (3) for the test ring ℝ each point of M(P) comes from a point of S.

=== STATEMENTS
`Sol`, `Rep`, `atpt_sol`, `at_unit`, `at_surj`, `recognize`.
FIDELITY. A_P is `AP v T` of `Library/SlackRing/Definitions.lean`, as printed. The vectors g_i over R are data; the three conditions are the fields of `Rep`.
-/

open Module Matrix MvPolynomial
set_option linter.unusedSectionVars false
namespace PT4.SlackRing

open PT4.LocSch PT4.GConv PT4.LocSco PT4.Ger
open PU6 (IsPolytope)
open PT4.G (Real Cls cl base)

section

variable {σ : Type} {W : Set (MvPolynomial σ ℚ)}

/-- χ is given by a solution z near the point x -/
structure Sol {S : Set (CW W →ₐ[ℚ] ℝ)} (x : CW W →ₐ[ℚ] ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A) (χ : At S →+* A) : Prop where
  res : ∀ i, L.π (z i) = x (mkW W (X i))
  zero : ∀ f ∈ W, evq z f = 0
  val : ∀ f, χ (algebraMap (CW W) (At S) (mkW W f)) = evq z f

/-- a point of S is given by its coordinates -/
theorem atpt_sol {S : Set (CW W →ₐ[ℚ] ℝ)} {x : CW W →ₐ[ℚ] ℝ} (hx : x ∈ S) : Sol x locR (fun i => x (mkW W (X i))) (atPt S x hx) where
  res _ := rfl
  zero f hf := by rw [evq_real, ← pt_val, mkW_zero.2 (Ideal.subset_span hf), map_zero]
  val f := by rw [atPt_alg, evq_real, ← pt_val]

/-- an element of the localized ring that is not 0 at the points is a unit -/
theorem at_unit {S : Set (CW W →ₐ[ℚ] ℝ)} (hS : S.Nonempty) {b : At S} (h : ∀ x (hx : x ∈ S), atPt S x hx b ≠ 0) : IsUnit b :=
  (at_realPointed S hS).2 b fun _ ⟨x, hx, e⟩ => by rw [e]; exact h x hx

/-- a homomorphism to the localized ring that has all names in its image and reflects units is surjective -/
theorem at_surj {S : Set (CW W →ₐ[ℚ] ℝ)} {B : Type} [CommRing B] [Algebra ℚ B] (α : B →+* At S) (refl : ∀ r, IsUnit (α r) → IsUnit r)
    (names : ∀ t : σ, ∃ r, α r = algebraMap (CW W) (At S) (mkW W (X t))) : Function.Surjective α := by
  let ι : MvPolynomial σ ℚ →+* At S := (algebraMap (CW W) (At S)).comp (mkW W).toRingHom
  have pol : ∀ f, ∃ r, α r = ι f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C q => exact ⟨algebraMap ℚ _ q, congrArg (fun φ : ℚ →+* At S => φ q) (RingHom.ext_rat (α.comp (algebraMap ℚ B)) (ι.comp C))⟩
    | add f g hf hg =>
      obtain ⟨r, hr⟩ := hf
      obtain ⟨s, hs⟩ := hg
      exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩
    | mul_X f i hf =>
      obtain ⟨r, hr⟩ := hf
      obtain ⟨s, hs⟩ := names i
      exact ⟨r * s, by rw [map_mul, map_mul, hr, hs]; rfl⟩
  intro y
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (NoZero S) y
  obtain ⟨f, rfl⟩ := mkW_surj r
  obtain ⟨g, hg⟩ := mkW_surj (s : CW W)
  obtain ⟨p, hp⟩ := pol f
  obtain ⟨q, hq⟩ := pol g
  have hs : IsUnit (algebraMap (CW W) (At S) s) := IsLocalization.map_units (At S) s
  have hq' : α q = algebraMap (CW W) (At S) s := by rw [hq, ← hg]; rfl
  rw [← hq'] at hs
  obtain ⟨n, hn⟩ := (refl _ hs).exists_right_inv
  refine ⟨p * n, ?_⟩
  have k := congrArg α hn
  rw [map_mul, map_one] at k
  have e' : y * α q = α p := by rw [hq', hp]; exact e
  rw [map_mul, ← e']
  linear_combination y * k

variable {V : Type} {d : ℕ}

/-- vectors over a localized ring that represent all realizations of v over all test rings, and from which the names can be computed -/
structure Rep (v : V → Fin d → ℝ) (S : Set (CW W →ₐ[ℚ] ℝ)) (gB : V → Fin (d + 1) → At S) : Prop where
  real : ∀ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A) (χ : At S →+* A), Sol x L z χ →
    ∃ (w : Real v) (X : V → Fin (d + 1) → A), AReal L w.1 X ∧ Eqv L X fun i k => χ (gB i k)
  all : ∀ c : Cls v, ∃ w : Real v, cl w = c ∧ ∃ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (X : V → Fin (d + 1) → A), AReal L w.1 X →
    ∃ z : σ → A, (∀ i, L.π (z i) = x (mkW W (MvPolynomial.X i))) ∧ (∀ f ∈ W, evq z f = 0) ∧ ∀ χ : At S →+* A, Sol x L z χ → Eqv L X fun i k => χ (gB i k)
  gen : ∀ t : σ, ∃ (i0 i1 : V) (Z Z' : Fac v) (h r r' r'' : ℤ), ∀ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : σ → A) (χ : At S →+* A), Sol x L z χ →
    ∃ β β' : Fin (d + 1) → A, (∀ i ∈ Z.1, (β ⬝ᵥ fun k => χ (gB i k)) = 0) ∧ (∀ i ∈ Z'.1, (β' ⬝ᵥ fun k => χ (gB i k)) = 0) ∧
      IsUnit (β ⬝ᵥ fun k => χ (gB i0 k)) ∧ IsUnit (β' ⬝ᵥ fun k => χ (gB i1 k)) ∧
      IsUnit ((r : A) * ((β ⬝ᵥ fun k => χ (gB i0 k)) * (β' ⬝ᵥ fun k => χ (gB i1 k))) + (r' : A) * ((β ⬝ᵥ fun k => χ (gB i1 k)) * (β' ⬝ᵥ fun k => χ (gB i0 k)))) ∧
      (z t + h) * ((r : A) * ((β ⬝ᵥ fun k => χ (gB i0 k)) * (β' ⬝ᵥ fun k => χ (gB i1 k))) + (r' : A) * ((β ⬝ᵥ fun k => χ (gB i1 k)) * (β' ⬝ᵥ fun k => χ (gB i0 k)))) =
        r'' * ((β ⬝ᵥ fun k => χ (gB i0 k)) * (β' ⬝ᵥ fun k => χ (gB i1 k)))

variable [Fintype V] {v : V → Fin d → ℝ} {S : Set (CW W →ₐ[ℚ] ℝ)} {gB : V → Fin (d + 1) → At S}

/-- FROM THE DEFORMATION FUNCTOR TO THE RING: vectors over a localized ring R that represent the realizations of v over all test rings give an isomorphism of A_P and R -/
theorem recognize [Finite σ] (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) (H : Rep v S gB) : ∃ φ : AP v T ≃ₐ[ℚ] At S, PtIso φ := by
  classical
  obtain ⟨Θ, h1, -, -, -⟩ := classes_are_matrices hv hT
  obtain ⟨b, z, hb⟩ := frame0 hv
  have hS : S.Nonempty := by obtain ⟨w, -, x, hx, -⟩ := H.all (cl (base hv)); exact ⟨x, hx⟩
  -- the matrix of a realization over a test ring
  have ctx : ∀ w : Real v, ∃ c ∈ NF v T, ∃ k a, Ctx w c k a := fun w => by
    obtain ⟨k, a, C⟩ := ctx_of (Θ (cl w)).2.1 ((h1 w _).1 rfl)
    exact ⟨_, (Θ (cl w)).2, k, a, C⟩
  have tab : ∀ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : σ → A) (χ : At S →+* A), Sol x L y χ → ∃ (w : Real v) (c : V × Fac v → ℝ) (k : V → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (M : V × Fac v → A),
      c ∈ NF v T ∧ Ctx w c k a ∧ Pt L T c M ∧ Eqv L (Fm z (Wm a z)⁻¹ M) fun i k => χ (gB i k) := fun x hx A _ _ L y χ hs => by
    obtain ⟨w, Y, hY, e⟩ := H.real x hx A L y χ hs
    obtain ⟨c, hc, k, a, C⟩ := ctx w
    obtain ⟨M, hM, e'⟩ := fm_surj L hT hb C (C.ind hb).2 hc.2.2 hY
    exact ⟨w, c, k, a, M, hc, C, hM, (Eqv.equivalence L V (d + 1)).trans e' e⟩
  -- (1) the table of the determinants
  choose j hj hj' using flag_fac hv
  let D : V → Fac v → At S := fun i Z => (Matrix.of fun s => gB ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det
  have mD : ∀ {A : Type} [CommRing A] (χ : At S →+* A) i Z, χ (D i Z) = (Matrix.of fun s => (fun i k => χ (gB i k)) ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det := fun χ i Z => by
    show χ (Matrix.det _) = _
    rw [RingHom.map_det]; rfl
  have uD : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (D i Z) := fun i Z hi => at_unit hS fun x hx => by
    obtain ⟨w, Y, hY, e⟩ := H.real x hx ℝ locR _ _ (atpt_sol hx)
    obtain ⟨c, -, k, a, C⟩ := ctx w
    obtain ⟨z', hz'⟩ := hj' Z i hi
    obtain ⟨c', uc, h⟩ := eqv_det e (Fin.snoc (j Z) i)
    rw [mD, h]
    exact (uc.mul (det_unit hY C hz')).ne_zero
  have zD : ∀ i (Z : Fac v), i ∈ Z.1 → D i Z = 0 := fun i Z hi => local_global _ fun x hx A _ _ L y r0 r1 χ hχ => by
    obtain ⟨w, Y, hY, e⟩ := H.real x hx A L y χ ⟨r0, r1, hχ⟩
    obtain ⟨c', -, h⟩ := eqv_det e (Fin.snoc (j Z) i)
    rw [mD, h, det_zero hY Z fun s => ?_, mul_zero]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simpa using hi
    · simpa using hj Z s
  obtain ⟨P, Q, hPQ⟩ := scale_units hT D uD
  let m : V × Fac v → At S := fun q => (P q.1 : At S) * D q.1 q.2 * Q q.2
  have hm : ∀ f ∈ slackEqs v T, aeval m f = 0 := (slackEqs_iff m).2 ⟨fun i Z hi => by show (P i : At S) * D i Z * Q Z = 0; rw [zD i Z hi, mul_zero, zero_mul], hPQ, fun a b => by
    choose β hβ using fun Z => det_last fun s => gB (j Z s)
    have hD : ∀ i Z, D i Z = β Z ⬝ᵥ gB i := fun i Z => by
      rw [hβ]
      show Matrix.det _ = Matrix.det _
      congr 2; exact Fin.comp_snoc gB (j Z) i
    rw [show (Matrix.of fun s l => m (a s, b l)) = (Matrix.of fun s k => (P (a s) : At S) * gB (a s) k) * (Matrix.of fun k l => β (b l) k * Q (b l)) from ?_]
    · exact det_fac _ _
    · ext s l
      show (P (a s) : At S) * D (a s) (b l) * Q (b l) = _
      rw [Matrix.mul_apply, hD, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by show _ = (P (a s) : At S) * gB (a s) k * (β (b l) k * Q (b l)); ring⟩
  -- (2) the image of the table is the normalized matrix
  have tm : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (χ : At S →+* A) (w : Real v) (c : V × Fac v → ℝ) (k : V → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (M : V × Fac v → A),
      Ctx w c k a → Pt L T c M → Eqv L (Fm z (Wm a z)⁻¹ M) (fun i k => χ (gB i k)) → ∀ i Z, χ (m (i, Z)) = M (i, Z) := fun L χ w c k a M C hM e i Z => by
    have k0 := table_eq hv hT C hb (C.ind hb).2 hM e hj (P := fun i => Units.map χ.toMonoidHom (P i)) (Q := fun Z => Units.map χ.toMonoidHom (Q Z)) (fun i Z ht => by
      have := congrArg χ (hPQ i Z ht)
      rw [map_mul, map_mul, map_one, mD] at this; exact this) i Z
    show χ ((P i : At S) * D i Z * Q Z) = _
    rw [map_mul, map_mul, mD]; exact k0
  clear_value m
  let α0 : CP v T →ₐ[ℚ] At S := Ideal.Quotient.liftₐ _ (aeval m) fun f hf => by
    have : Ideal.span (slackEqs v T) ≤ RingHom.ker (aeval m : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] At S) := Ideal.span_le.2 hm
    exact this hf
  have α0m : ∀ f, α0 (mk v T f) = aeval m f := fun f => rfl
  have pos : ∀ x (hx : x ∈ S), ((atPt S x hx).toRatAlgHom.comp α0 : CP v T →ₐ[ℚ] ℝ) ∈ MP v T := fun x hx i Z hi => by
    obtain ⟨w, c, k, a, M, hc, C, hM, e⟩ := tab x hx ℝ locR _ _ (atpt_sol hx)
    show 0 < atPt S x hx (α0 (mk v T (X (i, Z))))
    rw [α0m, aeval_X, tm locR _ w c k a M C hM e, show M (i, Z) = c (i, Z) from hM.res (i, Z)]
    exact hc.1.pos i Z hi
  let α : AP v T →+* At S := IsLocalization.lift (M := NoZero (MP v T)) (g := α0.toRingHom) fun y => at_unit hS fun x hx => y.2 _ (pos x hx)
  have αm : ∀ f, α (algebraMap (CP v T) (AP v T) (mk v T f)) = aeval m f := fun f => (IsLocalization.lift_eq _ _).trans (α0m f)
  -- (3) each test homomorphism of A_P comes from the ring
  have back : ∀ p ∈ MP v T, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (M : V × Fac v → A), (∀ q, L.π (M q) = p (mk v T (X q))) → (∀ f ∈ slackEqs v T, evq M f = 0) →
      ∀ χ : AP v T →+* A, (∀ f, χ (algebraMap (CP v T) (AP v T) (mk v T f)) = evq M f) → ∃ x ∈ S, ∃ (y : σ → A) (χ' : At S →+* A), Sol x L y χ' ∧ χ'.comp α = χ := fun p hp A _ _ L M r0 r1 χ hχ => by
    have hc := mp_nf hp
    obtain ⟨g1, g2, g3⟩ := (gr_iff (v := v) (T := T) M).1 fun k => r1 k.1 k.2
    have hM : Pt L T (fun q => p (mk v T (X q))) M := ⟨r0, g1, g2, g3⟩
    obtain ⟨w, hw, x, hx, hall⟩ := H.all (Θ.symm ⟨_, hc⟩)
    have hsl := (h1 w ⟨_, hc⟩).1 (by rw [hw, Equiv.apply_symm_apply])
    obtain ⟨k, a, C⟩ := ctx_of hc.1 hsl
    obtain ⟨y, y0, y1, y2⟩ := hall A L _ (fm_real L hb C (C.ind hb).2 hM)
    obtain ⟨χ', hχ'⟩ := hom_ex (S := S) L hx y0 y1
    have e := y2 χ' ⟨y0, y1, hχ'⟩
    have t := tm L χ' w _ k a M C hM e
    refine ⟨x, hx, y, χ', ⟨y0, y1, hχ'⟩, at_ext (W := slackEqs v T) fun f => ?_⟩
    refine Eq.trans ?_ (hχ f).symm
    refine (congrArg χ' (αm f)).trans ?_
    have : (χ'.comp (aeval m : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] At S).toRingHom) = evq M := MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun q => by
      show χ' (aeval m (X q)) = evq M (X q)
      rw [aeval_X, evq_X]; exact t q.1 q.2
    exact congrArg (fun φ : MvPolynomial (V × Fac v) ℚ →+* A => φ f) this
  have inj : Function.Injective α := (injective_iff_map_eq_zero α).2 fun r hr => local_global (W := slackEqs v T) (S := MP v T) r fun p hp A _ _ L M r0 r1 χ hχ => by
    obtain ⟨-, -, -, χ', -, e⟩ := back p hp A L M r0 r1 χ hχ
    rw [← e]; show χ' (α r) = 0; rw [hr, map_zero]
  have hSM : (MP v T).Nonempty := by obtain ⟨x, hx⟩ := hS; exact ⟨_, pos x hx⟩
  have refl : ∀ r, IsUnit (α r) → IsUnit r := fun r hr => at_unit (W := slackEqs v T) hSM fun p hp => by
    have hs := atpt_sol (W := slackEqs v T) (S := MP v T) hp
    obtain ⟨-, -, -, χ', -, e⟩ := back p hp ℝ locR _ hs.res hs.zero _ hs.val
    have : atPt (MP v T) p hp r = χ' (α r) := by rw [← e]; rfl
    rw [this]; exact (hr.map χ').ne_zero
  -- (4) the names are in the image
  have names : ∀ t : σ, ∃ r, α r = algebraMap (CW W) (At S) (mkW W (X t)) := fun t => by
    obtain ⟨i0, i1, Z, Z', h, r, r', r'', hg⟩ := H.gen t
    let e1 : MvPolynomial (V × Fac v) ℚ := X (i0, Z) * X (i1, Z')
    let e2 : MvPolynomial (V × Fac v) ℚ := X (i1, Z) * X (i0, Z')
    let y1 : AP v T := algebraMap (CP v T) (AP v T) (mk v T e1)
    let y2 : AP v T := algebraMap (CP v T) (AP v T) (mk v T e2)
    have a1 : α y1 = m (i0, Z) * m (i1, Z') := by rw [αm, map_mul, aeval_X, aeval_X]
    have a2 : α y2 = m (i1, Z) * m (i0, Z') := by rw [αm, map_mul, aeval_X, aeval_X]
    have loc : ∀ x ∈ S, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : σ → A) (χ : At S →+* A), Sol x L y χ →
        IsUnit ((r : A) * (χ (m (i0, Z)) * χ (m (i1, Z'))) + (r' : A) * (χ (m (i1, Z)) * χ (m (i0, Z')))) ∧
        (y t + h) * ((r : A) * (χ (m (i0, Z)) * χ (m (i1, Z'))) + (r' : A) * (χ (m (i1, Z)) * χ (m (i0, Z')))) = r'' * (χ (m (i0, Z)) * χ (m (i1, Z'))) := fun x hx A _ _ L y χ hs => by
      obtain ⟨β, β', b1, b2, b3, b4, b5, b6⟩ := hg x hx A L y χ hs
      obtain ⟨w, c, k, a, M, hc, C, hM, e⟩ := tab x hx A L y χ hs
      have t0 := tm L χ w c k a M C hM e
      obtain ⟨g, u, hu⟩ := e
      obtain ⟨s, hs1⟩ := form_table hv C hb (C.ind hb).2 hM hu Z β b1
      obtain ⟨s', hs2⟩ := form_table hv C hb (C.ind hb).2 hM hu Z' β' b2
      have uu : ∀ i, IsUnit (u i) := fun i => L.unit (hu i).1.ne'
      have us : IsUnit s := isUnit_of_mul_isUnit_left (hs1 i0 ▸ (uu i0).mul b3)
      have us' : IsUnit s' := isUnit_of_mul_isUnit_left (hs2 i1 ▸ (uu i1).mul b4)
      rw [t0, t0, t0, t0]
      have p1 := hs1 i0
      have p2 := hs1 i1
      have p3 := hs2 i0
      have p4 := hs2 i1
      generalize (β ⬝ᵥ fun k => χ (gB i0 k)) = a0 at *
      generalize (β ⬝ᵥ fun k => χ (gB i1 k)) = a1' at *
      generalize (β' ⬝ᵥ fun k => χ (gB i0 k)) = b0 at *
      generalize (β' ⬝ᵥ fun k => χ (gB i1 k)) = b1' at *
      have q1 : (u i0 * a0) * (u i1 * b1') = (s * M (i0, Z)) * (s' * M (i1, Z')) := by rw [p1, p4]
      have q2 : (u i1 * a1') * (u i0 * b0) = (s * M (i1, Z)) * (s' * M (i0, Z')) := by rw [p2, p3]
      constructor
      · refine isUnit_of_mul_isUnit_right (x := s * s') ?_
        have : s * s' * ((r : A) * (M (i0, Z) * M (i1, Z')) + (r' : A) * (M (i1, Z) * M (i0, Z'))) = u i0 * u i1 * ((r : A) * (a0 * b1') + (r' : A) * (a1' * b0)) := by
          linear_combination -(r : A) * q1 - (r' : A) * q2
        rw [this]; exact ((uu i0).mul (uu i1)).mul b5
      · refine (us.mul us').mul_left_cancel ?_
        linear_combination (u i0 * u i1) * b6 - ((y t + h) * r - r'') * q1 - (y t + h) * r' * q2
    have uE : IsUnit (α ((r : AP v T) * y1 + (r' : AP v T) * y2)) := by
      rw [map_add, map_mul, map_mul, map_intCast, map_intCast, a1, a2]
      refine at_unit hS fun x hx => ?_
      have := (loc x hx ℝ locR _ _ (atpt_sol hx)).1
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_intCast, map_intCast]
      exact this.ne_zero
    have eE : (algebraMap (CW W) (At S) (mkW W (X t)) + h) * α ((r : AP v T) * y1 + (r' : AP v T) * y2) = r'' * α y1 := by
      rw [map_add, map_mul, map_mul, map_intCast, map_intCast, a1, a2]
      refine local_eq fun x hx A _ _ L y r0 r1 χ hχ => ?_
      have := (loc x hx A L y χ ⟨r0, r1, hχ⟩).2
      simp only [map_add, map_mul, map_intCast, hχ, evq_X]
      exact this
    obtain ⟨n, hn⟩ := (refl _ uE).exists_right_inv
    refine ⟨(r'' : AP v T) * y1 * n - h, ?_⟩
    have k := congrArg α hn
    rw [map_mul, map_one] at k
    rw [map_sub, map_mul, map_mul, map_intCast, map_intCast, ← eE]
    linear_combination (algebraMap (CW W) (At S) (mkW W (X t)) + h) * k
  refine ⟨AlgEquiv.ofBijective α.toRatAlgHom ⟨inj, at_surj α refl names⟩, fun x hx => ⟨_, pos x hx, fun r => ?_⟩, fun p hp => ?_⟩
  · have : (atPt S x hx).comp α = atPt (MP v T) _ (pos x hx) := at_ext (W := slackEqs v T) fun f => by
      rw [atPt_alg]
      exact congrArg (atPt S x hx) (αm f)
    exact congrArg (fun φ : AP v T →+* ℝ => φ r) this
  · have hs := atpt_sol (W := slackEqs v T) (S := MP v T) hp
    obtain ⟨x, hx, y, χ', hs', e⟩ := back p hp ℝ locR _ hs.res hs.zero _ hs.val
    have hy : y = fun i => x (mkW W (X i)) := funext hs'.res
    have e' : χ' = atPt S x hx := at_ext fun f => by rw [hs'.val, (atpt_sol hx).val, hy]
    refine ⟨x, hx, fun r => ?_⟩
    rw [← e, e']; rfl

end

end PT4.SlackRing
