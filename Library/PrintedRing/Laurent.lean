/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.SlackIdealNotRadical

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The ring of Laurent polynomials after Theorem J

=== SOURCE
The example after Theorem J: "scaling the rows and the columns makes the entries on the spanning forest equal to 1. So the polynomial ring modulo the slack ideal, with the entries off the prescribed zeros inverted, is a ring of Laurent polynomials in the entries on the forest. The coefficients form the ring of the normalized matrices with the same entries inverted, and A_P is a localization of this ring. Hence the slack ideal is not radical."

=== HAND PROOF
Let S be the polynomial ring modulo the slack ideal with the entries off the incidences inverted, D the ring C_P of the normalized matrices with the same entries inverted, E the set of the edges of the forest T, and L the ring of the Laurent polynomials over D with one variable x_e for each e in E. The monomials of L are the elements of the free abelian group ℤ^E.
(1) T has no cycle, so there are exponents r(a) in ℤ^E, one for each row and each column, with r(Z) - r(i) = e for each edge e = (i, Z) (`exps`).
(2) The matrix over L with the entry c(i, Z) x^(r(Z) - r(i)), c(i, Z) the normalized entry in D, is the normalized matrix with rows and columns scaled by monomials. So its minors of size d + 2 are 0, and its entries off the incidences are units. A polynomial in the slack ideal is 0 at it, since a power of the product of the variables times this polynomial is in the ideal of the minors, and that product is a unit. This gives Φ : S → L.
(3) In S let x^n, n in ℤ^E, be the monomial in the entries on the forest. The matrix with the entry x^(r(i)) X(i, Z) x^(-r(Z)) has the entry 1 on the forest and its minors are 0. This gives D → S, and with x_e ↦ X_e the map Ψ : L → S.
(4) Ψ(Φ(X(i, Z))) = x^(r(i)) X(i, Z) x^(-r(Z)) x^(r(Z) - r(i)) = X(i, Z). On the edges Φ(X_e) = x_e, because the normalized entry is 1. So Φ(Ψ(x^n)) = x^n, and Φ(Ψ(c(i, Z))) = x^(r(i)) c(i, Z) x^(r(Z) - r(i)) x^(-r(Z)) = c(i, Z). So Φ and Ψ are inverse to each other (`laurent`).
(5) A_P is C_P with all elements inverted that have no zero on M(P). The product of the entries off the incidences is such an element. So A_P is also the localization of D at the images of these elements (`ap_of_coefficients`).
(6) If the slack ideal is radical, S has no nilpotent element but 0. So the same is true for L, for its subring D and for the localization A_P of D (`radical_reduced_laurent`).

=== STATEMENTS
**`laurent`**, **`ap_of_coefficients`**, `radical_reduced_laurent`.
FIDELITY. `SInv v` is the polynomial ring over ℚ modulo the slack ideal with the product of all variables inverted; this is the ring with each variable inverted. `CInv v T` is the ring C_P of the normalized matrices with the product of the entries off the incidences inverted. `Laurent v T` is the group ring of ℤ^E over `CInv v T`, E the edges of T; this is the ring of the Laurent polynomials in the variables x_e. `laurent`: an isomorphism of rings (hence of ℚ-algebras) that sends the entry at an edge e to the variable x_e, and each entry off the incidences to its normalized entry times a monomial. `ap_of_coefficients`: the canonical map of C_P to A_P goes through `CInv v T`, and A_P is the localization of `CInv v T` at the images of the elements of C_P without a zero on M(P). Each statement holds for each list v of finitely many points and each spanning forest T of its graph; that v is a polytope is not used.
-/

open Module MvPolynomial PT4.GConv PT4.LocSch
open PU6 (IsPolytope IsFace ProjectivelyUnique)

namespace PT4.SlackRing

/-- in a commutative group each list of elements gives a homomorphism of the free abelian group -/
theorem monomials {U E : Type} [CommGroup U] (u : E → U) : ∃ m : Multiplicative (E →₀ ℤ) →* U, ∀ e, m (Multiplicative.ofAdd (Finsupp.single e 1)) = u e := by
  let L : (E →₀ ℤ) →+ Additive U := Finsupp.liftAddHom fun e => zmultiplesHom (Additive U) (Additive.ofMul (u e))
  refine ⟨{ toFun := fun x => (L x.toAdd).toMul, map_one' := ?_, map_mul' := fun x y => ?_ }, fun e => ?_⟩
  · show (L 0).toMul = 1
    rw [map_zero]; rfl
  · show (L (x.toAdd + y.toAdd)).toMul = _
    rw [map_add]; rfl
  · show (L (Finsupp.single e 1)).toMul = u e
    simp [L]

/-- two homomorphisms of the free abelian group are equal if they agree on the basis -/
theorem monomials_ext {M E : Type} [Monoid M] {f g : Multiplicative (E →₀ ℤ) →* M} (h : ∀ e, f (Multiplicative.ofAdd (Finsupp.single e 1)) = g (Multiplicative.ofAdd (Finsupp.single e 1))) : f = g :=
  Finsupp.mulHom_ext' fun e => MonoidHom.ext_mint (h e)

section laurent

variable {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v))

/-- the edges of the forest, as places off the incidences -/
abbrev Edge : Type := {q : Off v // T.Adj (.inl q.1.1) (.inr q.1.2)}

/-- the polynomial ring modulo the slack ideal, with the entries off the prescribed zeros inverted -/
abbrev SInv : Type := Localization.Away (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q))

/-- the entry at a place off the incidences in this ring -/
noncomputable def sx (q : Off v) : SInv v := algebraMap _ (SInv v) (Ideal.Quotient.mk (slackIdeal ℚ v) (X q))

/-- the ring of the normalized matrices, with the entries off the prescribed zeros inverted -/
abbrev CInv : Type := Localization.Away (∏ q : Off v, mk v T (X q.1))

/-- the normalized entry in this ring -/
noncomputable def nx (q : Off v) : CInv v T := algebraMap _ (CInv v T) (mk v T (X q.1))

/-- the Laurent polynomials in one variable for each edge of the forest over the ring of the normalized matrices -/
abbrev Laurent : Type := AddMonoidAlgebra (CInv v T) (Edge v T →₀ ℤ)

/-- the variable of the edge e -/
noncomputable def lx (e : Edge v T) : Laurent v T := AddMonoidAlgebra.single (Finsupp.single e 1) 1

variable {v T}

/-- the exponents: r(Z) - r(i) = e for each edge e = (i, Z) -/
theorem exps (hT : SpanForest T (graph v)) : ∃ r : V ⊕ Fac v → (Edge v T →₀ ℤ), ∀ e : Edge v T, r (.inr e.1.1.2) = r (.inl e.1.1.1) + Finsupp.single e 1 := by
  classical
  let c : V → Fac v → (Edge v T →₀ ℤ) := fun i Z => if h : T.Adj (.inl i) (.inr Z) then Finsupp.single ⟨⟨(i, Z), (graph_adj i Z).1 (hT.1 h)⟩, h⟩ 1 else 0
  let co : V ⊕ Fac v → V ⊕ Fac v → (Edge v T →₀ ℤ) := fun x y => match x, y with
    | .inl i, .inr Z => c i Z
    | .inr Z, .inl i => - c i Z
    | _, _ => 0
  obtain ⟨r, hr⟩ := potential co (fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [co]) _ T rfl hT.2.1
  refine ⟨r, fun e => ?_⟩
  have h1 : r (.inr e.1.1.2) = r (.inl e.1.1.1) + c e.1.1.1 e.1.1.2 := hr _ _ e.2
  have h2 : c e.1.1.1 e.1.1.2 = Finsupp.single e 1 := dite_eq_left e.2
  rw [h1, h2]

/-- a matrix with the zeros at the incidences, units at the other places and all minors 0 gives a homomorphism of the inverted ring of the slack ideal -/
theorem sinv_lift {A : Type} [CommRing A] [Algebra ℚ A] (M : V → Fac v → A) (h0 : ∀ i (Z : Fac v), i ∈ Z.1 → M i Z = 0) (hu : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (M i Z))
    (hm : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => M (a s) (b l)).det = 0) :
    ∃ f : SInv v →+* A, ∀ q : Off v, f (sx v q) = M q.1.1 q.1.2 := by
  classical
  let f0 : MvPolynomial (Off v) ℚ →ₐ[ℚ] A := aeval fun q => M q.1.1 q.1.2
  have fS : ∀ i Z, f0 (symS ℚ v i Z) = M i Z := fun i Z => by
    by_cases hi : i ∈ Z.1
    · rw [symS_in hi, map_zero, h0 i Z hi]
    · rw [symS_off hi]; exact aeval_X _ _
  have fm : ∀ f ∈ minorIdeal ℚ v, f0 f = 0 := fun f hf => by
    have : minorIdeal ℚ v ≤ RingHom.ker f0 := Ideal.span_le.2 (by
      rintro _ ⟨a, b, rfl⟩
      show f0 _ = 0
      rw [AlgHom.map_det, ← hm a b]; congr 1; ext s l; exact fS _ _)
    exact this hf
  have ug : IsUnit (f0 (∏ q : Off v, X q)) := by
    rw [map_prod]
    exact (Submonoid.prod_mem (IsUnit.submonoid _) fun s _ => by
      show IsUnit (f0 (X s))
      rw [show f0 (X s) = M s.1.1 s.1.2 from aeval_X _ _]; exact hu _ _ s.2)
  have fs : ∀ f ∈ slackIdeal ℚ v, f0.toRingHom f = 0 := fun f hf => by
    obtain ⟨k, hk⟩ := hf
    have := fm _ hk
    rw [map_mul, map_pow] at this
    exact (ug.pow k).mul_right_eq_zero.1 this
  let f1 : (MvPolynomial (Off v) ℚ ⧸ slackIdeal ℚ v) →+* A := Ideal.Quotient.lift _ f0.toRingHom fs
  have ug1 : IsUnit (f1 (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q))) := ug
  refine ⟨IsLocalization.Away.lift (S := SInv v) (g := f1) _ ug1, fun q => ?_⟩
  exact (IsLocalization.Away.lift_eq (S := SInv v) (g := f1) _ ug1 _).trans (aeval_X (R := ℚ) (fun q : Off v => M q.1.1 q.1.2) q)

/-- two homomorphisms of the inverted ring of the slack ideal are equal if they agree on the entries -/
theorem sinv_ext {A : Type} [CommRing A] [Algebra ℚ A] {f g : SInv v →+* A} (h : ∀ q : Off v, f (sx v q) = g (sx v q)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q)))
    (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) h))

/-- a normalized matrix with units at the places off the incidences gives a homomorphism of the coefficient ring -/
theorem cinv_lift {A : Type} [CommRing A] [Algebra ℚ A] (M : V → Fac v → A) (h0 : ∀ i (Z : Fac v), i ∈ Z.1 → M i Z = 0) (h1 : ∀ i (Z : Fac v), T.Adj (.inl i) (.inr Z) → M i Z = 1)
    (hu : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (M i Z)) (hm : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => M (a s) (b l)).det = 0) :
    ∃ f : CInv v T →+* A, ∀ q : Off v, f (nx v T q) = M q.1.1 q.1.2 := by
  classical
  have sol : Sl v T fun s : V × Fac v => M s.1 s.2 := ⟨h0, h1, hm⟩
  let ρ : CP v T →ₐ[ℚ] A := lf _ sol
  have ρX : ∀ s : V × Fac v, ρ (mk v T (X s)) = M s.1 s.2 := fun s => lf_X _ sol s
  have ug : IsUnit (ρ.toRingHom (∏ q : Off v, mk v T (X q.1))) := by
    show IsUnit (ρ (∏ q : Off v, mk v T (X q.1)))
    rw [map_prod]
    exact (Submonoid.prod_mem (IsUnit.submonoid _) fun s _ => by
      show IsUnit (ρ (mk v T (X s.1)))
      rw [ρX]; exact hu _ _ s.2)
  refine ⟨IsLocalization.Away.lift (S := CInv v T) (g := ρ.toRingHom) _ ug, fun q => ?_⟩
  exact (IsLocalization.Away.lift_eq (S := CInv v T) (g := ρ.toRingHom) _ ug _).trans (ρX q.1)

omit [Finite V] in
/-- the class of the entry at an incidence is 0 -/
theorem cp_ext [Fintype (Off v)] {A : Type} [CommRing A] [Algebra ℚ A] {f g : CP v T →+* A} (h : ∀ q : Off v, f (mk v T (X q.1)) = g (mk v T (X q.1))) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun s => ?_)
  obtain ⟨i, Z⟩ := s
  show f (mk v T (X (i, Z))) = g (mk v T (X (i, Z)))
  by_cases hi : i ∈ Z.1
  · rw [m0 hi, map_zero, map_zero]
  · exact h ⟨(i, Z), hi⟩

theorem cinv_ext {A : Type} [CommRing A] [Algebra ℚ A] {f g : CInv v T →+* A} (h : ∀ q : Off v, f (nx v T q) = g (nx v T q)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (∏ q : Off v, mk v T (X q.1))) (cp_ext h)

theorem sx_unit (q : Off v) : IsUnit (sx v q) := by
  have ug : IsUnit (algebraMap _ (SInv v) (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q))) := IsLocalization.Away.algebraMap_isUnit _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (SInv v)) (map_dvd _ (Finset.dvd_prod_of_mem (fun q : Off v => (X q : MvPolynomial (Off v) ℚ)) (Finset.mem_univ q)))) ug

theorem nx_unit (q : Off v) : IsUnit (nx v T q) := by
  have ug : IsUnit (algebraMap _ (CInv v T) (∏ q : Off v, mk v T (X q.1))) := IsLocalization.Away.algebraMap_isUnit _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (CInv v T)) (Finset.dvd_prod_of_mem (fun q : Off v => mk v T (X q.1)) (Finset.mem_univ q))) ug

/-- a matrix with scaled rows and columns has the minors 0 if the first one has -/
theorem scaled_minors {ι κ A : Type} [CommRing A] {n : ℕ} (M : ι → κ → A) (p : ι → A) (q : κ → A) (hm : ∀ (a : Fin n → ι) (b : Fin n → κ), (Matrix.of fun s l => M (a s) (b l)).det = 0)
    (a : Fin n → ι) (b : Fin n → κ) : (Matrix.of fun s l => p (a s) * M (a s) (b l) * q (b l)).det = 0 := by
  have h2 : (Matrix.of fun s l => p (a s) * M (a s) (b l) * q (b l)) =
      Matrix.diagonal (fun s => p (a s)) * (Matrix.of fun s l => M (a s) (b l)) * Matrix.diagonal (fun l => q (b l)) := by
    ext s l; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [h2, Matrix.det_mul, Matrix.det_mul, hm, mul_zero, zero_mul]

/-- two homomorphisms into and out of a ring of Laurent polynomials that are inverse on generators are inverse to each other -/
theorem laurent_core {S D O E : Type} [CommRing S] [CommRing D] (s : O → S) (c : O → D) (i : E → O) (n : O → (E →₀ ℤ))
    (sext : ∀ f g : S →+* S, (∀ q, f (s q) = g (s q)) → f = g) (cext : ∀ f g : D →+* AddMonoidAlgebra D (E →₀ ℤ), (∀ q, f (c q) = g (c q)) → f = g)
    (Φ : S →+* AddMonoidAlgebra D (E →₀ ℤ)) (hΦ : ∀ q, Φ (s q) = AddMonoidAlgebra.single (n q) (c q)) (m : Multiplicative (E →₀ ℤ) →* Sˣ) (hm : ∀ e, (m (Multiplicative.ofAdd (Finsupp.single e 1)) : S) = s (i e))
    (g : D →+* S) (hg : ∀ q, g (c q) = (m (Multiplicative.ofAdd (- n q)) : S) * s q) (c1 : ∀ e, c (i e) = 1) (n1 : ∀ e, n (i e) = Finsupp.single e 1) :
    ∃ e : S ≃+* AddMonoidAlgebra D (E →₀ ℤ), ∀ x, e x = Φ x := by
  let y : (E →₀ ℤ) → S := fun l => (m (Multiplicative.ofAdd l) : Sˣ)
  have y0 : y 0 = 1 := by show ((m 1 : Sˣ) : S) = 1; rw [map_one]; rfl
  have ya : ∀ k l, y k * y l = y (k + l) := fun k l => by
    show ((m _ : Sˣ) : S) * (m _ : Sˣ) = (m (Multiplicative.ofAdd k * Multiplicative.ofAdd l) : Sˣ)
    rw [map_mul]; rfl
  let Ψ : AddMonoidAlgebra D (E →₀ ℤ) →+* S := AddMonoidAlgebra.liftNCRingHom g ((Units.coeHom S).comp m) fun _ _ => Commute.all _ _
  have hΨ : ∀ l d, Ψ (AddMonoidAlgebra.single l d) = g d * y l := fun l d => AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _
  have Φy : ∀ l, Φ (y l) = AddMonoidAlgebra.single l 1 := fun l => by
    have h : (Φ : S →* AddMonoidAlgebra D (E →₀ ℤ)).comp ((Units.coeHom S).comp m) = AddMonoidAlgebra.of D _ := monomials_ext fun e => by
      show Φ (m (Multiplicative.ofAdd (Finsupp.single e 1)) : Sˣ) = AddMonoidAlgebra.single (Finsupp.single e 1) 1
      rw [hm, hΦ, c1, n1]
    exact DFunLike.congr_fun h (Multiplicative.ofAdd l)
  have ΨΦ : Ψ.comp Φ = RingHom.id _ := sext _ _ fun q => by
    show Ψ (Φ (s q)) = s q
    rw [hΦ, hΨ, hg, mul_right_comm]
    show y _ * y _ * s q = s q
    rw [ya, neg_add_cancel, y0, one_mul]
  have Φg : ∀ d, Φ (g d) = AddMonoidAlgebra.single 0 d := fun d => by
    have : Φ.comp g = AddMonoidAlgebra.singleZeroRingHom := cext _ _ fun q => by
      show Φ (g (c q)) = AddMonoidAlgebra.single 0 (c q)
      rw [hg, map_mul, hΦ]
      show Φ (y _) * _ = _
      rw [Φy, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    exact DFunLike.congr_fun this d
  have ΦΨ : Φ.comp Ψ = RingHom.id _ := AddMonoidAlgebra.ringHom_ext (fun d => by
      show Φ (Ψ (AddMonoidAlgebra.single 0 d)) = AddMonoidAlgebra.single 0 d
      rw [hΨ, y0, mul_one, Φg]) fun l => by
      show Φ (Ψ (AddMonoidAlgebra.single l 1)) = AddMonoidAlgebra.single l 1
      rw [hΨ, map_one, one_mul, Φy]
  exact ⟨RingEquiv.ofRingHom Φ Ψ ΦΨ ΨΦ, fun x => rfl⟩

omit [Finite V] in
/-- a constant times two monomials -/
theorem single_scaled {D E : Type} [CommRing D] (a b : E →₀ ℤ) (c : D) : (AddMonoidAlgebra.single (-a) 1 : AddMonoidAlgebra D (E →₀ ℤ)) * AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single b 1 = AddMonoidAlgebra.single (b - a) c := by
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one, add_zero, neg_add_eq_sub]

/-- the map of the inverted ring of the slack ideal to the Laurent polynomials -/
theorem to_laurent (r : V ⊕ Fac v → (Edge v T →₀ ℤ)) : ∃ Φ : SInv v →+* Laurent v T, ∀ q : Off v, Φ (sx v q) = AddMonoidAlgebra.single (r (.inr q.1.2) - r (.inl q.1.1)) (nx v T q) := by
  classical
  let x : (Edge v T →₀ ℤ) → Laurent v T := fun n => AddMonoidAlgebra.single n 1
  have xa : ∀ n m, x n * x m = x (n + m) := fun n m => by
    show AddMonoidAlgebra.single n (1 : CInv v T) * AddMonoidAlgebra.single m 1 = AddMonoidAlgebra.single (n + m) 1
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have xu : ∀ n, IsUnit (x n) := fun n => IsUnit.of_mul_eq_one (x (-n)) (by rw [xa, add_neg_cancel]; rfl)
  let k : CInv v T →+* Laurent v T := AddMonoidAlgebra.singleZeroRingHom
  let cc : V → Fac v → Laurent v T := fun i Z => k (algebraMap _ (CInv v T) (mk v T (X (i, Z))))
  have cm : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => cc (a s) (b l)).det = 0 := fun a b => by
    have h1 := congrArg (k.comp (algebraMap _ (CInv v T))) ((gen_sl (v := v) (T := T)).2.2 a b)
    rw [map_zero, RingHom.map_det] at h1
    exact h1
  obtain ⟨Φ, hΦ⟩ := sinv_lift (v := v) (fun i Z => x (- r (.inl i)) * cc i Z * x (r (.inr Z)))
    (fun i Z hi => by simp only [cc]; rw [m0 hi, map_zero, map_zero, mul_zero, zero_mul])
    (fun i Z hi => ((xu _).mul ((nx_unit (T := T) ⟨(i, Z), hi⟩).map k)).mul (xu _))
    (scaled_minors cc (fun i => x (- r (.inl i))) (fun Z => x (r (.inr Z))) cm)
  exact ⟨Φ, fun q => (hΦ q).trans (single_scaled _ _ _)⟩

/-- the map of the coefficient ring to the inverted ring of the slack ideal, for each homomorphism of the monomials -/
theorem from_coefficients (hT : T ≤ graph v) (r : V ⊕ Fac v → (Edge v T →₀ ℤ)) (hr : ∀ e : Edge v T, r (.inr e.1.1.2) = r (.inl e.1.1.1) + Finsupp.single e 1)
    (m : Multiplicative (Edge v T →₀ ℤ) →* (SInv v)ˣ) (hm : ∀ e : Edge v T, (m (Multiplicative.ofAdd (Finsupp.single e 1)) : SInv v) = sx v e.1) :
    ∃ g : CInv v T →+* SInv v, ∀ q : Off v, g (nx v T q) = (m (Multiplicative.ofAdd (- (r (.inr q.1.2) - r (.inl q.1.1)))) : SInv v) * sx v q := by
  classical
  let y : (Edge v T →₀ ℤ) → SInv v := fun n => (m (Multiplicative.ofAdd n) : (SInv v)ˣ)
  have y0 : y 0 = 1 := by show ((m 1 : (SInv v)ˣ) : SInv v) = 1; rw [map_one]; rfl
  have ya : ∀ n l, y n * y l = y (n + l) := fun n l => by
    show ((m _ : (SInv v)ˣ) : SInv v) * (m _ : (SInv v)ˣ) = (m (Multiplicative.ofAdd n * Multiplicative.ofAdd l) : (SInv v)ˣ)
    rw [map_mul]; rfl
  have yu : ∀ n, IsUnit (y n) := fun n => (m (Multiplicative.ofAdd n)).isUnit
  let k : MvPolynomial (Off v) ℚ →+* SInv v := (algebraMap _ (SInv v)).comp (Ideal.Quotient.mk (slackIdeal ℚ v))
  let sy : V → Fac v → SInv v := fun i Z => k (symS ℚ v i Z)
  have sm : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => sy (a s) (b l)).det = 0 := fun a b => by
    have h1 : Ideal.Quotient.mk (slackIdeal ℚ v) (Matrix.of fun s l => symS ℚ v (a s) (b l)).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨a, b, rfl⟩⟩
    have h2 : k (Matrix.of fun s l => symS ℚ v (a s) (b l)).det = 0 := (congrArg (algebraMap _ (SInv v)) h1).trans (map_zero _)
    rw [RingHom.map_det] at h2
    exact h2
  have syo : ∀ q : Off v, sy q.1.1 q.1.2 = sx v q := fun q => by simp only [sy]; rw [symS_off q.2]; rfl
  obtain ⟨g, hg⟩ := cinv_lift (v := v) (T := T) (fun i Z => y (r (.inl i)) * sy i Z * y (- r (.inr Z)))
    (fun i Z hi => by simp only [sy]; rw [symS_in hi, map_zero, mul_zero, zero_mul])
    (fun i Z ht => by
      have hi : i ∉ Z.1 := (graph_adj i Z).1 (hT ht)
      let e : Edge v T := ⟨⟨(i, Z), hi⟩, ht⟩
      show y (r (.inl i)) * sy i Z * y (- r (.inr Z)) = 1
      rw [show sy i Z = y (Finsupp.single e 1) from (syo e.1).trans (hm e).symm, ya, ya, ← hr e, add_neg_cancel, y0])
    (fun i Z hi => ((yu _).mul (by rw [syo ⟨(i, Z), hi⟩]; exact sx_unit _)).mul (yu _))
    (scaled_minors sy (fun i => y (r (.inl i))) (fun Z => y (- r (.inr Z))) sm)
  refine ⟨g, fun q => (hg q).trans ?_⟩
  show y _ * sy _ _ * y _ = y _ * sx v q
  rw [syo, mul_right_comm, ya, neg_sub, sub_eq_add_neg]

/-- THE RING OF LAURENT POLYNOMIALS: the polynomial ring modulo the slack ideal, with the entries off the incidences inverted, is the ring of the Laurent polynomials in the entries on the forest over
the ring of the normalized matrices with the same entries inverted. The entry at the edge e goes to the variable of e, and each entry goes to its normalized entry times a monomial. -/
theorem laurent (hT : SpanForest T (graph v)) : ∃ Φ : SInv v ≃ₐ[ℚ] Laurent v T, (∀ e : Edge v T, Φ (sx v e.1) = lx v T e) ∧
    ∃ n : Off v → (Edge v T →₀ ℤ), ∀ q, Φ (sx v q) = AddMonoidAlgebra.single (n q) (nx v T q) := by
  obtain ⟨r, hr⟩ := exps hT
  obtain ⟨Φ, hΦ⟩ := to_laurent (v := v) (T := T) r
  obtain ⟨m, hm⟩ := monomials fun e : Edge v T => (sx_unit e.1).unit
  have hm' : ∀ e : Edge v T, (m (Multiplicative.ofAdd (Finsupp.single e 1)) : SInv v) = sx v e.1 := fun e => by rw [hm e]; rfl
  obtain ⟨g, hg⟩ := from_coefficients hT.1 r hr m hm'
  have c1 : ∀ e : Edge v T, nx v T e.1 = 1 := fun e => by
    show algebraMap _ (CInv v T) (mk v T (X e.1.1)) = 1
    rw [show mk v T (X e.1.1) = 1 from m1 e.2, map_one]
  have n1 : ∀ e : Edge v T, r (.inr e.1.1.2) - r (.inl e.1.1.1) = Finsupp.single e 1 := fun e => by rw [hr, add_sub_cancel_left]
  obtain ⟨e, he⟩ := laurent_core (sx v) (nx v T) (fun e : Edge v T => e.1) (fun q => r (.inr q.1.2) - r (.inl q.1.1)) (fun f g h => sinv_ext h) (fun f g h => cinv_ext h) Φ hΦ m hm' g hg c1 n1
  refine ⟨AlgEquiv.ofRingEquiv (f := e) fun q => ?_, fun a => ?_, fun q => r (.inr q.1.2) - r (.inl q.1.1), fun q => (he _).trans (hΦ q)⟩
  · exact DFunLike.congr_fun (RingHom.ext_rat ((e : SInv v →+* Laurent v T).comp (algebraMap ℚ (SInv v))) (algebraMap ℚ (Laurent v T))) q
  · refine (he _).trans ((hΦ a.1).trans ?_)
    rw [c1, n1]; rfl

/-- A_P IS A LOCALIZATION OF THE COEFFICIENT RING: the canonical map of C_P to A_P goes through the ring of the normalized matrices with the entries off the incidences inverted, and A_P is the
localization of that ring at the images of the elements without a zero on M(P) -/
theorem ap_of_coefficients : ∃ f : CInv v T →+* AP v T, (∀ a : CP v T, f (algebraMap (CP v T) (CInv v T) a) = algebraMap (CP v T) (AP v T) a) ∧
    @IsLocalization (CInv v T) _ ((NoZero (MP v T)).map (algebraMap (CP v T) (CInv v T))) (AP v T) _ f.toAlgebra := by
  have hg : (∏ q : Off v, mk v T (X q.1)) ∈ NoZero (MP v T) := Submonoid.prod_mem _ fun q _ p hp => (hp _ _ q.2).ne'
  have hu : IsUnit (algebraMap (CP v T) (AP v T) (∏ q : Off v, mk v T (X q.1))) := IsLocalization.map_units (AP v T) (⟨_, hg⟩ : NoZero (MP v T))
  let f : CInv v T →+* AP v T := IsLocalization.Away.lift (S := CInv v T) (g := algebraMap (CP v T) (AP v T)) _ hu
  have hf : ∀ a : CP v T, f (algebraMap (CP v T) (CInv v T) a) = algebraMap (CP v T) (AP v T) a := fun a => IsLocalization.Away.lift_eq (S := CInv v T) _ hu a
  refine ⟨f, hf, ?_⟩
  let : Algebra (CInv v T) (AP v T) := f.toAlgebra
  have : IsScalarTower (CP v T) (CInv v T) (AP v T) := IsScalarTower.of_algebraMap_eq fun a => (hf a).symm
  exact IsLocalization.isLocalization_of_submonoid_le (CInv v T) (AP v T) (Submonoid.powers (∏ q : Off v, mk v T (X q.1))) (NoZero (MP v T)) (Submonoid.powers_le.2 hg)

/-- THE PRINTED DEDUCTION: a radical slack ideal gives a ring A_P without nilpotent elements, through the ring of Laurent polynomials -/
theorem radical_reduced_laurent (hT : SpanForest T (graph v)) (h : (slackIdeal ℚ v).IsRadical) : IsReduced (AP v T) := by
  have h0 : IsReduced (MvPolynomial (Off v) ℚ ⧸ slackIdeal ℚ v) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have h1 : IsReduced (SInv v) := isReduced_localizationPreserves (Submonoid.powers (Ideal.Quotient.mk (slackIdeal ℚ v) (∏ q : Off v, X q))) (SInv v) h0
  obtain ⟨Φ, -⟩ := laurent hT
  have h2 : IsReduced (Laurent v T) := isReduced_of_injective Φ.symm Φ.symm.injective
  have h3 : IsReduced (CInv v T) := isReduced_of_injective (AddMonoidAlgebra.singleZeroRingHom : CInv v T →+* Laurent v T) (fun a b h => by
    have h' := congrArg (fun y : Laurent v T => AddMonoidAlgebra.coeff y 0) (show (AddMonoidAlgebra.single 0 a : Laurent v T) = AddMonoidAlgebra.single 0 b from h)
    simpa using h')
  obtain ⟨f, -, hf⟩ := ap_of_coefficients (v := v) (T := T)
  let : Algebra (CInv v T) (AP v T) := f.toAlgebra
  exact @isReduced_localizationPreserves (CInv v T) _ ((NoZero (MP v T)).map (algebraMap (CP v T) (CInv v T))) (AP v T) _ f.toAlgebra hf h3

end laurent

end PT4.SlackRing
