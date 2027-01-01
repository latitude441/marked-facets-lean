/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.EveryDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example with the ideal (y^m): the slack ideal is not radical, for every d ≥ 4

=== SOURCE
The last part of the example after Theorem J: "For m ≥ 2 the element y of ℚ[y]/(y^m) is nilpotent and not 0. If the slack ideal of P were radical, A_P would have no such element. ... Hence the slack ideal is not radical."

=== HAND PROOF
The symbolic slack matrix has 0 at the incidences and a variable at each other place. Let J₀ be the ideal of its minors of size d + 2, g the product of all variables, J the set of the f with g^k f in J₀ for some k (the slack ideal), and R the ring of the polynomials modulo J₀ with g inverted. A polynomial is 0 in R if and only if it is in J.
(1) If J is radical, R has no nilpotent element but 0: such an element is a quotient f / g^k with a power of f in J, so f is in J.
(2) The variables are units of R. Scale the rows and columns of the matrix over R by units such that the entries on the forest T are 1 (`scaleU`). The scaled matrix solves the equations of C_P, so there is ρ : C_P → R.
(3) The entries off the incidences are units of A_P, so the normalized matrix gives ψ : R → A_P. The factors of (2) go to units of A_P whose products are 1 on the edges of T, since both matrices are 1 there. So they are 1 on all edges of the graph, because T is a spanning forest. Hence ψ ∘ ρ is the canonical map C_P → A_P.
(4) Let x in A_P be nilpotent, x = a/s. Then u aⁿ = 0 in C_P for an element u without a zero on M(P). So ρ(u a) is nilpotent and hence 0, and u a = ψ(ρ(u a)) = 0 in A_P. So x = 0 (`radical_reduced`).
(5) For m ≥ 2 the ring ℚ[y]/(y^m) has the nilpotent element y ≠ 0 (`trunc_nil`). So for P of `example_pow` the slack ideal over ℚ is not radical.
(6) Let K be a field of characteristic 0 and r : K → ℚ a ℚ-linear map with r(1) = 1. Apply r to the coefficients. This map is linear over the polynomials over ℚ, so it takes the ideal of the minors over K into the one over ℚ. So a polynomial over ℚ that is in the slack ideal over K is in the one over ℚ, and if the ideal over K is radical, so is the one over ℚ (`radical_descends`).

=== STATEMENTS
**`radical_reduced`**, `radical_descends`, **`example_not_radical`**.
FIDELITY. `slackIdeal K v` is the slack ideal of the list v over the field K: variables only at the places off the incidences, all minors of size d + 2, saturated by the product of all variables. `example_not_radical`: for every d ≥ 4, m ≥ 2, N there is a projectively unique d-polytope with rational vertices and more than N vertices with A_P ≅ ℚ[y]/(y^m) for each spanning forest and with a slack ideal that is not radical over each field K of characteristic 0, so over ℚ, ℝ and ℂ.
NOT STATED. Fields of positive characteristic. The steps of the printed argument on the ring of Laurent polynomials are in `Library/PrintedRing/Laurent.lean`: `laurent` (the inverted ring is the ring of the Laurent polynomials in the entries on the forest over the ring of the normalized matrices with the same entries inverted), `ap_of_coefficients` (A_P is a localization of that ring of coefficients) and `radical_reduced_laurent`. The example with the polytope of Theorem J is `example_printed` in `Library/PrintedRing/Example.lean`.
Reader. A separate AI reader read the statements of `example_not_radical` and their definitions without the proofs and compared them with the printed text: faithful on a smaller scope. The scope is the conclusion "the slack ideal is not radical", which is there in full and for each field of characteristic 0. Outside the scope of that reading are three printed steps: the ring of Laurent polynomials over the ring of the normalized matrices, A_P as a localization of the latter, and "for each such P a radical slack ideal gives an A_P without nilpotent elements". The reader saw the statement `example_not_radical` only, before `Library/PrintedRing/` was written; `radical_reduced` in this file has the third step.
-/

open Module MvPolynomial PT4.GConv PT4.LocSch
open PU6 (IsPolytope IsFace ProjectivelyUnique)

namespace PT4.SlackRing

universe u

section slackideal

variable (K : Type u) [Field K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ)

/-- the places off the incidences -/
abbrev Off : Type := {q : V × Fac v // q.1 ∉ q.2.1}

open Classical in
/-- the symbolic slack matrix over the field K: 0 at the incidences, a variable at each other place -/
noncomputable def symS (i : V) (Z : Fac v) : MvPolynomial (Off v) K := if h : i ∈ Z.1 then 0 else X ⟨(i, Z), h⟩

/-- the ideal of all minors of size d + 2 of the symbolic slack matrix -/
noncomputable def minorIdeal : Ideal (MvPolynomial (Off v) K) :=
  Ideal.span {f | ∃ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), f = (Matrix.of fun s l => symS K v (a s) (b l)).det}

variable [Finite V]

noncomputable instance : Fintype (Off v) := Fintype.ofFinite _

/-- the slack ideal: the ideal of the minors, saturated by the product of all variables -/
noncomputable def slackIdeal : Ideal (MvPolynomial (Off v) K) where
  carrier := {f | ∃ k : ℕ, (∏ q : Off v, X q) ^ k * f ∈ minorIdeal K v}
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have := (minorIdeal K v).add_mem ((minorIdeal K v).mul_mem_left ((∏ q : Off v, X q) ^ l) hk) ((minorIdeal K v).mul_mem_left ((∏ q : Off v, X q) ^ k) hl)
    convert this using 1; ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c f ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := (minorIdeal K v).mul_mem_left c hk
    rw [smul_eq_mul]; convert this using 1; ring

variable {K} {v} {T : SimpleGraph (V ⊕ Fac v)}

omit [Finite V] in
theorem m0 {i : V} {Z : Fac v} (h : i ∈ Z.1) : mk v T (X (i, Z)) = 0 := (gen_sl (v := v) (T := T)).1 i Z h

omit [Finite V] in
theorem m1 {i : V} {Z : Fac v} (h : T.Adj (.inl i) (.inr Z)) : mk v T (X (i, Z)) = 1 := (gen_sl (v := v) (T := T)).2.1 i Z h

omit [Finite V] in
theorem symS_in {i : V} {Z : Fac v} (h : i ∈ Z.1) : symS K v i Z = 0 := dite_eq_left h

omit [Finite V] in
theorem symS_off {i : V} {Z : Fac v} (h : i ∉ Z.1) : symS K v i Z = X ⟨(i, Z), h⟩ := dite_eq_right h

/-- units on a forest: a matrix that is a unit off the incidences is scaled to 1 on the forest -/
theorem scaleU {R : Type} [CommRing R] (hT : SpanForest T (graph v)) (M : V → Fac v → R) (hM : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (M i Z)) :
    ∃ (p : V → Rˣ) (q : Fac v → Rˣ), ∀ i Z, T.Adj (.inl i) (.inr Z) → (p i : R) * M i Z * q Z = 1 := by
  classical
  let e : V → Fac v → Rˣ := fun i Z => if h : i ∉ Z.1 then (hM i Z h).unit else 1
  have he : ∀ i (Z : Fac v), i ∉ Z.1 → (e i Z : R) = M i Z := fun i Z h => by
    have : e i Z = (hM i Z h).unit := dite_eq_left h
    rw [this]; rfl
  let co : V ⊕ Fac v → V ⊕ Fac v → Additive Rˣ := fun x y => match x, y with
    | .inl i, .inr Z => Additive.ofMul (e i Z)
    | .inr Z, .inl i => - Additive.ofMul (e i Z)
    | _, _ => 0
  obtain ⟨r, hr⟩ := potential co (fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [co]) _ T rfl hT.2.1
  refine ⟨fun i => (r (.inl i)).toMul, fun Z => (r (.inr Z)).toMul⁻¹, fun i Z ht => ?_⟩
  have h1 : (r (.inr Z)).toMul = (r (.inl i)).toMul * e i Z := by rw [hr _ _ ht]; rfl
  show (((r (.inl i)).toMul : Rˣ) : R) * M i Z * (((r (.inr Z)).toMul⁻¹ : Rˣ) : R) = 1
  rw [← he i Z ((graph_adj i Z).1 (hT.1 ht)), h1, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel]; rfl

/-- IF THE SLACK IDEAL IS RADICAL THEN A_P HAS NO NILPOTENT ELEMENT BUT 0, for each spanning forest -/
theorem radical_reduced (hT : SpanForest T (graph v)) (h : (slackIdeal ℚ v).IsRadical) : IsReduced (AP v T) := by
  classical
  let B := MvPolynomial (Off v) ℚ ⧸ minorIdeal ℚ v
  let q : MvPolynomial (Off v) ℚ →ₐ[ℚ] B := Ideal.Quotient.mkₐ ℚ _
  have q0 : ∀ f, q f = 0 ↔ f ∈ minorIdeal ℚ v := fun f => Ideal.Quotient.eq_zero_iff_mem
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let g : MvPolynomial (Off v) ℚ := ∏ q : Off v, X q
  let R := Localization.Away (q g)
  let j : MvPolynomial (Off v) ℚ →ₐ[ℚ] R := (Algebra.algHom ℚ B R : B →ₐ[ℚ] R).comp q
  have j0 : ∀ f, j f = 0 ↔ f ∈ slackIdeal ℚ v := fun f => by
    show algebraMap B R (q f) = 0 ↔ ∃ k : ℕ, g ^ k * f ∈ minorIdeal ℚ v
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (q g))]
    constructor
    · rintro ⟨⟨_, k, rfl⟩, hk⟩
      exact ⟨k, (q0 _).1 (by rw [map_mul, map_pow]; exact hk)⟩
    · rintro ⟨k, hk⟩
      exact ⟨⟨_, k, rfl⟩, by rw [← q0, map_mul, map_pow] at hk; exact hk⟩
  have hR : ∀ (r : R) (k : ℕ), r ^ k = 0 → r = 0 := fun r k hk => by
    obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (Submonoid.powers (q g)) r
    obtain ⟨f, rfl⟩ := qs b
    have us : IsUnit (algebraMap B R s) := IsLocalization.map_units R s
    have h1 : j f ^ k = 0 := by
      show (algebraMap B R (q f)) ^ k = 0
      rw [← e, mul_pow, hk, zero_mul]
    rw [← map_pow, j0] at h1
    have h2 : algebraMap B R (q f) = 0 := (j0 f).2 (h ⟨k, h1⟩)
    rw [← e] at h2
    exact us.mul_left_eq_zero.1 h2
  have ug : IsUnit (j g) := IsLocalization.map_units R (⟨q g, Submonoid.mem_powers _⟩ : Submonoid.powers (q g))
  have ux : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (j (symS ℚ v i Z)) := fun i Z hi => by
    rw [symS_off hi]
    refine isUnit_of_dvd_unit ?_ ug
    exact map_dvd j (Finset.dvd_prod_of_mem (fun q : Off v => (X q : MvPolynomial (Off v) ℚ)) (Finset.mem_univ _))
  obtain ⟨p, t, hpt⟩ := scaleU hT (fun i Z => j (symS ℚ v i Z)) ux
  -- the matrix of the class of the variables, scaled to 1 on the forest
  have sol : Sl v T fun s : V × Fac v => (p s.1 : R) * j (symS ℚ v s.1 s.2) * t s.2 := by
    refine ⟨fun i Z hi => ?_, hpt, fun a b => ?_⟩
    · show (p i : R) * j (symS ℚ v i Z) * t Z = 0
      rw [symS_in hi, map_zero, mul_zero, zero_mul]
    · have h1 : (Matrix.of fun s l => j (symS ℚ v (a s) (b l))).det = 0 := by
        have h2 : (Matrix.of fun s l => symS ℚ v (a s) (b l)).det ∈ slackIdeal ℚ v := ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨a, b, rfl⟩⟩
        rw [← j0, AlgHom.map_det] at h2
        exact h2
      have h2 : (Matrix.of fun s l => (p (a s) : R) * j (symS ℚ v (a s) (b l)) * t (b l)) =
          Matrix.diagonal (fun s => (p (a s) : R)) * (Matrix.of fun s l => j (symS ℚ v (a s) (b l))) * Matrix.diagonal (fun l => (t (b l) : R)) := by
        ext s l; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
      show (Matrix.of fun s l => (p (a s) : R) * j (symS ℚ v (a s) (b l)) * t (b l)).det = 0
      rw [h2, Matrix.det_mul, Matrix.det_mul, h1, mul_zero, zero_mul]
  let ρ : CP v T →ₐ[ℚ] R := lf _ sol
  -- the way back: a variable goes to the entry of the normalized matrix
  let c : CP v T →ₐ[ℚ] AP v T := Algebra.algHom ℚ (CP v T) (AP v T)
  have uc : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (c (mk v T (X (i, Z)))) := fun i Z hi =>
    IsLocalization.map_units (AP v T) (⟨mk v T (X (i, Z)), fun p hp => (hp i Z hi).ne'⟩ : NoZero (MP v T))
  let ψ0 : MvPolynomial (Off v) ℚ →ₐ[ℚ] AP v T := aeval fun s => c (mk v T (X s.1))
  have ψS : ∀ i Z, ψ0 (symS ℚ v i Z) = c (mk v T (X (i, Z))) := fun i Z => by
    by_cases hi : i ∈ Z.1
    · rw [symS_in hi, map_zero, m0 hi, map_zero]
    · rw [symS_off hi]; exact aeval_X _ _
  have ψm : ∀ f ∈ minorIdeal ℚ v, ψ0 f = 0 := fun f hf => by
    have : minorIdeal ℚ v ≤ RingHom.ker ψ0 := Ideal.span_le.2 (by
      rintro _ ⟨a, b, rfl⟩
      show ψ0 _ = 0
      rw [AlgHom.map_det]
      have h1 := congrArg c ((gen_sl (v := v) (T := T)).2.2 a b)
      rw [AlgHom.map_det, map_zero] at h1
      rw [← h1]; congr 1; ext s l; exact ψS _ _)
    exact this hf
  let ψ1 : B →ₐ[ℚ] AP v T := Ideal.Quotient.liftₐ _ ψ0 ψm
  have ug' : IsUnit (ψ1 (q g)) := by
    show IsUnit (ψ0 g)
    rw [map_prod]
    exact (Submonoid.prod_mem (IsUnit.submonoid _) fun s _ => by
      show IsUnit (ψ0 (X s))
      rw [aeval_X]; exact uc _ _ s.2)
  let ψ : R →+* AP v T := IsLocalization.Away.lift (S := R) (g := ψ1.toRingHom) (q g) ug'
  have ψj : ∀ f, ψ (j f) = ψ0 f := fun f => IsLocalization.Away.lift_eq (S := R) (g := ψ1.toRingHom) (q g) ug' (q f)
  -- the factors cancel at each place off the incidences
  have can : ∀ i (Z : Fac v), i ∉ Z.1 → ψ (p i) * ψ (t Z) = 1 := fun i Z hi => by
    let F : V ⊕ Fac v → (AP v T)ˣ := Sum.elim (fun i => Units.map ψ.toMonoidHom (p i)) fun Z => (Units.map ψ.toMonoidHom (t Z))⁻¹
    have e1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → F (.inl i) = F (.inr Z) := fun i Z ht => by
      refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
      show ψ (p i) * ψ (t Z) = 1
      have h1 := congrArg ψ (hpt i Z ht)
      rw [map_mul, map_mul, ψj, ψS, m1 ht, map_one, mul_one, map_one] at h1
      exact h1
    have e2 : F (.inl i) = F (.inr Z) := forest_const hT F (fun a b hab => by
      rcases graph_cases (hT.1 hab) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
      · exact e1 i Z hab
      · exact (e1 i Z hab.symm).symm) ((graph_adj i Z).2 hi)
    have e3 := congrArg Units.val (mul_eq_one_iff_eq_inv.2 e2)
    exact e3
  have back : ∀ x : CP v T, ψ (ρ x) = c x := by
    have k : (ψ : R →+* AP v T).comp (ρ : CP v T →+* R) = (c : CP v T →+* AP v T) := by
      refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun s => ?_)
      obtain ⟨i, Z⟩ := s
      show ψ (ρ (mk v T (X (i, Z)))) = c (mk v T (X (i, Z)))
      rw [show ρ (mk v T (X (i, Z))) = (p i : R) * j (symS ℚ v i Z) * t Z from lf_X _ sol (i, Z), map_mul, map_mul, ψj, ψS]
      by_cases hi : i ∈ Z.1
      · rw [m0 hi, map_zero, mul_zero, zero_mul]
      · rw [mul_right_comm, can i Z hi, one_mul]
    exact fun x => DFunLike.congr_fun k x
  refine ⟨fun x ⟨n, hx⟩ => ?_⟩
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (NoZero (MP v T)) x
  have h1 : algebraMap (CP v T) (AP v T) (a ^ n) = 0 := by rw [map_pow, ← e, mul_pow, hx, zero_mul]
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff (NoZero (MP v T)) (AP v T) (a ^ n)).1 h1
  have h2 : ρ (u * a) = 0 := hR _ (n + 1) (by
    rw [← map_pow, show ((u : CP v T) * a) ^ (n + 1) = (u : CP v T) ^ n * a * (u * a ^ n) by ring, hu, mul_zero, map_zero])
  have h3 : c (u * a) = 0 := by rw [← back, h2, map_zero]
  have h4 : algebraMap (CP v T) (AP v T) u * algebraMap (CP v T) (AP v T) a = 0 := by rw [← map_mul]; exact h3
  have h5 := (IsLocalization.map_units (AP v T) u).mul_right_eq_zero.1 h4
  rw [← e] at h5
  exact (IsLocalization.map_units (AP v T) s).mul_left_eq_zero.1 h5

/-- IF THE SLACK IDEAL OVER SOME FIELD OF CHARACTERISTIC 0 IS RADICAL, SO IS THE ONE OVER ℚ -/
theorem radical_descends [Algebra ℚ K] (h : (slackIdeal K v).IsRadical) : (slackIdeal ℚ v).IsRadical := by
  classical
  let ι : MvPolynomial (Off v) ℚ →+* MvPolynomial (Off v) K := MvPolynomial.map (algebraMap ℚ K)
  have ιg : ι (∏ q : Off v, X q) = ∏ q : Off v, X q := by rw [map_prod]; exact Finset.prod_congr rfl fun q _ => MvPolynomial.map_X _ _
  have ιS : ∀ i Z, ι (symS ℚ v i Z) = symS K v i Z := fun i Z => by
    by_cases hi : i ∈ Z.1
    · rw [symS_in hi, symS_in hi, map_zero]
    · rw [symS_off hi, symS_off hi]; exact MvPolynomial.map_X _ _
  have ιm : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), ι (Matrix.of fun s l => symS ℚ v (a s) (b l)).det = (Matrix.of fun s l => symS K v (a s) (b l)).det := fun a b => by
    rw [RingHom.map_det]; congr 1; ext1 s l; exact ιS _ _
  -- a ℚ-linear map of K onto ℚ that is 1 at 1, applied to the coefficients
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have r1 : ∀ q : ℚ, r (algebraMap ℚ K q) = q := fun q => LinearMap.congr_fun hr q
  have rm : ∀ (x : K) (q : ℚ), r (x * algebraMap ℚ K q) = r x * q := fun x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  let Λ : MvPolynomial (Off v) K → MvPolynomial (Off v) ℚ := fun F => ∑ n ∈ F.support, monomial n (r (AddMonoidAlgebra.coeff F n))
  have Λc : ∀ F n, AddMonoidAlgebra.coeff (Λ F) n = r (AddMonoidAlgebra.coeff F n) := fun F n => by
    show AddMonoidAlgebra.coeff (∑ n ∈ F.support, (monomial n (r (AddMonoidAlgebra.coeff F n)) : MvPolynomial (Off v) ℚ)) n = _
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' F.support n]
    split_ifs with hn
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hn, map_zero]
  have Λ0 : Λ 0 = 0 := MvPolynomial.ext _ _ fun n => by rw [Λc]; simp
  have Λa : ∀ F G, Λ (F + G) = Λ F + Λ G := fun F G => MvPolynomial.ext _ _ fun n => by rw [Λc, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Λc, Λc, map_add]
  have Λi : ∀ f, Λ (ι f) = f := fun f => MvPolynomial.ext _ _ fun n => by rw [Λc, show AddMonoidAlgebra.coeff (ι f) n = algebraMap ℚ K (AddMonoidAlgebra.coeff f n) from MvPolynomial.coeff_map _ _ _, r1]
  have Λm : ∀ F f, Λ (F * ι f) = Λ F * f := fun F f => MvPolynomial.ext _ _ fun n => by
    rw [Λc, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show AddMonoidAlgebra.coeff (ι f) x.2 = algebraMap ℚ K (AddMonoidAlgebra.coeff f x.2) from MvPolynomial.coeff_map _ _ _, rm, Λc]
  have key : ∀ F ∈ minorIdeal K v, ∀ c, Λ (c * F) ∈ minorIdeal ℚ v := fun F hF => by
    refine Submodule.span_induction (p := fun F _ => ∀ c, Λ (c * F) ∈ minorIdeal ℚ v) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨a, b, rfl⟩ c
      rw [← ιm, Λm]; exact (minorIdeal ℚ v).mul_mem_left _ (Ideal.subset_span ⟨a, b, rfl⟩)
    · intro c; rw [mul_zero, Λ0]; exact (minorIdeal ℚ v).zero_mem
    · intro F G _ _ h1 h2 c; rw [mul_add, Λa]; exact (minorIdeal ℚ v).add_mem (h1 c) (h2 c)
    · intro a F _ h1 c; rw [smul_eq_mul, ← mul_assoc]; exact h1 _
  have up : ∀ f ∈ minorIdeal ℚ v, ι f ∈ minorIdeal K v := fun f hf => by
    have : minorIdeal ℚ v ≤ (minorIdeal K v).comap ι := Ideal.span_le.2 (by
      rintro _ ⟨a, b, rfl⟩
      show ι _ ∈ minorIdeal K v
      rw [ιm]; exact Ideal.subset_span ⟨a, b, rfl⟩)
    exact this hf
  rintro f ⟨n, k, hk⟩
  have h1 : ι f ∈ slackIdeal K v := h ⟨n, k, by have := up _ hk; rwa [map_mul, map_pow, map_pow, ιg] at this⟩
  obtain ⟨l, hl⟩ := h1
  refine ⟨l, ?_⟩
  have h2 := key _ hl 1
  rwa [one_mul, ← ιg, ← map_pow, ← map_mul, Λi] at h2

end slackideal

/-- **The example, with the slack ideal.** For each d ≥ 4, m ≥ 2 and N there is a projectively unique d-polytope P with rational vertices and more than N vertices such that A_P is isomorphic to ℚ[y]/(y^m) for each spanning forest, and the slack ideal of P over each field of characteristic 0 is not radical -/
theorem example_not_radical {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      (∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}))) ∧
      ∀ (K : Type u) [Field K] [CharZero K], ¬ (slackIdeal K v).IsRadical := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, h5⟩ := example_pow hd m (by omega) N
  refine ⟨V, fV, v, h1, h2, h3, h4, fun T hT => (h5 T hT).2.1, fun K _ _ h => ?_⟩
  obtain ⟨T, hT⟩ := forest_ex v
  obtain ⟨e⟩ := (h5 T hT).2.1
  exact trunc_nil hm e (radical_reduced hT (radical_descends h))

end PT4.SlackRing
