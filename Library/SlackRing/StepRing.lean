/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.LocalGlobal
public import Library.LocalStructure.AllTestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the ring B_E of a step system E, for the step systems of the paper on projectively unique polytopes (sums x_a + x_b = x_c + g and square steps, all values in the open interval (0,1)).

=== HAND PROOF
Let E be a step system, B_E the ring of the polynomials over ℚ modulo its equations with all elements inverted that have no zero on the set S_E of the real solutions in (0,1).
(1) `se_sl`, `sl_se`: the points of S_E are the real solutions. `apt_of`: a solution over a test ring with a residue in S_E is an A-point of E.
(2) A function f on the set Y of all v in (0,1)^I with the sums is *rational over ℚ* if f = n/d with polynomials n, d over ℚ, d without a zero on Y. These functions contain the rational numbers and are closed under +, *, and 1/f for f without a zero (`rat_alg`). So the columns and the coefficients of the caps of the layout are rational over ℚ.
(3) `val_ex`: such a function has a value b = n/d in B_E, since d is a unit there. Under each homomorphism χ from B_E to a test ring that is given by an A-point z, χ(b) is the value of f at z (`Ev`).
(4) `lift_vals`: so the columns and the caps have values in B_E whose images under each χ are the lifts `liftC`, `liftE` of `Library/LocalStructure/FromSolutions.lean` at the A-point z.

=== STATEMENTS
`stepEqs`, `SE`, `BE`, `step_zero`, `se_sl`, `sl_se`, `apt_of`, `of_apt`, `RatQ`, `rat_alg`, `val_ex`, `lift_vals`.
FIDELITY. `ES.Sl` is the set of the solutions in `Library/Universal/Lay.lean`. The equations here are the same with the denominators cleared: 2(14 + w) = 3((2 + u)² + (-2 + m)²).
-/

open MvPolynomial PT4.LocSch PT4.Gf PT4.Topo PT4.Nil PT4.Cls
namespace PT4.SlackRing

section

variable {I K R : Type} (E : ES I K R)

/-- the equations of a step system -/
def stepEqs : Set (MvPolynomial I ℚ) :=
  {f | ∃ k, f = X (E.a k) + X (E.b k) - (X (E.c k) + C (E.g k : ℚ))} ∪ {f | ∃ r, f = C 2 * (C 14 + X (E.w r)) - C 3 * ((C 2 + X (E.u r)) ^ 2 + (C (-2) + X (E.m r)) ^ 2)}

/-- the real solutions in the open cube, as points -/
def SE : Set (CW (stepEqs E) →ₐ[ℚ] ℝ) := {x | ∀ i, 0 < x (mkW _ (X i)) ∧ x (mkW _ (X i)) < 1}

/-- the ring of a step system: all elements inverted that have no zero on the solutions -/
abbrev BE : Type := At (SE E)

variable {E}

/-- the coordinates of a point -/
noncomputable def cx (x : CW (stepEqs E) →ₐ[ℚ] ℝ) (i : I) : ℝ := x (mkW _ (X i))

theorem step_zero {A : Type} [CommRing A] [Algebra ℝ A] (z : I → A) : (∀ f ∈ stepEqs E, evq z f = 0) ↔ (∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)) ∧
    ∀ r, 2 * (14 + z (E.w r)) = 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2) := by
  have c : ∀ q : ℚ, evq z (C q) = algebraMap ℝ A (q : ℝ) := evq_C z
  have e1 : ∀ k, evq z (X (E.a k) + X (E.b k) - (X (E.c k) + C (E.g k : ℚ))) = z (E.a k) + z (E.b k) - (z (E.c k) + (E.g k : A)) := fun k => by
    rw [map_sub, map_add, map_add, evq_X, evq_X, evq_X, c]; simp
  have e2 : ∀ r, evq z (C 2 * (C 14 + X (E.w r)) - C 3 * ((C 2 + X (E.u r)) ^ 2 + (C (-2) + X (E.m r)) ^ 2)) = 2 * (14 + z (E.w r)) - 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2) := fun r => by
    rw [map_sub, map_mul, map_mul, map_add, map_add, map_pow, map_pow, map_add, map_add, evq_X, evq_X, evq_X, c, c, c, c]
    simp [map_ofNat]
  constructor
  · intro h
    exact ⟨fun k => sub_eq_zero.1 ((e1 k).symm.trans (h _ (Or.inl ⟨k, rfl⟩))), fun r => sub_eq_zero.1 ((e2 r).symm.trans (h _ (Or.inr ⟨r, rfl⟩)))⟩
  · rintro ⟨h1, h2⟩ f (⟨k, rfl⟩ | ⟨r, rfl⟩)
    · rw [e1, h1, sub_self]
    · rw [e2, h2, sub_self]

theorem pt_zero (x : CW (stepEqs E) →ₐ[ℚ] ℝ) : ∀ f ∈ stepEqs E, evq (cx x) f = 0 := fun f hf => by
  rw [evq_real]
  exact (pt_val x f).symm.trans (by rw [mkW_zero.2 (Ideal.subset_span hf), map_zero])

theorem se_sl {x : CW (stepEqs E) →ₐ[ℚ] ℝ} (hx : x ∈ SE E) : E.Sl (cx x) := by
  obtain ⟨h1, h2⟩ := (step_zero (cx x)).1 (pt_zero x)
  exact ⟨hx, h1, fun r => by have := h2 r; linarith⟩

theorem sl_se {v : I → ℝ} (h : E.Sl v) : ∃ x ∈ SE E, cx x = v := by
  have h0 : ∀ f ∈ stepEqs E, evq v f = 0 := (step_zero v).2 ⟨h.ln, fun r => by have := h.sq r; linarith⟩
  let x : CW (stepEqs E) →ₐ[ℚ] ℝ := Ideal.Quotient.liftₐ _ (aeval v) fun f hf => by have := evq_ideal h0 hf; rwa [evq_real] at this
  have hx : cx x = v := funext fun i => by show aeval v (X i : MvPolynomial I ℚ) = v i; rw [aeval_X]
  exact ⟨x, fun i => by have := h.bd i; rw [← hx] at this; exact this, hx⟩

/-- a solution over a test ring near a point of S_E is an A-point -/
theorem apt_of {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {x : CW (stepEqs E) →ₐ[ℚ] ℝ} {z : I → A} (hz : ∀ i, L.π (z i) = cx x i) (h0 : ∀ f ∈ stepEqs E, evq z f = 0) : APt L E (cx x) z :=
  ⟨hz, ((step_zero z).1 h0).1, ((step_zero z).1 h0).2⟩

theorem of_apt {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {v : I → ℝ} {z : I → A} (h : APt L E v z) : ∀ f ∈ stepEqs E, evq z f = 0 := (step_zero z).2 ⟨h.ln, h.sq⟩

/-! ## The values of the rational functions -/

/-- a function on the slice that is a quotient of polynomials over ℚ, the denominator without zeros -/
def RatQ (E : ES I K R) (f : Lw E → ℝ) : Prop := ∃ n d : MvPolynomial I ℚ, (∀ y : Lw E, aeval y.1 d ≠ 0) ∧ ∀ y : Lw E, f y * aeval y.1 d = aeval y.1 n

theorem rat_alg (E : ES I K R) : Alg (RatQ E) where
  rat q := ⟨C q, 1, fun y => by simp, fun y => by simp⟩
  add := by
    rintro f g ⟨n, d, d0, e⟩ ⟨n', d', d0', e'⟩
    refine ⟨n * d' + n' * d, d * d', fun y => by rw [map_mul]; exact mul_ne_zero (d0 y) (d0' y), fun y => ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
  mul := by
    rintro f g ⟨n, d, d0, e⟩ ⟨n', d', d0', e'⟩
    refine ⟨n * n', d * d', fun y => by rw [map_mul]; exact mul_ne_zero (d0 y) (d0' y), fun y => ?_⟩
    rw [map_mul, map_mul, ← e, ← e']; ring
  inv := by
    rintro f h0 ⟨n, d, d0, e⟩
    refine ⟨d, n, fun y => by rw [← e]; exact mul_ne_zero (h0 y) (d0 y), fun y => ?_⟩
    rw [← e]; field_simp [h0 y]

theorem eval_q (y : I → ℝ) (f : MvPolynomial I ℚ) : eval y (map (algebraMap ℚ ℝ) f) = aeval y f := by
  rw [← evq_real, evq_def, ← MvPolynomial.coe_aeval_eq_eval]; rfl

/-- a homomorphism from B_E to a test ring that is given by an A-point z near x -/
structure Cx (x : CW (stepEqs E) →ₐ[ℚ] ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (z : I → A) (χ : BE E →+* A) : Prop where
  mem : x ∈ SE E
  apt : APt L E (cx x) z
  val : ∀ f, χ (algebraMap (CW (stepEqs E)) (BE E) (mkW (stepEqs E) f)) = evq z f

theorem lw_of {x : CW (stepEqs E) →ₐ[ℚ] ℝ} (hx : x ∈ SE E) : cx x ∈ Lw E := ⟨(se_sl hx).bd, (se_sl hx).ln⟩

/-- the value in B_E of a rational function: its image in each test ring is the value at the A-point -/
theorem val_ex {f : Lw E → ℝ} (hf : RatQ E f) : ∃ b : BE E, ∀ (x : CW (stepEqs E) →ₐ[ℚ] ℝ) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : I → A) (χ : BE E →+* A), Cx x L z χ → Ev (Lw E) (cx x) z f (χ b) := by
  obtain ⟨n, d, d0, e⟩ := hf
  have hd : mkW (stepEqs E) d ∈ NoZero (SE E) := fun x hx k => d0 ⟨cx x, lw_of hx⟩ ((pt_val x d).symm.trans k)
  have hu : IsUnit (algebraMap (CW (stepEqs E)) (BE E) (mkW _ d)) := IsLocalization.map_units (BE E) (⟨_, hd⟩ : NoZero (SE E))
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨algebraMap (CW (stepEqs E)) (BE E) (mkW (stepEqs E) n) * w, fun x A _ _ L z χ h => ⟨map (algebraMap ℚ ℝ) n, map (algebraMap ℚ ℝ) d, ?_, fun y => ?_, ?_⟩⟩
  · rw [eval_q]; exact d0 ⟨cx x, lw_of h.mem⟩
  · rw [eval_q, eval_q]; exact e y
  · have k := congrArg χ hw
    rw [map_mul, h.val, map_one] at k
    rw [map_mul, h.val, ← evq_def, ← evq_def]
    linear_combination evq z n * k

end

section vecs

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R}

/-- the index type of the caps -/
abbrev Kp (E : ES I K R) (N : ℕ) : Type := (Qc' I K R ⊕ R) ⊕ {d : PT4.Arith.Ix0 // d.Ok (lay E N).N1 (lay E N).M1 (lay E N).S.card}

/-- the number of the columns -/
noncomputable abbrev nc (E : ES I K R) (N : ℕ) : ℕ := (lay E N).N1 + (lay E N).S.card + 100 + 1

/-- THE COLUMNS AND THE CAPS HAVE VALUES IN B_E: their images in each test ring are the lifts `liftC`, `liftE` -/
theorem lift_vals (h : E.Ok) (N : ℕ) : ∃ (cB : ℕ → BE E) (eB : Kp E N → Fin 5 → BE E), ∀ (x : CW (stepEqs E) →ₐ[ℚ] ℝ) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : I → A) (χ : BE E →+* A), Cx x L z χ →
    (∀ t, t < nc E N → χ (cB t) = liftC E N (cx x) z t) ∧ ∀ κ j, χ (eB κ j) = liftE E N (cx x) z κ j := by
  have O := lay_ok E N h
  have hP := rat_alg E
  have hf : ∀ y : Lw E, PT4.Cls.Fr (fv E y.1) := fun y => fv_fr E y.2.1
  have hfr : ∀ p, RatQ E fun y => fv E y.1 p := fv_P hP E (fun i => ⟨X i, 1, fun y => by simp, fun y => by simp⟩)
  have hcol : ∀ t, t < nc E N → RatQ E fun y => PT4.Arith.col (lay E N).N1 (Xv E N y.1) t := fun t ht => col_P hP O.slt hf hfr ht
  have hcap := EE_P' (M1 := (lay E N).M1) (X := fun y : Lw E => Xv E N y.1) (C := fun y : Lw E => Cv E N y.1) (fun y => PT4.Cls.good_XS (hf y) O.slt) (fun y => PT4.Cls.card_XS (hf y) _) hP hcol (Dat_P hP O hf hfr)
  have hvec := fun κ j => (hcap κ).vec hP j
  have v1 : ∀ t, ∃ b : BE E, t < nc E N → ∀ (x : CW (stepEqs E) →ₐ[ℚ] ℝ) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (z : I → A) (χ : BE E →+* A), Cx x L z χ →
      Ev (Lw E) (cx x) z (fun y => PT4.Arith.col (lay E N).N1 (Xv E N y.1) t) (χ b) := fun t => by
    by_cases ht : t < nc E N
    · obtain ⟨b, hb⟩ := val_ex (hcol t ht); exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun k => absurd k ht⟩
  choose cB hc using v1
  choose eB he using fun κ j => val_ex (hvec κ j)
  refine ⟨cB, eB, fun x A _ _ L z χ hχ => ⟨fun t ht => ?_, fun κ j => ?_⟩⟩
  · have h0 := se_sl hχ.mem
    exact (hc t ht x A L z χ hχ).uniq hχ.apt.res (van_pt h0 hχ.apt) (liftC_ev ((vals (N := N) h h0 hχ.apt).1 t ht))
  · have h0 := se_sl hχ.mem
    exact (he κ j x A L z χ hχ).uniq hχ.apt.res (van_pt h0 hχ.apt) (liftE_ev ((vals (N := N) h h0 hχ.apt).2 κ j))

end vecs

end PT4.SlackRing
