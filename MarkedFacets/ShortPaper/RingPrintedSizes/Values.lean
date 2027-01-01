/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# Values of the columns and the caps at a solution over a ring with points

=== SOURCE
Section A.10, "the ring with points" and the arithmetic of Lemma (R2): for a ring R with points Ω and a solution x of Σ over (R, Ω) the coordinates of the vectors are the values at x of rational functions whose denominators have no zero at a point; the incidences hold over R because they are consequences of the sums and squares.

=== HAND PROOF
(1) Let P be a polynomial over ℚ that is 0 on the real solutions of the sums in the open cube. This set is open in the solution space of the sums, which has a rational parametrization, so P is in the ideal of the sums, and P(z) = 0 for each z over a ℚ-algebra A that satisfies the sums (`vanQ`; the proof uses ℝ ⊗ A, in which A is contained, and the lemma `van` for ℝ-algebras).
(2) A quotient n/d of polynomials over ℚ with d ≠ 0 on that set has the value n(z)/d(z) at each solution z over (A, Ω): d(z) is not 0 at each point, so it is a unit. By (1) the value does not depend on n and d (`EvR.uniq`). The columns and the coefficients of the caps are such quotients (`ratq_vals`).
(3) A rim value is 0 on the solutions of the sums, or it is 2/3 of the defect of a square step (`rim_val`). So its value at z is 0 (`rimR`).

=== STATEMENTS
`SolR`, `vanQ`, `EvR`, `cR_ev`, `eR_ev`, **`rimR`**, `cR_code`.
FIDELITY. `SolR Ω E z` says that z is a solution of the step system E over (A, Ω): the equations hold in A, and at each point of Ω the coordinates are in the open cube. `cR`, `eR` are the values of the columns and of the caps of the layout.
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed RatQ rat_alg eval_q)

section hom

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem hom_aeval {I B : Type} [CommRing B] [Algebra ℚ B] (g : A →+* B) (z : I → A) (P : MvPolynomial I ℚ) : g (aeval z P) = aeval (fun i => g (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact RingHom.map_rat_algebraMap g a
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

/-- the form of the cell with the coordinates a, b -/
def tR (a b : A) : Fin 5 → A := ![1, a, a ^ 2, b, b ^ 2]

omit [Algebra ℚ A] in
theorem tR_dot (a b : A) (x : Fin 5 → A) : tR a b ⬝ᵥ x = x 0 + a * x 1 + a ^ 2 * x 2 + b * x 3 + b ^ 2 * x 4 := by
  simp [tR, dotProduct, Fin.sum_univ_five]

/-- the point (x, x^2) -/
def ptR (x : A) : A × A := (x, x ^ 2)

end hom

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K]
variable {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

omit [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
/-- the solutions of the sums near a point of the open cube are in the open cube -/
theorem near {E : ES I K J} {v0 : I → ℝ} (h0 : v0 ∈ Lw E) : ∃ ε > 0, ∀ U : I → ℝ, (∀ k, U (E.a k) + U (E.b k) = U (E.c k)) → (∀ i, |U i| < ε) → v0 + U ∈ Lw E := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image fun i => min (v0 i) (1 - v0 i))
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have pos : ∀ y ∈ S, 0 < y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact lt_min (h0.1 i).1 (by linarith [(h0.1 i).2])
  refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).2 pos, fun U hU hb => ⟨fun i => ?_, fun k => ?_⟩⟩
  · have le : S.min' hS ≤ min (v0 i) (1 - v0 i) := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have := abs_lt.1 (hb i)
    have a1 := min_le_left (v0 i) (1 - v0 i)
    have a2 := min_le_right (v0 i) (1 - v0 i)
    simp only [Pi.add_apply]
    constructor <;> linarith
  · simp only [Pi.add_apply]
    linear_combination h0.2 k + hU k

open TensorProduct in
/-- A POLYNOMIAL OVER ℚ THAT IS 0 ON THE REAL SOLUTIONS OF THE SUMS IS 0 AT EACH SOLUTION OF THE SUMS OVER A ℚ-ALGEBRA -/
theorem vanQ {E : ES I K J} {v0 : I → ℝ} (h0 : v0 ∈ Lw E) {z : I → A} (ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)) (P : MvPolynomial I ℚ) (hP : ∀ y ∈ Lw E, aeval y P = 0) : aeval z P = 0 := by
  let j : A →ₐ[ℚ] ℝ ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  have jinj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
  obtain ⟨ε, ε0, hε⟩ := near h0
  have k := van (A := ℝ ⊗[ℚ] A) (Msum E) (Lw E) v0 ⟨ε, ε0, fun U hU hb => hε U (fun k => by
      have := congrFun hU k
      rw [msum_real, Pi.zero_apply] at this
      linear_combination this) hb⟩ (fun i => j (z i)) (by
      funext k
      rw [msum_apply, Pi.zero_apply]
      simp only [Pi.sub_apply]
      have e := congrArg (algebraMap ℝ (ℝ ⊗[ℚ] A)) (h0.2 k)
      have e' := congrArg j (ln k)
      simp only [map_add, map_intCast] at e e'
      linear_combination e' - e) (MvPolynomial.map (algebraMap ℚ ℝ) P) fun y hy => by rw [eval_q]; exact hP y hy
  rw [MvPolynomial.aeval_map_algebraMap] at k
  apply jinj
  rw [map_zero]
  exact (hom_aeval (j : A →+* ℝ ⊗[ℚ] A) z P).trans k

/-- A SOLUTION OF THE STEP SYSTEM OVER (A, Ω) -/
structure SolR (Ω : Set (A →+* ℝ)) (E : ES I K J) (z : I → A) : Prop where
  ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)
  sq : ∀ r, 2 * (14 + z (E.w r)) = 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2)
  bd : ∀ p ∈ Ω, ∀ i, 0 < p (z i) ∧ p (z i) < 1

/-- the real point of a solution at a point p of Ω -/
abbrev pz (p : A →+* ℝ) (z : I → A) : I → ℝ := fun i => p (z i)

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] [Algebra ℚ A] in
theorem SolR.sl {E : ES I K J} {z : I → A} (S : SolR Ω E z) {p : A →+* ℝ} (hp : p ∈ Ω) : E.Sl (pz p z) :=
  ⟨S.bd p hp, fun k => by have := congrArg p (S.ln k); simpa using this, fun r => by
    have := congrArg p (S.sq r)
    simp only [map_mul, map_add, map_pow, map_neg, map_ofNat] at this
    show _ = _
    simp only [pz]; linarith⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] [Algebra ℚ A] in
theorem SolR.lw {E : ES I K J} {z : I → A} (S : SolR Ω E z) {p : A →+* ℝ} (hp : p ∈ Ω) : pz p z ∈ Lw E := ⟨(S.sl hp).bd, (S.sl hp).ln⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] [Algebra ℚ A] in
/-- a homomorphism of rings with points takes solutions to solutions -/
theorem SolR.map {B : Type} [CommRing B] {Ω' : Set (B →+* ℝ)} {E : ES I K J} {z : I → A} (S : SolR Ω E z) (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) : SolR Ω' E fun i => g (z i) :=
  ⟨fun k => by have := congrArg g (S.ln k); simpa using this, fun r => by have := congrArg g (S.sq r); simpa only [map_mul, map_add, map_pow, map_neg, map_ofNat] using this, fun p hp i => S.bd _ (hg p hp) i⟩

/-- a is the value at z of the rational function f -/
def EvR (E : ES I K J) (z : I → A) (f : Lw E → ℝ) (a : A) : Prop :=
  ∃ n d : MvPolynomial I ℚ, (∀ y : Lw E, aeval y.1 d ≠ 0) ∧ (∀ y : Lw E, f y * aeval y.1 d = aeval y.1 n) ∧ a * aeval z d = aeval z n

variable {E : ES I K J} {z : I → A}

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem unit_den (H : RealPointed A Ω) (S : SolR Ω E z) {d : MvPolynomial I ℚ} (h : ∀ y : Lw E, aeval y.1 d ≠ 0) : IsUnit (aeval z d) :=
  H.unit _ fun p hp => by rw [hom_aeval]; exact h ⟨_, S.lw hp⟩

theorem EvR.uniq (H : RealPointed A Ω) (S : SolR Ω E z) {f : Lw E → ℝ} {a a' : A} (h : EvR E z f a) (h' : EvR E z f a') : a = a' := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  obtain ⟨o, ho⟩ := H.ne
  have Z := vanQ (S.lw ho) S.ln (p * q' - p' * q) fun y hy => by
    have a1 := e ⟨y, hy⟩; have a2 := k ⟨y, hy⟩
    simp only [map_sub, map_mul]
    rw [← a1, ← a2]; ring
  simp only [map_sub, map_mul] at Z
  have u := (unit_den H S q0).mul (unit_den H S q0')
  have : (a - a') * (aeval z q * aeval z q') = 0 := by linear_combination (aeval z q') * e' - (aeval z q) * k' + Z
  exact sub_eq_zero.1 (u.mul_left_eq_zero.1 this)

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.ex (H : RealPointed A Ω) (S : SolR Ω E z) {f : Lw E → ℝ} (h : RatQ E f) : ∃ a, EvR E z f a := by
  obtain ⟨n, d, d0, e⟩ := h
  obtain ⟨w, hw⟩ := (unit_den H S d0).exists_right_inv
  exact ⟨aeval z n * w, n, d, d0, e, by linear_combination aeval z n * hw⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.res (S : SolR Ω E z) {f : Lw E → ℝ} {a : A} (h : EvR E z f a) {p : A →+* ℝ} (hp : p ∈ Ω) : p a = f ⟨pz p z, S.lw hp⟩ := by
  obtain ⟨n, d, d0, e, e'⟩ := h
  have k := congrArg p e'
  rw [map_mul, hom_aeval, hom_aeval] at k
  have k' := e ⟨pz p z, S.lw hp⟩
  exact mul_right_cancel₀ (d0 ⟨pz p z, S.lw hp⟩) (k.trans k'.symm)

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.map {B : Type} [CommRing B] [Algebra ℚ B] (g : A →+* B) {f : Lw E → ℝ} {a : A} (h : EvR E z f a) : EvR E (fun i => g (z i)) f (g a) := by
  obtain ⟨n, d, d0, e, e'⟩ := h
  exact ⟨n, d, d0, e, by rw [← hom_aeval, ← hom_aeval, ← map_mul, e']⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.congr {f g : Lw E → ℝ} {a : A} (h : EvR E z f a) (e : ∀ y, f y = g y) : EvR E z g a := by
  obtain ⟨p, q, q0, k, k'⟩ := h
  exact ⟨p, q, q0, fun y => by rw [← e]; exact k y, k'⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem evR_coord (i : I) : EvR E z (fun y => y.1 i) (z i) := ⟨X i, 1, by simp, fun y => by simp, by simp⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem evR_const (r : ℚ) : EvR E z (fun _ => (r : ℝ)) (algebraMap ℚ A r) := ⟨C r, 1, by simp, fun y => by simp, by simp⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem evR_nat (r : ℕ) : EvR E z (fun _ => (r : ℝ)) (r : A) := ⟨C (r : ℚ), 1, by simp, fun y => by simp, by simp⟩

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.add {f g : Lw E → ℝ} {a b : A} (h : EvR E z f a) (h' : EvR E z g b) : EvR E z (fun y => f y + g y) (a + b) := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  refine ⟨p * q' + p' * q, q * q', fun y => by rw [map_mul]; exact mul_ne_zero (q0 y) (q0' y), fun y => ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← e y, ← k y]; ring
  · simp only [map_add, map_mul]; linear_combination (aeval z q') * e' + (aeval z q) * k'

omit [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] in
theorem EvR.mul {f g : Lw E → ℝ} {a b : A} (h : EvR E z f a) (h' : EvR E z g b) : EvR E z (fun y => f y * g y) (a * b) := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  refine ⟨p * p', q * q', fun y => by rw [map_mul]; exact mul_ne_zero (q0 y) (q0' y), fun y => ?_, ?_⟩
  · simp only [map_mul]; rw [← e y, ← k y]; ring
  · simp only [map_mul]; linear_combination (b * aeval z q') * e' + (aeval z p) * k'

/-- the columns and the caps are quotients of polynomials over ℚ -/
theorem ratq_vals (h : E.Ok) (N : ℕ) : (∀ t, t < nc E N → RatQ E fun y => col (lay E N).N1 (Xv E N y.1) t) ∧
    ∀ (κ : Kp E N) j, RatQ E fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j := by
  have O := lay_ok E N h
  have hP := rat_alg E
  have hf : ∀ y : Lw E, PT4.Cls.Fr (fv E y.1) := fun y => fv_fr E y.2.1
  have hfr : ∀ p, RatQ E fun y => fv E y.1 p := fv_P hP E (fun i => ⟨X i, 1, fun y => by simp, fun y => by simp⟩)
  have hcol : ∀ t, t < nc E N → RatQ E fun y => PT4.Arith.col (lay E N).N1 (Xv E N y.1) t := fun t ht => col_P hP O.slt hf hfr ht
  have hcap := EE_P' (M1 := (lay E N).M1) (X := fun y : Lw E => Xv E N y.1) (C := fun y : Lw E => Cv E N y.1) (fun y => PT4.Cls.good_XS (hf y) O.slt) (fun y => PT4.Cls.card_XS (hf y) _) hP hcol (Dat_P hP O hf hfr)
  exact ⟨hcol, fun κ j => (hcap κ).vec hP j⟩

variable (E)

open Classical in
/-- the values of the columns at z -/
noncomputable def cR (N : ℕ) (z : I → A) (t : ℕ) : A := if h : ∃ a, EvR E z (fun y => col (lay E N).N1 (Xv E N y.1) t) a then h.choose else 0

open Classical in
/-- the values of the coefficients of the caps at z -/
noncomputable def eR (N : ℕ) (z : I → A) (κ : Kp E N) (j : Fin 5) : A :=
  if h : ∃ a, EvR E z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) a then h.choose else 0

variable {E}

theorem cR_ev (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {N t : ℕ} (ht : t < nc E N) : EvR E z (fun y => col (lay E N).N1 (Xv E N y.1) t) (cR E N z t) := by
  have k := EvR.ex H S ((ratq_vals h N).1 t ht)
  unfold cR; rw [dite_eq_left k]; exact k.choose_spec

theorem eR_ev (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {N : ℕ} (κ : Kp E N) (j : Fin 5) :
    EvR E z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) (eR E N z κ j) := by
  have k := EvR.ex H S ((ratq_vals h N).2 κ j)
  unfold eR; rw [dite_eq_left k]; exact k.choose_spec

theorem cR_res (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {N t : ℕ} (ht : t < nc E N) {p : A →+* ℝ} (hp : p ∈ Ω) : p (cR E N z t) = col (lay E N).N1 (Xv E N (pz p z)) t := (cR_ev h H S ht).res S hp

theorem eR_res (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {N : ℕ} (κ : Kp E N) (j : Fin 5) {p : A →+* ℝ} (hp : p ∈ Ω) :
    p (eR E N z κ j) = (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N (pz p z)) (Cv E N (pz p z)) κ).vec j := (eR_ev h H S κ j).res S hp

theorem cR_map (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {B : Type} [CommRing B] [Algebra ℚ B] {Ω' : Set (B →+* ℝ)} (H' : RealPointed B Ω') (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) {N t : ℕ} (ht : t < nc E N) :
    g (cR E N z t) = cR E N (fun i => g (z i)) t := ((cR_ev h H S ht).map g).uniq H' (S.map g hg) (cR_ev h H' (S.map g hg) ht)

theorem eR_map (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) {B : Type} [CommRing B] [Algebra ℚ B] {Ω' : Set (B →+* ℝ)} (H' : RealPointed B Ω') (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) {N : ℕ} (κ : Kp E N) (j : Fin 5) :
    g (eR E N z κ j) = eR E N (fun i => g (z i)) κ j := ((eR_ev h H S κ j).map g).uniq H' (S.map g hg) (eR_ev h H' (S.map g hg) κ j)

/-- THE RIM VALUES ARE 0 OVER THE RING: a rim value that is 0 at one real solution is 0 at each solution over a ring with points -/
theorem rimR (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (H : RealPointed A Ω) (S : SolR Ω E z) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) (κ : Kp E N) {t : ℕ} (ht : t < nc E N) (r : ℕ)
    (zr : (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) κ).F (col (lay E N).N1 (Xv E N v0) t) r = 0) : tR (cR E N z t) (r : A) ⬝ᵥ eR E N z κ = 0 := by
  have c := cR_ev h H S ht
  have e := fun j => eR_ev h H S κ j
  have val : ∀ v (hv : v ∈ Lw E), (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r =
      (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 0 + col (lay E N).N1 (Xv E N v) t * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 1 +
      (col (lay E N).N1 (Xv E N v) t * col (lay E N).N1 (Xv E N v) t) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 2 +
      (r : ℝ) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 3 + ((r : ℝ) * (r : ℝ)) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 4 := by
    intro v hv
    rw [← T_vec]; simp only [T, pt]; ring
  have ev := ((((e 0).add (c.mul (e 1))).add ((c.mul c).mul (e 2))).add ((evR_nat r).mul (e 3))).add (((evR_nat r).mul (evR_nat r)).mul (e 4))
  have ev' := ev.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => (val y.1 y.2).symm
  have goal : tR (cR E N z t) (r : A) ⬝ᵥ eR E N z κ = eR E N z κ 0 + cR E N z t * eR E N z κ 1 + cR E N z t * cR E N z t * eR E N z κ 2 + (r : A) * eR E N z κ 3 + (r : A) * (r : A) * eR E N z κ 4 := by
    rw [tR_dot]; ring
  rw [goal]
  rcases rim_val N h h0 (hn v0 h0) κ ht r zr with rv | ⟨s, rv⟩
  · exact (ev'.uniq H S ((evR_const 0).congr fun y => by rw [Rat.cast_zero]; exact (rv y.1 y.2).symm)).trans (map_zero _)
  · have d := (evR_const (2 / 3 : ℚ)).mul ((((evR_const (3 / 2 : ℚ)).mul ((((evR_const 2).add (evR_coord (E.u s))).mul ((evR_const 2).add (evR_coord (E.u s)))).add
      (((evR_const (-2)).add (evR_coord (E.m s))).mul ((evR_const (-2)).add (evR_coord (E.m s)))))).add ((evR_const (-14)).add ((evR_const (-1)).mul (evR_coord (E.w s))))))
      (E := E) (z := z)
    have d' := d.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => by
      rw [rv y.1 y.2]; unfold dfc; push_cast; ring
    rw [ev'.uniq H S d']
    have sq := S.sq s
    have a2 : algebraMap ℚ A (3 / 2) * 2 = 3 := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_ofNat (algebraMap ℚ A) 3]; norm_num
    have h12 : algebraMap ℚ A (1 / 2) * 2 = 1 := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
    simp only [map_neg, map_one, map_ofNat]
    linear_combination (-(algebraMap ℚ A (2 / 3)) * (algebraMap ℚ A (3 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s))) + (-14 + -1 * z (E.w s)))) * h12
      + (algebraMap ℚ A (2 / 3) * algebraMap ℚ A (1 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s)))) * a2
      - (algebraMap ℚ A (2 / 3) * algebraMap ℚ A (1 / 2)) * sq

/-- the first five columns are 0, 1, 2, 3, 4 -/
theorem cR_small (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) (N : ℕ) {s : ℕ} (hs : s ≤ 4) : cR E N z s = s :=
  (cR_ev h H S (show s < nc E N by show s < (lay E N).N1 + (lay E N).S.card + 100 + 1; omega)).uniq H S ((evR_nat s).congr fun y => (lay_small N h y.2 s hs).symm)

/-- each coordinate of the solution is, up to an integer, the value of a column -/
theorem cR_coord (h : E.Ok) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) (i : I) : ∃ τ, τ < nc E N ∧ ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (z : I → A), RealPointed A Ω → SolR Ω E z → cR E N z τ = (PT4.Gf.hp i : A) + z i := by
  have O := lay_ok E N h
  have f0 := fv_fr E h0.bd
  obtain ⟨τ, t1, t2, t3⟩ := code_surj f0 O.slt (y := 2 * (PT4.Gf.hp i : ℤ) + 1) (Or.inr ⟨_, pl_mem E N (.inl (i, false)), rfl⟩)
  have t1' : τ < nc E N := by simpa only [nn, card_XS f0] using t1
  refine ⟨τ, t1', fun A _ _ Ω z H S => (cR_ev h H S t1').uniq H S (((evR_nat (PT4.Gf.hp i)).add (evR_coord i)).congr fun y => ?_)⟩
  have fε := fv_fr E y.2.1
  rw [(col_code fε O.slt (t := τ) (by simp only [nn, card_XS fε]; exact t1')).1, ← cd_eq f0 fε O.slt t1', t3, vl_odd, fv_h]
  push_cast; ring

/-- the value of the column t is the value of its code -/
theorem cR_code (h : E.Ok) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) (H : RealPointed A Ω) (S : SolR Ω E z) {t : ℕ} (ht : t < nc E N) {P : ℤ → A × A}
    (ev : ∀ m : ℕ, m ≤ (lay E N).N1 + 100 → P (2 * m) = ptR (m : A)) (Pz : ∀ j : Jc I K J, P (2 * (pl j : ℤ) + 1) = ptR ((pl j : A) + z (E.nm j))) :
    P (xi (col (lay E N).N1 (Xv E N v0) t)) = ptR (cR E N z t) := by
  have O := lay_ok E N h
  have f0 := fv_fr E h0.bd
  have t0 : t < nn (lay E N).N1 (Xv E N v0) := by simp only [nn, card_XS f0]; exact ht
  have cd := (col_code f0 O.slt t0).2
  have cy : ∀ y : Lw E, col (lay E N).N1 (Xv E N y.1) t = vl (fv E y.1) (xi (col (lay E N).N1 (Xv E N v0) t)) := fun y => by
    have fε := fv_fr E y.2.1
    rw [cd_eq f0 fε O.slt ht]
    exact (col_code fε O.slt (by simp only [nn, card_XS fε]; exact ht)).1
  have L0 := cR_ev h H S ht
  generalize xi (col (lay E N).N1 (Xv E N v0) t) = y at *
  rcases cd with ⟨m, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · have k := L0.uniq H S ((evR_nat m).congr fun y => by rw [cy y, vl_even]; simp)
    rw [ev m h1, k]
  · obtain ⟨j, rfl⟩ := mem_pl E N hp
    have k := L0.uniq H S (((evR_nat (pl j)).add (evR_coord (E.nm j))).congr fun y => by rw [cy y, vl_odd, fv_pl]; simp)
    rw [Pz j, k]

end

end PT4.PrintedJ
