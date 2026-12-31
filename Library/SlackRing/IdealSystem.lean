/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.StepRing
public import Library.LocalStructure.AlgebraicPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: from an ideal to a step system. This takes the place of the system Σ and of (R1) in Section A.10. The step systems and the expressions are those of `Library/LocalStructure/SquareSystems.lean` and `Library/LocalStructure/Expressions.lean`.

=== HAND PROOF
(1) `ex_bd`: an expression without constants (`Ex`) has values and inner values at most C δ at each real point with all coordinates at most δ ≤ 1, with one C for the expression. Induction.
(2) `homog`: for each polynomial f and each large D there is a polynomial F without constant term such that F(T y, T) = T^D f(y), over every ring. Induction on f: T^D for a constant, sums, and f y_i has F w_i with D + 1.
(3) `sp S t`: the step system of a system S of sums and products, with one more name T' and the sum T' + 1/6 = 1/6 + x_t. So T' = x_t, and 0 < T' < 1 in a real solution gives x_t > 0. `sp_of`: each solution over a ring is the point `zs x` of a solution x of S. `sp_sl`: a real solution x with |x_i| < 1/4000 and x_t > 0 gives a real solution within the bounds.
(4) `zs_pol`: each name of the step system is a polynomial over ℚ in the variables of the expressions.

=== STATEMENTS
`ex_bd`, `homog`, `sp`, `zs`, `sp_ok`, `sp_ln`, `sp_sq`, `sp_of`, `sp_sl`, `Yo`, `zs_pol`.
FIDELITY. `ES`, `Sl`, `Nr`, `Ok` are those of `Library/Universal/Lay.lean`. No statement here is about polytopes.
-/

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb PT4.LocShp
set_option linter.unusedSectionVars false
namespace PT4.SlackRing

/-! ## 1. Bounds of expressions -/

theorem sm_mono {m : ℕ} {δ δ' : ℝ} {y : Fin m → ℝ} {e : Ex m} (h : Sm δ y e) (k : δ ≤ δ') : Sm δ' y e := fun t => (h t).trans k

theorem ex_bd {m : ℕ} (e : Ex m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 ≤ δ → δ ≤ 1 → ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ δ) → |ev e y| ≤ C * δ ∧ Sm (C * δ) y e := by
  induction e with
  | var i => exact ⟨1, zero_le_one, fun δ h0 h1 y hy => ⟨by rw [one_mul]; exact hy i, sm_var _ _ i⟩⟩
  | zero => exact ⟨0, le_rfl, fun δ h0 h1 y hy => ⟨by simp [ev], sm_zero _ _ (by simp)⟩⟩
  | add e f he hf =>
    obtain ⟨C, c0, hC⟩ := he
    obtain ⟨D, d0, hD⟩ := hf
    refine ⟨C + D, by positivity, fun δ h0 h1 y hy => ?_⟩
    obtain ⟨a1, a2⟩ := hC δ h0 h1 y hy
    obtain ⟨b1, b2⟩ := hD δ h0 h1 y hy
    have k : |ev e y + ev f y| ≤ (C + D) * δ := by rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add a1 b1)
    exact ⟨k, sm_add _ _ (sm_mono a2 (by nlinarith [mul_nonneg d0 h0])) (sm_mono b2 (by nlinarith [mul_nonneg c0 h0])) k⟩
  | mul e f he hf =>
    obtain ⟨C, c0, hC⟩ := he
    obtain ⟨D, d0, hD⟩ := hf
    refine ⟨C + D + C * D, by positivity, fun δ h0 h1 y hy => ?_⟩
    obtain ⟨a1, a2⟩ := hC δ h0 h1 y hy
    obtain ⟨b1, b2⟩ := hD δ h0 h1 y hy
    have k0 : |ev e y * ev f y| ≤ (C * δ) * (D * δ) := by rw [abs_mul]; exact mul_le_mul a1 b1 (abs_nonneg _) (mul_nonneg c0 h0)
    have cd := mul_nonneg c0 d0
    have k1 : (C * δ) * (D * δ) ≤ (C * D) * δ := by nlinarith [mul_nonneg cd h0, mul_nonneg (mul_nonneg cd h0) (sub_nonneg.2 h1)]
    have k : |ev e y * ev f y| ≤ (C + D + C * D) * δ := (k0.trans k1).trans (by nlinarith [mul_nonneg c0 h0, mul_nonneg d0 h0])
    exact ⟨k, sm_mul _ _ (sm_mono a2 (by nlinarith [mul_nonneg d0 h0, mul_nonneg cd h0])) (sm_mono b2 (by nlinarith [mul_nonneg c0 h0, mul_nonneg cd h0])) k⟩
  | neg e he =>
    obtain ⟨C, c0, hC⟩ := he
    refine ⟨C, c0, fun δ h0 h1 y hy => ?_⟩
    obtain ⟨a1, a2⟩ := hC δ h0 h1 y hy
    exact ⟨by show |-ev e y| ≤ _; rwa [abs_neg], sm_neg _ _ a2 a1⟩
  | dvd k e he =>
    obtain ⟨C, c0, hC⟩ := he
    refine ⟨C, c0, fun δ h0 h1 y hy => ?_⟩
    obtain ⟨a1, a2⟩ := hC δ h0 h1 y hy
    refine ⟨?_, sm_dvd _ _ k a2 a1⟩
    rw [ev_R_dvd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    exact (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).trans a1

/-! ## 2. Homogeneous forms -/

/-- the point (T y, T) -/
def ho {n : ℕ} {A : Type} [CommRing A] (y : Fin n → A) (T : A) : Fin (n + 1) → A := Fin.snoc (α := fun _ => A) (fun i => T * y i) T

theorem ho_last {n : ℕ} {A : Type} [CommRing A] (y : Fin n → A) (T : A) : ho y T (Fin.last n) = T := by simp [ho]

theorem ho_cast {n : ℕ} {A : Type} [CommRing A] (y : Fin n → A) (T : A) (i : Fin n) : ho y T i.castSucc = T * y i := by simp [ho]

theorem homog {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : ∃ D0 : ℕ, ∀ D, D0 ≤ D → ∃ F : MvPolynomial (Fin (n + 1)) ℚ, constantCoeff F = 0 ∧
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin n → A) (T : A), evq (ho y T) F = T ^ D * evq y f := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    refine ⟨1, fun D hD => ⟨C q * X (Fin.last n) ^ D, ?_, fun A _ _ y T => ?_⟩⟩
    · rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
    · rw [map_mul, map_pow, evq_X, ho_last, evq_C, evq_C, mul_comm]
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨max a b, fun D hD => ?_⟩
    obtain ⟨F, f0, f1⟩ := ha D ((le_max_left _ _).trans hD)
    obtain ⟨G, g0, g1⟩ := hb D ((le_max_right _ _).trans hD)
    exact ⟨F + G, by rw [map_add, f0, g0, add_zero], fun A _ _ y T => by rw [map_add, map_add, f1, g1, mul_add]⟩
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    refine ⟨a + 1, fun D hD => ?_⟩
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    obtain ⟨F, f0, f1⟩ := ha D (by omega)
    exact ⟨F * X i.castSucc, by rw [map_mul, f0, zero_mul], fun A _ _ y T => by rw [map_mul, map_mul, f1, evq_X, evq_X, ho_cast]; ring⟩

/-! ## 3. The step system with one positive name -/

section sys

variable {I K P : Type} (S : Qs I K P) (t : I)

/-- THE STEP SYSTEM OF S WITH THE NAME T' = x_t -/
def sp : ES (Nm I K P ⊕ Unit) (Km I K P ⊕ Unit) (I ⊕ P) where
  a := Sum.elim (fun k => Sum.inl ((sy S).a k)) fun _ => Sum.inr ()
  b := Sum.elim (fun k => Sum.inl ((sy S).b k)) fun _ => Sum.inl (PT4.LocSb.nc .z2)
  c := Sum.elim (fun k => Sum.inl ((sy S).c k)) fun _ => Sum.inl (ns (.inl t) .m)
  g := Sum.elim (sy S).g fun _ => 0
  u := fun d => Sum.inl ((sy S).u d)
  m := fun d => Sum.inl ((sy S).m d)
  w := fun d => Sum.inl ((sy S).w d)

theorem sp_ok : (sp S t).Ok := by
  refine ⟨?_, ?_⟩
  · rintro (k | ⟨⟩)
    · exact (sy_ok S).g01 k
    · left; rfl
  · intro v hb l d
    exact (sy_ok S).um (fun n => v (Sum.inl n)) (fun n => hb (Sum.inl n)) (fun k => l (Sum.inl k)) d

section

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the point of a solution -/
noncomputable def zs (x : I → A) : Nm I K P ⊕ Unit → A := Sum.elim (zz S x) fun _ => x t

theorem sp_ln {x : I → A} (hx : S.Pt x) (k : Km I K P ⊕ Unit) : zs S t x ((sp S t).a k) + zs S t x ((sp S t).b k) = zs S t x ((sp S t).c k) + ((sp S t).g k : A) := by
  rcases k with k | ⟨⟩
  · exact zz_ln S hx k
  · show x t + (algebraMap ℝ A (1 / 6) + 0) = (algebraMap ℝ A (1 / 6) + x t) + ((0 : ℤ) : A)
    rw [Int.cast_zero]; ring

theorem sp_sq (x : I → A) (d : I ⊕ P) : 2 * (14 + zs S t x ((sp S t).w d)) = 3 * ((2 + zs S t x ((sp S t).u d)) ^ 2 + (-2 + zs S t x ((sp S t).m d)) ^ 2) := zz_sq S x d

/-- each solution over A is zs x -/
theorem sp_of {z : Nm I K P ⊕ Unit → A} (ln : ∀ k, z ((sp S t).a k) + z ((sp S t).b k) = z ((sp S t).c k) + ((sp S t).g k : A))
    (sq : ∀ d, 2 * (14 + z ((sp S t).w d)) = 3 * ((2 + z ((sp S t).u d)) ^ 2 + (-2 + z ((sp S t).m d)) ^ 2)) : ∃ x : I → A, S.Pt x ∧ z = zs S t x := by
  obtain ⟨x, hx, e⟩ := zz_of S (z := fun n => z (Sum.inl n)) (fun k => ln (Sum.inl k)) (fun d => sq d)
  have ez : ∀ n, z (Sum.inl n) = zz S x n := fun n => congrFun e n
  refine ⟨x, hx, funext ?_⟩
  rintro (n | ⟨⟩)
  · exact ez n
  · have l : z (Sum.inr ()) + z (Sum.inl (PT4.LocSb.nc .z2)) = z (Sum.inl (ns (.inl t) .m)) + ((0 : ℤ) : A) := ln (Sum.inr ())
    rw [ez, ez] at l
    have l' : z (Sum.inr ()) + (algebraMap ℝ A (1 / 6) + 0) = (algebraMap ℝ A (1 / 6) + x t) + ((0 : ℤ) : A) := l
    rw [Int.cast_zero] at l'
    show z (Sum.inr ()) = x t
    linear_combination l'

theorem zs_map {B : Type} [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (x : I → A) (i : Nm I K P ⊕ Unit) : zs S t (fun i => φ (x i)) i = φ (zs S t x i) := by
  rcases i with n | ⟨⟩
  · exact zz_map S φ x n
  · rfl

end

/-- a small real solution of S with x_t > 0 gives a real solution within the bounds (as `syc_sl` of `Library/LocalStructure/Constants.lean`) -/
theorem sp_sl {x0 : I → ℝ} (hx : S.Pt x0) (hs : ∀ i, |x0 i| < 1 / 4000) (ht : 0 < x0 t) : (sp S t).Sl (zs S t x0) ∧ (sp S t).Nr (zs S t x0) := by
  have hb : ∀ i, -1 / 4000 < x0 i ∧ x0 i < 1 / 4000 := fun i => by have := abs_lt.1 (hs i); constructor <;> linarith [this.1, this.2]
  have hd : ∀ d, -1 / 2000 < dl S x0 d ∧ dl S x0 d < 1 / 2000 := by
    rintro (i | s)
    · have := hb i; simp only [dl]; constructor <;> linarith [this.1, this.2]
    · have := hb (S.p s); have := hb (S.q s); simp only [dl]; constructor <;> linarith
  refine ⟨⟨?_, sp_ln S t hx, fun d => ?_⟩, fun d => ?_⟩
  · rintro (n | ⟨⟩)
    · show 0 < zz S x0 n ∧ zz S x0 n < 1
      rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
      · cases c <;> simp only [zz, bv, PT4.Gf.cv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> norm_num
      · obtain ⟨d1, d2⟩ := hd d
        cases t <;> simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> constructor <;> nlinarith
      · obtain ⟨p1, p2⟩ := hb (S.p s)
        obtain ⟨q1, q2⟩ := hb (S.q s)
        obtain ⟨r1, r2⟩ := hb (S.r s)
        cases t <;> simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> constructor <;> nlinarith
      · obtain ⟨a1, a2⟩ := hb (S.a k)
        obtain ⟨b1, b2⟩ := hb (S.b k)
        simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply]; constructor <;> linarith
    · show 0 < x0 t ∧ x0 t < 1
      exact ⟨ht, by linarith [(hb t).2]⟩
  · have k : 2 * (14 + zs S t x0 ((sp S t).w d)) = 3 * ((2 + zs S t x0 ((sp S t).u d)) ^ 2 + (-2 + zs S t x0 ((sp S t).m d)) ^ 2) := sp_sq S t x0 d
    linear_combination k / 2
  · obtain ⟨d1, d2⟩ := hd d
    show |zz S x0 (ns d .u) - 1 / 2| < 1 / 1000 ∧ |zz S x0 (ns d .w) - 5 / 12| < 14 / 1000
    simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply]
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> nlinarith

end sys

/-! ## 4. The names are polynomials over ℚ in the variables -/

theorem ev_pol {m : ℕ} (e : Ex m) : ∃ p : MvPolynomial (Fin m) ℚ, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin m → A), ev e y = evq y p := by
  induction e with
  | var i => exact ⟨X i, fun A _ _ y => (evq_X y i).symm⟩
  | zero => exact ⟨0, fun A _ _ y => by rw [map_zero]; rfl⟩
  | add e f he hf =>
    obtain ⟨p, hp⟩ := he
    obtain ⟨q, hq⟩ := hf
    exact ⟨p + q, fun A _ _ y => by rw [map_add, ← hp, ← hq]; rfl⟩
  | mul e f he hf =>
    obtain ⟨p, hp⟩ := he
    obtain ⟨q, hq⟩ := hf
    exact ⟨p * q, fun A _ _ y => by rw [map_mul, ← hp, ← hq]; rfl⟩
  | neg e he =>
    obtain ⟨p, hp⟩ := he
    exact ⟨-p, fun A _ _ y => by rw [map_neg, ← hp]; rfl⟩
  | dvd k e he =>
    obtain ⟨p, hp⟩ := he
    refine ⟨C (1 / ((k : ℚ) + 1)) * p, fun A _ _ y => ?_⟩
    rw [map_mul, ← hp, evq_C]
    show algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ev e y = _
    push_cast; rfl

theorem xt_pol {m : ℕ} (e : Ex m) : ∀ t : T e, ∃ p : MvPolynomial (Fin m) ℚ, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin m → A), xt e y t = evq y p := by
  induction e with
  | var i => intro t; exact Empty.elim t
  | zero => intro t; exact ⟨0, fun A _ _ y => by rw [map_zero]; rfl⟩
  | add e f he hf =>
    rintro (t | t | ⟨⟩)
    · exact he t
    · exact hf t
    · exact ev_pol (.add e f)
  | mul e f he hf =>
    rintro (t | t | ⟨⟩)
    · exact he t
    · exact hf t
    · exact ev_pol (.mul e f)
  | neg e he =>
    rintro (t | b)
    · exact he t
    · cases b
      · exact ⟨0, fun A _ _ y => by rw [map_zero]; rfl⟩
      · exact ev_pol (.neg e)
  | dvd k e he =>
    rintro (t | j | ⟨⟩)
    · exact he t
    · obtain ⟨p, hp⟩ := ev_pol (.dvd k e)
      refine ⟨C (((j : ℕ) : ℚ) + 1) * p, fun A _ _ y => ?_⟩
      rw [map_mul, ← hp, evq_C]
      show (((j : ℕ) : A) + 1) * ev (.dvd k e) y = _
      push_cast; simp
    · exact ⟨0, fun A _ _ y => by rw [map_zero]; rfl⟩

theorem bv_rat {I K P : Type} (n : Nm I K P) : ∃ q : ℚ, bv n = (q : ℝ) := by
  have h : ∀ k : ℕ, bv n = (k : ℝ) / 12 → ∃ q : ℚ, bv n = (q : ℝ) := fun k h => ⟨(k : ℚ) / 12, by rw [h]; push_cast; rfl⟩
  rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
  · cases c <;> first
      | (refine h 1 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done) | (refine h 2 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done) | (refine h 4 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done)
      | (refine h 6 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done) | (refine h 7 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done) | (refine h 8 ?_; simp only [bv, PT4.Gf.cv]; norm_num; done)
  · cases t <;> first
      | (refine h 2 ?_; simp only [bv]; norm_num; done) | (refine h 4 ?_; simp only [bv]; norm_num; done) | (refine h 5 ?_; simp only [bv]; norm_num; done)
      | (refine h 6 ?_; simp only [bv]; norm_num; done) | (refine h 7 ?_; simp only [bv]; norm_num; done) | (refine h 8 ?_; simp only [bv]; norm_num; done) | (refine h 10 ?_; simp only [bv]; norm_num; done)
  · cases t <;> first
      | (refine h 4 ?_; simp only [bv]; norm_num; done) | (refine h 6 ?_; simp only [bv]; norm_num; done) | (refine h 8 ?_; simp only [bv]; norm_num; done)
  · exact h 4 (by simp only [bv]; norm_num)

theorem dv_hom {I K P : Type} (S : Qs I K P) {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : I → R) (n : Nm I K P) : dv S (fun i => φ (x i)) n = φ (dv S x n) := by
  have hd : ∀ d, dl S (fun i => φ (x i)) d = φ (dl S x d) := by rintro (i | s) <;> simp [dl]
  rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
  · simp [dv]
  · cases t <;> simp [dv, hd, map_ofNat φ]
  · cases t <;> simp [dv, map_ofNat φ]
  · simp [dv]

/-- the solution of a family of expressions at a point -/
noncomputable def Yo {m r : ℕ} (es : Fin r → Ex m) {A : Type} [CommRing A] [Algebra ℝ A] (y : Fin m → A) : FI es → A := Sum.elim y fun q => xt (es q.1) y q.2

theorem zs_pol {m r : ℕ} (es : Fin r → Ex m) (t : FI es) (i : Nm (FI es) (FK es) (FP es) ⊕ Unit) :
    ∃ p : MvPolynomial (Fin m) ℚ, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin m → A), zs (fs es) t (Yo es y) i = evq y p := by
  have h : ∀ s : FI es, ∃ p : MvPolynomial (Fin m) ℚ, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin m → A), Yo es y s = evq y p := by
    rintro (i | ⟨j, t⟩)
    · exact ⟨X i, fun A _ _ y => (evq_X y i).symm⟩
    · exact xt_pol (es j) t
  choose p hp using h
  rcases i with n | ⟨⟩
  · obtain ⟨q, hq⟩ := bv_rat n
    refine ⟨C q + dv (fs es) p n, fun A _ _ y => ?_⟩
    rw [map_add, evq_C, ← dv_hom, ← hq]
    show algebraMap ℝ A (bv n) + dv (fs es) (Yo es y) n = _
    rw [show Yo es y = fun s => evq y (p s) from funext fun s => hp s A y]
  · exact ⟨p t, fun A _ _ y => hp t A y⟩

end PT4.SlackRing
