/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PrintedRing.SumsAndSquares
public import MarkedFacets.ShortPaper.RingPrintedSizes.Matrices
public import Library.Universal.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# (R1): the zeros of the polynomials over a ring with points are the solutions of the system

=== SOURCE
Section A.10, (R1): "The formulas of Section A.2 give a bijection y ↦ x(y) from the set of all y in R^n with g_i(y) = 0 for all i to the set of the solutions over (R, Ω)."

=== HAND PROOF
The system Σ. Take the names t and u_i, the polynomials 2t² + Σ (u_i - 1/2)² - t and t^D g_k((u - 1/2)/t), and express their zeros by sums and squares (`systemR`). Add the constants c_1, …, c_6 with the values 1/12, 1/6, 1/3, 1/2, 7/12, 2/3, forced by six sums, and for each square equation 2(x' + 3) = (x + 2)² the seven names ς, ϱ, h_1, …, h_4, χ (`big`, the system of Section A.2). The square equation is replaced by (2 + ς)² + (-2 + ϱ)² = (14 + χ)(ς + ϱ).
(1) The sums force the constants and the seven names over every ℚ-algebra (`ext_ofR`): 14 c_1 = 2 c_1 + 1. With these values the last equation is equivalent to the square equation (`big_eqs`).
(2) Let y be a zero of all g_k over (A, Ω). The element 2 + |y|² is positive at each point, so it is a unit. Put t = (2 + |y|²)⁻¹ and u_i = 1/2 + t y_i. Then 2t² + Σ (u_i - 1/2)² = t²(2 + |y|²) = t, and the other polynomials are t^D g_k(y) = 0. So the values x(y) of all names satisfy Σ. At a point p the real numbers t and u_i are in (0, 1), and so are all names (`cube_pt`, `extR_bd`).
(3) Let z be a solution over (A, Ω). The value t of the first name is positive at each point, so it is a unit, and y_i = (u_i - 1/2)/t satisfies g_k(y) = 0. The first equation says t²(2 + |y|²) = t, so t = (2 + |y|²)⁻¹, and all names have the values x(y), since the equations determine them.
(4) The formulas are polynomials over ℚ in t and u_i, and a homomorphism takes (2 + |y|²)⁻¹ to the inverse of the image. So the bijection is compatible with the maps.

=== STATEMENTS
**`r1`** : for finitely many polynomials g_k there is a system Σ of sums and squares in the shape of Section A.2, with the facts that the construction of the polytope needs, and a bijection y ↦ x(y) for all rings with points, compatible with the maps; each coordinate of x(y) is one polynomial over ℚ in t = (2 + |y|²)⁻¹ and u_i = 1/2 + t y_i, and t and the u_i are among the coordinates.
FIDELITY. `Zers g` is the family of the common zeros of the g_k. The system is `big S`: the sums and squares of a normal form S, the six constants and the seven names for each square step, with the sums of the paper; the last equation is 2(14 + χ) = 3((2 + ς)² + (-2 + ϱ)²), which is the equation of the paper because ς + ϱ = 2/3.
-/

open MvPolynomial PT4.Ari PT4.Gf PT4.SumSq PT4.SlackRing
open PL.M1

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

section big

variable {S : Sys} {B : Type} [CommRing B] [Algebra ℚ B]

/-- 1/12 in a ℚ-algebra -/
noncomputable def tw (B : Type) [CommRing B] [Algebra ℚ B] : B := algebraMap ℚ B (1 / 12)

theorem tw_eq : 12 * tw B = 1 := by
  have : (12 : B) = algebraMap ℚ B 12 := by rw [map_ofNat]
  rw [this, tw, ← map_mul]; norm_num

/-- the values of the constants over a ℚ-algebra -/
noncomputable def cvQ : Cn → B
  | .z1 => tw B | .z2 => 2 * tw B | .z4 => 4 * tw B | .h => 6 * tw B | .k => 7 * tw B | .z8 => 8 * tw B

/-- the values of the names of a square step over a ℚ-algebra -/
noncomputable def svQ (p q : B) : Sn → B
  | .u => p - 2 * tw B | .m => 10 * tw B - p | .d => 2 * q - 1 | .s => 2 * q - p | .s2 => 4 * q - 2 * p | .s3 => 6 * q - 3 * p - 1 | .w => 6 * q - 3 * p - 11 * tw B

variable (S) in
/-- the extension of a list by the constants and the names of the square steps -/
noncomputable def extR (v : Fin S.n → B) : In S → B
  | .inl i => v i
  | .inr (.inl c) => cvQ c
  | .inr (.inr (r, t)) => svQ (v (S.sq.get r).1) (v (S.sq.get r).2.2) t

theorem extR_map {B' : Type} [CommRing B'] [Algebra ℚ B'] (f : B →+* B') (v : Fin S.n → B) (j : In S) : f (extR S v j) = extR S (fun i => f (v i)) j := by
  have c : f (tw B) = tw B' := congrFun (congrArg DFunLike.coe (Subsingleton.elim (f.comp (algebraMap ℚ B)) (algebraMap ℚ B'))) (1 / 12)
  rcases j with i | y | ⟨r, t⟩
  · rfl
  · cases y <;> simp only [extR, cvQ, map_mul, map_ofNat, c]
  · cases t <;> simp only [extR, svQ, map_sub, map_mul, map_ofNat, map_one, c]

/-- THE SUMS FORCE THE NEW NAMES over every ℚ-algebra -/
theorem ext_ofR {x : In S → B} (l : ∀ k, x ((big S).a k) + x ((big S).b k) = x ((big S).c k) + ((big S).g k : B)) : x = extR S fun i => x (.inl i) := by
  have e := tw_eq (B := B)
  have a1 := l (.inr (.inl .a)); have a2 := l (.inr (.inl .b)); have a3 := l (.inr (.inl .c)); have a4 := l (.inr (.inl .d)); have a5 := l (.inr (.inl .e)); have a6 := l (.inr (.inl .f))
  simp only [big, rel, Int.cast_zero, Int.cast_one, add_zero] at a1 a2 a3 a4 a5 a6
  have z1 : x (.inr (.inl .z1)) = tw B := by
    have h : 12 * x (.inr (.inl .z1)) = 1 := by linear_combination 6 * a1 + 2 * a2 + 2 * a3 + a4 + a5
    linear_combination tw B * h - x (.inr (.inl .z1)) * e
  have z2 : x (.inr (.inl .z2)) = 2 * tw B := by rw [← a1, z1]; ring
  have z4 : x (.inr (.inl .z4)) = 4 * tw B := by rw [← a2, z2]; ring
  have h : x (.inr (.inl .h)) = 6 * tw B := by rw [← a3, z2, z4]; ring
  have k : x (.inr (.inl .k)) = 7 * tw B := by rw [← a4, h, z1]; ring
  have z8 : x (.inr (.inl .z8)) = 8 * tw B := by rw [← a6, z4]; ring
  funext i
  rcases i with i | c | ⟨r, t⟩
  · rfl
  · cases c <;> assumption
  · have b1 := l (.inr (.inr (r, .a))); have b2 := l (.inr (.inr (r, .b))); have b3 := l (.inr (.inr (r, .c))); have b4 := l (.inr (.inr (r, .d))); have b5 := l (.inr (.inr (r, .e)))
    have b6 := l (.inr (.inr (r, .f))); have b7 := l (.inr (.inr (r, .g)))
    simp only [big, rel, Int.cast_zero, Int.cast_one, add_zero] at b1 b2 b3 b4 b5 b6 b7
    have u : x (.inr (.inr (r, .u))) = x (.inl (S.sq.get r).1) - 2 * tw B := by linear_combination b1 - z2
    have m : x (.inr (.inr (r, .m))) = 10 * tw B - x (.inl (S.sq.get r).1) := by linear_combination b2 - u + z8
    have d : x (.inr (.inr (r, .d))) = 2 * x (.inl (S.sq.get r).2.2) - 1 := by linear_combination -b3
    have s : x (.inr (.inr (r, .s))) = 2 * x (.inl (S.sq.get r).2.2) - x (.inl (S.sq.get r).1) := by linear_combination b4 + d
    have s2 : x (.inr (.inr (r, .s2))) = 4 * x (.inl (S.sq.get r).2.2) - 2 * x (.inl (S.sq.get r).1) := by linear_combination -b5 + 2 * s
    have s3 : x (.inr (.inr (r, .s3))) = 6 * x (.inl (S.sq.get r).2.2) - 3 * x (.inl (S.sq.get r).1) - 1 := by linear_combination -b6 + s2 + s
    have w : x (.inr (.inr (r, .w))) = 6 * x (.inl (S.sq.get r).2.2) - 3 * x (.inl (S.sq.get r).1) - 11 * tw B := by linear_combination -b7 + s3 + z1 + e
    cases t <;> assumption

/-- the equations of the larger system at an extension -/
theorem big_eqs (v : Fin S.n → B) : ((∀ k, extR S v ((big S).a k) + extR S v ((big S).b k) = extR S v ((big S).c k) + ((big S).g k : B)) ∧
      ∀ r, 2 * (14 + extR S v ((big S).w r)) = 3 * ((2 + extR S v ((big S).u r)) ^ 2 + (-2 + extR S v ((big S).m r)) ^ 2)) ↔
    (∀ r ∈ S.lin, v r.1 + v r.2.1 = v r.2.2.1 + (r.2.2.2 : B)) ∧ ∀ r ∈ S.sq, 2 * (v r.2.2 + 3) = (v r.1 + 2) ^ 2 := by
  have e := tw_eq (B := B)
  have six : IsUnit (6 : B) := by
    have := (IsUnit.mk0 (6 : ℚ) (by norm_num)).map (algebraMap ℚ B)
    rwa [map_ofNat] at this
  have sq : ∀ p q : B, 2 * (14 + (6 * q - 3 * p - 11 * tw B)) - 3 * ((2 + (p - 2 * tw B)) ^ 2 + (-2 + (10 * tw B - p)) ^ 2) = 6 * (2 * (q + 3) - (p + 2) ^ 2) := fun p q => by
    linear_combination (6 * (p + 2) - 26 * tw B - 4) * e
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨i, rfl⟩ := List.get_of_mem hr; exact h1 (.inl i)
    · obtain ⟨i, rfl⟩ := List.get_of_mem hr
      have k := h2 i
      simp only [big, extR, svQ] at k
      have k' := (sq (v (S.sq.get i).1) (v (S.sq.get i).2.2)).symm.trans (sub_eq_zero.2 k)
      exact sub_eq_zero.1 (six.mul_right_eq_zero.1 k')
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun r => ?_⟩
    · rintro (i | y | ⟨r, t⟩)
      · exact h1 _ (List.get_mem S.lin i)
      · cases y <;> simp only [big, rel, extR, cvQ, Int.cast_zero, Int.cast_one] <;> first | ring1 | linear_combination e
      · cases t <;> simp only [big, rel, extR, svQ, cvQ, Int.cast_zero, Int.cast_one] <;> first | ring1 | linear_combination e
    · have k := sq (v (S.sq.get r).1) (v (S.sq.get r).2.2)
      rw [sub_eq_zero.2 (h2 _ (List.get_mem S.sq r)), mul_zero] at k
      exact sub_eq_zero.1 k

/-- over ℝ: if the names of S are in (0, 1) and the square steps are near 2/3, then all names are in (0, 1) and near the numbers of the caps -/
theorem extR_bd {v : Fin S.n → ℝ} (h0 : ∀ i, 0 < v i ∧ v i < 1) (nr : ∀ r ∈ S.sq, |v r.1 - 2 / 3| < 1 / 1000) (sq : ∀ r ∈ S.sq, 2 * (v r.2.2 + 3) = (v r.1 + 2) ^ 2) :
    (∀ j, 0 < extR S v j ∧ extR S v j < 1) ∧ (big S).Nr (extR S v) := by
  have t : tw ℝ = 1 / 12 := by simp [tw]
  constructor
  · rintro (i | y | ⟨r, y⟩)
    · exact h0 i
    · cases y <;> simp only [extR, cvQ, t] <;> norm_num
    · obtain ⟨q1, q2, -⟩ := sq_near (nr _ (List.get_mem S.sq r)) (sq _ (List.get_mem S.sq r))
      have n := nr _ (List.get_mem S.sq r); rw [abs_lt] at n
      cases y <;> simp only [extR, svQ, t] <;> constructor <;> linarith
  · intro r
    have n := nr _ (List.get_mem S.sq r)
    have w := (sq_near n (sq _ (List.get_mem S.sq r))).2.2
    simp only [big, extR, svQ, t]
    refine ⟨?_, ?_⟩
    · rw [show v (S.sq.get r).1 - 2 * (1 / 12) - 1 / 2 = v (S.sq.get r).1 - 2 / 3 by ring]; exact n
    · rw [show 6 * v (S.sq.get r).2.2 - 3 * v (S.sq.get r).1 - 11 * (1 / 12) - 5 / 12 = 6 * v (S.sq.get r).2.2 - 3 * v (S.sq.get r).1 - 11 / 12 - 5 / 12 by ring]; exact w

/-- the larger system has the facts that the construction of the polytope needs -/
theorem bigR_ok (g01 : ∀ r ∈ S.lin, r.2.2.2 = 0 ∨ r.2.2.2 = 1) : (big S).Ok where
  g01 := by
    rintro (i | y | ⟨r, y⟩)
    · exact g01 _ (List.get_mem _ i)
    · cases y <;> simp [big, rel]
    · cases y <;> simp [big, rel]
  um := by
    intro v _ l r
    have t : tw ℝ = 1 / 12 := by simp [tw]
    rw [ext_ofR (x := v) l]; simp only [big, extR, svQ, t]; ring

end big

section formulas

variable {s : Type} [Fintype s] {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

/-- the values t and u_i = 1/2 + t y_i -/
noncomputable def tuR (t : A) (y : s → A) : Option s → A := fun o => o.elim t fun i => algebraMap ℚ A (1 / 2) + t * y i

omit [Fintype s] in
/-- substitute y_i = (u_i - 1/2)/t and clear the powers of t -/
theorem homR (P : MvPolynomial s ℚ) : ∃ (d : ℕ) (P' : MvPolynomial (Option s) ℚ), ∀ (A : Type) [CommRing A] [Algebra ℚ A] (t : A) (y : s → A), aeval (tuR t y) P' = t ^ d * aeval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun A _ _ t y => by simp⟩
  | add P1 P2 h1 h2 =>
    obtain ⟨d1, P1', h1⟩ := h1; obtain ⟨d2, P2', h2⟩ := h2
    refine ⟨d1 + d2, X none ^ d2 * P1' + X none ^ d1 * P2', fun A _ _ t y => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, h1, h2, show tuR t y none = t from rfl]; ring
  | mul_X P i h =>
    obtain ⟨d, P', h⟩ := h
    refine ⟨d + 1, P' * (X (some i) - C (1 / 2)), fun A _ _ t y => ?_⟩
    simp only [map_sub, map_mul, aeval_X, aeval_C, h, show tuR t y (some i) = algebraMap ℚ A (1 / 2) + t * y i from rfl]; ring

/-- 2t² + Σ (u_i - 1/2)² - t -/
noncomputable def c0 (s : Type) [Fintype s] : MvPolynomial (Option s) ℚ := C 2 * X none ^ 2 + ∑ i : s, (X (some i) - C (1 / 2)) ^ 2 - X none

theorem c0_val (t : A) (y : s → A) : aeval (tuR t y) (c0 s) = t * (t * (2 + ∑ i, y i ^ 2) - 1) := by
  have e : ∀ i, aeval (tuR t y) ((X (some i) - C (1 / 2)) ^ 2 : MvPolynomial (Option s) ℚ) = t ^ 2 * y i ^ 2 := fun i => by
    simp only [map_sub, map_pow, aeval_X, aeval_C, show tuR t y (some i) = algebraMap ℚ A (1 / 2) + t * y i from rfl]; ring
  simp only [c0, map_sub, map_add, map_mul, map_sum, e, map_pow, aeval_X, map_ofNat, show tuR t y none = t from rfl]
  rw [← Finset.mul_sum]; ring

/-- the inverse of 2 + |y|² -/
noncomputable def tinv (y : s → A) : A := Ring.inverse (2 + ∑ i, y i ^ 2)

theorem den_unit (H : RealPointed A Ω) (y : s → A) : IsUnit (2 + ∑ i, y i ^ 2) := H.unit _ fun p _ => by
  simp only [map_add, map_sum, map_pow, map_ofNat]
  exact (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)).ne'

theorem tinv_mul (H : RealPointed A Ω) (y : s → A) : tinv y * (2 + ∑ i, y i ^ 2) = 1 := Ring.inverse_mul_cancel _ (den_unit H y)

theorem tinv_uniq (H : RealPointed A Ω) {y : s → A} {t : A} (h : t * (2 + ∑ i, y i ^ 2) = 1) : t = tinv y := (den_unit H y).mul_right_cancel (h.trans (tinv_mul H y).symm)

theorem tinv_map (H : RealPointed A Ω) {B : Type} [CommRing B] [Algebra ℚ B] {Ω' : Set (B →+* ℝ)} (H' : RealPointed B Ω') (g : A →+* B) (y : s → A) : g (tinv y) = tinv fun i => g (y i) :=
  tinv_uniq H' (by have := congrArg g (tinv_mul H y); simpa only [map_mul, map_add, map_sum, map_pow, map_ofNat, map_one] using this)

omit [Fintype s] in
theorem tuR_map {B : Type} [CommRing B] [Algebra ℚ B] (g : A →+* B) (t : A) (y : s → A) (o : Option s) : g (tuR t y o) = tuR (g t) (fun i => g (y i)) o := by
  rcases o with _ | i
  · rfl
  · show g (algebraMap ℚ A (1 / 2) + t * y i) = algebraMap ℚ B (1 / 2) + g t * g (y i)
    rw [map_add, map_mul]; congr 1
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim (g.comp (algebraMap ℚ A)) (algebraMap ℚ B))) (1 / 2)

/-- the real values t = (2 + |y|²)⁻¹ and 1/2 + t y_i are in (0, 1) -/
theorem cube_pt (y : s → ℝ) {t : ℝ} (h1 : t * (2 + ∑ i, y i ^ 2) = 1) : tuR t y ∈ Cu (Option s) := fun o => by
  have h0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have this : 0 < t := pos_of_mul_pos_left (by rw [h1]; exact one_pos) (by linarith : (0 : ℝ) ≤ 2 + ∑ i, y i ^ 2)
  rcases o with _ | i
  · refine ⟨this, ?_⟩
    show t < 1
    nlinarith
  · have hi : y i ^ 2 ≤ ∑ i, y i ^ 2 := Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have a1 : -(2 + ∑ i, y i ^ 2) < 2 * y i := by nlinarith [sq_nonneg (y i + 1)]
    have a2 : 2 * y i < 2 + ∑ i, y i ^ 2 := by nlinarith [sq_nonneg (y i - 1)]
    have b1 := mul_lt_mul_of_pos_left a1 this
    have b2 := mul_lt_mul_of_pos_left a2 this
    have e : tuR t y (some i) = 1 / 2 + t * y i := by show algebraMap ℚ ℝ (1 / 2) + _ = _; simp
    rw [e]
    constructor <;> nlinarith

theorem half_eq : 2 * algebraMap ℚ A (1 / 2) = 1 := by
  have : (2 : A) = algebraMap ℚ A 2 := by rw [map_ofNat]
  rw [this, ← map_mul]; norm_num

/-- the common zeros of the polynomials g_k over all rings with points -/
def Zers {ρ : Type} (g : ρ → MvPolynomial s ℚ) : Fam s := fun _ _ _ _ y => ∀ k, aeval y (g k) = 0

/-- **(R1)** THE FORMULAS y ↦ x(y) ARE A BIJECTION FROM THE ZEROS TO THE SOLUTIONS, for all rings with points, compatible with their maps -/
theorem r1 {ρ : Type} [Fintype ρ] (g : ρ → MvPolynomial s ℚ) : ∃ (S : Sys) (Y : In S → MvPolynomial (Option s) ℚ) (e : Option s → In S) (F : NatBij (Zers g) (Sols (big S))),
    (big S).Ok ∧ (∀ v, (big S).Sl v → (big S).Nr v) ∧ (∀ o, Y (e o) = X o) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (y : {y : s → A // Zers g A Ω y}) (j : In S), ((F.toFun A Ω H y).1 j) = aeval (tuR (tinv y.1) y.1) (Y j) := by
  classical
  choose dg hm hhm using homR (s := s)
  let Cs : List (MvPolynomial (Option s) ℚ) := c0 s :: Finset.univ.toList.map fun k => hm (g k)
  obtain ⟨n, L, Q, P, e, g01, co, cu, fw, bw⟩ := systemR Cs
  let S : Sys := ⟨n, L.map fun r => (r.1, r.2.1, r.2.2.1, (r.2.2.2 : ℤ)), Q.map fun r => (r.1, r.1, r.2)⟩
  have hL : ∀ (A : Type) [CommRing A] (x : Fin n → A), (∀ r ∈ S.lin, x r.1 + x r.2.1 = x r.2.2.1 + (r.2.2.2 : A)) ↔ Lin x L := fun A _ x => by
    constructor
    · intro h r hr; have := h _ (List.mem_map.2 ⟨r, hr, rfl⟩); simpa using this
    · rintro h _ hr; obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; have := h r hr'; simpa using this
  have hQ : ∀ (A : Type) [CommRing A] (x : Fin n → A), (∀ r ∈ S.sq, 2 * (x r.2.2 + 3) = (x r.1 + 2) ^ 2) ↔ Sqr x Q := fun A _ x => by
    constructor
    · intro h r hr; exact h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
    · rintro h _ hr; obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact h r hr'
  let Y : In S → MvPolynomial (Option s) ℚ := extR S (B := MvPolynomial (Option s) ℚ) P
  have Yv : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (w : Option s → A) j, aeval w (Y j) = extR S (fun i => aeval w (P i)) j := fun {A} _ _ w j => extR_map (S := S) (aeval w : MvPolynomial (Option s) ℚ →ₐ[ℚ] A).toRingHom P j
  have all : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (w : Option s → A), (∀ c ∈ Cs, aeval w c = 0) ↔ aeval w (c0 s) = 0 ∧ ∀ k, aeval w (hm (g k)) = 0 := fun w => by
    simp only [Cs, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h _ (.inl rfl), fun k => h _ (.inr ⟨k, rfl⟩)⟩
    · rintro ⟨h, h'⟩ c (rfl | ⟨k, rfl⟩); exacts [h, h' k]
  -- the values at the names are a solution
  have ok1 : ∀ {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)} (H : RealPointed A Ω) {y : s → A}, (∀ k, aeval y (g k) = 0) → SolR Ω (big S) fun j => aeval (tuR (tinv y) y) (Y j) := fun {A} _ _ {Ω} H {y} hy => by
    obtain ⟨a, b⟩ := fw A (tuR (tinv y) y) ((all _).2 ⟨by rw [c0_val, tinv_mul H, sub_self, mul_zero], fun k => by rw [hhm, hy k, mul_zero]⟩)
    obtain ⟨a', b'⟩ := (big_eqs (S := S) fun i => aeval (tuR (tinv y) y) (P i)).2 ⟨(hL A _).2 a, (hQ A _).2 b⟩
    simp only [Yv]
    refine ⟨a', b', fun p hp j => ?_⟩
    have pw : ∀ q : MvPolynomial (Option s) ℚ, p (aeval (tuR (tinv y) y) q) = aeval (tuR (p (tinv y)) fun i => p (y i)) q := fun q => by
      rw [hom_aeval]; congr 2; exact funext fun o => tuR_map p _ _ o
    have cb : tuR (p (tinv y)) (fun i => p (y i)) ∈ Cu (Option s) := cube_pt _ (by have := congrArg p (tinv_mul H y); simpa only [map_mul, map_add, map_sum, map_pow, map_ofNat, map_one] using this)
    rw [extR_map p]
    simp only [pw]
    refine (extR_bd (S := S) (fun i => (cu _ cb).1 i) (fun r hr => ?_) ((hQ ℝ fun i => aeval (tuR (p (tinv y)) fun i => p (y i)) (P i)).2 fun r hr => ?_)).1 j
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact (cu _ cb).2 r hr'
    · have := congrArg p (b r hr); simpa only [map_mul, map_add, map_pow, map_ofNat, pw] using this
  -- each solution has these values
  have ok2 : ∀ {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)} (H : RealPointed A Ω) {z : In S → A}, SolR Ω (big S) z →
      (∀ k, aeval (fun i => (z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (z (.inl (e none)))) (g k) = 0) ∧
        ∀ j, z j = aeval (tuR (tinv fun i => (z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (z (.inl (e none)))) fun i => (z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (z (.inl (e none)))) (Y j) := fun {A} _ _ {Ω} H {z} hz => by
    have e1 := ext_ofR hz.ln
    have k := (big_eqs (S := S) fun i => z (.inl i)).1 ⟨by rw [← e1]; exact hz.ln, by rw [← e1]; exact hz.sq⟩
    obtain ⟨a, b⟩ := bw A _ ((hL A fun i => z (.inl i)).1 k.1) ((hQ A fun i => z (.inl i)).1 k.2)
    have ut : IsUnit (z (.inl (e none))) := H.unit _ fun p hp => (hz.bd p hp _).1.ne'
    set y : s → A := fun i => (z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (z (.inl (e none))) with hy
    have w : (fun o => z (.inl (e o))) = tuR (z (.inl (e none))) y := by
      funext o; rcases o with _ | i
      · rfl
      · show _ = algebraMap ℚ A (1 / 2) + z (.inl (e none)) * ((z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (z (.inl (e none))))
        linear_combination -(z (.inl (e (some i))) - algebraMap ℚ A (1 / 2)) * Ring.mul_inverse_cancel _ ut
    rw [w] at a b
    obtain ⟨h1, h2⟩ := (all _).1 a
    rw [c0_val] at h1
    have t1 := tinv_uniq H (sub_eq_zero.1 (ut.mul_right_eq_zero.1 h1))
    refine ⟨fun k => (ut.pow (dg (g k))).mul_right_eq_zero.1 ((hhm (g k) A _ y).symm.trans (h2 k)), fun j => ?_⟩
    rw [← t1, Yv, ← funext b, e1]
    rcases j with i | j
    · rfl
    · show _ = extR S (fun i => z (.inl i)) (.inr j); rfl
  let F : NatBij (Zers g) (Sols (big S)) :=
    { toFun := fun A _ _ Ω H =>
        { toFun := fun y => ⟨_, ok1 H y.2⟩
          invFun := fun z => ⟨_, (ok2 H z.2).1⟩
          left_inv := fun y => Subtype.ext (funext fun i => by
            have c1 : ∀ o, aeval (tuR (tinv y.1) y.1) (Y (.inl (e o))) = tuR (tinv y.1) y.1 o := fun o => by
              show aeval _ (P (e o)) = _; rw [co, aeval_X]
            show (aeval (tuR (tinv y.1) y.1) (Y (.inl (e (some i)))) - algebraMap ℚ A (1 / 2)) * Ring.inverse (aeval (tuR (tinv y.1) y.1) (Y (.inl (e none)))) = y.1 i
            rw [c1, c1]
            show (algebraMap ℚ A (1 / 2) + tinv y.1 * y.1 i - algebraMap ℚ A (1 / 2)) * Ring.inverse (tinv y.1) = y.1 i
            linear_combination y.1 i * Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ (tinv_mul H y.1)))
          right_inv := fun z => Subtype.ext (funext fun j => ((ok2 H z.2).2 j).symm) }
      nat := fun A _ _ Ω H B _ _ Ω' H' f hf y hy => funext fun j => by
        show aeval (tuR (tinv fun i => f (y.1 i)) fun i => f (y.1 i)) (Y j) = f (aeval (tuR (tinv y.1) y.1) (Y j))
        rw [hom_aeval, ← tinv_map H H' f]; congr 2; exact funext fun o => (tuR_map f _ _ o).symm }
  refine ⟨S, Y, fun o => .inl (e o), F, bigR_ok fun r hr => ?_, fun v hv => ?_, co, fun A _ _ Ω H y j => rfl⟩
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    rcases g01 r hr' with q | q
    · left; show ((r.2.2.2 : ℕ) : ℤ) = 0; rw [q]; rfl
    · right; show ((r.2.2.2 : ℕ) : ℤ) = 1; rw [q]; rfl
  · have H : RealPointed ℝ {RingHom.id ℝ} := ⟨⟨_, rfl⟩, fun r hr => isUnit_iff_ne_zero.2 (hr _ rfl)⟩
    have hz : SolR {RingHom.id ℝ} (big S) v := ⟨hv.ln, fun r => by have := hv.sq r; linarith, fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact hv.bd⟩
    obtain ⟨a, b⟩ := ok2 H hz
    have cb := cube_pt _ (tinv_mul H fun i => (v (.inl (e (some i))) - algebraMap ℚ ℝ (1 / 2)) * Ring.inverse (v (.inl (e none))))
    have e1 := ext_ofR hv.ln
    have k := (big_eqs (S := S) fun i => v (.inl i)).1 ⟨by rw [← e1]; exact hv.ln, by rw [← e1]; exact hz.sq⟩
    have := (extR_bd (S := S) (v := fun i => v (.inl i)) (fun i => hv.bd _) (fun r hr => ?_) k.2).2
    · rwa [← e1] at this
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
      show |v (.inl r.1) - 2 / 3| < 1 / 1000
      rw [b (.inl r.1)]; exact (cu _ cb).2 r hr'

end formulas

end PT4.PrintedJ
