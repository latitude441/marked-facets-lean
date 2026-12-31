/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SolutionSystems
public import Library.FacetsJointCompact.Exact
public import Library.TwoFacetsJoint.FullTurn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Examples 8.2, 8.3 and 8.4, with the two examples of the introduction, (1.1) and (1.2).

THE CIRCLE (`circle_basic`). The unit circle is the set of the points (u, w) of ℝ² with u² + w² - 1 = 0. This is one polynomial equation with rational coefficients and no inequality, so the circle is a basic set. It is closed and bounded, so it is compact, and it contains (1, 0).

EXAMPLE 8.2. A point x of ℝ⁴ is the vector (1, x). `turn_forms`: ℓ₀ = t is 0 on T₀ and 1 on T₁, and ℓ₁ = 1 - t is 1 on T₀ and 0 on T₁. The four vectors of each tetrahedron are linearly independent, so every subset of the vertices is a face and the two are a system (`turn_system`). ℓ₀ = ℓ₁ = 0 means that the first and the last coordinate are 0 (`turn_directions`). `turn_matrix`: σ = ℓ₀ + ℓ₁ = 1 at all vertices, so the three edge vectors at 0 are e₁, e₂, e₃ for T₀ and e₁, u e₂ + w e₃, -w e₂ + u e₃ for T₁. This gives M(u, w).
`loop_not`. Let Z be a homotopy in GL₃(ℝ) from a constant to M(u, w) on the circle. The process of Gram and Schmidt makes a homotopy in SO(3), and it does not change M(u, w). The library proves that the full turn is not homotopic to a constant in SO(3): a homotopy could be lifted to unit quaternions, and the lift of the turn changes its sign after one round.
`circle_not_realized`: Theorem F for the compact circle. `half_realized`: on the half circle u > 0 the matrices M(1 - t + tu, tw) have the determinant (1 - t + tu)² + (tw)² > 0; this is a semialgebraic homotopy from 1 to M(u, w), and Theorem F applies. `half_contraction`: (u, sw) has u > 0, so the length is positive and the map is continuous; at s = 1 it is the identity because |(u, w)| = 1, at s = 0 it is (1, 0).

EXAMPLE 8.3. M(a, b)M(c, d) = M(ac - bd, ad + bc), so M(u_k, w_k) = M(u, w)^k. u_k and w_k are polynomials in u, w with integer coefficients, so the family is regular.
`join_spec`. Let n = cos s e₁ + sin s e₂, and let R_s be the rotation about n with the cosine u_m and the sine w_m. Its matrix is u_m·1 + w_m [n]× + (1 - u_m) n nᵀ. For s = 0 it is M(u_m, w_m) = M^m, and for s = π it is M(u_m, -w_m) = M^(-m). So M^m R_s is a homotopy in SO(3) from 1 (s = π) to M^(2m) (s = 0).
`loop_iff`. If k = 2m, this is the homotopy. Let k = 2m + 1 and let Z be a homotopy from a constant to M^k. With the homotopy J from 1 to M^(2m) the product J⁻¹Z is a homotopy from a constant to M, against `loop_not`.
`turns_realized_iff`: Theorem F on the compact circle.
k = 2: (-u - iw)² = (u + iw)², so (u, w) and (-u, -w) give the same tetrahedra. `two_turns_classes`: let P realize the family, with θ and Θ'. Take realizations w, w' whose points are (1, 0) and (-1, 0). Their classes are different. In both the vectors of the marked facets go by one linear bijection to positive multiples of the same vectors, so the joint classes are equal. `class_joint`: two realizations in one class differ by one linear bijection and positive factors at all vertices, so also at the marked ones.

EXAMPLE 8.4. `three_values`: ⟨u, q_v⟩² ≤ 3 is the inequality of Cauchy and Schwarz (|q_v|² = 3), and the values follow by insertion with |u| = 1. So the three forms have the signs of a system (`three_forms`, `three_system`).
`pair_realized` and `pair_frame_null`. For each pair the library gives a semialgebraic homotopy of the frame map to one constant; so the pair is realized, and by Theorem F each frame map of the pair is homotopic to one constant.
`three_not_realized`. Suppose that the family is realized. Then the joint frame map is homotopic to one constant. The directions from p to c₁ and to c₂, seen in the frame of F₀, give a homotopy in ℝ³ without 0 from a constant to a map that is homotopic to the identity of the sphere u. This is impossible by `sphere_id_not`. The proof in the library compares each homotopy with the three forms.
`three_means`, `three_directions`: Σ q_v = 0, so the means of the vertices are (0, 4), (0, 0) and (u, 1). For p between c₀ and c₁ the vector c₁ - p is a negative multiple of c₀ - p. The first three coordinates of c₂ - p are u ≠ 0, so c₂ - p is not a multiple of c₀ - p.
`equator_realized`. On the circle u = (y₀, y₁, 0) the joint frame map is the restriction of the joint frame map on the sphere (`equator_restrict`), and the circle is in the half sphere u₃ ≥ 0, which is contractible (`half_sphere_contractible`: H(t, u) = (tu₁, tu₂, √(1 - t²(u₁² + u₂²)))). So the restriction is homotopic to one constant, and Theorem G (a) applies.

Notes on the statements. (1) The paper writes the vector of a point x as (x, 1); here it is (1, x). The two forms differ by an exchange of coordinates.
(2) The numbers of the facets begin with 0, as in the examples of the paper.
(3) `the family is realized` is Definition 1.5 (`IsRealized`). The families over the circle, the half circle and the sphere are regular families on basic sets (`turn_family`, `three_family`, `equator_family`).
(4) That the loop M(u, w) generates the fundamental group of SO(3), which has two elements, and that each map from the sphere to SO(3) is homotopic to a constant, are theorems of the file RotationLoops. In this file the loop is not homotopic to a constant in GL₃(ℝ).
(5) The printed reason for the pairs of Example 8.4 uses π₂(SO(3)) = 0; here the homotopies are given by formulas in the library. The printed reason for the three tetrahedra together uses a bundle over a contractible space; here the homotopy is used directly.
(6) `The joint class does not determine the class` is `two_turns_classes`: it holds for each polytope that realizes the family for k = 2, and such a polytope exists by `turns_realized_iff`.
No cited theorem.

=== STATEMENTS
* circle_basic : Section 1.3 has the circle as an example of a basic set. Lean: `IsBasic circle`, where `circle` is the set of the points y of ℝ² with y₀² + y₁² = 1. No difference in content.
* turn_forms, turn_directions, turn_matrix, turn_system, turn_frame, loop_not, circle_not_realized, half_basic, half_contraction, half_realized : Example 8.2.
  Reader verdict: SAME; STRONGER for turn_forms and turn_matrix, which hold for all real u, w
* re_two, M_pow, join_spec, R_axis, R_trace, loop_iff, turns_realized_iff, two_turns_same, two_turns_classes, class_joint : Example 8.3.
  Reader verdict: SAME or STRONGER; R_axis and R_trace are each WEAKER than the printed words on R_s: together they give the axis and the cosine, and the sign of the sine is only in the definition of R
* three_values, three_forms, three_system, pair_realized, pair_frame_null, three_not_realized, three_means, three_directions, sphere_id_not, equator_realized, equator_restrict, equator_null, half_sphere_contractible : Example 8.4.
  Reader verdict: SAME; STRONGER for three_means, sphere_id_not and equator_restrict

Reader, against the printed text: `circle_basic`, `re_two`, `M_pow`, `join_spec`, `loop_iff`, `turns_realized_iff`, `two_turns_same`, `two_turns_classes`, `class_joint` SAME. `R_axis` WEAKER: only the axis. `R_rotation_s` has the rest. `R_trace` WEAKER: only the cosine. `R_rotation_s` has the rest.
-/

/-! # Examples 8.2, 8.3 and 8.4 -/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Examples

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## Notation -/

/-- The vector `(1, x)` of a point `x` of `ℝ⁴`. -/
def hom (x : Fin 4 → ℝ) : Fin 5 → ℝ := vecCons 1 x

/-- The circle `u² + w² = 1`. -/
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}
/-- The open half circle `u > 0`. -/
def halfCircle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ 0 < y 0}
/-- The unit sphere of `ℝ³`. -/
def sphere : Set (Fin 3 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1}

/-- All sets of vertices of a tetrahedron are faces. -/
def allFaces {J : Type} : ∀ _ : J, Set (Set (Fin 4)) := fun _ => Set.univ

/-- The tetrahedron `T₀ = conv(0, e₁, e₂, e₃) × {0}`. -/
def T0 : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
/-- The tetrahedron `T₁(u, w) = conv(0, e₁, u e₂ + w e₃, -w e₂ + u e₃) × {1}`. -/
def T1 (u w : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 1], ![1, 0, 0, 1], ![0, u, w, 1], ![0, -w, u, 1]]
/-- The pair `T₀, T₁(u, w)` as two lists of vectors of `ℝ⁵`. -/
def turnPair (u w : ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun j v => hom ((![T0, T1 u w] : Fin 2 → Fin 4 → Fin 4 → ℝ) j v)
/-- The forms `ℓ₀ = t` and `ℓ₁ = 1 - t`. -/
def turnForms : Fin 2 → Fin 5 → ℝ := ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, -1]]
/-- The matrix `M(u, w)`. -/
def M (u w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u, -w; 0, w, u]

/-- `u_k`, the real part of `(u + i w)^k`. -/
noncomputable def re (k : ℕ) (y : Fin 2 → ℝ) : ℝ := (((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ k).re
/-- `w_k`, the imaginary part of `(u + i w)^k`. -/
noncomputable def im (k : ℕ) (y : Fin 2 → ℝ) : ℝ := (((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ k).im

/-! ## Two tetrahedra: the forms and the frame matrix -/

/-- **Example 8.2, the forms.** -/
theorem turn_forms (u w : ℝ) : ArePositionForms (turnPair u w) turnForms := by
  constructor
  · intro j v; fin_cases j <;> fin_cases v <;> simp [turnForms, turnPair, hom, T0, T1, dotProduct, Fin.sum_univ_five]
  · intro i j h v; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (fin_cases v <;> simp [turnForms, turnPair, hom, T0, T1, dotProduct, Fin.sum_univ_five])

/-- The space `ℓ₀ = ℓ₁ = 0` is the space of the directions of `ℝ³`: the first and the last coordinate are `0`. -/
theorem turn_directions (x : Fin 5 → ℝ) : (turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0) ↔ x 0 = 0 ∧ x 4 = 0 := by
  simp only [turnForms, dotProduct, Fin.sum_univ_five]
  constructor <;> rintro ⟨h1, h2⟩ <;> simp at h1 h2 ⊢ <;> constructor <;> linarith

theorem corner_tet : IsCorner (Set.univ : Set (Set (Fin 4))) 0 1 2 3 := corner_iff.2 ⟨_, _, PT4.Jl.cor_cot⟩

/-- **Example 8.2, the frame matrix.** For the corners `(0; 1, 2, 3)` the three edge vectors of the second tetrahedron are those of the first one times `M(u, w)`. -/
theorem turn_matrix (u w : ℝ) (j : Fin 3) :
    cornerFrame (∑ i, turnForms i) (turnPair u w 1) 0 1 2 3 j = ∑ i, M u w i j • cornerFrame (∑ i, turnForms i) (turnPair u w 0) 0 1 2 3 i := by
  funext a
  fin_cases j <;> fin_cases a <;> simp [cornerFrame, scale, turnForms, turnPair, hom, T0, T1, M, Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, Fin.sum_univ_five]

theorem fac_T0 : IsThreePolytope Set.univ fun v => hom (T0 v) := by
  refine threePolytope_iff.2 (PT4.Jl.fac3_li (Fintype.linearIndependent_iff.2 fun c q => ?_))
  have e : ∀ a, ∑ i, c i * hom (T0 i) a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun q a
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [Fin.sum_univ_four, hom, T0] at e0 e1 e2 e3
  intro i; fin_cases i
  · show c 0 = 0; linarith
  exacts [e1, e2, e3]

theorem fac_T1 {u w : ℝ} (h : u ^ 2 + w ^ 2 = 1) : IsThreePolytope Set.univ fun v => hom (T1 u w v) := by
  refine threePolytope_iff.2 (PT4.Jl.fac3_li (Fintype.linearIndependent_iff.2 fun c q => ?_))
  have e : ∀ a, ∑ i, c i * hom (T1 u w i) a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun q a
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [Fin.sum_univ_four, hom, T1] at e0 e1 e2 e3
  have c2 : c 2 = 0 := by linear_combination u * e2 + w * e3 - c 2 * h
  have c3 : c 3 = 0 := by linear_combination u * e3 - w * e2 - c 3 * h
  intro i; fin_cases i
  · show c 0 = 0; rw [e1, c2, c3] at e0; linarith
  exacts [e1, c2, c3]

/-- At each point of the circle the two tetrahedra are a system of two facets. -/
theorem turn_system {u w : ℝ} (h : u ^ 2 + w ^ 2 = 1) : IsSystem allFaces (turnPair u w) :=
  ⟨fun j => by fin_cases j; exacts [fac_T0, fac_T1 h], _, turn_forms u w⟩

/-! ## The powers -/

theorem re_zero (y : Fin 2 → ℝ) : re 0 y = 1 := by simp [re]
theorem im_zero (y : Fin 2 → ℝ) : im 0 y = 0 := by simp [im]
theorem re_succ (k : ℕ) (y : Fin 2 → ℝ) : re (k + 1) y = re k y * y 0 - im k y * y 1 := by simp [re, im, pow_succ, Complex.mul_re]
theorem im_succ (k : ℕ) (y : Fin 2 → ℝ) : im (k + 1) y = re k y * y 1 + im k y * y 0 := by simp [re, im, pow_succ, Complex.mul_im]
theorem re_one (y : Fin 2 → ℝ) : re 1 y = y 0 := by simp [re]
theorem im_one (y : Fin 2 → ℝ) : im 1 y = y 1 := by simp [im]
/-- `(u₂, w₂) = (u² - w², 2 u w)`. -/
theorem re_two (y : Fin 2 → ℝ) : re 2 y = y 0 ^ 2 - y 1 ^ 2 ∧ im 2 y = 2 * y 0 * y 1 := by
  have a := re_succ 1 y; have b := im_succ 1 y
  rw [re_one, im_one] at a b
  exact ⟨by rw [a]; ring, by rw [b]; ring⟩

theorem pow_circle {y : Fin 2 → ℝ} (h : y ∈ circle) : ∀ k, re k y ^ 2 + im k y ^ 2 = 1
  | 0 => by rw [re_zero, im_zero]; norm_num
  | k + 1 => by
    have h : y 0 ^ 2 + y 1 ^ 2 = 1 := h
    have := pow_circle h k
    rw [re_succ, im_succ]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * this + h

theorem M_mul (a b c d : ℝ) : M a b * M c d = M (a * c - b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem M_one : M 1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]

/-- **Example 8.3, the frame matrix**: `M(u_k, w_k) = M(u, w)^k`. -/
theorem M_pow (y : Fin 2 → ℝ) : ∀ k, M (re k y) (im k y) = M (y 0) (y 1) ^ k
  | 0 => by rw [re_zero, im_zero, M_one, pow_zero]
  | k + 1 => by rw [pow_succ, ← M_pow y k, M_mul, re_succ, im_succ]

theorem M_add (y : Fin 2 → ℝ) (m n : ℕ) : M (re m y) (im m y) * M (re n y) (im n y) = M (re (m + n) y) (im (m + n) y) := by
  rw [M_pow, M_pow, M_pow, pow_add]

theorem M_det (u w : ℝ) : (M u w).det = u ^ 2 + w ^ 2 := by simp [M, det_fin_three]; ring

/-! ## The families -/

theorem reg_const {ν : Type} {S : Set (ν → ℝ)} (q : ℚ) : IsRegularOn S fun _ => (q : ℝ) := ⟨MvPolynomial.C q, 1, fun y => by simp [MvPolynomial.aeval_C]⟩
theorem reg_coord {ν : Type} {S : Set (ν → ℝ)} (i : ν) : IsRegularOn S fun y => y.1 i := ⟨MvPolynomial.X i, 1, fun y => by simp⟩

/-- `u_k` and `w_k` are polynomials in `u`, `w` with rational coefficients -/
theorem pow_poly : ∀ k, ∃ p q : MvPolynomial (Fin 2) ℚ, ∀ y : Fin 2 → ℝ, re k y = MvPolynomial.aeval y p ∧ im k y = MvPolynomial.aeval y q
  | 0 => ⟨1, 0, fun y => by simp [re_zero, im_zero]⟩
  | k + 1 => by
    obtain ⟨p, q, h⟩ := pow_poly k
    exact ⟨p * .X 0 - q * .X 1, p * .X 1 + q * .X 0, fun y => by simp [re_succ, im_succ, h y]⟩

theorem reg_pow {S : Set (Fin 2 → ℝ)} (k : ℕ) : IsRegularOn S (fun y => re k y.1) ∧ IsRegularOn S (fun y => im k y.1) ∧ IsRegularOn S fun y => -im k y.1 := by
  obtain ⟨p, q, h⟩ := pow_poly k
  exact ⟨⟨p, 1, fun y => by simp [h]⟩, ⟨q, 1, fun y => by simp [h]⟩, ⟨-q, 1, fun y => by simp [h]⟩⟩

/-- The family of Example 8.3 over a set `S` of points of the circle is a regular family of systems. For `k = 1` it is the family of Example 8.2. -/
theorem turn_family {S : Set (Fin 2 → ℝ)} (hS : S ⊆ circle) (k : ℕ) : IsRegularFamily (S := S) allFaces fun y => turnPair (re k y.1) (im k y.1) := by
  refine ⟨fun j v a => ?_, fun y => turn_system (pow_circle (hS y.2) k)⟩
  obtain ⟨u, w, nw⟩ := reg_pow (S := S) k
  have x0 : IsRegularOn S fun _ => (0 : ℝ) := by simpa using reg_const (S := S) 0
  have x1 : IsRegularOn S fun _ => (1 : ℝ) := by simpa using reg_const (S := S) 1
  fin_cases j <;> fin_cases v <;> fin_cases a
  exacts [x1, x0, x0, x0, x0, x1, x1, x0, x0, x0, x1, x0, x1, x0, x0, x1, x0, x0, x1, x0,
    x1, x0, x0, x0, x1, x1, x1, x0, x0, x1, x1, x0, u, w, x1, x1, x0, nw, u, x1]

/-- The frame map of the family is `M(u_k, w_k)`, for the forms `t`, `1 - t`. -/
theorem turn_frame {S : Set (Fin 2 → ℝ)} {C : Set (S → ℝ)} (hC : ∀ q : ℚ, (fun _ => (q : ℝ)) ∈ C) (k : ℕ) : IsPairFrameMap C allFaces (fun y : S => turnPair (re k y.1) (im k y.1)) fun y => M (re k y.1) (im k y.1) := by
  refine ⟨fun j _ => turnForms j, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, ⟨fun j i => ?_, fun y => turn_forms _ _, fun _ => corner_tet⟩, fun y j => turn_matrix _ _ j⟩
  have x0 := hC 0; have x1 := hC 1; have xm := hC (-1)
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg] at x0 x1 xm
  fin_cases j <;> fin_cases i
  exacts [x0, x0, x0, x0, x1, x1, x0, x0, x0, xm]

theorem circle_eq : circle = PT4.Ari.Basic PT4.Jf.Eci ∅ := Set.ext fun y => by
  constructor
  · intro h; have h : y 0 ^ 2 + y 1 ^ 2 = 1 := h; exact PT4.Jf.ci_mem (by linarith)
  · intro h; have := PT4.Jf.mem_ci h; show y 0 ^ 2 + y 1 ^ 2 = 1; linarith

theorem half_eq : halfCircle = PT4.Ari.Basic PT4.Jf.Eci PT4.Jf.Hci := Set.ext fun y => by
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨(PT4.Jf.ci_mem (by linarith)).1, fun p hp => by rw [Finset.mem_singleton.1 hp]; simpa [PT4.Ari.ev] using h0⟩
  · intro h; have := PT4.Jf.mem_ci h; exact ⟨by linarith, PT4.Jf.mem_hc h⟩

/-- The circle is a basic set. -/
theorem circle_basic : IsBasic circle := ⟨_, _, circle_eq⟩
/-- The half circle `u > 0` is a basic set. -/
theorem half_basic : IsBasic halfCircle := ⟨_, _, half_eq⟩
theorem circle_compact : IsCompact circle := circle_eq ▸ PT4.JqE.ci_compact
theorem circle_ne : circle.Nonempty := ⟨![1, 0], by simp [circle]⟩
theorem half_ne : halfCircle.Nonempty := ⟨![1, 0], by simp [halfCircle]⟩

/-! ## The loops in `GL₃(ℝ)` and in `SO(3)` -/

/-- the loop `M(u, w)` on the circle is not homotopic to a constant in `GL₃(ℝ)` -/
theorem loop_not : ¬ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × circle)) fun y => M (y.1 0) (y.1 1) := by
  rintro ⟨K, Z, Zc, Zd, Z0, Z1⟩
  let y0 : circle := ⟨![1, 0], by simp [circle]⟩
  have jm : ∀ x : PT4.Jo.Ci, ![x.1.1, x.1.2] ∈ circle := fun x => by have := x.2; show x.1.1 ^ 2 + x.1.2 ^ 2 = 1; linarith
  let j : C(PT4.Jo.Ci, circle) := ⟨fun x => ⟨![x.1.1, x.1.2], jm x⟩,
    Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val]) _⟩
  have e := PT4.Jf.c_rg (PT4.Jl.cont_cls _) Zc Zd
  refine PT4.Jo.circle_not ⟨⟨PT4.Jf.Rg (Z (0, y0)), PT4.Jo.gs_mem (PT4.Jf.cr_q (Zd _))⟩, ContinuousMap.Homotopic.symm ⟨⟨⟨fun x => ⟨PT4.Jf.Rg (Z (x.1, j x.2)), PT4.Jo.gs_mem (PT4.Jf.cr_q (Zd _))⟩,
    PT4.Jl.ent_cont fun i k => (e i k).comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩, fun x => Subtype.ext (congrArg PT4.Jf.Rg ((Z0 _).trans (Z0 _).symm)), fun x => Subtype.ext ?_⟩⟩⟩
  show PT4.Jf.Rg (Z (1, j x)) = PT4.Jo.Rx x.1.1 x.1.2
  rw [Z1]
  have := PT4.Jf.rg_rot one_pos x.2
  rw [one_smul] at this; exact this

/-- the rotation `R_s(u, w)` about the unit vector `cos s e₁ + sin s e₂` with the cosine `a` and the sine `b`; here `c = cos s` and `z = sin s` -/
def R (c z a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a + (1 - a) * c ^ 2, (1 - a) * c * z, b * z; (1 - a) * c * z, a + (1 - a) * z ^ 2, -(b * c); -(b * z), b * c, a]

theorem R_mem {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) (h' : a ^ 2 + b ^ 2 = 1) : R c z a b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hz : z ^ 2 = 1 - c ^ 2 := by linarith
  have hb : b ^ 2 = 1 - a ^ 2 := by linarith
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp only [hz, hb, show z ^ 3 = z * z ^ 2 by ring, show z ^ 4 = z ^ 2 * z ^ 2 by ring] <;> ring
  · simp [R, det_fin_three]; ring_nf; simp only [hz, hb, show z ^ 3 = z * z ^ 2 by ring, show z ^ 4 = z ^ 2 * z ^ 2 by ring, show b ^ 3 = b * b ^ 2 by ring]; ring

/-- the rotation fixes its axis -/
theorem R_axis {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) : R c z a b *ᵥ ![c, z, 0] = ![c, z, 0] := by
  funext i; fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination (1 - a) * c * h
  · linear_combination (1 - a) * z * h
  · ring

/-- the trace is `1 + 2 a`, so `a` is the cosine of the angle -/
theorem R_trace {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) : (R c z a b).trace = 1 + 2 * a := by
  simp [R, Matrix.trace, Fin.sum_univ_three]; linear_combination (1 - a) * h

theorem R_zero (a b : ℝ) : R 1 0 a b = M a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [R, M]
theorem R_pi (a b : ℝ) : R (-1) 0 a b = M a (-b) := by ext i j; fin_cases i <;> fin_cases j <;> simp [R, M]

/-- the inverse of `M(u, w)` -/
theorem M_inv {u w : ℝ} (h : u ^ 2 + w ^ 2 = 1) : M u w * M u (-w) = 1 ∧ M u (-w) * M u w = 1 := by
  constructor
  · rw [M_mul, ← M_one]; congr 1 <;> [linear_combination h; ring]
  · rw [M_mul, ← M_one]; congr 1 <;> [linear_combination h; ring]

/-- the maps `M^m R_s`, `0 ≤ s ≤ π`, with `s = π (1 - t)` -/
noncomputable def join (m : ℕ) (x : unitInterval × circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  M (re m x.2.1) (im m x.2.1) * R (Real.cos (Real.pi * (1 - x.1))) (Real.sin (Real.pi * (1 - x.1))) (re m x.2.1) (im m x.2.1)

theorem cont_pow : ∀ k : ℕ, Continuous (re k) ∧ Continuous (im k)
  | 0 => ⟨(funext re_zero : re 0 = _) ▸ continuous_const, (funext im_zero : im 0 = _) ▸ continuous_const⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := cont_pow k
    exact ⟨(funext (re_succ k) : re (k + 1) = _) ▸ (a.mul (continuous_apply 0)).sub (b.mul (continuous_apply 1)),
      (funext (im_succ k) : im (k + 1) = _) ▸ (a.mul (continuous_apply 1)).add (b.mul (continuous_apply 0))⟩

theorem M_cont {X : Type} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) : Continuous fun x => M (a x) (b x) := PT4.Jo.cont_Rx ha hb

theorem R_cont {X : Type} [TopologicalSpace X] {c z a b : X → ℝ} (hc : Continuous c) (hz : Continuous z) (ha : Continuous a) (hb : Continuous b) : Continuous fun x => R (c x) (z x) (a x) (b x) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [R] <;> fun_prop

/-- **Example 8.3, the homotopy.** `R₀ = M^m`, `R_π = M^(-m)`, and the maps `M^m R_s` join `M^(2m)` to the constant `1`. -/
theorem join_spec (m : ℕ) : Continuous (join m) ∧ (∀ x, join m x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧ (∀ y, join m (0, y) = 1) ∧ ∀ y, join m (1, y) = M (re (2 * m) y.1) (im (2 * m) y.1) := by
  have cs : Continuous fun x : unitInterval × circle => Real.pi * (1 - (x.1 : ℝ)) := by fun_prop
  have cy : Continuous fun x : unitInterval × circle => x.2.1 := continuous_subtype_val.comp continuous_snd
  have u := (cont_pow m).1.comp cy
  have w := (cont_pow m).2.comp cy
  refine ⟨(M_cont u w).matrix_mul (R_cont (Real.continuous_cos.comp cs) (Real.continuous_sin.comp cs) u w), fun x => ?_, fun y => ?_, fun y => ?_⟩
  · have h := pow_circle x.2.2 m
    exact mul_mem (PT4.Jo.Rx_mem (by linarith)) (R_mem (Real.cos_sq_add_sin_sq _) h)
  · show M _ _ * R (Real.cos (Real.pi * (1 - ((0 : unitInterval) : ℝ)))) (Real.sin (Real.pi * (1 - ((0 : unitInterval) : ℝ)))) _ _ = 1
    rw [Set.Icc.coe_zero, sub_zero, mul_one, Real.cos_pi, Real.sin_pi, R_pi]; exact (M_inv (pow_circle y.2 m)).1
  · show M _ _ * R (Real.cos (Real.pi * (1 - ((1 : unitInterval) : ℝ)))) (Real.sin (Real.pi * (1 - ((1 : unitInterval) : ℝ)))) _ _ = _
    rw [Set.Icc.coe_one, sub_self, mul_zero, Real.cos_zero, Real.sin_zero, R_zero, M_add, two_mul]

/-- **Example 8.3, the loops.** The loop `M(u_k, w_k)` on the circle is homotopic to a constant in `GL₃(ℝ)` if and only if `k` is even. -/
theorem loop_iff (k : ℕ) : MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × circle)) (fun y => M (re k y.1) (im k y.1)) ↔ Even k := by
  constructor
  · rintro ⟨K, Z, Zc, Zd, Z0, Z1⟩
    by_contra hk
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hk
    obtain ⟨c, mem, j0, j1⟩ := join_spec m
    have o : ∀ x, (join m x)ᵀ * join m x = 1 := fun x => (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (mem x)).1
    refine loop_not ⟨K, fun x => (join m x)ᵀ * Z x, fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
    · exact (c.matrix_transpose.matrix_mul (continuous_matrix Zc)).matrix_elem i j
    · rw [Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (mem x)).2, one_mul]; exact Zd x
    · show (join m (0, y))ᵀ * Z (0, y) = K
      rw [j0, Matrix.transpose_one, Matrix.one_mul, Z0]
    · show (join m (1, y))ᵀ * Z (1, y) = _
      rw [Z1]
      show _ * M (re (2 * m + 1) y.1) (im (2 * m + 1) y.1) = _
      rw [← M_add, re_one, im_one, ← Matrix.mul_assoc, ← j1, o, Matrix.one_mul]
  · intro hk
    obtain ⟨m, rfl⟩ := hk
    obtain ⟨c, mem, j0, j1⟩ := join_spec m
    refine ⟨1, join m, fun i j => c.matrix_elem i j, fun x => ?_, j0, fun y => by rw [j1, two_mul]⟩
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (mem x)).2]; exact one_ne_zero

/-! ## Example 8.2 and Example 8.3: which families are realized -/

/-- **Example 8.3.** The family `T₀, T₁(u_k, w_k)` over the circle is realized if and only if `k` is even. -/
theorem turns_realized_iff (k : ℕ) : IsRealized (S := circle) (fun y => turnPair (re k y.1) (im k y.1)) ↔ Even k :=
  ((systems_theorem_F (Fin 2) circle circle_basic circle_ne _ _ _ (turn_family le_rfl k)).2 circle_compact _ (turn_frame (fun _ => continuous_const) k)).trans (loop_iff k)

/-- **Example 8.2, the circle.** The family `T₀, T₁(u, w)` over the circle is not realized. -/
theorem circle_not_realized : ¬ IsRealized (S := circle) fun y => turnPair (y.1 0) (y.1 1) := by
  have := (turns_realized_iff 1).not.2 (by decide)
  simpa only [re_one, im_one] using this

/-- **Example 8.2, the half circle.** Over the half circle `u > 0` the family is realized. -/
theorem half_realized : IsRealized (S := halfCircle) fun y => turnPair (y.1 0) (y.1 1) := by
  have key := (systems_theorem_F (Fin 2) halfCircle half_basic half_ne _ _ _ (turn_family (show halfCircle ⊆ circle from fun _ h => h.1) 1)).1 (fun y => M (re 1 y.1) (im 1 y.1)) (turn_frame (fun q => ?_) 1)
  · simp only [re_one, im_one] at key
    refine key.2 ?_
    have dn : PT4.Jc.Dn fun y => y ∈ halfCircle := by rw [half_eq]; exact PT4.Jc.basic_dn _ _
    have eG : SemialgebraicHomotopies halfCircle = PT4.Jc.CDT halfCircle := PT4.Jf.csG_eq dn
    rw [eG]
    have hG := PT4.Jc.cdt_cls halfCircle
    have o := PT4.Jl.cls_one hG; have z := PT4.Jl.cls_zero hG
    have crd : ∀ i, (fun x : unitInterval × halfCircle => x.2.1 i) ∈ PT4.Jc.CDT halfCircle := fun i => PT4.Jc.cdt_snd ⟨(continuous_apply i).comp continuous_subtype_val, _, PT4.Jc.DF.crd i, fun _ => rfl⟩
    have t := PT4.Jf.cdt_tm halfCircle
    let p : unitInterval × halfCircle → ℝ := fun x => (1 - x.1.1) + x.1.1 * x.2.1 0
    let q : unitInterval × halfCircle → ℝ := fun x => x.1.1 * x.2.1 1
    have hp : p ∈ PT4.Jc.CDT halfCircle := hG.add _ (PT4.Jl.cls_sub hG o t) _ (hG.mul _ t _ (crd 0))
    have hq : q ∈ PT4.Jc.CDT halfCircle := hG.mul _ t _ (crd 1)
    have hn : (fun x => -q x) ∈ PT4.Jc.CDT halfCircle := by have := PT4.Jl.cls_sub hG z hq; simpa using this
    have p0 : ∀ x, 0 < p x := fun x => by
      have u := x.2.2.2
      rcases x.1.2.1.eq_or_lt with h | h
      · simp only [p]; rw [← h]; norm_num
      · have := mul_pos h u; have := x.1.2.2; simp only [p]; linarith
    refine ⟨1, fun x => M (p x) (q x), fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [o, z, z, z, hp, hn, z, hq, hp]
    · have := p0 x; rw [M_det]; positivity
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M, p, q]
    · simp [p, q]
  · have dn : PT4.Jc.Dn fun y => y ∈ halfCircle := by rw [half_eq]; exact PT4.Jc.basic_dn _ _
    have eF : SemialgebraicFunctions halfCircle = PT4.Jc.CD halfCircle := PT4.Jf.csF_eq dn
    rw [eF]
    exact (PT4.Jf.cd_cls halfCircle).con _ (isAlgebraic_algebraMap (A := ℝ) q)

/-- **Example 8.2, the contraction.** `(u, w) ↦ (u, s w)/|(u, s w)|`, `0 ≤ s ≤ 1`, is a contraction of the half circle to `(1, 0)`. -/
theorem half_contraction : ∃ c : unitInterval × halfCircle → halfCircle, Continuous c ∧
    (∀ x, (c x).1 = (Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ • ![x.2.1 0, x.1 * x.2.1 1]) ∧ (∀ y, (c (0, y)).1 = ![1, 0]) ∧ ∀ y, c (1, y) = y := by
  have p : ∀ x : unitInterval × halfCircle, 0 < x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2 := fun x => by have := x.2.2.2; positivity
  have mem : ∀ x : unitInterval × halfCircle, (Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ • ![x.2.1 0, x.1 * x.2.1 1] ∈ halfCircle := fun x => by
    have s0 := Real.sqrt_pos.2 (p x)
    have s2 := Real.sq_sqrt (p x).le
    refine ⟨?_, ?_⟩
    · show ((Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ * x.2.1 0) ^ 2 + ((Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ * (x.1 * x.2.1 1)) ^ 2 = 1
      rw [mul_pow (Real.sqrt _)⁻¹, mul_pow (Real.sqrt _)⁻¹, ← mul_add, inv_pow, s2, inv_mul_cancel₀ (p x).ne']
    · show 0 < (Real.sqrt (x.2.1 0 ^ 2 + (x.1 * x.2.1 1) ^ 2))⁻¹ * x.2.1 0; exact mul_pos (inv_pos.2 s0) x.2.2.2
  have c0 : Continuous fun x : unitInterval × halfCircle => x.2.1 0 := (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  have c1 : Continuous fun x : unitInterval × halfCircle => (x.1 : ℝ) * x.2.1 1 := (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
  refine ⟨fun x => ⟨_, mem x⟩, Continuous.subtype_mk ?_ _, fun x => rfl, fun y => ?_, fun y => Subtype.ext ?_⟩
  · refine (((c0.pow 2).add (c1.pow 2)).sqrt.inv₀ fun x => (Real.sqrt_pos.2 (p x)).ne').smul (continuous_pi fun i => ?_)
    fin_cases i; exacts [c0, c1]
  · have := y.2.2
    funext i; fin_cases i <;> simp [Real.sqrt_sq this.le, this.ne']
  · have h := y.2.1
    funext i; fin_cases i <;> simp [h]

/-! ## Example 8.3, `k = 2` -/

/-- The marked facets `e` have the same joint class in `w` and `w'`: one linear bijection takes the vectors of one to positive multiples of those of the other. -/
def SameJointClass {U J : Type} {V : J → Type} (e : ∀ j, V j → U) (w w' : U → Fin 4 → ℝ) : Prop :=
  ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ))) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • ((1 : ℝ), w' (e j v))

/-- The joint class of the marked facets is determined by the class of the realization. -/
theorem class_joint {U J : Type} {V : J → Type} (e : ∀ j, V j → U) {P : U → Fin 4 → ℝ} {w w' : Realization P} (h : classOf w = classOf w') : SameJointClass e w.1 w'.1 := by
  obtain ⟨T, k, hk⟩ := systems_classOf_eq.1 h
  exact ⟨T, fun j v => k (e j v), fun j v => hk (e j v)⟩

/-- For `k = 2` the points `(u, w)` and `(-u, -w)` give the same two tetrahedra. -/
theorem two_turns_same (y : Fin 2 → ℝ) : turnPair (re 2 (-y)) (im 2 (-y)) = turnPair (re 2 y) (im 2 y) := by
  rw [(re_two _).1, (re_two _).2, (re_two _).1, (re_two _).2]; simp

/-- **Example 8.3, the joint class.** If a polytope `P` realizes the family for `k = 2`, then some different classes in the shape space of `P` have marked facets with the same joint class. -/
theorem two_turns_classes {U ν' : Type} {P : U → Fin 4 → ℝ} {e : ∀ _ : Fin 2, Fin 4 → U} {S' : Set (ν' → ℝ)} (θ : S' ≃ₜ circle) (Θ' : ShapeSpace P ≃ₜ S')
    (h : ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ _ : Fin 2, Fin 4 → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • turnPair (re 2 (θ (Θ' (classOf w))).1) (im 2 (θ (Θ' (classOf w))).1) j v) :
    ∃ w w' : Realization P, classOf w ≠ classOf w' ∧ SameJointClass e w.1 w'.1 := by
  let y : circle := ⟨![1, 0], by simp [circle]⟩
  let y' : circle := ⟨-![1, 0], by simp [circle]⟩
  obtain ⟨w, hw⟩ := Quot.exists_rep (Θ'.symm (θ.symm y))
  obtain ⟨w', hw'⟩ := Quot.exists_rep (Θ'.symm (θ.symm y'))
  have a : θ (Θ' (classOf w)) = y := by
    have hw : classOf w = _ := hw
    rw [hw, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have a' : θ (Θ' (classOf w')) = y' := by
    have hw' : classOf w' = _ := hw'
    rw [hw', Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨w, w', fun q => ?_, ?_⟩
  · have : y = y' := by rw [← a, ← a', q]
    have := congrFun (congrArg Subtype.val this) 0
    norm_num [y, y'] at this
  · obtain ⟨T, k, hk⟩ := h w
    obtain ⟨T', k', hk'⟩ := h w'
    rw [a] at hk; rw [a'] at hk'
    have s : turnPair (re 2 y'.1) (im 2 y'.1) = turnPair (re 2 y.1) (im 2 y.1) := two_turns_same _
    refine ⟨T.trans T'.symm, fun j v => k j v * (k' j v)⁻¹, fun j v => ⟨mul_pos (hk j v).1 (inv_pos.2 (hk' j v).1), ?_⟩⟩
    rw [LinearEquiv.trans_apply, (hk j v).2, LinearEquiv.symm_apply_eq, map_smul, (hk' j v).2, s, smul_smul, mul_assoc, inv_mul_cancel₀ (hk' j v).1.ne', mul_one]

/-! ## Example 8.4 -/

/-- The vertices `q₁, …, q₄` of a regular tetrahedron in `ℝ³`. -/
def q : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
/-- The number `⟨u, q_v⟩`. -/
def uq (u : Fin 3 → ℝ) (v : Fin 4) : ℝ := u ⬝ᵥ q v
/-- The points of the three tetrahedra: `F₀: (q_v/10, 4)`, `F₁: (q_v/10, 0)`, `F₂(u): (u + q_v/10, 1 + ⟨u, q_v⟩/5)`. -/
noncomputable def threePoints (u : Fin 3 → ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![fun v => ![q v 0 / 10, q v 1 / 10, q v 2 / 10, 4], fun v => ![q v 0 / 10, q v 1 / 10, q v 2 / 10, 0], fun v => ![u 0 + q v 0 / 10, u 1 + q v 1 / 10, u 2 + q v 2 / 10, 1 + uq u v / 5]]
/-- The three tetrahedra as lists of vectors of `ℝ⁵`. -/
noncomputable def three (u : Fin 3 → ℝ) : ∀ _ : Fin 3, Fin 4 → Fin 5 → ℝ := fun j v => hom (threePoints u j v)
/-- The forms `ℓ₀ = 4 - t`, `ℓ₁ = t`, `ℓ₂ = t - 2⟨u, x⟩ + 1`. -/
def threeForms (u : Fin 3 → ℝ) : Fin 3 → Fin 5 → ℝ := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![1, -2 * u 0, -2 * u 1, -2 * u 2, 1]]

theorem uq_eq (u : Fin 3 → ℝ) (v : Fin 4) : uq u v = PT4.Js.uq u v := by simp [uq, PT4.Js.uq, dotProduct, Fin.sum_univ_three, q, PT4.Js.q4]

theorem three_eq (u : Fin 3 → ℝ) : three u = PT4.Js.g3 u := by
  funext j v a
  fin_cases j <;> fin_cases a <;> simp [three, threePoints, hom, PT4.Js.g3, uq_eq] <;> rfl

theorem sphere_eq : sphere = PT4.Ari.Basic PT4.Js.Esp ∅ := Set.ext fun u => by
  rw [PT4.Js.mem_sp]; show u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ↔ _
  constructor <;> intro h <;> linarith

/-- **Example 8.4, the numbers.** `|⟨u, q_v⟩| ≤ √3`, and the values of the forms at the three tetrahedra. -/
theorem three_values {u : Fin 3 → ℝ} (hu : u ∈ sphere) (v : Fin 4) :
    |uq u v| ≤ Real.sqrt 3 ∧ (threeForms u 2 ⬝ᵥ three u 2 v = 0) ∧ (threeForms u 0 ⬝ᵥ three u 2 v = 3 - uq u v / 5 ∧ 0 < 3 - uq u v / 5) ∧ (threeForms u 1 ⬝ᵥ three u 2 v = 1 + uq u v / 5 ∧ 0 < 1 + uq u v / 5) ∧
      (threeForms u 2 ⬝ᵥ three u 0 v = 5 - uq u v / 5 ∧ 0 < 5 - uq u v / 5) ∧ threeForms u 2 ⬝ᵥ three u 1 v = 1 - uq u v / 5 ∧ 0 < 1 - uq u v / 5 := by
  have h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
  have b : uq u v ^ 2 ≤ 3 := by
    fin_cases v <;> simp [uq, q, dotProduct, Fin.sum_univ_three] <;> nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 0 - u 2), sq_nonneg (u 0 + u 1), sq_nonneg (u 1 + u 2), sq_nonneg (u 0 + u 2)]
  have b1 : -2 < uq u v := by nlinarith
  have b2 : uq u v < 2 := by nlinarith
  have e : uq u v = u 0 * q v 0 + u 1 * q v 1 + u 2 * q v 2 := by simp [uq, dotProduct, Fin.sum_univ_three]
  refine ⟨Real.abs_le_sqrt b, ?_, ⟨?_, by linarith⟩, ⟨?_, by linarith⟩, ⟨?_, by linarith⟩, ?_, by linarith⟩ <;> simp [threeForms, three, threePoints, hom, dotProduct, Fin.sum_univ_five] <;> rw [e]
  · linear_combination (-2 : ℝ) * h
  all_goals ring

/-- **Example 8.4, the forms.** -/
theorem three_forms {u : Fin 3 → ℝ} (hu : u ∈ sphere) : ArePositionForms (three u) (threeForms u) := by
  have h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
  rw [three_eq]; exact forms_iff.2 (PT4.Js.l3_pos (by linarith))

/-- **Example 8.4.** For each unit vector `u` the three tetrahedra are a system. -/
theorem three_system {u : Fin 3 → ℝ} (hu : u ∈ sphere) : IsSystem allFaces (three u) :=
  ⟨fun j => by rw [three_eq]; exact threePolytope_iff.2 (PT4.Js.g3_fac u j), _, three_forms hu⟩

theorem three_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : IsRegularOn sphere fun u => three u.1 j v a := by
  have h := PT4.Js.ex_reg j v a
  obtain ⟨p, q, k⟩ := h
  exact ⟨p, q, fun u => by have := k ⟨u.1, sphere_eq ▸ u.2⟩; show _ ∧ three u.1 j v a = _; rw [three_eq]; exact this⟩

theorem three_family : IsRegularFamily (S := sphere) allFaces fun u => three u.1 := ⟨three_reg, fun u => three_system u.2⟩

theorem sphere_basic : IsBasic sphere := ⟨_, _, sphere_eq⟩
theorem sphere_ne : sphere.Nonempty := ⟨![1, 0, 0], by simp [sphere]⟩
theorem sphere_compact : IsCompact sphere := sphere_eq ▸ PT4.Js.comp_sp

/-- The pair of the tetrahedra `i` and `j`. -/
noncomputable def pair (i j : Fin 3) (u : Fin 3 → ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun n => three u (![i, j] n)

theorem pair_family {i j : Fin 3} (h : i ≠ j) : IsRegularFamily (S := sphere) allFaces fun u => pair i j u.1 := by
  refine ⟨fun n v a => three_reg _ v a, fun u => ⟨fun n => (three_system u.2).1 _, fun n => threeForms u.1 (![i, j] n), fun n v => (three_forms u.2).1 _ v, fun n n' hn v => (three_forms u.2).2 _ _ ?_ v⟩⟩
  fin_cases n <;> fin_cases n' <;> first | exact absurd rfl hn | exact h | exact h.symm

/-- **Example 8.4, the pairs.** For each two of the three tetrahedra the family over the sphere is realized. -/
theorem pair_realized {i j : Fin 3} (h : i < j) : IsRealized (S := sphere) fun u => pair i j u.1 := by
  have F := pair_family h.ne
  have R := PT4.Js.pair_real h
  revert F
  rw [show (fun u : sphere => pair i j u.1) = fun u : sphere => fun n => PT4.Js.g3 u.1 (![i, j] n) from funext fun u => funext fun n => by unfold pair; rw [three_eq]]
  rw [sphere_eq]
  intro F
  exact realized_iff.2 ((PL4J.realized_iff PT4.Js.sp_ne (family_of F)).2 (PL4J.realF_iff.2 R))

/-- **Example 8.4, the frame maps of the pairs.** Each frame map of a pair, for a continuous choice of the forms, is homotopic to one constant in `GL₃(ℝ)`. -/
theorem pair_frame_null {i j : Fin 3} (h : i < j) {A : sphere → Matrix (Fin 3) (Fin 3) ℝ} (hA : IsPairFrameMap (ContinuousFunctions sphere) allFaces (fun u : sphere => pair i j u.1) A) :
    MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × sphere)) A :=
  ((systems_theorem_F (Fin 3) sphere sphere_basic sphere_ne _ _ _ (pair_family h.ne)).2 sphere_compact A hA).1 (pair_realized h)

/-- **Example 8.4, all three.** The family of the three tetrahedra over the sphere is not realized. -/
theorem three_not_realized : ¬ IsRealized (S := sphere) fun u => three u.1 := by
  have F := three_family
  revert F
  rw [show (fun u : sphere => three u.1) = fun u : sphere => PT4.Js.g3 u.1 from funext fun u => three_eq u.1]
  rw [sphere_eq]
  intro F R
  exact PT4.JqE.sphere_no.2 ((PL4J.realized_iff PT4.Js.sp_ne (family_of F)).1 (realized_iff.1 R))

/-- The means of the vertices are `c₀ = (0, 4)`, `c₁ = (0, 0)` and `c₂ = (u, 1)`. -/
theorem three_means (u : Fin 3 → ℝ) : ((4 : ℝ)⁻¹ • ∑ v, threePoints u 0 v = ![0, 0, 0, 4]) ∧ ((4 : ℝ)⁻¹ • ∑ v, threePoints u 1 v = 0) ∧ (4 : ℝ)⁻¹ • ∑ v, threePoints u 2 v = ![u 0, u 1, u 2, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext a <;> fin_cases a <;> simp [threePoints, q, uq, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- Let `p` be a point on the open segment between `c₀ = (0, 4)` and `c₁ = (0, 0)`. The vector `c₁ - p` is a negative multiple of `c₀ - p`. The vector `c₂ - p` is a multiple of `c₀ - p` for no
unit vector `u`, and its projection to `ℝ³` along `c₁ - c₀` is `u`. -/
theorem three_directions {u : Fin 3 → ℝ} (hu : u ∈ sphere) {s : ℝ} (s0 : 0 < s) (s1 : s < 4) :
    (∃ k : ℝ, k < 0 ∧ (0 : Fin 4 → ℝ) - ![0, 0, 0, s] = k • (![0, 0, 0, 4] - ![0, 0, 0, s])) ∧ (∀ k : ℝ, (![u 0, u 1, u 2, 1] : Fin 4 → ℝ) - ![0, 0, 0, s] ≠ k • (![0, 0, 0, 4] - ![0, 0, 0, s])) ∧
      ∀ i : Fin 3, ((![u 0, u 1, u 2, 1] : Fin 4 → ℝ) - ![0, 0, 0, s]) i.castSucc = u i := by
  refine ⟨⟨-(s / (4 - s)), neg_neg_of_pos (div_pos s0 (by linarith)), ?_⟩, fun k e => ?_, fun i => by fin_cases i <;> simp⟩
  · have : (4 - s) ≠ 0 := by linarith
    funext i; fin_cases i <;> simp
    field_simp
  · have h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    simp at e0 e1 e2
    rw [e0, e1, e2] at h; norm_num at h

/-- The identity of the sphere is not homotopic to a constant, as a map to `ℝ³ \ {0}`. -/
theorem sphere_id_not : ¬ ∃ (H : unitInterval × sphere → Fin 3 → ℝ) (c : Fin 3 → ℝ), Continuous H ∧ (∀ x, H x ≠ 0) ∧ (∀ u, H (0, u) = c) ∧ ∀ u, H (1, u) = u.1 := by
  rintro ⟨H, c, hH, H0, h0, h1⟩
  have m : ∀ u : PT4.Js.Sph, u.1 ∈ sphere := fun u => by have := u.2; show u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1; linarith
  exact PT4.Js.sph_not (H := fun x => H (x.1, ⟨x.2.1, m x.2⟩)) (hH.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))) (fun x => H0 _) (fun u => h0 _) fun u => h1 _

/-! ### The circle in the sphere -/

/-- The point `(y₀, y₁, 0)` of the sphere. -/
def equator (y : circle) : sphere := ⟨![y.1 0, y.1 1, 0], by have h : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := y.2; simp [sphere, h]⟩

theorem equator_cont : Continuous equator := by
  have c : ∀ i, Continuous fun y : circle => y.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  exact Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [c 0, c 1, continuous_const]) _

theorem equator_family : IsRegularFamily (S := circle) allFaces fun y => three (equator y).1 := by
  refine ⟨fun j v a => ?_, fun y => three_system (equator y).2⟩
  obtain ⟨p, q, k⟩ := PT4.JqE.eqt_reg j v a
  exact ⟨p, q, fun y => by have := k ⟨y.1, circle_eq ▸ y.2⟩; show _ ∧ three (equator y).1 j v a = _; rw [three_eq]; exact this⟩

/-- **Example 8.4, the circle.** Over the circle `u = (y₀, y₁, 0)` the three tetrahedra together are realized. -/
theorem equator_realized : IsRealized (S := circle) fun y => three (equator y).1 := by
  have F := equator_family
  revert F
  rw [show (fun y : circle => three (equator y).1) = fun y : circle => PT4.Js.g3 (PT4.JqE.eqt y.1) from funext fun y => three_eq _]
  rw [circle_eq]
  intro F
  exact realized_iff.2 ((PL4J.realized_iff ⟨![1, 0], PT4.Jf.ci_mem (by simp)⟩ (family_of F)).2 PT4.JqE.circ_real)

/-- On the circle each joint frame map, for a continuous choice of the forms, is homotopic to one constant. -/
theorem equator_null (j0 : Fin 3) {A : Fin 3 → circle → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions circle) allFaces (fun y : circle => three (equator y).1) j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × circle)) A :=
  ((systems_theorem_G_a (Fin 2) circle circle_basic circle_ne circle_compact (Fin 3) (by simp) _ _ _ equator_family).1 j0 A hA).1 equator_realized

/-- A joint frame map of the family over the sphere restricts to a joint frame map of the family over the circle. -/
theorem equator_restrict (j0 : Fin 3) {A : Fin 3 → sphere → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions sphere) allFaces (fun u : sphere => three u.1) j0 A) :
    IsJointFrameMap (ContinuousFunctions circle) allFaces (fun y : circle => three (equator y).1) j0 fun j y => A j (equator y) := by
  obtain ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩ := hA
  exact ⟨fun j y => l j (equator y), a, b, c, d, ⟨fun j i => (h1 j i : Continuous _).comp equator_cont, fun y => h2 _, h3⟩, fun y j n => r _ j n⟩

/-- The closed half sphere, which contains the circle, is contractible. -/
theorem half_sphere_contractible : ContractibleSpace {u : Fin 3 → ℝ // u ∈ sphere ∧ 0 ≤ u 2} := by
  let X := {u : Fin 3 → ℝ // u ∈ sphere ∧ 0 ≤ u 2}
  have hx : ∀ u : X, u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := fun u => u.2.1
  have nn : ∀ x : unitInterval × X, 0 ≤ 1 - (x.1 : ℝ) ^ 2 * (x.2.1 0 ^ 2 + x.2.1 1 ^ 2) := fun x => by
    have h := hx x.2; have h0 := x.1.2.1; have h1 := x.1.2.2
    have a : (x.1 : ℝ) ^ 2 ≤ 1 := by nlinarith
    have b : x.2.1 0 ^ 2 + x.2.1 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.2.1 2)]
    have c : 0 ≤ x.2.1 0 ^ 2 + x.2.1 1 ^ 2 := by positivity
    nlinarith [mul_le_mul a b c zero_le_one]
  let H : unitInterval × X → X := fun x => ⟨![x.1 * x.2.1 0, x.1 * x.2.1 1, Real.sqrt (1 - (x.1 : ℝ) ^ 2 * (x.2.1 0 ^ 2 + x.2.1 1 ^ 2))], by
    refine ⟨?_, Real.sqrt_nonneg _⟩
    show (x.1 * x.2.1 0) ^ 2 + (x.1 * x.2.1 1) ^ 2 + Real.sqrt _ ^ 2 = 1
    rw [Real.sq_sqrt (nn x)]; ring⟩
  have c : ∀ i, Continuous fun x : unitInterval × X => x.2.1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have t : Continuous fun x : unitInterval × X => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have cH : Continuous H := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    exacts [t.mul (c 0), t.mul (c 1), (continuous_const.sub ((t.pow 2).mul (((c 0).pow 2).add ((c 1).pow 2)))).sqrt]) _
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨![0, 0, 1], by simp [sphere]⟩, ContinuousMap.Homotopic.symm ⟨⟨⟨H, cH⟩, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩⟩
  · show ![_, _, _] = _
    simp
  · show ![((1 : unitInterval) : ℝ) * u.1 0, ((1 : unitInterval) : ℝ) * u.1 1, Real.sqrt (1 - ((1 : unitInterval) : ℝ) ^ 2 * (u.1 0 ^ 2 + u.1 1 ^ 2))] = u.1
    have e : 1 - ((1 : unitInterval) : ℝ) ^ 2 * (u.1 0 ^ 2 + u.1 1 ^ 2) = u.1 2 ^ 2 := by have := hx u; simp; linarith
    rw [e, Real.sqrt_sq u.2.2]
    funext i; fin_cases i <;> simp

end MarkedFacets.Examples
