/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Section A.10 of the paper, the proof of Theorem J: the rings with points, the fact (L) on bases (`ker_eq`, `ker_inj`), and the identity of three elements in place of the signs, (A.14) (`cyc3`). The formal proof of Theorem J for d = 4 uses the notion of a ring with points, but not these three theorems.

=== HAND PROOF
A pair (R, X) is real-pointed if X is a non-empty set of ring homomorphisms R → ℝ and each r in R with p(r) ≠ 0 for all p in X is a unit.
(1) `cyc3`. Let e1 t21 = - e2 t12, e2 t32 = - e3 t23, e3 t13 = - e1 t31, all t positive at each point of X. Then e1 t21 t32 t13 = - e2 t12 t32 t13 = e3 t23 t12 t13 = - e1 t31 t12 t23. So e1 (t21 t32 t13 + t31 t12 t23) = 0.
The factor in the brackets is positive at each point, so it is a unit, and e1 = 0. The hypothesis is cyclic, so e2 = e3 = 0.
(2) `ker_eq`. Let Φ E = 0, and at each point let E be injective and let each vector in the kernel of Φ be in the image of E. Put N = Φᵀ Φ + E Eᵀ. If N_p w = 0 at a point p, then |Φ w|² + |Eᵀ w|² = wᵀ N w = 0, so w = E y and |E y|² = yᵀ Eᵀ w = 0, so w = 0.
So det N is not 0 at any point, and it is a unit; the same for det (Eᵀ E). If Φ z = 0, then N z = E (Eᵀ z) and N E = E (Eᵀ E). So N (z - E (Eᵀ E)⁻¹ Eᵀ z) = 0, and z = E (Eᵀ E)⁻¹ Eᵀ z. If E y = 0, then (Eᵀ E) y = 0 and y = 0.

=== STATEMENTS
`RealPointed`, `cyc3`, `gram_unit`, `ker_eq`, `ker_inj`.
FIDELITY. The paper has δ_1 = - κ δ_1 with a product κ of positive units; here the same identity has no quotients. In (2) the paper has k vectors and l forms on R^n; here they are the columns of E and the rows of Φ, and the index types are any finite types.
-/

open Matrix
namespace PT4.SlackRing

/-- (R, X) is real-pointed: X is a non-empty set of homomorphisms to ℝ, and each element without a zero on X is a unit -/
structure RealPointed (R : Type*) [CommRing R] (X : Set (R →+* ℝ)) : Prop where
  ne : X.Nonempty
  unit : ∀ r : R, (∀ p ∈ X, p r ≠ 0) → IsUnit r

/-- THE CYCLIC IDENTITY: three elements that are exchanged with a negative sign along a cycle of positive factors are 0 -/
theorem cyc3 {R : Type*} [CommRing R] {X : Set (R →+* ℝ)} (h : RealPointed R X) {e1 e2 e3 t12 t21 t23 t32 t31 t13 : R}
    (h1 : e1 * t21 = -(e2 * t12)) (h2 : e2 * t32 = -(e3 * t23)) (h3 : e3 * t13 = -(e1 * t31))
    (p12 : ∀ p ∈ X, 0 < p t12) (p21 : ∀ p ∈ X, 0 < p t21) (p23 : ∀ p ∈ X, 0 < p t23) (p32 : ∀ p ∈ X, 0 < p t32) (p31 : ∀ p ∈ X, 0 < p t31) (p13 : ∀ p ∈ X, 0 < p t13) :
    e1 = 0 ∧ e2 = 0 ∧ e3 = 0 := by
  have hu : IsUnit (t21 * t32 * t13 + t31 * t12 * t23) := h.unit _ fun p hp => by
    have a := p12 p hp; have b := p21 p hp; have c := p23 p hp; have d := p32 p hp; have e := p31 p hp; have f := p13 p hp
    rw [map_add, map_mul, map_mul, map_mul, map_mul]; positivity
  refine ⟨?_, ?_, ?_⟩
  · refine hu.mul_left_eq_zero.1 ?_
    linear_combination (t32 * t13) * h1 - (t12 * t13) * h2 + (t12 * t23) * h3
  · refine hu.mul_left_eq_zero.1 ?_
    linear_combination (t13 * t21) * h2 - (t23 * t21) * h3 + (t23 * t31) * h1
  · refine hu.mul_left_eq_zero.1 ?_
    linear_combination (t21 * t32) * h3 - (t31 * t32) * h1 + (t31 * t12) * h2

section gram

variable {R : Type*} [CommRing R] {X : Set (R →+* ℝ)} {n k l : Type*} [Fintype n] [Fintype k] [Fintype l] [DecidableEq n] [DecidableEq k]

/-- a square matrix with a trivial kernel at each point has a unit determinant -/
theorem unit_of_points (h : RealPointed R X) (N : Matrix n n R) (hN : ∀ p ∈ X, ∀ w : n → ℝ, N.map p *ᵥ w = 0 → w = 0) : IsUnit N.det := by
  refine h.unit _ fun p hp q => ?_
  rw [RingHom.map_det] at q
  obtain ⟨w, hw, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  exact hw (hN p hp w e)

theorem dot_self_eq_zero {m : Type*} [Fintype m] {w : m → ℝ} (h : w ⬝ᵥ w = 0) : w = 0 := dotProduct_self_eq_zero.1 h

theorem dot_self_nn {m : Type*} [Fintype m] (w : m → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

/-- the Gram determinant of a matrix that is injective at each point is a unit -/
theorem gram_unit (h : RealPointed R X) (E : Matrix n k R) (hE : ∀ p ∈ X, ∀ y : k → ℝ, E.map p *ᵥ y = 0 → y = 0) : IsUnit (Eᵀ * E).det := by
  refine unit_of_points h _ fun p hp w e => hE p hp w (dot_self_eq_zero ?_)
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec] at e
  have := congrArg (fun u => w ⬝ᵥ u) e
  simp only [dotProduct_zero] at this
  rwa [Matrix.transpose_map, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this

theorem ker_inj (h : RealPointed R X) (E : Matrix n k R) (hE : ∀ p ∈ X, ∀ y : k → ℝ, E.map p *ᵥ y = 0 → y = 0) {y : k → R} (hy : E *ᵥ y = 0) : y = 0 := by
  have e : (Eᵀ * E) *ᵥ y = 0 := by rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  have := congrArg (fun u => (Eᵀ * E)⁻¹ *ᵥ u) e
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (gram_unit h E hE)] using this

/-- THE KERNEL OVER THE RING IS THE KERNEL AT THE POINTS: if Φ E = 0 and at each point the kernel of Φ is in the image of E and E is injective, then the kernel of Φ over R is the image of E -/
theorem ker_eq (h : RealPointed R X) (E : Matrix n k R) (Φ : Matrix l n R) (h0 : Φ * E = 0) (hE : ∀ p ∈ X, ∀ y : k → ℝ, E.map p *ᵥ y = 0 → y = 0)
    (hK : ∀ p ∈ X, ∀ w : n → ℝ, Φ.map p *ᵥ w = 0 → ∃ y : k → ℝ, w = E.map p *ᵥ y) {z : n → R} (hz : Φ *ᵥ z = 0) : ∃ y : k → R, z = E *ᵥ y := by
  classical
  have hG := gram_unit h E hE
  have hN : IsUnit (Φᵀ * Φ + E * Eᵀ).det := unit_of_points h _ fun p hp w e => by
    have e1 : (Φ.map p *ᵥ w) ⬝ᵥ (Φ.map p *ᵥ w) + ((E.map p)ᵀ *ᵥ w) ⬝ᵥ ((E.map p)ᵀ *ᵥ w) = 0 := by
      have k := congrArg (fun u => w ⬝ᵥ u) e
      simp only [dotProduct_zero] at k
      rw [Matrix.map_add _ (map_add p), Matrix.map_mul, Matrix.map_mul, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.transpose_map, Matrix.transpose_map] at k
      rw [← k]
      congr 1
      · rw [Matrix.dotProduct_mulVec w, Matrix.vecMul_transpose]
      · rw [Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose]
    have a1 := dot_self_nn (Φ.map p *ᵥ w)
    have a2 := dot_self_nn ((E.map p)ᵀ *ᵥ w)
    have b1 := dot_self_eq_zero (le_antisymm (by linarith) a1)
    have b2 := dot_self_eq_zero (le_antisymm (by linarith) a2)
    obtain ⟨y, hy⟩ := hK p hp w b1
    refine dot_self_eq_zero ?_
    have : w ⬝ᵥ (E.map p *ᵥ y) = 0 := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, b2, zero_dotProduct]
    rwa [← hy] at this
  let y : k → R := (Eᵀ * E)⁻¹ *ᵥ (Eᵀ *ᵥ z)
  refine ⟨y, sub_eq_zero.1 ?_⟩
  have e : (Φᵀ * Φ + E * Eᵀ) *ᵥ (z - E *ᵥ y) = 0 := by
    have a : (Φᵀ * Φ + E * Eᵀ) *ᵥ z = E *ᵥ (Eᵀ *ᵥ z) := by rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, zero_add, Matrix.mulVec_mulVec]
    have b : (Φᵀ * Φ + E * Eᵀ) *ᵥ (E *ᵥ y) = E *ᵥ (Eᵀ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.mul_assoc, h0, Matrix.mul_zero, zero_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      show E *ᵥ ((Eᵀ * E) *ᵥ ((Eᵀ * E)⁻¹ *ᵥ (Eᵀ *ᵥ z))) = _
      rw [Matrix.mulVec_mulVec (Eᵀ *ᵥ z), Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, a, b, sub_self]
  have := congrArg (fun u => (Φᵀ * Φ + E * Eᵀ)⁻¹ *ᵥ u) e
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec, Matrix.mulVec_zero] using this

end gram

end PT4.SlackRing
