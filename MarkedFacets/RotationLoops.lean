/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Examples
public import Library.TwoPolygonsJointAll.CompactSteps
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed in Examples 8.2, 8.3 and 8.4: on the circle the loop M(u, w) generates π₁(SO(3)) = ℤ/2; and π₂(SO(3)) = 0.

QUATERNIONS. A vector q ≠ 0 of ℝ⁴ gives a rotation rot(q), with entries that are quadratic forms in q divided by |q|². rot(tq) = rot(q) for t ≠ 0. For a rotation M let K(M) be the symmetric 4 × 4 matrix of the library with K² = 4K and trace 4. If K(M)q = 4q and q ≠ 0, then K(M) = 4qqᵀ/|q|² (`kq_rank`): the sum of the squares of the entries of |q|²K - 4qqᵀ is 16|q|⁴ - 32|q|⁴ + 16|q|⁴ = 0. So M = rot(q) (`rot_lift`), and two such vectors for one M are proportional (`lift_par`). By the library each continuous map M from a compact contractible space to SO(3) has a continuous lift q (`lift_all`).

VECTORS WITHOUT ZERO IN ℝ⁴. `paths_homotopic`: two paths P, Q in ℝ⁴ without 0, with the same ends, are homotopic with fixed ends. Move each to a polynomial path p, q with the same ends, so near that the segments do not meet 0. The map (r, s, t) ↦ r((1 - s)p(t) + sq(t)) from ℝ³ to ℝ⁴ is differentiable, so its image has a dense complement. Let v be outside of the image. Then p and q are in the set of the vectors that are not on the ray of v. This set is star-shaped with the centre -v, so it is contractible, and there p and q are homotopic.
`sphere_null`: a map f from the sphere S² to ℝ⁴ without 0 is near a polynomial map p. The map (r, θ, φ) ↦ r·p(point with the angles θ, φ) from ℝ³ is differentiable. So some v is on no line through 0 and a point p(u). The segments from p(u) to -v do not meet 0.

LOOPS. `loop_lift`: a loop of rotations at 1 lifts to a path of vectors from (1,0,0,0) to (s,0,0,0), s = 1 or s = -1, after multiplication by a positive function. The full turn M(cos 2πt, sin 2πt) lifts to (cos πt, sin πt, 0, 0), with s = -1 (`turn_lift`). `loop_cases`: by `paths_homotopic` a loop with s = 1 is homotopic to the constant loop, and one with s = -1 to the full turn. `turn_not`: let H be a homotopy from the full turn to the constant loop. It lifts to a map q on the square. On three sides of the square H is 1, so q has only a first coordinate, without zero, and its sign is the same at all four corners. On the fourth side q is a multiple of (cos πt, sin πt, 0, 0), and the multiple has a constant sign; so the first coordinates at the two ends of this side have different signs. This is a contradiction.
`fundamentalGroup_rotations`: the group has exactly the two elements 1 and g, the class of the full turn, and g² = 1, because g² = g gives g = 1.

SPHERES. `sphere_rotations_null`: let f map S² to SO(3). On the upper and on the lower half sphere, which are contractible, f has unit lifts. On the common circle they differ by a sign, and the sign is constant because the circle is connected. Change the sign of the second lift if necessary. The two lifts together are a lift of f on S². By `sphere_null` it is homotopic to a constant, and so is f.

Notes on the statements. The full turn is the loop t ↦ M(cos 2πt, sin 2πt), 0 ≤ t ≤ 1, that is, once around the circle u² + w² = 1, with the base point 1 at (u, w) = (1, 0). ℤ/2 is written multiplicatively. π₂(SO(3)) = 0 is stated for maps without a base point; this contains the statement with a base point that each such map is homotopic to a constant. No cited theorem.

=== STATEMENTS
* rot, Rot : the rotation of a non-zero quaternion.
* paths_homotopic : ℝ⁴ without 0 is simply connected, stated for two paths with the same ends.
* sphere_null : each map from S² to ℝ⁴ without 0 is homotopic to a constant.
* turn, loop_cases, turn_not : the full turn; each loop of rotations at 1 is homotopic to the constant loop or to the full turn, and the full turn is not homotopic to the constant loop.
* fundamentalGroup_rotations : an isomorphism of π₁(SO(3)) with ℤ/2 that takes the class of the full turn to the generator.
  Reader verdict: SAME
* sphere_rotations_null : each continuous map from S² to SO(3) is homotopic to a constant.
  Reader verdict: SAME
-/

/-! # Loops and spheres of rotations -/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Rotations

open MarkedFacets.Examples

open PT4.Jc (SO3)

open PT4.Jo (Kq)

/-! ## Non-zero vectors of `ℝ⁴` and rotations -/

/-- The non-zero vectors of `ℝ⁴`, that is, the non-zero quaternions. -/
abbrev Qn : Type := {x : Fin 4 → ℝ // x ≠ 0}

/-- The square of the length. -/
def nq (q : Fin 4 → ℝ) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

theorem nq_pos {q : Fin 4 → ℝ} (h : q ≠ 0) : 0 < nq q := by
  by_contra t
  refine h (funext fun i => ?_)
  unfold nq at t
  have h0 := sq_nonneg (q 0); have h1 := sq_nonneg (q 1); have h2 := sq_nonneg (q 2); have h3 := sq_nonneg (q 3)
  fin_cases i <;> refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_ <;> simp <;> nlinarith

/-- `|q|²` times the rotation of the quaternion `q` -/
def Pq (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
    2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
    2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- The rotation of the quaternion `q`. -/
noncomputable def rot (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (nq q)⁻¹ • Pq q

theorem Pq_orth (q : Fin 4 → ℝ) : (Pq q)ᵀ * Pq q = (nq q ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pq, nq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Pq_det (q : Fin 4 → ℝ) : (Pq q).det = nq q ^ 3 := by simp [Pq, nq, det_fin_three]; ring

theorem rot_mem {q : Fin 4 → ℝ} (h : q ≠ 0) : rot q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have n := (nq_pos h).ne'
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · show (rot q)ᵀ * rot q = 1
    rw [rot, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Pq_orth, smul_smul, smul_smul]
    rw [show (nq q)⁻¹ * (nq q)⁻¹ * nq q ^ 2 = 1 by field_simp, one_smul]
  · rw [rot, det_smul, Pq_det, Fintype.card_fin]; field_simp

theorem rot_smul (q : Fin 4 → ℝ) {t : ℝ} (h : t ≠ 0) : rot (t • q) = rot q := by
  have a : nq (t • q) = t ^ 2 * nq q := by simp [nq]; ring
  have b : Pq (t • q) = t ^ 2 • Pq q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Pq] <;> ring
  rw [rot, a, b, smul_smul, rot, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 h), one_mul]

theorem Pq_cont : Continuous Pq := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Pq] <;> fun_prop

/-- the map from the non-zero quaternions to the rotations -/
noncomputable def Rot : C(Qn, SO3) := ⟨fun q => ⟨rot q.1, rot_mem q.2⟩, Continuous.subtype_mk (by
  have c : ∀ i, Continuous fun q : Qn => q.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  have n : Continuous fun q : Qn => (nq q.1)⁻¹ := ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2) |>.add ((c 3).pow 2)).inv₀ fun q => (nq_pos q.2).ne'
  exact n.smul (Pq_cont.comp continuous_subtype_val)) _⟩

/-- the matrix `Kq M` has rank one: if `q` is in its image, it is `4 q qᵀ / |q|²` -/
theorem kq_rank (M : SO3) {q : Fin 4 → ℝ} (h : Kq M.1 *ᵥ q = (4 : ℝ) • q) (i j : Fin 4) : nq q * Kq M.1 i j = 4 * q i * q j := by
  have sy : ∀ i j, Kq M.1 i j = Kq M.1 j i := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have sq := PT4.Jo.Kq_sq M
  have tr : Kq M.1 0 0 + Kq M.1 1 1 + Kq M.1 2 2 + Kq M.1 3 3 = 4 := by simp [Kq]; ring
  have a : ∀ i, ∑ j, Kq M.1 i j * q j = 4 * q i := fun i => congrFun h i
  have sum : ∑ i, ∑ j, (nq q * Kq M.1 i j - 4 * q i * q j) ^ 2 = 0 := by
    have s1 : ∑ i, ∑ j, Kq M.1 i j ^ 2 = 16 := by
      have : ∀ i, ∑ j, Kq M.1 i j ^ 2 = 4 * Kq M.1 i i := fun i => by
        rw [← sq i i, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [sy j i, pow_two]
      simp only [this]; rw [Fin.sum_univ_four]; linarith
    have s2 : ∑ i, ∑ j, Kq M.1 i j * q i * q j = 4 * nq q := by
      have : ∀ i, ∑ j, Kq M.1 i j * q i * q j = 4 * q i ^ 2 := fun i => by
        rw [show ∑ j, Kq M.1 i j * q i * q j = q i * ∑ j, Kq M.1 i j * q j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, a]; ring
      simp only [this, Fin.sum_univ_four, nq]; ring
    have s3 : ∑ i, ∑ j, (q i * q j) ^ 2 = nq q ^ 2 := by simp only [Fin.sum_univ_four, nq]; ring
    calc _ = nq q ^ 2 * ∑ i, ∑ j, Kq M.1 i j ^ 2 - 8 * nq q * ∑ i, ∑ j, Kq M.1 i j * q i * q j + 16 * ∑ i, ∑ j, (q i * q j) ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [s1, s2, s3]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 sum i (Finset.mem_univ i)) j (Finset.mem_univ j)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

/-- a lift determines the rotation -/
theorem rot_lift (M : SO3) {q : Fin 4 → ℝ} (q0 : q ≠ 0) (h : Kq M.1 *ᵥ q = (4 : ℝ) • q) : M.1 = rot q := by
  have k := kq_rank M h
  have n := (nq_pos q0).ne'
  have e : nq q • M.1 = Pq q := by
    have k00 := k 0 0; have k11 := k 1 1; have k22 := k 2 2; have k33 := k 3 3; have k01 := k 0 1; have k02 := k 0 2; have k03 := k 0 3; have k12 := k 1 2; have k13 := k 1 3; have k23 := k 2 3
    simp [Kq] at k00 k11 k22 k33 k01 k02 k03 k12 k13 k23
    have hn : nq q = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pq] <;> nlinarith
  rw [rot, ← e, smul_smul, inv_mul_cancel₀ n, one_smul]

/-- two lifts of one rotation are proportional -/
theorem lift_par (M : SO3) {q q' : Fin 4 → ℝ} (q0 : q ≠ 0) (q0' : q' ≠ 0) (h : Kq M.1 *ᵥ q = (4 : ℝ) • q) (h' : Kq M.1 *ᵥ q' = (4 : ℝ) • q') :
    q' = ((nq q)⁻¹ * (q ⬝ᵥ q')) • q ∧ q ⬝ᵥ q' ≠ 0 := by
  have k := kq_rank M h
  have n := (nq_pos q0).ne'
  have e : q' = ((nq q)⁻¹ * (q ⬝ᵥ q')) • q := by
    funext i
    have a : ∑ j, Kq M.1 i j * q' j = 4 * q' i := congrFun h' i
    have b : nq q * ∑ j, Kq M.1 i j * q' j = 4 * q i * (q ⬝ᵥ q') := by
      rw [Finset.mul_sum, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, k]; ring
    rw [a] at b
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp; linarith
  exact ⟨e, fun z => q0' (by rw [e, z, mul_zero, zero_smul])⟩

/-- over a compact contractible space each map to the rotations has a lift -/
theorem lift_all {S : Type} [PseudoMetricSpace S] [CompactSpace S] [ContractibleSpace S] (M : C(S, SO3)) : ∃ q : C(S, Qn), (∀ y, Kq (M y).1 *ᵥ (q y).1 = (4 : ℝ) • (q y).1) ∧ ∀ y, M y = Rot (q y) := by
  obtain ⟨q, cq, h⟩ := PT4.Jo.lift M ((id_nullhomotopic S).comp_right M)
  exact ⟨⟨fun y => ⟨q y, (h y).1⟩, Continuous.subtype_mk cq _⟩, fun y => (h y).2, fun y => Subtype.ext (rot_lift _ (h y).1 (h y).2)⟩

instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-! ## Homotopies of non-zero vectors -/

/-- the straight homotopy -/
theorem line {X : Type} [TopologicalSpace X] {f g : C(X, Qn)} (h : ∀ x, ∀ s : I, (1 - (s : ℝ)) • (f x).1 + (s : ℝ) • (g x).1 ≠ 0) : f.Homotopic g := by
  refine ⟨⟨⟨fun x => ⟨(1 - (x.1 : ℝ)) • (f x.2).1 + (x.1 : ℝ) • (g x.2).1, h x.2 x.1⟩, Continuous.subtype_mk (by fun_prop) _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩ <;> simp

/-- two near vectors -/
theorem near {a b : Fin 4 → ℝ} (h : ‖b - a‖ < ‖a‖) (s : I) : (1 - (s : ℝ)) • a + (s : ℝ) • b ≠ 0 := fun e => by
  have : a = -((s : ℝ) • (b - a)) := by
    have : a + (s : ℝ) • (b - a) = 0 := by rw [← e]; module
    exact eq_neg_of_add_eq_zero_left this
  have n : ‖a‖ ≤ ‖b - a‖ := by
    conv_lhs => rw [this]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  exact absurd h (not_lt.2 n)

theorem ray {a v : Fin 4 → ℝ} (a0 : a ≠ 0) (h : ∀ r : ℝ, r • a ≠ v) (s : I) : (1 - (s : ℝ)) • a + (s : ℝ) • (-v) ≠ 0 := fun e => by
  have e' : (s : ℝ) • v = (1 - (s : ℝ)) • a := by
    rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at e; exact e.symm
  by_cases s0 : (s : ℝ) = 0
  · rw [s0, zero_smul, sub_zero, one_smul] at e'; exact a0 e'.symm
  · exact h ((s : ℝ)⁻¹ * (1 - s)) (by rw [mul_smul, ← e', smul_smul, inv_mul_cancel₀ s0, one_smul])

/-- a compact space: the values of a map to the non-zero vectors stay away from `0` -/
theorem away {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X, Qn)) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ ‖(f x).1‖ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, one_pos, fun x => (h.false x).elim⟩
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_norm.comp (continuous_subtype_val.comp f.continuous)).continuousOn
    exact ⟨_, norm_pos_iff.2 (f x).2, fun y => hx (Set.mem_univ y)⟩

/-! ## The non-zero vectors of `ℝ⁴`: loops and spheres -/

/-- Two paths of non-zero vectors of `ℝ⁴` with the same ends are homotopic. Proof: move them to polynomial paths; the cones over these, and over the segments between them, do not fill `ℝ⁴`. -/
theorem paths_homotopic {x y : Qn} (P Q : Path x y) : P.Homotopic Q := by
  -- a differentiable path near a given one
  have ap : ∀ P : Path x y, ∃ p : ℝ → Fin 4 → ℝ, Differentiable ℝ p ∧ p 0 = x.1 ∧ p 1 = y.1 ∧ ∀ t : I, ‖p t - (P t).1‖ < ‖(P t).1‖ := by
    intro P
    obtain ⟨δ, d0, hd⟩ := away P.toContinuousMap
    have c : ∀ i, Continuous fun t : ℝ => (P.extend t).1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp P.continuous_extend)
    choose q hq using fun i => exists_polynomial_near_of_continuousOn 0 1 _ (c i).continuousOn (δ / 4) (by positivity)
    have q0 : ∀ i, |(q i).eval 0 - x.1 i| < δ / 4 := fun i => by have := hq i 0 (by simp); rwa [P.extend_zero] at this
    have q1 : ∀ i, |(q i).eval 1 - y.1 i| < δ / 4 := fun i => by have := hq i 1 (by simp); rwa [P.extend_one] at this
    refine ⟨fun t i => (q i).eval t + (1 - t) * (x.1 i - (q i).eval 0) + t * (y.1 i - (q i).eval 1), ?_, funext fun i => by simp, funext fun i => by simp, fun t => ?_⟩
    · exact differentiable_pi.2 fun i => by
        have := (q i).differentiable
        fun_prop
    · refine lt_of_lt_of_le ((pi_norm_lt_iff d0).2 fun i => ?_) (hd t)
      have h := hq i t t.2
      rw [P.extend_apply t.2] at h
      have t0 := t.2.1; have t1 := t.2.2
      have a := q0 i; have b := q1 i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have h1 : |(1 - (t : ℝ)) * (x.1 i - (q i).eval 0)| ≤ δ / 4 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (t : ℝ)), abs_sub_comm]; nlinarith [abs_nonneg ((q i).eval 0 - x.1 i)]
      have h2 : |(t : ℝ) * (y.1 i - (q i).eval 1)| ≤ δ / 4 := by
        rw [abs_mul, abs_of_nonneg t0, abs_sub_comm]; nlinarith [abs_nonneg ((q i).eval 1 - y.1 i)]
      rw [abs_lt] at h ⊢; rw [abs_le] at h1 h2
      constructor <;> simp only [] <;> linarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2]
  obtain ⟨p, dp, p0, p1, hp⟩ := ap P
  obtain ⟨q, dq, q0, q1, hq⟩ := ap Q
  -- a vector v outside the cones
  let F : ℝ × ℝ × ℝ → Fin 4 → ℝ := fun z => z.1 • ((1 - z.2.1) • p z.2.2 + z.2.1 • q z.2.2)
  have dF : Differentiable ℝ F := by
    have a : Differentiable ℝ fun z : ℝ × ℝ × ℝ => p z.2.2 := dp.comp (differentiable_snd.comp differentiable_snd)
    have b : Differentiable ℝ fun z : ℝ × ℝ × ℝ => q z.2.2 := dq.comp (differentiable_snd.comp differentiable_snd)
    have c : Differentiable ℝ fun z : ℝ × ℝ × ℝ => z.2.1 := differentiable_fst.comp differentiable_snd
    have d : Differentiable ℝ fun z : ℝ × ℝ × ℝ => 1 - z.2.1 := (differentiable_const (1 : ℝ)).sub c
    exact differentiable_fst.smul ((d.smul a).add (c.smul b))
  obtain ⟨v, hv⟩ := (dF.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  have hv : ∀ z, F z ≠ v := fun z e => hv ⟨z, e⟩
  have v0 : v ≠ 0 := fun e => hv (0, 0, 0) (by simp [F, e])
  -- the vectors that are not on the ray of v
  let Y : Set (Fin 4 → ℝ) := {z | ∀ r : ℝ, 0 ≤ r → z ≠ r • v}
  have Y0 : ∀ z ∈ Y, z ≠ 0 := fun z hz e => hz 0 le_rfl (by rw [e, zero_smul])
  have st : StarConvex ℝ (-v) Y := by
    intro z hz a b a0 b0 ab r r0 e
    have e' : b • z = (r + a) • v := by rw [add_smul, ← e]; module
    rcases b0.eq_or_lt with h | h
    · rw [← h, zero_smul] at e'
      have : r + a ≠ 0 := by have : a = 1 := by linarith
                             linarith
      exact (smul_ne_zero this v0) e'.symm
    · exact hz (b⁻¹ * (r + a)) (by positivity) (by rw [mul_smul, ← e', smul_smul, inv_mul_cancel₀ h.ne', one_smul])
  have cY : ContractibleSpace Y := st.contractibleSpace ⟨-v, fun r r0 e => by
    have : (r + 1) • v = 0 := by rw [add_smul, ← e]; module
    exact smul_ne_zero (by linarith) v0 this⟩
  have pn : ∀ t : I, p t ≠ 0 := fun t e => by have := hp t; rw [e, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have qn : ∀ t : I, q t ≠ 0 := fun t e => by have := hq t; rw [e, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have inY : ∀ {z : Fin 4 → ℝ}, z ≠ 0 → (∀ r : ℝ, r • z ≠ v) → z ∈ Y := fun {z} z0 h r r0 e => by
    have : r ≠ 0 := fun r1 => z0 (by rw [e, r1, zero_smul])
    exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ this, one_smul])
  have pY : ∀ t : I, p t ∈ Y := fun t => inY (pn t) fun r e => hv (r, 0, t) (by simp [F, e])
  have qY : ∀ t : I, q t ∈ Y := fun t => inY (qn t) fun r e => hv (r, 1, t) (by simp [F, e])
  let x' : Y := ⟨x.1, p0 ▸ pY 0⟩
  let y' : Y := ⟨y.1, p1 ▸ pY 1⟩
  let p' : Path x' y' := ⟨⟨fun t => ⟨p t, pY t⟩, Continuous.subtype_mk (dp.continuous.comp continuous_subtype_val) _⟩, Subtype.ext p0, Subtype.ext p1⟩
  let q' : Path x' y' := ⟨⟨fun t => ⟨q t, qY t⟩, Continuous.subtype_mk (dq.continuous.comp continuous_subtype_val) _⟩, Subtype.ext q0, Subtype.ext q1⟩
  let j : C(Y, Qn) := ⟨fun z => ⟨z.1, Y0 _ z.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let P' : Path x y := ⟨⟨fun t => ⟨p t, pn t⟩, Continuous.subtype_mk (dp.continuous.comp continuous_subtype_val) _⟩, Subtype.ext p0, Subtype.ext p1⟩
  let Q' : Path x y := ⟨⟨fun t => ⟨q t, qn t⟩, Continuous.subtype_mk (dq.continuous.comp continuous_subtype_val) _⟩, Subtype.ext q0, Subtype.ext q1⟩
  have mid : P'.Homotopic Q' := by
    have h : (p'.map j.continuous).Homotopic (q'.map j.continuous) := (SimplyConnectedSpace.paths_homotopic p' q').map j
    exact h
  have ends : ∀ (P : Path x y) (p : ℝ → Fin 4 → ℝ) (dp : Differentiable ℝ p) (p0 : p 0 = x.1) (p1 : p 1 = y.1) (hp : ∀ t : I, ‖p t - (P t).1‖ < ‖(P t).1‖) (P' : Path x y), (∀ t, (P' t).1 = p t) → P.Homotopic P' := by
    intro P p dp p0 p1 hp P' e
    refine ⟨⟨⟨⟨fun z => ⟨(1 - (z.1 : ℝ)) • (P z.2).1 + (z.1 : ℝ) • (P' z.2).1, near (by rw [e]; exact hp _) _⟩, Continuous.subtype_mk (by fun_prop) _⟩, fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩, fun s t ht => Subtype.ext ?_⟩⟩
    · simp
    · simp
    · rcases ht with rfl | rfl
      · show (1 - (s : ℝ)) • (P 0).1 + (s : ℝ) • (P' 0).1 = (P 0).1
        rw [P.source, P'.source]; module
      · show (1 - (s : ℝ)) • (P 1).1 + (s : ℝ) • (P' 1).1 = (P 1).1
        rw [P.target, P'.target]; module
  exact ((ends P p dp p0 p1 hp P' fun _ => rfl).trans mid).trans (ends Q q dq q0 q1 hq Q' fun _ => rfl).symm

/-- Each map from the sphere `S²` to the non-zero vectors of `ℝ⁴` is homotopic to a constant. -/
theorem sphere_null (f : C(sphere, Qn)) : f.Nullhomotopic := by
  have : CompactSpace sphere := isCompact_iff_compactSpace.1 sphere_compact
  obtain ⟨δ, d0, hd⟩ := away f
  choose P hP using fun i => PT4.Jg.near_poly sphere_compact (f := fun u => (f u).1 i) ((continuous_apply i).comp (continuous_subtype_val.comp f.continuous)) (half_pos d0)
  let p : (Fin 3 → ℝ) → Fin 4 → ℝ := fun x i => MvPolynomial.aeval x (P i)
  have dp : Differentiable ℝ p := differentiable_pi.2 fun i => by
    have : ∀ P : MvPolynomial (Fin 3) ℚ, Differentiable ℝ fun x : Fin 3 → ℝ => (MvPolynomial.aeval x P : ℝ) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p n hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (differentiable_apply n)
    exact this (P i)
  have hp : ∀ u : sphere, ‖p u.1 - (f u).1‖ < ‖(f u).1‖ := fun u =>
    lt_of_lt_of_le ((pi_norm_lt_iff d0).2 fun i => (hP i u).trans (half_lt_self d0)) (hd u)
  have pn : ∀ u : sphere, p u.1 ≠ 0 := fun u e => by have := hp u; rw [e, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  let g : ℝ × ℝ → Fin 3 → ℝ := fun z => ![Real.cos z.2 * Real.cos z.1, Real.cos z.2 * Real.sin z.1, Real.sin z.2]
  have dg : Differentiable ℝ g := differentiable_pi.2 fun i => by fin_cases i <;> simp [g] <;> fun_prop
  have gs : ∀ u : sphere, ∃ z, g z = u.1 := fun u => by
    have h : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := u.2
    have ex : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ t, Real.cos t = a ∧ Real.sin t = b := fun a b h => by
      have n : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, show a * a + b * b = 1 by linarith, Real.sqrt_one]
      have n0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun e => by rw [e, norm_zero] at n; exact zero_ne_one n
      exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg n0, n, div_one], by rw [Complex.sin_arg, n, div_one]⟩
    let c := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    have c2 : c ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨φ, h1, h2⟩ := ex c (u.1 2) (by rw [c2, h])
    by_cases c0 : c = 0
    · have a : u.1 0 = 0 := by rw [c0] at c2; nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
      have b : u.1 1 = 0 := by rw [c0] at c2; nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
      exact ⟨(0, φ), funext fun i => by fin_cases i <;> simp [g, h1, h2, c0, a, b]⟩
    · obtain ⟨θ, h3, h4⟩ := ex (u.1 0 / c) (u.1 1 / c) (by rw [div_pow, div_pow, ← add_div, ← c2, div_self (pow_ne_zero 2 c0)])
      exact ⟨(θ, φ), funext fun i => by fin_cases i <;> simp [g, h1, h2, h3, h4, mul_div_cancel₀ _ c0]⟩
  let F : ℝ × ℝ × ℝ → Fin 4 → ℝ := fun z => z.1 • p (g z.2)
  have dF : Differentiable ℝ F := by
    have a : Differentiable ℝ fun z : ℝ × ℝ × ℝ => p (g z.2) := dp.comp (dg.comp differentiable_snd)
    exact differentiable_fst.smul a
  obtain ⟨v, hv⟩ := (dF.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  have hv : ∀ z, F z ≠ v := fun z e => hv ⟨z, e⟩
  have v0 : v ≠ 0 := fun e => hv (0, 0, 0) (by simp [F, e])
  let f' : C(sphere, Qn) := ⟨fun u => ⟨p u.1, pn u⟩, Continuous.subtype_mk (dp.continuous.comp continuous_subtype_val) _⟩
  have h1 : f.Homotopic f' := line fun u s => near (hp u) s
  have h2 : f'.Homotopic (ContinuousMap.const _ ⟨-v, neg_ne_zero.2 v0⟩) := line fun u s => ray (pn u) (fun r e => by
    obtain ⟨z, hz⟩ := gs u
    exact hv (r, z) (by show r • p (g z) = v; rw [hz]; exact e)) s
  exact ⟨_, h1.trans h2⟩

/-! ## The loops of rotations -/

/-- the quaternion `(s, 0, 0, 0)` -/
def e4 (s : ℝ) (h : s ≠ 0) : Qn := ⟨![s, 0, 0, 0], fun e => h (congrFun e 0)⟩

theorem kq_one {q : Fin 4 → ℝ} (h : Kq (1 : SO3).1 *ᵥ q = (4 : ℝ) • q) : q = ![q 0, 0, 0, 0] := by
  have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [Kq, mulVec, dotProduct, Fin.sum_univ_four] at h1 h2 h3
  funext i; fin_cases i <;> simp [h1, h2, h3]

theorem kq_smul {K : Matrix (Fin 4) (Fin 4) ℝ} {q : Fin 4 → ℝ} (h : K *ᵥ q = (4 : ℝ) • q) (t : ℝ) : K *ᵥ (t • q) = (4 : ℝ) • (t • q) := by
  rw [mulVec_smul, h, smul_comm]

/-- a loop of rotations at `1` comes from a path of quaternions from `1` to `1` or from `1` to `-1` -/
theorem loop_lift (γ : Path (1 : SO3) 1) : ∃ (s : ℝ) (hs : s ≠ 0) (Q : Path (e4 1 one_ne_zero) (e4 s hs)), (s = 1 ∨ s = -1) ∧ ∀ t, γ t = Rot (Q t) := by
  obtain ⟨q, k, h⟩ := lift_all γ.toContinuousMap
  have k0 := kq_one (q := (q 0).1) (by have := k 0; rwa [show γ.toContinuousMap 0 = 1 from γ.source] at this)
  have k1 := kq_one (q := (q 1).1) (by have := k 1; rwa [show γ.toContinuousMap 1 = 1 from γ.target] at this)
  have a0 : (q 0).1 0 ≠ 0 := fun e => (q 0).2 (by rw [k0, e]; funext i; fin_cases i <;> rfl)
  have a1 : (q 1).1 0 ≠ 0 := fun e => (q 1).2 (by rw [k1, e]; funext i; fin_cases i <;> rfl)
  let m := ((q 0).1 0)⁻¹ * (q 1).1 0
  have m0 : m ≠ 0 := mul_ne_zero (inv_ne_zero a0) a1
  have am : 0 < |m|⁻¹ := inv_pos.2 (abs_pos.2 m0)
  let c : I → ℝ := fun t => ((1 - (t : ℝ)) + t * |m|⁻¹) * ((q 0).1 0)⁻¹
  have c0 : ∀ t, c t ≠ 0 := fun t => mul_ne_zero (by
    have t0 := t.2.1; have t1 := t.2.2
    rcases t0.eq_or_lt with e | e
    · rw [← e]; norm_num
    · have := mul_pos e am; linarith) (inv_ne_zero a0)
  have hs : m * |m|⁻¹ ≠ 0 := mul_ne_zero m0 am.ne'
  refine ⟨m * |m|⁻¹, hs, ⟨⟨fun t => ⟨c t • (q t).1, smul_ne_zero (c0 t) (q t).2⟩, Continuous.subtype_mk ?_ _⟩, Subtype.ext ?_, Subtype.ext ?_⟩, ?_, fun t => ?_⟩
  · have : Continuous c := by fun_prop
    exact this.smul (continuous_subtype_val.comp q.continuous)
  · show c 0 • (q 0).1 = ![1, 0, 0, 0]
    rw [k0]; funext i; fin_cases i <;> simp [c, a0]
  · show c 1 • (q 1).1 = ![m * |m|⁻¹, 0, 0, 0]
    rw [k1]; funext i; fin_cases i <;> simp [c, m]; ring
  · rcases abs_cases m with ⟨e, -⟩ | ⟨e, -⟩
    · left; rw [e, mul_inv_cancel₀ m0]
    · right; rw [e, inv_neg, mul_neg, mul_inv_cancel₀ m0]
  · refine (h t).trans (Subtype.ext ?_)
    exact (rot_smul _ (c0 t)).symm

/-- two loops of rotations whose quaternion paths have the same ends are homotopic -/
theorem loops_same {x y : Qn} {P Q : Path x y} {γ γ' : Path (1 : SO3) 1} (h : ∀ t, γ t = Rot (P t)) (h' : ∀ t, γ' t = Rot (Q t)) : γ.Homotopic γ' := by
  obtain ⟨H⟩ := paths_homotopic P Q
  refine ⟨⟨⟨⟨fun z => Rot (H z), Rot.continuous.comp H.continuous⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · show Rot (H (0, t)) = γ t
    rw [H.apply_zero, h]; rfl
  · show Rot (H (1, t)) = γ' t
    rw [H.apply_one, h']; rfl
  · show Rot (H (s, t)) = γ t
    rcases ht with rfl | rfl
    · rw [h, H.source, P.source]
    · rw [h, H.target, P.target]

/-- The loop `M(u, w)` in `SO(3)`, once around the circle: at the time `t` the point is `(u, w) = (cos 2πt, sin 2πt)`. -/
noncomputable def turn : Path (1 : SO3) 1 where
  toFun t := ⟨M (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)), PT4.Jo.Rx_mem (by have := Real.cos_sq_add_sin_sq (2 * Real.pi * t); linarith)⟩
  continuous_toFun := Continuous.subtype_mk (M_cont (by fun_prop) (by fun_prop)) _
  source' := Subtype.ext (by simp [M_one])
  target' := Subtype.ext (by simp [M_one])

/-- the quaternion path of the full turn -/
noncomputable def halfTurn : Path (e4 1 one_ne_zero) (e4 (-1) (by norm_num)) where
  toFun t := ⟨![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0], fun e => by
    have a : Real.cos (Real.pi * t) = 0 := congrFun e 0
    have b : Real.sin (Real.pi * t) = 0 := congrFun e 1
    have := Real.cos_sq_add_sin_sq (Real.pi * t); rw [a, b] at this; norm_num at this⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) _
  source' := Subtype.ext (by simp [e4])
  target' := Subtype.ext (by simp [e4])

theorem turn_lift (t : I) : turn t = Rot (halfTurn t) := Subtype.ext (by
  show M (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) = rot ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0]
  have h := Real.cos_sq_add_sin_sq (Real.pi * t)
  have n : nq ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0] = 1 := by simp [nq, h]
  rw [rot, n, inv_one, one_smul, mul_assoc, Real.cos_two_mul, Real.sin_two_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Pq] <;> linarith)

/-- each loop of rotations at `1` is homotopic to the constant loop or to the full turn -/
theorem loop_cases (γ : Path (1 : SO3) 1) : γ.Homotopic (Path.refl 1) ∨ γ.Homotopic turn := by
  obtain ⟨s, hs, Q, rfl | rfl, h⟩ := loop_lift γ
  · refine Or.inl (loops_same (P := Q) (Q := Path.refl _) h fun t => Subtype.ext ?_)
    show (1 : Matrix (Fin 3) (Fin 3) ℝ) = rot ![1, 0, 0, 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, nq, Pq]
  · exact Or.inr (loops_same (P := Q) (Q := halfTurn) h turn_lift)

/-- the full turn is not homotopic to the constant loop -/
theorem turn_not : ¬ turn.Homotopic (Path.refl 1) := by
  rintro ⟨H⟩
  let F : C(I × I, SO3) := ⟨fun z => H z, H.continuous⟩
  obtain ⟨q, k, -⟩ := lift_all F
  -- on three sides of the square the rotation is `1`
  have one : ∀ z : I × I, F z = 1 → (q z).1 = ![(q z).1 0, 0, 0, 0] ∧ (q z).1 0 ≠ 0 := fun z hz => by
    have a := kq_one (q := (q z).1) (by have := k z; rwa [hz] at this)
    exact ⟨a, fun e => (q z).2 (by rw [a, e]; funext i; fin_cases i <;> rfl)⟩
  have qc : ∀ i, Continuous fun z => (q z).1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp q.continuous)
  have sign : ∀ {g : I → ℝ}, Continuous g → (∀ t, g t ≠ 0) → 0 < g 0 * g 1 := fun {g} cg g0 => by
    by_contra n
    have z : (0 : ℝ) ∈ Set.range g := by
      rcases lt_or_gt_of_ne (g0 0) with a | a
      · have b : 0 < g 1 := by rcases lt_or_gt_of_ne (g0 1) with b | b
                               · exact absurd (mul_pos_of_neg_of_neg a b) n
                               · exact b
        exact mem_range_of_exists_le_of_exists_ge cg ⟨0, a.le⟩ ⟨1, b.le⟩
      · have b : g 1 < 0 := by rcases lt_or_gt_of_ne (g0 1) with b | b
                               · exact b
                               · exact absurd (mul_pos a b) n
        exact mem_range_of_exists_le_of_exists_ge cg ⟨1, b.le⟩ ⟨0, a.le⟩
    obtain ⟨t, ht⟩ := z; exact g0 t ht
  have s1 := sign (g := fun s => (q (s, 0)).1 0) ((qc 0).comp (by fun_prop)) fun s => (one (s, 0) (H.source s)).2
  have s2 := sign (g := fun s => (q (s, 1)).1 0) ((qc 0).comp (by fun_prop)) fun s => (one (s, 1) (H.target s)).2
  have s3 := sign (g := fun t => (q (1, t)).1 0) ((qc 0).comp (by fun_prop)) fun t => (one (1, t) (H.apply_one t)).2
  -- on the fourth side it is the full turn
  have kt : ∀ t : I, Kq (turn t).1 *ᵥ ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0] = (4 : ℝ) • ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0, 0] := fun t => by
    show Kq (M (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))) *ᵥ _ = _
    have h := Real.cos_sq_add_sin_sq (Real.pi * t)
    rw [mul_assoc, Real.cos_two_mul, Real.sin_two_mul]
    funext i; fin_cases i <;> simp [Kq, M, mulVec, dotProduct, Fin.sum_univ_four]
    · first | ring1 | linear_combination 4 * Real.cos (Real.pi * t) * h
    · first | ring1 | linear_combination 4 * Real.sin (Real.pi * t) * h
  have s4 := sign (g := fun t => (halfTurn t).1 ⬝ᵥ (q (0, t)).1) (by
      have a : ∀ i, Continuous fun t : I => (halfTurn t).1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp halfTurn.continuous)
      have b : ∀ i, Continuous fun t : I => (q (0, t)).1 i := fun i => (qc i).comp (by fun_prop)
      exact continuous_finsetSum _ fun i _ => (a i).mul (b i)) fun t =>
    (lift_par (turn t) (halfTurn t).2 (q (0, t)).2 (kt t) (by have := k (0, t); rwa [show F (0, t) = turn t from H.apply_zero t] at this)).2
  have e0 : (halfTurn 0).1 ⬝ᵥ (q (0, 0)).1 = (q (0, 0)).1 0 := by rw [halfTurn.source]; simp [e4, dotProduct, Fin.sum_univ_four]
  have e1 : (halfTurn 1).1 ⬝ᵥ (q (0, 1)).1 = -(q (0, 1)).1 0 := by rw [halfTurn.target]; simp [e4, dotProduct, Fin.sum_univ_four]
  simp only [e0, e1] at s4
  nlinarith [mul_pos (mul_pos s1 s2) (mul_pos s3 s4), sq_nonneg ((q (0, 0)).1 0 * (q (0, 1)).1 0 * (q (1, 0)).1 0 * (q (1, 1)).1 0)]

/-- **The loop `M(u, w)` generates `π₁(SO(3)) = ℤ/2`**: there is an isomorphism of the fundamental group of `SO(3)` with `ℤ/2` that takes the class of the full turn to the generator. -/
theorem fundamentalGroup_rotations : ∃ e : FundamentalGroup SO3 1 ≃* Multiplicative (ZMod 2), e (FundamentalGroup.fromPath ⟦turn⟧) = Multiplicative.ofAdd 1 := by
  classical
  set g₀ : FundamentalGroup SO3 1 := FundamentalGroup.fromPath ⟦turn⟧ with hg
  have two : ∀ g : FundamentalGroup SO3 1, g = 1 ∨ g = g₀ := fun g => by
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    have e : g = FundamentalGroup.fromPath ⟦γ⟧ := by rw [hγ]
    rw [e]
    exact (loop_cases γ).imp (fun h => congrArg FundamentalGroup.fromPath (Quotient.sound h)) fun h => congrArg FundamentalGroup.fromPath (Quotient.sound h)
  have ne : g₀ ≠ 1 := fun h => turn_not (Quotient.exact (congrArg FundamentalGroup.toPath h))
  have sq : g₀ * g₀ = 1 := (two _).resolve_right fun h => ne (mul_eq_left.1 h)
  refine ⟨{ toFun := fun g => if g = 1 then 1 else Multiplicative.ofAdd 1, invFun := fun a => if a = 1 then 1 else g₀, left_inv := fun g => ?_, right_inv := fun a => ?_, map_mul' := fun g h => ?_ }, ?_⟩
  · have n : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases two g with rfl | e
    · simp
    · rw [e]; simp [ne]
  · have n : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have all : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    rcases all a with rfl | rfl <;> simp [ne]
  · have q : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases two g with e | e <;> rcases two h with e' | e' <;> rw [e, e'] <;> simp only [one_mul, mul_one, sq, ne, ite_true, ite_false, q]
  · show (if g₀ = 1 then _ else _) = _
    rw [ite_eq_right ne]

/-- **`π₂(SO(3)) = 0`**: each continuous map from the sphere `S²` to `SO(3)` is homotopic to a constant. -/
theorem sphere_rotations_null (f : C(sphere, SO3)) : f.Nullhomotopic := by
  let X := {u : Fin 3 → ℝ // u ∈ sphere ∧ 0 ≤ u 2}
  have cX : ContractibleSpace X := half_sphere_contractible
  have kX : CompactSpace X := isCompact_iff_compactSpace.1 (sphere_compact.inter_right (isClosed_le continuous_const (continuous_apply 2)))
  have cr : ∀ i, Continuous fun u : X => u.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  have cs : ∀ i, Continuous fun u : sphere => u.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  have sq : ∀ u : sphere, u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := fun u => u.2
  -- the two halves, both over the upper half
  let a : C(X, sphere) := ⟨fun u => ⟨u.1, u.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have bm : ∀ u : X, ![u.1 0, u.1 1, -u.1 2] ∈ sphere := fun u => by
    have h : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := u.2.1
    show u.1 0 ^ 2 + u.1 1 ^ 2 + (-u.1 2) ^ 2 = 1; rw [neg_sq]; exact h
  have rm : ∀ u : sphere, ![u.1 0, u.1 1, |u.1 2|] ∈ sphere ∧ 0 ≤ (![u.1 0, u.1 1, |u.1 2|] : Fin 3 → ℝ) 2 := fun u =>
    ⟨by show u.1 0 ^ 2 + u.1 1 ^ 2 + |u.1 2| ^ 2 = 1; rw [sq_abs]; exact sq u, abs_nonneg _⟩
  let b : C(X, sphere) := ⟨fun u => ⟨![u.1 0, u.1 1, -u.1 2], bm u⟩,
    Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [cr 0, cr 1, (cr 2).neg]) _⟩
  let ρ : C(sphere, X) := ⟨fun u => ⟨![u.1 0, u.1 1, |u.1 2|], rm u⟩,
    Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [cs 0, cs 1, (cs 2).abs]) _⟩
  have ra : ∀ u : sphere, 0 ≤ u.1 2 → a (ρ u) = u := fun u h => Subtype.ext (by funext i; fin_cases i <;> simp [a, ρ, abs_of_nonneg h])
  have rb : ∀ u : sphere, u.1 2 ≤ 0 → b (ρ u) = u := fun u h => Subtype.ext (by funext i; fin_cases i <;> simp [b, ρ, abs_of_nonpos h])
  obtain ⟨p, kp, hp⟩ := lift_all (f.comp a)
  obtain ⟨q, kq, hq⟩ := lift_all (f.comp b)
  -- on the common circle the two lifts are proportional, with one sign
  let g : ℝ → ℝ := fun θ => (p (ρ (equator ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ⟩))).1 ⬝ᵥ (q (ρ (equator ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ⟩))).1
  have E : ∀ y : circle, (equator y).1 2 = 0 := fun y => rfl
  have par : ∀ y : circle, (q (ρ (equator y))).1 = ((nq (p (ρ (equator y))).1)⁻¹ * ((p (ρ (equator y))).1 ⬝ᵥ (q (ρ (equator y))).1)) • (p (ρ (equator y))).1 ∧ (p (ρ (equator y))).1 ⬝ᵥ (q (ρ (equator y))).1 ≠ 0 := fun y => by
    refine lift_par (f (equator y)) (p _).2 (q _).2 ?_ ?_
    · have := kp (ρ (equator y)); rwa [ContinuousMap.comp_apply, ra _ (E y).ge] at this
    · have := kq (ρ (equator y)); rwa [ContinuousMap.comp_apply, rb _ (E y).le] at this
  have cg : Continuous g := by
    have c : Continuous fun θ : ℝ => ρ (equator ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ⟩) :=
      ρ.continuous.comp (equator_cont.comp (Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [Real.continuous_cos, Real.continuous_sin]) _))
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_subtype_val.comp (p.continuous.comp c))).mul ((continuous_apply i).comp (continuous_subtype_val.comp (q.continuous.comp c)))
  have g0 : ∀ θ, g θ ≠ 0 := fun θ => (par _).2
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ θ, 0 < ε * g θ := by
    have key : ∀ θ, 0 < g 0 * g θ := fun θ => by
      by_contra n
      have z : (0 : ℝ) ∈ Set.range g := by
        rcases lt_or_gt_of_ne (g0 0) with a | a
        · have b : 0 < g θ := by rcases lt_or_gt_of_ne (g0 θ) with b | b
                                 · exact absurd (mul_pos_of_neg_of_neg a b) n
                                 · exact b
          exact mem_range_of_exists_le_of_exists_ge cg ⟨0, a.le⟩ ⟨θ, b.le⟩
        · have b : g θ < 0 := by rcases lt_or_gt_of_ne (g0 θ) with b | b
                                 · exact b
                                 · exact absurd (mul_pos a b) n
          exact mem_range_of_exists_le_of_exists_ge cg ⟨θ, b.le⟩ ⟨0, a.le⟩
      obtain ⟨t, ht⟩ := z; exact g0 t ht
    exact ⟨g 0, g0 0, key⟩
  -- unit lifts
  have nr : ∀ x : Qn, 0 < (Real.sqrt (nq x.1))⁻¹ := fun x => inv_pos.2 (Real.sqrt_pos.2 (nq_pos x.2))
  have nc : Continuous fun x : Qn => (Real.sqrt (nq x.1))⁻¹ • x.1 := by
    have c : ∀ i, Continuous fun q : Qn => q.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    have n : Continuous fun q : Qn => nq q.1 := ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).add ((c 3).pow 2)
    exact (n.sqrt.inv₀ fun x => (Real.sqrt_pos.2 (nq_pos x.2)).ne').smul continuous_subtype_val
  have nq_s : ∀ (t : ℝ) (x : Fin 4 → ℝ), nq (t • x) = t ^ 2 * nq x := fun t x => by simp [nq]; ring
  let sg : ℝ := ε * |ε|⁻¹
  have sg0 : sg ≠ 0 := mul_ne_zero ε0 (inv_ne_zero (abs_ne_zero.2 ε0))
  let P : sphere → Fin 4 → ℝ := fun u => (Real.sqrt (nq (p (ρ u)).1))⁻¹ • (p (ρ u)).1
  let Q : sphere → Fin 4 → ℝ := fun u => sg • ((Real.sqrt (nq (q (ρ u)).1))⁻¹ • (q (ρ u)).1)
  have cP : Continuous P := nc.comp (p.continuous.comp ρ.continuous)
  have cQ : Continuous Q := (nc.comp (q.continuous.comp ρ.continuous)).const_smul sg
  have eq : ∀ u : sphere, 0 = u.1 2 → P u = Q u := fun u h => by
    have hu : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by have := sq u; rw [← h] at this; linarith
    obtain ⟨θ, h1, h2⟩ : ∃ θ, Real.cos θ = u.1 0 ∧ Real.sin θ = u.1 1 := by
      have n : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, show u.1 0 * u.1 0 + u.1 1 * u.1 1 = 1 by linarith, Real.sqrt_one]
      have n0 : (⟨u.1 0, u.1 1⟩ : ℂ) ≠ 0 := fun e => by rw [e, norm_zero] at n; exact zero_ne_one n
      exact ⟨Complex.arg ⟨u.1 0, u.1 1⟩, by rw [Complex.cos_arg n0, n, div_one], by rw [Complex.sin_arg, n, div_one]⟩
    have ue : u = equator ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ⟩ := Subtype.ext (by funext i; fin_cases i <;> simp [equator, h1, h2, ← h])
    have pa := (par ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ⟩).1
    have ps := hε θ
    rw [← ue] at pa
    have gd : g θ = (p (ρ u)).1 ⬝ᵥ (q (ρ u)).1 := by rw [ue]
    rw [← gd] at pa
    have n1 := nq_pos (p (ρ u)).2
    show (Real.sqrt (nq (p (ρ u)).1))⁻¹ • (p (ρ u)).1 = sg • ((Real.sqrt (nq (q (ρ u)).1))⁻¹ • (q (ρ u)).1)
    rw [pa, nq_s, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (inv_pos.2 n1), smul_smul, smul_smul]
    congr 1
    have x1 := Real.sqrt_pos.2 n1
    have x2 : sg * g θ = |g θ| := by
      rcases lt_or_gt_of_ne ε0 with a | a
      · have : g θ < 0 := by by_contra t; exact absurd ps (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg a.le (not_lt.1 t)))
        simp only [sg]; rw [abs_of_neg a, abs_of_neg this, inv_neg, mul_neg, mul_inv_cancel₀ ε0]; ring
      · have : 0 < g θ := by by_contra t; exact absurd ps (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos a.le (not_lt.1 t)))
        simp only [sg]; rw [abs_of_pos a, abs_of_pos this, mul_inv_cancel₀ ε0, one_mul]
    have x3 : |g θ| ≠ 0 := abs_ne_zero.2 (g0 θ)
    rw [show sg * ((nq (p (ρ u)).1)⁻¹ * |g θ| * Real.sqrt (nq (p (ρ u)).1))⁻¹ * ((nq (p (ρ u)).1)⁻¹ * g θ) = ((nq (p (ρ u)).1)⁻¹ * |g θ| * Real.sqrt (nq (p (ρ u)).1))⁻¹ * ((nq (p (ρ u)).1)⁻¹ * (sg * g θ)) by ring, x2]
    field_simp
  let L : sphere → Fin 4 → ℝ := fun u => if 0 ≤ u.1 2 then P u else Q u
  have cL : Continuous L := cP.if_le cQ continuous_const (cs 2) eq
  have L0 : ∀ u, L u ≠ 0 := fun u => by
    by_cases h : 0 ≤ u.1 2
    · simp only [L, ite_eq_left h]; exact smul_ne_zero (nr _).ne' (p _).2
    · simp only [L, ite_eq_right h]; exact smul_ne_zero sg0 (smul_ne_zero (nr _).ne' (q _).2)
  have hL : f = Rot.comp ⟨fun u => ⟨L u, L0 u⟩, Continuous.subtype_mk cL _⟩ := ContinuousMap.ext fun u => Subtype.ext (by
    show (f u).1 = rot (L u)
    by_cases h : 0 ≤ u.1 2
    · have := congrArg Subtype.val (hp (ρ u))
      rw [ContinuousMap.comp_apply, ra u h] at this
      simp only [L, ite_eq_left h]; rw [this]; exact (rot_smul _ (nr _).ne').symm
    · have := congrArg Subtype.val (hq (ρ u))
      rw [ContinuousMap.comp_apply, rb u (not_le.1 h).le] at this
      simp only [L, ite_eq_right h]; rw [this]; exact ((rot_smul _ sg0).trans (rot_smul _ (nr _).ne')).symm)
  rw [hL]
  exact (sphere_null _).comp_right Rot

end MarkedFacets.Rotations
