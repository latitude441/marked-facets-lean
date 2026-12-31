/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ThreeSphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two paths of non-zero vectors of ℝ⁴ with the same ends are homotopic (`paths_homotopic` of the library). The map x ↦ x/|x| takes this homotopy to the unit sphere, so the unit sphere is simply connected.
Each rotation of ℝ³ is the rotation of a non-zero quaternion (`lift_all` over one point), hence of a unit quaternion q. If the unit quaternions q and q' give the same matrix, the entries of the matrix and |q| = |q'| = 1 give q_i q_j = q'_i q'_j for all i, j.
With s = Σ q_j q'_j we get q_i = s q'_i and s² = 1, so q' = ±q.
Let R be a compact non-empty basic set in the sphere, and let p be a point of the sphere that is not in R. The vector t y - (1 - t) p is not 0 for y in R and t in [0, 1]: otherwise t = 1 - t and y = p. The matrices of these quaternions are invertible. They are a homotopy from
one constant (t = 0) to the frame map (t = 1). By Theorem F the family over R is realized. Over the whole sphere it is not realized (`three_sphere_not_realized`).

=== FIDELITY
Paper: Example 8.5. The printed text is in `CORRESPONDENCE.md`.
Lean: `three_sphere_family` states all of the first part in one theorem: basic, compact, simply connected, a regular family, D(q)x = q x q⁻¹, each rotation for exactly two points q and -q, not realized. `three_sphere_restricted` states the last sentence, for non-empty subsets.
"Every position that a rotation about its vertex can give" is: every matrix of SO(3).
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `three_sphere_family`: "This family is not realized" SAME; the set-up WEAKER, because it does not say that D(q) is a rotation for each unit quaternion q. That is `conjugation_is_rotation` in ShortSentences.lean (SAME). `conjugation_matrix` SAME: D(q) is the matrix of the conjugation by q. `three_sphere_restricted` SAME.

=== STATEMENTS
`sphere_simply_connected` `rotation_twice` `conjugation_matrix` `three_sphere_family` `three_sphere_restricted`
-/

open Module Matrix Topology unitInterval
open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Rotations

namespace MarkedFacets.Marked

/-- the unit vector of a non-zero vector of `ℝ⁴` -/
noncomputable def unitOf : C(Qn, unitQuaternions) := ⟨fun x => ⟨(Real.sqrt (nq x.1))⁻¹ • x.1, by
    have p := nq_pos x.2
    have h : (Real.sqrt (nq x.1))⁻¹ ^ 2 * nq x.1 = 1 := by rw [inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']
    have e : nq x.1 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 := rfl
    show (_ * x.1 0) ^ 2 + (_ * x.1 1) ^ 2 + (_ * x.1 2) ^ 2 + (_ * x.1 3) ^ 2 = 1
    rw [← h]
    generalize (Real.sqrt (nq x.1))⁻¹ = c
    rw [e]; ring⟩, by
  have c : ∀ i, Continuous fun q : Qn => q.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  have n : Continuous fun q : Qn => nq q.1 := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2) |>.add ((c 3).pow 2)
  exact Continuous.subtype_mk (((Real.continuous_sqrt.comp n).inv₀ fun q => (Real.sqrt_pos.2 (nq_pos q.2)).ne').smul continuous_subtype_val) _⟩

/-- a unit vector as a non-zero vector -/
def inQn : C(unitQuaternions, Qn) := ⟨fun y => ⟨y.1, uq_ne y.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩

theorem unitOf_inQn (y : unitQuaternions) : unitOf (inQn y) = y := Subtype.ext (by
  show (Real.sqrt (nq y.1))⁻¹ • y.1 = y.1
  rw [uq_nq y.2, Real.sqrt_one, inv_one, one_smul])

/-- **The sphere of the unit quaternions is simply connected.** -/
theorem sphere_simply_connected : SimplyConnectedSpace unitQuaternions := by
  have pc : PathConnectedSpace Qn := by
    have : IsPathConnected ({0}ᶜ : Set (Fin 4 → ℝ)) := isPathConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank]; simp) 0
    exact isPathConnected_iff_pathConnectedSpace.1 this
  have sur : Function.Surjective unitOf := fun y => ⟨_, unitOf_inQn y⟩
  have : PathConnectedSpace unitQuaternions := sur.pathConnectedSpace unitOf.continuous
  refine simply_connected_iff_paths_homotopic'.2 ⟨this, fun {x y} P Q => ?_⟩
  have h := (paths_homotopic (P.map inQn.continuous) (Q.map inQn.continuous)).map unitOf
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨F.toContinuousMap, fun t => ?_, fun t => ?_⟩, fun t s hs => ?_⟩⟩
  · exact (F.apply_zero t).trans (unitOf_inQn _)
  · exact (F.apply_one t).trans (unitOf_inQn _)
  · exact (F.eq_fst t hs).trans (unitOf_inQn _)

theorem nq_neg (q : Fin 4 → ℝ) : nq (-q) = nq q := by simp [nq]

theorem Pq_neg (q : Fin 4 → ℝ) : Pq (-q) = Pq q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pq]

/-- **Each rotation comes from exactly two unit quaternions, `q` and `-q`.** -/
theorem rotation_twice {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q ∈ unitQuaternions, q ≠ -q ∧ ∀ q' ∈ unitQuaternions, Pq q' = M ↔ q' = q ∨ q' = -q := by
  obtain ⟨f, -, hf⟩ := lift_all (S := Unit) (ContinuousMap.const _ ⟨M, hM⟩)
  let q := unitOf (f ())
  have e : Pq q.1 = M := by
    have h1 : M = rot (f ()).1 := congrArg Subtype.val (hf ())
    rw [← rot_uq q.2, h1]
    exact rot_smul _ (inv_ne_zero (Real.sqrt_pos.2 (nq_pos (f ()).2)).ne')
  refine ⟨q.1, q.2, fun h => uq_ne q.2 (self_eq_neg.1 h), fun q' h' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨q, hq⟩ := q
    simp only at e ⊢
    rw [← e] at h
    have n : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := hq
    have n' : q' 0 ^ 2 + q' 1 ^ 2 + q' 2 ^ 2 + q' 3 ^ 2 = 1 := h'
    have a := fun i j => congrFun (congrFun h i) j
    have a00 := a 0 0; have a11 := a 1 1; have a22 := a 2 2; have a01 := a 0 1; have a10 := a 1 0; have a02 := a 0 2; have a20 := a 2 0; have a12 := a 1 2; have a21 := a 2 1
    simp [Pq] at a00 a11 a22 a01 a10 a02 a20 a12 a21
    let s := q' 0 * q 0 + q' 1 * q 1 + q' 2 * q 2 + q' 3 * q 3
    have p00 : q' 0 * q' 0 = q 0 * q 0 := by linarith
    have p11 : q' 1 * q' 1 = q 1 * q 1 := by linarith
    have p22 : q' 2 * q' 2 = q 2 * q 2 := by linarith
    have p33 : q' 3 * q' 3 = q 3 * q 3 := by linarith
    have p01 : q' 0 * q' 1 = q 0 * q 1 := by linarith
    have p02 : q' 0 * q' 2 = q 0 * q 2 := by linarith
    have p03 : q' 0 * q' 3 = q 0 * q 3 := by linarith
    have p12 : q' 1 * q' 2 = q 1 * q 2 := by linarith
    have p13 : q' 1 * q' 3 = q 1 * q 3 := by linarith
    have p23 : q' 2 * q' 3 = q 2 * q 3 := by linarith
    have t : ∀ i, q' i = s * q i := fun i => by
      fin_cases i <;> simp only [s, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination q' 0 * p00 + q' 1 * p01 + q' 2 * p02 + q' 3 * p03 - q' 0 * n'
      · linear_combination q' 0 * p01 + q' 1 * p11 + q' 2 * p12 + q' 3 * p13 - q' 1 * n'
      · linear_combination q' 0 * p02 + q' 1 * p12 + q' 2 * p22 + q' 3 * p23 - q' 2 * n'
      · linear_combination q' 0 * p03 + q' 1 * p13 + q' 2 * p23 + q' 3 * p33 - q' 3 * n'
    have s2 : s * s = 1 := by
      have es : s = q' 0 * q 0 + q' 1 * q 1 + q' 2 * q 2 + q' 3 * q 3 := rfl
      have t0 := t 0; have t1 := t 1; have t2 := t 2; have t3 := t 3
      linear_combination n' - q' 0 * t0 - q' 1 * t1 - q' 2 * t2 - q' 3 * t3 + s * es
    rcases mul_self_eq_one_iff.1 s2 with h1 | h1
    · exact Or.inl (funext fun i => by rw [t, h1, one_mul])
    · exact Or.inr (funext fun i => by rw [t, h1, Pi.neg_apply, neg_one_mul])
  · rintro (rfl | rfl)
    · exact e
    · rw [Pq_neg]; exact e

/-- The matrix `D(q) = Pq q` of a unit quaternion is the matrix of the map `x ↦ q x q⁻¹` of the space of the quaternions `x₀ i + x₁ j + x₂ k`. -/
theorem conjugation_matrix {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) (x : Fin 3 → ℝ) :
    (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ) * ⟨0, x 0, x 1, x 2⟩ * (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨0, (Pq q *ᵥ x) 0, (Pq q *ᵥ x) 1, (Pq q *ᵥ x) 2⟩ := by
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := h
  have n : (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨q 0, -q 1, -q 2, -q 3⟩ := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext <;> simp
    · linear_combination h
    all_goals ring
  rw [n]
  ext <;> simp [Pq, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The pair of tetrahedra over the three-sphere.** The unit quaternions are a compact, simply connected basic set, and the pairs `T₀, T₁(q)` are a regular family of systems of two facets over it. The vertices of `T₁(q)` are
`0` and the columns `D(q)e_j` of the matrix `D(q)`, in the space `ℝ³ × {1}`, and each rotation is `D(q)` for exactly two points `q` and `-q`. The family is not realized. -/
theorem three_sphere_family :
    IsBasic unitQuaternions ∧ IsCompact unitQuaternions ∧ SimplyConnectedSpace unitQuaternions ∧ IsRegularFamily (S := unitQuaternions) allFaces (fun y => rotatedPair y.1) ∧
      (∀ q : Fin 4 → ℝ, T1q q 0 = ![0, 0, 0, 1] ∧ ∀ j : Fin 3, T1q q j.succ = ![Pq q 0 j, Pq q 1 j, Pq q 2 j, 1]) ∧
      (∀ M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ q ∈ unitQuaternions, q ≠ -q ∧ ∀ q' ∈ unitQuaternions, Pq q' = M ↔ q' = q ∨ q' = -q) ∧
      ¬ IsRealized (S := unitQuaternions) fun y => rotatedPair y.1 :=
  ⟨unitQuaternions_basic, unitQuaternions_compact, sphere_simply_connected, rotated_family, fun q => ⟨rfl, fun j => by fin_cases j <;> rfl⟩, fun _ hM => rotation_twice hM, three_sphere_not_realized⟩

/-- **Over smaller sets the pair is realized.** The restriction of the family to each compact non-empty basic subset of the sphere that is not the whole sphere is realized. -/
theorem three_sphere_restricted {R : Set (Fin 4 → ℝ)} (hR : IsBasic R) (ne : R.Nonempty) (cR : IsCompact R) (sub : R ⊆ unitQuaternions) (pr : R ≠ unitQuaternions) :
    IsRegularFamily (S := R) allFaces (fun y => rotatedPair y.1) ∧ IsRealized (S := R) fun y => rotatedPair y.1 := by
  have reg : IsRegularFamily (S := R) allFaces (fun y => rotatedPair y.1) := by
    refine ⟨fun j v a => ?_, fun y => rotated_family.2 ⟨y.1, sub y.2⟩⟩
    obtain ⟨p, q, h⟩ := rotated_family.1 j v a
    exact ⟨p, q, fun y => h ⟨y.1, sub y.2⟩⟩
  have fr : IsPairFrameMap (ContinuousFunctions R) allFaces (fun y : R => rotatedPair y.1) fun y => Pq y.1 := by
    refine ⟨fun j _ => turnForms j, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, ⟨fun j i => ?_, fun y => rotated_forms _, fun _ => corner_tet⟩, fun y j => rotated_matrix _ j⟩
    exact continuous_const
  refine ⟨reg, ((theorem_F (Fin 4) R hR ne _ _ _ reg).2 cR _ fr).2 ?_⟩
  obtain ⟨p, hp, pR⟩ : ∃ p ∈ unitQuaternions, p ∉ R := by
    by_contra q; push Not at q; exact pr (Set.Subset.antisymm sub q)
  let v : I × R → Fin 4 → ℝ := fun x => (x.1 : ℝ) • x.2.1 - (1 - (x.1 : ℝ)) • p
  have cv : Continuous v := by fun_prop
  have v0 : ∀ x, v x ≠ 0 := fun ⟨t, y⟩ e => by
    have e : (t : ℝ) • y.1 = (1 - (t : ℝ)) • p := sub_eq_zero.1 e
    have n1 : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := sub y.2
    have n2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := hp
    have c := fun i => congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at c
    have sq : (t : ℝ) ^ 2 = (1 - (t : ℝ)) ^ 2 := by
      have c0 := congrArg (· ^ 2) (c 0); have c1 := congrArg (· ^ 2) (c 1); have c2 := congrArg (· ^ 2) (c 2); have c3 := congrArg (· ^ 2) (c 3)
      simp only [mul_pow] at c0 c1 c2 c3
      linear_combination c0 + c1 + c2 + c3 - (t : ℝ) ^ 2 * n1 + (1 - (t : ℝ)) ^ 2 * n2
    have half : (t : ℝ) = 1 / 2 := by linarith
    refine pR ?_
    have : p = y.1 := funext fun i => by have := c i; rw [half] at this; linarith
    rw [this]; exact y.2
  refine ⟨Pq (-p), fun x => Pq (v x), fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
  · exact (Pq_cont.comp cv).matrix_elem i j
  · rw [Pq_det]; exact (pow_pos (nq_pos (v0 x)) 3).ne'
  · show Pq (v (0, y)) = _; congr 1; simp [v]
  · show Pq (v (1, y)) = _; congr 1; simp [v]

end MarkedFacets.Marked
