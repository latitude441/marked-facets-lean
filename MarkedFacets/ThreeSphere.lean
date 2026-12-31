/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import MarkedFacets.RotationLoops
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let S be the set of the unit quaternions in ℝ⁴ and let P(q) be the matrix of x ↦ q x q⁻¹. Its entries are quadratic polynomials in q. Let T₀ be the standard tetrahedron in one facet hyperplane and T₁(q) the standard tetrahedron after the rotation P(q)
in the other. This is a regular family of systems of two facets, and its frame map is P. By Theorem F over the compact set S the family is realized if and only if P : S → GL_3(ℝ) is homotopic to a constant.
Suppose that it is. The Gram-Schmidt process gives a homotopy H in SO(3) from a constant to P. The set S × [0,1] is compact and H is homotopic to a constant, so H lifts to a continuous family of vectors p(t, q) ≠ 0 of ℝ⁴ with rotation H(t, q) (`PT4.Jo.lift`). At
the end p(1, q) is a multiple λ(q) q with λ(q) ≠ 0, at the start it is a non-zero multiple of one vector. S is connected, so the signs are constant. So the inclusion of S in ℝ⁴ - 0, up to one sign, is homotopic to a constant. After the radial
projection the identity of S is homotopic to a constant, so S is contractible. But the three-sphere has non-zero homology in degree 3.

=== FIDELITY
Paper: Example 8.5. The printed text is in `CORRESPONDENCE.md`.
Lean: `three_sphere_not_realized`. `rotatedPair q` lists the vertices of T₀ and of T₁(q) as vectors of ℝ⁵, as in Example 8.2 of the paper and `Examples.lean`. `IsRealized` is that of Challenge.lean, so no model of S helps.
That S is simply connected is in `ThreeSphereFamily.lean`. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `three_sphere_not_realized` WEAKER than the example: it has only the sentence "This family is not realized". `rotated_family` SAME: the pair of tetrahedra is a regular family of systems over the whole sphere. The other sentences are in `ThreeSphereFamily.lean`.

=== STATEMENTS
`MarkedFacets.Marked.sphere_not_contr` `uq_ne` `uq_nq` `rot_uq` `rotated_forms` `rotated_matrix` `fac_T1q` `unitQuaternions_basic` `unitQuaternions_compact` `rotated_family` `rotated_frame` `rg_Pq` `unitQuaternions_not_contractible` `rotation_map_not_null` `three_sphere_not_realized`
-/

open Module Matrix Topology unitInterval
open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Rotations

open CategoryTheory Limits Metric Module in
/-- The unit sphere of a finite-dimensional space is not contractible; the proof uses the reduced singular homology of spheres, from the files of the Tau Ceti project in `Library/ThirdParty/`. -/
theorem MarkedFacets.Marked.sphere_not_contr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro h
  let := h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := ℝ) (M := E)).ne'
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))
  have hEF : finrank ℝ E = finrank ℝ F := hn.trans (TauCeti.finrank_euclideanSpace_ulift_fin (n + 1)).symm
  let e := TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEF n ≪≫
    TauCeti.reducedSingularHomologySphereIso R ((EuclideanSpace.basisFun (ULift.{0} (Fin (n + 1))) ℝ).reindex Equiv.ulift)
  have hz : IsZero R := (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (TopCat.of (sphere (0 : E) 1)) n).of_iso e.symm
  have : Subsingleton (ULift.{0} ℤ) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{0} ℤ) 1)

namespace MarkedFacets.Marked

open PT4.Jo (Kq)

/-- The sphere of the unit quaternions `q = (q₀, q₁, q₂, q₃)`. -/
def unitQuaternions : Set (Fin 4 → ℝ) := {q | q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1}

/-- The tetrahedron `T₁(q)` in `ℝ³ × {1}`: the vertices `0, e₁, e₂, e₃` of `ℝ³` after the rotation `x ↦ q x q⁻¹`, whose matrix has the columns below. -/
def T1q (q : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 1],
  ![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 + q 0 * q 3), 2 * (q 1 * q 3 - q 0 * q 2), 1],
  ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 + q 0 * q 1), 1],
  ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2, 1]]

/-- The pair `T₀, T₁(q)` as two lists of vectors of `ℝ⁵`. -/
def rotatedPair (q : Fin 4 → ℝ) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ := fun j v => hom ((![T0, T1q q] : Fin 2 → Fin 4 → Fin 4 → ℝ) j v)

theorem uq_ne {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) : q ≠ 0 := fun e => by
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := h
  rw [e] at h; simp at h

theorem uq_nq {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) : nq q = 1 := h

theorem rot_uq {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) : rot q = Pq q := by rw [rot, uq_nq h, inv_one, one_smul]

theorem rotated_forms (q : Fin 4 → ℝ) : ArePositionForms (rotatedPair q) turnForms := by
  constructor
  · intro j v; fin_cases j <;> fin_cases v <;> simp [turnForms, rotatedPair, hom, T0, T1q, dotProduct, Fin.sum_univ_five]
  · intro i j h v; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (fin_cases v <;> simp [turnForms, rotatedPair, hom, T0, T1q, dotProduct, Fin.sum_univ_five])

theorem rotated_matrix (q : Fin 4 → ℝ) (j : Fin 3) :
    cornerFrame (∑ i, turnForms i) (rotatedPair q 1) 0 1 2 3 j = ∑ i, Pq q i j • cornerFrame (∑ i, turnForms i) (rotatedPair q 0) 0 1 2 3 i := by
  funext a
  fin_cases j <;> fin_cases a <;> simp [cornerFrame, scale, turnForms, rotatedPair, hom, T0, T1q, Pq, Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, Fin.sum_univ_five]

theorem fac_T1q {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) : IsThreePolytope Set.univ fun v => hom (T1q q v) := by
  refine threePolytope_iff.2 (PT4.Jl.fac3_li (Fintype.linearIndependent_iff.2 fun c z => ?_))
  have e : ∀ a, ∑ i, c i * hom (T1q q i) a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun z a
  have m : Pq q *ᵥ (fun i : Fin 3 => c i.succ) = 0 := by
    funext i
    have := e i.succ.castSucc
    have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [Fin.sum_univ_four, hom, T1q] at e1 e2 e3
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, Pq]
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
  have d : (Pq q).det ≠ 0 := by rw [Pq_det, uq_nq h]; norm_num
  have c0 := Matrix.eq_zero_of_mulVec_eq_zero d m
  have e0 := e 0
  simp [Fin.sum_univ_four, hom, T1q] at e0
  have c1 : c 1 = 0 := congrFun c0 0
  have c2 : c 2 = 0 := congrFun c0 1
  have c3 : c 3 = 0 := congrFun c0 2
  intro i; fin_cases i
  · show c 0 = 0; rw [c1, c2, c3] at e0; linarith
  exacts [c1, c2, c3]

theorem unitQuaternions_basic : IsBasic unitQuaternions :=
  ⟨{MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1}, ∅, by ext y; simp [unitQuaternions, sub_eq_zero]⟩

theorem unitQuaternions_compact : IsCompact unitQuaternions := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun q h => ?_⟩
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := h
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  have a0 := sq_nonneg (q 0); have a1 := sq_nonneg (q 1); have a2 := sq_nonneg (q 2); have a3 := sq_nonneg (q 3)
  fin_cases i
  · show q 0 ^ 2 ≤ 1; linarith
  · show q 1 ^ 2 ≤ 1; linarith
  · show q 2 ^ 2 ≤ 1; linarith
  · show q 3 ^ 2 ≤ 1; linarith

/-- The pairs `T₀, T₁(q)` are a regular family of systems of two facets on the sphere of the unit quaternions. -/
theorem rotated_family : IsRegularFamily (S := unitQuaternions) allFaces fun y => rotatedPair y.1 := by
  refine ⟨fun j v a => ?_, fun y => ⟨fun j => by fin_cases j; exacts [fac_T0, fac_T1q y.2], _, rotated_forms y.1⟩⟩
  have P : ∀ p : MvPolynomial (Fin 4) ℚ, IsRegularOn unitQuaternions fun y => MvPolynomial.aeval y.1 p := fun p => ⟨p, 1, fun y => by simp⟩
  have x0 : IsRegularOn unitQuaternions fun _ => (0 : ℝ) := by simpa using P 0
  have x1 : IsRegularOn unitQuaternions fun _ => (1 : ℝ) := by simpa using P 1
  have cv : ∀ {f g : unitQuaternions → ℝ}, IsRegularOn unitQuaternions f → (∀ y, g y = f y) → IsRegularOn unitQuaternions g := fun h e => by rwa [show _ = _ from funext e]
  have D : ∀ i j k l : Fin 4, ∀ a b c : ℚ, IsRegularOn unitQuaternions fun y => y.1 i ^ 2 + a * y.1 j ^ 2 + b * y.1 k ^ 2 + c * y.1 l ^ 2 := fun i j k l a b c =>
    cv (P (.X i ^ 2 + .C a * .X j ^ 2 + .C b * .X k ^ 2 + .C c * .X l ^ 2)) fun y => by simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, eq_ratCast]
  have O : ∀ i j k l : Fin 4, ∀ a : ℚ, IsRegularOn unitQuaternions fun y => 2 * (y.1 i * y.1 j + a * (y.1 k * y.1 l)) := fun i j k l a =>
    cv (P (.C 2 * (.X i * .X j + .C a * (.X k * .X l)))) fun y => by simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
  fin_cases j <;> fin_cases v <;> fin_cases a
  exacts [x1, x0, x0, x0, x0, x1, x1, x0, x0, x0, x1, x0, x1, x0, x0, x1, x0, x0, x1, x0,
    x1, x0, x0, x0, x1,
    x1, cv (D 0 1 2 3 1 (-1) (-1)) fun y => by simp [rotatedPair, hom, T1q]; ring, cv (O 1 2 0 3 1) fun y => by simp [rotatedPair, hom, T1q], cv (O 1 3 0 2 (-1)) fun y => by simp [rotatedPair, hom, T1q]; ring, x1,
    x1, cv (O 1 2 0 3 (-1)) fun y => by simp [rotatedPair, hom, T1q]; ring, cv (D 0 1 2 3 (-1) 1 (-1)) fun y => by simp [rotatedPair, hom, T1q]; ring, cv (O 2 3 0 1 1) fun y => by simp [rotatedPair, hom, T1q], x1,
    x1, cv (O 1 3 0 2 1) fun y => by simp [rotatedPair, hom, T1q], cv (O 2 3 0 1 (-1)) fun y => by simp [rotatedPair, hom, T1q]; ring, cv (D 0 1 2 3 (-1) (-1) 1) fun y => by simp [rotatedPair, hom, T1q]; ring, x1]

theorem rotated_frame : IsPairFrameMap (ContinuousFunctions unitQuaternions) allFaces (fun y : unitQuaternions => rotatedPair y.1) fun y => Pq y.1 := by
  refine ⟨fun j _ => turnForms j, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, ⟨fun j i => ?_, fun y => rotated_forms _, fun _ => corner_tet⟩, fun y j => rotated_matrix _ j⟩
  exact continuous_const

/-- the Gram-Schmidt part of a rotation is the rotation -/
theorem rg_Pq {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) : PT4.Jf.Rg (Pq q) = Pq q := by
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := h
  have c2 : PT4.Jo.cr (PT4.Jf.q0 (Pq q)) (PT4.Jf.q1 (Pq q)) = fun i => Pq q i 2 := by
    funext i; fin_cases i <;> simp [PT4.Jo.cr, PT4.Jf.q0, PT4.Jf.q1, Pq]
    · linear_combination 2 * (q 1 * q 3 + q 0 * q 2) * h
    · linear_combination 2 * (q 2 * q 3 - q 0 * q 1) * h
    · linear_combination (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) * h
  have n1 : PT4.Jo.nm (PT4.Jf.q0 (Pq q)) = fun i => Pq q i 0 := by
    have : PT4.Jo.nq (PT4.Jf.q0 (Pq q)) = 1 := by simp [PT4.Jo.nq, PT4.Jf.q0, Pq]; linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * h
    funext i; unfold PT4.Jo.nm; rw [this]; simp [PT4.Jf.q0]
  have n2 : PT4.Jo.nm (fun i => Pq q i 2) = fun i => Pq q i 2 := by
    have : PT4.Jo.nq (fun i => Pq q i 2) = 1 := by simp [PT4.Jo.nq, Pq]; linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * h
    funext i; unfold PT4.Jo.nm; rw [this]; simp
  unfold PT4.Jf.Rg PT4.Jo.gs; rw [c2, n1, n2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PT4.Jo.fr3, Pq]
  · linear_combination 2 * (q 1 * q 2 - q 0 * q 3) * h
  · linear_combination (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) * h
  · linear_combination 2 * (q 2 * q 3 + q 0 * q 1) * h

/-- the unit sphere of the Euclidean space is the set of the unit quaternions -/
noncomputable def sphereEquiv : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ unitQuaternions :=
    (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]; rfl

/-- the sphere of the unit quaternions is not contractible -/
theorem unitQuaternions_not_contractible : ¬ ContractibleSpace unitQuaternions := fun _ =>
  sphere_not_contr (E := EuclideanSpace ℝ (Fin 4)) sphereEquiv.contractibleSpace

/-- The map `q ↦` (rotation of `q`) from the unit quaternions to the rotations is not homotopic to a constant. -/
theorem rotation_map_not_null (H : C(I × unitQuaternions, PT4.Jc.SO3)) (N0 : ∀ y y', H (0, y) = H (0, y')) (N1 : ∀ y, (H (1, y)).1 = Pq y.1) : False := by
  have cS : CompactSpace unitQuaternions := isCompact_iff_compactSpace.1 unitQuaternions_compact
  let b : unitQuaternions := ⟨![1, 0, 0, 0], by simp [unitQuaternions]⟩
  -- the homotopy itself is homotopic to a constant
  have nH : H.Nullhomotopic := ⟨H (0, b), ⟨⟨⟨fun z => H (⟨(1 - z.1.1) * z.2.1.1, mul_nonneg (by linarith [z.1.2.2]) z.2.1.2.1, by nlinarith [z.1.2.1, z.1.2.2, z.2.1.2.1, z.2.1.2.2]⟩, z.2.2),
      H.continuous.comp (by fun_prop)⟩, fun x => congrArg H (Prod.ext (Subtype.ext (show (1 - 0) * x.1.1 = x.1.1 by ring)) rfl), fun x => by
        show H (⟨(1 - 1) * x.1.1, _⟩, x.2) = H (0, b)
        rw [← N0 x.2 b]; exact congrArg H (Prod.ext (Subtype.ext (show (1 - 1) * x.1.1 = 0 by ring)) rfl)⟩⟩⟩
  obtain ⟨p, cp, hp⟩ := PT4.Jo.lift H nH
  -- the lift at the end is a multiple of `y`, at the start it is a multiple of a constant
  have a1 : ∀ y : unitQuaternions, Kq (H (1, y)).1 *ᵥ y.1 = (4 : ℝ) • y.1 := fun y => by
    rw [N1]
    have h : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := y.2
    funext i; fin_cases i <;> simp [PT4.Jo.Kq, Pq, mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination (3 * y.1 0) * h
    · linear_combination (3 * y.1 1) * h
    · linear_combination (3 * y.1 2) * h
    · linear_combination (3 * y.1 3) * h
  have cont1 : Continuous fun y : unitQuaternions => p (1, y) := cp.comp (by fun_prop)
  have cont0 : Continuous fun y : unitQuaternions => p (0, y) := cp.comp (by fun_prop)
  have conn : PreconnectedSpace unitQuaternions := by
    have h1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere h1 (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact sphereEquiv.surjective.denseRange.preconnectedSpace sphereEquiv.continuous
  -- a continuous function without a zero on the sphere has one sign
  have sg : ∀ g : unitQuaternions → ℝ, Continuous g → (∀ y, g y ≠ 0) → ∀ y y', 0 < g y * g y' := fun g cg h0 y y' => by
    rcases lt_or_gt_of_ne (h0 y) with a | a <;> rcases lt_or_gt_of_ne (h0 y') with b | b
    · exact mul_pos_of_neg_of_neg a b
    · obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge cg ⟨y, a.le⟩ ⟨y', b.le⟩; exact absurd hz (h0 z)
    · obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge cg ⟨y', b.le⟩ ⟨y, a.le⟩; exact absurd hz (h0 z)
    · exact mul_pos a b
  have d1 : ∀ y : unitQuaternions, y.1 ⬝ᵥ p (1, y) ≠ 0 := fun y => (lift_par (H (1, y)) (uq_ne y.2) (hp _).1 (a1 y) (hp _).2).2
  have e1 : ∀ y : unitQuaternions, p (1, y) = (y.1 ⬝ᵥ p (1, y)) • y.1 := fun y => by
    have := (lift_par (H (1, y)) (uq_ne y.2) (hp _).1 (a1 y) (hp _).2).1
    rwa [uq_nq y.2, inv_one, one_mul] at this
  have e0' : ∀ y : unitQuaternions, Kq (H (0, b)).1 *ᵥ p (0, y) = (4 : ℝ) • p (0, y) := fun y => by rw [N0 b y]; exact (hp _).2
  have d0 : ∀ y : unitQuaternions, p (0, b) ⬝ᵥ p (0, y) ≠ 0 := fun y => (lift_par (H (0, b)) (hp _).1 (hp _).1 (hp _).2 (e0' y)).2
  have e0 : ∀ y : unitQuaternions, p (0, y) = ((nq (p (0, b)))⁻¹ * (p (0, b) ⬝ᵥ p (0, y))) • p (0, b) := fun y => (lift_par (H (0, b)) (hp _).1 (hp _).1 (hp _).2 (e0' y)).1
  have cdot : ∀ {f g : unitQuaternions → Fin 4 → ℝ}, Continuous f → Continuous g → Continuous fun y => f y ⬝ᵥ g y := fun hf hg => by
    simp only [dotProduct]; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)
  let q1 : C(unitQuaternions, Qn) := ⟨fun y => ⟨p (1, y), (hp _).1⟩, Continuous.subtype_mk cont1 _⟩
  let q0 : C(unitQuaternions, Qn) := ⟨fun y => ⟨p (0, y), (hp _).1⟩, Continuous.subtype_mk cont0 _⟩
  let s := b.1 ⬝ᵥ p (1, b)
  have s0 : s ≠ 0 := d1 b
  let q2 : C(unitQuaternions, Qn) := ⟨fun y => ⟨s • y.1, smul_ne_zero s0 (uq_ne y.2)⟩, Continuous.subtype_mk (show Continuous fun y : unitQuaternions => s • y.1 from continuous_subtype_val.const_smul s) _⟩
  let qc : C(unitQuaternions, Qn) := ⟨fun _ => ⟨p (0, b), (hp _).1⟩, continuous_const⟩
  have comb : ∀ {a c : ℝ}, 0 < a * c → ∀ t : I, (1 - (t : ℝ)) * a + (t : ℝ) * c ≠ 0 := fun {a c} h t z => by
    have t0 := t.2.1; have t1 := t.2.2
    have : 0 < ((1 - (t : ℝ)) * a + (t : ℝ) * c) * c := by
      have c2 : 0 < c * c := mul_self_pos.2 fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
      rcases t0.lt_or_eq with k | k
      · nlinarith [mul_nonneg (sub_nonneg.2 t1) h.le, mul_pos k c2]
      · rw [← k]; linarith
    rw [z, zero_mul] at this; exact lt_irrefl _ this
  have h12 : q1.Homotopic q2 := line fun y t => by
    show (1 - (t : ℝ)) • p (1, y) + (t : ℝ) • (s • y.1) ≠ 0
    rw [e1 y, smul_smul, smul_smul, ← add_smul]
    exact smul_ne_zero (comb (sg _ (cdot continuous_subtype_val cont1) d1 y b) t) (uq_ne y.2)
  have h01 : q0.Homotopic q1 := ⟨⟨⟨fun z => ⟨p z, (hp _).1⟩, Continuous.subtype_mk cp _⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have hc0 : qc.Homotopic q0 := line fun y t => by
    show (1 - (t : ℝ)) • p (0, b) + (t : ℝ) • p (0, y) ≠ 0
    rw [e0 y, smul_smul]
    nth_rewrite 1 [← one_smul ℝ (p (0, b))]
    rw [smul_smul, ← add_smul]
    refine smul_ne_zero (comb ?_ t) (hp _).1
    have k1 : 0 < p (0, b) ⬝ᵥ p (0, y) := by
      have := sg _ (cdot continuous_const cont0) d0 b y
      have k : 0 < p (0, b) ⬝ᵥ p (0, b) := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (d0 b).symm
      exact (pos_iff_pos_of_mul_pos this).1 k
    rw [one_mul]; exact mul_pos (inv_pos.2 (nq_pos (hp _).1)) k1
  obtain ⟨F⟩ := (hc0.trans h01).trans h12
  -- normalize
  have nm : ∀ x : Qn, (Real.sqrt (nq x.1))⁻¹ • x.1 ∈ unitQuaternions := fun x => by
    have n := nq_pos x.2
    have : (Real.sqrt (nq x.1))⁻¹ ^ 2 * nq x.1 = 1 := by rw [inv_pow, Real.sq_sqrt n.le, inv_mul_cancel₀ n.ne']
    show ((Real.sqrt (nq x.1))⁻¹ * x.1 0) ^ 2 + ((Real.sqrt (nq x.1))⁻¹ * x.1 1) ^ 2 + ((Real.sqrt (nq x.1))⁻¹ * x.1 2) ^ 2 + ((Real.sqrt (nq x.1))⁻¹ * x.1 3) ^ 2 = 1
    rw [← this, nq]; ring
  have cnm : Continuous fun x : Qn => (Real.sqrt (nq x.1))⁻¹ • x.1 := by
    have c : ∀ i, Continuous fun x : Qn => x.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    have n : Continuous fun x : Qn => nq x.1 := ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).add ((c 3).pow 2)
    exact ((Real.continuous_sqrt.comp n).inv₀ fun x => (Real.sqrt_pos.2 (nq_pos x.2)).ne').smul continuous_subtype_val
  let nrm : C(Qn, unitQuaternions) := ⟨fun x => ⟨(Real.sqrt (nq x.1))⁻¹ • x.1, nm x⟩, Continuous.subtype_mk cnm nm⟩
  -- `x ↦ ± x` is homotopic to a constant, so the sphere is contractible
  have g2 : ∀ y : unitQuaternions, (nrm (q2 y)).1 = (|s|⁻¹ * s) • y.1 := fun y => by
    show (Real.sqrt (nq (s • y.1)))⁻¹ • (s • y.1) = _
    have : nq (s • y.1) = s ^ 2 := by
      have h : nq y.1 = 1 := uq_nq y.2
      have : nq (s • y.1) = s ^ 2 * nq y.1 := by simp [nq]; ring
      rw [this, h, mul_one]
    rw [this, Real.sqrt_sq_eq_abs, smul_smul]
  let r : ℝ := |s|⁻¹ * s
  have r2 : r * r = 1 := by
    have : |s| ≠ 0 := abs_ne_zero.2 s0
    show (|s|⁻¹ * s) * (|s|⁻¹ * s) = 1
    field_simp; rw [sq_abs]
  have rm : ∀ y : unitQuaternions, r • y.1 ∈ unitQuaternions := fun y => by
    have h : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := y.2
    show (r * y.1 0) ^ 2 + (r * y.1 1) ^ 2 + (r * y.1 2) ^ 2 + (r * y.1 3) ^ 2 = 1
    linear_combination (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2) * r2 + h
  let ng : C(unitQuaternions, unitQuaternions) := ⟨fun y => ⟨r • y.1, rm y⟩, Continuous.subtype_mk (show Continuous fun y : unitQuaternions => r • y.1 from continuous_subtype_val.const_smul r) rm⟩
  refine unitQuaternions_not_contractible (contractible_iff_id_nullhomotopic _ |>.2 ⟨ng (nrm ⟨p (0, b), (hp _).1⟩), ContinuousMap.Homotopic.symm ⟨⟨(ng.comp nrm).comp F.toContinuousMap, fun y => ?_, fun y => ?_⟩⟩⟩)
  · exact congrArg (fun x => ng (nrm x)) (F.apply_zero y)
  · refine (congrArg (fun x => ng (nrm x)) (F.apply_one y)).trans (Subtype.ext ?_)
    show r • (nrm (q2 y)).1 = y.1
    rw [g2, smul_smul, show r * (|s|⁻¹ * s) = 1 from r2, one_smul]

/-- **Two tetrahedra over the three-sphere.** The family `T₀, T₁(q)` over the unit quaternions is a regular family of systems of two facets over a compact simply connected basic set, and it is not realized. -/
theorem three_sphere_not_realized : ¬ IsRealized (S := unitQuaternions) fun y => rotatedPair y.1 := fun R => by
  obtain ⟨K, Z, Zc, Zd, Z0, Z1⟩ := ((theorem_F (Fin 4) unitQuaternions unitQuaternions_basic ⟨![1, 0, 0, 0], by simp [unitQuaternions]⟩ _ _ _ rotated_family).2 unitQuaternions_compact _ rotated_frame).1 R
  have e := PT4.Jf.c_rg (PT4.Jl.cont_cls _) Zc Zd
  refine rotation_map_not_null ⟨fun x => ⟨PT4.Jf.Rg (Z x), PT4.Jo.gs_mem (PT4.Jf.cr_q (Zd _))⟩, PT4.Jl.ent_cont fun i k => e i k⟩ (fun y y' => Subtype.ext (congrArg PT4.Jf.Rg ((Z0 _).trans (Z0 _).symm))) fun y => ?_
  show PT4.Jf.Rg (Z (1, y)) = _
  rw [Z1]; exact rg_Pq y.2

end MarkedFacets.Marked
