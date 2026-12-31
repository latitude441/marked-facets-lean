/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CompletedSentences
public import MarkedFacets.ExampleSentences
public import MarkedFacets.AffineSpaces
public import MarkedFacets.ThreeSphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`root_two_model`. {√2} is the basic set y² = 2, y > 0, and the constant map 0 is regular on it. A regular function on {0} has a rational value, so the inverse map is not regular.
`simplex_one_affine_class`. The d+1 vertices of a d-polytope with d+1 vertices span ℝ^d, so they are affinely independent, and the affine bijection that takes the vertices of one realization to those of the other one exists. So all realizations are in one affine class. The space S × ℝ^d with d ≥ 1 has no point or more than one point.
`joint_iff_pair`. The pair has a joint frame map A' with γ(A'_2) = M (`pair_joint`). The space 𝒞_1 = S³ without e_1 is contractible, so by Step 8.c A' is homotopic to one constant if and only if M is (`null_two`). By Step 8.b the condition does not depend on the choice of the forms and of the corners (`choices_continuous`), so it holds for A if and only if it holds for A'.
`conjugation_is_rotation`. With |q| = 1 a computation gives D(q)ᵀ D(q) = |q|⁴ = 1 and det D(q) = |q|⁶ = 1, and q⁻¹ is the conjugate of q, so q x q⁻¹ = D(q) x coordinate by coordinate.

=== FIDELITY
Printed (Section 1.5): "For example, {√2} is a model of {0}, and the only point of the first set is not rational." Lean: `root_two_model`; both sets are in ℝ¹; `IsModel` is the word of Definitions.lean. Also: the inverse map is not regular (printed one sentence before: "the inverse of θ need not be regular").
Printed (after Corollary 7.1): a simplex has only one realization up to affine maps, so the factor ℝ^d can fail. Lean: `simplex_one_affine_class` for a polytope in ℝ^d with d+1 vertices; `AffineSpace` is the space of AffineSpaces.lean (Corollary 7.1), realizations up to affine bijections that keep the names.
Printed (Section 8.2): "Since 𝒞_1 is contractible, Ω is homotopic to one constant if and only if M is." Lean: `joint_iff_pair` for a continuous family of systems of two facets over any space S, for continuous forms and homotopies, and with separate choices for Ω and for M (the print has one choice). `IsJointFrameMap` and `IsPairFrameMap` are the words of Challenge.lean.
Printed (Example 8.5): "let D(q) be the rotation x ↦ qxq⁻¹ of ℝ³." Lean: `conjugation_is_rotation`; `Pq q` is the matrix D(q) of Example 8.5 in ThreeSphere.lean. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `root_two_model` SAME (Section 1.5). `simplex_one_affine_class` SAME (after Corollary 7.1). `joint_iff_pair` STRONGER (Section 8.2). `conjugation_is_rotation` SAME (Example 8.5). `simplex_affine` is a step.

=== STATEMENTS
`root_two_model` `simplex_affine` `simplex_one_affine_class` `joint_iff_pair` `conjugation_is_rotation`

Reader, against the printed text: `joint_iff_pair` STRONGER: an equivalence of the two conditions, for each choice.
-/

open Module Matrix Topology unitInterval
open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Definitions

namespace MarkedFacets.Marked

/-! ### Section 1.5: `{√2}` is a model of `{0}` -/

/-- the set `{√2}` in `ℝ¹` -/
noncomputable def rootTwo : Set (Fin 1 → ℝ) := {fun _ => √2}

/-- the set `{0}` in `ℝ¹` -/
def zeroPoint : Set (Fin 1 → ℝ) := {fun _ => 0}

/-- **`{√2}` is a model of `{0}`**, and the only point of the first set is not rational. So the inverse of the model map is not regular. -/
theorem root_two_model : ∃ θ : rootTwo ≃ₜ zeroPoint, IsModel θ ∧ (∀ y ∈ rootTwo, Irrational (y 0)) ∧ (∀ y ∈ zeroPoint, y 0 = ((0 : ℚ) : ℝ)) ∧ ¬ IsRegularMap θ.symm := by
  have z : ∀ y ∈ zeroPoint, y 0 = ((0 : ℚ) : ℝ) := fun y hy => by rw [show y = fun _ => 0 from hy]; simp
  have r : ∀ y ∈ rootTwo, Irrational (y 0) := fun y hy => by rw [show y = fun _ => √2 from hy]; exact irrational_sqrt_two
  let θ : rootTwo ≃ₜ zeroPoint := ⟨⟨fun _ => ⟨fun _ => 0, rfl⟩, fun _ => ⟨fun _ => √2, rfl⟩, fun y => Subtype.ext (show _ = _ from y.2.symm), fun y => Subtype.ext (show _ = _ from y.2.symm)⟩, continuous_const, continuous_const⟩
  refine ⟨θ, ⟨?_, fun k => ⟨0, 1, fun y => ?_⟩⟩, r, z, fun h => ?_⟩
  · have := Remarks.sqrt_two_basic
    rw [this.2] at this; exact this.1
  · refine ⟨by simp, ?_⟩
    show (0 : ℝ) = _
    simp
  · obtain ⟨p, q, h⟩ := h 0
    have h2 : √2 = MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) p / MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) q := (h ⟨fun _ => 0, rfl⟩).2
    have k : ∀ p : MvPolynomial (Fin 1) ℚ, MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) p = ((MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℚ)) p : ℚ) : ℝ) := fun p => by
      have := MvPolynomial.aeval_algebraMap_apply (A := ℚ) ℝ (fun _ : Fin 1 => (0 : ℚ)) p
      rw [← eq_ratCast (algebraMap ℚ ℝ), ← this]; congr 2; funext i; simp
    rw [k, k, ← Rat.cast_div] at h2
    exact irrational_sqrt_two ⟨_, h2.symm⟩

/-! ### Section 7: a simplex has one realization up to affine maps -/

variable {d : ℕ} {V : Type} [Fintype V]

/-- two simplices with the same names are affinely equivalent -/
theorem simplex_affine (h : Fintype.card V = d + 1) {w w' : V → Fin d → ℝ} (hw : IsPolytope w) (hw' : IsPolytope w') : ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w' a = A (w a) := by
  have ai : ∀ {w : V → Fin d → ℝ}, IsPolytope w → AffineIndependent ℝ w := fun {w} hw => by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ w h, ← direction_affineSpan, hw.1, AffineSubspace.direction_top, finrank_top, finrank_fin_fun]
  let b : AffineBasis V ℝ (Fin d → ℝ) := ⟨w, ai hw, hw.1⟩
  let b' : AffineBasis V ℝ (Fin d → ℝ) := ⟨w', ai hw', hw'.1⟩
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (b.basisOf i).equiv (b'.basisOf i) (Equiv.refl _)
  have hL : ∀ j, L (w j - w i) = w' j - w' i := fun j => by
    by_cases hj : j = i
    · rw [hj, sub_self, sub_self, map_zero]
    · have := (b.basisOf i).equiv_apply ⟨j, hj⟩ (b'.basisOf i) (Equiv.refl _)
      rw [AffineBasis.basisOf_apply, Equiv.refl_apply, AffineBasis.basisOf_apply] at this
      exact this
  refine ⟨((AffineEquiv.constVAdd ℝ (Fin d → ℝ) (-w i)).trans L.toAffineEquiv).trans (AffineEquiv.constVAdd ℝ _ (w' i)), fun a => ?_⟩
  show w' a = w' i + L (-w i + w a)
  rw [neg_add_eq_sub, hL]; abel

/-- **A simplex has only one realization up to affine maps.** So for a simplex of dimension `d ≥ 1` the space of the realizations up to affine maps is not homeomorphic to `S × ℝ^d`, for any space `S`. -/
theorem simplex_one_affine_class (h : Fintype.card V = d + 1) {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    (∀ c c' : AffineSpace v, c = c') ∧ Nonempty (AffineSpace v) ∧ ∀ (S : Type) [TopologicalSpace S], 1 ≤ d → IsEmpty (AffineSpace v ≃ₜ S × (Fin d → ℝ)) := by
  have s : ∀ c c' : AffineSpace v, c = c' := fun c c' => by
    induction c using Quot.ind with | _ w
    induction c' using Quot.ind with | _ w'
    exact Quot.sound (simplex_affine h w.2.1 w'.2.1)
  have n : Nonempty (AffineSpace v) := ⟨affineClassOf ⟨v, hv, fun Z => by simp⟩⟩
  refine ⟨s, n, fun S _ hd => ⟨fun Φ => ?_⟩⟩
  obtain ⟨c⟩ := n
  have e := Φ.symm.injective (s (Φ.symm ((Φ c).1, fun _ => 0)) (Φ.symm ((Φ c).1, fun _ => 1)))
  have := congrFun (congrArg Prod.snd e) ⟨0, hd⟩
  simp at this

/-! ### Section 8.2: two facets -/

section two
open PL.M5 PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf MarkedFacets.Remarks

variable {S : Type} [TopologicalSpace S] {W : Fin 2 → Type} [∀ j, Fintype (W j)] {L : ∀ j, Set (Set (W j))} {F : S → ∀ j, W j → Fin 5 → ℝ}

/-- **For `m = 2` the joint frame map is homotopic to one constant if and only if the frame map of the pair is.** Each of the two maps can belong to its own choice of the forms and of the corners. -/
theorem joint_iff_pair (cF : ∀ j v i, Continuous fun y => F y j v i) (hF : ∀ y, IsSystem L (F y)) {A : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions S) L F 0 A)
    {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (ContinuousFunctions S) L F M) :
    HomotopicToOneConstant 0 (ContinuousFunctions (unitInterval × S)) A ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M := by
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have J2 : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cF K h1 h2 h3
  have o : IsOm (stdD l F a b c d) F 0 A := r
  obtain ⟨D1, A1, hD1, o1, e1, -⟩ := pair_joint cF K hM
  have ct : ∀ {D' : Dat S (Fin 2) W} {A' : Fin 2 → S → M4}, IsCh (Cts S) L F D' → IsOm D' F 0 A' → ∀ n a b, Continuous fun y => A' n y a b := fun h k => by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cF K h 0
    rw [om_uniq K h k k']; exact c'
  have T := (MarkedFacets.choices_continuous J2 (0 : Fin 2) cF K).2.1 _ D1 A A1 hD hD1 o o1
  have t1 := null_two (ct hD1 o1) (om_W K hD1 o1)
  rw [show (fun y => gam (A1 1 y)) = M from funext e1] at t1
  exact T.trans t1

end two

/-! ### Example 8.5: `D(q)` is a rotation -/

open MarkedFacets.Examples MarkedFacets.Rotations in
/-- **`D(q)` is a rotation** for each unit quaternion `q`: the matrix `Pq q` is orthogonal, its determinant is `1`, and it is the matrix of `x ↦ q x q⁻¹` on the quaternions `x₀ i + x₁ j + x₂ k`. -/
theorem conjugation_is_rotation {q : Fin 4 → ℝ} (h : q ∈ unitQuaternions) :
    (Pq q)ᵀ * Pq q = 1 ∧ Pq q * (Pq q)ᵀ = 1 ∧ (Pq q).det = 1 ∧
      ∀ x : Fin 3 → ℝ, (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ) * ⟨0, x 0, x 1, x 2⟩ * (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨0, (Pq q *ᵥ x) 0, (Pq q *ᵥ x) 1, (Pq q *ᵥ x) 2⟩ := by
  have o : (Pq q)ᵀ * Pq q = 1 := by rw [Pq_orth, uq_nq h, one_pow, one_smul]
  refine ⟨o, mul_eq_one_comm.1 o, by rw [Pq_det, uq_nq h, one_pow], fun x => ?_⟩
  have h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := h
  have n : (⟨q 0, q 1, q 2, q 3⟩ : Quaternion ℝ)⁻¹ = ⟨q 0, -q 1, -q 2, -q 3⟩ := by
    refine inv_eq_of_mul_eq_one_right ?_
    ext <;> simp
    · linear_combination h
    all_goals ring
  rw [n]
  ext <;> simp [Pq, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end MarkedFacets.Marked
