/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Main
public import Library.FacetAllDim.Main
public import Library.FacetsJointCompact.Approximation
public import Library.FacetsJointCompact.ExtensionReal
public import Library.Family.Host
public import Library.MarkedFaces.NumberFields
public import Library.MarkedFacetSteps.AnalysisSteps
public import Library.MarkedFacetSteps.BaseHost
public import Library.MarkedFacetSteps.BasicSquare
public import Library.MarkedFacetSteps.CapLattice
public import Library.MarkedFacetSteps.CarrierPolytope
public import Library.MarkedFacetSteps.CarrierSum
public import Library.MarkedFacetSteps.CompactDeformation
public import Library.MarkedFacetSteps.ConstantPattern
public import Library.MarkedFacetSteps.ConvexRefinement
public import Library.MarkedFacetSteps.CornerStar
public import Library.MarkedFacetSteps.CutShape
public import Library.MarkedFacetSteps.FacetChange
public import Library.MarkedFacetSteps.FacetForms
public import Library.MarkedFacetSteps.FlagFrames
public import Library.MarkedFacetSteps.FrameCaps
public import Library.MarkedFacetSteps.GluedFamily
public import Library.MarkedFacetSteps.GluedLattice
public import Library.MarkedFacetSteps.JointChoices
public import Library.MarkedFacetSteps.JointFacets
public import Library.MarkedFacetSteps.MarkedFaces
public import Library.MarkedFacetSteps.Motions
public import Library.MarkedFacetSteps.NullHomotopic
public import Library.MarkedFacetSteps.OneLattice
public import Library.MarkedFacetSteps.PointsFrames
public import Library.MarkedFacetSteps.Preparation
public import Library.MarkedFacetSteps.Prism
public import Library.MarkedFacetSteps.SaHomotopy
public import Library.MarkedFacetSteps.SecantMaps
public import Library.MarkedFacetSteps.ShapeSets
public import Library.MarkedFacetSteps.SlabCuts
public import Library.MarkedFacetSteps.SlabMatrices
public import Library.MarkedFacetSteps.SlabRules
public import Library.MarkedFacetSteps.SlackFlag
public import Library.MarkedFacetSteps.StarFrame
public import Library.MarkedFacetSteps.StarWindow
public import Library.MarkedFacetSteps.SteepCaps
public import Library.MarkedFacetSteps.StraightFamily
public import Library.MarkedFacetSteps.Triangles
public import Library.MarkedFacetSteps.Truncation
public import Library.MarkedFacetsExact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. F_1 and F_j are two disjoint facets of X_y, y ∈ S. The matrix map M : S → GL_3(R) that compares the frames of a corner of F_1 and of a
corner of F_j (all edge vectors lie in the 3-dimensional space W of the common zeros of ℓ_1 and ℓ_j) is homotopic to one constant.

Normalize the vectors by the form ℓ_1 + ℓ_j, which is positive on the polytope because the facets are disjoint. Let c_1, c_j be the means of the
normalized vertices of the two facets.

Two more columns (`stabilize`). For {i, k} = {1, j} take the flag a < ab < A < F_i < P of the corner of F_i. Its flag frame in dimension 5 has the
columns a and the differences of the means. By the step on flags, the comparison of two such flag frames is homotopic to a constant. Move the last
mean, that of P, along a segment to c_k; on this segment ℓ_i stays positive, so the frame stays a basis. Constant column operations then give the
frame (D_i, c_1, c_j) with D_i = (mean(ab) - a, mean(A) - a, c_i - a). These three differences lie in W, because ℓ_i is 0 on them and the sum of the
forms is 1 on all points. In the corner frame β_i we have D_i = β_i U_i, with U_i upper triangular with a positive diagonal, because each mean is
relatively interior to its face. So U_i deforms to 1. So M ⊕ 1_2 is homotopic to a constant.

One vector (`walk`, `one_vector`). Project the space onto W along c_1 and c_j, with the opposite sign. So a point x of the polytope goes to αc_1 +
βc_j - x, where α, β ≥ 0 and α + β = 1 are given by ℓ_1 and ℓ_j. No point of an edge goes to 0: a form that exposes the edge is 0 at x and strictly
positive at both means, because each mean is relatively interior to a facet, so it is positive on the image of x. So an edge path of the polytope from
the corner vertex of F_1 to that of F_j, one path of names for all y, gives a path of non-zero vectors in W. It is lifted step by step to invertible
matrices: on each segment from p to q the change is a rank one update with positive determinant. The images of the two ends of the path are c_i - a =
D_i e_3, which deform to β_i e_3. So, in the frame β_1, the vector M e_3 deforms to e_3 through non-zero vectors, and M is homotopic to a map that
fixes e_3.

The last part (`residual`, `finish_plane`). Now M is a plane block of 2 × 2 with a shear and a spare line, and it is stably trivial by the first part.
The sign of det M is constant on the homotopy, so after one reflection that fixes e_3 it is positive. In four dimensions, with the vector e_3 put
first, lift the motion of this vector in the stable null homotopy by the left multiplication by non-zero quaternions: a non-zero vector q is q times
1. Remove this motion. Then the first vector is fixed at all times, and on the quotient there is a contraction of the plane block together with the
spare line. Restore the shear and the sign. This gives a homotopy of M to one constant.

=== STATEMENTS
* two_facets_short : S any topological space, X_y a continuous family of cones over 4-polytopes with one table, two disjoint facets with injective
  name lists e, e', forms ℓ_1, ℓ_2 that are 0 on the one facet and positive on the other, and any two corners. Then all edge vectors of both corners
  are zeros of both forms, and there is exactly one matrix map M that takes the one frame to the other; it is continuous, invertible, and homotopic to
  one constant. This is the statement of the paper, for any choice of forms and corners. Differences: S is any space. The text first passes to a
  finite complex and then lifts loops to the quaternion cover, with two cited theorems. The proof here lifts by explicit quaternion multiplication for
  all S at once, so it uses no cited theorem and no hypothesis.
-/

namespace MarkedFacetsShort.FrameNecessity
noncomputable section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk)
open PT4.Jk (HCls bc VF MF Rel)
open PT4.Jo (M5 Ok colM bs flw Chn vf_form bs_pos bs_zero)
open PT4.Au (Fl)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section
variable {S U : Type} [TopologicalSpace S] [Fintype U]

private abbrev Ct (X : Type) [TopologicalSpace X] := {f : X → ℝ | Continuous f}
private abbrev Contracts (A : S → M3) := NullG (Ct (I × S)) A
private def Lifted (u : S → EV 3) : Prop :=
  ∃ A : S → M3, Contracts A ∧ ∀ y i, A y i 2 = u y i

private theorem positive_sq {u : EV 3} (h : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg u)
    fun e => h (dotProduct_self_eq_zero.1 e.symm)

private def unitV (u : EV 3) := (√(u ⬝ᵥ u))⁻¹ • u

private theorem unitV_spec {u : EV 3} (h : u ≠ 0) :
    unitV u ⬝ᵥ unitV u = 1 ∧ 0 < √(u ⬝ᵥ u) ∧ u = √(u ⬝ᵥ u) • unitV u := by
  have p := positive_sq h
  have s := Real.sqrt_pos.2 p
  refine ⟨?_, s, ?_⟩
  · unfold unitV
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
  · unfold unitV
    rw [smul_smul, mul_inv_cancel₀ s.ne', one_smul]

private theorem bisector {u v n : EV 3} (hu : 0 < n ⬝ᵥ u) (hv : 0 < n ⬝ᵥ v) :
    0 < (unitV u + unitV v) ⬝ᵥ u ∧ 0 < (unitV u + unitV v) ⬝ᵥ v := by
  obtain ⟨a, b, c⟩ := unitV_spec (show u ≠ 0 by intro e; rw [e, dotProduct_zero] at hu; exact lt_irrefl _ hu)
  obtain ⟨d, e, f⟩ := unitV_spec (show v ≠ 0 by intro q; rw [q, dotProduct_zero] at hv; exact lt_irrefl _ hv)
  have p : 0 < n ⬝ᵥ (unitV u + unitV v) := by
    unfold unitV
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos (inv_pos.2 b) hu) (mul_pos (inv_pos.2 e) hv)
  have s := positive_sq (show unitV u + unitV v ≠ 0 by
    intro q; rw [q, dotProduct_zero] at p; exact lt_irrefl _ p)
  rw [dotProduct_add, add_dotProduct, add_dotProduct, a, d, dotProduct_comm (unitV v) (unitV u)] at s
  have aux : ∀ w : EV 3, 0 < (unitV u + unitV v) ⬝ᵥ unitV w →
      0 < √(w ⬝ᵥ w) → w = √(w ⬝ᵥ w) • unitV w → 0 < (unitV u + unitV v) ⬝ᵥ w := by
    intro w hw hw' he
    rw [he, dotProduct_smul, smul_eq_mul]
    exact mul_pos hw' hw
  exact ⟨aux u (by rw [add_dotProduct, a, dotProduct_comm (unitV v)]; linarith) b c,
    aux v (by rw [add_dotProduct, d]; linarith) e f⟩

private def slide (t : ℝ) (u v n : EV 3) : M3 :=
  1 + Matrix.vecMulVec ((t / (n ⬝ᵥ u)) • (v - u)) n

private theorem slide_det (t : I) {u v n : EV 3}
    (a : 0 < n ⬝ᵥ u) (b : 0 < n ⬝ᵥ v) : (slide t u v n).det ≠ 0 := by
  have e : 1 + (t : ℝ) / (n ⬝ᵥ u) * (n ⬝ᵥ v - n ⬝ᵥ u) =
      ((1 - (t : ℝ)) * (n ⬝ᵥ u) + t * (n ⬝ᵥ v)) / (n ⬝ᵥ u) := by
    field_simp
    ring
  have p := e.trans_ne (div_pos (PT4.Jo.conv_pos t a b) a).ne'
  intro h
  obtain ⟨w,hw,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [slide, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at eq
  have q := congrArg (fun z => n ⬝ᵥ z) eq
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_zero] at q
  have prod : (1 + (t : ℝ) / (n ⬝ᵥ u) * (n ⬝ᵥ v - n ⬝ᵥ u)) * (n ⬝ᵥ w) = 0 := by
    linear_combination q
  have zero : n ⬝ᵥ w = 0 := (mul_eq_zero.1 prod).resolve_left p
  rw [zero, zero_smul, add_zero] at eq
  exact hw eq

private theorem slide_end {u v n : EV 3} (a : 0 < n ⬝ᵥ u) :
    slide 1 u v n *ᵥ u = v := by
  rw [slide, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul, one_div, mul_inv_cancel₀ a.ne', one_smul]
  abel

private theorem lift_step {u v : S → EV 3} (cu : Continuous u) (cv : Continuous v)
    (p : ∀ y, ∃ n, 0 < n ⬝ᵥ u y ∧ 0 < n ⬝ᵥ v y) (h : Lifted u) : Lifted v := by
  let n : S → EV 3 := fun y => unitV (u y) + unitV (v y)
  have pn : ∀ y, 0 < n y ⬝ᵥ u y ∧ 0 < n y ⬝ᵥ v y := fun y => by
    obtain ⟨w, r, s⟩ := p y
    exact bisector r s
  have uc : ∀ w : S → EV 3, Continuous w → (∀ y, 0 < n y ⬝ᵥ w y) →
      Continuous fun y => unitV (w y) := by
    intro w cw pw
    refine ((Real.continuous_sqrt.comp (cw.dotProduct cw)).inv₀ ?_).smul cw
    intro y
    exact (unitV_spec (show w y ≠ 0 by
      intro e; have := pw y; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this)).2.1.ne'
  have cn : Continuous n := (uc u cu fun y => (pn y).1).add (uc v cv fun y => (pn y).2)
  let D := fun (z : I × S) => slide z.1 (u z.2) (v z.2) (n z.2)
  have nd : Contracts (fun y => D (1,y)) := by
    refine ⟨1, D, fun i j => ?_, fun z => slide_det z.1 (pn z.2).1 (pn z.2).2, fun y => ?_, fun y => rfl⟩
    · change Continuous fun z : I × S => D z i j
      have nz : ∀ z : I × S, n z.2 ⬝ᵥ u z.2 ≠ 0 := fun z => (pn z.2).1.ne'
      have dn : Continuous fun z : I × S => (z.1 : ℝ) / (n z.2 ⬝ᵥ u z.2) :=
        (continuous_subtype_val.comp continuous_fst).div ((cn.dotProduct cu).comp continuous_snd) nz
      change Continuous fun z : I × S => (1 : M3) i j +
        ((z.1 : ℝ) / (n z.2 ⬝ᵥ u z.2) * (v z.2 i - u z.2 i)) * n z.2 j
      exact continuous_const.add ((dn.mul (((continuous_apply i).comp (cv.sub cu)).comp
        continuous_snd)).mul (((continuous_apply j).comp cn).comp continuous_snd))
    · ext i j
      simp [D, slide, Matrix.vecMulVec]
  obtain ⟨A, ha, ea⟩ := h
  refine ⟨fun y => D (1,y) * A y, nullG_mul (cont_cls _) nd ha, fun y i => ?_⟩
  have eq : (fun k => A y k 2) = u y := funext (ea y)
  change (D (1,y) *ᵥ (fun k => A y k 2)) i = _
  rw [eq]
  exact congrFun (slide_end (v := v y) (pn y).1) i

/- Put the distinguished direction first, ahead of the two plane axes
and the spare line. Quaternion multiplication lifts a change of this
direction. With it fixed the other columns descend to the quotient. -/
private def order4 : Equiv.Perm (Fin 4) :=
  ⟨![3,1,2,0], ![3,1,2,0], by decide, by decide⟩

private def firstAxis (X : M4) := X.submatrix order4 order4

private def residual (X : M4) : M3 :=
  (PT4.Jk.Qm e1 (firstAxis X)).submatrix Fin.succ Fin.succ

private theorem residual_det {X : M4} (d : X.det ≠ 0) : (residual X).det ≠ 0 := by
  have dx : (firstAxis X).det ≠ 0 := by
    unfold firstAxis
    rw [det_submatrix_equiv_self]
    exact d
  have e : e1 ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1 : ℝ) = 0)
  have p := PT4.Jk.qm_det e (PT4.Jk.col_ne dx) dx
  have r : ∀ i, PT4.Jk.Qm e1 (firstAxis X) i 0 = e1 i := PT4.Jk.qm_col (PT4.Jk.col_ne dx)
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero, r] at p
  · simpa [residual, e1] using p
  · rw [r]
    have : e1 i.succ = 0 := by fin_cases i <;> rfl
    rw [this]; ring

private theorem residual_ct {Z : Type} [TopologicalSpace Z] {X : Z → M4}
    (c : ∀ i j, Continuous fun z => X z i j) (d : ∀ z, (X z).det ≠ 0) (i j : Fin 3) :
    Continuous fun z => residual (X z) i j := by
  refine PT4.Jk.qm_F (cont_cls Z) (v := fun _ => e1) (N := fun z => firstAxis (X z))
    (fun _ => continuous_const) (fun a b => c (order4 a) (order4 b)) (fun z => PT4.Jk.col_ne ?_) i.succ j.succ
  unfold firstAxis
  rw [det_submatrix_equiv_self]
  exact d z

private def restore (t : ℝ) (P : M3) : M3 :=
  !![1,0,0; 0,1,0; -(t * P 2 0), -(t * P 2 1), -1]

private theorem restore_end {P : M3} (p : ∀ i, P i 2 = (1 : M3) i 2) :
    residual (PL.M5.bl P) * restore 1 P = P := by
  have p0 : P 0 2 = 0 := p 0
  have p1 : P 1 2 = 0 := p 1
  have p2 : P 2 2 = 1 := p 2
  have h : (fun a => firstAxis (PL.M5.bl P) a 0) = e1 := by
    funext a; fin_cases a
    exacts [p2, p0, p1, rfl]
  have he : PT4.Jk.Qm e1 (firstAxis (PL.M5.bl P)) = firstAxis (PL.M5.bl P) := by
    rw [← h]
    exact PT4.Jk.qm_self (by rw [h]; intro q; exact one_ne_zero (congrFun q 0 : (1 : ℝ) = 0))
  unfold residual
  rw [he]
  have sub : (firstAxis (PL.M5.bl P)).submatrix Fin.succ Fin.succ =
      !![P 0 0,P 0 1,0; P 1 0,P 1 1,0; 0,0,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [restore, Matrix.mul_apply, Fin.sum_univ_three, p0, p1, p2]

private def Stable (M : S → M3) : Prop :=
  ∃ (K : M4) (H : I × S → M4), (∀ i j, Continuous fun z => H z i j) ∧
    (∀ z, (H z).det ≠ 0) ∧ (∀ y, H (0,y) = K) ∧ ∀ y, H (1,y) = PL.M5.bl (M y)

private theorem finish_plane {P : S → M3} (c : ∀ i j, Continuous fun y => P y i j)
    (p : ∀ y i, P y i 2 = (1 : M3) i 2) (s : Stable P) : Contracts P := by
  obtain ⟨K,H,h,d,h0,h1⟩ := s
  let A : S → M3 := fun y => residual (PL.M5.bl (P y))
  have a : Contracts A := ⟨residual K, fun z => residual (H z), residual_ct h d,
    fun z => residual_det (d z), fun y => congrArg residual (h0 y), fun y => congrArg residual (h1 y)⟩
  have b : Contracts (fun y => restore 1 (P y)) := by
    refine ⟨!![1,0,0; 0,1,0; 0,0,-1], fun z => restore z.1 (P z.2), fun i j => ?_,
      fun z => ?_, fun y => ?_, fun y => rfl⟩
    · change Continuous fun z : I × S => restore z.1 (P z.2) i j
      have t : Continuous fun z : I × S => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      fin_cases i <;> fin_cases j
      exacts [continuous_const, continuous_const, continuous_const, continuous_const,
        continuous_const, continuous_const, (t.mul ((c 2 0).comp continuous_snd)).neg,
        (t.mul ((c 2 1).comp continuous_snd)).neg, continuous_const]
    · norm_num [restore, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [restore]
  have e : (fun y => A y * restore 1 (P y)) = P := funext fun y => restore_end (p y)
  have k := nullG_mul (cont_cls _) a b
  rw [e] at k
  exact k

private theorem cancel_line {M : S → M3} (s : Stable M)
    (l : Lifted fun y i => M y i 2) : Contracts M := by
  obtain ⟨A,a,ea⟩ := l
  let P := fun y => (A y)⁻¹ * M y
  have p : ∀ y i, P y i 2 = (1 : M3) i 2 := by
    intro y i
    change ((A y)⁻¹ * M y) i 2 = _
    have col : (fun k => M y k 2) = fun k => A y k 2 := funext fun k => (ea y k).symm
    change ((A y)⁻¹ *ᵥ (fun k => M y k 2)) i = _
    rw [col]
    exact congrArg (fun N : M3 => N i 2) (Matrix.nonsing_inv_mul _ (nullG_det a y).isUnit)
  obtain ⟨K,H,h,d,h0,h1⟩ := s
  obtain ⟨B,T,t,e,t0,t1⟩ := nullG_inv (cont_cls _) a
  let W := fun z => PL.M5.up (T z) * H z
  have wc : ∀ i j, Continuous fun z => W z i j := by
    intro i j
    have c : ∀ i j, Continuous fun z => PL.M5.up (T z) i j := PL.M5.up_F (cont_cls _) t
    simp only [W, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (c i k).mul (h k j)
  have w1 : ∀ y, W (1,y) = PL.M5.bl (P y) := by
    intro y
    unfold W P
    rw [t1, h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PL.M5.up, PL.M5.bl, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  have pc : ∀ i j, Continuous fun y => P y i j := by
    intro i j
    have eq : (fun y => P y i j) = fun y => W (1,y) i.succ j.succ := by
      funext y; rw [w1]; fin_cases i <;> fin_cases j <;> rfl
    rw [eq]
    exact (wc _ _).comp (Continuous.prodMk_right (1 : I))
  have n : Contracts P := finish_plane pc p ⟨PL.M5.up B * K, W, wc,
    fun z => by unfold W; rw [Matrix.det_mul, PL.M5.up_det]; exact mul_ne_zero (e z) (d z),
    fun y => by unfold W; rw [t0,h0], w1⟩
  have res := nullG_mul (cont_cls _) a n
  have eq : (fun y => A y * P y) = M := by
    funext y
    unfold P
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (nullG_det a y).isUnit, Matrix.one_mul]
  rw [eq] at res
  exact res

private structure Tip (x : U → EV 5) (f : ℕ → Set U) (a b c d : U) : Prop where
  flag : Fl x 5 f
  zero : f 0 = ∅
  ha : a ∈ f 1
  hb : b ∈ f 2
  hb' : b ∉ f 1
  hc : c ∈ f 3
  hc' : c ∉ f 2
  hd : d ∈ f 4
  hd' : d ∉ f 3

-- The homogeneous version of the elementary corner flag construction.
private theorem tip_exists {V : Type} {x : U → EV 5} (hr : rk x Set.univ = 5)
    (h0 : Vf x ∅) (hv : ∀ u, Vf x {u}) {e : V → U} (inj : Function.Injective e)
    (hF : Vf x (Set.range e)) {u : U} (hu : u ∉ Set.range e)
    {L : Set (Set V)} (hL : ∀ Z ∈ L, Vf x (e '' Z))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) :
    ∃ f, Tip x f (e a) (e b) (e c) (e d) ∧ f 4 = Set.range e := by
  have ab : e a ≠ e b := fun q => C.eb.1 (inj q).symm
  have ac : e a ≠ e c := fun q => C.ec.1 (inj q).symm
  have bc : e b ≠ e c := fun q => C.bc (inj q)
  have dA : e d ∉ e '' A.1 := by
    rintro ⟨v, hv, q⟩
    have hv : d ∈ A.1 := inj q ▸ hv
    rcases C.inA d C.ed hv with h | h
    exacts [C.bd h.symm, C.cd h.symm]
  have eAB : e '' A.1 ∩ e '' B.1 = {e a, e b} := by
    ext v; constructor
    · rintro ⟨⟨v, h1, rfl⟩, ⟨v', h2, q⟩⟩
      have h2 : v ∈ B.1 := inj q ▸ h2
      rcases C.eb.2 v (fun f g g' => by rcases C.two f g g' with r | r <;> rw [r]; exacts [h1, h2]) with r | r
      · exact .inl (by rw [r])
      · exact .inr (by rw [r]; rfl)
    · rintro (rfl | rfl)
      exacts [⟨⟨a, C.Aa, rfl⟩, ⟨a, C.Ba, rfl⟩⟩, ⟨⟨b, C.Ab, rfl⟩, ⟨b, C.Bb, rfl⟩⟩]
  have fA := hL _ A.2.1
  have fB := hL _ B.2.1
  have fe : Vf x {e a, e b} := by
    rw [← eAB]; exact PT4.Jk.vf_inter fA fB
  let f : ℕ → Set U := fun i => match i with
    | 0 => ∅ | 1 => {e a} | 2 => {e a, e b} | 3 => e '' A.1 | 4 => Set.range e | _ => Set.univ
  have b1 : e b ∉ ({e a} : Set U) := fun q => ab q.symm
  have c2 : e c ∉ ({e a, e b} : Set U) := by rintro (q | q); exacts [ac q.symm, bc q.symm]
  have s1 : ({e a} : Set U) ⊆ {e a, e b} := fun v hv => .inl hv
  refine ⟨f, ⟨PT4.Jk.chn_fl hr (fun i hi => ?_) (fun i hi => ?_), rfl, rfl, .inr rfl, b1, ⟨c, C.Ac, rfl⟩, c2, ⟨d, rfl⟩, dA⟩, rfl⟩
  · match i, hi with
    | 0, _ => exact ⟨h0, Set.empty_ssubset.2 (Set.singleton_nonempty _)⟩
    | 1, _ => exact ⟨hv _, (Set.ssubset_iff_of_subset s1).2 ⟨e b, .inr rfl, b1⟩⟩
    | 2, _ => exact ⟨fe, (Set.ssubset_iff_of_subset (by rintro _ (rfl | rfl); exacts [⟨a, C.Aa, rfl⟩, ⟨b, C.Ab, rfl⟩])).2 ⟨e c, ⟨c, C.Ac, rfl⟩, c2⟩⟩
    | 3, _ => exact ⟨fA, (Set.ssubset_iff_of_subset (Set.image_subset_range _ _)).2 ⟨e d, ⟨d, rfl⟩, dA⟩⟩
    | 4, _ => exact ⟨hF, (Set.ssubset_iff_of_subset (Set.subset_univ _)).2 ⟨u, trivial, hu⟩⟩
  · match i, hi with
    | i + 5, _ => rfl


private structure Center (x : S → U → EV 5) (l r : S → EV 5) (F : Set U)
    (z : S → EV 5) : Prop where
  ct : Continuous z
  one : ∀ y, l y ⬝ᵥ z y = 1
  zero : ∀ y, r y ⬝ᵥ z y = 0
  onSpan : ∀ y n, (∀ u ∈ F, n ⬝ᵥ x y u = 0) → n ⬝ᵥ z y = 0
  inside : ∀ y (Z : Set U) (n : EV 5), (∀ u ∈ Z, n ⬝ᵥ x y u = 0) →
    (∀ u, u ∉ Z → 0 < n ⬝ᵥ x y u) → (¬ F ⊆ Z) → 0 < n ⬝ᵥ z y

private theorem center_exists {x : S → U → EV 5} (X : PL.M5.Fam (Ct S) x)
    {l r : S → EV 5} (cl : Continuous l) {F : Set U} (ne : F.Nonempty)
    (onF : ∀ y u, u ∈ F → l y ⬝ᵥ x y u = 1 ∧ r y ⬝ᵥ x y u = 0) :
    ∃ z, Center x l r F z := by
  classical
  let s := fun y => bs (x y) F
  have cs : Continuous s := continuous_pi fun i => PT4.Jk.vf_bs (cont_cls S) X.cF F i
  have pos : ∀ y, 0 < l y ⬝ᵥ s y := by
    intro y
    unfold s
    rw [PT4.Jo.dot_bs]
    obtain ⟨v,hv⟩ := ne
    refine Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ v, by rw [ite_eq_left hv, (onF y v hv).1]; exact one_pos⟩
    split_ifs with h
    · rw [(onF y u h).1]; exact zero_le_one
    · exact le_rfl
  refine ⟨fun y => (l y ⬝ᵥ s y)⁻¹ • s y,
    ((cl.dotProduct cs).inv₀ fun y => (pos y).ne').smul cs, fun y => ?_, fun y => ?_,
    fun y n h => ?_, fun y Z n h k ns => ?_⟩
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (pos y).ne']
  · have hz : r y ⬝ᵥ s y = 0 := bs_zero (A := F) (fun u hu => (onF y u hu).2) (fun _ hu => hu)
    rw [dotProduct_smul, hz, smul_zero]
  · have hz : n ⬝ᵥ s y = 0 := bs_zero h (fun _ hu => hu)
    rw [dotProduct_smul, hz, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 (pos y)) (bs_pos h k ns)

private def basis3 (x : U → EV 5) (a b c d : U) : Fin 3 → EV 5 :=
  ![x b - x a, x c - x a, x d - x a]

private def full (z q : EV 5) (B : Fin 3 → EV 5) : M5 :=
  colM ![z, B 0, B 1, B 2, q]

private structure Side (x : S → U → EV 5) (y₀ : S) (l r : S → EV 5)
    (z : S → EV 5) (f : ℕ → Set U) (a b c d : U) : Prop where
  tip : Tip (x y₀) f a b c d
  ctr : Center x l r (f 4) z
  face : ∀ y u, u ∈ f 4 → l y ⬝ᵥ x y u = 1 ∧ r y ⬝ᵥ x y u = 0

private theorem deform_side {x : S → U → EV 5} (X : PL.M5.Fam (Ct S) x) {y₀ : S}
    {l r z q : S → EV 5} {f : ℕ → Set U} {a b c d : U}
    (D : Side x y₀ l r z f a b c d) (cq : Continuous q) (rq : ∀ y, 0 < r y ⬝ᵥ q y)
    (pq : ∀ y n, (∀ u ∈ f 4, n ⬝ᵥ x y u = 0) → (∀ u, u ∉ f 4 → 0 < n ⬝ᵥ x y u) → 0 < n ⬝ᵥ q y) :
    ∃ A B : I × S → M5, MF (Ct (I × S)) A ∧ MF (Ct (I × S)) B ∧
      (∀ w, (A w).det ≠ 0) ∧ (∀ w, (B w).det ≠ 0) ∧
      (∀ y, A (0,y) = colM (flw (x y) f)) ∧
      (∀ w i, A w i 4 = PT4.Jo.seg w.1 (bs (x w.2) Set.univ) (q w.2) i) ∧
      (∀ y, B (0,y) = A (1,y)) ∧ (∀ w i, B w i 4 = q w.2 i) ∧
      ∀ y, B (1,y) = full (z y) (q y) (basis3 (x y) a b c d) := by
  have hg := (PT4.JqE.ct_kcls S).toHCls
  have hx : ∀ u, VF (bc (Ct (I × S))) fun y => x y u := by
    unfold Ct; rw [bc_cont]; exact X.cF
  have cv : ∀ p : S → EV 5, Continuous p → VF (bc (Ct (I × S))) p := by
    unfold Ct; rw [bc_cont]; exact fun p cp i => (continuous_apply i).comp cp
  have k : ∀ u y, ∃ t : ℝ, 0 < t ∧ x y u = t • x y u :=
    fun u y => ⟨1, one_pos, (one_smul ℝ _).symm⟩
  have ch : ∀ y, Chn (x y) f := PT4.Jk.fl_chn (x := x) (x0 := x y₀)
    (fun y Z => ⟨X.one y y₀ Z, X.one y₀ y Z⟩) D.tip.flag
  have t := D.tip
  obtain ⟨A,ac,ad,a0,al,a1⟩ := PT4.Jk.corner_p hg hx ch t.ha t.hb t.hb' t.hc t.hc'
    t.hd t.hd' t.zero (hx a) (hx b) (hx c) (hx d) (cv _ cq) (k a) (k b) (k c) (k d) pq
  have cn := PT4.Jk.corner_c hg (hx a) (hx b) (hx c) (hx d) (cv _ cq) (cv _ D.ctr.ct)
  have aux : ∀ y, ∃ n₁ n₂ n₃ : EV 5,
      (0 < n₁ ⬝ᵥ (x y b - x y a) ∧ n₂ ⬝ᵥ (x y b - x y a) = 0 ∧ 0 < n₂ ⬝ᵥ (x y c - x y a) ∧
      n₃ ⬝ᵥ (x y b - x y a) = 0 ∧ n₃ ⬝ᵥ (x y c - x y a) = 0 ∧ 0 < n₃ ⬝ᵥ (x y d - x y a)) := by
    intro y
    obtain ⟨m,h,j⟩ := vf_form (ch y 1 (by decide)).1
    obtain ⟨n,i,k'⟩ := vf_form (ch y 2 (by decide)).1
    obtain ⟨o,s,u⟩ := vf_form (ch y 3 (by decide)).1
    have a2 := (ch y 1 (by decide)).2.1 t.ha
    have a3 := (ch y 2 (by decide)).2.1 a2
    have b3 := (ch y 2 (by decide)).2.1 t.hb
    refine ⟨m,n,o,?_⟩
    simp [dotProduct_sub, h a t.ha, i a a2, i b t.hb, s a a3, s b b3, s c t.hc,
      j b t.hb', k' c t.hc', u d t.hd']
  obtain ⟨B,bc',bd,b0,bl',b1⟩ := cn (fun y => by
    obtain ⟨m,n,o,w⟩ := aux y
    have a4 := (ch y).sub (show 4 ≤ 5 by decide) (by decide : 1 ≤ 4) t.ha
    have b4 := (ch y).sub (show 4 ≤ 5 by decide) (by decide : 2 ≤ 4) t.hb
    have c4 := (ch y 3 (by decide)).2.1 t.hc
    refine ⟨m,n,o,l y,r y,w,?_⟩
    simp [dotProduct_sub, (D.face y a a4).1, (D.face y a a4).2, (D.face y b b4).1,
      (D.face y b b4).2, (D.face y c c4).1, (D.face y c c4).2, (D.face y d t.hd).1,
      (D.face y d t.hd).2, D.ctr.one y, D.ctr.zero y, rq y])
  refine ⟨A,B,ac,bc',ad,bd,a0,?_,fun y => (b0 y).trans (a1 y).symm,bl',b1⟩
  intro w i
  rw [al, t.flag.2 5 le_rfl]

private def extension (M : M3) : M5 :=
  !![-1,0,0,0,0; 0,M 0 0,M 0 1,M 0 2,0; 0,M 1 0,M 1 1,M 1 2,0;
    0,M 2 0,M 2 1,M 2 2,0; 1,0,0,0,1]

private theorem change_full {B C : Fin 3 → EV 5} {M : M3}
    (r : ∀ j, C j = ∑ i, M i j • B i) (z w : EV 5) :
    full w (z+w) C = full z (z+w) B * extension M := by
  have e : ∀ j i, C j i = M 0 j * B 0 i + M 1 j * B 1 i + M 2 j * B 2 i := by
    intro j i; rw [r, Fin.sum_univ_three]; rfl
  ext i j
  unfold full
  rw [PT4.Jo.col_mul, Fin.sum_univ_five]
  fin_cases j <;> simp [colM, extension, e]

section
variable {x : S → U → EV 5} {y₀ : S} {l r z w : S → EV 5}
    {f g : ℕ → Set U} {a b c d a' b' c' d' : U}

private theorem stabilize (X : PL.M5.Fam (Ct S) x)
    (D : Side x y₀ l r z f a b c d) (E : Side x y₀ r l w g a' b' c' d')
    (dis : Disjoint (f 4) (g 4)) {M : S → M3}
    (rel : ∀ y j, basis3 (x y) a' b' c' d' j = ∑ i, M y i j • basis3 (x y) a b c d i) :
    Stable M ∧ ∀ y, (full (z y) (z y + w y) (basis3 (x y) a b c d)).det ≠ 0 := by
  let q := fun y => z y + w y
  have cq : Continuous q := D.ctr.ct.add E.ctr.ct
  obtain ⟨A,B,ac,bc',ad,bd,a0,al,b0,bl',b1⟩ := deform_side X D cq
    (fun y => by unfold q; rw [dotProduct_add,D.ctr.zero,E.ctr.one]; norm_num)
    (fun y n h k => by
      have np := E.ctr.inside y _ n h k (fun sub => Set.disjoint_left.1 dis (sub E.tip.hd) E.tip.hd)
      unfold q
      rw [dotProduct_add, D.ctr.onSpan y n h, zero_add]
      exact np)
  obtain ⟨A',B',ac',bc'',ad',bd',a0',al',b0',bl'',b1'⟩ := deform_side X E cq
    (fun y => by unfold q; rw [dotProduct_add,D.ctr.one,E.ctr.zero]; norm_num)
    (fun y n h k => by
      have np := D.ctr.inside y _ n h k (fun sub => Set.disjoint_left.1 dis D.tip.hd (sub D.tip.hd))
      unfold q
      rw [dotProduct_add, E.ctr.onSpan y n h, add_zero]
      exact np)
  have hg := (PT4.JqE.ct_kcls S).toHCls
  have hx : ∀ u, VF (bc (Ct (I × S))) fun y => x y u := by
    unfold Ct; rw [bc_cont]; exact X.cF
  have h₀ : Rel (Ct (I × S)) (fun y => A (0,y)) (fun y => A' (0,y)) := by
    simp only [a0,a0']
    exact PT4.Jk.flags_rel hg hx (x0 := x y₀) (fun y Z => ⟨X.one y y₀ Z, X.one y₀ y Z⟩)
      (X.pt y₀) (X.sp y₀) D.tip.flag E.tip.flag
  have h₁ := PT4.Jk.move hg ac ac' ad ad' (fun t i => by rw [al,al']) h₀
  have h₂ : Rel (Ct (I × S)) (fun y => B (0,y)) (fun y => B' (0,y)) := by
    simp only [b0,b0']; exact h₁
  obtain ⟨N,⟨H,k,hc,ho,hs,ht⟩,hn⟩ :=
    PT4.Jk.move hg bc' bc'' bd bd' (fun t i => by rw [bl',bl'']) h₂
  have eq : ∀ y, N y = extension (M y) := by
    intro y
    have e : B' (1,y) = B (1,y) * extension (M y) := by
      rw [b1,b1']; exact change_full (rel y) _ _
    have u : B (1,y) * N y = B (1,y) * extension (M y) := (hn y).symm.trans e
    have v := congrArg (fun Y => (B (1,y))⁻¹ * Y) u
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (bd (1,y)).isUnit, Matrix.one_mul] using v
  refine ⟨⟨PT4.Jk.bl (diagonal k), fun t => PT4.Jk.bl (H (unitInterval.symm t.1,t.2)),
    fun i j => hg.sy _ (hc i.castSucc j.castSucc), fun t => PT4.Jk.bl_det (ho _), ?_, ?_⟩, ?_⟩
  · intro y
    change PT4.Jk.bl (H (unitInterval.symm 0, y)) = PT4.Jk.bl (diagonal k)
    rw [unitInterval.symm_zero, ht]
  · intro y
    change PT4.Jk.bl (H (unitInterval.symm 1, y)) = PL.M5.bl (M y)
    rw [unitInterval.symm_one, hs, eq]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro y
    have := bd (1,y)
    rw [b1] at this
    exact this

private theorem walk (X : PL.M5.Fam (Ct S) x) (F : Fl (x y₀) 5 f) (G : Fl (x y₀) 5 g)
    (ha : a ∈ f 1) (ha' : a' ∈ g 1) (v : U → S → EV 3) (cv : ∀ u, Continuous (v u))
    (edge : ∀ Z, Vf (x y₀) Z → rk (x y₀) Z = 2 → ∀ i ∈ Z, ∀ j ∈ Z,
      ∀ y, ∃ n, 0 < n ⬝ᵥ v i y ∧ 0 < n ⬝ᵥ v j y)
    (h : Lifted (v a)) : Lifted (v a') := by
  let P := fun k : ℕ → Set U => ∃ i ∈ k 1, Lifted (v i)
  have step : ∀ k, Fl (x y₀) 5 k → P k → ∀ j ∈ k 2, Lifted (v j) := by
    rintro k t ⟨i,hi,li⟩ j hj
    exact lift_step (cv i) (cv j)
      (edge _ (t.vf 2) (t.rk_eq (X.sp y₀) (by decide : 2 ≤ 5)) i ((t.1 1 (by decide)).2.1.1 hi) j hj) li
  have pg : P g := by
    refine PT4.Au.flag_conn (X.pt y₀) (X.sp y₀) P 5 le_rfl (fun i k k' _ t pk => ?_)
      f g F G (fun j hj => by rw [F.2 j hj,G.2 j hj]) ⟨a,ha,h⟩
    by_cases r : 1 = i
    · obtain ⟨j,hj,_⟩ := Set.not_subset.1 (t.2.1.1 0 (by decide)).2.1.2
      refine ⟨j,hj,step k t.1 pk j ?_⟩
      rw [← t.2.2.1 2 (by omega)]
      exact (t.2.1.1 1 (by decide)).2.1.1 hj
    · obtain ⟨j,hj,lj⟩ := pk
      exact ⟨j,by rw [t.2.2.1 1 r]; exact hj,lj⟩
  exact step g G pg _ ((G.1 1 (by decide)).2.1.1 ha')

private theorem project_coords {B : Fin 3 → EV 5} {p q m n u : EV 5}
    (h : (full p (p+q) B).det ≠ 0)
    (pm : m ⬝ᵥ p = 1) (pn : n ⬝ᵥ p = 0) (qm : m ⬝ᵥ q = 0) (qn : n ⬝ᵥ q = 1)
    (bm : ∀ i, m ⬝ᵥ B i = 0) (bn : ∀ i, n ⬝ᵥ B i = 0) :
    ∑ i : Fin 3, (-((full p (p+q) B)⁻¹ *ᵥ u) i.succ.castSucc) • B i =
      (m ⬝ᵥ u) • p + (n ⬝ᵥ u) • q - u := by
  let t := (full p (p+q) B)⁻¹ *ᵥ u
  have e : u = t 0 • p + t 1 • B 0 + t 2 • B 1 + t 3 • B 2 + t 4 • (p+q) := by
    have k : u = full p (p+q) B *ᵥ t := by
      unfold t; rw [mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec]
    unfold full at k
    rw [PT4.Jk.colM_mulVec, Fin.sum_univ_five] at k
    exact k
  have em : m ⬝ᵥ u = t 0 + t 4 := by
    rw [e]
    simp [dotProduct_add,dotProduct_smul,pm,qm,bm]
  have en : n ⬝ᵥ u = t 4 := by
    rw [e]
    simp [dotProduct_add,dotProduct_smul,pn,qn,bn]
  rw [Fin.sum_univ_three, em, en]
  change (-t 1) • B 0 + (-t 2) • B 1 + (-t 3) • B 2 = _
  rw [e]; module

private theorem one_vector (X : PL.M5.Fam (Ct S) x)
    (D : Side x y₀ l r z f a b c d) (E : Side x y₀ r l w g a' b' c' d')
    (cl : ∀ y u, 0 ≤ l y ⬝ᵥ x y u) (cr : ∀ y u, 0 ≤ r y ⬝ᵥ x y u)
    (pos : ∀ y u, 0 < l y ⬝ᵥ x y u + r y ⬝ᵥ x y u)
    {M : S → M3} (cm : ∀ i j, Continuous fun y => M y i j)
    (rel : ∀ y j, basis3 (x y) a' b' c' d' j = ∑ i, M y i j • basis3 (x y) a b c d i)
    (det : ∀ y, (full (z y) (z y+w y) (basis3 (x y) a b c d)).det ≠ 0) :
    Lifted (fun y i => M y i 2) := by
  let B := fun y => basis3 (x y) a b c d
  let A := fun y => full (z y) (z y+w y) (B y)
  have cx : ∀ u, Continuous (fun y => x y u) := fun u => continuous_pi (X.cF u)
  have ca : ∀ i j, Continuous fun y => A y i j := by
    intro i j
    have cz := D.ctr.ct
    have cw := E.ctr.ct
    fin_cases j
    · exact (continuous_apply i).comp cz
    · exact (continuous_apply i).comp ((cx b).sub (cx a))
    · exact (continuous_apply i).comp ((cx c).sub (cx a))
    · exact (continuous_apply i).comp ((cx d).sub (cx a))
    · exact (continuous_apply i).comp (cz.add cw)
  let v : U → S → EV 3 := fun u y i => -((A y)⁻¹ *ᵥ x y u) i.succ.castSucc
  have cv : ∀ u, Continuous (v u) := by
    intro u
    have ci : ∀ i j, Continuous fun y => (A y)⁻¹ i j :=
      inv_G (cont_cls S) (W := A) ca det
    refine continuous_pi fun i => ?_
    have row : Continuous fun y => (A y)⁻¹ i.succ.castSucc :=
      continuous_pi (ci i.succ.castSucc)
    exact (row.dotProduct (cx u)).neg
  have sub : ∀ {i : ℕ}, i ≤ 4 → f i ⊆ f 4 := fun {i} hi =>
    (PT4.Jk.fl_chn (x := x) (x0 := x y₀) (fun y Z => ⟨X.one y y₀ Z,X.one y₀ y Z⟩) D.tip.flag y₀).sub
      (show 4 ≤ 5 by decide) hi
  have fa := fun y => D.face y a (sub (by decide : 1 ≤ 4) D.tip.ha)
  have fb := fun y => D.face y b (sub (by decide : 2 ≤ 4) D.tip.hb)
  have fc := fun y => D.face y c (sub (by decide : 3 ≤ 4) D.tip.hc)
  have fd := fun y => D.face y d D.tip.hd
  have ker : ∀ y i, l y ⬝ᵥ B y i = 0 ∧ r y ⬝ᵥ B y i = 0 := by
    intro y i
    fin_cases i <;> simp [B,basis3,dotProduct_sub,(fa y).1,(fa y).2,(fb y).1,
      (fb y).2,(fc y).1,(fc y).2,(fd y).1,(fd y).2]
  have proj : ∀ y u, ∑ i, v u y i • B y i =
      (l y ⬝ᵥ x y u) • z y + (r y ⬝ᵥ x y u) • w y - x y u :=
    fun y u => project_coords (det y) (D.ctr.one y) (D.ctr.zero y) (E.ctr.zero y)
      (E.ctr.one y) (fun i => (ker y i).1) (fun i => (ker y i).2)
  let test : S → EV 5 → EV 3 := fun y (n : EV 5) i => n ⬝ᵥ B y i
  have eval : ∀ y n (t : EV 3), test y n ⬝ᵥ t = n ⬝ᵥ ∑ i, t i • B y i := by
    intro y n t
    rw [dotProduct_comm, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul]; rfl
  have expose : ∀ Z, Vf (x y₀) Z → rk (x y₀) Z < 4 → ∀ y,
      ∃ n : EV 5, (∀ u ∈ Z, 0 < test y n ⬝ᵥ v u y) ∧
        (∀ u ∈ Z, ∀ j, j ∉ Z → 0 < n ⬝ᵥ (x y j - x y u)) := by
    intro Z hz hz' y
    obtain ⟨n,h,k⟩ := vf_form (X.one y₀ y Z hz)
    have pf := D.ctr.inside y Z n h k (fun s => by
      have := PT4.Jk.rk_mono (x y₀) s
      rw [D.tip.flag.rk_eq (X.sp y₀) (by decide : 4 ≤ 5)] at this; omega)
    have pg := E.ctr.inside y Z n h k (fun s => by
      have := PT4.Jk.rk_mono (x y₀) s
      rw [E.tip.flag.rk_eq (X.sp y₀) (by decide : 4 ≤ 5)] at this; omega)
    refine ⟨n,fun u hu => ?_,fun u hu j hj => ?_⟩
    · rw [eval,proj,dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,
        smul_eq_mul,smul_eq_mul,h u hu,sub_zero]
      rcases (cl y u).eq_or_lt with q | q
      · have ps := pos y u
        rw [← q,zero_add] at ps
        exact add_pos_of_nonneg_of_pos (mul_nonneg (cl y u) pf.le) (mul_pos ps pg)
      · exact add_pos_of_pos_of_nonneg (mul_pos q pf) (mul_nonneg (cr y u) pg.le)
    · rw [dotProduct_sub,h u hu,sub_zero]; exact k j hj
  let e : S → EV 3 := fun _ i => (1 : M3) i 2
  have el : Lifted e := ⟨fun _ => 1,
    ⟨1,fun _ => 1,fun _ _ => continuous_const,fun _ => by rw [det_one]; exact one_ne_zero,
      fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  have la : Lifted (v a) := by
    refine lift_step (u := e) continuous_const (cv a) (fun y => ?_) el
    obtain ⟨n,p,q⟩ := expose (f 3) (D.tip.flag.vf 3)
      (by rw [D.tip.flag.rk_eq (X.sp y₀) (by decide : 3 ≤ 5)]; decide) y
    have ha := (D.tip.flag.1 2 (by decide)).2.1.1 ((D.tip.flag.1 1 (by decide)).2.1.1 D.tip.ha)
    refine ⟨test y n,?_,p a ha⟩
    have eq : test y n ⬝ᵥ e y = test y n 2 := by
      simp [e,dotProduct,Matrix.one_apply]
    rw [eq]
    exact q a ha d D.tip.hd'
  have la' := walk X D.tip.flag E.tip.flag D.tip.ha E.tip.ha v cv (fun Z h k i hi j hj y => by
    obtain ⟨n,p,_⟩ := expose Z h (by omega) y
    exact ⟨_,p i hi,p j hj⟩) la
  refine lift_step (cv a') (continuous_pi fun i => cm i 2) (fun y => ?_) la'
  obtain ⟨n,p,q⟩ := expose (g 3) (E.tip.flag.vf 3)
    (by rw [E.tip.flag.rk_eq (X.sp y₀) (by decide : 3 ≤ 5)]; decide) y
  have ha := (E.tip.flag.1 2 (by decide)).2.1.1 ((E.tip.flag.1 1 (by decide)).2.1.1 E.tip.ha)
  refine ⟨test y n,p a' ha,?_⟩
  rw [eval]
  change 0 < n ⬝ᵥ ∑ i, M y i 2 • basis3 (x y) a b c d i
  rw [← rel]
  exact q a' ha d' E.tip.hd'

end

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Jk (HCls KCls bc VF)
open PT4.Jo (M5 Ok colM bs flw Chn)
variable {S U V V' : Type} [Fintype U] [Fintype V] [Fintype V'] [TopologicalSpace S]

/-- **Step 8.f.** -/
theorem two_facets_short {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v') (h : ∀ y, Fct (x y) e) (h' : ∀ y, Fct (x y) e')
    {L : Set (Set V)} {L' : Set (Set V')} (hL : ∀ y Z, Z ∈ L ↔ Vf (x y) (e '' Z)) (hL' : ∀ y Z, Z ∈ L' ↔ Vf (x y) (e' '' Z)) {l1 l2 : S → EV 5} (c1 : Continuous l1) (c2 : Continuous l2) (P : ∀ y, Pos2 (fun v => x y (e v)) (fun v => x y (e' v)) (l1 y) (l2 y))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {a' b' c' d' : V'} {A' B' : Ft L'} (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') :
    (∀ y j, l1 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l1 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0) ∧
    ∃! M : S → M3, (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) ∧ (∀ i j, Continuous fun y => M y i j) ∧ (∀ y, (M y).det ≠ 0) ∧ NullG {f : I × S → ℝ | Continuous f} M := by
  have K := fun y => fct_fac ie (X.pt y) (X.vt y) (h y) (hL y)
  have K' := fun y => fct_fac ie' (X.pt y) (X.vt y) (h' y) (hL' y)
  refine ⟨fun y j => ⟨frm_dot (.inr ⟨rfl, (P y).a1⟩) .., frm_dot (.inl (P y).a2) ..,
    frm_dot (.inl (P y).b1) .., frm_dot (.inr ⟨rfl, (P y).b2⟩) ..⟩, ?_⟩
  have f1 : CV (Ct S) l1 := fun i => (continuous_apply i).comp c1
  have f2 : CV (Ct S) l2 := fun i => (continuous_apply i).comp c2
  obtain ⟨M,cm,dm,rel⟩ := PT4.Jl.frm_rel (cont_cls S)
    (fun v => X.cF (e v)) (fun v => X.cF (e' v)) K K' f1 f2 P C C'
  refine ⟨M,?_,?_⟩
  swap
  · rintro N ⟨r,_⟩
    funext y
    ext i j
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1
      (PT4.Jl.frm_li (K y) (P y).a1 C) (fun k => N y k j - M y k j) ?_ i)
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((r y j).symm.trans (rel y j))
  refine ⟨rel,cm,dm,?_⟩
  rcases isEmpty_or_nonempty S with hs | ⟨⟨y₀⟩⟩
  · exact ⟨1,fun _ => 1,fun i j => continuous_const,fun z => hs.elim z.2,
      fun y => hs.elim y,fun y => hs.elim y⟩
  have dis : Disjoint (Set.range e) (Set.range e') := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact hd i j hj.symm
  have s1 := fun y => form_sign (K' y) (h' y).face (P y).symm a
    (fun i j eq => hd j i eq.symm)
  have s2 := fun y => form_sign (K y) (h y).face (P y) a' hd
  have n1 : ∀ y u, 0 ≤ l1 y ⬝ᵥ x y u := by
    intro y u
    by_cases q : u ∈ Set.range e'
    exacts [((s1 y u).1 q).ge, ((s1 y u).2 q).le]
  have n2 : ∀ y u, 0 ≤ l2 y ⬝ᵥ x y u := by
    intro y u
    by_cases q : u ∈ Set.range e
    exacts [((s2 y u).1 q).ge, ((s2 y u).2 q).le]
  let m := fun y => l1 y + l2 y
  have m0 : ∀ y u, 0 < m y ⬝ᵥ x y u := by
    intro y u
    unfold m
    rw [add_dotProduct]
    by_cases q : u ∈ Set.range e
    · exact add_pos_of_pos_of_nonneg ((s1 y u).2 (Set.disjoint_left.1 dis q)) (n2 y u)
    · exact add_pos_of_nonneg_of_pos (n1 y u) ((s2 y u).2 q)
  let p : S → U → EV 5 := fun y => nr (m y) (x y)
  have Y : PL.M5.Fam (Ct S) p := by
    refine X.tr (fun y => nr_scale (m0 y)) (fun u i => ?_)
    have cx : Continuous fun y => x y u := continuous_pi (X.cF u)
    exact (((c1.add c2).dotProduct cx).inv₀ fun y => (m0 y u).ne').mul (X.cF u i)
  have pe : ∀ y v, p y (e v) = nr (l1 y) (fun j => x y (e j)) v := by
    intro y v
    simp [p,m,nr,add_dotProduct,(P y).a2]
  have pe' : ∀ y v, p y (e' v) = nr (l2 y) (fun j => x y (e' j)) v := by
    intro y v
    simp [p,m,nr,add_dotProduct,(P y).b1]
  have on1 : ∀ y u, u ∈ Set.range e → l1 y ⬝ᵥ p y u = 1 ∧ l2 y ⬝ᵥ p y u = 0 := by
    rintro y _ ⟨v,rfl⟩
    rw [pe]
    exact ⟨nr_one (P y).a1 v, by simp [nr,(P y).a2]⟩
  have on2 : ∀ y u, u ∈ Set.range e' → l2 y ⬝ᵥ p y u = 1 ∧ l1 y ⬝ᵥ p y u = 0 := by
    rintro y _ ⟨v,rfl⟩
    rw [pe']
    exact ⟨nr_one (P y).b2 v, by simp [nr,(P y).b1]⟩
  obtain ⟨z,cz⟩ := center_exists Y (F := Set.range e) c1 ⟨e a,a,rfl⟩ on1
  obtain ⟨w,cw⟩ := center_exists Y (F := Set.range e') c2 ⟨e' a',a',rfl⟩ on2
  have vf : ∀ Z, Vf (x y₀) Z → Vf (p y₀) Z :=
    fun Z => (vf_tr (nr_scale (m0 y₀)) Z).2
  obtain ⟨f,F,ef⟩ := tip_exists (Y.sp y₀) (Y.pt y₀) (Y.vt y₀) ie (vf _ (h y₀).face)
    (u := e' a') (by rintro ⟨v,hv⟩; exact hd v a' hv)
    (L := L) (fun Z hZ => vf _ ((hL y₀ Z).1 hZ)) C
  obtain ⟨g,G,eg⟩ := tip_exists (Y.sp y₀) (Y.pt y₀) (Y.vt y₀) ie' (vf _ (h' y₀).face)
    (u := e a) (by rintro ⟨v,hv⟩; exact hd a v hv.symm)
    (L := L') (fun Z hZ => vf _ ((hL' y₀ Z).1 hZ)) C'
  have D : Side p y₀ l1 l2 z f (e a) (e b) (e c) (e d) :=
    ⟨F, by rw [ef]; exact cz, by rw [ef]; exact on1⟩
  have E : Side p y₀ l2 l1 w g (e' a') (e' b') (e' c') (e' d') :=
    ⟨G, by rw [eg]; exact cw, by rw [eg]; exact on2⟩
  have R : ∀ y j, basis3 (p y) (e' a') (e' b') (e' c') (e' d') j =
      ∑ i, M y i j • basis3 (p y) (e a) (e b) (e c) (e d) i := by
    intro y j
    simp only [basis3,pe,pe']
    exact rel y j
  obtain ⟨st,det⟩ := stabilize Y D E (by rw [ef,eg]; exact dis) R
  refine cancel_line st (one_vector Y D E ?_ ?_ ?_ cm R det)
  · intro y u
    unfold p nr
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (m0 y u)).le (n1 y u)
  · intro y u
    unfold p nr
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (m0 y u)).le (n2 y u)
  · intro y u
    rw [← add_dotProduct]
    change 0 < m y ⬝ᵥ nr (m y) (x y) u
    rw [nr_one (m0 y) u]
    exact zero_lt_one

end
end
end MarkedFacetsShort.FrameNecessity
