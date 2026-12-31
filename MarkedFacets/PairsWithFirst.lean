/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FullSentences
public import MarkedFacets.RotationLoops
public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let A = (A_j) be the joint frame map with the first facet F₁. Write γ(B) for the 3 × 3 matrix of Step 8.c, x_j for the first column of A_j and u_j = x_j/|x_j|.
(1) The pair (F_i, F_j). The joint frame map of the whole system with F_i as the first facet is (A_i⁻¹ A_k)_k. Leave out all facets but F_i and F_j: the form σ and the points c_i, c_j, p of the whole system are an admitted choice for the pair (Step 8.b), and
the frame map of the pair for this choice is (1, A_i⁻¹ A_j). For the choice of the definition p is the mean of c_i and c_j, so c_j - p = -(c_i - p), and the frame map is (1, (-1) ⊕ M), where M is the frame map of the pair; and γ((-1) ⊕ M) = M.
By Step 8.b the two maps are together homotopic to a constant or not, and by Step 8.c, with one point in the contractible space S³ \ {e₁}, this says: M is homotopic to one constant if and only if γ(A_i⁻¹ A_j) is. For i = 1 we have A₁ = 1.
(2) Every map from S² to GL₃(ℝ) is homotopic to a constant. The process of Gram and Schmidt deforms GL₃(ℝ) to O(3), the determinant is constant on S², a constant reflection takes the map to SO(3), and π₂(SO(3)) = 0.
(3) Every map from the space of two different points of S³ \ {e₁} ≅ ℝ³ to GL₃(ℝ) is homotopic to a constant: (t x, t x + (t + (1 - t)/|y - x|)(y - x)) deforms the pairs (x, y) to the pairs (0, w) with |w| = 1, a sphere S². Use (2).
(4) Let i, j ≠ 1 be different, and let γ(A_i) and γ(A_j) be homotopic to constants G_i and G_j. The segments from (u | τ_u⁻¹(0; γ(B))) to B stay in the matrices with the direction u of the first column and do not change γ. So (A_i, A_j) is homotopic to the pair of the matrices
(u_i | τ⁻¹(0; γ(A_i))) and (u_j | τ⁻¹(0; γ(A_j))), and then to the pair with G_i and G_j, and u_i, u_j stay as they are. For all these pairs of matrices γ(B⁻¹ C) is defined and invertible, because the first columns have different directions. So γ(A_i⁻¹ A_j)
is homotopic to a function of the two different points u_i and u_j. By (3) this function is homotopic to a constant. By (1) the pair (F_i, F_j) satisfies its condition.

=== FIDELITY
Printed (the remark after Example 8.4): "In general only the pairs with the first facet enter condition (b) of Step 8.c. If these pairs satisfy their conditions, so do all others. Indeed let i,j≥2 be different. By (b) and the proof of Step 8.c we can deform A_i and A_j into
(x | τ_x⁻¹(0;G)), with x=x_i or x_j and with constant matrices G, so that the directions of x_i and x_j stay as they are. With F_i as reference facet the frame map of the pair (F_i,F_j) is homotopic to γ(A_i⁻¹A_j), by the comparison after (8.2), with F_i in place of F_1. After the deformation this is a function of the two
different points x_i/|x_i| and x_j/|x_j| of S³∖{e₁}≅ℝ³. The space of two different points of ℝ³ has the homotopy type of S², and π₂(GL₃(ℝ))=0."
Lean: S is any topological space, F a continuous family of systems of m ≥ 2 facets with fixed face lists, j0 the first facet. `PairCondition L F i j`: the frame map of the pair (F_i, F_j), for each continuous choice of the forms and each choice of the corners, is homotopic to one
constant in GL₃(ℝ); the frame map of a pair is `IsPairFrameMap` of `Challenge.lean`. `condition_b_iff`: condition (b) for j says exactly that the pair (F_{j0}, F_j) satisfies its condition. `joint_iff_first_pairs`: so the joint frame map is homotopic to one constant if and only if
condition (a) holds and the pairs with the first facet satisfy theirs. `pairs_with_first_facet`: if these pairs do, then so does each pair (F_i, F_j) with i, j ≠ j0 different. The first theorem needs a joint frame map for some continuous choice of the forms;
`pairs_with_first_facet_regular` is the case of a regular family on a non-empty basic set, where such a map exists; it gives all ordered pairs, also (F_j, F_{j0}) (`pair_symm`). `condition_iff_quotient`: the condition of (F_i, F_j) is that γ(A_i⁻¹ A_j) is homotopic to one constant.
`sphere_gl_null` is the second half of the last printed sentence. `two_points_sphere` is a part of its first half. The full first half, and the printed homotopy from the frame map of the pair to γ(A_i⁻¹ A_j), are in `CompletedSentences.lean`. Homotopies are continuous, as in Step 8.c.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `pairs_with_first_facet`, `joint_iff_first_pairs`, `condition_b_iff` and `sphere_gl_null` SAME.
`pairs_with_first_facet_regular` WEAKER: alone it leaves out the continuous families that are not regular; `pairs_with_first_facet` has them.
`condition_iff_quotient` WEAKER: it says that one map is homotopic to one constant if and only if the other is; the printed homotopy between the two maps is missing. `pair_frame_homotopic` in `CompletedSentences.lean` has it.
`two_points_sphere` WEAKER: only one of the two composites is homotopic to the identity; the other one is missing. `two_points_homotopy_type` in `CompletedSentences.lean` has both.
-/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Rotations MarkedFacets.Definitions
open PL.M5 PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf

/-! ## Maps to `GL₃(ℝ)` -/

/-- The space `GL₃(ℝ)`. -/
abbrev G3 : Type := {M : M3 // M.det ≠ 0}

/-- continuous functions as a class -/
abbrev Cts (X : Type) [TopologicalSpace X] : Set (X → ℝ) := {f | Continuous f}

theorem nullG_iff {S : Type} [TopologicalSpace S] {M : S → M3} (f : C(S, G3)) (hf : ∀ y, (f y).1 = M y) : NullG (Cts (I × S)) M ↔ f.Nullhomotopic := by
  constructor
  · rintro ⟨K, H, h1, h2, h3, h4⟩
    rcases isEmpty_or_nonempty S with n | ⟨⟨y0⟩⟩
    · exact ⟨⟨1, by simp⟩, by rw [show f = ContinuousMap.const S _ from ContinuousMap.ext fun y => isEmptyElim y]⟩
    refine ⟨⟨K, h3 y0 ▸ h2 (0, y0)⟩, ContinuousMap.Homotopic.symm ⟨⟨⟨fun x => ⟨H x, h2 x⟩, (by refine Continuous.subtype_mk ?_ _; exact (continuous_matrix h1))⟩, fun y => Subtype.ext (h3 y), fun y => Subtype.ext ((h4 y).trans (hf y).symm)⟩⟩⟩
  · rintro ⟨K, h⟩
    obtain ⟨H⟩ := h.symm
    exact ⟨K.1, fun x => (H x).1, fun i j => (continuous_subtype_val.comp H.continuous).matrix_elem i j, fun x => (H x).2, fun y => congrArg Subtype.val (H.apply_zero y), fun y => (congrArg Subtype.val (H.apply_one y)).trans (hf y)⟩

section sphere
open PL.M6.Deform

/-- the coordinates of one matrix -/
def co (x : G3) : QQ Unit := ⟨fun p => match p.2 with
  | .inl _ => 0
  | .inr (a, b) => x.1 a b, fun i j h => absurd (Subsingleton.elim i j) h, fun _ => x.2⟩

theorem co_cont : Continuous co := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun p => ?_
  rcases p with ⟨_, i | ⟨a, b⟩⟩
  · exact continuous_const
  · exact continuous_subtype_val.matrix_elem a b

/-- the deformation of `GL₃(ℝ)` to `O(3)` -/
theorem to_orth : ∃ g : C(G3, G3), (∀ x, (g x).1ᵀ * (g x).1 = 1) ∧ (ContinuousMap.id G3).Homotopic g := by
  obtain ⟨-, -, h3, h4, -, h6, h7⟩ := MarkedFacets.deform Unit
  let H : I × G3 → G3 := fun x => ⟨gm (hT x.1 (co x.2).1) (), (h3 _ (co x.2).2 x.1 x.1.2.1 x.1.2.2).2 ()⟩
  have cH : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun a b => ?_
    exact ((h6 ((), .inr (a, b))).1).comp (continuous_fst.prodMk (co_cont.comp continuous_snd))
  have e : ∀ x : G3, gm (co x).1 () = x.1 := fun x => rfl
  refine ⟨⟨fun x => H (1, x), cH.comp (continuous_const.prodMk continuous_id)⟩, fun x => ?_, ⟨⟨⟨H, cH⟩, fun x => Subtype.ext ?_, fun x => rfl⟩⟩⟩
  · show (gm (hT ((1 : I) : ℝ) (co x).1) ())ᵀ * gm (hT ((1 : I) : ℝ) (co x).1) () = 1
    rw [gm_hT, Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, e]; exact (h7 x.1 x.2).1
  · show gm (hT ((0 : I) : ℝ) (co x).1) () = x.1
    rw [Set.Icc.coe_zero, h4]; rfl

end sphere

theorem sphere_connected : PreconnectedSpace sphere := by
  have h := (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3)) (by rw [← Module.finrank_eq_rank]; simp) 0 (zero_le_one' ℝ)).isPreconnected
  have : IsPreconnected sphere := by
    have e : sphere = (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) '' Metric.sphere 0 1 := by
      ext u
      constructor
      · intro hu
        refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
        have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [hu']
      · rintro ⟨x, hx, rfl⟩
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at hx
        have h2 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := hx
        simp only [Real.norm_eq_abs, sq_abs] at h2
        exact h2
    rw [e]
    exact h.image _ (PiLp.continuous_ofLp 2 _).continuousOn
  exact Subtype.preconnectedSpace this

/-- the constant change that makes the determinant `1` -/
def dg (s : ℝ) : M3 := !![1, 0, 0; 0, 1, 0; 0, 0, s]

/-- **`π₂(GL₃(ℝ)) = 0`**: each continuous map from `S²` to `GL₃(ℝ)` is homotopic to a constant. -/
theorem sphere_gl_null (f : C(sphere, G3)) : f.Nullhomotopic := by
  obtain ⟨g, go, gh⟩ := to_orth
  have fg : f.Homotopic (g.comp f) := by
    have := ContinuousMap.Homotopic.comp gh (ContinuousMap.Homotopic.refl f)
    rwa [ContinuousMap.id_comp] at this
  have PC := sphere_connected
  have cd : Continuous fun u : sphere => (g (f u)).1.det := (continuous_subtype_val.comp (g.continuous.comp f.continuous)).matrix_det
  have sq : ∀ u : sphere, (g (f u)).1.det ^ 2 = 1 := fun u => by
    have := congrArg Matrix.det (go (f u))
    rw [det_mul, det_transpose, det_one] at this; rw [sq]; exact this
  obtain ⟨s, s2, hs⟩ : ∃ s : ℝ, s * s = 1 ∧ ∀ u, (g (f u)).1.det = s := by
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq (f := fun u : sphere => (g (f u)).1.det) cd.continuousOn (fun u _ => sq u) with h | h
    · exact ⟨1, by norm_num, fun u => h (Set.mem_univ u)⟩
    · exact ⟨-1, by norm_num, fun u => h (Set.mem_univ u)⟩
  have dd : dg s * dg s = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_three, s2]
  have dt : (dg s)ᵀ = dg s := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have d1 : (dg s).det = s := by simp [dg, det_fin_three]
  let k : C(sphere, SO3) := ⟨fun u => ⟨(g (f u)).1 * dg s, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    refine ⟨?_, by rw [det_mul, hs, d1, s2]⟩
    show ((g (f u)).1 * dg s)ᵀ * ((g (f u)).1 * dg s) = 1
    rw [transpose_mul, dt, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (dg s), go, Matrix.one_mul, dd]⟩,
    (by refine Continuous.subtype_mk ?_ _; exact ((continuous_subtype_val.comp (g.continuous.comp f.continuous)).matrix_mul continuous_const))⟩
  let r : C(SO3, G3) := ⟨fun x => ⟨x.1 * dg s, by
    rw [det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 x.2).2, d1, one_mul]; rintro rfl; norm_num at s2⟩, (by refine Continuous.subtype_mk ?_ _; exact (continuous_subtype_val.matrix_mul continuous_const))⟩
  have e : g.comp f = r.comp k := ContinuousMap.ext fun u => Subtype.ext (by
    show (g (f u)).1 = (g (f u)).1 * dg s * dg s
    rw [Matrix.mul_assoc, dd, Matrix.mul_one])
  obtain ⟨c, hc⟩ := (sphere_rotations_null k).comp_right r
  exact ⟨c, fg.trans (e ▸ hc)⟩

/-! ## Two different points -/

/-- the space of two different points of `ℝ³` -/
abbrev P3 : Type := {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) // p.1 ≠ p.2}

theorem nn_pos {x : Fin 3 → ℝ} (h : x ≠ 0) : 0 < Remarks.nn x := by
  refine lt_of_le_of_ne (nn_nonneg x) fun e => h ?_
  have h0 := sq_nonneg (x 0); have h1 := sq_nonneg (x 1); have h2 := sq_nonneg (x 2)
  unfold Remarks.nn at e
  have a0 : x 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) h0)
  have a1 : x 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) h1)
  have a2 : x 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) h2)
  funext i
  fin_cases i
  exacts [a0, a1, a2]

/-- The space of two different points of `ℝ³` and `S²`, in the form that is used here: the identity is homotopic to a map through `S²`. The full statement is `two_points_homotopy_type` in `CompletedSentences.lean`. -/
theorem two_points_sphere : ∃ (r : C(P3, sphere)) (ι : C(sphere, P3)), (ι.comp r).Homotopic (ContinuousMap.id P3) := by
  have ne : ∀ p : P3, p.1.2 - p.1.1 ≠ 0 := fun p => sub_ne_zero.2 (Ne.symm p.2)
  have c1 : Continuous fun p : P3 => p.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : P3 => p.1.2 := continuous_snd.comp continuous_subtype_val
  let ρ : P3 → ℝ := fun p => √(Remarks.nn (p.1.2 - p.1.1))
  have ρ0 : ∀ p, 0 < ρ p := fun p => Real.sqrt_pos.2 (nn_pos (ne p))
  have cn : Continuous Remarks.nn := by unfold Remarks.nn; fun_prop
  have cρ : Continuous ρ := Real.continuous_sqrt.comp (cn.comp (c2.sub c1))
  have cv : Continuous fun p : P3 => (ρ p)⁻¹ • (p.1.2 - p.1.1) := (cρ.inv₀ fun p => (ρ0 p).ne').smul (c2.sub c1)
  let r : C(P3, sphere) := ⟨fun p => ⟨(ρ p)⁻¹ • (p.1.2 - p.1.1), by
    have q : ρ p ^ 2 = Remarks.nn (p.1.2 - p.1.1) := Real.sq_sqrt (nn_nonneg _)
    show ((ρ p)⁻¹ * _) ^ 2 + ((ρ p)⁻¹ * _) ^ 2 + ((ρ p)⁻¹ * _) ^ 2 = 1
    have : (ρ p)⁻¹ ^ 2 * Remarks.nn (p.1.2 - p.1.1) = 1 := by rw [← q, ← mul_pow, inv_mul_cancel₀ (ρ0 p).ne', one_pow]
    unfold Remarks.nn at this
    linear_combination this⟩, (by refine Continuous.subtype_mk ?_ _; exact cv)⟩
  let ι : C(sphere, P3) := ⟨fun w => ⟨(0, w.1), fun h => by
    have h' : (0 : Fin 3 → ℝ) = w.1 := h
    have := w.2; rw [← h'] at this
    have : (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := this
    norm_num at this⟩, (by refine Continuous.subtype_mk ?_ _; exact (continuous_const.prodMk continuous_subtype_val))⟩
  have t0 : ∀ x : I × P3, 0 < (x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹ := fun x => by
    have h1 := x.1.2.1; have h2 := x.1.2.2; have h3 := inv_pos.2 (ρ0 x.2)
    rcases h1.eq_or_lt with q | q
    · rw [← q]; simpa using h3
    · have := mul_nonneg (sub_nonneg.2 h2) h3.le; linarith
  have s : Continuous fun x : I × P3 => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨r, ι, ⟨⟨⟨fun x => ⟨((x.1 : ℝ) • x.2.1.1, (x.1 : ℝ) • x.2.1.1 + ((x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹) • (x.2.1.2 - x.2.1.1)), fun h => ?_⟩, ?_⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · have h' : (x.1 : ℝ) • x.2.1.1 = (x.1 : ℝ) • x.2.1.1 + ((x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹) • (x.2.1.2 - x.2.1.1) := h
    exact smul_ne_zero (t0 x).ne' (ne x.2) (left_eq_add.1 h')
  · have a : Continuous fun x : I × P3 => (x.1 : ℝ) • x.2.1.1 := s.smul (c1.comp continuous_snd)
    exact (by refine Continuous.subtype_mk ?_ _; exact (a.prodMk (a.add ((s.add ((continuous_const.sub s).mul ((cρ.comp continuous_snd).inv₀ fun x => (ρ0 _).ne'))).smul ((c2.sub c1).comp continuous_snd)))))
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((0 : I) : ℝ) • p.1.1 = 0; simp
    · show ((0 : I) : ℝ) • p.1.1 + (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * (ρ p)⁻¹) • (p.1.2 - p.1.1) = (ρ p)⁻¹ • (p.1.2 - p.1.1); simp
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((1 : I) : ℝ) • p.1.1 = p.1.1; simp
    · show ((1 : I) : ℝ) • p.1.1 + (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * (ρ p)⁻¹) • (p.1.2 - p.1.1) = p.1.2; simp

/-- the pairs in `S³ \ {e₁}` are the pairs in `ℝ³` -/
theorem two_points_null (f : C(TwoPoints, G3)) : f.Nullhomotopic := by
  let a : C(TwoPoints, P3) := ⟨fun p => ⟨(ster p.1.1, ster p.1.2), fun h => p.2 (sterHomeo.injective h)⟩,
    (by refine Continuous.subtype_mk ?_ _; exact ((sterHomeo.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk (sterHomeo.continuous.comp (continuous_snd.comp continuous_subtype_val))))⟩
  let b : C(P3, TwoPoints) := ⟨fun p => ⟨(sterInv p.1.1, sterInv p.1.2), fun h => p.2 (sterHomeo.symm.injective h)⟩,
    (by refine Continuous.subtype_mk ?_ _; exact ((sterHomeo.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk (sterHomeo.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))))⟩
  have ba : b.comp a = ContinuousMap.id _ := ContinuousMap.ext fun p => Subtype.ext (Prod.ext (sterHomeo.left_inv _) (sterHomeo.left_inv _))
  obtain ⟨r, ι, h⟩ := two_points_sphere
  have h1 : (((f.comp b).comp ι).comp r).Nullhomotopic := (sphere_gl_null ((f.comp b).comp ι)).comp_left r
  have h2 : (((f.comp b).comp ι).comp r).Homotopic (f.comp b) := by
    have := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (f.comp b)) h
    rwa [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc] at this
  obtain ⟨c, hc⟩ := h1
  have h3 : (f.comp b).Nullhomotopic := ⟨c, h2.symm.trans hc⟩
  have := h3.comp_left a
  rwa [ContinuousMap.comp_assoc, ba, ContinuousMap.comp_id] at this

/-! ## The matrix `γ(B⁻¹ C)` -/

theorem ne_e1 {u : EV 4} (h : u ⬝ᵥ u = 1) : u ≠ e1 ↔ u 0 ≠ 1 :=
  ⟨fun k q => unit_ne h k (by rw [q, sub_self]), fun k q => k (by rw [q]; rfl)⟩

/-- the condition on one matrix: invertible, and the first column has not the direction `e₁` -/
def Good (B : M4) : Prop := B.det ≠ 0 ∧ un (fcol B) ≠ e1

theorem gam_ne {B : M4} (h : Good B) : (gam B).det ≠ 0 := fun q => by
  have := det_cg (un_unit (fcol_ne h.1)).1 h.2 (un_unit (fcol_ne h.1)).2.2
  exact h.1 (this.trans (by rw [show cg (un (fcol B)) B = gam B from rfl, q, mul_zero]))

/-- the space of the pairs `(B, C)` for which `(1, B, C)` is in `𝒲₃` -/
abbrev W3 : Type := {p : M4 × M4 // Good p.1 ∧ Good p.2 ∧ un (fcol p.1) ≠ un (fcol p.2)}

theorem good_quot {B C : M4} (hB : Good B) (hC : Good C) (h : un (fcol B) ≠ un (fcol C)) : Good (B⁻¹ * C) := by
  have uB : IsUnit B.det := isUnit_iff_ne_zero.2 hB.1
  have d : (B⁻¹ * C).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero (isUnit_iff_ne_zero.1 (B.isUnit_nonsing_inv_det uB)) hC.1
  refine ⟨d, fun q => h ?_⟩
  obtain ⟨-, r0, e⟩ := un_unit (fcol_ne d)
  rw [q] at e
  set r := √(fcol (B⁻¹ * C) ⬝ᵥ fcol (B⁻¹ * C))
  have mc : ∀ X Y : M4, fcol (X * Y) = X *ᵥ fcol Y := fun X Y => rfl
  have e1c : B *ᵥ e1 = fcol B := by rw [← fcol_one, ← mc, Matrix.mul_one]
  have : fcol C = r • fcol B := by
    rw [← e1c, ← mulVec_smul, ← e, ← mc, ← Matrix.mul_assoc, B.mul_nonsing_inv uB, Matrix.one_mul]
  obtain ⟨u1, p, k⟩ := un_unit (fcol_ne hB.1)
  rw [this]
  conv_rhs => rw [k, smul_smul, un_smul u1 (mul_pos r0 p)]

theorem fcol_cont {X : Type} [TopologicalSpace X] {B : X → M4} (h : Continuous B) : Continuous fun x => fcol (B x) := continuous_pi fun a => h.matrix_elem a 0

theorem un_good_cont {X : Type} [TopologicalSpace X] {B : X → M4} (h : Continuous B) (g : ∀ x, Good (B x)) : Continuous fun x => un (fcol (B x)) := un_cont (fcol_cont h) fun x => fcol_ne (g x).1

theorem gam_cont {X : Type} [TopologicalSpace X] {B : X → M4} (h : Continuous B) (g : ∀ x, Good (B x)) : Continuous fun x => gam (B x) :=
  ((rot_cont (un_good_cont h g) fun x => unit_ne (un_unit (fcol_ne (g x).1)).1 (g x).2).matrix_mul h).matrix_submatrix _ _

/-- the map `(B, C) ↦ γ(B⁻¹ C)` -/
noncomputable def Quo : C(W3, G3) := ⟨fun p => ⟨gam (p.1.1⁻¹ * p.1.2), gam_ne (good_quot p.2.1 p.2.2.1 p.2.2.2)⟩, by
  have c1 : Continuous fun p : W3 => p.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : W3 => p.1.2 := continuous_snd.comp continuous_subtype_val
  have ci : Continuous fun p : W3 => p.1.1⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (c1.matrix_det.inv₀ fun p => p.2.1.1).smul c1.matrix_adjugate
  exact (by refine Continuous.subtype_mk ?_ _; exact (gam_cont (ci.matrix_mul c2) fun p => good_quot p.2.1 p.2.2.1 p.2.2.2))⟩

/-- the matrix `(u | τ_u⁻¹(0; G))` -/
theorem rinv_good {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) {G : M3} (hG : G.det ≠ 0) : Good (rinv u G) ∧ un (fcol (rinv u G)) = u := by
  have e : un (fcol (rinv u G)) = u := by rw [rinv_col]; have := un_smul h one_pos; rwa [one_smul] at this
  refine ⟨⟨?_, by rw [e]; exact h1⟩, e⟩
  rw [det_cg h h1 ((rinv_col u G).trans (one_smul ℝ _).symm), cg_rinv h h1]
  exact mul_ne_zero (by norm_num) hG

theorem rinv_cont {X : Type} [TopologicalSpace X] {u : X → EV 4} {G : X → M3} (cu : Continuous u) (cG : Continuous G) (h : ∀ x, u x ⬝ᵥ u x = 1 ∧ u x ≠ e1) : Continuous fun x => rinv (u x) (G x) :=
  (rot_cont cu fun x => unit_ne (h x).1 (h x).2).matrix_transpose.matrix_mul (bl_cont fun i j => cG.matrix_elem i j)

/-- the segment from `(u | τ_u⁻¹(0; γ(B)))` to `B` -/
noncomputable def seg (t : ℝ) (B : M4) : M4 := (1 - t) • rinv (un (fcol B)) (gam B) + t • B

theorem seg_good {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {B : M4} (h : Good B) : Good (seg t B) ∧ un (fcol (seg t B)) = un (fcol B) := by
  obtain ⟨u1, p, e⟩ := un_unit (fcol_ne h.1)
  set u := un (fcol B) with hu
  set r := √(fcol B ⬝ᵥ fcol B)
  have c0 : 0 < (1 - t) + t * r := by
    rcases t0.eq_or_lt with q | q
    · rw [← q]; norm_num
    · have := mul_pos q p; linarith
  have f : fcol (seg t B) = ((1 - t) + t * r) • u := by
    have : fcol (seg t B) = (1 - t) • fcol (rinv u (gam B)) + t • fcol B := rfl
    rw [this, rinv_col, add_smul, mul_smul, ← e]
  have g : cg u (seg t B) = gam B := by
    have a2 : ∀ (s t : ℝ) (X Y : M4), cg u (s • X + t • Y) = s • cg u X + t • cg u Y := fun s t X Y => by
      unfold cg; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; rfl
    show cg u ((1 - t) • rinv u (gam B) + t • B) = _
    rw [a2, cg_rinv u1 h.2, show cg u B = gam B from rfl, ← add_smul, sub_add_cancel, one_smul]
  have e' : un (fcol (seg t B)) = u := by rw [f, un_smul u1 c0]
  refine ⟨⟨?_, by rw [e']; exact h.2⟩, e'⟩
  rw [det_cg u1 h.2 f, g]
  exact mul_ne_zero (neg_ne_zero.2 c0.ne') (gam_ne h)

theorem seg_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {B : X → M4} (ct : Continuous t) (h : Continuous B) (g : ∀ x, Good (B x)) : Continuous fun x => seg (t x) (B x) :=
  ((continuous_const.sub ct).smul (rinv_cont (un_good_cont h g) (gam_cont h g) fun x => ⟨(un_unit (fcol_ne (g x).1)).1, (g x).2⟩)).add (ct.smul h)

theorem punct_e1 (v : Punct) : v.1 ⬝ᵥ v.1 = 1 ∧ v.1 ≠ e1 := ⟨v.2.1, (ne_e1 v.2.1).2 v.2.2⟩

/-- the pair of matrices from two points and two frames -/
noncomputable def Mk : C(TwoPoints × G3 × G3, W3) := ⟨fun q => ⟨(rinv q.1.1.1.1 q.2.1.1, rinv q.1.1.2.1 q.2.2.1),
    (rinv_good (punct_e1 _).1 (punct_e1 _).2 q.2.1.2).1, (rinv_good (punct_e1 _).1 (punct_e1 _).2 q.2.2.2).1, by
      show un (fcol (rinv _ _)) ≠ un (fcol (rinv _ _))
      rw [(rinv_good (punct_e1 _).1 (punct_e1 _).2 q.2.1.2).2, (rinv_good (punct_e1 _).1 (punct_e1 _).2 q.2.2.2).2]
      exact fun h => q.1.2 (Subtype.ext h)⟩, by
  have a : Continuous fun q : TwoPoints × G3 × G3 => q.1.1.1.1 := continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have b : Continuous fun q : TwoPoints × G3 × G3 => q.1.1.2.1 := continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have c : Continuous fun q : TwoPoints × G3 × G3 => q.2.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have d : Continuous fun q : TwoPoints × G3 × G3 => q.2.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (by refine Continuous.subtype_mk ?_ _; exact ((rinv_cont a c fun _ => punct_e1 _).prodMk (rinv_cont b d fun _ => punct_e1 _)))⟩

/-- **The deformation of the remark.** Let `X y` and `Y y` be matrices such that `(1, X y, Y y)` is in `𝒲₃`. If `γ(X)` and `γ(Y)` are homotopic to one constant, so is `γ(X⁻¹ Y)`. -/
theorem quotient_null {S : Type} [TopologicalSpace S] {X Y : S → M4} (cX : Continuous X) (cY : Continuous Y) (gX : ∀ y, Good (X y)) (gY : ∀ y, Good (Y y)) (ne : ∀ y, un (fcol (X y)) ≠ un (fcol (Y y)))
    (nX : NullG (Cts (I × S)) fun y => gam (X y)) (nY : NullG (Cts (I × S)) fun y => gam (Y y)) : NullG (Cts (I × S)) fun y => gam ((X y)⁻¹ * Y y) := by
  let f : C(S, W3) := ⟨fun y => ⟨(X y, Y y), gX y, gY y, ne y⟩, (by refine Continuous.subtype_mk ?_ _; exact (cX.prodMk cY))⟩
  let kX : C(S, G3) := ⟨fun y => ⟨gam (X y), gam_ne (gX y)⟩, (by refine Continuous.subtype_mk ?_ _; exact (gam_cont cX gX))⟩
  let kY : C(S, G3) := ⟨fun y => ⟨gam (Y y), gam_ne (gY y)⟩, (by refine Continuous.subtype_mk ?_ _; exact (gam_cont cY gY))⟩
  have pu : ∀ {B : M4}, Good B → un (fcol B) ⬝ᵥ un (fcol B) = 1 ∧ un (fcol B) 0 ≠ 1 := fun h => ⟨(un_unit (fcol_ne h.1)).1, (ne_e1 (un_unit (fcol_ne h.1)).1).1 h.2⟩
  have hu : Continuous fun y => (⟨un (fcol (X y)), pu (gX y)⟩ : Punct) := by refine Continuous.subtype_mk ?_ _; exact un_good_cont cX gX
  have hv : Continuous fun y => (⟨un (fcol (Y y)), pu (gY y)⟩ : Punct) := by refine Continuous.subtype_mk ?_ _; exact un_good_cont cY gY
  let w : C(S, TwoPoints) := ⟨fun y => ⟨(⟨un (fcol (X y)), pu (gX y)⟩, ⟨un (fcol (Y y)), pu (gY y)⟩), fun h => ne y (congrArg Subtype.val h)⟩,
    by refine Continuous.subtype_mk ?_ _; exact hu.prodMk hv⟩
  refine (nullG_iff (Quo.comp f) fun y => rfl).2 ?_
  obtain ⟨KX, hX⟩ := (nullG_iff kX fun y => rfl).1 nX
  obtain ⟨KY, hY⟩ := (nullG_iff kY fun y => rfl).1 nY
  -- the segments
  have h1 : (Mk.comp (w.prodMk (kX.prodMk kY))).Homotopic f := by
    have s : Continuous fun x : I × S => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    refine ⟨⟨⟨fun x => ⟨(seg x.1 (X x.2), seg x.1 (Y x.2)), (seg_good x.1.2.1 x.1.2.2 (gX x.2)).1, (seg_good x.1.2.1 x.1.2.2 (gY x.2)).1, ?_⟩, ?_⟩, fun y => ?_, fun y => ?_⟩⟩
    · show un (fcol (seg _ _)) ≠ un (fcol (seg _ _))
      rw [(seg_good x.1.2.1 x.1.2.2 (gX x.2)).2, (seg_good x.1.2.1 x.1.2.2 (gY x.2)).2]; exact ne x.2
    · exact (by refine Continuous.subtype_mk ?_ _; exact ((seg_cont s (cX.comp continuous_snd) fun x => gX x.2).prodMk (seg_cont s (cY.comp continuous_snd) fun x => gY x.2)))
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · show seg ((0 : I) : ℝ) (X y) = rinv (un (fcol (X y))) (gam (X y)); simp [seg]
      · show seg ((0 : I) : ℝ) (Y y) = rinv (un (fcol (Y y))) (gam (Y y)); simp [seg]
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · show seg ((1 : I) : ℝ) (X y) = X y; simp [seg]
      · show seg ((1 : I) : ℝ) (Y y) = Y y; simp [seg]
  -- constant frames
  have h2 : (w.prodMk (kX.prodMk kY)).Homotopic (w.prodMk ((ContinuousMap.const S KX).prodMk (ContinuousMap.const S KY))) :=
    ContinuousMap.Homotopic.prodMk (ContinuousMap.Homotopic.refl w) (ContinuousMap.Homotopic.prodMk hX hY)
  let Ψ : C(TwoPoints, G3) := Quo.comp (Mk.comp ((ContinuousMap.id _).prodMk ((ContinuousMap.const _ KX).prodMk (ContinuousMap.const _ KY))))
  obtain ⟨c, hc⟩ := (two_points_null Ψ).comp_left w
  refine ⟨c, ?_⟩
  have h3 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl Quo) (h1.symm.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl Mk) h2))
  exact h3.trans hc

/-! ## The pairs -/

section pairs
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5}

theorem mean_two {W : Fin 2 → Type} [∀ n, Fintype (W n)] (l : Fin 2 → EV 5) (g : ∀ n, W n → EV 5) : ctr l g 1 - pM l g = -(ctr l g 0 - pM l g) := by
  unfold pM
  rw [Fin.sum_univ_two, Fintype.card_fin]
  funext a
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast; ring

/-- the frame map of a pair as a joint frame map -/
theorem pair_joint {W : Fin 2 → Type} [∀ n, Fintype (W n)] {L' : ∀ n, Set (Set (W n))} {g : S → ∀ n, W n → EV 5} (cg : ∀ n v i, Continuous fun y => g y n v i) (K : ∀ y n, Fac3 (L' n) (g y n))
    {M : S → M3} (hM : IsPairFrameMap (ContinuousFunctions S) L' g M) :
    ∃ (D : Dat S (Fin 2) W) (A : Fin 2 → S → M4), IsCh (Cts S) L' g D ∧ IsOm D g 0 A ∧ (∀ y, gam (A 1 y) = M y) ∧ ∀ y, un (fcol (A 1 y)) = -e1 := by
  obtain ⟨l, a, b, c, d, hc, r⟩ := hM
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have J2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have ub : ∀ y, un (fcol (bl (M y))) = -e1 := fun y => by
    have : fcol (bl (M y)) = -e1 := by funext i; fin_cases i <;> simp [fcol, bl, e1]
    rw [this]
    have := un_smul (u := -e1) (by simp [e1, dotProduct, Fin.sum_univ_four]) one_pos
    rwa [one_smul] at this
  refine ⟨stdD l g a b c d, fun n y => if n = 0 then 1 else bl (M y), isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3, fun y n m => ?_, fun y => ?_, fun y => ?_⟩
  · fin_cases n
    · show _ = ∑ i, (1 : M4) i m • _
      rw [Finset.sum_eq_single m (fun i _ q => by rw [one_apply_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ _) q), one_apply_eq, one_smul]; rfl
    · show (stdD l g a b c d).M g y 1 m = ∑ i, bl (M y) i m • (stdD l g a b c d).M g y 0 i
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun k => ?_) m
      · have e : ∀ i : Fin 3, bl (M y) i.succ 0 = 0 := fun i => by fin_cases i <;> rfl
        rw [Finset.sum_eq_zero fun i _ => by rw [e, zero_smul], add_zero]
        show ctr _ _ 1 - pM _ _ = (-1 : ℝ) • (ctr _ _ 0 - pM _ _)
        rw [neg_one_smul]; exact mean_two _ _
      · have e : bl (M y) 0 k.succ = 0 := by fin_cases k <;> rfl
        have e' : ∀ i : Fin 3, bl (M y) i.succ k.succ = M y i k := fun i => by fin_cases i <;> fin_cases k <;> rfl
        rw [e, zero_smul, zero_add]
        simp only [e']
        have q : (∑ i, l i y) = sgm fun j => l j y := rfl
        have := r y k
        rw [q] at this
        exact this
  · show gam (if (1 : Fin 2) = 0 then 1 else bl (M y)) = M y
    rw [ite_eq_right (by decide)]
    unfold gam; rw [ub]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PL.M5.cg, PL.M5.rot, bl, e1, Matrix.mul_apply, Fin.sum_univ_four]
  · show un (fcol (if (1 : Fin 2) = 0 then 1 else bl (M y))) = -e1
    rw [ite_eq_right (by decide)]; exact ub y

/-- for a pair, condition (a) of Step 8.c always holds: `S³ \ {e₁}` is contractible -/
theorem pts_two {A : Fin 2 → S → M4} (cA : ∀ n a b, Continuous fun y => A n y a b) (g : ∀ y, Good (A 1 y)) : NullPts (0 : Fin 2) fun n y => un (fcol (A n y)) := by
  have cP : ContractibleSpace Punct := two_points_bundle.1
  have c := un_good_cont (continuous_matrix (cA 1)) g
  let f : C(S, Punct) := ⟨fun y => ⟨un (fcol (A 1 y)), (un_unit (fcol_ne (g y).1)).1, (ne_e1 (un_unit (fcol_ne (g y).1)).1).1 (g y).2⟩, (by refine Continuous.subtype_mk ?_ _; exact c)⟩
  obtain ⟨p, hp⟩ := (id_nullhomotopic Punct).comp_left f
  obtain ⟨H⟩ := hp.symm
  have o : ∀ n : Fin 2, n ≠ 0 → n = 1 := fun n h => by omega
  refine ⟨fun _ => p.1, fun _ x => (H x).1, fun _ _ => continuous_subtype_val.comp H.continuous, fun _ _ x => punct_e1 _, fun i j hi hj ij => absurd ((o i hi).trans (o j hj).symm) ij, fun _ _ y => congrArg Subtype.val (H.apply_zero y), fun n hn y => ?_⟩
  rw [o n hn]; exact congrArg Subtype.val (H.apply_one y)

/-- for two facets, homotopic to one constant means `γ` homotopic to one constant -/
theorem null_two {A : Fin 2 → S → M4} (cA : ∀ n a b, Continuous fun y => A n y a b) (h : ∀ y, A 0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) :
    NullW 0 (Cts (I × S)) A ↔ NullG (Cts (I × S)) fun y => gam (A 1 y) := by
  have g : ∀ y, Good (A 1 y) := fun y => ⟨(h y).2.1 1, ((dir_W (B := fun j => A j y) (h y).1 (h y).2.1 (h y).2.2).1 1 (by decide)).2⟩
  rw [show NullW 0 (Cts (I × S)) A ↔ _ from MarkedFacets.split 0 cA (fun y => (h y).1) (fun j y => (h y).2.1 j) fun y => (h y).2.2]
  exact ⟨fun k => k.2 1 (by decide), fun k => ⟨pts_two cA g, fun n hn => by rw [show n = 1 by omega]; exact k⟩⟩

/-- a frame map of the pair exists for each continuous choice -/
theorem frame_two {W : Fin 2 → Type} [∀ n, Fintype (W n)] {L' : ∀ n, Set (Set (W n))} {g : S → ∀ n, W n → EV 5} (cg : ∀ n v i, Continuous fun y => g y n v i) (K : ∀ y n, Fac3 (L' n) (g y n))
    {l : Fin 2 → S → EV 5} {a b c d : ∀ n, W n} (h : IsChoice (ContinuousFunctions S) L' g l a b c d) : ∃ M, IsPairFrameMap (ContinuousFunctions S) L' g M := by
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 h
  obtain ⟨B0, B0', C0⟩ := h3 0
  obtain ⟨B1, B1', C1⟩ := h3 1
  obtain ⟨M, -, -, r⟩ := frm_rel (PT4.Jl.cont_cls S) (fun v i => cg 0 v i) (fun v i => cg 1 v i) (fun y => K y 0) (fun y => K y 1) (h1 1) (h1 0) (fun y => PL4J.pos2 (h2 y)) C0 C1
  refine ⟨M, l, a, b, c, d, h, fun y j => ?_⟩
  have q : (∑ i, l i y) = sgm fun j => l j y := rfl
  rw [q]
  have := r y j
  rw [← PL4J.frm1 (h2 y), ← PL4J.frm0 (h2 y)] at this
  exact this

/-- the family of the two facets `i` and `j` -/
def pairOf (F : S → ∀ j, V j → EV 5) (i j : J) : S → ∀ n : Fin 2, V (![i, j] n) → EV 5 := fun y n => F y (![i, j] n)
/-- its face lists -/
def listsOf (L : ∀ j, Set (Set (V j))) (i j : J) : ∀ n : Fin 2, Set (Set (V (![i, j] n))) := fun n => L (![i, j] n)

/-- **The condition of a pair**: the frame map of the pair `(F_i, F_j)`, for each continuous choice of the forms and each choice of the corners, is homotopic to one constant in `GL₃(ℝ)`. -/
def PairCondition (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (i j : J) : Prop :=
  ∀ M, IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) M → MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M

omit [TopologicalSpace S] [Fintype J] [∀ j, Fintype (V j)] in
/-- another first facet -/
theorem rebase {D : Dat S J V} {j0 : J} {A : J → S → M4} (o : IsOm D F j0 A) (i : J) (h : ∀ y, (A i y).det ≠ 0) : IsOm D F i fun j y => (A i y)⁻¹ * A j y := fun y j => by
  have h1 := cm_rel.1 (o y i); have h2 := cm_rel.1 (o y j)
  refine cm_rel.2 ?_
  rw [h1, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (A i y), (A i y).mul_nonsing_inv (isUnit_iff_ne_zero.2 (h y)), Matrix.one_mul]

/-- **The frame map of a pair and the joint frame map.** Let `A` be a joint frame map of the family with the first facet `j0`. For `i ≠ j` and each frame map `M` of the pair `(F_i, F_j)`: `M` is homotopic to one constant if and only if `γ(A_i⁻¹ A_j)` is. -/
theorem pair_iff_quotient (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (ij : i ≠ j)
    {M : S → M3} (hM : IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) M) :
    NullG (Cts (I × S)) M ↔ NullG (Cts (I × S)) fun y => gam ((A i y)⁻¹ * A j y) := by
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  let D := stdD l F a b c d
  have hD : IsCh (Cts S) L F D := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have o : IsOm D F j0 A := r
  have w := om_W K hD o
  have o' : IsOm D F i fun j y => (A i y)⁻¹ * A j y := rebase o i fun y => (w y).2.1 i
  have inj : ∀ {n m : Fin 2}, n ≠ m → (![i, j] n) ≠ ![i, j] m := fun {n m} h => by
    fin_cases n <;> fin_cases m <;> first | exact absurd rfl h | exact ij | exact ij.symm
  -- the choice of the whole system, for the pair
  let D2 : Dat S (Fin 2) fun n => V (![i, j] n) := ⟨fun n => D.l (![i, j] n), D.ρ, fun n => D.c (![i, j] n), D.p, fun n => D.a (![i, j] n), fun n => D.b (![i, j] n), fun n => D.c' (![i, j] n), fun n => D.d (![i, j] n)⟩
  have hD2 : IsCh (Cts S) (listsOf L i j) (pairOf F i j) D2 :=
    ⟨fun n => hD.lF _, hD.sF, fun n => hD.cF _, hD.pF, fun y => ⟨⟨fun n => (hD.ch y).pos.z _, fun n m h => (hD.ch y).pos.p _ _ (inj h)⟩, fun n => (hD.ch y).sg _, fun n => (hD.ch y).c1 _, (hD.ch y).p1, fun n => (hD.ch y).cz _,
      fun n m h => (hD.ch y).cp _ _ (inj h), fun n => (hD.ch y).pp _⟩, fun n => hD.cor _⟩
  let A2 : Fin 2 → S → M4 := fun n y => (A i y)⁻¹ * A (![i, j] n) y
  have o2 : IsOm D2 (pairOf F i j) 0 A2 := fun y n m => o' y (![i, j] n) m
  have K2 : ∀ y n, Fac3 (listsOf L i j n) (pairOf F i j y n) := fun y n => K y _
  have cg2 : ∀ n v i', Continuous fun y => pairOf F i j y n v i' := fun n v i' => cg _ v i'
  obtain ⟨D1, A1, hD1, o1, e1, -⟩ := pair_joint cg2 K2 hM
  have J22 : 2 ≤ Fintype.card (Fin 2) := by simp
  have ct : ∀ {D' : Dat S (Fin 2) fun n => V (![i, j] n)} {A' : Fin 2 → S → M4}, IsCh (Cts S) (listsOf L i j) (pairOf F i j) D' → IsOm D' (pairOf F i j) 0 A' → ∀ n a b, Continuous fun y => A' n y a b := fun h k => by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg2 K2 h 0
    rw [om_uniq K2 h k k']; exact c'
  have T := (MarkedFacets.choices_continuous J22 (0 : Fin 2) cg2 K2).2.1 D1 D2 A1 A2 hD1 hD2 o1 o2
  have t1 := null_two (ct hD1 o1) (om_W K2 hD1 o1)
  have t2 := null_two (ct hD2 o2) (om_W K2 hD2 o2)
  rw [show (fun y => gam (A1 1 y)) = M from funext e1] at t1
  exact t1.symm.trans (T.trans t2)

/-- One choice of the forms and of the corners is enough for the condition of a pair, and a joint frame map decides it. -/
theorem condition_iff_quotient (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (ij : i ≠ j) :
    PairCondition L F i j ↔ NullG (Cts (I × S)) fun y => gam ((A i y)⁻¹ * A j y) := by
  constructor
  · intro h
    -- a frame map of the pair exists
    obtain ⟨M, hM⟩ : ∃ M, IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) M := by
      obtain ⟨l, a, b, c, d, hc, -⟩ := hA
      have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
      have inj : ∀ {n m : Fin 2}, n ≠ m → (![i, j] n) ≠ ![i, j] m := fun {n m} h => by
        fin_cases n <;> fin_cases m <;> first | exact absurd rfl h | exact ij | exact ij.symm
      have C : IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) :=
        ⟨fun n => hc.1 _, fun y => ⟨fun n => (hc.2.1 y).1 _, fun n m h => (hc.2.1 y).2 _ _ (inj h)⟩, fun n => hc.2.2 _⟩
      exact frame_two (fun n v i' => (continuous_apply i').comp ((continuous_apply v).comp ((continuous_apply _).comp cF))) (fun y n => K y _) C
    exact (pair_iff_quotient J2 cF hF hA ij hM).1 (h M hM)
  · exact fun h M hM => (pair_iff_quotient J2 cF hF hA ij hM).2 h

/-- **Condition (b) of Step 8.c** for the facet `j` says that the pair `(F_{j0}, F_j)` with the first facet satisfies its condition. -/
theorem condition_b_iff (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {j : J} (h : j ≠ j0) :
    PairCondition L F j0 j ↔ NullG (Cts (I × S)) fun y => gam (A j y) := by
  rw [condition_iff_quotient J2 cF hF hA h.symm]
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have w := om_W K (isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3) (show IsOm (stdD l F a b c d) F j0 A from r)
  rw [show (fun y => gam ((A j0 y)⁻¹ * A j y)) = fun y => gam (A j y) from funext fun y => by rw [(w y).1, inv_one, Matrix.one_mul]]

/-- **Step 8.c with pairs.** A joint frame map `A` is homotopic to one constant if and only if (a) the directions of its first columns, for `j ≠ j0`, are homotopic to one constant in the space of different points of `S³ \ {e₁}`, and (b) each pair
with the first facet satisfies its condition. So only the pairs with the first facet enter (b). -/
theorem joint_iff_first_pairs (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A ↔ NullPts j0 (fun j y => un (fcol (A j y))) ∧ ∀ j, j ≠ j0 → PairCondition L F j0 j := by
  have b := fun j h => condition_b_iff J2 cF hF hA (j := j) h
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨l, a, b', c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have o : IsOm (stdD l F a b' c d) F j0 A := r
  have w := om_W K hD o
  have cA : ∀ j a b, Continuous fun y => A j y a b := by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg K hD j0
    rw [om_uniq K hD o k']; exact c'
  have q : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A ↔ NullW j0 (Cts (I × S)) A := Iff.rfl
  rw [q, show NullW j0 (Cts (I × S)) A ↔ _ from MarkedFacets.split j0 cA (fun y => (w y).1) (fun j y => (w y).2.1 j) fun y => (w y).2.2]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h => (b j h).symm

/-- **The remark after Example 8.4.** Let `F` be a continuous family of systems over a space `S`, with a joint frame map for a continuous choice of the forms. If the pairs `(F_{j0}, F_j)` with the first facet `F_{j0}` satisfy their conditions, so do all
other pairs `(F_i, F_j)`. -/
theorem pairs_with_first_facet (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} (hA : ∃ A, IsJointFrameMap (ContinuousFunctions S) L F j0 A) (H : ∀ j, j ≠ j0 → PairCondition L F j0 j) :
    ∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → PairCondition L F i j := by
  intro i j hi hj ij
  obtain ⟨A, hA⟩ := hA
  rw [condition_iff_quotient J2 cF hF hA ij]
  have nX := (condition_b_iff J2 cF hF hA hi).1 (H i hi)
  have nY := (condition_b_iff J2 cF hF hA hj).1 (H j hj)
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have o : IsOm (stdD l F a b c d) F j0 A := r
  have w := om_W K hD o
  have cA : ∀ j a b, Continuous fun y => A j y a b := by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg K hD j0
    rw [om_uniq K hD o k']; exact c'
  have dw := fun y => dir_W (B := fun j => A j y) (w y).1 (w y).2.1 (w y).2.2
  exact quotient_null (continuous_matrix (cA i)) (continuous_matrix (cA j)) (fun y => ⟨(w y).2.1 i, ((dw y).1 i hi).2⟩) (fun y => ⟨(w y).2.1 j, ((dw y).1 j hj).2⟩) (fun y => (dw y).2 i j ij) nX nY

/-- a homotopy of the inverse matrices -/
theorem nullG_inv {M : S → M3} (h : NullG (Cts (I × S)) M) : NullG (Cts (I × S)) fun y => (M y)⁻¹ := by
  obtain ⟨K, H, h1, h2, h3, h4⟩ := h
  have cH : Continuous H := continuous_matrix h1
  have ci : Continuous fun x => (H x)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (cH.matrix_det.inv₀ h2).smul cH.matrix_adjugate
  exact ⟨K⁻¹, fun x => (H x)⁻¹, fun i j => ci.matrix_elem i j, fun x => isUnit_iff_ne_zero.1 ((H x).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 (h2 x))), fun y => by simp only [h3], fun y => by simp only [h4]⟩

omit [Fintype J] in
/-- The order of the two facets of a pair does not matter: the frame map of `(F_j, F_i)` is the inverse of a frame map of `(F_i, F_j)`. -/
theorem pair_symm (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {i j : J} (h : PairCondition L F i j) : PairCondition L F j i := by
  intro M hM
  have cg2 : ∀ n v i', Continuous fun y => pairOf F j i y n v i' := fun n v i' => (continuous_apply i').comp ((continuous_apply v).comp ((continuous_apply _).comp cF))
  have K2 : ∀ y n, Fac3 (listsOf L j i n) (pairOf F j i y n) := fun y n => threePolytope_iff.1 ((hF y).1 _)
  have dM : ∀ y, (M y).det ≠ 0 := by
    obtain ⟨D1, A1, hD1, o1, e1, -⟩ := pair_joint cg2 K2 hM
    have w := om_W K2 hD1 o1
    intro y
    rw [← e1 y]
    exact gam_ne ⟨(w y).2.1 1, ((dir_W (B := fun j => A1 j y) (w y).1 (w y).2.1 (w y).2.2).1 1 (by decide)).2⟩
  obtain ⟨l, a, b, c, d, hc, r⟩ := hM
  let sw : (∀ n, V (![j, i] n)) → ∀ n, V (![i, j] n) := fun a n => match n with
    | 0 => a 1
    | 1 => a 0
  let l' : Fin 2 → S → EV 5 := ![l 1, l 0]
  have N : IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) fun y => (M y)⁻¹ := by
    refine ⟨l', sw a, sw b, sw c, sw d, ⟨fun n => ?_, fun y => ⟨fun n => ?_, fun n m nm => ?_⟩, fun n => ?_⟩, fun y k => ?_⟩
    · fin_cases n
      exacts [hc.1 1, hc.1 0]
    · fin_cases n
      exacts [(hc.2.1 y).1 1, (hc.2.1 y).1 0]
    · fin_cases n <;> fin_cases m
      exacts [absurd rfl nm, (hc.2.1 y).2 1 0 (by decide), (hc.2.1 y).2 0 1 (by decide), absurd rfl nm]
    · fin_cases n
      exacts [hc.2.2 1, hc.2.2 0]
    · have q : (∑ n, l' n y) = ∑ n, l n y := by rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]; rfl
      rw [q]
      show cornerFrame (∑ n, l n y) (pairOf F j i y 0) (a 0) (b 0) (c 0) (d 0) k = ∑ m, (M y)⁻¹ m k • cornerFrame (∑ n, l n y) (pairOf F j i y 1) (a 1) (b 1) (c 1) (d 1) m
      have u := (M y).mul_nonsing_inv (isUnit_iff_ne_zero.2 (dM y))
      simp only [r y, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have e : ∀ n, ∑ m, ((M y)⁻¹ m k * M y n m) • cornerFrame (∑ n, l n y) (pairOf F j i y 0) (a 0) (b 0) (c 0) (d 0) n = (1 : M3) n k • cornerFrame (∑ n, l n y) (pairOf F j i y 0) (a 0) (b 0) (c 0) (d 0) n := fun n => by
        rw [← u, Matrix.mul_apply, Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ => by rw [mul_comm]
      simp only [e]
      rw [Finset.sum_eq_single k (fun n _ q => by rw [one_apply_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ _) q), one_apply_eq, one_smul]
  have := nullG_inv (h _ N)
  simp only [fun y => nonsing_inv_nonsing_inv (M y) (isUnit_iff_ne_zero.2 (dM y))] at this
  exact this

end pairs

/-- The remark for the regular families of the paper: there a joint frame map exists. -/
theorem pairs_with_first_facet_regular {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
    {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily L F) (j0 : J) (H : ∀ j, j ≠ j0 → PairCondition L F j0 j) : ∀ i j, i ≠ j → PairCondition L F i j := by
  have cF : Continuous F := continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => regular_continuous (hF.1 j v a)
  obtain ⟨A, l, a, b, c, d, h, r⟩ := systems_frame_maps.1 ν S hS ne J J2 V L F hF j0
  have hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A := ⟨l, a, b, c, d, ⟨fun j i => (h.1 j i).1, h.2⟩, r⟩
  intro i j ij
  by_cases hi : i = j0
  · subst hi; exact H j ij.symm
  by_cases hj : j = j0
  · subst hj; exact pair_symm cF hF.2 (H i hi)
  · exact pairs_with_first_facet J2 cF hF.2 ⟨A, hA⟩ H i j hi hj ij

end MarkedFacets.Remarks
