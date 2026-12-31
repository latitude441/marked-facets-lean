/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import Library.MarkedFacetSteps.Motions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, part (1) of the proof of (∗): the boxes

HAND PROOF. A matrix `M = (x | N)` maps the cone `Q_ρ = {v : |v_i| ≤ ρ v_0, i = 1, 2, 3}` onto the cone over the box `x + ρ N B`, and the slice `v_0 = 1` of `Q_ρ` onto the box itself (`cone_eq`, `box_eq`).
(a) `small_boxes`. For `a` in `[0,1]`, `z, z'` in `B` and a parameter `x` in a compact space let `G(ρ) = a (x_i + ρ N_i z) - (1 - a)(x_j + ρ N_j z')`. For `ρ = 0` this is `a x_i - (1 - a) x_j`, and it is not `0`, because `x_i` and `x_j` are not `0` and `x_i` is not a positive multiple of `x_j`. By compactness (tube lemma) one `ρ > 0` keeps `G(ρ) ≠ 0` for all `a, z, z', x` and all pairs `i ≠ j`. A common point `t b = t' b'` of the two cones with `t + t' > 0` would give `G(ρ) = 0` for `a = t/(t + t')`. Put `r = ρ/2`.
(b) `boxes`. The homotopy of the joint frame map gives the matrices `A_j^q`. The cones over the doubled boxes of the constant matrices `A_j^0` are closed and convex and contain no line. The maps `L_j = A_j^q (A_j^0)⁻¹` are linear bijections, `L_j = 1` for `q = 0`, and `L_j` takes the cone over the doubled box of `A_j^0` to the cone over the doubled box of `A_j^q`. So Step 10.e gives `Υ_y`. On the cone over the doubled box `Υ_y = A_j(y) (A_j^0)⁻¹`, and this map takes `x_j^0 + ρ N_j^0 z` to `c_j + ρ N_j z`.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `boxes` SAME.
-/

open Matrix Filter Topology Metric Set unitInterval
open PL.M6.Motion MarkedFacets.Challenge

namespace MarkedFacets.Remarks.Boxes

/-- the `4 × 4` matrices; `A = (x | N)` has the first column `x` and the `4 × 3` matrix `N` -/
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℝ

/-- the space `ℝ⁴` -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- the column `k` of a matrix -/
def col (M : M4) (k : Fin 4) : E4 := WithLp.toLp 2 fun a => M a k

/-- the point `x + ρ N z` for the matrix `M = (x | N)` -/
noncomputable def boxPt (ρ : ℝ) (M : M4) (z : Fin 3 → ℝ) : E4 := col M 0 + ρ • ∑ k, z k • col M k.succ

/-- **The box** `x + ρ N B` of the matrix `M = (x | N)`, `B = [-1,1]³` -/
def Box (ρ : ℝ) (M : M4) : Set E4 := {p | ∃ z : Fin 3 → ℝ, (∀ k, |z k| ≤ 1) ∧ p = boxPt ρ M z}

/-- the cone over the box `x + ρ N B` -/
def BoxCone (ρ : ℝ) (M : M4) : Set E4 := {p | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ Box ρ M, p = t • b}

/-- the linear map of a matrix -/
noncomputable def lin (M : M4) : E4 →L[ℝ] E4 := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) M

theorem lin_apply (M : M4) (v : E4) : lin M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

theorem lin_mul (M M' : M4) (v : E4) : lin (M * M') v = lin M (lin M' v) := by
  rw [lin_apply, lin_apply, lin_apply, ← mulVec_mulVec]

theorem lin_one : lin 1 = 1 := map_one _

theorem lin_continuous : Continuous lin :=
  LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap

theorem lin_unit {M : M4} (h : M.det ≠ 0) : IsUnit (lin M) :=
  ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)).map (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ))

theorem lin_col (M : M4) (v : E4) : lin M v = ∑ k, v k • col M k := by
  rw [lin_apply]; ext a
  simp [mulVec, dotProduct, col, mul_comm]

/-- the vector `(1, ρ z)` -/
noncomputable def slic (ρ : ℝ) (z : Fin 3 → ℝ) : E4 := WithLp.toLp 2 (vecCons 1 fun k => ρ * z k)

theorem lin_slic (ρ : ℝ) (M : M4) (z : Fin 3 → ℝ) : lin M (slic ρ z) = boxPt ρ M z := by
  rw [lin_col, Fin.sum_univ_succ, boxPt, Finset.smul_sum]
  congr 1
  · simp [slic]
  · exact Finset.sum_congr rfl fun k _ => by simp [slic, smul_smul]

theorem box_eq (ρ : ℝ) (M : M4) : Box ρ M = lin M '' {v | ∃ z : Fin 3 → ℝ, (∀ k, |z k| ≤ 1) ∧ v = slic ρ z} := by
  ext p; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, lin_slic _ _ _⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, lin_slic _ _ _⟩

/-- the cone `|v_i| ≤ ρ v_0` -/
def Quad (ρ : ℝ) : Set E4 := {v | ∀ k : Fin 3, |v k.succ| ≤ ρ * v 0}

theorem quad_nn {ρ : ℝ} (ρ0 : 0 < ρ) {v : E4} (h : v ∈ Quad ρ) : 0 ≤ v 0 := by
  have := (abs_nonneg _).trans (h 0)
  exact nonneg_of_mul_nonneg_right this ρ0

theorem quad_zero {ρ : ℝ} {v : E4} (h : v ∈ Quad ρ) (z : v 0 = 0) : v = 0 := by
  ext a
  refine Fin.cases (by simpa using z) (fun k => ?_) a
  have := h k
  rw [z, mul_zero] at this
  simpa using abs_nonpos_iff.1 this

theorem cone_eq {ρ : ℝ} (ρ0 : 0 < ρ) (M : M4) : BoxCone ρ M = lin M '' Quad ρ := by
  ext p; constructor
  · rintro ⟨t, t0, _, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨t • slic ρ z, fun k => ?_, by rw [map_smul, lin_slic]⟩
    have e1 : (t • slic ρ z) k.succ = t * (ρ * z k) := by simp [slic]
    have e2 : (t • slic ρ z) 0 = t := by simp [slic]
    rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_pos ρ0]
    nlinarith [hz k, mul_nonneg t0 ρ0.le]
  · rintro ⟨v, hv, rfl⟩
    have t0 := quad_nn ρ0 hv
    rcases t0.eq_or_lt with t1 | t1
    · refine ⟨0, le_rfl, _, ⟨0, fun k => by simp, rfl⟩, ?_⟩
      rw [quad_zero hv t1.symm, map_zero, zero_smul]
    · refine ⟨v 0, t0, _, ⟨fun k => (ρ * v 0)⁻¹ * v k.succ, fun k => ?_, rfl⟩, ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos ρ0 t1)), inv_mul_le_iff₀ (mul_pos ρ0 t1), mul_one]; exact hv k
      · rw [← lin_slic, ← map_smul]; congr 1
        ext a
        refine Fin.cases ?_ (fun k => ?_) a
        · simp [slic]
        · simp only [slic, PiLp.smul_apply, cons_val_succ, smul_eq_mul]
          field_simp

theorem inv_lin {M : M4} (h : M.det ≠ 0) (v : E4) : lin M⁻¹ (lin M v) = v := by
  rw [← lin_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), lin_one]; rfl

theorem lin_inv {M : M4} (h : M.det ≠ 0) (v : E4) : lin M (lin M⁻¹ v) = v := by
  rw [← lin_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), lin_one]; rfl

theorem cone_pre {ρ : ℝ} (ρ0 : 0 < ρ) {M : M4} (h : M.det ≠ 0) : BoxCone ρ M = lin M⁻¹ ⁻¹' Quad ρ := by
  rw [cone_eq ρ0]; ext p; constructor
  · rintro ⟨v, hv, rfl⟩; show lin M⁻¹ (lin M v) ∈ Quad ρ; rwa [inv_lin h]
  · intro hp; exact ⟨_, hp, lin_inv h p⟩

/-- the cone over a box is a closed convex cone -/
theorem cone_cone {ρ : ℝ} (ρ0 : 0 < ρ) {M : M4} (h : M.det ≠ 0) : Cone (BoxCone ρ M) := by
  rw [cone_pre ρ0 h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine IsClosed.preimage (lin M⁻¹).continuous ?_
    have : Quad ρ = ⋂ k : Fin 3, {v : E4 | |v k.succ| ≤ ρ * v 0} := by ext v; simp [Quad]
    rw [this]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)
  · refine Convex.linear_preimage (f := (lin M⁻¹).toLinearMap) (s := Quad ρ) ?_
    intro u hu v hv a b a0 b0 _ k
    have e : ∀ i, (a • u + b • v) i = a * u i + b * v i := fun i => by simp
    rw [e, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    nlinarith [mul_le_mul_of_nonneg_left (hu k) a0, mul_le_mul_of_nonneg_left (hv k) b0]
  · show lin M⁻¹ 0 ∈ Quad ρ; rw [map_zero]; intro k; simp
  · intro t t0 x hx k
    have := hx k
    rw [map_smul]
    have e : ∀ i, (t • lin M⁻¹ x) i = t * (lin M⁻¹ x) i := fun i => by simp
    rw [e, e, abs_mul, abs_of_nonneg t0]
    nlinarith [mul_le_mul_of_nonneg_left this t0]

/-- the cone over a box contains no line -/
theorem cone_line {ρ : ℝ} (ρ0 : 0 < ρ) {M : M4} (h : M.det ≠ 0) {x : E4} (h1 : x ∈ BoxCone ρ M) (h2 : -x ∈ BoxCone ρ M) : x = 0 := by
  rw [cone_pre ρ0 h] at h1 h2
  have h2' : -(lin M⁻¹ x) ∈ Quad ρ := by have : lin M⁻¹ (-x) ∈ Quad ρ := h2; rwa [map_neg] at this
  have a := quad_nn ρ0 h1
  have b := quad_nn ρ0 h2'
  have b' : 0 ≤ -(lin M⁻¹ x) 0 := by simpa using b
  have := quad_zero h1 (by linarith)
  rw [← lin_inv h x, this, map_zero]

/-- the first column of an invertible matrix is not `0` -/
theorem col_ne {M : M4} (h : M.det ≠ 0) : col M 0 ≠ 0 := fun z => h (det_eq_zero_of_column_eq_zero 0 fun a => by
  have := congrArg (fun v : E4 => v a) z; simpa [col] using this)

theorem boxPt_continuous {Y : Type} [TopologicalSpace Y] {ρ : Y → ℝ} {M : Y → M4} {z : Y → Fin 3 → ℝ} (cρ : Continuous ρ) (cM : Continuous M) (cz : Continuous z) : Continuous fun y => boxPt (ρ y) (M y) (z y) := by
  have cc : ∀ k, Continuous fun y => col (M y) k := fun k =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (continuous_apply k).comp ((continuous_apply a).comp cM))
  exact (cc 0).add (cρ.smul (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp cz).smul (cc k.succ)))

/-- **One constant `r`.** Over a compact space the cones over small boxes at points with different directions meet only in `0`. Hand proof: (a) of the first comment. -/
theorem small_boxes {X J : Type} [TopologicalSpace X] [CompactSpace X] [Fintype J] {P : J → X → M4} (cP : ∀ j, Continuous (P j)) (dP : ∀ j x, (P j x).det ≠ 0)
    (ray : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => P i x a 0) ≠ t • fun a => P j x a 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x i j, i ≠ j → BoxCone (2 * r) (P i x) ∩ BoxCone (2 * r) (P j x) = {0} := by
  classical
  let G : J → J → ℝ → X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) → E4 := fun i j ρ τ => τ.2.1 • boxPt ρ (P i τ.1) τ.2.2.1 - (1 - τ.2.1) • boxPt ρ (P j τ.1) τ.2.2.2
  let K : Set (X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) := univ ×ˢ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ closedBall 0 1
  have cK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have cG : ∀ i j, Continuous fun z : ℝ × X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => G i j z.1 z.2 := fun i j => by
    have h1 : Continuous fun z : ℝ × X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2.2.1 := by fun_prop
    have h2 : Continuous fun z : ℝ × X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2.2.2.1 := by fun_prop
    have h3 : Continuous fun z : ℝ × X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2.2.2.2 := by fun_prop
    have h4 : Continuous fun z : ℝ × X × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2.1 := by fun_prop
    exact (h1.smul (boxPt_continuous continuous_fst ((cP i).comp h4) h2)).sub ((continuous_const.sub h1).smul (boxPt_continuous continuous_fst ((cP j).comp h4) h3))
  have at0 : ∀ i j, i ≠ j → ∀ τ ∈ K, G i j 0 τ ≠ 0 := by
    rintro i j ij ⟨x, a, z, z'⟩ ⟨-, ⟨a0, a1⟩, -⟩ q
    simp only at a0 a1
    have q' : a • col (P i x) 0 = (1 - a) • col (P j x) 0 := by simpa [G, boxPt, sub_eq_zero] using q
    rcases a0.eq_or_lt with h | h
    · rw [← h, zero_smul, sub_zero, one_smul] at q'; exact col_ne (dP j x) q'.symm
    rcases a1.eq_or_lt with h' | h'
    · rw [h', sub_self, zero_smul, one_smul] at q'; exact col_ne (dP i x) q'
    refine ray x i j ij (a⁻¹ * (1 - a)) (mul_pos (inv_pos.2 h) (by linarith)) (funext fun b => ?_)
    have := congrArg (fun v : E4 => v b) q'
    simp only [col, PiLp.smul_apply, smul_eq_mul] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← this, inv_mul_cancel_left₀ h.ne']
  have ev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → ∀ τ ∈ K, G i j ρ τ ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases ij : i = j
    · exact Eventually.of_forall fun _ h => (h ij).elim
    have := cK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun ρ τ => G i j ρ τ ≠ 0) fun τ hτ => (cG i j).continuousAt.eventually_ne (at0 i j ij τ hτ)
    exact this.mono fun ρ h _ => h
  obtain ⟨ρ, h, ρ0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have ρ0 : 0 < ρ := ρ0
  refine ⟨ρ / 2, by linarith, fun x i j ij => ?_⟩
  rw [show 2 * (ρ / 2) = ρ by ring]
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(cone_cone ρ0 (dP i x)).z, (cone_cone ρ0 (dP j x)).z⟩)
  rintro p ⟨⟨t, t0, _, ⟨z, hz, rfl⟩, e⟩, ⟨t', t0', _, ⟨z', hz', rfl⟩, e'⟩⟩
  rcases (add_nonneg t0 t0').eq_or_lt with s | s
  · have : t = 0 := by linarith
    rw [e, this, zero_smul]; rfl
  refine (h i j ij (x, (t + t')⁻¹ * t, z, z') ⟨mem_univ _, ⟨mul_nonneg (inv_pos.2 s).le t0, ?_⟩, ?_, ?_⟩ ?_).elim
  · rw [inv_mul_le_iff₀ s]; linarith
  · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 hz)
  · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 hz')
  · have k : 1 - (t + t')⁻¹ * t = (t + t')⁻¹ * t' := by field_simp; ring
    show ((t + t')⁻¹ * t) • boxPt ρ (P i x) z - (1 - (t + t')⁻¹ * t) • boxPt ρ (P j x) z' = 0
    rw [k, mul_smul, mul_smul, ← e, ← e', sub_self]

theorem box_cone {ρ ρ' : ℝ} (ρ0 : 0 < ρ) (h : ρ ≤ ρ') (M : M4) : Box ρ M ⊆ BoxCone ρ' M := by
  rintro _ ⟨z, hz, rfl⟩
  have ρ1 : 0 < ρ' := ρ0.trans_le h
  refine ⟨1, zero_le_one, _, ⟨fun k => ρ'⁻¹ * ρ * z k, fun k => ?_, rfl⟩, ?_⟩
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_pos.2 ρ1).le ρ0.le)]
    have : ρ'⁻¹ * ρ ≤ 1 := by rw [inv_mul_le_iff₀ ρ1]; linarith
    nlinarith [hz k, abs_nonneg (z k), mul_nonneg (inv_pos.2 ρ1).le ρ0.le]
  · rw [one_smul, boxPt, boxPt, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]; congr 1; field_simp

theorem box_ne {ρ : ℝ} {M : M4} (h : M.det ≠ 0) {b : E4} (hb : b ∈ Box ρ M) : b ≠ 0 := by
  obtain ⟨z, -, rfl⟩ := hb
  rw [← lin_slic]
  intro q
  have := inv_lin h (slic ρ z)
  rw [q, map_zero] at this
  have := congrArg (fun v : E4 => v 0) this
  simp [slic] at this

/-- **Section 10, part (1) of the proof of (∗): the boxes.**

PRINTED: "The columns of N_j(y) are a basis of the space of directions of the hyperplane of F_j. We use these coordinates, with the origin c_j. The homotopy of Ω = (A_j) to a constant gives paths A_j^q = (x_j^q | N_j^q), 0 ≤ q ≤ 1, from a constant matrix A_j^0 to A_j(y), such that the vectors x_j^q have pairwise different directions. By compactness there is a constant r > 0 such that for all (y,q) the cones over x_j^q + 2rN_j^qB, 1 ≤ j ≤ m, meet pairwise in 0 only. Step 10.e with L_j = A_j^q(A_j^0)⁻¹, applied to the cones over the constant doubled boxes B̄_j^0 = x_j^0 + 2rN_j^0B, gives homeomorphisms Υ_y that are linear near these cones, away from 0, and that take the box B_j^0 = x_j^0 + rN_j^0B to the box B_j(y) = c_j + rN_jB."

HAND PROOF: (a) and (b) of the first comment of the file.

FIDELITY. `A` is any list of matrix functions that is homotopic to one constant in the words of `Challenge.lean`; the joint frame map of a family (`IsJointFrameMap`) is one, and then the first column of `A j y` is `c_j` and the other three are the frame `N_j(y)` in the chart of the paper. The clauses in their order: the paths `P j (q, y) = A_j^q` with their ends and the invertibility (so the columns of `N_j` are independent); the directions (`SameRay` fails, which also says that no `x_j^q` is 0); `r > 0` and the cones; `Υ_y` is a motion of Step 10.e; it is the linear map `A_j(y)(A_j^0)⁻¹` at all `x ≠ 0` with `dist(x, C)² ≤ w |x|²`, `C` the cone over the doubled box, `w > 0` one constant; the box goes to the box, and the doubled box to the doubled box. Differences: `S` is any compact non-empty space (print: a compact semialgebraic set); the last clause is added. The first two printed sentences fix coordinates and are the definition of `A_j`; they are not claims of this theorem. -/
theorem boxes {S J : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [Fintype J] {j0 : J} {A : J → S → M4} (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → M4) (P : J → unitInterval × S → M4) (r : ℝ) (Υ : S → E4 ≃ₜ E4),
      (∀ j, Continuous (P j)) ∧ (∀ j x, (P j x).det ≠ 0) ∧ (∀ j y, P j (0, y) = A0 j) ∧ (∀ j y, P j (1, y) = A j y) ∧ (∀ x i j, i ≠ j → ¬ SameRay ℝ (col (P i x) 0) (col (P j x) 0)) ∧
      0 < r ∧ (∀ x i j, i ≠ j → BoxCone (2 * r) (P i x) ∩ BoxCone (2 * r) (P j x) = {0}) ∧
      IsMotion Υ ∧ (∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (BoxCone (2 * r) (A0 j)) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = lin (A j y * (A0 j)⁻¹) x) ∧
      (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧ ∀ y j, Υ y '' Box (2 * r) (A0 j) = Box (2 * r) (A j y) := by
  obtain ⟨A0, P, cP, dP, -, ray, P0, P1⟩ := h
  have cP' : ∀ j, Continuous (P j) := fun j => continuous_pi fun a => continuous_pi fun b => cP j a b
  have d0 : ∀ j, (A0 j).det ≠ 0 := fun j => by rw [← P0 j (Classical.arbitrary S)]; exact dP _ _
  obtain ⟨r, r0, hr⟩ := small_boxes cP' dP ray
  have r2 : 0 < 2 * r := by linarith
  let L : J → S × I → E4 →L[ℝ] E4 := fun j z => lin (P j (z.2, z.1) * (A0 j)⁻¹)
  have Lim : ∀ j z, L j z '' BoxCone (2 * r) (A0 j) = BoxCone (2 * r) (P j (z.2, z.1)) := fun j z => by
    rw [cone_eq r2, cone_eq r2, image_image]
    refine image_congr fun v _ => ?_
    show lin _ _ = _
    rw [lin_mul, inv_lin (d0 j)]
  obtain ⟨Υ, hΥ, w, w0, hw⟩ := motions (fun j (_ : S) => BoxCone (2 * r) (A0 j)) (fun j _ => cone_cone r2 (d0 j)) (fun j _ x h1 h2 => cone_line r2 (d0 j) h1 h2) (fun j x => continuous_const) L
    (fun j => lin_continuous.comp (((cP' j).comp (by fun_prop)).matrix_mul continuous_const))
    (fun j z => lin_unit (by rw [det_mul]; exact mul_ne_zero (dP _ _) (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (d0 j))))
    (fun j y => by show lin _ = 1; rw [P0, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (d0 j)), lin_one])
    (fun y q i j ij => by rw [Lim, Lim]; exact hr _ i j ij)
  have hw' : ∀ y j x, x ≠ 0 → infDist x (BoxCone (2 * r) (A0 j)) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = lin (A j y * (A0 j)⁻¹) x := fun y j x h1 h2 => by
    rw [hw y j x h1 h2]; show lin _ _ = _; rw [P1]
  have im : ∀ ρ, 0 < ρ → ρ ≤ 2 * r → ∀ y j, Υ y '' Box ρ (A0 j) = Box ρ (A j y) := fun ρ ρ0 hρ y j => by
    have e : ∀ b ∈ Box ρ (A0 j), Υ y b = lin (A j y * (A0 j)⁻¹) b := fun b hb =>
      hw' y j b (box_ne (d0 j) hb) (by rw [infDist_zero_of_mem (box_cone ρ0 hρ _ hb)]; nlinarith [mul_nonneg w0.le (sq_nonneg ‖b‖)])
    rw [image_congr e, box_eq, box_eq, image_image]
    exact image_congr fun v _ => by rw [lin_mul, inv_lin (d0 j)]
  refine ⟨A0, P, r, Υ, cP', dP, P0, P1, fun x i j ij s => ?_, r0, hr, hΥ, ⟨w, w0, hw'⟩, im r r0 (by linarith), im (2 * r) r2 le_rfl⟩
  obtain ⟨t, t0, e⟩ := s.symm.exists_pos_left (col_ne (dP j x)) (col_ne (dP i x))
  refine ray x i j ij t t0 (funext fun a => ?_)
  have := congrArg (fun v : E4 => v a) e
  simpa [col] using this.symm

end MarkedFacets.Remarks.Boxes
