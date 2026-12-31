/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Deformation
public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
deform. ⟨e(a) - e(b), a - b⟩ = |a| + |b| - ⟨e(a), b⟩ - ⟨e(b), a⟩ ≥ 0 by Cauchy-Schwarz. With Δ = z_i - z_j the number ⟨f_i - f_j, Δ⟩ is the sum over k of the numbers ⟨e(z_i - z_k) - e(z_j - z_k), (z_i - z_k) - (z_j - z_k)⟩ ≥ 0, and the terms k = i and k = j are |Δ| each. So ⟨f_i - f_j, Δ⟩ ≥ 2|Δ|; so |f_i - f_j| ≥ 2 and ⟨z_i^q - z_j^q, Δ⟩ ≥ (1-q)|Δ|² + 2q|Δ| > 0. From |f_j|² = ∑_k ⟨e(z_j - z_k), f_j⟩ ≤ (m-1)|f_j| we get |f_j| ≤ m - 1. so (1-q)γ + qG(γ) = γ((1-q) + qU) is invertible. All entries are made from the coordinates by sums, products, inverses of functions without a zero and roots of positive functions, so they are continuous and semialgebraic. 𝒬^c is closed and bounded.

Definitions. `Co`: The coordinates of a list of points and matrices: 3 + 9 numbers for each name j. `zz`: The point z_j. `gm`: The matrix γ_j. `QQ`: The set 𝒬: different points and invertible matrices. `QC`: The set 𝒬^c with m = |J| + 1: |z_j| ≤ m, |z_i - z_j| ≥ 2, γ_j orthogonal. `g0`: The three vectors of the process of Gram and Schmidt for the columns of γ. `GS`: G(γ): the matrix with these columns. `ff`: f_j(z) = ∑_k e(z_j - z_k). `hT`: The homotopy: z_j^q = (1-q) z_j + q f_j(z), γ_j^q = (1-q) γ_j + q G(γ_j).

=== STATEMENTS
* gs_orth : G(γ) is orthogonal
* ff_mono : ⟨f_i - f_j, z_i - z_j⟩ ≥ 2 |z_i - z_j|
* ff_far : |f_i - f_j| ≥ 2
* ff_bd : |f_j| ≤ m
-/

/-! # Marked facet steps: compact deformation

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix unitInterval PT4.JrT PT4.Jf

open PT4.Jc

namespace PL.M6.Deform

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

variable {J : Type} [Fintype J]

/-- the coordinates of a list of points and matrices: 3 + 9 numbers for each name j -/
abbrev Co (J : Type) : Type := J × (Fin 3 ⊕ Fin 3 × Fin 3)

/-- the point z_j -/
def zz (x : Co J → ℝ) (j : J) : Fin 3 → ℝ := fun i => x (j, .inl i)

/-- the matrix γ_j -/
def gm (x : Co J → ℝ) (j : J) : Matrix (Fin 3) (Fin 3) ℝ := of fun a b => x (j, .inr (a, b))

/-- the set 𝒬: different points and invertible matrices -/
def QQ (J : Type) : Set (Co J → ℝ) := {x | (∀ i j, i ≠ j → zz x i ≠ zz x j) ∧ ∀ j, (gm x j).det ≠ 0}

/-- the set 𝒬^c with m = |J| + 1: |z_j| ≤ m, |z_i - z_j| ≥ 2, γ_j orthogonal -/
def QC (J : Type) [Fintype J] : Set (Co J → ℝ) :=
  {x | (∀ j, nn (zz x j) ≤ Fintype.card J + 1) ∧ (∀ i j, i ≠ j → 2 ≤ nn (zz x i - zz x j)) ∧ ∀ j, (gm x j)ᵀ * gm x j = 1}

/-- the three vectors of the process of Gram and Schmidt for the columns of γ -/
noncomputable def g0 (γ : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := uv (γ.col 0)

noncomputable def g1 (γ : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := uv (γ.col 1 - (γ.col 1 ⬝ᵥ g0 γ) • g0 γ)

noncomputable def g2 (γ : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := uv (γ.col 2 - (γ.col 2 ⬝ᵥ g0 γ) • g0 γ - (γ.col 2 ⬝ᵥ g1 γ) • g1 γ)

/-- G(γ): the matrix with these columns -/
noncomputable def GS (γ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := of fun a b => (![g0 γ, g1 γ, g2 γ] : Fin 3 → Fin 3 → ℝ) b a

/-- f_j(z) = ∑_k e(z_j - z_k) -/
noncomputable def ff (z : J → Fin 3 → ℝ) (j : J) : Fin 3 → ℝ := ∑ k, uv (z j - z k)

/-- the homotopy: z_j^q = (1-q) z_j + q f_j(z), γ_j^q = (1-q) γ_j + q G(γ_j) -/
noncomputable def hT (q : ℝ) (x : Co J → ℝ) : Co J → ℝ := fun p => match p.2 with
  | .inl i => ((1 - q) • zz x p.1 + q • ff (zz x) p.1) i
  | .inr (a, b) => ((1 - q) • gm x p.1 + q • GS (gm x p.1)) a b

theorem zz_hT (q : ℝ) (x : Co J → ℝ) (j : J) : zz (hT q x) j = (1 - q) • zz x j + q • ff (zz x) j := rfl

theorem gm_hT (q : ℝ) (x : Co J → ℝ) (j : J) : gm (hT q x) j = (1 - q) • gm x j + q • GS (gm x j) := rfl

section gs

variable {γ : Matrix (Fin 3) (Fin 3) ℝ} (h : γ.det ≠ 0)

include h

theorem no_ker {v : Fin 3 → ℝ} (hv : v 0 • γ.col 0 + v 1 • γ.col 1 + v 2 • γ.col 2 = 0) : v = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero h ?_
  funext a
  have := congrFun hv a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply, Pi.zero_apply] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
  linarith

theorem r0 : γ.col 0 ≠ 0 := fun e => by
  have := congrFun (no_ker h (v := ![1, 0, 0]) (by simp [e])) 0
  simp at this

theorem r1 : γ.col 1 - (γ.col 1 ⬝ᵥ g0 γ) • g0 γ ≠ 0 := fun e => by
  have := congrFun (no_ker h (v := ![-((γ.col 1 ⬝ᵥ g0 γ) * (nn (γ.col 0))⁻¹), 1, 0]) (by
    rw [← e, g0, uv]; simp only [cons_val_zero, cons_val_one, cons_val_two, cons_val, head_cons, tail_cons]; module)) 1
  simp at this

theorem r2 : γ.col 2 - (γ.col 2 ⬝ᵥ g0 γ) • g0 γ - (γ.col 2 ⬝ᵥ g1 γ) • g1 γ ≠ 0 := fun e => by
  set s := γ.col 2 ⬝ᵥ g0 γ
  set t := γ.col 2 ⬝ᵥ g1 γ
  set r := γ.col 1 ⬝ᵥ g0 γ with hr
  set b := (nn (γ.col 1 - r • g0 γ))⁻¹ with hb
  have e1 : g1 γ = b • (γ.col 1 - r • g0 γ) := rfl
  have e0 : g0 γ = (nn (γ.col 0))⁻¹ • γ.col 0 := rfl
  have := congrFun (no_ker h (v := ![-(s * (nn (γ.col 0))⁻¹) + t * b * r * (nn (γ.col 0))⁻¹, -(t * b), 1]) (by
    rw [← e, e1, e0]; simp only [cons_val_zero, cons_val_one, cons_val_two, cons_val, head_cons, tail_cons]; module)) 2
  simp at this

theorem o00 : g0 γ ⬝ᵥ g0 γ = 1 := uv_unit (r0 h)

theorem o11 : g1 γ ⬝ᵥ g1 γ = 1 := uv_unit (r1 h)

theorem o22 : g2 γ ⬝ᵥ g2 γ = 1 := uv_unit (r2 h)

theorem o10 : g1 γ ⬝ᵥ g0 γ = 0 := by
  rw [g1, uv, smul_dotProduct, sub_dotProduct, smul_dotProduct, o00 h]; simp

theorem o20 : g2 γ ⬝ᵥ g0 γ = 0 := by
  rw [g2, uv, smul_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, o00 h, o10 h]; simp

theorem o21 : g2 γ ⬝ᵥ g1 γ = 0 := by
  rw [g2, uv, smul_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, o11 h, dotProduct_comm (g0 γ), o10 h]; simp

/-- G(γ) is orthogonal -/
theorem gs_orth : (GS γ)ᵀ * GS γ = 1 := by
  have e : ∀ i j, ((GS γ)ᵀ * GS γ) i j = (![g0 γ, g1 γ, g2 γ] : Fin 3 → Fin 3 → ℝ) i ⬝ᵥ (![g0 γ, g1 γ, g2 γ] : Fin 3 → Fin 3 → ℝ) j := fun i j => rfl
  ext i j
  rw [e]
  have c := fun a b : Fin 3 → ℝ => dotProduct_comm a b
  fin_cases i <;> fin_cases j <;> simp [o00 h, o11 h, o22 h, o10 h, o20 h, o21 h, c (g0 γ) (g1 γ), c (g0 γ) (g2 γ), c (g1 γ) (g2 γ)]

theorem gs_tri : ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U.BlockTriangular id ∧ (∀ i, 0 < U i i) ∧ GS γ = γ * U := by
  set a := (nn (γ.col 0))⁻¹ with ha
  set r := γ.col 1 ⬝ᵥ g0 γ with hr
  set b := (nn (γ.col 1 - r • g0 γ))⁻¹ with hb
  set s := γ.col 2 ⬝ᵥ g0 γ with hs
  set t := γ.col 2 ⬝ᵥ g1 γ with ht
  set c := (nn (γ.col 2 - s • g0 γ - t • g1 γ))⁻¹ with hc
  have a0 : 0 < a := inv_pos.2 (nn_pos (r0 h))
  have b0 : 0 < b := inv_pos.2 (nn_pos (r1 h))
  have c0 : 0 < c := inv_pos.2 (nn_pos (r2 h))
  have e0 : g0 γ = a • γ.col 0 := rfl
  have e1 : g1 γ = b • (γ.col 1 - r • g0 γ) := rfl
  have e2 : g2 γ = c • (γ.col 2 - s • g0 γ - t • g1 γ) := rfl
  refine ⟨!![a, -(b * r * a), -(c * s * a) + c * t * b * r * a; 0, b, -(c * t * b); 0, 0, c], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  · intro i; fin_cases i <;> simpa
  · ext i j
    have q0 := congrFun e0 i
    have q1 := congrFun e1 i
    have q2 := congrFun e2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply] at q0 q1 q2
    fin_cases j
    · simp [GS, Matrix.mul_apply, Fin.sum_univ_three, q0]; ring
    · simp [GS, Matrix.mul_apply, Fin.sum_univ_three, q1, q0]; ring
    · simp [GS, Matrix.mul_apply, Fin.sum_univ_three, q2, q1, q0]; ring

theorem way_det {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : ((1 - q) • γ + q • GS γ).det ≠ 0 := by
  obtain ⟨U, tU, pU, e⟩ := gs_tri h
  have : (1 - q) • γ + q • GS γ = γ * ((1 - q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + q • U) := by
    rw [e, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  rw [this, det_mul]
  refine mul_ne_zero h ?_
  have tr : ((1 - q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + q • U).BlockTriangular id :=
    fun i j hij => by
      have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
      simp [Matrix.add_apply, Matrix.smul_apply, tU hij, hne]
  rw [det_of_isUpperTriangular tr]
  refine (Finset.prod_pos fun i _ => ?_).ne'
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  rcases eq_or_lt_of_le q0 with r | r
  · rw [← r]; simp
  · have := mul_pos r (pU i); linarith

end gs

/-! ### The points -/
theorem nn_neg (u : Fin 3 → ℝ) : nn (-u) = nn u := by unfold nn; rw [neg_dotProduct_neg]

/-- ⟨f_i - f_j, z_i - z_j⟩ ≥ 2 |z_i - z_j| -/
theorem ff_mono (z : J → Fin 3 → ℝ) {i j : J} (ij : i ≠ j) : 2 * nn (z i - z j) ≤ (ff z i - ff z j) ⬝ᵥ (z i - z j) := by
  classical
  have e : (ff z i - ff z j) ⬝ᵥ (z i - z j) = ∑ k, (uv (z i - z k) - uv (z j - z k)) ⬝ᵥ ((z i - z k) - (z j - z k)) := by
    simp only [sub_sub_sub_cancel_right]
    rw [ff, ff, ← Finset.sum_sub_distrib, sum_dotProduct]
  rw [e]
  have ti : (uv (z i - z i) - uv (z j - z i)) ⬝ᵥ ((z i - z i) - (z j - z i)) = nn (z i - z j) := by
    rw [sub_self, uv_zero, zero_sub, zero_sub, neg_dotProduct_neg, uv_dot_self, ← neg_sub (z i) (z j), nn_neg]
  have tj : (uv (z i - z j) - uv (z j - z j)) ⬝ᵥ ((z i - z j) - (z j - z j)) = nn (z i - z j) := by
    rw [sub_self, uv_zero, sub_zero, sub_zero, uv_dot_self]
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j}) (f := fun k => (uv (z i - z k) - uv (z j - z k)) ⬝ᵥ ((z i - z k) - (z j - z k))) fun k _ _ => uv_mono _ _
  rw [Finset.sum_pair ij, ti, tj] at this
  linarith

/-- |f_i - f_j| ≥ 2 -/
theorem ff_far (z : J → Fin 3 → ℝ) {i j : J} (ij : i ≠ j) (h : z i ≠ z j) : 2 ≤ nn (ff z i - ff z j) := by
  have p := nn_pos (sub_ne_zero.2 h)
  have := (ff_mono z ij).trans (cs _ _)
  exact le_of_mul_le_mul_right this p

/-- |f_j| ≤ m -/
theorem ff_bd (z : J → Fin 3 → ℝ) (j : J) : nn (ff z j) ≤ Fintype.card J := by
  have h : ff z j ⬝ᵥ ff z j ≤ Fintype.card J * nn (ff z j) := by
    conv_lhs => rw [ff, sum_dotProduct]
    refine (Finset.sum_le_sum fun k _ => uv_dot_le (z j - z k) (ff z j)).trans ?_
    simp
  rw [← nn_sq] at h
  rcases (nn_nn (ff z j)).eq_or_lt with q | q
  · rw [← q]; positivity
  · exact le_of_mul_le_mul_right h q

theorem way_ne (z : J → Fin 3 → ℝ) {i j : J} (ij : i ≠ j) (h : z i ≠ z j) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (1 - q) • z i + q • ff z i ≠ (1 - q) • z j + q • ff z j := fun e => by
  have d := sub_ne_zero.2 h
  have h1 := ff_mono z ij
  have h2 : ((1 - q) • z i + q • ff z i - ((1 - q) • z j + q • ff z j)) ⬝ᵥ (z i - z j) = (1 - q) * ((z i - z j) ⬝ᵥ (z i - z j)) + q * ((ff z i - ff z j) ⬝ᵥ (z i - z j)) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, ← smul_dotProduct, ← add_dotProduct]
    congr 1; module
  rw [e, sub_self, zero_dotProduct] at h2
  have p1 := dd_pos d
  have p2 := nn_pos d
  rcases eq_or_lt_of_le q0 with r | r
  · rw [← r] at h2; linarith
  · have := mul_nonneg (sub_nonneg.2 q1) p1.le
    have := mul_pos r (show 0 < (ff z i - ff z j) ⬝ᵥ (z i - z j) by linarith)
    linarith

/-! ### The compact part -/
theorem qc_sub : QC J ⊆ QQ J := fun x ⟨_, h2, h3⟩ => by
  refine ⟨fun i j ij e => ?_, fun j d => ?_⟩
  · have := h2 i j ij; rw [e, sub_self, nn_zero] at this; linarith
  · have := congrArg det (h3 j); rw [det_mul, d, mul_zero, det_one] at this; exact zero_ne_one this

theorem abs_nn (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ nn u := by
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [pow_two]; exact this

theorem nn_ct {X : Type} [TopologicalSpace X] {u : X → Fin 3 → ℝ} (h : Continuous u) : Continuous fun x => nn (u x) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h).mul ((continuous_apply i).comp h))

theorem zz_ct (j : J) : Continuous fun x : Co J → ℝ => zz x j := continuous_pi fun _ => continuous_apply _

theorem qc_cpt : IsCompact (QC J) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Co J → ℝ)) (r := Fintype.card J + 1)).subset fun x hx => ?_)
  · have c1 : ∀ j, IsClosed {x : Co J → ℝ | nn (zz x j) ≤ Fintype.card J + 1} := fun j => isClosed_le (nn_ct (zz_ct j)) continuous_const
    have c2 : ∀ i j, IsClosed {x : Co J → ℝ | i ≠ j → 2 ≤ nn (zz x i - zz x j)} := fun i j => by
      by_cases ij : i = j
      · rw [show {x : Co J → ℝ | i ≠ j → 2 ≤ nn (zz x i - zz x j)} = Set.univ from Set.eq_univ_of_forall fun x h => absurd ij h]; exact isClosed_univ
      · simp only [ne_eq, ij, not_false_eq_true, true_implies]
        exact isClosed_le continuous_const (nn_ct ((zz_ct i).sub (zz_ct j)))
    have c3 : ∀ j, IsClosed {x : Co J → ℝ | (gm x j)ᵀ * gm x j = 1} := fun j => by
      have : Continuous fun x : Co J → ℝ => gm x j := continuous_matrix fun a b => continuous_apply _
      exact isClosed_eq (this.matrix_transpose.matrix_mul this) continuous_const
    have := (isClosed_iInter c1).inter ((isClosed_iInter fun i => isClosed_iInter (c2 i)).inter (isClosed_iInter c3))
    convert this using 1
    ext x; simp only [QC, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    rintro ⟨j, i | ⟨a, b⟩⟩
    · exact (abs_nn (zz x j) i).trans (hx.1 j)
    · have h := congrFun (congrFun (hx.2.2 j) b) b
      rw [one_apply_eq, Matrix.mul_apply] at h
      have := Finset.single_le_sum (f := fun a => (gm x j)ᵀ b a * gm x j a b) (fun i _ => mul_self_nonneg (gm x j i b)) (Finset.mem_univ a)
      rw [h] at this
      have h1 : |x (j, .inr (a, b))| ≤ 1 := abs_le_of_sq_le_sq (by simpa [pow_two, gm] using this) zero_le_one
      rw [Real.norm_eq_abs]; have : (0 : ℝ) ≤ Fintype.card J := by positivity
      linarith

/-! ### Continuous and semialgebraic -/
theorem qq_dn : Dn fun x : Co J → ℝ => x ∈ QQ J := by
  refine (Dn.fin fun i => Dn.fin fun j => (Dn.triv (i ≠ j)).imp ((Dn.fin fun a : Fin 3 => Dn.eq (DF.crd ((i, Sum.inl a) : Co J)) (DF.crd ((j, Sum.inl a) : Co J))).not.congr fun x => not_congr funext_iff)).and (Dn.fin fun j => ?_)
  have c : ∀ a b, DF fun x : Co J → ℝ => gm x j a b := fun a b => DF.crd ((j, Sum.inr (a, b)) : Co J)
  refine (Dn.eq (f := fun x : Co J → ℝ => (gm x j).det) ?_ (DF.rat 0)).not.congr fun x => by simp
  simp only [det_fin_three]
  exact ((((((c 0 0).mul (c 1 1)).mul (c 2 2)).sub (((c 0 0).mul (c 1 2)).mul (c 2 1))).sub (((c 0 1).mul (c 1 0)).mul (c 2 2))).add (((c 0 1).mul (c 1 2)).mul (c 2 0))).add (((c 0 2).mul (c 1 0)).mul (c 2 1)) |>.sub (((c 0 2).mul (c 1 1)).mul (c 2 0))

theorem hT_cls (p : Co J) : (fun s : I × QQ J => hT s.1 s.2.1 p) ∈ CsG (QQ J) := by
  classical
  rw [csG_eq qq_dn]
  have hF := cdt_cls (QQ J)
  have cr : ∀ p : Co J, (fun s : I × QQ J => s.2.1 p) ∈ CDT (QQ J) := fun p => cdt_snd (f := fun x : QQ J => x.1 p) ⟨(continuous_apply p).comp continuous_subtype_val, _, DF.crd p, fun _ => rfl⟩
  have q : (fun s : I × QQ J => (s.1 : ℝ)) ∈ CDT (QQ J) := ⟨continuous_subtype_val.comp continuous_fst, fun z => z (.inr ()), DF.crd _, fun _ => rfl⟩
  have q' : (fun s : I × QQ J => 1 - (s.1 : ℝ)) ∈ CDT (QQ J) := PT4.Jl.cls_sub hF (PT4.Jl.cls_one hF) q
  obtain ⟨j, i | ⟨a, b⟩⟩ := p
  · have z : ∀ j, PT4.Jl.CV (CDT (QQ J)) fun s : I × QQ J => zz s.2.1 j := fun j i => cr _
    refine PT4.Jl.CV.add hF (PT4.Jl.CV.smul hF q' (z j)) (PT4.Jl.CV.smul hF q (CV.fsum hF _ fun k _ => ?_)) i
    by_cases jk : j = k
    · rw [jk]; simp only [sub_self, uv_zero]; exact PT4.Jl.CV.zero hF
    · exact uv_cls hF (PT4.Jl.CV.sub hF (z j) (z k)) fun s => sub_ne_zero.2 (s.2.2.1 j k jk)
  · have c : ∀ b, PT4.Jl.CV (CDT (QQ J)) fun s : I × QQ J => (gm s.2.1 j).col b := fun b a => cr _
    have dt := fun s : I × QQ J => s.2.2.2 j
    have G0 : PT4.Jl.CV (CDT (QQ J)) fun s : I × QQ J => g0 (gm s.2.1 j) := uv_cls hF (c 0) fun s => r0 (dt s)
    have G1 : PT4.Jl.CV (CDT (QQ J)) fun s : I × QQ J => g1 (gm s.2.1 j) := uv_cls hF (PT4.Jl.CV.sub hF (c 1) (PT4.Jl.CV.smul hF (PT4.Jl.CV.dot hF (c 1) G0) G0)) fun s => r1 (dt s)
    have G2 : PT4.Jl.CV (CDT (QQ J)) fun s : I × QQ J => g2 (gm s.2.1 j) := uv_cls hF (PT4.Jl.CV.sub hF (PT4.Jl.CV.sub hF (c 2) (PT4.Jl.CV.smul hF (PT4.Jl.CV.dot hF (c 2) G0) G0)) (PT4.Jl.CV.smul hF (PT4.Jl.CV.dot hF (c 2) G1) G1)) fun s => r2 (dt s)
    have G : (fun s : I × QQ J => GS (gm s.2.1 j) a b) ∈ CDT (QQ J) := by
      fin_cases b
      · exact G0 a
      · exact G1 a
      · exact G2 a
    exact hF.add _ (hF.mul _ q' _ (c b a)) _ (hF.mul _ q _ G)

/--
SOURCE. For m ≥ 2 let 𝒬 be the set of the (z; γ) with z a list of m - 1 different points of R³ and γ a list of m - 1 matrices
in GL_3(R). Put f_j(z) = ∑_k e(z_j - z_k) with e(u) = u/|u|, e(0) = 0, z_j^q = (1-q) z_j + q f_j(z), γ_j^q = (1-q) γ_j + q G(γ_j)
with G the matrix of Gram and Schmidt. This is a continuous semialgebraic homotopy in 𝒬 from the identity to a map ρ with values in
the compact set 𝒬^c = {|z_j| ≤ m, |z_i - z_j| ≥ 2 (i ≠ j), γ_j ∈ O(3)}.
HAND PROOF. ⟨e(a) - e(b), a - b⟩ = |a| + |b| - ⟨e(a), b⟩ - ⟨e(b), a⟩ ≥ 0 by Cauchy-Schwarz. With Δ = z_i - z_j the number
⟨f_i - f_j, Δ⟩ is the sum over k of the numbers ⟨e(z_i - z_k) - e(z_j - z_k), (z_i - z_k) - (z_j - z_k)⟩ ≥ 0, and the terms k = i and
k = j are |Δ| each. So ⟨f_i - f_j, Δ⟩ ≥ 2|Δ|; so |f_i - f_j| ≥ 2 and ⟨z_i^q - z_j^q, Δ⟩ ≥ (1-q)|Δ|² + 2q|Δ| > 0. From
|f_j|² = ∑_k ⟨e(z_j - z_k), f_j⟩ ≤ (m-1)|f_j| we get |f_j| ≤ m - 1. so (1-q)γ + qG(γ) = γ((1-q) + qU) is invertible. All entries are made
from the coordinates by sums, products, inverses of functions without a zero and roots of positive functions, so they are
continuous and semialgebraic. 𝒬^c is closed and bounded.
FIDELITY. J is the set of the names 2, ..., m, so m = |J| + 1 (J may be empty). A point (z; γ) is given by its 12 |J| coordinates
(`zz`, `gm`). `QQ J` is 𝒬, `QC J` is 𝒬^c, `hT q x` is the point (z^q; γ^q) by the formulas of the paper, and `CsG` says "continuous on
[0,1] x 𝒬 with a semialgebraic graph". ρ is `hT 1`. The description of G is a part of the statement (last line). No difference. -/
theorem deform (J : Type) [Fintype J] :
    IsCompact (QC J) ∧ QC J ⊆ QQ J ∧
    (∀ x ∈ QQ J, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → hT q x ∈ QQ J) ∧ (∀ x : Co J → ℝ, hT 0 x = x) ∧ (∀ x ∈ QQ J, hT 1 x ∈ QC J) ∧
    (∀ p : Co J, (fun s : I × QQ J => hT s.1 s.2.1 p) ∈ CsG (QQ J)) ∧
    ∀ γ : Matrix (Fin 3) (Fin 3) ℝ, γ.det ≠ 0 → (GS γ)ᵀ * GS γ = 1 ∧ ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U.BlockTriangular id ∧ (∀ i, 0 < U i i) ∧ GS γ = γ * U := by
  refine ⟨qc_cpt, qc_sub, fun x hx q q0 q1 => ⟨fun i j ij => ?_, fun j => ?_⟩, fun x => ?_, fun x hx => ⟨fun j => ?_, fun i j ij => ?_, fun j => ?_⟩, hT_cls, fun γ h => ⟨gs_orth h, gs_tri h⟩⟩
  · rw [zz_hT, zz_hT]; exact way_ne _ ij (hx.1 i j ij) q0 q1
  · rw [gm_hT]; exact way_det (hx.2 j) q0 q1
  · funext p; rcases p with ⟨j, i | ⟨a, b⟩⟩ <;> simp [hT, zz, gm]
  · rw [zz_hT, sub_self, zero_smul, zero_add, one_smul]; have := ff_bd (zz x) j; linarith
  · rw [zz_hT, zz_hT, sub_self, zero_smul, zero_smul, zero_add, zero_add, one_smul, one_smul]; exact ff_far _ ij (hx.1 i j ij)
  · rw [gm_hT, sub_self, zero_smul, zero_add, one_smul]; exact gs_orth (hx.2 j)

end PL.M6.Deform
