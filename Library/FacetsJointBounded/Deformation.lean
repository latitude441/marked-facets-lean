/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.SpreadPoints
public import Library.FacetsJointBounded.ChainSpace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
W_m = `WmS J`: lists of m invertible 4x4 matrices, no first column a positive multiple of another. `hh j0 q z`: an explicit list of matrices, for 0 <= q <= 1.

An explicit deformation of the part z_(j0) = 1 of W_m into a compact part.
b_j = the first column of z_j, j ≠ j0. b_j is not a positive multiple of e0, so |b_j| - b_j0 > 0 and y_j = b_j'/(|b_j| - b_j0) is a point of R^3 with b_j = |b_j| st(y_j) (`st_ch`); y_i ≠ y_j for i ≠ j. Y_j = (1 - q) y_j + q sp(y)_j, all different by `sp_ne`. hh_j = H(Y_j) H(y_j) ((1 - q) z_j + q G_j), G_j = Gram-Schmidt of the columns of z_j. The first column of the bracket is ((1 - q)|b_j| + q) st(y_j), H(y_j) takes it to a positive multiple of e0, and H(Y_j) takes this to a positive multiple of st(Y_j). The bracket is invertible (`gs_det`). At q = 1: Y_j is in a cube, the distances are at least 1, and H(y_j) G_j is orthogonal with the first column e0. These y and these matrices are a compact set, and KK is its image.

Notes on the statements. For all m, all z in W_m with z_(j0) = 1; no cited theorem.

=== STATEMENTS
* hh, hh_mem, hh_zero, hh_one, KK, KK_cpt, KK_sub, hh_cls, defo : An explicit deformation of the part z_(j0) = 1 of W_m into a compact part. W_m = `WmS J`: lists of m invertible 4x4 matrices, no first column a positive multiple of another. `hh j0 q z`: an explicit list of matrices, for 0 <= q <= 1.
* W_of : a list with the first columns λ_j st(Y_j), Y_j different, is in W_m
* hb_col : The first column after the first reflection
-/

/-! # Facets joint bounded: deformation

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JrT

open PT4.Jc PT4.Jl PT4.JqBd

section

variable {J : Type} [Fintype J] [DecidableEq J]

/-- the columns -/
def cl (z : Md J) (j : J) : Fin 4 → (Fin 4 → ℝ) := fun b a => z j a b

/-- the points of R^3 -/
noncomputable def yy (z : Md J) (j : J) : Fin 3 → ℝ := ch (cl z j 0)

/-- the bracket -/
noncomputable def br (q : ℝ) (z : Md J) (j : J) : Matrix (Fin 4) (Fin 4) ℝ := of fun a b => ((1 - q) • cl z j b + q • gs (cl z j) b) a

/-- **THE DEFORMATION** -/
noncomputable def hh (j0 : J) (q : ℝ) (z : Md J) : Md J := fun j => if j = j0 then (1 : Matrix (Fin 4) (Fin 4) ℝ) else Hh (mv (Finset.univ.erase j0) q (yy z) j) * (Hh (yy z j) * br q z j)

theorem hh_j0 (j0 : J) (q : ℝ) (z : Md J) (a b) : hh j0 q z j0 a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := by simp [hh]

theorem hh_ne {j0 j : J} (h : j ≠ j0) (q : ℝ) (z : Md J) : hh j0 q z j = Hh (mv (Finset.univ.erase j0) q (yy z) j) * (Hh (yy z j) * br q z j) := ite_eq_right h

/-- the part z_(j0) = 1 of W_m -/
def W1 (j0 : J) : Set (Md J) := {z | z ∈ WmS J ∧ ∀ a b, z j0 a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b}

theorem ray_unit {u u' : (Fin 4 → ℝ)} (h : u ⬝ᵥ u = 1) (h' : u' ⬝ᵥ u' = 1) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (e : a • u = b • u') : u = u' := by
  have s : a * a = b * b := by
    have := congrArg (fun x => x ⬝ᵥ x) e
    simpa [smul_dotProduct, dotProduct_smul, h, h'] using this
  have : a = b := by nlinarith [mul_self_nonneg (a - b)]
  rw [this] at e
  exact smul_right_injective _ b0.ne' e

theorem e0_unit : (Pi.single 0 1 : (Fin 4 → ℝ)) ⬝ᵥ Pi.single 0 1 = 1 := by simp

theorem st_e0 (y : Fin 3 → ℝ) : st y ≠ Pi.single 0 1 := fun h => st_ne y (by rw [h]; simp)

/-- a list with the first columns λ_j st(Y_j), Y_j different, is in W_m -/
theorem W_of {j0 : J} {A : Md J} {Y : J → Fin 3 → ℝ} (h1 : ∀ a b, A j0 a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b) (hd : ∀ j, j ≠ j0 → (of (A j) : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0)
    (hc : ∀ j, j ≠ j0 → ∃ c : ℝ, 0 < c ∧ (fun a => A j a 0) = c • st (Y j)) (hY : ∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → Y i ≠ Y j) : A ∈ W1 j0 := by
  have c0 : (fun a => A j0 a 0) = Pi.single 0 1 := funext fun a => by rw [h1, Matrix.one_apply, Pi.single_apply]
  refine ⟨⟨fun j => ?_, fun i j ij t t0 e => ?_⟩, h1⟩
  · by_cases h : j = j0
    · have : (of (A j) : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by ext a b; rw [h]; exact h1 a b
      rw [this, det_one]; exact one_ne_zero
    · exact hd j h
  · by_cases hi : i = j0
    · obtain ⟨c, p, q⟩ := hc j fun h => ij (hi.trans h.symm)
      rw [hi, c0, q, smul_smul] at e
      exact st_e0 _ (ray_unit (st_unit _) e0_unit (mul_pos t0 p) one_pos (by rw [one_smul, e]))
    · obtain ⟨c, p, q⟩ := hc i hi
      by_cases hj : j = j0
      · rw [hj, c0, q] at e
        exact st_e0 _ (ray_unit (st_unit _) e0_unit p t0 e)
      · obtain ⟨c', p', q'⟩ := hc j hj
        rw [q, q', smul_smul] at e
        exact hY i j hi hj ij (st_inj (ray_unit (st_unit _) (st_unit _) p (mul_pos t0 p') e))

section pt

variable {j0 : J} {z : Md J} (hz : z ∈ W1 j0)

include hz

theorem cl_li (j : J) : LinearIndependent ℝ (cl z j) := Matrix.linearIndependent_cols_of_det_ne_zero (A := (of (z j) : Matrix (Fin 4) (Fin 4) ℝ)) (hz.1.1 j)

theorem b_ne (j : J) : cl z j 0 ≠ 0 := (cl_li hz j).ne_zero 0

theorem b_pos {j : J} (h : j ≠ j0) : 0 < nn (cl z j 0) - cl z j 0 0 := by
  refine ch_pos (fun t t0 e => hz.1.2 j j0 h t t0 (Eq.trans e ?_)) (b_ne hz j)
  congr 1; funext a; rw [hz.2, Matrix.one_apply, Pi.single_apply]

theorem b_st {j : J} (h : j ≠ j0) : nn (cl z j 0) • st (yy z j) = cl z j 0 := st_ch (b_pos hz h) (b_ne hz j)

theorem yy_ne {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) : yy z i ≠ yy z j := fun e => by
  have p := nn_pos (b_ne hz i)
  have p' := nn_pos (b_ne hz j)
  refine hz.1.2 i j ij (nn (cl z i 0) * (nn (cl z j 0))⁻¹) (mul_pos p (inv_pos.2 p')) ?_
  show cl z i 0 = _ • cl z j 0
  have e2 : (nn (cl z j 0))⁻¹ • cl z j 0 = st (yy z j) := by nth_rw 2 [← b_st hz hj]; rw [smul_smul, inv_mul_cancel₀ p'.ne', one_smul]
  rw [mul_smul, e2, ← e, b_st hz hi]

theorem mv_ne {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) : mv (Finset.univ.erase j0) q (yy z) i ≠ mv (Finset.univ.erase j0) q (yy z) j :=
  sp_ne _ q0 q1 _ (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (yy_ne hz hi hj ij)

theorem br_col (q : ℝ) {j : J} (h : j ≠ j0) (a : Fin 4) : br q z j a 0 = ((1 - q) * nn (cl z j 0) + q) * Hh (yy z j) a 0 := by
  have e := b_st hz h
  have p := nn_pos (b_ne hz j)
  have g : gs (cl z j) 0 = st (yy z j) := by rw [gs_zero (cl_li hz j)]; nth_rw 2 [← e]; rw [smul_smul, inv_mul_cancel₀ p.ne', one_smul]
  show ((1 - q) • cl z j 0 + q • gs (cl z j) 0) a = _
  rw [g, Hh_col]; nth_rw 1 [← e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- the first column after the first reflection -/
theorem hb_col (q : ℝ) {j : J} (h : j ≠ j0) (a : Fin 4) : (Hh (yy z j) * br q z j) a 0 = ((1 - q) * nn (cl z j 0) + q) * (1 : Matrix (Fin 4) (Fin 4) ℝ) a 0 := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun i _ => by rw [br_col hz q h i, mul_left_comm], ← Finset.mul_sum, ← Matrix.mul_apply, Hh_sq]

theorem br_det {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (j : J) : (br q z j).det ≠ 0 := by
  rw [← det_transpose]; exact gs_det (cl_li hz j) q0 q1

theorem hh_mem {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : hh j0 q z ∈ W1 j0 := by
  refine W_of (Y := mv (Finset.univ.erase j0) q (yy z)) (hh_j0 j0 q z) (fun j h => ?_) (fun j h => ?_) fun i j hi hj ij => mv_ne hz q0 q1 hi hj ij
  · show Matrix.det (n := Fin 4) (hh j0 q z j) ≠ 0
    rw [hh_ne h, det_mul, det_mul]
    exact mul_ne_zero (Hh_det _) (mul_ne_zero (Hh_det _) (br_det hz q0 q1 j))
  · have p := nn_pos (b_ne hz j)
    refine ⟨(1 - q) * nn (cl z j 0) + q, ?_, funext fun a => ?_⟩
    · rcases eq_or_lt_of_le q0 with r | r
      · rw [← r]; simpa using p
      · have := mul_nonneg (sub_nonneg.2 q1) p.le; linarith
    · rw [hh_ne h, Matrix.mul_apply, Finset.sum_congr rfl fun i _ => by rw [hb_col hz q h i, mul_left_comm], ← Finset.mul_sum, ← Matrix.mul_apply, mul_one, Hh_col]; rfl

theorem hh_zero : hh j0 0 z = z := by
  funext j
  by_cases h : j = j0
  · funext a b; rw [h, hh_j0, hz.2]
  · have e : mv (Finset.univ.erase j0) 0 (yy z) j = yy z j := by simp [mv]
    have e' : br 0 z j = z j := by funext a b; simp [br, cl]
    rw [hh_ne h, e, ← Matrix.mul_assoc, Hh_sq, one_mul, e']

end pt

/-! ## The compact part -/
def Yst (j0 : J) : Set (J → Fin 3 → ℝ) := {y | (∀ j a, |y j a| ≤ Fintype.card J) ∧ ∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → 1 ≤ (y i - y j) ⬝ᵥ (y i - y j)}

def Ost (J : Type) : Set (Md J) := {O | (∀ j b c, ∑ a, O j a b * O j a c = (1 : Matrix (Fin 4) (Fin 4) ℝ) b c) ∧ ∀ j a, O j a 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) a 0}

noncomputable def psi (j0 : J) (p : (J → Fin 3 → ℝ) × Md J) : Md J := fun j a b => if j = j0 then (1 : Matrix (Fin 4) (Fin 4) ℝ) a b else ∑ c, Hh (p.1 j) a c * p.2 j c b

/-- the compact part of W_m -/
noncomputable def KK (j0 : J) : Set (Md J) := psi j0 '' (Yst j0 ×ˢ Ost J)

theorem Yst_cpt (j0 : J) : IsCompact (Yst j0) := by
  have c : ∀ (j : J) (a : Fin 3), Continuous fun y : J → Fin 3 → ℝ => y j a := fun j a => (continuous_apply a).comp (continuous_apply j)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : J → Fin 3 → ℝ)) (r := Fintype.card J)).subset fun y hy => ?_)
  · have e : Yst j0 = (⋂ j, ⋂ a, {y : J → Fin 3 → ℝ | |y j a| ≤ Fintype.card J}) ∩ ⋂ i, ⋂ j, {y | i ≠ j0 → j ≠ j0 → i ≠ j → 1 ≤ (y i - y j) ⬝ᵥ (y i - y j)} := by
      ext y; simp only [Yst, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine (isClosed_iInter fun j => isClosed_iInter fun a => isClosed_le (c j a).abs continuous_const).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    by_cases h : i ≠ j0 ∧ j ≠ j0 ∧ i ≠ j
    · simp only [h.1, h.2.1, h.2.2, ne_eq, not_false_eq_true, true_implies]
      exact isClosed_le continuous_const (continuous_finsetSum _ fun a _ => ((c i a).sub (c j a)).mul ((c i a).sub (c j a)))
    · rw [show {y : J → Fin 3 → ℝ | i ≠ j0 → j ≠ j0 → i ≠ j → 1 ≤ (y i - y j) ⬝ᵥ (y i - y j)} = Set.univ from Set.eq_univ_of_forall fun y a b c => absurd ⟨a, b, c⟩ h]; exact isClosed_univ
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    exact fun j => (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 (hy.1 j)

theorem Ost_cpt : IsCompact (Ost J) := by
  have c : ∀ (j : J) (a b : Fin 4), Continuous fun y : Md J => y j a b := fun j a b => (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply j))
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Md J)) (r := 1)).subset fun y hy => ?_)
  · have e : Ost J = (⋂ j, ⋂ b, ⋂ c, {O : Md J | ∑ a, O j a b * O j a c = (1 : Matrix (Fin 4) (Fin 4) ℝ) b c}) ∩ ⋂ j, ⋂ a, {O | O j a 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) a 0} := by
      ext y; simp only [Ost, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    exact (isClosed_iInter fun j => isClosed_iInter fun b => isClosed_iInter fun d => isClosed_eq (continuous_finsetSum _ fun a _ => (c j a b).mul (c j a d)) continuous_const).inter (isClosed_iInter fun j => isClosed_iInter fun a => isClosed_eq (c j a 0) continuous_const)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine fun j => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
    have h := hy.1 j b b
    rw [one_apply_eq] at h
    have := Finset.single_le_sum (f := fun a => y j a b * y j a b) (fun i _ => mul_self_nonneg _) (Finset.mem_univ a)
    rw [h] at this
    exact abs_le_of_sq_le_sq (by simpa [pow_two] using this) zero_le_one

theorem Hh_c {S : Type} [TopologicalSpace S] {y : S → Fin 3 → ℝ} (h : Continuous y) (a b : Fin 4) : Continuous fun s => Hh (y s) a b := by
  have c : ∀ i, Continuous fun s => y s i := fun i => (continuous_apply i).comp h
  have v : ∀ a, Continuous fun s => vv (y s) a := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · exact continuous_const
    · exact (c i).neg
  have d : Continuous fun s => 1 + y s ⬝ᵥ y s := continuous_const.add (continuous_finsetSum _ fun i _ => (c i).mul (c i))
  exact continuous_const.sub ((continuous_const.mul (d.inv₀ fun s => (r_pos _).ne')).mul ((v a).mul (v b)))

theorem KK_cpt (j0 : J) : IsCompact (KK j0) := by
  refine ((Yst_cpt j0).prod Ost_cpt).image (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => ?_)
  unfold psi
  by_cases h : j = j0
  · simp only [h, ite_true]; exact continuous_const
  · simp only [h, ite_false]
    exact continuous_finsetSum _ fun c _ => (Hh_c ((continuous_apply j).comp continuous_fst) a c).mul ((continuous_apply b).comp ((continuous_apply c).comp ((continuous_apply j).comp continuous_snd)))

theorem KK_sub (j0 : J) : KK j0 ⊆ W1 j0 := by
  rintro _ ⟨⟨y, O⟩, ⟨hy, hO⟩, rfl⟩
  have e : ∀ j, j ≠ j0 → (psi j0 (y, O) j : Matrix (Fin 4) (Fin 4) ℝ) = Hh (y j) * of (O j) := fun j h => by ext a b; simp [psi, h, Matrix.mul_apply]
  refine W_of (Y := y) (fun a b => by simp [psi]) (fun j h => ?_) (fun j h => ⟨1, one_pos, funext fun a => ?_⟩) fun i j hi hj ij q => ?_
  · show Matrix.det (n := Fin 4) (psi j0 (y, O) j) ≠ 0
    rw [e j h, det_mul]
    refine mul_ne_zero (Hh_det _) fun d => ?_
    have : (of (O j) : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * of (O j) = 1 := by ext b c; exact hO.1 j b c
    have := congrArg det this
    rw [det_mul, d, mul_zero, det_one] at this
    exact zero_ne_one this
  · rw [e j h, one_smul, Matrix.mul_apply, Finset.sum_congr rfl fun i _ => by rw [show (of (O j) : Matrix (Fin 4) (Fin 4) ℝ) i 0 = _ from hO.2 j i], ← Matrix.mul_apply, mul_one, Hh_col]
  · have := hy.2 i j hi hj ij
    simp only [show y i = y j from q, sub_self, zero_dotProduct] at this; linarith

/-- the orthogonal matrices at the end -/
noncomputable def OO (j0 : J) (z : Md J) : Md J := fun j => if j = j0 then (1 : Matrix (Fin 4) (Fin 4) ℝ) else Hh (yy z j) * br 1 z j

theorem OO_j0 (j0 : J) (z : Md J) : OO j0 z j0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := ite_eq_left rfl

theorem OO_ne {j0 j : J} (h : j ≠ j0) (z : Md J) : OO j0 z j = Hh (yy z j) * br 1 z j := ite_eq_right h

theorem OO_mem {j0 : J} {z : Md J} (hz : z ∈ W1 j0) : OO j0 z ∈ Ost J := by
  refine ⟨fun j b c => ?_, fun j a => ?_⟩
  · have : (of (OO j0 z j) : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * of (OO j0 z j) = 1 := by
      by_cases h : j = j0
      · rw [h, OO_j0]; show (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * 1 = 1; rw [transpose_one, one_mul]
      · have g : (br 1 z j)ᵀ * br 1 z j = 1 := by
          ext b c
          have := (gs_inv (cl_li hz j)).on b c b.2 c.2
          rw [Matrix.one_apply, ← this, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun a _ => by simp [br]
        rw [OO_ne h]; show (Hh (yy z j) * br 1 z j)ᵀ * (Hh (yy z j) * br 1 z j) = 1
        rw [transpose_mul, Hh_tr, Matrix.mul_assoc, ← Matrix.mul_assoc (Hh _), Hh_sq, one_mul, g]
    exact congrFun (congrFun this b) c
  · by_cases h : j = j0
    · rw [h, OO_j0]
    · rw [OO_ne h, hb_col hz 1 h a]; simp

theorem hh_one {j0 : J} {z : Md J} (hz : z ∈ W1 j0) : hh j0 1 z ∈ KK j0 := by
  have m1 : mv (Finset.univ.erase j0) 1 (yy z) = sp (Finset.univ.erase j0) (yy z) := funext fun j => by simp [mv]
  refine ⟨(sp (Finset.univ.erase j0) (yy z), OO j0 z), ⟨⟨fun j a => ?_, fun i j hi hj ij => ?_⟩, OO_mem hz⟩, ?_⟩
  · exact (sp_bd _ _ j a).trans (by exact_mod_cast Finset.card_le_univ _)
  · exact sp_far _ _ (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (yy_ne hz hi hj ij)
  · funext j a b
    by_cases h : j = j0
    · rw [h, hh_j0]; simp [psi]
    · rw [hh_ne h, m1, Matrix.mul_apply, ← OO_ne h]; simp only [psi, h, ite_false]

section cls

variable {S : Type} {F : Set (S → ℝ)} (hF : FunCls F)

include hF

theorem nn_cls {m : ℕ} {u : S → Fin m → ℝ} (h : CV F u) (h0 : ∀ s, u s ≠ 0) : (fun s => nn (u s)) ∈ F := hF.sqrt _ (CV.dot hF h h) fun s => dd_pos (h0 s)

theorem uv_cls {m : ℕ} {u : S → Fin m → ℝ} (h : CV F u) (h0 : ∀ s, u s ≠ 0) : CV F fun s => uv (u s) := CV.smul hF (hF.inv _ (nn_cls hF h h0) fun s => (nn_pos (h0 s)).ne') h

theorem CV.fsum {m : ℕ} {ι : Type} (T : Finset ι) {u : ι → S → Fin m → ℝ} (h : ∀ i ∈ T, CV F (u i)) : CV F fun s => ∑ i ∈ T, u i s := fun a => by
  simp only [Finset.sum_apply]; exact PT4.Jl.cls_sum hF _ _ fun i hi => h i hi a

theorem gsn_cls {w : S → Fin 4 → (Fin 4 → ℝ)} (h : ∀ i, CV F fun s => w s i) (li : ∀ s, LinearIndependent ℝ (w s)) : ∀ m : ℕ, m ≤ 4 → ∀ i, CV F fun s => gsn (w s) m i
  | 0, _, i => h i
  | m + 1, hm, i => by
    have m4 : m < 4 := hm
    have ih := gsn_cls h li m m4.le
    simp only [gsn, m4, dite_true]
    by_cases ik : i = ⟨m, m4⟩
    · rw [ik]; simp only [stp, Function.update_self]
      refine uv_cls hF (CV.sub hF (ih _) (CV.fsum hF _ fun j _ => CV.smul hF (CV.dot hF (ih _) (ih j)) (ih j))) fun s => rs_ne (li s) ⟨m, m4⟩ (gsn_inv (li s) m m4.le)
    · simp only [stp, Function.update_of_ne ik]; exact ih i

theorem Hh_cls {y : S → Fin 3 → ℝ} (h : CV F y) (a b : Fin 4) : (fun s => Hh (y s) a b) ∈ F := by
  have v : ∀ a, (fun s => vv (y s) a) ∈ F := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · exact cls_one hF
    · exact cls_neg hF (h i)
  have d : (fun s => 1 + y s ⬝ᵥ y s) ∈ F := hF.add _ (cls_one hF) _ (CV.dot hF h h)
  have two : (fun _ : S => (2 : ℝ)) ∈ F := by simpa using cls_nat hF 2
  have o : (fun _ : S => (1 : Matrix (Fin 4) (Fin 4) ℝ) a b) ∈ F := by rw [Matrix.one_apply]; split_ifs; exacts [cls_one hF, cls_zero hF]
  exact cls_sub hF o (hF.mul _ (hF.mul _ two _ (hF.inv _ d fun s => (r_pos _).ne')) _ (hF.mul _ (v a) _ (v b)))

theorem hh_cls {j0 : J} {q : S → ℝ} {z : S → Md J} (hq : q ∈ F) (h : ∀ j a b, (fun s => z s j a b) ∈ F) (hz : ∀ s, z s ∈ W1 j0) (j : J) (a b : Fin 4) : (fun s => hh j0 (q s) (z s) j a b) ∈ F := by
  by_cases hj : j = j0
  · have : (fun s => hh j0 (q s) (z s) j a b) = fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := funext fun s => by rw [hj, hh_j0]
    rw [this, Matrix.one_apply]; split_ifs; exacts [cls_one hF, cls_zero hF]
  have c : ∀ j b, CV F fun s => cl (z s) j b := fun j b a => h j a b
  have q' : (fun s => 1 - q s) ∈ F := cls_sub hF (cls_one hF) hq
  have y : ∀ j, j ≠ j0 → CV F fun s => yy (z s) j := fun j hj => by
    refine CV.smul hF (hF.inv _ (cls_sub hF (nn_cls hF (c j 0) fun s => b_ne (hz s) j) (c j 0 0)) fun s => (b_pos (hz s) hj).ne') (CV.tail (c j 0))
  have m : CV F fun s => mv (Finset.univ.erase j0) (q s) (yy (z s)) j := by
    refine CV.add hF (CV.smul hF q' (y j hj)) (CV.smul hF hq (CV.fsum hF _ fun k hk => ?_))
    have k0 := (Finset.mem_erase.1 hk).1
    by_cases jk : j = k
    · rw [jk]; simp only [sub_self, uv_zero]; exact CV.zero hF
    · exact uv_cls hF (CV.sub hF (y j hj) (y k k0)) fun s => sub_ne_zero.2 (yy_ne (hz s) hj k0 jk)
  have b' : ∀ a b, (fun s => br (q s) (z s) j a b) ∈ F := fun a b =>
    CV.add hF (CV.smul hF q' (c j b)) (CV.smul hF hq (gsn_cls hF (fun i => c j i) (fun s => cl_li (hz s) j) 4 le_rfl b)) a
  have e : (fun s => hh j0 (q s) (z s) j a b) = fun s => ∑ i, Hh (mv (Finset.univ.erase j0) (q s) (yy (z s)) j) a i * ∑ k, Hh (yy (z s) j) i k * br (q s) (z s) j k b := funext fun s => by
    rw [hh_ne hj, Matrix.mul_apply]; simp only [Matrix.mul_apply]
  rw [e]
  exact PT4.Jl.cls_sum hF _ _ fun i _ => hF.mul _ (Hh_cls hF m a i) _ (PT4.Jl.cls_sum hF _ _ fun k _ => hF.mul _ (Hh_cls hF (y j hj) i k) _ (b' k b))

end cls

/-- **THE DEFORMATION OF THE PART z_(j0) = 1 OF W_m INTO A COMPACT PART**, all statements -/
theorem defo (j0 : J) : ∃ (h : ℝ → Md J → Md J) (K : Set (Md J)), IsCompact K ∧ K ⊆ W1 j0 ∧ (∀ z ∈ W1 j0, h 0 z = z ∧ h 1 z ∈ K ∧ ∀ q, 0 ≤ q → q ≤ 1 → h q z ∈ W1 j0) ∧
    ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ q ∈ F, ∀ z : S → Md J, (∀ j a b, (fun s => z s j a b) ∈ F) → (∀ s, z s ∈ W1 j0) → ∀ j a b, (fun s => h (q s) (z s) j a b) ∈ F :=
  ⟨hh j0, KK j0, KK_cpt j0, KK_sub j0, fun _ hz => ⟨hh_zero hz, hh_one hz, fun _ q0 q1 => hh_mem hz q0 q1⟩, fun _ _ hF _ hq _ h hz => hh_cls hF hq h hz⟩

end

end PT4.JrT
