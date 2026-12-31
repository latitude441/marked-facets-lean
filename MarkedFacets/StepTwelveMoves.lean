/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.TameFrameMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12, Step 12.a: the choices do not matter, for a class of functions

This file has the steps for the file `StepTwelve.lean`, where the printed words and the fidelity statements are. The parameter set S is any set, G is a class of functions on [0,1] × S as in `KCls`, and d = D + 1.

HAND PROOF
(1) `null_ends`. Let H(t, y) be a homotopy in W_m. If H(0, ·) is joined to a constant, run this homotopy first and then H; so H(1, ·) is joined to the constant. The other direction is the same with 1 - t.
(2) `null_sign`. Let C_j be a constant diagonal matrix with entries 1 or -1 and with the first entry 1. The map (A_j) ↦ (C_1⁻¹ A_j C_j) sends W_m to W_m: the determinants stay different from 0, the first matrix stays 1, and all first columns undergo one bijection.
(3) `coord`. If at each point the frames M_j are bases of one hyperplane s = 0 and the first vectors are pairwise not positive multiples, then M_j = M_1 A_j for exactly one list A in W_m, with entries in the class (Gram matrix).
(4) `Wd.gf`. The frames (c_j - q, u_1 - u_0, …, u_D - u_0), with u_i a point of the face φ_i outside φ_(i-1), are such frames. The form ℓ_j is 0 on u_i - u_0 and negative on c_j - q; a form of φ_(i-1) is 0 on u_0, …, u_(i-1) and positive on u_i. If c_i - q = t (c_j - q) with t > 0, then ℓ_i and ℓ_j give t = 1 and c_i = c_j; but ℓ_i(c_i) = 0 < ℓ_i(c_j).
(5) `same_flag`. Two choices of forms, of q and of the points u_i in the same faces are joined by segments; after each segment q is scaled to σ = 1 again. The forms of a facet are positive multiples of each other, so ℓ_j > 0 at both points q. All conditions are convex, so (4) holds at each time, and (1) and (3) give the claim.
(6) `tj_adj`. Let two flags of one facet differ only in the place i, and let x_l be the means of the faces. The segment from (x_l - x_0) to (x'_l - x'_0), with one sign changed, stays independent (library theorem `step_alg`, applied to the means of the faces of the facet and to the point q outside it).
(7) `tj_conn`, `flag_change`. Two flags of a facet are joined by a chain of such changes (library theorem `flag_conn`), and one chain serves for all y. So the frames of two flags are joined, up to constant signs; (1), (2) and (3) give the claim.
(8) `wide_indep`: go to the means of the faces by (5), change the flags by (7), and go to the second choice by (5).

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: the theorems of this file are steps and were not read; those of StepTwelve.lean were.
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MarkedFacets.Marked.StepTwelve

open PT4.Dm PT4.Dw
open PT4.Dma.C1 (nr)
open PT4.GConv (Vf rk)
open PT4.Au (Fl Adj)
open PT4.Jc (FunCls)
open PT4.Jl (CV cls_sub mem_congr cls_one cls_zero)
open PT4.Jk (KCls bc ph0 ph1 ph_or ph0_0 ph0_1 ph1_0 ph1_1)
open PT4.Noc (FacA)
open MarkedFacets.Marked.EveryDimension (InW HomotopicToOneConstant cls_coeff)

section matrices

variable {D : ℕ} {J S : Type} {j0 : J} {G : Set (I × S → ℝ)}

/-- A homotopy in `W_m` carries "null" from its start to its end. A step, (1) of the first comment. -/
theorem null_end (hG : KCls G) {H : J → I × S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (h1 : ∀ j a b, (fun x => H j x a b) ∈ G) (h2 : ∀ x, InW j0 fun j => H j x)
    (N : HomotopicToOneConstant j0 G fun j y => H j (0, y)) : HomotopicToOneConstant j0 G fun j y => H j (1, y) := by
  obtain ⟨K, H', a, b, c, d⟩ := N
  refine ⟨K, fun j z => H' j (ph0 z.1, z.2) + (H j (ph1 z.1, z.2) - H j (0, z.2)), fun j a' b' => ?_, fun z => ?_, fun j y => ?_, fun j y => ?_⟩
  · exact hG.cls.add _ (hG.r0 _ (a j a' b')) _ (cls_sub hG.cls (hG.r1 _ (h1 j a' b')) (hG.a0 _ (h1 j a' b')))
  · rcases ph_or z.1 with q | q
    · have e : (fun j => H' j (ph0 z.1, z.2) + (H j (ph1 z.1, z.2) - H j (0, z.2))) = fun j => H' j (ph0 z.1, z.2) := by funext j; rw [q, sub_self, add_zero]
      exact (congrArg (InW j0) e).mpr (b _)
    · have e : (fun j => H' j (ph0 z.1, z.2) + (H j (ph1 z.1, z.2) - H j (0, z.2))) = fun j => H j (ph1 z.1, z.2) := by funext j; rw [q, d]; abel
      exact (congrArg (InW j0) e).mpr (h2 _)
  · simp only [ph0_0, ph1_0, sub_self, add_zero, c]
  · simp only [ph0_1, ph1_1, d]; abel

/-- The two ends of a homotopy in `W_m`. A step, (1) of the first comment. -/
theorem null_ends (hG : KCls G) {H : J → I × S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (h1 : ∀ j a b, (fun x => H j x a b) ∈ G) (h2 : ∀ x, InW j0 fun j => H j x) :
    (HomotopicToOneConstant j0 G fun j y => H j (0, y)) ↔ HomotopicToOneConstant j0 G fun j y => H j (1, y) := by
  refine ⟨null_end hG h1 h2, fun N => ?_⟩
  have := null_end hG (j0 := j0) (H := fun j z => H j (unitInterval.symm z.1, z.2)) (fun j a b => hG.sy _ (h1 j a b)) (fun x => h2 _) (by simpa only [unitInterval.symm_zero] using N)
  simpa only [unitInterval.symm_one] using this

/-- Constant changes of signs. A step, (2) of the first comment. -/
theorem null_sign (hG : KCls G) {A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {κ : J → Fin (D + 1) → ℝ} (k1 : ∀ j a, κ j a = 1 ∨ κ j a = -1) (k0 : ∀ j, κ j 0 = 1) (N : HomotopicToOneConstant j0 G A) :
    HomotopicToOneConstant j0 G fun j y => Matrix.of fun a b => κ j0 a * κ j b * A j y a b := by
  obtain ⟨K, H, a, b, c, d⟩ := N
  have kn : ∀ j a, κ j a ≠ 0 := fun j a => by rcases k1 j a with q | q <;> rw [q] <;> norm_num
  have ka : ∀ j a, IsAlgebraic ℚ (κ j a) := fun j a => by
    rcases k1 j a with q | q <;> rw [q]
    exacts [isAlgebraic_one, isAlgebraic_one.neg]
  have dg : ∀ j (M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), (Matrix.of fun a b => κ j0 a * κ j b * M a b) = diagonal (κ j0) * M * diagonal (κ j) := fun j M => by
    ext a b; rw [mul_diagonal, diagonal_mul]; show κ j0 a * κ j b * M a b = _; ring
  refine ⟨fun j => Matrix.of fun a b => κ j0 a * κ j b * K j a b, fun j z => Matrix.of fun a b => κ j0 a * κ j b * H j z a b, fun j a' b' => hG.cls.mul _ (hG.cls.con _ ((ka j0 a').mul (ka j b'))) _ (a j a' b'), fun z => ⟨fun j => ?_, ?_, fun i j ij t t0 q => ?_⟩, fun j y => by simp only [c], fun j y => by simp only [d]⟩
  · show (Matrix.of fun a b => κ j0 a * κ j b * H j z a b).det ≠ 0
    rw [dg, det_mul, det_mul, det_diagonal, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => kn j0 a) ((b z).1 j)) (Finset.prod_ne_zero_iff.2 fun a _ => kn j a)
  · show (Matrix.of fun a b => κ j0 a * κ j0 b * H j0 z a b) = 1
    have h : H j0 z = 1 := (b z).2.1
    ext a b
    show κ j0 a * κ j0 b * H j0 z a b = _
    rw [h, Matrix.one_apply]
    split_ifs with e
    · subst e; rcases k1 j0 a with q | q <;> rw [q] <;> norm_num
    · rw [mul_zero]
  · refine (b z).2.2 i j ij t t0 (funext fun a => ?_)
    have h : κ j0 a * κ i 0 * H i z a 0 = t * (κ j0 a * κ j 0 * H j z a 0) := congrFun q a
    show H i z a 0 = t * H j z a 0
    rw [k0, k0] at h
    refine mul_left_cancel₀ (kn j0 a) ?_
    linear_combination h

end matrices

section coordinates

variable {D : ℕ} {J X : Type} {j0 : J}

/-- `A` gives the frames `M j` in the frame `M j0`. -/
def FM (M : X → J → Fin (D + 1) → EV (D + 2)) (j0 : J) (A : J → X → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : Prop := ∀ x j n, M x j n = ∑ i, A j x i n • M x j0 i

/-- A frame map is unique. Hand proof: the first frame is linearly independent, so the coefficients of each vector are unique. -/
theorem fm_uniq {M : X → J → Fin (D + 1) → EV (D + 2)} (li : ∀ x, LinearIndependent ℝ (M x j0)) {A B : J → X → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (a : FM M j0 A) (b : FM M j0 B) : A = B := by
  funext j x; ext i n
  have h := Fintype.linearIndependent_iff.1 (li x) (fun i => A j x i n - B j x i n) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← a, ← b, sub_self]) i
  exact sub_eq_zero.1 h

/-- The coordinates of good frames are a map into `W_m` with entries in the class. A step, (3) of the first comment. -/
theorem coord {C : Set (X → ℝ)} (hC : FunCls C) (j0 : J) {s ρ : X → EV (D + 2)} {M : X → J → Fin (D + 1) → EV (D + 2)} (h1 : ∀ x, s x ⬝ᵥ ρ x = 1) (gf : ∀ x, Gf (dm := fun _ => D) (s x) (M x)) (cM : ∀ j n, CV C fun x => M x j n) :
    ∃ A : J → X → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, FM M j0 A ∧ (∀ x, InW j0 fun j => A j x) ∧ ∀ j a b, (fun x => A j x a b) ∈ C := by
  have ex : ∀ x j n, ∃ c : Fin (D + 1) → ℝ, M x j n = ∑ i, c i • M x j0 i := fun x j n => by
    have e := exp_li (snoc_li ((gf x).2.1 j0) ((gf x).1 j0) (h1 x)) (M x j n)
    rw [Fin.sum_univ_castSucc] at e
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at e
    generalize (M x j n ᵥ* (Matrix.of (Fin.snoc (M x j0) (ρ x) : Fin (D + 2) → EV (D + 2)))⁻¹) = c at e
    have h : s x ⬝ᵥ M x j n = s x ⬝ᵥ _ := congrArg _ e
    rw [(gf x).1, dotProduct_add, dotProduct_sum, Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, (gf x).1, smul_zero], zero_add, dotProduct_smul, h1, smul_eq_mul, mul_one] at h
    rw [← h, zero_smul, add_zero] at e
    exact ⟨_, e⟩
  choose c hc using ex
  let A : J → X → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun j x => Matrix.of fun i n => c x j n i
  have hA : FM M j0 A := fun x j n => hc x j n
  refine ⟨A, hA, fun x => ⟨fun j => ?_, ?_, fun i j ij t t0 q => ?_⟩, fun j a b => ?_⟩
  · have : LinearIndependent ℝ fun n a => A j x a n := by
      refine LinearIndependent.of_comp (Fintype.linearCombination ℝ (M x j0)) ?_
      have e : (Fintype.linearCombination ℝ (M x j0) ∘ fun n a => A j x a n) = M x j := funext fun n => by
        simp only [Function.comp, Fintype.linearCombination_apply]; exact (hA x j n).symm
      rw [e]; exact (gf x).2.1 j
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 this))
  · ext i n
    have h := Fintype.linearIndependent_iff.1 ((gf x).2.1 j0) (fun i => A j0 x i n - (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) i n) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hA x j0 n]; simp [Matrix.one_apply, ite_smul]) i
    exact sub_eq_zero.1 h
  · refine (gf x).2.2 i j ij t t0 ?_
    rw [hA x i 0, hA x j 0, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]; congr 1; exact congrFun q k
  · exact cls_coeff hC (B := fun x => M x j0) (fun i a => cM j0 i a) (fun x => (gf x).2.1 j0) (w := fun x => M x j b) (fun a => cM j b a) (c := fun x i => A j x i b) (fun x => hA x j b) a

/-- A homotopy of good frames keeps "null", also if the hyperplane moves. A step, (1) and (3) of the first comment. -/
theorem ends {S : Type} {G : Set (I × S → ℝ)} (hG : KCls G) {s ρ : I × S → EV (D + 2)} {M : I × S → J → Fin (D + 1) → EV (D + 2)} (h1 : ∀ x, s x ⬝ᵥ ρ x = 1) (gf : ∀ x, Gf (dm := fun _ => D) (s x) (M x)) (cM : ∀ j n, CV G fun x => M x j n)
    {a b : S → J → Fin (D + 1) → EV (D + 2)} (ha : ∀ y, M (0, y) = a y) (hb : ∀ y, M (1, y) = b y) {A B : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : FM a j0 A) (hB : FM b j0 B) :
    HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G B := by
  obtain ⟨H, e, i, c⟩ := coord hG.cls j0 h1 gf cM
  have eA : A = fun j y => H j (0, y) := fm_uniq (fun y => by rw [← ha]; exact (gf _).2.1 j0) hA fun y j n => by rw [← ha]; exact e _ j n
  have eB : B = fun j y => H j (1, y) := fm_uniq (fun y => by rw [← hb]; exact (gf _).2.1 j0) hB fun y j n => by rw [← hb]; exact e _ j n
  rw [eA, eB]; exact null_ends hG c i

end coordinates

section flags

variable {D n : ℕ} {V : Type} [Fintype V] {x : V → EV (D + 2)} {f f' : ℕ → Set V}

/-- A flag, continued by the whole set, is increasing. Hand proof: each step is an inclusion. -/
theorem flm (F : Fl x n f) : Monotone f := monotone_nat_of_le_succ fun i => by
  by_cases h : i < n
  · exact (F.1 i h).2.1.subset
  · rw [F.2 (i + 1) (by omega)]; exact Set.subset_univ _

/-- In a flag no later set lies in an earlier one. Hand proof: the i-th set has rank i, so the two ranks would be equal. -/
theorem fnot (h5 : rk x Set.univ = n) (F : Fl x n f) {i j : ℕ} (h : i < j) (hj : j ≤ n) : ¬ f j ⊆ f i := fun q => by
  have e : f i = f j := Set.Subset.antisymm (flm F h.le) q
  have a := F.rk_eq h5 (i := i) (by omega)
  have b := F.rk_eq h5 hj
  rw [e] at a; omega

/-- The value of a form at a generator scaled to s = 1. Hand proof: linearity. -/
theorem nrd (m s : EV (D + 2)) {A : Type} (g : A → EV (D + 2)) (v : A) : m ⬝ᵥ nr s g v = (s ⬝ᵥ g v)⁻¹ * (m ⬝ᵥ g v) := by
  unfold nr; rw [dotProduct_smul, smul_eq_mul]

/-- A form of a face stays a form of this face when the generators are scaled by positive factors. Hand proof: signs and zeros of the values do not change. -/
theorem fm_nr {s : EV (D + 2)} (hs : ∀ v, 0 < s ⬝ᵥ x v) {Z : Set V} {m : EV (D + 2)} (h : Fm x Z m) : Fm (nr s x) Z m := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [nrd]; exact mul_nonneg (inv_nonneg.2 (hs v).le) (h.nn v)
  · rw [nrd, mul_eq_zero, or_iff_right (inv_ne_zero (hs v).ne')]; exact h.z v

end flags

section wide

variable {D : ℕ} {J X : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- The point with the weights `w` in the scaled vectors. -/
noncomputable def pw {A : Type} [Fintype A] (s : EV (D + 2)) (g : A → EV (D + 2)) (w : A → ℝ) : EV (D + 2) := ∑ v, w v • nr s g v

/-- The value of a form at a weighted mean is the weighted mean of the values. Hand proof: linearity. -/
theorem pw_dot {A : Type} [Fintype A] (m s : EV (D + 2)) (g : A → EV (D + 2)) (w : A → ℝ) : m ⬝ᵥ pw s g w = ∑ v, w v * (m ⬝ᵥ nr s g v) := by
  unfold pw; rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]

/-- The frame `(c_j - q, u_1 - u_0, …, u_D - u_0)` with the points `u_i` given by weights. -/
noncomputable def wfr (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (q : EV (D + 2)) (w : ∀ j, Fin (D + 1) → V j → ℝ) (j : J) : Fin (D + 1) → EV (D + 2) :=
  Fin.cons (ctD l g j - q) fun i : Fin D => pw (sgD l) (g j) (w j i.succ) - pw (sgD l) (g j) (w j 0)

/-- A wide choice: forms, a point `q`, and points of the faces of a flag `f j` (numbered by the ranks) outside the smaller faces. -/
structure Wd (C : Set (X → ℝ)) (g : X → ∀ j, V j → EV (D + 2)) (f : ∀ j, ℕ → Set (V j)) (l : J → X → EV (D + 2)) (q : X → EV (D + 2)) (w : ∀ j, X → Fin (D + 1) → V j → ℝ) : Prop where
  cl : ∀ j, CV C (l j)
  P : ∀ x, PosMD (g x) fun j => l j x
  cq : CV C q
  q1 : ∀ x, sgD (fun j => l j x) ⬝ᵥ q x = 1
  qp : ∀ x j, 0 < l j x ⬝ᵥ q x
  cw : ∀ j i v, (fun x => w j x i v) ∈ C
  w0 : ∀ j x i v, 0 ≤ w j x i v
  ws : ∀ j x i, ∑ v, w j x i v = 1
  wz : ∀ j x (i : Fin (D + 1)) v, v ∉ f j (i.1 + 1) → w j x i v = 0
  wp : ∀ j x (i : Fin (D + 1)), ∃ v, v ∉ f j i.1 ∧ 0 < w j x i v

variable {C : Set (X → ℝ)} {g : X → ∀ j, V j → EV (D + 2)} {f : ∀ j, ℕ → Set (V j)} {l : J → X → EV (D + 2)} {q : X → EV (D + 2)} {w : ∀ j, X → Fin (D + 1) → V j → ℝ}

/-- The frames of a wide choice are good. A step, (4) of the first comment. -/
theorem Wd.gf (W : Wd C g f l q w) (J2 : 2 ≤ Fintype.card J) (F : ∀ x j, Fl (g x j) (D + 1) (f j)) (x : X) : Gf (dm := fun _ => D) (sgD fun j => l j x) (wfr (fun j => l j x) (g x) (q x) fun j => w j x) := by
  have P := W.P x
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨(W.wp j x 0).choose⟩
  have sp := sg_pos J2 P
  refine gf_of (q := q x) (fun j n => ?_) (fun j => ?_) (fun j => ctD (fun j => l j x) (g x) j) (fun j => rfl) (fun j => ⟨l j x, ct_l0 P j, W.qp x j, fun i => ?_⟩) fun i j ij h => ?_
  · refine Fin.cases ?_ (fun i => ?_) n
    · show _ ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, ct_sg J2 P ne, W.q1, sub_self]
    · show _ ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, pw_dot, pw_dot]; simp only [nr_sg J2 P, mul_one, W.ws, sub_self]
  · choose N hN using fun k => fm_ex ((F x j).vf k)
    have hN' := fun k => fm_nr (sp j) (hN k)
    have z : ∀ k (i : Fin (D + 1)), i.1 < k → N k ⬝ᵥ pw (sgD fun j => l j x) (g x j) (w j x i) = 0 := fun k i h => by
      rw [pw_dot]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ f j (i.1 + 1)
      · rw [((hN' k).z v).2 (flm (F x j) h hv), mul_zero]
      · rw [W.wz j x i v hv, zero_mul]
    have p : ∀ i : Fin (D + 1), 0 < N i.1 ⬝ᵥ pw (sgD fun j => l j x) (g x j) (w j x i) := fun i => by
      obtain ⟨v, v1, v2⟩ := W.wp j x i
      rw [pw_dot]
      exact Finset.sum_pos' (fun v _ => mul_nonneg (W.w0 _ _ _ _) ((hN' _).nn v)) ⟨v, Finset.mem_univ _, mul_pos v2 (lt_of_le_of_ne ((hN' _).nn v) fun e => v1 (((hN' _).z v).1 e.symm))⟩
    have lz : ∀ i, l j x ⬝ᵥ pw (sgD fun j => l j x) (g x j) (w j x i) = 0 := fun i => by
      rw [pw_dot]; exact Finset.sum_eq_zero fun v _ => by rw [nr_l0 P j v, mul_zero]
    refine PT4.Dw.tri_li _ (Fin.cons (l j x) fun i : Fin D => N (i.1 + 1)) (Fin.cons D fun i : Fin D => i.1) ?_ (fun a b => ?_) fun b => ?_
    · intro a b; refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · intro; rfl
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := b.2; omega
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := a.2; omega
      · simp only [Fin.cons_succ]; intro h; rw [Fin.ext h]
    · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · intro h; exact absurd h (lt_irrefl _)
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := b.2; omega
      · intro _; show l j x ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, lz, lz, sub_self]
      · simp only [Fin.cons_succ]; intro h
        show N (b.1 + 1) ⬝ᵥ (_ - _) = 0
        rw [dotProduct_sub, z _ a.succ (by show a.1 + 1 < b.1 + 1; omega), z _ 0 (by simp), sub_self]
    · refine Fin.cases ?_ (fun b => ?_) b
      · show l j x ⬝ᵥ (_ - _) ≠ 0; rw [dotProduct_sub, ct_l0 P, zero_sub]; exact (neg_neg_of_pos (W.qp x j)).ne
      · show N (b.1 + 1) ⬝ᵥ (_ - _) ≠ 0
        rw [dotProduct_sub, z _ 0 (by simp), sub_zero]; exact (p b.succ).ne'
  · by_cases e : j = i
    · subst e; exact (ct_l0 P j).ge
    · exact (ct_lp J2 P ne e).le
  · have h1 := ct_lp J2 P ne ij
    rw [← h, ct_l0 P i] at h1; exact lt_irrefl _ h1

/-- The entries of the frames are in the class. A step. -/
theorem Wd.cls (W : Wd C g f l q w) (hC : FunCls C) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV C fun x => g x j v) (j : J) (n : Fin (D + 1)) : CV C fun x => wfr (fun j => l j x) (g x) (q x) (fun j => w j x) j n := by
  have cs : CV C fun x => sgD fun j => l j x := CV.sum hC W.cl
  have cn : ∀ j v, CV C fun x => nr (sgD fun j => l j x) (g x j) v := fun j v => cv_smul hC (hC.inv _ (CV.dot hC cs (cg j v)) fun x => (sg_pos J2 (W.P x) j v).ne') (cg j v)
  have cc : ∀ j, CV C fun x => ctD (fun j => l j x) (g x) j := fun j => cv_smul hC (hC.con _ (isAlgebraic_natCast _).inv) (CV.sum hC (cn j))
  have cp : ∀ i, CV C fun x => pw (sgD fun j => l j x) (g x j) (w j x i) := fun i => CV.sum hC fun v => cv_smul hC (W.cw j i v) (cn j v)
  refine Fin.cases ?_ (fun i => ?_) n
  · exact cv_sub hC (cc j) W.cq
  · exact cv_sub hC (cp _) (cp _)

/-- The frame map of a wide choice exists, with values in `W_m` and entries in the class. -/
theorem Wd.ex (W : Wd C g f l q w) (hC : FunCls C) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV C fun x => g x j v) (F : ∀ x j, Fl (g x j) (D + 1) (f j)) (j0 : J) :
    ∃ A, FM (fun x => wfr (fun j => l j x) (g x) (q x) fun j => w j x) j0 A ∧ (∀ x, InW j0 fun j => A j x) ∧ ∀ j a b, (fun x => A j x a b) ∈ C :=
  coord hC j0 W.q1 (W.gf J2 F) (W.cls hC J2 cg)

end wide

section moves

variable {D : ℕ} {J S : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {G : Set (I × S → ℝ)} {g : S → ∀ j, V j → EV (D + 2)} {L : ∀ j, Set (Set (V j))} {j0 : J}

/-- A point of the segment between two positive numbers is positive. Hand proof: both terms are ≥ 0 and one is positive. -/
theorem cvx {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < (1 - t) * a + t * b := by
  rcases t0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_pos h hb; have := mul_nonneg (sub_nonneg.2 t1) ha.le; linarith

/-- Two forms of one facet are positive multiples of each other. A step. -/
theorem prop {g : ∀ j, V j → EV (D + 2)} (J2 : 2 ≤ Fintype.card J) (K : ∀ j, FacA D (L j) (g j)) {l l' : J → EV (D + 2)} (P : PosMD g l) (P' : PosMD g l') (j : J) : ∃ β : ℝ, 0 < β ∧ ∀ z, l' j ⬝ᵥ z = β * (l j ⬝ᵥ z) := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨u, -⟩ := crn_exD (K i)
  obtain ⟨v, hv⟩ := crn_exD (K j)
  have p := P.p j i hi.symm (u 0)
  obtain ⟨β, hb⟩ := form_mult (crn_li (K j) hv) (n := l' j) (m := l j) (ρ := g i (u 0)) (fun k => P'.z j _) (fun k => P.z j _) p.ne'
  refine ⟨β, ?_, hb⟩
  have h := P'.p j i hi.symm (u 0)
  rw [hb] at h; exact (pos_iff_pos_of_mul_pos h).2 p

variable {f f' : ∀ j, ℕ → Set (V j)} {l l' : J → S → EV (D + 2)} {q q' : S → EV (D + 2)} {w w' : ∀ j, S → Fin (D + 1) → V j → ℝ} {A B : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}

/-- Two choices with the same flags. A step, (5) of the first comment. -/
theorem same_flag (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV (bc G) fun y => g y j v) (K : ∀ y j, FacA D (L j) (g y j)) (F : ∀ y j, Fl (g y j) (D + 1) (f j))
    (W : Wd (bc G) g f l q w) (W' : Wd (bc G) g f l' q' w') (hA : FM (fun y => wfr (fun j => l j y) (g y) (q y) fun j => w j y) j0 A) (hB : FM (fun y => wfr (fun j => l' j y) (g y) (q' y) fun j => w' j y) j0 B) :
    HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G B := by
  have hC := hG.cls
  have ct : (fun z : I × S => 1 - (z.1 : ℝ)) ∈ G := cls_sub hC (cls_one hC) hG.tm
  have t0 : ∀ z : I × S, 0 ≤ (z.1 : ℝ) := fun z => z.1.2.1
  have t1 : ∀ z : I × S, (z.1 : ℝ) ≤ 1 := fun z => z.1.2.2
  let lt : J → I × S → EV (D + 2) := fun j z => (1 - (z.1 : ℝ)) • l j z.2 + (z.1 : ℝ) • l' j z.2
  let Qt : I × S → EV (D + 2) := fun z => (1 - (z.1 : ℝ)) • q z.2 + (z.1 : ℝ) • q' z.2
  let qt : I × S → EV (D + 2) := fun z => (sgD (fun j => lt j z) ⬝ᵥ Qt z)⁻¹ • Qt z
  let wt : ∀ j, I × S → Fin (D + 1) → V j → ℝ := fun j z i v => (1 - (z.1 : ℝ)) * w j z.2 i v + (z.1 : ℝ) * w' j z.2 i v
  have cl : ∀ j, CV G (lt j) := fun j => cv_add hC (cv_smul hC ct (W.cl j)) (cv_smul hC hG.tm (W'.cl j))
  have cQ : CV G Qt := cv_add hC (cv_smul hC ct W.cq) (cv_smul hC hG.tm W'.cq)
  have ld : ∀ j z u, lt j z ⬝ᵥ u = (1 - (z.1 : ℝ)) * (l j z.2 ⬝ᵥ u) + (z.1 : ℝ) * (l' j z.2 ⬝ᵥ u) := fun j z u => by simp only [lt, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have lp : ∀ z j, 0 < lt j z ⬝ᵥ Qt z := fun z j => by
    obtain ⟨β, b0, hb⟩ := prop J2 (K z.2) (W.P z.2) (W'.P z.2) j
    have a1 := W.qp z.2 j
    have a2 := W'.qp z.2 j
    have a3 : 0 < l' j z.2 ⬝ᵥ q z.2 := by rw [hb]; exact mul_pos b0 a1
    have a4 : 0 < l j z.2 ⬝ᵥ q' z.2 := by rw [hb] at a2; exact (pos_iff_pos_of_mul_pos a2).1 b0
    have e : ∀ u : EV (D + 2), u ⬝ᵥ Qt z = (1 - (z.1 : ℝ)) * (u ⬝ᵥ q z.2) + (z.1 : ℝ) * (u ⬝ᵥ q' z.2) := fun u => by simp only [Qt, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [ld, e, e]
    exact cvx (cvx a1 a4 (t0 z) (t1 z)) (cvx a3 a2 (t0 z) (t1 z)) (t0 z) (t1 z)
  have sp : ∀ z, 0 < sgD (fun j => lt j z) ⬝ᵥ Qt z := fun z => by
    rw [sgD_dot]; exact Finset.sum_pos (fun j _ => lp z j) ⟨j0, Finset.mem_univ _⟩
  have Wt : Wd G (fun z : I × S => g z.2) f lt qt wt := by
    refine ⟨cl, fun z => ⟨fun j v => ?_, fun i j ij v => ?_⟩, ?_, fun z => ?_, fun z j => ?_, fun j i v => ?_, fun j z i v => ?_, fun j z i => ?_, fun j z i v h => ?_, fun j z i => ?_⟩
    · show lt j z ⬝ᵥ _ = 0; rw [ld, (W.P z.2).z j v, (W'.P z.2).z j v]; ring
    · show 0 < lt i z ⬝ᵥ _; rw [ld]; exact cvx ((W.P z.2).p i j ij v) ((W'.P z.2).p i j ij v) (t0 z) (t1 z)
    · exact cv_smul hC (hC.inv _ (CV.dot hC (CV.sum hC cl) cQ) fun z => (sp z).ne') cQ
    · show _ ⬝ᵥ ((_)⁻¹ • Qt z) = 1; rw [dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ (sp z).ne'
    · show 0 < _ ⬝ᵥ ((_)⁻¹ • Qt z); rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (sp z)) (lp z j)
    · exact hC.add _ (hC.mul _ ct _ (W.cw j i v)) _ (hC.mul _ hG.tm _ (W'.cw j i v))
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 (t1 z)) (W.w0 _ _ _ _)) (mul_nonneg (t0 z) (W'.w0 _ _ _ _))
    · simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, W.ws, W'.ws]; ring
    · simp only [wt, W.wz j z.2 i v h, W'.wz j z.2 i v h]; ring
    · rcases (t1 z).eq_or_lt with h | h
      · obtain ⟨v, v1, v2⟩ := W'.wp j z.2 i
        exact ⟨v, v1, by simp only [wt, h]; linarith⟩
      · obtain ⟨v, v1, v2⟩ := W.wp j z.2 i
        exact ⟨v, v1, add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) v2) (mul_nonneg (t0 z) (W'.w0 _ _ _ _))⟩
  refine ends hG Wt.q1 (Wt.gf J2 fun z => F z.2) (Wt.cls hC J2 fun j v => cg j v) (fun y => ?_) (fun y => ?_) hA hB
  · have e1 : (fun j => lt j (0, y)) = fun j => l j y := funext fun j => by simp [lt]
    have e2 : qt (0, y) = q y := by simp only [qt]; rw [e1, show Qt (0, y) = q y by simp [Qt], W.q1, inv_one, one_smul]
    have e3 : (fun j => wt j (0, y)) = fun j => w j y := by funext j i v; simp [wt]
    show wfr (fun j => lt j (0, y)) (g y) (qt (0, y)) (fun j => wt j (0, y)) = _
    rw [e1, e2, e3]
  · have e1 : (fun j => lt j (1, y)) = fun j => l' j y := funext fun j => by simp [lt]
    have e2 : qt (1, y) = q' y := by simp only [qt]; rw [e1, show Qt (1, y) = q' y by simp [Qt], W'.q1, inv_one, one_smul]
    have e3 : (fun j => wt j (1, y)) = fun j => w' j y := by funext j i v; simp [wt]
    show wfr (fun j => lt j (1, y)) (g y) (qt (1, y)) (fun j => wt j (1, y)) = _
    rw [e1, e2, e3]

end moves

section tails

variable {D : ℕ} {S V : Type} [Fintype V] {G : Set (I × S → ℝ)}

/-- Lists of `D` independent vectors in `l = 0` and `sm = 0` that are joined by a homotopy of such lists. -/
def Tj (G : Set (I × S → ℝ)) (l sm : S → EV (D + 2)) (a b : S → Fin D → EV (D + 2)) : Prop :=
  ∃ H : I × S → Fin D → EV (D + 2), (∀ n, CV G fun z => H z n) ∧ (∀ z, LinearIndependent ℝ (H z) ∧ ∀ n, l z.2 ⬝ᵥ H z n = 0 ∧ sm z.2 ⬝ᵥ H z n = 0) ∧ (∀ y, H (0, y) = a y) ∧ ∀ y, H (1, y) = b y

/-- The relation "joined by a homotopy of independent lists" is transitive. Hand proof: run the first homotopy in the first half of the time and the second one in the second half. -/
theorem Tj.trans {l sm : S → EV (D + 2)} {a b c : S → Fin D → EV (D + 2)} (hG : KCls G) (h : Tj G l sm a b) (h' : Tj G l sm b c) : Tj G l sm a c := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨H', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun z n => H (ph0 z.1, z.2) n + (H' (ph1 z.1, z.2) n - H' (0, z.2) n), fun n => ?_, fun z => ?_, fun y => ?_, fun y => ?_⟩
  · exact cv_add hG.cls (fun i => hG.r0 _ (h1 n i)) (cv_sub hG.cls (fun i => hG.r1 _ (h1' n i)) fun i => hG.a0 _ (h1' n i))
  · rcases ph_or z.1 with q | q
    · have e : (fun n => H (ph0 z.1, z.2) n + (H' (ph1 z.1, z.2) n - H' (0, z.2) n)) = H (ph0 z.1, z.2) := by funext n; rw [q, sub_self, add_zero]
      have h := h2 (ph0 z.1, z.2); rw [← e] at h; exact h
    · have e : (fun n => H (ph0 z.1, z.2) n + (H' (ph1 z.1, z.2) n - H' (0, z.2) n)) = H' (ph1 z.1, z.2) := by funext n; rw [q, h4, h3']; abel
      have h := h2' (ph1 z.1, z.2); rw [← e] at h; exact h
  · funext n; simp only [ph0_0, ph1_0, sub_self, add_zero, h3]
  · funext n; simp only [ph0_1, ph1_1, h4, h4', h3']; abel

/-- A sign for each vector. -/
def Sg (κ : Fin D → ℝ) : Prop := ∀ k, κ k = 1 ∨ κ k = -1

/-- A sign is not 0. Hand proof: it is 1 or -1. -/
theorem Sg.ne {κ : Fin D → ℝ} (h : Sg κ) (k : Fin D) : κ k ≠ 0 := by rcases h k with q | q <;> rw [q] <;> norm_num

/-- Constant signs may be put on both ends of such a homotopy. Hand proof: put them on the whole homotopy; independence does not change under factors that are not 0. -/
theorem Tj.sg {l sm : S → EV (D + 2)} {a b : S → Fin D → EV (D + 2)} (hG : KCls G) {κ : Fin D → ℝ} (s : Sg κ) (h : Tj G l sm a b) : Tj G l sm (fun y k => κ k • a y k) fun y k => κ k • b y k := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  refine ⟨fun z k => κ k • H z k, fun n => ?_, fun z => ⟨?_, fun n => ?_⟩, fun y => by simp only [h3], fun y => by simp only [h4]⟩
  · refine cv_smul hG.cls (hG.cls.con _ ?_) (h1 n)
    rcases s n with q | q <;> rw [q]
    exacts [isAlgebraic_one, isAlgebraic_one.neg]
  · exact (h2 z).1.units_smul fun k => Units.mk0 _ (s.ne k)
  · constructor
    · rw [dotProduct_smul, ((h2 z).2 n).1, smul_zero]
    · rw [dotProduct_smul, ((h2 z).2 n).2, smul_zero]

/-- The vectors `x_l - x_0` of the means of the faces of a flag. -/
noncomputable def tl (s : EV (D + 2)) (g : V → EV (D + 2)) (f : ℕ → Set V) : Fin D → EV (D + 2) := fun k => avg (nr s g) (f (k.1 + 1 + 1)) - avg (nr s g) (f 1)

variable {g : S → V → EV (D + 2)} {l sm q : S → EV (D + 2)} {f f' : ℕ → Set V}

/-- Two neighbour flags of one facet. A step, (6) of the first comment. -/
theorem tj_adj (hD : 3 ≤ D) (hG : KCls G) (cg : ∀ v, CV (bc G) fun y => g y v) (cs : CV (bc G) sm) (sp : ∀ y v, 0 < sm y ⬝ᵥ g y v) (l0 : ∀ y v, l y ⬝ᵥ g y v = 0) (lq : ∀ y, 0 < l y ⬝ᵥ q y)
    (h0 : ∀ y, Vf (g y) ∅) (h5 : ∀ y, rk (g y) Set.univ = D + 1) {k : ℕ} (A : ∀ y, Adj (g y) (D + 1) k f f') : ∃ κ : Fin D → ℝ, Sg κ ∧ Tj G l sm (fun y => tl (sm y) (g y) f) fun y n => κ n • tl (sm y) (g y) f' n := by
  have hB := hG.toHCls.bc
  let κ : Fin D → ℝ := flp (k - 1) fun _ => 1
  have hκ : Sg κ := fun n => by simp only [κ, flp]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  have ca : ∀ Z : Set V, CV (bc G) fun y => avg (nr (sm y) (g y)) Z := avg_cls hB fun v => cv_smul hB (hB.inv _ (CV.dot hB cs (cg v)) fun y => (sp y v).ne') (cg v)
  refine ⟨κ, hκ, fun z n => (1 - (z.1 : ℝ)) • tl (sm z.2) (g z.2) f n + (z.1 : ℝ) • κ n • tl (sm z.2) (g z.2) f' n, fun n => ?_, fun z => ⟨?_, fun n => ?_⟩, fun y => by funext n; simp, fun y => by funext n; simp⟩
  · have a1 : CV G fun z : I × S => tl (sm z.2) (g z.2) f n := cv_sub hG.cls (fun i => ca _ i) fun i => ca _ i
    have a2 : CV G fun z : I × S => tl (sm z.2) (g z.2) f' n := cv_sub hG.cls (fun i => ca _ i) fun i => ca _ i
    refine cv_add hG.cls (cv_smul hG.cls (cls_sub hG.cls (cls_one hG.cls) hG.tm) a1) (cv_smul hG.cls hG.tm (cv_smul hG.cls (hG.cls.con _ ?_) a2))
    rcases hκ n with q | q <;> rw [q]
    exacts [isAlgebraic_one, isAlgebraic_one.neg]
  · obtain ⟨t, y⟩ := z
    have h5 := h5 y
    obtain ⟨j0, jn⟩ := (A y).pos (h0 y) h5
    obtain ⟨F, F', ag, ne⟩ := A y
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    choose N hN0 using fun k => fm_ex (F.vf k)
    have hN := fun k => fm_nr (sp y) (hN0 k)
    obtain ⟨n', hn0⟩ := fm_ex (F'.vf (i + 1))
    have hn' := fm_nr (sp y) hn0
    let x := nr (sm y) (g y)
    have lx : ∀ v, l y ⬝ᵥ x v = 0 := fun v => by show _ ⬝ᵥ nr _ _ v = 0; rw [nrd, l0, mul_zero]
    have la : ∀ Z, l y ⬝ᵥ avg x Z = 0 := fun Z => avg_z fun v _ => lx v
    let a : ℕ → EV (D + 2) := fun c => if c ≤ D then avg x (f (c + 1)) else q y
    let a' : ℕ → EV (D + 2) := fun c => if c ≤ D then avg x (f' (c + 1)) else q y
    have ae : ∀ c ≤ D, a c = avg x (f (c + 1)) := fun c h => ite_eq_left h
    have ae' : ∀ c ≤ D, a' c = avg x (f' (c + 1)) := fun c h => ite_eq_left h
    have ns : ¬ f (i + 1) ⊆ f' (i + 1) := fun q => ne (PT4.Mk.eq_of_rk (F.vf _) q (by rw [F.rk_eq h5 (by omega), F'.rk_eq h5 (by omega)])).symm
    have ns' : ¬ f' (i + 1) ⊆ f (i + 1) := fun q => ne (PT4.Mk.eq_of_rk (F'.vf _) q (by rw [F.rk_eq h5 (by omega), F'.rk_eq h5 (by omega)]))
    have p1 : 0 < N (i + 1) ⬝ᵥ a (i + 1) := by rw [ae _ (by omega)]; exact (hN _).avp (fnot h5 F (by omega) (by omega))
    have p2 : 0 < n' ⬝ᵥ a (i + 1) := by rw [ae _ (by omega)]; exact hn'.avp (by rw [← ag (i + 1 + 1) (by omega)]; exact fnot h5 F' (by omega) (by omega))
    let m : EV (D + 2) := (n' ⬝ᵥ a (i + 1))⁻¹ • n' - (N (i + 1) ⬝ᵥ a (i + 1))⁻¹ • N (i + 1)
    have md : ∀ z, m ⬝ᵥ z = (n' ⬝ᵥ a (i + 1))⁻¹ * (n' ⬝ᵥ z) - (N (i + 1) ⬝ᵥ a (i + 1))⁻¹ * (N (i + 1) ⬝ᵥ z) := fun z => by
      simp only [m, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    -- the forms of the faces, made positive at the point q
    let n0 : ℕ → EV (D + 2) := fun k => if k ≤ D then N k else 0
    let N' : ℕ → EV (D + 2) := fun k => n0 k + ((|n0 k ⬝ᵥ q y| + 1) / (l y ⬝ᵥ q y)) • l y
    have Nd : ∀ k z, N' k ⬝ᵥ z = n0 k ⬝ᵥ z + (|n0 k ⬝ᵥ q y| + 1) / (l y ⬝ᵥ q y) * (l y ⬝ᵥ z) := fun k z => by simp only [N', add_dotProduct, smul_dotProduct, smul_eq_mul]
    have n0a : ∀ k Z, k ≤ D → n0 k ⬝ᵥ avg x Z = N k ⬝ᵥ avg x Z := fun k Z h => by simp only [n0, h, ite_true]
    have key := step_alg hD (a := a) (a' := a') (i := i) (by omega) (fun c hc => ?_) (m := m) (fun c hc => ?_) ?_ ?_ ?_ (N := N') (fun k hk hk' => ⟨fun c hc => ⟨?_, ?_⟩, fun c hc hc' => ?_⟩) (κ := fun _ => 1) (fun _ => one_ne_zero) 0 t.2.1 t.2.2
    · have key' := key.comp Fin.succ (Fin.succ_injective _)
      convert key' using 1
      funext n
      have h2 := n.2
      show _ = (1 - (t : ℝ)) • ((1 : ℝ) • (a (n.1 + 1) - a 0)) + (t : ℝ) • (flp i (fun _ => 1) n • (a' (n.1 + 1) - a' 0))
      rw [ae _ (by omega), ae _ (by omega), ae' _ (by omega), ae' _ (by omega), one_smul]
      rfl
    · by_cases h : c ≤ D
      · rw [ae c h, ae' c h, ag (c + 1) (by omega)]
      · simp only [a, a', h, ite_false]
    · rw [md, ae c (by omega), show n' ⬝ᵥ avg x (f (c + 1)) = 0 from hn'.av0 (by rw [← ag (c + 1) (by omega)]; exact flm F' (by omega)), show N (i + 1) ⬝ᵥ avg x (f (c + 1)) = 0 from (hN _).av0 (flm F (by omega))]; ring
    · rw [md, inv_mul_cancel₀ p1.ne', inv_mul_cancel₀ p2.ne', sub_self]
    · rw [md, ae i (by omega), show N (i + 1) ⬝ᵥ avg x (f (i + 1)) = 0 from (hN _).av0 subset_rfl, mul_zero, sub_zero]
      exact mul_pos (inv_pos.2 p2) (hn'.avp ns)
    · rw [md, ae' i (by omega), show n' ⬝ᵥ avg x (f' (i + 1)) = 0 from hn'.av0 subset_rfl, mul_zero, zero_sub]
      exact neg_neg_of_pos (mul_pos (inv_pos.2 p1) ((hN _).avp ns'))
    · rw [ae c (by omega), Nd, la, mul_zero, add_zero]
      by_cases h : k ≤ D
      · rw [n0a k _ h]; exact (hN _).av0 (flm F (by omega))
      · simp only [n0, h, ite_false, zero_dotProduct]
    · rw [ae' c (by omega), Nd, la, mul_zero, add_zero]
      by_cases h : k ≤ D
      · rw [n0a k _ h]; exact (hN _).av0 (by rw [← ag k hk']; exact flm F' (by omega))
      · simp only [n0, h, ite_false, zero_dotProduct]
    · by_cases h : c ≤ D
      · rw [ae c h, Nd, la, mul_zero, add_zero, n0a k _ (by omega)]; exact (hN _).avp (fnot h5 F (by omega) (by omega))
      · have : a c = q y := ite_eq_right h
        rw [this, Nd, div_mul_cancel₀ _ (lq y).ne']; have := neg_abs_le (n0 k ⬝ᵥ q y); linarith
  · have ne1 : ∀ {h : ℕ → Set V}, Fl (g z.2) (D + 1) h → ∀ i, i < D + 1 → (h (i + 1)).Nonempty := fun F i hi => by
      obtain ⟨v, hv, -⟩ := Set.not_subset.1 (fnot (h5 z.2) F (Nat.lt_succ_self i) hi)
      exact ⟨v, hv⟩
    have s1 : ∀ v, sm z.2 ⬝ᵥ nr (sm z.2) (g z.2) v = 1 := fun v => by rw [nrd]; exact inv_mul_cancel₀ (sp z.2 v).ne'
    have l1 : ∀ Z, l z.2 ⬝ᵥ avg (nr (sm z.2) (g z.2)) Z = 0 := fun Z => avg_z fun v _ => by rw [nrd, l0, mul_zero]
    have h2 := n.2
    have F := (A z.2).1
    have F' := (A z.2).2.1
    constructor
    · simp only [tl, dotProduct_add, dotProduct_smul, dotProduct_sub, l1, sub_self, smul_zero, add_zero]
    · simp only [tl, dotProduct_add, dotProduct_smul, dotProduct_sub, avg_one s1 (ne1 F (n.1 + 1) (by omega)), avg_one s1 (ne1 F' (n.1 + 1) (by omega)), avg_one s1 (ne1 F 0 (by omega)), avg_one s1 (ne1 F' 0 (by omega)), sub_self, smul_zero, add_zero]

/-- Any two flags of one facet, up to constant signs. A step, (7) of the first comment. -/
theorem tj_conn (hD : 3 ≤ D) (hG : KCls G) (cg : ∀ v, CV (bc G) fun y => g y v) (cs : CV (bc G) sm) (sp : ∀ y v, 0 < sm y ⬝ᵥ g y v) (l0 : ∀ y v, l y ⬝ᵥ g y v = 0) (lq : ∀ y, 0 < l y ⬝ᵥ q y)
    (h0 : ∀ y, Vf (g y) ∅) (h5 : ∀ y, rk (g y) Set.univ = D + 1) (y0 : S) (tr : ∀ y f, Fl (g y0) (D + 1) f → Fl (g y) (D + 1) f) (F : Fl (g y0) (D + 1) f) (F' : Fl (g y0) (D + 1) f') (li : ∀ y, LinearIndependent ℝ (tl (sm y) (g y) f)) :
    ∃ κ : Fin D → ℝ, Sg κ ∧ Tj G l sm (fun y => tl (sm y) (g y) f) fun y n => κ n • tl (sm y) (g y) f' n := by
  have hB := hG.toHCls.bc
  have ca : ∀ Z : Set V, CV (bc G) fun y => avg (nr (sm y) (g y)) Z := avg_cls hB fun v => cv_smul hB (hB.inv _ (CV.dot hB cs (cg v)) fun y => (sp y v).ne') (cg v)
  refine PT4.Au.flag_conn (h0 y0) (h5 y0) (fun h => ∃ κ : Fin D → ℝ, Sg κ ∧ Tj G l sm (fun y => tl (sm y) (g y) f) fun y n => κ n • tl (sm y) (g y) h n) (D + 1) le_rfl (fun k a b _ A h => ?_) f f' F F' (fun i hi => by rw [F'.2 i hi, F.2 i hi]) ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  · obtain ⟨κ, s, t⟩ := h
    obtain ⟨κ', s', t'⟩ := tj_adj hD hG cg cs sp l0 lq h0 h5 fun y => ⟨tr y _ A.1, tr y _ A.2.1, A.2.2⟩
    refine ⟨fun n => κ n * κ' n, fun n => ?_, ?_⟩
    · rcases s n with q | q <;> rcases s' n with q' | q' <;> simp [q, q']
    · have := t.trans hG (t'.sg hG s)
      simpa only [smul_smul] using this
  · refine ⟨fun z => tl (sm z.2) (g z.2) f, fun n => cv_sub hG.cls (fun i => ca _ i) fun i => ca _ i, fun z => ⟨li z.2, fun n => ?_⟩, fun y => rfl, fun y => by funext n; exact (one_smul _ _).symm⟩
    have ne1 : ∀ i, i < D + 1 → (f (i + 1)).Nonempty := fun i hi => by
      obtain ⟨v, hv, -⟩ := Set.not_subset.1 (fnot (h5 y0) F (Nat.lt_succ_self i) hi)
      exact ⟨v, hv⟩
    have s1 : ∀ v, sm z.2 ⬝ᵥ nr (sm z.2) (g z.2) v = 1 := fun v => by rw [nrd]; exact inv_mul_cancel₀ (sp z.2 v).ne'
    have l1 : ∀ Z, l z.2 ⬝ᵥ avg (nr (sm z.2) (g z.2)) Z = 0 := fun Z => avg_z fun v _ => by rw [nrd, l0, mul_zero]
    have h2 := n.2
    constructor
    · simp only [tl, dotProduct_sub, l1, sub_self]
    · simp only [tl, dotProduct_sub, avg_one s1 (ne1 (n.1 + 1) (by omega)), avg_one s1 (ne1 0 (by omega)), sub_self]

end tails

section final

variable {D : ℕ} {J S : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {j0 : J}

open Classical in
/-- The weights of the mean of the face with the number `i`. -/
noncomputable def mw {A : Type} (f : ℕ → Set A) (i : Fin (D + 1)) (v : A) : ℝ := if v ∈ f (i.1 + 1) then ((f (i.1 + 1)).ncard : ℝ)⁻¹ else 0

/-- The weighted mean with equal weights is the mean of the generators of the face. Hand proof: compare the sums term by term. -/
theorem pw_mw {A : Type} [Fintype A] (s : EV (D + 2)) (g : A → EV (D + 2)) (f : ℕ → Set A) (i : Fin (D + 1)) : pw s g (mw f i) = avg (nr s g) (f (i.1 + 1)) := by
  classical
  unfold pw avg mw
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

/-- The means of the faces of a flag are a wide choice of points. Hand proof: the weights 1/n are ≥ 0, have the sum 1, are 0 outside the face, and are positive at a generator that is not in the previous face. -/
theorem Wd.mean {X : Type} {C : Set (X → ℝ)} (hC : FunCls C) {g : X → ∀ j, V j → EV (D + 2)} {f f' : ∀ j, ℕ → Set (V j)} {l : J → X → EV (D + 2)} {q : X → EV (D + 2)} {w : ∀ j, X → Fin (D + 1) → V j → ℝ} (W : Wd C g f l q w)
    (sub : ∀ j (i : Fin (D + 1)), ¬ f' j (i.1 + 1) ⊆ f' j i.1) : Wd C g f' l q fun j _ => mw (f' j) := by
  classical
  have pos : ∀ j (i : Fin (D + 1)), 0 < (f' j (i.1 + 1)).ncard := fun j i => (Set.ncard_pos (Set.toFinite _)).2 (by obtain ⟨v, h, -⟩ := Set.not_subset.1 (sub j i); exact ⟨v, h⟩)
  refine ⟨W.cl, W.P, W.cq, W.q1, W.qp, fun j i v => hC.con _ ?_, fun j x i v => ?_, fun j x i => ?_, fun j x i v h => ite_eq_right h, fun j x i => ?_⟩
  · unfold mw; split_ifs; exacts [(isAlgebraic_natCast _).inv, isAlgebraic_zero]
  · unfold mw; split_ifs; exacts [by positivity, le_rfl]
  · unfold mw
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter fun v => v ∈ f' j (i.1 + 1)).card = (f' j (i.1 + 1)).ncard by rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp]
    exact mul_inv_cancel₀ (by exact_mod_cast (pos j i).ne')
  · obtain ⟨v, h1, h2⟩ := Set.not_subset.1 (sub j i)
    refine ⟨v, h2, ?_⟩
    have := pos j i
    unfold mw; rw [if_pos h1]; positivity

variable {G : Set (I × S → ℝ)} {g : S → ∀ j, V j → EV (D + 2)} {f f' : ∀ j, ℕ → Set (V j)} {l l' : J → S → EV (D + 2)} {q q' : S → EV (D + 2)} {w w' : ∀ j, S → Fin (D + 1) → V j → ℝ} {A B : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}

/-- The generators of a facet span a space of dimension d. Hand proof: this is a part of the definition of a facet list. -/
theorem rk_fac (K : ∀ y j, FacA D (L j) (g y j)) (y : S) (j : J) : rk (g y j) Set.univ = D + 1 := by unfold rk; rw [Set.image_univ]; exact (K y j).rk

/-- The vertex sets of faces of a facet are the sets of its list. Hand proof: both are the zero sets of forms that are ≥ 0 on the generators. -/
theorem vf_L (K : ∀ y j, FacA D (L j) (g y j)) (y : S) (j : J) (Z : Set (V j)) : Vf (g y j) Z ↔ Z ∈ L j :=
  ⟨fun h => ((K y j).ls Z).1 (PT4.Coo.vf_dot' h), fun h => by obtain ⟨n, a, b⟩ := ((K y j).ls Z).2 h; exact PT4.Coo.vf_of_dot a b⟩

/-- A complete flag for one parameter is a complete flag for each parameter. Hand proof: the list of faces does not depend on the parameter, and neither do the ranks along a complete flag. -/
theorem fl_all (K : ∀ y j, FacA D (L j) (g y j)) {y0 : S} {j : J} {h : ℕ → Set (V j)} (F : Fl (g y0 j) (D + 1) h) (y : S) : Fl (g y j) (D + 1) h :=
  chn (rk_fac K y j) (fun i hi => ⟨(vf_L K y j _).2 ((vf_L K y0 j _).1 (F.1 i hi).1), (F.1 i hi).2.1⟩) F.2

/-- Two lists of flags, with the means of the faces. A step, (7) of the first comment. -/
theorem flag_change [Nonempty S] (hD : 3 ≤ D) (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV (bc G) fun y => g y j v) (K : ∀ y j, FacA D (L j) (g y j)) (F : ∀ y j, Fl (g y j) (D + 1) (f j)) (F' : ∀ y j, Fl (g y j) (D + 1) (f' j))
    (W : Wd (bc G) g f l q fun j _ => mw (f j)) (_ : Wd (bc G) g f' l q fun j _ => mw (f' j)) (hA : FM (fun y => wfr (fun j => l j y) (g y) (q y) fun j => mw (f j)) j0 A) (hB : FM (fun y => wfr (fun j => l j y) (g y) (q y) fun j => mw (f' j)) j0 B) :
    HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G B := by
  have hBc := hG.toHCls.bc
  let y0 : S := Classical.arbitrary S
  let sm : S → EV (D + 2) := fun y => sgD fun j => l j y
  have cs : CV (bc G) sm := CV.sum hBc W.cl
  have wm : ∀ (h : ∀ j, ℕ → Set (V j)) y j, wfr (fun j => l j y) (g y) (q y) (fun j => mw (h j)) j = Fin.cons (ctD (fun j => l j y) (g y) j - q y) (tl (sm y) (g y j) (h j)) := fun h y j => by
    unfold wfr; congr 1; funext i; rw [pw_mw, pw_mw]; rfl
  have gA := W.gf J2 F
  have h0 : ∀ y j, Vf (g y j) ∅ := fun y j => by obtain ⟨n, a, b⟩ := (K y j).pt; exact PT4.Coo.vf_of_dot a b
  have T := fun j => tj_conn (g := fun y => g y j) (l := l j) (sm := sm) (q := q) (f := f j) (f' := f' j) hD hG (cg j) cs (fun y => sg_pos J2 (W.P y) j) (fun y => (W.P y).z j) (fun y => W.qp y j) (fun y => h0 y j) (fun y => rk_fac K y j) y0 (fun y h F => fl_all K F y) (F y0 j) (F' y0 j) fun y => by
    have := (gA y).2.1 j
    rw [wm] at this
    exact this.comp Fin.succ (Fin.succ_injective _)
  choose κ s H h1 h2 h3 h4 using T
  let κ' : J → Fin (D + 1) → ℝ := fun j => Fin.cons 1 (κ j)
  have k1 : ∀ j a, κ' j a = 1 ∨ κ' j a = -1 := fun j a => by refine Fin.cases (Or.inl rfl) (fun a => s j a) a
  have kk : ∀ j a, κ' j a * κ' j a = 1 := fun j a => by rcases k1 j a with e | e <;> rw [e] <;> norm_num
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨(W.wp j y0 0).choose⟩
  let M : I × S → J → Fin (D + 1) → EV (D + 2) := fun z j => Fin.cons (ctD (fun j => l j z.2) (g z.2) j - q z.2) (H j z)
  have gM : ∀ z, Gf (dm := fun _ => D) (sm z.2) (M z) := fun z => by
    refine ⟨fun j n => ?_, fun j => ?_, (gA z.2).2.2⟩
    · refine Fin.cases ((gA z.2).1 j 0) (fun n => ((h2 j z).2 n).2) n
    · refine linearIndependent_finCons.2 ⟨(h2 j z).1, fun e => ?_⟩
      have sb : Submodule.span ℝ (Set.range (H j z)) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (l j z.2)) := by
        rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact ((h2 j z).2 n).1
      have e' : l j z.2 ⬝ᵥ (ctD (fun j => l j z.2) (g z.2) j - q z.2) = 0 := sb e
      rw [dotProduct_sub, ct_l0 (W.P z.2) j, zero_sub] at e'
      have := W.qp z.2 j; linarith
  have cM : ∀ j n, CV G fun z => M z j n := fun j n => by
    refine Fin.cases (fun i => W.cls hBc J2 cg j 0 i) (fun n => h1 j n) n
  have hB' : FM (fun y j n => κ' j n • wfr (fun j => l j y) (g y) (q y) (fun j => mw (f' j)) j n) j0 fun j y => Matrix.of fun a b => κ' j0 a * κ' j b * B j y a b := fun y j n => by
    show κ' j n • wfr (fun j => l j y) (g y) (q y) (fun j => mw (f' j)) j n = ∑ i, (κ' j0 i * κ' j n * B j y i n) • κ' j0 i • wfr (fun j => l j y) (g y) (q y) (fun j => mw (f' j)) j0 i
    have hb : wfr (fun j => l j y) (g y) (q y) (fun j => mw (f' j)) j n = ∑ i, B j y i n • wfr (fun j => l j y) (g y) (q y) (fun j => mw (f' j)) j0 i := hB y j n
    rw [hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul]; congr 1; linear_combination (-(κ' j n * B j y i n)) * kk j0 i
  have step := ends (j0 := j0) hG (s := fun z => sm z.2) (ρ := fun z => q z.2) (M := M) (fun z => W.q1 z.2) gM cM (fun y => by
      funext j; show (Fin.cons _ (H j (0, y)) : Fin (D + 1) → EV (D + 2)) = _; rw [h3, wm]) (fun y => by
      funext j n
      show (Fin.cons _ (H j (1, y)) : Fin (D + 1) → EV (D + 2)) n = _
      rw [h4, wm]
      refine Fin.cases ?_ (fun n => ?_) n
      · show _ = (1 : ℝ) • _; rw [one_smul]; rfl
      · rfl) hA hB'
  refine step.trans ⟨fun N => ?_, null_sign hG k1 fun j => rfl⟩
  have := null_sign hG k1 (fun j => rfl) N
  convert this using 1
  funext j y; ext a b
  show _ = κ' j0 a * κ' j b * (κ' j0 a * κ' j b * B j y a b)
  linear_combination (-(κ' j b * κ' j b * B j y a b)) * kk j0 a - B j y a b * kk j b

/-- **The choices do not matter**, for a class of functions. (8) of the first comment. -/
theorem wide_indep [Nonempty S] (hD : 3 ≤ D) (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV (bc G) fun y => g y j v) (K : ∀ y j, FacA D (L j) (g y j)) (F : ∀ y j, Fl (g y j) (D + 1) (f j)) (F' : ∀ y j, Fl (g y j) (D + 1) (f' j))
    (W : Wd (bc G) g f l q w) (W' : Wd (bc G) g f' l' q' w') (hA : FM (fun y => wfr (fun j => l j y) (g y) (q y) fun j => w j y) j0 A) (hB : FM (fun y => wfr (fun j => l' j y) (g y) (q' y) fun j => w' j y) j0 B) :
    HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G B := by
  have hBc := hG.toHCls.bc
  let y0 : S := Classical.arbitrary S
  have sb : ∀ {h : ∀ j, ℕ → Set (V j)}, (∀ y j, Fl (g y j) (D + 1) (h j)) → ∀ j (i : Fin (D + 1)), ¬ h j (i.1 + 1) ⊆ h j i.1 := fun F j i => fnot (rk_fac K y0 j) (F y0 j) (Nat.lt_succ_self _) i.2
  have W1 := W.mean hBc (sb F)
  have W2 := W.mean hBc (sb F')
  obtain ⟨A1, a1, -⟩ := W1.ex hBc J2 cg F j0
  obtain ⟨A2, a2, -⟩ := W2.ex hBc J2 cg F' j0
  exact (same_flag hG J2 cg K F W W1 hA a1).trans ((flag_change hD hG J2 cg K F F' W1 W2 a1 a2).trans (same_flag hG J2 cg K F' W2 W' a2 hB))

end final

end MarkedFacets.Marked.StepTwelve
