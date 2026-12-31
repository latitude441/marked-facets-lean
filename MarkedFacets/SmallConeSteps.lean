/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FreeSystem
public import Library.MarkedFacesEveryDim.ComplementVectors
public import Library.MarkedFacesEveryDim.FlagAndSlab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Steps 12.m and 12.n. Small cones: the printed cone `D_η(z)`, "admits", and the two steps on small cones

The subsection "Over the whole space" of the paper, for the base `R^s` (`s` a finite type) and `V = R^n`, `n ≥ 3`
(the paper has `V = R^d`, `d ≥ 4`). "Tame" is `Cu s`: continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `exists_rot`: there is a tame `Q : R^s → SO(n)` with `Q e_1 = z/|z|`
* `Dcone`: the cone `D_η(z)`; `dcone_sum`, `dcone_oneT`, `dcone_ins`: the sum of its generators, a body cone, `z` is an inner point
* `Admits`: the system admits `z`; `admits_smaller`, `admits_iff`: each smaller `η`; the choice of `Q` has no influence
* `moving_a_small_cone`: the step "moving a small cone"
* `small_cones_everywhere`: the step "small cones everywhere"

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `exists_rot`, `dcone_oneT`, `dcone_ins` SAME; `dcone_sum`, `admits_iff` STRONGER. `moving_a_small_cone`, `small_cones_everywhere` and `admits_smaller` have the hypothesis `3 ≤ n` for the dimension `n` of `V`.
The reader called them WEAKER for `n ≤ 2` only, and SAME if the section assumes `d ≥ 3`. The section begins with "In this section d ≥ 4 is arbitrary", so they are SAME.
-/

open Finset Module Matrix unitInterval PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace MarkedFacets.SmallConeSteps

open PT4 PT4.Cb PT4.Cbf PT4.Dg PT4.De

/-! ## Rotations -/

section refl

variable {n : ℕ}

/-- the reflection at the hyperplane orthogonal to x -/
noncomputable def hh (x : EV n) : Matrix (Fin n) (Fin n) ℝ := 1 - (2 * (x ⬝ᵥ x)⁻¹) • vecMulVec x x

theorem hh_mv (x y : EV n) : hh x *ᵥ y = y - (2 * (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ y)) • x := by
  have : vecMulVec x x *ᵥ y = (x ⬝ᵥ y) • x := by
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hh, sub_mulVec, one_mulVec, smul_mulVec, this, smul_smul]

theorem hh_tr (x : EV n) : (hh x)ᵀ = hh x := by
  ext i j
  simp only [hh, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.one_apply, eq_comm (a := i) (b := j), mul_comm (x i) (x j)]

theorem hh_sq {x : EV n} (h : x ⬝ᵥ x ≠ 0) : hh x * hh x = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, one_mulVec]
  generalize (Pi.single i 1 : EV n) = y
  have e : x ⬝ᵥ hh x *ᵥ y = -(x ⬝ᵥ y) := by
    rw [hh_mv, dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
  rw [hh_mv x (hh x *ᵥ y), e, hh_mv]
  module

theorem hh_det {x : EV n} (h : x ⬝ᵥ x ≠ 0) : (hh x).det = -1 := by
  have : hh x = 1 + replicateCol Unit (-(2 * (x ⬝ᵥ x)⁻¹) • x) * replicateRow Unit x := by
    rw [← vecMulVec_eq, smul_vecMulVec, neg_smul, ← sub_eq_add_neg, hh]
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp; ring

/-- the rotation that takes w to w' (the least one, if w and w' are independent unit vectors) -/
noncomputable def lr (w w' : EV n) : Matrix (Fin n) (Fin n) ℝ := hh (w + w') * hh w

theorem lr_mem {w w' : EV n} (h : w ⬝ᵥ w ≠ 0) (h' : (w + w') ⬝ᵥ (w + w') ≠ 0) : lr w w' ∈ specialOrthogonalGroup (Fin n) ℝ := by
  have o : ∀ {x : EV n}, x ⬝ᵥ x ≠ 0 → hh x ∈ orthogonalGroup (Fin n) ℝ := fun {x} hx => by
    rw [mem_orthogonalGroup_iff]; show hh x * (hh x)ᵀ = 1; rw [hh_tr, hh_sq hx]
  rw [mem_specialOrthogonalGroup_iff]
  exact ⟨mul_mem (o h') (o h), by rw [lr, det_mul, hh_det h, hh_det h']; norm_num⟩

theorem lr_mv {w w' : EV n} (h : w ⬝ᵥ w = 1) (h' : w' ⬝ᵥ w' = 1) (h1 : 1 + w ⬝ᵥ w' ≠ 0) : lr w w' *ᵥ w = w' := by
  have a : hh w *ᵥ w = -w := by rw [hh_mv, h]; module
  have b : (w + w') ⬝ᵥ (w + w') = 2 * (1 + w ⬝ᵥ w') := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h, h', dotProduct_comm w' w]; ring
  have c : (w + w') ⬝ᵥ (-w) = -(1 + w ⬝ᵥ w') := by rw [dotProduct_neg, add_dotProduct, h, dotProduct_comm w' w]
  rw [lr, ← mulVec_mulVec, a, hh_mv, b, c]
  have : 2 * (2 * (1 + w ⬝ᵥ w'))⁻¹ * -(1 + w ⬝ᵥ w') = -1 := by field_simp
  rw [this]; module

end refl

section rot

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} [NeZero n]

/-- Q is a map to SO(n) with entries in the class F, and Q e_1 = w. (The first coordinate has the name 0 in Lean.) -/
structure Rot (F : Set (S → ℝ)) (w : S → EV n) (Q : S → Matrix (Fin n) (Fin n) ℝ) : Prop where
  cl : ∀ i j, (fun y => Q y i j) ∈ F
  so : ∀ y, Q y ∈ specialOrthogonalGroup (Fin n) ℝ
  ax : ∀ y, Q y *ᵥ Pi.single 0 1 = w y

theorem Rot.tr {w : S → EV n} {Q : S → Matrix (Fin n) (Fin n) ℝ} (H : Rot F w Q) (y : S) : (Q y)ᵀ * Q y = 1 := by
  have := (mem_specialOrthogonalGroup_iff.1 (H.so y)).1
  exact (mem_orthogonalGroup_iff' (Fin n) ℝ).1 this

theorem hh_cl (hF : FunCls F) {x : S → EV n} (h : CV F x) (h0 : ∀ y, x y ⬝ᵥ x y ≠ 0) (i j : Fin n) : (fun y => hh (x y) i j) ∈ F := by
  have two : (fun _ : S => (2 : ℝ)) ∈ F := by simpa using cls_nat hF 2
  have one : (fun _ : S => (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∈ F := by
    by_cases q : i = j
    · subst q; simpa using cls_one hF
    · simpa [Matrix.one_apply, q] using cls_zero hF
  exact cls_sub hF one (hF.mul _ (hF.mul _ two _ (hF.inv _ (CV.dot hF h h) h0)) _ (hF.mul _ (h i) _ (h j)))

theorem mul_cl (hF : FunCls F) {A B : S → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, (fun y => A y i j) ∈ F) (hB : ∀ i j, (fun y => B y i j) ∈ F) (i j : Fin n) : (fun y => (A y * B y) i j) ∈ F := by
  simp only [Matrix.mul_apply]
  exact cls_sum hF univ (fun k y => A y i k * B y k j) fun k _ => hF.mul _ (hA i k) _ (hB k j)

/-- one step: a rotation for w gives one for w', if w' is never -w -/
theorem rot_step (hF : FunCls F) {w w' : S → EV n} {Q : S → Matrix (Fin n) (Fin n) ℝ} (H : Rot F w Q) (hw : CV F w) (hw' : CV F w') (u : ∀ y, w y ⬝ᵥ w y = 1) (u' : ∀ y, w' y ⬝ᵥ w' y = 1) (h : ∀ y, 1 + w y ⬝ᵥ w' y ≠ 0) : ∃ Q', Rot F w' Q' := by
  have k : ∀ y, w y ⬝ᵥ w y ≠ 0 := fun y => by rw [u]; exact one_ne_zero
  have k' : ∀ y, (w y + w' y) ⬝ᵥ (w y + w' y) ≠ 0 := fun y => by
    have : (w y + w' y) ⬝ᵥ (w y + w' y) = 2 * (1 + w y ⬝ᵥ w' y) := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, u, u', dotProduct_comm (w' y) (w y)]; ring
    rw [this]; exact mul_ne_zero two_ne_zero (h y)
  refine ⟨fun y => lr (w y) (w' y) * Q y, mul_cl hF (mul_cl hF (hh_cl hF (CV.add hF hw hw') k') (hh_cl hF hw k)) H.cl, fun y => mul_mem (lr_mem (k y) (k' y)) (H.so y), fun y => ?_⟩
  rw [← mulVec_mulVec, H.ax, lr_mv (u y) (u' y) (h y)]

/-- the start: a constant unit vector -/
theorem rot_const (hF : FunCls F) (hn : 2 ≤ n) {c : EV n} (hc : CV F fun _ : S => c) (u : c ⬝ᵥ c = 1) : ∃ Q, Rot F (fun _ : S => c) Q := by
  have sc : ∀ a : Fin n, CV F fun _ : S => (Pi.single a 1 : EV n) := fun a i => by
    by_cases q : i = a
    · subst q; simpa using cls_one hF
    · simpa [q] using cls_zero hF
  have su : ∀ a : Fin n, (Pi.single a 1 : EV n) ⬝ᵥ Pi.single a 1 = 1 := fun a => by simp
  have H0 : Rot F (fun _ : S => (Pi.single 0 1 : EV n)) fun _ => 1 := ⟨fun i j => by
    by_cases q : i = j
    · subst q; simpa using cls_one hF
    · simpa [Matrix.one_apply, q] using cls_zero hF, fun _ => one_mem _, fun _ => one_mulVec _⟩
  by_cases q : 1 + (Pi.single 0 1 : EV n) ⬝ᵥ c = 0
  · let b : Fin n := ⟨1, by omega⟩
    have b0 : (0 : Fin n) ≠ b := fun k => by have := congrArg Fin.val k; simp [b] at this
    obtain ⟨Q, H⟩ := rot_step hF H0 (sc 0) (sc b) (fun _ => su 0) (fun _ => su b) fun _ => by simp [b0]
    refine rot_step hF H (sc b) hc (fun _ => su b) (fun _ => u) fun _ => ?_
    have h1 : c 0 * c 0 + c b * c b ≤ 1 := by
      rw [← u, ← Finset.sum_pair (f := fun i => c i * c i) b0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
    rw [single_one_dotProduct] at q ⊢
    have h2 : c 0 = -1 := by linarith
    rw [h2] at h1
    have : c b = 0 := mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
    rw [this]; norm_num
  · exact rot_step hF H0 (sc 0) hc (fun _ => su 0) (fun _ => u) fun _ => q

end rot

variable {n : ℕ} [NeZero n] {s : Type} [Fintype s]

theorem len_pos {x : EV n} (h : x ≠ 0) : 0 < len x :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => h (dotProduct_self_eq_zero.1 q.symm))

theorem len_cl {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) : (fun y => len (z y)) ∈ Cu s :=
  cu_cls.sqrt _ (CV.dot cu_cls hz hz) fun y => Real.sqrt_pos.1 (len_pos (z0 y))

/-- the unit vector z/|z| -/
noncomputable def unit (z : Rn s → EV n) (y : Rn s) : EV n := (len (z y))⁻¹ • z y

/-- Printed words: "There is a tame Q : R^n → SO(d) with Q e_1 = z/|z|" (z : R^n → V ∖ {0} tame).

Hand proof. Let `v(t,y) = z(ty)/|z(ty)|`. The uniform partition (`osc_path`) gives tame unit vectors `v_0, …, v_m` with `v_0` constant,
`v_m = z/|z|` and `|v_(k+1) - v_k| < 1` in the sum norm, so `v_k · v_(k+1) > 0`. If `Q` takes `e_1` to `v_k`, then `R Q` takes `e_1` to `v_(k+1)`,
where `R` is the product of the reflections at the hyperplanes orthogonal to `v_k` and to `v_k + v_(k+1)`: the least rotation from `v_k` to `v_(k+1)`; its entries are tame.
For the start, a constant rotation takes `e_1` to `v_0`; if `v_0 = -e_1`, go over `e_2`.

Fidelity. The print has dimension `d ≥ 4`; here each dimension `n ≥ 2`. The base is all of `R^s`, as in the print. `Rot` says: entries in the class, values in SO(n), first column `z/|z|`. -/
theorem exists_rot (hn : 2 ≤ n) {z : Rn s → EV n} (zr : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) : ∃ Q, Rot (Cu s) (unit z) Q := by
  let U : Set (s → ℝ) := Set.univ
  have hF : FunCls (CD U) := cd_cls U
  have hG := cdt_cls U
  have hS : Dn fun y => y ∈ U := (Dn.triv True).congr fun _ => by simp [U]
  let r : I × U → U := fun x => ⟨fun i => x.1.1 * x.2.1 i, trivial⟩
  have p0 : ∀ y, 0 < z y ⬝ᵥ z y := fun y => zz_pos z0 y
  have s0 : ∀ y, 0 < √(z y ⬝ᵥ z y) := fun y => Real.sqrt_pos.2 (p0 y)
  let O : Fin n → I × U → ℝ := fun i x => z (r x) i * (√(z (r x) ⬝ᵥ z (r x)))⁻¹
  have zc : ∀ i, (fun x => z (r x) i) ∈ CDT U := fun i => cdt_ray (zr i)
  have Oc : ∀ i, O i ∈ CDT U := fun i => hG.mul _ (zc i) _ (hG.inv _ (hG.sqrt _ (cls_dot hG zc zc) fun x => p0 _) fun x => (s0 _).ne')
  have O1 : ∀ x, ∑ i, O i x * O i x = 1 := fun x => by
    have e : ∀ i, O i x * O i x = (z (r x) i * z (r x) i) * ((√(z (r x) ⬝ᵥ z (r x)))⁻¹ * (√(z (r x) ⬝ᵥ z (r x)))⁻¹) := fun i => by simp only [O]; ring
    simp only [e]
    rw [← Finset.sum_mul, ← mul_inv, Real.mul_self_sqrt (p0 _).le]
    exact mul_inv_cancel₀ (p0 _).ne'
  have Ob : ∀ i x, |O i x| ≤ 1 := fun i x => abs_le_one_iff_mul_self_le_one.2 (by
    rw [← O1 x]; exact Finset.single_le_sum (f := fun i => O i x * O i x) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i))
  obtain ⟨m, Q, q1, q2, q3, q4, q5⟩ := osc_path hS Oc Ob one_pos
  let v : ℕ → U → EV n := fun k y i => Q k i y
  have vr : ∀ k, CV (CD U) (v k) := fun k i => q1 k i
  have v1 : ∀ k y, v k y ⬝ᵥ v k y = 1 := fun k y => by
    obtain ⟨t, ht⟩ := q2 k y
    show ∑ i, Q k i y * Q k i y = 1; simp only [ht]; exact O1 _
  have vb : ∀ k i y, |v k y i| ≤ 1 := fun k i y => by
    obtain ⟨t, ht⟩ := q2 k y
    show |Q k i y| ≤ 1; rw [ht]; exact Ob _ _
  have st : ∀ k < m, ∀ y, 1 + v k y ⬝ᵥ v (k + 1) y ≠ 0 := fun k hk y => by
    have h2 : |(v (k + 1) y - v k y) ⬝ᵥ v k y| < 1 := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_lt (q5 k hk y)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (vb k i y)
    rw [sub_dotProduct, v1] at h2
    have := (abs_lt.1 h2).1
    rw [dotProduct_comm]; intro q; linarith
  have o : U := ⟨0, trivial⟩
  have r0 : ∀ y, r (0, y) = ⟨0, trivial⟩ := fun y => Subtype.ext (funext fun i => by show ((0 : I) : ℝ) * _ = 0; simp)
  have r1 : ∀ y, r (1, y) = y := fun y => Subtype.ext (funext fun i => by show ((1 : I) : ℝ) * _ = _; simp)
  have e0 : v 0 = fun _ => v 0 o := by
    funext y i; show Q 0 i y = Q 0 i o
    rw [q3, q3]; simp only [O, r0]
  have key : ∀ k ≤ m, ∃ R, Rot (CD U) (v k) R := fun k => by
    induction k with
    | zero => intro _; rw [e0]; exact rot_const hF hn (by rw [← e0]; exact vr 0) (v1 0 o)
    | succ k ih => intro hk; obtain ⟨R, H⟩ := ih (by omega); exact rot_step hF H (vr k) (vr (k + 1)) (v1 k) (v1 (k + 1)) (st k (by omega))
  have em : v m = unit z := by
    funext y i; show Q m i y = _; rw [q4]; simp only [O, r1, unit, len, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← em]; exact key m le_rfl

/-! ## The cone D_η(z) -/

/-- the vectors a_0, …, a_(d-1): a_u = e_(u+1) for u ≥ 1 and a_0 = -(a_1 + … + a_(d-1)). (The coordinate with the printed number u + 1 has the name u in Lean.) -/
noncomputable def av (u : Fin n) : EV n := if u = 0 then -∑ w ∈ univ.erase 0, Pi.single w 1 else Pi.single u 1

/-- the generators z + η |z| Q a_u, 0 ≤ u ≤ d - 1, of the cone D_η(z) -/
noncomputable def Dcone (Q : Rn s → Matrix (Fin n) (Fin n) ℝ) (η : Rn s → ℝ) (z : Rn s → EV n) (y : Rn s) (u : Fin n) : EV n :=
  z y + (η y * len (z y)) • (Q y *ᵥ av u)

theorem av_zero : (av 0 : EV n) = fun j => if j = 0 then 0 else -1 := by
  funext j
  by_cases q : j = 0
  · subst q
    simp [av, Finset.sum_apply, Pi.single_apply]
  · simp [av, Finset.sum_apply, Pi.single_apply, q]

theorem av_z (u : Fin n) : av u 0 = 0 := by
  by_cases q : u = 0
  · subst q; rw [av_zero]; simp
  · rw [av, ite_eq_right q, Pi.single_eq_of_ne (Ne.symm q)]

theorem av_sum : ∑ u, (av u : EV n) = 0 := by
  rw [← Finset.add_sum_erase univ av (mem_univ 0), Finset.sum_congr rfl fun u hu => show av u = Pi.single u 1 from ite_eq_right (Finset.ne_of_mem_erase hu), av, ite_eq_left rfl, neg_add_cancel]

theorem av_cl {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) (u : Fin n) : CV F fun _ : S => av u := fun j => by
  by_cases q : u = 0
  · subst q
    by_cases k : j = 0
    · simpa [av_zero, k] using cls_zero hF
    · simpa [av_zero, k] using cls_neg hF (cls_one hF)
  · by_cases k : j = u
    · simpa [av, q, k] using cls_one hF
    · simpa [av, q, k] using cls_zero hF

/-- the vectors Q a_u are orthogonal to z, have the sum 0, and span the complement of z -/
theorem rot_dv {z : Rn s → EV n} (z0 : ∀ y, z y ≠ 0) {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} (H : Rot (Cu s) (unit z) Q) : Dv (Cu s) z fun y u => Q y *ᵥ av u := by
  have hF : FunCls (Cu s) := cu_cls
  have ez : ∀ y, z y = len (z y) • (Q y *ᵥ Pi.single 0 1) := fun y => by
    rw [H.ax, unit, smul_smul, mul_inv_cancel₀ (len_pos (z0 y)).ne', one_smul]
  have dq : ∀ y (a b : EV n), (Q y *ᵥ a) ⬝ᵥ (Q y *ᵥ b) = a ⬝ᵥ b := fun y a b => by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, H.tr, vecMul_one]
  refine ⟨fun u i => cls_dot hF (H.cl i) (av_cl hF u), fun y u => ?_, fun y => ?_, fun y c hc => ?_⟩
  · rw [ez y, smul_dotProduct, dq, single_one_dotProduct, av_z, smul_zero]
  · have := map_sum (Q y).mulVecLin av univ
    simp only [mulVecLin_apply, av_sum, mulVec_zero] at this
    exact this.symm
  · have e1 : c ᵥ* Q y = (c ᵥ* Q y) 0 • (Pi.single 0 1 : EV n) := by
      funext j
      by_cases q : j = 0
      · subst q; simp
      · have := hc j
        rw [dotProduct_mulVec, av, ite_eq_right q, dotProduct_single_one] at this
        rw [this]; simp [q]
    have e2 : c = Q y *ᵥ (c ᵥ* Q y) := by
      rw [← mulVec_transpose, mulVec_mulVec, mul_eq_one_comm.1 (H.tr y), one_mulVec]
    refine ⟨(c ᵥ* Q y) 0 * (len (z y))⁻¹, ?_⟩
    rw [mul_smul, ← show Q y *ᵥ Pi.single 0 1 = (len (z y))⁻¹ • z y from H.ax y, ← mulVec_smul, ← e1, ← e2]

/-! ### Cones round z with other directions -/

section gen

variable {z : Rn s → EV n} {d d' : Rn s → Fin n → EV n}

/-- the vectors z + h d_u -/
def cn (h : Rn s → ℝ) (z : Rn s → EV n) (d : Rn s → Fin n → EV n) (y : Rn s) (u : Fin n) : EV n := z y + h y • d y u

theorem cn_z (H : Dv (Cu s) z d) (z0 : ∀ y, z y ≠ 0) (h : Rn s → ℝ) (y : Rn s) (u : Fin n) : 0 < z y ⬝ᵥ cn h z d y u := by
  rw [cn, dotProduct_add, dotProduct_smul, H.or, smul_zero, add_zero]; exact zz_pos z0 y

theorem cn_sum (H : Dv (Cu s) z d) (h : Rn s → ℝ) (y : Rn s) : ∑ u, cn h z d y u = (n : ℝ) • z y := by
  simp only [cn, Finset.sum_add_distrib, ← Finset.smul_sum, H.su y, smul_zero, add_zero, Finset.sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem cn_good (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y) : PT4.Jl.Good (Cu s) z (cn h z d) := by
  refine ⟨fun k => hz.add cu_cls (CV.smul cu_cls hh (H.cl k)), cn_z H z0 h, fun y c hc => ?_⟩
  have c0 : c ⬝ᵥ z y = 0 := by
    have : c ⬝ᵥ ∑ u, cn h z d y u = 0 := by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun u _ => hc u
    rw [cn_sum H, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))
  obtain ⟨t, rfl⟩ := H.sp y c fun u => by
    have := hc u
    rw [cn, dotProduct_add, c0, zero_add, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (h0 y).ne'
  rw [smul_dotProduct, smul_eq_mul] at c0
  rw [(mul_eq_zero.1 c0).resolve_right (zz_pos z0 y).ne', zero_smul]

theorem cn_oneT (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y) : OneT (Cu s) (cn h z d) :=
  ⟨Fin n, inferInstance, _, _, (cn_good H hz z0 hh h0).fam cu_cls⟩

theorem cn_in (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y) (y : Rn s) : Ins (cn h z d y) (z y) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have : z y = ∑ u, (n : ℝ)⁻¹ • cn h z d y u := by rw [← Finset.smul_sum, cn_sum H, smul_smul, inv_mul_cancel₀ n0.ne', one_smul]
  have k := PT4.Cbf.ins_pos (pol_span (((cn_good H hz z0 hh h0).fam cu_cls).pol y)) (c := fun _ => (n : ℝ)⁻¹) fun _ => inv_pos.2 n0
  rwa [← this] at k

theorem cn_ins (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h h' : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h' y) (h1 : ∀ y, h' y < h y) (y : Rn s) (u : Fin n) : Ins (cn h z d y) (cn h' z d y u) := by
  have hp : ∀ y, 0 < h y := fun y => (h0 y).trans (h1 y)
  have t1 : h' y / h y < 1 := (div_lt_one (hp y)).2 (h1 y)
  have t0 : 0 < h' y / h y := div_pos (h0 y) (hp y)
  intro m m0 hm
  have a := cn_in H hz z0 hh hp y m m0 hm
  have e : cn h' z d y u = (1 - h' y / h y) • z y + (h' y / h y) • cn h z d y u := by
    rw [cn, cn, smul_add, smul_smul, div_mul_cancel₀ _ (hp y).ne', sub_smul, one_smul]; abel
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a) (mul_nonneg t0.le (hm u))

theorem cn_small (H : Dv (Cu s) z d) (hz : CV (Cu s) z) {ι : Type} [Fintype ι] {p : ι → Rn s → EV n} (hp : ∀ i, CV (Cu s) (p i)) (p0 : ∀ i y, 0 < p i y ⬝ᵥ z y) :
    ∃ e ∈ Cu s, (∀ y, 0 < e y) ∧ ∀ i y u, 0 < p i y ⬝ᵥ cn e z d y u := by
  have hF : FunCls (Cu s) := cu_cls
  have half : ∀ f ∈ Cu s, (fun y => f y * (2 : ℝ)⁻¹) ∈ Cu s := fun f hf => hF.mul _ hf _ (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (2⁻¹ : ℚ))))
  obtain ⟨e, eF, e0, he⟩ := small_F hF (ι := ι × Fin n) (a := fun k y => (p k.1 y ⬝ᵥ z y) * 2⁻¹) (b := fun k y => p k.1 y ⬝ᵥ d y k.2) (fun k => half _ ((hp k.1).dot hF hz)) (fun k => (hp k.1).dot hF (H.cl k.2)) fun k y => mul_pos (p0 _ _) (by norm_num)
  refine ⟨e, eF, e0, fun i y u => ?_⟩
  have h1 := he (i, u) y
  have h2 := p0 i y
  have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (p i y ⬝ᵥ d y u)) (e0 y).le
  rw [cn, dotProduct_add, dotProduct_smul, smul_eq_mul]
  dsimp only at h1
  linarith

variable {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]

/-- a cone round z with the directions d can be replaced by a small one with the directions d' -/
theorem transfer (LF : LeafFN n) (SL : SlabRnN n) (H : Dv (Cu s) z d) (H' : Dv (Cu s) z d') (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {a : Rn s → ∀ j, U j → EV n} {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y)
    (G : Gd (Cu s) fun y => qo (a y) (cn h z d y)) : ∃ e ∈ Cu s, (∀ y, 0 < e y) ∧ Gd (Cu s) fun y => qo (a y) (cn e z d' y) := by
  have T := cn_oneT H hz z0 hh h0
  obtain ⟨Φ, _, m, Z, K⟩ := id T
  have mz : ∀ f y, 0 < m y f ⬝ᵥ z y := fun f y => by
    obtain ⟨i, hi⟩ := (K.pol y).nz f
    refine cn_in H hz z0 hh h0 y _ (fun q => ?_) ((K.pol y).nn f)
    rw [q, zero_dotProduct] at hi; exact lt_irrefl _ hi
  obtain ⟨e, eF, e0, he⟩ := cn_small H' hz (p := fun f y => m y f) K.lr mz
  exact ⟨e, eF, e0, leaf_sys LF cu_cls G fun o => match o with
    | none => .inr ⟨⟨z, hz, fun y u => cn_z H z0 _ y u, SL s (Fin n) (Fin n) _ _ z T (cn_oneT H' hz z0 eF e0) hz (fun y u => cn_z H z0 _ y u) fun y u => cn_z H' z0 _ y u⟩, fun y u => ins_forms (K.pol y) fun f => he f y u⟩
    | some i => .inl ⟨Equiv.refl _, fun _ _ => rfl⟩⟩

theorem smaller (LF : LeafFN n) (SL : SlabRnN n) (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {a : Rn s → ∀ j, U j → EV n} {h h' : Rn s → ℝ} (hh : h ∈ Cu s) (hh' : h' ∈ Cu s) (h0 : ∀ y, 0 < h' y) (h1 : ∀ y, h' y < h y)
    (G : Gd (Cu s) fun y => qo (a y) (cn h z d y)) : Gd (Cu s) fun y => qo (a y) (cn h' z d y) :=
  leaf_sys LF cu_cls G fun o => match o with
    | none => .inr ⟨⟨z, hz, fun y u => cn_z H z0 _ y u, SL s (Fin n) (Fin n) _ _ z (cn_oneT H hz z0 hh fun y => (h0 y).trans (h1 y)) (cn_oneT H hz z0 hh' h0) hz (fun y u => cn_z H z0 _ y u) fun y u => cn_z H z0 _ y u⟩, fun y u => cn_ins H hz z0 hh h0 h1 y u⟩
    | some i => .inl ⟨Equiv.refl _, fun _ _ => rfl⟩

end gen

/-! ### The printed facts on D_η(z) -/

section facts

variable {z : Rn s → EV n} {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} {η : Rn s → ℝ}

theorem dcone_eq (Q : Rn s → Matrix (Fin n) (Fin n) ℝ) (η : Rn s → ℝ) (z : Rn s → EV n) : Dcone Q η z = cn (fun y => η y * len (z y)) z fun y u => Q y *ᵥ av u := rfl

/-- Printed words: "Their sum is dz". Hand proof. The a_u have the sum 0, so the Q a_u have the sum 0, and d times z is left. Fidelity. Base `R^s`, dimension n of V with n ≥ 1 for this fact (print: d ≥ 4); `Rot` is the printed Q. No other difference. -/
theorem dcone_sum (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (y : Rn s) : ∑ u, Dcone Q η z y u = (n : ℝ) • z y := cn_sum (rot_dv z0 H) (fun y => η y * len (z y)) y

/-- Printed words: "So D_η(z) is a body cone". Hand proof. If a form c is 0 at all generators, it is 0 at their sum dz and so at all Q a_u; the Q a_u span the complement of z, so c = t z and t |z|² = 0. So the generators are a basis, and the cone is simplicial with the same faces for all y. Fidelity. Base `R^s`, dimension n of V with n ≥ 1 for this fact (print: d ≥ 4); `Rot` is the printed Q. No other difference. -/
theorem dcone_oneT (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (hη : η ∈ Cu s) (η0 : ∀ y, 0 < η y) : OneT (Cu s) (Dcone Q η z) :=
  cn_oneT (rot_dv z0 H) hz z0 (cu_cls.mul _ hη _ (len_cl hz z0)) fun y => mul_pos (η0 y) (len_pos (z0 y))

/-- Printed words: "with z in its interior". Hand proof. z is the mean of the generators, which are a basis. `Ins` says that each form that is not 0 and is ≥ 0 on the cone is > 0 at z. Fidelity. Base `R^s`, dimension n of V with n ≥ 1 for this fact (print: d ≥ 4); `Rot` is the printed Q. No other difference. -/
theorem dcone_ins (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (H : Rot (Cu s) (unit z) Q) (hη : η ∈ Cu s) (η0 : ∀ y, 0 < η y) (y : Rn s) : Ins (Dcone Q η z y) (z y) :=
  cn_in (rot_dv z0 H) hz z0 (cu_cls.mul _ hη _ (len_cl hz z0)) (fun y => mul_pos (η0 y) (len_pos (z0 y))) y

end facts

/-! ## Admits -/

/-- x is in the cone over the vectors q -/
def InCone {U : Type} [Fintype U] (q : U → EV n) (x : EV n) : Prop := ∃ b : U → ℝ, (∀ u, 0 ≤ b u) ∧ x = ∑ u, b u • q u

variable {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]

/-- The forms lam_j separate the cones C_j over the vectors a_j: lam_j > 0 and lam_j > lam_i (i ≠ j) on C_j ∖ {0}. -/
def Separate (a : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n) : Prop :=
  ∀ y j x, InCone (a y j) x → x ≠ 0 → 0 < lam j y ⬝ᵥ x ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ x < lam j y ⬝ᵥ x

/-- Printed words: "We say that 𝒞 admits z if C_1, …, C_k, D_η(z) are compatible for some η." Here C_j is the cone over the vectors a_j,
`Gd` is "compatible" (cells, with exactly their rays and pairwise without a common ray, of a fan with one table that has a strictly convex function),
`qo a D` is the system a with the one more cone D, and Q is a tame map to SO(n) with Q e_1 = z/|z| as in the definition of D_η(z). `admits_iff` shows that the choice of Q has no influence. -/
def Admits (a : Rn s → ∀ j, U j → EV n) (z : Rn s → EV n) : Prop :=
  ∃ Q η, Rot (Cu s) (unit z) Q ∧ η ∈ Cu s ∧ (∀ y, 0 < η y) ∧ Gd (Cu s) fun y => qo (a y) (Dcone Q η z y)

section adm

variable {a : Rn s → ∀ j, U j → EV n} {z : Rn s → EV n}

theorem dr_dv (B : MoveN n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) : Dv (Cu s) z (dr B z) :=
  ⟨(dr_spec B hz z0).1, (dr_spec B hz z0).2.1, (dr_spec B hz z0).2.2.1, (dr_spec B hz z0).2.2.2⟩

/-- from any directions to the printed cone, for each Q -/
theorem to_dcone (LF : LeafFN n) (SL : SlabRnN n) {d : Rn s → Fin n → EV n} (H : Dv (Cu s) z d) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y)
    (G : Gd (Cu s) fun y => qo (a y) (cn h z d y)) {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} (R : Rot (Cu s) (unit z) Q) : ∃ η ∈ Cu s, (∀ y, 0 < η y) ∧ Gd (Cu s) fun y => qo (a y) (Dcone Q η z y) := by
  obtain ⟨e, eF, e0, G'⟩ := transfer LF SL H (rot_dv z0 R) hz z0 hh h0 G
  have lp : ∀ y, 0 < len (z y) := fun y => len_pos (z0 y)
  refine ⟨fun y => e y * (len (z y))⁻¹, cu_cls.mul _ eF _ (cu_cls.inv _ (len_cl hz z0) fun y => (lp y).ne'), fun y => mul_pos (e0 y) (inv_pos.2 (lp y)), ?_⟩
  have : (fun y => e y * (len (z y))⁻¹ * len (z y)) = e := funext fun y => by rw [mul_assoc, inv_mul_cancel₀ (lp y).ne', mul_one]
  rw [dcone_eq, this]; exact G'

/-- The choice of Q has no influence: if 𝒞 admits z, then for each tame Q with Q e_1 = z/|z| there is an η.

Hand proof. For two choices Q, Q' and a given η the finitely many facet forms of the cone with Q are > 0 at the inner point z, so they are > 0 on the cone with Q' for a small η'. So this cone is in the interior of the first one. There is a slab for the form z, because the base is R^s, and the step "a body cone in a cell" puts it in. For the other direction take a Q from `exists_rot`.

Fidelity. The print fixes one Q and does not state this; it shows that the definition of "admits" is meant without a choice. n ≥ 3 (print: d ≥ 4). -/
theorem admits_iff (hn : 3 ≤ n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) :
    Admits a z ↔ ∀ Q, Rot (Cu s) (unit z) Q → ∃ η ∈ Cu s, (∀ y, 0 < η y) ∧ Gd (Cu s) fun y => qo (a y) (Dcone Q η z y) := by
  refine ⟨fun ⟨Q, η, R, hη, η0, G⟩ Q' R' => ?_, fun h => ?_⟩
  · exact to_dcone (leafFN (by omega)) (slabRnN hn) (rot_dv z0 R) hz z0 (cu_cls.mul _ hη _ (len_cl hz z0)) (fun y => mul_pos (η0 y) (len_pos (z0 y))) G R'
  · obtain ⟨Q, R⟩ := exists_rot (by omega) hz z0
    obtain ⟨η, hη, η0, G⟩ := h Q R
    exact ⟨Q, η, R, hη, η0, G⟩

/-- Printed words: "By Step [a body cone in a cell] they are then compatible for each smaller η."

Hand proof. For η' < η each generator of D_η'(z) is a combination of z and a generator of D_η(z) with positive coefficients, so it is an inner point of D_η(z). There is a slab for the form z, and the step "a body cone in a cell" applies.

Fidelity. "Smaller" is η'(y) < η(y) for all y, η' tame and positive. n ≥ 3 (print: d ≥ 4). No other difference. -/
theorem admits_smaller (hn : 3 ≤ n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {Q : Rn s → Matrix (Fin n) (Fin n) ℝ} (R : Rot (Cu s) (unit z) Q) {η η' : Rn s → ℝ} (hη : η ∈ Cu s) (hη' : η' ∈ Cu s) (η0 : ∀ y, 0 < η' y) (h : ∀ y, η' y < η y)
    (G : Gd (Cu s) fun y => qo (a y) (Dcone Q η z y)) : Gd (Cu s) fun y => qo (a y) (Dcone Q η' z y) :=
  smaller (leafFN (by omega)) (slabRnN hn) (rot_dv z0 R) hz z0 (cu_cls.mul _ hη _ (len_cl hz z0)) (cu_cls.mul _ hη' _ (len_cl hz z0)) (fun y => mul_pos (η0 y) (len_pos (z0 y))) (fun y => mul_lt_mul_of_pos_right (h y) (len_pos (z0 y))) G

/-- The printed "admits" is the property `Good` of the library (a small cone round z with the directions of `moveN`).

Hand proof. As for `admits_iff`: both kinds of cones have z as an inner point, so a small one of each kind is in the interior of the other. Fidelity: a link between two definitions, not a printed sentence. -/
theorem admits_good (hn : 3 ≤ n) (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) : Admits a z ↔ PT4.Dg.Good (moveN n) a z := by
  refine ⟨fun ⟨Q, η, R, hη, η0, G⟩ => ?_, fun ⟨h, hh, h0, G⟩ => ?_⟩
  · exact transfer (leafFN (by omega)) (slabRnN hn) (rot_dv z0 R) (dr_dv (moveN n) hz z0) hz z0 (cu_cls.mul _ hη _ (len_cl hz z0)) (fun y => mul_pos (η0 y) (len_pos (z0 y))) G
  · obtain ⟨Q, R⟩ := exists_rot (by omega) hz z0
    obtain ⟨η, hη, η0, G'⟩ := to_dcone (leafFN (by omega)) (slabRnN hn) (dr_dv (moveN n) hz z0) hz z0 hh h0 G R
    exact ⟨Q, η, R, hη, η0, G'⟩

end adm

/-! ## The two steps -/

section steps

variable {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)} {g : Rn s → Finset W → EV n} {c : J → Finset W} {a : Rn s → ∀ j, U j → EV n}

/-- the cell with the rays A and the cone over a list of these rays are the same set -/
theorem inS_iff {V : Type} [Fintype V] {A : Finset W} {x : Rn s → V → EV n} (L : Lst v A x) (y : Rn s) (p : EV n) : InS (v y) A p ↔ InCone (x y) p := by
  obtain ⟨e, e1, e2, e3⟩ := L
  have key : ∀ b : W → ℝ, (∀ w, b w ≠ 0 → w ∈ A) → ∑ w, b w • v y w = ∑ u, b (e u) • x y u := fun b hb => by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun w _ hw => by rw [not_not.1 fun q => hw (hb w q), zero_smul], ← e2, Finset.sum_image fun u _ u' _ h => e1 h]
    exact Finset.sum_congr rfl fun u _ => by rw [e3]
  constructor
  · rintro ⟨b, b0, bA, rfl⟩
    exact ⟨fun u => b (e u), fun u => b0 _, key b bA⟩
  · rintro ⟨b, b0, rfl⟩
    have h1 : ∀ w, (∀ u, e u ≠ w) → Function.extend e b 0 w = 0 := fun w h => Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => h u hu
    have bA : ∀ w, Function.extend e b 0 w ≠ 0 → w ∈ A := fun w h => by
      by_contra q; exact h (h1 w fun u hu => q (by rw [← e2, ← hu]; exact Finset.mem_image_of_mem _ (mem_univ _)))
    refine ⟨Function.extend e b 0, fun w => ?_, bA, ?_⟩
    · by_cases h : ∃ u, e u = w
      · obtain ⟨u, rfl⟩ := h; rw [e1.extend_apply]; exact b0 u
      · rw [h1 w fun u hu => h ⟨u, hu⟩]
    · rw [key _ bA]; exact Finset.sum_congr rfl fun u _ => by rw [e1.extend_apply]

theorem sep_pp (T : TFan (Cu s) v C) (M : Mrk C c) (L : ∀ j, Lst v (c j) fun y => a y j) {lam : J → Rn s → EV n} (P : Separate a lam) (y : Rn s) : Pp (a y) fun j => lam j y := by
  classical
  intro j u
  refine P y j _ ⟨Pi.single u 1, fun w => ?_, ?_⟩ fun q => ?_
  · by_cases h : w = u
    · subst h; simp
    · simp [h]
  · simp [Pi.single_apply, ite_smul]
  · obtain ⟨l, hl⟩ := T.pos y (M.1 j)
    obtain ⟨e, -, e2, e3⟩ := L j
    have := hl (e u) (e2 ▸ Finset.mem_image_of_mem _ (mem_univ _))
    rw [e3] at this; dsimp only at this; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this

/-- **Moving a small cone.** Printed words: "Let C_1, …, C_k be marked cells of a fan with one table over R^n with a strictly convex function g, and let some forms
λ_1, …, λ_k separate them. Let z, z' : R^n → V ∖ {0} be tame, never in a C_j, and suppose that for each y some cell contains both z(y) and z'(y).
If 𝒞 admits z, then it admits z'."

Hand proof. Let g_j be the form of g on C_j and m the mean of all forms g_G. Let ρ_G(y) be the product of the numbers max(g_G(x) - φ(x), 0) over x in {z(y), z'(y)} and φ in {m, g_1, …, g_k}.
If the cell G contains z(y) and z'(y), then ρ_G(y) > 0, because x is in no C_j and not in all cells. So the mean g_* of the g_G with the weights ρ_G is a tame form; at z and at z' it is greater than m and all g_j, and
g_* ≤ g_j on C_j. For small κ > 0 the forms g_j - m + κ λ_j and g_* - m separate C_1, …, C_k and a small cone round z, and also C_1, …, C_k and a small cone round z'. The step "the same forms" gives the claim
for the small cones of the library (`move_fan`). The printed cone D_η(z) and a cone of the library round the same z both have z as an inner point; a small one of each kind is in the interior of the other, there is a slab, and the step "a body cone in a cell" changes one into the other (`admits_good`).

Fidelity. (1) R^n of the print is `Rn s`, the functions on a finite type s; V is `Fin n → ℝ` with n ≥ 3, and the print has dimension d ≥ 4. (2) The index set of the cells is a finite type J, k = 0 included.
(3) The cell C_j is given by the list a_j of its generators, each once (`Lst`); z is never in the cone over a_j. (4) `Admits` is the printed definition with the cone D_η(z). (5) No input is left as a hypothesis; `[NeZero n]` follows from 3 ≤ n. No other difference. -/
theorem moving_a_small_cone (hn : 3 ≤ n) (T : TFan (Cu s) v C) (Pg : PLf (Cu s) v C g) (Sg : SC v C g) (M : Mrk C c) (L : ∀ j, Lst v (c j) fun y => a y j)
    {lam : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (lam j)) (P : Separate a lam)
    {z z' : Rn s → EV n} (hz : CV (Cu s) z) (hz' : CV (Cu s) z') (z0 : ∀ y, z y ≠ 0) (z0' : ∀ y, z' y ≠ 0) (zn : ∀ y j, ¬ InCone (a y j) (z y)) (zn' : ∀ y j, ¬ InCone (a y j) (z' y))
    (H : ∀ y, ∃ A ∈ C, InS (v y) A (z y) ∧ InS (v y) A (z' y)) (G : Admits a z) : Admits a z' :=
  (admits_good hn hz' z0').2 (move_fan (enlargeN (by omega)) (leafFN (by omega)) (moveN n) (slabRnN hn) T Pg Sg M L lc (sep_pp T M L P) hz hz' z0 z0'
    (fun y j h => zn y j ((inS_iff (L j) y _).1 h)) (fun y j h => zn' y j ((inS_iff (L j) y _).1 h)) H ((admits_good hn hz z0).1 G))

omit [Fintype W] [DecidableEq W] in
/-- **Small cones everywhere.** Printed words: "Let 𝒞 = (C_1, …, C_k) be compatible over R^n and separated by some forms, and let z : R^n → V ∖ {0} be tame and never in a C_j. Then 𝒞 admits z."

Hand proof. Take a relatively simplicial fan with the marked cells C_j and a strictly convex function (`derived`). There are tame weights γ_b ≥ 0 on the rays with the sum 1, 0 at the marked rays, such that each cell that contains z(y) has all rays b with γ_b(y) > 0.
Go along the segment from 0 to y in finitely many steps γ^i(y) = γ(t_i y) with changes of at most half of e = 1/(2N), N the number of the rays. The weights max(γ^i - e, 0) are not all 0, and their rays are rays of γ^i and of γ^(i+1); so the step "moving a small cone",
used twice, leads from the vector with the weights γ^i to the one with the weights γ^(i+1). At the start a small cone round the sum of the generators of an unmarked cell can be put into this cell (the step "a body cone in a cell"), and one move leads to γ^0.
At the end each cell that contains z(y) contains the vector with the weights γ(y), and one more move leads to z. This is `chain` of the library; `admits_good` leads to the printed cones D_η(z).

Fidelity. (1) R^n of the print is `Rn s`; V is `Fin n → ℝ` with n ≥ 3, and the print has d ≥ 4. (2) The index set is a finite type J, k = 0 included; then there is no condition on z but z ≠ 0. (3) `Gd` is "compatible", `Separate` is the printed condition on C_j ∖ {0},
"z in C_j" is `InCone`, and `Admits` is the printed definition. (4) No input is left as a hypothesis; `[NeZero n]` follows from 3 ≤ n. No other difference. -/
theorem small_cones_everywhere (hn : 3 ≤ n) {a : Rn s → ∀ j, U j → EV n} (G : Gd (Cu s) a) {lam : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (lam j)) (P : Separate a lam)
    {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) (zn : ∀ y j, ¬ InCone (a y j) (z y)) : Admits a z := by
  classical
  have hF : FunCls (Cu s) := cu_cls
  obtain ⟨W, _, _, v, C, g, c, T, Pg, Sg, M, L⟩ := G
  obtain ⟨W', _, _, v', C', π, ι, g', T', R', K', Q', P', S', -, -, -⟩ := PT4.Ca.derived (Rn s) (Cu s) hF n W J v C c g (fun _ => 1) T M Pg Sg (cls_one hF) fun _ => one_pos
  have y0 : Rn s := ⟨fun _ => 0, trivial⟩
  have L' : ∀ j, Lst v' ((c j).image ι) fun y => a y j := fun j => by
    obtain ⟨e, e1, e2, e3⟩ := L j
    have me : ∀ u, e u ∈ c j := fun u => e2 ▸ Finset.mem_image_of_mem _ (mem_univ _)
    refine ⟨ι ∘ e, fun a b h => e1 ?_, by rw [← e2, Finset.image_image], fun y u => (K'.1 j y _ (me u)).trans (e3 y u)⟩
    refine T.inj y0 (M.1 j) (M.1 j) (me b) (me a) one_pos ?_
    rw [one_smul, ← K'.1 j y0 _ (me a), ← K'.1 j y0 _ (me b)]; exact congrArg (v' y0) h
  exact (admits_good hn hz z0).2 (chain (enlargeN (by omega)) (leafFN (by omega)) (moveN n) (slabRnN hn) (hatWN n) T' P' S' K'.2.1 Q' L' lc (sep_pp T M L P) hz z0
    fun y j h => zn y j ((inS_iff (L' j) y _).1 h))

end steps

end MarkedFacets.SmallConeSteps
