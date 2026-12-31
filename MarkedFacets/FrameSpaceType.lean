/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CompletedSentences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let B be a list in 𝒲_m, x_j the first column of B_j, u_j = x_j/|x_j|. A list of invertible matrices with B_1 = 1 is in 𝒲_m if and only if no u_j (j ≠ 1) is e_1 and the u_j are different (`mem_frameSpace`). Then γ(B_j), the last three rows and columns of τ_{u_j} B_j, is invertible.
The stereographic map u ↦ (u_2, u_3, u_4)/(1 - u_1) takes S³ without e_1 to ℝ³; its inverse is x ↦ (1 - 2/(1+|x|²), 2x/(1+|x|²)) (`ster_inv`, `inv_ster`). So f(B) = (ster u_j, γ(B_j))_j is a continuous map to the product.
Let g take (x_j, G_j)_j to the list with B_j = (u_j | τ_{u_j}⁻¹(0; G_j)), u_j the point of S³ with ster u_j = x_j. Then f g = 1. The list g f(B) differs from B in the length of x_j and by multiples of x_j in the last three columns. On the segment from g f(B) to B the first column is a positive multiple of u_j and γ
does not change (`seg_good`), so the segment stays in 𝒲_m. So g f is homotopic to the identity.

=== FIDELITY
Printed (Section 1.5): "The first facet serves as a frame of reference. Each other facet gives a direction, that is, a point of ℝ³, and three independent vectors at this point. The points are different. So up to homotopy the space is 𝒞_{m-1}(ℝ³) × GL_3(ℝ)^{m-1}, where 𝒞_{m-1}(ℝ³) is the space of all lists of m-1 different points of ℝ³".
Lean: `frameSpace_homotopy_equiv`: a homotopy equivalence (Mathlib), and the map from 𝒲_m is named. `FrameSpace j0` of Definitions.lean is 𝒲_m with the names of the facets in any type J and the first facet j0, so the lists of the product are over j ≠ j0. `GL3` is the set of the real 3 × 3 matrices with det ≠ 0 with the topology of the entries.
All spaces have the subspace topology. Clean: only the three standard axioms. No cited theorem. The rotation τ_u and γ are those of Step 8.c (`rot`, `gam` of the library).
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `frameSpace_homotopy_equiv` STRONGER than the text of Section 1.5: for any index set, with the map given by formulas.

=== STATEMENTS
`den_pos` `sterInv_unit` `ster_inv` `inv_ster` `ster_cont` `sterInv_cont` `un_pos_smul` `mem_frameSpace` `matOf_eq` `matOf_mem` `toPoints_ofPoints` `segs_mem` `ofPoints_toPoints` `frameSpace_homotopy_equiv`
-/

open Module Matrix Topology unitInterval
open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Remarks MarkedFacets.Definitions
open PL.M5 PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf

namespace MarkedFacets.Marked

/-- The stereographic map from `S³ \ {e₁}` to `ℝ³`. -/
noncomputable def ster (u : Fin 4 → ℝ) : Fin 3 → ℝ := fun k => (1 - u 0)⁻¹ * u k.succ

/-- its inverse -/
noncomputable def sterInv (x : Fin 3 → ℝ) : Fin 4 → ℝ := vecCons (1 - 2 * (1 + x ⬝ᵥ x)⁻¹) fun k => 2 * (1 + x ⬝ᵥ x)⁻¹ * x k

theorem den_pos (x : Fin 3 → ℝ) : 0 < 1 + x ⬝ᵥ x := by
  have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  linarith

theorem sterInv_unit (x : Fin 3 → ℝ) : sterInv x ⬝ᵥ sterInv x = 1 ∧ sterInv x ≠ e1 := by
  have p := den_pos x
  have k : (1 + x ⬝ᵥ x)⁻¹ * (1 + x ⬝ᵥ x) = 1 := inv_mul_cancel₀ p.ne'
  refine ⟨?_, fun q => ?_⟩
  · have e : sterInv x ⬝ᵥ sterInv x = (1 - 2 * (1 + x ⬝ᵥ x)⁻¹) ^ 2 + 4 * (1 + x ⬝ᵥ x)⁻¹ ^ 2 * (x ⬝ᵥ x) := by
      simp only [sterInv, dotProduct, Fin.sum_univ_succ (n := 3), cons_val_zero, cons_val_succ, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linear_combination 4 * (1 + x ⬝ᵥ x)⁻¹ * k
  · have := congrFun q 0
    have i0 := inv_pos.2 p
    simp only [sterInv, cons_val_zero, e1] at this
    linarith

theorem ster_inv (x : Fin 3 → ℝ) : ster (sterInv x) = x := by
  funext k
  have i0 := (inv_pos.2 (den_pos x)).ne'
  simp only [ster, sterInv, cons_val_zero, cons_val_succ]
  rw [sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero i0), one_mul]

theorem inv_ster {u : Fin 4 → ℝ} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) : sterInv (ster u) = u := by
  have n := unit_ne h h1
  have s : ster u ⬝ᵥ ster u = (1 - u 0)⁻¹ ^ 2 * (1 - u 0 ^ 2) := by
    have : u 0 ^ 2 + ∑ k : Fin 3, u k.succ * u k.succ = 1 := by rw [← h, dotProduct, Fin.sum_univ_succ (n := 3)]; ring
    rw [show 1 - u 0 ^ 2 = ∑ k : Fin 3, u k.succ * u k.succ by linarith, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [ster]; ring
  have d : (1 + ster u ⬝ᵥ ster u)⁻¹ = (1 - u 0) / 2 := by
    rw [inv_eq_iff_eq_inv, s]; field_simp; ring
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [sterInv, cons_val_zero, d]; ring
  · simp only [sterInv, cons_val_succ, d, ster]; field_simp

theorem ster_cont {X : Type} [TopologicalSpace X] {u : X → Fin 4 → ℝ} (hu : Continuous u) (h : ∀ x, 1 - u x 0 ≠ 0) : Continuous fun x => ster (u x) :=
  continuous_pi fun k => ((continuous_const.sub ((continuous_apply 0).comp hu)).inv₀ h).mul ((continuous_apply k.succ).comp hu)

theorem sterInv_cont : Continuous sterInv := by
  have c : Continuous fun x : Fin 3 → ℝ => (1 + x ⬝ᵥ x)⁻¹ := (continuous_const.add (continuous_id.dotProduct continuous_id)).inv₀ fun x => (den_pos x).ne'
  refine continuous_pi fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact continuous_const.sub (continuous_const.mul c)
  · exact (continuous_const.mul c).mul (continuous_apply k)

variable {J : Type}

/-- The configuration space `𝒞(ℝ³)`: the lists of different points of `ℝ³` with the names in `K`. -/
abbrev Conf (K : Type) : Type := {x : K → Fin 3 → ℝ // Function.Injective x}

/-- The invertible real `3 × 3` matrices. -/
abbrev GL3 : Type := {M : Matrix (Fin 3) (Fin 3) ℝ // M.det ≠ 0}

theorem un_pos_smul {v : Fin 4 → ℝ} (h : v ≠ 0) {t : ℝ} (t0 : 0 < t) : un (t • v) = un v := by
  obtain ⟨u1, p, e⟩ := un_unit h
  conv_lhs => rw [e, smul_smul, un_smul u1 (mul_pos t0 p)]

/-- the points of `𝒲_m` by the directions of the first columns -/
theorem mem_frameSpace {j0 : J} {B : J → Matrix (Fin 4) (Fin 4) ℝ} : B ∈ FrameSpace j0 ↔ B j0 = 1 ∧ (∀ j, j ≠ j0 → Good (B j)) ∧ ∀ i j, i ≠ j0 → j ≠ j0 → i ≠ j → un (fcol (B i)) ≠ un (fcol (B j)) := by
  constructor
  · rintro ⟨b2, b1, b3⟩
    have w := dir_W b1 b2 b3
    exact ⟨b1, fun j hj => ⟨b2 j, (w.1 j hj).2⟩, fun i j _ _ ij => w.2 i j ij⟩
  · rintro ⟨b1, g, ne⟩
    have d : ∀ j, (B j).det ≠ 0 := fun j => by
      by_cases hj : j = j0
      · rw [hj, b1, det_one]; exact one_ne_zero
      · exact (g j hj).1
    refine ⟨d, b1, fun i j ij t t0 q => ?_⟩
    have q' : un (fcol (B i)) = un (fcol (B j)) := by
      rw [show fcol (B i) = t • fcol (B j) from q, un_pos_smul (fcol_ne (d j)) t0]
    by_cases hi : i = j0
    · have hj : j ≠ j0 := fun hj => ij (hi.trans hj.symm)
      rw [hi, b1, fcol_one, un_e1] at q'
      exact (g j hj).2 q'.symm
    · by_cases hj : j = j0
      · rw [hj, b1, fcol_one, un_e1] at q'
        exact (g i hi).2 q'
      · exact ne i j hi hj ij q'

variable (j0 : J)

/-- The points and the frames of a list of matrices: `B ↦ (ster (x_j/|x_j|), γ(B_j))`, `x_j` the first column of `B_j`. -/
noncomputable def toPoints : C(FrameSpace j0, Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)) :=
  have g : ∀ (B : FrameSpace j0) (j : {j // j ≠ j0}), Good (B.1 j) := fun B j => (mem_frameSpace.1 B.2).2.1 j j.2
  have c : ∀ j : {j // j ≠ j0}, Continuous fun B : FrameSpace j0 => B.1 j := fun j => (continuous_apply j.1).comp continuous_subtype_val
  ⟨fun B => (⟨fun j => ster (un (fcol (B.1 j))), fun i j q => by
      by_contra ij
      refine (mem_frameSpace.1 B.2).2.2 i j i.2 j.2 (fun e => ij (Subtype.ext e)) ?_
      rw [← inv_ster (un_unit (fcol_ne (g B i).1)).1 (g B i).2, ← inv_ster (un_unit (fcol_ne (g B j).1)).1 (g B j).2]
      exact congrArg sterInv q⟩, fun j => ⟨gam (B.1 j), gam_ne (g B j)⟩), by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) (continuous_pi fun j => Continuous.subtype_mk ?_ _)
    · exact ster_cont (un_good_cont (c j) fun B => g B j) fun B => unit_ne (un_unit (fcol_ne (g B j).1)).1 (g B j).2
    · exact gam_cont (c j) fun B => g B j⟩

open Classical in
/-- the list of matrices of a list of points and frames: `(u_j | τ⁻¹(0; G_j))` with `u_j` the point of `S³` -/
noncomputable def matOf (z : Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)) (j : J) : Matrix (Fin 4) (Fin 4) ℝ := if h : j = j0 then 1 else rinv (sterInv (z.1.1 ⟨j, h⟩)) (z.2 ⟨j, h⟩).1

theorem matOf_eq (z : Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)) {j : J} (h : j ≠ j0) : matOf j0 z j = rinv (sterInv (z.1.1 ⟨j, h⟩)) (z.2 ⟨j, h⟩).1 := dite_eq_right h

theorem matOf_mem (z : Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)) : matOf j0 z ∈ FrameSpace j0 := by
  have g : ∀ j, ∀ h : j ≠ j0, Good (matOf j0 z j) ∧ un (fcol (matOf j0 z j)) = sterInv (z.1.1 ⟨j, h⟩) := fun j h => by
    rw [matOf_eq j0 z h]; exact rinv_good (sterInv_unit _).1 (sterInv_unit _).2 (z.2 ⟨j, h⟩).2
  refine mem_frameSpace.2 ⟨dite_eq_left rfl, fun j h => (g j h).1, fun i j hi hj ij q => ij ?_⟩
  rw [(g i hi).2, (g j hj).2] at q
  have := congrArg ster q
  rw [ster_inv, ster_inv] at this
  exact congrArg Subtype.val (z.1.2 this)

/-- The map in the other direction. -/
noncomputable def ofPoints : C(Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3), FrameSpace j0) :=
  ⟨fun z => ⟨matOf j0 z, matOf_mem j0 z⟩, by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    by_cases h : j = j0
    · rw [show (fun z => matOf j0 z j) = fun _ => 1 from funext fun z => dite_eq_left h]; exact continuous_const
    · rw [show (fun z => matOf j0 z j) = _ from funext fun z => matOf_eq j0 z h]
      exact rinv_cont (sterInv_cont.comp ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))) (continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)) fun z => sterInv_unit _⟩

theorem toPoints_ofPoints : (toPoints j0).comp (ofPoints j0) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun z => ?_
  have e : ∀ j : {j // j ≠ j0}, matOf j0 z j = rinv (sterInv (z.1.1 j)) (z.2 j).1 := fun j => matOf_eq j0 z j.2
  have u : ∀ j : {j // j ≠ j0}, un (fcol (matOf j0 z j)) = sterInv (z.1.1 j) := fun j => by
    rw [e]; exact (rinv_good (sterInv_unit _).1 (sterInv_unit _).2 (z.2 j).2).2
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) (funext fun j => Subtype.ext ?_)
  · show ster (un (fcol (matOf j0 z j))) = z.1.1 j
    rw [u, ster_inv]
  · show cg (un (fcol (matOf j0 z j))) (matOf j0 z j) = (z.2 j).1
    rw [u, e, cg_rinv (sterInv_unit _).1 (sterInv_unit _).2]

open Classical in
/-- the segments -/
noncomputable def segs (t : ℝ) (B : J → Matrix (Fin 4) (Fin 4) ℝ) (j : J) : Matrix (Fin 4) (Fin 4) ℝ := if j = j0 then 1 else seg t (B j)

theorem segs_mem (t : I) (B : FrameSpace j0) : segs j0 t B.1 ∈ FrameSpace j0 := by
  obtain ⟨-, g, ne⟩ := mem_frameSpace.1 B.2
  have e : ∀ j, j ≠ j0 → segs j0 t B.1 j = seg t (B.1 j) := fun j h => ite_eq_right h
  refine mem_frameSpace.2 ⟨ite_eq_left rfl, fun j h => ?_, fun i j hi hj ij => ?_⟩
  · rw [e j h]; exact (seg_good t.2.1 t.2.2 (g j h)).1
  · rw [e i hi, e j hj, (seg_good t.2.1 t.2.2 (g i hi)).2, (seg_good t.2.1 t.2.2 (g j hj)).2]; exact ne i j hi hj ij

theorem ofPoints_toPoints : ((ofPoints j0).comp (toPoints j0)).Homotopic (ContinuousMap.id _) := by
  have g : ∀ (B : FrameSpace j0) (j : J), j ≠ j0 → Good (B.1 j) := fun B j h => (mem_frameSpace.1 B.2).2.1 j h
  refine ⟨⟨⟨fun x => ⟨segs j0 x.1 x.2.1, segs_mem j0 x.1 x.2⟩, ?_⟩, fun B => ?_, fun B => ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    by_cases h : j = j0
    · rw [show (fun x : I × FrameSpace j0 => segs j0 x.1 x.2.1 j) = fun _ => 1 from funext fun z => ite_eq_left h]; exact continuous_const
    · rw [show (fun x : I × FrameSpace j0 => segs j0 x.1 x.2.1 j) = _ from funext fun z => ite_eq_right h]
      exact seg_cont (continuous_subtype_val.comp continuous_fst) ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)) fun x => g x.2 j h
  · refine Subtype.ext (funext fun j => ?_)
    show segs j0 ((0 : I) : ℝ) B.1 j = matOf j0 (toPoints j0 B) j
    by_cases h : j = j0
    · rw [segs, matOf, ite_eq_left h, dite_eq_left h]
    · rw [matOf_eq j0 _ h, segs, ite_eq_right h]
      show seg 0 (B.1 j) = rinv (sterInv (ster (un (fcol (B.1 j))))) (gam (B.1 j))
      rw [inv_ster (un_unit (fcol_ne (g B j h).1)).1 (g B j h).2]; simp [seg]
  · refine Subtype.ext (funext fun j => ?_)
    show segs j0 ((1 : I) : ℝ) B.1 j = B.1 j
    by_cases h : j = j0
    · rw [segs, ite_eq_left h, h, (mem_frameSpace.1 B.2).1]
    · rw [segs, ite_eq_right h]; simp [seg]

/-- **The space of the values of the joint frame map.** The space `𝒲_m` of the lists `(1, B_2, …, B_m)` has the homotopy type of `𝒞_{m-1}(ℝ³) × GL₃(ℝ)^{m-1}`. The map takes a list to the points `ster (x_j/|x_j|)` of `ℝ³`, with
`x_j` the first column of `B_j`, and to the matrices `γ(B_j)`. -/
theorem frameSpace_homotopy_equiv : ∃ e : ContinuousMap.HomotopyEquiv (FrameSpace j0) (Conf {j // j ≠ j0} × ({j // j ≠ j0} → GL3)),
    ∀ (B : FrameSpace j0) (j : {j // j ≠ j0}), (e B).1.1 j = ster (un (fcol (B.1 j))) ∧ ((e B).2 j).1 = gam (B.1 j) :=
  ⟨⟨toPoints j0, ofPoints j0, ofPoints_toPoints j0, by rw [toPoints_ofPoints]⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end MarkedFacets.Marked
