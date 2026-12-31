/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PairsWithFirst

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The deformation of the remark after Example 8.4

Printed: "Indeed let i,j≥2 be different. By (b) and the proof of Step 8.c we can deform A_i and A_j into (x | τ_x⁻¹(0;G)), with x=x_i or x_j and with constant matrices G, so that the directions of x_i and x_j stay as they are."

`deform_one` is the deformation of one matrix; `remark_deformation` is the printed sentence for a joint frame map.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `remark_deformation` STRONGER, `remark_deformation_first_column_fixed` SAME; `deform_one` is a step.
-/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Rotations MarkedFacets.Definitions
open PL.M5 PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf

/-- the matrix `diag(-r, G)` -/
def scaledBlock (r : ℝ) (G : M3) : M4 := !![-r, 0, 0, 0; 0, G 0 0, G 0 1, G 0 2; 0, G 1 0, G 1 1, G 1 2; 0, G 2 0, G 2 1, G 2 2]

/-- the matrix `(r u | τ_u⁻¹(0; G))`: the first column is `r u` -/
noncomputable def framed (r : ℝ) (u : EV 4) (G : M3) : M4 := (PL.M5.rot u)ᵀ * scaledBlock r G

/-- With r = 1 the framed matrix is the matrix (u | τ_u⁻¹(0; G)). Hand proof: this is the definition. -/
theorem framed_one (u : EV 4) (G : M3) : framed 1 u G = rinv u G := rfl

/-- The first column of the framed matrix is r u. Hand proof: the rotation carries the first unit vector to u, and the block has the first column r e_1; compute the four entries. -/
theorem framed_col (r : ℝ) (u : EV 4) (G : M3) : fcol (framed r u G) = r • u := by
  funext a
  show ((PL.M5.rot u)ᵀ * scaledBlock r G) a 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [scaledBlock, PL.M5.rot, mul_comm]

/-- The frame map of the framed matrix with unit first column u is G. Hand proof: the rotation times its transpose is 1, so the block with the entries of G is left. -/
theorem framed_cg {u : EV 4} (h : u ⬝ᵥ u = 1) (h1 : u ≠ e1) (r : ℝ) (G : M3) : PL.M5.cg u (framed r u G) = G := by
  unfold PL.M5.cg framed
  rw [← Matrix.mul_assoc, (rot_spec h h1).1, Matrix.one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The framed matrix is continuous in r, u and G. Hand proof: the rotation is continuous in a unit vector u ≠ e_1, and the entries of the block are r, 0 or entries of G. -/
theorem framed_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {u : X → EV 4} {G : X → M3} (cr : Continuous r) (cu : Continuous u) (cG : Continuous G) (h : ∀ x, u x ⬝ᵥ u x = 1 ∧ u x ≠ e1) :
    Continuous fun x => framed (r x) (u x) (G x) := by
  refine (rot_cont cu fun x => unit_ne (h x).1 (h x).2).matrix_transpose.matrix_mul (continuous_matrix fun i j => ?_)
  have c : ∀ a b, Continuous fun x => G x a b := fun a b => cG.matrix_elem a b
  fin_cases i <;> fin_cases j
  exacts [cr.neg, continuous_const, continuous_const, continuous_const, continuous_const, c 0 0, c 0 1, c 0 2, continuous_const, c 1 0, c 1 1, c 1 2, continuous_const, c 2 0, c 2 1, c 2 2]

/-- **The deformation of one matrix.** Let `B y` be an invertible matrix whose first column `x y` has not the direction `e₁`, continuous in `y`, such that `γ(B)` is homotopic to one constant. Let `ρ` be any positive continuous function.
Then there is a constant invertible `G` and a homotopy from `B` to `(ρ u | τ_u⁻¹(0; G))`, `u = x/|x|`, through invertible matrices whose first column is at each time `((1-λ)|x| + λρ) u` with `λ ∈ [0,1]`.

Printed words: "we can deform A_i and A_j into (x | τ_x⁻¹(0;G)) … with constant matrices G, so that the directions of x_i and x_j stay as they are."

Hand proof. First the segment from `B` to `(ρu | τ_u⁻¹(0; γ(B)))`. Both matrices have a first column that is a positive multiple of `u`, so each point of the segment has a first column `c u` with `c > 0`. The last three rows of `τ_u X` are linear in `X`, so they stay `γ(B)`, and
`det = -c det γ(B) ≠ 0`. Then the matrices `(ρu | τ_u⁻¹(0; G_s))`, where `G_s` goes from `γ(B)` to the constant `G`.

Fidelity. `S` is any topological space. `ρ = 1` gives the matrix `(u | τ_u⁻¹(0;G))` (`rinv u G`, by `framed_one`); `ρ = |x|` gives the first column `x` itself, and then the first column does not change at any time. The print does not say which of the two it means; both are here.
No facet occurs: the matrices are any with these properties. -/
theorem deform_one {S : Type} [TopologicalSpace S] {B : S → M4} (cB : Continuous B) (gB : ∀ y, Good (B y)) (nB : NullG (Cts (I × S)) fun y => gam (B y)) (ρ : S → ℝ) (cρ : Continuous ρ) (ρ0 : ∀ y, 0 < ρ y) :
    ∃ (G : M3) (H : I × S → M4), G.det ≠ 0 ∧ Continuous H ∧ (∀ y, H (0, y) = B y) ∧ (∀ y, H (1, y) = framed (ρ y) (un (fcol (B y))) G) ∧
      ∀ t y, Good (H (t, y)) ∧ un (fcol (H (t, y))) = un (fcol (B y)) ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (H (t, y)) = ((1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y) • un (fcol (B y)) := by
  rcases isEmpty_or_nonempty S with n | ⟨⟨y0⟩⟩
  · exact ⟨1, fun x => B x.2, by simp, cB.comp continuous_snd, fun _ => rfl, fun y => isEmptyElim y, fun _ y => isEmptyElim y⟩
  obtain ⟨K, M, h1, h2, h3, h4⟩ := nB
  have cM : Continuous M := continuous_matrix h1
  have U : ∀ y, un (fcol (B y)) ⬝ᵥ un (fcol (B y)) = 1 ∧ un (fcol (B y)) ≠ e1 := fun y => ⟨(un_unit (fcol_ne (gB y).1)).1, (gB y).2⟩
  have cu : Continuous fun y => un (fcol (B y)) := un_good_cont cB gB
  have cg' : Continuous fun y => gam (B y) := gam_cont cB gB
  have s : Continuous fun x : I × S => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  let f0 : C(S, M4) := ⟨B, cB⟩
  let f1 : C(S, M4) := ⟨fun y => framed (ρ y) (un (fcol (B y))) (gam (B y)), framed_cont cρ cu cg' U⟩
  let f2 : C(S, M4) := ⟨fun y => framed (ρ y) (un (fcol (B y))) K, framed_cont cρ cu continuous_const U⟩
  let P : ContinuousMap.Homotopy f0 f1 :=
    { toFun := fun x => (1 - (x.1 : ℝ)) • B x.2 + (x.1 : ℝ) • framed (ρ x.2) (un (fcol (B x.2))) (gam (B x.2))
      continuous_toFun := ((continuous_const.sub s).smul (cB.comp continuous_snd)).add (s.smul (f1.continuous.comp continuous_snd))
      map_zero_left := fun y => by show (1 - ((0 : I) : ℝ)) • B y + ((0 : I) : ℝ) • _ = B y; simp
      map_one_left := fun y => by show (1 - ((1 : I) : ℝ)) • B y + ((1 : I) : ℝ) • _ = f1 y; simp [f1] }
  have cσ : Continuous fun x : I × S => (σ x.1, x.2) := (continuous_symm.comp continuous_fst).prodMk continuous_snd
  let Q : ContinuousMap.Homotopy f1 f2 :=
    { toFun := fun x => framed (ρ x.2) (un (fcol (B x.2))) (M (σ x.1, x.2))
      continuous_toFun := framed_cont (cρ.comp continuous_snd) (cu.comp continuous_snd) (cM.comp cσ) fun x => U x.2
      map_zero_left := fun y => by show framed (ρ y) (un (fcol (B y))) (M (σ 0, y)) = framed (ρ y) (un (fcol (B y))) (gam (B y)); rw [symm_zero, h4]
      map_one_left := fun y => by show framed (ρ y) (un (fcol (B y))) (M (σ 1, y)) = framed (ρ y) (un (fcol (B y))) K; rw [symm_one, h3] }
  -- what holds for each matrix with first column `c u` and the right last rows
  have key : ∀ (y : S) (X : M4) (l : ℝ), 0 ≤ l → l ≤ 1 → fcol X = ((1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y) • un (fcol (B y)) → (PL.M5.cg (un (fcol (B y))) X).det ≠ 0 →
      Good X ∧ un (fcol X) = un (fcol (B y)) ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol X = ((1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y) • un (fcol (B y)) := by
    intro y X l l0 l1 f d
    have r0 := (un_unit (fcol_ne (gB y).1)).2.1
    have c0 : 0 < (1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y := by
      rcases l0.eq_or_lt with q | q
      · rw [← q]; simpa using r0
      · have a := mul_pos q (ρ0 y); have b := mul_nonneg (sub_nonneg.2 l1) r0.le; linarith
    have e' : un (fcol X) = un (fcol (B y)) := by rw [f, un_smul (U y).1 c0]
    refine ⟨⟨?_, by rw [e']; exact (U y).2⟩, e', l, l0, l1, f⟩
    rw [det_cg (U y).1 (U y).2 f]
    exact mul_ne_zero (neg_ne_zero.2 c0.ne') d
  have kP : ∀ (t : I) (y : S), Good (P (t, y)) ∧ un (fcol (P (t, y))) = un (fcol (B y)) ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (P (t, y)) = ((1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y) • un (fcol (B y)) := by
    intro t y
    have P_eq : P (t, y) = (1 - (t : ℝ)) • B y + (t : ℝ) • framed (ρ y) (un (fcol (B y))) (gam (B y)) := rfl
    refine key y _ t t.2.1 t.2.2 ?_ ?_
    · have a : fcol (P (t, y)) = (1 - (t : ℝ)) • fcol (B y) + (t : ℝ) • fcol (framed (ρ y) (un (fcol (B y))) (gam (B y))) := rfl
      rw [a, framed_col, add_smul, mul_smul, mul_smul, ← (un_unit (fcol_ne (gB y).1)).2.2]
    · have a2 : ∀ (a b : ℝ) (X Y : M4), PL.M5.cg (un (fcol (B y))) (a • X + b • Y) = a • PL.M5.cg (un (fcol (B y))) X + b • PL.M5.cg (un (fcol (B y))) Y := fun a b X Y => by
        unfold PL.M5.cg; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; rfl
      rw [P_eq, a2, framed_cg (U y).1 (U y).2, show PL.M5.cg (un (fcol (B y))) (B y) = gam (B y) from rfl, ← add_smul, sub_add_cancel, one_smul]
      exact gam_ne (gB y)
  have kQ : ∀ (t : I) (y : S), Good (Q (t, y)) ∧ un (fcol (Q (t, y))) = un (fcol (B y)) ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (Q (t, y)) = ((1 - l) * √(fcol (B y) ⬝ᵥ fcol (B y)) + l * ρ y) • un (fcol (B y)) := by
    intro t y
    have Q_eq : Q (t, y) = framed (ρ y) (un (fcol (B y))) (M (σ t, y)) := rfl
    refine key y _ 1 zero_le_one le_rfl ?_ ?_
    · rw [Q_eq, framed_col, sub_self, zero_mul, zero_add, one_mul]
    · rw [Q_eq, framed_cg (U y).1 (U y).2]; exact h2 _
  refine ⟨K, fun x => P.trans Q x, ?_, (P.trans Q).continuous, fun y => (P.trans Q).apply_zero y, fun y => (P.trans Q).apply_one y, fun t y => ?_⟩
  · exact h3 y0 ▸ h2 (0, y0)
  · simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact kP _ y
    · exact kQ _ y

/-- **The deformation of the remark after Example 8.4.** `A` is a joint frame map with the first facet `j0`, the facets `i`, `j` are different from `j0` and from each other, and the pairs `(F_{j0}, F_i)`, `(F_{j0}, F_j)` satisfy condition (b). Then there are constant
invertible matrices `G_i`, `G_j` and homotopies of `A_i` and `A_j` to `(ρ u | τ_u⁻¹(0; G))`, `u = x/|x|`, during which the directions `u_i`, `u_j` of the first columns stay as they are, and stay different.

Printed words: "Indeed let i,j≥2 be different. By (b) and the proof of Step 8.c we can deform A_i and A_j into (x | τ_x⁻¹(0;G)), with x=x_i or x_j and with constant matrices G, so that the directions of x_i and x_j stay as they are."

Hand proof. `condition_b_iff`: condition (b) for `i` says that `γ(A_i)` is homotopic to one constant. `dir_W`: the first columns of `A_{j0} = 1`, `A_i`, `A_j` have different directions, so `A_i` and `A_j` are invertible with directions different from `e₁`.
Apply `deform_one` to `A_i` and to `A_j`. The directions do not change, so they stay different, and `γ(H_i⁻¹ H_j)` stays defined and invertible (`good_quot`).

Fidelity. `S` is any topological space, `F` a continuous family of systems of at least two facets, `j0` the facet that the print calls 1; `j0, i, j` take the place of `1, i, j`. The joint frame map `A` is given (as in the print).
Condition (b) is assumed for `i` and `j` only, as the pair condition `PairCondition L F j0 i` (equivalent to "`γ(A_i)` is homotopic to one constant" by `condition_b_iff`). `ρ` is any positive continuous function: `ρ_k = 1` gives the matrix `(u | τ_u⁻¹(0;G))`, `ρ_k = |x_k|` gives `(x_k | τ⁻¹(0;G))` with the first column fixed at all times
(`remark_deformation_first_column_fixed`). The last clause (`γ(H_i⁻¹ H_j)` invertible) is what the next sentence of the print uses; it is not in the quoted words. -/
theorem remark_deformation {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) (bi : PairCondition L F j0 i) (bj : PairCondition L F j0 j)
    (ρi ρj : S → ℝ) (ci : Continuous ρi) (cj : Continuous ρj) (pi : ∀ y, 0 < ρi y) (pj : ∀ y, 0 < ρj y) :
    ∃ (Gi Gj : M3) (Hi Hj : I × S → M4), Gi.det ≠ 0 ∧ Gj.det ≠ 0 ∧ Continuous Hi ∧ Continuous Hj ∧ (∀ y, Hi (0, y) = A i y) ∧ (∀ y, Hj (0, y) = A j y) ∧
      (∀ y, Hi (1, y) = framed (ρi y) (un (fcol (A i y))) Gi) ∧ (∀ y, Hj (1, y) = framed (ρj y) (un (fcol (A j y))) Gj) ∧
      (∀ t y, un (fcol (Hi (t, y))) = un (fcol (A i y)) ∧ un (fcol (Hj (t, y))) = un (fcol (A j y))) ∧
      (∀ t y, (∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (Hi (t, y)) = ((1 - l) * √(fcol (A i y) ⬝ᵥ fcol (A i y)) + l * ρi y) • un (fcol (A i y))) ∧
        ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol (Hj (t, y)) = ((1 - l) * √(fcol (A j y) ⬝ᵥ fcol (A j y)) + l * ρj y) • un (fcol (A j y))) ∧
      ∀ t y, Good (Hi (t, y)) ∧ Good (Hj (t, y)) ∧ un (fcol (Hi (t, y))) ≠ un (fcol (Hj (t, y))) ∧ (gam ((Hi (t, y))⁻¹ * Hj (t, y))).det ≠ 0 := by
  have ni := (condition_b_iff J2 cF hF hA hi).1 bi
  have nj := (condition_b_iff J2 cF hF hA hj).1 bj
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg' : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg' K h1 h2 h3
  have o : IsOm (stdD l F a b c d) F j0 A := r
  have w := om_W K hD o
  have cA : ∀ j a b, Continuous fun y => A j y a b := by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg' K hD j0
    rw [om_uniq K hD o k']; exact c'
  have dw := fun y => dir_W (B := fun j => A j y) (w y).1 (w y).2.1 (w y).2.2
  have gi : ∀ y, Good (A i y) := fun y => ⟨(w y).2.1 i, ((dw y).1 i hi).2⟩
  have gj : ∀ y, Good (A j y) := fun y => ⟨(w y).2.1 j, ((dw y).1 j hj).2⟩
  obtain ⟨Gi, Hi, d1, c1, s1, e1', p1⟩ := deform_one (continuous_matrix (cA i)) gi ni ρi ci pi
  obtain ⟨Gj, Hj, d2, c2, s2, e2', p2⟩ := deform_one (continuous_matrix (cA j)) gj nj ρj cj pj
  refine ⟨Gi, Gj, Hi, Hj, d1, d2, c1, c2, s1, s2, e1', e2', fun t y => ⟨(p1 t y).2.1, (p2 t y).2.1⟩, fun t y => ⟨(p1 t y).2.2, (p2 t y).2.2⟩, fun t y => ?_⟩
  have ne : un (fcol (Hi (t, y))) ≠ un (fcol (Hj (t, y))) := by
    rw [(p1 t y).2.1, (p2 t y).2.1]; exact (dw y).2 i j ij
  exact ⟨(p1 t y).1, (p2 t y).1, ne, gam_ne (good_quot (p1 t y).1 (p2 t y).1 ne)⟩

/-- **The same with the first columns fixed**: the deformation ends in `(x_i | τ⁻¹(0; G_i))` and `(x_j | τ⁻¹(0; G_j))`, where `x_i`, `x_j` are the first columns of `A_i`, `A_j`, and these columns do not change at any time.

Printed words: "we can deform A_i and A_j into (x | τ_x⁻¹(0;G)), with x=x_i or x_j and with constant matrices G, so that the directions of x_i and x_j stay as they are."

Hand proof. `remark_deformation` with `ρ_k = |x_k|`: then `(1-λ)|x_k| + λ|x_k| = |x_k|` and `|x_k| u_k = x_k`.

Fidelity. As `remark_deformation`; here `τ_x` for a vector `x` of any length is `τ_{x/|x|}`. The print keeps the directions; here the whole first column is kept, which is stronger. -/
theorem remark_deformation_first_column_fixed {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (hi : i ≠ j0) (hj : j ≠ j0) (ij : i ≠ j) (bi : PairCondition L F j0 i) (bj : PairCondition L F j0 j) :
    ∃ (Gi Gj : M3) (Hi Hj : I × S → M4), Gi.det ≠ 0 ∧ Gj.det ≠ 0 ∧ Continuous Hi ∧ Continuous Hj ∧ (∀ y, Hi (0, y) = A i y) ∧ (∀ y, Hj (0, y) = A j y) ∧
      (∀ y, Hi (1, y) = framed (√(fcol (A i y) ⬝ᵥ fcol (A i y))) (un (fcol (A i y))) Gi) ∧ (∀ y, Hj (1, y) = framed (√(fcol (A j y) ⬝ᵥ fcol (A j y))) (un (fcol (A j y))) Gj) ∧
      (∀ t y, fcol (Hi (t, y)) = fcol (A i y) ∧ fcol (Hj (t, y)) = fcol (A j y)) ∧
      ∀ t y, Good (Hi (t, y)) ∧ Good (Hj (t, y)) ∧ un (fcol (Hi (t, y))) ≠ un (fcol (Hj (t, y))) ∧ (gam ((Hi (t, y))⁻¹ * Hj (t, y))).det ≠ 0 := by
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg' : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  have cA : (∀ j a b, Continuous fun y => A j y a b) ∧ ∀ y j, (A j y).det ≠ 0 := by
    obtain ⟨l, a, b, c, d, hc, r⟩ := hA
    obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
    have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg' K h1 h2 h3
    have o : IsOm (stdD l F a b c d) F j0 A := r
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg' K hD j0
    exact ⟨by rw [om_uniq K hD o k']; exact c', fun y => (om_W K hD o y).2.1⟩
  have x0 : ∀ k y, fcol (A k y) ≠ 0 := fun k y => fcol_ne (cA.2 y k)
  have cx : ∀ k, Continuous fun y => fcol (A k y) := fun k => fcol_cont (continuous_matrix (cA.1 k))
  have cr : ∀ k, Continuous fun y => √(fcol (A k y) ⬝ᵥ fcol (A k y)) := fun k => Real.continuous_sqrt.comp ((cx k).dotProduct (cx k))
  obtain ⟨Gi, Gj, Hi, Hj, d1, d2, c1, c2, s1, s2, e1', e2', -, q, g⟩ := remark_deformation J2 cF hF hA hi hj ij bi bj _ _ (cr i) (cr j) (fun y => (un_unit (x0 i y)).2.1) (fun y => (un_unit (x0 j y)).2.1)
  have fx : ∀ (k : J) (y : S) (X : M4), (∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ fcol X = ((1 - l) * √(fcol (A k y) ⬝ᵥ fcol (A k y)) + l * √(fcol (A k y) ⬝ᵥ fcol (A k y))) • un (fcol (A k y))) → fcol X = fcol (A k y) := by
    rintro k y X ⟨l, -, -, e⟩
    rw [e, ← add_mul, sub_add_cancel, one_mul, ← (un_unit (x0 k y)).2.2]
  exact ⟨Gi, Gj, Hi, Hj, d1, d2, c1, c2, s1, s2, e1', e2', fun t y => ⟨fx i y _ (q t y).1, fx j y _ (q t y).2⟩, g⟩

end MarkedFacets.Remarks
