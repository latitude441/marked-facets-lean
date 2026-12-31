/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.CentreChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Start data (8.1), every D >= 1: from the marked facet lists in R^(d+2) with the null-homotopic frame map to the bodies in R^(d+1), and back for an extension.
In the chart of `Library/MarkedFacesEveryDim/CentreChart.lean` (rows p, r_0, .., r_D) the body j has the vertices dq_j(u) in the hyperplane fq_j = 1, and fq_i < 1 on it for i not j. All entries are in the class F, as det B is not 0. The faces of the body j are the sets of L_j (chart, (5)), so the facets are the maximal proper sets of L_j and the forms are in F (`fam_of`: one table). The columns of A_j are the mean of the vertices and the differences of the vertices of the flag. Back: an extension over the bodies is moved by B: the vertex x goes to k_x x B with k = s(g_j(u)) at a marked vertex and k = 1 at the others, the form m goes to B^(-1) m. The table stays; (*) stays, since a relation sum b_w k_w x_w B = 0 gives sum b_w k_w x_w = 0.

Notes on the statements. `StartN D` is the statement of `FanStatements.lean`; the class F is any `FunCls`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `fam_lin`: a family of pointed cones moved by an invertible matrix with entries in F
* `face_fcs`: each face of a pointed cone is the common set of the facets that contain it
* `back`: back for an extension
* `startN`: **START DATA** for every D >= 1
-/

/-! # Marked faces every dim: start data

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf unitInterval

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Mx (CrnX)

open PT4.Noc (FacA)

open PT4.Dw (sgD ctD pD mXD PosMD NFrMD)

/-- a family of pointed cones moved by an invertible matrix with entries in F -/
theorem fam_lin {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (Q : Fam F x l Z)
    {B : S → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i j, (fun y => B y i j) ∈ F) (d : ∀ y, (B y).det ≠ 0) : Fam F (fun y w => x y w ᵥ* B y) (fun y f => (B y)⁻¹ *ᵥ l y f) Z := by
  have i1 : ∀ y, (B y)⁻¹ * B y = 1 := fun y => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (d y))
  have i2 : ∀ y, B y * (B y)⁻¹ = 1 := fun y => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (d y))
  have dt : ∀ y (p q : EV m), ((B y)⁻¹ *ᵥ p) ⬝ᵥ (q ᵥ* B y) = p ⬝ᵥ q := fun y p q => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, i2, Matrix.vecMul_one, dotProduct_comm]
  have iF : ∀ i j, (fun y => (B y)⁻¹ i j) ∈ F := fun i j => by
    have : (fun y => (B y)⁻¹ i j) = fun y => (B y).det⁻¹ * (B y).adjugate i j := by
      funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]; exact hF.mul _ (hF.inv _ (cls_det hF hB) d) _ (cls_adj hF hB _ _)
  refine ⟨fun y => ?_, fun y f w => ?_, fun w a => ?_, fun f a => ?_⟩
  · let T : EV m ≃ₗ[ℝ] EV m := LinearEquiv.ofLinear (Matrix.vecMulLinear (B y)) (Matrix.vecMulLinear (B y)⁻¹)
      (LinearMap.ext fun z => by show (z ᵥ* (B y)⁻¹) ᵥ* B y = z; rw [Matrix.vecMul_vecMul, i1, Matrix.vecMul_one])
      (LinearMap.ext fun z => by show (z ᵥ* B y) ᵥ* (B y)⁻¹ = z; rw [Matrix.vecMul_vecMul, i2, Matrix.vecMul_one])
    exact pol_lin (Q.pol y) T (fun p => (B y)⁻¹ *ᵥ p) fun p q => dt y p q
  · rw [dt]; exact Q.tab y f w
  · exact cls_dot hF (Q.xr w) fun i => hB i a
  · exact cls_dot hF (fun i => iF a i) (Q.lr f)

/-- each face of a pointed cone is the common set of the facets that contain it -/
theorem face_fcs {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV m} {l : Φ → EV m} {Z : Φ → W → Prop} (Q : Pol x l) (tab : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {X : Set W} (H : PT4.Jl.Fc x X) : X ∈ Fcs Z := by
  classical
  obtain ⟨q, q1, q2⟩ := H
  refine ⟨{f | ∀ w ∈ X, Z f w}, fun u => ⟨fun hu f hf => hf u hu, fun hu => ?_⟩⟩
  by_contra nu
  let s : EV m := ∑ w, if w ∈ X then x w else 0
  have ls : ∀ f, l f ⬝ᵥ s = ∑ w, if w ∈ X then l f ⬝ᵥ x w else 0 := fun f => by
    show l f ⬝ᵥ ∑ w, _ = _
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by split_ifs; exacts [rfl, dotProduct_zero _]
  have n0 : ∀ f w, 0 ≤ if w ∈ X then l f ⬝ᵥ x w else 0 := fun f w => by split_ifs; exacts [Q.nn f w, le_rfl]
  obtain ⟨T, T0, hT⟩ := PT4.Cb.big_T univ (fun f => ¬ ∀ w ∈ X, Z f w) (fun f => l f ⬝ᵥ s) (fun f => l f ⬝ᵥ x u) fun f _ hf => by
    push Not at hf
    obtain ⟨w, hw, hz⟩ := hf
    rw [ls]
    refine Finset.sum_pos' (fun w _ => n0 f w) ⟨w, mem_univ w, ?_⟩
    rw [ite_eq_left hw]; exact lt_of_le_of_ne (Q.nn f w) fun e => hz ((tab f w).1 e.symm)
  obtain ⟨c, c0, e⟩ := Q.comp (T • s - x u) fun f => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases hf : ∀ w ∈ X, Z f w
    · rw [(tab f u).2 (hu f hf), sub_zero]
      refine mul_nonneg T0.le ?_
      rw [ls]; exact Finset.sum_nonneg fun w _ => n0 f w
    · exact (sub_pos.2 (hT f (mem_univ f) hf)).le
  have qs : q ⬝ᵥ s = 0 := by
    show q ⬝ᵥ ∑ w, _ = _
    rw [dotProduct_sum]; exact Finset.sum_eq_zero fun w _ => by split_ifs with h; exacts [q1 w h, dotProduct_zero _]
  have h := congrArg (fun z => q ⬝ᵥ z) e
  simp only [dotProduct_sub, dotProduct_smul, qs, smul_eq_mul, mul_zero, zero_sub, dotProduct_sum] at h
  have : 0 ≤ ∑ i, c i * (q ⬝ᵥ x i) := Finset.sum_nonneg fun i _ => mul_nonneg (c0 i) (by
    by_cases k : i ∈ X; exacts [(q1 i k).ge, (q2 i k).le])
  linarith [q2 u nu]

section

variable {D : ℕ} {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {l : J → S → EV (D + 2)} {g : S → ∀ j, V j → EV (D + 2)}
  (J2 : 2 ≤ Fintype.card J) [nV : ∀ j, Nonempty (V j)] (P : ∀ y, PosMD (g y) fun j => l j y) (lc : ∀ j, CV F (l j)) (gc : ∀ j v, CV F fun y => g y j v) {v : ∀ j, Fin (D + 1) → V j} (j0 : J)

include hF J2 P lc gc

theorem sg_F : CV F fun y => sgD fun j => l j y := CV.sum hF lc

theorem nn_F (j : J) (u : V j) : CV F fun y => nn (fun j => l j y) (g y) j u :=
  CV.smul hF (hF.inv _ (CV.dot hF (sg_F hF J2 P lc gc) (gc j u)) fun y => (sg_pos (P y) J2 j u).ne') (gc j u)

theorem ct_F (j : J) : CV F fun y => ctD (fun j => l j y) (g y) j := CV.smul hF (PT4.Cb.inv_nat hF _) (CV.sum hF fun u => nn_F hF J2 P lc gc j u)

theorem p_F : CV F fun y => pD (fun j => l j y) (g y) := CV.smul hF (PT4.Cb.inv_nat hF _) (CV.sum hF fun j => ct_F hF J2 P lc gc j)

theorem m_F (j : J) (n : Fin (D + 1)) : CV F fun y => mXD (dm := fun _ => D) (fun j => l j y) (g y) v j n := by
  rcases Fin.eq_zero_or_eq_succ n with r | ⟨k, r⟩
  · rw [r]; exact CV.sub hF (ct_F hF J2 P lc gc j) (p_F hF J2 P lc gc)
  · rw [r]; exact CV.sub hF (nn_F hF J2 P lc gc j _) (nn_F hF J2 P lc gc j _)

theorem bb_F (i k : Fin (D + 2)) : (fun y => bb (fun j => l j y) (g y) v j0 i k) ∈ F := by
  rcases Fin.eq_zero_or_eq_succ i with r | ⟨n, r⟩
  · rw [r]; exact p_F hF J2 P lc gc k
  · rw [r]; exact m_F hF J2 P lc gc j0 n k

theorem a_F (j : J) : (fun y => l j y ⬝ᵥ pD (fun j => l j y) (g y)) ∈ F := CV.dot hF (lc j) (p_F hF J2 P lc gc)

theorem fq_F (j : J) : CV F fun y => fq (fun j => l j y) (g y) v j0 j :=
  CV.smul hF (cls_neg hF (hF.inv _ (a_F hF J2 P lc gc j) fun y => (a_pos (P y) J2 j).ne')) fun i => CV.dot hF (lc j) (m_F hF J2 P lc gc j0 i)

variable {L : ∀ j, Set (Set (V j))} (hL : ∀ y j, ∀ Z ∈ L j, PT4.Dma.C1.Fc (g y j) Z) (C : ∀ j, CrnX (L j) (v j))

include hL C

theorem dq_F (j : J) (u : V j) : CV F fun y => dq (fun j => l j y) (g y) v j0 j u := fun a => by
  have hB := bb_F (v := v) hF J2 P lc gc j0
  have d : ∀ y, (bb (fun j => l j y) (g y) v j0).det ≠ 0 := fun y => bb_det (P y) J2 (hL y) C j0
  show (fun y => nn (fun j => l j y) (g y) j u ⬝ᵥ fun i => (bb (fun j => l j y) (g y) v j0)⁻¹ i a.succ) ∈ F
  refine cls_dot hF (nn_F hF J2 P lc gc j u) fun i => ?_
  have : (fun y => (bb (fun j => l j y) (g y) v j0)⁻¹ i a.succ) = fun y => (bb (fun j => l j y) (g y) v j0).det⁻¹ * (bb (fun j => l j y) (g y) v j0).adjugate i a.succ := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]; exact hF.mul _ (hF.inv _ (cls_det hF hB) d) _ (cls_adj hF hB _ _)

/-- back for an extension -/
theorem back (X : ExtN F (lfN (fun j y => fq (fun j => l j y) (g y) v j0 j) fun j y => l j y ⬝ᵥ pD (fun j => l j y) (g y)) fun y j u => up 1 (dq (fun j => l j y) (g y) v j0 j u)) : ExtN F l g := by
  classical
  let _ : TopologicalSpace S := ⊥
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, Q, q1, q2, q3, q4, q5⟩ := X
  let E : (Σ j, V j) → W := fun u => e u.1 u.2
  have Ei : Function.Injective E := fun ⟨i, v⟩ ⟨j, w⟩ h => by
    have h : e i v = e j w := h
    obtain rfl : i = j := (q5 (f i)).1 i j v w ((q3 i _).2 ⟨v, rfl⟩) (h ▸ (q3 i _).2 ⟨v, rfl⟩)
    exact congrArg _ (q4 i h)
  let k : S → W → ℝ := fun y w => if h : ∃ u, w = E u then (sgD fun j => l j y) ⬝ᵥ g y h.choose.1 h.choose.2 else 1
  have ke : ∀ y j v, k y (e j v) = (sgD fun j => l j y) ⬝ᵥ g y j v := fun y j v => by
    have h : ∃ u, e j v = E u := ⟨⟨j, v⟩, rfl⟩
    have : h.choose = ⟨j, v⟩ := (Ei h.choose_spec).symm
    simp only [k, dif_pos h]; rw [this]
  have kc : ∀ w, (fun y => k y w) ∈ F := fun w => by
    by_cases h : ∃ u, w = E u
    · simp only [k, dif_pos h]; exact CV.dot hF (sg_F hF J2 P lc gc) (gc _ _)
    · simp only [k, dif_neg h]; exact cls_one hF
  have k0 : ∀ y w, 0 < k y w := fun y w => by
    simp only [k]; split_ifs
    · exact sg_pos (P y) J2 _ _
    · exact one_pos
  have d : ∀ y, (bb (fun j => l j y) (g y) v j0).det ≠ 0 := fun y => bb_det (P y) J2 (hL y) C j0
  refine ⟨W, Φ, inferInstance, inferInstance, _, _, Z, e, f, PT4.Jq.Fam.scale hF (fam_lin hF Q (bb_F (v := v) hF J2 P lc gc j0) d) kc k0, fun y j v => ?_, fun y j => ?_, q3, q4, fun f' => ⟨(q5 f').1, fun y b b1 b2 w hw => ?_⟩⟩
  · show k y (e j v) • (x y (e j v) ᵥ* _) = _
    rw [ke, q1, nn_up (P y) J2 (hL y) C j0]
    show _ • ((sgD fun j => l j y) ⬝ᵥ g y j v)⁻¹ • g y j v = _
    rw [smul_smul, mul_inv_cancel₀ (sg_pos (P y) J2 j v).ne', one_smul]
  · show _ *ᵥ m y (f j) = _
    rw [q2]; exact lf_bb (P y) J2 (hL y) C j0 j
  · have h : (∑ w, (b w * k y w) • x y w) ᵥ* bb (fun j => l j y) (g y) v j0 = 0 := by
      rw [← b2, Matrix.sum_vecMul]
      exact Finset.sum_congr rfl fun w _ => by rw [Matrix.smul_vecMul, smul_smul]
    have h0 : ∑ w, (b w * k y w) • x y w = 0 := by
      by_contra q; exact d y (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, q, h⟩)
    have := (q5 f').2 y (fun w => b w * k y w) (fun w hw => b1 w fun q => hw (by rw [q, zero_mul])) h0 w hw
    exact (mul_eq_zero.1 this).resolve_right (k0 y w).ne'

end

/-- **START DATA** for every D >= 1 -/
theorem startN {D : ℕ} (hD : 1 ≤ D) : StartN D := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  intro S _ F G hF J _ j0 V _ L g J2 gc fac N
  obtain ⟨l, v, lc, P, C, A, Ae, N0⟩ := N
  have nV : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have hL : ∀ y j, ∀ Z ∈ L j, PT4.Dma.C1.Fc (g y j) Z := fun y j Z hZ => ((fac y j).ls Z).2 hZ
  let iF : ∀ j, Fintype (Ft (L j)) := fun j => Fintype.ofFinite _
  have fc : ∀ j y Z, PT4.Jl.Fc (dq (fun j => l j y) (g y) v j0 j) Z ↔ Z ∈ L j := fun j y Z => (dq_fc (P y) J2 (hL y) C j0 j Z).trans ((fac y j).ls Z)
  choose M Fm using fun j => fam_of hF (n := m) (x := fun y u => dq (fun j => l j y) (g y) v j0 j u) (L := L j) (fun u => dq_F hF J2 P lc gc j0 hL C j u) (fun y => dq_hpoly (P y) J2 (hL y) C j0 (fun j => (fac y j).vt) (fun j => (fac y j).pt) j) (fc j)
  refine ⟨fun j => Ft (L j), iF, fun y j u => dq (fun j => l j y) (g y) v j0 j u, fun y j => M j y, fun j f u => u ∈ f.1, fun j y => fq (fun j => l j y) (g y) v j0 j, A, fun j y => l j y ⬝ᵥ pD (fun j => l j y) (g y), l,
    ⟨Fm, fq_F hF J2 P lc gc j0, fun y => fq_one (P y) J2 (hL y) C j0, fun y i j h => fq_lt (P y) J2 (hL y) C j0 h, fun j => ⟨v j, ?_, fun y i k => (col_dq (P y) J2 (hL y) C j0 (Ae y j)).1 k i⟩, fun y j => (col_dq (P y) J2 (hL y) C j0 (Ae y j)).2, N0⟩,
    a_F hF J2 P lc gc, fun j y => a_pos (P y) J2 j, lc, P, back hF J2 P lc gc j0 hL C⟩
  -- the flag is a flag of the faces of the table: each set of L_j is the common set of facets
  obtain ⟨φ, h1, h2, h3⟩ := C j
  obtain ⟨y⟩ := ‹Nonempty S›
  exact ⟨φ, fun i => face_fcs ((Fm j).pol y) ((Fm j).tab y) ((fc j y _).2 (h1 i)), h2, h3⟩

end PT4.Dg
