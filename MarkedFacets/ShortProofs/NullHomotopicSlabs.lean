/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MarkedFacetSteps.NullHomotopic
import Library.MarkedFacetSteps.SlabRules

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. A : S → GL_3(R) is explicit and homotopic to one constant. Then there is a model θ : S' → S such that (A ∘ θ)B ~ B on S'.

The homotopy. By the step on semialgebraic homotopies the homotopy can be taken semialgebraic; if S is closed and not compact this uses a theorem on
semialgebraic homotopies, see below. The sign of det A does not change along it, so it is one sign ρ. Let Q = diag(1, 1, ρ), an algebraic orthogonal
matrix. The map Q^(-1)A has positive determinant and is homotopic to a constant with positive determinant, so to 1.

Gram and Schmidt (`good_of_null`). Write Q^(-1)A = R U with R in SO(3) and U upper triangular with positive diagonal. Both are explicit, because the
lengths are square roots of positive explicit functions. The same step applied along the homotopy gives a homotopy in SO(3) from R to a constant, and
so to 1.

Small steps. The step on finitely many small steps cuts the homotopy into a chain 1 = w_0, w_1, …, w_n = R of semialgebraic maps to SO(3) with
consecutive distances at most δ. Keep the two ends, and approximate the maps between them within δ by explicit rotations, on one model: approximate
the entries as in Step 7.c(b) and apply Gram and Schmidt again, which is uniformly continuous near SO(3). So we may assume that all w_i are explicit.

Factors (`good_steps`). Now A = Q (∏ w_i^(-1) w_(i+1)) U, for i = 0, …, n - 1. Each factor w_i^(-1) w_(i+1) is within 3δ of 1. So for small δ its
leading minors are positive, and elimination writes it as a product of explicit shears and one positive diagonal matrix. The same holds for U.

Slabs (`Good`, `Good.mul`, `good_prod`). Let N be one of these factors. Then B ~ NB, by Step 9.d(b), (c); for the constant Q it is Step 9.d(a). If M
is the product of the factors before it, then Step 9.a(a) gives MB ~ MNB. If B ~ MB is known, Step 9.a(c) joins the two: B ~ MNB. By induction B ~ AB.
Step 9.a(b) reverses it: AB ~ B.

=== STATEMENTS
* null_homotopic_changes_short : S is a closed non-empty basic set and A an explicit map to GL_3(R) that is homotopic to a constant by a continuous
  homotopy. First part: under the hypothesis `BCR937` there is a model θ of S on which the image A(θ y)B of the cube is related to the cube. Second
  part: for compact S the same without this hypothesis. This is the statement of the paper. `BCR937` is Corollary 9.3.7 with Proposition 5.2.3 of Bochnak, Coste and Roy,
  Real Algebraic Geometry (1998), which the paper cites at this place: a closed semialgebraic set S has a compact semialgebraic subset onto which it
  deforms. The hypothesis asks for less than the book gives, because the points of the subset need not stay fixed; it is not proved here. Difference
  in the proof: the text takes for Q the orthogonal part of the constant end of the homotopy; here Q is diag(1, 1, 1) or diag(1, 1, -1), with the same
  sign of the determinant, which is enough because GL_3(R) has two components. Used from the library: the steps on semialgebraic homotopies, on small
  steps and on approximation, and Steps 9.a and 9.d.
-/

open Module Matrix unitInterval

namespace MarkedFacetsShort.NullHomotopicSlabs

open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls Expl CD CDT SO3 NullS nullS_iff basic_dn)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jo (gs_mem)
open PT4.Jf (M3 NullG Rg cr_q c_rg gs_split lmin_nhds)

/-! ### Slabs of the factors, transported and joined -/

section chain

variable {S : Type} {F : Set (S → ℝ)}

/-- the image of the cube under an explicit invertible matrix is a body -/
theorem cube_body (hF : FunCls F) {A : S → M3} (Ar : ∀ i j, (fun y => A y i j) ∈ F) (A0 : ∀ y, (A y).det ≠ 0) : Body F fun y v => A y *ᵥ cube v := by
  have e1 : ∀ y v, hat (A y *ᵥ cube v) = (1 : ℝ) • affE (A0 y) (hat (cube v)) := fun y v => by rw [one_smul]; rfl
  refine ⟨fun y => poly_of_hat (hp_equiv (affE (A0 y)) (fun _ => one_pos) (e1 y) (hp_hat cube_poly)), fun y z Z => ?_, fun v => cv_mulVec hF Ar fun i => hF.con _ (cube_alg v i)⟩
  rw [show (Equiv.refl _) '' Z = Z by simp, ← fc_hat, ← fc_hat, fc_equiv (affE (A0 y)) (fun _ => one_pos) (e1 y), fc_equiv (affE (A0 z)) (fun _ => one_pos) (e1 z)]

/-- explicit entries, invertible, and a slab from the cube to its image -/
def Good (F : Set (S → ℝ)) (M : S → M3) : Prop := (∀ i j, (fun y => M y i j) ∈ F) ∧ (∀ y, (M y).det ≠ 0) ∧ Rel F (fun _ : S => cube) fun y v => M y *ᵥ cube v

/-- ONE LINK: the slab of the factor N is transported by the preceding product M and joined to the slab of M -/
theorem Good.mul (hF : FunCls F) [Nonempty S] {M N : S → M3} (h : Good F M) (k : Good F N) : Good F fun y => M y * N y := by
  obtain ⟨m1, m2, m3⟩ := h
  obtain ⟨n1, n2, n3⟩ := k
  have e : ∀ i j, (fun y => (M y * N y) i j) ∈ F := fun i j => by
    simp only [Matrix.mul_apply]
    exact cls_sum hF Finset.univ (fun k y => M y i k * N y k j) fun k _ => hF.mul _ (m1 i k) _ (n1 k j)
  have d : ∀ y, (M y * N y).det ≠ 0 := fun y => by rw [det_mul]; exact mul_ne_zero (m2 y) (n2 y)
  have B0 := body_const hF cube_poly cube_alg
  have t := (rules_for_slabs hF B0 B0 (cube_body hF n1 n2)).1 n3 M (fun _ => 1) (fun _ => 0) (fun _ => 0) m1 m2 (cls_one hF) (fun _ => one_pos) (fun _ => cls_zero hF) fun _ => cls_zero hF
  simp only [one_smul, add_zero, mulVec_mulVec] at t
  exact ⟨e, d, (rules_for_slabs hF B0 (cube_body hF m1 m2) (cube_body hF e d)).2.2.1 m3 t⟩

/-- the constant matrices of Step 9.d -/
theorem good_con (hF : FunCls F) [Nonempty S] {K : M3} (ka : ∀ i j, IsAlgebraic ℚ (K i j)) (kd : K.det ≠ 0) : Good F fun _ => K := by
  have r : ∀ i j, (fun _ : S => K i j) ∈ F := fun i j => hF.con _ (ka i j)
  refine ⟨r, fun _ => kd, (single_matrices hF).1 _ _ _ _ cube_poly ((cube_body hF r fun _ => kd).poly (Classical.arbitrary S)) cube_alg fun v i => ?_⟩
  show IsAlgebraic ℚ (∑ j, K i j * cube v j)
  rw [Fin.sum_univ_three]
  exact (((ka i 0).mul (cube_alg v 0)).add ((ka i 1).mul (cube_alg v 1))).add ((ka i 2).mul (cube_alg v 2))

/-- a finite product of constants, positive diagonal matrices and shears has a slab: join the transported slabs of the factors -/
theorem good_prod (hF : FunCls F) [Nonempty S] {M : S → M3} (h : EProd F M) : Good F M := by
  induction h with
  | one => exact good_con hF (fun i j => by rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]) (by simp)
  | con K ka kd _ ih => exact ih.mul hF (good_con hF ka kd)
  | dia t tr t0 _ ih =>
    refine ih.mul hF ⟨fun i j => ?_, fun y => ?_, (single_matrices hF).2.1 t tr t0⟩
    · by_cases q : i = j
      · subst q; simpa only [diagonal_apply_eq] using tr i
      · simpa only [diagonal_apply_ne _ q] using cls_zero hF
    · rw [det_diagonal]; exact (Finset.prod_pos fun i _ => t0 y i).ne'
  | ele i j ij f fr _ ih =>
    refine ih.mul hF ⟨fun a b => ?_, fun y => by rw [det_transvection_of_ne i j ij]; exact one_ne_zero, (single_matrices hF).2.2 i j ij f fr⟩
    by_cases q : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := q
      have : (fun y => transvection i j (f y) i j) = f := by funext y; simp [transvection, ij]
      rw [this]; exact fr
    · have : (fun y => transvection i j (f y) a b) = fun _ => (1 : M3) a b := by funext y; simp [transvection, Matrix.single_apply_of_ne _ _ _ _ _ q]
      rw [this]; by_cases r : a = b
      · subst r; simpa only [one_apply_eq] using cls_one hF
      · simpa only [one_apply_ne r] using cls_zero hF

/-- the product of the quotients w_i⁻¹ w_(i+1) of a chain that starts at 1 is its last map; each quotient has positive leading minors, so elimination factors it -/
theorem good_steps (hF : FunCls F) [Nonempty S] {n : ℕ} {w : ℕ → S → SO3} (r : ∀ k ≤ n, ∀ i j, (fun y => (w k y).1 i j) ∈ F) (w0 : ∀ y, w 0 y = 1) (st : ∀ k < n, ∀ y, LMin ((w k y)⁻¹ * w (k + 1) y).1) : ∀ k ≤ n, Good F fun y => (w k y).1 := by
  intro k
  induction k with
  | zero => intro _; simpa [w0] using good_prod hF (EProd.one (F := F))
  | succ k ih =>
    intro hk
    have q : Good F fun y => ((w k y)⁻¹ * w (k + 1) y).1 := good_prod hF (eprod_lu hF (fun i j => by
      have e : (fun y => ((w k y)⁻¹ * w (k + 1) y).1 i j) = fun y => ∑ m, (w k y).1 m i * (w (k + 1) y).1 m j := funext fun y => by
        show ((w k y)⁻¹.1 * (w (k + 1) y).1) i j = _
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun m _ => by rw [PT4.Jf.inv_ent]
      rw [e]
      exact cls_sum hF Finset.univ (fun m y => (w k y).1 m i * (w (k + 1) y).1 m j) fun m _ => hF.mul _ (r k (by omega) m i) _ (r (k + 1) hk m j)) fun y => st k (by omega) y)
    have := (ih (by omega)).mul hF q
    have e : (fun y => (w k y).1 * ((w k y)⁻¹ * w (k + 1) y).1) = fun y => (w (k + 1) y).1 := funext fun y => by
      show (w k y * ((w k y)⁻¹ * w (k + 1) y)).1 = _
      rw [mul_inv_cancel_left]
    rwa [e] at this

end chain

/-! ### The factorization A = Q (product of the quotients) U -/

section null

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- the algebraic orthogonal constant Q: 1 or the reflection diag(1, 1, -1) -/
def Qc (ρ : ℝ) : M3 := diagonal ![1, 1, ρ]

theorem qc_sq {ρ : ℝ} (h : ρ * ρ = 1) : Qc ρ * Qc ρ = 1 := by
  rw [Qc, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp [h]

theorem qc_det (ρ : ℝ) : (Qc ρ).det = ρ := by rw [Qc, det_diagonal]; simp [Fin.prod_univ_three]

theorem qc_alg {ρ : ℝ} (h : IsAlgebraic ℚ ρ) (i j : Fin 3) : IsAlgebraic ℚ (Qc ρ i j) := by
  rw [Qc, diagonal_apply]; split_ifs
  · fin_cases i; exacts [isAlgebraic_one, isAlgebraic_one, h]
  · exact isAlgebraic_zero

/-- entries of Q⁻¹ M -/
theorem qc_cls {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {ρ : ℝ} (h : IsAlgebraic ℚ ρ) {M : S → M3} (hM : ∀ i j, (fun y => M y i j) ∈ F) (i j : Fin 3) : (fun y => (Qc ρ * M y) i j) ∈ F := by
  simp only [Matrix.mul_apply]
  exact cls_sum hF Finset.univ (fun k y => Qc ρ i k * M y k j) fun k _ => hF.mul _ (hF.con _ (qc_alg h i k)) _ (hM k j)

/-- A = Q (∏ w_i⁻¹ w_(i+1)) U: Gram and Schmidt for Q⁻¹ A give a map R' = w_n to SO(3) and an upper triangular U; a null homotopy of R' gives the chain of small explicit steps -/
theorem good_of_null [Nonempty (Basic E H)] (cl : IsClosed (Basic E H)) {A : Basic E H → M3} (hA : ∀ i j, Expl E H fun y => A y i j) {ρ : ℝ} (ra : IsAlgebraic ℚ ρ) (rr : ρ * ρ = 1) (sg : ∀ y, 0 < ρ * (A y).det)
    (NR : ∀ R : C(Basic E H, SO3), (∀ y, (R y).1 = Rg (Qc ρ * A y)) → NullS R) : Good {f | Expl E H f} A := by
  have hF := expl_cls E H
  have hB : ∀ i j, (fun y => (Qc ρ * A y) i j) ∈ {f | Expl E H f} := qc_cls hF ra hA
  have dB : ∀ y, 0 < (Qc ρ * A y).det := fun y => by rw [det_mul, qc_det]; exact sg y
  have eR := c_rg hF hB fun y => (dB y).ne'
  let R : C(Basic E H, SO3) := ⟨fun y => ⟨Rg (Qc ρ * A y), gs_mem (cr_q (dB y).ne')⟩, ent_cont fun i j => PT4.Jl.expl_cont (eR i j)⟩
  obtain ⟨n, w, w1, w2, w3, w4⟩ := PT4.Jc.sm_of PT4.Jg.stepU PT4.Jg.explSO PT4.Jg.compactSteps PT4.Jx.approx cl R eR (NR R fun _ => rfl) _ lmin_nhds
  have P1 : Good {f | Expl E H f} fun y => Rg (Qc ρ * A y) := by
    have := good_steps hF (fun k hk i j => w1 k hk i j) w2 (fun k hk y => w4 k hk y) n le_rfl
    have e : (fun y => (w n y).1) = fun y => Rg (Qc ρ * A y) := funext fun y => by rw [w3]; rfl
    rwa [e] at this
  have o1 : diagonal ![1, 1, (1 : ℝ)] = (1 : M3) := by rw [← diagonal_one]; congr 1; funext i; fin_cases i <;> rfl
  have sp := fun y => gs_split (dB y).ne' (ρ := 1) (by rw [one_mul]; exact dB y)
  have P2 : Good {f | Expl E H f} fun y => (Rg (Qc ρ * A y))ᵀ * (Qc ρ * A y) := good_prod hF (eprod_lu hF (fun i j => by
    simp only [Matrix.mul_apply (M := (Rg _)ᵀ), transpose_apply]
    exact cls_sum hF Finset.univ (fun k y => Rg (Qc ρ * A y) k i * (Qc ρ * A y) k j) fun k _ => hF.mul _ (eR k i) _ (hB k j)) fun y => by
      have := (sp y).2; rwa [o1, Matrix.one_mul] at this)
  have P := (good_con hF (qc_alg ra) (by rw [qc_det]; rintro rfl; simp at rr)).mul hF (P1.mul hF P2)
  have e : (fun y => Qc ρ * (Rg (Qc ρ * A y) * ((Rg (Qc ρ * A y))ᵀ * (Qc ρ * A y)))) = A := funext fun y => by
    rw [← (sp y).1, ← Matrix.mul_assoc, qc_sq rr, Matrix.one_mul]
  rwa [e] at P

omit [Fintype s] in
/-- the sign of a constant matrix, with the sign of the determinant along a homotopy -/
theorem sign_ex [Nonempty (Basic E H)] {A : Basic E H → M3} {K : M3} (k0 : K.det ≠ 0) (sg : ∀ y, 0 < K.det * (A y).det) : ∃ ρ : ℝ, IsAlgebraic ℚ ρ ∧ ρ * ρ = 1 ∧ ∀ y, 0 < ρ * (A y).det := by
  rcases lt_or_gt_of_ne k0 with k | k
  · exact ⟨-1, isAlgebraic_one.neg, by norm_num, fun y => by have := neg_of_mul_pos_right (sg y) k.le; linarith⟩
  · exact ⟨1, isAlgebraic_one, by norm_num, fun y => by have := pos_of_mul_pos_right (sg y) k.le; linarith⟩

/-- **Step 9.f.** -/
theorem null_homotopic_changes_short (cl : IsClosed (Basic E H)) (ne : (Basic E H).Nonempty) (A : Basic E H → M3) (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (N : NullG {g : I × Basic E H → ℝ | Continuous g} A) :
    (PL.M5.BCR937 → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) ∧
    (IsCompact (Basic E H) → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) := by
  have : Nonempty (Basic E H) := ne.to_subtype
  have hF := expl_cls E H
  have fin : Good {f | Expl E H f} A → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube := fun h =>
    ⟨s, inferInstance, E, H, Homeomorph.refl _, fun i => PT4.Fp.Reg.coord i, (rules_for_slabs hF (body_const hF cube_poly cube_alg) (body_const hF cube_poly cube_alg) (cube_body hF h.1 h.2.1)).2.1 h.2.2⟩
  refine ⟨fun B => fin ?_, fun hc => fin ?_⟩
  · obtain ⟨K, Ho, h1, h2, h3, h4⟩ := homotopies_of_BCR B cl A (fun i j => PT4.Jc.expl_cd (hA i j)) A0 N
    have k0 : K.det ≠ 0 := by rw [← h3 (Classical.arbitrary _)]; exact h2 _
    obtain ⟨ρ, ra, rr, sg⟩ := sign_ex k0 (PT4.Jf.null_sign (G := CDT (Basic E H)) (fun f hf => And.left hf) h1 h2 h3 h4)
    have r0 : ρ ≠ 0 := by rintro rfl; simp at rr
    have q0 : ∀ {M : M3}, M.det ≠ 0 → (Qc ρ * M).det ≠ 0 := fun h => by rw [det_mul, qc_det]; exact mul_ne_zero r0 h
    refine good_of_null cl hA ra rr sg fun R hR => (nullS_iff (basic_dn E H)).2 ⟨⟨Rg (Qc ρ * K), gs_mem (cr_q (q0 k0))⟩, fun x => ⟨Rg (Qc ρ * Ho x), gs_mem (cr_q (q0 (h2 x)))⟩, c_rg (PT4.Jc.cdt_cls _) (qc_cls (PT4.Jc.cdt_cls _) ra h1) fun x => q0 (h2 x), fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
    · show Rg (Qc ρ * Ho (0, y)) = _; rw [h3]
    · show Rg (Qc ρ * Ho (1, y)) = _; rw [h4, hR]
  · obtain ⟨K, Ho, h1, h2, h3, h4⟩ := N
    have k0 : K.det ≠ 0 := by rw [← h3 (Classical.arbitrary _)]; exact h2 _
    obtain ⟨ρ, ra, rr, sg⟩ := sign_ex k0 (PT4.Jf.null_sign (fun f hf => hf) h1 h2 h3 h4)
    have r0 : ρ ≠ 0 := by rintro rfl; simp at rr
    have q0 : ∀ {M : M3}, M.det ≠ 0 → (Qc ρ * M).det ≠ 0 := fun h => by rw [det_mul, qc_det]; exact mul_ne_zero r0 h
    refine good_of_null cl hA ra rr sg fun R hR => PT4.Jc.nullS_compact hc R (fun i j => by simp only [hR]; exact c_rg hF (qc_cls hF ra hA) (fun y => q0 (A0 y)) i j) ?_
    have e1 := c_rg (cont_cls _) (qc_cls (cont_cls _) ra h1) fun x => q0 (h2 x)
    have f1 : (ContinuousMap.const (Basic E H) (⟨Rg (Qc ρ * K), gs_mem (cr_q (q0 k0))⟩ : SO3)).Homotopic R :=
      ⟨⟨⟨fun x => ⟨Rg (Qc ρ * Ho x), gs_mem (cr_q (q0 (h2 x)))⟩, ent_cont e1⟩, fun y => Subtype.ext (congrArg (fun M => Rg (Qc ρ * M)) (h3 y)), fun y => Subtype.ext ((congrArg (fun M => Rg (Qc ρ * M)) (h4 y)).trans (hR y).symm)⟩⟩
    exact ⟨_, f1.symm⟩

end null

end MarkedFacetsShort.NullHomotopicSlabs
