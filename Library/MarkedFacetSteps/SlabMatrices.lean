/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SlabCuts
public import Library.TwoFacetsJoint.If

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
single_matrices. By the step to a tetrahedron each body D is joined to the tetrahedron of a corner a; b₁, b₂, b₃ of D. So D ~ D' follows if the two tetrahedra are joined. Let the frames (b_i - a) be the columns of the matrices R and R'. a move of all vertices to one of them by positive multiples is a cut of a tetrahedron, and each of the three kinds is a finite chain of such moves, exchanges of names and translations. (a) R and R' are constant with algebraic entries, so take M = R⁻¹ R'. (b), (c) The body A B has the same faces as B and the frame A R at the same corner, so M = R⁻¹ A R.

null_homotopic_changes. U is such a product. The homotopy may be taken semialgebraic (st:sahom). Gram and Schmidt make a homotopy of R from it. By the finitely many small steps (st:steps) R is joined to a constant by finitely many continuous semialgebraic maps to SO(3) with small differences. On a closed S each can be approximated by an explicit map to SO(3). So R is a constant times a product of explicit matrices near 1.

Definitions. `fm`: The frame b - a, c - a, d - a, as the columns of a matrix. `cube`: The vertices of B = [-1, 1]³. `SemialgebraicHomotopies`: a continuous semialgebraic map S → GL₃(ℝ) that is homotopic to one constant by a continuous homotopy is also homotopic to one constant by a semialgebraic homotopy. The proof of the paper cites Bochnak, Coste, Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3 (retraction of a closed semialgebraic set to a compact one) for it.

=== STATEMENTS
* body_const : a constant body with algebraic vertices
* frame_rel : Two bodies whose corner frames differ by a product of single matrices
* const_rel : Two constant bodies with algebraic vertices
* mat_rel : a constant algebraic body and its image under a product of single matrices
* single_matrices : **Step "single matrices" (st:mat).** Note: F is any class of functions closed as the explicit functions are, S any non-empty set. The constant bodies in (a) are any 3-polytopes with real algebraic vertex coordinates, with any names. `cube` lists the 8 vertices of B; A B has the vertices A v. The matrix in (c) is `transvection i j f`, that is 1 + f E_ij, i ≠ j. The proof is not the one of the paper (it does not use the hull of the two ends).
* null_homotopic_changes : **Step "null-homotopic changes" (st:null).** Note: S = `Basic E H` is a closed non-empty basic set, `Expl` are the explicit functions (built from regular functions and real algebraic constants by sums, products, inverses and roots of positive functions). `NullG {continuous} A` is: a continuous homotopy in GL₃(ℝ) from A to one constant matrix. The model of the conclusion is a closed basic set S' with a homeomorphism θ : S' → S with regular coordinates; the proof takes θ = identity, which is a model, because the functions of the slab are explicit on S already. (1) has the hypothesis `SemialgebraicHomotopies` (st:sahom for GL₃(ℝ)), which is proved for each closed S (`semialgebraic_homotopies` in `NullHomotopic.lean`). (2) has no hypothesis: S compact. (3) has no hypothesis: the homotopy is semialgebraic.
-/

/-! # Marked facet steps: slab matrices

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PaperM

open PT4.Dm (EV Pol)

open PT4.Jc (FunCls Expl CD CDT)

open PT4.Jl

open PT4.Ari (Basic)

open PT4.Jf (M3 NullG)

variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-! ## 1. Affine images and frames -/
def aff (A : Matrix (Fin 3) (Fin 3) ℝ) : EV 4 →ₗ[ℝ] EV 4 where
  toFun u := up (u 0) (A *ᵥ (Fin.tail u : EV 3))
  map_add' u v := by
    have : (Fin.tail (u + v) : EV 3) = Fin.tail u + Fin.tail v := rfl
    rw [this, mulVec_add, up_add]; rfl
  map_smul' c u := by
    have : (Fin.tail (c • u) : EV 3) = c • (Fin.tail u : EV 3) := rfl
    rw [this, mulVec_smul]; exact (up_smul c _ _).symm

theorem aff_inj {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) : Function.Injective (aff A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hu' : up (u 0) (A *ᵥ (Fin.tail u : EV 3)) = up 0 0 := hu.trans (by funext i; refine Fin.cases rfl (fun j => rfl) i)
  obtain ⟨h0, h1⟩ := up_inj hu'
  have := Matrix.eq_zero_of_mulVec_eq_zero hA h1
  rw [← up_eta (n := 3) u, h0, this]; funext i; refine Fin.cases rfl (fun j => rfl) i

noncomputable def affE {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) : EV 4 ≃ₗ[ℝ] EV 4 := LinearEquiv.ofInjectiveEndo _ (aff_inj hA)

theorem alg_inv {M : M3} (h : ∀ i j, IsAlgebraic ℚ (M i j)) (i j : Fin 3) : IsAlgebraic ℚ (M⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact (IsAlgebraic.inv (cls_det alg_cls (S := Unit) (M := fun _ => M) h)).mul (cls_adj alg_cls (S := Unit) (M := fun _ => M) h i j)

/-- a constant body with algebraic vertices -/
theorem body_const (hF : FunCls F) {w : V → EV 3} (hw : PU6.IsPolytope w) (ha : ∀ v i, IsAlgebraic ℚ (w v i)) : Body F fun _ => w :=
  ⟨fun _ => hw, fun _ _ Z => by simp, fun v i => hF.con _ (ha v i)⟩

/-- the frame b - a, c - a, d - a, as the columns of a matrix -/
def fm {W : Type} (w : W → EV 3) (a b c d : W) : M3 := Matrix.of fun i j => w ((![b, c, d] : Fin 3 → W) j) i - w a i

theorem fm_det (hF : FunCls F) {Φ : Type} [Fintype Φ] {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F (fun y v => hat (D y v)) l Z) {a b1 b2 b3 : V} {A0 A1 : Φ} (C : Cor Z a b1 b2 b3 A0 A1) (y : S) : (fm (D y) a b1 b2 b3).det ≠ 0 := fun q => by
  obtain ⟨G, -⟩ := slab_corner hF (h1_cv hF) P (fun y v => hat_h _) C
  let bb : Fin 3 → V := ![b1, b2, b3]
  obtain ⟨z, z0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
  have hz' : ∀ j, z ⬝ᵥ D y (bb j) = z ⬝ᵥ D y a := fun j => by
    have : z ⬝ᵥ (fun i => D y (bb j) i - D y a i) = 0 := congrFun hz j
    rw [← sub_eq_zero, ← dotProduct_sub]; exact this
  have := G.sp y (up (-(z ⬝ᵥ D y a)) z) fun t => by
    refine Fin.cases ?_ (fun j => ?_) t
    · show up _ _ ⬝ᵥ hat (D y a) = 0; rw [hat, up_dot]; ring
    · have : (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) j.succ = hat (D y (bb j)) := by fin_cases j <;> rfl
      show up _ _ ⬝ᵥ (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) j.succ = 0
      rw [this, hat, up_dot, hz']; ring
  have e0 : up (-(z ⬝ᵥ D y a)) z = up 0 0 := this.trans (by funext i; refine Fin.cases rfl (fun j => rfl) i)
  exact z0 (up_inj e0).2

theorem cfr_eq (y : S) (a b c d : V) (j : Fin 3) : cfr (fun _ : S => h1) (fun y v => hat (D y v)) a b c d y j = up 0 fun i => fm (D y) a b c d i j := by
  have n : ∀ p, nrm h1 (hat p) = hat p := fun p => by rw [nrm, h1_hat, inv_one, one_smul]
  have e : ∀ p q : EV 3, hat p - hat q = up 0 (p - q) := fun p q => by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · show (1 : ℝ) - 1 = 0; ring
    · rfl
  fin_cases j
  · show nrm h1 (hat (D y b)) - nrm h1 (hat (D y a)) = _; rw [n, n, e]; rfl
  · show nrm h1 (hat (D y c)) - nrm h1 (hat (D y a)) = _; rw [n, n, e]; rfl
  · show nrm h1 (hat (D y d)) - nrm h1 (hat (D y a)) = _; rw [n, n, e]; rfl

/-- two bodies whose corner frames differ by a product of single matrices -/
theorem frame_rel (hF : FunCls F) [Nonempty V] {Φ Φ' : Type} [Fintype Φ] [Fintype Φ'] {l : S → Φ → EV 4} {Z : Φ → V → Prop} {l' : S → Φ' → EV 4} {Z' : Φ' → V' → Prop} (P : Fam F (fun y v => hat (D y v)) l Z) (P' : Fam F (fun y v => hat (D' y v)) l' Z')
    {a b c d : V} {A0 A1 : Φ} (C : Cor Z a b c d A0 A1) {a' b' c' d' : V'} {A0' A1' : Φ'} (C' : Cor Z' a' b' c' d' A0' A1') {M : S → M3} (hM : EProd F M) (e : ∀ y, fm (D' y) a' b' c' d' = fm (D y) a b c d * M y) : Rel F D D' := by
  refine Rel.of hF (slab_frame hF (h1_cv hF) P (fun y v => hat_h _) P' (fun y v => hat_h _) C C' hM ?_)
  funext y j
  rw [cfr_eq, e]
  simp only [bm, cfr_eq, up_smul]
  funext i
  rw [Finset.sum_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [up]
  · show (fm (D y) a b c d * M y) k j = ∑ x, M y x j * fm (D y) a b c d k x
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- two constant bodies with algebraic vertices -/
theorem const_rel (hF : FunCls F) [Nonempty S] {w : V → EV 3} {w' : V' → EV 3} (hw : PU6.IsPolytope w) (hw' : PU6.IsPolytope w') (ha : ∀ v i, IsAlgebraic ℚ (w v i)) (ha' : ∀ v i, IsAlgebraic ℚ (w' v i)) : Rel F (fun _ : S => w) fun _ => w' := by
  have y0 : S := Classical.arbitrary S
  have hV := poly_ne hw
  have hV' := poly_ne hw'
  obtain ⟨Φ, _, l, Z, P⟩ := (body_const hF hw ha).famx hF
  obtain ⟨Φ', _, l', Z', P'⟩ := (body_const hF hw' ha').famx hF
  obtain ⟨A0, hA⟩ := fac_ne (Pol.sw (P.pol y0)) (by norm_num) (Classical.arbitrary V)
  obtain ⟨A0', hA'⟩ := fac_ne (Pol.sw (P'.pol y0)) (by norm_num) (Classical.arbitrary V')
  rw [dotProduct_comm] at hA hA'
  obtain ⟨b, c, d, A1, C⟩ := cor_ex P ((P.tab y0 _ _).1 hA)
  obtain ⟨b', c', d', A1', C'⟩ := cor_ex P' ((P'.tab y0 _ _).1 hA')
  have d1 := fm_det hF P C y0
  have d2 := fm_det hF P' C' y0
  have a1 : ∀ i j, IsAlgebraic ℚ (fm w (Classical.arbitrary V) b c d i j) := fun i j => (ha _ _).sub (ha _ _)
  have a2 : ∀ i j, IsAlgebraic ℚ (fm w' (Classical.arbitrary V') b' c' d' i j) := fun i j => (ha' _ _).sub (ha' _ _)
  have E1 := (EProd.con (F := F) _ (alg_inv a1) (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 d1)).ne_zero EProd.one).con _ a2 d2
  refine frame_rel hF P P' C C' E1 fun y => ?_
  simp only [one_mul]
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 d1), one_mul]

/-- a constant algebraic body and its image under a product of single matrices -/
theorem mat_rel (hF : FunCls F) [Nonempty S] {w : V → EV 3} (hw : PU6.IsPolytope w) (ha : ∀ v i, IsAlgebraic ℚ (w v i)) {A : S → M3} (hA : EProd F A) (Ar : ∀ i j, (fun y => A y i j) ∈ F) (A0 : ∀ y, (A y).det ≠ 0) :
    Rel F (fun _ : S => w) fun y v => A y *ᵥ w v := by
  have y0 : S := Classical.arbitrary S
  have hV := poly_ne hw
  have B := body_const hF hw ha
  obtain ⟨L, hL⟩ := B.list
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  obtain ⟨l, P⟩ := B.fam hF hL
  have e1 : ∀ y v, hat (A y *ᵥ w v) = (1 : ℝ) • affE (A0 y) (hat (w v)) := fun y v => by rw [one_smul]; rfl
  have B' : Body F fun y v => A y *ᵥ w v := by
    refine ⟨fun y => poly_of_hat (hp_equiv (affE (A0 y)) (fun _ => one_pos) (e1 y) (hp_hat hw)), fun y z Z => ?_, fun v => cv_mulVec hF Ar (B.expl v)⟩
    rw [show (Equiv.refl V) '' Z = Z by simp, ← fc_hat, ← fc_hat, fc_equiv (affE (A0 y)) (fun _ => one_pos) (e1 y), fc_equiv (affE (A0 z)) (fun _ => one_pos) (e1 z)]
  obtain ⟨l', P'⟩ := B'.fam hF (L := L) fun y Z => (fc_equiv (affE (A0 y)) (fun _ => one_pos) (e1 y) Z).trans (hL y Z)
  obtain ⟨A2, hA2⟩ := fac_ne (Pol.sw (P.pol y0)) (by norm_num) (Classical.arbitrary V)
  rw [dotProduct_comm] at hA2
  obtain ⟨b, c, d, A1, C⟩ := cor_ex P ((P.tab y0 _ _).1 hA2)
  have d1 := fm_det hF P C y0
  have a1 : ∀ i j, IsAlgebraic ℚ (fm w (Classical.arbitrary V) b c d i j) := fun i j => (ha _ _).sub (ha _ _)
  have E1 := ((EProd.con (F := F) _ (alg_inv a1) (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 d1)).ne_zero EProd.one).mul hA).con _ a1 d1
  refine frame_rel hF P P' C C E1 fun y => ?_
  simp only [one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 d1), one_mul]
  ext i j
  rw [Matrix.mul_apply]
  show (A y *ᵥ w _) i - (A y *ᵥ w _) i = ∑ k, A y i k * (w _ k - w _ k)
  simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-! ## 2. The cube -/
/-- the vertices of B = [-1, 1]³ -/
def cube (v : Fin 3 → Bool) : EV 3 := fun i => cond (v i) 1 (-1)

theorem cube_alg (v i) : IsAlgebraic ℚ (cube v i) := by
  unfold cube; cases v i
  · exact (isAlgebraic_one).neg
  · exact isAlgebraic_one

theorem cube_poly : PU6.IsPolytope cube := by
  refine poly_of_hat ⟨span_top fun q hq => ?_, ⟨PT4.Dm.vd h1, fun v => hat_h _⟩, fun v => ⟨PT4.Dm.vd (up 3 (-cube v)), ?_, fun w hw => ?_⟩⟩
  · have e : ∀ v, q 0 + (q 1 * cube v 0 + q 2 * cube v 1 + q 3 * cube v 2) = 0 := fun v => by
      have := hq v
      rw [← up_eta (n := 3) q, hat, up_dot, mul_one] at this
      simp only [dotProduct, Fin.sum_univ_three] at this; exact this
    have e0 := e ![true, true, true]
    have e1 := e ![false, true, true]
    have e2 := e ![true, false, true]
    have e3 := e ![true, true, false]
    have e4 := e ![false, false, false]
    simp [cube] at e0 e1 e2 e3 e4
    funext i; fin_cases i
    · show q 0 = 0; linarith
    · show q 1 = 0; linarith
    · show q 2 = 0; linarith
    · show q 3 = 0; linarith
  · show up 3 (-cube v) ⬝ᵥ up 1 (cube v) = 0
    rw [up_dot]; simp only [dotProduct, Fin.sum_univ_three, Pi.neg_apply, cube]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> norm_num
  · show 0 < up 3 (-cube v) ⬝ᵥ up 1 (cube w)
    rw [up_dot]
    have t : ∀ i, 0 ≤ 1 - cube v i * cube w i := fun i => by unfold cube; cases v i <;> cases w i <;> norm_num
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have s : 0 < ∑ i, (1 - cube v i * cube w i) := Finset.sum_pos' (fun i _ => t i) ⟨i, Finset.mem_univ i, by unfold cube; revert hi; cases v i <;> cases w i <;> norm_num⟩
    have : (-cube v) ⬝ᵥ cube w = -∑ i, cube v i * cube w i := by simp [dotProduct]
    rw [this]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at s
    norm_num at s ⊢; linarith

/-- **Step "single matrices" (st:mat).**
SOURCE: In words: let B = [-1, 1]³.
(a) Any two constant bodies with real algebraic vertices are related by ~.
(b) B ~ A B for A = diag(a₁, a₂, a₃) with explicit a_i > 0.
HAND PROOF. By the step to a tetrahedron each body D is joined to the tetrahedron of a corner a; b₁, b₂, b₃ of D. So D ~ D' follows if the two tetrahedra are joined.
Let the frames (b_i - a) be the columns of the matrices R and R'. a move of all vertices to one of them by positive multiples is a cut of a tetrahedron, and each of the three kinds is a finite chain of
such moves, exchanges of names and translations. (a) R and R' are constant with algebraic entries, so take M = R⁻¹ R'. (b), (c) The body A B has the same faces as
B and the frame A R at the same corner, so M = R⁻¹ A R.
FIDELITY. F is any class of functions closed as the explicit functions are, S any non-empty set. The constant bodies in (a) are any 3-polytopes with
real algebraic vertex coordinates, with any names. `cube` lists the 8 vertices of B; A B has the vertices A v. The matrix in (c) is `transvection i j f`, that is 1 + f E_ij, i ≠ j. The proof is not the
one of the paper (it does not use the hull of the two ends). -/
theorem single_matrices (hF : FunCls F) [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel F (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, CV F a → (∀ y i, 0 < a y i) → Rel F (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ F, Rel F (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v := by
  refine ⟨fun V V' _ _ w w' hw hw' ha ha' => const_rel hF hw hw' ha ha', fun a ar a0 => ?_, fun i j ij f fr => ?_⟩
  · have := EProd.dia (F := F) a ar a0 EProd.one
    simp only [one_mul] at this
    refine mat_rel hF cube_poly cube_alg this (fun i j => ?_) fun y => ?_
    · by_cases q : i = j
      · subst q; simpa only [diagonal_apply_eq] using ar i
      · simpa only [diagonal_apply_ne _ q] using cls_zero hF
    · rw [det_diagonal]; exact (Finset.prod_pos fun i _ => a0 y i).ne'
  · have := EProd.ele (F := F) i j ij f fr EProd.one
    simp only [one_mul] at this
    refine mat_rel hF cube_poly cube_alg this (fun a b => ?_) fun y => by rw [det_transvection_of_ne i j ij]; exact one_ne_zero
    by_cases q : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := q
      have : (fun y => transvection i j (f y) i j) = f := by funext y; simp [transvection, ij]
      rw [this]; exact fr
    · have : (fun y => transvection i j (f y) a b) = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by funext y; simp [transvection, Matrix.single_apply_of_ne _ _ _ _ _ q]
      rw [this]; by_cases r : a = b
      · subst r; simpa only [one_apply_eq] using cls_one hF
      · simpa only [one_apply_ne r] using cls_zero hF

section null

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- a continuous semialgebraic map S → GL₃(ℝ) that is
homotopic to one constant by a continuous homotopy is also homotopic to one constant by a semialgebraic homotopy. The proof of the paper cites Bochnak, Coste, Roy, Real Algebraic
Geometry, Corollary 9.3.7 with Proposition 5.2.3 (retraction of a closed semialgebraic set to a compact one) for it. -/
def SemialgebraicHomotopies (E H : Finset (MvPolynomial s ℚ)) : Prop :=
  ∀ f : Basic E H → M3, (∀ i j, (fun y => f y i j) ∈ CD (Basic E H)) → (∀ y, (f y).det ≠ 0) → NullG {g : I × Basic E H → ℝ | Continuous g} f → NullG (CDT (Basic E H)) f

theorem null_rel [Nonempty (Basic E H)] {A : Basic E H → M3} (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (hP : EProd {f | Expl E H f} A) :
    Rel {f | Expl E H f} (fun y v => A y *ᵥ cube v) fun _ => cube := by
  obtain ⟨W, _, X, i, i', Q⟩ := mat_rel (expl_cls E H) cube_poly cube_alg hP hA A0
  exact ⟨W, inferInstance, _, i', i, Q.swap⟩

/-- **Step "null-homotopic changes" (st:null).**
SOURCE: In words: let A : S → GL₃(ℝ) be explicit and homotopic to one constant. Then
there is a model θ : S' → S such that (A ∘ θ) B ~ B on S'.
HAND PROOF. U is such a product. The homotopy may be taken semialgebraic (st:sahom). Gram and Schmidt make a homotopy of R from it. By the finitely
many small steps (st:steps) R is joined to a constant by finitely many continuous semialgebraic maps to SO(3) with small differences. On a closed S each can be approximated by an explicit map to SO(3). So
R is a constant times a product of explicit matrices near 1.
FIDELITY. S = `Basic E H` is a closed non-empty basic set, `Expl` are the explicit functions (built from regular functions and real algebraic constants by sums, products, inverses and roots of positive functions). `NullG {continuous} A` is: a continuous
homotopy in GL₃(ℝ) from A to one constant matrix. The model of the conclusion is a closed basic set S' with a homeomorphism θ : S' → S with regular coordinates; the proof takes θ = identity, which is a
model, because the functions of the slab are explicit on S already. (1) has the hypothesis `SemialgebraicHomotopies` (st:sahom for GL₃(ℝ)), which is proved for each closed S (`semialgebraic_homotopies` in `NullHomotopic.lean`). (2) has no hypothesis: S compact.
(3) has no hypothesis: the homotopy is semialgebraic. -/
theorem null_homotopic_changes (cl : IsClosed (Basic E H)) (ne : (Basic E H).Nonempty) (A : Basic E H → M3) (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) :
    (SemialgebraicHomotopies E H → NullG {g : I × Basic E H → ℝ | Continuous g} A →
      ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) ∧
    (IsCompact (Basic E H) → NullG {g : I × Basic E H → ℝ | Continuous g} A →
      ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) ∧
    (NullG (CDT (Basic E H)) A →
      ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) := by
  have : Nonempty (Basic E H) := ne.to_subtype
  have fin : EProd {f | Expl E H f} A → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube := fun hP =>
    ⟨s, inferInstance, E, H, Homeomorph.refl _, fun i => PT4.Fp.Reg.coord i, null_rel hA A0 hP⟩
  refine ⟨fun hS N => fin (PT4.Jf.eprod_null cl hA A0 (hS A (fun i j => PT4.Jc.expl_cd (hA i j)) A0 N)), fun hc N => fin ?_, fun N => fin (PT4.Jf.eprod_null cl hA A0 N)⟩
  obtain ⟨Kc, Ho, k1, k2, k3, k4⟩ := N
  have hF := expl_cls E H
  have k0 : Kc.det ≠ 0 := by rw [← k3 (Classical.arbitrary _)]; exact k2 _
  refine PT4.Jf.eprod_ns cl hA A0 k0 (PT4.Jf.null_sign (fun f hf => hf) k1 k2 k3 k4) fun R hR => ?_
  refine PT4.Jc.nullS_compact hc R (fun i j => by simp only [hR]; exact PT4.Jf.c_rg hF hA A0 i j) ?_
  have e1 := PT4.Jf.c_rg (cont_cls _) k1 k2
  have f1 : (ContinuousMap.const (Basic E H) (⟨PT4.Jf.Rg Kc, PT4.Jo.gs_mem (PT4.Jf.cr_q k0)⟩ : PT4.Jc.SO3)).Homotopic R :=
    ⟨⟨⟨fun x => ⟨PT4.Jf.Rg (Ho x), PT4.Jo.gs_mem (PT4.Jf.cr_q (k2 x))⟩, PT4.Jl.ent_cont e1⟩, fun y => Subtype.ext (congrArg PT4.Jf.Rg (k3 y)), fun y => Subtype.ext ((congrArg PT4.Jf.Rg (k4 y)).trans (hR y).symm)⟩⟩
  exact ⟨_, f1.symm⟩

end null

end PaperM
