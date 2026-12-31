/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Approximation
public import Library.FacetsJointCompact.GrowStep
public import Library.FacetsJointCompact.ClosedSet
public import Library.TwoFacetsJoint.If
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoPolygonsJointAll.StepNumber
public import Library.FacetsJointCompact.StartChartOver

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Tools for a bounded family over a base that is not compact.
near_crd: the coordinates embed T in a Euclidean space; Stone-Weierstrass (`near_poly`). pull_ext: `ext_move` asks for explicit functions near h_i(theta y), with an error below a positive minimum on T; take a polynomial near h_i, it gives a bounded definable function on S, and `approx` gives the explicit function. ext_back: a linear map and positive factors change no lattice. chain_of: `osc_steps` for the functions divided by the bound.

Notes on the statements. No cited theorem.

=== STATEMENTS
* near_crd, pull_ext, ext_back, chain_of : Tools for a bounded family over a base that is not compact.
-/

/-! # Facets joint bounded: pullback

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

theorem near_crd {T : Type} [TopologicalSpace T] [CompactSpace T] {s : Type} [Fintype s] {u : T → s → ℝ} (hu : Continuous u) (iu : Function.Injective u) {f : T → ℝ} (hf : Continuous f) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ p : MvPolynomial s ℚ, ∀ t, |MvPolynomial.aeval (u t) p - f t| < δ := by
  let e : T ≃ₜ Set.range u := (hu.isClosedEmbedding iu).isEmbedding.toHomeomorph
  obtain ⟨p, hp⟩ := PT4.Jg.near_poly (isCompact_range hu) (f := fun z => f (e.symm z)) (hf.comp e.symm.continuous) δ0
  refine ⟨p, fun t => ?_⟩
  have := hp (e t)
  rwa [e.symm_apply_apply] at this

theorem pull_ext {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T] {c : Type} [Fintype c] {u : T → c → ℝ} (hu : Continuous u) (iu : Function.Injective u)
    {J : Type} {V : J → Type} {l : J → T → EV 5} {g : T → ∀ j, V j → EV 5} (X : ExtM (Cn T) l g)
    {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (cl : IsClosed (Basic E H)) (θ : Basic E H → T) (hθ : ∀ i, (fun y => u (θ y) i) ∈ PT4.Jc.CD (Basic E H))
    (hg : ∀ j v, CV {f | Expl E H f} fun y => g (θ y) j v) : ∃ l', ExtM {f | Expl E H f} l' fun y => g (θ y) := by
  obtain ⟨I0, _, h, δ, h1, h2, h3, key⟩ := ext_move (PT4.Jl.cont_cls _) X
  obtain ⟨t0, -, ht0⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := T)) (show Continuous δ from h2).continuousOn
  have d0 := h3 t0
  have dm : ∀ t, δ t0 ≤ δ t := fun t => ht0 (Set.mem_univ t)
  have ex : ∀ i, ∃ p : Basic E H → ℝ, Expl E H p ∧ ∀ y, |p y - h i (θ y)| ≤ δ t0 := fun i => by
    obtain ⟨q, hq⟩ := near_crd hu iu (show Continuous (h i) from h1 i) (half_pos d0)
    have qc : Continuous fun t => MvPolynomial.aeval (u t) q := (PT4.G.aeval_cont q).comp hu
    obtain ⟨t1, -, ht1⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := T)) qc.abs.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_gt |MvPolynomial.aeval (u t1) q|
    have M0 : (0 : ℝ) < M := (abs_nonneg _).trans_lt hM
    have bd : ∀ t, |MvPolynomial.aeval (u t) q| ≤ M := fun t => (ht1 (Set.mem_univ t)).trans hM.le
    choose uc u' u1 u2 using hθ
    have cθ : Continuous fun y => u (θ y) := continuous_pi uc
    have al : IsAlgebraic ℚ ((M : ℝ)⁻¹) := (isAlgebraic_natCast M).inv
    obtain ⟨f', e1, e2⟩ := PT4.Jx.approx s E H cl (fun y => (M : ℝ)⁻¹ * MvPolynomial.aeval (u (θ y)) q) (continuous_const.mul ((PT4.G.aeval_cont q).comp cθ))
      (fun y => by rw [abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_le_iff₀ M0, mul_one]; exact bd _)
      (grf_to (basic_dn E H) ((DF.con al).mul ((DF.poly q).comp u1)) fun y => by simp only [u2]) (δ t0 / 2 / M) (by positivity)
    refine ⟨fun y => (M : ℝ) * f' y, .mul (.con (isAlgebraic_natCast M)) e1, fun y => ?_⟩
    have a1 : |(M : ℝ) * f' y - MvPolynomial.aeval (u (θ y)) q| ≤ δ t0 / 2 := by
      have := mul_le_mul_of_nonneg_left (e2 y).le M0.le
      rw [mul_div_cancel₀ _ M0.ne', ← abs_of_pos M0, ← abs_mul, abs_of_pos M0, mul_sub, ← mul_assoc, mul_inv_cancel₀ M0.ne', one_mul] at this
      exact this
    have a2 := (hq (θ y)).le
    calc _ = |((M : ℝ) * f' y - MvPolynomial.aeval (u (θ y)) q) + (MvPolynomial.aeval (u (θ y)) q - h i (θ y))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  choose p p1 p2 using ex
  exact key _ θ _ (PT4.Jl.expl_cls E H) hg p p1 fun i y => (p2 i y).trans (dm _)

theorem ext_back {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} {V : J → Type} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} {P R : S → Matrix (Fin 5) (Fin 5) ℝ} (hR : ∀ i k, (fun y => R y i k) ∈ F)
    (RP : ∀ y, R y * P y = 1) {k : S → ∀ j, V j → ℝ} (kF : ∀ j v, (fun y => k y j v) ∈ F) (k0 : ∀ y j v, 0 < k y j v) (X : ExtM F l fun y j v => k y j v • (P y *ᵥ g y j v)) : ∃ l', ExtM F l' g := by
  classical
  let _ : TopologicalSpace S := ⊤
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, Q, q1, q2, q3, q4, q5⟩ := X
  let E : (Σ j, V j) → W := fun u => e u.1 u.2
  have Ei : Function.Injective E := fun ⟨i, v⟩ ⟨j, w⟩ h => by
    by_cases ij : i = j
    · subst ij; exact congrArg _ (q4 i h)
    · exact absurd ((q3 j _).2 ⟨w, h⟩) (q5 i j ij _ ((q3 i _).2 ⟨v, rfl⟩))
  let κ : S → W → ℝ := fun y w => if h : ∃ u, w = E u then (k y h.choose.1 h.choose.2)⁻¹ else 1
  have ke : ∀ y j v, κ y (e j v) = (k y j v)⁻¹ := fun y j v => by
    have h : ∃ u, e j v = E u := ⟨⟨j, v⟩, rfl⟩
    have : h.choose = ⟨j, v⟩ := (Ei h.choose_spec).symm
    simp only [κ, dite_eq_left h]; rw [this]
  have kc : ∀ w, (fun y => κ y w) ∈ F := fun w => by
    by_cases h : ∃ u, w = E u
    · simp only [κ, dite_eq_left h]; exact hF.inv _ (kF _ _) fun y => (k0 y _ _).ne'
    · simp only [κ, dite_eq_right h]; exact hF.con 1 isAlgebraic_one
  have k0' : ∀ y w, 0 < κ y w := fun y w => by
    simp only [κ]; split_ifs
    · exact inv_pos.2 (k0 y _ _)
    · exact one_pos
  have dR : ∀ y, ((R y)ᵀ).det ≠ 0 := fun y h => by
    have := congrArg Matrix.det (RP y); rw [Matrix.det_mul, ← Matrix.det_transpose (R y), h, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨_, W, Φ, inferInstance, inferInstance, _, _, Z, e, f, PT4.Jq.Fam.scale hF (PT4.Jq.Fam.lin hF Q (B := fun y => (R y)ᵀ) (fun i j => hR j i) dR) kc k0', fun y j v => ?_, fun y j => rfl, q3, q4, q5⟩
  show κ y (e j v) • (x y (e j v) ᵥ* (R y)ᵀ) = _
  rw [ke, q1, vecMul_transpose, mulVec_smul, mulVec_mulVec, RP, one_mulVec, smul_smul, inv_mul_cancel₀ (k0 y j v).ne', one_smul]

theorem chain_of {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : Dn fun y => y ∈ S) {ι : Type} [Fintype ι] {f : ι → I × S → ℝ} (hf : ∀ e, f e ∈ CDT S) {M : ℕ} (M0 : 0 < M) (hb : ∀ e x, |f e x| ≤ M) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (N : ℕ) (w : ℕ → S → I), (∀ e i, (fun y => f e (w i y, y)) ∈ PT4.Jc.CD S) ∧ (∀ y, w 0 y = 0) ∧ (∀ y, w N y = 1) ∧ ∀ i < N, ∀ y e, |f e (w i y, y) - f e (w (i + 1) y, y)| ≤ δ := by
  have M0' : (0 : ℝ) < M := by exact_mod_cast M0
  choose fc f' f1 f2 using hf
  let cp : ℝ → ℝ := fun t => max 0 (min t 1)
  have cp01 : ∀ t, cp t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have cpe : ∀ t ∈ Set.Icc (0 : ℝ) 1, cp t = t := fun t ht => by simp only [cp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have cpc : Continuous cp := continuous_const.max (continuous_id.min continuous_const)
  let G : ι → (k ⊕ Unit → ℝ) → ℝ := fun q z => max (-1) (min ((M : ℝ)⁻¹ * f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) 1)
  have Gd : ∀ q, DF (G q) := fun q => by
    have h1 := (f1 q).comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ()))) (by
      rintro (i | i)
      · exact DF.crd _
      · have := (DF.rat (k := k ⊕ Unit) 0).max ((DF.crd (.inr ())).min (DF.rat 1))
        simp only [Rat.cast_zero, Rat.cast_one] at this
        exact this)
    have e' : (fun z : k ⊕ Unit → ℝ => f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) = fun z => f' q fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ())) : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [← e'] at h1
    have := (DF.rat (k := k ⊕ Unit) (-1)).max (((DF.con (isAlgebraic_natCast (R := ℚ) (A := ℝ) M).inv).mul h1).min (DF.rat 1))
    simpa only [Rat.cast_neg, Rat.cast_one] using this
  have Gb : ∀ q z, |G q z| ≤ 1 := fun q z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have Gv : ∀ q (y : S) t, cu G S q y t = (M : ℝ)⁻¹ * f q (⟨cp t, cp01 t⟩, y) := fun q y t => by
    show max (-1) (min ((M : ℝ)⁻¹ * f' q (Sum.elim y.1 fun _ => cp t)) 1) = _
    have := f2 q (⟨cp t, cp01 t⟩, y)
    simp only at this
    rw [this]
    have b : |(M : ℝ)⁻¹ * f q (⟨cp t, cp01 t⟩, y)| ≤ 1 := by rw [abs_mul, abs_of_pos (inv_pos.2 M0'), inv_mul_le_iff₀ M0', mul_one]; exact hb _ _
    have := abs_le.1 b
    rw [min_eq_left this.2, max_eq_right this.1]
  have Gc : ∀ q, Continuous fun p : S × ℝ => cu G S q p.1 p.2 := fun q => by
    simp only [Gv]
    exact continuous_const.mul ((fc q).comp ((Continuous.subtype_mk (cpc.comp continuous_snd) _).prodMk continuous_fst))
  obtain ⟨ε, ε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < δ / (2 * M) by positivity)
  obtain ⟨m, u, uc, ud, u01, u0, um, uj⟩ := osc_steps hS Gd Gb Gc (by exact_mod_cast ε0 : (0 : ℚ) < ε)
  have fv : ∀ e i y, f e (⟨u i y, u01 i y⟩, y) = M * cu G S e y (u i y) := fun e i y => by
    rw [Gv, ← mul_assoc, mul_inv_cancel₀ M0'.ne', one_mul]; congr 2; exact Subtype.ext (cpe _ (u01 i y)).symm
  refine ⟨m, fun i y => ⟨u i y, u01 i y⟩, fun e i => ⟨(fc e).comp ((Continuous.subtype_mk (uc i) _).prodMk continuous_id), ?_⟩, fun y => Subtype.ext (u0 y), fun y => Subtype.ext (um y), fun i hi y e => ?_⟩
  · obtain ⟨u', h1, h2⟩ := ud i
    refine ⟨_, (f1 e).comp (f := Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u') (by rintro (i | i); exacts [DF.crd _, h1]), fun y => ?_⟩
    refine Eq.trans (congrArg (f' e) (funext fun a => ?_)) (f2 e (⟨u i y, u01 i y⟩, y))
    rcases a with a | a
    · rfl
    · exact h2 y
  · rw [fv, fv, ← mul_sub, abs_mul, abs_of_pos M0', abs_sub_comm]
    have h1 := uj i hi y
    have h2 : |cu G S e y (u (i + 1) y) - cu G S e y (u i y)| ≤ Jm (cu G S) y (u i y) (u (i + 1) y) :=
      Finset.single_le_sum (f := fun q => |cu G S q y (u (i + 1) y) - cu G S q y (u i y)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
    have h3 := (lt_div_iff₀ (by positivity)).1 hε
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) M0'.le
    linarith

end PT4.JqBd
