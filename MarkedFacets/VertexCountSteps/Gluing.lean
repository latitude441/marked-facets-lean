/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Main
public import MarkedFacets.VertexCountSteps.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Source. Proposition A.3 (ii) in Section A.9 of the paper, and the case j = d - 1 of the proof of Theorem K in Section 5.

=== HAND PROOF
(1) A star nearer than ε/2 to an exactly good star with the number ε is exactly good with ε/2 (`largeGood_open`). A rational linear bijection and positive rational factors carry a family back, take hosts and carry them forward; the number of the vertices does not change (`largeGood_tr`). So the choice of the rational tables of the corners works with "exactly good" (`largeGood_tables`).
(2) The tables, the cone over the marked facet and the depths e(y), c(y) are chosen before the hosts. They use only the numbers ε of the stars. For each corner v the family of stars at v has hosts with exactly n vertices for every n ≥ n₁(v).
(3) The vertices of the glued polytope are the names of the marked facet G and the vertices of all hosts, without a common element: the number is |G| + Σ_v |host at v|. Fix one corner v₀. For v ≠ v₀ take hosts with n₁(v) + 1 vertices, and at v₀ hosts with the number that is left. This gives every n ≥ |G| + Σ_v (n₁(v) + 1).
(4) All other clauses use the properties of the hosts only and not their number: the proofs are those of `good_tablesR`, `fam_of_realB` and `famFacet_of_host` (`Library/FacetFamilyDim`).

=== FIDELITY
`FamEndCard` is `FamEndB` with "exactly n vertices" in the place of "more than N vertices"; no other clause changes. `FamFacetLarge D` is `FamFacet D` with "there is n₀ such that for every n ≥ n₀" in the place of "for every N". The number n₀ is chosen after the basic set and the family. No cited theorem and no hypothesis.
-/

/-! # Exact numbers of vertices: the gluing -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

section tables
open PT4.Dm PT4.Fp
open PT4.Dm.Ct (hz hz_c hz_l hz_dot QP QP.bij QP.split QP.cases QP.other s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

/-- an exactly good star stays exactly good under a rational linear change and positive rational factors -/
theorem largeGood_tr {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarLarge h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : FGoodStarLarge h' p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have c1 : Continuous fun h : EV m => h ᵥ* M := continuous_pi fun j => show Continuous fun h : EV m => ∑ i, h i * M i j by fun_prop
  have c2 : Continuous fun (p : I → EV m) e => b e • (p e ᵥ* M) := by
    refine continuous_pi fun e => ?_
    exact (c1.comp (continuous_apply e)).const_smul (b e)
  have n1 : {q : EV m | ∀ a, |(q ᵥ* M) a - h a| < ε} ∈ 𝓝 h' := by
    have := box_nhds (ι := Unit) (fun _ => h' ᵥ* M) ε0
    have c3 : Continuous fun (q : EV m) (_ : Unit) => q ᵥ* M := continuous_pi fun _ => c1
    refine (c3.continuousAt.eventually this).mono fun q hq a => ?_
    rw [← hh]; exact hq () a
  have n2 : {q : I → EV m | ∀ e a, |(b e • (q e ᵥ* M)) a - p e a| < ε} ∈ 𝓝 p' := by
    have := box_nhds (fun e => b e • (p' e ᵥ* M)) ε0
    refine (c2.continuousAt.eventually this).mono fun q hq e a => ?_
    rw [← hp]; exact hq e a
  obtain ⟨ε1, e1, B1⟩ := box1 n1
  obtain ⟨ε2, e2, B2⟩ := box n2
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV m), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  have := H s E H' hne (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV m), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact this.gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]

/-- a star near an exactly good star is exactly good -/
theorem largeGood_open {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarLarge h p) : ∀ᶠ p' in 𝓝 p, Star h p' → FGoodStarLarge h p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  filter_upwards [box_nhds p (half_pos ε0)] with p' hp' S
  refine ⟨S, ε / 2, half_pos ε0, fun s _ E H' hne hj pj ah ap nh np => H s E H' hne hj pj ah ap (fun j a => (nh j a).trans (half_lt_self ε0)) fun j e a => ?_⟩
  calc |pj j e a - p e a| = |(pj j e a - p' e a) + (p' e a - p e a)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (np j e a) (hp' e a)
    _ = ε := add_halves ε

variable {D : ℕ} {μ : Type} [Fintype μ] {δ : ℝ} {q : Fin D → Fin D → Fin (D + 1)}

/-- one corner -/
theorem largeGood_one (hD : 2 ≤ D) (DH : FamHostLarge (D + 2)) (Q : QP q) {τ0 : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarLarge (hz D) (LSR q τ) := by
  set p0 := LSR q τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) (hz D) p0 cc (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc p0 e • (hz D)) = LSR q τ0 := by funext e; rw [hp0, cc_LS Q]; simp
    rw [this]; exact star_LSR Q hD h0.self_of_nhds)
  have t0 : tt q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS Q, LSR_q Q, LSR_4]; ring
  have tc : ContinuousAt (tt q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS Q, LSR_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS Q, LSR_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarLarge (hz D) (gg p) := interior_subset h4
  refine ⟨tt q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hz D) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
    · rw [hz_c]; exact one_mem _
  have Fa : ∀ i j, Fr p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by have := rq_rat (1 / 40); push_cast at this; exact this) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Fr_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, cc p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, (gg p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (gg p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc.castSucc = 0 := fun a r => by
    rw [gg, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc.castSucc + cc p (.inr (a, r)) * (hz D) a.castSucc.castSucc = 0
    have : (hz D) a.castSucc.castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine largeGood_tr G (star_LSR Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV (D + 2)) ᵥ* Fr p) = p (.inl m) + (0 : ℝ) • (hz D)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Fr_c p m
    · show (-(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSR q (tt q p) (.inr (a, r)) ᵥ* Fr p) = gg p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSR q (tt q p) (.inr (a, r)) = gg p (.inr (a, r)) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSR q (tt q p) (.inr (a, r)) (Fin.last (D + 1)) = -1 from LSR_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSR_a Q, g0, mul_zero]
          · rw [LSR_q Q, tt]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

variable {D : ℕ} {G N L B : Type} {C : Comb D G N L B}

/-- all corners: rational tables, one for each edge, such that the limit star at each corner is exactly good -/
theorem largeGood_tables [Finite G] [Finite L] (hD : 2 ≤ D) (DH : FamHostLarge (D + 2)) {W : Set ((Fin 3 ⊕ μ) → Fin D → ℝ)} (oW : IsOpen W) {α0 : (Fin 3 ⊕ μ) → Fin D → ℝ} (tW : α0 ∈ W) (hW : ∀ α ∈ W, TabR δ α) : ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℝ, (∀ l, T l ∈ W) ∧ (∀ l r s, T l r s ∈ RQ) ∧
    ∀ v, FGoodStarLarge (hz D) (LSR (C.q v) fun a => T (C.ed v a)) := by
  classical
  have := Fintype.ofFinite G
  have ev : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ᶠ T' in 𝓝 T, ∀ l, T' l ∈ W := fun {T} h => by
    rw [eventually_all]; exact fun l => (continuous_apply l).continuousAt.eventually (oW.mem_nhds (h l))
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ v, FGoodStarLarge (hz D) (LSR (C.q v) fun a => T (C.ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarLarge (hz D) (LSR (C.q v) fun a => T' (C.ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin D → ℝ => LSR (C.q v) fun a => T' (C.ed v a) := LSR_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (largeGood_open g), ev h] with T' h1 h2
    exact h1 (star_LSR (C.qp v) hD fun a => hW _ (h2 _))
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ l, T0 l ∈ W) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarLarge (hz D) (LSR (C.q v) fun a => T (C.ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (ev h0))).exists
      let Φ : (Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) → L → (Fin 3 ⊕ μ) → Fin D → ℝ := fun τ l => if h : ∃ a, C.ed v a = l then τ h.choose else T1 l
      have Φv : ∀ τ a, Φ τ (C.ed v a) = τ a := fun τ a => by
        have h : ∃ a', C.ed v a' = C.ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h, C.ed_inj v h.choose_spec]
      have Φ1 : Φ (fun a => T1 (C.ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · rw [h.choose_spec]
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact continuous_apply _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, (∀ w ∈ F, FGoodStarLarge (hz D) (LSR (C.q w) fun a => T (C.ed w a))) ∧ T ∈ U := by
        refine Eventually.and ?_ h2
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have g1 := largeGood_one hD DH (C.qp v) (τ0 := fun a => T1 (C.ed v a)) (by
        rw [eventually_all]; intro a
        have h : ∀ᶠ τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ in 𝓝 (fun a => T1 (C.ed v a)), τ a ∈ W :=
          (continuous_apply a).continuousAt (x := fun a => T1 (C.ed v a)) (oW.mem_nhds (h3 (C.ed v a)))
        exact h.mono fun _ h => hW _ h)
      obtain ⟨τ, t1, t2, t3⟩ := (g1.and_eventually (Φc.continuousAt.eventually e1)).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1⟩ := ((main Finset.univ (fun _ => α0) fun _ => tW).and_eventually (ev fun _ => tW)).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarLarge (hz D) (LSR (C.q v) fun a => T (C.ed v a))) ∧ ∀ l, T l ∈ W := by
    refine Eventually.and ?_ (ev h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2, h3, (hV h2).1⟩

end tables

/-- `FamEndB` WITH AN EXACT NUMBER: `N < card V` is replaced by `card V = n` -/
def FamEndCard {D : ℕ} {σ : Type} (E0 H0 : Finset (MvPolynomial σ ℚ)) {O : Type} (F : Basic E0 H0 → O → Fin D → ℝ) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E0 H0 → V → Fin (D + 1) → ℝ) (e : O → V), Fintype.card V = n ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → PU6.IsProjIso (Q y) w σ → Dm.FacetProj (F y) w (σ ∘ e)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, PT4.Fp.Reg E0 H0 fun y => Q y v k) ∧
    ∀ y0 : Basic E0 H0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E0 H0, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E0 H0), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

/-- THE END THEOREM FOR FACETS OF DIMENSION D WITH AN EXACT NUMBER: `FamFacet D` with "for every n from some number on, exactly n vertices" in the place of "for every N, more than N vertices" -/
def FamFacetLarge (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (O : Type) [Fintype O] (F : Basic E H → O → Fin D → ℝ), (∀ y, PU6.IsPolytope (F y)) →
    (∀ y y', PU6.IsCombIso (F y) (F y') (Equiv.refl O)) → (∀ i k, PT4.Fp.Reg E H fun y => F y i k) → ∃ n0 : ℕ, ∀ n, n0 ≤ n → FamEndCard E H F n

section real
open PT4.Dm PT4.Fp
open PT4Fin PT4.Sm2

open PT4.Du (Eqv Cht)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot hcap hcap_dot Sm Md Md_c Md_4 adj)

open PT4.Pa (iv iv_mul mul_iv)

open PT4.Fa (qr Reg.one Reg.zero Reg.dot Reg.inv Reg.iv RQ rq_rat reg_rq su_dot su_iv)

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {H : Basic E0 H0 → N → EV (D + 2)} {ph s : Basic E0 H0 → EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}

/-- the gluing with the number of the vertices: the vertices are the names of the marked facet and those of all hosts, so one host with a free number gives every large number -/
theorem fam_of_realLarge (hD : 2 ≤ D) (DH : FamHostLarge (D + 2)) (hne : (Basic E0 H0).Nonempty) [Nonempty G] (R : ∀ y, Rlz C (H y) (ph y) (s y) (u y) (f y))
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (pr : ∀ a, Reg E0 H0 fun y => ph y a) (sr : ∀ a, Reg E0 H0 fun y => s y a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)
    (F : Basic E0 H0 → B → Fin D → ℝ) (ι : Basic E0 H0 → (ℝ × (Fin D → ℝ)) →ₗ[ℝ] EV (D + 2)) (ιi : ∀ j, Function.Injective (ι j)) (hι : ∀ j b, ι j (1, F j b) = f j b) (sc : ∀ y y', s y = s y') : ∃ n0 : ℕ, ∀ n, n0 ≤ n → FamEndCard E0 H0 F n := by
  classical
  have : Nonempty (Basic E0 H0) := hne.to_subtype
  obtain ⟨δ, W, oW, ⟨α0, tW⟩, hW⟩ := tab_open σ hD
  obtain ⟨T, T1, Ta, TG⟩ := largeGood_tables (C := C) hD DH oW tW fun α h => hW α h
  have hT : ∀ l, TabR δ (T l) := fun l => hW _ (T1 l)
  choose a ha using C.at0
  choose S0 ε ε0 HG using TG
  have qrg : ∀ m, Reg E0 H0 fun y => y.1 m := fun m => Reg.coord m
  obtain ⟨c, cr, hc⟩ := depth_c Hr sr ur fr ha (hT (C.ed (Classical.arbitrary G) ⟨0, by omega⟩)).d0 (hT (C.ed (Classical.arbitrary G) ⟨0, by omega⟩)).d1 R (q := fun y => y.1) qrg ε0
  obtain ⟨e, er, he⟩ := depth_e Hr pr sr ur fr R
  have GG := geo_ofR (by omega) R (fun y => (hc y).2.1) (fun y => (he y).2.2) hT (fun y y' h => Subtype.ext h)
  have Tr := th_reg Hr ur ha R
  have Qr : ∀ r, Reg E0 H0 fun y => qr y.1 r := by
    rintro (i | m)
    · fin_cases i
      · exact Reg.zero
      · exact Reg.one
      · have := Reg.const (E := E0) (H := H0) 2; exact_mod_cast this
    · exact qrg m
  have sv0 : ∀ v, FServedLarge E0 H0 (fun y => hcap C (H y) (s y) (e y) v) fun y i => cutR C T (H y) (ph y) (s y) (thE C (H y) (u y) a) (e y) (c y) y.1 (rrR C v i) := by
    intro v
    have e0 := fun y => (he y).1
    have dt := fun y => (R y).Md_det v (e0 y).ne'
    have Mr := fun i j => Md_reg (C := C) Hr sr er e0 v i j
    let ϑ : Basic E0 H0 → L → EV (D + 2) := fun y l => thE C (H y) (u y) a l ᵥ* iv (Md C (H y) (s y) v (e y))
    have hϑ : ∀ j l y, ϑ j l ⬝ᵥ (Md C (H j) (s j) v (e j) *ᵥ y) = thE C (H j) (u j) a l ⬝ᵥ y := fun j l y => by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j), Matrix.one_mulVec]
    have ϑr : ∀ l i, Reg E0 H0 fun y => ϑ y l i := fun l i => Reg.dot (Tr l) fun j => Reg.iv Mr dt j i
    let p' : Basic E0 H0 → Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ σ) → EV (D + 2) := fun j => fun
      | .inl m => LSR (C.q v) (fun a => T (C.ed v a)) (.inl m)
      | .inr (a, r) => LSR (C.q v) (fun a => T (C.ed v a)) (.inr (a, r)) - (c j * qr j.1 r) • ϑ j (C.ed v a)
    have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := HG v σ E0 H0 hne (fun _ => (hz D)) p' (fun a => reg_rq (by
        refine Fin.lastCases ?_ (fun m => ?_) a
        · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
        · rw [hz_c]; exact one_mem _)) (by
      rintro (m | ⟨a, r⟩) i
      · exact reg_rq (sg _ _)
      · refine Reg.sub (reg_rq ?_) ((cr.mul (Qr r)).mul (ϑr _ _))
        simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact ε0 v) (by
      rintro j (m | ⟨a', r⟩) i
      · show |_ - _| < _; rw [sub_self, abs_zero]; exact ε0 v
      · show |(LSR (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i - (c j * qr j.1 r) * ϑ j (C.ed v a') i) - LSR (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i| < _
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos (hc j).1]
        have b1 := (bddE (R j) v (thE C (H j) (u j) a (C.ed v a')) (e0 j) (he j).2.1 i).le
        have b2 := (hc j).2.2 v (C.ed v a') r
        have aq : |qr j.1 r| ≤ 1 + qr j.1 r * qr j.1 r := by rcases abs_cases (qr j.1 r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (qr j.1 r - 1), sq_nonneg (qr j.1 r + 1)]
        calc _ ≤ c j * (1 + qr j.1 r * qr j.1 r) * Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) :=
              mul_le_mul (mul_le_mul_of_nonneg_left aq (hc j).1.le) b1 (abs_nonneg _) (mul_nonneg (hc j).1.le ((abs_nonneg _).trans aq))
          _ = c j * (Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) * (1 + qr j.1 r * qr j.1 r)) := by ring
          _ < ε v := b2)
    refine this.gl (M := fun y => Md C (H y) (s y) v (e y)) dt Mr e (fun y _ => e y) e0 (fun y _ => e0 y) (fun j y => ?_) ?_
    · rw [hz_dot, hcap_dot, Md_4]
      simp only [Md_c]
      rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
    · rintro j (m | ⟨a', r⟩) y
      · show H j (C.Hv v m) ⬝ᵥ y = e j * (LSR _ _ (.inl m) ⬝ᵥ _)
        rw [LSR_inl, Md_c, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]
      · show EcR (T (C.ed v a')) (e j) (c j) j.1 (fun i => H j (C.tri (C.ed v a') i)) (s j) (thE C (H j) (u j) a (C.ed v a')) r ⬝ᵥ y = e j * ((LSR _ _ (.inr (a', r)) - (c j * qr j.1 r) • ϑ j (C.ed v a')) ⬝ᵥ _)
        rw [sub_dotProduct, smul_dotProduct, hϑ, LSR_inr, Md_4, EcR_dot, smul_eq_mul]
        simp only [Md_c, C.qt]
        have : ∑ i, T (C.ed v a') r i * (H j (C.tri (C.ed v a') i) ⬝ᵥ y) = e j * ∑ i, T (C.ed v a') r i * ((e j)⁻¹ * (H j (C.tri (C.ed v a') i) ⬝ᵥ y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have := (e0 j).ne'
          field_simp
        rw [this]; ring
  -- the hosts at one corner v₀ have the free number, those at the other corners have a fixed number
  choose nv hnv using sv0
  let v0 : G := Classical.arbitrary G
  let Tn : ℕ := ∑ v ∈ Finset.univ.erase v0, (nv v + 1)
  refine ⟨Fintype.card B + Tn + (nv v0 + 1), fun n hn => ?_⟩
  let tn : G → ℕ := fun v => if v = v0 then n - Fintype.card B - Tn else nv v + 1
  have tge : ∀ v, nv v + 1 ≤ tn v := fun v => by
    by_cases h : v = v0
    · subst h; simp only [tn, ite_true]; omega
    · simp only [tn, ite_eq_right h]; exact le_rfl
  have tsum : Fintype.card B + ∑ v, tn v = n := by
    have e1 : ∑ v ∈ Finset.univ.erase v0, tn v = Tn := Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
    have e2 : tn v0 = n - Fintype.card B - Tn := ite_eq_left rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), e1, e2]; omega
  have sv := fun v => hnv v (tn v) (by have := tge v; omega)
  choose U Sf iU iS x sf Z hN h1 h2 h3 h4 h5 h6 using sv
  have HH : Hst (fun j => cutR C T (H j) (ph j) (s j) (thE C (H j) (u j) a) (e j) (c j) j.1) (fun j => hcap C (H j) (s j) (e j)) (rrR C) x sf Z :=
    ⟨h1, h2, h3, h4⟩
  let y0 : Basic E0 H0 := Classical.arbitrary _
  obtain ⟨Q, i0, T1', hc0, hc1, hc2, hc3, hc4, hc5, hc6, hQ, br⟩ := glue_full HH GG (ov := fun y L => ∀ i, y.1 i ∈ L) h6 (l := s y0) (fun j y yn hy => by rw [sc y0 j]; exact (R j).s_pos (fun n => hy (.inl (some n))) (hy (.inl none)) yn)
    (fun j L h a => by rw [sc y0 j]; exact (sr a).mem L j h) (fun j L h b a => (fr b a).mem L j h) (fun j L h v u => by obtain ⟨κ, k0, hk⟩ := h5 v u; exact ⟨κ j, k0 j, fun a => (hk a).mem L j h⟩) F ι ιi hι (N := 0)
    ⟨v0, by have := hN v0; have := tge v0; omega⟩
  -- the vertices are regular
  have s0r : ∀ a, Reg E0 H0 fun _ => s y0 a := fun a => by have := sr a; simp only [fun y => sc y y0] at this; exact this
  have lp : ∀ j V, 0 < s y0 ⬝ᵥ XV f x j V := fun j V => by
    have p := glue_pol HH GG
    obtain ⟨m, hm⟩ := (p j).pos
    rw [sc y0 j]
    refine (R j).s_pos (fun n => (p j).nn (.inl (.inl (some n))) V) ((p j).nn (.inl (.inl none)) V) ?_
    intro e; have := hm V; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have Qrg : ∀ V k, Reg E0 H0 fun y => Q y V k := fun V k => by
    obtain ⟨κ, k0, hk⟩ : ∃ κ : Basic E0 H0 → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E0 H0 fun y => κ y * XV f x y V a := by
      rcases V with b | ⟨v, u⟩
      · exact ⟨fun _ => 1, fun _ => one_pos, fun a => by simp only [one_mul]; exact fr b a⟩
      · exact h5 v u
    have e : ∀ y, Q y V k = (s y0 ⬝ᵥ fun a => κ y * XV f x y V a)⁻¹ * (κ y * XV f x y V (i0.succAbove k)) := fun y => by
      have h1 : (fun a => κ y * XV f x y V a) = κ y • XV f x y V := rfl
      have := (k0 y).ne'
      have := (lp y V).ne'
      rw [hQ, h1, dotProduct_smul, smul_eq_mul]; field_simp
    simp only [e]
    refine (Reg.inv (Reg.dot s0r hk) fun y => ?_).mul (hk _)
    have h1 : (fun a => κ y * XV f x y V a) = κ y • XV f x y V := rfl
    rw [h1, dotProduct_smul, smul_eq_mul]; exact (mul_pos (k0 y) (lp y V)).ne'
  let l0 : L := C.ed (Classical.arbitrary G) ⟨0, by omega⟩
  let T2 : (ℝ × (Fin (D + 1) → ℝ)) ≃ₗ[ℝ] EV (D + 2) := Fin.consLinearEquiv ℝ (fun _ : Fin (D + 2) => ℝ)
  have T2v : ∀ (w : Fin (D + 1) → ℝ) a, T2 (1, w) a = (Fin.cons 1 w : Fin (D + 2) → ℝ) a := fun w a => rfl
  -- the state is in each class of functions with the coordinates of the realization
  have core : ∀ (X : Type) (Pr : (X → ℝ) → Prop), PT4.Topo.Alg Pr → ∀ (W : X → B ⊕ (Σ v, U v) → Fin (D + 1) → ℝ) (st : X → Basic E0 H0), (∀ i a, Pr fun z => W z i a) → (∀ z, PU6.IsProjIso (Q (st z)) (W z) (Equiv.refl _)) → ∀ m, Pr fun z => (st z).1 m := by
    intro X Pr hP W st Wc hW
    have hW' : ∀ z, Eqv (XV f x (st z)) fun V => T1' (hom (W z) V) := fun z => (br (st z) _ (W z) (Equiv.refl _)).1 (hW z)
    choose g k hk using hW'
    refine state_P (K := Basic E0 H0) hP (P := glue_pol HH GG) (tab := fun j j' F i => (HF_tab HH GG j F i).trans (HF_tab HH GG j' F i).symm) (W := fun z V => T2 (hom (W z) V)) (fun V a => ?_)
      (g := fun z => (g z).trans (T1'.symm.trans T2)) (k := k) (fun z V => ⟨(hk z V).1, ?_⟩)
      (fun i => .inl (.inl (some (C.tri l0 i)))) (fun r => .inl (.inr (l0, r))) (α := T l0) (e := e) (c := c) (S := s) (t := fun y => thE C (H y) (u y) a l0) (fun y => (he y).1) (fun y => (hc y).1) (fun y r => rfl) (fun y => (hc y).2.1.tk l0)
    · show Pr fun z => (Fin.cons 1 (W z V) : Fin (D + 2) → ℝ) a
      refine Fin.cases ?_ (fun b => ?_) a
      · exact hP.one
      · exact Wc V b
    · show T2 (hom (W z) V) = k z V • T2 (T1'.symm (g z (XV f x (st z) V)))
      rw [← map_smul, ← map_smul, ← (hk z V).2, LinearEquiv.symm_apply_apply]
  refine ⟨B ⊕ (Σ v, U v), inferInstance, Q, .inl, by rw [Fintype.card_sum, Fintype.card_sigma]; simp only [hN]; exact tsum, hc1, hc2, hc3, hc4, hc5, hc6, Qrg, fun y0 => ?_⟩
  obtain ⟨Θ, hΘ⟩ := homeo_end hc1 hc2 hc3 hc4 (fun V a => PT4.Fp.Reg.cont (Qrg V a)) (fun X _ W st Wc hW => continuous_induced_rng.2 (continuous_pi fun m => core X (fun f => Continuous f) (PT4.Topo.alg_cont X) W st Wc hW m)) y0
  refine ⟨Θ, ⟨fun n => ?_, fun y => ⟨Q y, hc1 y, hc2 y0 y⟩, fun y => ?_, fun V a => Qrg V a⟩, hΘ⟩
  · exact core (PT4.G.Real (Q y0)) _ (PT4.Topo.alg_reg (PT4.G.coord (v := Q y0))) (fun w => w.1) (fun w => Θ (PT4.G.cl w)) (fun V a => ⟨MvPolynomial.X (V, a), 1, fun w => by simp [PT4.G.coord]⟩) (fun w => (hΘ w _).1 rfl) n
  · exact (Θ.toEquiv.eq_symm_apply).2 ((hΘ ⟨Q y, hc1 y, hc2 y0 y⟩ y).2 ((hc3 y y).2 rfl))

end real

section facets
open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.GConv PT4.Mk

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4.Pa (iv iv_mul)

open PT4.Dm.Ct (Md Md_c Md_4)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)

/-- the proof of `famFacet_of_host` with `fam_of_realLarge` in the place of `fam_of_realB` -/
theorem famFacetLarge_of_host {D : ℕ} (hD : 2 ≤ D) (DH : FamHostLarge (D + 2)) : FamFacetLarge D := by
  classical
  intro s _ E H hne O _ F hF hc hr
  let j0 : Basic E H := ⟨_, hne.some_mem⟩
  let x := hom (F j0)
  have h0 : Vf x ∅ := vf_empty _
  have h1 : ∀ i, Vf x {i} := fun i => (isFace_vf _ _).1 (PT4Fin.face_vertex _ (hF j0).2 i)
  have r4 : rk x Set.univ = D + 1 := rk_univ (hF j0)
  have hs : ∀ j Z, Vf x Z ↔ Vf (hom (F j)) Z := fun j Z => by
    have := hc j0 j Z
    rw [show (Equiv.refl O) '' Z = Z by simp, isFace_vf, isFace_vf] at this; exact this
  -- the facets and their regular forms
  let Fa : Type := {Z : Set O // Vf x Z ∧ rk x Z = D}
  have : Fintype Fa := Fintype.ofFinite _
  have ff : ∀ g : Fa, ∃ f : Basic E H → Dual ℝ (Eh D), RegF E H f ∧ ∀ y i, 0 ≤ f y (hom (F y) i) ∧ (f y (hom (F y) i) = 0 ↔ i ∈ g.1) := fun g =>
    reg_facetD (by omega) hF hr (fun y => (hs y _).1 g.2.1) fun y => (rk_eqB (hs y) h0 g.2.1).trans g.2.2
  choose n nr hn using ff
  have sp : ∀ (Z : Set O) (b : O), Vf x Z → b ∉ Z → ∃ g : Fa, Z ⊆ g.1 ∧ b ∉ g.1 := fun Z b hZ hb => by
    obtain ⟨g, g1, g2⟩ := fac_sep (F j0) Z hZ b hb
    exact ⟨⟨g.1, (isFace_vf _ _).1 g.2.1, rk_fac (hF j0) g⟩, g1, g2⟩
  -- the forms of the faces
  let al : Basic E H → Fcs x D → Dual ℝ (Eh D) := fun j τ => ∑ g : Fa, if τ.1 ⊆ g.1 then n g j else 0
  have ala : ∀ j τ y, al j τ y = ∑ g : Fa, if τ.1 ⊆ g.1 then n g j y else 0 := fun j τ y => by
    simp only [al, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
  have alr : ∀ τ, RegF E H fun y => al y τ := fun τ w w1 w2 => by
    simp only [ala]
    refine Reg.sum _ fun g => ?_
    split_ifs; exacts [nr g w w1 w2, Reg.zero]
  have alt : ∀ (j : Basic E H) (τ : Fcs x D) (b : O), ∀ g ∈ (Finset.univ : Finset Fa), 0 ≤ if τ.1 ⊆ g.1 then n g j (hom (F j) b) else 0 := fun j τ b g _ => by split_ifs; exacts [(hn g j b).1, le_rfl]
  have M : ∀ j, Gm (Subtype.val : Fcs x D → Set O) (hom (F j)) (al j) := fun j => {
    one := fun b => rfl
    nn := fun τ b => by
      rw [ala]
      refine ⟨Finset.sum_nonneg (alt j τ b), ?_⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg (alt j τ b)]
      refine ⟨fun h => ?_, fun h g _ => ?_⟩
      · by_contra q
        obtain ⟨g, g1, g2⟩ := sp τ.1 b τ.2.1 q
        have := h g (Finset.mem_univ g)
        rw [if_pos g1] at this
        exact g2 ((hn g j b).2.1 this)
      · split_ifs with q
        exacts [(hn g j b).2.2 (q h), rfl]
    gen := fun y hy => fac_genB (hF j) fun Z hZ hr => by
      have vZ := (hs j Z).2 hZ
      have rZ : rk x Z = D := by rw [← rk_eqB (hs j) h0 vZ]; exact hr
      refine ⟨n ⟨Z, vZ, rZ⟩ j, hn ⟨Z, vZ, rZ⟩ j, ?_⟩
      have := hy ⟨Z, vZ, by omega, rZ.le⟩
      rw [ala, Finset.sum_eq_single (⟨Z, vZ, rZ⟩ : Fa) (fun g _ hg => if_neg fun q => hg (Subtype.ext (eq_of_rk vZ q (by rw [g.2.2, rZ])).symm)) (by simp)] at this
      rwa [if_pos (show Z ⊆ Z from le_rfl)] at this
    sp := fun Df h => hom_spB (hF j) Df h }
  have : Fintype (Flg x D) := Fintype.ofFinite _
  have : Fintype (Fcs x D) := Fintype.ofFinite _
  obtain ⟨L, Lf, Ln, C, c1, c2, c3⟩ := flag_comb r4 h0 h1 hD
  have : Fintype L := Fintype.ofFinite _
  have : Nonempty (Flg x D) := flag_ne r4 h0
  have P := flag_pos r4 h0 h1 hD
  obtain ⟨ε, εr, hε⟩ := real_fam M (fun τ b => alr τ _ (hom_reg hr b).1 (hom_reg hr b).2) P (by omega) C c1 c2 c3
  choose u hu using fun y => (hε y).2
  have Hr : ∀ m a, Reg E H fun y => Hf (fun τ : Fcs x D => rk x τ.1) (al y) (ε y) m a := by
    rintro (τ | o) a
    · refine nv_reg (alr τ) (Reg.neg ?_) a
      unfold ee
      split_ifs
      · exact pow_reg εr _
      · exact Reg.zero
    · exact nv_reg (f := fun _ => LinearMap.fst ℝ ℝ (Fin D → ℝ)) (fun _ h _ => h) (Reg.neg Reg.one) a
  have sg : ∀ i m : Fin (D + 2), Reg E H fun _ => (Pi.single i 1 : EV (D + 2)) m := fun i m => by
    simp only [Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  exact fam_of_realLarge hD DH hne (f := fun y b => Prm.em (hom (F y) b) 0) hu Hr (fun a => sg _ a) (fun a => sg _ a) (u_reg hu Hr fun a => sg _ a) (fun b a => em_reg (hom_reg hr b).1 (hom_reg hr b).2 Reg.zero a) F (fun _ => emL D)
    (fun _ a b h => by have := congrArg pr h; change pr (Prm.em a 0) = pr (Prm.em b 0) at this; rwa [pr_em, pr_em] at this) (fun j b => rfl) fun _ _ => rfl

end facets

/-- FAMILIES OF FACETS IN EVERY DIMENSION D + 1 ≥ 4, WITH EXACTLY n VERTICES FOR EVERY LARGE n -/
theorem famFacetLarge (D : ℕ) (hD : 3 ≤ D) : FamFacetLarge D := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact famFacetLarge_of_host (by omega) (W.Big.famHostLarge r)

end PT4.Fdm
