/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Glue
public import Library.MarkedFacetSteps.SlabBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `FamEndJx`: The end form. `GlueOutx`: The conclusion of the glue: polytopes Q_y with one lattice, more than N vertices, inside X'_y, the vertices A kept; one state y for EVERY realization, in which the vertices A stand as in X'_y; the faces of X'_y without a vertex in V_0 stay faces; the fields; the class space is S.

=== STATEMENTS
* glueThmx : R10: the glue at the simple vertices
-/

/-! # Marked facet steps: glue inside

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PaperM.Glue

open PT4.Jc PT4.Dm PT4.Fp

open PT4.Fdm (TabR tab_open FServedR EcR EcR_dot state_P homeo_end FServedR.gl)

open PT4Fin PT4.Sm2

open PT4.Du (Eqv Cht)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot)

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (qr Reg.one Reg.zero Reg.dot Reg.inv Reg.iv RQ rq_rat reg_rq su_dot su_iv)

section host

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {J : G → Type} [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {H : Basic E0 H0 → N → EV (D + 2)} {s : Basic E0 H0 → EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}

/-- the end form -/
def FamEndJx (C : CombJ D G N L B J) (H : Basic E0 H0 → N → EV (D + 2)) (f : Basic E0 H0 → B → EV (D + 2)) (M : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E0 H0 → V → Fin (D + 1) → ℝ) (e : B → V), Function.Injective e ∧ M < Fintype.card V ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsProjIso (Q y) w σ → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : B → ℝ), (∀ b, 0 < c b ∧ T (hom w (σ (e b))) = c b • f y b) ∧ ∀ n v, 0 ≤ H y n ⬝ᵥ T (hom w (σ v))) ∧
    (∀ ρ : Set B, (∀ b, (∀ n, (∀ a ∈ ρ, C.Zn n a) → C.Zn n b) → b ∈ ρ) → (∀ v, ∃ n, (∀ a ∈ ρ, C.Zn n a) ∧ ∀ m, C.Hv v m ≠ n) → ∀ y, PU6.IsFace (Q y) (e '' ρ)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, Reg E0 H0 fun y => Q y v k) ∧
    (∃ Jc : Basic E0 H0 → V → EV (D + 2), (∀ v a, Reg E0 H0 fun y => Jc y v a) ∧ ∀ y, (∀ b, ∃ c : ℝ, 0 < c ∧ Jc y (e b) = c • f y b) ∧ (∀ n v, 0 ≤ H y n ⬝ᵥ Jc y v) ∧ ∃ T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2), ∀ v, T (PT4.Dma.C1.ve (Q y v)) = Jc y v) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E0 H0, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E0 H0), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

theorem fam_of_realJx (hD : 2 ≤ D) (GT : GoodTables D) (hne : (Basic E0 H0).Nonempty) [Nonempty L] (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y))
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun y => s y a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)
    (M : ℕ) (sc : ∀ y y', s y = s y') : FamEndJx C H f M := by
  classical
  have : Nonempty (Basic E0 H0) := hne.to_subtype
  have l0 : L := Classical.arbitrary L
  have : Nonempty G := ⟨C.e0 l0⟩
  obtain ⟨δ, W, oW, ⟨α0, tW⟩, hW⟩ := tab_open σ hD
  have near : ∀ᶠ T : L → (Fin 3 ⊕ σ) → Fin D → ℝ in 𝓝 fun _ => α0, ∀ l, TabR δ (T l) := by
    rw [eventually_all]; intro l
    have h : ∀ᶠ T : L → (Fin 3 ⊕ σ) → Fin D → ℝ in 𝓝 fun _ => α0, T l ∈ W := (continuous_apply l).continuousAt (x := fun _ => α0) (oW.mem_nhds tW)
    exact h.mono fun _ h => hW _ h
  obtain ⟨T, hT, Ta, -, TG⟩ := GT σ G L J C.ax C.q C.ed C.qp C.ei δ (fun _ => α0) near _ near
  choose a ha using C.at0
  choose S0 ε ε0 HG using TG
  have qrg : ∀ m, Reg E0 H0 fun y => y.1 m := fun m => Reg.coord m
  obtain ⟨c, cr, hc⟩ := depth_c Hr sr ur fr ha (hT l0).d0 (hT l0).d1 R (q := fun y => y.1) qrg ε0
  obtain ⟨e, er, he⟩ := depth_e Hr sr ur fr R
  have GG := geoJ R (fun y => (hc y).2.1) (fun y => (he y).2.2) hT (fun y y' h => Subtype.ext h)
  have Tr := th_reg Hr ur ha R
  have Qr : ∀ r, Reg E0 H0 fun y => qr y.1 r := by
    rintro (i | m)
    · fin_cases i
      · exact Reg.zero
      · exact Reg.one
      · have := Reg.const (E := E0) (H := H0) 2; exact_mod_cast this
    · exact qrg m
  have sv : ∀ v, FServedR E0 H0 (M + 1) (fun y => capJ C (H y) (s y) (e y) v) fun y i => cutJ C T (H y) (s y) (thE C (H y) (u y) a) (e y) (c y) y.1 (rrJ C v i) := by
    intro v
    have e0 := fun y => (he y).1
    have dt := fun y => (R y).Md_det v (e0 y).ne'
    have Mr := fun i j => Md_reg (C := C) Hr sr er e0 v i j
    let ϑ : Basic E0 H0 → L → EV (D + 2) := fun y l => thE C (H y) (u y) a l ᵥ* iv (Md C (H y) (s y) v (e y))
    have hϑ : ∀ j l y, ϑ j l ⬝ᵥ (Md C (H j) (s j) v (e j) *ᵥ y) = thE C (H j) (u j) a l ⬝ᵥ y := fun j l y => by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j), Matrix.one_mulVec]
    have ϑr : ∀ l i, Reg E0 H0 fun y => ϑ y l i := fun l i => Reg.dot (Tr l) fun j => Reg.iv Mr dt j i
    let p' : Basic E0 H0 → Fin (D + 1) ⊕ J v × (Fin 3 ⊕ σ) → EV (D + 2) := fun j => fun
      | .inl m => LSJ (C.q v) (fun a => T (C.ed v a)) (.inl m)
      | .inr (a, r) => LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a, r)) - (c j * qr j.1 r) • ϑ j (C.ed v a)
    have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := HG v σ E0 H0 hne (M + 1) (fun _ => (hz D)) p' (fun a => reg_rq (by
        refine Fin.lastCases ?_ (fun m => ?_) a
        · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
        · rw [hz_c]; exact one_mem _)) (by
      rintro (m | ⟨a, r⟩) i
      · exact reg_rq (sg _ _)
      · refine Reg.sub (reg_rq ?_) ((cr.mul (Qr r)).mul (ϑr _ _))
        simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact ε0 v) (by
      rintro j (m | ⟨a', r⟩) i
      · show |_ - _| < _; rw [sub_self, abs_zero]; exact ε0 v
      · show |(LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i - (c j * qr j.1 r) * ϑ j (C.ed v a') i) - LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i| < _
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos (hc j).1]
        have b1 := (bddE (R j) v (thE C (H j) (u j) a (C.ed v a')) (e0 j) (he j).2.1 i).le
        have b2 := (hc j).2.2 v (C.ed v a') r
        have aq : |qr j.1 r| ≤ 1 + qr j.1 r * qr j.1 r := by rcases abs_cases (qr j.1 r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (qr j.1 r - 1), sq_nonneg (qr j.1 r + 1)]
        calc _ ≤ c j * (1 + qr j.1 r * qr j.1 r) * Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) :=
              mul_le_mul (mul_le_mul_of_nonneg_left aq (hc j).1.le) b1 (abs_nonneg _) (mul_nonneg (hc j).1.le ((abs_nonneg _).trans aq))
          _ = c j * (Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) * (1 + qr j.1 r * qr j.1 r)) := by ring
          _ < ε v := b2)
    refine this.gl (M := fun y => Md C (H y) (s y) v (e y)) dt Mr e (fun y _ => e y) e0 (fun y _ => e0 y) (fun j y => ?_) ?_
    · rw [hz_dot, capJ_dot, Md_4]
      simp only [Md_c]
      rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
    · rintro j (m | ⟨a', r⟩) y
      · show H j (C.Hv v m) ⬝ᵥ y = e j * (LSJ _ _ (.inl m) ⬝ᵥ _)
        rw [LSJ_inl, Md_c, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]
      · show EcR (T (C.ed v a')) (e j) (c j) j.1 (fun i => H j (C.tri (C.ed v a') i)) (s j) (thE C (H j) (u j) a (C.ed v a')) r ⬝ᵥ y = e j * ((LSJ _ _ (.inr (a', r)) - (c j * qr j.1 r) • ϑ j (C.ed v a')) ⬝ᵥ _)
        rw [sub_dotProduct, smul_dotProduct, hϑ, LSJ_inr, Md_4, EcR_dot, smul_eq_mul]
        simp only [Md_c, C.qt]
        have : ∑ i, T (C.ed v a') r i * (H j (C.tri (C.ed v a') i) ⬝ᵥ y) = e j * ∑ i, T (C.ed v a') r i * ((e j)⁻¹ * (H j (C.tri (C.ed v a') i) ⬝ᵥ y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have := (e0 j).ne'
          field_simp
        rw [this]; ring
  choose U Sf iU iS x sf Z hN h1 h2 h3 h4 h5 h6 using sv
  have HH : HstJ (fun j => cutJ C T (H j) (s j) (thE C (H j) (u j) a) (e j) (c j) j.1) (fun j => capJ C (H j) (s j) (e j)) (rrJ C) x sf Z :=
    ⟨h1, h2, h3, h4⟩
  let y0 : Basic E0 H0 := Classical.arbitrary _
  obtain ⟨Q, i0, T1', hc0, hc1, hc2, hc3, hc4, hc5, hc6, hQ, br⟩ := glue_fullJ HH GG (ov := fun y L => ∀ i, y.1 i ∈ L) h6 (l := s y0) (fun j y yn hy => by rw [sc y0 j]; exact (R j).s_pos (fun n => hy (.inl n)) yn)
    (fun j L h a => by rw [sc y0 j]; exact (sr a).mem L j h) (fun j L h b a => (fr b a).mem L j h) (fun j L h v u => by obtain ⟨κ, k0, hk⟩ := h5 v u; exact ⟨κ j, k0 j, fun a => (hk a).mem L j h⟩) (N := M)
    ⟨Classical.arbitrary G, by have := hN (Classical.arbitrary G); omega⟩
  -- the vertices are regular
  have s0r : ∀ a, Reg E0 H0 fun _ => s y0 a := fun a => by have := sr a; simp only [fun y => sc y y0] at this; exact this
  have lp : ∀ j V, 0 < s y0 ⬝ᵥ XV f x j V := fun j V => by
    have p := glue_polJ HH GG
    obtain ⟨m, hm⟩ := (p j).pos
    rw [sc y0 j]
    refine (R j).s_pos (fun n => (p j).nn (.inl (.inl n)) V) ?_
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
  let T2 : (ℝ × (Fin (D + 1) → ℝ)) ≃ₗ[ℝ] EV (D + 2) := Fin.consLinearEquiv ℝ (fun _ : Fin (D + 2) => ℝ)
  have T2v : ∀ (w : Fin (D + 1) → ℝ) a, T2 (1, w) a = (Fin.cons 1 w : Fin (D + 2) → ℝ) a := fun w a => rfl
  -- the state is in each class of functions with the coordinates of the realization
  have core : ∀ (X : Type) (Pr : (X → ℝ) → Prop), PT4.Topo.Alg Pr → ∀ (W : X → B ⊕ (Σ v, U v) → Fin (D + 1) → ℝ) (st : X → Basic E0 H0), (∀ i a, Pr fun z => W z i a) → (∀ z, PU6.IsProjIso (Q (st z)) (W z) (Equiv.refl _)) → ∀ m, Pr fun z => (st z).1 m := by
    intro X Pr hP W st Wc hW
    have hW' : ∀ z, Eqv (XV f x (st z)) fun V => T1' (hom (W z) V) := fun z => (br (st z) _ (W z) (Equiv.refl _)).1 (hW z)
    choose g k hk using hW'
    refine state_P (K := Basic E0 H0) hP (P := glue_polJ HH GG) (tab := fun j j' F i => (HF_tab HH GG j F i).trans (HF_tab HH GG j' F i).symm) (W := fun z V => T2 (hom (W z) V)) (fun V a => ?_)
      (g := fun z => (g z).trans (T1'.symm.trans T2)) (k := k) (fun z V => ⟨(hk z V).1, ?_⟩)
      (fun i => .inl (.inl (C.tri l0 i))) (fun r => .inl (.inr (l0, r))) (α := T l0) (e := e) (c := c) (S := s) (t := fun y => thE C (H y) (u y) a l0) (fun y => (he y).1) (fun y => (hc y).1) (fun y r => rfl) (fun y => (hc y).2.1.tk l0)
    · show Pr fun z => (Fin.cons 1 (W z V) : Fin (D + 2) → ℝ) a
      refine Fin.cases ?_ (fun b => ?_) a
      · exact hP.one
      · exact Wc V b
    · show T2 (hom (W z) V) = k z V • T2 (T1'.symm (g z (XV f x (st z) V)))
      rw [← map_smul, ← map_smul, ← (hk z V).2, LinearEquiv.symm_apply_apply]
  let MM : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := Matrix.of (Fin.cons (s y0) fun k => Pi.single (i0.succAbove k) 1)
  refine ⟨B ⊕ (Σ v, U v), inferInstance, Q, .inl, Sum.inl_injective, hc0, hc1, hc2, hc3, hc4, fun y κ w σ' hw => ?_, fun ρ hρ hρ' y => ?_, hc6, Qrg, ?_, fun y0 => ?_⟩
  · obtain ⟨g, k, hk⟩ := (br y κ w σ').1 hw
    have e1 : ∀ V, (T1'.trans g.symm) (hom w (σ' V)) = k V • XV f x y V := fun V => by
      have : T1' (hom w (σ' V)) = k V • g (XV f x y V) := (hk V).2
      rw [LinearEquiv.trans_apply, this, map_smul, LinearEquiv.symm_apply_apply]
    refine ⟨T1'.trans g.symm, fun b => k (.inl b), fun b => ⟨(hk _).1, e1 _⟩, fun n v => ?_⟩
    rw [e1 v, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (hk v).1.le ((glue_polJ HH GG y).nn (.inl (.inl n)) v)
  · let g : EV (D + 2) := ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n else 0
    have gv : ∀ z, g ⬝ᵥ z = ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ z else 0 := fun z => by
      simp only [g, sum_dotProduct]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    have nn : ∀ V n, 0 ≤ H y n ⬝ᵥ XV f x y V := fun V n => (glue_polJ HH GG y).nn (.inl (.inl n)) V
    have nn' : ∀ V, ∀ n ∈ Finset.univ, 0 ≤ (if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ XV f x y V else 0) := fun V n _ => by split_ifs; exacts [nn V n, le_rfl]
    have := hc5 y g fun V => by rw [gv]; exact Finset.sum_nonneg (nn' V)
    suffices e : (Sum.inl '' ρ : Set (B ⊕ (Σ v, U v))) = {V | g ⬝ᵥ XV f x y V = 0} by rw [e]; exact this
    ext V
    show V ∈ Sum.inl '' ρ ↔ g ⬝ᵥ XV f x y V = 0
    rw [gv, Finset.sum_eq_zero_iff_of_nonneg (nn' V)]
    rcases V with b | ⟨v, u'⟩
    · constructor
      · rintro ⟨b', hb', e⟩ n -
        obtain rfl := Sum.inl.inj e
        split_ifs with q
        · exact ((R y).fn n b').2.2 (q b' hb')
        · rfl
      · intro h
        refine ⟨b, hρ b fun n hn => ?_, rfl⟩
        have := h n (Finset.mem_univ n)
        rw [ite_eq_left hn] at this
        exact ((R y).fn n b).2.1 this
    · refine iff_of_false (by rintro ⟨b', -, e⟩; exact Sum.inl_ne_inr e) fun h => ?_
      obtain ⟨n, hn, hv⟩ := hρ' v
      have := h n (Finset.mem_univ n)
      rw [ite_eq_left hn] at this
      exact ((x_far HH GG v y u').1 (.inl n) (by rintro (m | ⟨a', r⟩) q; exacts [hv m (Sum.inl.inj q), Sum.inr_ne_inl q])).ne' this
  · have wm : ∀ z : EV (D + 2), MM *ᵥ z = Fin.cons (s y0 ⬝ᵥ z) fun k => z (i0.succAbove k) := fun z => by
      funext r; refine Fin.cases ?_ (fun k => ?_) r
      · show (Fin.cons (s y0) fun k => Pi.single (i0.succAbove k) 1 : Fin (D + 2) → EV (D + 2)) 0 ⬝ᵥ z = _; rfl
      · show (Fin.cons (s y0) fun k => Pi.single (i0.succAbove k) 1 : Fin (D + 2) → EV (D + 2)) k.succ ⬝ᵥ z = _
        rw [Fin.cons_succ, Fin.cons_succ, single_dotProduct, one_mul]
    have qv : ∀ y V, PT4.Dma.C1.ve (Q y V) = (s y0 ⬝ᵥ XV f x y V)⁻¹ • (MM *ᵥ XV f x y V) := fun y V => by
      rw [wm]; funext r; refine Fin.cases ?_ (fun k => ?_) r
      · show (1 : ℝ) = _ * (s y0 ⬝ᵥ XV f x y V); exact (inv_mul_cancel₀ (lp y V).ne').symm
      · show Q y V k = _ * XV f x y V (i0.succAbove k); exact hQ y V k
    have Mdet : MM.det ≠ 0 := fun q => by
      obtain ⟨z, z0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
      refine z0 (PaperM.dot_span (PT4.Coo.hpoly_ve (hc1 y0)).1 fun V => ?_)
      show z ⬝ᵥ PT4.Dma.C1.ve (Q y0 V) = 0
      rw [qv, dotProduct_smul, Matrix.dotProduct_mulVec, hz, zero_dotProduct, smul_zero]
    have Mr : ∀ i j, Reg E0 H0 fun _ => MM i j := fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact s0r j
      · show Reg E0 H0 fun _ => (Pi.single (i0.succAbove k) 1 : EV (D + 2)) j
        by_cases q : j = i0.succAbove k
        · subst q; simpa only [Pi.single_eq_same] using Reg.one
        · simpa only [Pi.single_eq_of_ne q] using Reg.zero
    have key : ∀ y V, iv MM *ᵥ PT4.Dma.C1.ve (Q y V) = (s y0 ⬝ᵥ XV f x y V)⁻¹ • XV f x y V := fun y V => by
      rw [qv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, iv_mul Mdet, Matrix.one_mulVec]
    have vr : ∀ V a, Reg E0 H0 fun y => PT4.Dma.C1.ve (Q y V) a := fun V a => by
      refine Fin.cases ?_ (fun k => ?_) a
      · exact Reg.one
      · exact Qrg V k
    refine ⟨fun y V => iv MM *ᵥ PT4.Dma.C1.ve (Q y V), fun V a => Reg.dot (fun j => PT4.Fa.Reg.iv Mr (fun _ => Mdet) a j) (vr V), fun y => ⟨fun b => ⟨_, inv_pos.2 (lp y (.inl b)), key y (.inl b)⟩, fun n V => ?_, (PT4.Pa.eqm Mdet).symm, fun V => PT4.Pa.eqm_symm _ _⟩⟩
    show 0 ≤ H y n ⬝ᵥ (iv MM *ᵥ PT4.Dma.C1.ve (Q y V))
    rw [key, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (lp y V)).le ((glue_polJ HH GG y).nn (.inl (.inl n)) V)
  obtain ⟨Θ, hΘ⟩ := homeo_end hc1 hc2 hc3 hc4 (fun V a => PT4.Fp.Reg.cont (Qrg V a)) (fun X _ W st Wc hW => continuous_induced_rng.2 (continuous_pi fun m => core X (fun f => Continuous f) (PT4.Topo.alg_cont X) W st Wc hW m)) y0
  refine ⟨Θ, ⟨fun n => ?_, fun y => ⟨Q y, hc1 y, hc2 y0 y⟩, fun y => ?_, fun V a => Qrg V a⟩, hΘ⟩
  · exact core (PT4.G.Real (Q y0)) _ (PT4.Topo.alg_reg (PT4.G.coord (v := Q y0))) (fun w => w.1) (fun w => Θ (PT4.G.cl w)) (fun V a => ⟨MvPolynomial.X (V, a), 1, fun w => by simp [PT4.G.coord]⟩) (fun w => (hΘ w _).1 rfl) n
  · exact (Θ.toEquiv.eq_symm_apply).2 ((hΘ ⟨Q y, hc1 y, hc2 y0 y⟩ y).2 ((hc3 y y).2 rfl))

end host

section glue

variable {s : Type}

/-- the conclusion of the glue: polytopes Q_y with one lattice, more than N vertices, inside X'_y, the vertices A kept; one state y for EVERY realization, in which the vertices A stand as in X'_y; the faces of X'_y without a vertex in V_0 stay faces; the fields; the class space is S -/
def GlueOutx {D : ℕ} (E H : Finset (MvPolynomial s ℚ)) {A G Φ : Type} (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : A → V), Function.Injective e ∧ N < Fintype.card V ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsProjIso (Q y) w σ → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : A → ℝ), (∀ a, 0 < c a ∧ T (hom w (σ (e a))) = c a • x y (.inl a)) ∧ ∀ f v, 0 ≤ l y f ⬝ᵥ T (hom w (σ v))) ∧
    (∀ ρ : Set A, (∀ v, (∀ f, (∀ a ∈ ρ, Z f (.inl a)) → Z f v) → v ∈ Sum.inl '' ρ) → ∀ y, PU6.IsFace (Q y) (e '' ρ)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, Reg E H fun y => Q y v k) ∧
    (∃ Jc : Basic E H → V → EV (D + 2), (∀ v a, Reg E H fun y => Jc y v a) ∧ ∀ y, (∀ a, ∃ c : ℝ, 0 < c ∧ Jc y (e a) = c • x y (.inl a)) ∧ (∀ f v, 0 ≤ l y f ⬝ᵥ Jc y v) ∧ ∃ T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2), ∀ v, T (PT4.Dma.C1.ve (Q y v)) = Jc y v) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

def GlueThmx (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (A G Φ : Type) [Fintype A] [Fintype G] [Fintype Φ]
  (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop), TopFam E H x l Z → ∀ N : ℕ, GlueOutx E H x l Z N

/-- R10: THE GLUE AT THE SIMPLE VERTICES -/
theorem glueThmx {D : ℕ} (hD : 2 ≤ D) (GT : GoodTables D) : GlueThmx D := by
  classical
  intro σ _ E H hne A G Φ _ _ _ x l Z TF M
  let y0 : Basic E H := ⟨_, hne.some_mem⟩
  have P := TF.pol
  obtain ⟨L, _, J, _, C, neL, CH, CZ⟩ := names (D := D) (Z := Z) TF.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [TF.tab]; exact TF.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [TF.tab]; exact hg.2)
      simp only [TF.tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [TF.tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.P2.1 TF.P2.2
  -- the sum of the forms
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sv : ∀ y z, s y ⬝ᵥ z = ∑ f, l y f ⬝ᵥ z := fun y z => sum_dotProduct _ _ _
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (P y).dc.zx v
    rw [sv]; exact Finset.sum_pos' (fun f _ => (P y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((P y).nn f v) hf.symm⟩
  let X : Basic E H → A ⊕ G → EV (D + 2) := fun y v => (s y ⬝ᵥ x y v)⁻¹ • x y v
  have Xv : ∀ y t v, t ⬝ᵥ X y v = (s y ⬝ᵥ x y v)⁻¹ * (t ⬝ᵥ x y v) := fun y t v => by rw [dotProduct_smul, smul_eq_mul]
  have Xn : ∀ y f v, 0 ≤ l y f ⬝ᵥ X y v ∧ (l y f ⬝ᵥ X y v = 0 ↔ Z f v) := fun y f v => by
    rw [Xv]; exact ⟨mul_nonneg (inv_pos.2 (sp y v)).le ((P y).nn f v), by rw [mul_eq_zero, or_iff_right (inv_pos.2 (sp y v)).ne', TF.tab]⟩
  have Xk : ∀ y v z (c : ℝ), z = c • x y v → z = (c * (s y ⬝ᵥ x y v)) • X y v := fun y v z c h => by rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ (sp y v).ne', mul_one]
  have Xs : ∀ y v, s y ⬝ᵥ X y v = 1 := fun y v => by rw [Xv, inv_mul_cancel₀ (sp y v).ne']
  have R0 : ∀ y, RlzJ C (l y) (s y) (fun v => X y (.inr v)) fun a => X y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · obtain ⟨c, hc⟩ := (P y).kv (.inr v) z fun f hf => by rw [TF.tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
      exact ⟨_, Xk _ _ _ _ hc⟩
    · obtain ⟨c, hc⟩ := TF.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
      exact ⟨_, Xk _ _ _ _ hc⟩
    · refine (P y).kf n z fun v hv => ?_
      rw [TF.tab] at hv
      rcases v with a | v
      · have := hz a ((CZ n a).2 hv)
        rw [Xv] at this; exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (sp y _)).ne'
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v) * (s y ⬝ᵥ x y (.inr v)), fun a => c (.inl a) * (s y ⬝ᵥ x y (.inl a)), fun v => mul_nonneg (c0 _) (sp y _).le, fun a => mul_nonneg (c0 _) (sp y _).le, ?_⟩
      refine hc.trans ?_
      rw [Fintype.sum_sum_type]
      refine (add_comm _ _).trans ?_
      exact congrArg₂ _ (Finset.sum_congr rfl fun v _ => Xk y _ _ _ rfl) (Finset.sum_congr rfl fun a _ => Xk y _ _ _ rfl)
  -- the frame of one corner
  let v0 : G := C.e0 (Classical.arbitrary L)
  let W : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => Md C (l y) (s y) v0 1
  have Wd : ∀ y, (W y).det ≠ 0 := fun y => (R0 y).Md_det v0 one_ne_zero
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact Reg.sum _ fun f => TF.lr f a
  have Wr : ∀ i j, Reg E H fun y => W y i j := fun i j => Md_reg (C := C) (H := l) (s := s) TF.lr sr Reg.one (fun _ => one_pos) v0 i j
  have tr : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (t y ᵥ* iv (W y)) a := fun h a => Reg.dot h fun j => Reg.iv Wr Wd j a
  have tu : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (W y *ᵥ t y) a := fun h a => Reg.dot (fun j => Wr a j) h
  have Xr : ∀ v a, Reg E H fun y => X y v a := fun v a => (Reg.inv (Reg.dot sr (TF.xr v)) fun y => (sp y v).ne').mul (TF.xr v a)
  have sc : ∀ y, s y ᵥ* iv (W y) = Pi.single (Fin.last (D + 1)) 1 := fun y => by
    funext i
    have h1 := Md_4 (C := C) (H := l y) (s := s y) v0 1 (iv (W y) *ᵥ Pi.single i 1)
    rw [show Md C (l y) (s y) v0 1 = W y from rfl, Matrix.mulVec_mulVec, mul_iv (Wd y), Matrix.one_mulVec, ← iv_dot, dotProduct_single, mul_one] at h1
    rw [← h1]; simp only [Pi.single_apply, eq_comm]
  obtain ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, aX, a11⟩ := fam_of_realJx hD GT hne (fun y => (R0 y).tr (Wd y)) (fun n => tr (TF.lr n)) (tr sr) (fun v => tu (Xr _)) (fun b => tu (Xr _)) M fun y y' => by rw [sc, sc]
  refine ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, fun y κ w σ' hw => ?_, fun ρ hρ => a8 ρ (fun b hb => ?_) fun v => ?_, a9, a10, ?_, a11⟩
  · obtain ⟨T, c, h1, h2⟩ := a7 y κ w σ' hw
    refine ⟨T.trans (eqm (Wd y)).symm, fun a => c a * (s y ⬝ᵥ x y (.inl a))⁻¹, fun a => ⟨mul_pos (h1 a).1 (inv_pos.2 (sp y _)), ?_⟩, fun n v => ?_⟩
    · rw [LinearEquiv.trans_apply, (h1 a).2, map_smul, mul_smul]
      congr 1
      rw [LinearEquiv.symm_apply_eq, eqm_apply]
    · have := h2 n v
      rw [iv_dot] at this
      rw [LinearEquiv.trans_apply, eqm_symm]; exact this
  · obtain ⟨a, ha, q⟩ := hρ (.inl b) fun f hf => (CZ f b).1 (hb f fun a ha => (CZ f a).2 (hf a ha))
    obtain rfl := Sum.inl.inj q; exact ha
  · by_contra k; push Not at k
    obtain ⟨a, -, q⟩ := hρ (.inr v) fun f hf => (CH v f).2 (k f fun a ha => (CZ f a).2 (hf a ha))
    exact Sum.inl_ne_inr q
  · obtain ⟨Jc, j1, j2⟩ := aX
    refine ⟨fun y v => iv (W y) *ᵥ Jc y v, fun v a => Reg.dot (fun j => Reg.iv Wr Wd a j) (j1 v), fun y => ?_⟩
    obtain ⟨b1, b2, T, b3⟩ := j2 y
    refine ⟨fun a => ?_, fun f v => ?_, T.trans (eqm (Wd y)).symm, fun v => ?_⟩
    · obtain ⟨c, c0, hc⟩ := b1 a
      refine ⟨c * (s y ⬝ᵥ x y (.inl a))⁻¹, mul_pos c0 (inv_pos.2 (sp y _)), ?_⟩
      show iv (W y) *ᵥ Jc y (e a) = _
      rw [hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, iv_mul (Wd y), Matrix.one_mulVec, mul_smul]
    · have := b2 f v; rw [iv_dot] at this; exact this
    · rw [LinearEquiv.trans_apply, b3, eqm_symm]

theorem glueAllx (D : ℕ) (hD : 3 ≤ D) : GlueThmx D := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact glueThmx (by omega) (PT4.Jc.goodTables (by omega) (PT4.Fdm.W.famHost r))

end glue

end PaperM.Glue
