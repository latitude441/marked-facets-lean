/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.TouchingFaceSteps.Connected

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
One table of polytopes is realized; the marked faces may touch.

(a) Take the realization Q_y itself in the last clause of `RealizedT`: its class goes to y, so its marked vertices have the joint class g_y.
(b) `fam_reg`: the vertices are regular on the model S', the face lattice is one, so the form of a facet, taken as the sum over all lists of d vertices of the facet of (the determinant form times its value at a vertex off the facet), is regular and has a constant table. `glue_tab`, over S': star all sets of two or more vertices that lie in no marked face (`star_all`). By `mp_end` and `top_end` the new family satisfies the input `FamT` of the truncation (`Library/TwoFacesMeeting/Tops.lean`): marked vertices of a face form a face; the unmarked vertices are connected, there is one; each marked vertex has an unmarked neighbour. `fam_top` gives a family in which each unmarked vertex is simple (`TopFam`), with the same marked vectors. `glueAll` gives polytopes Q'_y with more than N vertices, with regular vertices and one face lattice, whose class space is S', and in each realization of the class y the marked vertices are (1, vertex of Q_y) up to one linear bijection and positive factors. So the face lists and the dimensions of the marked faces are those of Q_y (`mark_face`, `rk_joint`). `realized_of_table`: go back from S' to S by the homeomorphism of the model, and compose with the joint class of Q_y and g_y.
(c) (a) and (b).

=== STATEMENTS
`touch : 3 <= D -> TouchThm D`; the words are in `Definitions.lean`: for every non-empty basic S and every figure (faces B_j that cover the finite set M of marked names, that may meet in any way): (a) realized => one table of polytopes over a model contains the figure; (b) such a table with (U1), (U2) at ONE point y => realized, with more than N vertices for each N; (c) if each polytope that contains the figure has (U1), (U2): table <=> realized.

=== FIDELITY
`touch` has only the hypothesis 3 <= D. The polytope of the table and the polytope of the realization are different: the first one is starred, cut and glued. (U1), (U2) are needed at one point only. They are sufficient conditions; that something like them is needed is not claimed. No published theorem is a hypothesis.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Tou
open PT4.Dm PT4.Jq
open PT4.Fp (Reg)
open PT4.Fa (Reg.one Reg.zero Reg.dot)
open PT4.Jl (nFm nFm_val ext_ft Ft)
open PT4.Fac (On Ed Cl mkd FamT fam_top mark_face lst_of Lst.face)
open PT4.Dma.C1 (ve)
open PT4.Coo (vf_ve hpoly_ve Jd jd_ve)
open PT4.GConv (isFace_vf)
open PT4.Noc (FacA rk_joint)
open PT4.Dw (comb_iff facA_of)
open PT4.Dg (facA_ne)
open PT4.Jm (isM_trans)
open PT4Fin (Eh hom)

variable {D : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- a family of polytopes with regular vertices and one face lattice has regular facet forms and one table -/
theorem fam_reg {U : Type} [Fintype U] {Q : Basic E H → U → Fin (D + 1) → ℝ} (y0 : Basic E H) (qr : ∀ u k, Reg E H fun y => Q y u k) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) :
    ∃ (Φ : Type) (_ : Fintype Φ) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → U → Prop), (∀ y, Pol (fun u => (ve (Q y u) : EV (D + 2))) (l y)) ∧ (∀ y f u, l y f ⬝ᵥ ve (Q y u) = 0 ↔ Z f u) ∧ (∀ u k, Reg E H fun y => (ve (Q y u) : EV (D + 2)) k) ∧ ∀ f k, Reg E H fun y => l y f k := by
  classical
  let L : Set (Set U) := {Z | PU6.IsFace (Q y0) Z}
  have : Fintype (Ft L) := Fintype.ofFinite _
  have hL : ∀ y Z, PT4.Jl.Fc (fun u => (ve (Q y u) : EV (D + 2))) Z ↔ Z ∈ L := fun y Z => by
    refine Iff.trans ?_ ((vf_ve (Q y) Z).trans (comb_iff (hC y y0) Z))
    constructor
    · rintro ⟨q, h1, h2⟩; exact ⟨vd q, h1, h2⟩
    · rintro ⟨f, h1, h2⟩; exact ⟨dv f, fun v hv => by rw [dv_dot]; exact h1 v hv, fun v hv => by rw [dv_dot]; exact h2 v hv⟩
  have hp : ∀ y, PU6.HPoly fun u => (ve (Q y u) : EV (D + 2)) := fun y => hpoly_ve (hP y)
  have xr : ∀ u k, Reg E H fun y => (ve (Q y u) : EV (D + 2)) k := fun u k => by
    refine Fin.cases ?_ (fun i => ?_) k
    exacts [Reg.one, qr u i]
  have ex : ∀ f : Ft L, ∃ d, d ∉ f.1 := fun f => (Set.ne_univ_iff_exists_notMem _).1 f.2.2.1
  choose d hd using ex
  have E' : ∀ y (f : Ft L), Ext (fun u => (ve (Q y u) : EV (D + 2))) f.1 := fun y f => (ext_ft (hL y) _).2 f.2
  have val := fun y (f : Ft L) v => nFm_val (hp y) (E' y f) (hd f) v
  refine ⟨Ft L, inferInstance, fun y f => nFm (fun u => (ve (Q y u) : EV (D + 2))) f.1 (d f), fun f v => v ∈ f.1, fun y => pol_of (hp y) _ (fun f => f.1) (fun f u => (val y f u).1) (fun f u => (val y f u).2) (E' y) (fun f f' h => Subtype.ext h) fun T hT => ⟨⟨T, (ext_ft (hL y) _).1 hT⟩, rfl⟩,
    fun y f u => (val y f u).2, xr, fun f k => ?_⟩
  have : Fintype (Fin (D + 1) → f.1) := Fintype.ofFinite _
  have e : (fun y => nFm (fun u => (ve (Q y u) : EV (D + 2))) f.1 (d f) k) = fun y => ∑ c : Fin (D + 1) → f.1, ((PT4.Fdm.aF fun i => (ve (Q y (c i)) : EV (D + 2))) ⬝ᵥ ve (Q y (d f))) * (PT4.Fdm.aF fun i => (ve (Q y (c i)) : EV (D + 2))) k := by
    funext y; unfold nFm; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  rw [e]
  have ar : ∀ (c : Fin (D + 1) → f.1) k, Reg E H fun y => (PT4.Fdm.aF fun i => (ve (Q y (c i)) : EV (D + 2))) k := fun c k => PT4.Fdm.aF_reg (fun i a => xr _ a) k
  exact Reg.sum _ fun c => (Reg.dot (ar c) (xr _)).mul (ar c k)

variable {M J : Type} [Fintype M] [Nonempty J] {B : J → Set M} {a : J → ℕ} {L : ∀ j, Set (Set (B j))}

/-- the marked face j of a polytope that contains the figure is a face list (`FacA`) -/
theorem facA_fig {U : Type} [Fintype U] {P : U → Fin (D + 1) → ℝ} (hP : PU6.IsPolytope P) {k : M → U} (K : MkT P B a L k) (j : J) : FacA (a j) (L j) fun v : B j => (ve (P (k v)) : EV (D + 2)) :=
  facA_of hP (e := fun v : B j => k v) (fun v v' h => Subtype.ext (K.inj h)) (by have := K.fac j; rwa [Set.image_eq_range] at this) (K.rk j) (K.ls j) Jd (k := fun _ => 1) fun v => ⟨one_pos, by rw [one_smul]; exact jd_ve _ _⟩

/-- **THE GLUE**: over a non-empty basic set, a regular family of polytopes with one table that contains the figure, with (U1) and (U2) at one point, gives a polytope whose class space is this basic set -/
theorem glue_tab [Fintype s] (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {U : Type} [Fintype U] {Q : Basic E H → U → Fin (D + 1) → ℝ} {k : M → U} (qr : ∀ u k, Reg E H fun y => Q y u k) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U))
    (K : ∀ y, MkT (Q y) B a L k) (cov : ∀ m, ∃ j, m ∈ B j) (fr : ∃ y, FreeT (Q y) B k) (N : ℕ) :
    ∃ (U' : Type) (_ : Fintype U') (Q' : Basic E H → U' → Fin (D + 1) → ℝ) (e : M → U'), (∀ u i, Reg E H fun y => Q' y u i) ∧ (∀ y, PU6.IsPolytope (Q' y)) ∧ (∀ y y', PU6.IsCombIso (Q' y) (Q' y') (Equiv.refl U')) ∧ (∀ y, MkT (Q' y) B a L e) ∧ N < Fintype.card U' ∧
      ∀ y0, ∃ Θ : PT4.G.Cls (Q' y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧
        (∀ (w : PT4.G.Real (Q' y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q' y) w.1 (Equiv.refl U')) ∧
        ∀ w : PT4.G.Real (Q' y0), JointT (fun m => (ve (Q (Θ (PT4.G.cl w)) (k m)) : EV (D + 2))) w.1 e := by
  classical
  obtain ⟨y1, fr1⟩ := fr
  obtain ⟨Φ0, f0, l0, Z0, P0, tb0, xr0, lr0⟩ := fam_reg y1 qr hP hC
  have Kf := fun y j => facA_fig (hP y) (K y) j
  have : Nonempty M := ⟨((facA_ne (Kf y1 (Classical.arbitrary J))).some).1⟩
  have n0 : ∀ f, ∃ w, ¬ Z0 f w := fun f => by
    obtain ⟨w, hw⟩ := (P0 y1).nz f; exact ⟨w, fun h => hw.ne' ((tb0 y1 f w).2 h)⟩
  -- the star steps
  let LT : Finset (Finset U) := Finset.univ.filter fun T => 2 ≤ T.card ∧ ∀ j, ∃ t ∈ T, t ∉ k '' B j
  have mL : ∀ T, T ∈ LT ↔ 2 ≤ T.card ∧ ∀ j, ∃ t ∈ T, t ∉ k '' B j := fun T => by simp only [LT, Finset.mem_filter, Finset.mem_univ, true_and]
  have F0 : StarF E H (fun y u => (ve (Q y u) : EV (D + 2))) Z0 (BBt B k) ∅ (fun y u => (ve (Q y u) : EV (D + 2))) l0 Z0 id := by
    refine ⟨P0, tb0, xr0, lr0, Function.injective_id, fun _ _ => rfl, fun f => ⟨f, fun _ h => h⟩, fun T h => h.elim, fun u h => (h u rfl).elim, ?_, fun u h => (h u rfl).elim⟩
    rintro _ ⟨j, rfl⟩ v hv
    obtain ⟨ψ, h0, h1⟩ := (vf_ve _ _).2 ((K y1).fac j)
    have n0 : ∀ w, 0 ≤ dv ψ ⬝ᵥ (ve (Q y1 w) : EV (D + 2)) := fun w => by
      rw [dv_dot]
      by_cases h : w ∈ k '' B j
      exacts [(h0 w h).ge, (h1 w h).le]
    have z := Lst.face (lst_of (P0 y1) (tb0 y1)) n0 (w := v) fun f hf => hv f fun b hb => hf b (by rw [dv_dot]; exact h0 b hb)
    rw [dv_dot] at z
    by_contra q
    exact (h1 v fun h => q ⟨v, h, rfl⟩).ne' z
  obtain ⟨W, Φ, i1, i2, x, l, Z, e, F⟩ := star_all y1 n0 LT (fun T hT => ⟨((mL T).1 hT).1, by rintro _ ⟨j, rfl⟩; exact ((mL T).1 hT).2 j⟩) F0
  have hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ (↑LT : Set (Finset U)) := fun T h h' => Finset.mem_coe.2 ((mL T).2 ⟨h, h'⟩)
  obtain ⟨con, un, nb⟩ := top_end hD y1 (P0 y1) (tb0 y1) (fun j => (K y1).fac j) fr1 F hT (fun T h => (mL T).1 (Finset.mem_coe.1 h)) cov
  have FT : FamT E H (fun y m => (ve (Q y (k m)) : EV (D + 2))) (Set.range B) x l Z fun m => e (k m) := by
    refine ⟨F.pol, F.tab, F.xr, F.lr, fun m m' h => (K y1).inj (F.inj h), fun y m => F.ex y (k m), mp_end F hT cov, con, un, ?_⟩
    rintro _ ⟨j, rfl⟩ v hv
    obtain ⟨_, ⟨m, hm, rfl⟩, q⟩ := F.cl _ ⟨j, rfl⟩ v fun f hf => hv f fun b hb => hf _ ⟨b, hb, rfl⟩
    exact ⟨m, hm, q⟩
  -- the truncation and the glueing theorem
  obtain ⟨G, Φ', j1, j2, X, l', Z', T, tx, cl⟩ := fam_top y1 hD FT fun m => .inl (nb m)
  obtain ⟨U', fU, Q', e', a1, a2, a3, a4, -, -, a7, a8, -, a10, a11⟩ := PT4.Dd.glueAll D hD s E H ne _ _ _ _ _ _ T N
  have jt : ∀ y (w : U' → Fin (D + 1) → ℝ), PU6.IsProjIso (Q' y) w (Equiv.refl U') → JointT (fun m => (ve (Q y (k m)) : EV (D + 2))) w e' := fun y w h => by
    obtain ⟨T0, c, t1, -⟩ := a7 y U' w (Equiv.refl U') h
    exact ⟨T0, c, fun m => ⟨(t1 m).1, by have := (t1 m).2; rw [tx] at this; exact this⟩⟩
  have fa : ∀ y j, PU6.IsFace (Q' y) (e' '' B j) := fun y j => a8 _ (cl _ ⟨j, rfl⟩) y
  refine ⟨U', fU, Q', e', a10, a3, a4, fun y => ⟨a1, fa y, fun j => ?_, fun j Y => ?_⟩, a2, fun y0 => ?_⟩
  · obtain ⟨T0, c, h⟩ := jt y (Q' y) (PT4.G.proj_refl _)
    exact rk_joint T0 (fun v : B j => h v) (Kf y j)
  · obtain ⟨T0, c, h⟩ := jt y (Q' y) (PT4.G.proj_refl _)
    have h1 := fa y j
    rw [Set.image_eq_range] at h1
    exact (isFace_vf _ _).trans (mark_face (Kf y j) (e := fun v : B j => e' v) (fun v v' h => Subtype.ext (a1 h)) ((isFace_vf _ _).1 h1) T0 (fun v : B j => h v) Y)
  · obtain ⟨Θ, b1, b2⟩ := a11 y0
    exact ⟨Θ, b1, b2, fun w => jt _ _ ((b2 w _).1 rfl)⟩

/-- **(b)**: one table over a model, with (U1) and (U2) at one point, is realized -/
theorem realized_of_table [Fintype s] (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {g : Basic E H → M → EV (D + 2)} (cov : ∀ m, ∃ j, m ∈ B j) {U : Type} [Fintype U] {Q : Basic E H → U → Fin (D + 1) → ℝ} {k : M → U} {s' : Type} [Fintype s'] {E' H' : Finset (MvPolynomial s' ℚ)} {θ : Basic E' H' ≃ₜ Basic E H}
    (R : TabT θ B a L Q k) (jo : ∀ y, JointT (g y) (Q y) k) (fr : ∃ y, FreeT (Q y) B k) (N : ℕ) : RealizedT N E H B a L g := by
  have ne' : (Basic E' H').Nonempty := ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩
  obtain ⟨y1, fr1⟩ := fr
  obtain ⟨U', fU, Q', e, r1, r2, r3, r4, r5, r6⟩ := glue_tab hD ne' (Q := fun y => Q (θ y)) R.reg (fun y => R.pol _) (fun y y' => R.cmb _ _) (fun y => R.fig _) cov ⟨θ.symm y1, by rw [θ.apply_symm_apply]; exact fr1⟩ N
  refine ⟨U', fU, fun y => Q' (θ.symm y), e, s', inferInstance, E', H', θ, ⟨R.mod, fun u i => by simpa using r1 u i, fun y => r2 _, fun y y' => r3 _ _, fun y => r4 _⟩, r5, fun y0 => ?_⟩
  obtain ⟨Θ, t1, t2, t3⟩ := r6 (θ.symm y0)
  refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => ?_⟩
  · rw [← t2]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]
  · obtain ⟨T, c, hc⟩ := t3 w
    obtain ⟨T', c', hc'⟩ := jo (θ (Θ (PT4.G.cl w)))
    refine ⟨T.trans (Jd.symm.trans T'), fun m => c m * c' m, fun m => ⟨mul_pos (hc m).1 (hc' m).1, ?_⟩⟩
    show T' (Jd.symm (T (hom w.1 (e m)))) = _ • g (θ (Θ (PT4.G.cl w))) m
    rw [(hc m).2, map_smul, map_smul]
    show c m • T' (Jd.symm (Jd (hom (Q (θ (Θ (PT4.G.cl w)))) (k m)))) = _
    rw [LinearEquiv.symm_apply_apply, (hc' m).2, smul_smul]

/-- **MARKED FACES THAT MAY TOUCH, EVERY BASIC SET S, EVERY DIMENSION d = D + 1 >= 4**: the statement `TouchThm D` -/
theorem touch (hD : 3 ≤ D) : TouchThm D := by
  intro s _ E H ne M J _ _ B a L g cov
  have b : ∀ (U : Type) [Fintype U] (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : M → U) (s' : Type) [Fintype s'] (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
      TabT θ B a L Q e → (∀ y, JointT (g y) (Q y) e) → (∃ y, FreeT (Q y) B e) → ∀ N, RealizedT N E H B a L g := fun U _ Q e s' _ E' H' θ R jo fr N => realized_of_table hD ne cov R jo fr N
  refine ⟨fun N => table_of_realized, b, fun fr N => ⟨table_of_realized, ?_⟩⟩
  rintro ⟨U, fU, Q, e, s', fs, E', H', θ, R, jo⟩
  let y1 : Basic E H := ⟨_, ne.some_mem⟩
  exact b U Q e s' E' H' θ R jo ⟨y1, fr U (Q y1) e (R.pol y1) (R.fig y1)⟩ N

end PT4.Tou
