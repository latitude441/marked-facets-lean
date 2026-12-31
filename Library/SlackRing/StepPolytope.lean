/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.StepRing
public import Library.SlackRing.Recognition
public import Library.LocalStructure.AllTestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the ring A_P for the polytopes of the step systems of the paper on projectively unique polytopes. The paper takes the base host of Appendix A here.

=== HAND PROOF
Let E be a step system whose solutions all satisfy the bounds `Nr`, v0 a solution and P the polytope of v0 in the layout. The layout gives all realizations of P: each is projectively equivalent, with names, to the polytope of one solution.
(1) `chi_gB`: the columns and the caps are values in B_E (`lift_vals`), so there are vectors g_i over B_E whose images at each A-point z are the vectors of z.
(2) `xz_eqv`: those are equivalent to the realization of z, by an invertible real matrix. So (real) of `Rep` holds.
(3) (all): let c be a class. The engine gives a solution y with the polytope of y in the class c. Each realization over A near it is equivalent to the realization of an A-point near y (`surjS`).
(4) (gen): let t be a name. There is a column τ with the number x = h + z_t, h an integer. The sides 0 and 1 of the first polygon are x(x - 1) and (x - 1)(x - 2) at x, and are 6 and 2 at the column 3. So a0 = x(x - 1), a1 = (x - 1)(x - 2), b0 = 6, b1 = 2, and x(3 a0 b1 - a1 b0) = 12 x (x - 1) = 6 a0 b1. The number 12(x - 1) is a unit since x > 4 at the real points.
Each column has a valid cell (`col_cell`): if not, all forms of valid cells at the side τ have the column τ + 1 with the number x', and all are 0 at (x', -1, 0, 0, 0), but their common kernel is the line of the side τ. A valid cell is a facet (`cell_fac`).
By `recognize`, A_P is isomorphic to B_E.

=== STATEMENTS
`col_cell`, `cell_fac`, `xz_eqv`, `chi_gB`, `step_rep`, `step_ring`.
FIDELITY. `step_ring`: for each step system E with E.Ok and with the bounds at all solutions, each N and each solution v0, for each spanning forest T: A_P ≅ B_E over ℚ, P the polytope of v0, by an isomorphism that takes the points of S_E to the points of M(P) (`PtIso`). A_P is `AP`, B_E is `BE`. The polytope has rational or irrational coordinates, as v0 has. This is the general statement for the rings B_E; the step from an ideal I to a step system is not in this file.
-/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb PT4.GConv
set_option linter.unusedSectionVars false
namespace PT4.SlackRing

section cells

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- a valid cell is a facet -/
theorem cell_fac [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) {t : ZMod (N1 + c + 100 + 1)} {r : ZMod (mm M1)} (o : okc N1 M1 c X C t r) :
    PT4Fin.IsFacet (Qc N1 M1 c X C h) {v | Incc N1 M1 c X C t r v} := by
  subst h
  have k := cell_facet hA ((okc_iff t r).1 o)
  have e : {v | Incc N1 M1 X.card X C t r v} = {v | Inc N1 M1 X C t r v} := by
    ext v
    rcases v with i | j | κ
    · exact Iff.rfl
    · exact Iff.rfl
    · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
      rw [EE_cap]; exact Iff.rfl
  rw [e]; exact k

/-- each column has a valid cell -/
theorem col_cell [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) (τ : ZMod (N1 + c + 100 + 1)) : ∃ r, okc N1 M1 c X C τ r := by
  by_contra q
  push Not at q
  obtain ⟨l, hl⟩ := ker_c hA h (.inl τ) ![col N1 X (τ + 1).val, -1, 0, 0, 0] fun t r o hi => by
    have hi' : t = τ ∨ t = τ + 1 := hi
    rcases hi' with rfl | rfl
    · exact absurd o (q r)
    · simp [T, pt]
  have h2 := congrFun hl 2
  have h1 := congrFun hl 1
  have e : (gv N1 M1 c X C (.inl τ)) 2 = side (N1 + c + 100 + 1) (col N1 X) τ.val 2 := rfl
  rw [Pi.smul_apply, e, smul_eq_mul] at h2
  have l0 : l = 0 := by
    unfold side at h2
    split_ifs at h2 <;> simp at h2 <;> first | exact h2.symm | exact h2
  rw [l0, zero_smul] at h1
  simp at h1

end cells

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R}

/-- the realization of an A-point is equivalent to its vectors in the layout -/
theorem xz_eqv {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (N : ℕ) (h : E.Ok) {v0 : I → ℝ} (h0 : E.Sl v0) (n0 : E.Nr v0) (z : I → A) :
    Eqv L (XZ (N := N) h h0 n0 z) (gvecA (nc E N) (mm (lay E N).M1) (liftC E N v0 z) (fun k => (k : A)) (liftE E N v0 z)) := by
  let θ := thC (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1
  have qp : (Qm θ).map (algebraMap ℝ A) * (Pm θ).map (algebraMap ℝ A) = 1 := by rw [← Matrix.map_mul, QP, Matrix.map_one _ (map_zero _) (map_one _)]
  have pq : (Pm θ).map (algebraMap ℝ A) * (Qm θ).map (algebraMap ℝ A) = 1 := by rw [← Matrix.map_mul, PQ, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨LinearEquiv.ofLinearMap (Matrix.mulVecLin ((Qm θ).map (algebraMap ℝ A))) (Matrix.mulVecLin ((Pm θ).map (algebraMap ℝ A)))
    (LinearMap.ext fun x => by show (Qm θ).map (algebraMap ℝ A) *ᵥ ((Pm θ).map (algebraMap ℝ A) *ᵥ x) = x; rw [Matrix.mulVec_mulVec, qp, Matrix.one_mulVec])
    (LinearMap.ext fun x => by show (Pm θ).map (algebraMap ℝ A) *ᵥ ((Qm θ).map (algebraMap ℝ A) *ᵥ x) = x; rw [Matrix.mulVec_mulVec, pq, Matrix.one_mulVec]), fun _ => 1, fun i => ⟨by simp, ?_⟩⟩
  show (Qm θ).map (algebraMap ℝ A) *ᵥ ((Pm θ).map (algebraMap ℝ A) *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, qp, Matrix.one_mulVec, one_smul]

/-- the vectors over B_E go to the vectors of the A-point -/
theorem chi_gB {A : Type} [CommRing A] {B : Type} [CommRing B] (χ : B →+* A) {κ : Type} {n m : ℕ} [NeZero n] {cB : ℕ → B} {eB : κ → Fin 5 → B} {fA : ℕ → A} {eA : κ → Fin 5 → A}
    (h1 : ∀ t, t < n → χ (cB t) = fA t) (h2 : ∀ k j, χ (eB k j) = eA k j) (i : ZMod n ⊕ ZMod m ⊕ κ) (j : Fin 5) :
    χ (gvecA n m cB (fun k => (k : B)) eB i j) = gvecA n m fA (fun k => (k : A)) eA i j := by
  have p : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases i with t | r | k
  · have ht := ZMod.val_lt t
    simp only [gvecA, sideA]
    split_ifs with q
    · fin_cases j <;> simp [h1 _ ht, h1 _ q]
    · fin_cases j <;> simp [h1 _ ht, h1 _ p]
  · simp only [gvecA, sideA]
    split_ifs with q <;> fin_cases j <;> simp
  · exact h2 k j

/-- the polytope of a solution in the layout -/
noncomputable abbrev PS (N : ℕ) (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) {v0 : I → ℝ} (h0 : E.Sl v0) : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 4 → ℝ :=
  Qc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) (lay_grid N h h0 (hn v0 h0)).2.1

/-- THE VECTORS OVER B_E REPRESENT ALL REALIZATIONS OF THE POLYTOPE OF A SOLUTION -/
theorem step_rep (N : ℕ) (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) {v0 : I → ℝ} (h0 : E.Sl v0) :
    ∃ gB : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → BE E, Rep (PS N h hn h0) (SE E) gB := by
  let inp := lay_input E N h (Y := {v : I → ℝ // E.Sl v}) Subtype.val (fun y => y.2) (fun y => hn _ y.2) Subtype.val_injective fun v hv => ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨e1, e2, -, e4, -⟩ := PT4.Eng.engine_Qc inp
  let y0 : {v : I → ℝ // E.Sl v} := ⟨v0, h0⟩
  obtain ⟨cB, eB, hB⟩ := lift_vals h N
  let gB : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → BE E := gvecA (nc E N) (mm (lay E N).M1) cB (fun k => (k : BE E)) eB
  have toC : ∀ {x} (_ : x ∈ SE E) {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {z : I → A} {χ : BE E →+* A}, Sol x L z χ → Cx x L z χ := fun hx _ _ _ _ _ _ hs =>
    ⟨hx, apt_of hs.res hs.zero, hs.val⟩
  have vec : ∀ {x} (_ : x ∈ SE E) {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {z : I → A} {χ : BE E →+* A}, Sol x L z χ →
      (fun i k => χ (gB i k)) = gvecA (nc E N) (mm (lay E N).M1) (liftC E N (cx x) z) (fun k => (k : A)) (liftE E N (cx x) z) := fun hx A _ _ L z χ hs => by
    have k := hB _ A L z χ (toC hx hs)
    funext i j
    exact chi_gB χ k.1 k.2 i j
  have re : ∀ {x} (hx : x ∈ SE E) {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {z : I → A} {χ : BE E →+* A}, Sol x L z χ →
      Eqv L (XZ (N := N) h (se_sl hx) (hn _ (se_sl hx)) z) fun i k => χ (gB i k) := fun hx A _ _ L z χ hs => by
    rw [vec hx hs]; exact xz_eqv N h _ _ z
  refine ⟨gB, ⟨fun x hx A _ _ L z χ hs => ?_, fun c => ?_, fun t => ?_⟩⟩
  · exact ⟨⟨inp.Q ⟨cx x, se_sl hx⟩, e1 _, e2 y0 _⟩, _, map_ok h (se_sl hx) (hn _ (se_sl hx)) (toC hx hs).apt, re hx hs⟩
  · obtain ⟨w0, rfl⟩ := PT4.G.cl_surj c
    let _ : Fintype (VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card) := Fintype.ofFinite _
    obtain ⟨y, hy, -⟩ := e4 y0 _ w0.1 (Equiv.refl _) w0.2.2
    obtain ⟨x, hx, ex⟩ := sl_se y.2
    obtain rfl : y = ⟨cx x, se_sl hx⟩ := Subtype.ext ex.symm
    refine ⟨⟨inp.Q ⟨cx x, se_sl hx⟩, e1 _, e2 y0 _⟩, PT4.G.cl_eq.2 hy, x, hx, fun A _ _ L Y hY => ?_⟩
    obtain ⟨z, hz, e⟩ := surjS N h (se_sl hx) (hn _ (se_sl hx)) A L Y hY
    have E5 := Eqv.equivalence L (VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card) 5
    exact ⟨z, hz.res, of_apt hz, fun χ hs => E5.trans (E5.symm e) (re hx hs)⟩
  · have O := lay_ok E N h
    have f0 := fv_fr E h0.bd
    obtain ⟨τ, t1, t2, t3⟩ := code_surj f0 O.slt (y := 2 * (PT4.Gf.hp t : ℤ) + 1) (Or.inr ⟨_, pl_mem E N (.inl (t, false)), rfl⟩)
    have t1' : τ < nc E N := by simpa only [nn, card_XS f0] using t1
    have cy : ∀ y : Lw E, PT4.Arith.col (lay E N).N1 (Xv E N y.1) τ = (PT4.Gf.hp t : ℝ) + y.1 t := fun y => by
      have fε := fv_fr E y.2.1
      rw [(col_code fε O.slt (t := τ) (by simp only [nn, card_XS fε]; exact t1')).1, ← cd_eq f0 fε O.slt t1', t3, vl_odd, fv_h]
      push_cast; ring
    have big : 100 < nc E N := by show 100 < (lay E N).N1 + (lay E N).S.card + 100 + 1; omega
    obtain ⟨hA, hc, -⟩ := lay_grid N h h0 (hn v0 h0)
    have vτ : ((τ : ℕ) : ZMod (nc E N)).val = τ := ZMod.val_cast_of_lt t1'
    have v3 : ((3 : ℕ) : ZMod (nc E N)).val = 3 := ZMod.val_cast_of_lt (by omega)
    obtain ⟨r, hr⟩ := col_cell hA hc ((τ : ℕ) : ZMod (nc E N))
    obtain ⟨r', hr'⟩ := col_cell hA hc ((3 : ℕ) : ZMod (nc E N))
    refine ⟨.inl ((0 : ℕ) : ZMod (nc E N)), .inl ((1 : ℕ) : ZMod (nc E N)), ⟨_, cell_fac hA hc hr⟩, ⟨_, cell_fac hA hc hr'⟩, (PT4.Gf.hp t : ℤ), 3, -1, 6, fun x hx A _ _ L z χ hs => ?_⟩
    have vv : ∀ i, (fun k => χ (gB i k)) = gvecA (nc E N) (mm (lay E N).M1) (liftC E N (cx x) z) (fun k => (k : A)) (liftE E N (cx x) z) i := fun i => congrFun (vec hx hs) i
    have hz := (toC hx hs).apt
    have s0 := se_sl hx
    have n0 := hn _ s0
    obtain ⟨hA', hc', Gr⟩ := lay_grid N h s0 n0
    have Rm := rimA_ok (N := N) h s0 n0 hz
    have small : ∀ s : ℕ, s ≤ 4 → liftC E N (cx x) z s = s := fun s hs' => by
      have k := (liftC_ev ((vals (N := N) h s0 hz).1 s (by omega))).uniq hz.res (van_pt s0 hz) ((ev_const (s : ℝ)).congr fun y => (lay_small N h y.2 s hs').symm)
      rw [k, map_natCast]
    have cτ : liftC E N (cx x) z τ = (PT4.Gf.hp t : A) + z t := by
      have k := (liftC_ev ((vals (N := N) h s0 hz).1 τ t1')).uniq hz.res (van_pt s0 hz) (((ev_const (PT4.Gf.hp t : ℝ)).add (ev_coord t)).congr fun y => (cy y).symm)
      rw [k, map_natCast]
    have van : ∀ (s : ZMod (nc E N)) (q : ZMod (mm (lay E N).M1)), okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) s q →
        ∀ i, Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) s q i →
        tA (liftC E N (cx x) z s.val) (q.val : A) ⬝ᵥ gvecA (nc E N) (mm (lay E N).M1) (liftC E N (cx x) z) (fun k => (k : A)) (liftE E N (cx x) z) i = 0 := fun s q o i hi => by
      have sm := inp.same y0 ⟨cx x, s0⟩
      exact cellA Gr Rm (ZMod.val_lt _) (ZMod.val_lt _) i (form_c hA' hc' i ((okc_same sm s q).1 o) ((incc_same sm s q i).1 hi))
    have g0 : gvecA (nc E N) (mm (lay E N).M1) (liftC E N (cx x) z) (fun k => (k : A)) (liftE E N (cx x) z) (.inl ((0 : ℕ) : ZMod (nc E N))) = ![0, -1, 1, 0, 0] := by
      rw [sidev _ _ (by omega : 0 + 1 < nc E N), small 0 (by omega), small (0 + 1) (by omega)]; simp
    have g1 : gvecA (nc E N) (mm (lay E N).M1) (liftC E N (cx x) z) (fun k => (k : A)) (liftE E N (cx x) z) (.inl ((1 : ℕ) : ZMod (nc E N))) = ![2, -3, 1, 0, 0] := by
      rw [sidev _ _ (by omega : 1 + 1 < nc E N), small 1 (by omega), small (1 + 1) (by omega)]; norm_num
    refine ⟨tA (liftC E N (cx x) z τ) (r.val : A), tA (liftC E N (cx x) z 3) (r'.val : A), fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have := van _ _ hr i hi
      rw [vτ] at this; rw [vv]; exact this
    · have := van _ _ hr' i hi
      rw [v3] at this; rw [vv]; exact this
    · have pz : L.π (z t) = cx x t := hz.res t
      have ps := (s0.bd t).1
      have ph : (15 : ℝ) ≤ (PT4.Gf.hp t : ℝ) := by
        have : 15 ≤ PT4.Gf.hp t := by unfold PT4.Gf.hp; omega
        exact_mod_cast this
      rw [vv, vv, g0, g1, small 3 (by omega), cτ]
      have q1 : ∀ a b : A, tA a b ⬝ᵥ ![0, -1, 1, 0, 0] = a ^ 2 - a := fun a b => by rw [tA_dot]; simp; ring
      have q2 : ∀ a b : A, tA a b ⬝ᵥ ![2, -3, 1, 0, 0] = a ^ 2 - 3 * a + 2 := fun a b => by rw [tA_dot]; simp; ring
      rw [q1, q1, q2, q2]
      refine ⟨L.unit ?_, L.unit ?_, L.unit ?_, ?_⟩
      · simp only [map_sub, map_pow, map_add, map_natCast, pz]
        nlinarith
      · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_natCast]; norm_num
      · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_natCast, map_intCast, pz]
        push_cast; nlinarith
      · push_cast; ring

/-- THE GENERAL STATEMENT FOR THE RINGS OF THE STEP SYSTEMS: A_P OF THE POLYTOPE OF A SOLUTION IS B_E -/
theorem step_ring (N : ℕ) (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) {v0 : I → ℝ} (h0 : E.Sl v0) :
    PU6.IsPolytope (PS N h hn h0) ∧ ∀ T : SimpleGraph (VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card ⊕ Fac (PS N h hn h0)), SpanForest T (graph (PS N h hn h0)) →
      ∃ φ : AP (PS N h hn h0) T ≃ₐ[ℚ] BE E, PtIso φ := by
  let _ : Fintype (VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card) := Fintype.ofFinite _
  have hp := PT4.Cls.poly_c (lay_grid N h h0 (hn v0 h0)).1 (lay_grid N h h0 (hn v0 h0)).2.1
  obtain ⟨gB, H⟩ := step_rep N h hn h0
  exact ⟨hp, fun T hT => recognize hp hT H⟩

end

end PT4.SlackRing
