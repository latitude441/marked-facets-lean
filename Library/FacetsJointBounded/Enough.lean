/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.ChainSpace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The half "if" for a bounded family, S not compact: the end proof.
The map S -> T, y -> (normal form of (g y, l y), H(w_0(y), y), .., H(w_N(y), y)). Its last matrices are the frame map of the normal form, because P(y) takes the vectors M_j of (g y, l y) to those of the normal form (`mM_lin`). Two neighbours are at the distance at most delta, so the segment stays in the closed neighbourhood Q' of Q. `ExtC` over T, `pull_ext` along the map, `ext_back` for P, k. For a general S: a closed model (`modelEx`), the data go up to the model, `extReal`, `realModel`.

Notes on the statements. No cited theorem.

=== STATEMENTS
* ext_cl, ifB_of : The theorems ext_cl and ifB_of have the proposition ExtC as a hypothesis, in view.
* pull : The data go back along a map
* mM_nf : The vectors M_j of the normal form
-/

/-! # Facets joint bounded: enough

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

theorem expl_pull {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)} {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ) {f : Basic E H → ℝ} (h : Expl E H f) : Expl E' H' fun y => f (θ y) := by
  induction h with
  | reg h => exact .reg (PT4.Jm.pullM hθ h)
  | con h => exact .con h
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ h0 a => exact .inv a fun y => h0 _
  | sqrt _ h0 a => exact .sqrt a fun y => h0 _

/-- the data go back along a map -/
theorem BndD.pull {S S' : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {F' : Set (S' → ℝ)} {G' : Set (I × S' → ℝ)} (φ : S' → S) (hF : ∀ f ∈ F, (fun y => f (φ y)) ∈ F') (hG : ∀ f ∈ G, (fun x : I × S' => f (x.1, φ x.2)) ∈ G')
    {j0 : J} {g : S → ∀ j, V j → EV 5} {l a b c d B B' A P R k K0 κ Ho Q} (D : BndD F G j0 L g l a b c d B B' A P R k K0 κ Ho Q) :
    BndD F' G' j0 L (fun y => g (φ y)) (fun j y => l j (φ y)) a b c d B B' (fun j y => A j (φ y)) (fun y => P (φ y)) (fun y => R (φ y)) (fun y => k (φ y)) K0 κ (fun j x => Ho j (x.1, φ x.2)) Q where
  lF j i := hF _ (D.lF j i)
  pos y := D.pos _
  cor := D.cor
  rel y := D.rel _
  pF i n := hF _ (D.pF i n)
  rF i n := hF _ (D.rF i n)
  rp y := D.rp _
  kF j v := hF _ (D.kF j v)
  k0 y := D.k0 _
  cK := D.cK
  sK := D.sK
  mK y := D.mK _
  hG j a b := hG _ (D.hG j a b)
  h1 x := D.h1 _
  hs j y := D.hs j _
  he j y := D.he j _
  cQ := D.cQ
  sQ := D.sQ
  mQ x := D.mQ _

/-- the vectors M_j of the normal form -/
theorem mM_nf (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (P0 : PosM g l) {P R : Matrix (Fin 5) (Fin 5) ℝ} (RP : R * P = 1) {k : ∀ j, V j → ℝ} (k0 : ∀ j v, 0 < k j v) (a b c d : ∀ j, V j) (j : J) (n : Fin 4) :
    mM (fun j => l j ᵥ* R) (fun j v => k j v • (P *ᵥ g j v)) a b c d j n = P *ᵥ mM l g a b c d j n := by
  have := PT4.Jk.mM_lin (g := fun j v => k j v • (P *ᵥ g j v)) (h := g) (T := P.mulVecLin) (l := fun j => l j ᵥ* R) (m := l) (β := 1) one_ne_zero
    (fun j z => by rw [mulVecLin_apply, dotProduct_mulVec, vecMul_vecMul, RP, vecMul_one, one_mul]) (k := fun j v => (k j v)⁻¹) (fun j v => inv_pos.2 (k0 j v))
    (fun j v => by rw [mulVecLin_apply, smul_smul, inv_mul_cancel₀ (k0 j v).ne', one_smul]) (fun j v => (PT4.JqE.sg_pos J2 P0 j v).ne') a b c d j n
  rw [one_smul] at this
  exact this.symm

/-- S closed, not compact: a bounded family has an explicit extension -/
theorem ext_cl (hE : ExtC) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (cl : IsClosed (Basic E H)) {j0 : J} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5}
    (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (D : BndFr j0 L g) : ∃ l, ExtM {f | Expl E H f} l g := by
  classical
  obtain ⟨l, a, b, c, d, B, B', A, P, R, k, K0, κ, Ho, Q, D⟩ := D
  have hF := PT4.Jl.expl_cls E H
  have hG := D.hG
  rw [csG_eq (basic_dn E H)] at hG
  obtain ⟨δ, δ0, hδ⟩ := D.cQ.exists_cthickening_subset_open (isOpen_W J) D.sQ
  have cQ' : IsCompact (Metric.cthickening δ Q) := D.cQ.cthickening
  obtain ⟨C, hC⟩ := D.cQ.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 0)
  have M0 : 0 < M := by exact_mod_cast (le_max_right _ _).trans_lt hM
  obtain ⟨N, w, w1, w0, wN, ws⟩ := chain_of (basic_dn E H) (ι := J × Fin 4 × Fin 4) (f := fun e x => Ho e.1 x e.2.1 e.2.2) (fun e => hG _ _ _) M0 (fun e x => by
    have h1 := hC _ (D.mQ x)
    have h2 := ((norm_le_pi_norm ((fun j a b => Ho j x a b : Md J) e.1 e.2.1) e.2.2).trans (norm_le_pi_norm ((fun j a b => Ho j x a b : Md J) e.1) e.2.1)).trans (norm_le_pi_norm (fun j a b => Ho j x a b : Md J) e.1)
    exact (h2.trans h1).trans ((le_max_left _ _).trans hM.le)) δ0
  let nf : Basic E H → (∀ j, V j → EV 5) × (J → EV 5) := fun y => (fun j v => k y j v • (P y *ᵥ g y j v), fun j => l j y ᵥ* R y)
  let q : ℕ → Basic E H → Md J := fun i y j a b => Ho j (w i y, y) a b
  have qQ : ∀ i y, q i y ∈ Q := fun i y => D.mQ _
  have qQ' : ∀ i y, q i y ∈ Metric.cthickening δ Q := fun i y => Metric.self_subset_cthickening _ (qQ i y)
  let θ : Basic E H → TT K0 (Metric.cthickening δ Q) N κ a b c d j0 := fun y => ⟨(⟨nf y, D.mK y⟩, fun i => ⟨q i y, qQ' i y⟩),
    { st := fun j a b => by show Ho j (w 0 y, y) a b = _; rw [w0, D.hs]
      en := fun j n e => by
        show mM (nf y).2 (nf y).1 a b c d j n e = ∑ i, Ho j (w N y, y) i n * mM (nf y).2 (nf y).1 a b c d j0 i e
        have h := fun j n => mM_nf J2 (D.pos y) (D.rp y) (D.k0 y) a b c d j n
        have h2 := congrArg (P y *ᵥ ·) (D.rel y j n)
        simp only [mulVec_sum, mulVec_smul] at h2
        rw [← h j n] at h2
        simp only [← h _ _] at h2
        rw [wN, D.he]
        refine (congrFun h2 e).trans ?_
        rw [Finset.sum_apply]; rfl
      on := fun i a b => by show Ho j0 (w i y, y) a b = _; rw [D.h1]
      sg := fun i t => by
        refine Metric.mem_cthickening_of_dist_le _ (q i y) δ Q (qQ i y) ?_
        refine (dist_pi_le_iff δ0.le).2 fun j => (dist_pi_le_iff δ0.le).2 fun a => (dist_pi_le_iff δ0.le).2 fun b => ?_
        show |(1 - (t : ℝ)) * Ho j (w i y, y) a b + (t : ℝ) * Ho j (w (i + 1) y, y) a b - Ho j (w i y, y) a b| ≤ δ
        have h := ws i i.2 y (j, a, b)
        rw [abs_sub_comm] at h
        have e : (1 - (t : ℝ)) * Ho j (w i y, y) a b + (t : ℝ) * Ho j (w (i + 1) y, y) a b - Ho j (w i y, y) a b = (t : ℝ) * (Ho j (w (i + 1) y, y) a b - Ho j (w i y, y) a b) := by ring
        rw [e, abs_mul, abs_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans h }⟩
  have : CompactSpace (TT K0 (Metric.cthickening δ Q) N κ a b c d j0) := cT J2 D.cK cQ' D.sK
  have : Nonempty (TT K0 (Metric.cthickening δ Q) N κ a b c d j0) := ⟨θ ⟨_, ne.some_mem⟩⟩
  have cg : ∀ j v, CV (Cn (TT K0 (Metric.cthickening δ Q) N κ a b c d j0)) fun t => t.1.1.1.1 j v := fun j v i =>
    (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))))
  obtain ⟨l1, X⟩ := hE _ J j0 V L (fun t : TT K0 (Metric.cthickening δ Q) N κ a b c d j0 => t.1.1.1.1) J2 cg (fun t j => (D.sK _ t.1.1.2).2 j) (fr_T hδ D.sK D.cor)
  have n1 : ∀ j v, CV {f | Expl E H f} fun y => k y j v • (P y *ᵥ g y j v) := fun j v => CV.smul hF (D.kF j v) fun i => cls_dot hF (fun n => D.pF i n) (gr j v)
  have n2 : ∀ j, CV {f | Expl E H f} fun y => l j y ᵥ* R y := fun j i => cls_dot hF (D.lF j) fun n => D.rF n i
  obtain ⟨l2, X2⟩ := pull_ext crT_c crT_i X cl θ (fun i => by
    rcases i with i | i | i
    · exact expl_cd (n1 i.1.1 i.1.2 i.2)
    · exact expl_cd (n2 i.1 i.2)
    · exact w1 i.2 i.1) n1
  exact ext_back hF D.rF D.rp D.kF D.k0 X2

end

/-- **THE HALF "IF" FOR A BOUNDED FAMILY**, from the extension theorem over compact spaces -/
theorem ifB_of (hE : ExtC) : IfB := by
  intro s _ E H ne J _ j0 V _ L g J2 gr fac D
  obtain ⟨s', _, E', H', θ, cl, mo, -⟩ := PT4.Jm.modelEx s E H 0 Fin.elim0 fun i => i.elim0
  have ne' : (Basic E' H').Nonempty := ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩
  obtain ⟨l, a, b, c, d, B, B', A, P, R, k, K0, κ, Ho, Q, D⟩ := D
  have D' : BndFr j0 L fun y => g (θ y) := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, D.pull (F' := {f | Expl E' H' f}) (G' := CsG (Basic E' H')) θ (fun f hf => expl_pull mo hf) fun f hf => by
    rw [csG_eq (basic_dn E H)] at hf
    rw [csG_eq (basic_dn E' H')]
    exact cdt_pull θ.continuous mo hf⟩
  obtain ⟨l', X⟩ := ext_cl hE ne' cl J2 (fun j v i => expl_pull mo (.reg (gr j v i))) D'
  exact realModel s s' E H E' H' θ mo J V L g (extReal s' E' H' ne' J J2 V L _ l' (fun y j => fac _ j) X)

end PT4.JqBd
