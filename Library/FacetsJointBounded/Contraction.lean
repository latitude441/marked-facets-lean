/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Enough

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Bounded families over a contractible base that is not compact, no condition on frames.
The entries are made from the forms and the vertices by +, *, inverse. The homotopy A(c(t, y)) goes from the constant A(y0) to A(y). Its values are frame matrices of members of K0, and the frame matrices of K0 are a compact part of W_m.

Notes on the statements. No cited theorem. The contraction is a hypothesis; for a star-shaped S it is y0 + t (y - y0).

=== STATEMENTS
* mM_F, A_F, BndK, contr_bnd, contr_real : The theorems contr_real have the proposition ExtC as a hypothesis, in view.
-/

/-! # Facets joint bounded: contraction

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

theorem mM_F {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) {g : S → ∀ j, V j → EV 5} {l : J → S → EV 5} (P : ∀ y, PosM (g y) fun j => l j y) (lc : ∀ j, CV F (l j)) (gc : ∀ j v, CV F fun y => g y j v) (a b c d : ∀ j, V j) (j : J) (n : Fin 4) :
    CV F fun y => mM (fun j => l j y) (g y) a b c d j n := by
  have nc : ∀ j v, CV F fun y => nr (sgm fun j => l j y) (g y j) v := fun j v => CV.smul hF (hF.inv _ (CV.dot hF (CV.sum hF lc) (gc j v)) fun y => (PT4.JqE.sg_pos J2 (P y) j v).ne') (gc j v)
  have cc : ∀ j, CV F fun y => ctr (fun j => l j y) (g y) j := fun j => CV.smul hF (r := fun _ => (Fintype.card (V j) : ℝ)⁻¹) (hF.con _ (isAlgebraic_natCast _).inv) (CV.sum hF fun v => nc j v)
  have pc : CV F fun y => pM (fun j => l j y) (g y) := CV.smul hF (r := fun _ => (Fintype.card J : ℝ)⁻¹) (hF.con _ (isAlgebraic_natCast _).inv) (CV.sum hF fun j => cc j)
  refine Fin.cases ?_ (fun k => ?_) n
  · exact CV.sub hF (cc j) pc
  · fin_cases k <;> exact CV.sub hF (nc j _) (nc j _)

theorem A_F {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) {g : S → ∀ j, V j → EV 5} {l : J → S → EV 5} (K : ∀ y j, Fac3 (L j) (g y j)) (P : ∀ y, PosM (g y) fun j => l j y) (lc : ∀ j, CV F (l j)) (gc : ∀ j v, CV F fun y => g y j v)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) (j0 : J) : ∃ A : J → S → M4, PT4.JqE.RelA l g a b c d j0 A ∧ ∀ j i n, (fun y => A j y i n) ∈ F := by
  have Mc := mM_F hF J2 P lc gc a b c d
  have li := fun y => PT4.JqE.mM_li J2 (K y) (P y) C j0
  refine ⟨fun j y => PT4.JqE.cf (mM (fun j => l j y) (g y) a b c d j0) (mM (fun j => l j y) (g y) a b c d j), fun y j n => PT4.JqE.cf_rel (li y) (PT4.JqE.sp_ker (li y) (PT4.JqE.sg_ne J2 (P y) j0 (a j0)) (PT4.JqE.mM_sg J2 (P y) j0) (PT4.JqE.mM_sg J2 (P y) j n)), fun j i n => ?_⟩
  let G : S → M4 := fun y => of fun i k => mM (fun j => l j y) (g y) a b c d j0 i ⬝ᵥ mM (fun j => l j y) (g y) a b c d j0 k
  have Gc : ∀ i k, (fun y => G y i k) ∈ F := fun i k => CV.dot hF (Mc j0 i) (Mc j0 k)
  have Gi : ∀ i k, (fun y => (G y)⁻¹ i k) ∈ F := fun i k => by
    have : (fun y => (G y)⁻¹ i k) = fun y => (G y).det⁻¹ * (G y).adjugate i k := by funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]; exact hF.mul _ (hF.inv _ (cls_det hF Gc) fun y => PT4.JqE.gram_det (li y)) _ (cls_adj hF Gc _ _)
  exact cls_dot hF (Gi i) fun k => CV.dot hF (Mc j0 k) (Mc j n)

/-- THE FAMILY IS BOUNDED: explicit linear maps and factors take all systems, with explicit forms, into one compact set of systems in position with the face lists L -/
def BndK {s : Type} {E H : Finset (MvPolynomial s ℚ)} (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (l : J → Basic E H → EV 5) (P R : Basic E H → Matrix (Fin 5) (Fin 5) ℝ) (k : Basic E H → ∀ j, V j → ℝ) (K0 : Set ((∀ j, V j → EV 5) × (J → EV 5))), (∀ j, CV {f | Expl E H f} (l j)) ∧ (∀ y, PosM (g y) fun j => l j y) ∧
    (∀ i n, Expl E H fun y => P y i n) ∧ (∀ i n, Expl E H fun y => R y i n) ∧ (∀ y, R y * P y = 1) ∧ (∀ j v, Expl E H fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧
    IsCompact K0 ∧ (∀ x ∈ K0, PosM x.1 x.2 ∧ ∀ j, Fac3 (L j) (x.1 j)) ∧ ∀ y, (fun j v => k y j v • (P y *ᵥ g y j v), fun j => l j y ᵥ* R y) ∈ K0

theorem cor_ex (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) : ∃ (a b c d : ∀ j, V j) (B B' : ∀ j, Ft (L j)), ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j) := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have co : ∀ j, ∃ (a b c d : V j) (B B' : Ft (L j)), Cor (fun (f : Ft (L j)) v => v ∈ f.1) a b c d B B' := fun j => by
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨v1⟩ := fac_ne' (K i)
    exact crn_ex (K j) (l1 := l i) (l2 := l j) ⟨P.p i j hi, P.z j, P.z i, P.p j i hi.symm⟩ v1
  choose a b c d B B' C using co
  exact ⟨a, b, c, d, B, B', C⟩

/-- S CONTRACTIBLE, NOT COMPACT: a bounded family has a bounded null-homotopy -/
theorem contr_bnd {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5} (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndK L g)
    {c0 : I × Basic E H → Basic E H} (cc : ∀ i, (fun x => (c0 x).1 i) ∈ CDT (Basic E H)) {y0 : Basic E H} (c1 : ∀ y, c0 (0, y) = y0) (c2 : ∀ y, c0 (1, y) = y) (j0 : J) : BndFr j0 L g := by
  classical
  obtain ⟨l, P, R, k, K0, lF, pos, pF, rF, rp, kF, k0, cK, sK, mK⟩ := D
  obtain ⟨a, b, c, d, B, B', C⟩ := cor_ex J2 (fac y0) (pos y0)
  obtain ⟨A, a1, a2⟩ := A_F (PT4.Jl.expl_cls E H) J2 fac pos lF gr C j0
  obtain ⟨AK, b1, b2⟩ := PT4.JqE.A_ex (S := K0) (g := fun x => x.1.1) (l := fun j x => x.1.2 j) J2 (fun x => (sK x.1 x.2).2) (fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val))))
    (fun j i => (continuous_apply i).comp ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))) (fun x => (sK x.1 x.2).1) C j0
  let nf : Basic E H → K0 := fun y => ⟨_, mK y⟩
  have eA : A = fun j y => AK j (nf y) := PT4.JqE.A_uniq J2 fac pos C a1 fun y j n => by
    have h1 := b1 (nf y) j n
    have m := fun j n => mM_nf J2 (pos y) (rp y) (k0 y) a b c d j n
    have h2 : P y *ᵥ mM (fun j => l j y) (g y) a b c d j n = ∑ i, AK j (nf y) i n • (P y *ᵥ mM (fun j => l j y) (g y) a b c d j0 i) := by
      rw [← m j n]; simp only [← m j0 _]; exact h1
    have h3 := congrArg (R y *ᵥ ·) h2
    simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, rp, one_mulVec] at h3
    exact h3
  have : CompactSpace K0 := isCompact_iff_compactSpace.1 cK
  have cont : Continuous c0 := Continuous.subtype_mk (continuous_pi fun i => (cc i).1) _
  refine ⟨l, a, b, c, d, B, B', A, P, R, k, K0, fun j => A j y0, fun j x => A j (c0 x), Set.range fun x : K0 => (fun j a b => AK j x a b : Md J),
    { lF := lF, pos := pos, cor := C, rel := a1, pF := pF, rF := rF, rp := rp, kF := kF, k0 := k0, cK := cK, sK := sK, mK := mK
      hG := fun j a b => ?_
      h1 := fun x => PT4.JqE.wm_one J2 fac pos C a1 _
      hs := fun j y => by rw [c1]
      he := fun j y => by rw [c2]
      cQ := isCompact_range (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => b2 j a b)
      sQ := ?_
      mQ := fun x => ⟨nf (c0 x), by rw [eA]⟩ }⟩
  · rw [csG_eq (basic_dn E H)]
    obtain ⟨u, v, v1, v2⟩ := expl_cd (a2 j a b)
    choose _ w w1 w2 using cc
    exact ⟨u.comp cont, fun z => v fun i => w i z, v1.comp w1, fun x => by rw [← v2]; exact congrArg v (funext fun i => w2 i x)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun j => PT4.JqE.wm_det J2 (fun x : K0 => (sK x.1 x.2).2) (fun x => (sK x.1 x.2).1) C b1 j x, fun i j ij t t0 => PT4.JqE.wm_col J2 (fun x : K0 => (sK x.1 x.2).1) b1 x i j ij t t0⟩

end

/-- **BOUNDED FAMILIES OVER A CONTRACTIBLE S ARE REALIZED**, S not compact, no condition on the frames -/
theorem contr_real (hE : ExtC) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5}
    (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndK L g) {c0 : I × Basic E H → Basic E H} (cc : ∀ i, (fun x => (c0 x).1 i) ∈ CDT (Basic E H)) {y0 : Basic E H} (c1 : ∀ y, c0 (0, y) = y0) (c2 : ∀ y, c0 (1, y) = y) :
    RealizedM E H L g := by
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  exact ifB_of hE s E H ⟨_, y0.2⟩ J j0 V L g J2 gr fac (contr_bnd J2 (fun j v a => .reg (gr j v a)) fac D cc c1 c2 j0)

end PT4.JqBd
