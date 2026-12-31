/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.TextForm
public import Library.FacetsJointBounded.Contraction
public import Library.FacetsJointBounded.NoGrowth
public import Library.FacetsJointOnlyIf.WhichLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The exact theorem for bounded families of m facets, S any basic set.
can_uniq: the facet j spans a space of dimension 4, so two forms that are 0 on it are proportional. bndK_of_G: on K the divided forms are continuous, so the pairs (x, forms of x) are a compact set; on S take explicit forms and divide them by the same sum; P(y) takes them to the divided forms on K. null_ch: (1 - t) l + t l' are forms in position for each t; the matrices of the family over [0,1] x S are in W_m, and they join A to A'; put the two homotopies end to end: H1(ph0 t) + H2(ph1 t) - A. ifBG: `bnd_of_retract`, `ifB_of`. bnd_exact: the other half is `onlyIfM`.

Notes on the statements. The text uses the normal form (1.1), sigma = 1, as the linear map; here each explicit P, k is allowed, so the hypothesis is weaker. K is any compact set (the text: also semialgebraic, without loss). ONE CITED HYPOTHESIS: `Retract` (Bochnak, Coste, Roy, Corollary 9.3.7 with Proposition 5.2.3), as in the text. ExtC follows from `Weld`.

=== STATEMENTS
* BndG, can_uniq, bndK_of_G, null_ch, bndT_of : The theorems contrG have the proposition ExtC as a hypothesis, in view.
* sys_G : The systems of S are systems, and there are explicit forms
* contrG : S CONTRACTIBLE, NOT COMPACT: each bounded family is realized; no cited hypothesis
-/

/-! # Facets joint bounded: definition

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- THE FAMILY IS BOUNDED -/
def BndG {s : Type} {E H : Finset (MvPolynomial s ℚ)} (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (P R : Basic E H → Matrix (Fin 5) (Fin 5) ℝ) (k : Basic E H → ∀ j, V j → ℝ) (K : Set (∀ j, V j → EV 5)), (∀ i n, Expl E H fun y => P y i n) ∧ (∀ i n, Expl E H fun y => R y i n) ∧ (∀ y, R y * P y = 1) ∧
    (∀ j v, Expl E H fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧ IsCompact K ∧ (∀ x ∈ K, IsSysM x ∧ ∀ j, Fac3 (L j) (x j)) ∧ ∀ y, (fun j v => k y j v • (P y *ᵥ g y j v)) ∈ K

/-- the sum of the values of the form at all vertices -/
def sv (g : ∀ j, V j → EV 5) (q : EV 5) : ℝ := ∑ u : (Σ i, V i), q ⬝ᵥ g u.1 u.2

theorem sv_pos (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) (j : J) : 0 < sv g (l j) := by
  classical
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨v⟩ := fac_ne' (K i)
  refine Finset.sum_pos' (fun u _ => ?_) ⟨⟨i, v⟩, Finset.mem_univ _, P.p j i hi.symm v⟩
  by_cases h : j = u.1
  · obtain ⟨u1, u2⟩ := u; subst h; exact (P.z _ _).ge
  · exact (P.p _ _ h _).le

theorem sv_smul (g : ∀ j, V j → EV 5) (c : ℝ) (q : EV 5) : sv g (c • q) = c * sv g q := by
  unfold sv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [smul_dotProduct, smul_eq_mul]

theorem PosM.sc {g : ∀ j, V j → EV 5} {l : J → EV 5} (P : PosM g l) {c : J → ℝ} (c0 : ∀ j, 0 < c j) : PosM g fun j => c j • l j :=
  ⟨fun j v => by rw [smul_dotProduct, P.z, smul_zero], fun i j ij v => by rw [smul_dotProduct]; exact mul_pos (c0 i) (P.p i j ij v)⟩

theorem can_uniq (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l l' : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) (P' : PosM g l') (j : J) : (sv g (l j))⁻¹ • l j = (sv g (l' j))⁻¹ • l' j := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨v⟩ := fac_ne' (K i)
  have h1 := P.p j i hi.symm v
  have h2 := P'.p j i hi.symm v
  have h := PT4.Mf.form_uniq (K j).rk.ge (P.z j) (P'.z j) (z := g i v) h1.ne'
  have e : l' j = (l' j ⬝ᵥ g i v / l j ⬝ᵥ g i v) • l j := by
    funext a
    have := h (Pi.single a 1)
    simpa using this
  have c0 : 0 < l' j ⬝ᵥ g i v / l j ⬝ᵥ g i v := div_pos h2 h1
  have s := (sv_pos J2 K P j).ne'
  rw [e, sv_smul, smul_smul, mul_inv, mul_comm _⁻¹ (sv g (l j))⁻¹, mul_assoc, inv_mul_cancel₀ c0.ne', mul_one]

theorem sv_F {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {g : S → ∀ j, V j → EV 5} {q : S → EV 5} (hq : CV F q) (gr : ∀ j v, CV F fun y => g y j v) : (fun y => sv (g y) (q y)) ∈ F :=
  cls_sum hF Finset.univ (fun (u : Σ i, V i) y => q y ⬝ᵥ g y u.1 u.2) fun u => CV.dot hF hq (gr u.1 u.2)

/-- the systems of S are systems, and there are explicit forms -/
theorem sys_G (J2 : 2 ≤ Fintype.card J) {s : Type} {E H : Finset (MvPolynomial s ℚ)} {g : Basic E H → ∀ j, V j → EV 5} (D : BndG L g) (y : Basic E H) : ∃ l, PosM (g y) l := by
  obtain ⟨P, R, k, K, -, -, rp, -, k0, -, sK, mK⟩ := D
  obtain ⟨m, hm⟩ := (sysM_iff J2 (sK _ (mK y)).2).1 (sK _ (mK y)).1
  have e : ∀ i j v, (m i ᵥ* P y) ⬝ᵥ g y j v = (k y j v)⁻¹ * (m i ⬝ᵥ (k y j v • (P y *ᵥ g y j v))) := fun i j v => by
    rw [← dotProduct_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (k0 y j v).ne', one_mul]
  exact ⟨fun j => m j ᵥ* P y, fun j v => by rw [e, hm.z, mul_zero], fun i j ij v => by rw [e]; exact mul_pos (inv_pos.2 (k0 y j v)) (hm.p i j ij v)⟩

theorem bndK_of_G {s : Type} {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5} (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) : BndK L g := by
  have hF := PT4.Jl.expl_cls E H
  have hs := sys_G J2 D
  obtain ⟨P, R, k, K, pF, rF, rp, kF, k0, cK, sK, mK⟩ := D
  obtain ⟨y0, hy0⟩ := ne
  have : Nonempty (Basic E H) := ⟨⟨y0, hy0⟩⟩
  have neV : ∀ j, Nonempty (V j) := fun j => fac_ne' (fac ⟨y0, hy0⟩ j)
  have : Nonempty K := ⟨⟨_, mK ⟨y0, hy0⟩⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 cK
  -- forms on K
  have xc : ∀ j v, CV (Cn K) fun x : K => x.1 j v := fun j v a => (continuous_apply a).comp ((continuous_apply v).comp ((continuous_apply j).comp continuous_subtype_val))
  obtain ⟨m, m1, m2⟩ := PT4.Jk.forms_cls (S := K) (PT4.Jl.cont_cls _) J2 (g := fun x => x.1) xc (fun x => (sK x.1 x.2).2) (fun x => (sysM_iff J2 (sK x.1 x.2).2).1 (sK x.1 x.2).1) neV
  have spos := fun x : K => sv_pos J2 (sK x.1 x.2).2 (m2 x)
  let m' : K → J → EV 5 := fun x j => (sv x.1 (m j x))⁻¹ • m j x
  have m'c : Continuous m' := continuous_pi fun j => continuous_pi fun a => CV.smul (F := Cn K) (PT4.Jl.cont_cls _) ((PT4.Jl.cont_cls _).inv _ (sv_F (PT4.Jl.cont_cls _) (m1 j) xc) fun x => (spos x j).ne') (m1 j) a
  -- forms on S
  obtain ⟨l, l1, l2⟩ := PT4.Jk.forms_cls hF J2 gr fac hs neV
  let nf : Basic E H → ∀ j, V j → EV 5 := fun y j v => k y j v • (P y *ᵥ g y j v)
  have nF : ∀ j v, CV {f | Expl E H f} fun y => nf y j v := fun j v => CV.smul hF (kF j v) fun i => cls_dot hF (fun n => pF i n) (gr j v)
  have lR : ∀ j, CV {f | Expl E H f} fun y => l j y ᵥ* R y := fun j i => cls_dot hF (l1 j) fun n => rF n i
  have e : ∀ y i j v, (l i y ᵥ* R y) ⬝ᵥ nf y j v = k y j v * (l i y ⬝ᵥ g y j v) := fun y i j v => by
    show _ ⬝ᵥ (_ • _) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_vecMul, rp, vecMul_one]
  have pn : ∀ y, PosM (nf y) fun j => l j y ᵥ* R y := fun y => ⟨fun j v => by rw [e, (l2 y).z, mul_zero], fun i j ij v => by rw [e]; exact mul_pos (k0 y j v) ((l2 y).p i j ij v)⟩
  have fn : ∀ y j, Fac3 (L j) (nf y j) := fun y => (sK _ (mK y)).2
  have sp := fun y => sv_pos J2 (fn y) (pn y)
  refine ⟨fun j y => (sv (nf y) (l j y ᵥ* R y))⁻¹ • l j y, P, R, k, Set.range fun x : K => (x.1, m' x), fun j => CV.smul hF (hF.inv _ (sv_F hF (lR j) nF) fun y => (sp y j).ne') (l1 j), fun y => PosM.sc (l2 y) fun j => inv_pos.2 (sp y j), pF, rF, rp, kF, k0,
    isCompact_range (continuous_subtype_val.prodMk m'c), ?_, fun y => ⟨⟨nf y, mK y⟩, Prod.ext rfl (funext fun j => ?_)⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨PosM.sc (m2 x) fun j => inv_pos.2 (spos x j), (sK x.1 x.2).2⟩
  · show m' ⟨nf y, mK y⟩ j = _ ᵥ* R y
    rw [smul_vecMul]
    exact can_uniq J2 (fn y) (m2 ⟨nf y, mK y⟩) (pn y) j

/-- two homotopies end to end -/
theorem null_tr {S : Type} {G : Set (I × S → ℝ)} (hG : PT4.Jk.KCls G) {j0 : J} {A A' : J → S → M4} (N : NullW j0 G A) {H2 : J → I × S → M4} (h1 : ∀ j a b, (fun x => H2 j x a b) ∈ G) (h2 : ∀ j x, (H2 j x).det ≠ 0) (h3 : ∀ x, H2 j0 x = 1)
    (h4 : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H2 i x a 0) ≠ t • fun a => H2 j x a 0) (h5 : ∀ j y, H2 j (0, y) = A j y) (h6 : ∀ j y, H2 j (1, y) = A' j y) : NullW j0 G A' := by
  obtain ⟨K, H1, k1, k2, k3, k4, k5, k6⟩ := N
  let H : J → I × S → M4 := fun j x => H1 j (PT4.Jk.ph0 x.1, x.2) + H2 j (PT4.Jk.ph1 x.1, x.2) - H2 j (0, x.2)
  have hor : ∀ x : I × S, (∀ j, H j x = H1 j (PT4.Jk.ph0 x.1, x.2)) ∨ ∀ j, H j x = H2 j (PT4.Jk.ph1 x.1, x.2) := fun x => by
    rcases PT4.Jk.ph_or x.1 with h | h
    · left; intro j; show _ + _ - _ = _; rw [h, add_sub_cancel_right]
    · right; intro j; show _ + _ - _ = _; rw [h, k6, h5, add_sub_cancel_left]
  refine ⟨K, H, fun j a b => cls_sub hG.cls (hG.cls.add _ (hG.r0 _ (k1 j a b)) _ (hG.r1 _ (h1 j a b))) (hG.a0 _ (h1 j a b)), fun j x => ?_, fun x => ?_, fun x i j ij t t0 => ?_, fun j y => ?_, fun j y => ?_⟩
  · rcases hor x with h | h <;> rw [h]
    exacts [k2 _ _, h2 _ _]
  · rcases hor x with h | h <;> rw [h]
    exacts [k3 _, h3 _]
  · rcases hor x with h | h <;> rw [h, h]
    exacts [k4 _ i j ij t t0, h4 _ i j ij t t0]
  · show H1 j (PT4.Jk.ph0 0, y) + H2 j (PT4.Jk.ph1 0, y) - H2 j (0, y) = _
    rw [PT4.Jk.ph0_0, PT4.Jk.ph1_0, add_sub_cancel_right, k5]
  · show H1 j (PT4.Jk.ph0 1, y) + H2 j (PT4.Jk.ph1 1, y) - H2 j (0, y) = _
    rw [PT4.Jk.ph0_1, PT4.Jk.ph1_1, k6, h5, add_sub_cancel_left, h6]

/-- another choice of the forms -/
theorem null_ch {s : Type} [Finite s] {E H : Finset (MvPolynomial s ℚ)} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5} (gr : ∀ j v, CV (PT4.Jc.CD (Basic E H)) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) {l l' : J → Basic E H → EV 5}
    (lr : ∀ j, CV (PT4.Jc.CD (Basic E H)) (l j)) (lr' : ∀ j, CV (PT4.Jc.CD (Basic E H)) (l' j)) (P : ∀ y, PosM (g y) fun j => l j y) (P' : ∀ y, PosM (g y) fun j => l' j y) {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)}
    (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) {j0 : J} {A A' : J → Basic E H → M4} (h : PT4.JqE.RelA l g a b c d j0 A) (h' : PT4.JqE.RelA l' g a b c d j0 A') (N : NullW j0 (CDT (Basic E H)) A) : NullW j0 (CDT (Basic E H)) A' := by
  have hG := cdt_cls (Basic E H)
  have up : ∀ {f : Basic E H → ℝ}, f ∈ PT4.Jc.CD (Basic E H) → (fun x : I × Basic E H => f x.2) ∈ CDT (Basic E H) := fun ⟨u, v, v1, v2⟩ => ⟨u.comp continuous_snd, fun z => v fun i => z (.inl i), v1.sub' Sum.inl, fun x => v2 x.2⟩
  have t : (fun x : I × Basic E H => (x.1 : ℝ)) ∈ CDT (Basic E H) := ⟨continuous_subtype_val.comp continuous_fst, _, DF.crd (.inr ()), fun _ => rfl⟩
  have t' := cls_sub hG (hG.con 1 isAlgebraic_one) t
  let lt : J → I × Basic E H → EV 5 := fun j x => (1 - (x.1 : ℝ)) • l j x.2 + (x.1 : ℝ) • l' j x.2
  have Pt : ∀ x : I × Basic E H, PosM (g x.2) fun j => lt j x := fun x => ⟨fun j v => by
      show (_ • _ + _ • _) ⬝ᵥ _ = _; rw [add_dotProduct, smul_dotProduct, smul_dotProduct, (P x.2).z, (P' x.2).z, smul_zero, smul_zero, add_zero], fun i j ij v => by
      show 0 < (_ • _ + _ • _) ⬝ᵥ _; rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h1 := (P x.2).p i j ij v
      have h2 := (P' x.2).p i j ij v
      rcases eq_or_lt_of_le x.1.2.1 with q | q
      · rw [← q]; simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 x.1.2.2) h1.le) (mul_pos q h2)⟩
  obtain ⟨Ho, r1, r2⟩ := A_F hG J2 (g := fun x : I × Basic E H => g x.2) (l := lt) (fun x j => fac x.2 j) Pt (fun j => CV.add hG (CV.smul hG t' fun i => up (lr j i)) (CV.smul hG t fun i => up (lr' j i))) (fun j v i => up (gr j v i)) C j0
  have e0 : (fun j y => Ho j (0, y)) = A := PT4.JqE.A_uniq J2 fac P C (fun y j n => by
    have := r1 (0, y) j n
    simpa only [lt, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] using this) h
  have e1 : (fun j y => Ho j (1, y)) = A' := PT4.JqE.A_uniq J2 fac P' C (fun y j n => by
    have := r1 (1, y) j n
    simpa only [lt, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add] using this) h'
  exact null_tr (PT4.Jk.cdt_kcls _) N r2 (fun j x => PT4.JqE.wm_det J2 (fun x : I × Basic E H => fac x.2) Pt C r1 j x) (fun x => PT4.JqE.wm_one J2 (fun x : I × Basic E H => fac x.2) Pt C r1 x) (fun x i j ij t t0 => PT4.JqE.wm_col J2 Pt r1 x i j ij t t0)
    (fun j y => congrFun (congrFun e0 j) y) fun j y => congrFun (congrFun e1 j) y

theorem bndT_of {s : Type} [Finite s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5} (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) {j0 : J} (N : NullFrMG j0 L g) : BndT j0 L g := by
  obtain ⟨l, P, R, k, K0, lF, pos, pF, rF, rp, kF, k0, cK, sK, mK⟩ := bndK_of_G ne J2 gr fac D
  unfold NullFrMG at N
  rw [csF_eq (basic_dn E H), csG_eq (basic_dn E H)] at N
  obtain ⟨l1, a, b, c, d, B, B', A1, h1, h2, C, h4, N⟩ := N
  obtain ⟨A, a1, -⟩ := A_F (PT4.Jl.expl_cls E H) J2 fac pos lF gr C j0
  refine ⟨l, a, b, c, d, B, B', A, P, R, k, K0, ⟨lF, pos, C, a1, pF, rF, rp, kF, k0, cK, sK, mK⟩, ?_⟩
  rw [csG_eq (basic_dn E H)]
  exact null_ch J2 (fun j v i => expl_cd (gr j v i)) fac h1 (fun j i => expl_cd (lF j i)) h2 pos C h4 a1 N

end

/-- S CONTRACTIBLE, NOT COMPACT: each bounded family is realized; no cited hypothesis -/
theorem contrG (hE : ExtC) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5}
    (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) {c0 : I × Basic E H → Basic E H} (cc : ∀ i, (fun x => (c0 x).1 i) ∈ CDT (Basic E H)) {y0 : Basic E H} (c1 : ∀ y, c0 (0, y) = y0) (c2 : ∀ y, c0 (1, y) = y) : RealizedM E H L g :=
  contr_real hE J2 gr fac (bndK_of_G ⟨_, y0.2⟩ J2 (fun j v a => .reg (gr j v a)) fac D) cc c1 c2

end PT4.JqBd
