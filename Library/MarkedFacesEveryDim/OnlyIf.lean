/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FaceLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The halves "only if" of theorems a and B, and "every choice", every D >= 3.
B: over the model, x_z(u) = (1, Q_th(z)(u)) is regular; `form_clsD` gives csa forms with zero set the faces; `core` gives (N) for g'_z,j(v) = x_z(e_j v). A: let T_y carry x_y(e_j v) to k g_y,j(v), k > 0. Here x is csa on S, because the inverse of the model map is csa. Each csa form l_j in position for g gives l_j(T z) = beta_j m_j(z), beta_j > 0, m_j a csa form of the facet on the polytope. beta_j/beta_j0 is csa by `ratio_cls`, so m'_j = (beta_j/beta_j0) m_j is a csa form with zero set the facet, and l_j(T z) = beta_j0 m'_j(z) for all j with ONE factor. So the frame map of (g, l) is the frame map of (x, m'), and `core` with `nfr_iff` applies.

Notes on the statements. The definitions are those of `Library/MarkedFacesEveryDim/Definitions.lean`. No published theorem is used as a hypothesis.
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `core_Q`: the core for a family of polytopes
* `mkd_facet`: a facet as a marked face of dimension D
* `li_ne`: two of several independent vectors are not multiples
* `real_data`: a family realized with marked facets, seen over S itself
* `facA_real`: realized lists are facet lists
* `everyA`: **THEOREM A, "NO MATTER WHICH FORMS AND FLAGS"**, every D >= 3
* `onlyIfA`: **"ONLY IF" OF THEOREM A**, every D >= 3
-/

/-! # Marked faces every dim: only if

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1 PT4.Noc

open PT4.Ari (Basic)

open PT4.GConv (Vf rk vf_empty isFace_vf rk_univ rk_fac)

open PT4.Mx (CrnX)

open PT4.Jc

open PT4.Jl (CV mem_congr cls_one cls_zero)

open PT4.Jk (KCls bc bc_cdt cdt_kcls)

open PT4.Jc (basic_dn)

open PT4.Jf (cd_cls cd_pullD symm_cd)

open PT4.Jf (CsF CsG csF_eq csG_eq)

open PT4.Fp (Reg)

open PT4Fin (Eh hom)

open PT4.Coo (Jd jd_ve vf_ve)

section

variable {D : ℕ} {U : Type} [Fintype U]

/-- the core for a family of polytopes -/
theorem core_Q (hD : 3 ≤ D) {S J : Type} [Nonempty S] [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {G : Set (I × S → ℝ)} (hG : KCls G) {Q : S → U → Fin (D + 1) → ℝ} (cx : ∀ u, CV (bc G) fun y => ve (Q y u)) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y' Z, PU6.IsFace (Q y) Z ↔ PU6.IsFace (Q y') Z)
    {dm : J → ℕ} {e : ∀ j, V j → U} (M : ∀ y, MkdD (Q y) dm e) {l : J → S → EV (D + 2)} (cl : ∀ j, CV (bc G) (l j)) (hl : ∀ y j, Fm (fun u => ve (Q y u)) (Set.range (e j)) (l j y)) {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) {v : ∀ j, Fin (dm j + 1) → V j} (hv : ∀ j, CrnX (L j) (v j)) :
    NAtD (bc G) G (fun y j a => ve (Q y (e j a))) l v := by
  have y0 : S := Classical.arbitrary S
  refine core hD J2 hG (x := fun y u => ve (Q y u)) cx (fun y => (rk_veD _ _).trans (rk_univ (hP y))) (fun y => (vf_ve _ _).2 ((isFace_vf _ _).2 (vf_empty _))) (fun y y' Z => (vf_ve _ _).trans ((hC y y' Z).trans (vf_ve _ _).symm)) (M y0).inj (M y0).dis (fun y j => (rk_veD _ _).trans ?_) cl hl (c := fun _ _ _ => 1) (fun y j a => ⟨one_pos, (one_smul _ _).symm⟩) (fun y j Z => (vf_ve _ _).trans (hL y j Z)) hv
  unfold rk; rw [← Set.range_comp]; exact (M y).rk j

theorem comb_iff {Q Q' : U → Fin (D + 1) → ℝ} (h : PU6.IsCombIso Q Q' (Equiv.refl U)) (Z : Set U) : PU6.IsFace Q Z ↔ PU6.IsFace Q' Z := by
  have := h Z
  rwa [show (Equiv.refl U) '' Z = Z by simp] at this

theorem ve_cls {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {q : S → Fin (D + 1) → ℝ} (h : ∀ i, (fun y => q y i) ∈ F) : CV F fun y => ve (q y) := fun i => by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact cls_one hF
  · exact h i

/-- a facet as a marked face of dimension D -/
theorem mkd_facet {J : Type} {V : J → Type} {w : U → Fin (D + 1) → ℝ} (hw : PU6.IsPolytope w) {e : ∀ j, V j → U} (i1 : ∀ j, Function.Injective (e j)) (i2 : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (h : ∀ j, PT4Fin.IsFacet w (Set.range (e j))) : MkdD w (fun _ => D) e := by
  refine ⟨i1, i2, fun j => (h j).1, fun j => ?_⟩
  have : rk (hom w) (Set.range (e j)) = D + 1 := rk_fac hw ⟨_, h j⟩
  unfold rk at this; rwa [← Set.range_comp] at this

end

/-- two of several independent vectors are not multiples -/
theorem li_ne {ι E : Type} [AddCommGroup E] [Module ℝ E] {b : ι → E} (li : LinearIndependent ℝ b) {i k : ι} (ik : i ≠ k) (r : ℝ) : b i ≠ r • b k := fun q => by
  have h : LinearIndependent ℝ ![b i, b k] := by
    have := li.comp ![i, k] (by intro a c h; fin_cases a <;> fin_cases c <;> simp_all)
    rwa [show b ∘ ![i, k] = ![b i, b k] from funext fun a => by fin_cases a <;> rfl] at this
  have := LinearIndependent.pair_iff.1 h 1 (-r) (by rw [one_smul, neg_smul, q, add_neg_cancel])
  exact one_ne_zero this.1

section A

variable {D : ℕ} {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV (D + 2)}

/-- a family realized with marked facets, seen over S itself -/
theorem real_data (R : RealizedMD E H L g) : ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U), (∀ u, CV (CD (Basic E H)) fun y => ve (Q y u)) ∧ (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y' Z, PU6.IsFace (Q y) Z ↔ PU6.IsFace (Q y') Z) ∧ (∀ y, MkdD (Q y) (fun _ => D) e) ∧
    (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧ (∀ y, JointMD (g y) (Q y) e) := by
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩ := R
  refine ⟨U, fU, Q, e, fun u => ve_cls (cd_cls _) fun i => ?_, q2, fun y y' => comb_iff (q3 _ _), fun y => mkd_facet (q2 y) i1 i2 (q4 y), q5, fun y => ?_⟩
  · have h : (fun z => Q (θ z) u i) ∈ CD (Basic E1 H1) := expl_cd (.reg (q1 u i))
    exact mem_congr (cd_pullD (φ := fun y => θ.symm y) (symm_cd θ mo) h) fun y => by rw [θ.apply_symm_apply]
  · obtain ⟨Θ, -, t1, t2⟩ := q7 y
    let w : PT4.G.Real (Q y) := ⟨Q y, q2 y, q3 y y⟩
    have := t2 w
    rwa [(t1 w y).2 (PT4.G.proj_refl _)] at this

/-- realized lists are facet lists -/
theorem facA_real (R : RealizedMD E H L g) (y : Basic E H) (j : J) : FacA D (L j) (g y j) := by
  obtain ⟨U, fU, Q, e, -, q2, -, M, q5, jo⟩ := real_data R
  obtain ⟨T, k, hT⟩ := jo y
  exact facA_of (q2 y) ((M y).inj j) ((M y).fac j) ((M y).rk j) (q5 y j) T fun a => hT j a

/-- **THEOREM A, "NO MATTER WHICH FORMS AND FLAGS"**, every D >= 3 -/
theorem everyA (hD : 3 ≤ D) : TheoremAEvery D := by
  classical
  intro s _ E H hne J _ j0 V _ L g J2 gr R l v cl0 P C
  have : Nonempty (Basic E H) := hne.to_subtype
  have K := facA_real R
  obtain ⟨U, fU, Q, e, cx, q2, hC, M, q5, jo⟩ := real_data R
  have hF : FunCls (CD (Basic E H)) := cd_cls _
  have cg : ∀ j a, CV (CD (Basic E H)) fun y => g y j a := fun j a i => expl_cd (.reg (gr j a i))
  rw [csF_eq (basic_dn _ _)] at cl0
  have cl : ∀ j, CV (CD (Basic E H)) (l j) := cl0
  rw [csG_eq (basic_dn _ _)]
  let x : Basic E H → ∀ j, V j → EV (D + 2) := fun y j a => ve (Q y (e j a))
  have jT : ∀ y, ∃ (T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (k : ∀ j, V j → ℝ), ∀ j a, 0 < k j a ∧ T (x y j a) = k j a • g y j a := fun y => by
    obtain ⟨T, k, h⟩ := jo y
    exact ⟨Jd.symm.trans T, k, fun j a => ⟨(h j a).1, by
      show T (Jd.symm (ve (Q y (e j a)))) = _
      rw [← jd_ve, LinearEquiv.symm_apply_apply]; exact (h j a).2⟩⟩
  choose T k hT using jT
  have k0 := fun y j a => (hT y j a).1
  have eT := fun y j a => (hT y j a).2
  have Kx : ∀ y j, FacA D (L j) (x y j) := fun y j =>
    facA_of (q2 _) ((M y).inj j) ((M y).fac j) ((M y).rk j) (q5 _ j) Jd (k := fun _ => 1) fun a => ⟨one_pos, by rw [one_smul]; exact jd_ve _ _⟩
  choose m m1 m2 using fun j => form_clsD hF cx q2 hC (Z0 := Set.range (e j)) fun y => (M y).fac j
  have Pm : ∀ y, PosMD (x y) fun j => m j y := fun y => ⟨fun j a => ((m2 j y).z _).2 ⟨a, rfl⟩, fun i j ij a => lt_of_le_of_ne ((m2 i y).nn _) fun q => by
    obtain ⟨b, hb⟩ := ((m2 i y).z _).1 q.symm
    exact (M y).dis i j ij b a hb⟩
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  -- l_j after T is a positive multiple of m_j
  have hβ : ∀ j y, ∃ β : ℝ, 0 < β ∧ ∀ z, l j y ⬝ᵥ T y z = β * (m j y ⬝ᵥ z) := fun j y => by
    obtain ⟨i, hi⟩ := exists_ne j
    let n : EV (D + 2) := (dotProductEquiv ℝ (Fin (D + 2))).symm ((dotProductBilin ℝ ℝ (l j y)).comp (T y).toLinearMap)
    have hn : ∀ z, n ⬝ᵥ z = l j y ⬝ᵥ T y z := fun z => congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ z) ((dotProductEquiv ℝ (Fin (D + 2))).apply_symm_apply ((dotProductBilin ℝ ℝ (l j y)).comp (T y).toLinearMap))
    have hp := (Pm y).p j i hi.symm (v i 0)
    obtain ⟨β, hb⟩ := form_mult (crn_li (Kx y j) (C j)) (n := n) (m := m j y) (ρ := x y i (v i 0)) (fun a => by rw [hn, eT, dotProduct_smul, (P y).z, smul_zero]) (fun a => (Pm y).z j _) hp.ne'
    refine ⟨β, ?_, fun z => by rw [← hn, hb]⟩
    have h1 : 0 < l j y ⬝ᵥ T y (x y i (v i 0)) := by rw [eT, dotProduct_smul]; exact mul_pos (k0 y i _) ((P y).p j i hi.symm _)
    rw [← hn, hb] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 hp
  choose β b0 hb using hβ
  have hc : ∀ j, ∃ c ∈ CD (Basic E H), ∀ y, β j y = c y * β j0 y := fun j => by
    by_cases h : j = j0
    · subst h; exact ⟨fun _ => 1, cls_one hF, fun y => (one_mul _).symm⟩
    · refine ratio_cls (V := V j0) (V' := V j) hF (g := fun y => g y j0) (g' := fun y => g y j) (h := fun y => x y j0) (h' := fun y => x y j) (cg j0) (cg j) (fun a => cx _) (fun a => cx _) (fun y => K y j0) (fun y => Kx y j0) (C j0) (w0 := v j 0) (w1 := v j ⟨1, by omega⟩) (fun y r q => ?_) (cl j0) (cl j) (m1 j0) (m1 j) (fun y => (P y).z j0) (fun y => (P y).p j j0 h) (fun y => (P y).p j0 j (Ne.symm h)) (fun y => (Pm y).z j0) (fun y => (Pm y).p j j0 h) (fun y => (Pm y).p j0 j (Ne.symm h))
        (T := fun y => (T y).toLinearMap) (fun y => k0 y j0) (fun y => k0 y j) (fun y => eT y j0) (fun y => eT y j) (b0 j0) (b0 j) (hb j0) (hb j)
      exact li_ne (crn_li (Kx y j) (C j)) (i := ⟨1, by omega⟩) (k := 0) (fun h => by simpa using congrArg Fin.val h) r q
  choose c cF cb using hc
  have c0 : ∀ j y, 0 < c j y := fun j y => (pos_iff_pos_of_mul_pos (cb j y ▸ b0 j y)).2 (b0 j0 y)
  let m' : J → Basic E H → EV (D + 2) := fun j y => c j y • m j y
  have m1' : ∀ j, CV (CD (Basic E H)) (m' j) := fun j => cv_smul hF (cF j) (m1 j)
  have m2' : ∀ y j, Fm (fun u => ve (Q y u)) (Set.range (e j)) (m' j y) := fun y j => ⟨fun u => by
    show 0 ≤ (c j y • m j y) ⬝ᵥ _; rw [smul_dotProduct]; exact mul_nonneg (c0 j y).le ((m2 j y).nn u), fun u => by
    show (c j y • m j y) ⬝ᵥ _ = 0 ↔ _; rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right (c0 j y).ne']; exact (m2 j y).z u⟩
  have Pm' : ∀ y, PosMD (x y) fun j => m' j y := fun y => ⟨fun j a => ((m2' y j).z _).2 ⟨a, rfl⟩, fun i j ij a => by
    show 0 < (c i y • m i y) ⬝ᵥ _; rw [smul_dotProduct]; exact mul_pos (c0 i y) ((Pm y).p i j ij a)⟩
  have hb' : ∀ y j z, l j y ⬝ᵥ T y z = β j0 y * (m' j y ⬝ᵥ z) := fun y j z => by
    show _ = _ * ((c j y • m j y) ⬝ᵥ z)
    rw [hb, cb, smul_dotProduct, smul_eq_mul]; ring
  -- the core for x and m', and back to g and l
  have key := core_Q hD J2 (cdt_kcls (Basic E H)) (Q := Q) (fun u => by rw [bc_cdt]; exact cx u) q2 hC M (l := m') (fun j => by rw [bc_cdt]; exact m1' j) m2' q5 C
  rw [bc_cdt] at key
  obtain ⟨A, A1, A2⟩ := (nfr_iff (g := x) (l := m') hF (cdt_kcls (Basic E H)).cls J2 j0 (fun j a => cx _) m1' Pm' Kx C).2 key
  refine ⟨A, fun y j n => ?_, A2⟩
  have tr := fun j n => mXD_lin (dm := fun _ => D) (T := (T y).toLinearMap) (b0 j0 y).ne' (hb' y) (k0 y) (eT y) (fun j a => (sg_pos J2 (Pm' y) j a).ne') v j n
  have h1 := congrArg (T y).toLinearMap (A1 y j n)
  rw [map_sum, tr] at h1
  simp only [map_smul, tr] at h1
  refine smul_right_injective _ (b0 j0 y).ne' ?_
  refine h1.trans ?_
  beta_reduce
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- **"ONLY IF" OF THEOREM A**, every D >= 3 -/
theorem onlyIfA (hD : 3 ≤ D) : OnlyIfA D := by
  intro s _ E H hne J _ j0 V _ L g J2 gr R
  have : Nonempty (Basic E H) := hne.to_subtype
  let y0 : Basic E H := Classical.arbitrary _
  have K := facA_real R
  refine ⟨K, ?_⟩
  choose v hv using fun j => crn_exD (K y0 j)
  have hF : FunCls (CD (Basic E H)) := cd_cls _
  have cg : ∀ j a, CV (CD (Basic E H)) fun y => g y j a := fun j a i => expl_cd (.reg (gr j a i))
  have P : ∀ y, ∃ l, PosMD (g y) l := fun y => by
    obtain ⟨U, fU, Q, e, -, q2, -, M, -, jo⟩ := real_data R
    obtain ⟨T, k, hT⟩ := jo y
    choose n n1 n2 using fun j => PT4.Coo.vf_dot' ((vf_ve (Q y) _).2 ((M y).fac j))
    let l : J → EV (D + 2) := fun j => (dotProductEquiv ℝ (Fin (D + 2))).symm ((dotProductBilin ℝ ℝ (n j)).comp (Jd.symm.trans T).symm.toLinearMap)
    have hl : ∀ j z, l j ⬝ᵥ z = n j ⬝ᵥ (Jd.symm.trans T).symm z := fun j z => congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ z) ((dotProductEquiv ℝ (Fin (D + 2))).apply_symm_apply ((dotProductBilin ℝ ℝ (n j)).comp (Jd.symm.trans T).symm.toLinearMap))
    have hv : ∀ i j a, k j a * (l i ⬝ᵥ g y j a) = n i ⬝ᵥ ve (Q y (e j a)) := fun i j a => by
      rw [← smul_eq_mul, ← dotProduct_smul, ← (hT j a).2, hl]
      show n i ⬝ᵥ Jd (T.symm (T (hom (Q y) (e j a)))) = _
      rw [LinearEquiv.symm_apply_apply, jd_ve]
    refine ⟨l, fun j a => ?_, fun i j ij a => ?_⟩
    · have := hv j j a; rw [n1 j _ ⟨a, rfl⟩] at this; exact (mul_eq_zero.1 this).resolve_left (hT j a).1.ne'
    · have h := n2 i (e j a) fun ⟨b, q⟩ => (M y).dis i j ij b a q
      rw [← hv] at h; exact (pos_iff_pos_of_mul_pos h).1 (hT j a).1
  obtain ⟨l, l1, l2⟩ := forms_clsD hF J2 cg K hv P
  have l1' : ∀ j i, (fun y => l j y i) ∈ CsF (Basic E H) := by rw [csF_eq (basic_dn _ _)]; exact l1
  exact ⟨l, v, l1', l2, hv, everyA hD s E H hne J j0 V L g J2 gr R l v l1' l2 hv⟩

end A

end PT4.Dw
