/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Main
public import Library.FacetsJointCompact.Main
public import Library.FacetsJointOnlyIf.Main
public import Library.TwoFacetsJoint.Main
public import Library.Polytopes.EveryRegularMapIsAFacetMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
joint_face. A linear bijection and positive factors take a form that is >= 0 on one list to such a form on the other list with the same zeros. A form that is >= 0 on the facet, plus a large multiple of the form of the facet, is >= 0 on w.

realizedM_of. Theta' is regular in both directions, so there is a realization W(z) in the class of each z in S' with coordinates regular in z. Put Q_y = W(theta^(-1)(y)). The Q_y are realizations of P, so they have one face list, the e_j are disjoint facets of each of them, and Q_y has the joint class of F_y because theta(Theta'([Q_y])) = y; the faces inside the facets are those of L_j (`joint_face`). For a fixed y0 the realizations of Q_(y0) are the realizations of P, so M(Q_(y0)) = M(P) and Theta = theta o Theta' has all properties.

realized_of. Take P = Q_(y0) for one point y0 of S and Theta = theta o Theta' at y0.

sysM. Under `Fac3` the forms exist if and only if the lists are disjoint facets of one 4-polytope.

choice_ex. The forms of `forms_cls` for the class of the continuous semialgebraic functions, and the corners of `cor_ex` at one point; a corner depends only on the face list.

frame_ex. The four vectors M_(j0) are a basis of ker sigma, so M_j = M_(j0) A_j has one solution (`A_ex`, `A_uniq`).

theorem_onlyif. The theorem `facets_joint_compact`, part `RealizedAll`, which holds for every non-empty basic S, gives for each choice a frame map A' with a homotopy to one constant; the frame map of a choice is unique (`A_uniq`), so A' = A. The second part is `facets_joint_only_if`, part `OnlyIfM`: carry the frames of one regular family of 4-polytopes from the first facet to the facet j along edges and 2-faces of the polytope; each step is a homotopy with explicit entries.

theorem_compact. Only if: `theorem_onlyif`. If: the `facets_joint_compact`, part `ExactOne`: a null-homotopy for one choice gives a realized family; then `realized_of`. Contractible: part `ContractibleAll`; the members of the family occur by `sysM`.

bndG_of. By Cramer's rule the entries of U^(-1) are a determinant divided by det U, and det U has no zero.

theorem_bounded. Only if: `theorem_onlyif`. If, and the second sentence: `bndG_of` and the `facets_joint_bounded`, parts `BoundedExact` and `BoundedContractible`; then `realized_of`.

theorem_two. `realized_iff` and `realF_iff` give the predicate `RealizedF` for two lists. Only if: the parts `FacetAllS`, `FacetAllC` of `two_facets_joint`. If: the parts `FacetIffS`, `FacetIffC`.

Definitions. `Sys`: a system of facets with the face lists L. `SysFam`: a regular family of systems on the basic set S = Basic E H, with fixed face lists. `Realized`: REALIZED, in the words of the paper: ONE 4-polytope P, pairwise disjoint marked facets e_j, a model θ : S' → S, a homeomorphism Θ' : M(P) → S', regular in both directions; in every realization w of P one linear bijection takes the vectors of all marked facets to positive multiples of the vectors of F_y, y = θ(Θ'([w])). `IsChoice`: a choice of the forms, in the class C, and of the corners. `IsFrameMap`: A is the joint frame map of a choice with forms in the class C; the facet j0 is the first one. `Ct`: Continuous functions. `Bounded`: BOUNDED, in the words of the paper. `IsFrame2`: M is the frame map of the pair for a choice with forms in the class C: the three edge vectors at the corner of the second facet, scaled to σ = 1, are the three edge vectors at the corner of the first facet times M.

=== STATEMENTS
* joint_face : If w has the joint class of the system F at the marked facets e_j, then the faces of w inside the facet e_j are the members of the face list L_j.
* realizedM_of : One polytope P with the property of the paper gives a family of 4-polytopes.
* realized_of : A family gives one polytope.
* realized_iff : For a regular family of systems on a non-empty basic set the paper's word `Realized` and the predicate `RealizedM` agree.
* sysM : The members of a family of systems occur as disjoint facets of 4-polytopes.
* choice_ex : A choice exists, with semialgebraic forms.
* frame_ex : For each choice of continuous forms and of corners the joint frame map exists and is unique.
* theorem_onlyif : m >= 2, S a non-empty basic set, F a regular family of systems of m facets on S. If F is realized, then its joint frame map is homotopic to one constant, for EVERY choice of continuous forms and of corners; and for some semialgebraic choice of the forms and some choice of the corners the homotopy is semialgebraic. Note: As printed. `choice_ex` and `frame_ex` say that choices and frame maps exist.
* theorem_compact : Let S be compact. Then F is realized if and only if its joint frame map, for any choice of continuous forms and of corners, is homotopic to one constant. If S is also contractible, every such family is realized. Note: As printed, for every choice. `ContractibleSpace` is Mathlib's word.
* bndG_of : The paper's bounded families are bounded in the sense of the predicate `BndG`, which asks in addition for an explicit inverse of U(y).
* theorem_bounded : Let F be bounded. Then F is realized if and only if, for some semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts S to a point, every bounded family is realized. Note: As printed. The contraction is a map c : [0,1] x S -> S with continuous semialgebraic coordinates, c(0, .) one point, c(1, .) the identity.
* realF_iff : For two facets `RealizedM` and the predicate `RealizedF` for two lists agree: only the names of the lists change.
* isSys2 : The two lists of a system occur as disjoint facets of a 4-polytope (part `SysIff` of the theorem).
* frame2_ex : A frame map of the pair for a semialgebraic choice exists.
* theorem_two : S a non-empty basic set, F a regular family of systems of two facets on S. For every choice of semialgebraic forms and of corners, F is realized if and only if the frame map S -> GL_3(R) is homotopic to one constant by a semialgebraic homotopy. If S is compact, the same holds for every choice of continuous forms and with continuous homotopies. Note: As printed, for every choice. `NullG` is a homotopy in GL_3(R) to a map with one value. `frame2_ex` says that a semialgebraic frame map exists.
-/

/-! # Marked facet steps: joint facets

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari unitInterval

set_option linter.unusedSectionVars false

namespace PL4J

open PT4.Dm (EV)

open PT4.Fp (Reg)

open PT4.Jc (IsModel Expl CD CDT basic_dn)

open PT4.Jl (Fc Fac3 Ft Cor CV Pos2 frm nr IsSys RealizedF JointF)

open PT4.Jf (CsF CsG NullG M3 csF_eq csG_eq)

open PT4.Mf (JointM IsSysM PosM RealizedM mM sgm NullW NullFrMG NullFrMN M4 sysM_iff)

open PT4.JqE (RelA AllFr A_uniq A_ex)

open PT4.G (Cls cl cl_eq cl_surj comb_symm comb_trans proj_symm proj_refl Biregular)

open PT4Fin (Eh hom IsFacet)

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-! ## The definitions of the paper -/
/-- a system of facets with the face lists L -/
structure Sys (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → EV 5) : Prop where
  fac : ∀ j, Fac3 (L j) (F j)
  frm : ∃ l, PosM F l

/-- a regular family of systems on the basic set S = Basic E H, with fixed face lists -/
structure SysFam (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (F : Basic E H → ∀ j, V j → EV 5) : Prop where
  reg : ∀ j v a, Reg E H fun y => F y j v a
  sys : ∀ y, Sys L (F y)

/-- REALIZED, in the words of the paper: ONE 4-polytope P, pairwise disjoint marked facets e_j, a model θ : S' → S, a homeomorphism Θ' : M(P) → S', regular in both directions; in every realization w of P one linear bijection takes the vectors of all marked facets to positive multiples of the vectors of F_y, y = θ(Θ'([w])) -/
def Realized (E H : Finset (MvPolynomial s ℚ)) (F : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (Θ' : Cls P ≃ₜ Basic E' H'),
    PU6.IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsModel E H E' H' θ ∧ Biregular Θ'.toEquiv ∧
    ∀ w : PT4.G.Real P, JointM (F (θ (Θ' (cl w)))) w.1 e

/-- a choice of the forms, in the class C, and of the corners -/
def IsChoice {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (l : J → S → EV 5) (a b c d : ∀ j, V j) : Prop :=
  (∀ j i, (fun y => l j y i) ∈ C) ∧ (∀ y, PosM (F y) fun j => l j y) ∧ ∀ j, ∃ B B', Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) B B'

/-- A is the joint frame map of a choice with forms in the class C; the facet j0 is the first one -/
def IsFrameMap {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (j0 : J) (A : J → S → M4) : Prop :=
  ∃ (l : J → S → EV 5) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧ RelA l F a b c d j0 A

/-- continuous functions -/
abbrev Ct (X : Type) [TopologicalSpace X] : Set (X → ℝ) := {f | Continuous f}

/-- BOUNDED, in the words of the paper -/
def Bounded (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (F : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Basic E H → Matrix (Fin 5) (Fin 5) ℝ) (k : Basic E H → ∀ j, V j → ℝ) (K : Set (∀ j, V j → EV 5)), (∀ y, (U y).det ≠ 0) ∧ (∀ i n, Expl E H fun y => U y i n) ∧
    (∀ j v, Expl E H fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧ IsCompact K ∧ (∀ x ∈ K, Sys L x) ∧ ∀ y, (fun j v => k y j v • (U y *ᵥ F y j v)) ∈ K

/-! ## The bridge: realized = RealizedM -/
theorem face_eq {A : Type} {d : ℕ} {v v' : A → Fin d → ℝ} (h : PU6.IsCombIso v v' (Equiv.refl A)) (Z : Set A) : PU6.IsFace v Z ↔ PU6.IsFace v' Z := by
  have := h Z; rwa [Equiv.coe_refl, Set.image_id] at this

theorem facet_eq {A : Type} {d : ℕ} {v v' : A → Fin d → ℝ} (h : PU6.IsCombIso v v' (Equiv.refl A)) (Z : Set A) : IsFacet v Z ↔ IsFacet v' Z := by
  unfold PT4Fin.IsFacet; simp only [face_eq h]

/-- If w has the joint class of the system F at the marked facets e_j, then the faces of w inside the facet e_j are the members of the face list L_j. PROOF. A linear bijection and positive factors take a form that is >= 0 on one list to such a form on the other list with the same zeros. A form that is >= 0 on the facet, plus a large multiple of the form of the facet, is >= 0 on w. -/
theorem joint_face {U : Type} [Fintype U] {F : ∀ j, V j → EV 5} {w : U → Fin 4 → ℝ} {e : ∀ j, V j → U} (K : ∀ j, Fac3 (L j) (F j)) (ie : ∀ j, Function.Injective (e j)) (hf : ∀ j, IsFacet w (Set.range (e j))) (h : JointM F w e) (j : J) (Z : Set (V j)) :
    PU6.IsFace w (e j '' Z) ↔ Z ∈ L j := by
  obtain ⟨T, k, a⟩ := h
  rw [← PT4.Jk.fc_im (ie j) (hf j).1 Z, ← (K j).ls Z]
  have a1 : ∀ v, 0 < k j v ∧ (PT4.Jf.Jh.trans T) (PT4.Jf.ve (w (e j v))) = k j v • F j v := fun v => ⟨(a j v).1, by
    rw [LinearEquiv.trans_apply]; show T (PT4.Jf.Jh (PT4.Jf.ve _)) = _; rw [PT4.Jf.Jh_ve]; exact (a j v).2⟩
  have a2 : ∀ v, 0 < (k j v)⁻¹ ∧ (PT4.Jf.Jh.trans T).symm (F j v) = (k j v)⁻¹ • PT4.Jf.ve (w (e j v)) := fun v => ⟨inv_pos.2 (a1 v).1, by
    rw [LinearEquiv.symm_apply_eq, map_smul, (a1 v).2, smul_smul, inv_mul_cancel₀ (a1 v).1.ne', one_smul]⟩
  exact ⟨PT4.JqE.fc_tr a1, PT4.JqE.fc_tr a2⟩

/-- One polytope P with the property of the paper gives a family of 4-polytopes. PROOF. Theta' is regular in both directions, so there is a realization W(z) in the class of each z in S' with coordinates regular in z. Put Q_y = W(theta^(-1)(y)). The Q_y are realizations of P, so they have one face list, the e_j are disjoint facets of each of them, and Q_y has the joint class of F_y because theta(Theta'([Q_y])) = y; the faces inside the facets are those of L_j (`joint_face`). For a fixed y0 the realizations of Q_(y0) are the realizations of P, so M(Q_(y0)) = M(P) and Theta = theta o Theta' has all properties. -/
theorem realizedM_of (K : ∀ y j, Fac3 (L j) (g y j)) (h : Realized E H g) : RealizedM E H L g := by
  obtain ⟨U, fU, P, e, s', fs, E', H', θ, Θ', hP, ie, dj, hf, mo, bi, jo⟩ := h
  have ch : PT4.Mp.Chart Θ' := ⟨bi, fun c M => PT4.G.Biregular.fields bi c M⟩
  obtain ⟨-, W, W1, W2⟩ := bi
  have co : ∀ y, PU6.IsCombIso P (W y).1 (Equiv.refl U) := fun y => (W y).2.2
  have jo' : ∀ y, JointM (g y) (W (θ.symm y)).1 e := fun y => by
    have := jo (W (θ.symm y))
    rw [W1] at this
    have q : Θ' (Θ'.toEquiv.symm (θ.symm y)) = θ.symm y := Θ'.apply_symm_apply _
    rw [q, θ.apply_symm_apply] at this
    exact this
  have hf' : ∀ y j, IsFacet (W (θ.symm y)).1 (Set.range (e j)) := fun y j => (facet_eq (co _) _).1 (hf j)
  refine ⟨U, fU, fun y => (W (θ.symm y)).1, e, s', fs, E', H', θ, mo, fun u k => ?_, fun y => (W _).2.1, fun y y' => comb_trans (comb_symm (co _)) (co _), ie, dj, hf', fun y j Z => joint_face (K y) ie (hf' y) (jo' y) j Z, fun y0 => ?_⟩
  · have := W2 u k
    show Reg E' H' fun y => (W (θ.symm (θ y))).1 u k
    simp only [θ.symm_apply_apply]
    exact this
  · obtain ⟨Φ, c1, c2⟩ := PT4.Mp.retype (W (θ.symm y0)) ch
    have up : ∀ w : PT4.G.Real (W (θ.symm y0)).1, ∃ w' : PT4.G.Real P, w'.1 = w.1 ∧ Φ (cl w) = Θ' (cl w') := fun w => ⟨⟨w.1, w.2.1, comb_trans (co _) w.2.2⟩, rfl, c2 _ _ rfl⟩
    refine ⟨Φ.trans θ, ⟨Φ, c1.1, rfl⟩, fun w y => ?_, fun w => ?_⟩
    · obtain ⟨w', q1, q2⟩ := up w
      rw [Homeomorph.trans_apply, q2, ← q1]
      have r : θ (Θ' (cl w')) = y ↔ cl (W (θ.symm y)) = cl w' := by
        rw [W1]
        constructor
        · rintro rfl; rw [θ.symm_apply_apply]; exact Θ'.symm_apply_apply _
        · intro q; rw [← q]
          have q' : Θ' (Θ'.toEquiv.symm (θ.symm y)) = θ.symm y := Θ'.apply_symm_apply _
          rw [q', θ.apply_symm_apply]
      rw [r, cl_eq]
    · obtain ⟨w', q1, q2⟩ := up w
      rw [Homeomorph.trans_apply, q2, ← q1]
      exact jo w'

/-- A family gives one polytope. PROOF. Take P = Q_(y0) for one point y0 of S and Theta = theta o Theta' at y0. -/
theorem realized_of (ne : (Basic E H).Nonempty) (h : RealizedM E H L g) : Realized E H g := by
  obtain ⟨U, fU, Q, e, s', fs, E', H', θ, mo, -, q2, -, ie, dj, q4, -, q7⟩ := h
  obtain ⟨Θ, ⟨Θ', b, rfl⟩, -, t⟩ := q7 ⟨_, ne.some_mem⟩
  exact ⟨U, fU, _, e, s', fs, E', H', θ, Θ', q2 _, ie, dj, q4 _, mo, b, t⟩

/-- For a regular family of systems on a non-empty basic set the paper's word `Realized` and the predicate `RealizedM` agree. -/
theorem realized_iff (ne : (Basic E H).Nonempty) (S : SysFam E H L g) : Realized E H g ↔ RealizedM E H L g := ⟨realizedM_of fun y => (S.sys y).fac, realized_of ne⟩

/-- The members of a family of systems occur as disjoint facets of 4-polytopes. PROOF. under `Fac3` the forms exist if and only if the lists are disjoint facets of one 4-polytope. -/
theorem sysM (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (y : Basic E H) : IsSysM (g y) := (sysM_iff J2 (S.sys y).fac).2 (S.sys y).frm

theorem csF_ct (f : Basic E H → ℝ) (h : f ∈ CsF (Basic E H)) : f ∈ Ct (Basic E H) := h.1

/-- A choice exists, with semialgebraic forms. PROOF. The forms of `forms_cls` for the class of the continuous semialgebraic functions, and the corners of `cor_ex` at one point; a corner depends only on the face list. -/
theorem choice_ex (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) : ∃ l a b c d, IsChoice (CsF (Basic E H)) L g l a b c d := by
  obtain ⟨y0, hy0⟩ := ne
  have hF := PT4.Jf.cd_cls (Basic E H)
  obtain ⟨l, l1, l2⟩ := PT4.Jk.forms_cls hF J2 (g := g) (fun j v a => PT4.Jc.expl_cd (.reg (S.reg j v a))) (fun y => (S.sys y).fac) (fun y => (S.sys y).frm) fun j => PT4.Jl.fac_ne' ((S.sys ⟨y0, hy0⟩).fac j)
  obtain ⟨a, b, c, d, B, B', C⟩ := PT4.JqBd.cor_ex J2 (S.sys ⟨y0, hy0⟩).fac (l2 ⟨y0, hy0⟩)
  exact ⟨l, a, b, c, d, fun j i => by rw [csF_eq (basic_dn E H)]; exact l1 j i, l2, fun j => ⟨B j, B' j, C j⟩⟩

/-- For each choice of continuous forms and of corners the joint frame map exists and is unique. PROOF. The four vectors M_(j0) are a basis of ker sigma, so M_j = M_(j0) A_j has one solution (`A_ex`, `A_uniq`). -/
theorem frame_ex (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (j0 : J) {l : J → Basic E H → EV 5} {a b c d : ∀ j, V j} (h : IsChoice (Ct (Basic E H)) L g l a b c d) : ∃! A : J → Basic E H → M4, RelA l g a b c d j0 A := by
  obtain ⟨h1, h2, h3⟩ := h
  choose B B' C using h3
  obtain ⟨A, r, -⟩ := A_ex J2 (fun y => (S.sys y).fac) (fun j v a => (PT4.Jc.expl_cd (.reg (S.reg j v a))).1) h1 h2 C j0
  exact ⟨A, r, fun A' r' => A_uniq J2 (fun y => (S.sys y).fac) h2 C r' r⟩

/-! ## Theorem D (realized implies null-homotopic) -/
/-- In words: m >= 2, S a non-empty basic set, F a regular family of systems of m facets on S. If F is realized, then its joint frame map is homotopic to one constant, for EVERY choice of continuous forms and of corners; and for some semialgebraic choice of the forms and some choice of the corners the homotopy is semialgebraic.
HAND PROOF. The theorem `facets_joint_compact`, part `RealizedAll`, which holds for every non-empty basic S, gives for each choice a frame map A' with a homotopy to one constant; the frame map of a choice is unique (`A_uniq`), so A' = A. The second part is `facets_joint_only_if`, part `OnlyIfM`: carry the frames of one regular family of 4-polytopes from the first facet to the facet j along edges and 2-faces of the polytope; each step is a homotopy with explicit entries.
FIDELITY. As printed. The printed words do not say for which choice the first sentence holds; here it is every choice with continuous forms, the strongest reading. `choice_ex` and `frame_ex` say that choices and frame maps exist. -/
theorem theorem_onlyif (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (R : Realized E H g) (j0 : J) :
    (∀ A, IsFrameMap (Ct (Basic E H)) L g j0 A → NullW j0 (Ct (I × Basic E H)) A) ∧ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A := by
  have R' := (realized_iff ne S).1 R
  constructor
  · rintro A ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩
    choose B B' C using h3
    obtain ⟨A', r', n⟩ := (PT4.JqE.facets_joint_compact.2.2.2.2.2.1 ne J2 (fun j v a => (PT4.Jc.expl_cd (.reg (S.reg j v a))).1) R').2.2 j0 l a b c d B B' h1 h2 C
    rwa [A_uniq J2 (fun y => (S.sys y).fac) h2 C r r']
  · obtain ⟨l, a, b, c, d, B, B', A, h1, h2, h3, h4, h5⟩ := PT4.Mf.facets_joint_only_if.1 s E H ne J j0 V L g J2 S.reg (fun y => (S.sys y).fac) (sysM J2 S) R'
    exact ⟨A, ⟨l, a, b, c, d, ⟨h1, h2, fun j => ⟨B j, B' j, h3 j⟩⟩, h4⟩, h5⟩

/-! ## Theorem F -/
/-- In words: let S be compact. Then F is realized if and only if its joint frame map, for any choice of continuous forms and of corners, is homotopic to one constant. If S is also contractible, every such family is realized.
HAND PROOF. Only if: `theorem_onlyif`. If: the `facets_joint_compact`, part `ExactOne`: a null-homotopy for one choice gives a realized family; then `realized_of`. Contractible: part `ContractibleAll`; the members of the family occur by `sysM`.
FIDELITY. As printed, for every choice. `ContractibleSpace` is Mathlib's word. -/
theorem theorem_compact (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) :
    (∀ j0 A, IsFrameMap (Ct (Basic E H)) L g j0 A → (Realized E H g ↔ NullW j0 (Ct (I × Basic E H)) A)) ∧ (ContractibleSpace (Basic E H) → Realized E H g) := by
  refine ⟨fun j0 A hA => ⟨fun R => (theorem_onlyif ne J2 S R j0).1 A hA, fun n => ?_⟩, fun _ => ?_⟩
  · obtain ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩ := hA
    choose B B' C using h3
    exact realized_of ne ((PT4.JqE.facets_joint_compact.1 ne co J2 S.reg j0).2 ⟨fun y => (S.sys y).fac, l, a, b, c, d, B, B', A, h1, h2, C, r, n⟩)
  · exact realized_of ne (PT4.JqE.facets_joint_compact.2.2.2.2.1 co J2 S.reg (fun y => (S.sys y).fac) (sysM J2 S))

/-- The paper's bounded families are bounded in the sense of the predicate `BndG`, which asks in addition for an explicit inverse of U(y). PROOF. By Cramer's rule the entries of U^(-1) are a determinant divided by det U, and det U has no zero. -/
theorem bndG_of (J2 : 2 ≤ Fintype.card J) (B : Bounded E H L g) : PT4.JqBd.BndG L g := by
  obtain ⟨U, k, K, d0, u1, k1, k0, cK, sK, mK⟩ := B
  have hF := PT4.Jl.expl_cls E H
  refine ⟨U, fun y => (U y)⁻¹, k, K, u1, fun i n => ?_, fun y => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (d0 y)), k1, k0, cK, fun x hx => ⟨(sysM_iff J2 (sK x hx).fac).2 (sK x hx).frm, (sK x hx).fac⟩, mK⟩
  have h1 : (fun y => ((U y).det)⁻¹) ∈ {f | Expl E H f} := hF.inv _ (PT4.Jl.cls_det hF u1) d0
  have h2 : (fun y => (U y).adjugate i n) ∈ {f | Expl E H f} := by
    simp only [Matrix.adjugate_apply]
    refine PT4.Jl.cls_det hF fun p q => ?_
    by_cases h : p = n
    · subst h
      simp only [Matrix.updateRow_self]
      by_cases h' : q = i
      · subst h'; simp only [Pi.single_eq_same]; exact hF.con 1 isAlgebraic_one
      · simp only [Pi.single_eq_of_ne h']; exact hF.con 0 isAlgebraic_zero
    · simp only [Matrix.updateRow_ne h]; exact u1 p q
  have e : (fun y => (U y)⁻¹ i n) = fun y => ((U y).det)⁻¹ * (U y).adjugate i n := by
    funext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  exact hF.mul _ h1 _ h2

/-- In words: let F be bounded. Then F is realized if and only if, for some semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts S to a point, every bounded family is realized.
HAND PROOF. Only if: `theorem_onlyif`. If, and the second sentence: `bndG_of` and the `facets_joint_bounded`, parts `BoundedExact` and `BoundedContractible`; then `realized_of`.
FIDELITY. As printed. The contraction is a map c : [0,1] x S -> S with continuous semialgebraic coordinates, c(0, .) one point, c(1, .) the identity. -/
theorem theorem_bounded (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (B : Bounded E H L g) :
    (∀ j0, Realized E H g ↔ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A) ∧
    ((∃ (c : I × Basic E H → Basic E H) (y0 : Basic E H), (∀ i, (fun x => (c x).1 i) ∈ CsG (Basic E H)) ∧ (∀ y, c (0, y) = y0) ∧ ∀ y, c (1, y) = y) → Realized E H g) := by
  refine ⟨fun j0 => ⟨fun R => (theorem_onlyif ne J2 S R j0).2, ?_⟩, ?_⟩
  · rintro ⟨A, ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩, n⟩
    choose B1 B' C using h3
    exact realized_of ne ((PT4.JrT.facets_joint_bounded.1 ne J2 S.reg (bndG_of J2 B) j0).2 ⟨l, a, b, c, d, B1, B', A, h1, h2, C, r, n⟩)
  · rintro ⟨c, y0, c1, c2, c3⟩
    exact realized_of ne (PT4.JrT.facets_joint_bounded.2.1 J2 S.reg (bndG_of J2 B) c1 c2 c3)

section two

variable {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- M is the frame map of the pair for a choice with forms in the class C: the three edge vectors at the corner of the second facet, scaled to σ = 1, are the three edge vectors at the corner of the first facet times M -/
def IsFrame2 {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → EV 5) (M : S → M3) : Prop :=
  ∃ (l : Fin 2 → S → EV 5) (a b c d : ∀ j, V j), IsChoice C L F l a b c d ∧
    ∀ y j, frm (sgm fun j => l j y) (F y 1) (a 1) (b 1) (c 1) (d 1) j = ∑ i, M y i j • frm (sgm fun j => l j y) (F y 0) (a 0) (b 0) (c 0) (d 0) i

/-- For two facets `RealizedM` and the predicate `RealizedF` for two lists agree: only the names of the lists change. -/
theorem realF_iff : RealizedM E H L g ↔ RealizedF E H (L 0) (L 1) (fun y => g y 0) fun y => g y 1 := by
  constructor
  · rintro ⟨U, fU, Q, e, s', fs, E', H', θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩
    refine ⟨U, fU, Q, e 0, e 1, s', fs, E', H', θ, mo, q1, q2, q3, i1 0, i1 1, i2 0 1 (by decide), fun y => ⟨q4 y 0, q4 y 1⟩, fun y => q5 y 0, fun y => q5 y 1, fun y0 => ?_⟩
    obtain ⟨Θ, t1, t2, t3⟩ := q7 y0
    refine ⟨Θ, t1, t2, fun w => ?_⟩
    obtain ⟨T, k, h⟩ := t3 w
    exact ⟨T, k 0, k 1, h 0, h 1⟩
  · rintro ⟨U, fU, Q, e, e', s', fs, E', H', θ, mo, q1, q2, q3, i1, i1', i2, q4, q5, q5', q7⟩
    let e2 : ∀ j, V j → U := fun j => match j with | 0 => e | 1 => e'
    refine ⟨U, fU, Q, e2, s', fs, E', H', θ, mo, q1, q2, q3, Fin.forall_fin_two.2 ⟨i1, i1'⟩, ?_, fun y => Fin.forall_fin_two.2 (q4 y), fun y => Fin.forall_fin_two.2 ⟨q5 y, q5' y⟩, fun y0 => ?_⟩
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => i2⟩, Fin.forall_fin_two.2 ⟨fun _ v v' h => i2 v' v h.symm, fun h => absurd rfl h⟩⟩
    · obtain ⟨Θ, t1, t2, t3⟩ := q7 y0
      refine ⟨Θ, t1, t2, fun w => ?_⟩
      obtain ⟨T, k, k', h, h'⟩ := t3 w
      let k2 : ∀ j, V j → ℝ := fun j => match j with | 0 => k | 1 => k'
      exact ⟨T, k2, Fin.forall_fin_two.2 ⟨h, h'⟩⟩

theorem pos2 {F : ∀ j, V j → EV 5} {l : Fin 2 → EV 5} (P : PosM F l) : Pos2 (F 0) (F 1) (l 1) (l 0) :=
  ⟨P.p 1 0 (by decide), P.z 0, P.z 1, P.p 0 1 (by decide)⟩

theorem frm0 {F : ∀ j, V j → EV 5} {l : Fin 2 → EV 5} (P : PosM F l) (a b c d : V 0) : frm (sgm l) (F 0) a b c d = frm (l 1) (F 0) a b c d := by
  have : ∀ v, nr (sgm l) (F 0) v = nr (l 1) (F 0) v := fun v => by
    unfold PT4.Jl.nr PT4.Mf.sgm; rw [Fin.sum_univ_two, add_dotProduct, P.z 0, zero_add]
  unfold PT4.Jl.frm; rw [this, this, this, this]

theorem frm1 {F : ∀ j, V j → EV 5} {l : Fin 2 → EV 5} (P : PosM F l) (a b c d : V 1) : frm (sgm l) (F 1) a b c d = frm (l 0) (F 1) a b c d := by
  have : ∀ v, nr (sgm l) (F 1) v = nr (l 0) (F 1) v := fun v => by
    unfold PT4.Jl.nr PT4.Mf.sgm; rw [Fin.sum_univ_two, add_dotProduct, P.z 1, add_zero]
  unfold PT4.Jl.frm; rw [this, this, this, this]

/-- The two lists of a system occur as disjoint facets of a 4-polytope (part `SysIff` of the theorem). -/
theorem isSys2 (S : SysFam E H L g) (y : Basic E H) : IsSys (g y 0) (g y 1) := by
  obtain ⟨l, P⟩ := (S.sys y).frm
  exact (PT4.Jf.two_facets_joint.2.2.1 _ _ _ _ _ _ ((S.sys y).fac 0) ((S.sys y).fac 1)).2 ⟨l 1, l 0, pos2 P⟩

/-- A frame map of the pair for a semialgebraic choice exists. -/
theorem frame2_ex (ne : (Basic E H).Nonempty) (S : SysFam E H L g) : ∃ M, IsFrame2 (CsF (Basic E H)) L g M := by
  obtain ⟨l, a, b, c, d, h1, h2, h3⟩ := choice_ex ne (by simp) S
  obtain ⟨B0, B0', C0⟩ := h3 0
  obtain ⟨B1, B1', C1⟩ := h3 1
  obtain ⟨M, r, -⟩ := (PT4.Jf.two_facets_joint.2.2.2.1 s E H ne _ _ _ _ _ _ (S.reg 0) (S.reg 1) (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (isSys2 S)).2.1 (l 1) (l 0) _ _ _ _ _ _ _ _ _ _ _ _ (h1 1) (h1 0) (fun y => pos2 (h2 y)) C0 C1
  exact ⟨M, l, a, b, c, d, ⟨h1, h2, h3⟩, fun y j => by rw [frm1 (h2 y), frm0 (h2 y)]; exact r y j⟩

/-- In words: S a non-empty basic set, F a regular family of systems of two facets on S. For every choice of semialgebraic forms and of corners, F is realized if and only if the frame map S -> GL_3(R) is homotopic to one constant by a semialgebraic homotopy. If S is compact, the same holds for every choice of continuous forms and with continuous homotopies.
HAND PROOF. `realized_iff` and `realF_iff` give the predicate `RealizedF` for two lists. Only if: the parts `FacetAllS`, `FacetAllC` of `two_facets_joint`. If: the parts `FacetIffS`, `FacetIffC`.
FIDELITY. As printed, for every choice. `NullG` is a homotopy in GL_3(R) to a map with one value. `frame2_ex` says that a semialgebraic frame map exists. -/
theorem theorem_two (ne : (Basic E H).Nonempty) (S : SysFam E H L g) :
    (∀ M, IsFrame2 (CsF (Basic E H)) L g M → (Realized E H g ↔ NullG (CsG (Basic E H)) M)) ∧ (IsCompact (Basic E H) → ∀ M, IsFrame2 (Ct (Basic E H)) L g M → (Realized E H g ↔ NullG (Ct (I × Basic E H)) M)) := by
  rw [realized_iff ne S, realF_iff]
  constructor
  · rintro M ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩
    obtain ⟨B0, B0', C0⟩ := h3 0
    obtain ⟨B1, B1', C1⟩ := h3 1
    have r' := fun y j => by have := r y j; rw [frm1 (h2 y), frm0 (h2 y)] at this; exact this
    constructor
    · intro R
      exact (PT4.Jf.two_facets_joint.2.2.2.1 s E H ne _ _ _ _ _ _ (S.reg 0) (S.reg 1) (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (isSys2 S)).2.2.1 R (l 1) (l 0) _ _ _ _ _ _ _ _ _ _ _ _ M (h1 1) (h1 0) (fun y => pos2 (h2 y)) C0 C1 r'
    · intro n
      exact (PT4.Jf.two_facets_joint.1 s E H ne _ _ _ _ _ _ (S.reg 0) (S.reg 1) (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (isSys2 S)).2 ⟨l 1, l 0, _, _, _, _, _, _, _, _, _, _, _, _, M, h1 1, h1 0, fun y => pos2 (h2 y), C0, C1, r', n⟩
  · rintro co M ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩
    obtain ⟨B0, B0', C0⟩ := h3 0
    obtain ⟨B1, B1', C1⟩ := h3 1
    have r' := fun y j => by have := r y j; rw [frm1 (h2 y), frm0 (h2 y)] at this; exact this
    constructor
    · intro R
      exact (PT4.Jf.two_facets_joint.2.2.2.2.1 s E H ne co _ _ _ _ _ _ (S.reg 0) (S.reg 1) (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (isSys2 S)).2.2.1 R (l 1) (l 0) _ _ _ _ _ _ _ _ _ _ _ _ M (h1 1) (h1 0) (fun y => pos2 (h2 y)) C0 C1 r'
    · intro n
      exact (PT4.Jf.two_facets_joint.2.1 s E H ne co _ _ _ _ _ _ (S.reg 0) (S.reg 1) (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (isSys2 S)).2 ⟨l 1, l 0, _, _, _, _, _, _, _, _, _, _, _, _, M, h1 1, h1 0, fun y => pos2 (h2 y), C0, C1, r', n⟩

end two

end PL4J
