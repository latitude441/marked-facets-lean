/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointPositionSteps.If
public import Library.Restrict.Main
public import MarkedFacets.JointPositionSteps.ClassMatrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
"Only if" (`only_if`). (1), (2) clear. (3): a realization of P has marked faces with the same lists; the dimension of a face is given by the length of its flags (`mkd_comb`). (4): by `classes_are_matrices` there is a basic set S over Q and a regular choice W(y) of one realization in each class; so g is in Z exactly if there are y in S, an invertible matrix M and numbers k > 0 with M (1, W(y)(e_j v)) = k_jv g_j(v); remove the quantifiers. (5): take the set of all realizations of P as parameter set, without topology, and the class of the functions that are continuous in the parameter t of the homotopy. The walk `PT4.Dw.core_Q` of the theorem on families (for this class) joins the frames of every realization to ONE constant list by lists of independent columns; for a facet the matrix is square, its determinant is never 0 on the path, so its sign is that of the constant; by `ori_eq` the relative orientation is the sign of a product of two of these numbers.

"If" is `if_part` in `If.lean`.

The clause on the orientation is needed. The four vectors of each list are independent, so each set of names is a face. The forms are the coordinates 4 and 3. ori(g) = -1 and ori(h) = 1 (two 5 x 5 determinants each). A joint class keeps the sign, so g and h are not in one class. One class is semialgebraic over Q, because the list is rational. Each class alone is full by the half IF, so g and h are possible. If Z were full, the half ONLY IF would give one sign.

=== STATEMENTS
`J7`, D >= 3, d = D + 1: Z is a full set, that is, the set of all joint positions of the marked faces of one polytope over all its realizations, exactly if (1) it is not empty, (2) it is a union of joint classes, (3) each member is possible, (4) it is semialgebraic over ℚ,
(5) any two marked facets have one relative orientation in all members. `J7_one_flag`: the same with (5) for one choice of a flag in each facet. `J7_orientation_needed`, `J7_without_orientation_false`: (5) cannot be left out, for d = 4 and two tetrahedra. `possible_of`, `J7_example`: the class of a
rational list with face lists and forms in position is a full set.

=== FIDELITY
The set of ALL realizations is meant, not a neighbourhood. `MarkedFacets/JointPositionSets.lean` states the theorem in the words of the paper. No published theorem is a hypothesis.
-/

open Matrix Module MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PT4.Jp
open PT4.Dw PT4.Dm PT4.Dma.C1 PT4.Noc unitInterval
open PT4.GConv (Vf rk vf_empty isFace_vf rk_univ rk_fac)
open PT4.Mx (CrnX)
open PT4.Jk (KCls bc ph0 ph1)
open PT4Fin (Eh hom)
open PT4.Coo (Jd jd_ve vf_ve)
open PT4.Sa (SemiAlg)
open PT4.G (Cls cl)

/-! ## 1. Marked faces in one combinatorial type -/
section comb
variable {D : ℕ} {U : Type} [Fintype U]

theorem li_le {V : Type} [Fintype V] {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {g : V → E} {v : Fin n → V} (h : LinearIndependent ℝ fun k => g (v k)) : n ≤ finrank ℝ (Submodule.span ℝ (Set.range g)) := by
  have h1 := finrank_span_eq_card h
  rw [Fintype.card_fin] at h1
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range g)) := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  calc n = _ := h1.symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨v k, rfl⟩))

theorem crn_liG {a d : ℕ} {V : Type} {L : Set (Set V)} {g : V → EV (D + 2)} (K : FacA a L g) {v : Fin (d + 1) → V} (C : CrnX L v) : LinearIndependent ℝ fun k => g (v k) :=
  Fintype.linearIndependent_iff.2 fun c h => congrFun (PT4.Dg.flag_li (x := g) (fun Z hZ => (K.ls Z).2 hZ) C h)

theorem hom_ne (w : U → Fin (D + 1) → ℝ) (u : U) : hom w u ≠ 0 := fun h => by
  have h1 := congrArg Jd h
  rw [jd_ve, map_zero] at h1
  have : (ve (w u) : EV (D + 2)) 0 = 0 := congrFun h1 0
  exact one_ne_zero this

theorem mkd_comb {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ} {P w : U → Fin (D + 1) → ℝ} {e : ∀ j, V j → U} (hM : Marked L dm P e) (hw : PU6.IsPolytope w) (hc : PU6.IsCombIso P w (Equiv.refl U)) : Marked L dm w e := by
  obtain ⟨p1, M, p3⟩ := hM
  have fc := comb_iff hc
  have hL : ∀ j Y, PU6.IsFace w (e j '' Y) ↔ Y ∈ L j := fun j Y => (fc _).symm.trans (p3 j Y)
  refine ⟨hw, ⟨M.inj, M.dis, fun j => (fc _).1 (M.fac j), fun j => ?_⟩, hL⟩
  have K1 := facA_of p1 (M.inj j) (M.fac j) (M.rk j) (p3 j) Jd (k := fun _ => 1) (g := fun a => Jd (hom P (e j a))) fun a => ⟨one_pos, (one_smul _ _).symm⟩
  obtain ⟨a0⟩ := PT4.Dg.facA_ne K1
  let W := Submodule.span ℝ (Set.range fun v => hom w (e j v))
  have h0 : finrank ℝ W ≠ 0 := fun q => by
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have q1 : W = ⊥ := Submodule.finrank_eq_zero.1 q
    have q2 : hom w (e j a0) ∈ W := Submodule.subset_span ⟨a0, rfl⟩
    rw [q1, Submodule.mem_bot] at q2
    exact hom_ne w _ q2
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have K2 := facA_of hw (M.inj j) ((fc _).1 (M.fac j)) ha (hL j) Jd (k := fun _ => 1) (g := fun a => Jd (hom w (e j a))) fun a => ⟨one_pos, (one_smul _ _).symm⟩
  obtain ⟨v1, c1⟩ := crn_exD K1
  obtain ⟨v2, c2⟩ := crn_exD K2
  have l1 := li_le (g := fun a => Jd (hom P (e j a))) (crn_liG K1 c2)
  have l2 := li_le (g := fun a => Jd (hom w (e j a))) (crn_liG K2 c1)
  rw [K1.rk] at l1; rw [K2.rk] at l2
  have ha' : finrank ℝ (Submodule.span ℝ (Set.range fun v => hom w (e j v))) = a + 1 := ha
  rw [ha']; omega

theorem jm_ve {J : Type} {V : J → Type} (w : U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U) : JointMD (fun j a => ve (w (e j a))) w e := ⟨Jd, fun _ _ => 1, fun j v => ⟨one_pos, by rw [one_smul]; exact jd_ve _ _⟩⟩
end comb

/-! ## 2. The class of the functions that are continuous in the parameter of the homotopy -/
def Gc (S : Type) : Set (I × S → ℝ) := {f | ∀ y, Continuous fun t => f (t, y)}

theorem ph0_c : Continuous ph0 := Continuous.subtype_mk (by fun_prop) _
theorem ph1_c : Continuous ph1 := Continuous.subtype_mk (by fun_prop) _

theorem gc_kcls (S : Type) : KCls (Gc S) where
  cls := ⟨fun a _ y => continuous_const, fun f hf g hg y => (hf y).add (hg y), fun f hf g hg y => (hf y).mul (hg y), fun f hf h0 y => (hf y).inv₀ fun t => h0 _, fun f hf _ y => (hf y).sqrt⟩
  tm := fun y => continuous_subtype_val
  sy := fun g hg y => (hg y).comp unitInterval.continuous_symm
  a0 := fun g hg y => (continuous_const : Continuous fun _ : I => g (0, y))
  r0 := fun g hg y => (hg y).comp ph0_c
  r1 := fun g hg y => (hg y).comp ph1_c

theorem sign_const {f : I → ℝ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) : 0 < f 0 ↔ 0 < f 1 := by
  have key : ∀ a b, 0 < f a → 0 < f b := fun a b h => by
    by_contra q
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨b, not_lt.1 q⟩ ⟨a, h.le⟩
    exact h0 t ht
  exact ⟨key _ _, key _ _⟩

/-! ## 3. The square matrices of the marked facets -/
section sq
variable {D : ℕ}
def sq {a : ℕ} (ha : a = D) (B : Matrix (Fin (D + 1)) (Fin (a + 1)) ℝ) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun k n => B k (Fin.cast (by rw [ha]) n)
theorem sq_le {a : ℕ} (ha : a = D) (B : Matrix (Fin (D + 1)) (Fin (a + 1)) ℝ) (h : a + 1 ≤ D + 1) (k n) : sq ha B k (Fin.castLE h n) = B k n := congrArg (B k) (Fin.ext rfl)
theorem sq_ne {a : ℕ} (ha : a = D) {B : Matrix (Fin (D + 1)) (Fin (a + 1)) ℝ} (h : LinearIndependent ℝ fun n a => B a n) : (sq ha B).det ≠ 0 := by
  subst ha
  rw [← det_transpose]
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h))
end sq

section parts
variable {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ} {Z : Set (∀ j, V j → EV (D + 2))} {U : Type} [Fintype U] {P : U → Fin (D + 1) → ℝ} {e : ∀ j, V j → U}

/-- the relative orientation of two marked facets is one for all realizations of P -/
theorem ori_part (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (Mk : Marked L dm P e) (hZ : ∀ g, g ∈ Z → ∃ w : U → Fin (D + 1) → ℝ, PU6.IsPolytope w ∧ PU6.IsCombIso P w (Equiv.refl U) ∧ JointMD g w e) : SameOri L dm Z := by
  classical
  intro i j ij hi hj v v' cv cv' g hg h hh
  let S := PT4.G.Real P
  have Mw : ∀ y : S, Marked L dm y.1 e := fun y => mkd_comb Mk y.2.1 y.2.2
  have hC : ∀ (y y' : S) W, PU6.IsFace y.1 W ↔ PU6.IsFace y'.1 W := fun y y' W => (comb_iff y.2.2 W).symm.trans (comb_iff y'.2.2 W)
  choose l hl using fun j (y : S) => fm_ex (Z := Set.range (e j)) ((vf_ve y.1 _).2 ((Mw y).2.1.fac j))
  have ex : ∀ k, ∃ w : Fin (dm k + 1) → V k, CrnX (L k) w ∧ (∀ h : i = k, (fun n => w (Fin.cast (by rw [← h, hi]) n)) = h ▸ v) ∧ ∀ h : j = k, (fun n => w (Fin.cast (by rw [← h, hj]) n)) = h ▸ v' := fun k => by
    by_cases h : i = k
    · subst h
      exact ⟨fun n => v (Fin.cast (by rw [hi]) n), crn_cast' hi cv, fun _ => rfl, fun h => absurd h.symm ij⟩
    · by_cases h' : j = k
      · subst h'
        exact ⟨fun n => v' (Fin.cast (by rw [hj]) n), crn_cast' hj cv', fun h => absurd h ij, fun _ => rfl⟩
      · obtain ⟨w, hw⟩ := crn_exD ((pos_facts (g := fun j a => ve (P (e j a))) ⟨U, inferInstance, P, e, Mk, jm_ve _ _⟩).1 k)
        exact ⟨w, hw, fun q => absurd q h, fun q => absurd q h'⟩
  choose w w1 w2 w3 using ex
  have e1 : (fun n => w i (Fin.cast (by rw [hi]) n)) = v := w2 i rfl
  have e2 : (fun n => w j (Fin.cast (by rw [hj]) n)) = v' := w3 j rfl
  have neV : ∀ j, Nonempty (V j) := fun j => ⟨w j 0⟩
  have : Nonempty S := ⟨PT4.G.base Mk.1⟩
  obtain ⟨r, A, -, r1, r2, r3, K, H, h1, h2, h3, h4⟩ := core_Q hD J2 (gc_kcls S) (Q := fun y => y.1) (fun u i y => (continuous_const : Continuous fun _ : I => ve (y.1 u) i)) (fun y => y.2.1) hC (fun y => (Mw y).2.1) (l := l) (fun j i y => (continuous_const : Continuous fun _ : I => l j y i)) (fun y j => hl j y) (fun y => (Mw y).2.2) w1
  let x : S → ∀ j, V j → EV (D + 2) := fun y j a => ve (y.1 (e j a))
  have Px : ∀ y, PosMD (x y) fun j => l j y := fun y => ⟨fun j a => ((hl j y).z _).2 ⟨a, rfl⟩, fun i j ij a => lt_of_le_of_ne ((hl i y).nn _) fun q => by
    obtain ⟨b, hb⟩ := ((hl i y).z _).1 q.symm
    exact (Mw y).2.1.dis i j ij b a hb⟩
  have key : ∀ y, 0 < ori (x y) i j v v' ↔ 0 < (sq hi (K i)).det * (sq hj (K j)).det := fun y => by
    obtain ⟨c, c0, hc⟩ := ori_cols J2 (Px y) neV ij hi hj (w i) (w j) (r1 y) (r2 y) (by omega) (by omega) (A := sq hi (A i y)) (B := sq hj (A j y))
      (fun n => by simp only [sq_le]; exact r3 y i n) (fun n => by simp only [sq_le]; exact r3 y j n)
    rw [e1, e2] at hc
    rw [hc, mul_pos_iff_of_pos_left c0, ← h4 i y, ← h4 j y, ← h3 i y, ← h3 j y]
    refine (sign_const (f := fun t => (sq hi (H i (t, y))).det * (sq hj (H j (t, y))).det) ?_ fun t => mul_ne_zero (sq_ne hi ((h2 _).1 i)) (sq_ne hj ((h2 _).1 j))).symm
    exact (Continuous.matrix_det (continuous_matrix fun a b => h1 i a _ y)).mul (Continuous.matrix_det (continuous_matrix fun a b => h1 j a _ y))
  have mem : ∀ g ∈ Z, 0 < ori g i j v v' ↔ 0 < (sq hi (K i)).det * (sq hj (K j)).det := fun g hg => by
    obtain ⟨w, a, b, c⟩ := hZ g hg
    obtain ⟨c, c0, hc⟩ := ori_same (jm_two (jm_ve w e) c) i j v v'
    refine Iff.trans ?_ (key ⟨w, a, b⟩)
    show _ ↔ 0 < ori (fun j a => ve (w (e j a))) i j v v'
    rw [hc, mul_pos_iff_of_pos_left c0]
  exact (mem g hg).trans (mem h hh).symm

theorem jm_proj {g : ∀ j, V j → EV (D + 2)} {w w' : U → Fin (D + 1) → ℝ} (h : PU6.IsProjIso w w' (Equiv.refl U)) (H : JointMD g w' e) : JointMD g w e := by
  obtain ⟨T, k, hk⟩ := H
  obtain ⟨T', k', hk'⟩ := h
  refine ⟨T'.trans T, fun j v => k' (e j v) * k j v, fun j v => ⟨mul_pos (hk' _).1 (hk j v).1, ?_⟩⟩
  have := (hk' (e j v)).2
  rw [LinearEquiv.trans_apply]
  refine (congrArg T this).trans ?_
  rw [map_smul]
  refine (congrArg (fun z => k' (e j v) • z) (hk j v).2).trans ?_
  rw [smul_smul]

/-- the set of the joint positions over all realizations of P is semialgebraic over ℚ -/
theorem sa_part (hP : PU6.IsPolytope P) (e : ∀ j, V j → U) : SemiAlgF {g : ∀ j, V j → EV (D + 2) | ∃ w : U → Fin (D + 1) → ℝ, PU6.IsPolytope w ∧ PU6.IsCombIso P w (Equiv.refl U) ∧ JointMD g w e} := by
  classical
  obtain ⟨T, hT⟩ := PT4.GConv.exists_forest (PT4.GConv.graph P)
  obtain ⟨Θ, -, -, -, -, W, W1, W2⟩ := PT4.GConv.classes_are_matrices_points hP hT
  let R : Set (U × Fin (D + 1) → ℝ) := Set.range fun y : PT4.GConv.NF P T => fun p : U × Fin (D + 1) => (W y).1 p.1 p.2
  have hR : SemiAlg R := PT4.Sa.range_reg (PT4.Sa.Basic.sa (PT4.GConv.NF_basic P T)) _ fun p => W2 p.1 p.2
  let Q : ((Σ j, V j) × Fin (D + 2) → ℝ) → ((U × Fin (D + 1)) ⊕ (Fin (D + 2) × Fin (D + 2)) ⊕ (Σ j, V j) → ℝ) → Prop := fun x t =>
    (fun p => t (.inl p)) ∈ R ∧ ¬ (Matrix.of fun a b => t (.inr (.inl (a, b))) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).det = 0 ∧ (∀ p, 0 < t (.inr (.inr p))) ∧
      ∀ (p : Σ j, V j) a, ∑ b, t (.inr (.inl (a, b))) * (ve fun i => t (.inl (e p.1 p.2, i)) : EV (D + 2)) b = t (.inr (.inr p)) * x (p, a)
  have hQ : Dq fun x => ∃ t, Q x t := by
    refine Dq.ex ?_
    refine Dq.and (Dq.comp hR fun p => Pol.crd _) (Dq.and (Dq.eq (Pol.det fun a b => Pol.crd _) Pol.zero).not (Dq.and (Dq.fin fun p => Dq.lt Pol.zero (Pol.crd _)) (Dq.fin fun p => Dq.fin fun a => Dq.eq (Pol.sum _ fun b => (Pol.crd _).mul ?_) ((Pol.crd _).mul (Pol.crd _)))))
    refine Fin.cases ?_ (fun b => ?_) b
    exacts [Pol.one, Pol.crd _]
  refine Dq.congr hQ fun x => ⟨fun ⟨w, a, b, c⟩ => ?_, fun ⟨t, ⟨y, hy⟩, t2, t3, t4⟩ => ?_⟩
  · let y := Θ (cl ⟨w, a, b⟩)
    have h1 : cl (W y) = cl ⟨w, a, b⟩ := by rw [W1, Equiv.symm_apply_apply]
    obtain ⟨T, k, hk⟩ := jm_proj (PT4.G.cl_eq.1 h1) c
    let T' : EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := Jd.symm.trans T
    let M := LinearMap.toMatrix' T'.toLinearMap
    have hM : ∀ z, M *ᵥ z = T' z := fun z => by simp [M]
    refine ⟨Sum.elim (fun p => (W y).1 p.1 p.2) (Sum.elim (fun p => M p.1 p.2) fun p => k p.1 p.2), ⟨y, rfl⟩, fun q => ?_, fun p => (hk _ _).1, fun p a => ?_⟩
    · obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
      have hv' : M *ᵥ v = 0 := hv
      rw [hM] at hv'; exact v0 (T'.map_eq_zero_iff.1 hv')
    · have h2 : T' (ve ((W y).1 (e p.1 p.2))) = k p.1 p.2 • fun a => x (⟨p.1, p.2⟩, a) := by
        show T (Jd.symm (ve _)) = _
        rw [← jd_ve, LinearEquiv.symm_apply_apply]; exact (hk _ _).2
      rw [← hM] at h2
      exact congrFun h2 a
  · let M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := Matrix.of fun a b => t (.inr (.inl (a, b)))
    have hM : IsUnit M.det := isUnit_iff_ne_zero.2 t2
    let T' : EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := Matrix.toLinearEquiv' M (Matrix.invertibleOfIsUnitDet M hM)
    have hT' : ∀ z, T' z = M *ᵥ z := fun z => rfl
    refine ⟨(W y).1, (W y).2.1, (W y).2.2, Jd.trans T', fun j v => t (.inr (.inr ⟨j, v⟩)), fun j v => ⟨t3 _, ?_⟩⟩
    rw [LinearEquiv.trans_apply, jd_ve, hT']
    funext a
    have h1 := t4 ⟨j, v⟩ a
    have h2 : ∀ i, t (.inl (e j v, i)) = (W y).1 (e j v) i := fun i => (congrFun hy (e j v, i)).symm
    simp only [h2] at h1
    exact h1

/-- ONLY IF -/
theorem only_if (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (h : FullSet L dm Z) :
    Z.Nonempty ∧ (∀ g ∈ Z, ∀ h, SameJD g h → h ∈ Z) ∧ (∀ g ∈ Z, Possible L dm g) ∧ SemiAlgF Z ∧ SameOri L dm Z := by
  obtain ⟨U, fU, P, e, Mk, hZ⟩ := h
  refine ⟨⟨_, (hZ _).2 ⟨P, Mk.1, PT4.G.comb_refl P, jm_ve P e⟩⟩, fun g hg h H => ?_, fun g hg => ?_, ?_, ori_part hD J2 Mk fun g hg => (hZ g).1 hg⟩
  · obtain ⟨w, a, b, c⟩ := (hZ g).1 hg
    exact (hZ h).2 ⟨w, a, b, jm_same c H⟩
  · obtain ⟨w, a, b, c⟩ := (hZ g).1 hg
    exact ⟨U, fU, w, e, mkd_comb Mk a b, c⟩
  · rw [show Z = {g : ∀ j, V j → EV (D + 2) | ∃ w : U → Fin (D + 1) → ℝ, PU6.IsPolytope w ∧ PU6.IsCombIso P w (Equiv.refl U) ∧ JointMD g w e} from Set.ext hZ]; exact sa_part Mk.1 e

/-- **THE SETS OF JOINT POSITIONS** -/
theorem J7 (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (Z : Set (∀ j, V j → EV (D + 2))) :
    FullSet L dm Z ↔ Z.Nonempty ∧ (∀ g ∈ Z, ∀ h, SameJD g h → h ∈ Z) ∧ (∀ g ∈ Z, Possible L dm g) ∧ SemiAlgF Z ∧ SameOri L dm Z :=
  ⟨only_if hD J2, fun ⟨a, b, c, d, f⟩ => if_part hD J2 a b c d f⟩

/-- **THE SAME WITH ONE FLAG IN EACH FACET**: it is enough to compare the orientations at one choice of the flags -/
theorem J7_one_flag (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (Z : Set (∀ j, V j → EV (D + 2))) :
    FullSet L dm Z ↔ Z.Nonempty ∧ (∀ g ∈ Z, ∀ h, SameJD g h → h ∈ Z) ∧ (∀ g ∈ Z, Possible L dm g) ∧ SemiAlgF Z ∧ OneOri L dm Z :=
  ⟨fun h => by
    obtain ⟨a, b, c, d, f⟩ := only_if hD J2 h
    exact ⟨a, b, c, d, same_one a (fun g hg => (pos_facts (c g hg)).1) f⟩, fun ⟨a, b, c, d, f⟩ => if_core hD J2 a b (fun g hg => (pos_facts (c g hg)).1) (fun g hg => (pos_facts (c g hg)).2) d f⟩
end parts

end PT4.Jp


/-! # The clause on the orientation is needed: the witness -/

open Matrix Module MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PT4.Jp
open PT4.Dw PT4.Dm PT4.Dma.C1 PT4.Noc
open PT4.Mx (CrnX)
open PT4Fin (Eh hom)
open PT4.Sa (SemiAlg)

/-! ## 1. Face lists and forms in one joint class -/
section transport
variable {D : ℕ}

theorem fc_same {V : Type} {g h : V → EV (D + 2)} {T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : V → ℝ} (H : ∀ v, 0 < k v ∧ T (g v) = k v • h v) {W : Set V} (F : PT4.Dma.C1.Fc g W) : PT4.Dma.C1.Fc h W := by
  obtain ⟨q, q1, q2⟩ := F
  let n : EV (D + 2) := (dotProductEquiv ℝ (Fin (D + 2))).symm ((dotProductBilin ℝ ℝ q).comp T.symm.toLinearMap)
  have hn : ∀ z, n ⬝ᵥ z = q ⬝ᵥ T.symm z := fun z => congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ z) ((dotProductEquiv ℝ (Fin (D + 2))).apply_symm_apply ((dotProductBilin ℝ ℝ q).comp T.symm.toLinearMap))
  have hv : ∀ v, k v * (n ⬝ᵥ h v) = q ⬝ᵥ g v := fun v => by
    rw [← smul_eq_mul, ← dotProduct_smul, ← (H v).2, hn, T.symm_apply_apply]
  refine ⟨n, fun v hw => ?_, fun v hw => ?_⟩
  · have := hv v; rw [q1 v hw] at this; exact (mul_eq_zero.1 this).resolve_left (H v).1.ne'
  · have := q2 v hw; rw [← hv] at this; exact (pos_iff_pos_of_mul_pos this).1 (H v).1

theorem rk_same {V : Type} [Finite V] {g h : V → EV (D + 2)} {T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : V → ℝ} (H : ∀ v, 0 < k v ∧ T (g v) = k v • h v) : finrank ℝ (Submodule.span ℝ (Set.range g)) ≤ finrank ℝ (Submodule.span ℝ (Set.range h)) := by
  rw [← LinearEquiv.finrank_map_eq T]
  refine Submodule.finrank_mono ?_
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  show T (g v) ∈ _
  rw [(H v).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

variable {J : Type} {V : J → Type}

theorem facA_same [∀ j, Finite (V j)] {g h : ∀ j, V j → EV (D + 2)} (H : SameJD g h) {a : ℕ} {j : J} {L : Set (Set (V j))} (K : FacA a L (g j)) : FacA a L (h j) := by
  obtain ⟨T, k, hk⟩ := id H
  obtain ⟨T', k', hk'⟩ := sj_symm H
  exact ⟨le_antisymm ((rk_same (hk' j)).trans K.rk.le) (K.rk.ge.trans (rk_same (hk j))), fc_same (hk j) K.pt, fun v => fc_same (hk j) (K.vt v), fun Z => ⟨fun F => (K.ls Z).1 (fc_same (hk' j) F), fun F => fc_same (hk j) ((K.ls Z).2 F)⟩⟩

theorem pos_same {g h : ∀ j, V j → EV (D + 2)} (H : SameJD g h) {l : J → EV (D + 2)} (P : PosMD g l) : ∃ l', PosMD h l' := by
  obtain ⟨T, k, H⟩ := H
  let n : J → EV (D + 2) := fun i => (dotProductEquiv ℝ (Fin (D + 2))).symm ((dotProductBilin ℝ ℝ (l i)).comp T.symm.toLinearMap)
  have hn : ∀ i z, n i ⬝ᵥ z = l i ⬝ᵥ T.symm z := fun i z => congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ z) ((dotProductEquiv ℝ (Fin (D + 2))).apply_symm_apply ((dotProductBilin ℝ ℝ (l i)).comp T.symm.toLinearMap))
  have hv : ∀ i j v, k j v * (n i ⬝ᵥ h j v) = l i ⬝ᵥ g j v := fun i j v => by
    rw [← smul_eq_mul, ← dotProduct_smul, ← (H j v).2, hn, T.symm_apply_apply]
  refine ⟨n, fun j v => ?_, fun i j ij v => ?_⟩
  · have := hv j j v; rw [P.z] at this; exact (mul_eq_zero.1 this).resolve_left (H j v).1.ne'
  · have := P.p i j ij v; rw [← hv] at this; exact (pos_iff_pos_of_mul_pos this).1 (H j v).1
end transport

/-! ## 2. One class of a rational list -/
section one
variable {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ}

/-- the real list of a rational list -/
def rl (q : ∀ j, V j → Fin (D + 2) → ℚ) : ∀ j, V j → EV (D + 2) := fun j v a => (q j v a : ℝ)

theorem class_sa (q : ∀ j, V j → Fin (D + 2) → ℚ) : SemiAlgF {k | SameJD (rl q) k} := by
  classical
  let Q : ((Σ j, V j) × Fin (D + 2) → ℝ) → ((Fin (D + 2) × Fin (D + 2)) ⊕ (Σ j, V j) → ℝ) → Prop := fun x t =>
    ¬ (Matrix.of fun a b => t (.inl (a, b)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).det = 0 ∧ (∀ p, 0 < t (.inr p)) ∧
      ∀ (p : Σ j, V j) a, ∑ b, t (.inl (a, b)) * ((q p.1 p.2 b : ℚ) : ℝ) = t (.inr p) * x (p, a)
  have hQ : Dq fun x => ∃ t, Q x t := by
    refine Dq.ex ?_
    exact Dq.and (Dq.eq (Pol.det fun a b => Pol.crd _) Pol.zero).not (Dq.and (Dq.fin fun p => Dq.lt Pol.zero (Pol.crd _)) (Dq.fin fun p => Dq.fin fun a => Dq.eq (Pol.sum _ fun b => (Pol.crd _).mul (Pol.con _)) ((Pol.crd _).mul (Pol.crd _))))
  refine Dq.congr hQ fun x => ⟨fun ⟨T, k, hk⟩ => ?_, fun ⟨t, t2, t3, t4⟩ => ?_⟩
  · let M := LinearMap.toMatrix' T.toLinearMap
    have hM : ∀ z, M *ᵥ z = T z := fun z => by simp [M]
    refine ⟨Sum.elim (fun p => M p.1 p.2) fun p => k p.1 p.2, fun q => ?_, fun p => (hk _ _).1, fun p a => ?_⟩
    · obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
      have hv' : M *ᵥ v = 0 := hv
      rw [hM] at hv'; exact v0 (T.map_eq_zero_iff.1 hv')
    · have h2 := (hk p.1 p.2).2
      rw [← hM] at h2
      exact congrFun h2 a
  · let M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := Matrix.of fun a b => t (.inl (a, b))
    have hM : IsUnit M.det := isUnit_iff_ne_zero.2 t2
    exact ⟨Matrix.toLinearEquiv' M (Matrix.invertibleOfIsUnitDet M hM), fun j v => t (.inr ⟨j, v⟩), fun j v => ⟨t3 _, funext fun a => t4 ⟨j, v⟩ a⟩⟩

/-- the set of ONE class of a rational list is a full set -/
theorem one_class_full (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (q : ∀ j, V j → Fin (D + 2) → ℚ) (K : ∀ j, FacA (dm j) (L j) (rl q j)) {l : J → EV (D + 2)} (P : PosMD (rl q) l) : FullSet L dm {k | SameJD (rl q) k} :=
  if_core hD J2 ⟨rl q, PT4.Dg.sameJD_refl _⟩ (fun g hg h H => sj_trans hg H) (fun g hg j => facA_same hg (K j)) (fun g hg => pos_same hg P) (class_sa q) (same_one ⟨rl q, PT4.Dg.sameJD_refl _⟩ (fun g hg j => facA_same hg (K j)) fun i j ij hi hj v v' cv cv' g hg h hh => by
    obtain ⟨c, c0, hc⟩ := ori_same (id hg) i j v v'
    obtain ⟨c', c0', hc'⟩ := ori_same (id hh) i j v v'
    rw [← mul_pos_iff_of_pos_left c0, ← hc, hc', mul_pos_iff_of_pos_left c0'])

/-- so a rational list with the face lists and the positive forms is possible -/
theorem possible_of (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (q : ∀ j, V j → Fin (D + 2) → ℚ) (K : ∀ j, FacA (dm j) (L j) (rl q j)) {l : J → EV (D + 2)} (P : PosMD (rl q) l) : Possible L dm (rl q) :=
  (only_if hD J2 (one_class_full hD J2 q K P)).2.2.1 _ (PT4.Dg.sameJD_refl _)
end one

/-! ## 3. The witness: two tetrahedra in dimension 4 -/

/-- a list of 4 independent vectors is the list of a tetrahedron -/
theorem facA_dual {x : Fin 4 → EV (3 + 2)} (h : ∀ c : Fin 4 → ℝ, ∃ q : EV (3 + 2), ∀ v, q ⬝ᵥ x v = c v) : FacA 3 Set.univ x := by
  classical
  have F : ∀ Z, PT4.Dma.C1.Fc x Z := fun Z => by
    obtain ⟨q, hq⟩ := h fun v => if v ∈ Z then 0 else 1
    exact ⟨q, fun v hv => by rw [hq, ite_eq_left hv], fun v hv => by rw [hq, ite_eq_right hv]; exact one_pos⟩
  have li : LinearIndependent ℝ x := Fintype.linearIndependent_iff.2 fun c hc i => by
    obtain ⟨q, hq⟩ := h (Pi.single i 1)
    have := congrArg (fun z => q ⬝ᵥ z) hc
    simp only [dotProduct_sum, dotProduct_smul, hq, dotProduct_zero, smul_eq_mul] at this
    simpa [Pi.single_apply] using this
  exact ⟨by rw [finrank_span_eq_card li]; rfl, F _, fun v => F _, fun Z => ⟨fun _ => trivial, fun _ => F Z⟩⟩

def G0 : Fin 4 → Fin (3 + 2) → ℚ := ![![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 0]]
def G1 : Fin 4 → Fin (3 + 2) → ℚ := ![![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![0, 0, 0, 0, 1]]
/-- the second list has two names of the first tetrahedron exchanged -/
def G0' : Fin 4 → Fin (3 + 2) → ℚ := ![![0, 1, 0, 1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 0]]
def gg : Bool → Fin 4 → Fin (3 + 2) → ℚ := fun b => cond b G1 G0
def gh : Bool → Fin 4 → Fin (3 + 2) → ℚ := fun b => cond b G1 G0'

theorem facA_gg (j : Bool) : FacA 3 (Set.univ : Set (Set (Fin 4))) (rl (V := fun _ => Fin 4) gg j) := by
  refine facA_dual fun c => ?_
  cases j
  · refine ⟨![c 0 - c 3, c 1 - c 3, c 2 - c 3, c 3, 0], fun v => ?_⟩
    fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gg, G0]
  · refine ⟨![c 0 - c 3, c 1 - c 3, c 2 - c 3, 0, c 3], fun v => ?_⟩
    fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gg, G1]
theorem facA_gh (j : Bool) : FacA 3 (Set.univ : Set (Set (Fin 4))) (rl (V := fun _ => Fin 4) gh j) := by
  refine facA_dual fun c => ?_
  cases j
  · refine ⟨![c 1 - c 3, c 0 - c 3, c 2 - c 3, c 3, 0], fun v => ?_⟩
    fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gh, G0']
  · refine ⟨![c 0 - c 3, c 1 - c 3, c 2 - c 3, 0, c 3], fun v => ?_⟩
    fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gh, G1]

def lw : Bool → EV (3 + 2) := fun b => cond b ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1]
theorem pos_gg : PosMD (rl (V := fun _ => Fin 4) gg) lw := by
  refine ⟨fun j v => ?_, fun i j ij v => ?_⟩
  · cases j <;> fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gg, G0, G1, lw]
  · cases i <;> cases j <;> first | exact absurd rfl ij | (fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gg, G0, G1, lw])
theorem pos_gh : PosMD (rl (V := fun _ => Fin 4) gh) lw := by
  refine ⟨fun j v => ?_, fun i j ij v => ?_⟩
  · cases j <;> fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gh, G0', G1, lw]
  · cases i <;> cases j <;> first | exact absurd rfl ij | (fin_cases v <;> simp [dotProduct, Fin.sum_univ_succ, rl, gh, G0', G1, lw])

theorem ori_gg : ori (rl (V := fun _ => Fin 4) gg) false true id id = -1 := by
  unfold ori side
  have e1 : (Matrix.of (Fin.cons (rl (V := fun _ => Fin 4) gg true (id 0)) fun i => rl (V := fun _ => Fin 4) gg false (id i)) : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℝ) = !![1, 0, 0, 0, 1; 1, 0, 0, 1, 0; 0, 1, 0, 1, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0] := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · fin_cases b <;> simp [rl, gg, G0, G1]
    · rw [Matrix.of_apply, Fin.cons_succ]; fin_cases a <;> fin_cases b <;> simp [rl, gg, G0, G1]
  have e2 : (Matrix.of (Fin.cons (rl (V := fun _ => Fin 4) gg false (id 0)) fun i => rl (V := fun _ => Fin 4) gg true (id i)) : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℝ) = !![1, 0, 0, 1, 0; 1, 0, 0, 0, 1; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1; 0, 0, 0, 0, 1] := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · fin_cases b <;> simp [rl, gg, G0, G1]
    · rw [Matrix.of_apply, Fin.cons_succ]; fin_cases a <;> fin_cases b <;> simp [rl, gg, G0, G1]
  rw [e1, e2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num
theorem ori_gh : ori (rl (V := fun _ => Fin 4) gh) false true id id = 1 := by
  unfold ori side
  have e1 : (Matrix.of (Fin.cons (rl (V := fun _ => Fin 4) gh true (id 0)) fun i => rl (V := fun _ => Fin 4) gh false (id i)) : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℝ) = !![1, 0, 0, 0, 1; 0, 1, 0, 1, 0; 1, 0, 0, 1, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0] := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · fin_cases b <;> simp [rl, gh, G0', G1]
    · rw [Matrix.of_apply, Fin.cons_succ]; fin_cases a <;> fin_cases b <;> simp [rl, gh, G0', G1]
  have e2 : (Matrix.of (Fin.cons (rl (V := fun _ => Fin 4) gh false (id 0)) fun i => rl (V := fun _ => Fin 4) gh true (id i)) : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℝ) = !![0, 1, 0, 1, 0; 1, 0, 0, 0, 1; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1; 0, 0, 0, 0, 1] := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · fin_cases b <;> simp [rl, gh, G0', G1]
    · rw [Matrix.of_apply, Fin.cons_succ]; fin_cases a <;> fin_cases b <;> simp [rl, gh, G0', G1]
  rw [e1, e2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

theorem crn_id {n : ℕ} : CrnX (Set.univ : Set (Set (Fin (n + 1)))) id := ⟨fun i => {k | k < i}, fun _ => trivial, fun i h => lt_irrefl i (show i < i from h), fun i k ik => ⟨fun a ha => lt_trans ha ik, ik⟩⟩

/-- THE CLAUSE ON THE ORIENTATION IS NEEDED -/
theorem J7_orientation_needed : ∃ (L : Bool → Set (Set (Fin 4))) (Z : Set (Bool → Fin 4 → EV (3 + 2))) (g h : Bool → Fin 4 → EV (3 + 2)),
    (Z = {k | SameJD (V := fun _ => Fin 4) g k ∨ SameJD (V := fun _ => Fin 4) h k}) ∧ ¬ SameJD (V := fun _ => Fin 4) g h ∧
    (∀ k ∈ Z, ∀ k', SameJD (V := fun _ => Fin 4) k k' → k' ∈ Z) ∧ (∀ k ∈ Z, Possible (V := fun _ => Fin 4) L (fun _ => 3) k) ∧ SemiAlgF (V := fun _ => Fin 4) Z ∧ ¬ FullSet (V := fun _ => Fin 4) L (fun _ => 3) Z := by
  have J2 : 2 ≤ Fintype.card Bool := le_rfl
  refine ⟨fun _ => Set.univ, _, rl (V := fun _ => Fin 4) gg, rl (V := fun _ => Fin 4) gh, rfl, fun H => ?_, ?_, ?_, ?_, fun F => ?_⟩
  · obtain ⟨c, c0, hc⟩ := ori_same H false true id id
    rw [ori_gg, ori_gh] at hc; linarith
  · rintro k (h | h) k' h'
    exacts [.inl (sj_trans h h'), .inr (sj_trans h h')]
  · rintro k (h | h)
    · obtain ⟨U, fU, P, e, M, H⟩ := possible_of (V := fun _ => Fin 4) (L := fun _ => Set.univ) (dm := fun _ => 3) le_rfl J2 gg facA_gg pos_gg
      exact ⟨U, fU, P, e, M, jm_same H h⟩
    · obtain ⟨U, fU, P, e, M, H⟩ := possible_of (V := fun _ => Fin 4) (L := fun _ => Set.univ) (dm := fun _ => 3) le_rfl J2 gh facA_gh pos_gh
      exact ⟨U, fU, P, e, M, jm_same H h⟩
  · exact SemiAlg.union (class_sa (V := fun _ => Fin 4) gg) (class_sa (V := fun _ => Fin 4) gh)
  · have O := (only_if le_rfl J2 F).2.2.2.2 false true (by decide) rfl rfl id id crn_id crn_id _ (.inl (PT4.Dg.sameJD_refl _)) _ (.inr (PT4.Dg.sameJD_refl _))
    rw [ori_gg, ori_gh] at O
    have := O.2 one_pos
    linarith

/-- the class of the first list alone IS a full set: the words of the statement are not empty -/
theorem J7_example : FullSet (V := fun _ : Bool => Fin 4) (fun _ => Set.univ) (fun _ => 3) {k | SameJD (V := fun _ => Fin 4) (rl (V := fun _ => Fin 4) gg) k} :=
  one_class_full (V := fun _ => Fin 4) (L := fun _ => Set.univ) (dm := fun _ => 3) le_rfl le_rfl gg facA_gg pos_gg

/-- the sentence `J7` without its clause on the orientation is FALSE -/
theorem J7_without_orientation_false : ¬ ∀ (L : Bool → Set (Set (Fin 4))) (Z : Set (Bool → Fin 4 → EV (3 + 2))), FullSet (V := fun _ => Fin 4) L (fun _ => 3) Z ↔
    Z.Nonempty ∧ (∀ g ∈ Z, ∀ h, SameJD (V := fun _ => Fin 4) g h → h ∈ Z) ∧ (∀ g ∈ Z, Possible (V := fun _ => Fin 4) L (fun _ => 3) g) ∧ SemiAlgF (V := fun _ => Fin 4) Z := fun H => by
  obtain ⟨L, Z, g, h, h1, -, h3, h4, h5, h6⟩ := J7_orientation_needed
  exact h6 ((H L Z).2 ⟨⟨g, by rw [h1]; exact .inl (PT4.Dg.sameJD_refl _)⟩, h3, h4, h5⟩)

end PT4.Jp
