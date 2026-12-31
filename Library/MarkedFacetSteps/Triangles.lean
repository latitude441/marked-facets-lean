/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.StraightFamily
public import Library.FacetsJointBounded.EnoughFromWeld
public import Library.FacetsJointCompact.AllChoices
public import Library.FacetsJointBounded.Contraction
public import Library.FacetsJointBounded.Meaning
public import Library.MarkedMixCompact.TwoPolygons
public import Library.FacetEveryDimension.Real

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
tri. (1) The bodies: the lemma `start_of triStep growOf` puts a vertex beyond each 2-face with more than three vertices, scales the new body by 1 + eta, and gives a slab with the growth condition from F_j to K_j. The bodies K_j are in the hyperplanes of the F_j, near the F_j, so they are again a system (`Cfg`), and their 2-faces are triangles. (2) The transfer: the slabs and the step lemma (Step st:change) give an extension for F from an extension for K whose marked facets have the forms ell_j. The forms of the marked facets of any extension of K are positive multiples of the ell_j with continuous factors, so they can be scaled (`ext_forms`). (3) The joint frame map of K. The family K has an extension: the path from the start lemma gives small copies at constant places, a fan, homogeneous homeomorphisms and a straight family, and the theorem `weld` gives the extension. An extension gives a null-homotopic joint frame map (`ext_null`): with sigma = the sum of all facet forms, scale the vertices to sigma = 1 and use the last four coordinates as a chart (the point (1, 0) is an inner point, so this is a chart); this is a continuous family of 4-polytopes with one face lattice, and the theorem `joint_null` applies; a linear change of coordinates that is continuous in y and positive factors do not change the condition (`nfrM_lin`). NOTE ON (3). The paper compares the corners of F_j and K_j for small epsilon. Here (3) uses the theorem (*) for K.

Definitions. `lst`: The face lists of the bodies.

=== STATEMENTS
* fc_iff : The faces are the zero sets of lists of facets: they are known from the table
* fc_up : The forms on the hyperplane φ = 1, in R^4 and in R^5
* ft_face : a maximal proper face is the zero set of a facet form
* ext_null : a corner in each body, the forms, the class of the continuous functions: "only if" for the bodies of a configuration
* tri : TRIANGLES ARE ENOUGH, the reduction for one family. Note: S is compact, Hausdorff and not empty. `Fac3 (L j) (g y j)`: g_j(y) lists the vertex vectors of a cone over a 3-polytope with the constant face list L_j in a hyperplane of R^5. `NullFrMN j0 L g`: the joint frame map with forms ell_j as in (eq:sys), measured in the basis of the facet j0, is homotopic to one constant in the space W_m. `Ft (L j)`: the maximal proper faces, that is, the 2-faces. `ExtM (Cn S) l g`: a continuous family of 4-polytopes with one lattice and the pairwise disjoint facets g_j in the hyperplanes l_j = 0. The number of facets is m >= 2, as in the paper.
* tri_enough : (∗) for the systems with triangles gives (∗) for all systems: the sentence of Step `st:tri`. See `tri`. The proof applies `tri` once and uses the hypothesis for the family K.
-/

/-! # Marked facet steps: triangles

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Tri

open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq

open PT4.Jp (ExtM ExtM.pos)

open PT4.Jc (FunCls)

open PL.M6.Straight (sum_dot form_dot)

section list

variable {n : ℕ} {V Ψ : Type} [Fintype V] [Fintype Ψ]

/-- the faces are the zero sets of lists of facets: they are known from the table -/
theorem fc_iff {x : V → EV n} {l : Ψ → EV n} {T : Ψ → V → Prop} (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) (Z : Set V) : Fc x Z ↔ ∃ s : Set Ψ, Z = {v | ∀ A ∈ s, T A v} := by
  classical
  constructor
  · rintro ⟨r, r0, r1⟩
    have rn : ∀ v, 0 ≤ r ⬝ᵥ x v := fun v => by
      by_cases h : v ∈ Z
      · exact (r0 v h).ge
      · exact (r1 v h).le
    obtain ⟨b, b0, hb⟩ := (Pol.sw P).comp r fun v => by rw [dotProduct_comm]; exact rn v
    have ev : ∀ v, r ⬝ᵥ x v = ∑ A, b A * (l A ⬝ᵥ x v) := fun v => by
      rw [hb, sum_dotProduct]; exact Finset.sum_congr rfl fun A _ => by rw [smul_dotProduct, smul_eq_mul]
    refine ⟨{A | ∀ v ∈ Z, T A v}, Set.Subset.antisymm (fun v hv A hA => hA v hv) fun v hv => ?_⟩
    by_contra h
    have p := r1 v h
    rw [ev, Finset.sum_eq_zero fun A _ => ?_] at p
    · exact lt_irrefl _ p
    · by_cases q : b A = 0
      · rw [q, zero_mul]
      · rw [(tb A v).2 (hv A fun w hw => (tb A w).1 ?_), mul_zero]
        have := r0 w hw
        rw [ev] at this
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun A _ => mul_nonneg (b0 A) (P.nn A w)).1 this A (Finset.mem_univ A))).resolve_left q
  · rintro ⟨s, rfl⟩
    have ev : ∀ v, (∑ A, if A ∈ s then l A else 0) ⬝ᵥ x v = ∑ A, if A ∈ s then l A ⬝ᵥ x v else 0 := fun v => by
      rw [sum_dotProduct]; exact Finset.sum_congr rfl fun A _ => by split_ifs; exacts [rfl, zero_dotProduct _]
    refine ⟨∑ A, if A ∈ s then l A else 0, fun v hv => ?_, fun v hv => ?_⟩
    · rw [ev]; exact Finset.sum_eq_zero fun A _ => by split_ifs with q; exacts [(tb A v).2 (hv A q), rfl]
    · rw [ev]
      simp only [Set.mem_ofPred_eq, not_forall] at hv
      obtain ⟨A, hA, h⟩ := hv
      refine Finset.sum_pos' (fun A _ => by split_ifs; exacts [P.nn A v, le_rfl]) ⟨A, Finset.mem_univ _, ?_⟩
      rw [if_pos hA]; exact lt_of_le_of_ne (P.nn A v) fun q => h ((tb A v).1 q.symm)

end list

section body

variable {V Ψ : Type} [Fintype V] [Fintype Ψ] {x : V → EV 4} {l : Ψ → EV 4} {T : Ψ → V → Prop} {φ : EV 4}

/-- the forms on the hyperplane φ = 1, in R^4 and in R^5 -/
theorem fc_up (h1 : ∀ v, φ ⬝ᵥ x v = 1) (Z : Set V) : Fc (fun v => up 1 (x v)) Z ↔ Fc x Z := by
  constructor
  · rintro ⟨r, r0, r1⟩
    have e : ∀ v, (Fin.tail r + r 0 • φ) ⬝ᵥ x v = r ⬝ᵥ up 1 (x v) := fun v => by
      conv_rhs => rw [← up_eta r]
      rw [up_dot, add_dotProduct, smul_dotProduct, h1, smul_eq_mul, mul_one, add_comm]
    exact ⟨Fin.tail r + r 0 • φ, fun v hv => by rw [e]; exact r0 v hv, fun v hv => by rw [e]; exact r1 v hv⟩
  · rintro ⟨r, r0, r1⟩
    have e : ∀ v, up 0 r ⬝ᵥ up 1 (x v) = r ⬝ᵥ x v := fun v => by rw [up_dot]; ring
    exact ⟨up 0 r, fun v hv => by rw [e]; exact r0 v hv, fun v hv => by rw [e]; exact r1 v hv⟩

theorem fac_body (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) (h1 : ∀ v, φ ⬝ᵥ x v = 1) : Fac3 {Z | Fc (fun v => up 1 (x v)) Z} fun v => up 1 (x v) where
  rk := by
    let L : EV 4 →ₗ[ℝ] EV 5 := { toFun := fun z => up (φ ⬝ᵥ z) z, map_add' := fun a b => by rw [dotProduct_add, up_add], map_smul' := fun t a => by rw [dotProduct_smul, smul_eq_mul, up_smul]; rfl }
    have Li : Function.Injective L := fun a b h => by
      funext i
      have := congrFun (show up (φ ⬝ᵥ a) a = up (φ ⬝ᵥ b) b from h) i.succ
      simpa [up] using this
    have r : Set.range (fun v => up 1 (x v)) = L '' Set.range x := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun v => by show up 1 (x v) = up (φ ⬝ᵥ x v) (x v); rw [h1])
    have sp : Submodule.span ℝ (Set.range x) = ⊤ := by
      by_contra q
      obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
      obtain ⟨r, hr⟩ := form_dot f
      have rz : ∀ v, r ⬝ᵥ x v = 0 := fun v => by rw [← hr]; exact hf (Submodule.subset_span ⟨v, rfl⟩)
      obtain ⟨A⟩ : Nonempty Ψ := pol_neF (by norm_num) P
      obtain ⟨k, hk⟩ := P.kf A r fun u _ => rz u
      obtain ⟨u, hu⟩ := P.nz A
      have := rz u
      rw [hk, smul_dotProduct, smul_eq_mul] at this
      have k0 := (mul_eq_zero.1 this).resolve_right hu.ne'
      exact f0 (LinearMap.ext fun z => by rw [hr, hk, k0, zero_smul, zero_dotProduct]; rfl)
    rw [r, Submodule.span_image, sp, Submodule.map_top, LinearMap.finrank_range_of_inj Li]; simp
  pt := (fc_up h1 _).2 (by
    obtain ⟨r, hr⟩ := P.pos; exact ⟨r, fun v h => h.elim, fun v _ => hr v⟩)
  vt := fun v => (fc_up h1 _).2 ((fc_iff P tb _).2 ⟨{A | T A v}, by
    ext w; constructor
    · rintro rfl A hA; exact hA
    · intro h
      obtain ⟨c, hc⟩ := P.kv v (x w) fun A hA => (tb A w).2 (h A ((tb A v).1 hA))
      exact P.iv v w c hc⟩)
  ls := fun Z => Iff.rfl

/-- a maximal proper face is the zero set of a facet form -/
theorem ft_face (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) (h1 : ∀ v, φ ⬝ᵥ x v = 1) {L : Set (Set V)} (hL : ∀ Z, Z ∈ L ↔ Fc (fun v => up 1 (x v)) Z) (F : Ft L) : ∃ A, F.1 = {v | T A v} := by
  obtain ⟨Z, hZ, nu, mx⟩ := F
  obtain ⟨s, hs⟩ := (fc_iff P tb Z).1 ((fc_up h1 Z).1 ((hL Z).1 hZ))
  have : ∃ A, A ∈ s := by
    by_contra q; push Not at q
    exact nu (by rw [hs]; exact Set.eq_univ_of_forall fun v A hA => absurd hA (q A))
  obtain ⟨A, hA⟩ := this
  refine ⟨A, (mx {v | T A v} ((hL _).2 ((fc_up h1 _).2 ((fc_iff P tb _).2 ⟨{A}, by ext v; simp⟩))) (fun q => ?_) (by rw [hs]; exact fun v hv => hv A hA)).symm⟩
  obtain ⟨v, hv⟩ := P.nz A
  have : v ∈ {v | T A v} := by rw [q]; trivial
  exact hv.ne' ((tb A v).2 this)

end body

section null

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]

variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

/-- the face lists of the bodies -/
def lst (p : S → ∀ j, U j → EV 4) (y0 : S) (j : J) : Set (Set (U j)) := {Z | Fc (fun u => up 1 (p y0 j u)) Z}

theorem fac_all (C : Cfg p m Z φ a c) (y0 y : S) (j : J) : Fac3 (lst p y0 j) fun u => up 1 (p y j u) := by
  have e : lst p y0 j = {Z | Fc (fun u => up 1 (p y j u)) Z} := by
    ext s
    show Fc _ _ ↔ Fc _ _
    rw [fc_up (C.one y0 j), fc_up (C.one y j), fc_iff ((C.fam j).pol y0) ((C.fam j).tab y0), fc_iff ((C.fam j).pol y) ((C.fam j).tab y)]
  rw [e]; exact fac_body ((C.fam j).pol y) ((C.fam j).tab y) (C.one y j)

theorem posM (C : Cfg p m Z φ a c) (y : S) : PosM (fun j u => up 1 (p y j u)) fun j => lf φ a j y where
  z j v := by unfold lf; rw [smul_dotProduct, up_dot, neg_dotProduct, C.one]; simp
  p i j ij v := by
    unfold lf; rw [smul_dotProduct, up_dot, neg_dotProduct, smul_eq_mul]
    exact mul_pos (C.a0 y i) (by linarith [C.lt y i j ij v])

/-- a corner in each body, the forms, the class of the continuous functions: "only if" for the bodies of a configuration -/
theorem ext_null [Nonempty S] (J2 : 2 ≤ Fintype.card J) (j0 : J) (C : Cfg p m Z φ a c) (y0 : S) (X : ExtM (Cn S) (lf φ a) fun y j u => up 1 (p y j u)) : NullFrMN j0 (lst p y0) fun y j u => up 1 (p y j u) := by
  classical
  obtain ⟨W, Ψ, _, _, x, M, T, e, f, F, q1, q2, q3, q4, q5⟩ := X
  replace q1 : ∀ y j u, x y (e j u) = up 1 (p y j u) := q1
  have hF : FunCls (Cn S) := PT4.Jl.cont_cls _
  let σ : S → EV 5 := fun y => ∑ A, M y A
  have σc : ∀ i, Continuous fun y => σ y i := fun i => by
    show Continuous fun y => (∑ A, M y A) i
    simp only [Finset.sum_apply]; exact continuous_finsetSum _ fun A _ => F.lr A i
  have σx : ∀ y w, 0 < σ y ⬝ᵥ x y w := fun y w => by
    show 0 < (∑ A, M y A) ⬝ᵥ x y w
    rw [sum_dotProduct]
    obtain ⟨A, hA⟩ := (PT4.Dm.Pol.dc (F.pol y)).zx w
    exact Finset.sum_pos' (fun A _ => (F.pol y).nn A w) ⟨A, Finset.mem_univ _, lt_of_le_of_ne ((F.pol y).nn A w) (Ne.symm hA)⟩
  -- the point (1, 0) is an inner point
  have σ0 : ∀ y, 0 < σ y 0 := fun y => by
    have h1 : ∀ j, 0 < σ y ⬝ᵥ up 1 (c j y) := fun j => by
      obtain ⟨b, b0, hb⟩ := C.inC y j
      have s1 : ∑ u, b u = 1 := by
        have := C.oc y j
        rw [hb, sum_dot] at this
        rw [← this]; exact Finset.sum_congr rfl fun u _ => by rw [C.one, mul_one]
      have k : up 1 (c j y) = ∑ u, b u • up 1 (p y j u) := by
        funext i; refine Fin.cases ?_ (fun i => ?_) i
        · simp [up, Finset.sum_apply, s1]
        · simp [up, Finset.sum_apply, hb]
      have pos : ∃ u ∈ Finset.univ, 0 < b u := by
        by_contra q; push Not at q
        have := Finset.sum_nonpos q; linarith
      obtain ⟨u, -, hu⟩ := pos
      have g0 : ∀ u, 0 < σ y ⬝ᵥ up 1 (p y j u) := fun u => by rw [← q1]; exact σx y _
      rw [k, dotProduct_sum]
      exact Finset.sum_pos' (fun u _ => by rw [dotProduct_smul]; exact mul_nonneg (b0 u) (g0 u).le) ⟨u, Finset.mem_univ _, by rw [dotProduct_smul]; exact mul_pos hu (g0 u)⟩
    have h2 : σ y ⬝ᵥ ∑ j, up 1 (c j y) = Fintype.card J * σ y 0 := by
      have : ∑ j, up 1 (c j y) = up (Fintype.card J : ℝ) (0 : EV 4) := by
        funext i; refine Fin.cases ?_ (fun i => ?_) i
        · simp [up, Finset.sum_apply]
        · have := congrFun (C.bal y) i
          rw [Finset.sum_apply] at this
          simpa [up, Finset.sum_apply] using this
      rw [this]
      conv_lhs => rw [← up_eta (σ y)]
      rw [up_dot, dotProduct_zero, add_zero, mul_comm]
    rw [dotProduct_sum] at h2
    have h3 : 0 < ∑ j, σ y ⬝ᵥ up 1 (c j y) := Finset.sum_pos (fun j _ => h1 j) ⟨j0, Finset.mem_univ _⟩
    rw [h2] at h3
    exact pos_of_mul_pos_right h3 (Nat.cast_nonneg _)
  -- the chart
  let R : S → Matrix (Fin 5) (Fin 5) ℝ := fun y => of (vecCons (σ y) fun i => Pi.single i.succ 1)
  have Rz : ∀ y z, R y *ᵥ z = up (σ y ⬝ᵥ z) (Fin.tail z) := fun y z => by
    funext i; refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · show (Pi.single i.succ (1 : ℝ) : EV 5) ⬝ᵥ z = z i.succ
      rw [single_dotProduct, one_mul]
  have Rd : ∀ y, IsUnit (R y).det := fun y => by
    rw [isUnit_iff_ne_zero]
    intro q
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 q
    rw [Rz] at hz
    have t : Fin.tail z = 0 := funext fun i => by have := congrFun hz i.succ; simpa [up] using this
    have h0 : σ y ⬝ᵥ z = 0 := by have := congrFun hz 0; simpa [up] using this
    rw [← up_eta z, t] at h0
    conv_lhs at h0 => rw [← up_eta (σ y)]
    rw [up_dot, dotProduct_zero, add_zero] at h0
    refine z0 ?_
    rw [← up_eta z, t, (mul_eq_zero.1 h0).resolve_left (σ0 y).ne']
    funext i; refine Fin.cases rfl (fun i => rfl) i
  let Q : S → W → Fin 4 → ℝ := fun y w => (σ y ⬝ᵥ x y w)⁻¹ • Fin.tail (x y w)
  have veQ : ∀ y w, ve (Q y w) = (σ y ⬝ᵥ x y w)⁻¹ • R y *ᵥ x y w := fun y w => by
    rw [Rz]
    have : ∀ v : Fin 4 → ℝ, ve v = up 1 v := fun v => by funext i; fin_cases i <;> rfl
    rw [this, up_smul, inv_mul_cancel₀ (σx y w).ne']
  have back : ∀ y w, x y w = (σ y ⬝ᵥ x y w) • (R y)⁻¹ *ᵥ ve (Q y w) := fun y w => by
    rw [veQ, mulVec_smul, smul_smul, mul_inv_cancel₀ (σx y w).ne', one_smul, mulVec_mulVec, nonsing_inv_mul _ (Rd y), one_mulVec]
  have cht : ∀ y, PT4.Du.Cht (x y) (Q y) := fun y => by
    refine ⟨PT4.Jk.J5.trans (Matrix.toLin'OfInv (mul_nonsing_inv (R y) (Rd y)) (nonsing_inv_mul (R y) (Rd y))), fun w => (σ y ⬝ᵥ x y w)⁻¹, fun w => ⟨inv_pos.2 (σx y w), ?_⟩⟩
    rw [LinearEquiv.trans_apply, PT4.Jk.j5_ve]
    show (R y)⁻¹ *ᵥ ve (Q y w) = _
    conv_rhs => rw [back y w]
    rw [smul_smul]
    show _ = ((σ y ⬝ᵥ x y w)⁻¹ * (σ y ⬝ᵥ x y w)) • _
    rw [inv_mul_cancel₀ (σx y w).ne', one_smul]
  have face : ∀ y s, PU6.IsFace (Q y) s ↔ Fc (x y) s := fun y s => by
    rw [PT4.Du.Cht.face (cht y)]
    constructor
    · rintro ⟨z, z0, rfl⟩; exact ⟨z, fun v hv => hv, fun v hv => lt_of_le_of_ne (z0 v) (Ne.symm hv)⟩
    · rintro ⟨z, z0, z1⟩
      refine ⟨z, fun v => ?_, ?_⟩
      · by_cases h : v ∈ s
        · exact (z0 v h).ge
        · exact (z1 v h).le
      · ext v; exact ⟨z0 v, fun h => by by_contra k; exact (z1 v k).ne' h⟩
  -- the forms in the chart
  let l' : J → S → EV 5 := fun j y => up (lf φ a j y 0 / σ y 0) (Fin.tail (lf φ a j y) - (lf φ a j y 0 / σ y 0) • Fin.tail (σ y))
  have l'v : ∀ y j z, l' j y ⬝ᵥ R y *ᵥ z = lf φ a j y ⬝ᵥ z := fun y j z => by
    rw [Rz, up_dot, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have e1 : σ y ⬝ᵥ z = σ y 0 * z 0 + Fin.tail (σ y) ⬝ᵥ Fin.tail z := by
      conv_lhs => rw [← up_eta (σ y), ← up_eta z]
      rw [up_dot]
    have e2 : lf φ a j y ⬝ᵥ z = lf φ a j y 0 * z 0 + Fin.tail (lf φ a j y) ⬝ᵥ Fin.tail z := by
      conv_lhs => rw [← up_eta (lf φ a j y), ← up_eta z]
      rw [up_dot]
    rw [e1, e2]
    have := (σ0 y).ne'
    field_simp; ring
  have lc : ∀ j i, Continuous fun y => lf φ a j y i := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show Continuous fun y => a j y * 1
      exact (C.ac j).mul continuous_const
    · show Continuous fun y => a j y * -(φ j y i)
      exact (C.ac j).mul (C.fc j i).neg
  have l'c : ∀ j i, Continuous fun y => l' j y i := fun j i => by
    have d : Continuous fun y => lf φ a j y 0 / σ y 0 := (lc j 0).div (σc 0) fun y => (σ0 y).ne'
    refine Fin.cases ?_ (fun i => ?_) i
    · exact d
    · exact (lc j i.succ).sub (d.mul (σc i.succ))
  have Qc : ∀ w i, Continuous fun y => ve (Q y w) i := fun w i => by
    have s : Continuous fun y => (σ y ⬝ᵥ x y w)⁻¹ := (CV.dot hF (fun i => σc i) (F.xr w)).inv₀ fun y => (σx y w).ne'
    have r : ∀ i, Continuous fun y => (R y *ᵥ x y w) i := fun i => by
      simp only [Rz]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact CV.dot hF (fun i => σc i) (F.xr w)
      · exact F.xr w i.succ
    simp only [veQ]
    exact s.mul (r i)
  have PM : ∀ y, PosM (fun j u => ve (Q y (e j u))) fun j => l' j y := fun y => by
    have P0 := posM C y
    refine ⟨fun j u => ?_, fun i j ij u => ?_⟩
    · rw [veQ, dotProduct_smul, l'v, q1, P0.z, smul_zero]
    · rw [veQ, dotProduct_smul, l'v, q1]
      exact mul_pos (inv_pos.2 (by rw [← q1]; exact σx y _)) (P0.p i j ij u)
  have K : ∀ y j, Fac3 (lst p y0 j) fun u => ve (Q y (e j u)) := fun y j => by
    refine PT4.JrT.fac_lin (P := (R y)⁻¹) (R := R y) (mul_nonsing_inv _ (Rd y)) (k := fun u => σ y ⬝ᵥ x y (e j u)) (fun u => σx y _) ?_
    have : (fun u => (σ y ⬝ᵥ x y (e j u)) • (R y)⁻¹ *ᵥ ve (Q y (e j u))) = fun u => up 1 (p y j u) := funext fun u => by rw [← back, q1]
    rw [this]; exact fac_all C y0 y j
  obtain ⟨ca, cb, cc, cd, B, B', Co⟩ := PT4.JqBd.cor_ex J2 (fun j => fac_all C y0 y0 j) (posM C y0)
  have cl : ∀ {f : S → ℝ}, Continuous f → f ∈ PT4.Jk.bc {f : unitInterval × S → ℝ | Continuous f} := fun h => by rw [PT4.Jk.bc_ct]; exact h
  obtain ⟨A, A1, A2⟩ := PT4.Jk.joint_null (S := S) (G := {f : unitInterval × S → ℝ | Continuous f}) (PT4.JqE.ct_kcls S) (Q := Q) (fun w i => cl (Qc w i)) (fun y => PT4.Du.Dc.poly (PT4.Dm.Pol.dc (F.pol y)) (cht y))
    (fun y y' s => by
      rw [show (Equiv.refl W) '' s = s by simp, face, face, fc_iff (F.pol y) (F.tab y), fc_iff (F.pol y') (F.tab y')])
    (e := e) q4 (fun i j ij v v' h => q5 i j ij (e i v) ((q3 i _).2 ⟨v, rfl⟩) ((q3 j _).2 ⟨v', h⟩))
    (fun y j => (face y _).2 ((fc_iff (F.pol y) (F.tab y) _).2 ⟨{f j}, by
      ext w; simp only [Set.mem_range, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq, q3]
      exact ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩⟩)) K J2 j0 (l := l') (fun j i => cl (l'c j i)) PM Co
  have N : NFrM j0 {f : S → ℝ | Continuous f} {f : unitInterval × S → ℝ | Continuous f} (lst p y0) fun y j u => ve (Q y (e j u)) := ⟨l', ca, cb, cc, cd, B, B', A, l'c, PM, Co, A1, A2⟩
  refine nfrM_lin hF (fun y => (R y)⁻¹) R (fun i k => ?_) (fun y => mul_nonsing_inv _ (Rd y)) (fun y j u => σ y ⬝ᵥ x y (e j u)) (fun y j u => σx y _) (fun y j u => by rw [← back, q1]) N
  show Continuous fun y => R y i k
  refine Fin.cases ?_ (fun i => ?_) i
  · exact σc k
  · exact continuous_const

end null

/-! ### The forms of the marked facets can be scaled -/
theorem ext_forms {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} {l l' : J → S → EV 5} (gc : ∀ j v, CV (Cn S) fun y => g y j v) (lc : ∀ j, CV (Cn S) (l j))
    (K : ∀ y j, Fac3 (L j) (g y j)) (ne : ∀ j, Nonempty (V j)) (P : ∀ y, PosM (g y) fun j => l j y) (X : ExtM (Cn S) l' g) : ExtM (Cn S) l g := by
  classical
  have P' : ∀ y, PosM (g y) fun j => l' j y := fun y => X.pos y
  have hF : FunCls (Cn S) := PT4.Jl.cont_cls _
  obtain ⟨W, Ψ, _, _, x, M, T, e, f, F, q1, q2, q3, q4, q5⟩ := X
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => by
    have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
    exact exists_ne j
  choose o ho using oth
  let w : ∀ j, V (o j) := fun j => Classical.choice (ne _)
  let r : J → S → ℝ := fun j y => (l j y ⬝ᵥ g y (o j) (w j)) / (l' j y ⬝ᵥ g y (o j) (w j))
  have l'c : ∀ j, CV (Cn S) (l' j) := fun j i => by have := F.lr (f j) i; simpa only [q2] using this
  have r0 : ∀ j y, 0 < r j y := fun j y => div_pos ((P y).p j _ (ho j).symm _) ((P' y).p j _ (ho j).symm _)
  have rc : ∀ j, Continuous (r j) := fun j => (CV.dot hF (lc j) (gc _ _)).div (CV.dot hF (l'c j) (gc _ _)) fun y => ((P' y).p j _ (ho j).symm _).ne'
  have lr : ∀ j y, l j y = r j y • l' j y := fun j y => by
    obtain ⟨k, hk⟩ := PT4.Jk.dot_mult (K y j) (g' := g y (o j)) (l1 := l' (o j) y) (l2 := l' j y) ⟨(P' y).p _ _ (ho j), (P' y).z j, (P' y).z _, (P' y).p _ _ (ho j).symm⟩ (w j) (n := l j y) ((P y).z j)
    have k1 : k = r j y := by
      show k = _ / _
      rw [hk, mul_div_cancel_right₀ _ ((P' y).p j _ (ho j).symm _).ne']
    refine dotProduct_eq _ _ fun z => ?_
    rw [hk, k1, smul_dotProduct, smul_eq_mul]
  have fi : ∀ {i j}, f i = f j → i = j := fun {i j} h => by
    by_contra q
    obtain ⟨v⟩ := ne i
    exact q5 i j q (e i v) ((q3 i _).2 ⟨v, rfl⟩) (h ▸ (q3 i _).2 ⟨v, rfl⟩)
  let R : Ψ → S → ℝ := fun A y => if h : ∃ j, f j = A then r h.choose y else 1
  have Rf : ∀ j y, R (f j) y = r j y := fun j y => by
    have h : ∃ i, f i = f j := ⟨j, rfl⟩
    show (if h : ∃ i, f i = f j then r h.choose y else 1) = _
    rw [dif_pos h, fi h.choose_spec]
  have R0 : ∀ A y, 0 < R A y := fun A y => by
    show 0 < if h : ∃ j, f j = A then r h.choose y else 1
    split_ifs; exacts [r0 _ _, one_pos]
  have Rc : ∀ A, Continuous (R A) := fun A => by
    by_cases h : ∃ j, f j = A
    · obtain ⟨j, rfl⟩ := h
      exact (rc j).congr fun y => (Rf j y).symm
    · exact continuous_const.congr fun y => (dif_neg h).symm
  refine ⟨W, Ψ, inferInstance, inferInstance, x, fun y A => R A y • M y A, T, e, f, ⟨fun y => ?_, fun y A v => ?_, F.xr, fun A i => (Rc A).mul (F.lr A i)⟩, q1, fun y j => by show R (f j) y • M y (f j) = l j y; rw [Rf, q2, lr], q3, q4, q5⟩
  · have := pol_scale (F.pol y) (k := fun _ => 1) (a := fun A => R A y) (fun _ => one_pos) fun A => R0 A y
    simpa only [one_smul] using this
  · rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, F.tab]
    exact ⟨fun h => h.resolve_left (R0 A y).ne', Or.inr⟩

/-- TRIANGLES ARE ENOUGH, the reduction for one family.
SOURCE. it is enough to prove (*) for systems in which all 2-faces of all facets are triangles. (*) says: a family of systems F over a compact S with a joint frame map that is
homotopic to one constant has an extension. The proof in the paper gives for each family F a family of systems K over the same S with triangles as 2-faces, with a null-homotopic joint frame map, such that an extension for K gives
one for F. This is the statement of `tri`; `tri_enough` is the sentence of the step.
HAND PROOF. (1) The bodies: the lemma `start_of triStep growOf` puts a vertex beyond each 2-face with more than three vertices, scales the new body by 1 + eta, and gives a slab with the growth condition from F_j to K_j. The bodies K_j are in the
hyperplanes of the F_j, near the F_j, so they are again a system (`Cfg`), and their 2-faces are triangles. (2) The transfer: the slabs and the step lemma (Step st:change) give an extension for F from an extension for K whose marked facets have the
forms ell_j. The forms of the marked facets of any extension of K are positive multiples of the ell_j with continuous factors, so they can be scaled (`ext_forms`). (3) The joint frame map of K. The family K has an extension: the path from the start lemma
gives small copies at constant places, a fan, homogeneous homeomorphisms and a straight family, and the theorem `weld` gives the extension. An extension gives a null-homotopic joint frame map (`ext_null`): with sigma = the sum of
all facet forms, scale the vertices to sigma = 1 and use the last four coordinates as a chart (the point (1, 0) is an inner point, so this is a chart); this is a continuous family of 4-polytopes with one face lattice, and the theorem `joint_null` applies;
a linear change of coordinates that is continuous in y and positive factors do not change the condition (`nfrM_lin`).
NOTE ON (3). The paper compares the corners of F_j and K_j for small epsilon. Here (3) uses the theorem (*) for K. In Lean this is a complete proof of the statement, because (*) is proved without this step for general families; but a reader who wants the reduction as a step on the way to
(*) must take the printed argument for (3), which is not formalized here.
FIDELITY. S is compact, Hausdorff and not empty. `Fac3 (L j) (g y j)`: g_j(y) lists the vertex vectors of a cone over a 3-polytope with the constant face list L_j in a hyperplane of R^5. `NullFrMN j0 L g`: the joint frame map with forms ell_j as in (eq:sys), measured in the basis of the facet j0, is
homotopic to one constant in the space W_m. `Ft (L j)`: the maximal proper faces, that is, the 2-faces. `ExtM (Cn S) l g`: a continuous family of 4-polytopes with one lattice and the pairwise disjoint facets g_j in the hyperplanes l_j = 0. The number of facets is m >= 2, as in the paper. -/
theorem tri {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gc : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j (A : Ft (L' j)), A.1.ncard = 3) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g) := by
  classical
  obtain ⟨y1⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨y1⟩
  obtain ⟨U, Φ, _, _, p, m, Z, φ, a, c, P, y0, l, C, N4, back⟩ := start_of PT4.JqT.triStep PT4.JqT.growOf S J j0 V L g J2 gc fac N
  have X : ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v) := by
    obtain ⟨r0, r00, h0⟩ := smallExt_all _ J U Φ p m Z φ a c P y0 J2 C N4
    obtain ⟨r1, r10, h1⟩ := move _ J U Φ p m Z φ a c P y0 C N4
    set r := min (r0 / 2) r1 with hr
    have rp : 0 < r := lt_min (half_pos r00) r10
    obtain ⟨τ, Ψ, G, t0, t1, iso, lin, g1, g2⟩ := h1 r rp (min_le_right _ _)
    have rr : (1 + τ) * r ≤ r0 := by have : r ≤ r0 / 2 := min_le_left _ _
                                     nlinarith
    obtain ⟨⟨m', C'⟩, X⟩ := h0 ((1 + τ) * r) (by positivity) rr
    have fan := fanOf _ J U Φ _ _ _ _ _ _ J2 C' (stack _ J _ _ _ X)
    have str := push _ J U Φ _ _ Z Ψ G fan (fun y j => C'.inj y j) (fun y j v => C'.nec y j v) iso lin fun y j => C'.inC y j
    refine PT4.JqE.weld _ J U Φ p m Z φ a c τ J2 C t0 ?_
    have e1 : (fun (y : S) j v => G y j *ᵥ sm p c P y0 ((1 + τ) * r) y j v) = hc p c (1 + τ) := by
      funext y j v
      rw [sm_hc N4]; unfold hc
      rw [mulVec_add, mulVec_smul, mulVec_sub, g1, g2]
    have e2 : (fun j (y : S) => G y j *ᵥ c j y0) = c := by funext j y; exact g1 y j
    rw [e1, e2] at str
    exact str
  have kc : ∀ j u, CV (Cn S) fun y => up 1 (p y j u) := fun j u i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_const
    · exact (C.fam j).xr u i
  refine ⟨U, inferInstance, lst p y1, fun y j u => up 1 (p y j u), kc, fac_all C y1, fun j A => ?_, ext_null J2 j0 C y1 X, fun ⟨l', X'⟩ => ⟨l, back (ext_forms J2 kc (fun j i => ?_) (fac_all C y1) (fun j => ?_) (posM C) X')⟩⟩
  · obtain ⟨B, hB⟩ := ft_face ((C.fam j).pol y1) ((C.fam j).tab y1) (C.one y1 j) (L := lst p y1 j) (fun Z => Iff.rfl) A
    rw [hB, C.tri]
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact (C.ac j).mul continuous_const
    · exact (C.ac j).mul (C.fc j i).neg
  · obtain ⟨b, b0, hb⟩ := C.inC y1 j
    by_contra q
    rw [not_nonempty_iff] at q
    have := C.oc y1 j
    rw [hb] at this; simp at this

/-- (∗) for the systems with triangles gives (∗) for all systems: the sentence of Step `st:tri`. See `tri`. The proof applies `tri` once and uses the hypothesis for the family K. -/
theorem tri_enough
    (H : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → (∀ j (A : Ft (L j)), A.1.ncard = 3) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g) :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g := by
  intro S _ _ _ _ J _ j0 V _ L g J2 gc fac N
  obtain ⟨U, _, L', k, kc, kf, kt, kn, back⟩ := tri j0 J2 gc fac N
  exact back (H S J j0 U L' k J2 kc kf kt kn)

end PL.M6.Tri
