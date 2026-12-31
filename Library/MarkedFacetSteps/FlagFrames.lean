/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.JointChoices
public import Library.TwoFacetsJoint.AnyChoice
public import Library.TwoFacetsJoint.FacetNull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
flags. Two flags are joined by a chain of flags in which neighbours differ in one member. For flags that differ only at the place i the new vector b_{tau'_i} is a combination of the b_{tau_k}, k <= i + 1, with a negative coefficient at b_{tau_i}: modulo the span of tau_{i-1} the face tau_{i+1} is a cone of dimension two whose two extreme rays are given by tau_i and tau'_i, and b_{tau_{i+1}} is in its interior. These matrices form a convex set of invertible matrices, so the quotient is joined to a constant diagonal matrix along a segment. The product of the homotopies along the chain is a homotopy for phi and psi.

two_facets. (1) Coordinates. Let m be the sum of the two forms; it is positive on all vertices, because each form is a facet form up to a positive factor, and the facets are disjoint. Take a complete flag of the lattice; the sums of the vertices of its members are a basis of R^5 that is continuous in y. Its dual basis, with the first form replaced by m, gives linear coordinates that are continuous in y, and X_y becomes a family of 4-polytopes in R^4 with one lattice. the vector that is common to the two frames is removed along a path of edges from F_1 to F_j. (3) Go back with the coordinates: the matrix M does not change. (4) Other forms and corners:

disjoint_facets. (1) Coordinates as in the proof of `two_facets`, with m the sum of all forms l_j; it is positive on X_y, because each l_j is a facet form up to a positive factor and each vertex is outside at least one of the facets. the points c_j are moved, one after the other, along edges of X_y to the corners of one fixed flag, seen from the inner point p; no two of them have the same direction from p on the way, since they are in the interiors of different faces or on different parts of an edge path; the frames are moved with them by st:flags. (3) Go back with the coordinates, with transported forms: the joint frame map does not change (last claim of st:choices). (4) For other choices use st:choices.

Definitions. `Fam`: a family of 4-polytopes (cones in R^5) with one face lattice: there is a form that is positive on all vertices, each vertex is a face, the vertices span R^5, and the faces do not depend on y. `Fct`: a facet with the vertex names e v. `Flg`: a complete flag: ∅ = f 0 < f 1 < ... < f 5 = all vertices. In the paper: tau_i = f (i+1).

=== STATEMENTS
* flg_ex : There is a complete flag
* coords : Coordinates of E that are in the class: a form that is positive on the polytope becomes the first coordinate, and the family becomes a family of 4-polytopes in R^4
* poly_of : In the coordinates the polytopes are polytopes in R^4
* fc_face : The faces of a facet are the faces of the polytope that are contained in it
* fct_fac : a facet is the cone over a 3-polytope, with the face list L
* form_sign : a form that is 0 on a facet and positive on another facet is a facet form: it is positive at each vertex outside the facet
* flags : STEP st:flags. "For complete flags phi = (tau_0 < tau_1 < tau_2 < tau_3 < tau_4 = P) and psi of the lattice let B_phi = (b_{tau_0}, ..., b_{tau_4}). Then B_phi^{-1} B_psi : Note: `flw x f` is the list (b_{tau_0}, ..., b_{tau_4}) with tau_i = f (i+1), `colM` the matrix with these columns; f 0 is the empty face. The conclusion says: B_phi is invertible, and there is a continuous homotopy H through invertible 5 x 5 matrices from the constant K to B_phi^{-1} B_psi. S is any topological space (the paper: homeomorphic to a closed semialgebraic set), so this is more general.
* to_Q : The family in the coordinates, and its facets
* in_span : Three independent vectors of the 3-space l1 = l2 = 0 span it
* two_facets : STEP st:necframe. "Let F_1 and F_j be disjoint facets of X_y. Their frame map M = M_{1j} : beta_1 and beta_j are the lists of the last three vectors of M_1 and M_j, projected to the 3-space V_1 ∩ V_j along the line of c_j - c_1, and M = beta_1^{-1} beta_j. Note: x is the family, e and e' name the vertices of the disjoint facets, L and L' are their face lists (the faces of X_y in them). `Pos2`: l1 is 0 on F_j and positive on F_1, l2 is 0 on F_1 and positive on F_j; so l1 is the form of F_j and l2 the form of F_1, they are any continuous forms with these signs, and the sum l1 + l2 is l1 on F_1 and l2 on F_j. The two frames are b - a, c - a, d - a for the vertices scaled by this sum. They lie in V_1 ∩ V_j = {l1 = l2 = 0} already (first claim), so the projection of the paper does not change them. Second claim: there is exactly one M with beta_j = beta_1 M, it is continuous and invertible, and it is joined to a constant by a continuous homotopy through invertible matrices (`NullG`). The corners are arbitrary. S is any topological space; no triangulation, no lifting of homotopies and no cited theorem is used (the paper uses BCR 9.2.1 and Hatcher 4.48, 1.33).
* disjoint_facets : STEP st:necpoints. "Let F_1, ..., F_m be pairwise disjoint facets of X_y. Note: x is the family, e j names the vertices of F_j, L j is the face list of F_j (the faces of X_y in it), m = card J >= 2, j0 is the reference facet (any facet; the paper: 1). The l_j are continuous forms with (eq:sys): 0 on F_j, positive on the others. First claim: for the choice of the definition (sigma = the sum of the l_j, c_j the means, p their mean) and any corners there is a joint frame map A, and it is homotopic to one constant in W_m by a continuous homotopy (`NullW`). Second claim: the same for each other admitted choice of st:choices. S is any topological space. The proof of the paper (Alexander's trick on a barycentric subdivision) is not the proof here; the statement is the same.
-/

/-! # Marked facet steps: flag frames

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace PL.M5

open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Jk (HCls KCls bc VF)

open PT4.Jo (M5 Ok colM bs flw Chn)

section base

variable {S U : Type} [Fintype U]

/-- a family of 4-polytopes (cones in R^5) with one face lattice: there is a form that is positive on all vertices, each vertex is a face, the vertices span R^5, and the faces do not depend on y -/
structure Fam (F : Set (S → ℝ)) (x : S → U → EV 5) : Prop where
  cF : ∀ u i, (fun y => x y u i) ∈ F
  pt : ∀ y, Vf (x y) ∅
  vt : ∀ y u, Vf (x y) {u}
  sp : ∀ y, rk (x y) Set.univ = 5
  one : ∀ y y' Z, Vf (x y) Z → Vf (x y') Z

/-- a facet with the vertex names e v -/
structure Fct {V : Type} (x : U → EV 5) (e : V → U) : Prop where
  face : Vf x (Set.range e)
  rk4 : rk x (Set.range e) = 4

/-- a complete flag: ∅ = f 0 < f 1 < ... < f 5 = all vertices. In the paper: tau_i = f (i+1) -/
structure Flg (x : U → EV 5) (f : ℕ → Set U) : Prop where
  st : ∀ i < 5, Vf x (f i) ∧ f i ⊂ f (i + 1)
  tp : ∀ i, 5 ≤ i → f i = Set.univ

theorem vf_tr {g h : U → EV 5} {T : EV 5 ≃ₗ[ℝ] EV 5} {k : U → ℝ} (e : ∀ v, 0 < k v ∧ T (h v) = k v • g v) (Z : Set U) : Vf g Z ↔ Vf h Z := by
  rw [fc_vf, fc_vf]
  refine ⟨fun h1 => PT4.JqE.fc_tr (T := T.symm) (k := fun v => (k v)⁻¹) (fun v => ⟨inv_pos.2 (e v).1, ?_⟩) h1, PT4.JqE.fc_tr e⟩
  rw [LinearEquiv.symm_apply_eq, map_smul, (e v).2, smul_smul, inv_mul_cancel₀ (e v).1.ne', one_smul]

theorem rk_tr {g h : U → EV 5} {T : EV 5 ≃ₗ[ℝ] EV 5} {k : U → ℝ} (e : ∀ v, 0 < k v ∧ T (h v) = k v • g v) (Z : Set U) : rk g Z = rk h Z := by
  have : Submodule.span ℝ (g '' Z) = (Submodule.span ℝ (h '' Z)).map T.toLinearMap := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨(k v)⁻¹ • h v, Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩), ?_⟩
      show T ((k v)⁻¹ • h v) = g v
      rw [map_smul, (e v).2, smul_smul, inv_mul_cancel₀ (e v).1.ne', one_smul]
    · rintro _ ⟨v, hv, rfl⟩
      show T (h v) ∈ Submodule.span ℝ (g '' Z)
      rw [(e v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  unfold rk; rw [this]; exact LinearEquiv.finrank_map_eq T _

theorem Fam.tr {F F' : Set (S → ℝ)} {x g : S → U → EV 5} (X : Fam F x) {T : S → EV 5 ≃ₗ[ℝ] EV 5} {k : S → U → ℝ} (e : ∀ y v, 0 < k y v ∧ T y (x y v) = k y v • g y v) (gF : ∀ u i, (fun y => g y u i) ∈ F') : Fam F' g :=
  ⟨gF, fun y => (vf_tr (e y) _).2 (X.pt y), fun y u => (vf_tr (e y) _).2 (X.vt y u), fun y => (rk_tr (e y) _).trans (X.sp y), fun y y' Z h => (vf_tr (e y') Z).2 (X.one y y' Z ((vf_tr (e y) Z).1 h))⟩

theorem nr_scale {x : U → EV 5} {l : EV 5} (h : ∀ u, 0 < l ⬝ᵥ x u) (u : U) : 0 < l ⬝ᵥ x u ∧ LinearEquiv.refl ℝ (EV 5) (x u) = (l ⬝ᵥ x u) • nr l x u :=
  ⟨h u, by unfold nr; rw [smul_smul, mul_inv_cancel₀ (h u).ne', one_smul]; rfl⟩

/-- there is a complete flag -/
theorem flg_ex {x : U → EV 5} (h5 : rk x Set.univ = 5) (h0 : Vf x ∅) : ∃ f, Flg x f := by
  have z : rk x ∅ = 0 := by unfold rk; rw [Set.image_empty, Submodule.span_empty, finrank_bot]
  have go : ∀ K, Vf x K → 0 < rk x K → ∃ H, Vf x H ∧ H ⊂ K ∧ rk x H + 1 = rk x K := fun K hK p => by
    have : ∅ ⊂ K := (Set.empty_ssubset).2 (by rw [Set.nonempty_iff_ne_empty]; rintro rfl; omega)
    obtain ⟨H, -, h⟩ := PT4.Mk.coatom hK _ ∅ rfl h0 this
    exact ⟨H, h⟩
  obtain ⟨H4, a4, b4, c4⟩ := go _ (vf_univ x) (by omega)
  obtain ⟨H3, a3, b3, c3⟩ := go _ a4 (by omega)
  obtain ⟨H2, a2, b2, c2⟩ := go _ a3 (by omega)
  obtain ⟨H1, a1, b1, c1⟩ := go _ a2 (by omega)
  obtain ⟨H0, a0, b0, c0⟩ := go _ a1 (by omega)
  refine ⟨fun i => match i with | 0 => H0 | 1 => H1 | 2 => H2 | 3 => H3 | 4 => H4 | _ => Set.univ, fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    exacts [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩]
  · match i, hi with
    | i + 5, _ => rfl

theorem inv_G {n : ℕ} {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {W : X → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, (fun x => W x i j) ∈ F) (h0 : ∀ x, (W x).det ≠ 0) (i j : Fin n) : (fun x => (W x)⁻¹ i j) ∈ F := by
  refine mem_congr (hF.mul _ (hF.inv _ (cls_det hF h) h0) _ (cls_adj hF h i j)) fun x => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

/-- coordinates of E that are in the class: a form that is positive on the polytope becomes the first coordinate, and the family becomes a family of 4-polytopes in R^4 -/
theorem coords [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {x : S → U → EV 5} (X : Fam F x) {m : S → EV 5} (mF : ∀ i, (fun y => m y i) ∈ F) (m0 : ∀ y u, 0 < m y ⬝ᵥ x y u) :
    ∃ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (N N' : S → M5) (Q : S → U → Fin 4 → ℝ), (∀ i j, (fun y => N y i j) ∈ F) ∧ (∀ i j, (fun y => N' y i j) ∈ F) ∧ (∀ y z, T y z = N y *ᵥ z) ∧ (∀ y z, (T y).symm z = N' y *ᵥ z) ∧
      ∀ y u, 0 < m y ⬝ᵥ x y u ∧ T y (x y u) = (m y ⬝ᵥ x y u) • ve (Q y u) := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨f, hf⟩ := flg_ex (X.sp y0) (X.pt y0)
  have fc : ∀ y, Chn (x y) f := fun y i hi => ⟨X.one y0 y _ (hf.st i hi).1, (hf.st i hi).2⟩
  let B : S → M5 := fun y => colM (flw (x y) f)
  have B0 : ∀ y, (B y).det ≠ 0 := fun y => PT4.Jo.chn_det (fc y)
  have BF : ∀ i j, (fun y => B y i j) ∈ F := fun i j => by
    refine mem_congr (cls_sum hF Finset.univ (fun v y => if v ∈ f (j.1 + 1) then x y v i else 0) fun v _ => ?_) fun y => ?_
    · by_cases h : v ∈ f (j.1 + 1)
      · simpa [h] using X.cF v i
      · simpa [h] using cls_zero hF
    · show _ = (∑ v, if v ∈ f (j.1 + 1) then x y v else 0) i
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  have BI := inv_G hF BF B0
  let N : S → M5 := fun y => Matrix.of (Fin.cons (m y) fun i : Fin 4 => (B y)⁻¹ i.succ)
  have NF : ∀ i j, (fun y => N y i j) ∈ F := fun i j => Fin.cases (mF j) (fun i => BI i.succ j) i
  have N0 : ∀ y, (N y).det ≠ 0 := fun y q => by
    obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    let w := (B y)⁻¹ *ᵥ z
    have w1 : ∀ i : Fin 4, w i.succ = 0 := fun i => congrFun hz i.succ
    have zw : z = B y *ᵥ w := by show z = B y *ᵥ ((B y)⁻¹ *ᵥ z); rw [mulVec_mulVec, mul_nonsing_inv _ (B0 y).isUnit, one_mulVec]
    have zb : z = w 0 • flw (x y) f 0 := by
      rw [zw]; funext k
      show ∑ i, B y k i * w i = _
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by rw [w1, mul_zero], add_zero, mul_comm]; rfl
    have p : 0 < m y ⬝ᵥ flw (x y) f 0 := by
      show 0 < m y ⬝ᵥ ∑ v, if v ∈ f 1 then x y v else 0
      obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset (hf.st 0 (by norm_num)).2
      rw [dotProduct_sum]
      refine Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ _, by rw [ite_eq_left hv]; exact m0 y v⟩
      split_ifs; exacts [(m0 y u).le, (dotProduct_zero _).ge]
    have e0 : m y ⬝ᵥ z = 0 := congrFun hz 0
    rw [zb, dotProduct_smul, smul_eq_mul] at e0
    exact z0 (by rw [zb, (mul_eq_zero.1 e0).resolve_right p.ne', zero_smul])
  have e1 : ∀ y, N y * (N y)⁻¹ = 1 := fun y => mul_nonsing_inv _ (N0 y).isUnit
  have e2 : ∀ y, (N y)⁻¹ * N y = 1 := fun y => nonsing_inv_mul _ (N0 y).isUnit
  let T : S → EV 5 ≃ₗ[ℝ] EV 5 := fun y => LinearEquiv.ofLinearMap (N y).mulVecLin (N y)⁻¹.mulVecLin (LinearMap.ext fun z => by show N y *ᵥ ((N y)⁻¹ *ᵥ z) = z; rw [mulVec_mulVec, e1, one_mulVec]) (LinearMap.ext fun z => by show (N y)⁻¹ *ᵥ (N y *ᵥ z) = z; rw [mulVec_mulVec, e2, one_mulVec])
  refine ⟨T, N, fun y => (N y)⁻¹, fun y u k => (m y ⬝ᵥ x y u)⁻¹ * (N y *ᵥ x y u) k.succ, NF, inv_G hF NF N0, fun _ _ => rfl, fun _ _ => rfl, fun y u => ⟨m0 y u, ?_⟩⟩
  have h := (m0 y u).ne'
  show N y *ᵥ x y u = _
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · show m y ⬝ᵥ x y u = (m y ⬝ᵥ x y u) * 1; rw [mul_one]
  · have : ve (fun k => (m y ⬝ᵥ x y u)⁻¹ * (N y *ᵥ x y u) k.succ) k.succ = (m y ⬝ᵥ x y u)⁻¹ * (N y *ᵥ x y u) k.succ := by fin_cases k <;> rfl
    rw [Pi.smul_apply, this, smul_eq_mul, mul_inv_cancel_left₀ h]

/-- in the coordinates the polytopes are polytopes in R^4 -/
theorem poly_of {w : U → Fin 4 → ℝ} (h5 : rk (fun u => ve (w u)) Set.univ = 5) (hv : ∀ u, Vf (fun u => ve (w u)) {u}) : PU6.IsPolytope w := by
  refine ⟨PT4Fin.affine_of_span w ?_, PT4Fin.convexIndependent_of_faces w fun u => (PT4.Jk.vf_ve w _).1 (hv u)⟩
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← LinearEquiv.finrank_map_eq PT4.Jk.J5, Submodule.map_span, ← Set.range_comp, PT4Fin.finrank_Eh]
  unfold rk at h5
  rw [Set.image_univ] at h5
  exact (congrArg (fun q : U → EV 5 => finrank ℝ (Submodule.span ℝ (Set.range q))) (funext fun u => PT4.Jk.j5_ve w u)).trans h5

theorem fct_poly {V : Type} {w : U → Fin 4 → ℝ} (h5 : rk (fun u => ve (w u)) Set.univ = 5) {e : V → U} (h : Fct (fun u => ve (w u)) e) : PT4Fin.IsFacet w (Set.range e) := by
  refine ⟨(PT4.Jk.vf_ve w _).1 h.face, fun q => by have := h.rk4; rw [q, h5] at this; omega, fun Z' hZ s => ?_⟩
  by_contra q; push Not at q
  have h1 := face_rk_lt h.face (Set.ssubset_iff_subset_ne.2 ⟨s, q.1.symm⟩)
  have h2 := face_rk_lt ((PT4.Jk.vf_ve w _).2 hZ) (Set.ssubset_univ_iff.2 q.2)
  have := h.rk4
  omega

/-- the faces of a facet are the faces of the polytope that are contained in it -/
theorem fc_face {V : Type} {x : U → EV 5} {e : V → U} (inj : Function.Injective e) (hF : Vf x (Set.range e)) (Z : Set V) : Fc (fun v => x (e v)) Z ↔ Vf x (e '' Z) := by
  rw [fc_vf]
  constructor
  · rintro ⟨q, q0, q1⟩
    obtain ⟨n, n0, n1⟩ := fc_vf.1 hF
    have nn : ∀ u, 0 ≤ n ⬝ᵥ x u := fun u => by by_cases h : u ∈ Set.range e; exacts [(n0 u h).ge, (n1 u h).le]
    have t0 : ∀ u, 0 ≤ |q ⬝ᵥ x u| / (n ⬝ᵥ x u) := fun u => div_nonneg (abs_nonneg _) (nn u)
    refine ⟨q + (1 + ∑ u, |q ⬝ᵥ x u| / (n ⬝ᵥ x u)) • n, ?_, fun u hu => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [add_dotProduct, smul_dotProduct, q0 v hv, n0 _ ⟨v, rfl⟩, smul_zero, add_zero]
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      by_cases h : u ∈ Set.range e
      · obtain ⟨v, rfl⟩ := h
        rw [n0 _ ⟨v, rfl⟩, mul_zero, add_zero]
        exact q1 v fun c => hu ⟨v, c, rfl⟩
      · have p := n1 u h
        have s := Finset.single_le_sum (fun u _ => t0 u) (Finset.mem_univ u)
        have s' := mul_le_mul_of_nonneg_right s p.le
        rw [div_mul_cancel₀ _ p.ne'] at s'
        have := neg_abs_le (q ⬝ᵥ x u)
        nlinarith
  · rintro ⟨q, q0, q1⟩
    exact ⟨q, fun v hv => q0 _ ⟨v, hv, rfl⟩, fun v hv => q1 _ fun ⟨v', h, h'⟩ => hv (inj h' ▸ h)⟩

/-- a facet is the cone over a 3-polytope, with the face list L -/
theorem fct_fac {V : Type} {x : U → EV 5} {e : V → U} (inj : Function.Injective e) (h0 : Vf x ∅) (h1 : ∀ u, Vf x {u}) (h : Fct x e) {L : Set (Set V)} (hL : ∀ Z, Z ∈ L ↔ Vf x (e '' Z)) : Fac3 L fun v => x (e v) := by
  refine ⟨?_, (fc_face inj h.face _).2 (by rwa [Set.image_empty]), fun v => (fc_face inj h.face _).2 (by rw [Set.image_singleton]; exact h1 _), fun Z => (fc_face inj h.face Z).trans (hL Z).symm⟩
  have := h.rk4
  unfold rk at this
  rwa [← Set.range_comp] at this

/-- a form that is 0 on a facet and positive on another facet is a facet form: it is positive at each vertex outside the facet -/
theorem form_sign {V V' : Type} [Fintype V] [Fintype V'] {x : U → EV 5} {e : V → U} {e' : V' → U} {L : Set (Set V)} (K : Fac3 L fun v => x (e v)) (h : Vf x (Set.range e)) {l1 l2 : EV 5} (P : Pos2 (fun v => x (e v)) (fun v => x (e' v)) l1 l2) (v1 : V') (hd : ∀ v v', e v ≠ e' v') (u : U) :
    (u ∈ Set.range e → l2 ⬝ᵥ x u = 0) ∧ (u ∉ Set.range e → 0 < l2 ⬝ᵥ x u) := by
  refine ⟨?_, fun hu => ?_⟩
  · rintro ⟨v, rfl⟩; exact P.a2 v
  · obtain ⟨n, n0, n1⟩ := fc_vf.1 h
    obtain ⟨c, hc⟩ := PT4.Jk.dot_mult K P v1 (n := n) fun v => n0 _ ⟨v, rfl⟩
    have a := n1 (e' v1) (by rintro ⟨v, q⟩; exact hd v v1 q)
    rw [hc] at a
    have c0 := (pos_iff_pos_of_mul_pos a).2 (P.b2 v1)
    have b := n1 u hu
    rw [hc] at b
    exact (pos_iff_pos_of_mul_pos b).1 c0

end base

theorem bc_cont (S : Type) [TopologicalSpace S] : bc {f : I × S → ℝ | Continuous f} = {f : S → ℝ | Continuous f} :=
  Set.ext fun f => ⟨fun h => (show Continuous fun z : I × S => f z.2 from h).comp (Continuous.prodMk_right (0 : I)), fun h => Continuous.comp h continuous_snd⟩

section flags

variable {S U : Type} [Fintype U] [TopologicalSpace S]

/-- STEP st:flags. "For complete flags phi = (tau_0 < tau_1 < tau_2 < tau_3 < tau_4 = P) and psi of the lattice let B_phi = (b_{tau_0}, ..., b_{tau_4}). Then B_phi^{-1} B_psi :
HAND PROOF. Two flags are joined by a chain of flags in which neighbours differ in one member. For flags that differ only at the place i the new vector b_{tau'_i} is a combination of the b_{tau_k}, k <= i + 1, with a negative coefficient at b_{tau_i}: modulo the span of
tau_{i-1} the face tau_{i+1} is a cone of dimension two whose two extreme rays are given by tau_i and tau'_i, and b_{tau_{i+1}} is in its interior. These matrices form a convex
set of invertible matrices, so the quotient is joined to a constant diagonal matrix along a segment. The product of the homotopies along the chain is a homotopy for phi and psi.
FIDELITY. `flw x f` is the list (b_{tau_0}, ..., b_{tau_4}) with tau_i = f (i+1), `colM` the matrix with these columns; f 0 is the empty face. The conclusion says: B_phi is invertible, and there is a continuous homotopy H through invertible 5 x 5 matrices from the constant K to
B_phi^{-1} B_psi. S is any topological space (the paper: homeomorphic to a closed semialgebraic set), so this is more general. -/
theorem flags {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {m : S → EV 5} (mc : Continuous m) (m0 : ∀ y u, 0 < m y ⬝ᵥ x y u) {φ ψ : ℕ → Set U} (hφ : ∀ y, Flg (x y) φ) (hψ : ∀ y, Flg (x y) ψ) :
    (∀ y, (colM (flw (nr (m y) (x y)) φ)).det ≠ 0 ∧ (colM (flw (nr (m y) (x y)) ψ)).det ≠ 0) ∧
    ∃ (K : M5) (H : I × S → M5), (∀ i j, Continuous fun z => H z i j) ∧ (∀ z, (H z).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = (colM (flw (nr (m y) (x y)) φ))⁻¹ * colM (flw (nr (m y) (x y)) ψ) := by
  have mF : ∀ i, (fun y => m y i) ∈ {f : S → ℝ | Continuous f} := fun i => (continuous_apply i).comp mc
  have hF := PT4.Jl.cont_cls S
  have ge := fun y => nr_scale (m0 y)
  have X' : Fam {f : S → ℝ | Continuous f} fun y u => nr (m y) (x y) u := X.tr ge fun u i => hF.mul _ (hF.inv _ (cls_dot hF mF (X.cF u)) fun y => (m0 y u).ne') _ (X.cF u i)
  have ch : ∀ {f : ℕ → Set U}, (∀ y, Flg (x y) f) → ∀ y, Chn (nr (m y) (x y)) f := fun h y i hi => ⟨(vf_tr (ge y) _).2 ((h y).st i hi).1, ((h y).st i hi).2⟩
  have d := fun y => PT4.Jo.chn_det (ch hφ y)
  refine ⟨fun y => ⟨d y, PT4.Jo.chn_det (ch hψ y)⟩, ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨y0⟩⟩
  · exact ⟨1, fun _ => 1, fun i j => continuous_const, fun z => hS.elim z.2, fun y => hS.elim y, fun y => hS.elim y⟩
  obtain ⟨C, ⟨H, k, h1, h2, h3, h4⟩, e⟩ := PT4.Jk.flags_rel (PT4.JqE.ct_kcls S).toHCls (x := fun y u => nr (m y) (x y) u) (x0 := nr (m y0) (x y0)) (fun v i => by rw [bc_cont]; exact X'.cF v i) (fun y Z => ⟨X'.one y y0 Z, X'.one y0 y Z⟩) (X'.pt y0) (X'.sp y0)
    (PT4.Jk.chn_fl (X'.sp y0) (ch hφ y0) (hφ y0).tp) (PT4.Jk.chn_fl (X'.sp y0) (ch hψ y0) (hψ y0).tp)
  refine ⟨diagonal k, fun z => H (unitInterval.symm z.1, z.2), fun i j => (PT4.JqE.ct_kcls S).sy _ (h1 i j), fun z => (h2 _).d, fun y => ?_, fun y => ?_⟩
  · show H (unitInterval.symm 0, y) = _; rw [unitInterval.symm_zero, h4]
  · show H (unitInterval.symm 1, y) = _
    have q : colM (flw (nr (m y) (x y)) ψ) = colM (flw (nr (m y) (x y)) φ) * C y := e y
    rw [unitInterval.symm_one, h3, q, ← Matrix.mul_assoc, nonsing_inv_mul _ (d y).isUnit, Matrix.one_mul]

end flags

section facets

variable {S U : Type} [Fintype U]

/-- the family in the coordinates, and its facets -/
theorem to_Q [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {x : S → U → EV 5} (X : Fam F x) {m : S → EV 5} (mF : ∀ i, (fun y => m y i) ∈ F) (m0 : ∀ y u, 0 < m y ⬝ᵥ x y u) :
    ∃ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (N N' : S → M5) (Q : S → U → Fin 4 → ℝ), (∀ i j, (fun y => N y i j) ∈ F) ∧ (∀ i j, (fun y => N' y i j) ∈ F) ∧ (∀ y z, T y z = N y *ᵥ z) ∧ (∀ y z, (T y).symm z = N' y *ᵥ z) ∧
      (∀ y u, 0 < m y ⬝ᵥ x y u ∧ T y (x y u) = (m y ⬝ᵥ x y u) • ve (Q y u)) ∧ (∀ y u, 0 < m y ⬝ᵥ x y u ∧ x y u = (m y ⬝ᵥ x y u) • (T y).symm (ve (Q y u))) ∧ Fam F (fun y u => ve (Q y u)) ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ ∀ (V : Type) (e : V → U) (y : S), Fct (x y) e → PT4Fin.IsFacet (Q y) (Set.range e) := by
  obtain ⟨T, N, N', Q, a, b, c, d, e⟩ := coords hF X mF m0
  have e' : ∀ y u, ve (Q y u) = (m y ⬝ᵥ x y u)⁻¹ • (N y *ᵥ x y u) := fun y u => by rw [← c, (e y u).2, smul_smul, inv_mul_cancel₀ (e y u).1.ne', one_smul]
  have Y : Fam F (fun y u => ve (Q y u)) := X.tr e fun u i => by
    refine mem_congr (hF.mul _ (hF.inv _ (cls_dot hF mF (X.cF u)) fun y => (m0 y u).ne') _ (cls_dot hF (a i) (X.cF u))) fun y => ?_
    rw [e' y u]; rfl
  refine ⟨T, N, N', Q, a, b, c, d, e, fun y u => ⟨m0 y u, ?_⟩, Y, fun y => poly_of (Y.sp y) (Y.vt y), fun y y' Z => ?_, fun V i y h => fct_poly (Y.sp y) ⟨(vf_tr (e y) _).2 h.face, (rk_tr (e y) _).trans h.rk4⟩⟩
  · rw [← map_smul, ← (e y u).2, LinearEquiv.symm_apply_apply]
  · rw [show (Equiv.refl U) '' Z = Z by simp, ← PT4.Jk.vf_ve, ← PT4.Jk.vf_ve]
    exact ⟨Y.one y y' Z, Y.one y' y Z⟩

theorem mulT_dot {N : M5} {l z : EV 5} : (Nᵀ *ᵥ l) ⬝ᵥ z = l ⬝ᵥ (N *ᵥ z) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

theorem mulT_F {F : Set (S → ℝ)} (hF : FunCls F) {N : S → M5} (hN : ∀ i j, (fun y => N y i j) ∈ F) {l : S → EV 5} (hl : ∀ i, (fun y => l y i) ∈ F) (i : Fin 5) : (fun y => ((N y)ᵀ *ᵥ l y) i) ∈ F :=
  cls_dot hF (fun j => hN j i) hl

/-- three independent vectors of the 3-space l1 = l2 = 0 span it -/
theorem in_span {b : Fin 3 → EV 5} (li : LinearIndependent ℝ b) {l1 l2 c z : EV 5} (h1 : ∀ i, l1 ⬝ᵥ b i = 0) (h2 : ∀ i, l2 ⬝ᵥ b i = 0) (c1 : l1 ⬝ᵥ c ≠ 0) (c2 : (l1 + l2) ⬝ᵥ c = 0) (q0 : l1 + l2 ≠ 0) (z1 : l1 ⬝ᵥ z = 0) (z2 : l2 ⬝ᵥ z = 0) : ∃ w : Fin 3 → ℝ, z = ∑ i, w i • b i := by
  have l4 : LinearIndependent ℝ (vecCons c b) := by
    refine linearIndependent_finCons.2 ⟨li, fun h => ?_⟩
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    refine c1 ?_
    rw [← hw, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, h1, smul_zero]
  have hz := PT4.JqE.sp_ker l4 q0 (fun n => Fin.cases c2 (fun i => by show (l1 + l2) ⬝ᵥ b i = 0; rw [add_dotProduct, h1, h2, add_zero]) n) (z := z) (by rw [add_dotProduct, z1, z2, add_zero])
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  rw [Fin.sum_univ_succ] at hw
  have w0 : w 0 = 0 := by
    have := congrArg (l1 ⬝ᵥ ·) hw
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul] at this
    rw [Finset.sum_eq_zero fun i _ => by rw [show vecCons c b i.succ = b i from rfl, h1, smul_zero], add_zero, z1, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right c1
  exact ⟨fun i => w i.succ, by rw [← hw, w0, zero_smul, zero_add]; rfl⟩

theorem frm_dot {V : Type} [Fintype V] {n l : EV 5} {g : V → EV 5} (h : (∀ v, n ⬝ᵥ g v = 0) ∨ (n = l ∧ ∀ v, 0 < l ⬝ᵥ g v)) (a b c d : V) (j : Fin 3) : n ⬝ᵥ PT4.Jl.frm l g a b c d j = 0 := by
  have : ∀ v w, n ⬝ᵥ nr l g v - n ⬝ᵥ nr l g w = 0 := fun v w => by
    rcases h with h | ⟨rfl, h⟩
    · simp [nr, h]
    · rw [nr_one h v, nr_one h w, sub_self]
  fin_cases j
  · exact (dotProduct_sub _ _ _).trans (this b a)
  · exact (dotProduct_sub _ _ _).trans (this c a)
  · exact (dotProduct_sub _ _ _).trans (this d a)

end facets

section necframe

variable {S U V V' : Type} [Fintype U] [Fintype V] [Fintype V'] [TopologicalSpace S]

/-- STEP st:necframe. "Let F_1 and F_j be disjoint facets of X_y. Their frame map M = M_{1j} : beta_1 and beta_j are the lists of the last three
vectors of M_1 and M_j, projected to the 3-space V_1 ∩ V_j along the line of c_j - c_1, and M = beta_1^{-1} beta_j.
HAND PROOF. (1) Coordinates. Let m be the sum of the two forms; it is positive on all vertices, because each form is a facet form up to a positive factor, and the facets are disjoint. Take a complete flag of the lattice; the sums of the vertices of its members are a basis
of R^5 that is continuous in y. Its dual basis, with the first form replaced by m, gives linear coordinates that are continuous in y, and X_y becomes a family of 4-polytopes in R^4 with one lattice. the vector
that is common to the two frames is removed along a path of edges from F_1 to F_j. (3) Go back with the coordinates: the matrix M does not change. (4) Other forms and corners:
FIDELITY. x is the family, e and e' name the vertices of the disjoint facets, L and L' are their face lists (the faces of X_y in them). `Pos2`: l1 is 0 on F_j and positive on F_1, l2 is 0 on F_1 and positive on F_j; so l1 is the form of F_j and l2 the form of F_1, they are any
continuous forms with these signs, and the sum l1 + l2 is l1 on F_1 and l2 on F_j. The two frames are b - a, c - a, d - a for the vertices scaled by this sum. They lie in V_1 ∩ V_j = {l1 = l2 = 0} already (first claim), so the projection of the paper does not change them.
Second claim: there is exactly one M with beta_j = beta_1 M, it is continuous and invertible, and it is joined to a constant by a continuous homotopy through invertible matrices (`NullG`). The corners are arbitrary. S is any topological space; no triangulation, no lifting of homotopies and no cited theorem is used
(the paper uses BCR 9.2.1 and Hatcher 4.48, 1.33). -/
theorem two_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v') (h : ∀ y, Fct (x y) e) (h' : ∀ y, Fct (x y) e')
    {L : Set (Set V)} {L' : Set (Set V')} (hL : ∀ y Z, Z ∈ L ↔ Vf (x y) (e '' Z)) (hL' : ∀ y Z, Z ∈ L' ↔ Vf (x y) (e' '' Z)) {l1 l2 : S → EV 5} (c1 : Continuous l1) (c2 : Continuous l2) (P : ∀ y, Pos2 (fun v => x y (e v)) (fun v => x y (e' v)) (l1 y) (l2 y))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {a' b' c' d' : V'} {A' B' : Ft L'} (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') :
    (∀ y j, l1 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l1 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0) ∧
    ∃! M : S → M3, (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) ∧ (∀ i j, Continuous fun y => M y i j) ∧ (∀ y, (M y).det ≠ 0) ∧ NullG {f : I × S → ℝ | Continuous f} M := by
  have K := fun y => fct_fac ie (X.pt y) (X.vt y) (h y) (hL y)
  have K' := fun y => fct_fac ie' (X.pt y) (X.vt y) (h' y) (hL' y)
  have z : ∀ y j, l1 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l1 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 := fun y j =>
    ⟨frm_dot (.inr ⟨rfl, (P y).a1⟩) .., frm_dot (.inl (P y).a2) .., frm_dot (.inl (P y).b1) .., frm_dot (.inr ⟨rfl, (P y).b2⟩) ..⟩
  refine ⟨z, ?_⟩
  have li := fun y => PT4.Jl.frm_li (K y) (P y).a1 C
  have uq : ∀ M M' : S → M3, (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) → (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M' y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) → M' = M := fun M M' r r' => by
    funext y; ext i j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (li y) (fun i => M' y i j - M y i j) (by simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((r' y j).symm.trans (r y j))) i)
  have ex : ∀ y, ∃ M : M3, ∀ j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i := fun y => by
    have w := fun j => in_span (li y) (l1 := l1 y) (l2 := l2 y) (c := nr (l2 y) (fun v => x y (e' v)) a' - nr (l1 y) (fun v => x y (e v)) a) (fun i => (z y i).1) (fun i => (z y i).2.1)
      (by rw [dotProduct_sub, nr_one (P y).a1 a, show l1 y ⬝ᵥ nr (l2 y) (fun v => x y (e' v)) a' = 0 by unfold nr; rw [dotProduct_smul, (P y).b1, smul_zero]]; norm_num)
      (by rw [add_dotProduct, dotProduct_sub, dotProduct_sub, nr_one (P y).a1 a, nr_one (P y).b2 a', show l1 y ⬝ᵥ nr (l2 y) (fun v => x y (e' v)) a' = 0 by unfold nr; rw [dotProduct_smul, (P y).b1, smul_zero], show l2 y ⬝ᵥ nr (l1 y) (fun v => x y (e v)) a = 0 by unfold nr; rw [dotProduct_smul, (P y).a2, smul_zero]]; norm_num)
      (fun q => by have q' := congrArg (· ⬝ᵥ x y (e a)) q; simp only [add_dotProduct, zero_dotProduct] at q'; have := (P y).a1 a; have := (P y).a2 a; linarith) (z y j).2.2.1 (z y j).2.2.2
    choose w hw using w
    exact ⟨Matrix.of fun i j => w j i, hw⟩
  choose M hM using ex
  suffices N : NullG {f : I × S → ℝ | Continuous f} M by
    refine ⟨M, ⟨hM, fun i j => ?_, fun y => ?_, N⟩, fun M' r => uq M M' hM r.1⟩
    · obtain ⟨_, H, k1, -, -, k4⟩ := N
      have : (fun y => M y i j) = fun y => H (1, y) i j := funext fun y => by rw [k4]
      rw [this]; exact (show Continuous fun z => H z i j from k1 i j).comp (Continuous.prodMk_right (1 : I))
    · obtain ⟨_, H, -, k2, -, k4⟩ := N
      rw [← k4]; exact k2 _
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, fun _ => 1, fun i j => continuous_const, fun z => hS.elim z.2, fun y => hS.elim y, fun y => hS.elim y⟩
  have hF := PT4.Jl.cont_cls S
  have f1 : ∀ i, (fun y => l1 y i) ∈ {f : S → ℝ | Continuous f} := fun i => (continuous_apply i).comp c1
  have f2 : ∀ i, (fun y => l2 y i) ∈ {f : S → ℝ | Continuous f} := fun i => (continuous_apply i).comp c2
  have m0 : ∀ y u, 0 < (l1 y + l2 y) ⬝ᵥ x y u := fun y u => by
    have s2 := form_sign (K y) (h y).face (P y) a' hd u
    have s1 := form_sign (K' y) (h' y).face ⟨(P y).b2, (P y).b1, (P y).a2, (P y).a1⟩ a (fun v v' q => hd v' v q.symm) u
    rw [add_dotProduct]
    by_cases q : u ∈ Set.range e
    · have : u ∉ Set.range e' := by rintro ⟨v', r'⟩; obtain ⟨v, r⟩ := q; exact hd v v' (r.trans r'.symm)
      have := s1.2 this; have := s2.1 q; linarith
    · have := s2.2 q
      by_cases q' : u ∈ Set.range e'
      · have := s1.1 q'; linarith
      · have := s1.2 q'; linarith
  obtain ⟨T, N, N', Q, n1, n2, t1, t2, eQ, eX, Y, pQ, iQ, fQ⟩ := to_Q hF X (m := fun y => l1 y + l2 y) (fun i => hF.add _ (f1 i) _ (f2 i)) m0
  have vq : ∀ y (Z : Set U), Vf (fun u => ve (Q y u)) Z ↔ Vf (x y) Z := fun y Z => vf_tr (eQ y) Z
  have N0 := PT4.Jk.fac_null (PT4.JqE.ct_kcls S).toHCls (Q := Q) (fun u i => by rw [bc_cont]; exact Y.cF u i) pQ iQ ie ie' hd (fun y => ⟨fQ V e y (h y), fQ V' e' y (h' y)⟩)
    (L := L) (L' := L') (fun y Z => (fc_face (x := fun u => ve (Q y u)) ie ((vq y _).2 (h y).face) Z).trans ((vq y _).trans (hL y Z).symm)) (fun y Z => (fc_face (x := fun u => ve (Q y u)) ie' ((vq y _).2 (h' y).face) Z).trans ((vq y _).trans (hL' y Z).symm))
  rw [bc_cont] at N0
  obtain ⟨m1, m2, p, q, r, t, A1, B1, p', q', r', t', A1', B1', M0, g1, g2, ps, D, D', rel, nul⟩ := N0
  have dT : ∀ y (l z : EV 5), ((N y)ᵀ *ᵥ l) ⬝ᵥ (T y).symm z = l ⬝ᵥ z := fun y l z => by rw [mulT_dot, ← t1, LinearEquiv.apply_symm_apply]
  have dX : ∀ y (l : EV 5) u, ((N y)ᵀ *ᵥ l) ⬝ᵥ x y u = ((l1 y + l2 y) ⬝ᵥ x y u) * (l ⬝ᵥ ve (Q y u)) := fun y l u => by rw [mulT_dot, ← t1, (eQ y u).2, dotProduct_smul, smul_eq_mul]
  have fT : ∀ {W : Type} (i : W → U) y (l : EV 5) (p q r t : W) (j : Fin 3), PT4.Jl.frm ((N y)ᵀ *ᵥ l) (fun v => x y (i v)) p q r t j = (T y).symm (PT4.Jl.frm l (fun v => ve (Q y (i v))) p q r t j) := fun {W} i y l p q r t j => by
    have n := fun v => trans_nr (T := (T y).symm) (ρ := l) (ρ' := (N y)ᵀ *ᵥ l) (dT y l) (g := fun v => ve (Q y (i v))) (g' := fun v => x y (i v)) (fun v => eX y (i v)) v
    fin_cases j <;> simp [PT4.Jl.frm, n, map_sub]
  have NN : NFr {f : S → ℝ | Continuous f} {f : I × S → ℝ | Continuous f} L L' (fun y v => x y (e v)) (fun y v => x y (e' v)) := by
    refine ⟨fun y => (N y)ᵀ *ᵥ m1 y, fun y => (N y)ᵀ *ᵥ m2 y, p, q, r, t, A1, B1, p', q', r', t', A1', B1', M0, mulT_F hF n1 g1, mulT_F hF n1 g2, fun y => ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩, D, D', fun y j => ?_, nul⟩
    · rw [dX]; exact mul_pos (m0 y _) ((ps y).a1 v)
    · rw [dX]; exact mul_eq_zero_of_right _ ((ps y).a2 v)
    · rw [dX]; exact mul_eq_zero_of_right _ ((ps y).b1 v)
    · rw [dX]; exact mul_pos (m0 y _) ((ps y).b2 v)
    · rw [fT e', rel y j, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, fT e]
  exact nfr_all (hc_cont S) (fun v => X.cF (e v)) (fun v => X.cF (e' v)) K K' NN f1 f2 P C C' hM

end necframe

section necpoints

variable {S U J : Type} [Fintype U] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [TopologicalSpace S]

/-- STEP st:necpoints. "Let F_1, ..., F_m be pairwise disjoint facets of X_y.
HAND PROOF. (1) Coordinates as in the proof of `two_facets`, with m the sum of all forms l_j; it is positive on X_y, because each l_j is a facet form up to a positive factor and each vertex is outside at least one of the facets. the points c_j are moved, one after the other, along edges of X_y to the corners of one fixed flag, seen from the inner point p; no two of them have the same direction from p on the way, since they are in the interiors of
different faces or on different parts of an edge path; the frames are moved with them by st:flags. (3) Go back with the coordinates, with transported forms: the joint frame map does not change (last claim of st:choices). (4) For other choices use st:choices.
FIDELITY. x is the family, e j names the vertices of F_j, L j is the face list of F_j (the faces of X_y in it), m = card J >= 2, j0 is the reference facet (any facet; the paper: 1). The l_j are continuous forms with (eq:sys): 0 on F_j, positive on the others. First claim: for the choice of the
definition (sigma = the sum of the l_j, c_j the means, p their mean) and any corners there is a joint frame map A, and it is homotopic to one constant in W_m by a continuous homotopy (`NullW`). Second claim: the same for each other admitted choice of st:choices. S is any topological space.
The proof of the paper (Alexander's trick on a barycentric subdivision) is not the proof here; the statement is the same. -/
theorem disjoint_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) (J2 : 2 ≤ Fintype.card J) (j0 : J) {e : ∀ j, V j → U} (ie : ∀ j, Function.Injective (e j)) (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (h : ∀ y j, Fct (x y) (e j))
    {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, Z ∈ L j ↔ Vf (x y) (e j '' Z)) {l : J → S → EV 5} (lc : ∀ j, Continuous (l j)) (P : ∀ y, PosM (fun j v => x y (e j v)) fun j => l j y)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    (∃! A : J → S → M4, IsOm (stdD l (fun y j v => x y (e j v)) a b c d) (fun y j v => x y (e j v)) j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A) ∧
    ∀ D A, IsCh {f : S → ℝ | Continuous f} L (fun y j v => x y (e j v)) D → IsOm D (fun y j v => x y (e j v)) j0 A → NullW j0 {f : I × S → ℝ | Continuous f} A := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have hF := PT4.Jl.cont_cls S
  have K := fun y j => fct_fac (ie j) (X.pt y) (X.vt y) (h y j) (hL y j)
  have gc : ∀ j v i, Continuous fun y => x y (e j v) i := fun j v i => X.cF (e j v) i
  have lF : ∀ j i, (fun y => l j y i) ∈ {f : S → ℝ | Continuous f} := fun j i => (continuous_apply i).comp (lc j)
  have ch := choices_continuous J2 j0 gc K
  have sd := ch.1.1 l a b c d lF P fun j => ⟨B j, B' j, C j⟩
  suffices N : ∃ A : J → S → M4, IsOm (stdD l (fun y j v => x y (e j v)) a b c d) (fun y j v => x y (e j v)) j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A by
    obtain ⟨A, o, n⟩ := N
    exact ⟨⟨A, ⟨o, n⟩, fun A' o' => om_uniq K sd o'.1 o⟩, fun D A' hD o' => (ch.2.1 _ _ _ _ sd hD o o').1 n⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨fun _ _ => 1, fun y => hS.elim y, fun _ => 1, fun _ _ => 1, fun _ i j => continuous_const, fun _ z => hS.elim z.2, fun z => hS.elim z.2, fun z => hS.elim z.2, fun _ y => hS.elim y, fun _ y => hS.elim y⟩
  have m0 : ∀ y u, 0 < (sgm fun j => l j y) ⬝ᵥ x y u := fun y u => by
    have s : ∀ j, (u ∈ Set.range (e j) → l j y ⬝ᵥ x y u = 0) ∧ (u ∉ Set.range (e j) → 0 < l j y ⬝ᵥ x y u) := fun j => by
      obtain ⟨i, hi⟩ := exists_ne j
      exact form_sign (K y j) (h y j).face (e' := e i) ⟨(P y).p i j hi, (P y).z j, (P y).z i, (P y).p j i hi.symm⟩ (Classical.choice (fac_ne' (K y i))) (hd j i hi.symm) u
    obtain ⟨j, hj⟩ : ∃ j, u ∉ Set.range (e j) := by
      by_contra q; push Not at q
      obtain ⟨i, hi⟩ := exists_ne j0
      obtain ⟨v, r⟩ := q i; obtain ⟨v', r'⟩ := q j0
      exact hd i j0 hi v v' (r.trans r'.symm)
    unfold sgm; rw [sum_dotProduct]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, (s j).2 hj⟩
    by_cases q : u ∈ Set.range (e i); exacts [((s i).1 q).ge, ((s i).2 q).le]
  obtain ⟨T, N, N', Q, n1, n2, t1, t2, eQ, eX, Y, pQ, iQ, fQ⟩ := to_Q hF X (m := fun y => sgm fun j => l j y) (fun i => mem_congr (cls_sum hF Finset.univ (fun j y => l j y i) fun j _ => lF j i) fun y => (Finset.sum_apply _ _ _).symm) m0
  have dT : ∀ y (l z : EV 5), l ⬝ᵥ (T y).symm z = ((N' y)ᵀ *ᵥ l) ⬝ᵥ z := fun y l z => by rw [mulT_dot, ← t2]
  have dQ : ∀ y (q : EV 5) u, q ⬝ᵥ x y u = ((sgm fun j => l j y) ⬝ᵥ x y u) * (((N' y)ᵀ *ᵥ q) ⬝ᵥ ve (Q y u)) := fun y q u => by
    conv_lhs => rw [(eX y u).2, dotProduct_smul, dT, smul_eq_mul]
  have PQ : ∀ y, PosM (fun j v => ve (Q y (e j v))) fun j => (N' y)ᵀ *ᵥ l j y := fun y => ⟨fun j v => ?_, fun i j ij v => ?_⟩
  · obtain ⟨A, r, n⟩ := PT4.Jk.joint_null (PT4.JqE.ct_kcls S) (Q := Q) (fun u i => by rw [bc_cont]; exact Y.cF u i) pQ iQ (L := L) ie hd (fun y j => (fQ _ (e j) y (h y j)).1) (fun y j => PT4.JqE.fac_tr (fun v => eQ y (e j v)) (K y j)) J2 j0
      (l := fun j y => (N' y)ᵀ *ᵥ l j y) (fun j i => by rw [bc_cont]; exact mulT_F hF n2 (lF j) i) PQ C
    refine ⟨A, (trans_om (T := fun y => (T y).symm) (D := stdD (fun j y => (N' y)ᵀ *ᵥ l j y) (fun y j v => ve (Q y (e j v))) a b c d) ?_ (g := fun y j v => ve (Q y (e j v))) (fun y j v => eX y (e j v)) j0 A).2 fun y j n => r y j n, n⟩
    have t := fun y => trans_std (T := (T y).symm) (l := fun j => (N' y)ᵀ *ᵥ l j y) (l' := fun j => l j y) (fun j z => dT y _ z) (g := fun j v => ve (Q y (e j v))) (g' := fun j v => x y (e j v)) (fun j v => eX y (e j v))
    exact ⟨fun y j z => dT y _ z, fun y => (t y).1, fun y => (t y).2.1, fun y => (t y).2.2, rfl, rfl, rfl, rfl⟩
  · have := (P y).z j v
    rw [dQ] at this; exact (mul_eq_zero.1 this).resolve_left (m0 y _).ne'
  · have := (P y).p i j ij v
    rw [dQ] at this; exact (pos_iff_pos_of_mul_pos this).1 (m0 y _)

end necpoints

end PL.M5
