/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MarkedFamilies

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Small changes of the unmarked vertices, every dimension.
For a facet f take a vertex d off f. The form nF = sum over all (D+1)-tuples c of vertices of f of det(x_c, x_d) det(x_c, .) is a positive multiple of the facet form at x (each term is a square multiple of it, one is not 0). So nF . x_v > 0 for v off f. The finitely many numbers nF(u) . u_v (v off f) and the sum of the squares of all (D+2)-minors of u are polynomials in u with coefficients in F, so a distance in F keeps them > 0. For v on f all determinants det(u_c, u_v) are 0, because the vectors are in a subspace of dimension D + 1. So the forms nF(u) have the table of x at u, and u has rank D + 2. By the table lemma (`tableLemma`, every dimension) the u_v are the vertices of a polytope with exactly these facets.

=== STATEMENTS
* `fam_near`: a family x of cones over (D+1)-polytopes with one table, in a class F of functions; the lists u that agree with x at the marked vertices and are near x (distance in the class F) have the same table, if for each such list the vectors of each facet are in a subspace of dimension at most D + 1.
* `nF`: the form of the facet Z, from the vertices; d is a vertex not in Z
* `face_x`: faces in the vectors x
* `nF_val`: the form has the table of the facet
* `nF_low`: a list Z of rank at most 4: the form is 0 on it
* `Nr`: Q(y, u) changes by at most C(y) e when the vertices u are at most e from x(y); C and Q(y, x(y)) are in the class
* `Nr.pos`: finitely many conditions Q > 0 stay true near x, with a distance in the class
* `nF_cls`: the forms nF are in the class
* `pol_tab`: another list of vertices with the same signs, in lists of rank at most 4, all of rank 5: the same type
-/

/-! # Marked faces every dim: small changes

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dx

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Fdm

open PT4Fin (Eh hom)

variable {D : ℕ}

/-- the form of the facet Z, from the vertices; d is a vertex not in Z -/
noncomputable def nF {V : Type} (x : V → EV (D + 2)) (Z : Set V) (d : V) : EV (D + 2) := ∑ᶠ c : Fin (D + 1) → Z, ((aF fun k => x (c k)) ⬝ᵥ x d) • (aF fun k => x (c k))

theorem nF_dot {V : Type} [Finite V] (x : V → EV (D + 2)) (Z : Set V) (d : V) (z : EV (D + 2)) [Fintype (Fin (D + 1) → Z)] : nF x Z d ⬝ᵥ z = ∑ c : Fin (D + 1) → Z, ((aF fun k => x (c k)) ⬝ᵥ x d) * ((aF fun k => x (c k)) ⬝ᵥ z) := by
  unfold nF
  rw [finsum_eq_sum_of_fintype, sum_dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [smul_dotProduct, smul_eq_mul]

/-- faces in the vectors x -/
theorem face_x {V : Type} {w : V → Fin (D + 1) → ℝ} {T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)} {c : V → ℝ} {x : V → EV (D + 2)} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) (A : Set V) :
    PU6.IsFace w A ↔ ∃ φ : Dual ℝ (EV (D + 2)), (∀ v ∈ A, φ (x v) = 0) ∧ ∀ v, v ∉ A → 0 < φ (x v) := by
  rw [PT4.GConv.isFace_vf]
  constructor
  · rintro ⟨f, f1, f2⟩
    have val : ∀ v, f (T.symm (x v)) = (c v)⁻¹ * f (PT4Fin.hom w v) := fun v => by
      have : x v = (c v)⁻¹ • T (PT4Fin.hom w v) := by rw [(h v).2, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]
      rw [this, map_smul, T.symm_apply_apply, map_smul, smul_eq_mul]
    exact ⟨f.comp T.symm.toLinearMap, fun v hv => (val v).trans (by rw [f1 v hv, mul_zero]), fun v hv => (mul_pos (inv_pos.2 (h v).1) (f2 v hv)).trans_eq (val v).symm⟩
  · rintro ⟨φ, p1, p2⟩
    have val : ∀ v, φ (T (PT4Fin.hom w v)) = c v * φ (x v) := fun v => by rw [(h v).2, map_smul, smul_eq_mul]
    exact ⟨φ.comp T.toLinearMap, fun v hv => (val v).trans (by rw [p1 v hv, mul_zero]), fun v hv => (mul_pos (h v).1 (p2 v hv)).trans_eq (val v).symm⟩

theorem hpoly_x {V : Type} [Fintype V] {w : V → Fin (D + 1) → ℝ} (hw : PU6.IsPolytope w) {T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)} {c : V → ℝ} {x : V → EV (D + 2)} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) : PU6.HPoly x := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · have s := PT4Fin.span_of_affine w hw.1
    rw [eq_top_iff]
    rintro z -
    have hz : T.symm z ∈ Submodule.span ℝ (Set.range (PT4Fin.hom w)) := by rw [s]; trivial
    have : T (T.symm z) ∈ (Submodule.span ℝ (Set.range (PT4Fin.hom w))).map T.toLinearMap := ⟨_, hz, rfl⟩
    rw [T.apply_symm_apply, Submodule.map_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    show T (PT4Fin.hom w v) ∈ _
    rw [(h v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · obtain ⟨φ, -, p⟩ := (face_x h ∅).1 ((PT4.GConv.isFace_vf _ _).2 ⟨LinearMap.fst ℝ ℝ (Fin (D + 1) → ℝ), by simp, fun v _ => by show (0 : ℝ) < 1; exact one_pos⟩)
    exact ⟨φ, fun v => p v (by simp)⟩
  · obtain ⟨φ, p1, p2⟩ := (face_x h {v}).1 (PT4Fin.face_vertex w hw.2 v)
    exact ⟨φ, p1 v rfl, fun j hj => p2 j hj⟩

theorem ext_x {V : Type} [Fintype V] {w : V → Fin (D + 1) → ℝ} {T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)} {c : V → ℝ} {x : V → EV (D + 2)} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) (A : Set V) : PT4Fin.IsFacet w A ↔ Ext x A := by
  have fz : ∀ B, PU6.IsFace w B ↔ ∃ φ : Dual ℝ (EV (D + 2)), (∀ u, 0 ≤ φ (x u)) ∧ B = {u | φ (x u) = 0} := fun B => by
    rw [face_x h]
    constructor
    · rintro ⟨φ, p1, p2⟩
      refine ⟨φ, fun u => ?_, ?_⟩
      · by_cases q : u ∈ B; exacts [(p1 u q).ge, (p2 u q).le]
      · ext u; exact ⟨p1 u, fun k => by by_contra q; exact (p2 u q).ne' k⟩
    · rintro ⟨φ, p1, rfl⟩
      exact ⟨φ, fun v hv => hv, fun v hv => lt_of_le_of_ne (p1 v) fun k => hv k.symm⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(fz A).1 h1, h2, fun ψ p1 p2 ⟨v, hv⟩ u hu => ?_⟩
    rcases h3 _ ((fz _).2 ⟨ψ, p1, rfl⟩) p2 with k | k
    · rw [← k]; exact hu
    · exact absurd (Set.eq_univ_iff_forall.1 k v) hv
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(fz A).2 h1, h2, fun B hB s => ?_⟩
    obtain ⟨ψ, p1, rfl⟩ := (fz B).1 hB
    by_cases q : ∃ v, ψ (x v) ≠ 0
    · left; exact Set.Subset.antisymm (fun u hu => h3 ψ p1 s q u hu) s
    · right; push Not at q; exact Set.eq_univ_of_forall q

/-- the form has the table of the facet -/
theorem nF_val {V : Type} [Fintype V] {x : V → EV (D + 2)} (H : PU6.HPoly x) {Z : Set V} (hZ : Ext x Z) {d : V} (hd : d ∉ Z) (v : V) : 0 ≤ nF x Z d ⬝ᵥ x v ∧ (nF x Z d ⬝ᵥ x v = 0 ↔ v ∈ Z) := by
  obtain ⟨φ, p1, rfl⟩ := hZ.1
  have pd : 0 < φ (x d) := lt_of_le_of_ne (p1 d) fun k => hd k.symm
  obtain ⟨c, c0, hc⟩ := fc_sum (v := x) (f := dv φ) (Z := {u | φ (x u) = 0}) (fun b hb => by rw [dv_dot]; exact hb) (d := d) (by rw [dv_dot]; exact pd) fun z hz => by
    obtain ⟨c, hc⟩ := Ext.extreme H p1 hZ (vd z) fun u hu => hz u hu
    refine ⟨c, funext fun a => ?_⟩
    have := LinearMap.congr_fun hc (Pi.single a 1)
    rw [vd_apply, dotProduct_single, mul_one] at this
    exact this
  have val : nF x {u | φ (x u) = 0} d ⬝ᵥ x v = c * φ (x v) := by
    unfold nF; rw [hc, smul_dotProduct, dv_dot, smul_eq_mul]
  rw [val]
  exact ⟨mul_nonneg c0.le (p1 v), by rw [mul_eq_zero, or_iff_right c0.ne']; rfl⟩

theorem det_low {a : Fin (D + 2) → EV (D + 2)} {A : Submodule ℝ (EV (D + 2))} (h : ∀ i, a i ∈ A) (hA : finrank ℝ A ≤ D + 1) : Matrix.det (fun i j => a i j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) = 0 := by
  by_contra k
  have li : LinearIndependent ℝ a := Matrix.linearIndependent_rows_of_det_ne_zero (A := fun i j => a i j) k
  have h1 := finrank_span_eq_card li
  have h2 : finrank ℝ (Submodule.span ℝ (Set.range a)) ≤ finrank ℝ A := Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i))
  rw [h1, Fintype.card_fin] at h2; omega

/-- a list Z of rank at most 4: the form is 0 on it -/
theorem nF_low {V : Type} [Finite V] {x : V → EV (D + 2)} {Z : Set V} {A : Submodule ℝ (EV (D + 2))} (h : ∀ v ∈ Z, x v ∈ A) (hA : finrank ℝ A ≤ D + 1) (d : V) {v : V} (hv : v ∈ Z) : nF x Z d ⬝ᵥ x v = 0 := by
  classical
  have : Fintype (Fin (D + 1) → Z) := Fintype.ofFinite _
  rw [nF_dot]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : (aF fun k => x (c k)) ⬝ᵥ x v = 0 := (aF_dot _ _).trans <| det_low (A := A) (fun i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]; exact h v hv
    · rw [Fin.snoc_castSucc]; exact h _ (c k).2) hA
  rw [this, mul_zero]

theorem tm_eq {V : Type} [Fintype V] {x : V → EV (D + 2)} (h : Submodule.span ℝ (Set.range x) = ⊤) : ∃ b : Fin (D + 2) → V, Matrix.det (fun i j => x (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) ≠ 0 := by
  have r5 : finrank ℝ (Submodule.span ℝ (Set.range x)) = D + 2 := by rw [h, finrank_top, finrank_fin_fun]
  obtain ⟨g, hg, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  let e := finCongr r5
  choose b hb using fun i : Fin (D + 2) => hg (e.symm i)
  refine ⟨b, ?_⟩
  have li' : LinearIndependent ℝ fun i => x (b i) := by
    have : (fun i => x (b i)) = g ∘ e.symm := funext hb
    rw [this]; exact li.comp _ e.symm.injective
  have u : IsUnit (Matrix.of fun i j => x (b i) j) := Matrix.linearIndependent_rows_iff_isUnit.1 li'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 u).ne_zero

section nr

variable {S A : Type} (F : Set (S → ℝ)) (x : S → A → EV (D + 2))

/-- Q(y, u) changes by at most C(y) e when the vertices u are at most e from x(y); C and Q(y, x(y)) are in the class -/
def Nr (Q : S → (A → EV (D + 2)) → ℝ) : Prop :=
  ∃ C ∈ F, (fun y => Q y (x y)) ∈ F ∧ (∀ y, |Q y (x y)| ≤ C y) ∧ ∀ (y : S) (e : ℝ) (u : A → EV (D + 2)), 0 ≤ e → e ≤ 1 → (∀ v a, |u v a - x y v a| ≤ e) → |Q y u - Q y (x y)| ≤ C y * e

variable {F x} (hF : FunCls F)

include hF

theorem Nr.con {f : S → ℝ} (hf : f ∈ F) : Nr F x fun y _ => f y :=
  ⟨fun y => 1 + f y * f y, hF.add _ (cls_one hF) _ (hF.mul _ hf _ hf), hf, fun y => abs_le.2 ⟨by nlinarith [sq_nonneg (f y + 1)], by nlinarith [sq_nonneg (f y - 1)]⟩,
    fun y e u e0 _ _ => by simp only [sub_self, abs_zero]; exact mul_nonneg (by nlinarith [mul_self_nonneg (f y)]) e0⟩

theorem Nr.co (xr : ∀ v, CV F fun y => x y v) (v : A) (a : Fin (D + 2)) : Nr F x fun _ u => u v a :=
  ⟨fun y => 1 + x y v a * x y v a, hF.add _ (cls_one hF) _ (hF.mul _ (xr v a) _ (xr v a)), xr v a, fun y => abs_le.2 ⟨by nlinarith [sq_nonneg (x y v a + 1)], by nlinarith [sq_nonneg (x y v a - 1)]⟩,
    fun y e u e0 _ h => (h v a).trans (by nlinarith [mul_self_nonneg (x y v a), mul_nonneg (mul_self_nonneg (x y v a)) e0])⟩

theorem Nr.add {Q R : S → (A → EV (D + 2)) → ℝ} (h : Nr F x Q) (h' : Nr F x R) : Nr F x fun y u => Q y u + R y u := by
  obtain ⟨C, c1, c2, c3, c4⟩ := h
  obtain ⟨D, d1, d2, d3, d4⟩ := h'
  refine ⟨fun y => C y + D y, hF.add _ c1 _ d1, hF.add _ c2 _ d2, fun y => (abs_add_le _ _).trans (add_le_add (c3 y) (d3 y)), fun y e u e0 e1 h => ?_⟩
  have a := c4 y e u e0 e1 h; have b := d4 y e u e0 e1 h
  calc _ = |(Q y u - Q y (x y)) + (R y u - R y (x y))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith [add_le_add a b, add_mul (C y) (D y) e]

theorem Nr.mul {Q R : S → (A → EV (D + 2)) → ℝ} (h : Nr F x Q) (h' : Nr F x R) : Nr F x fun y u => Q y u * R y u := by
  obtain ⟨C, c1, c2, c3, c4⟩ := h
  obtain ⟨D, d1, d2, d3, d4⟩ := h'
  have C0 : ∀ y, 0 ≤ C y := fun y => (abs_nonneg _).trans (c3 y)
  have D0 : ∀ y, 0 ≤ D y := fun y => (abs_nonneg _).trans (d3 y)
  refine ⟨fun y => 3 * (C y * D y), hF.mul _ (by simpa using cls_nat hF 3) _ (hF.mul _ c1 _ d1), hF.mul _ c2 _ d2, fun y => ?_, fun y e u e0 e1 h => ?_⟩
  · rw [abs_mul]; have := mul_le_mul (c3 y) (d3 y) (abs_nonneg _) (C0 y); nlinarith [mul_nonneg (C0 y) (D0 y)]
  have a := c4 y e u e0 e1 h; have b := d4 y e u e0 e1 h
  have k : |Q y u| ≤ 2 * C y := by
    have := abs_add_le (Q y u - Q y (x y)) (Q y (x y))
    rw [sub_add_cancel] at this
    nlinarith [c3 y, C0 y]
  calc _ = |Q y u * (R y u - R y (x y)) + R y (x y) * (Q y u - Q y (x y))| := by ring_nf
    _ ≤ |Q y u * (R y u - R y (x y))| + |R y (x y) * (Q y u - Q y (x y))| := abs_add_le _ _
    _ ≤ (2 * C y) * (D y * e) + D y * (C y * e) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul k b (abs_nonneg _) (by linarith [C0 y])) (mul_le_mul (d3 y) a (abs_nonneg _) (D0 y))
    _ = _ := by ring

theorem Nr.sum {ι : Type} (t : Finset ι) {Q : ι → S → (A → EV (D + 2)) → ℝ} (h : ∀ i, Nr F x (Q i)) : Nr F x fun y u => ∑ i ∈ t, Q i y u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Nr.con hF (cls_zero hF)
  | insert i t hi ih => simp only [Finset.sum_insert hi]; exact Nr.add hF (h i) ih

theorem Nr.prod {ι : Type} (t : Finset ι) {Q : ι → S → (A → EV (D + 2)) → ℝ} (h : ∀ i, Nr F x (Q i)) : Nr F x fun y u => ∏ i ∈ t, Q i y u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Nr.con hF (cls_one hF)
  | insert i t hi ih => simp only [Finset.prod_insert hi]; exact Nr.mul hF (h i) ih

theorem Nr.det {Q : Fin (D + 2) → Fin (D + 2) → S → (A → EV (D + 2)) → ℝ} (h : ∀ i j, Nr F x (Q i j)) : Nr F x fun y u => Matrix.det (fun i j => Q i j y u : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) := by
  have e : (fun (y : S) (u : A → EV (D + 2)) => Matrix.det (fun i j => Q i j y u : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)) = fun y u => ∑ σ : Equiv.Perm (Fin (D + 2)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Q (σ i) i y u := funext fun y => funext fun u => Matrix.det_apply' _
  rw [e]
  exact Nr.sum hF _ fun σ => Nr.mul hF (Nr.con hF (cls_nat hF _)) (Nr.prod hF _ fun i => h _ _)

/-- finitely many conditions Q > 0 stay true near x, with a distance in the class -/
theorem Nr.pos {ι : Type} [Finite ι] {Q : ι → S → (A → EV (D + 2)) → ℝ} (h : ∀ i, Nr F x (Q i)) (p : ∀ i y, 0 < Q i y (x y)) :
    ∃ δ ∈ F, (∀ y, 0 < δ y) ∧ ∀ y (u : A → EV (D + 2)), (∀ v a, |u v a - x y v a| ≤ δ y) → ∀ i, 0 < Q i y u := by
  choose C c1 c2 c3 c4 using h
  obtain ⟨N, NF, N0, hN⟩ := big hF (a := fun y i => -C i y) (b := fun y i => Q i y (x y)) (fun i => cls_neg hF (c1 i)) c2 fun y i => p i y
  have n1 : ∀ y, 0 < 1 + N y := fun y => by linarith [N0 y]
  refine ⟨fun y => (1 + N y)⁻¹, hF.inv _ (hF.add _ (cls_one hF) _ NF) fun y => (n1 y).ne', fun y => inv_pos.2 (n1 y), fun y u hu i => ?_⟩
  have a := c4 i y _ u (inv_pos.2 (n1 y)).le (inv_le_one_of_one_le₀ (by linarith [N0 y])) hu
  have b := (abs_le.1 a).1
  have d : C i y * (1 + N y)⁻¹ < Q i y (x y) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (n1 y)]; nlinarith [hN y i, p i y]
  linarith

omit hF in
theorem nF_eq {V : Type} [Finite V] (u : V → EV (D + 2)) (Z : Set V) (d v : V) [Fintype (Fin (D + 1) → Z)] :
    nF u Z d ⬝ᵥ u v = ∑ c : Fin (D + 1) → Z, Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u d) : Fin (D + 2) → EV (D + 2)) i j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) * Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u v) : Fin (D + 2) → EV (D + 2)) i j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) := by
  rw [nF_dot]
  exact Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (aF_dot _ _) (aF_dot _ _)

theorem Nr.snoc (xr : ∀ v, CV F fun y => x y v) (c : Fin (D + 1) → A) (d : A) : Nr F x fun _ u => Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u d) : Fin (D + 2) → EV (D + 2)) i j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) := by
  refine Nr.det hF (Q := fun i j _ u => (Fin.snoc (fun k => u (c k)) (u d) : Fin (D + 2) → EV (D + 2)) i j) fun i j => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last]; exact Nr.co hF xr _ _
  · simp only [Fin.snoc_castSucc]; exact Nr.co hF xr _ _

theorem Nr.nF [Finite A] (xr : ∀ v, CV F fun y => x y v) (Z : Set A) (d v : A) : Nr F x fun _ u => nF u Z d ⬝ᵥ u v := by
  classical
  have : Fintype (Fin (D + 1) → Z) := Fintype.ofFinite _
  simp only [nF_eq]
  exact Nr.sum hF _ fun c => Nr.mul hF (Nr.snoc hF xr _ _) (Nr.snoc hF xr _ _)

/-- the forms nF are in the class -/
theorem nF_cls [Finite A] (xr : ∀ v, CV F fun y => x y v) (Z : Set A) (d : A) : CV F fun y => nF (x y) Z d := fun a => by
  classical
  have : Fintype (Fin (D + 1) → Z) := Fintype.ofFinite _
  have ar : ∀ c : Fin (D + 1) → Z, CV F fun y => aF fun k => x y (c k) := fun c i => by
    show (fun y => Matrix.det (fun i' j => (Fin.snoc (fun k => x y (c k)) (Pi.single i 1) : Fin (D + 2) → EV (D + 2)) i' j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)) ∈ F
    refine cls_det hF fun i' j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i'
    · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [cls_one hF, cls_zero hF]
    · simp only [Fin.snoc_castSucc]; exact xr _ j
  have e : (fun y => nF (x y) Z d a) = fun y => ∑ c : Fin (D + 1) → Z, ((aF fun k => x y (c k)) ⬝ᵥ x y d) * (aF fun k => x y (c k)) a := by
    funext y; simp only [nF]; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  rw [e]
  exact PT4.Jl.cls_sum hF _ _ fun c _ => hF.mul _ ((ar c).dot hF (xr d)) _ (ar c a)

end nr

section

variable {A Φ : Type} [Fintype A] [Fintype Φ] {x : A → EV (D + 2)} {l : Φ → EV (D + 2)} {Z : Φ → A → Prop}

theorem pol_ext (P : Pol x l) (H : PU6.HPoly x) (tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) (B : Set A) : Ext x B ↔ ∃ f, B = {v | Z f v} := by
  have E : ∀ f, Ext x {v | Z f v} := fun f => by
    have := Ext.of_extreme H (φ := vd (l f)) (fun h => by
      obtain ⟨i, hi⟩ := P.nz f
      have := congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ (x i)) h
      simp only [vd_apply, LinearMap.zero_apply] at this
      rw [this] at hi; exact lt_irrefl _ hi) (fun u => by rw [vd_apply]; exact P.nn f u) fun D hD => by
        obtain ⟨c, hc⟩ := P.kf f (dv D) fun v hv => by rw [dv_dot]; exact hD v hv
        exact ⟨c, LinearMap.ext fun z => by rw [← dv_dot, hc]; rw [smul_dotProduct]; rfl⟩
    convert this using 1
    ext v; exact (tab f v).symm
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => hf ▸ E f⟩
  obtain ⟨⟨φ, p1, rfl⟩, h2, h3⟩ := h
  obtain ⟨c, c0, hc⟩ := pol_dual P (y := dv φ) fun v => by rw [dv_dot]; exact p1 v
  obtain ⟨u, hu⟩ : ∃ u, φ (x u) ≠ 0 := by by_contra k; push Not at k; exact h2 (Set.eq_univ_of_forall k)
  have val : ∀ v, φ (x v) = ∑ f, c f * (l f ⬝ᵥ x v) := fun v => by rw [← dv_dot, hc, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]
  obtain ⟨f, hf⟩ : ∃ f, c f * (l f ⬝ᵥ x u) ≠ 0 := by by_contra k; push Not at k; exact hu (by rw [val]; exact Finset.sum_eq_zero fun f _ => k f)
  have cf : c f ≠ 0 := fun k => hf (by rw [k, zero_mul])
  have sub : ∀ v, φ (x v) = 0 → l f ⬝ᵥ x v = 0 := fun v hv => by
    rw [val] at hv
    have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (P.nn f v)).1 hv f (Finset.mem_univ f)
    exact (mul_eq_zero.1 this).resolve_left cf
  refine ⟨f, Set.ext fun v => ⟨fun h => (tab f v).1 (sub v h), fun h => ?_⟩⟩
  exact h3 (vd (l f)) (fun u => P.nn f u) (fun u hu => sub u hu) ⟨u, fun k => hf (by rw [show l f ⬝ᵥ x u = 0 from k, mul_zero])⟩ v ((tab f v).2 h)

/-- another list of vertices with the same signs, in lists of rank at most 4, all of rank 5: the same type -/
theorem pol_tab (P : Pol x l) (tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) (d : Φ → A) {x' : A → EV (D + 2)} (m1 : ∀ f v, ¬ Z f v → 0 < nF x' {v | Z f v} (d f) ⬝ᵥ x' v)
    (m2 : 0 < ∑ b : Fin (D + 2) → A, (Matrix.det (fun i j => x' (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)) * Matrix.det (fun i j => x' (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ))
    (low : ∀ f, ∃ B : Submodule ℝ (EV (D + 2)), (∀ v, Z f v → x' v ∈ B) ∧ finrank ℝ B ≤ D + 1) :
    Pol x' (fun f => nF x' {v | Z f v} (d f)) ∧ ∀ f v, nF x' {v | Z f v} (d f) ⬝ᵥ x' v = 0 ↔ Z f v := by
  classical
  have val : ∀ f v, 0 ≤ nF x' {v | Z f v} (d f) ⬝ᵥ x' v ∧ (nF x' {v | Z f v} (d f) ⬝ᵥ x' v = 0 ↔ Z f v) := fun f v => by
    by_cases q : Z f v
    · obtain ⟨A, a1, a2⟩ := low f
      have := nF_low (Z := {v | Z f v}) a1 a2 (d f) (v := v) q
      exact ⟨this.ge, iff_of_true this q⟩
    · exact ⟨(m1 f v q).le, iff_of_false (m1 f v q).ne' q⟩
  have rk5 : finrank ℝ (Submodule.span ℝ (Set.range x')) = D + 1 + 1 := by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero m2.ne'
    have hb' : Matrix.det (fun i j => x' (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) ≠ 0 := fun k => hb (by rw [k]; simp)
    have li : LinearIndependent ℝ fun i => x' (b i) := Matrix.linearIndependent_rows_of_det_ne_zero (A := fun i j => x' (b i) j) hb'
    have a1 := finrank_span_eq_card li
    have a2 : finrank ℝ (Submodule.span ℝ (Set.range fun i => x' (b i))) ≤ finrank ℝ (Submodule.span ℝ (Set.range x')) := Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩))
    have a3 := Submodule.finrank_le (Submodule.span ℝ (Set.range x'))
    rw [finrank_fin_fun] at a3
    rw [a1, Fintype.card_fin] at a2; omega
  obtain ⟨w, C⟩ := Pol.cht P
  have h1 : PU6.IsPolytope w := P.dc.poly C
  obtain ⟨T, c, h2⟩ := C
  have h3 : ∀ B, PT4Fin.IsFacet w B ↔ ∃ f, B = {v | Z f v} := fun B => (ext_x h2 B).trans (pol_ext P (hpoly_x h1 h2) tab B)
  choose fn hfn using fun G : PT4.GConv.Fac w => (h3 G.1).1 G.2
  obtain ⟨w', Ψ, c', b1, -, b3, b4, b5, -⟩ := tableLemma (D + 1) _ w h1 (EV (D + 2)) x' (fun G => vd (nF x' {v | Z (fn G) v} (d (fn G)))) rk5 fun G v => by
    rw [vd_apply]
    refine ⟨(val (fn G) v).1, (val (fn G) v).2.trans ?_⟩
    rw [hfn G]; exact Iff.rfl
  let T' : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2) := LinearMap.linearEquivOfInjective Ψ b3 (by rw [PT4Fin.finrank_Eh, finrank_fin_fun])
  have h2' : ∀ v, 0 < c' v ∧ T' (hom w' v) = c' v • x' v := b4
  have h3' : ∀ B, PT4Fin.IsFacet w' B ↔ ∃ f, B = {v | Z f v} := fun B => (b5 B).trans ⟨?_, ?_⟩
  · refine ⟨pol_of (hpoly_x b1 h2') _ (fun f => {v | Z f v}) (fun f v => (val f v).1) (fun f v => (val f v).2) (fun f => (ext_x h2' _).1 ((h3' _).2 ⟨f, rfl⟩)) (fun f f' k => ?_) fun B hB => ?_, fun f v => (val f v).2⟩
    · exact sub_eq P (f := f') (g := f) fun v hv => (tab f v).2 (by
        have : v ∈ {v | Z f' v} := (tab f' v).1 hv
        rw [← show {v | Z f v} = {v | Z f' v} from k] at this; exact this)
    · obtain ⟨f, hf⟩ := (h3' B).1 ((ext_x h2' B).2 hB); exact ⟨f, hf.symm⟩
  · rintro ⟨G, rfl⟩; exact ⟨fn G, Set.ext fun v => (val (fn G) v).2⟩
  · rintro ⟨f, rfl⟩
    refine ⟨⟨_, (h3 _).2 ⟨f, rfl⟩⟩, ?_⟩
    set G : PT4.GConv.Fac w := ⟨_, (h3 _).2 ⟨f, rfl⟩⟩
    have : {v | Z f v} = {v | Z (fn G) v} := hfn G
    rw [this]; exact Set.ext fun v => (val (fn G) v).2.symm

end

/-- **SMALL CHANGES OF THE VERTICES, IN A CLASS.** A family x with one table; the lists u that agree with x at the marked vertices and are near x have the table, if each facet has rank at most 4 for each such list -/
theorem fam_near {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {A Φ : Type} [Fintype A] [Fintype Φ] {x : S → A → EV (D + 2)} {l : S → Φ → EV (D + 2)} {Z : Φ → A → Prop} (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ Z f v) (xr : ∀ v, CV F fun y => x y v)
    (mk : A → Prop) (low : ∀ y (u : A → EV (D + 2)), (∀ v, mk v → u v = x y v) → ∀ f, ∃ B : Submodule ℝ (EV (D + 2)), (∀ v, Z f v → u v ∈ B) ∧ finrank ℝ B ≤ D + 1) :
    ∃ (d : Φ → A) (δ : S → ℝ), δ ∈ F ∧ (∀ y, 0 < δ y) ∧ ∀ y (u : A → EV (D + 2)), (∀ v, mk v → u v = x y v) → (∀ v a, |u v a - x y v a| ≤ δ y) →
      Pol u (fun f => nF u {v | Z f v} (d f)) ∧ ∀ f v, nF u {v | Z f v} (d f) ⬝ᵥ u v = 0 ↔ Z f v := by
  classical
  let y0 : S := Classical.arbitrary S
  have ex : ∀ f, ∃ d, ¬ Z f d := fun f => by
    obtain ⟨i, hi⟩ := (P y0).nz f; exact ⟨i, fun h => hi.ne' ((tab y0 f i).2 h)⟩
  choose d hd using ex
  let Q : ({p : Φ × A // ¬ Z p.1 p.2} ⊕ Unit) → S → (A → EV (D + 2)) → ℝ := Sum.elim (fun p _ u => nF u {v | Z p.1.1 v} (d p.1.1) ⬝ᵥ u p.1.2)
    fun _ _ u => ∑ b : Fin (D + 2) → A, (Matrix.det (fun i j => u (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)) * Matrix.det (fun i j => u (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)
  have hp : ∀ y, PU6.HPoly (x y) := fun y => by
    obtain ⟨w, C⟩ := Pol.cht (P y)
    have h1 : PU6.IsPolytope w := (P y).dc.poly C
    obtain ⟨T, c, h2⟩ := C
    exact hpoly_x h1 h2
  obtain ⟨δ, δF, δ0, hδ⟩ := Nr.pos hF (Q := Q) (x := x) (by
    rintro (p | p)
    · exact Nr.nF hF xr _ _ _
    · have dt : ∀ b : Fin (D + 2) → A, Nr F x fun _ u => Matrix.det (fun i j => u (b i) j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) := fun b => Nr.det hF (Q := fun i j _ u => u (b i) j) fun i j => Nr.co hF xr _ _
      exact Nr.sum hF _ fun b => Nr.mul hF (dt b) (dt b)) (by
    rintro (p | p) y
    · have := nF_val (hp y) ((pol_ext (P y) (hp y) (tab y) _).2 ⟨p.1.1, rfl⟩) (hd p.1.1) p.1.2
      exact lt_of_le_of_ne this.1 fun k => p.2 (this.2.1 k.symm)
    · obtain ⟨b, hb⟩ := tm_eq (hp y).span
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨b, Finset.mem_univ _, mul_self_pos.2 hb⟩)
  exact ⟨d, δ, δF, δ0, fun y u h1 h2 => pol_tab (P y) (tab y) d (fun f v q => hδ y u h2 (.inl ⟨(f, v), q⟩)) (hδ y u h2 (.inr ())) (low y u h1)⟩

end PT4.Dx
