/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Cutface
public import Library.FacetFamilyDim.FromHost
public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.If
public import Library.TwoFacetsJoint.Rigid
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoFacetsJoint.FrameMapDefs
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.Block
public import Library.FacesAnyDim.Glue
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs
public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.WhichLists
public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.FullTurn
public import Library.FacetsJointOnlyIf.Sphere
public import Library.FacetsJointCompact.AllChoices
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointOnlyIf.Pairs
public import Library.MarkedMixCompact.TwoPolygons
public import Library.DisjointFacesFree.FacetLists
public import Library.KeptFace.ParityFlag
public import Library.FacesAnyDim.MarkedFacets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
x_y(w), w in a finite set W, y in a basic set S, vectors of R^n.

A regular list of vectors with one face list is a regular family of cones.
`basis_names`: a strict chain of faces from the empty set to B; take one new name in each step; the forms of the faces show that these names are independent for each y. So the rank of B at y0 is at most its rank at y; exchange the two points. `fam_pol`: the forms are those of the facets, Z a face of rank n - 1; by Cramer's rule they are regular. KEY: if psi >= 0 on the list and psi(z) < 0, some facet form is < 0 at z: take psi with the most zeros; if the zeros have rank < n - 1, some form chi is 0 on them and at z and > 0 at some x_w; psi - s chi has more zeros, for the first s. By KEY with psi = l - eps u, a common zero u of the facet forms is 0; by KEY with psi = the sum of the forms that are 0 at z, minus eps z, the forms that are 0 at z have a common name. The lemma `gen` gives that the list generates.

Notes on the statements. No cited theorem. No compactness.

=== STATEMENTS
* basis_names, fam_pol : A regular list of vectors with one face list is a regular family of cones. x_y(w), w in a finite set W, y in a basic set S, vectors of R^n.
* facet_form : The regular form of a facet
-/

/-! # Two faces meeting: forms

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Fac

export PT4.Dma.C1 (Fc)

end PT4.Fac

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq

open PT4.Dma.C1 (Fc)

open PT4.GConv (Vf rk)

open PT4.Fp (Reg)

section

variable {n : ℕ} {V : Type}

theorem fcv {g : V → EV n} {Z : Set V} : Vf g Z ↔ Fc g Z := by
  constructor
  · rintro ⟨φ, a, b⟩; exact ⟨dv φ, fun v hv => by rw [dv_dot]; exact a v hv, fun v hv => by rw [dv_dot]; exact b v hv⟩
  · rintro ⟨q, a, b⟩; exact ⟨vd q, a, b⟩

theorem basis_names [Finite V] {S : Type} {x : S → V → EV n} (hs : ∀ y y' Z, Fc (x y) Z → Fc (x y') Z) (h0 : ∀ y, Fc (x y) ∅) {B : Set V} (hB : ∀ y, Fc (x y) B) (y0 : S) :
    ∃ u : Fin (rk (x y0) B) → V, (∀ k, u k ∈ B) ∧ (∀ y, LinearIndependent ℝ fun k => x y (u k)) ∧ (∀ y, ∀ v ∈ B, x y v ∈ Submodule.span ℝ (Set.range fun k => x y (u k))) ∧ ∀ y, rk (x y) B = rk (x y0) B := by
  have C : ∀ y1, ∃ u : Fin (rk (x y1) B) → V, (∀ k, u k ∈ B) ∧ ∀ y, LinearIndependent ℝ fun k => x y (u k) := fun y1 => by
    obtain ⟨h, h1, h2⟩ := PT4.Au.chain (fcv.2 (h0 y1)) _ B (fcv.2 (hB y1)) rfl
    have mono : ∀ j i, i ≤ j → j ≤ rk (x y1) B → h i ⊆ h j := fun j => by
      induction j with
      | zero => intro i hi _; rw [Nat.le_zero.1 hi]
      | succ j ih =>
        intro i hi hj
        rcases Nat.lt_or_ge i (j + 1) with k | k
        · exact (ih i (by omega) (by omega)).trans (h2 j (by omega)).2.1.1
        · rw [le_antisymm hi k]
    have ch : ∀ k : Fin (rk (x y1) B), ∃ v, v ∈ h (k.1 + 1) ∧ v ∉ h k.1 := fun k => Set.exists_of_ssubset (h2 k.1 k.2).2.1
    choose u u1 u2 using ch
    refine ⟨u, fun k => h1 ▸ mono _ _ (by have := k.2; omega) le_rfl (u1 k), fun y => ?_⟩
    have fo : ∀ k : Fin (rk (x y1) B), Fc (x y) (h k.1) := fun k => hs y1 y _ (fcv.1 (h2 k.1 k.2).1)
    choose q q0 q1 using fo
    exact PT4.Noc.tri_li (q := q) (fun i j hj => q0 i _ (mono i.1 (j.1 + 1) hj (by have := i.2; omega) (u1 j))) fun i => (q1 i _ (u2 i)).ne'
  have le : ∀ y1 y, rk (x y1) B ≤ rk (x y) B := fun y1 y => by
    obtain ⟨u, a, b⟩ := C y1
    have := finrank_span_eq_card (b y)
    rw [Fintype.card_fin] at this
    rw [← this]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨u k, a k, rfl⟩))
  obtain ⟨u, a, b⟩ := C y0
  refine ⟨u, a, b, fun y v hv => ?_, fun y => le_antisymm (le _ _) (le _ _)⟩
  have c := finrank_span_eq_card (b y)
  rw [Fintype.card_fin] at c
  have : Submodule.span ℝ (Set.range fun k => x y (u k)) = Submodule.span ℝ (x y '' B) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨u k, a k, rfl⟩)) (c.trans (le_antisymm (le _ _) (le _ _)))
  rw [this]; exact Submodule.subset_span ⟨v, hv, rfl⟩

end

section

variable {n : ℕ} {W : Type} [Fintype W] {x : W → EV n}

/-- small eps -/
theorem sm {a b : W → ℝ} (h : ∀ w, 0 < a w) : ∃ e : ℝ, 0 < e ∧ ∀ w, 0 < a w - e * b w := by
  have p : ∀ w, 0 ≤ |b w| / a w := fun w => div_nonneg (abs_nonneg _) (h w).le
  have s : 0 < 1 + ∑ w, |b w| / a w := by have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => p w; linarith
  refine ⟨(1 + ∑ w, |b w| / a w)⁻¹, inv_pos.2 s, fun w => ?_⟩
  have k : |b w| / a w < 1 + ∑ w, |b w| / a w := by have := Finset.single_le_sum (fun w _ => p w) (Finset.mem_univ w); linarith
  rw [div_lt_iff₀ (h w)] at k
  rw [sub_pos, inv_mul_lt_iff₀ s]; exact (le_abs_self _).trans_lt k

variable {F : Type} [Fintype F] {m : F → EV n} {T : F → Set W}

/-- KEY -/
theorem key (sp : Submodule.span ℝ (Set.range x) = ⊤) (hm : ∀ f w, 0 ≤ m f ⬝ᵥ x w ∧ (m f ⬝ᵥ x w = 0 ↔ w ∈ T f)) (all : ∀ Z, Fc x Z → rk x Z + 1 = n → ∃ f, T f = Z)
    {ψ z : EV n} (h0 : ∀ w, 0 ≤ ψ ⬝ᵥ x w) (hz : ψ ⬝ᵥ z < 0) : ∃ f, m f ⬝ᵥ z < 0 := by
  classical
  suffices S : ∀ N : ℕ, ∀ ψ : EV n, (∀ w, 0 ≤ ψ ⬝ᵥ x w) → ψ ⬝ᵥ z < 0 → (Finset.univ.filter fun w => ψ ⬝ᵥ x w ≠ 0).card ≤ N → ∃ f, m f ⬝ᵥ z < 0 from S _ ψ h0 hz le_rfl
  intro N
  induction N with
  | zero =>
    intro ψ h0 hz hN
    have k : ∀ w, vd ψ (x w) = 0 := fun w => by
      by_contra q
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 hN)
      exact (Finset.notMem_empty w) (this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ w, q⟩)
    have : z ∈ LinearMap.ker (vd ψ) := (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact k w)) (sp ▸ Submodule.mem_top : z ∈ Submodule.span ℝ (Set.range x))
    exact absurd (show ψ ⬝ᵥ z = 0 from this) hz.ne
  | succ N ih =>
    intro ψ h0 hz hN
    let Z : Set W := {w | ψ ⬝ᵥ x w = 0}
    have fZ : Fc x Z := ⟨ψ, fun _ h => h, fun w h => lt_of_le_of_ne (h0 w) fun q => h q.symm⟩
    have w0 : ∃ w, 0 < ψ ⬝ᵥ x w := by
      by_contra q; push Not at q
      have : z ∈ LinearMap.ker (vd ψ) := (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact le_antisymm (q w) (h0 w))) (sp ▸ Submodule.mem_top : z ∈ Submodule.span ℝ (Set.range x))
      exact absurd (show ψ ⬝ᵥ z = 0 from this) hz.ne
    obtain ⟨w0, hw0⟩ := w0
    have rn : rk x Set.univ = n := by unfold rk; rw [Set.image_univ, sp, finrank_top, Module.finrank_fin_fun]
    have r1 : rk x Z < n := by
      have := PT4.GConv.rk_lt (x := x) (Set.subset_univ Z) (f := vd ψ) (fun _ h => h) (Set.mem_univ w0) hw0.ne'
      rwa [rn] at this
    by_cases r : rk x Z + 1 = n
    · obtain ⟨f, hf⟩ := all Z fZ r
      have hy : ∀ φ : EV n, (∀ w ∈ Z, φ ⬝ᵥ x w = 0) → ∀ c : EV n, c ⬝ᵥ x w0 = 0 → (∀ w ∈ Z, c ⬝ᵥ x w = 0) → c = 0 := fun φ _ c c0 cZ => by
        by_contra q
        have h1 : Submodule.span ℝ (x '' (insert w0 Z)) ≤ LinearMap.ker (vd c) := Submodule.span_le.2 (by rintro _ ⟨w, hw | hw, rfl⟩; exacts [hw ▸ c0, cZ w hw])
        have h2 : rk x Z < rk x (insert w0 Z) := PT4.GConv.rk_lt (Set.subset_insert _ _) (f := vd ψ) (fun _ h => h) (Set.mem_insert _ _) hw0.ne'
        have h3 := Submodule.finrank_mono h1
        have h4 : finrank ℝ (LinearMap.ker (vd c)) < n := by
          have := Submodule.finrank_lt (s := LinearMap.ker (vd c)) (fun k => q (dotProduct_self_eq_zero.1 (show c ∈ LinearMap.ker (vd c) from k ▸ Submodule.mem_top)))
          rwa [Module.finrank_fin_fun] at this
        unfold rk at h2 r; omega
      have w1 : 0 < m f ⬝ᵥ x w0 := lt_of_le_of_ne (hm f w0).1 fun q => hw0.ne' (show w0 ∈ Z from hf ▸ (hm f w0).2.1 q.symm)
      have e := hy ψ (fun _ h => h) ((ψ ⬝ᵥ x w0) • m f - (m f ⬝ᵥ x w0) • ψ) (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring)
        fun w hw => by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, (hm f w).2.2 (hf ▸ hw), show ψ ⬝ᵥ x w = 0 from hw]; simp
      refine ⟨f, ?_⟩
      have e' := congrArg (fun c => c ⬝ᵥ z) e
      simp only [sub_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at e'
      have a : (ψ ⬝ᵥ x w0) * (m f ⬝ᵥ z) < 0 := by have := mul_neg_of_pos_of_neg w1 hz; linarith
      exact (pos_iff_neg_of_mul_neg a).1 hw0
    · have lt : Submodule.span ℝ (insert z (x '' Z)) < ⊤ := by
        refine lt_top_iff_ne_top.2 fun q => ?_
        have h1 : finrank ℝ (Submodule.span ℝ (insert z (x '' Z))) ≤ rk x Z + 1 := by
          rw [Submodule.span_insert]
          refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
          have : finrank ℝ (Submodule.span ℝ {z}) ≤ 1 := (finrank_span_le_card ({z} : Set (EV n))).trans (by simp)
          unfold rk; omega
        rw [q, finrank_top, Module.finrank_fin_fun] at h1; omega
      obtain ⟨φ, p0, p1⟩ := Submodule.exists_le_ker_of_lt_top _ lt
      have ex : ∃ χ : EV n, χ ⬝ᵥ z = 0 ∧ (∀ w ∈ Z, χ ⬝ᵥ x w = 0) ∧ ∃ w, 0 < χ ⬝ᵥ x w := by
        have a1 : dv φ ⬝ᵥ z = 0 := by rw [dv_dot]; exact p1 (Submodule.subset_span (Set.mem_insert _ _))
        have a2 : ∀ w ∈ Z, dv φ ⬝ᵥ x w = 0 := fun w hw => by rw [dv_dot]; exact p1 (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩))
        have a3 : ∃ w, dv φ ⬝ᵥ x w ≠ 0 := by
          by_contra q; push Not at q
          refine p0 (LinearMap.ext fun u => ?_)
          exact (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; show φ (x w) = 0; rw [← dv_dot]; exact q w) : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker φ) (sp ▸ Submodule.mem_top)
        obtain ⟨w, hw⟩ := a3
        rcases lt_or_gt_of_ne hw with q | q
        · exact ⟨-dv φ, by rw [neg_dotProduct, a1, neg_zero], fun w hw => by rw [neg_dotProduct, a2 w hw, neg_zero], w, by rw [neg_dotProduct]; linarith⟩
        · exact ⟨dv φ, a1, a2, w, q⟩
      obtain ⟨χ, c1, c2, c3⟩ := ex
      obtain ⟨s, s0, h1, p, h2, h3⟩ := step h0 (fun w hw => lt_of_le_of_ne (h0 w) fun q => hw.ne' (c2 w q.symm)) c3
      have e : ∀ u, (ψ - s • χ) ⬝ᵥ u = ψ ⬝ᵥ u - s * (χ ⬝ᵥ u) := fun u => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      refine ih (ψ - s • χ) (fun w => by rw [e]; exact h1 w) (by rw [e, c1, mul_zero, sub_zero]; exact hz) (Nat.lt_succ_iff.1 ((Finset.card_lt_card ?_).trans_le hN))
      rw [Finset.ssubset_iff_of_subset fun w hw => ?_]
      · refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, fun q => h2.ne' (c2 p q)⟩, fun q => (Finset.mem_filter.1 q).2 (by rw [e]; exact h3)⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ w, fun q => (Finset.mem_filter.1 hw).2 ?_⟩
        rw [e, q, c2 w q, mul_zero, sub_zero]

theorem fc_lst [Nonempty W] (sp : Submodule.span ℝ (Set.range x) = ⊤) (e0 : Fc x ∅) (hm : ∀ f w, 0 ≤ m f ⬝ᵥ x w ∧ (m f ⬝ᵥ x w = 0 ↔ w ∈ T f)) (all : ∀ Z, Fc x Z → rk x Z + 1 = n → ∃ f, T f = Z) (nz : ∀ f, ∃ w, w ∉ T f) : Lst x m fun f w => w ∈ T f := by
  classical
  obtain ⟨l, -, hl⟩ := e0
  have lp : ∀ w, 0 < l ⬝ᵥ x w := fun w => hl w fun h => h
  have K := fun {ψ z : EV n} => key (ψ := ψ) (z := z) sp hm all
  have neg : ∀ {ψ z : EV n}, z ≠ 0 → (∀ w, 0 < ψ ⬝ᵥ x w) → ψ ⬝ᵥ z ≤ 0 → ∃ f, m f ⬝ᵥ z < 0 := fun {ψ z} z0 h h' => by
    obtain ⟨e, e1, e2⟩ := sm (b := fun w => z ⬝ᵥ x w) h
    have d : ∀ u, (ψ - e • z) ⬝ᵥ u = ψ ⬝ᵥ u - e * (z ⬝ᵥ u) := fun u => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    refine K (ψ := ψ - e • z) (fun w => by rw [d]; exact (e2 w).le) ?_
    have : 0 < z ⬝ᵥ z := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)) fun q => z0 (dotProduct_self_eq_zero.1 q.symm)
    rw [d]; have := mul_pos e1 this; linarith
  have pt : ∀ z, (∀ f, m f ⬝ᵥ z = 0) → z = 0 := fun z hz => by
    by_contra q
    rcases le_total (l ⬝ᵥ z) 0 with k | k
    · obtain ⟨f, hf⟩ := neg q lp k; exact hf.ne (hz f)
    · obtain ⟨f, hf⟩ := neg (z := -z) (neg_ne_zero.2 q) lp (by rw [dotProduct_neg]; linarith)
      rw [dotProduct_neg, hz f, neg_zero] at hf; exact lt_irrefl _ hf
  have x0 : ∀ w, x w ≠ 0 := fun w q => by have := lp w; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
  refine ⟨fun f w => (hm f w).1, fun f w => (hm f w).2, ⟨l, lp⟩, sp, nz, gen pt (fun w f => (hm f w).1) fun z z0 hz => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, ∀ f, m f ⬝ᵥ z = 0 → m f ⬝ᵥ x w = 0 := by
    by_contra q; push Not at q
    let ψ : EV n := ∑ f, if m f ⬝ᵥ z = 0 then m f else 0
    have d : ∀ u, ψ ⬝ᵥ u = ∑ f, if m f ⬝ᵥ z = 0 then m f ⬝ᵥ u else 0 := fun u => by
      simp only [ψ]; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
    obtain ⟨f, hf⟩ := neg (ψ := ψ) z0 (fun w => by
      obtain ⟨f, f1, f2⟩ := q w
      rw [d]
      refine Finset.sum_pos' (fun f _ => by split_ifs; exacts [(hm f w).1, le_rfl]) ⟨f, Finset.mem_univ f, ?_⟩
      rw [ite_eq_left f1]; exact lt_of_le_of_ne (hm f w).1 f2.symm) (by rw [d]; exact (Finset.sum_eq_zero fun f _ => by split_ifs with k; exacts [k, rfl]).le)
    exact absurd (hz f) (not_le.2 hf)
  refine ⟨w, hw, ?_⟩
  by_contra q; push Not at q
  exact x0 w (pt _ fun f => le_antisymm (q f) (hm f w).1)

end

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {W : Type} [Fintype W] [Nonempty W] {x : Basic E H → W → EV n} {L : Set (Set W)}

/-- the regular form of a facet -/
theorem facet_form (xr : ∀ w k, Reg E H fun y => x y w k) (ls : ∀ y Z, Fc (x y) Z ↔ Z ∈ L) (e0 : ∅ ∈ L) (y0 : Basic E H) {B : Set W} (hB : B ∈ L) (hr : rk (x y0) B + 1 = n) {w0 : W} (h0 : w0 ∉ B) :
    ∃ q : Basic E H → EV n, (∀ k, Reg E H fun y => q y k) ∧ ∀ y w, 0 ≤ q y ⬝ᵥ x y w ∧ (q y ⬝ᵥ x y w = 0 ↔ w ∈ B) := by
  obtain ⟨u, u1, u2, u3, -⟩ := basis_names (x := x) (fun y y' Z h => (ls y' Z).2 ((ls y Z).1 h)) (fun y => (ls y _).2 e0) (fun y => (ls y _).2 hB) y0
  let c : Fin n → W := fun i => (Fin.cons w0 u : Fin (rk (x y0) B + 1) → W) (Fin.cast hr.symm i)
  let A : Basic E H → Matrix (Fin n) (Fin n) ℝ := fun y => Matrix.of fun i => x y (c i)
  have li : ∀ y, LinearIndependent ℝ (fun i => x y (c i)) := fun y => by
    have a : LinearIndependent ℝ (Fin.cons (x y w0) fun k => x y (u k) : Fin (rk (x y0) B + 1) → EV n) := by
      rw [linearIndependent_finCons]
      refine ⟨u2 y, fun k => ?_⟩
      obtain ⟨q, q0, q1⟩ := (ls y B).2 hB
      exact (q1 w0 h0).ne' ((Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact q0 _ (u1 k)) : Submodule.span ℝ (Set.range fun k => x y (u k)) ≤ LinearMap.ker (vd q)) k)
    have := a.comp (Fin.cast hr.symm) (Fin.cast_injective _)
    have e : (fun i => x y (c i)) = (Fin.cons (x y w0) fun k => x y (u k) : Fin (rk (x y0) B + 1) → EV n) ∘ Fin.cast hr.symm := funext fun i => ?_
    · rw [e]; exact this
    show x y (c i) = (Fin.cons (x y w0) fun k => x y (u k) : Fin (rk (x y0) B + 1) → EV n) (Fin.cast hr.symm i)
    simp only [c]
    refine Fin.cases ?_ (fun k => ?_) (Fin.cast hr.symm i) <;> simp
  have d : ∀ y, (A y).det ≠ 0 := fun y => ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (show LinearIndependent ℝ (A y).row from li y))).ne_zero
  let i0 : Fin n := Fin.cast hr 0
  let q : Basic E H → EV n := fun y => PT4.Pa.iv (A y) *ᵥ Pi.single i0 1
  have hq : ∀ y i, q y ⬝ᵥ x y (c i) = (Pi.single i0 1 : EV n) i := fun y i => by
    have : A y *ᵥ q y = Pi.single i0 1 := by simp only [q]; rw [Matrix.mulVec_mulVec, PT4.Pa.mul_iv (d y), Matrix.one_mulVec]
    rw [dotProduct_comm]; exact congrFun this i
  have q1 : ∀ y, q y ⬝ᵥ x y w0 = 1 := fun y => by have := hq y i0; simpa [c, i0] using this
  have q2 : ∀ y k, q y ⬝ᵥ x y (u k) = 0 := fun y k => by
    have := hq y (Fin.cast hr k.succ)
    rw [Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero k (Fin.cast_injective _ h))] at this
    simpa [c] using this
  refine ⟨q, fun k => PT4.Fa.Reg.dot (fun j => PT4.Fa.Reg.iv (fun i j => xr (c i) j) d k j) fun j => ?_, fun y w => ?_⟩
  · rw [show (fun _ : Basic E H => (Pi.single i0 1 : EV n) j) = fun _ => if j = i0 then (1 : ℝ) else 0 from funext fun _ => by rw [Pi.single_apply]]
    split_ifs; exacts [PT4.Fa.Reg.one, PT4.Fa.Reg.zero]
  · have z : ∀ w ∈ B, q y ⬝ᵥ x y w = 0 := fun w hw => (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact q2 y k) : Submodule.span ℝ (Set.range fun k => x y (u k)) ≤ LinearMap.ker (vd (q y))) (u3 y w hw)
    obtain ⟨p, p0, p1⟩ := (ls y B).2 hB
    -- p is a positive multiple of q
    have e : p = (p ⬝ᵥ x y w0) • q y := by
      have h : A y *ᵥ (p - (p ⬝ᵥ x y w0) • q y) = 0 := funext fun i => by
        show x y (c i) ⬝ᵥ _ = 0
        rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, hq]
        obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast hr j := ⟨Fin.cast hr.symm i, by simp⟩
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [c, i0]
        · rw [Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero k (Fin.cast_injective _ h))]
          simp only [c, Fin.cast_cast, Fin.cast_eq_self, Fin.cons_succ]
          rw [p0 _ (u1 k)]; simp
      have := congrArg (fun v => PT4.Pa.iv (A y) *ᵥ v) h
      simp only [Matrix.mulVec_mulVec, PT4.Pa.iv_mul (d y), Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact sub_eq_zero.1 this
    by_cases hw : w ∈ B
    · rw [z w hw]; exact ⟨le_rfl, iff_of_true rfl hw⟩
    · have a := p1 w hw
      rw [e, smul_dotProduct, smul_eq_mul] at a
      have b := (mul_pos_iff_of_pos_left (p1 w0 h0)).1 a
      exact ⟨b.le, iff_of_false b.ne' hw⟩

theorem fam_pol (xr : ∀ w k, Reg E H fun y => x y w k) (y0 : Basic E H) (sp : ∀ y, Submodule.span ℝ (Set.range (x y)) = ⊤) (ls : ∀ y Z, Fc (x y) Z ↔ Z ∈ L) (e0 : ∅ ∈ L) (e1 : ∀ w, {w} ∈ L) :
    ∃ (Φ : Type) (_ : Fintype Φ) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop), (∀ y, Pol (x y) (l y)) ∧ (∀ y f w, l y f ⬝ᵥ x y w = 0 ↔ Z f w) ∧ (∀ f k, Reg E H fun y => l y f k) ∧
      ∀ B ∈ L, ∀ w, w ∉ B → ∃ f, (∀ b ∈ B, Z f b) ∧ ¬ Z f w := by
  classical
  have rn : ∀ y, rk (x y) Set.univ = n := fun y => by unfold rk; rw [Set.image_univ, sp, finrank_top, Module.finrank_fin_fun]
  let Φ : Type := {Z : Set W // Z ∈ L ∧ rk (x y0) Z + 1 = n}
  haveI : Fintype Φ := Fintype.ofFinite _
  have pr : ∀ f : Φ, ∃ w, w ∉ f.1 := fun f => by
    by_contra q; push Not at q
    have := f.2.2; rw [Set.eq_univ_iff_forall.2 q, rn] at this; omega
  have ff := fun f : Φ => facet_form xr ls e0 y0 f.2.1 f.2.2 (pr f).choose_spec
  choose l lr hl using ff
  have rc : ∀ Z ∈ L, ∀ y, rk (x y) Z = rk (x y0) Z := fun Z hZ => by
    obtain ⟨u, -, -, -, h⟩ := basis_names (x := x) (fun y y' Z h => (ls y' Z).2 ((ls y Z).1 h)) (fun y => (ls y _).2 e0) (fun y => (ls y _).2 hZ) y0
    exact h
  have P : ∀ y, Lst (x y) (fun f => l f y) fun (f : Φ) w => w ∈ f.1 := fun y =>
    fc_lst (sp y) ((ls y _).2 e0) (fun f w => hl f y w) (fun Z h r => ⟨⟨Z, (ls y Z).1 h, by rw [← rc Z ((ls y Z).1 h) y]; exact r⟩, rfl⟩) pr
  have cl : ∀ B ∈ L, ∀ w, w ∉ B → ∃ f : Φ, (∀ b ∈ B, b ∈ f.1) ∧ w ∉ f.1 := fun B hB w hw => by
    obtain ⟨q, q0, q1⟩ := (ls y0 B).2 hB
    by_contra k; push Not at k
    refine (q1 w hw).ne' ((P y0).face (ψ := q) (fun v => ?_) fun f hf => k f fun b hb => hf b (q0 b hb))
    by_cases hv : v ∈ B; exacts [(q0 v hv).ge, (q1 v hv).le]
  have mv : ∀ w, Mx (fun (w : W) (f : Φ) => w ∈ f.1) w := fun w w' h f hf => by
    by_cases q : w' = w
    · rw [← q]; exact hf
    · obtain ⟨f', a, b⟩ := cl _ (e1 w) w' q
      exact (b (h f' (a w rfl))).elim
  have mf : ∀ f : Φ, Mx (fun (f : Φ) (w : W) => w ∈ f.1) f := fun f f' h w hw => by
    by_contra q
    obtain ⟨p, p0, p1⟩ := (ls y0 f.1).2 f.2.1
    have r1 := PT4.GConv.rk_lt (x := x y0) (show f.1 ⊆ f'.1 from h) (f := vd p) p0 hw (p1 w q).ne'
    have := f.2.2; have := f'.2.2; omega
  refine ⟨Φ, inferInstance, fun y f => l f y, fun f w => w ∈ f.1, fun y => ?_, fun y f w => (hl f y w).2, lr, cl⟩
  have Q := (P y).pol (A := Finset.univ) (B := Finset.univ) (fun w _ => mv w) (fun w _ => ⟨w, Finset.mem_univ w, fun _ => Iff.rfl⟩)
    (fun w _ w' _ h => by
      by_contra q
      obtain ⟨f, a, b⟩ := cl _ (e1 w) w' (fun k => q (Eq.symm k))
      exact b ((h f).1 (a w rfl)))
    (fun f _ => mf f) (fun f _ => ⟨f, Finset.mem_univ f, fun _ => Iff.rfl⟩) fun f _ f' _ h => Subtype.ext (Set.ext h)
  exact PT4.Dma.pol_rn Q (Equiv.subtypeUnivEquiv fun w => Finset.mem_univ w).symm (Equiv.subtypeUnivEquiv fun f => Finset.mem_univ f).symm

end

end PT4.Fac
