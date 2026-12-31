/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.RayNames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The normal fan of the polytope p <= 1.
p_A . v_w < p(v_w) for w not in A (global convexity), and = for w in A. This gives `ux_lt` and the table. A form z that is greatest on the points u at u_r is a sum >= 0 of the p_A, A at r (`du_co`, Farkas: a vector x with p_A . x >= 0 for all A at r satisfies z . x >= 0, by `near` at r). Each z has a greatest point u_r, so the cones cover. Two cells st(w), st(w') are separated by u_w - u_w'. The bend of the function at a wall is a positive number, again by `ux_lt`.

Notes on the statements. The fan is in the same R^n (the dual space is identified by the dot product). The class F enters only by v_w / p(v_w), a quotient in the class.

=== STATEMENTS
* `dual`: let (v, C) be a one-table fan with a strictly convex function p that is > 0 at the rays. Then the vectors p_A (A a cell) with the cells st(w) = {A: w in A} (w a ray) are a one-table fan; the points u_w = v_w / p(v_w) are a strictly convex function on it; and u_w . p_A = 1 for A in st(w).
* `ux_lt`, `ux1`: p_A . u_w <= 1, with equality exactly for w in A.
* `st_inj`: st(w) = st(w') only for w = w'.
* `dC`: the cells of the dual fan
* `va`: the value of the function p at w
* `xx`: the dual function
* `mxs`: a sum over a cell, at a form z that is greatest at the vertex r
* `du_co`: a form that is greatest at the vertex r is in the cone over the facet forms at r
-/

/-! # Marked facets exact: normal fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

theorem span_top {n : ℕ} {V : Type} {x : V → EV n} (h : ∀ u : EV n, (∀ i, u ⬝ᵥ x i = 0) → u = 0) : Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra q
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 q) inferInstance
  obtain ⟨u, hu⟩ : ∃ u : EV n, ∀ z, u ⬝ᵥ z = φ z := rep φ
  refine φ0 (LinearMap.ext fun z => ?_)
  rw [← hu, h u fun v => ?_, zero_dotProduct]; rfl
  rw [hu]
  have : φ (x v) ∈ (Submodule.span ℝ (Set.range x)).map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, rfl⟩)
  rwa [hφ, Submodule.mem_bot] at this

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (v : S → W → EV n) (C : Finset (Finset W)) (p : S → Finset W → EV n)

/-- the cells at the ray w -/
def st (w : W) : Finset (Finset W) := C.filter fun A => w ∈ A

theorem mst {C : Finset (Finset W)} {w : W} {A : Finset W} : A ∈ st C w ↔ A ∈ C ∧ w ∈ A := Finset.mem_filter

open Classical in
/-- the cells of the dual fan -/
noncomputable def dC : Finset (Finset (Finset W)) := (univ.filter (Us C)).image (st C)

theorem mdC {C : Finset (Finset W)} {B : Finset (Finset W)} : B ∈ dC C ↔ ∃ w, Us C w ∧ st C w = B := by
  classical
  simp [dC]

open Classical in
/-- a cell at w -/
noncomputable def ce (w : W) : Finset W := if h : Us C w then h.choose else ∅

theorem ce_s {C : Finset (Finset W)} {w : W} (h : Us C w) : ce C w ∈ C ∧ w ∈ ce C w := by
  rw [ce, dif_pos h]; exact h.choose_spec

/-- the value of the function p at w -/
noncomputable def va (y : S) (w : W) : ℝ := p y (ce C w) ⬝ᵥ v y w

/-- the point of the ray w where p = 1: a vertex of the polytope p <= 1 -/
noncomputable def ux (y : S) (w : W) : EV n := (va v C p y w)⁻¹ • v y w

open Classical in
/-- the dual function -/
noncomputable def xx (y : S) (B : Finset (Finset W)) : EV n := if h : ∃ w, Us C w ∧ st C w = B then ux v C p y h.choose else 0

variable {v C p} (hF : FunCls F) (T : TFan F v C) (P : PLf F v C p) (G : SC v C p) (po : ∀ y, ∀ A ∈ C, ∀ w ∈ A, 0 < p y A ⬝ᵥ v y w)

include P in
theorem va_eq (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) : p y A ⬝ᵥ v y w = va v C p y w :=
  have u := ce_s (C := C) ⟨A, hA, hw⟩
  P.ag y A hA _ u.1 w hw u.2

include po in
theorem va_pos (y : S) {w : W} (u : Us C w) : 0 < va v C p y w := po y _ (ce_s u).1 w (ce_s u).2

include T P in
theorem vaF (hF : FunCls F) {w : W} (u : Us C w) : (fun y => va v C p y w) ∈ F := CV.dot hF (P.cv _ (ce_s u).1) (T.xF (ce_s u).1 (ce_s u).2)

include T P po in
theorem uxF (hF : FunCls F) {w : W} (u : Us C w) : CV F fun y => ux v C p y w := CV.smul hF (hF.inv _ (vaF T P hF u) fun y => (va_pos po y u).ne') (T.xF (ce_s u).1 (ce_s u).2)

include P po in
theorem ux1 (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) : p y A ⬝ᵥ ux v C p y w = 1 := by
  rw [ux, dotProduct_smul, va_eq P y hA hw, smul_eq_mul, inv_mul_cancel₀ (va_pos po y ⟨A, hA, hw⟩).ne']

include T P G po in
theorem ux_lt (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (u : Us C w) (hw : w ∉ A) : p y A ⬝ᵥ ux v C p y w < 1 := by
  obtain ⟨B, hB, hw'⟩ := u
  have h := lt_out T P G y hA hB hw' hw
  have h0 := va_pos po y ⟨B, hB, hw'⟩
  rw [va_eq P y hB hw'] at h
  rw [ux, dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ h0]; linarith

include T P G po in
theorem ux_le (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (u : Us C w) : p y A ⬝ᵥ ux v C p y w ≤ 1 := by
  by_cases hw : w ∈ A
  exacts [(ux1 P po y hA hw).le, (ux_lt T P G po y hA u hw).le]

include T P G po in
theorem ux_iff (y : S) {A : Finset W} (hA : A ∈ C) {w : W} (u : Us C w) : p y A ⬝ᵥ ux v C p y w = 1 ↔ w ∈ A :=
  ⟨fun h => by by_contra q; exact absurd h (ux_lt T P G po y hA u q).ne, ux1 P po y hA⟩

include po in
theorem v_ux (y : S) {w : W} (u : Us C w) : v y w = va v C p y w • ux v C p y w := by
  rw [ux, smul_smul, mul_inv_cancel₀ (va_pos po y u).ne', one_smul]

include T P G in
theorem st_inj (y : S) {w w' : W} (u : Us C w) (h : st C w = st C w') : w = w' := by
  by_contra q
  obtain ⟨A, hA, hw⟩ := u
  obtain ⟨D, hD, h1, h2⟩ := sep T P G y hA hw (w := w') (Ne.symm q)
  exact h2 (mst.1 (h ▸ mst.2 ⟨hD, h1⟩)).2

include T P G in
theorem xx_st [Nonempty S] (y : S) {w : W} (u : Us C w) : xx v C p y (st C w) = ux v C p y w := by
  have h : ∃ w', Us C w' ∧ st C w' = st C w := ⟨w, u, rfl⟩
  rw [xx, dif_pos h, st_inj T P G y h.choose_spec.1 h.choose_spec.2]

include T P G po in
/-- a sum over a cell, at a form z that is greatest at the vertex r -/
theorem mxs (y : S) {r : W} {z : EV n} (h : ∀ w, Us C w → z ⬝ᵥ ux v C p y w ≤ z ⬝ᵥ ux v C p y r) {B : Finset W} (hB : B ∈ C) {x : EV n} (k : InS (v y) B x) : 0 ≤ p y B ⬝ᵥ x ∧ z ⬝ᵥ x ≤ (z ⬝ᵥ ux v C p y r) * (p y B ⬝ᵥ x) := by
  obtain ⟨b, b0, bB, rfl⟩ := k
  refine ⟨?_, ?_⟩
  · rw [dotProduct_sum]; refine Finset.sum_nonneg fun w _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 w) (po y B hB w (bB w k)).le
  · rw [dotProduct_sum, dotProduct_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul, zero_mul, mul_zero]
    · have u : Us C w := ⟨B, hB, bB w k⟩
      rw [va_eq P y hB (bB w k)]
      have h1 : z ⬝ᵥ v y w = va v C p y w * (z ⬝ᵥ ux v C p y w) := by
        conv_lhs => rw [v_ux po y u]
        rw [dotProduct_smul, smul_eq_mul]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left (h w u) (mul_nonneg (b0 w) (va_pos po y u).le)
      nlinarith

include T P G po in
/-- a form that is greatest at the vertex r is in the cone over the facet forms at r -/
theorem du_co (y : S) {r : W} (u : Us C r) {z : EV n} (h : ∀ w, Us C w → z ⬝ᵥ ux v C p y w ≤ z ⬝ᵥ ux v C p y r) : InS (p y) (st C r) z := by
  classical
  have ur := u
  obtain ⟨A, hA, hr⟩ := u
  have m0 : 0 ≤ z ⬝ᵥ ux v C p y r := by
    by_contra q; push Not at q
    obtain ⟨B, hB, k⟩ := T.cov y z
    obtain ⟨h1, h2⟩ := mxs T P G po y h hB k
    have h3 : z ⬝ᵥ z ≤ 0 := h2.trans (mul_nonpos_of_nonpos_of_nonneg q.le h1)
    have h4 : z = 0 := dotProduct_self_eq_zero.1 (le_antisymm h3 (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    rw [h4, zero_dotProduct] at q; exact lt_irrefl _ q
  obtain ⟨c, c0, hc⟩ := PT4.Du.farkas (fun B : {B // B ∈ st C r} => p y B.1) (ux v C p y r) (fun B => by rw [dotProduct_comm, ux1 P po y (mst.1 B.2).1 (mst.1 B.2).2]; exact one_pos) z fun g hg => by
    by_contra q; push Not at q
    obtain ⟨N, N0, B, hB, rB, k⟩ := near T P G y hA hr (-g)
    obtain ⟨-, h2⟩ := mxs T P G po y h hB k
    have h3 := hg ⟨B, mst.2 ⟨hB, rB⟩⟩
    have h1 : z ⬝ᵥ v y r = va v C p y r * (z ⬝ᵥ ux v C p y r) := by
      conv_lhs => rw [v_ux po y ur]
      rw [dotProduct_smul, smul_eq_mul]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_neg, dotProduct_neg, va_eq P y hB rB, h1, dotProduct_comm z g, dotProduct_comm (p y B) g] at h2
    have h4 := mul_nonneg m0 h3
    nlinarith
  exact InS.sub.2 ⟨c, c0, hc⟩

include hF T P G po in
/-- THE DUAL FAN: the normal fan of the polytope p <= 1. Its rays are the forms of the cells, its cells are the lists of the cells at one ray -/
theorem dual [Nonempty S] (u0 : ∃ r, Us C r) : TFan F p (dC C) ∧ PLf F p (dC C) (xx v C p) ∧ SC p (dC C) (xx v C p) ∧ ∀ y, ∀ B ∈ dC C, ∀ A ∈ B, xx v C p y B ⬝ᵥ p y A = 1 := by
  classical
  have e1 : ∀ (y : S) {A : Finset W} {w : W}, A ∈ st C w → ux v C p y w ⬝ᵥ p y A = 1 := fun y A w h => by rw [dotProduct_comm]; exact ux1 P po y (mst.1 h).1 (mst.1 h).2
  have key : TFan F p (dC C) := by
    obtain ⟨s, s1, s2, s3, -, -⟩ := tfan_of (F := F) (x := p) (K := {w // Us C w}) (fun k => st C k.1) (fun k A hA => P.cv A (mst.1 hA).1)
      (Φ := fun k => {w // Us C w ∧ w ≠ k.1}) (m := fun k y f => ux v C p y k.1 - ux v C p y f.1) (Z := fun k f A => f.1 ∈ A)
      (fun k f => CV.sub hF (uxF T P po hF k.2) (uxF T P po hF f.2.1))
      (fun y k f A hA => by
        have := ux_le T P G po y (mst.1 hA).1 f.2.1
        rw [sub_dotProduct, e1 y hA, dotProduct_comm]; linarith)
      (fun y k f A hA => by
        rw [sub_dotProduct, e1 y hA, dotProduct_comm (ux v C p y f.1), sub_eq_zero, eq_comm]; exact ux_iff T P G po y (mst.1 hA).1 f.2.1)
      (fun y k => ⟨ux v C p y k.1, fun A hA => by rw [e1 y hA]; exact one_pos⟩)
      (fun y k => span_top fun z hz => by
        obtain ⟨A, hA, hr⟩ := k.2
        have h0 : ∀ D ∈ C, k.1 ∈ D → p y D ⬝ᵥ z = 0 := fun D hD hr' => by rw [dotProduct_comm]; exact hz ⟨D, mst.2 ⟨hD, hr'⟩⟩
        obtain ⟨c, hc⟩ := kst T P G y hA hr (z := z) fun D hD hr' => by rw [h0 D hD hr', h0 A hA hr]
        have := h0 A hA hr
        rw [hc, dotProduct_smul, smul_eq_mul] at this
        rw [hc, (mul_eq_zero.1 this).resolve_right (po y A hA _ hr).ne', zero_smul])
      (fun k f => by
        obtain ⟨y0⟩ := ‹Nonempty S›
        obtain ⟨A, hA, hr⟩ := k.2
        obtain ⟨D, hD, h1, h2⟩ := sep T P G y0 hA hr f.2.2
        exact ⟨D, mst.2 ⟨hD, h1⟩, h2⟩)
      (fun y k z hz => du_co T P G po y k.2 fun w u => by
        by_cases q : w = k.1
        · rw [q]
        · have := hz ⟨w, u, q⟩
          rw [sub_dotProduct, dotProduct_comm, dotProduct_comm (ux v C p y w)] at this; linarith)
      (fun y z => by
        obtain ⟨r, hr, hm⟩ := Finset.exists_max_image (univ.filter (Us C)) (fun w => z ⬝ᵥ ux v C p y w) (by obtain ⟨r, hr⟩ := u0; exact ⟨r, by simpa using hr⟩)
        exact ⟨⟨r, by simpa using hr⟩, du_co T P G po y (by simpa using hr) fun w u => hm w (by simpa using u)⟩)
      (fun y k k' => ⟨ux v C p y k.1 - ux v C p y k'.1, fun A hA => ⟨by
          have := ux_le T P G po y (mst.1 hA).1 k'.2
          rw [sub_dotProduct, e1 y hA, dotProduct_comm]; linarith, by
          rw [sub_dotProduct, e1 y hA, dotProduct_comm (ux v C p y k'.1), sub_eq_zero, eq_comm, ux_iff T P G po y (mst.1 hA).1 k'.2, mst]
          exact ⟨fun h => ⟨(mst.1 hA).1, h⟩, fun h => h.2⟩⟩, fun z h h' => by
          have h1 := h.dot (q := ux v C p y k.1 - ux v C p y k'.1) fun A hA => by
            have := ux_le T P G po y (mst.1 hA).1 k'.2
            rw [sub_dotProduct, e1 y hA, dotProduct_comm]; linarith
          have h2 := h'.dot (q := ux v C p y k'.1 - ux v C p y k.1) fun A hA => by
            have := ux_le T P G po y (mst.1 hA).1 k.2
            rw [sub_dotProduct, e1 y hA, dotProduct_comm]; linarith
          rw [sub_dotProduct] at h1 h2 ⊢; linarith⟩)
      (fun k A hA A' hA' h => by
        obtain ⟨y0⟩ := ‹Nonempty S›
        obtain ⟨t, -, ht⟩ := h y0
        have h1 := e1 y0 hA'
        rw [ht, dotProduct_smul, e1 y0 hA, smul_eq_mul, mul_one] at h1
        refine T.sub_eq y0 (mst.1 hA).1 (mst.1 hA').1 fun w hw => ?_
        refine (ux_iff T P G po y0 (mst.1 hA').1 ⟨A, (mst.1 hA).1, hw⟩).1 ?_
        rw [ht, h1, one_smul]; exact ux1 P po y0 (mst.1 hA).1 hw)
    have es : ∀ k, s k = st C k.1 := fun k => Finset.Subset.antisymm (s1 k) fun A hA => (s2 k A hA).2 fun A' hA' h => by
      obtain ⟨y0⟩ := ‹Nonempty S›
      refine (T.sub_eq y0 (mst.1 hA).1 (mst.1 hA').1 fun w hw => ?_).symm
      by_cases q : w = k.1
      · rw [q]; exact (mst.1 hA').2
      · exact h ⟨w, ⟨A, (mst.1 hA).1, hw⟩, q⟩ hw
    have : univ.image s = dC C := by
      ext B; rw [mdC, Finset.mem_image]
      exact ⟨fun ⟨k, _, h⟩ => ⟨k.1, k.2, by rw [← es, h]⟩, fun ⟨w, u, h⟩ => ⟨⟨w, u⟩, mem_univ _, by rw [es, h]⟩⟩
    rwa [this] at s3
  have e2 : ∀ y, ∀ B ∈ dC C, ∀ A ∈ B, xx v C p y B ⬝ᵥ p y A = 1 := fun y B hB A hA => by
    obtain ⟨w, u, rfl⟩ := mdC.1 hB
    rw [xx_st T P G y u]; exact e1 y hA
  refine ⟨key, ⟨fun B hB => ?_, fun y B hB B' hB' A h h' => by rw [e2 y B hB A h, e2 y B' hB' A h']⟩, fun y B B' hW A h h' => ?_, e2⟩
  · obtain ⟨w, u, rfl⟩ := mdC.1 hB
    have : (fun y => xx v C p y (st C w)) = fun y => ux v C p y w := funext fun y => xx_st T P G y u
    rw [this]; exact uxF T P po hF u
  · rw [Jp_eq, e2 y B' hW.2.1 A h]
    obtain ⟨w', u', e'⟩ := mdC.1 hW.2.1
    obtain ⟨w, u, e⟩ := mdC.1 hW.1
    have hA : A ∈ C := (mst.1 (e' ▸ h)).1
    rw [← e, xx_st T P G y u, dotProduct_comm]
    have := ux_lt T P G po y hA u fun q => h' (e ▸ mst.2 ⟨hA, q⟩)
    linarith

end

end PT4.Cg
