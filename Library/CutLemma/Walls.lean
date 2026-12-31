/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Chambers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Rays, spans and walls of a one-table fan.
Use the separating form of two cells. For `opp`: if a ray of the second cell were strictly on the first side, a point near an inner point of the wall would be in both cells and not in the wall. For `dual`: an unmarked ray is not in the span of the other rays, so one facet has all other rays; its form divided by its value at the ray is in F.

Notes on the statements. Standard facts on complete fans, proved here from the four clauses of `TFan`.

=== STATEMENTS
* `supp`, `mem_of`, `inj`: a vector of a cell uses only rays of this cell; two names never give one ray.
* `opp`: the two cells at a wall lie on two sides.
* `dual`: an unmarked ray of a C-simplicial cell has a dual form in the class F.
* `TFan.supp`: a vector of the cone A' that is a sum of rays of A has all its rays in A'
* `TFan.inj`: two names never give one ray
* `TFan.fac'`: the wall form of two different cells is not 0
* `two_on'`: a form that is 0 on a space of dimension n - 1 is a multiple of each other such form that is not 0
* `TFan.opp`: the two cells of a wall are on two sides of it
* `TFan.dual`: THE DUAL FORM of an unmarked ray of a cell, in the class F
-/

/-! # Cut lemma: walls

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

/-! ## Facts on a one-table fan -/
theorem TFan.xF (T : TFan F v C) {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) : CV F fun y => v y w := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA; exact H.xr ⟨w, hw⟩

theorem TFan.span (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) : Submodule.span ℝ (Set.range fun w : {w // w ∈ A} => v y w.1) = ⊤ := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA; exact pol_span (H.pol y)

theorem TFan.ext (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) {q q' : EV n} (h : ∀ w ∈ A, q ⬝ᵥ v y w = q' ⬝ᵥ v y w) : q = q' := by
  refine dotProduct_eq _ _ fun z => ?_
  have hz : z ∈ Submodule.span ℝ (Set.range fun w : {w // w ∈ A} => v y w.1) := T.span y hA ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact h w.1 w.2
  | zero => rw [dotProduct_zero, dotProduct_zero]
  | add x y _ _ h1 h2 => rw [dotProduct_add, dotProduct_add, h1, h2]
  | smul t x _ h1 => rw [dotProduct_smul, dotProduct_smul, h1]

theorem TFan.pos (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) : ∃ l : EV n, ∀ w ∈ A, 0 < l ⬝ᵥ v y w := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA; obtain ⟨l, hl⟩ := (H.pol y).pos; exact ⟨l, fun w hw => hl ⟨w, hw⟩⟩

/-- a vector of the cone A' that is a sum of rays of A has all its rays in A' -/
theorem TFan.supp (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {b : W → ℝ} (b0 : ∀ w, 0 ≤ b w) (bA : ∀ w, b w ≠ 0 → w ∈ A) (h : InS (v y) A' (∑ w, b w • v y w)) : ∀ w, b w ≠ 0 → w ∈ A' := by
  obtain ⟨q, hq⟩ := T.fac y A hA A' hA'
  obtain ⟨b', b0', bA', e⟩ := T.ftf y A hA A' hA' _ ⟨b, b0, bA, rfl⟩ h
  have z : q ⬝ᵥ ∑ w, b w • v y w = 0 := by
    rw [e, dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases k : b' w = 0
    · rw [k, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, (hq w (Finset.mem_inter.1 (bA' w k)).1).2.2 (Finset.mem_inter.1 (bA' w k)).2, smul_zero]
  rw [dotProduct_sum] at z
  intro w k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 w) (hq w (bA w k)).1).1 z w (mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (hq w (bA w k)).2.1 ((mul_eq_zero.1 this).resolve_left k)

theorem TFan.mem_of (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {w : W} (hw : w ∈ A) (h : InS (v y) A' (v y w)) : w ∈ A' :=
  T.supp y hA hA' (b := fun w' => if w' = w then 1 else 0) (fun w' => by split_ifs <;> norm_num) (fun w' q => by by_contra k; exact q (ite_eq_right fun r : w' = w => k (r ▸ hw))) (by simpa using h) w (by simp)

/-- two names never give one ray -/
theorem TFan.inj (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {w w' : W} (hw : w ∈ A) (hw' : w' ∈ A') {t : ℝ} (t0 : 0 < t) (e : v y w' = t • v y w) : w' = w := by
  have h : w ∈ A' := T.mem_of y hA hA' hw (by
    have : v y w = t⁻¹ • v y w' := by rw [e, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    rw [this]; exact (InS.ray hw').smul (inv_pos.2 t0).le)
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A' hA'
  exact congrArg Subtype.val ((H.pol y).iv ⟨w, h⟩ ⟨w', hw'⟩ t e)

/-- the wall form of two different cells is not 0 -/
theorem TFan.fac' (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (ne : A ≠ A') : ∃ q : EV n, q ≠ 0 ∧ (∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ A')) ∧ ∃ w ∈ A, 0 < q ⬝ᵥ v y w := by
  have sub : ∀ {A A' : Finset W}, A ∈ C → A' ∈ C → A ⊆ A' → A = A' := fun {A A'} hA hA' h => by
    obtain ⟨q, hq⟩ := T.fac y A' hA' A hA
    have : q = 0 := T.ext y hA fun w hw => by rw [(hq w (h hw)).2.2 hw, zero_dotProduct]
    exact Finset.Subset.antisymm h fun w hw => (hq w hw).2.1 (by rw [this, zero_dotProduct])
  obtain ⟨q, hq⟩ := T.fac y A hA A' hA'
  obtain ⟨w, hw, k⟩ : ∃ w ∈ A, w ∉ A' := by by_contra r; push Not at r; exact ne (sub hA hA' r)
  have p : 0 < q ⬝ᵥ v y w := lt_of_le_of_ne (hq w hw).1 fun r => k ((hq w hw).2.1 r.symm)
  exact ⟨q, fun r => by rw [r, zero_dotProduct] at p; exact lt_irrefl _ p, hq, w, hw, p⟩

/-- a form that is 0 on a space of dimension n - 1 is a multiple of each other such form that is not 0 -/
theorem two_on' {T : Submodule ℝ (EV n)} (h4 : finrank ℝ T + 1 = n) {g g' : EV n} (g0 : g ≠ 0) (h : ∀ z ∈ T, g ⬝ᵥ z = 0) (h' : ∀ z ∈ T, g' ⬝ᵥ z = 0) : ∃ c : ℝ, g' = c • g := by
  have gg : g ⬝ᵥ g ≠ 0 := fun q => g0 (dotProduct_self_eq_zero.1 q)
  have le : T ≤ LinearMap.ker (vd g) := fun z hz => h z hz
  have lt : finrank ℝ (LinearMap.ker (vd g)) < n := by
    have := Submodule.finrank_lt (s := LinearMap.ker (vd g)) fun q => gg (show vd g g = 0 from LinearMap.mem_ker.1 (q ▸ Submodule.mem_top))
    rwa [finrank_fin_fun] at this
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  refine ⟨(g' ⬝ᵥ g) / (g ⬝ᵥ g), dotProduct_eq _ _ fun z => ?_⟩
  have k : z - ((g ⬝ᵥ z) / (g ⬝ᵥ g)) • g ∈ T := by
    rw [eq]; show g ⬝ᵥ _ = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ gg, sub_self]
  have := h' _ k
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  rw [smul_dotProduct, smul_eq_mul]; linear_combination this

/-- the two cells of a wall are on two sides of it -/
theorem TFan.opp (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (rk : finrank ℝ (Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'})) + 1 = n) {q : EV n} (q0 : q ≠ 0)
    (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ A')) {w : W} (hw : w ∈ A') : q ⬝ᵥ v y w ≤ 0 := by
  by_contra k; push Not at k
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  have P := H.pol y
  let h0 : EV n := ∑ b ∈ A ∩ A', v y b
  have onT : ∀ g : EV n, (∀ b ∈ A, b ∈ A' → g ⬝ᵥ v y b = 0) → ∀ z ∈ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}), g ⬝ᵥ z = 0 := fun g hg z hz =>
    (Submodule.span_le.2 (by rintro _ ⟨b, hb, rfl⟩; exact hg b hb.1 hb.2) : _ ≤ LinearMap.ker (vd g)) hz
  have qT := onT q fun b hb hb' => (hq b hb).2.2 hb'
  have m0 : ∀ f, 0 ≤ m y f ⬝ᵥ h0 := fun f => by
    show 0 ≤ m y f ⬝ᵥ ∑ b ∈ A ∩ A', v y b
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun b hb => P.nn f ⟨b, (Finset.mem_inter.1 hb).1⟩
  have m1 : ∀ f, m y f ⬝ᵥ h0 = 0 → 0 < m y f ⬝ᵥ v y w := fun f hf => by
    have : ∀ b ∈ A ∩ A', m y f ⬝ᵥ v y b = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => P.nn f ⟨b, (Finset.mem_inter.1 hb).1⟩).1 (by rw [← dotProduct_sum]; exact hf)
    obtain ⟨t, ht⟩ := two_on' rk q0 qT (onT (m y f) fun b hb hb' => this b (Finset.mem_inter.2 ⟨hb, hb'⟩))
    obtain ⟨b, hb⟩ := P.nz f
    rw [ht, smul_dotProduct, smul_eq_mul] at hb ⊢
    exact mul_pos (pos_of_mul_pos_left hb (hq b.1 b.2).1) k
  obtain ⟨t, t0, ht⟩ := fin_small (ι := {f // m y f ⬝ᵥ h0 ≠ 0}) (a := fun f => m y f.1 ⬝ᵥ h0) (b := fun f => -(m y f.1 ⬝ᵥ v y w)) fun f => lt_of_le_of_ne (m0 f.1) f.2.symm
  have i1 : InS (v y) A (h0 + t • v y w) := InS.sub.2 ((H.pol y).comp _ fun f => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases r : m y f ⬝ᵥ h0 = 0
    · rw [r, zero_add]; exact (mul_pos t0 (m1 f r)).le
    · have := ht ⟨f, r⟩; dsimp only at this; linarith)
  have i2 : InS (v y) A' (h0 + t • v y w) := (InS.sum _ fun b hb => InS.ray (Finset.mem_inter.1 hb).2).add ((InS.ray hw).smul t0.le)
  obtain ⟨b, -, b1, e⟩ := T.ftf y A hA A' hA' _ i1 i2
  have z1 : q ⬝ᵥ (h0 + t • v y w) = 0 := by
    rw [e, dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases k : b w = 0
    · rw [k, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, (hq w (Finset.mem_inter.1 (b1 w k)).1).2.2 (Finset.mem_inter.1 (b1 w k)).2, smul_zero]
  have z2 : q ⬝ᵥ h0 = 0 := by
    show q ⬝ᵥ ∑ b ∈ A ∩ A', v y b = 0
    rw [dotProduct_sum]; exact Finset.sum_eq_zero fun b hb => (hq b (Finset.mem_inter.1 hb).1).2.2 (Finset.mem_inter.1 hb).2
  rw [dotProduct_add, z2, zero_add, dotProduct_smul, smul_eq_mul] at z1
  exact (mul_pos t0 k).ne' z1

variable {J : Type} {c : J → Finset W}

/-- THE DUAL FORM of an unmarked ray of a cell, in the class F -/
theorem TFan.dual (hF : FunCls F) (T : TFan F v C) (Q : CSi v C c) (y0 : S) {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) (um : ∀ j, w ∉ c j) : ∃ d : S → EV n, CV F d ∧ ∀ y, ∀ w' ∈ A, d y ⬝ᵥ v y w' = if w' = w then 1 else 0 := by
  classical
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  have P := H.pol y0
  -- v_w is not in the span of the other rays
  have ns : v y0 w ∉ Submodule.span ℝ (Set.range fun w' : {w' // w' ∈ A.erase w} => v y0 w'.1) := fun h => by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    let β : W → ℝ := fun w' => if h : w' ∈ A.erase w then b ⟨w', h⟩ else if w' = w then -1 else 0
    have := (Q A hA).2 y0 β (fun w' q => by
      by_contra k
      exact q (by have k1 : w' ∉ A.erase w := fun r => k (Finset.mem_of_mem_erase r); have k2 : w' ≠ w := fun r => k (r ▸ hw); show (if h : w' ∈ A.erase w then b ⟨w', h⟩ else if w' = w then -1 else 0) = 0; rw [dite_eq_right k1, ite_eq_right k2])) (by
      rw [← Finset.sum_subset (Finset.subset_univ A) fun w' _ k => by
        have k1 : w' ∉ A.erase w := fun r => k (Finset.mem_of_mem_erase r); have k2 : w' ≠ w := fun r => k (r ▸ hw); show (if h : w' ∈ A.erase w then b ⟨w', h⟩ else if w' = w then -1 else 0) • v y0 w' = 0; rw [dite_eq_right k1, ite_eq_right k2, zero_smul]]
      rw [← Finset.add_sum_erase A _ hw]
      have e1 : β w = -1 := by simp [β]
      have e2 : ∑ w' ∈ A.erase w, β w' • v y0 w' = v y0 w := by
        rw [← hb, ← Finset.sum_coe_sort]; exact Finset.sum_congr rfl fun w' _ => by show (if h : w'.1 ∈ A.erase w then b ⟨w'.1, h⟩ else if w'.1 = w then -1 else 0) • v y0 w'.1 = _; rw [dite_eq_left w'.2]
      rw [e1, e2, neg_one_smul, neg_add_cancel]) w um
    simp [β] at this
  obtain ⟨φ, φ1, φ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ns inferInstance
  obtain ⟨u, hu⟩ : ∃ u : EV n, ∀ z, u ⬝ᵥ z = φ z := rep φ
  have uz : ∀ w' ∈ A, w' ≠ w → u ⬝ᵥ v y0 w' = 0 := fun w' h k => by
    rw [hu]
    have : φ (v y0 w') ∈ (Submodule.span ℝ (Set.range fun w' : {w' // w' ∈ A.erase w} => v y0 w'.1)).map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨w', Finset.mem_erase.2 ⟨k, h⟩⟩, rfl⟩)
    rwa [φ2, Submodule.mem_bot] at this
  have uw : u ⬝ᵥ v y0 w ≠ 0 := by rw [hu]; exact φ1
  -- a facet form that is 0 at the other rays
  obtain ⟨u', u0', uz', uw'⟩ : ∃ u' : EV n, u' ≠ 0 ∧ (∀ w' ∈ A, w' ≠ w → u' ⬝ᵥ v y0 w' = 0) ∧ 0 < u' ⬝ᵥ v y0 w := by
    refine ⟨(u ⬝ᵥ v y0 w) • u, fun k => ?_, fun w' h k => by rw [smul_dotProduct, uz w' h k, smul_zero], by rw [smul_dotProduct, smul_eq_mul]; exact mul_self_pos.2 uw⟩
    rcases smul_eq_zero.1 k with k | k
    · exact uw k
    · exact uw (by rw [k, zero_dotProduct])
  obtain ⟨f, -, hf⟩ := up2 (fun f w => P.nn f w) (fun f w => H.tab y0 f w) (pol_span P) P.comp u0' fun w' => by
    rw [dotProduct_comm]
    by_cases k : w'.1 = w
    · rw [show v y0 w'.1 = v y0 w by rw [k]]; exact uw'.le
    · rw [uz' _ w'.2 k]
  have Z1 : ∀ w' (h : w' ∈ A), w' ≠ w → Z f ⟨w', h⟩ := fun w' h k => hf ⟨w', h⟩ (by rw [dotProduct_comm]; exact uz' w' h k)
  have Z2 : ¬ Z f ⟨w, hw⟩ := fun k => by
    obtain ⟨w', h⟩ := P.nz f
    refine h.ne' ((H.tab y0 f w').2 ?_)
    by_cases r : w'.1 = w
    · have : w' = ⟨w, hw⟩ := Subtype.ext r
      rw [this]; exact k
    · exact Z1 w'.1 w'.2 r
  have ne : ∀ y, m y f ⬝ᵥ v y w ≠ 0 := fun y k => Z2 ((H.tab y f ⟨w, hw⟩).1 k)
  refine ⟨fun y => (m y f ⬝ᵥ v y w)⁻¹ • m y f, CV.smul hF (hF.inv _ (CV.dot hF (H.lr f) (H.xr ⟨w, hw⟩)) ne) (H.lr f), fun y w' h => ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  by_cases k : w' = w
  · subst k; rw [ite_eq_left rfl, inv_mul_cancel₀ (ne y)]
  · rw [ite_eq_right k, (H.tab y f ⟨w', h⟩).2 (Z1 w' h k), mul_zero]

end

end PT4.Ca
