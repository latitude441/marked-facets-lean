/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CollarSecant
public import MarkedFacets.FrustaPulled

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, part (4) of the proof of (∗), first step: divisions of cones, and complete fans from pieces

PRINTED (part (4)): "take a fine subdivision with the rule for collars". PRINTED (end of part (3)): "The resulting fans satisfy the conditions of a straight family for the systems (F'_1,…,F'_m), except that the frusta of the collars still have to be divided into simplices. We do this in (4)." This file has the general tools for the claim that the new cones form a complete fan.

HAND PROOF. A division of a cone X with the generators P and the table 𝒯 (`CDiv`): parts of members of 𝒯 are in 𝒯, each point has at most one list of non-negative coefficients whose support is in 𝒯, and the points with such a list are the points of X.
(a) `cdiv_of`: a division of a polytope in the hyperplane g = 1 gives a division of the cone over it: g reads the sum of the coefficients, and after division by this sum the coefficients are weights.
(b) `CDiv.rename`: new names. (c) `CDiv.union`: divisions of X_i with the same names form a division of the union of the X_i, if each point of X_i ∩ X_j has a list that is in both tables; then uniqueness in each piece gives uniqueness in the union.
(d) `CDiv.edge`: the edgewise subdivision divides the same cone; the old coefficients of a point determine the new ones (`chain_unique`). (e) `edge_ext`, `edge_pull`: the edgewise subdivision for a part of the names, in the order of all names, is the edgewise subdivision for these names alone.
(f) `fan_of`. Let 𝒮 be the table of a division, and let R_j be sets of generators whose cones are not divided. Assume: these cones and the simplicial cones cover the space; a simplicial cone meets the cone over R_j only in points with a support in R_j; the parts of R_j in 𝒮 are the zero sets on R_j of the forms that are ≥ 0 on R_j and not 0 on R_j; the cones over R_i and R_j meet only in 0. Then the cones over the R_j and over the members of 𝒮 are a complete fan. Proof: the generators of a simplicial cone are independent (`cw_li`: write a relation as an equality of two lists |G| + G and |G|), so each part is a face; for the R_j this is the assumption. A form that is ≥ 0 on the generators cuts out the cone over the generators on which it is 0 (`face_cone`). The intersections come from the uniqueness of the lists and from the second assumption.
(g) `full_dim`: each cone is in a cone of full dimension. Let x be the sum of the generators of s and let e be a vector outside the spans of all cones of smaller dimension (a real vector space is not a finite union of proper subspaces). Some cone t has x + e/(n+1) for infinitely many n. Then e is in the span of t, so t has full dimension, and x is in t, because t is closed (`farkas`). Since x has only positive coefficients in s, s is a part of t (`inner_sub`).
(h) `fan_names`, `fan_sub`: only the names of the rays matter.

FIDELITY. `IsFan` is the definition of a complete fan of the library (file `SecantMaps`), with the property (g) as a field. All statements hold for each Euclidean space and each finite set of names. Clean: only the three standard axioms, no cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `fan_of` DIFFERENT: a general criterion that the paper does not print. It is a step for `new_fan` (file `NewFanTable`).
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Divisions of cones -/

section conic

variable {E : Type} [AddCommGroup E] [Module ℝ E] {F : Type} [AddCommGroup F] [Module ℝ F] {N N' : Type} [Fintype N] [Fintype N']

/-- a list of non-negative coefficients with support in the table -/
structure Cw (𝒯 : Set (Finset N)) (w : N → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  tab : supp w ∈ 𝒯

/-- **A division of the cone `X` into simplicial cones** with the table `𝒯` and the generators `P`: parts of cones are cones, each point has at most one list of coefficients, and the cones fill `X`. -/
structure CDiv (P : N → E) (𝒯 : Set (Finset N)) (X : Set E) : Prop where
  empty : ∅ ∈ 𝒯
  down : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯
  inj : ∀ w w', Cw 𝒯 w → Cw 𝒯 w' → ∑ i, w i • P i = ∑ i, w' i • P i → w = w'
  fill : ∀ x, x ∈ X ↔ ∃ w, Cw 𝒯 w ∧ x = ∑ i, w i • P i

/-- the cone over the points `c + n z`, `z` in `X` -/
def Con (c : E) (n : F →ₗ[ℝ] E) (X : Set F) : Set E := {x | x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ z ∈ X, x = t • (c + n z)}

theorem all_zero {w : N → ℝ} (w0 : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 0) : w = fun _ => 0 := funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => w0 i).1 s i (mem_univ i)

theorem supp_zero : supp (fun _ : N => (0 : ℝ)) = ∅ := supp_empty.2 fun _ => rfl

theorem cw_zero {𝒯 : Set (Finset N)} (e : ∅ ∈ 𝒯) : Cw 𝒯 fun _ => 0 := ⟨fun _ => le_rfl, by rw [supp_zero]; exact e⟩

theorem cw_mul {𝒯 : Set (Finset N)} {w : N → ℝ} (h : Cw 𝒯 w) {t : ℝ} (t0 : 0 < t) : Cw 𝒯 fun i => t * w i := ⟨fun i => mul_nonneg t0.le (h.nn i), by rw [supp_smul t0.ne']; exact h.tab⟩

theorem sum_chart (c : E) (n : F →ₗ[ℝ] E) (P : N → F) (w : N → ℝ) : ∑ i, w i • (c + n (P i)) = (∑ i, w i) • c + n (∑ i, w i • P i) := by
  simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul]

/-- the cone over a divided set in the hyperplane `g = 1`. A step. -/
theorem cdiv_of {P : N → F} {𝒯 : Set (Finset N)} {X : Set F} (D : Division P 𝒯 X) (e : ∅ ∈ 𝒯) {g : E →ₗ[ℝ] ℝ} {c : E} {n : F →ₗ[ℝ] E} (ni : Function.Injective n) (g1 : g c = 1) (gn : ∀ z, g (n z) = 0) :
    CDiv (fun i => c + n (P i)) 𝒯 (Con c n X) := by
  have gs : ∀ w : N → ℝ, g (∑ i, w i • (c + n (P i))) = ∑ i, w i := fun w => by rw [sum_chart, map_add, map_smul, g1, gn]; simp
  have nw : ∀ {w : N → ℝ}, Cw 𝒯 w → 0 < ∑ i, w i → Wt 𝒯 fun i => (∑ i, w i)⁻¹ * w i := fun {w} h t0 =>
    ⟨(cw_mul h (inv_pos.2 t0)).nn, by rw [← Finset.mul_sum, inv_mul_cancel₀ t0.ne'], (cw_mul h (inv_pos.2 t0)).tab⟩
  refine ⟨e, D.down, fun w w' h h' q => ?_, fun x => ⟨?_, ?_⟩⟩
  · have t : ∑ i, w i = ∑ i, w' i := by rw [← gs w, ← gs w', q]
    rw [sum_chart, sum_chart, t] at q
    have q := ni (add_left_cancel q)
    rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => h.nn i).eq_or_lt with z | z
    · rw [all_zero h.nn z.symm, all_zero h'.nn (t ▸ z.symm)]
    · have k := D.inj _ _ (nw h z) (nw h' (t ▸ z)) (by simp only [mul_smul, ← Finset.smul_sum]; rw [q, t])
      funext i
      have := congrFun k i
      rw [t] at this
      exact mul_left_cancel₀ (inv_ne_zero (t ▸ z).ne') this
  · rintro (rfl | ⟨t, t0, z, hz, rfl⟩)
    · exact ⟨_, cw_zero e, by simp⟩
    · obtain ⟨w, hw, rfl⟩ := (D.fill z).1 hz
      refine ⟨_, cw_mul (t := t) ⟨hw.nn, hw.tab⟩ t0, ?_⟩
      simp only [mul_smul, ← Finset.smul_sum]; rw [sum_chart, hw.one, one_smul]
  · rintro ⟨w, h, rfl⟩
    rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => h.nn i).eq_or_lt with z | z
    · left; rw [all_zero h.nn z.symm]; simp
    · refine .inr ⟨_, z, _, (D.fill _).2 ⟨_, nw h z, rfl⟩, ?_⟩
      simp only [mul_smul, ← Finset.smul_sum]
      rw [map_smul, smul_add, smul_smul, mul_inv_cancel₀ z.ne', one_smul, sum_chart]

/-- New names. A step. -/
theorem CDiv.rename {j : N → N'} (hj : Function.Injective j) {P : N → E} {P' : N' → E} (hP : ∀ i, P' (j i) = P i) {𝒯 : Set (Finset N)} {X : Set E} (D : CDiv P 𝒯 X) : CDiv P' (Rename j 𝒯) X := by
  have pull : ∀ {w' : N' → ℝ}, Cw (Rename j 𝒯) w' → ∃ w, Cw 𝒯 w ∧ w' = Function.extend j w 0 := fun {w'} h => by
    obtain ⟨τ, hτ, e⟩ := h.tab
    refine ⟨fun i => w' (j i), ⟨fun i => h.nn _, ?_⟩, funext fun q => ?_⟩
    · have : supp (fun i => w' (j i)) = τ := by
        ext i
        rw [mem_supp, ← mem_supp (f := w'), e, mem_image]
        exact ⟨fun ⟨i', k, q⟩ => hj q ▸ k, fun k => ⟨i, k, rfl⟩⟩
      rw [this]; exact hτ
    · by_cases k : ∃ i, j i = q
      · obtain ⟨i, rfl⟩ := k; rw [hj.extend_apply]
      · rw [Function.extend_apply' _ _ _ k]
        by_contra z
        have := mem_supp.2 z
        rw [e, mem_image] at this
        obtain ⟨i, -, hi⟩ := this; exact k ⟨i, hi⟩
  refine ⟨⟨∅, D.empty, by simp⟩, ?_, fun w w' h h' e => ?_, fun x => ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩ B hB
    obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 hB
    exact ⟨s, D.down τ hτ s hs, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := pull h
    obtain ⟨v', hv', rfl⟩ := pull h'
    rw [ext_sum hj, ext_sum hj] at e; simp only [hP] at e
    rw [D.inj v v' hv hv' e]
  · rw [D.fill]
    constructor
    · rintro ⟨w, h, rfl⟩
      exact ⟨_, ⟨ext_nn hj h.nn, _, h.tab, ext_supp hj w⟩, by rw [ext_sum hj]; simp only [hP]⟩
    · rintro ⟨w', h, rfl⟩
      obtain ⟨v, hv, rfl⟩ := pull h
      exact ⟨v, hv, by rw [ext_sum hj]; simp only [hP]⟩

/-- **Glueing.** Divisions with the same names are one division if each common point of two of them has a list of coefficients in both tables. A step. -/
theorem CDiv.union {ι : Type} [ne : Nonempty ι] {P : N → E} {𝒯 : ι → Set (Finset N)} {X : ι → Set E} (D : ∀ i, CDiv P (𝒯 i) (X i)) (h : ∀ i j, i ≠ j → ∀ x ∈ X i, x ∈ X j → ∃ w, Cw (𝒯 i) w ∧ Cw (𝒯 j) w ∧ x = ∑ a, w a • P a) :
    CDiv P (⋃ i, 𝒯 i) (⋃ i, X i) := by
  simp only [Set.iUnion]
  refine ⟨Set.mem_iUnion.2 ⟨ne.some, (D _).empty⟩, fun A hA B hB => ?_, fun w w' ⟨a, b⟩ ⟨a', b'⟩ e => ?_, fun x => ⟨fun hx => ?_, fun ⟨w, ⟨a, b⟩, e⟩ => ?_⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA; exact Set.mem_iUnion.2 ⟨i, (D i).down A hi B hB⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 b
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 b'
    by_cases ij : i = j
    · subst ij; exact (D i).inj w w' ⟨a, hi⟩ ⟨a', hj⟩ e
    · obtain ⟨v, v1, v2, ev⟩ := h i j ij (∑ i, w i • P i) (((D i).fill _).2 ⟨w, ⟨a, hi⟩, rfl⟩) (((D j).fill _).2 ⟨w', ⟨a', hj⟩, e⟩)
      rw [(D i).inj w v ⟨a, hi⟩ v1 ev, (D j).inj w' v ⟨a', hj⟩ v2 (e.symm.trans ev)]
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨w, hw, e⟩ := ((D i).fill x).1 hi; exact ⟨w, ⟨hw.nn, Set.mem_iUnion.2 ⟨i, hw.tab⟩⟩, e⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 b
    exact Set.mem_iUnion.2 ⟨i, ((D i).fill x).2 ⟨w, ⟨a, hi⟩, e⟩⟩

end conic

/-! ### The edgewise subdivision of simplicial cones -/

section edge

variable {E : Type} [AddCommGroup E] [Module ℝ E] {W W' : Type} [Fintype W] [LinearOrder W] [Fintype W'] [LinearOrder W'] {r : ℕ}

theorem empty_edge {𝒯 : Set (Finset W)} (e : ∅ ∈ 𝒯) : ∅ ∈ Edge 𝒯 r := ⟨by simpa using e, by simp⟩

/-- **The edgewise subdivision divides the same cone.** A step. -/
theorem CDiv.edge (r0 : 0 < r) {P : W → E} {𝒯 : Set (Finset W)} {X : Set E} (D : CDiv P 𝒯 X) : CDiv (place P) (Edge 𝒯 r) X := by
  have m0 : ∀ {γ : Lists W r → ℝ}, Cw (Edge 𝒯 r) γ → Cw 𝒯 (mix γ) := fun {γ} h =>
    ⟨fun w => Finset.sum_nonneg fun n _ => mul_nonneg (h.nn n) (by positivity), D.down _ h.tab.1 _ (mix_supp subset_rfl)⟩
  refine ⟨empty_edge D.empty, fun A hA B hB => ⟨D.down _ hA.1 _ (biUnion_subset_biUnion_of_subset_left _ hB), fun n hn n' hn' => hA.2 n (hB hn) n' (hB hn')⟩, fun γ γ' h h' e => ?_, fun x => ?_⟩
  · rw [mix_place, mix_place] at e
    have e := D.inj _ _ (m0 h) (m0 h') e
    have t : ∑ n, γ n = ∑ n, γ' n := by rw [← mix_sum r0, ← mix_sum r0, e]
    rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => h.nn i).eq_or_lt with z | z
    · rw [all_zero h.nn z.symm, all_zero h'.nn (t ▸ z.symm)]
    · have z' : 0 < ∑ n, γ' n := t ▸ z
      have k := chain_unique lists_inj (γ := fun n => (∑ n, γ n)⁻¹ * γ n) (γ' := fun n => (∑ n, γ' n)⁻¹ * γ' n) (cw_mul h (inv_pos.2 z)).nn (cw_mul h' (inv_pos.2 z')).nn
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ z.ne']) (by rw [← Finset.mul_sum, inv_mul_cancel₀ z'.ne']) (by rw [supp_smul (inv_ne_zero z.ne')]; exact h.tab.2) (by rw [supp_smul (inv_ne_zero z'.ne')]; exact h'.tab.2) fun w => by
          show ∑ n, _ * γ n * (cum n.at w : ℕ) = ∑ n, _ * γ' n * (cum n.at w : ℕ)
          simp only [mul_assoc, ← Finset.mul_sum]
          rw [mix_cum r0, mix_cum r0, e, t]
      funext i
      have := congrFun k i
      rw [t] at this
      exact mul_left_cancel₀ (inv_ne_zero z'.ne') this
  · rw [D.fill]
    constructor
    · rintro ⟨w, h, rfl⟩
      rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => h.nn i).eq_or_lt with z | z
      · exact ⟨_, cw_zero (empty_edge D.empty), by rw [all_zero h.nn z.symm]; simp⟩
      · obtain ⟨γ, g0, g1, g2, g3, g4⟩ := mix_exists r0 (x := fun i => (∑ i, w i)⁻¹ * w i) (cw_mul h (inv_pos.2 z)).nn (by rw [← Finset.mul_sum, inv_mul_cancel₀ z.ne'])
        rw [supp_smul (inv_ne_zero z.ne')] at g2
        refine ⟨_, cw_mul (𝒯 := Edge 𝒯 r) (t := ∑ i, w i) (w := γ) ⟨g0, D.down _ h.tab _ (biUnion_subset.2 g2), g3⟩ z, ?_⟩
        simp only [mul_smul, ← Finset.smul_sum]; rw [mix_place, g4]
        simp only [mul_smul, ← Finset.smul_sum]; rw [smul_smul, mul_inv_cancel₀ z.ne', one_smul]
    · rintro ⟨γ, h, rfl⟩
      exact ⟨mix γ, m0 h, mix_place P γ⟩

variable {ι : W → W'}

/-- the list with new names -/
noncomputable def extL (hι : Function.Injective ι) (n : Lists W r) : Lists W' r :=
  ⟨Function.extend ι n.1 0, by
    refine Eq.trans (Eq.symm ?_) n.2
    exact Fintype.sum_of_injective ι hι _ _ (fun q hq => by rw [Function.extend_apply' _ _ _ (by simpa using hq)]; rfl) fun i => by rw [hι.extend_apply]⟩

theorem extL_at (hι : Function.Injective ι) (n : Lists W r) (w : W) : (extL hι n).at (ι w) = n.at w := by
  show ((Function.extend ι n.1 0 (ι w) : Fin (r + 1)) : ℕ) = _; rw [hι.extend_apply]; rfl

theorem extL_out (hι : Function.Injective ι) (n : Lists W r) {q : W'} (h : ∀ w, ι w ≠ q) : (extL hι n).at q = 0 := by
  show ((Function.extend ι n.1 0 q : Fin (r + 1)) : ℕ) = _; rw [Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => h w hw]; rfl

theorem extL_inj (hι : Function.Injective ι) : Function.Injective (extL (r := r) hι) := fun n n' h => Lists.ext' fun w => by rw [← extL_at hι n, ← extL_at hι n', h]

theorem extL_car (hι : Function.Injective ι) (n : Lists W r) : (extL hι n).car = n.car.image ι := by
  ext q
  simp only [Lists.car, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    by_cases k : ∃ w, ι w = q
    · obtain ⟨w, rfl⟩ := k; rw [extL_at] at h; exact ⟨w, h, rfl⟩
    · push Not at k; exact absurd (extL_out hι n k) h
  · rintro ⟨w, h, rfl⟩; rwa [extL_at]

theorem place_ext (hι : Function.Injective ι) {P : W → E} {P' : W' → E} (h : ∀ w, P' (ι w) = P w) (n : Lists W r) : place P' (extL hι n) = place P n := by
  unfold place; symm
  exact Fintype.sum_of_injective ι hι _ _ (fun q hq => by rw [extL_out hι n fun w hw => hq ⟨w, hw⟩]; simp) fun i => by rw [extL_at, h]

/-- The order of the old names is the order of the new ones, so the rule for the simplices is the same. A step. -/
theorem near_ext (hι : Function.Injective ι) (mono : ∀ a b, ι a ≤ ι b ↔ a ≤ b) {n n' : Lists W r} (h : Near (cum n.at) (cum n'.at)) : Near (cum (extL hι n).at) (cum (extL hι n').at) := by
  have key : ∀ q : W', (∀ n : Lists W r, cum (extL hι n).at q = 0) ∨ ∃ w, ∀ n : Lists W r, cum (extL hι n).at q = cum n.at w := fun q => by
    have c1 : ∀ n : Lists W r, cum (extL hι n).at q = ∑ w ∈ univ.filter fun w => ι w ≤ q, n.at w := fun n => by
      unfold cum; rw [sum_filter, sum_filter]; symm
      exact Fintype.sum_of_injective ι hι _ _ (fun q hq => by rw [extL_out hι n fun w hw => hq ⟨w, hw⟩]; simp) fun i => by rw [extL_at]
    rcases (univ.filter fun w => ι w ≤ q).eq_empty_or_nonempty with z | z
    · left; intro n; rw [c1, z, sum_empty]
    · obtain ⟨m, hm, mm⟩ := exists_max_image _ id z
      refine .inr ⟨m, fun n => ?_⟩
      rw [c1]; unfold cum; congr 1; ext w
      simp only [mem_filter, mem_univ, true_and] at hm mm ⊢
      exact ⟨fun k => mm w k, fun k => ((mono _ _).2 k).trans hm⟩
  rcases h with h | h
  · refine .inl fun q => ?_
    rcases key q with k | ⟨w, k⟩
    · rw [k, k]; omega
    · rw [k, k]; exact h w
  · refine .inr fun q => ?_
    rcases key q with k | ⟨w, k⟩
    · rw [k, k]; omega
    · rw [k, k]; exact h w

theorem edge_ext (hι : Function.Injective ι) (mono : ∀ a b, ι a ≤ ι b ↔ a ≤ b) {𝒯 : Set (Finset W)} {σ : Finset (Lists W r)} (h : σ ∈ Edge 𝒯 r) : σ.image (extL hι) ∈ Edge (Rename ι 𝒯) r := by
  refine ⟨⟨_, h.1, ?_⟩, fun n hn n' hn' => ?_⟩
  · ext q; simp only [mem_biUnion, mem_image, exists_exists_and_eq_and, extL_car]
    exact ⟨fun ⟨n, a, w, b, c⟩ => ⟨w, ⟨n, a, b⟩, c⟩, fun ⟨w, ⟨n, a, b⟩, c⟩ => ⟨n, a, w, b, c⟩⟩
  · obtain ⟨m, hm, rfl⟩ := mem_image.1 hn
    obtain ⟨m', hm', rfl⟩ := mem_image.1 hn'
    exact near_ext hι mono (h.2 m hm m' hm')

/-- A simplex of the new table on names that are all in the range is the copy of a simplex of the old one. A step. -/
theorem edge_pull (hι : Function.Injective ι) (mono : ∀ a b, ι a ≤ ι b ↔ a ≤ b) {𝒯 : Set (Finset W)} {σ : Finset (Lists W' r)} (h : σ ∈ Edge (Rename ι 𝒯) r) : ∃ τ ∈ Edge 𝒯 r, σ = τ.image (extL hι) := by
  obtain ⟨⟨τ, hτ, hc⟩, near⟩ := h
  have ca : ∀ q, (∃ n ∈ σ, q ∈ n.car) ↔ ∃ w ∈ τ, ι w = q := fun q => by
    have := congrArg (q ∈ ·) hc; simpa only [mem_biUnion, mem_image, eq_iff_iff] using this
  have sur : ∀ n ∈ σ, ∃ m : Lists W r, extL hι m = n := fun n hn => by
    have z : ∀ q, (∀ w, ι w ≠ q) → n.at q = 0 := fun q hq => by
      by_contra k
      obtain ⟨w, -, e⟩ := (ca q).1 ⟨n, hn, by simpa [Lists.car] using k⟩
      exact hq w e
    let m : Lists W r := ⟨fun w => n.1 (ι w), by
      refine Eq.trans ?_ n.2
      exact Fintype.sum_of_injective ι hι _ _ (fun q hq => z q fun w hw => hq ⟨w, hw⟩) fun i => rfl⟩
    refine ⟨m, Lists.ext' fun q => ?_⟩
    by_cases k : ∃ w, ι w = q
    · obtain ⟨w, rfl⟩ := k; rw [extL_at]; rfl
    · push Not at k; rw [extL_out hι m k, z q k]
  have cu : ∀ (m : Lists W r) w, cum (extL hι m).at (ι w) = cum m.at w := fun m w => by
    unfold cum; rw [sum_filter, sum_filter]; symm
    exact Fintype.sum_of_injective ι hι _ _ (fun q hq => by rw [extL_out hι m fun w hw => hq ⟨w, hw⟩]; simp) fun i => by rw [extL_at]; simp only [mono]
  refine ⟨univ.filter fun m => extL hι m ∈ σ, ⟨?_, fun m hm m' hm' => ?_⟩, ?_⟩
  · convert hτ
    ext w
    rw [mem_biUnion]
    constructor
    · rintro ⟨m, hm, hw⟩
      obtain ⟨w', hw', e⟩ := (ca (ι w)).1 ⟨_, (mem_filter.1 hm).2, by rw [extL_car]; exact mem_image_of_mem _ hw⟩
      exact hι e ▸ hw'
    · intro hw
      obtain ⟨n, hn, hq⟩ := (ca (ι w)).2 ⟨w, hw, rfl⟩
      obtain ⟨m, rfl⟩ := sur n hn
      rw [extL_car, hι.mem_finset_image] at hq
      exact ⟨m, mem_filter.2 ⟨mem_univ _, hn⟩, hq⟩
  · rcases near _ (mem_filter.1 hm).2 _ (mem_filter.1 hm').2 with k | k
    · exact .inl fun w => by have := k (ι w); rwa [cu, cu] at this
    · exact .inr fun w => by have := k (ι w); rwa [cu, cu] at this
  · ext n; rw [mem_image]
    exact ⟨fun hn => by obtain ⟨m, rfl⟩ := sur n hn; exact ⟨m, mem_filter.2 ⟨mem_univ _, hn⟩, rfl⟩, fun ⟨m, hm, e⟩ => e ▸ (mem_filter.1 hm).2⟩

end edge

/-! ### Fans -/

section fans

open PL.M6.Secant (cone)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Type} [Fintype A] {v : A → E}

theorem mem_cone_of {w : A → ℝ} (w0 : ∀ i, 0 ≤ w i) {s : Set A} (h : ∀ i ∈ supp w, i ∈ s) : ∑ i, w i • v i ∈ cone v s := ⟨w, w0, fun i hi => by by_contra q; exact hi (h i (mem_supp.2 q)), rfl⟩

theorem cone_supp {x : E} {s : Set A} (h : x ∈ cone v s) : ∃ w : A → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∈ supp w, i ∈ s) ∧ x = ∑ i, w i • v i := by
  obtain ⟨w, w0, w1, e⟩ := h; exact ⟨w, w0, fun i hi => by by_contra q; exact mem_supp.1 hi (w1 i q), e⟩

theorem cone_empty {x : E} (h : x ∈ cone v (∅ : Set A)) : x = 0 := by
  obtain ⟨w, -, w1, rfl⟩ := h; exact Finset.sum_eq_zero fun i _ => by rw [w1 i (Set.notMem_empty i), zero_smul]

theorem gen_cone {s : Set A} {i : A} (h : i ∈ s) : v i ∈ cone v s := by
  have := mem_cone_of (v := v) (w := fun k => if k = i then (1 : ℝ) else 0) (fun k => by split_ifs <;> norm_num) (s := s) fun k hk => by
    by_cases q : k = i
    · rw [q]; exact h
    · exact absurd (ite_eq_right q) ((mem_supp (f := fun k => if k = i then (1 : ℝ) else 0)).1 hk)
  simpa using this

theorem form_cone {φ : E →ₗ[ℝ] ℝ} (w : A → ℝ) : φ (∑ i, w i • v i) = ∑ i, w i * φ (v i) := by simp

/-- a form that is `≥ 0` on the generators cuts out the cone of the generators on which it is `0`. A step. -/
theorem face_cone {φ : E →ₗ[ℝ] ℝ} {s : Set A} (h : ∀ i ∈ s, 0 ≤ φ (v i)) : {x ∈ cone v s | φ x = 0} = cone v {i ∈ s | φ (v i) = 0} := by
  ext x; constructor
  · rintro ⟨hx, z⟩
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    refine mem_cone_of w0 fun i hi => ⟨w1 i hi, ?_⟩
    rw [form_cone] at z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ?_).1 z i (mem_univ i)
    · exact (mul_eq_zero.1 this).resolve_left (mem_supp.1 hi)
    · by_cases q : w i = 0
      · rw [q, zero_mul]
      · exact mul_nonneg (w0 i) (h i (w1 i (mem_supp.2 q)))
  · intro hx
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    refine ⟨mem_cone_of w0 fun i hi => (w1 i hi).1, ?_⟩
    rw [form_cone]; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases q : w i = 0
    · rw [q, zero_mul]
    · rw [(w1 i (mem_supp.2 q)).2, mul_zero]

/-- a point with positive coefficients in one cone of a fan: each cone that contains it contains the generators. A step. -/
theorem inner_sub {K : Set (Set A)} (ray : ∀ s ∈ K, ∀ w ∈ s, {w} ∈ K) (ne : ∀ w, {w} ∈ K → v w ≠ 0) (faces : ∀ s ∈ K, ∀ s' ∈ K, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ cone v s, 0 ≤ φ x) ∧ cone v s' = {x ∈ cone v s | φ x = 0})
    (inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone v s ∩ cone v s' = cone v (s ∩ s')) {s t : Set A} (hs : s ∈ K) (ht : t ∈ K) {w : A → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, i ∈ s ↔ 0 < w i) (hx : ∑ i, w i • v i ∈ cone v t) : s ⊆ t := by
  obtain ⟨hi, ei⟩ := inter s hs t ht
  obtain ⟨φ, p1, p2⟩ := faces s hs _ hi Set.inter_subset_left
  have ms : ∑ i, w i • v i ∈ cone v s := mem_cone_of w0 fun i hi => (w1 i).2 (lt_of_le_of_ne (w0 i) (mem_supp.1 hi).symm)
  have m : ∑ i, w i • v i ∈ cone v (s ∩ t) := by rw [← ei]; exact ⟨ms, hx⟩
  rw [p2] at m
  have z := m.2; rw [form_cone] at z
  intro i his
  have nn : ∀ i, 0 ≤ w i * φ (v i) := fun i => by
    by_cases q : w i = 0
    · rw [q, zero_mul]
    · exact mul_nonneg (w0 i) (p1 _ (gen_cone ((w1 i).2 (lt_of_le_of_ne (w0 i) (Ne.symm q)))))
  have zi := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 z i (mem_univ i))).resolve_left ((w1 i).1 his).ne'
  have mi : v i ∈ cone v (s ∩ t) := by rw [p2]; exact ⟨gen_cone his, zi⟩
  by_contra q
  have mt : v i ∈ cone v ({i} : Set A) ∩ cone v t := ⟨gen_cone rfl, by rw [← ei] at mi; exact mi.2⟩
  rw [(inter _ (ray s hs i his) t ht).2, show ({i} : Set A) ∩ t = ∅ from Set.singleton_inter_eq_empty.2 q] at mt
  exact ne i (ray s hs i his) (cone_empty mt)

/-- **Each cone of a complete fan is in one of full dimension**: this follows from the other properties. Hand proof: let x be the sum of the generators of s, and let e be a vector outside the spans of the cones of smaller dimension. One cone t has x + e/(n+1) for infinitely many n; so its span is the whole space, and it contains x, because it is closed (`farkas`). By `inner_sub` s is a part of t. -/
theorem full_dim {K : Set (Set A)} (ray : ∀ s ∈ K, ∀ w ∈ s, {w} ∈ K) (ne : ∀ w, {w} ∈ K → v w ≠ 0) (faces : ∀ s ∈ K, ∀ s' ∈ K, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ cone v s, 0 ≤ φ x) ∧ cone v s' = {x ∈ cone v s | φ x = 0})
    (inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone v s ∩ cone v s' = cone v (s ∩ s')) (cover : ∀ x, ∃ s ∈ K, x ∈ cone v s) {s : Set A} (hs : s ∈ K) : ∃ t ∈ K, s ⊆ t ∧ Submodule.span ℝ (v '' t) = ⊤ := by
  obtain ⟨e, he⟩ : ∃ e : E, ∀ t : Set A, Submodule.span ℝ (v '' t) ≠ ⊤ → e ∉ Submodule.span ℝ (v '' t) := by
    by_contra q; push Not at q
    have := Subspace.top_mem_of_biUnion_eq_univ (k := ℝ) (E := E) (s := (univ.filter fun t : Set A => Submodule.span ℝ (v '' t) ≠ ⊤).image fun t => Submodule.span ℝ (v '' t)) (by
      refine Set.eq_univ_of_forall fun e => ?_
      obtain ⟨t, h1, h2⟩ := q e
      exact Set.mem_biUnion (mem_coe.2 (mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩)) h2)
    obtain ⟨t, h1, h2⟩ := mem_image.1 this
    exact (mem_filter.1 h1).2 h2
  let w : A → ℝ := fun i => if i ∈ s then 1 else 0
  have w0 : ∀ i, 0 ≤ w i := fun i => by dsimp only [w]; split_ifs <;> norm_num
  have w1 : ∀ i, i ∈ s ↔ 0 < w i := fun i => by dsimp only [w]; split_ifs with q <;> simp [q]
  set x := ∑ i, w i • v i with hx
  choose t ht mt using fun n : ℕ => cover (x + ((n : ℝ) + 1)⁻¹ • e)
  obtain ⟨t0, inf⟩ := Finite.exists_infinite_fiber t
  have inf : (t ⁻¹' {t0}).Infinite := Set.infinite_coe_iff.1 inf
  obtain ⟨n1, h1⟩ := inf.nonempty
  have hK : t0 ∈ K := by rw [← show t n1 = t0 from h1]; exact ht n1
  have big : ∀ m : ℕ, ∃ n, m < n ∧ x + ((n : ℝ) + 1)⁻¹ • e ∈ cone v t0 := fun m => by
    obtain ⟨n, hn, l⟩ := inf.exists_gt m
    exact ⟨n, l, by rw [← show t n = t0 from hn]; exact mt n⟩
  have cs : ∀ z ∈ cone v t0, z ∈ Submodule.span ℝ (v '' t0) := fun z hz => by
    obtain ⟨c, -, c1, rfl⟩ := hz
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases q : i ∈ t0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, q, rfl⟩)
    · rw [c1 i q, zero_smul]; exact Submodule.zero_mem _
  refine ⟨t0, hK, inner_sub ray ne faces inter hs hK w0 w1 ?_, ?_⟩
  · by_contra q
    have q' : x ∉ coneOf v t0.toFinset := fun ⟨a, a0, as, ax⟩ => q (by rw [← hx, ax]; exact mem_cone_of a0 fun i hi => by simpa using as hi)
    obtain ⟨l, l0, lx⟩ := farkas t0.toFinset v x q'
    obtain ⟨m, hm⟩ := exists_nat_gt (|l e| / -l x)
    obtain ⟨n, hn, k⟩ := big m
    have pos : 0 ≤ l (x + ((n : ℝ) + 1)⁻¹ • e) := by
      obtain ⟨c, c0, c1, e'⟩ := cone_supp k
      rw [e', form_cone]; refine Finset.sum_nonneg fun i _ => ?_
      by_cases q : c i = 0
      · rw [q, zero_mul]
      · exact mul_nonneg (c0 i) (l0 i (by simpa using c1 i (mem_supp.2 q)))
    have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [map_add, map_smul, smul_eq_mul] at pos
    have mn : (m : ℝ) < n := by exact_mod_cast hn
    have b1 : |l e| < (n + 1) * -l x := by
      have := (div_lt_iff₀ (by linarith : 0 < -l x)).1 hm; nlinarith
    have b2 : (n + 1 : ℝ) * (l x + ((n : ℝ) + 1)⁻¹ * l e) = (n + 1) * l x + l e := by field_simp
    have := mul_nonneg n0.le pos
    rw [b2] at this
    linarith [le_abs_self (l e)]
  · by_contra q
    obtain ⟨n, -, k⟩ := big 0
    obtain ⟨m, hm, k'⟩ := big n
    have d := Submodule.sub_mem _ (cs _ k) (cs _ k')
    rw [add_sub_add_left_eq_sub, ← sub_smul] at d
    have nz : ((n : ℝ) + 1)⁻¹ - ((m : ℝ) + 1)⁻¹ ≠ 0 := by
      have l1 : (n : ℝ) < m := by exact_mod_cast hm
      have : ((m : ℝ) + 1)⁻¹ < ((n : ℝ) + 1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      exact (sub_pos.2 this).ne'
    exact he t0 q ((Submodule.smul_mem_iff _ nz).1 d)

/-- the generators of a simplicial cone are independent. A step. -/
theorem cw_li {𝒮 : Set (Finset A)} (dn : ∀ σ ∈ 𝒮, ∀ τ ⊆ σ, τ ∈ 𝒮) (inj : ∀ w w', Cw 𝒮 w → Cw 𝒮 w' → ∑ i, w i • v i = ∑ i, w' i • v i → w = w') {σ : Finset A} (hσ : σ ∈ 𝒮) : LinearIndependent ℝ fun i : σ => v i := by
  have cw : ∀ {w : A → ℝ}, (∀ i, 0 ≤ w i) → (∀ i ∈ supp w, i ∈ σ) → Cw 𝒮 w := fun w0 h => ⟨w0, dn _ hσ _ h⟩
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  let G : A → ℝ := fun k => if hk : k ∈ σ then g ⟨k, hk⟩ else 0
  have G1 : ∀ k : σ, G k = g k := fun k => dite_eq_left k.2
  have G0 : ∀ k, k ∉ σ → G k = 0 := fun k hk => dite_eq_right hk
  have Gs : ∑ k, G k • v k = 0 := by
    rw [← Finset.sum_subset (subset_univ σ) fun k _ hk => by rw [G0 k hk, zero_smul], ← Finset.sum_coe_sort σ, ← hg]
    exact Finset.sum_congr rfl fun k _ => by rw [G1]
  have k := inj (fun k => |G k| + G k) (fun k => |G k|) (cw (fun k => by linarith [neg_abs_le (G k)]) fun k hk => by
      by_contra q; exact mem_supp.1 hk (by rw [G0 k q]; simp)) (cw (fun k => abs_nonneg _) fun k hk => by by_contra q; exact mem_supp.1 hk (by rw [G0 k q]; simp))
    (by simp only [add_smul, Finset.sum_add_distrib, Gs, add_zero])
  have := congrFun k i
  rw [← G1]; simpa using this

/-- **A complete fan from simplicial cones and some cones that are not divided.** `𝒮` is the table of the simplicial cones, `R j` the generators of the undivided cones. Hand proof: the faces of a simplicial cone are given by independence; the proper faces of `R j` are its parts in `𝒮` (hypothesis `face`); a simplicial cone meets `R j` in the cone of the common names (`bd`); `full_dim`. -/
theorem fan_of {J : Type} {𝒮 : Set (Finset A)} {R : J → Finset A} (e0 : ∅ ∈ 𝒮) (dn : ∀ σ ∈ 𝒮, ∀ τ ⊆ σ, τ ∈ 𝒮) (inj : ∀ w w', Cw 𝒮 w → Cw 𝒮 w' → ∑ i, w i • v i = ∑ i, w' i • v i → w = w')
    (cov : ∀ x, (∃ j, x ∈ cone v (R j : Set A)) ∨ ∃ w, Cw 𝒮 w ∧ x = ∑ i, w i • v i) (bd : ∀ j w, Cw 𝒮 w → ∑ i, w i • v i ∈ cone v (R j : Set A) → supp w ⊆ R j)
    (face : ∀ j, ∀ σ ⊆ R j, (σ ∈ 𝒮 ↔ (∃ φ : E →ₗ[ℝ] ℝ, ∀ i ∈ R j, 0 ≤ φ (v i) ∧ (φ (v i) = 0 ↔ i ∈ σ)) ∧ σ ≠ R j)) (pts : ∀ j, ∀ i ∈ R j, {i} ∈ 𝒮)
    (dis : ∀ i j, i ≠ j → R i ∩ R j = ∅ ∧ ∀ x ∈ cone v (R i : Set A), x ∈ cone v (R j : Set A) → x = 0) :
    PL.M6.Secant.IsFan v ({s | ∃ j, s = (R j : Set A)} ∪ {s | ∃ σ ∈ 𝒮, s = (σ : Set A)}) := by
  set K : Set (Set A) := {s | ∃ j, s = (R j : Set A)} ∪ {s | ∃ σ ∈ 𝒮, s = (σ : Set A)} with hK
  have cw : ∀ {σ : Finset A}, σ ∈ 𝒮 → ∀ {w : A → ℝ}, (∀ i, 0 ≤ w i) → (∀ i ∈ supp w, i ∈ (σ : Set A)) → Cw 𝒮 w := fun hσ w w0 h => ⟨w0, dn _ hσ _ fun i hi => mem_coe.1 (h i hi)⟩
  have RS : ∀ j, R j ∉ 𝒮 := fun j h => ((face j _ subset_rfl).1 h).2 rfl
  -- a form on a simplicial cone
  have sform : ∀ σ ∈ 𝒮, ∀ τ ⊆ σ, ∃ φ : E →ₗ[ℝ] ℝ, ∀ i ∈ σ, 0 ≤ φ (v i) ∧ (φ (v i) = 0 ↔ i ∈ τ) := fun σ hσ τ _ => by
    have li := cw_li dn inj hσ
    obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] ℝ, ∀ i : σ, φ (v i) = if (i : A) ∈ τ then 0 else 1 := by
      let b := Module.Basis.span li
      obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.constr ℝ fun i : σ => if (i : A) ∈ τ then (0 : ℝ) else 1)
      refine ⟨φ, fun i => ?_⟩
      have h1 : (b i : E) = v i := congrArg Subtype.val (Module.Basis.span_apply li i)
      rw [← h1, ← b.constr_basis ℝ (fun i : σ => if (i : A) ∈ τ then (0 : ℝ) else 1) i, ← hφ]; rfl
    exact ⟨φ, fun i hi => by rw [hφ ⟨i, hi⟩]; dsimp only; split_ifs with q <;> simp [q]⟩
  -- the parts in the table are faces
  have part : ∀ s ∈ K, ∀ s' ∈ K, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, ∀ i ∈ s, 0 ≤ φ (v i) ∧ (φ (v i) = 0 ↔ i ∈ s') := by
    rintro _ (⟨j, rfl⟩ | ⟨σ, hσ, rfl⟩) _ (⟨j', rfl⟩ | ⟨σ', hσ', rfl⟩) sub
    · by_cases q : j' = j
      · subst q; exact ⟨0, fun i hi => ⟨le_rfl, fun _ => hi, fun _ => rfl⟩⟩
      · exfalso
        have z : R j' = ∅ := by rw [← (dis j' j q).1]; exact (inter_eq_left.2 (coe_subset.1 sub)).symm
        exact RS j' (z ▸ e0)
    · obtain ⟨φ, h⟩ := ((face j σ' (coe_subset.1 sub)).1 hσ').1; exact ⟨φ, h⟩
    · exact absurd (dn σ hσ _ (coe_subset.1 sub)) (RS j')
    · exact sform σ hσ σ' (coe_subset.1 sub)
  have zset : ∀ s ∈ K, ∀ φ : E →ₗ[ℝ] ℝ, (∀ i ∈ s, 0 ≤ φ (v i)) → {i ∈ s | φ (v i) = 0} ∈ K := by
    rintro _ (⟨j, rfl⟩ | ⟨σ, hσ, rfl⟩) φ h
    · by_cases q : (R j).filter (fun i => φ (v i) = 0) = R j
      · refine .inl ⟨j, ?_⟩
        conv_rhs => rw [← q]
        ext i; simp
      · refine .inr ⟨(R j).filter fun i => φ (v i) = 0, (face j _ (filter_subset _ _)).2 ⟨⟨φ, fun i hi => ⟨h i hi, by simp [hi]⟩⟩, q⟩, by ext; simp⟩
    · exact .inr ⟨σ.filter fun i => φ (v i) = 0, dn σ hσ _ (filter_subset _ _), by ext; simp⟩
  have ray : ∀ s ∈ K, ∀ w ∈ s, {w} ∈ K := by
    rintro _ (⟨j, rfl⟩ | ⟨σ, hσ, rfl⟩) i hi
    · exact .inr ⟨{i}, pts j i hi, by simp⟩
    · exact .inr ⟨{i}, dn σ hσ _ (singleton_subset_iff.2 hi), by simp⟩
  have ne : ∀ w, {w} ∈ K → v w ≠ 0 := fun i hi z => by
    have hi' : {i} ∈ 𝒮 := by
      rcases hi with ⟨j, h⟩ | ⟨σ, hσ, h⟩
      · exact pts j i (by have : i ∈ (R j : Set A) := h ▸ rfl
                          exact this)
      · have : σ = {i} := by apply coe_injective; rw [← h]; simp
        exact this ▸ hσ
    have := inj (fun k => if k = i then 1 else 0) (fun _ => 0) (cw hi' (fun k => by split_ifs <;> norm_num) fun k hk => by
      by_contra q; exact mem_supp.1 hk (ite_eq_right (by simpa using q))) (cw_zero e0) (by simp [z])
    simpa using congrFun this i
  have pface : ∀ s ∈ K, ∀ s' ∈ K, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ cone v s, 0 ≤ φ x) ∧ cone v s' = {x ∈ cone v s | φ x = 0} := fun s hs s' hs' sub => by
    obtain ⟨φ, h⟩ := part s hs s' hs' sub
    refine ⟨φ, fun x hx => ?_, ?_⟩
    · obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
      rw [form_cone]; refine Finset.sum_nonneg fun i _ => ?_
      by_cases q : w i = 0
      · rw [q, zero_mul]
      · exact mul_nonneg (w0 i) (h i (w1 i (mem_supp.2 q))).1
    · rw [face_cone fun i hi => (h i hi).1]; congr 1; ext i
      exact ⟨fun k => ⟨sub k, (h i (sub k)).2.2 k⟩, fun k => (h i k.1).2.1 k.2⟩
  have inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone v s ∩ cone v s' = cone v (s ∩ s') := by
    have mono : ∀ {s s' : Set A}, cone v (s ∩ s') ⊆ cone v s ∩ cone v s' := fun {s s'} x hx => by
      obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
      exact ⟨mem_cone_of w0 fun i hi => (w1 i hi).1, mem_cone_of w0 fun i hi => (w1 i hi).2⟩
    have mixed : ∀ (j : J), ∀ σ ∈ 𝒮, (R j : Set A) ∩ σ ∈ K ∧ cone v (R j : Set A) ∩ cone v (σ : Set A) = cone v ((R j : Set A) ∩ σ) := fun j σ hσ => by
      refine ⟨.inr ⟨R j ∩ σ, dn σ hσ _ inter_subset_right, by simp⟩, Set.Subset.antisymm ?_ mono⟩
      rintro x ⟨h1, h2⟩
      obtain ⟨w, w0, w1, rfl⟩ := cone_supp h2
      exact mem_cone_of w0 fun i hi => ⟨bd j w (cw hσ w0 w1) h1 hi, w1 i hi⟩
    rintro _ (⟨j, rfl⟩ | ⟨σ, hσ, rfl⟩) _ (⟨j', rfl⟩ | ⟨σ', hσ', rfl⟩)
    · by_cases q : j = j'
      · subst q; rw [Set.inter_self, Set.inter_self]; exact ⟨.inl ⟨j, rfl⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := dis j j' q
        have e : (R j : Set A) ∩ R j' = ((∅ : Finset A) : Set A) := by rw [← h1]; simp
        rw [e]
        refine ⟨.inr ⟨∅, e0, rfl⟩, Set.Subset.antisymm (fun x hx => ?_) (by rw [← e]; exact mono)⟩
        rw [h2 x hx.1 hx.2]; exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
    · exact mixed j σ' hσ'
    · rw [Set.inter_comm, Set.inter_comm (cone v _)]; exact mixed j' σ hσ
    · refine ⟨.inr ⟨σ ∩ σ', dn σ hσ _ inter_subset_left, by simp⟩, Set.Subset.antisymm ?_ mono⟩
      rintro x ⟨h1, h2⟩
      obtain ⟨w, w0, w1, rfl⟩ := cone_supp h1
      obtain ⟨w', w0', w1', e⟩ := cone_supp h2
      obtain rfl := inj w w' (cw hσ w0 w1) (cw hσ' w0' w1') e
      exact mem_cone_of w0 fun i hi => ⟨w1 i hi, w1' i hi⟩
  have cover : ∀ x, ∃ s ∈ K, x ∈ cone v s := fun x => by
    rcases cov x with ⟨j, h⟩ | ⟨w, hw, rfl⟩
    · exact ⟨_, .inl ⟨j, rfl⟩, h⟩
    · exact ⟨_, .inr ⟨_, hw.tab, rfl⟩, mem_cone_of hw.nn fun i hi => hi⟩
  have eK : (∅ : Set A) ∈ K := .inr ⟨∅, e0, by simp⟩
  refine ⟨fun s hs x hx hx' => ?_, ray, ne, fun s hs F => ⟨?_, ?_⟩, inter, cover, fun s hs => full_dim ray ne pface inter cover hs⟩
  · obtain ⟨φ, h1, h2⟩ := pface s hs ∅ eK (Set.empty_subset _)
    have a := h1 x hx; have b := h1 _ hx'
    rw [map_neg] at b
    exact cone_empty (v := v) (by rw [h2]; exact ⟨hx, by linarith⟩)
  · rintro ⟨φ, h1, rfl⟩
    have h : ∀ i ∈ s, 0 ≤ φ (v i) := fun i hi => h1 _ (gen_cone hi)
    exact ⟨_, zset s hs φ h, fun i hi => hi.1, face_cone h⟩
  · rintro ⟨s', hs', sub, rfl⟩
    obtain ⟨φ, h1, h2⟩ := pface s hs s' hs' sub
    exact ⟨φ, h1, h2⟩

/-- Only the generators with names in the table matter. A step. -/
theorem fan_names {K : Set (Set A)} (H : PL.M6.Secant.IsFan v K) {v' : A → E} (h : ∀ i, {i} ∈ K → v' i = v i) : PL.M6.Secant.IsFan v' K := by
  have c : ∀ s ∈ K, cone v' s = cone v s := fun s hs => by
    ext x; constructor <;> rintro ⟨w, w0, w1, rfl⟩ <;> refine ⟨w, w0, w1, Finset.sum_congr rfl fun i _ => ?_⟩
    all_goals
      by_cases q : i ∈ s
      · rw [h i (H.ray s hs i q)]
      · rw [w1 i q, zero_smul, zero_smul]
  have im : ∀ s ∈ K, v' '' s = v '' s := fun s hs => Set.image_congr fun i hi => h i (H.ray s hs i hi)
  refine ⟨fun s hs => by rw [c s hs]; exact H.pt s hs, H.ray, fun i hi => by rw [h i hi]; exact H.ne i hi, fun s hs F => ?_, fun s hs s' hs' => ?_, fun x => ?_, fun s hs => ?_⟩
  · rw [c s hs, H.faces s hs F]
    exact exists_congr fun s' => and_congr_right fun hs' => by rw [c s' hs']
  · obtain ⟨a, b⟩ := H.inter s hs s' hs'
    exact ⟨a, by rw [c s hs, c s' hs', c _ a, b]⟩
  · obtain ⟨s, hs, hx⟩ := H.cover x; exact ⟨s, hs, by rw [c s hs]; exact hx⟩
  · obtain ⟨t, ht, a, b⟩ := H.top s hs; exact ⟨t, ht, a, by rw [im t ht]; exact b⟩

/-- the cone with the names of a part of all names. A step. -/
theorem cone_sub {p : A → Prop} (s : Set {i // p i}) : cone (fun i : {i // p i} => v i) s = cone v (Subtype.val '' s) := by
  ext x; constructor
  · intro hx
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    have := ext_sum (E := E) (Subtype.val_injective (p := p)) w v
    rw [← this]
    refine mem_cone_of (ext_nn Subtype.val_injective w0) fun i hi => ?_
    rw [ext_supp Subtype.val_injective, mem_image] at hi
    obtain ⟨k, hk, rfl⟩ := hi; exact ⟨k, w1 k hk, rfl⟩
  · intro hx
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    refine ⟨fun i => w i, fun i => w0 i, fun i hi => ?_, ?_⟩
    · by_contra q
      obtain ⟨k, hk, e⟩ := w1 i (mem_supp.2 q); exact hi (Subtype.val_injective e ▸ hk)
    · symm
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi => ?_) fun _ => rfl
      by_contra q
      obtain ⟨k, -, e⟩ := w1 i (mem_supp.2 fun z => q (by rw [z, zero_smul])); exact hi ⟨k, e⟩

/-- **The names that are not a ray of the fan can be left out.** A step. -/
theorem fan_sub {K : Set (Set A)} (H : PL.M6.Secant.IsFan v K) : PL.M6.Secant.IsFan (fun i : {i // {i} ∈ K} => v i) {s | Subtype.val '' s ∈ K} := by
  have back : ∀ s ∈ K, Subtype.val '' (Subtype.val ⁻¹' s : Set {i // {i} ∈ K}) = s := fun s hs => by
    ext i; exact ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun hi => ⟨⟨i, H.ray s hs i hi⟩, hi, rfl⟩⟩
  have vi := Subtype.val_injective (p := fun i => {i} ∈ K)
  refine ⟨fun s hs => by rw [cone_sub]; exact H.pt _ hs, fun s hs i hi => ?_, fun i _ => H.ne i i.2, fun s hs F => ?_, fun s hs s' hs' => ?_, fun x => ?_, fun s hs => ?_⟩
  · show Subtype.val '' {i} ∈ K; rw [Set.image_singleton]; exact i.2
  · rw [cone_sub, H.faces _ hs F]
    constructor
    · rintro ⟨s', hs', sub, rfl⟩
      exact ⟨Subtype.val ⁻¹' s', by show _ ∈ K; rw [back s' hs']; exact hs', fun i hi => by obtain ⟨k, hk, e⟩ := sub hi; exact vi e ▸ hk, by rw [cone_sub, back s' hs']⟩
    · rintro ⟨s', hs', sub, rfl⟩
      exact ⟨_, hs', Set.image_mono sub, cone_sub _⟩
  · obtain ⟨a, b⟩ := H.inter _ hs _ hs'
    rw [← Set.image_inter vi] at a b
    exact ⟨a, by rw [cone_sub, cone_sub, cone_sub, b]⟩
  · obtain ⟨s, hs, hx⟩ := H.cover x
    exact ⟨Subtype.val ⁻¹' s, by show _ ∈ K; rw [back s hs]; exact hs, by rw [cone_sub, back s hs]; exact hx⟩
  · obtain ⟨t, ht, sub, sp⟩ := H.top _ hs
    refine ⟨Subtype.val ⁻¹' t, by show _ ∈ K; rw [back t ht]; exact ht, fun i hi => sub ⟨i, hi, rfl⟩, ?_⟩
    rw [← sp]; conv_rhs => rw [← back t ht, Set.image_image]

end fans

end MarkedFacets.Remarks.Collar
