/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

From a fan with a strictly convex function to one family of polytopes.
f_A <= f with equality only on the cell A (`globCvx`, `le_max`): signs and table. Facet: the rays of A span the space. Vertex w: let z have f_A(z) = 0 for all cells A that contain w. For T large the greatest value at a = T v_w + z is that of the cells with w; it is T f(v_w) for all of them, so a is in all of them (`exit`); the same for -z. So each facet form of such a cell that is 0 at v_w is 0 at z, and z = c v_w; f_A(z) = 0 gives z = 0. Completeness: if f(z) <= s, then (s, z) = (f(z), z) + (s - f(z)) (1, 0); the first is a sum over the cell of z, and (1, 0) is a positive multiple of the sum of the points for v_u and -v_u.

Notes on the statements. The marked cells are the facets with the forms a_j (1, -lam_j).

=== STATEMENTS
* `fan_pol`: for f > 0 off 0 the vectors (1, v_w/f(v_w)) and the forms (1, -f_A) are a polytope (`Pol`): f <= 1 is a polytope, its vertices are on the rays, its facets are the cells.
* `big_T`: a number that beats finitely many others
-/

/-! # Marked facets exact: fan to polytopes

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.Ca Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Cb

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

theorem kup_dot (k s : ℝ) (p z : EV n) : (k • up 1 (-p)) ⬝ᵥ up s z = k * (s - p ⬝ᵥ z) := by
  rw [smul_dotProduct, up_dot, neg_dotProduct, smul_eq_mul]; ring

theorem up_ta (z : EV (n + 1)) : ∃ s q, z = up s q := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩

/-- a number that beats finitely many others -/
theorem big_T {ι : Type} (I : Finset ι) (P : ι → Prop) (α β : ι → ℝ) (h : ∀ i ∈ I, P i → 0 < α i) : ∃ T : ℝ, 0 < T ∧ ∀ i ∈ I, P i → β i < T * α i := by
  have : ∀ᶠ T : ℝ in atTop, ∀ i ∈ I, P i → β i < T * α i := by
    refine (Filter.eventually_all_finset I).2 fun i hi => ?_
    by_cases p : P i
    · filter_upwards [(tendsto_id.atTop_mul_const (h i hi p)).eventually_gt_atTop (β i)] with T hT _ using hT
    · exact Eventually.of_forall fun _ q => absurd q p
  obtain ⟨T, h1, h2⟩ := (this.and (eventually_gt_atTop 0)).exists
  exact ⟨T, h2, h1⟩

theorem cell_ne (T : TFan F v C) (hn : 0 < n) (y : S) {A : Finset W} (hA : A ∈ C) : ∃ u, u ∈ A := by
  by_contra q; push Not at q
  have : IsEmpty {w // w ∈ A} := ⟨fun w => q _ w.2⟩
  have h := T.span y hA
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  have := congrArg (fun T : Submodule ℝ (EV n) => finrank ℝ T) h
  simp at this; omega

theorem fan_pol (T : TFan F v C) {f : S → Finset W → EV n} (Pf : PLf F v C f) (G : SC v C f) (hn : 0 < n) (y : S) (f0 : ∀ A ∈ C, ∀ w ∈ A, 0 < f y A ⬝ᵥ v y w)
    {φ : {w // ∃ A ∈ C, w ∈ A} → ℝ} (hφ : ∀ w, ∀ A ∈ C, w.1 ∈ A → φ w = f y A ⬝ᵥ v y w.1) {k : {A // A ∈ C} → ℝ} (k0 : ∀ A, 0 < k A) :
    Pol (fun w : {w // ∃ A ∈ C, w ∈ A} => up 1 ((φ w)⁻¹ • v y w.1)) (fun A : {A // A ∈ C} => k A • up 1 (-f y A.1)) ∧ ∀ (A : {A // A ∈ C}) (w : {w // ∃ A ∈ C, w ∈ A}), (k A • up 1 (-f y A.1)) ⬝ᵥ up 1 ((φ w)⁻¹ • v y w.1) = 0 ↔ w.1 ∈ A.1 := by
  classical
  have p0 : ∀ w, 0 < φ w := fun w => by obtain ⟨A, hA, hw⟩ := w.2; rw [hφ w A hA hw]; exact f0 A hA _ hw
  have le : ∀ (w : {w // ∃ A ∈ C, w ∈ A}), ∀ A ∈ C, f y A ⬝ᵥ v y w.1 ≤ φ w := fun w A hA => by
    obtain ⟨B, hB, hw⟩ := w.2; rw [hφ w B hB hw]; exact le_max T Pf G y hB hA (InS.ray hw)
  have lt : ∀ (w : {w // ∃ A ∈ C, w ∈ A}), ∀ A ∈ C, w.1 ∉ A → f y A ⬝ᵥ v y w.1 < φ w := fun w A hA h => by
    obtain ⟨B, hB, hw⟩ := w.2; rw [hφ w B hB hw]
    have := globCvx S F n W v C f T Pf G y A hA B hB _ hw h
    rw [Jp_eq] at this; linarith
  have val : ∀ (A : {A // A ∈ C}) (w : {w // ∃ A ∈ C, w ∈ A}), (k A • up 1 (-f y A.1)) ⬝ᵥ up 1 ((φ w)⁻¹ • v y w.1) = k A * (φ w)⁻¹ * (φ w - f y A.1 ⬝ᵥ v y w.1) := fun A w => by
    rw [kup_dot, dotProduct_smul, smul_eq_mul]; have := (p0 w).ne'; field_simp
  have tab : ∀ (A : {A // A ∈ C}) (w : {w // ∃ A ∈ C, w ∈ A}), (k A • up 1 (-f y A.1)) ⬝ᵥ up 1 ((φ w)⁻¹ • v y w.1) = 0 ↔ w.1 ∈ A.1 := fun A w => by
    rw [val]
    refine ⟨fun h => ?_, fun h => by rw [hφ w A.1 A.2 h, sub_self, mul_zero]⟩
    by_contra q
    exact (mul_pos (mul_pos (k0 A) (inv_pos.2 (p0 w))) (sub_pos.2 (lt w A.1 A.2 q))).ne' h
  -- a cell is not everything
  have two : ∀ A ∈ C, ∃ w : {w // ∃ A ∈ C, w ∈ A}, w.1 ∉ A := fun A hA => by
    obtain ⟨u, hu⟩ := cell_ne T hn y hA
    obtain ⟨l, hl⟩ := T.pos y hA
    obtain ⟨D, hD, hl'⟩ := exit T Pf G y hA (a := -v y u) fun q => by
      have := q.dot (q := l) fun w hw => (hl w hw).le
      rw [dotProduct_neg] at this; linarith [hl u hu]
    have ne : D ≠ A := by rintro rfl; exact lt_irrefl _ hl'
    by_contra q; push Not at q
    exact ne (T.sub_eq y hD hA fun w hw => q ⟨w, D, hD, hw⟩)
  -- the cone over the points
  let x : {w // ∃ A ∈ C, w ∈ A} → EV (n + 1) := fun w => up 1 ((φ w)⁻¹ • v y w.1)
  have ray : ∀ (w : {w // ∃ A ∈ C, w ∈ A}), InS x univ (up (φ w) (v y w.1)) := fun w => by
    have := InS.smul (p0 w).le (InS.ray (v := x) (mem_univ w))
    rwa [show φ w • x w = up (φ w) (v y w.1) by show φ w • up 1 _ = _; rw [up_smul, smul_smul, mul_inv_cancel₀ (p0 w).ne', one_smul, mul_one]] at this
  have up00 : up 0 (0 : EV n) = 0 := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · show (Fin.cons (0 : ℝ) (0 : EV n) : EV (n + 1)) i.succ = 0
      rw [Fin.cons_succ]; rfl
  have up0 : ∀ {ι : Type} (I : Finset ι) (s : ι → ℝ) (z : ι → EV n), ∑ i ∈ I, up (s i) (z i) = up (∑ i ∈ I, s i) (∑ i ∈ I, z i) := fun I s z => by
    classical
    refine Finset.induction_on I ?_ fun i I hi h => ?_
    · rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, up00]
    · rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, h, up_add]
  have gr : ∀ D ∈ C, ∀ z, InS (v y) D z → InS x univ (up (f y D ⬝ᵥ z) z) := fun D hD z ⟨b, b0, bD, e⟩ => by
    have : up (f y D ⬝ᵥ z) z = ∑ w, up (b w * (f y D ⬝ᵥ v y w)) (b w • v y w) := by
      rw [up0, e, dotProduct_sum]; congr 1; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]
    rw [this]; refine InS.sum _ fun w _ => ?_
    by_cases q : b w = 0
    · rw [q, zero_mul, zero_smul, up00]; exact InS.zero _
    · have := InS.smul (b0 w) (ray ⟨w, D, hD, bD w q⟩)
      rwa [up_smul, hφ _ D hD (bD w q)] at this
  have pz : ∀ D ∈ C, ∀ z, InS (v y) D z → 0 ≤ f y D ⬝ᵥ z := fun D hD z h => h.dot fun w hw => (f0 D hD w hw).le
  have top : InS x univ (up 1 0) := by
    obtain ⟨D0, hD0, -⟩ := T.cov y 0
    obtain ⟨u, hu⟩ := cell_ne T hn y hD0
    obtain ⟨D, hD, h⟩ := T.cov y (-v y u)
    have h1 := (gr D0 hD0 _ (InS.ray hu)).add (gr D hD _ h)
    have t0 : 0 < f y D0 ⬝ᵥ v y u + f y D ⬝ᵥ -v y u := add_pos_of_pos_of_nonneg (f0 D0 hD0 u hu) (pz D hD _ h)
    rw [up_add, add_neg_cancel] at h1
    have := InS.smul (inv_pos.2 t0).le h1
    rwa [up_smul, smul_zero, inv_mul_cancel₀ t0.ne'] at this
  -- the vertices
  have vtx : ∀ (w : {w // ∃ A ∈ C, w ∈ A}) (z : EV n), (∀ A ∈ C, w.1 ∈ A → f y A ⬝ᵥ z = 0) → ∀ A ∈ C, w.1 ∈ A → ∃ T : ℝ, 0 < T ∧ InS (v y) A (T • v y w.1 + z) := fun w z hz A hA hw => by
    obtain ⟨t, t0, ht⟩ := big_T C (fun D => w.1 ∉ D) (fun D => φ w - f y D ⬝ᵥ v y w.1) (fun D => f y D ⬝ᵥ z) fun D hD h => sub_pos.2 (lt w D hD h)
    refine ⟨t, t0, ?_⟩
    have ev : ∀ D, f y D ⬝ᵥ (t • v y w.1 + z) = t * (f y D ⬝ᵥ v y w.1) + f y D ⬝ᵥ z := fun D => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_contra q
    obtain ⟨D, hD, h⟩ := exit T Pf G y hA q
    rw [ev, ev, hz A hA hw, ← hφ w A hA hw] at h
    by_cases r : w.1 ∈ D
    · rw [hz D hD r, ← hφ w D hD r] at h; exact lt_irrefl _ h
    · have := ht D hD r; rw [mul_sub] at this; linarith
  refine ⟨⟨fun A w => ?_, ⟨up 1 0, fun w => ?_⟩, fun A => ?_, fun w p hp => ?_, fun A p hp => ?_, fun w w' c h => ?_, fun A B c h => ?_, fun p hp => ?_⟩, tab⟩
  · rw [val]; exact mul_nonneg (mul_nonneg (k0 A).le (inv_nonneg.2 (p0 w).le)) (sub_nonneg.2 (le w A.1 A.2))
  · rw [up_dot, zero_dotProduct]; norm_num
  · obtain ⟨w, hw⟩ := two A.1 A.2
    refine ⟨w, ?_⟩
    show 0 < (k A • up 1 (-f y A.1)) ⬝ᵥ up 1 ((φ w)⁻¹ • v y w.1)
    rw [val]; exact mul_pos (mul_pos (k0 A) (inv_pos.2 (p0 w))) (sub_pos.2 (lt w A.1 A.2 hw))
  · obtain ⟨s, z, rfl⟩ := up_ta p
    have hz : ∀ A ∈ C, w.1 ∈ A → f y A ⬝ᵥ z = s := fun A hA hw => by
      have := hp ⟨A, hA⟩ ((tab ⟨A, hA⟩ w).2 hw)
      rw [kup_dot] at this
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (k0 _).ne')).symm
    let z' : EV n := z - (s * (φ w)⁻¹) • v y w.1
    have hz' : ∀ A ∈ C, w.1 ∈ A → f y A ⬝ᵥ z' = 0 := fun A hA hw => by
      show f y A ⬝ᵥ (z - _) = 0
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hz A hA hw, ← hφ w A hA hw, mul_assoc, inv_mul_cancel₀ (p0 w).ne', mul_one, sub_self]
    obtain ⟨A, hA, hw⟩ := w.2
    obtain ⟨t, t0, h1⟩ := vtx w z' hz' A hA hw
    obtain ⟨t', t0', h2⟩ := vtx w (-z') (fun A hA hw => by rw [dotProduct_neg, hz' A hA hw, neg_zero]) A hA hw
    obtain ⟨Ψ, _, m, Z, H⟩ := T.cell A hA
    have P := H.pol y
    obtain ⟨c, hc⟩ := P.kv ⟨w.1, hw⟩ z' fun i hi => by
      have hi : m y i ⬝ᵥ v y w.1 = 0 := hi
      have a1 := h1.dot (q := m y i) fun u hu => P.nn i ⟨u, hu⟩
      have a2 := h2.dot (q := m y i) fun u hu => P.nn i ⟨u, hu⟩
      rw [dotProduct_add, dotProduct_smul, hi, smul_zero, zero_add] at a1 a2
      rw [dotProduct_neg] at a2; linarith
    have hc : z' = c • v y w.1 := hc
    have c0 : c = 0 := by
      have := hz' A hA hw
      rw [hc, dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (f0 A hA _ hw).ne'
    refine ⟨s, ?_⟩
    have : z = (s * (φ w)⁻¹) • v y w.1 := by rw [c0, zero_smul] at hc; exact sub_eq_zero.1 hc
    show up s z = s • up 1 ((φ w)⁻¹ • v y w.1)
    rw [up_smul, mul_one, smul_smul, ← this]
  · obtain ⟨s, z, rfl⟩ := up_ta p
    have : z = -(s • f y A.1) := T.ext y A.2 fun w hw => by
      have := hp ⟨w, A.1, A.2, hw⟩ ((tab A ⟨w, A.1, A.2, hw⟩).2 hw)
      rw [up_dot, dotProduct_smul, smul_eq_mul, hφ ⟨w, A.1, A.2, hw⟩ A.1 A.2 hw] at this
      have h0 := (f0 A.1 A.2 w hw).ne'
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
      field_simp at this; linarith
    refine ⟨s * (k A)⁻¹, ?_⟩
    show up s z = _
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (k0 A).ne', mul_one, up_smul, mul_one, this, smul_neg]
  · have h : up 1 ((φ w')⁻¹ • v y w'.1) = c • up 1 ((φ w)⁻¹ • v y w.1) := h
    rw [up_smul, mul_one] at h
    obtain ⟨h1, h2⟩ := up_inj h
    obtain ⟨A, hA, hw⟩ := w.2; obtain ⟨A', hA', hw'⟩ := w'.2
    refine Subtype.ext (T.inj y hA hA' hw hw' (t := φ w' * (φ w)⁻¹) (mul_pos (p0 _) (inv_pos.2 (p0 _))) ?_)
    rw [← h1, one_smul] at h2
    rw [← smul_smul, ← h2, smul_smul, mul_inv_cancel₀ (p0 _).ne', one_smul]
  · have h : k B • up 1 (-f y B.1) = c • k A • up 1 (-f y A.1) := h
    rw [up_smul, up_smul, up_smul] at h
    obtain ⟨h1, h2⟩ := up_inj h
    rw [mul_one, mul_one] at h1
    have e : f y B.1 = f y A.1 := by
      rw [smul_smul, ← h1] at h2
      exact neg_injective (smul_right_injective _ (k0 B).ne' h2)
    refine Subtype.ext (T.sub_eq y B.2 A.2 fun w hw => ?_)
    by_contra q
    have := lt ⟨w, B.1, B.2, hw⟩ A.1 A.2 q
    rw [hφ ⟨w, B.1, B.2, hw⟩ B.1 B.2 hw, e] at this; exact lt_irrefl _ this
  · obtain ⟨s, z, rfl⟩ := up_ta p
    obtain ⟨D, hD, h⟩ := T.cov y z
    have := hp ⟨D, hD⟩
    rw [kup_dot] at this
    have hs := nonneg_of_mul_nonneg_right this (k0 _)
    have r := (gr D hD z h).add (InS.smul hs top)
    rw [up_smul, smul_zero, up_add, add_zero, mul_one, add_sub_cancel] at r
    obtain ⟨b, b0, -, e⟩ := r
    exact ⟨b, b0, e⟩

end PT4.Cb
