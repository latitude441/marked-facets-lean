/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Statements
public import Library.FacetsJointCompact.SpanAndForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Positive bends at the walls give global convexity.
Facet f of B with the form m: let h be the sum of the rays of the facet, u a ray of B with m(u) > 0. For small e > 0 the point h - e u is outside of B, so it is in another cell D, and D contains h if e is small (finitely many closed cells). B and D meet in a face of B that contains the inner point h of the facet, so in the facet. `exit`: if a is not in B, then m(a) < 0 for a facet form m of B. Let D be the cell at this facet. The form of D less the form of B is 0 on the wall, so it is c m; it is > 0 at the rays of D off B, where m <= 0; so c < 0 and c m(a) > 0. End: let w be a ray of B, not in A. A cell with the greatest value of the forms at w contains w, so its value is that of B. By `exit` some form is greater at w than that of A.

Notes on the statements. The class F and the dimension are arbitrary. No generic point and no path is used.

=== STATEMENTS
* `facet_wall`: each facet of a cell is a wall.
* `exit`: if a point a is not in the cell B, some cell D at a wall of B has a greater form at a.
* `le_max`: the form of a cell that contains a is the greatest one at a.
-/

/-! # Marked facets exact: global convexity

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Cb

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

theorem facet_wall (T : TFan F v C) (y : S) {B : Finset W} (hB : B ∈ C) {Φ : Type} [Fintype Φ] {m : Φ → EV n} (P : Pol (fun w : {w // w ∈ B} => v y w.1) m) (f : Φ) :
    ∃ D, Wl (v y) C B D ∧ ∀ w ∈ B, 0 ≤ m f ⬝ᵥ v y w ∧ (m f ⬝ᵥ v y w = 0 ↔ w ∈ D) := by
  classical
  obtain ⟨⟨u, hu⟩, pu⟩ := P.nz f
  let I : Finset W := B.filter fun w => m f ⬝ᵥ v y w = 0
  let h : EV n := ∑ w ∈ I, v y w
  have mh : m f ⬝ᵥ h = 0 := by
    show m f ⬝ᵥ ∑ w ∈ I, v y w = 0
    rw [dotProduct_sum]; exact Finset.sum_eq_zero fun w hw => (Finset.mem_filter.1 hw).2
  -- a cell near h, on the other side of the facet
  have ev : ∀ᶠ e : ℝ in 𝓝 0, ∀ D ∈ C, InS (v y) D (h - e • v y u) → InS (v y) D h := by
    refine (Filter.eventually_all_finset C).2 fun D hD => ?_
    by_cases k : InS (v y) D h
    · exact Eventually.of_forall fun _ _ => k
    · obtain ⟨Ψ, _, m', Z', H⟩ := T.cell D hD
      have : ∃ i, m' y i ⬝ᵥ h < 0 := by
        by_contra q; push Not at q
        exact k (InS.sub.2 ((H.pol y).comp h q))
      obtain ⟨i, hi⟩ := this
      have c : Continuous fun e : ℝ => m' y i ⬝ᵥ h - e * (m' y i ⬝ᵥ v y u) := by fun_prop
      filter_upwards [(c.tendsto 0).eventually (gt_mem_nhds (show m' y i ⬝ᵥ h - 0 * (m' y i ⬝ᵥ v y u) < 0 by rwa [zero_mul, sub_zero]))] with e he q
      have := q.dot (q := m' y i) fun w hw => (H.pol y).nn i ⟨w, hw⟩
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
      exact absurd this (not_le.2 he)
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ D ∈ C, InS (v y) D (h - e • v y u) → InS (v y) D h := by
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ev
    exact ⟨r / 2, half_pos r0, hr (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos r0)]; exact half_lt_self r0)⟩
  obtain ⟨D, hD, kD⟩ := T.cov y (h - e • v y u)
  have hh := he D hD kD
  have ne : B ≠ D := by
    rintro rfl
    have := kD.dot (q := m f) fun w hw => P.nn f ⟨w, hw⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mh, zero_sub] at this
    exact absurd (mul_pos e0 pu) (not_lt.2 (by linarith))
  obtain ⟨q, q0, hq, -⟩ := T.fac' y hB hD ne
  -- q is 0 on the facet
  have qh : q ⬝ᵥ h = 0 := by
    have hB' : InS (v y) B h := InS.sum _ fun w hw => InS.ray (Finset.mem_filter.1 hw).1
    obtain ⟨b, -, bA, eb⟩ := T.ftf y B hB D hD h hB' hh
    rw [eb, dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases k : b w = 0
    · rw [k, zero_smul, dotProduct_zero]
    · have := Finset.mem_inter.1 (bA w k)
      rw [dotProduct_smul, (hq w this.1).2.2 this.2, smul_zero]
  have qI : ∀ w ∈ I, q ⬝ᵥ v y w = 0 := by
    have qh : q ⬝ᵥ ∑ w ∈ I, v y w = 0 := qh
    rw [dotProduct_sum] at qh
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w hw => (hq w (Finset.mem_filter.1 hw).1).1).1 qh
  obtain ⟨c, hc⟩ := P.kf f q fun w hw => qI w.1 (Finset.mem_filter.2 ⟨w.2, hw⟩)
  have c0 : c ≠ 0 := by rintro rfl; exact q0 (by rw [hc, zero_smul])
  have iff : ∀ w ∈ B, m f ⬝ᵥ v y w = 0 ↔ w ∈ D := fun w hw => by
    rw [← (hq w hw).2, hc, smul_dotProduct, smul_eq_mul]; exact ⟨fun q => by rw [q, mul_zero], fun q => (mul_eq_zero.1 q).resolve_left c0⟩
  refine ⟨D, ⟨hB, hD, ne, ?_⟩, fun w hw => ⟨P.nn f ⟨w, hw⟩, iff w hw⟩⟩
  -- the rank of the wall
  refine (PT4.Jp.spn_ann (v y) {w | w ∈ B ∧ w ∈ D} (vd (m f)) (fun z => ?_) fun w hw => (iff w hw.1).2 hw.2).1 fun E hE => ?_
  · have := congrArg (fun φ : Dual ℝ (EV n) => φ (v y u)) z
    exact pu.ne' this
  · obtain ⟨r, hr⟩ : ∃ r : EV n, E = vd r := ⟨fun i => E (Pi.single i 1), by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      show E (Pi.single i 1) = _ ⬝ᵥ Pi.single i 1
      rw [dotProduct_single, mul_one]⟩
    obtain ⟨t, ht⟩ := P.kf f r fun w hw => by
      have := hE w.1 ⟨w.2, (iff w.1 w.2).1 hw⟩
      rw [hr] at this; exact this
    refine ⟨t, LinearMap.ext fun z => ?_⟩
    rw [hr]; show r ⬝ᵥ z = t * (m f ⬝ᵥ z)
    rw [ht, smul_dotProduct, smul_eq_mul]

theorem exit (T : TFan F v C) {g : S → Finset W → EV n} (Pg : PLf F v C g) (G : SC v C g) (y : S) {B : Finset W} (hB : B ∈ C) {a : EV n} (ha : ¬ InS (v y) B a) : ∃ D ∈ C, g y B ⬝ᵥ a < g y D ⬝ᵥ a := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell B hB
  have P := H.pol y
  obtain ⟨f, hf⟩ : ∃ f, m y f ⬝ᵥ a < 0 := by
    by_contra q; push Not at q
    exact ha (InS.sub.2 (P.comp a q))
  obtain ⟨D, hW, hm⟩ := facet_wall T y hB P f
  obtain ⟨c, hc⟩ := P.kf f (g y D - g y B) fun w hw => by rw [sub_dotProduct, Pg.ag y D hW.2.1 B hB w.1 ((hm w.1 w.2).2.1 hw) w.2, sub_self]
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ D, u ∉ B := by
    by_contra q; push Not at q
    exact hW.2.2.1 (T.sub_eq y hW.2.1 hB q).symm
  have p1 : 0 < (g y D - g y B) ⬝ᵥ v y u := G y B D hW u hu hu'
  have mf0 : m y f ≠ 0 := fun z => by obtain ⟨i, hi⟩ := P.nz f; rw [z, zero_dotProduct] at hi; exact lt_irrefl _ hi
  have p2 := T.opp y hB hW.2.1 hW.2.2.2 mf0 hm hu
  rw [hc, smul_dotProduct, smul_eq_mul] at p1
  have c0 : c < 0 := by by_contra q; push Not at q; nlinarith
  refine ⟨D, hW.2.1, ?_⟩
  have : 0 < (g y D - g y B) ⬝ᵥ a := by rw [hc, smul_dotProduct, smul_eq_mul]; exact mul_pos_of_neg_of_neg c0 hf
  rw [sub_dotProduct] at this; linarith

/-- the form of a cell that contains a is the greatest one at a -/
theorem le_max (T : TFan F v C) {g : S → Finset W → EV n} (Pg : PLf F v C g) (G : SC v C g) (y : S) {B D : Finset W} (hB : B ∈ C) (hD : D ∈ C) {a : EV n} (ha : InS (v y) B a) : g y D ⬝ᵥ a ≤ g y B ⬝ᵥ a := by
  obtain ⟨M, hM, h⟩ := Finset.exists_max_image C (fun D => g y D ⬝ᵥ a) ⟨B, hB⟩
  have k : InS (v y) M a := by
    by_contra q
    obtain ⟨D, hD, hl⟩ := exit T Pg G y hM q
    exact absurd (h D hD) (not_le.2 hl)
  rw [Pg.agr T y hB hM ha k]; exact h D hD

theorem globCvx : GlobCvx := by
  intro S F n W _ _ v C g T Pg G y A hA B hB w hw hw'
  obtain ⟨D, hD, hl⟩ := exit T Pg G y hA fun q => hw' (T.mem_of y hB hA hw q)
  have := le_max T Pg G y hB hD (InS.ray hw)
  rw [Jp_eq]; linarith

end PT4.Cb
