/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.StarCells

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The fan after one star step.
Cover: go from x in the direction -u until the first facet. Separation: N q + theta' - theta, where q separates the two old cells and N is large; if the second cell is not cut, q is enough.

Notes on the statements. A stellar subdivision at u.

=== STATEMENTS
* `star_cells`: the new cells cover.
* `SD.fc`: two new cells lie on two sides of a form that is 0 exactly on the common rays.
* `SD.fan`: the star step gives a one-table fan.
* `SD.dec`: the part of the new ray in a point
-/

/-! # Cut lemma: star fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

variable {v : S → W → EV n} {C : Finset (Finset W)} {τ : Finset W}

theorem InS.som {y : S} {B : Finset W} {c : Finset (Option W)} {z : EV n} (h : InS (v y) B z) (hB : ∀ w ∈ B, some w ∈ c) : InS (xs v τ y) c z := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  refine InS.sum _ fun w _ => ?_
  by_cases k : b w = 0
  · rw [k, zero_smul]; exact InS.zero _
  · exact InS.smul (b0 w) (InS.ray (v := xs v τ y) (hB w (bA w k)))

/-- the data of the cells after a star step: `pa k` is the old cell, `st k` says that it is cut, `θ` is the height over the facet -/
structure SD (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (τ : Finset W) {K : Type} (pa : K → Finset W) (st : K → Prop) (cc : K → Finset (Option W)) (θ : S → K → EV n) : Prop where
  pC : ∀ k, pa k ∈ C
  tF : ∀ k, CV F fun y => θ y k
  cd : ∀ k, CD F (xs v τ) (cc k)
  un : ∀ k, ¬ st k → ¬ τ ⊆ pa k ∧ cc k = (pa k).image some ∧ ∀ y, θ y k = 0
  sn : ∀ k, st k → τ ⊆ pa k ∧ none ∈ cc k ∧ (∀ y w, some w ∈ cc k ↔ w ∈ pa k ∧ θ y k ⬝ᵥ v y w = 0) ∧ (∀ y, θ y k ⬝ᵥ xs v τ y none = 1) ∧ ∀ y, ∀ w ∈ pa k, 0 ≤ θ y k ⬝ᵥ v y w
  ol : ∀ A ∈ C, ¬ τ ⊆ A → ∃ k, pa k = A ∧ ¬ st k
  cv : ∀ y z, ∃ k, InS (xs v τ y) (cc k) z

theorem star_cells [Nonempty S] (hF : FunCls F) (T : TFan F v C) (τ0 : τ.Nonempty) :
    ∃ (K : Type) (_ : Fintype K) (pa : K → Finset W) (st : K → Prop) (cc : K → Finset (Option W)) (θ : S → K → EV n), SD F v C τ pa st cc θ := by
  classical
  choose Φ fΦ m Z H using fun A : {A // A ∈ C} => T.cell A.1 A.2
  let K1 := {A : {A // A ∈ C} // ¬ τ ⊆ A.1}
  let K2 := {i : Σ A : {A // A ∈ C}, Φ A // τ ⊆ i.1.1 ∧ ∃ w : {w // w ∈ i.1.1}, w.1 ∈ τ ∧ ¬ Z i.1 i.2 w}
  choose c2 θ2 t1 t2 t3 t4 t5 t6 t7 using fun k : K2 => star_facet (v := v) (τ := τ) hF (H k.1.1) k.2.1 k.1.2 k.2.2
  refine ⟨K1 ⊕ K2, inferInstance, Sum.elim (fun k => k.1.1) fun k => k.1.1.1, Sum.elim (fun _ => False) fun _ => True, Sum.elim (fun k => k.1.1.image some) c2, fun y => Sum.elim (fun _ => 0) fun k => θ2 k y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | k); exacts [k.1.2, k.1.1.2]
  · rintro (k | k); exacts [CV.zero hF, t1 k]
  · rintro (k | k); exacts [star_old hF (H k.1), t2 k]
  · rintro (k | k) h; exacts [⟨k.2, rfl, fun _ => rfl⟩, absurd trivial h]
  · rintro (k | k) h; exacts [h.elim, ⟨k.2.1, t3 k, t4 k, t5 k, t6 k⟩]
  · exact fun A hA h => ⟨Sum.inl ⟨⟨A, hA⟩, h⟩, rfl, fun q => q⟩
  · intro y z
    obtain ⟨A, hA, h⟩ := T.cov y z
    by_cases hτ : τ ⊆ A
    swap
    · exact ⟨Sum.inl ⟨⟨A, hA⟩, hτ⟩, h.som fun w hw => Finset.mem_image_of_mem _ hw⟩
    let A' : {A // A ∈ C} := ⟨A, hA⟩
    have P := (H A').pol y
    let u : EV n := ∑ w ∈ τ, v y w
    have nn : ∀ f, ∀ w ∈ A, 0 ≤ m A' y f ⬝ᵥ v y w := fun f w hw => P.nn f ⟨w, hw⟩
    have z0 : ∀ f, 0 ≤ m A' y f ⬝ᵥ z := fun f => h.dot (nn f)
    have hu : ∀ f, m A' y f ⬝ᵥ u = ∑ w ∈ τ, m A' y f ⬝ᵥ v y w := fun f => dotProduct_sum _ _ _
    obtain ⟨w0, hw0⟩ := τ0
    obtain ⟨f0, hf0⟩ : ∃ f, 0 < m A' y f ⬝ᵥ v y w0 := by
      by_contra q; push Not at q
      obtain ⟨c, c0, hc⟩ := P.comp (-v y w0) fun f => by rw [dotProduct_neg]; exact neg_nonneg.2 (q f)
      obtain ⟨l, hl⟩ := P.pos
      have h1 : l ⬝ᵥ (-v y w0) = ∑ w, c w * (l ⬝ᵥ v y w.1) := by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]
      have h2 : 0 ≤ ∑ w, c w * (l ⬝ᵥ v y w.1) := Finset.sum_nonneg fun w _ => mul_nonneg (c0 w) (hl w).le
      have h3 := hl ⟨w0, hτ hw0⟩
      rw [← h1, dotProduct_neg] at h2
      dsimp only at h3; linarith
    have up : 0 < m A' y f0 ⬝ᵥ u := by rw [hu]; exact Finset.sum_pos' (fun w hw => nn f0 w (hτ hw)) ⟨w0, hw0, hf0⟩
    obtain ⟨f, hf, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => 0 < m A' y f ⬝ᵥ u) (fun f => m A' y f ⬝ᵥ z / m A' y f ⬝ᵥ u) ⟨f0, Finset.mem_filter.2 ⟨mem_univ _, up⟩⟩
    have fu := (Finset.mem_filter.1 hf).2
    let s : ℝ := m A' y f ⬝ᵥ z / m A' y f ⬝ᵥ u
    have s0 : 0 ≤ s := div_nonneg (z0 f) fu.le
    let z1 : EV n := z - s • u
    have h1 : ∀ g, 0 ≤ m A' y g ⬝ᵥ z1 := fun g => by
      show 0 ≤ _ ⬝ᵥ (z - _)
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      by_cases k : 0 < m A' y g ⬝ᵥ u
      · exact (le_div_iff₀ k).1 (hm g (Finset.mem_filter.2 ⟨mem_univ _, k⟩))
      · have : m A' y g ⬝ᵥ u = 0 := le_antisymm (not_lt.1 k) (by rw [hu]; exact Finset.sum_nonneg fun w hw => nn g w (hτ hw))
        rw [this, mul_zero]; exact z0 g
    have h2 : m A' y f ⬝ᵥ z1 = 0 := by
      show _ ⬝ᵥ (z - _) = 0
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ fu.ne', sub_self]
    have ex : ∃ w : {w // w ∈ A}, w.1 ∈ τ ∧ ¬ Z A' f w := by
      by_contra q; push Not at q
      refine fu.ne' ?_
      rw [hu]; exact Finset.sum_eq_zero fun w hw => ((H A').tab y f ⟨w, hτ hw⟩).2 (q ⟨w, hτ hw⟩ hw)
    let k : K2 := ⟨⟨A', f⟩, hτ, ex⟩
    obtain ⟨t, t0, et⟩ := t7 k y
    have h3 : InS (v y) A z1 := InS.sub.2 (P.comp z1 h1)
    refine ⟨Sum.inr k, ?_⟩
    have h4 : InS (v y) (A.filter fun w => some w ∈ c2 k) z1 := h3.face (q := θ2 k y) (t6 k y) (fun w hw q => Finset.mem_filter.2 ⟨hw, (t4 k y w).2 ⟨hw, q⟩⟩) (by rw [et, smul_dotProduct]; exact mul_eq_zero_of_right _ h2)
    have e : z = s • xs v τ y none + z1 := by show z = s • u + (z - s • u); rw [add_sub_cancel]
    rw [e]
    exact ((InS.ray (t3 k)).smul s0).add (h4.som fun w hw => (Finset.mem_filter.1 hw).2)

theorem bigN {ι : Type} (I : Finset ι) (q r : ι → ℝ) : ∃ N : ℝ, 0 < N ∧ ∀ w ∈ I, 0 < q w → 0 < N * q w + r w := by
  have h0 : ∀ w ∈ I, 0 ≤ |r w| / |q w| := fun w _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨1 + ∑ w ∈ I, |r w| / |q w|, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg h0), fun w hw p => ?_⟩
  have h1 := Finset.single_le_sum h0 hw
  rw [abs_of_pos p, div_le_iff₀ p] at h1
  have := neg_abs_le (r w)
  nlinarith

variable {K : Type} {pa : K → Finset W} {st : K → Prop} {cc : K → Finset (Option W)} {θ : S → K → EV n}

theorem SD.stn (D : SD F v C τ pa st cc θ) {k : K} (h : none ∈ cc k) : st k := by
  by_contra q; rw [(D.un k q).2.1] at h; simp at h

theorem SD.sw (D : SD F v C τ pa st cc θ) {k : K} {w : W} (h : some w ∈ cc k) (y : S) : w ∈ pa k ∧ θ y k ⬝ᵥ v y w = 0 := by
  by_cases q : st k
  · exact ((D.sn k q).2.2.1 y w).1 h
  · obtain ⟨-, h2, h3⟩ := D.un k q
    rw [h2] at h; obtain ⟨w', hw', e⟩ := Finset.mem_image.1 h
    obtain rfl := Option.some.inj e
    exact ⟨hw', by rw [h3, zero_dotProduct]⟩

theorem SD.ws (D : SD F v C τ pa st cc θ) {k : K} {w : W} {y : S} (h : w ∈ pa k) (h0 : θ y k ⬝ᵥ v y w = 0) : some w ∈ cc k := by
  by_cases q : st k
  · exact ((D.sn k q).2.2.1 y w).2 ⟨h, h0⟩
  · rw [(D.un k q).2.1]; exact Finset.mem_image_of_mem _ h

theorem SD.t0 (D : SD F v C τ pa st cc θ) (k : K) (y : S) : ∀ w ∈ pa k, 0 ≤ θ y k ⬝ᵥ v y w := fun w hw => by
  by_cases q : st k
  · exact (D.sn k q).2.2.2.2 y w hw
  · rw [(D.un k q).2.2, zero_dotProduct]

theorem u_in {y : S} {A : Finset W} (h : τ ⊆ A) : InS (v y) A (xs v τ y none) := InS.sum _ fun w hw => InS.ray (h hw)

theorem SD.up (D : SD F v C τ pa st cc θ) {k : K} {y : S} {z : EV n} (h : InS (xs v τ y) (cc k) z) : InS (v y) (pa k) z := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  refine InS.sum _ fun o _ => ?_
  by_cases q : b o = 0
  · rw [q, zero_smul]; exact InS.zero _
  · refine InS.smul (b0 o) ?_
    rcases o with _ | w
    · exact u_in (D.sn k (D.stn (bA _ q))).1
    · exact InS.ray (D.sw (bA _ q) y).1

/-- the part of the new ray in a point -/
theorem SD.dec (D : SD F v C τ pa st cc θ) {k : K} (sk : st k) {y : S} {z : EV n} (h : InS (xs v τ y) (cc k) z) : 0 ≤ θ y k ⬝ᵥ z ∧ InS (v y) (pa k) (z - (θ y k ⬝ᵥ z) • xs v τ y none) := by
  refine ⟨(D.up h).dot (D.t0 k y), ?_⟩
  obtain ⟨b, b0, bA, rfl⟩ := h
  have e : θ y k ⬝ᵥ ∑ o, b o • xs v τ y o = b none := by
    rw [dotProduct_sum, Fintype.sum_option, dotProduct_smul, (D.sn k sk).2.2.2.1, smul_eq_mul, mul_one, Finset.sum_eq_zero, add_zero]
    intro w _
    by_cases q : b (some w) = 0
    · rw [q, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, show θ y k ⬝ᵥ xs v τ y (some w) = 0 from (D.sw (bA _ q) y).2, smul_zero]
  rw [e, Fintype.sum_option, add_sub_cancel_left]
  refine InS.sum _ fun w _ => ?_
  by_cases q : b (some w) = 0
  · rw [q, zero_smul]; exact InS.zero _
  · exact InS.smul (b0 _) (InS.ray (D.sw (bA _ q) y).1)

theorem u_pos {q : EV n} {y : S} {A A' : Finset W} (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ A')) (h : τ ⊆ A) (h' : ¬ τ ⊆ A') : 0 < q ⬝ᵥ xs v τ y none := by
  obtain ⟨w, h1, h2⟩ := Finset.not_subset.1 h'
  show 0 < q ⬝ᵥ ∑ w ∈ τ, v y w
  rw [dotProduct_sum]
  exact Finset.sum_pos' (fun w hw => (hq w (h hw)).1) ⟨w, h1, lt_of_le_of_ne (hq w (h h1)).1 fun r => h2 ((hq w (h h1)).2.1 r.symm)⟩

theorem u_zero {q : EV n} {y : S} (hq : ∀ w ∈ τ, q ⬝ᵥ v y w = 0) : q ⬝ᵥ xs v τ y none = 0 := by
  show q ⬝ᵥ ∑ w ∈ τ, v y w = 0
  rw [dotProduct_sum]; exact Finset.sum_eq_zero hq

/-- two new cells lie on two sides of a form that is 0 exactly on the common rays -/
theorem SD.fc (D : SD F v C τ pa st cc θ) (T : TFan F v C) (y : S) (k k' : K) : ∃ q : EV n, (∀ o ∈ cc k, 0 ≤ q ⬝ᵥ xs v τ y o ∧ (q ⬝ᵥ xs v τ y o = 0 ↔ o ∈ cc k')) ∧ ∀ z, InS (xs v τ y) (cc k) z → InS (xs v τ y) (cc k') z → q ⬝ᵥ z = 0 := by
  classical
  obtain ⟨q, hq⟩ := T.fac y _ (D.pC k) _ (D.pC k')
  obtain ⟨q', hq'⟩ := T.fac y _ (D.pC k') _ (D.pC k)
  have com : ∀ z, InS (xs v τ y) (cc k) z → InS (xs v τ y) (cc k') z → q ⬝ᵥ z = 0 ∧ q' ⬝ᵥ z = 0 := fun z h h' => by
    obtain ⟨b, -, bA, rfl⟩ := T.ftf y _ (D.pC k) _ (D.pC k') z (D.up h) (D.up h')
    constructor <;> rw [dotProduct_sum] <;> refine Finset.sum_eq_zero fun w _ => ?_ <;> by_cases r : b w = 0
    · rw [r, zero_smul, dotProduct_zero]
    · have := Finset.mem_inter.1 (bA w r); rw [dotProduct_smul, (hq w this.1).2.2 this.2, smul_zero]
    · rw [r, zero_smul, dotProduct_zero]
    · have := Finset.mem_inter.1 (bA w r); rw [dotProduct_smul, (hq' w this.2).2.2 this.1, smul_zero]
  obtain ⟨N, N0, hN⟩ := bigN (pa k) (fun w => q ⬝ᵥ v y w) fun w => (θ y k' - θ y k) ⬝ᵥ v y w
  -- the old rays, for the form N q + theta' - theta
  have old : ∀ w, some w ∈ cc k → 0 ≤ (N • q + (θ y k' - θ y k)) ⬝ᵥ v y w ∧ ((N • q + (θ y k' - θ y k)) ⬝ᵥ v y w = 0 ↔ some w ∈ cc k') := fun w hw => by
    obtain ⟨h1, h2⟩ := D.sw hw y
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases h : w ∈ pa k'
    · rw [(hq w h1).2.2 h, mul_zero, zero_add, sub_dotProduct, h2, sub_zero]
      exact ⟨D.t0 k' y w h, fun r => D.ws h r, fun r => (D.sw r y).2⟩
    · have := hN w h1 (lt_of_le_of_ne (hq w h1).1 fun r => h ((hq w h1).2.1 r.symm))
      exact ⟨this.le, fun r => absurd r this.ne', fun r => absurd (D.sw r y).1 h⟩
  by_cases s' : st k'
  · obtain ⟨a1, a2, -, a4, -⟩ := D.sn k' s'
    refine ⟨N • q + (θ y k' - θ y k), fun o ho => ?_, fun z h h' => ?_⟩
    · rcases o with _ | w
      · have sk := D.stn ho
        obtain ⟨b1, b2, -, b4, -⟩ := D.sn k sk
        have : (N • q + (θ y k' - θ y k)) ⬝ᵥ xs v τ y none = 0 := by
          rw [add_dotProduct, smul_dotProduct, u_zero fun w hw => (hq w (b1 hw)).2.2 (a1 hw), smul_zero, zero_add, sub_dotProduct, a4, b4, sub_self]
        exact ⟨this.ge, fun _ => a2, fun _ => this⟩
      · exact old w ho
    · obtain ⟨c1, c2⟩ := com z h h'
      rw [add_dotProduct, smul_dotProduct, c1, smul_zero, zero_add, sub_dotProduct]
      obtain ⟨β0, hβ⟩ := D.dec s' h'
      by_cases sk : st k
      · obtain ⟨b1, b2, -, b4, -⟩ := D.sn k sk
        obtain ⟨α0, hα⟩ := D.dec sk h
        have r1 := hα.face (A' := pa k') (fun w hw => (hq w hw).1) (fun w hw r => (hq w hw).2.1 r) (by rw [dotProduct_sub, dotProduct_smul, c1, u_zero fun w hw => (hq w (b1 hw)).2.2 (a1 hw), smul_zero, sub_zero])
        have r2 := hβ.face (A' := pa k) (fun w hw => (hq' w hw).1) (fun w hw r => (hq' w hw).2.1 r) (by rw [dotProduct_sub, dotProduct_smul, c2, u_zero fun w hw => (hq' w (a1 hw)).2.2 (b1 hw), smul_zero, sub_zero])
        have r3 := r1.dot (D.t0 k' y)
        have r4 := r2.dot (D.t0 k y)
        rw [dotProduct_sub, dotProduct_smul, a4, smul_eq_mul, mul_one] at r3
        rw [dotProduct_sub, dotProduct_smul, b4, smul_eq_mul, mul_one] at r4
        linarith
      · obtain ⟨b1, -, b3⟩ := D.un k sk
        have r1 := hβ.dot fun w hw => (hq' w hw).1
        have r2 := u_pos hq' a1 b1
        rw [dotProduct_sub, dotProduct_smul, c2, smul_eq_mul, zero_sub] at r1
        rw [b3, zero_dotProduct, sub_zero]
        nlinarith
  · obtain ⟨a1, a2, a3⟩ := D.un k' s'
    refine ⟨q, fun o ho => ?_, fun z h h' => (com z h h').1⟩
    rcases o with _ | w
    · have := u_pos hq (D.sn k (D.stn ho)).1 a1
      exact ⟨this.le, fun r => absurd r this.ne', fun r => absurd (D.stn r) s'⟩
    · obtain ⟨h1, h2⟩ := D.sw ho y
      refine ⟨(hq w h1).1, (hq w h1).2.trans ⟨fun r => by rw [a2]; exact Finset.mem_image_of_mem _ r, fun r => (D.sw r y).1⟩⟩

/-- THE FAN AFTER A STAR STEP -/
theorem SD.fan [Nonempty S] [Fintype K] (hF : FunCls F) (D : SD F v C τ pa st cc θ) (T : TFan F v C) :
    ∃ s : K → Finset (Option W), (∀ k, s k ⊆ cc k) ∧ TFan F (xs v τ) (univ.image s) ∧ (∀ y k z, InS (xs v τ y) (s k) z ↔ InS (xs v τ y) (cc k) z) ∧ (∀ k k', ∀ o ∈ s k, o ∈ cc k' → o ∈ s k') ∧ ∀ k, ¬ st k → s k = (pa k).image some := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  choose Φ fΦ m Z d1 d2 d3 d4 d5 d6 using D.cd
  have hx : ∀ k, ∀ o ∈ cc k, CV F fun y => xs v τ y o := fun k o ho => by
    rcases o with _ | w
    · have : (fun y => xs v τ y none) = fun y => ∑ w, (fun _ : S => if w ∈ τ then (1 : ℝ) else 0) y • (if w ∈ τ then v y w else 0) := funext fun y => by
        show ∑ w ∈ τ, v y w = _
        rw [← Finset.sum_subset (Finset.subset_univ τ) fun w _ k => by simp only [k, if_false]; rw [zero_smul]]
        exact Finset.sum_congr rfl fun w hw => by simp only [hw, if_true]; rw [one_smul]
      rw [this]
      refine CV.sum hF fun w => ?_
      by_cases q : w ∈ τ
      · simp only [q, if_true]; exact CV.smul hF (cls_one hF) (T.xF (D.pC k) ((D.sn k (D.stn ho)).1 q))
      · simp only [q, if_false]; exact CV.smul hF (cls_zero hF) (CV.zero hF)
    · exact T.xF (D.pC k) (D.sw ho y0).1
  obtain ⟨s, s1, -, s3, s4, s5⟩ := tfan_of (F := F) (x := xs v τ) cc hx (m := m) (Z := Z) d1 (fun y k => d2 k y) (fun y k => d3 k y)
    (fun y k => by
      obtain ⟨l, hl⟩ := T.pos y (D.pC k)
      refine ⟨l, fun o ho => ?_⟩
      rcases o with _ | w
      · have sk := D.stn ho
        obtain ⟨b1, -, -, b4, -⟩ := D.sn k sk
        refine lt_of_le_of_ne ((u_in b1).dot fun w hw => (hl w hw).le) fun r => ?_
        have : ∀ w ∈ τ, θ y k ⬝ᵥ v y w = 0 := fun w hw => by
          have r : ∑ w ∈ τ, l ⬝ᵥ v y w = 0 := by rw [← dotProduct_sum]; exact r.symm
          exact absurd ((Finset.sum_eq_zero_iff_of_nonneg fun w hw => (hl w (b1 hw)).le).1 r w hw) (hl w (b1 hw)).ne'
        have := (u_zero this).symm.trans (b4 y); exact zero_ne_one this
      · exact hl w (D.sw ho y).1)
    (fun y k => span_of (d6 k y)) d4 (fun y k => d5 k y) D.cv (D.fc T)
    (fun k o ho o' ho' h => by
      obtain ⟨t, t0, e⟩ := h y0
      rcases o with _ | w <;> rcases o' with _ | w'
      · rfl
      · obtain ⟨-, -, -, b4, -⟩ := D.sn k (D.stn ho)
        have := (D.sw ho' y0).2
        rw [show v y0 w' = _ from e, dotProduct_smul, b4, smul_eq_mul, mul_one] at this
        exact absurd this t0.ne'
      · obtain ⟨-, -, -, b4, -⟩ := D.sn k (D.stn ho')
        have := b4 y0
        rw [e, dotProduct_smul, show θ y0 k ⬝ᵥ xs v τ y0 (some w) = 0 from (D.sw ho y0).2, smul_zero] at this
        exact absurd this zero_ne_one
      · exact congrArg some (T.inj y0 (D.pC k) (D.pC k) (D.sw ho y0).1 (D.sw ho' y0).1 t0 e).symm)
  refine ⟨s, s1, s3, s4, s5, fun k sk => ?_⟩
  obtain ⟨a1, a2, -⟩ := D.un k sk
  refine Finset.Subset.antisymm (a2 ▸ s1 k) fun o ho => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ho
  obtain ⟨b, b0, bA, e⟩ := (s4 y0 k (v y0 w)).2 (InS.som (InS.ray hw) fun w hw => by rw [a2]; exact Finset.mem_image_of_mem _ hw)
  obtain ⟨Φ', _, m', Z', H⟩ := T.cell _ (D.pC k)
  have P := H.pol y0
  obtain ⟨l, hl⟩ := P.pos
  have ne : ∃ o, b o ≠ 0 := by
    by_contra q; push Not at q
    have := hl ⟨w, hw⟩
    dsimp only at this
    rw [e, Finset.sum_eq_zero fun o _ => by rw [q o, zero_smul], dotProduct_zero] at this
    exact lt_irrefl _ this
  obtain ⟨o, ho⟩ := ne
  have h1 := bA o ho
  have h2 := s1 k h1
  rw [a2] at h2
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h2
  obtain ⟨t, ht⟩ := P.kv ⟨w, hw⟩ (v y0 w') fun f hf => by
    have hf : m' y0 f ⬝ᵥ v y0 w = 0 := hf
    rw [e, dotProduct_sum] at hf
    have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => by
      show 0 ≤ m' y0 f ⬝ᵥ (b o • xs v τ y0 o)
      by_cases q : b o = 0
      · rw [q, zero_smul, dotProduct_zero]
      · have h3 := s1 k (bA o q)
        rw [a2] at h3
        obtain ⟨w'', hw'', rfl⟩ := Finset.mem_image.1 h3
        rw [dotProduct_smul]; exact mul_nonneg (b0 _) (P.nn f ⟨w'', hw''⟩)).1 hf _ (mem_univ (some w'))
    rw [dotProduct_smul] at this
    exact (mul_eq_zero.1 this).resolve_left ho
  have : w' = w := congrArg Subtype.val (P.iv ⟨w, hw⟩ ⟨w', hw'⟩ t ht)
  rwa [this] at h1

end

end PT4.Ca
