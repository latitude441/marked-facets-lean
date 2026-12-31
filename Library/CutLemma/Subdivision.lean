/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.StarFan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma 2.2 (the relative derived subdivision) and Lemma 3.2 (the cut lemma).
The new function has the value g(u) - rho at u and the old values at the old rays. Inside an old cell the bend is rho theta > 0; at an old wall the bend changes by at most a small multiple of the old bend. For 2.2 make a star step for each set T of two or more old rays that lies in no marked cell, in any order; if no cell contains T, the step changes nothing. After the step no cell contains T, and later steps do not bring T back, because the old rays of a new cell are old rays of one earlier cell. At the end, two old rays of one cell lie in one marked cell. A new ray is not in the span of the other rays of its cell (theta is 1 at it and 0 at the others). So the unmarked rays of each cell are independent modulo the marked rays, and all marked rays of a cell are from one marked cell.

Notes on the statements. The statement is Lemma 2.2. The order of the star steps is free and no face list is needed. So the fan that is built is in general not the derived subdivision, but it has all properties that Lemma 2.2 states.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `star_step`: one star step with the function g - rho theta.
* `star_all`: finitely many star steps.
* `derived`: LEMMA 2.2, THE RELATIVE DERIVED SUBDIVISION
* `cutLemma`: LEMMA 3.2, THE CUT LEMMA
-/

/-! # Cut lemma: subdivision

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {g : S → Finset W → EV n} {τ : Finset W}

theorem Rf.ge0 {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} {π : Finset W' → Finset W} (R : Rf v C v' C' π) (T : TFan F v C) (T' : TFan F v' C') (P : PLf F v C g) (G : SC v C g) {y : S} {B B' : Finset W'} (h : Wl (v' y) C' B B') (ne : π B ≠ π B') {w : W'} (hw : w ∈ B') : 0 ≤ Jp (g y) (π B) (π B') (v' y w) := by
  by_cases k : w ∈ B
  · rw [Jp_eq]; exact (sub_eq_zero.2 ((R.res T P).ag y B h.1 B' h.2.1 w k hw).symm).ge
  · exact (R.pos T T' P G h ne hw k).le

/-- ONE STAR STEP at the sum of the rays in τ, where τ lies in no marked cell -/
theorem star_step [Nonempty S] (hF : FunCls F) (T : TFan F v C) (M : Mrk C c) (P : PLf F v C g) (G : SC v C g) {e : S → ℝ} (eF : e ∈ F) (e0 : ∀ y, 0 < e y) (τ0 : τ.Nonempty) (τc : ∀ j, ¬ τ ⊆ c j) :
    ∃ (C' : Finset (Finset (Option W))) (π : Finset (Option W) → Finset W) (g' : S → Finset (Option W) → EV n),
      TFan F (xs v τ) C' ∧ Rf v C (xs v τ) C' π ∧ Kp v c (xs v τ) C' π some ∧ PLf F (xs v τ) C' g' ∧ SC (xs v τ) C' g' ∧ (∀ y j, g' y ((c j).image some) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (xs v τ y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      (∀ y A A', Wl (xs v τ y) C' A A' → π A ≠ π A' → ∀ w ∈ A', (1 - e y) * Jp (g y) (π A) (π A') (xs v τ y w) ≤ Jp (g' y) A A' (xs v τ y w)) ∧
      (∀ B ∈ C', ¬ τ.image some ⊆ B) ∧ (∀ B ∈ C', ∀ w, some w ∈ B → w ∈ π B) ∧ ∀ B ∈ C', ∀ y (b : Option W → ℝ), (∀ o, b o ≠ 0 → o ∈ B) → ∑ o, b o • xs v τ y o = 0 → b none = 0 := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  obtain ⟨K, _, pa, st, cc, θ, D⟩ := star_cells hF T τ0
  obtain ⟨s, s1, T', s3, s4, s5⟩ := D.fan hF T
  let C' := (univ : Finset K).image s
  obtain ⟨A1, hA1, -⟩ := T'.cov y0 0
  obtain ⟨k0, -, -⟩ := Finset.mem_image.1 hA1
  let kk : Finset (Option W) → K := fun B => if h : ∃ k, s k = B then h.choose else k0
  have hk : ∀ B ∈ C', s (kk B) = B := fun B hB => by
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 hB
    have h : ∃ k, s k = B := ⟨k, h⟩
    show s (if h : ∃ k, s k = B then h.choose else k0) = B
    rw [dite_eq_left h]; exact h.choose_spec
  have sub : ∀ B ∈ C', B ⊆ cc (kk B) := fun B hB => by have := s1 (kk B); rwa [hk B hB] at this
  have tr : ∀ B ∈ C', ∀ B' ∈ C', ∀ o ∈ B', o ∈ cc (kk B) → o ∈ B := fun B hB B' hB' o ho h => by
    have := s4 (kk B') (kk B) o (by rw [hk B' hB']; exact ho) h; rwa [hk B hB] at this
  have big : ∀ B ∈ C', ∀ y z, InS (xs v τ y) B z → InS (xs v τ y) (cc (kk B)) z := fun B hB y z h => h.mono (sub B hB)
  let π : Finset (Option W) → Finset W := fun B => pa (kk B)
  have R : Rf v C (xs v τ) C' π := fun B hB => ⟨D.pC _, fun y o ho => D.up (InS.ray (sub B hB ho))⟩
  -- the values of the forms at the generators
  have t1 : ∀ B ∈ C', ∀ y w, some w ∈ B → θ y (kk B) ⬝ᵥ xs v τ y (some w) = 0 := fun B hB y w h => (D.sw (sub B hB h) y).2
  have tu : ∀ B ∈ C', ∀ y, none ∈ B → θ y (kk B) ⬝ᵥ xs v τ y none = 1 := fun B hB y h => (D.sn _ (D.stn (sub B hB h))).2.2.2.1 y
  have mk : ∀ j, (c j).image some ∈ C' ∧ π ((c j).image some) = c j ∧ ¬ st (kk ((c j).image some)) := fun j => by
    obtain ⟨k, h1, h2⟩ := D.ol _ (M.1 j) (τc j)
    have hB : (c j).image some ∈ C' := by rw [← h1, ← s5 k h2]; exact Finset.mem_image_of_mem _ (mem_univ _)
    have h3 : c j = π ((c j).image some) := T.sub_eq y0 (M.1 j) (D.pC _) fun w hw => (D.sw (sub _ hB (Finset.mem_image_of_mem _ hw)) y0).1
    exact ⟨hB, h3.symm, fun q => τc j (by rw [h3]; exact (D.sn _ q).1)⟩
  -- the old bends at the new rays off the old cell
  let off : Finset W → Option W → Prop := fun A o => match o with
    | none => ¬ τ ⊆ A
    | some w => w ∉ A
  let Pw : K × K × Option W → Prop := fun i => (∀ y, Wl (v y) C (pa i.1) (pa i.2.1)) ∧ i.2.2 ∈ cc i.2.1 ∧ off (pa i.1) i.2.2
  have J0 : ∀ i, Pw i → ∀ y, 0 < Jp (g y) (pa i.1) (pa i.2.1) (xs v τ y i.2.2) := by
    rintro ⟨k, k', o⟩ ⟨h1, h2, h3⟩ y
    dsimp only at h1 h2 h3 ⊢
    rcases o with _ | w
    · have h4 := (D.sn _ (D.stn h2)).1
      obtain ⟨w, hw, hw'⟩ := Finset.not_subset.1 h3
      show 0 < (g y (pa k') - g y (pa k)) ⬝ᵥ ∑ w ∈ τ, v y w
      rw [dotProduct_sum]
      refine Finset.sum_pos' (fun w hw => ?_) ⟨w, hw, G y _ _ (h1 y) w (h4 hw) hw'⟩
      by_cases q : w ∈ pa k
      · rw [sub_dotProduct, P.ag y _ (D.pC k) _ (D.pC k') w q (h4 hw), sub_self]
      · exact (G y _ _ (h1 y) w (h4 hw) q).le
    · exact G y _ _ (h1 y) w (D.sw h2 y).1 h3
  have xF : ∀ k, ∀ o ∈ cc k, CV F fun y => xs v τ y o := fun k o ho => by
    rcases o with _ | w
    · have h4 := (D.sn _ (D.stn ho)).1
      have : (fun y => xs v τ y none) = fun y => ∑ w, (fun _ : S => if w ∈ τ then (1 : ℝ) else 0) y • (if w ∈ τ then v y w else 0) := funext fun y => by
        show ∑ w ∈ τ, v y w = _
        rw [← Finset.sum_subset (Finset.subset_univ τ) fun w _ k => by simp only [k, if_false]; rw [zero_smul]]
        exact Finset.sum_congr rfl fun w hw => by simp only [hw, if_true]; rw [one_smul]
      rw [this]
      refine CV.sum hF fun w => ?_
      by_cases q : w ∈ τ
      · simp only [q, if_true]; exact CV.smul hF (cls_one hF) (T.xF (D.pC k) (h4 q))
      · simp only [q, if_false]; exact CV.smul hF (cls_zero hF) (CV.zero hF)
    · exact T.xF (D.pC k) (D.sw ho y0).1
  -- a small number in the class
  have dF : ∀ {u w : S → EV n}, CV F u → CV F w → (fun y => u y ⬝ᵥ w y) ∈ F := fun h h' => h.dot hF h'
  have sqF : ∀ {f : S → ℝ}, f ∈ F → (fun y => 1 + f y * f y) ∈ F := fun h => hF.add _ (cls_one hF) _ (hF.mul _ h _ h)
  have cF : ∀ r : ℚ, (fun _ : S => (r : ℝ)) ∈ F := fun r => hF.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  obtain ⟨ε, εF, ε0, hε⟩ := small_2 hF eF (cF (1 / 2)) e0 fun y => by norm_num
  obtain ⟨ρ1, r1F, r10, r1⟩ := small_F' hF Pw (a := fun i y => ε y * Jp (g y) (pa i.1) (pa i.2.1) (xs v τ y i.2.2)) (b := fun i y => (1 + (θ y i.1 ⬝ᵥ xs v τ y i.2.2) * (θ y i.1 ⬝ᵥ xs v τ y i.2.2)) + (1 + (θ y i.2.1 ⬝ᵥ xs v τ y i.2.2) * (θ y i.2.1 ⬝ᵥ xs v τ y i.2.2)))
    (fun i hi => hF.mul _ εF _ (dF (CV.sub hF (P.cv _ (D.pC _)) (P.cv _ (D.pC _))) (xF _ _ hi.2.1))) (fun i hi => hF.add _ (sqF (dF (D.tF _) (xF _ _ hi.2.1))) _ (sqF (dF (D.tF _) (xF _ _ hi.2.1)))) fun i hi y => mul_pos (ε0 y) (J0 i hi y)
  obtain ⟨ρ2, r2F, r20, r2⟩ := small_F' hF (fun _ : K => True) (a := fun _ => e) (b := fun k y => 1 + θ y k ⬝ᵥ θ y k) (fun _ _ => eF) (fun k _ => hF.add _ (cls_one hF) _ (dF (D.tF k) (D.tF k))) fun _ _ => e0
  obtain ⟨ρ, ρF, ρ0, hρ⟩ := small_2 hF r1F r2F r10 r20
  let g' : S → Finset (Option W) → EV n := fun y B => g y (π B) - ρ y • θ y (kk B)
  have Jg : ∀ y B B' x, Jp (g' y) B B' x = Jp (g y) (π B) (π B') x + ρ y * (θ y (kk B) ⬝ᵥ x - θ y (kk B') ⬝ᵥ x) := fun y B B' x => by
    simp only [Jp_eq, g', sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have P' : PLf F (xs v τ) C' g' := by
    refine ⟨fun B hB => CV.sub hF (P.cv _ (D.pC _)) (CV.smul hF ρF (D.tF _)), fun y B hB B' hB' o ho ho' => ?_⟩
    have h1 := (R.res T P).ag y B hB B' hB' o ho ho'
    show (g y (π B) - ρ y • θ y (kk B)) ⬝ᵥ _ = (g y (π B') - ρ y • θ y (kk B')) ⬝ᵥ _
    rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, h1]
    rcases o with _ | w
    · rw [tu B hB y ho, tu B' hB' y ho']
    · rw [t1 B hB y w ho, t1 B' hB' y w ho']
  -- the bend at a new ray off the cell, for two different old cells
  have key : ∀ y B B', Wl (xs v τ y) C' B B' → π B ≠ π B' → ∀ o ∈ B', o ∉ B → 0 < Jp (g' y) B B' (xs v τ y o) ∧ (1 - e y) * Jp (g y) (π B) (π B') (xs v τ y o) ≤ Jp (g' y) B B' (xs v τ y o) := fun y B B' h ne o ho ho' => by
    have hB := h.1; have hB' := h.2.1
    have no : o ∉ cc (kk B) := fun q => ho' (tr B hB B' hB' o ho q)
    rw [Jg]
    by_cases q : off (π B) o
    · have hi : Pw (kk B, kk B', o) := ⟨fun y' => (R.wall T h ne).1.all T y', sub B' hB' ho, q⟩
      have a1 := r1 _ hi y
      have a2 : 0 < Jp (g y) (π B) (π B') (xs v τ y o) := J0 _ hi y
      dsimp only at a1
      have b1 := sq1 (θ y (kk B) ⬝ᵥ xs v τ y o)
      have b2 := sq1 (θ y (kk B') ⬝ᵥ xs v τ y o)
      rw [abs_of_nonneg (by linarith [abs_nonneg (θ y (kk B) ⬝ᵥ xs v τ y o), abs_nonneg (θ y (kk B') ⬝ᵥ xs v τ y o)])] at a1
      have a1 : _ ≤ ε y * Jp (g y) (π B) (π B') (xs v τ y o) := a1
      generalize Jp (g y) (π B) (π B') (xs v τ y o) = jg at *
      generalize θ y (kk B) ⬝ᵥ xs v τ y o = p at *
      generalize θ y (kk B') ⬝ᵥ xs v τ y o = q' at *
      have b3 : -((1 + p * p) + (1 + q' * q')) ≤ p - q' := by linarith [(absle b1).1, (absle b2).2]
      have b4 : 0 ≤ (1 + p * p) + (1 + q' * q') := by nlinarith [mul_self_nonneg p, mul_self_nonneg q']
      have b5 := mul_le_mul_of_nonneg_left b3 (ρ0 y).le
      have b6 := mul_le_mul_of_nonneg_right (hρ y).1 b4
      have b7 := mul_le_mul_of_nonneg_right (hε y).1 a2.le
      have b8 := mul_le_mul_of_nonneg_right (hε y).2 a2.le
      push_cast at b8
      constructor <;> nlinarith
    · rcases o with _ | w
      · have q : τ ⊆ π B := not_not.1 q
        exfalso
        by_cases sk : st (kk B)
        · exact no (D.sn _ sk).2.1
        · exact (D.un _ sk).1 q
      · have q : w ∈ π B := not_not.1 q
        have a1 : 0 < θ y (kk B) ⬝ᵥ v y w := lt_of_le_of_ne (D.t0 _ y w q) fun r => no (D.ws q r.symm)
        have a2 : Jp (g y) (π B) (π B') (xs v τ y (some w)) = 0 := by
          rw [Jp_eq]; exact sub_eq_zero.2 (P.ag y _ (D.pC _) _ (D.pC _) w q (D.sw (sub B' hB' ho) y).1).symm
        have a3 : 0 < ρ y * (θ y (kk B) ⬝ᵥ xs v τ y (some w) - θ y (kk B') ⬝ᵥ xs v τ y (some w)) := by
          rw [t1 B' hB' y w ho, sub_zero]; exact mul_pos (ρ0 y) a1
        rw [a2, mul_zero, zero_add]; exact ⟨a3, a3.le⟩
  refine ⟨C', π, g', T', R, ⟨fun j y w hw => rfl, ⟨fun j => (mk j).1, fun i j ne => (Finset.disjoint_image (Option.some_injective _)).2 (M.2 i j ne)⟩, fun j => (mk j).2.1⟩, P', fun y B B' h o ho ho' => ?_, fun y j => ?_, fun y B hB x hx => ?_, fun y B B' h ne o ho => ?_, fun B hB h => ?_, fun B hB w hw => (D.sw (sub B hB hw) y0).1, fun B hB y b bB e => ?_⟩
  · by_cases ne : π B = π B'
    · have hB := h.1; have hB' := h.2.1
      have no : o ∉ cc (kk B) := fun q => ho' (tr B hB B' hB' o ho q)
      rw [Jg, ne, Jp_eq, sub_self, zero_add]
      rcases o with _ | w
      · exfalso
        have h1 : τ ⊆ π B := ne ▸ (D.sn _ (D.stn (sub B' hB' ho))).1
        by_cases sk : st (kk B)
        · exact no (D.sn _ sk).2.1
        · exact (D.un _ sk).1 h1
      · have q : w ∈ π B := ne ▸ (D.sw (sub B' hB' ho) y).1
        rw [t1 B' hB' y w ho, sub_zero]
        exact mul_pos (ρ0 y) (lt_of_le_of_ne (D.t0 _ y w q) fun r => no (D.ws q r.symm))
    · exact (key y B B' h ne o ho ho').1
  · obtain ⟨-, h2, h3⟩ := mk j
    show g y (π _) - ρ y • θ y (kk _) = _
    rw [h2, (D.un _ h3).2.2 y, smul_zero, sub_zero]
  · have a1 : g' y B ⬝ᵥ x - g y (π B) ⬝ᵥ x = -(ρ y * (θ y (kk B) ⬝ᵥ x)) := by simp only [g', sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have a2 := r2 (kk B) trivial y
    have a3 : 0 ≤ 1 + θ y (kk B) ⬝ᵥ θ y (kk B) := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    rw [abs_of_nonneg a3] at a2
    rw [a1, abs_neg, abs_mul, abs_of_pos (ρ0 y)]
    refine (mul_le_mul_of_nonneg_left (dot_len _ _) (ρ0 y).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hρ y).2 a3).trans a2) (len_nn _)
  · by_cases k : o ∈ B
    · have a1 : Jp (g y) (π B) (π B') (xs v τ y o) = 0 := by rw [Jp_eq]; exact sub_eq_zero.2 ((R.res T P).ag y B h.1 B' h.2.1 o k ho).symm
      have a2 : Jp (g' y) B B' (xs v τ y o) = 0 := by rw [Jp_eq]; exact sub_eq_zero.2 (P'.ag y B h.1 B' h.2.1 o k ho).symm
      rw [a1, a2, mul_zero]
    · exact (key y B B' h ne o ho k).2
  · have h1 : ∀ w ∈ τ, some w ∈ cc (kk B) := fun w hw => sub B hB (h (Finset.mem_image_of_mem _ hw))
    by_cases sk : st (kk B)
    · have := (D.sn _ sk).2.2.2.1 y0
      rw [u_zero fun w hw => (D.sw (h1 w hw) y0).2] at this; exact zero_ne_one this
    · exact (D.un _ sk).1 fun w hw => (D.sw (h1 w hw) y0).1
  · by_contra q
    have hn := bB none q
    have a1 : θ y (kk B) ⬝ᵥ ∑ o, b o • xs v τ y o = b none := by
      rw [dotProduct_sum, Fintype.sum_option, dotProduct_smul, tu B hB y hn, smul_eq_mul, mul_one, Finset.sum_eq_zero, add_zero]
      intro w _
      by_cases r : b (some w) = 0
      · rw [r, zero_smul, dotProduct_zero]
      · rw [dotProduct_smul, t1 B hB y w (bB _ r), smul_zero]
    rw [e, dotProduct_zero] at a1; exact q a1.symm

/-- FINITELY MANY STAR STEPS, in any order -/
theorem star_all [Nonempty S] (hF : FunCls F) (T : TFan F v C) (M : Mrk C c) (P : PLf F v C g) (G : SC v C g) (𝒯 : Finset (Finset W)) (h𝒯 : ∀ τ ∈ 𝒯, τ.Nonempty ∧ ∀ j, ¬ τ ⊆ c j) : ∀ e ∈ F, (∀ y, 0 < e y) →
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (g' : S → Finset W' → EV n),
      TFan F v' C' ∧ Rf v C v' C' π ∧ Kp v c v' C' π ι ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → ∀ w ∈ A', (1 - e y) * Jp (g y) (π A) (π A') (v' y w) ≤ Jp (g' y) A A' (v' y w)) ∧
      Function.Injective ι ∧ (∀ τ ∈ 𝒯, ∀ B ∈ C', ¬ τ.image ι ⊆ B) ∧ (∀ B ∈ C', ∀ w, ι w ∈ B → w ∈ π B) ∧ (∀ y w, v' y (ι w) = v y w) ∧
      ∀ B ∈ C', ∀ y (b : W' → ℝ), (∀ o, b o ≠ 0 → o ∈ B) → ∑ o, b o • v' y o = 0 → ∀ o, (∀ w, ι w ≠ o) → b o = 0 := by
  classical
  induction 𝒯 using Finset.induction_on with
  | empty =>
    refine fun e eF e0 => ⟨W, inferInstance, inferInstance, v, C, id, id, g, T, fun A hA => ⟨hA, fun y w hw => InS.ray hw⟩, ⟨fun j y w hw => rfl, ⟨fun j => by show image id (c j) ∈ C; rw [Finset.image_id]; exact M.1 j, fun i j h => by show Disjoint (image id (c i)) (image id (c j)); rw [Finset.image_id, Finset.image_id]; exact M.2 i j h⟩, fun j => by rw [Finset.image_id]; rfl⟩, P, G, fun y j => by rw [Finset.image_id], fun y A hA x hx => ?_, fun y A A' h ne w hw => ?_, Function.injective_id, fun τ h => absurd h (Finset.notMem_empty _), fun B hB w hw => hw, fun y w => rfl, fun B hB y b bB e o ho => absurd rfl (ho o)⟩
    · show |g y A ⬝ᵥ x - g y A ⬝ᵥ x| ≤ _
      rw [sub_self, abs_zero]; exact mul_nonneg (e0 y).le (len_nn _)
    · have h0 : 0 ≤ Jp (g y) A A' (v y w) := by
        by_cases k : w ∈ A
        · rw [Jp_eq, P.ag y A h.1 A' h.2.1 w k hw, sub_self]
        · exact (G y A A' h w hw k).le
      show (1 - e y) * Jp (g y) A A' (v y w) ≤ Jp (g y) A A' (v y w)
      nlinarith [mul_nonneg (e0 y).le h0]
  | insert τ 𝒯 hn ih =>
    intro e eF e0
    have cF : ∀ r : ℚ, (fun _ : S => (r : ℝ)) ∈ F := fun r => hF.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
    obtain ⟨ε, εF, ε0, hε⟩ := small_2 hF (hF.mul _ (cF (1 / 2)) _ eF) (cF (1 / 2)) (fun y => mul_pos (by norm_num) (e0 y)) fun y => by norm_num
    obtain ⟨W1, _, _, v1, C1, π1, ι1, g1, T1, R1, K1, P1, G1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (fun τ h => h𝒯 τ (Finset.mem_insert_of_mem h)) ε εF ε0
    obtain ⟨τ0, τc⟩ := h𝒯 τ (Finset.mem_insert_self _ _)
    obtain ⟨C2, π2, g2, T2, R2, K2, P2, G2, b1, b2, b3, b4, b5, b6⟩ := star_step (c := fun j => (c j).image ι1) (τ := τ.image ι1) hF T1 K1.2.1 P1 G1 εF ε0 (τ0.image _) fun j h => τc j ((Finset.image_subset_image_iff a4).1 h)
    have im : ∀ A : Finset W, A.image (some ∘ ι1) = (A.image ι1).image some := fun A => Finset.image_image.symm
    have R := R1.trans R2
    refine ⟨Option W1, inferInstance, inferInstance, _, C2, π1 ∘ π2, some ∘ ι1, g2, T2, R, K1.trans K2, P2, G2, fun y j => by rw [im, b1, a1], fun y B hB x hx => ?_, fun y B B' h ne o ho => ?_, (Option.some_injective _).comp a4, fun σ hσ B hB h => ?_, fun B hB w hw => a6 _ (R2 B hB).1 w (b5 B hB _ hw), fun y w => a7 y w, fun B hB y b bB e o ho => ?_⟩
    · have u1 := b2 y B hB x hx
      have u2 := a2 y _ (R2 B hB).1 x (R2.up hB hx)
      have u3 := mul_le_mul_of_nonneg_right (hε y).1 (len_nn x)
      push_cast at u3
      show |g2 y B ⬝ᵥ x - g y (π1 (π2 B)) ⬝ᵥ x| ≤ _
      have := abs_add_le (g2 y B ⬝ᵥ x - g1 y (π2 B) ⬝ᵥ x) (g1 y (π2 B) ⬝ᵥ x - g y (π1 (π2 B)) ⬝ᵥ x)
      rw [sub_add_sub_cancel] at this
      linarith
    · have ne2 : π2 B ≠ π2 B' := fun q => ne (congrArg π1 q)
      have W1' := (R2.wall T1 h ne2).1
      have u1 := b3 y B B' h ne2 o ho
      have u2 : 0 ≤ ((g1 y (π2 B') - g1 y (π2 B)) - (1 - ε y) • (g y (π1 (π2 B')) - g y (π1 (π2 B)))) ⬝ᵥ xs v1 (τ.image ι1) y o := ((R2 _ h.2.1).2 y o ho).dot fun w hw => by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; exact sub_nonneg.2 (a3 y _ _ W1' ne w hw)
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at u2
      have u3 := R.ge0 T T2 P G h ne ho
      have u4 := (hε y).1; have u5 := (hε y).2; have u6 := ε0 y
      push_cast at u4 u5
      change (1 - e y) * Jp (g y) (π1 (π2 B)) (π1 (π2 B')) _ ≤ _
      change 0 ≤ Jp (g y) (π1 (π2 B)) (π1 (π2 B')) _ at u3
      change 0 ≤ Jp (g1 y) (π2 B) (π2 B') _ - (1 - ε y) * Jp (g y) (π1 (π2 B)) (π1 (π2 B')) _ at u2
      have u7 := mul_le_mul_of_nonneg_left (sub_nonneg.1 u2) (show 0 ≤ 1 - ε y by linarith)
      refine le_trans ?_ (u7.trans u1)
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ u3
      nlinarith [mul_self_nonneg (ε y)]
    · rw [im] at h
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact b4 B hB h
      · refine a5 σ hσ _ (R2 B hB).1 fun w hw => b5 B hB w (h (Finset.mem_image_of_mem _ hw))
    · have h0 := b6 B hB y b bB e
      rcases o with _ | w
      · exact h0
      · rw [Fintype.sum_option, h0, zero_smul, zero_add] at e
        exact a8 _ (R2 B hB).1 y (fun w => b (some w)) (fun w hw => b5 B hB w (bB _ hw)) e w fun w' q => ho w' (congrArg some q)

end

/-- LEMMA 2.2, THE RELATIVE DERIVED SUBDIVISION -/
theorem derived : Derived := by
  classical
  intro S F hF n W _ _ J _ v C c g e T M P G eF e0
  rcases isEmpty_or_nonempty S with E | E
  · refine ⟨W, inferInstance, inferInstance, v, univ.image c, id, id, g, ⟨fun A hA => ?_, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩, fun A hA => ⟨?_, fun y => isEmptyElim y⟩, ⟨fun j y => isEmptyElim y, ⟨fun j => ?_, fun i j h => by show Disjoint (image id (c i)) (image id (c j)); rw [Finset.image_id, Finset.image_id]; exact M.2 i j h⟩, fun j => by rw [Finset.image_id]; rfl⟩, fun A hA => ⟨fun i j w hw hi w' hw' hj => ?_, fun y => isEmptyElim y⟩, ⟨fun A hA => ?_, fun y => isEmptyElim y⟩, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA; exact T.cell _ (M.1 j)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA; exact M.1 j
    · show image id (c j) ∈ _; rw [Finset.image_id]; exact Finset.mem_image_of_mem _ (mem_univ j)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
      have hi : w ∈ image id (c i) := hi
      have hj : w' ∈ image id (c j) := hj
      rw [Finset.image_id] at hi hj
      have h1 : k = i := by by_contra q; exact Finset.disjoint_left.1 (M.2 k i q) hw hi
      have h2 : k = j := by by_contra q; exact Finset.disjoint_left.1 (M.2 k j q) hw' hj
      exact h1.symm.trans h2
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA; exact P.cv _ (M.1 j)
  let 𝒯 : Finset (Finset W) := univ.filter fun τ => τ.Nonempty ∧ 2 ≤ τ.card ∧ ∀ j, ¬ τ ⊆ c j
  obtain ⟨W', _, _, v', C', π, ι, g', T', R, K, P', G', a1, a2, a3, a4, a5, a6, a7, a8⟩ := star_all hF T M P G 𝒯 (fun τ h => ⟨(Finset.mem_filter.1 h).2.1, (Finset.mem_filter.1 h).2.2.2⟩) e eF e0
  -- two old rays of one new cell lie in one marked cell
  have two : ∀ B ∈ C', ∀ w w', w ≠ w' → ι w ∈ B → ι w' ∈ B → ∃ j, w ∈ c j ∧ w' ∈ c j := fun B hB w w' ne h h' => by
    by_contra q; push Not at q
    refine a5 {w, w'} (Finset.mem_filter.2 ⟨mem_univ _, ⟨w, by simp⟩, (Finset.card_pair ne).ge, fun j k => q j (k (by simp)) (k (by simp))⟩) B hB fun o ho => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ho
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact h
    · rw [Finset.mem_singleton.1 hu]; exact h'
  have one : ∀ {i j w}, w ∈ c i → w ∈ c j → i = j := fun {i j w} h h' => by by_contra q; exact Finset.disjoint_left.1 (M.2 i j q) h h'
  refine ⟨W', inferInstance, inferInstance, v', C', π, ι, g', T', R, K, fun B hB => ⟨fun i j o ho hi o' ho' hj => ?_, fun y b bB e o ho => ?_⟩, P', G', a1, a2, a3⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hj
    by_cases q : w = w'
    · subst q; exact one hw hw'
    · obtain ⟨k, h1, h2⟩ := two B hB w w' q ho ho'
      exact (one hw h1).trans (one h2 hw')
  · by_cases k : ∃ w, ι w = o
    swap
    · push Not at k; exact a8 B hB y b bB e o k
    obtain ⟨w, rfl⟩ := k
    by_contra q
    rw [Finset.sum_eq_single (ι w)] at e
    · obtain ⟨l, hl⟩ := T'.pos y hB
      have := hl _ (bB _ q)
      rw [(smul_eq_zero.1 e).resolve_left q, dotProduct_zero] at this; exact lt_irrefl _ this
    · intro o' _ ne
      by_cases r : b o' = 0
      · rw [r, zero_smul]
      · by_cases k' : ∃ w', ι w' = o'
        · obtain ⟨w', rfl⟩ := k'
          obtain ⟨j, h1, -⟩ := two B hB w w' (fun h => ne (by rw [h])) (bB _ q) (bB _ r)
          exact absurd (Finset.mem_image_of_mem _ h1) (ho j)
        · push Not at k'; exact absurd (a8 B hB y b bB e o' k') r
    · exact fun h => absurd (mem_univ _) h

/-- LEMMA 3.2, THE CUT LEMMA -/
theorem cutLemma : CutLemma := cut_of derived

end PT4.Ca
