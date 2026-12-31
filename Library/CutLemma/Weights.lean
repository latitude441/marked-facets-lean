/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.RefinementBends

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The choice of a, and the function N.
a_w^2 - lam_w^2 = delta^2. On a cell N is +-(lam - sum lam_w (dual form of w)) over the unmarked rays w; the sign is that of the one marked cell that the cell meets.

Notes on the statements. The lemma needs only a_b > abs(lam_b) and a_b^2 - lam_b^2 <= delta^2, so one formula is enough.

=== STATEMENTS
* `az`: a_w = sqrt(lam_w^2 + delta^2) at the unsure rays and abs(lam_w) at the sure rays.
* `dat_of`: this is a correct choice.
* `exN`: the function N with N = abs(lam) at the marked rays and 0 at the unmarked rays is PL.
* `lz`: the values of lam at the used rays, 0 at unused names
* `az_any`: the standard deviation of the place w
* `duals`: all dual forms
* `Rf.bcmp`: comparison of bends at a piece of an old wall
-/

/-! # Cut lemma: weights

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {p : S → Finset W → EV n} {lam : S → W → ℝ} {τ : W → Cl}

theorem Jp_eq {W : Type} (p : Finset W → EV n) (A A' : Finset W) (x : EV n) : Jp p A A' x = p A' ⬝ᵥ x - p A ⬝ᵥ x := sub_dotProduct _ _ _

open Classical in
/-- the values of lam at the used rays, 0 at unused names -/
noncomputable def lz (C : Finset (Finset W)) (lam : S → W → ℝ) (y : S) (w : W) : ℝ := if ∃ A ∈ C, w ∈ A then lam y w else 0

open Classical in
noncomputable def tz (C : Finset (Finset W)) (τ : W → Cl) (w : W) : Cl := if ∃ A ∈ C, w ∈ A then τ w else .zero

/-- the choice of a: sqrt(lam^2 + delta^2) at the unsure rays, abs(lam) at the sure rays -/
noncomputable def az (C : Finset (Finset W)) (lam : S → W → ℝ) (τ : W → Cl) (δ : S → ℝ) (y : S) (w : W) : ℝ := match tz C τ w with
  | .pos => lz C lam y w
  | .neg => -lz C lam y w
  | .zero => 0
  | .any => Real.sqrt (lz C lam y w ^ 2 + δ y ^ 2)

theorem lz_eq {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) (y : S) : lz C lam y w = lam y w := ite_eq_left ⟨A, hA, hw⟩

theorem tz_eq {A : Finset W} (hA : A ∈ C) {w : W} (hw : w ∈ A) : tz C τ w = τ w := ite_eq_left ⟨A, hA, hw⟩

export PT4.Jl (cls_neg)

theorem az_pat (kl : Kl τ lam) {δ : S → ℝ} (d0 : ∀ y, 0 < δ y) (y : S) : Pat (tz C τ) (lz C lam y) (az C lam τ δ y) := fun w => by
  by_cases h : ∃ A ∈ C, w ∈ A
  · have e1 : tz C τ w = τ w := ite_eq_left h
    have e2 : lz C lam y w = lam y w := ite_eq_left h
    have := kl w
    unfold az
    rw [e1, e2]
    cases q : τ w <;> rw [q] at this <;> dsimp only at this ⊢
    · exact ⟨this y, rfl⟩
    · exact ⟨this y, rfl⟩
    · exact ⟨this y, rfl⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (pow_pos (d0 y) 2))
  · have e1 : tz C τ w = .zero := ite_eq_right h
    have e2 : lz C lam y w = 0 := ite_eq_right h
    unfold az; rw [e1, e2]; exact ⟨rfl, rfl⟩

/-- the standard deviation of the place w -/
theorem az_any {δ : S → ℝ} (d0 : ∀ y, 0 < δ y) (y : S) {w : W} (h : tz C τ w = .any) : Real.sqrt (az C lam τ δ y w ^ 2 - lz C lam y w ^ 2) = δ y := by
  unfold az; rw [h]; dsimp only
  rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (d0 y).le]

theorem az_sure {δ : S → ℝ} (y : S) {w : W} (h : tz C τ w ≠ .any) : Real.sqrt (az C lam τ δ y w ^ 2 - lz C lam y w ^ 2) = 0 := by
  refine Real.sqrt_eq_zero'.2 ?_
  unfold az
  cases q : tz C τ w <;> dsimp only
  · exact (sub_self _).le
  · nlinarith
  · nlinarith [sq_nonneg (lz C lam y w)]
  · exact absurd q h

theorem dat_of (hF : FunCls F) (T : TFan F v C) (K : Mrk C c) (Q : CSi v C c) (P : PLf F v C p) (V : Vl v C p lam) (kl : Kl τ lam) (m : Mc τ c) {δ : S → ℝ} (dF : δ ∈ F) (d0 : ∀ y, 0 < δ y) : Dat F v C c p (lz C lam) (az C lam τ δ) (tz C τ) := by
  have lF : ∀ w, (fun y => lz C lam y w) ∈ F := fun w => by
    by_cases h : ∃ A ∈ C, w ∈ A
    · obtain ⟨A, hA, hw⟩ := h
      have : (fun y => lz C lam y w) = fun y => p y A ⬝ᵥ v y w := funext fun y => by rw [lz_eq hA hw, V y A hA w hw]
      rw [this]; exact (P.cv A hA).dot hF (T.xF hA hw)
    · have : (fun y => lz C lam y w) = fun _ => 0 := funext fun y => ite_eq_right h
      rw [this]; exact cls_zero hF
  refine ⟨hF, T, K, Q, P, fun y A hA w hw => by rw [lz_eq hA hw]; exact V y A hA w hw, fun w => ?_, fun j => ?_, lF, fun w => ?_, az_pat kl d0⟩
  · by_cases h : ∃ A ∈ C, w ∈ A
    · obtain ⟨A, hA, hw⟩ := h
      rw [tz_eq hA hw]; have := kl w
      cases q : τ w <;> rw [q] at this <;> dsimp only at this ⊢ <;> (try trivial) <;> intro y <;> rw [lz_eq hA hw] <;> exact this y
    · have : tz C τ w = .zero := ite_eq_right h
      rw [this]; exact fun y => ite_eq_right h
  · have : ∀ w ∈ c j, tz C τ w = τ w := fun w hw => tz_eq (K.1 j) hw
    exact (m j).imp (fun h w hw => by rw [this w hw]; exact h w hw) fun h w hw => by rw [this w hw]; exact h w hw
  · unfold az
    cases q : tz C τ w <;> dsimp only
    · exact lF w
    · exact PT4.Jl.cls_neg hF (lF w)
    · exact cls_zero hF
    · simp only [pow_two]
      exact hF.sqrt _ (hF.add _ (hF.mul _ (lF w) _ (lF w)) _ (hF.mul _ dF _ dF)) fun y => add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (d0 y) (d0 y))

/-- all dual forms -/
theorem duals [Nonempty S] (hF : FunCls F) (T : TFan F v C) (Q : CSi v C c) : ∃ d : Finset W → W → S → EV n, (∀ A w, CV F (d A w)) ∧ ∀ A ∈ C, ∀ w ∈ A, (∀ j, w ∉ c j) → ∀ y, ∀ w' ∈ A, d A w y ⬝ᵥ v y w' = if w' = w then 1 else 0 := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have H : ∀ (A : Finset W) (w : W), ∃ d : S → EV n, CV F d ∧ (A ∈ C → w ∈ A → (∀ j, w ∉ c j) → ∀ y, ∀ w' ∈ A, d y ⬝ᵥ v y w' = if w' = w then 1 else 0) := fun A w => by
    by_cases h : A ∈ C ∧ w ∈ A ∧ ∀ j, w ∉ c j
    · obtain ⟨d, h1, h2⟩ := T.dual hF Q y0 h.1 h.2.1 h.2.2; exact ⟨d, h1, fun _ _ _ => h2⟩
    · exact ⟨fun _ => 0, CV.zero hF, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose d d1 d2 using H
  exact ⟨d, d1, fun A hA w hw h => d2 A w hA hw h⟩

theorem dual_co {q : EV n} {y : S} {A : Finset W} {w : W} (h : ∀ w' ∈ A, q ⬝ᵥ v y w' = if w' = w then 1 else 0) {b : W → ℝ} (bA : ∀ w, b w ≠ 0 → w ∈ A) : q ⬝ᵥ ∑ w, b w • v y w = b w := by
  rw [dotProduct_sum, Finset.sum_eq_single w]
  · by_cases k : b w = 0
    · rw [k, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, h w (bA w k), ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro w' _ r
    by_cases k : b w' = 0
    · rw [k, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, h w' (bA w' k), ite_eq_right r, smul_zero]
  · exact fun q => absurd (mem_univ w) q

theorem TFan.rep (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) (z : EV n) : ∃ E : W → ℝ, (∀ b, E b ≠ 0 → b ∈ A) ∧ z = ∑ b, E b • v y b := by
  classical
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show z ∈ Submodule.span ℝ (Set.range fun w : {w // w ∈ A} => v y w.1) by rw [T.span y hA]; exact Submodule.mem_top)
  let E : W → ℝ := fun w => if h : w ∈ A then b ⟨w, h⟩ else 0
  have E1 : ∀ w, w ∉ A → E w = 0 := fun w h => dite_eq_right h
  have E2 : ∀ w : {w // w ∈ A}, E w.1 = b w := fun w => dite_eq_left w.2
  refine ⟨E, fun w h => by by_contra k; exact h (E1 w k), ?_⟩
  rw [← hb, ← Finset.sum_subset (Finset.subset_univ A) fun w _ k => by rw [E1 w k, zero_smul], ← Finset.sum_coe_sort A fun w => E w • v y w]
  exact Finset.sum_congr rfl fun w _ => by rw [E2 w]

/-- the function N: abs(lam) at the marked rays, 0 at the unmarked rays -/
theorem exN [Nonempty S] (hF : FunCls F) (T : TFan F v C) (Q : CSi v C c) (P : PLf F v C p) (V : Vl v C p lam) (kl : Kl τ lam) (m : Mc τ c) (lF : ∀ A ∈ C, ∀ w ∈ A, (fun y => lam y w) ∈ F) :
    ∃ N : S → Finset W → EV n, PLf F v C N ∧ (∀ y, ∀ A ∈ C, ∀ j, ∀ w ∈ A, w ∈ c j → N y A ⬝ᵥ v y w = |lam y w|) ∧ ∀ y, ∀ A ∈ C, ∀ w ∈ A, (∀ j, w ∉ c j) → N y A ⬝ᵥ v y w = 0 := by
  classical
  obtain ⟨d, d1, d2⟩ := duals hF T Q
  let s : Finset W → ℝ := fun A => if ∃ w ∈ A, ∃ j, w ∈ c j ∧ τ w = .neg then -1 else 1
  let N : S → Finset W → EV n := fun y A => s A • (p y A - ∑ w, (if w ∈ A ∧ ∀ j, w ∉ c j then lam y w else 0) • d A w y)
  have val : ∀ y, ∀ A ∈ C, ∀ w ∈ A, N y A ⬝ᵥ v y w = s A * (lam y w - if ∀ j, w ∉ c j then lam y w else 0) := fun y A hA w hw => by
    show (s A • _) ⬝ᵥ _ = _
    rw [smul_dotProduct, smul_eq_mul, sub_dotProduct, V y A hA w hw, sum_dotProduct]
    congr 2
    rw [Finset.sum_eq_single w]
    · by_cases h : ∀ j, w ∉ c j
      · rw [ite_eq_left (⟨hw, h⟩ : w ∈ A ∧ ∀ j, w ∉ c j), ite_eq_left h, smul_dotProduct, d2 A hA w hw h y w hw, ite_eq_left rfl, smul_eq_mul, mul_one]
      · rw [ite_eq_right fun q : w ∈ A ∧ ∀ j, w ∉ c j => h q.2, ite_eq_right h, zero_smul, zero_dotProduct]
    · intro w' _ q
      by_cases h : w' ∈ A ∧ ∀ j, w' ∉ c j
      · rw [smul_dotProduct, d2 A hA w' h.1 h.2 y w hw, ite_eq_right (Ne.symm q), smul_zero]
      · rw [ite_eq_right h, zero_smul, zero_dotProduct]
    · exact fun q => absurd (mem_univ w) q
  have v1 : ∀ y, ∀ A ∈ C, ∀ j, ∀ w ∈ A, w ∈ c j → N y A ⬝ᵥ v y w = |lam y w| := fun y A hA j w hw hj => by
    rw [val y A hA w hw, ite_eq_right fun h : ∀ j, w ∉ c j => h j hj, sub_zero]
    have kw := kl w
    by_cases h : ∃ w ∈ A, ∃ j, w ∈ c j ∧ τ w = .neg
    · have e : s A = -1 := ite_eq_left h
      obtain ⟨w', hw', j', hj', q⟩ := h
      have : j' = j := (Q A hA).1 j' j w' hw' hj' w hw hj
      subst this
      have := (m j').resolve_left fun r => by rcases r w' hj' with r | r <;> rw [q] at r <;> exact absurd r (by simp)
      rcases this w hj with r | r <;> rw [r] at kw <;> dsimp only at kw
      · rw [kw y, mul_zero, abs_zero]
      · rw [e, neg_one_mul, abs_of_neg (kw y)]
    · have e : s A = 1 := ite_eq_right h
      have nn : τ w ≠ .neg := fun q => h ⟨w, hw, j, hj, q⟩
      rw [e, one_mul]
      rcases m j with r | r <;> rcases r w hj with r | r <;> rw [r] at kw <;> dsimp only at kw
      · rw [kw y, abs_zero]
      · rw [abs_of_pos (kw y)]
      · rw [kw y, abs_zero]
      · exact absurd r nn
  have v0 : ∀ y, ∀ A ∈ C, ∀ w ∈ A, (∀ j, w ∉ c j) → N y A ⬝ᵥ v y w = 0 := fun y A hA w hw h => by rw [val y A hA w hw, ite_eq_left h, sub_self, mul_zero]
  refine ⟨N, ⟨fun A hA => ?_, fun y A hA A' hA' w hw hw' => ?_⟩, v1, v0⟩
  · refine CV.smul hF (hF.con _ ?_) (CV.sub hF (P.cv A hA) (CV.sum hF fun w => CV.smul hF ?_ (d1 A w)))
    · show IsAlgebraic ℚ (if _ then (-1 : ℝ) else 1); split_ifs; exacts [(isAlgebraic_one (R := ℚ) (A := ℝ)).neg, isAlgebraic_one (R := ℚ) (A := ℝ)]
    · by_cases h : w ∈ A ∧ ∀ j, w ∉ c j
      · simp only [h, implies_true, and_self, if_true, not_false_eq_true]; exact lF A hA w h.1
      · simp only [h, if_false]; exact cls_zero hF
  · by_cases h : ∀ j, w ∉ c j
    · rw [v0 y A hA w hw h, v0 y A' hA' w hw' h]
    · push Not at h; obtain ⟨j, hj⟩ := h
      rw [v1 y A hA j w hw hj, v1 y A' hA' j w hw' hj]

/-- comparison of bends at a piece of an old wall -/
theorem Rf.bcmp {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} {π : Finset W' → Finset W} (R : Rf v C v' C' π) (T : TFan F v C) {p1 : S → Finset W' → EV n} (P1 : PLf F v' C' p1) {y : S} {q : Finset W → EV n} (hq : ∀ A ∈ C, ∀ A' ∈ C, ∀ w ∈ A, w ∈ A' → q A ⬝ᵥ v y w = q A' ⬝ᵥ v y w)
    {B B' : Finset W'} (h : Wl (v' y) C' B B') (ne : π B ≠ π B') (cmp : ∀ w ∈ π B', w ∉ π B → Jp q (π B) (π B') (v y w) ≤ Jp (p1 y) B B' (v y w)) {z : EV n} (hz : InS (v' y) B' z) : Jp q (π B) (π B') z ≤ Jp (p1 y) B B' z :=
  R.cmp h.2.1 (A := π B) (fun w hw hw' => ⟨by rw [sub_dotProduct, hq _ (R B h.1).1 _ (R B' h.2.1).1 w hw' hw, sub_self], R.flat T P1 h ne hw' hw⟩) cmp hz

end

end PT4.Ca
