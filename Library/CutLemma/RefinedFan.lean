/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.ScaledCoordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The refined fan (Lemma 3.1, (M3), the type).
A generator of a new cell is the image of a constant algebraic generator, so its coordinates are in F and the zero patterns are constant. Two new cells are separated by the old separating form plus the sum of the forms xi_e on which the two sign patterns differ. On a marked cell all forms xi_e have the sign of lam, so it is not divided. Then use `tfan_of`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `Dat.fan`: the images of the constant chambers are the cells of a one-table fan that refines the old one, and each marked cell is still a cell.
-/

/-! # Cut lemma: refined fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {W : Type} [Fintype W] {τ : W → Cl} {A : Finset W} {Θ : (W → Bool) → Bool}

theorem Kh.zero (τ : W → Cl) (A : Finset W) (Θ : (W → Bool) → Bool) : Kh τ A Θ 0 := ⟨fun _ => le_rfl, fun _ q => absurd rfl q, fun e => by rw [dotProduct_zero, mul_zero]⟩

theorem Kh.add {r r' : W → ℝ} (h : Kh τ A Θ r) (h' : Kh τ A Θ r') : Kh τ A Θ (r + r') :=
  ⟨fun w => add_nonneg (h.1 w) (h'.1 w), fun w q => by by_contra k; exact q (by rw [Pi.add_apply, not_imp_comm.1 (h.2.1 w) k, not_imp_comm.1 (h'.2.1 w) k, add_zero]), fun e => by rw [dotProduct_add, mul_add]; exact add_nonneg (h.2.2 e) (h'.2.2 e)⟩

theorem Kh.smul {r : W → ℝ} {t : ℝ} (t0 : 0 ≤ t) (h : Kh τ A Θ r) : Kh τ A Θ (t • r) :=
  ⟨fun w => mul_nonneg t0 (h.1 w), fun w q => h.2.1 w (right_ne_zero_of_mul q), fun e => by rw [dotProduct_smul, smul_eq_mul]; have := mul_nonneg t0 (h.2.2 e); linarith⟩

end

section

variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {p : S → Finset W → EV n} {lam a : S → W → ℝ} {τ : W → Cl}

theorem dot_TT (q : EV n) (v : S → W → EV n) (τ : W → Cl) (a : S → W → ℝ) (y : S) (r : W → ℝ) : q ⬝ᵥ TT v τ a y r = ∑ w, r w * (kap τ a y w)⁻¹ * (q ⬝ᵥ v y w) := by
  unfold TT; rw [dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]

theorem Dat.TT_nn (D : Dat F v C c p lam a τ) {y : S} {A : Finset W} {q : EV n} (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w) {r : W → ℝ} (r0 : ∀ w, 0 ≤ r w) (rA : ∀ w, r w ≠ 0 → w ∈ A) : 0 ≤ q ⬝ᵥ TT v τ a y r := by
  rw [dot_TT]; refine Finset.sum_nonneg fun w _ => ?_
  by_cases k : r w = 0
  · rw [k, zero_mul, zero_mul]
  · exact mul_nonneg (mul_nonneg (r0 w) (inv_pos.2 (D.kp y w)).le) (hq w (rA w k))

theorem Dat.TT_z (D : Dat F v C c p lam a τ) {y : S} {A : Finset W} {q : EV n} (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w) {r : W → ℝ} (r0 : ∀ w, 0 ≤ r w) (rA : ∀ w, r w ≠ 0 → w ∈ A) : q ⬝ᵥ TT v τ a y r = 0 ↔ ∀ w, r w ≠ 0 → q ⬝ᵥ v y w = 0 := by
  rw [dot_TT, Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
    by_cases k : r w = 0
    · rw [k, zero_mul, zero_mul]
    · exact mul_nonneg (mul_nonneg (r0 w) (inv_pos.2 (D.kp y w)).le) (hq w (rA w k))]
  refine ⟨fun h w k => (mul_eq_zero.1 (h w (mem_univ w))).resolve_left (mul_ne_zero k (inv_pos.2 (D.kp y w)).ne'), fun h w _ => ?_⟩
  by_cases k : r w = 0
  · rw [k, zero_mul, zero_mul]
  · rw [h w k, mul_zero]

/-- THE REFINED FAN: the chambers of the fixed arrangement in the cells -/
theorem Dat.fan [Nonempty S] (D : Dat F v C c p lam a τ) {ξ : Finset W → S → (W → Bool) → EV n} (XF : ∀ A ∈ C, ∀ e, CV F fun y => ξ A y e) (X : ∀ A ∈ C, ∀ y e, ∀ w ∈ A, ξ A y e ⬝ᵥ v y w = co (τ w) (e w) * kap τ a y w) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (K : Type) (_ : Fintype K) (_ : Nonempty K) (x : S → N → EV n) (A : K → Finset W) (Θ : K → (W → Bool) → Bool) (s : K → Finset N) (ι : W → N),
      (∀ k, A k ∈ C) ∧ (∀ k, ∃ d, Wt τ (A k) (Θ k) d) ∧ TFan F x (univ.image s) ∧ (∀ k y z, InS (x y) (s k) z ↔ ∃ r, Kh τ (A k) (Θ k) r ∧ z = TT v τ a y r) ∧
      (∀ j, ∀ w ∈ c j, ∀ y, x y (ι w) = v y w) ∧ (∀ j, ∃ k, A k = c j) ∧ ∀ j k, A k = c j → s k = (c j).image ι := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  let K : Type := {q : {A // A ∈ C} × ((W → Bool) → Bool) // ∃ d, Wt τ q.1.1 q.2 d}
  choose R R1 R2 using fun q : {A // A ∈ C} × ((W → Bool) → Bool) => kh_gens τ q.1.1 q.2
  let P0 : Finset (W → ℝ) := insert 0 ((univ.biUnion R) ∪ (univ.filter fun w => ∃ j, w ∈ c j).image fun w => Pi.single w 1)
  have P1 : ∀ r ∈ P0, (∀ w, IsAlgebraic ℚ (r w)) ∧ ∃ A ∈ C, ∃ Θ, Kh τ A Θ r := fun r hr => by
    rcases Finset.mem_insert.1 hr with rfl | hr
    · obtain ⟨A, hA, -⟩ := D.T.cov y0 0
      exact ⟨fun w => isAlgebraic_zero, A, hA, fun _ => true, Kh.zero _ _ _⟩
    rcases Finset.mem_union.1 hr with h | h
    · obtain ⟨q, -, h⟩ := Finset.mem_biUnion.1 h
      exact ⟨(R1 q r h).2.1, q.1.1, q.1.2, q.2, (R1 q r h).2.2⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hw).2
      obtain ⟨Θ, h, -⟩ := kh_cov τ (c j) (c := Pi.single w 1) (fun w' => by by_cases q : w' = w <;> [(subst q; simp); simp [q]]) (fun w' q => by by_contra k; exact q (Pi.single_eq_of_ne (fun r => k (by rw [r]; exact hj)) _))
      exact ⟨fun w' => by by_cases q : w' = w <;> [(subst q; simpa using isAlgebraic_one (R := ℚ) (A := ℝ)); simpa [q] using isAlgebraic_zero (R := ℚ) (A := ℝ)], c j, D.K.1 j, Θ, h⟩
  -- one name for each ray
  let sd : Setoid {r // r ∈ P0} := ⟨fun r r' => ∀ y, ∃ t : ℝ, 0 < t ∧ TT v τ a y r'.1 = t • TT v τ a y r.1, fun r y => ⟨1, one_pos, (one_smul _ _).symm⟩, fun h y => by
      obtain ⟨t, t0, e⟩ := h y; exact ⟨t⁻¹, inv_pos.2 t0, by rw [e, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]⟩, fun h h' y => by
      obtain ⟨t, t0, e⟩ := h y; obtain ⟨t', t0', e'⟩ := h' y; exact ⟨t' * t, mul_pos t0' t0, by rw [e', e, smul_smul]⟩⟩
  let N : Type := Quotient sd
  let rp : N → W → ℝ := fun q => q.out.1
  have rP : ∀ q, rp q ∈ P0 := fun q => q.out.2
  let nm : ∀ r, r ∈ P0 → N := fun r h => Quotient.mk sd ⟨r, h⟩
  have rel : ∀ r (h : r ∈ P0) y, ∃ t : ℝ, 0 < t ∧ TT v τ a y (rp (nm r h)) = t • TT v τ a y r := fun r h y => (Quotient.exact (s := sd) (Quotient.out_eq (nm r h)).symm : sd.r ⟨r, h⟩ (nm r h).out) y
  have eqN : ∀ q q' : N, (∀ y, ∃ t : ℝ, 0 < t ∧ TT v τ a y (rp q') = t • TT v τ a y (rp q)) → q = q' := fun q q' h => by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']; exact Quotient.sound (s := sd) h
  have sP : ∀ w, (∃ j, w ∈ c j) → (Pi.single w 1 : W → ℝ) ∈ P0 := fun w h => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ w, h⟩)))
  let ι : W → N := fun w => if h : ∃ j, w ∈ c j then nm _ (sP w h) else nm 0 (Finset.mem_insert_self _ _)
  have ιe : ∀ w (h : ∃ j, w ∈ c j), ι w = nm _ (sP w h) := fun w h => dite_eq_left h
  let x : S → N → EV n := fun y q => if h : ∃ w, (∃ j, w ∈ c j) ∧ ι w = q then v y h.choose else TT v τ a y (rp q)
  have xT : ∀ y q, ∃ t : ℝ, 0 < t ∧ x y q = t • TT v τ a y (rp q) := fun y q => by
    by_cases h : ∃ w, (∃ j, w ∈ c j) ∧ ι w = q
    · have e : x y q = v y h.choose := dite_eq_left h
      obtain ⟨h1, h2⟩ := h.choose_spec
      obtain ⟨t, t0, ht⟩ := rel _ (sP _ h1) y
      rw [← ιe _ h1, h2, TT_single, smul_smul] at ht
      refine ⟨(t * (kap τ a y h.choose)⁻¹)⁻¹, inv_pos.2 (mul_pos t0 (inv_pos.2 (D.kp y _))), ?_⟩
      rw [e, ht, smul_smul, inv_mul_cancel₀ (mul_pos t0 (inv_pos.2 (D.kp y _))).ne', one_smul]
    · exact ⟨1, one_pos, by rw [one_smul]; exact dite_eq_right h⟩
  have xι : ∀ j, ∀ w ∈ c j, ∀ y, x y (ι w) = v y w := fun j w hw y => by
    have h : ∃ w', (∃ j, w' ∈ c j) ∧ ι w' = ι w := ⟨w, ⟨j, hw⟩, rfl⟩
    have e : x y (ι w) = v y h.choose := dite_eq_left h
    obtain ⟨h1, h2⟩ := h.choose_spec
    obtain ⟨j', hj'⟩ := h1
    obtain ⟨t, t0, ht⟩ := rel _ (sP _ ⟨j', hj'⟩) y
    obtain ⟨t', t0', ht'⟩ := rel _ (sP w ⟨j, hw⟩) y
    rw [← ιe _ ⟨j', hj'⟩, h2, TT_single, smul_smul] at ht
    rw [← ιe _ ⟨j, hw⟩, ht, TT_single, smul_smul] at ht'
    have p1 := mul_pos t0 (inv_pos.2 (D.kp y h.choose)); have p2 := mul_pos t0' (inv_pos.2 (D.kp y w))
    have : h.choose = w := D.T.inj y (D.K.1 j) (D.K.1 j') hw hj' (t := (t * (kap τ a y h.choose)⁻¹)⁻¹ * (t' * (kap τ a y w)⁻¹)) (mul_pos (inv_pos.2 p1) p2) (by
      rw [← smul_smul, ← ht', smul_smul, inv_mul_cancel₀ p1.ne', one_smul])
    rw [e, this]
  have xF : ∀ q, CV F fun y => x y q := fun q => by
    by_cases h : ∃ w, (∃ j, w ∈ c j) ∧ ι w = q
    · have e : (fun y => x y q) = fun y => v y h.choose := funext fun y => dite_eq_left h
      rw [e]; obtain ⟨⟨j, hj⟩, -⟩ := h.choose_spec; exact D.T.xF (D.K.1 j) hj
    · have e : (fun y => x y q) = fun y => TT v τ a y (rp q) := funext fun y => dite_eq_right h
      rw [e]
      obtain ⟨al, A, hA, Θ, k⟩ := P1 _ (rP q)
      refine CV.sum D.hF fun w => ?_
      by_cases r : rp q w = 0
      · simp only [r, zero_mul, zero_smul]; exact CV.zero D.hF
      · exact CV.smul D.hF (D.hF.mul _ (D.hF.con _ (al w)) _ (D.hF.inv _ (D.kF w) fun y => (D.kp y w).ne')) (D.T.xF hA (k.2.1 w r))
  -- positive forms
  have ps : ∀ y {A : Finset W}, A ∈ C → ∃ l : EV n, ∀ {Θ : (W → Bool) → Bool} {r : W → ℝ}, Kh τ A Θ r → r ≠ 0 → 0 < l ⬝ᵥ TT v τ a y r := fun y A hA => by
    obtain ⟨l, hl⟩ := D.T.pos y hA
    refine ⟨l, fun {Θ r} h r0 => lt_of_le_of_ne (D.TT_nn (fun w hw => (hl w hw).le) h.1 h.2.1) fun q => r0 (funext fun w => ?_)⟩
    by_contra k
    exact (hl w (h.2.1 w k)).ne' ((D.TT_z (fun w hw => (hl w hw).le) h.1 h.2.1).1 q.symm w k)
  let cc : K → Finset N := fun k => univ.filter fun q => rp q ≠ 0 ∧ Kh τ k.1.1.1 k.1.2 (rp q)
  have mc : ∀ {k q}, q ∈ cc k ↔ rp q ≠ 0 ∧ Kh τ k.1.1.1 k.1.2 (rp q) := fun {k q} => by simp [cc]
  have nmc : ∀ (k : K) r (h : r ∈ P0), r ≠ 0 → Kh τ k.1.1.1 k.1.2 r → nm r h ∈ cc k := fun k r h r0 kh => by
    obtain ⟨-, A', hA', Θ', k'⟩ := P1 _ (rP (nm r h))
    obtain ⟨t, t0, ht⟩ := rel r h y0
    refine mc.2 ⟨fun q => ?_, D.move X y0 k.1.1.2 hA' kh k' t0 ht⟩
    obtain ⟨l, hl⟩ := ps y0 k.1.1.2
    have := hl kh r0
    have e : t • TT v τ a y0 r = 0 := by rw [← ht, q]; simp [TT]
    rw [(smul_eq_zero.1 e).resolve_left t0.ne', dotProduct_zero] at this
    exact lt_irrefl _ this
  have cone : ∀ (k : K) y z, InS (x y) (cc k) z ↔ ∃ r, Kh τ k.1.1.1 k.1.2 r ∧ z = TT v τ a y r := fun k y z => by
    constructor
    · rintro ⟨b, b0, b1, rfl⟩
      refine Finset.sum_induction _ (fun z => ∃ r, Kh τ k.1.1.1 k.1.2 r ∧ z = TT v τ a y r) (fun z z' ⟨r, h, e⟩ ⟨r', h', e'⟩ => ⟨r + r', h.add h', by rw [TT_add, e, e']⟩) ⟨0, Kh.zero _ _ _, by simp [TT]⟩ fun q _ => ?_
      by_cases h : b q = 0
      · rw [h, zero_smul]; exact ⟨0, Kh.zero _ _ _, by simp [TT]⟩
      · obtain ⟨t, t0, ht⟩ := xT y q
        exact ⟨(b q * t) • rp q, (mc.1 (b1 q h)).2.smul (mul_nonneg (b0 q) t0.le), by rw [ht, TT_smul, smul_smul]⟩
    · rintro ⟨r, h, rfl⟩
      obtain ⟨b, b0, e⟩ := R2 k.1 r h
      rw [e, TT_sum]
      refine InS.sum _ fun r' hr' => InS.smul (b0 r') ?_
      obtain ⟨q0, -, q1⟩ := R1 k.1 r' hr'
      have hP : r' ∈ P0 := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k.1, mem_univ _, hr'⟩))
      have h1 := nmc k r' hP q0 q1
      obtain ⟨t, t0, ht⟩ := rel r' hP y
      obtain ⟨t', t0', ht'⟩ := xT y (nm r' hP)
      have : TT v τ a y r' = (t' * t)⁻¹ • x y (nm r' hP) := by rw [ht', ht, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_pos t0' t0).ne', one_smul]
      rw [this]; exact (InS.ray h1).smul (inv_pos.2 (mul_pos t0' t0)).le
  -- the forms of a cone
  choose Φ0 fΦ m0 Z0 H0 using fun A : {A // A ∈ C} => D.T.cell A.1 A.2
  let Φ : K → Type := fun k => Φ0 k.1.1 ⊕ {e : W → Bool // ∃ w ∈ k.1.1.1, co (τ w) (e w) ≠ 0}
  let m : ∀ k : K, S → Φ k → EV n := fun k y => Sum.elim (m0 k.1.1 y) fun e => sg (k.1.2 e.1) • ξ k.1.1.1 y e.1
  let Z : ∀ k : K, Φ k → N → Prop := fun k => Sum.elim (fun f q => ∀ w (h : w ∈ k.1.1.1), rp q w ≠ 0 → Z0 k.1.1 f ⟨w, h⟩) fun e q => yh τ e.1 ⬝ᵥ rp q = 0
  have m0n : ∀ (k : K) y f, ∀ w ∈ k.1.1.1, 0 ≤ m0 k.1.1 y f ⬝ᵥ v y w := fun k y f w hw => ((H0 k.1.1).pol y).nn f ⟨w, hw⟩
  have xd : ∀ (k : K) y e {r}, Kh τ k.1.1.1 k.1.2 r → ξ k.1.1.1 y e ⬝ᵥ TT v τ a y r = yh τ e ⬝ᵥ r := fun k y e r h => D.dotT (κ := yh τ e) (X _ k.1.1.2 y e) h.2.1
  have sne : ∀ t, sg t ≠ 0 := fun t => by cases t <;> simp [sg]
  -- the values at a vector of the chamber
  have mT : ∀ (k : K) y f {r}, Kh τ k.1.1.1 k.1.2 r → 0 ≤ m k y f ⬝ᵥ TT v τ a y r := fun k y f r h => by
    rcases f with f | e
    · exact D.TT_nn (m0n k y f) h.1 h.2.1
    · show 0 ≤ (sg (k.1.2 e.1) • ξ k.1.1.1 y e.1) ⬝ᵥ _
      rw [smul_dotProduct, xd k y e.1 h, smul_eq_mul]; exact h.2.2 e.1
  have mZ : ∀ (k : K) y f {q}, Kh τ k.1.1.1 k.1.2 (rp q) → (m k y f ⬝ᵥ TT v τ a y (rp q) = 0 ↔ Z k f q) := fun k y f q h => by
    rcases f with f | e
    · refine (D.TT_z (m0n k y f) h.1 h.2.1).trans ⟨fun g w hw r => ((H0 k.1.1).tab y f ⟨w, hw⟩).1 (g w r), fun g w r => ((H0 k.1.1).tab y f ⟨w, h.2.1 w r⟩).2 (g w (h.2.1 w r) r)⟩
    · show (sg (k.1.2 e.1) • ξ k.1.1.1 y e.1) ⬝ᵥ _ = 0 ↔ _
      rw [smul_dotProduct, xd k y e.1 h, smul_eq_mul, mul_eq_zero]; exact ⟨fun g => g.resolve_left (sne _), Or.inr⟩
  have mx : ∀ (k : K) y f q, ∃ t : ℝ, 0 < t ∧ m k y f ⬝ᵥ x y q = t * (m k y f ⬝ᵥ TT v τ a y (rp q)) := fun k y f q => by
    obtain ⟨t, t0, ht⟩ := xT y q; exact ⟨t, t0, by rw [ht, dotProduct_smul, smul_eq_mul]⟩
  -- all forms are positive at the inner point
  have mP : ∀ (k : K) y, ∃ r, Kh τ k.1.1.1 k.1.2 r ∧ ∀ f, 0 < m k y f ⬝ᵥ TT v τ a y r := fun k y => by
    obtain ⟨d, hd⟩ := k.2
    refine ⟨d, hd.kh, fun f => ?_⟩
    rcases f with f | e
    · refine lt_of_le_of_ne (mT k y (.inl f) hd.kh) fun q => ?_
      obtain ⟨w, hw⟩ := ((H0 k.1.1).pol y).nz f
      exact hw.ne' ((D.TT_z (m0n k y f) hd.1 hd.kh.2.1).1 q.symm w.1 ((hd.2.1 w.1).2 w.2))
    · show 0 < (sg (k.1.2 e.1) • ξ k.1.1.1 y e.1) ⬝ᵥ _
      rw [smul_dotProduct, xd k y e.1 hd.kh, smul_eq_mul]
      obtain ⟨w, hw, h⟩ := e.2
      exact (hd.2.2 e.1).resolve_left fun q => h (q w hw)
  have co' : ∀ y (k : K) z, (∀ f, 0 ≤ m k y f ⬝ᵥ z) → InS (x y) (cc k) z := fun y k z h => by
    obtain ⟨r, r0, r1, rfl⟩ := (D.inS y k.1.1.1 z).1 (InS.sub.2 (((H0 k.1.1).pol y).comp z fun f => h (.inl f)))
    refine (cone k y _).2 ⟨r, ⟨r0, r1, fun e => ?_⟩, rfl⟩
    have de := D.dotT (κ := yh τ e) (X _ k.1.1.2 y e) r1
    by_cases q : ∃ w ∈ k.1.1.1, co (τ w) (e w) ≠ 0
    · have := h (.inr ⟨e, q⟩)
      change 0 ≤ (sg (k.1.2 e) • ξ k.1.1.1 y e) ⬝ᵥ _ at this
      rwa [smul_dotProduct, de, smul_eq_mul] at this
    · push Not at q
      have : yh τ e ⬝ᵥ r = 0 := Finset.sum_eq_zero fun w _ => by
        by_cases k0 : r w = 0
        · rw [k0, mul_zero]
        · show co (τ w) (e w) * r w = 0; rw [q w (r1 w k0), zero_mul]
      rw [this, mul_zero]
  have opp : ∀ {t t' : Bool} {u : ℝ}, t ≠ t' → 0 ≤ sg t * u → 0 ≤ sg t' * u → u = 0 := fun {t t' u} h h1 h2 => by
    cases t <;> cases t' <;> simp [sg] at h h1 h2 <;> linarith
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := tfan_of (F := F) (x := x) cc (fun _ w _ => xF w) (m := m) (Z := Z) (fun k f => by
      rcases f with f | e
      · exact (H0 k.1.1).lr f
      · exact CV.smul D.hF (r := fun _ => sg (k.1.2 e.1)) (D.hF.con _ (co_alg .any _)) (XF _ k.1.1.2 e.1))
    (fun y k f q hq => by obtain ⟨t, t0, e⟩ := mx k y f q; rw [e]; exact mul_nonneg t0.le (mT k y f (mc.1 hq).2))
    (fun y k f q hq => by obtain ⟨t, t0, e⟩ := mx k y f q; rw [e, mul_eq_zero, ← mZ k y f (mc.1 hq).2]; exact ⟨fun g => g.resolve_left t0.ne', Or.inr⟩)
    (fun y k => by
      obtain ⟨l, hl⟩ := ps y k.1.1.2
      refine ⟨l, fun q hq => ?_⟩
      obtain ⟨t, t0, e⟩ := xT y q
      rw [e, dotProduct_smul, smul_eq_mul]; exact mul_pos t0 (hl (mc.1 hq).2 (mc.1 hq).1))
    (fun y k => by
      have sub : ∀ z, InS (x y) (cc k) z → z ∈ Submodule.span ℝ (Set.range fun w : {w // w ∈ cc k} => x y w.1) := fun z ⟨b, b0, b1, e⟩ => by
        rw [e]; refine Submodule.sum_mem _ fun q _ => ?_
        by_cases h : b q = 0
        · rw [h, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, b1 q h⟩, rfl⟩)
      obtain ⟨r, kr, hr⟩ := mP k y
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨t, t0, ht⟩ := fin_small (a := fun f => m k y f ⬝ᵥ TT v τ a y r) (b := fun f => -(m k y f ⬝ᵥ z)) hr
      have h1 := sub _ (co' y k (TT v τ a y r + t • z) fun f => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; have := ht f; linarith)
      have h2 := sub _ ((cone k y _).2 ⟨r, kr, rfl⟩)
      have h3 := Submodule.smul_mem _ t⁻¹ (Submodule.sub_mem _ h1 h2)
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at h3)
    (fun k f => by
      obtain ⟨r, kr, hr⟩ := mP k y0
      by_contra q; push Not at q
      obtain ⟨b, b0, b1, e⟩ := (cone k y0 _).2 ⟨r, kr, rfl⟩
      refine (hr f).ne' ?_
      rw [e, dotProduct_sum]; refine Finset.sum_eq_zero fun q' _ => ?_
      by_cases h : b q' = 0
      · rw [h, zero_smul, dotProduct_zero]
      · obtain ⟨t, t0, e⟩ := mx k y0 f q'
        rw [dotProduct_smul, e, (mZ k y0 f (mc.1 (b1 q' h)).2).2 (q q' (b1 q' h)), mul_zero, smul_zero])
    co'
    (fun y z => by
      obtain ⟨A, hA, h⟩ := D.T.cov y z
      obtain ⟨r, r0, r1, rfl⟩ := (D.inS y A z).1 h
      obtain ⟨Θ, h1, h2⟩ := kh_cov τ A r0 r1
      exact ⟨⟨(⟨A, hA⟩, Θ), h2⟩, (cone _ y _).2 ⟨r, h1, rfl⟩⟩)
    (fun y k k' => by
      obtain ⟨q, hq⟩ := D.T.fac y _ k.1.1.2 _ k'.1.1.2
      let E : Finset (W → Bool) := univ.filter fun e => k.1.2 e ≠ k'.1.2 e
      let q1 : EV n := q + ∑ e ∈ E, sg (k.1.2 e) • ξ k.1.1.1 y e
      have v1 : ∀ r, Kh τ k.1.1.1 k.1.2 r → q1 ⬝ᵥ TT v τ a y r = q ⬝ᵥ TT v τ a y r + ∑ e ∈ E, sg (k.1.2 e) * (yh τ e ⬝ᵥ r) := fun r h => by
        show (q + ∑ e ∈ E, _) ⬝ᵥ _ = _
        rw [add_dotProduct, sum_dotProduct]; congr 1; exact Finset.sum_congr rfl fun e _ => by rw [smul_dotProduct, xd k y e h, smul_eq_mul]
      refine ⟨q1, fun w hw => ?_, fun z h h' => ?_⟩
      · obtain ⟨w0, kw⟩ := mc.1 hw
        have n1 := D.TT_nn (fun w hw => (hq w hw).1) kw.1 kw.2.1 (y := y)
        have n2 : 0 ≤ ∑ e ∈ E, sg (k.1.2 e) * (yh τ e ⬝ᵥ rp w) := Finset.sum_nonneg fun e _ => kw.2.2 e
        obtain ⟨t, t0, ht⟩ := xT y w
        rw [ht, dotProduct_smul, smul_eq_mul, v1 _ kw]
        refine ⟨mul_nonneg t0.le (add_nonneg n1 n2), ?_⟩
        rw [mul_eq_zero, or_iff_right t0.ne', add_eq_zero_iff_of_nonneg n1 n2, D.TT_z (fun w hw => (hq w hw).1) kw.1 kw.2.1, Finset.sum_eq_zero_iff_of_nonneg fun e _ => kw.2.2 e, mc]
        constructor
        · rintro ⟨g1, g2⟩
          refine ⟨w0, kw.1, fun u hu => (hq u (kw.2.1 u hu)).2.1 (g1 u hu), fun e => ?_⟩
          by_cases r : k.1.2 e = k'.1.2 e
          · rw [← r]; exact kw.2.2 e
          · have := g2 e (Finset.mem_filter.2 ⟨mem_univ e, r⟩)
            rw [(mul_eq_zero.1 this).resolve_left (sne _), mul_zero]
        · rintro ⟨-, g⟩
          exact ⟨fun u hu => (hq u (kw.2.1 u hu)).2.2 (g.2.1 u hu), fun e he => by rw [opp (Finset.mem_filter.1 he).2 (kw.2.2 e) (g.2.2 e), mul_zero]⟩
      · obtain ⟨r, kr, e⟩ := (cone k y z).1 h
        obtain ⟨r', kr', e'⟩ := (cone k' y z).1 h'
        have i1 : InS (v y) k.1.1.1 z := (D.inS y _ z).2 ⟨r, kr.1, kr.2.1, e⟩
        have i2 : InS (v y) k'.1.1.1 z := (D.inS y _ z).2 ⟨r', kr'.1, kr'.2.1, e'⟩
        rw [e, v1 r kr, ← e]
        have z1 : q ⬝ᵥ z = 0 := by
          obtain ⟨b, -, b1, eb⟩ := D.T.ftf y _ k.1.1.2 _ k'.1.1.2 z i1 i2
          rw [eb, dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
          by_cases h : b w = 0
          · rw [h, zero_smul, dotProduct_zero]
          · rw [dotProduct_smul, (hq w (Finset.mem_inter.1 (b1 w h)).1).2.2 (Finset.mem_inter.1 (b1 w h)).2, smul_zero]
        rw [z1, zero_add]
        refine Finset.sum_eq_zero fun g hg => ?_
        have a1 := xd k y g kr
        have a2 := xd k' y g kr'
        rw [← e] at a1; rw [← e'] at a2
        have a3 := D.agree X y k.1.1.2 k'.1.1.2 i1 i2 g
        rw [opp (Finset.mem_filter.1 hg).2 (kr.2.2 g) (by rw [← a1, a3, a2]; exact kr'.2.2 g), mul_zero])
    (fun _ q _ q' _ h => eqN q q' fun y => by
      obtain ⟨t, t0, e⟩ := h y
      obtain ⟨t1, h1, e1⟩ := xT y q; obtain ⟨t2, h2, e2⟩ := xT y q'
      rw [e1, e2, smul_smul] at e
      exact ⟨t2⁻¹ * (t * t1), mul_pos (inv_pos.2 h2) (mul_pos t0 h1), by rw [← smul_smul, ← e, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]⟩)
  have hK : ∀ A ∈ C, ∃ k : K, k.1.1.1 = A := fun A hA => by
    obtain ⟨Θ, -, h⟩ := kh_cov τ A (c := 0) (fun _ => le_rfl) fun w q => absurd rfl q
    exact ⟨⟨(⟨A, hA⟩, Θ), h⟩, rfl⟩
  refine ⟨N, inferInstance, inferInstance, K, inferInstance, ?_, x, fun k => k.1.1.1, fun k => k.1.2, s, ι, fun k => k.1.1.2, fun k => k.2, s3, fun k y z => (s4 y k z).trans (cone k y z), xι, fun j => hK _ (D.K.1 j), fun j k hk => ?_⟩
  · obtain ⟨A, hA, -⟩ := D.T.cov y0 0; obtain ⟨k, -⟩ := hK A hA; exact ⟨k⟩
  -- a marked cell stays a cell
  have hk : k.1.1.1 = c j := hk
  have sn' : ∀ w ∈ c j, ∀ e, 0 ≤ sg (k.1.2 e) * co (τ w) (e w) := fun w hw e => by
    obtain ⟨d, d0, d1, d2⟩ := k.2
    by_cases z : co (τ w) (e w) = 0
    · rw [z, mul_zero]
    have d3 := (d2 e).resolve_left fun q => z (q w (hk ▸ hw))
    have dA : ∀ w', d w' ≠ 0 → w' ∈ c j := fun w' h => hk ▸ (d1 w').1 h
    rcases D.m j with g | g
    · have g1 : ∀ w' ∈ c j, 0 ≤ co (τ w') (e w') := fun w' h => by rcases g w' h with r | r <;> rw [r] <;> norm_num [co]
      have g2 : 0 ≤ yh τ e ⬝ᵥ d := Finset.sum_nonneg fun w' _ => by
        by_cases h : d w' = 0
        · rw [h, mul_zero]
        · exact mul_nonneg (g1 w' (dA w' h)) (d0 w')
      cases t : k.1.2 e
      · rw [t] at d3; simp [sg] at d3; linarith
      · simp only [sg, if_true, one_mul]; exact g1 w hw
    · have g1 : ∀ w' ∈ c j, co (τ w') (e w') ≤ 0 := fun w' h => by rcases g w' h with r | r <;> rw [r] <;> norm_num [co]
      have g2 : yh τ e ⬝ᵥ d ≤ 0 := Finset.sum_nonpos fun w' _ => by
        by_cases h : d w' = 0
        · rw [h, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (g1 w' (dA w' h)) (d0 w')
      cases t : k.1.2 e
      · simp only [sg]; norm_num; exact g1 w hw
      · rw [t] at d3; simp [sg] at d3; linarith
  have si : ∀ w ∈ c j, Kh τ k.1.1.1 k.1.2 (Pi.single w 1) := fun w hw => ⟨fun w' => by by_cases q : w' = w <;> [(subst q; simp); simp [q]], fun w' q => by by_contra r; exact q (Pi.single_eq_of_ne (fun g => r (by rw [g, hk]; exact hw)) _), fun e => by
    rw [dotProduct_single, mul_one]; exact sn' w hw e⟩
  have ic : ∀ w ∈ c j, ι w ∈ cc k := fun w hw => by
    rw [ιe w ⟨j, hw⟩]; exact nmc k _ _ (fun q => by have := congrFun q w; simp at this) (si w hw)
  -- the zeros of the name of a marked ray
  have zi : ∀ w (hw : w ∈ c j) f, Z k (.inl f) (ι w) ↔ Z0 k.1.1 f ⟨w, hk ▸ hw⟩ := fun w hw f => by
    obtain ⟨t, t0, e⟩ := mx k y0 (.inl f) (ι w)
    rw [← mZ k y0 (.inl f) (mc.1 (ic w hw)).2, ← (H0 k.1.1).tab y0 f, ← xι j w hw y0]
    show m k y0 (.inl f) ⬝ᵥ _ = 0 ↔ m k y0 (.inl f) ⬝ᵥ _ = 0
    rw [e, mul_eq_zero, or_iff_right t0.ne']
  have ze : ∀ w (hw : w ∈ c j) e, Z k (.inr e) (ι w) ↔ co (τ w) (e.1 w) = 0 := fun w hw e => by
    obtain ⟨t, t0, e'⟩ := mx k y0 (.inr e) (ι w)
    have h1 : m k y0 (.inr e) ⬝ᵥ v y0 w = sg (k.1.2 e.1) * (co (τ w) (e.1 w) * kap τ a y0 w) := by
      show (sg (k.1.2 e.1) • ξ k.1.1.1 y0 e.1) ⬝ᵥ _ = _
      rw [smul_dotProduct, X _ k.1.1.2 y0 e.1 w (hk ▸ hw), smul_eq_mul]
    rw [xι j w hw y0, h1] at e'
    rw [← mZ k y0 (.inr e) (mc.1 (ic w hw)).2]
    constructor
    · intro q; rw [q, mul_zero] at e'
      exact (mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_left (sne _))).resolve_right (D.kp y0 w).ne'
    · intro q; rw [q, zero_mul, mul_zero] at e'
      exact (mul_eq_zero.1 e'.symm).resolve_left t0.ne'
  have is : ∀ w ∈ c j, ι w ∈ s k := fun w hw => (s2 k _ (ic w hw)).2 fun q hq h => (eqN (ι w) q fun y => by
    obtain ⟨t, ht⟩ := ((H0 k.1.1).pol y).kv ⟨w, hk ▸ hw⟩ (TT v τ a y (rp q)) fun f g => (mZ k y (.inl f) (mc.1 hq).2).2 (h (.inl f) ((zi w hw f).2 (((H0 k.1.1).tab y f _).1 g)))
    obtain ⟨l, hl⟩ := D.T.pos y k.1.1.2
    have p1 : 0 < l ⬝ᵥ TT v τ a y (rp q) := by
      have kq := (mc.1 hq).2
      refine lt_of_le_of_ne (D.TT_nn (fun w hw => (hl w hw).le) kq.1 kq.2.1) fun g => (mc.1 hq).1 (funext fun w' => ?_)
      by_contra r
      exact (hl w' (kq.2.1 w' r)).ne' ((D.TT_z (fun w hw => (hl w hw).le) kq.1 kq.2.1).1 g.symm w' r)
    have ht : TT v τ a y (rp q) = t • v y w := ht
    have t0 : 0 < t := by
      rw [ht, dotProduct_smul, smul_eq_mul] at p1; exact pos_of_mul_pos_left p1 (hl w (hk ▸ hw)).le
    obtain ⟨t', t0', e⟩ := xT y (ι w)
    rw [xι j w hw y] at e
    exact ⟨t * t', mul_pos t0 t0', by rw [ht, e, smul_smul]⟩).symm
  refine Finset.Subset.antisymm (fun q hq => ?_) fun q hq => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq; exact is w hw
  have hc := s1 k hq
  obtain ⟨q0, kq⟩ := mc.1 hc
  obtain ⟨w, hw⟩ : ∃ w, rp q w ≠ 0 := by by_contra r; push Not at r; exact q0 (funext r)
  have wj : w ∈ c j := hk ▸ kq.2.1 w hw
  refine Finset.mem_image.2 ⟨w, wj, (s2 k q hc).1 hq (ι w) (ic w wj) fun f hf => ?_⟩
  rcases f with f | e
  · exact (zi w wj f).2 (hf w _ hw)
  · refine (ze w wj e).2 ?_
    have hf : yh τ e.1 ⬝ᵥ rp q = 0 := hf
    have h1 : ∑ w', sg (k.1.2 e.1) * co (τ w') (e.1 w') * rp q w' = 0 := by
      have : ∀ w', sg (k.1.2 e.1) * co (τ w') (e.1 w') * rp q w' = sg (k.1.2 e.1) * (yh τ e.1 w' * rp q w') := fun w' => by unfold yh; ring
      simp only [this, ← Finset.mul_sum]; rw [show ∑ w', yh τ e.1 w' * rp q w' = yh τ e.1 ⬝ᵥ rp q from rfl, hf, mul_zero]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => by
      by_cases h : rp q w' = 0
      · rw [h, mul_zero]
      · exact mul_nonneg (sn' w' (hk ▸ kq.2.1 w' h) e.1) (kq.1 w')).1 h1 w (mem_univ w)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hw)).resolve_left (sne _)

end

end PT4.Ca
