/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.MeanOnTheFan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma 3.1 on the whole fan.
Put together `Dat.fan`, `mabs`, `b3`, `b4`, `b5`. The forms of two cells agree at a common ray, because both have the value E abs(X). At a ray of a marked cell all X_e are +- a_w, so M = a_w = abs(lam_w). An empty base S needs no work.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `absFan`: LEMMA 3.1 ON THE WHOLE FAN
-/

/-! # Cut lemma: mean lemma

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

theorem TFan.sub_eq {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)} (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (h : A ⊆ A') : A = A' := by
  by_contra ne
  obtain ⟨q, -, hq, w, hw, p⟩ := T.fac' y hA hA' ne
  exact p.ne' ((hq w hw).2.2 (h hw))

/-- LEMMA 3.1 ON THE WHOLE FAN -/
theorem absFan : AbsFan := by
  classical
  intro S F hF n W _ _ J _ v C c p lam a τ T K Q P V k m lF aF pat
  rcases isEmpty_or_nonempty S with E | E
  · refine ⟨W, inferInstance, inferInstance, v, C, id, id, p, T, fun A' hA => ⟨hA, fun y => isEmptyElim y⟩, ⟨fun j y => isEmptyElim y, ⟨fun j => by show image id (c j) ∈ C; rw [Finset.image_id]; exact K.1 j, fun i j h => by show Disjoint (image id (c i)) (image id (c j)); rw [Finset.image_id, Finset.image_id]; exact K.2 i j h⟩, fun j => by rw [Finset.image_id]; rfl⟩, P, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun y => isEmptyElim y
  have D : Dat F v C c p lam a τ := ⟨hF, T, K, Q, P, V, k, m, lF, aF, pat⟩
  obtain ⟨ξ, XF, X⟩ := D.xi
  obtain ⟨N, _, _, K0, _, _, x, A, Θ, s, ι, a1, a2, a3, a4, a5, a6, a7⟩ := D.fan XF X
  obtain ⟨y0⟩ := id E
  let C' := (univ : Finset K0).image s
  let kk : Finset N → K0 := fun B => if h : ∃ k, s k = B then h.choose else Classical.arbitrary K0
  have hk : ∀ B ∈ C', s (kk B) = B := fun B hB => by
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 hB
    have h : ∃ k, s k = B := ⟨k, h⟩
    show s (if h : ∃ k, s k = B then h.choose else Classical.arbitrary K0) = B
    rw [dite_eq_left h]; exact h.choose_spec
  let π : Finset N → Finset W := fun B => A (kk B)
  let mM : S → Finset N → EV n := fun y B => mK lam a ξ (A (kk B)) (Θ (kk B)) y
  have cone : ∀ B ∈ C', ∀ y z, InS (x y) B z → ∃ r, Kh τ (π B) (Θ (kk B)) r ∧ z = TT v τ a y r := fun B hB y z h => (a4 (kk B) y z).1 (by rw [hk B hB]; exact h)
  have up : ∀ B ∈ C', ∀ y z, InS (x y) B z → InS (v y) (π B) z := fun B hB y z h => by
    obtain ⟨r, hr, e⟩ := cone B hB y z h; exact (D.inS y _ z).2 ⟨r, hr.1, hr.2.1, e⟩
  have im : ∀ j, (c j).image ι ∈ C' := fun j => by
    obtain ⟨k, h⟩ := a6 j; rw [← a7 j k h]; exact Finset.mem_image_of_mem _ (mem_univ _)
  have pj : ∀ j, π ((c j).image ι) = c j := fun j => by
    refine (T.sub_eq y0 (K.1 j) (a1 _) fun w hw => ?_).symm
    refine T.mem_of y0 (K.1 j) (a1 _) hw ?_
    rw [← a5 j w hw y0]; exact up _ (im j) y0 _ (InS.ray (Finset.mem_image_of_mem _ hw))
  -- the value of M on a cell
  have val : ∀ B ∈ C', ∀ y z, InS (x y) B z → mM y B ⬝ᵥ z = Ex (lam y) (a y) fun e => |ξ (π B) y e ⬝ᵥ z| := fun B hB y z h => by
    obtain ⟨r, hr, rfl⟩ := cone B hB y z h; exact D.mabs X y (a1 _) hr
  have m1 : ∀ y, ∀ B ∈ C', ∀ z (b : W → ℝ), InS (x y) B z → (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ π B) → z = ∑ w, b w • v y w → mM y B ⬝ᵥ z = M (lam y) (a y) 0 b := fun y B hB z b h b0 bA e => by
    rw [val B hB y z h, M]; exact ex_ok X D y fun e' he => by rw [e, D.xb X y (a1 _) he bA]
  refine ⟨N, inferInstance, inferInstance, x, C', π, ι, mM, a3, fun B hB => ⟨a1 _, fun y q hq => up B hB y _ (InS.ray hq)⟩, ⟨fun j y w hw => a5 j w hw y, ⟨im, fun i j ne => ?_⟩, pj⟩, ⟨fun B hB => ?_, fun y B hB B' hB' q h h' => ?_⟩, m1, fun y j w hw => ?_, fun y B B' hW e q hq hq' => ?_, fun y B B' hW ne => ?_, fun y B hB b b0 bA h => ?_⟩
  · refine Finset.disjoint_left.2 fun q h h' => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨w', hw', e⟩ := Finset.mem_image.1 h'
    have := T.inj y0 (K.1 i) (K.1 j) hw hw' one_pos (by rw [one_smul, ← a5 i w hw y0, ← a5 j w' hw' y0, e])
    exact Finset.disjoint_left.1 (K.2 i j ne) hw (this ▸ hw')
  · exact CV.sum hF fun e => CV.smul hF (hF.mul _ (D.prF e) _ (hF.con _ (co_alg .any _))) (XF _ (a1 _) e)
  · rw [val B hB y _ (InS.ray h), val B' hB' y _ (InS.ray h')]
    congr 1; funext e
    rw [D.agree X y (a1 _) (a1 _) (up B hB y _ (InS.ray h)) (up B' hB' y _ (InS.ray h')) e]
  · have ad := (pat y).adm
    have h1 : InS (x y) ((c j).image ι) (v y w) := by rw [← a5 j w hw y]; exact InS.ray (Finset.mem_image_of_mem _ hw)
    rw [m1 y _ (im j) _ (Pi.single w 1) h1 (fun w' => by by_cases q : w' = w <;> [(subst q; simp); simp [q]]) (fun w' q => by
      rw [pj j]; by_contra r; exact q (Pi.single_eq_of_ne (fun g => r (by rw [g]; exact hw)) _)) (by
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_smul]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, one_smul])]
    have h2 : ∀ e, |PT4.Ca.X (a y) e 0 (Pi.single w 1)| = a y w := fun e => by
      unfold PT4.Ca.X
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, mul_zero]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, mul_one, zero_add, abs_mul, abs_of_nonneg (ad.nn w)]
      cases e w <;> simp [sg]
    simp only [M, h2, ex_const]
    have := pat y w
    rcases m j with g | g <;> rcases g w hw with r | r <;> rw [r] at this <;> dsimp only at this
    · rw [this.1, this.2, abs_zero]
    · rw [this.2, abs_of_pos this.1]
    · rw [this.1, this.2, abs_zero]
    · rw [this.2, abs_of_neg this.1]
  · obtain ⟨hB, hB', -, -⟩ := hW
    obtain ⟨r, hr, hz⟩ := cone B' hB' y _ (InS.ray hq)
    obtain ⟨d, hd⟩ := a2 (kk B)
    have e' : A (kk B') = A (kk B) := e.symm
    have no : ¬ Kh τ (A (kk B)) (Θ (kk B)) r := fun h => hq' (a3.mem_of y hB' hB hq (by
      have := (a4 (kk B) y (x y q)).2 ⟨r, h, hz⟩
      rwa [hk B hB] at this))
    change Kh τ (A (kk B')) _ r at hr
    rw [e'] at hr
    show 0 < (mK lam a ξ (A (kk B')) (Θ (kk B')) y - mK lam a ξ (A (kk B)) (Θ (kk B)) y) ⬝ᵥ x y q
    rw [e', hz]; exact D.b3 X y (a1 _) hd hr no
  · obtain ⟨hB, hB', -, rk⟩ := hW
    obtain ⟨d, hd⟩ := a2 (kk B); obtain ⟨d', hd'⟩ := a2 (kk B')
    have rk : finrank ℝ (Submodule.span ℝ (x y '' {i | i ∈ B ∩ B'})) + 1 = n := by
      rw [show {i | i ∈ B ∩ B'} = {w | w ∈ B ∧ w ∈ B'} from Set.ext fun i => Finset.mem_inter]; exact rk
    exact D.b4 X y (a1 (kk B)) (a1 (kk B')) ne hd hd' (B ∩ B') (x y) rk (fun i hi => cone B hB y _ (InS.ray (Finset.mem_inter.1 hi).1)) fun i hi => cone B' hB' y _ (InS.ray (Finset.mem_inter.1 hi).2)
  · obtain ⟨r, hr, e⟩ := cone B hB y _ h
    exact D.b5 X y (a1 _) bA hr e

end PT4.Ca
