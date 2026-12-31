/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Weights

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma 3.2 from Lemma 2.2.
Five steps: choose delta; choose a; h = (f + l + M)/2; g_M = g + kappa (M - N) with a small kappa; use Lemma 2.2 for the refined fan and g_M. (a) comes from abs(lam) <= M <= abs(lam) + e abs(x), (b) from (M4), and 1/2 from (1 - 1/3)(3/4).
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `cut_of`: LEMMA 3.2 FROM LEMMA 2.2
-/

/-! # Cut lemma: cut from subdivision

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

theorem absle {u v : ℝ} (h : |u| ≤ v) : -v ≤ u ∧ u ≤ v := abs_le.1 h

theorem sq1 (x : ℝ) : |x| ≤ 1 + x * x := by rw [← abs_mul_abs_self]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]

theorem max_abs (u v : ℝ) : max u v = (u + v + |v - u|) / 2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring

/-- LEMMA 3.2 FROM LEMMA 2.2 -/
theorem cut_of (DER : Derived) : CutLemma := by
  classical
  intro S F hF n W _ _ J _ v C c f l g lam τ e T K Q Pf Pl Pg G V kl m eF e0
  rcases isEmpty_or_nonempty S with E | E
  · refine ⟨W, inferInstance, inferInstance, v, C, id, id, g, f, T, fun A' hA => ⟨hA, fun y => isEmptyElim y⟩, ⟨fun j y => isEmptyElim y, ⟨fun j => by show image id (c j) ∈ C; rw [Finset.image_id]; exact K.1 j, fun i j h => by show Disjoint (image id (c i)) (image id (c j)); rw [Finset.image_id, Finset.image_id]; exact K.2 i j h⟩, fun j => by rw [Finset.image_id]; rfl⟩, ?_, Pg, G, Pf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.image_id]; exact Q
    all_goals exact fun y => isEmptyElim y
  let p : S → Finset W → EV n := fun y A => l y A - f y A
  have P : PLf F v C p := Pl.sub hF Pf
  have lF : ∀ A ∈ C, ∀ w ∈ A, (fun y => lam y w) ∈ F := fun A hA w hw => by
    have : (fun y => lam y w) = fun y => p y A ⬝ᵥ v y w := funext fun y => (V y A hA w hw).symm
    rw [this]; exact (P.cv A hA).dot hF (T.xF hA hw)
  obtain ⟨d, d1, d2⟩ := duals hF T Q
  obtain ⟨N, PN, N1, N0⟩ := exN hF T Q P V kl m lF
  have dF : ∀ {u w : S → EV n}, CV F u → CV F w → (fun y => u y ⬝ᵥ w y) ∈ F := fun h h' => h.dot hF h'
  have pos1 : ∀ x : EV n, 0 ≤ 1 + x ⬝ᵥ x := fun x => add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have cF : ∀ r : ℚ, (fun _ : S => (r : ℝ)) ∈ F := fun r => hF.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  -- the index set of the walls
  let Iw := Finset W × Finset W × W
  let Pw : Iw → Prop := fun i => (∀ y, Wl (v y) C i.1 i.2.1) ∧ i.2.2 ∈ i.2.1 ∧ i.2.2 ∉ i.1
  have JF : ∀ {q : S → Finset W → EV n}, PLf F v C q → ∀ i, Pw i → (fun y => Jp (q y) i.1 i.2.1 (v y i.2.2)) ∈ F := fun {q} Pq i hi => by
    obtain ⟨y0⟩ := id E
    exact dF (CV.sub hF (Pq.cv _ (hi.1 y0).2.1) (Pq.cv _ (hi.1 y0).1)) (T.xF (hi.1 y0).2.1 hi.2.1)
  have G0 : ∀ i, Pw i → ∀ y, 0 < Jp (g y) i.1 i.2.1 (v y i.2.2) := fun i hi y => G y _ _ (hi.1 y) _ hi.2.1 hi.2.2
  -- step 1: delta
  let b1 : Finset W → S → ℝ := fun A y => ∑ w, (1 + d A w y ⬝ᵥ d A w y)
  let b2 : Iw → S → ℝ := fun i y => ∑ u, (1 + (d i.1 u y ⬝ᵥ v y i.2.2) * (d i.1 u y ⬝ᵥ v y i.2.2))
  obtain ⟨δ1, h1F, h10, h1⟩ := small_F' hF (fun A : Finset W => A ∈ C) (a := fun _ => e) (b := b1) (fun _ _ => eF) (fun A _ => cls_sum hF univ _ fun w _ => hF.add _ (cls_one hF) _ (dF (d1 A w) (d1 A w))) fun _ _ => e0
  obtain ⟨δ2, h2F, h20, h2⟩ := small_F' hF Pw (a := fun i y => e y * Jp (g y) i.1 i.2.1 (v y i.2.2)) (b := b2) (fun i hi => hF.mul _ eF _ (JF Pg i hi)) (fun i hi => by
    obtain ⟨y0⟩ := id E
    have := fun u => dF (d1 i.1 u) (T.xF (hi.1 y0).2.1 hi.2.1)
    exact cls_sum hF univ _ fun u _ => hF.add _ (cls_one hF) _ (hF.mul _ (this u) _ (this u))) fun i hi y => mul_pos (e0 y) (G0 i hi y)
  obtain ⟨δ, δF, δ0, hδ⟩ := small_2 hF h1F h2F h10 h20
  -- step 2, 3: a, M and its fan
  have D := dat_of hF T K Q P V kl m δF δ0
  let L := lz C lam
  let a := az C lam τ δ
  let σ := tz C τ
  obtain ⟨W1, _, _, v1, C1, π1, ι1, mM, T1, R1, K1, PM, M1, M2, M3, M4, M5⟩ := absFan S F hF n W J v C c p L a σ D.T D.K D.Q D.P D.V D.k D.m D.lF D.aF D.pat
  have anyU : ∀ {w}, σ w = .any → ∀ j, w ∉ c j := fun h j => D.um h j
  -- the bounds for M
  have Mb : ∀ y, ∀ B ∈ C1, ∀ x, InS (v1 y) B x → |p y (π1 B) ⬝ᵥ x| ≤ mM y B ⬝ᵥ x ∧ mM y B ⬝ᵥ x ≤ |p y (π1 B) ⬝ᵥ x| + e y * len x := fun y B hB x hx => by
    obtain ⟨b, b0, bA, ex⟩ := R1.up hB hx
    have hA := (R1 B hB).1
    have e1 : p y (π1 B) ⬝ᵥ x = 0 + ∑ w, L y w * b w := by
      rw [ex, dotProduct_sum, zero_add]; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases k : b w = 0
      · rw [k, zero_smul, dotProduct_zero, mul_zero]
      · rw [dotProduct_smul, smul_eq_mul, mul_comm]; congr 1; exact D.V y _ hA w (bA w k)
    rw [M1 y B hB x b hx b0 bA ex, e1]
    refine ⟨M_ge (D.pat y).adm 0 b, (M_le (D.pat y).adm 0 b0).trans (add_le_add_right ?_ _)⟩
    have t1 : ∑ w, b w * Real.sqrt (a y w ^ 2 - L y w ^ 2) ≤ ∑ w, δ y * ((1 + d (π1 B) w y ⬝ᵥ d (π1 B) w y) * len x) := Finset.sum_le_sum fun w _ => by
      have r0 : 0 ≤ δ y * ((1 + d (π1 B) w y ⬝ᵥ d (π1 B) w y) * len x) := mul_nonneg (δ0 y).le (mul_nonneg (pos1 _) (len_nn _))
      by_cases q : σ w = .any
      · rw [az_any δ0 y q]
        by_cases k : b w = 0
        · rw [k, zero_mul]; exact r0
        · have := dual_co (d2 _ hA w (bA w k) (anyU q) y) bA
          rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (δ0 y).le
          rw [← this, ← ex]; exact (le_abs_self _).trans (dot_len _ _)
      · rw [az_sure y q, mul_zero]; exact r0
    refine t1.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (len_nn _)
    have := h1 (π1 B) hA y
    exact (mul_le_mul (hδ y).1 (le_abs_self _) (Finset.sum_nonneg fun w _ => pos1 _) (h10 y).le).trans this
  -- the bend of M at an old ray off the wall
  have Mw : ∀ y B B', Wl (v1 y) C1 B B' → π1 B ≠ π1 B' → ∃ t : ℝ, |t| ≤ 1 ∧ ∀ w ∈ π1 B', w ∉ π1 B → t * Jp (p y) (π1 B) (π1 B') (v y w) - e y * Jp (g y) (π1 B) (π1 B') (v y w) ≤ Jp (mM y) B B' (v y w) := fun y B B' h ne => by
    obtain ⟨t, t1, ht⟩ := M4 y B B' h ne
    refine ⟨t, t1, fun w hw hw' => ?_⟩
    have hA := (R1 B h.1).1
    obtain ⟨E, EA, eE⟩ := T.rep y hA (v y w)
    refine le_trans (sub_le_sub_left ?_ _) (ht w hw hw' E EA eE)
    have hi : Pw (π1 B, π1 B', w) := ⟨fun y' => (R1.wall T h ne).1.all T y', hw, hw'⟩
    have t1 : ∑ u, |E u| * Real.sqrt (a y u ^ 2 - L y u ^ 2) ≤ ∑ u, δ y * (1 + (d (π1 B) u y ⬝ᵥ v y w) * (d (π1 B) u y ⬝ᵥ v y w)) := Finset.sum_le_sum fun u _ => by
      have r1 : 0 ≤ 1 + (d (π1 B) u y ⬝ᵥ v y w) * (d (π1 B) u y ⬝ᵥ v y w) := add_nonneg zero_le_one (mul_self_nonneg _)
      by_cases q : σ u = .any
      · rw [az_any δ0 y q, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (δ0 y).le
        by_cases k : E u = 0
        · rw [k, abs_zero]; exact r1
        · have := dual_co (d2 _ hA u (EA u k) (anyU q) y) EA
          rw [← eE] at this; rw [this]; exact sq1 _
      · rw [az_sure y q, mul_zero]; exact mul_nonneg (δ0 y).le r1
    refine t1.trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul (hδ y).2 (le_abs_self _) (Finset.sum_nonneg fun u _ => add_nonneg zero_le_one (mul_self_nonneg _)) (h20 y).le).trans (h2 _ hi y)
  -- step 4: kappa
  obtain ⟨κ1, k1F, k10, k1⟩ := small_F' hF Pw (a := fun i y => (1 / 4 : ℚ) * Jp (g y) i.1 i.2.1 (v y i.2.2)) (b := fun i y => ((1 + Jp (p y) i.1 i.2.1 (v y i.2.2) * Jp (p y) i.1 i.2.1 (v y i.2.2)) + e y * Jp (g y) i.1 i.2.1 (v y i.2.2)) + (1 + Jp (N y) i.1 i.2.1 (v y i.2.2) * Jp (N y) i.1 i.2.1 (v y i.2.2)))
    (fun i hi => hF.mul _ (cF _) _ (JF Pg i hi)) (fun i hi => hF.add _ (hF.add _ (hF.add _ (cls_one hF) _ (hF.mul _ (JF P i hi) _ (JF P i hi))) _ (hF.mul _ eF _ (JF Pg i hi))) _ (hF.add _ (cls_one hF) _ (hF.mul _ (JF PN i hi) _ (JF PN i hi)))) fun i hi y => mul_pos (by norm_num) (G0 i hi y)
  obtain ⟨κ2, k2F, k20, k2⟩ := small_F' hF (fun A : Finset W => A ∈ C) (a := fun _ y => (1 / 2 : ℚ) * e y) (b := fun A y => ((1 + p y A ⬝ᵥ p y A) + e y) + (1 + N y A ⬝ᵥ N y A)) (fun _ _ => hF.mul _ (cF _) _ eF)
    (fun A hA => hF.add _ (hF.add _ (hF.add _ (cls_one hF) _ (dF (P.cv A hA) (P.cv A hA))) _ eF) _ (hF.add _ (cls_one hF) _ (dF (PN.cv A hA) (PN.cv A hA)))) fun _ _ y => mul_pos (by norm_num) (e0 y)
  obtain ⟨κ, κF, κ0, hκ⟩ := small_2 hF k1F k2F k10 k20
  let gM : S → Finset W1 → EV n := fun y B => g y (π1 B) + κ y • (mM y B - N y (π1 B))
  have PgM : PLf F v1 C1 gM := (R1.res T Pg).add hF ((PM.sub hF (R1.res T PN)).smul hF κF)
  have JgM : ∀ y B B' x, Jp (gM y) B B' x = Jp (g y) (π1 B) (π1 B') x + κ y * (Jp (mM y) B B' x - Jp (N y) (π1 B) (π1 B') x) := fun y B B' x => by
    simp only [Jp_eq, gM, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]; ring
  -- the bend of g_M at the pieces of old walls
  have B34 : ∀ y B B', Wl (v1 y) C1 B B' → π1 B ≠ π1 B' → ∀ x, InS (v1 y) B' x → 3 / 4 * Jp (g y) (π1 B) (π1 B') x ≤ Jp (gM y) B B' x := fun y B B' h ne x hx => by
    have := R1.bcmp T PgM (y := y) (q := fun A => (3 / 4 : ℝ) • g y A) (fun A hA A' hA' w hw hw' => by rw [smul_dotProduct, smul_dotProduct, Pg.ag y A hA A' hA' w hw hw']) h ne (fun w hw hw' => ?_) hx
    · refine le_trans (le_of_eq ?_) this; simp only [Jp_eq, smul_dotProduct, smul_eq_mul]; ring
    · have hi : Pw (π1 B, π1 B', w) := ⟨fun y' => (R1.wall T h ne).1.all T y', hw, hw'⟩
      obtain ⟨t, t1, ht⟩ := Mw y B B' h ne
      have u1 := ht w hw hw'
      have u2 := k1 _ hi y
      have g0 := G0 _ hi y
      dsimp only at u2 g0
      have u3 : Jp (fun A => (3 / 4 : ℝ) • g y A) (π1 B) (π1 B') (v y w) = 3 / 4 * Jp (g y) (π1 B) (π1 B') (v y w) := by simp only [Jp_eq, smul_dotProduct, smul_eq_mul]; ring
      rw [u3, JgM]
      generalize Jp (g y) (π1 B) (π1 B') (v y w) = jg at *
      generalize Jp (p y) (π1 B) (π1 B') (v y w) = jp at *
      generalize Jp (N y) (π1 B) (π1 B') (v y w) = jn at *
      generalize Jp (mM y) B B' (v y w) = jm at *
      have s1 : |t * jp| ≤ 1 + jp * jp := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (sq1 _)
      have s2 := sq1 jn
      have eg := mul_pos (e0 y) g0
      have s3 : -((1 + jp * jp + e y * jg) + (1 + jn * jn)) ≤ jm - jn := by linarith [(absle s1).1, (absle s2).2]
      have s4 : 0 ≤ (1 + jp * jp + e y * jg) + (1 + jn * jn) := by nlinarith [mul_self_nonneg jp, mul_self_nonneg jn]
      rw [abs_of_nonneg s4] at u2
      have s5 := mul_le_mul_of_nonneg_right (hκ y).1 s4
      have s6 := mul_le_mul_of_nonneg_left s3 (κ0 y).le
      push_cast at u2
      linarith
  have GM : SC v1 C1 gM := fun y B B' h w hw hw' => by
    by_cases ne : π1 B = π1 B'
    · rw [JgM, ne]
      have : ∀ q : S → Finset W → EV n, Jp (q y) (π1 B') (π1 B') (v1 y w) = 0 := fun q => by rw [Jp_eq, sub_self]
      rw [this, this, sub_zero, zero_add]; exact mul_pos (κ0 y) (M3 y B B' h ne w hw hw')
    · exact lt_of_lt_of_le (mul_pos (by norm_num) (R1.pos T T1 Pg G h ne hw hw')) (B34 y B B' h ne _ (InS.ray hw))
  have gMd : ∀ y, ∀ B ∈ C1, ∀ x, InS (v1 y) B x → |gM y B ⬝ᵥ x - g y (π1 B) ⬝ᵥ x| ≤ e y / 2 * len x := fun y B hB x hx => by
    have e1 : gM y B ⬝ᵥ x - g y (π1 B) ⬝ᵥ x = κ y * (mM y B ⬝ᵥ x - N y (π1 B) ⬝ᵥ x) := by simp only [gM, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]; ring
    obtain ⟨m1, m2⟩ := Mb y B hB x hx
    have u1 := dot_len (p y (π1 B)) x
    have u2 := dot_len (N y (π1 B)) x
    have u3 := k2 _ (R1 B hB).1 y
    have s4 : 0 ≤ ((1 + p y (π1 B) ⬝ᵥ p y (π1 B)) + e y) + (1 + N y (π1 B) ⬝ᵥ N y (π1 B)) := by linarith [pos1 (p y (π1 B)), pos1 (N y (π1 B)), e0 y]
    rw [abs_of_nonneg s4] at u3
    rw [e1, abs_mul, abs_of_pos (κ0 y)]
    have s1 : |mM y B ⬝ᵥ x - N y (π1 B) ⬝ᵥ x| ≤ (((1 + p y (π1 B) ⬝ᵥ p y (π1 B)) + e y) + (1 + N y (π1 B) ⬝ᵥ N y (π1 B))) * len x := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg ((abs_nonneg _).trans m1)]; linarith
    refine (mul_le_mul_of_nonneg_left s1 (κ0 y).le).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (len_nn _)
    have s5 := mul_le_mul_of_nonneg_right (hκ y).2 s4
    push_cast at u3; linarith
  -- step 5: Lemma 2.2
  obtain ⟨ε, εF, ε0, hε⟩ := small_2 hF (hF.mul _ (cF (1 / 2)) _ eF) (cF (1 / 3)) (fun y => mul_pos (by norm_num) (e0 y)) fun y => by norm_num
  obtain ⟨W2, _, _, v2, C2, π2, ι2, g2, T2, R2, K2, Q2, P2, G2, g2a, g2b, g2c⟩ := DER S F hF n W1 J v1 C1 (fun j => (c j).image ι1) gM ε T1 K1.2.1 PgM GM εF ε0
  have im : ∀ j, ((c j).image ι1).image ι2 = (c j).image (ι2 ∘ ι1) := fun j => Finset.image_image
  have pic : ∀ j, π2 ((c j).image (ι2 ∘ ι1)) = (c j).image ι1 := fun j => by rw [← im]; exact K2.2.2 j
  have R := R1.trans R2
  let h : S → Finset W2 → EV n := fun y B => (1 / 2 : ℝ) • ((f y (π1 (π2 B)) + l y (π1 (π2 B))) + mM y (π2 B))
  have hd : ∀ y B x, h y B ⬝ᵥ x = (f y (π1 (π2 B)) ⬝ᵥ x + l y (π1 (π2 B)) ⬝ᵥ x + mM y (π2 B) ⬝ᵥ x) / 2 := fun y B x => by
    simp only [h, smul_dotProduct, add_dotProduct, smul_eq_mul]; ring
  have Jh : ∀ y B B' x, Jp (h y) B B' x = (Jp (f y) (π1 (π2 B)) (π1 (π2 B')) x + Jp (l y) (π1 (π2 B)) (π1 (π2 B')) x + Jp (mM y) (π2 B) (π2 B') x) / 2 := fun y B B' x => by
    simp only [Jp_eq, hd]; ring
  have pd : ∀ y A x, p y A ⬝ᵥ x = l y A ⬝ᵥ x - f y A ⬝ᵥ x := fun y A x => sub_dotProduct _ _ _
  have ray : ∀ {y : S} {B B' : Finset W2}, Wl (v2 y) C2 B B' → ∀ w ∈ B', InS (v1 y) (π2 B') (v2 y w) := fun hW w hw => (R2 _ hW.2.1).2 _ w hw
  have g0 : ∀ {y : S} {B B' : Finset W2}, Wl (v2 y) C2 B B' → π1 (π2 B) ≠ π1 (π2 B') → ∀ w ∈ B', 0 ≤ Jp (g y) (π1 (π2 B)) (π1 (π2 B')) (v2 y w) := fun {y B B'} hW ne w hw => by
    by_cases k : w ∈ B
    · rw [Jp_eq]; exact (sub_eq_zero.2 ((R.res T Pg).ag y B hW.1 B' hW.2.1 w k hw).symm).ge
    · exact (R.pos T T2 Pg G hW ne hw k).le
  have mr : ∀ y j, ∀ w ∈ c j, mM y ((c j).image ι1) ⬝ᵥ v y w = |lam y w| := fun y j w hw => by
    rw [M2 y j w hw]; show |lz C lam y w| = _; rw [lz_eq (K.1 j) hw]
  refine ⟨W2, inferInstance, inferInstance, v2, C2, π1 ∘ π2, ι2 ∘ ι1, g2, h, T2, R, K1.trans K2, ?_, P2, G2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← im]; exact Q2
  · exact ((((R.res T Pf).add hF (R.res T Pl)).add hF (R2.res T1 PM)).smul hF (t := fun _ => (1 / 2 : ℝ)) (by simpa using cF (1 / 2)))
  · intro y j
    rw [← im, g2a y j]
    refine T.ext y (K.1 j) fun w hw => ?_
    show (g y (π1 _) + κ y • (mM y _ - N y (π1 _))) ⬝ᵥ _ = _
    rw [K1.2.2 j, add_dotProduct, smul_dotProduct, sub_dotProduct, mr y j w hw, N1 y _ (K.1 j) j w hw hw, sub_self, smul_zero, add_zero]
  · intro y B hB x hx
    have u1 := g2b y B hB x hx
    have u2 := gMd y _ (R2 B hB).1 x (R2.up hB hx)
    have u3 := mul_le_mul_of_nonneg_right (hε y).1 (len_nn x)
    push_cast at u3
    show |g2 y B ⬝ᵥ x - g y (π1 (π2 B)) ⬝ᵥ x| ≤ _
    have := abs_add_le (g2 y B ⬝ᵥ x - gM y (π2 B) ⬝ᵥ x) (gM y (π2 B) ⬝ᵥ x - g y (π1 (π2 B)) ⬝ᵥ x)
    rw [sub_add_sub_cancel] at this
    linarith
  · intro y B B' hW ne w hw
    have ne2 : π2 B ≠ π2 B' := fun q => ne (congrArg π1 q)
    have u1 := g2c y B B' hW ne2 w hw
    have u2 := B34 y _ _ (R2.wall T1 hW ne2).1 ne _ (ray hW w hw)
    have u3 := g0 hW ne w hw
    have u4 := (hε y).2
    push_cast at u4
    show Jp (g y) (π1 (π2 B)) (π1 (π2 B')) _ / 2 ≤ _
    nlinarith
  · intro y B hB x hx
    obtain ⟨m1, m2⟩ := Mb y _ (R2 B hB).1 x (R2.up hB hx)
    rw [pd] at m1 m2
    show max (f y (π1 (π2 B)) ⬝ᵥ x) (l y (π1 (π2 B)) ⬝ᵥ x) ≤ _ ∧ _ ≤ max (f y (π1 (π2 B)) ⬝ᵥ x) (l y (π1 (π2 B)) ⬝ᵥ x) + _
    rw [max_abs, hd]
    have := mul_nonneg (e0 y).le (len_nn x)
    constructor <;> linarith
  · intro y j w hw
    rw [hd, pic j, K1.2.2 j, mr y j w hw, max_abs, ← V y _ (K.1 j) w hw, sub_dotProduct]
  · intro y B hB w hw sr hx
    have hA := (R B hB).1
    rw [hd, max_abs, ← sub_dotProduct]; show _ = (f y (π1 (π2 B)) ⬝ᵥ _ + l y (π1 (π2 B)) ⬝ᵥ _ + |p y (π1 (π2 B)) ⬝ᵥ _|) / 2
    have hw : w ∈ π1 (π2 B) := hw
    have ss : ∑ u, (Pi.single w (1 : ℝ) : W → ℝ) u • v y u = v y w := by
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_smul]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, one_smul]
    have s0 : ∀ u, 0 ≤ (Pi.single w (1 : ℝ) : W → ℝ) u := fun u => by by_cases q : u = w <;> [(subst q; simp); simp [q]]
    have e1 := M1 y _ (R2 B hB).1 (v y w) (Pi.single w 1) (R2.up hB hx) s0 (fun u q => by by_contra r; exact q (Pi.single_eq_of_ne (fun g => r (by rw [g]; exact hw)) _)) ss.symm
    have e2 : p y (π1 (π2 B)) ⬝ᵥ v y w = 0 + ∑ u, L y u * (Pi.single w (1 : ℝ) : W → ℝ) u := by
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, mul_zero]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, mul_one, zero_add]; exact D.V y _ hA w hw
    have e3 : ∑ u, (Pi.single w (1 : ℝ) : W → ℝ) u * Real.sqrt (a y u ^ 2 - L y u ^ 2) = 0 := by
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_mul]) fun q => absurd (mem_univ w) q, az_sure y (show tz C τ w ≠ .any by rw [tz_eq hA hw]; exact sr), mul_zero]
    rw [e1, e2]
    have := M_le (D.pat y).adm 0 s0
    rw [e3, add_zero] at this
    rw [le_antisymm this (M_ge (D.pat y).adm 0 _)]
  · intro y B hB b b0 bA hx
    have hA := (R B hB).1
    obtain ⟨r1, r2⟩ := M5 y _ (R2 B hB).1 b b0 (fun w hw => ⟨(bA w hw).1, by show tz C τ w ≠ _; rw [tz_eq hA (bA w hw).1]; exact (bA w hw).2⟩) (R2.up hB hx)
    rw [pd] at r1 r2
    refine ⟨fun q => ?_, fun q => ?_⟩
    · show (1 / 2 : ℝ) • ((f y (π1 (π2 B)) + l y (π1 (π2 B))) + mM y (π2 B)) = l y (π1 (π2 B))
      rw [r1 (sub_pos.2 q)]; show (1 / 2 : ℝ) • ((f y (π1 (π2 B)) + l y (π1 (π2 B))) + (l y (π1 (π2 B)) - f y (π1 (π2 B)))) = _
      funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    · show (1 / 2 : ℝ) • ((f y (π1 (π2 B)) + l y (π1 (π2 B))) + mM y (π2 B)) = f y (π1 (π2 B))
      rw [r2 (sub_neg.2 q)]; show (1 / 2 : ℝ) • ((f y (π1 (π2 B)) + l y (π1 (π2 B))) + -(l y (π1 (π2 B)) - f y (π1 (π2 B)))) = _
      funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring
  · intro y B B' hW ne
    have ne2 : π2 B ≠ π2 B' := fun q => ne (congrArg π1 q)
    have W1' := (R2.wall T1 hW ne2).1
    obtain ⟨t, t1, ht⟩ := Mw y _ _ W1' ne
    refine ⟨t, t1, fun w hw => ?_⟩
    have := R1.bcmp T PM (y := y) (q := fun A => t • p y A - e y • g y A) (fun A hA A' hA' w hw hw' => by rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, Pg.ag y A hA A' hA' w hw hw', P.ag y A hA A' hA' w hw hw']) W1' ne (fun w hw hw' => by
      refine le_trans (le_of_eq ?_) (ht w hw hw'); simp only [Jp_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring) (ray hW w hw)
    have u3 := mul_nonneg (e0 y).le (g0 hW ne w hw)
    rw [Jh]
    show (1 - t) / 2 * Jp (f y) (π1 (π2 B)) (π1 (π2 B')) _ + (1 + t) / 2 * Jp (l y) (π1 (π2 B)) (π1 (π2 B')) _ - e y * Jp (g y) (π1 (π2 B)) (π1 (π2 B')) _ ≤ _
    have e5 : Jp (fun A => t • p y A - e y • g y A) (π1 (π2 B)) (π1 (π2 B')) (v2 y w) = t * (Jp (l y) (π1 (π2 B)) (π1 (π2 B')) (v2 y w) - Jp (f y) (π1 (π2 B)) (π1 (π2 B')) (v2 y w)) - e y * Jp (g y) (π1 (π2 B)) (π1 (π2 B')) (v2 y w) := by
      simp only [Jp_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul, pd]; ring
    rw [e5] at this
    linarith
  · intro y B B' hW e' w hw
    have e' : π1 (π2 B) = π1 (π2 B') := e'
    have z0 : ∀ q : S → Finset W → EV n, Jp (q y) (π1 (π2 B')) (π1 (π2 B')) (v2 y w) = 0 := fun q => by rw [Jp_eq, sub_self]
    rw [Jh, e', z0, z0, add_zero, zero_add]
    refine div_nonneg ?_ zero_le_two
    by_cases ne2 : π2 B = π2 B'
    · rw [ne2, Jp_eq, sub_self]
    · have W1' := (R2.wall T1 hW ne2).1
      refine (ray hW w hw).dot fun u hu => ?_
      by_cases k : u ∈ π2 B
      · rw [sub_dotProduct, PM.ag y _ W1'.1 _ W1'.2.1 u k hu, sub_self]
      · exact (M3 y _ _ W1' e' u hu k).le

end PT4.Ca
