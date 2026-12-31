/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.HeightStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The heights lemma (Lemma 4.1): `PT4.Cb.heights_of: PT4.Cb.Heights_of`, that is GlobCvx -> CutLemma -> Heights.
Make the fan C-simplicial (Lemma 2.2) and take the form of ONE marked cell j0 off g; now g = 0 on the cell j0. Let r_j be the form of g on the cell j. Choose kappa > 0 so small that lam'_j = lam_j - kappa r_j satisfy (P) on the marked cells (finitely many rays). Make the stars small for the forms lam'_j (`shrink`). Put mu_j = -N lam'_j with N so large that mu_j < lam'_i on the cell j for all i. Make all cuts with delta = kappa/2 (`allK`): f_m = lam'_j on the star of j, and bend(f_m) >= -(kappa/2) bend(g_m) off the stars. Put f = f_m + kappa g_m.
On the cell j: f = lam'_j + kappa r_j = lam_j. Bends: the two cells of a wall have a common ray (n >= 2). If one of them is in the star of j, then f_m = lam'_j on both cells, so bend(f) = kappa bend(g_m) > 0. If not, bend(f) >= (kappa/2) bend(g_m) > 0. Sign: by GlobCvx for the cell j0, g_m >= 0, and g_m > 0 at each ray that is not a ray of the cell j0. On a star f_m = lam'_j > 0; off the stars f_m >= 0 and g_m > 0. So f > 0 at each ray.
J empty: f = the sum over the cells D of g - (form of g on D); it is >= 0 by GlobCvx, and > 0 at the ray w, because a cell that contains -w does not have the ray w. S empty: the marked cells alone, with any f.

Notes on the statements. (2) g is normalised by the form of one marked cell and not by a selected form q < g, so no size of the errors abs(g_k - g_(k-1)) is needed; f_0 = 0 at the unmarked rays; kappa is chosen before the small stars; the bound of the bends is given in advance, not 4^(-m). (3) Everything is for each parameter y alone; no bound over S, no topology of S.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `allK`: all cuts, by induction on the finite set K, for each bound delta.
* `core`: Lemma 4.1 for S and J not empty, in each dimension n >= 2.
* `coreE`: J empty.
-/

/-! # Marked facets exact: heights

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ch

open PT4.Cb

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {g : S → Finset W → EV n} {lam μ : J → S → EV n}

theorem lst_im [Nonempty S] {W' V : Type} [Fintype V] [DecidableEq W'] {v' : S → W' → EV n} {ι : W → W'} {x : S → V → EV n} (T : TFan F v C) {A : Finset W} (hA : A ∈ C) (h : ∀ y, ∀ w ∈ A, v' y (ι w) = v y w) (L : Lst v A x) : Lst v' (A.image ι) x := by
  obtain ⟨y0⟩ := id ‹Nonempty S›
  obtain ⟨e, e1, rfl, e3⟩ := L
  have m : ∀ u, e u ∈ univ.image e := fun u => Finset.mem_image_of_mem _ (mem_univ u)
  refine ⟨ι ∘ e, fun u u' q => e1 ?_, Finset.image_image.symm, fun y u => (h y _ (m u)).trans (e3 y u)⟩
  refine (T.inj y0 hA hA (m u) (m u') one_pos ?_).symm
  rw [one_smul, ← h y0 _ (m u), ← h y0 _ (m u')]; exact congrArg _ q.symm

/-- all cuts -/
theorem allK [Nonempty S] [Fintype J] [DecidableEq J] (CUT : CutLemma) (hF : FunCls F) (n0 : 0 < n) (D : Bs F v C c g lam) (μF : ∀ j, CV F (μ j)) (hμ : ∀ y j i, ∀ w ∈ c j, μ j y ⬝ᵥ v y w < lam i y ⬝ᵥ v y w) (K : Finset J) :
    ∀ δ ∈ F, (∀ y, 0 < δ y) → ∃ (W2 : Type) (_ : Fintype W2) (_ : DecidableEq W2) (v2 : S → W2 → EV n) (C2 : Finset (Finset W2)) (π2 : Finset W2 → Finset W) (ι2 : W → W2) (g2 f2 : S → Finset W2 → EV n), Stg F v C c g lam μ K δ v2 C2 π2 ι2 g2 f2 := by
  induction K using Finset.induction_on with
  | empty => exact fun δ _ δ0 => by obtain ⟨f, h⟩ := start hF D μF hμ δ0; exact ⟨W, _, _, v, C, id, id, g, f, h⟩
  | insert i K hi ih =>
    intro δ δF δ0
    obtain ⟨W1, _, _, v1, C1, π1, ι1, g1, f1, E⟩ := ih _ (hF.mul _ (cq hF (1 / 4)) _ δF) fun y => mul_pos (by norm_num) (δ0 y)
    exact stepK CUT hF n0 D μF hμ hi δF δ0 E

/-- LEMMA 4.1 for S and J not empty, in each dimension n >= 2 -/
theorem core [Nonempty S] [Fintype J] [Nonempty J] (GC : GlobCvx) (CUT : CutLemma) (hF : FunCls F) (n2 : 2 ≤ n) (T : TFan F v C) (K : Mrk C c) (P : PLf F v C g) (G : SC v C g) (lF : ∀ j, CV F (lam j))
    (PP : ∀ y j, ∀ w ∈ c j, 0 < lam j y ⬝ᵥ v y w ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ v y w < lam j y ⬝ᵥ v y w) {U : J → Type} [∀ j, Fintype (U j)] {q : S → ∀ j, U j → EV n} (L : ∀ j, Lst v (c j) fun y => q y j) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (f : S → Finset W' → EV n) (c' : J → Finset W'),
      TFan F v' C' ∧ PLf F v' C' f ∧ SC v' C' f ∧ Mrk C' c' ∧ (∀ j, Lst v' (c' j) fun y => q y j) ∧ CSi v' C' c' ∧ (∀ y j, f y (c' j) = lam j y) ∧ ∀ y, ∀ A ∈ C', ∀ w ∈ A, 0 < f y A ⬝ᵥ v' y w := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  obtain ⟨j0⟩ := id ‹Nonempty J›
  have n0 : 0 < n := by omega
  -- the fan C-simplicial
  obtain ⟨W1, _, _, v1, C1, π1, ι1, g1, T1, -, K1, Q1, P1, G1, -⟩ := derived S F hF n W J v C c g (fun _ => 1) T K P G (cls_one hF) fun _ => one_pos
  let c1 : J → Finset W1 := fun j => (c j).image ι1
  have M1 : Mrk C1 c1 := K1.2.1
  have L1 : ∀ j, Lst v1 (c1 j) fun y => q y j := fun j => lst_im T (K.1 j) (fun y w hw => K1.1 j y w hw) (L j)
  have PP1 : ∀ y j, ∀ w ∈ c1 j, 0 < lam j y ⬝ᵥ v1 y w ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ v1 y w < lam j y ⬝ᵥ v1 y w := fun y j w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    rw [K1.1 j y u hu]; exact PP y j u hu
  -- g = 0 on the marked cell j0
  let g' : S → Finset W1 → EV n := fun y A => g1 y A - g1 y (c1 j0)
  have P' : PLf F v1 C1 g' := ⟨fun A hA => CV.sub hF (P1.cv A hA) (P1.cv _ (M1.1 j0)), fun y A hA A' hA' w hw hw' => by
    show (g1 y A - _) ⬝ᵥ _ = (g1 y A' - _) ⬝ᵥ _
    rw [sub_dotProduct, sub_dotProduct, P1.ag y A hA A' hA' w hw hw']⟩
  have G' : SC v1 C1 g' := fun y A A' h w hw hw' => by
    have := G1 y A A' h w hw hw'
    rw [Jp_eq] at this ⊢
    show 0 < (g1 y A' - _) ⬝ᵥ _ - (g1 y A - _) ⬝ᵥ _
    rw [sub_dotProduct, sub_dotProduct]; linarith
  -- step 2: the number κ
  let ψ : (J → S → EV n) → J × Option J → S → EV n := fun r k y => match k.2 with
    | none => r k.1 y
    | some i => r k.1 y - r i y
  have ψF : ∀ {r : J → S → EV n}, (∀ j, CV F (r j)) → ∀ k, CV F (ψ r k) := by
    rintro r h ⟨j, _ | i⟩
    · exact h j
    · exact CV.sub hF (h j) (h i)
  let r : J → S → EV n := fun j y => g' y (c1 j)
  have rF : ∀ j, CV F (r j) := fun j => P'.cv _ (M1.1 j)
  have ψ0 : ∀ y j o, o ≠ some j → ∀ w ∈ c1 j, 0 < ψ lam (j, o) y ⬝ᵥ v1 y w := by
    rintro y j (_ | i) h w hw
    · exact (PP1 y j w hw).1
    · show 0 < (lam j y - lam i y) ⬝ᵥ v1 y w
      rw [sub_dotProduct]; exact sub_pos.2 ((PP1 y j w hw).2 i fun q => h (by rw [q]))
  obtain ⟨κ, κF, κ0, hκ⟩ := small_F' hF (fun k : (J × Option J) × W1 => k.1.2 ≠ some k.1.1 ∧ k.2 ∈ c1 k.1.1) (a := fun k y => ((1 / 2 : ℚ) : ℝ) * (ψ lam k.1 y ⬝ᵥ v1 y k.2)) (b := fun k y => ψ r k.1 y ⬝ᵥ v1 y k.2)
    (fun k h => hF.mul _ (cq hF _) _ ((ψF lF _).dot hF (T1.xF (M1.1 _) h.2))) (fun k h => (ψF rF _).dot hF (T1.xF (M1.1 _) h.2)) fun k h y => mul_pos (by norm_num) (ψ0 y k.1.1 k.1.2 h.1 _ h.2)
  let lam' : J → S → EV n := fun j y => lam j y - κ y • r j y
  have lF' : ∀ j, CV F (lam' j) := fun j => CV.sub hF (lF j) (CV.smul hF κF (rF j))
  have PP2 : ∀ y j, ∀ w ∈ c1 j, 0 < lam' j y ⬝ᵥ v1 y w ∧ ∀ i, i ≠ j → lam' i y ⬝ᵥ v1 y w < lam' j y ⬝ᵥ v1 y w := fun y j w hw => by
    have key : ∀ o, o ≠ some j → 0 < ψ lam (j, o) y ⬝ᵥ v1 y w - κ y * (ψ r (j, o) y ⬝ᵥ v1 y w) := fun o ho => by
      have h1 := hκ ((j, o), w) ⟨ho, hw⟩ y
      have h2 := ψ0 y j o ho w hw
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (ψ r (j, o) y ⬝ᵥ v1 y w)) (κ0 y).le
      push_cast at h1; linarith
    have e : ∀ j, lam' j y ⬝ᵥ v1 y w = lam j y ⬝ᵥ v1 y w - κ y * (r j y ⬝ᵥ v1 y w) := fun j => by
      show (lam j y - κ y • r j y) ⬝ᵥ _ = _
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    refine ⟨by rw [e]; exact key none (by simp), fun i ne => ?_⟩
    have := key (some i) fun q => ne (Option.some.inj q)
    change 0 < (lam j y - lam i y) ⬝ᵥ v1 y w - κ y * ((r j y - r i y) ⬝ᵥ v1 y w) at this
    rw [sub_dotProduct, sub_dotProduct] at this
    rw [e, e]; linarith
  -- step 1: small stars
  obtain ⟨W2, _, _, v2, C2, ι2, g2, D, a2, b2⟩ := shrink CUT hF T1 M1 Q1 P' G' lF' PP2
  let c2 : J → Finset W2 := fun j => (c1 j).image ι2
  have D : Bs F v2 C2 c2 g2 lam' := D
  have L2 : ∀ j, Lst v2 (c2 j) fun y => q y j := fun j => lst_im T1 (M1.1 j) (fun y w hw => b2 j y w hw) (L1 j)
  -- the low forms μ
  obtain ⟨N, NF, N0, hN⟩ := big hF (a := fun y (k : J × J × W2) => if k.2.2 ∈ c2 k.1 then lam' k.2.1 y ⬝ᵥ v2 y k.2.2 else 0) (b := fun y k => if k.2.2 ∈ c2 k.1 then lam' k.1 y ⬝ᵥ v2 y k.2.2 else 1)
    (fun k => by
      by_cases h : k.2.2 ∈ c2 k.1
      · simp only [h, ite_true]; exact (lF' _).dot hF (D.T.xF (D.K.1 _) h)
      · simp only [h, ite_false]; exact cls_zero hF)
    (fun k => by
      by_cases h : k.2.2 ∈ c2 k.1
      · simp only [h, ite_true]; exact (lF' _).dot hF (D.T.xF (D.K.1 _) h)
      · simp only [h, ite_false]; exact cls_one hF) fun y k => by
      split_ifs with h
      · exact (D.PP y _ (D.K.1 k.1) k.1 ⟨_, h, h⟩ _ h).1
      · exact one_pos
  obtain ⟨μ, μF, hμ⟩ : ∃ μ : J → S → EV n, (∀ j, CV F (μ j)) ∧ ∀ y j i, ∀ w ∈ c2 j, μ j y ⬝ᵥ v2 y w < lam' i y ⬝ᵥ v2 y w := by
    refine ⟨fun j y => (0 : EV n) - N y • lam' j y, fun j => CV.sub hF (CV.zero hF) (CV.smul hF NF (lF' j)), fun y j i w hw => ?_⟩
    have := hN y (j, i, w)
    simp only [hw, ite_true] at this
    show ((0 : EV n) - N y • lam' j y) ⬝ᵥ _ < _
    rw [zero_sub, neg_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  -- all cuts
  obtain ⟨W3, _, _, v3, C3, π, ι, g3, f3, E⟩ := allK CUT hF n0 D μF hμ univ _ (hF.mul _ (cq hF (1 / 2)) _ κF) fun y => mul_pos (by norm_num) (κ0 y)
  let c3 : J → Finset W3 := fun j => (c2 j).image ι
  have M3 : Mrk C3 c3 := E.Kp.2.1
  have gj : ∀ y j, g3 y (c3 j) = r j y := fun y j => (E.gc y j).trans (a2 y j)
  have g00 : ∀ y, g3 y (c3 j0) = 0 := fun y => (gj y j0).trans (sub_self _)
  -- the function on the stars
  have st : ∀ j, ∀ B ∈ C3, ∀ B' ∈ C3, ∀ w ∈ B, w ∈ B' → Tc c2 (π B') j → ∀ y, f3 y B = lam' j y := fun j => E.a j (mem_univ j)
  have gn : ∀ y, ∀ B ∈ C3, ∀ w ∈ B, 0 ≤ g3 y B ⬝ᵥ v3 y w ∧ (w ∉ c3 j0 → 0 < g3 y B ⬝ᵥ v3 y w) := fun y B hB w hw => by
    have h1 : w ∉ c3 j0 → 0 < g3 y B ⬝ᵥ v3 y w := fun k => by
      have := GC S F n W3 v3 C3 g3 E.T E.Pg E.G y (c3 j0) (M3.1 j0) B hB w hw k
      rw [Jp_eq, g00, zero_dotProduct, sub_zero] at this; exact this
    refine ⟨?_, h1⟩
    by_cases k : w ∈ c3 j0
    · rw [E.Pg.ag y B hB _ (M3.1 j0) w hw k, g00, zero_dotProduct]
    · exact (h1 k).le
  have PLf' : PLf F v3 C3 fun y A => f3 y A + κ y • g3 y A := E.Pf.add hF (E.Pg.smul hF κF)
  refine ⟨W3, inferInstance, inferInstance, v3, C3, fun y A => f3 y A + κ y • g3 y A, c3, E.T, PLf', fun y A A' h w hw hw' => ?_, M3, fun j => lst_im D.T (D.K.1 j) (fun y w hw => E.Kp.1 j y w hw) (L2 j), E.Q, fun y j => ?_, fun y B hB w hw => ?_⟩
  · -- the bends
    have e : Jp (fun A => f3 y A + κ y • g3 y A) A A' (v3 y w) = Jp (f3 y) A A' (v3 y w) + κ y * Jp (g3 y) A A' (v3 y w) := by
      simp only [Jp_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have b := mul_pos (κ0 y) (E.G y A A' h w hw hw')
    show 0 < Jp (fun A => f3 y A + κ y • g3 y A) A A' (v3 y w)
    rw [e]
    obtain ⟨u, hu, hu'⟩ : ∃ u, u ∈ A ∧ u ∈ A' := by
      by_contra k; push Not at k
      have : {w | w ∈ A ∧ w ∈ A'} = (∅ : Set W3) := Set.eq_empty_of_forall_notMem fun u hu => k u hu.1 hu.2
      have rk := h.2.2.2
      rw [this, Set.image_empty, Submodule.span_empty, finrank_bot] at rk; omega
    by_cases k : ∃ j, Tc c2 (π A) j ∨ Tc c2 (π A') j
    · obtain ⟨j, k⟩ := k
      have : f3 y A = lam' j y ∧ f3 y A' = lam' j y := by
        rcases k with k | k
        · exact ⟨st j A h.1 A h.1 u hu hu k y, st j A' h.2.1 A h.1 u hu' hu k y⟩
        · exact ⟨st j A h.1 A' h.2.1 u hu hu' k y, st j A' h.2.1 A' h.2.1 u hu' hu' k y⟩
      rw [Jp_eq (f3 y), this.1, this.2, sub_self, zero_add]; exact b
    · push Not at k
      have := E.d y A A' h (fun j => (k j).1) (fun j => (k j).2) w hw
      push_cast at this; linarith
  · -- the marked cells
    show f3 y (c3 j) + κ y • g3 y (c3 j) = _
    obtain ⟨u, hu⟩ := cell_ne D.T n0 y (D.K.1 j)
    have hu' : ι u ∈ c3 j := Finset.mem_image_of_mem _ hu
    rw [st j _ (M3.1 j) _ (M3.1 j) _ hu' hu' (by rw [E.Kp.2.2 j]; exact ⟨u, hu, hu⟩) y, gj]
    exact sub_add_cancel _ _
  · -- f > 0
    show 0 < (f3 y B + κ y • g3 y B) ⬝ᵥ v3 y w
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hx := (E.R B hB).2 y w hw
    have hA := (E.R B hB).1
    obtain ⟨g1', g2'⟩ := gn y B hB w hw
    by_cases k : ∃ j, Tc c2 (π B) j
    · obtain ⟨j, k⟩ := k
      rw [st j B hB B hB w hw hw k y]
      exact add_pos_of_pos_of_nonneg (D.pt hA k hx (ray_ne E.T y hB hw)).1 (mul_nonneg (κ0 y).le g1')
    · push Not at k
      refine add_pos_of_nonneg_of_pos (E.e y B hB k w hw) (mul_pos (κ0 y) (g2' fun hj => k j0 ?_))
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hj
      rw [E.Kp.1 j0 y u hu] at hx
      exact ⟨u, D.T.mem_of y (D.K.1 j0) hA hu hx, hu⟩

/-- LEMMA 4.1 without marked cells: a positive strictly convex function on a simplicial fan -/
theorem coreE [Nonempty S] [Fintype J] [IsEmpty J] (GC : GlobCvx) (hF : FunCls F) (T : TFan F v C) (P : PLf F v C g) (G : SC v C g) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (f : S → Finset W' → EV n) (c' : J → Finset W'),
      TFan F v' C' ∧ PLf F v' C' f ∧ SC v' C' f ∧ Mrk C' c' ∧ CSi v' C' c' ∧ ∀ y, ∀ A ∈ C', ∀ w ∈ A, 0 < f y A ⬝ᵥ v' y w := by
  classical
  obtain ⟨W1, _, _, v1, C1, π1, ι1, g1, T1, -, K1, Q1, P1, G1, -⟩ := derived S F hF n W J v C (fun j => isEmptyElim j) g (fun _ => 1) T ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩ P G (cls_one hF) fun _ => one_pos
  have dt : ∀ y A x, (∑ D ∈ C1, (g1 y A - g1 y D)) ⬝ᵥ x = ∑ D ∈ C1, (g1 y A ⬝ᵥ x - g1 y D ⬝ᵥ x) := fun y A x => by
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun D _ => sub_dotProduct _ _ _
  refine ⟨W1, inferInstance, inferInstance, v1, C1, fun y A => ∑ D ∈ C1, (g1 y A - g1 y D), _, T1, ⟨fun A hA a => ?_, fun y A hA A' hA' w hw hw' => ?_⟩, fun y A A' h w hw hw' => ?_, K1.2.1, Q1, fun y A hA w hw => ?_⟩
  · simp only [Finset.sum_apply]
    exact cls_sum hF _ _ fun D hD => cls_sub hF (P1.cv A hA a) (P1.cv D hD a)
  · rw [dt, dt, P1.ag y A hA A' hA' w hw hw']
  · have e : Jp (fun A => ∑ D ∈ C1, (g1 y A - g1 y D)) A A' (v1 y w) = ∑ D ∈ C1, Jp (g1 y) A A' (v1 y w) := by
      rw [Jp_eq, dt, dt, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun D _ => by rw [Jp_eq]; ring
    show 0 < Jp (fun A => ∑ D ∈ C1, (g1 y A - g1 y D)) A A' (v1 y w)
    rw [e]; exact Finset.sum_pos (fun D _ => G1 y A A' h w hw hw') ⟨A, h.1⟩
  · rw [dt]
    have nn : ∀ D ∈ C1, w ∉ D → 0 < g1 y A ⬝ᵥ v1 y w - g1 y D ⬝ᵥ v1 y w := fun D hD k => by
      have := GC S F n W1 v1 C1 g1 T1 P1 G1 y D hD A hA w hw k
      rwa [Jp_eq] at this
    refine Finset.sum_pos' (fun D hD => ?_) ?_
    · by_cases k : w ∈ D
      · exact (sub_eq_zero.2 (P1.ag y A hA D hD w hw k)).ge
      · exact (nn D hD k).le
    · obtain ⟨D, hD, h⟩ := T1.cov y (-v1 y w)
      refine ⟨D, hD, nn D hD fun k => ?_⟩
      obtain ⟨l, hl⟩ := T1.pos y hD
      have := h.dot fun w hw => (hl w hw).le
      rw [dotProduct_neg] at this; linarith [hl w k]

end

end PT4.Ch
