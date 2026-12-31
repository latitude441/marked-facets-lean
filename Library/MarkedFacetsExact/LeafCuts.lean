/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.LeafGlueing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The iterated cuts of 6.2, step f, in every dimension.
Induction on the set of the forms. Start: Lemma 2.2 (`derived`, proved), f = P. Step: take the result for ε/4 and cut f by l_i with the error ε/4 (`CutLemma`). At a piece of an old wall W: bend(h) >= (1-t)/2 bend(f) - (ε/4) bend_W(g) >= -(ε/2) bend_W(g) >= -ε bend(g'), because bend(g') >= bend_W(g)/2 and l_i has no bend. At a new wall bend(h) >= 0. On a marked cell the maximum of f and l_i is f.

Notes on the statements. The error is divided in each step. All rays off the marked cells are called unsure. `CutLemma` is a hypothesis with its name; `derived` is proved in `Library/CutLemma/Subdivision.lean`. No cited theorem.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `jp0`: the bend of a strictly convex function is >= 0 at all rays of the second cell of a wall.
* `cuts`: let P be strictly convex on a fan with marked cells, and let l_i be linear forms such that at each marked ray l_i = P for all y, or l_i < P for all y. For each ε > 0 there are a C-simplicial one-table fan with the same marked cells, a strictly convex g and a function f, both equal to P on the marked cells, such that f >= l_i for all i, and bend(f) >= -ε bend(g).
-/

/-! # Marked facets exact: leaf cuts

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.CbL

open PT4.Cb

theorem jp0 {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)} {g : S → Finset W → EV n} (P : PLf F v C g) (G : SC v C g) {y : S} {A A' : Finset W} (h : Wl (v y) C A A') {w : W} (hw : w ∈ A') : 0 ≤ Jp (g y) A A' (v y w) := by
  by_cases k : w ∈ A
  · rw [Jp_eq, P.ag y A h.1 A' h.2.1 w k hw, sub_self]
  · exact (G y A A' h w hw k).le

/-- THE ITERATED CUTS (6.2, step f): a strictly convex function P with marked cells is cut by finitely many linear forms l i that are on each marked cell the same as P or less, ray by ray for all y. The result: f = P and g = P on the marked cells, f is above all l i, and the bends of f are above - ε (bend of g) -/
theorem cuts (CL : CutLemma) {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) [Nonempty S] {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type} [Fintype J] {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {P : S → Finset W → EV n}
    (T : TFan F v C) (M : Mrk C c) (PP : PLf F v C P) (G : SC v C P) {ι : Type} (l : ι → S → EV n) (lF : ∀ i, CV F (l i))
    (cl : ∀ i j, ∀ w ∈ c j, (∀ y, l i y ⬝ᵥ v y w = P y (c j) ⬝ᵥ v y w) ∨ ∀ y, l i y ⬝ᵥ v y w < P y (c j) ⬝ᵥ v y w) (I : Finset ι) :
    ∀ ε ∈ F, (∀ y, 0 < ε y) → ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (κ : W → W') (f g : S → Finset W' → EV n),
      TFan F v' C' ∧ Mrk C' (fun j => (c j).image κ) ∧ (∀ j y, ∀ w ∈ c j, v' y (κ w) = v y w) ∧ CSi v' C' (fun j => (c j).image κ) ∧ PLf F v' C' g ∧ SC v' C' g ∧ PLf F v' C' f ∧
      (∀ y j, g y ((c j).image κ) = P y (c j)) ∧ (∀ y j, f y ((c j).image κ) = P y (c j)) ∧ (∀ i ∈ I, ∀ y, ∀ A ∈ C', ∀ x, InS (v' y) A x → l i y ⬝ᵥ x ≤ f y A ⬝ᵥ x) ∧
      ∀ y A A', Wl (v' y) C' A A' → ∀ w ∈ A', -(ε y * Jp (g y) A A' (v' y w)) ≤ Jp (f y) A A' (v' y w) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro ε εF ε0
    obtain ⟨W', _, _, v', C', π, κ, g, T', R, K, Q', P', G', a1, -, -⟩ := derived S F hF n W J v C c P (fun _ => 1) T M PP G (cls_one hF) fun _ => one_pos
    refine ⟨W', inferInstance, inferInstance, v', C', κ, fun y B => P y (π B), g, T', K.2.1, K.1, Q', P', G', R.res T PP, a1, fun y j => by show P y (π _) = _; rw [K.2.2 j], fun i hi => absurd hi (Finset.notMem_empty i), fun y A A' hW w hw => ?_⟩
    have a := mul_nonneg (ε0 y).le (jp0 P' G' hW hw)
    refine (neg_nonpos.2 a).trans ?_
    show 0 ≤ Jp (P y) (π A) (π A') (v' y w)
    by_cases k : π A = π A'
    · rw [Jp_eq, k, sub_self]
    · exact R.ge0 T T' PP G hW k hw
  | insert i I _ ih =>
    intro ε εF ε0
    have qF : (fun y => ε y * (4 : ℝ)⁻¹) ∈ F := hF.mul _ εF _ (hF.inv _ (cls_nat hF 4) fun _ => by norm_num)
    have q0 : ∀ y, 0 < ε y * (4 : ℝ)⁻¹ := fun y => mul_pos (ε0 y) (by norm_num)
    obtain ⟨W1, _, _, v1, C1, κ, f, g, T1, M1, K1, Q1, Pg, Gg, Pf, g1, f1, L1, B1⟩ := ih _ qF q0
    let lam : S → W1 → ℝ := fun y w => if q : ∃ A ∈ C1, w ∈ A then (l i y - f y q.choose) ⬝ᵥ v1 y w else 0
    have Pl : PLf F v1 C1 fun y _ => l i y := ⟨fun _ _ => lF i, fun _ _ _ _ _ _ _ _ => rfl⟩
    have V : Vl v1 C1 (fun y A => l i y - f y A) lam := fun y A hA w hw => by
      have q : ∃ A ∈ C1, w ∈ A := ⟨A, hA, hw⟩
      show _ = if q : ∃ A ∈ C1, w ∈ A then (l i y - f y q.choose) ⬝ᵥ v1 y w else 0
      rw [dite_eq_left q, sub_dotProduct, sub_dotProduct, Pf.ag y A hA _ q.choose_spec.1 w hw q.choose_spec.2]
    have lm : ∀ j, ∀ w ∈ c j, ∀ y, lam y (κ w) = l i y ⬝ᵥ v y w - P y (c j) ⬝ᵥ v y w := fun j w hw y => by
      rw [← V y _ (M1.1 j) _ (Finset.mem_image_of_mem κ hw)]
      show (l i y - f y ((c j).image κ)) ⬝ᵥ _ = _
      rw [f1, K1 j y w hw, sub_dotProduct]
    let τ : W1 → Cl := fun w => if ∃ j, w ∈ (c j).image κ then (if ∀ y, lam y w = 0 then .zero else .neg) else .any
    have tm : ∀ j, ∀ w ∈ (c j).image κ, τ w = .zero ∨ τ w = .neg := fun j w hw => by
      have q : ∃ j, w ∈ (c j).image κ := ⟨j, hw⟩
      show (if ∃ j, w ∈ (c j).image κ then (if ∀ y, lam y w = 0 then Cl.zero else .neg) else .any) = _ ∨ (if ∃ j, w ∈ (c j).image κ then (if ∀ y, lam y w = 0 then Cl.zero else .neg) else .any) = _
      rw [ite_eq_left q]; by_cases k : ∀ y, lam y w = 0
      · rw [ite_eq_left k]; exact .inl rfl
      · rw [ite_eq_right k]; exact .inr rfl
    have kl : Kl τ lam := fun w => by
      by_cases q : ∃ j, w ∈ (c j).image κ
      · by_cases k : ∀ y, lam y w = 0
        · have : τ w = .zero := by show (if _ then _ else _) = _; rw [ite_eq_left q, ite_eq_left k]
          rw [this]; exact k
        · have : τ w = .neg := by show (if _ then _ else _) = _; rw [ite_eq_left q, ite_eq_right k]
          rw [this]
          obtain ⟨j, hj⟩ := q
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hj
          intro y
          rcases cl i j u hu with h | h
          · exact absurd (fun y => by rw [lm j u hu y, h y, sub_self]) k
          · rw [lm j u hu y]; exact sub_neg.2 (h y)
      · have : τ w = .any := by show (if _ then _ else _) = _; rw [ite_eq_right q]
        rw [this]; trivial
    obtain ⟨W2, _, _, v2, C2, π, κ', g', h, T2, R, K2, Q2, Pg', Gg', Ph, a1, -, a3, b1, b2, -, -, b5, b6⟩ :=
      CL S F hF n W1 J v1 C1 (fun j => (c j).image κ) f (fun y _ => l i y) g lam τ _ T1 M1 Q1 Pf Pl Pg Gg V kl (fun j => .inr (tm j)) qF q0
    obtain ⟨K3, K4, -⟩ := K2
    have ii : ∀ j, ((c j).image κ).image κ' = (c j).image (κ' ∘ κ) := fun j => Finset.image_image
    simp only [ii] at K4 Q2 a1 b2
    have nm : ∀ j y, ∀ w ∈ c j, v2 y ((κ' ∘ κ) w) = v y w := fun j y w hw => (K3 j y _ (Finset.mem_image_of_mem κ hw)).trans (K1 j y w hw)
    refine ⟨W2, inferInstance, inferInstance, v2, C2, κ' ∘ κ, h, g', T2, K4, nm, Q2, Pg', Gg', Ph, fun y j => (a1 y j).trans (g1 y j), fun y j => T2.ext y (K4.1 j) fun u hu => ?_, fun i' hi' y A hA x hx => ?_, fun y A A' hW w hw => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      have a := b2 y j (κ w) (Finset.mem_image_of_mem κ hw)
      rw [K1 j y w hw, f1] at a
      rw [nm j y w hw, a]
      refine max_eq_left ?_
      rcases cl i j w hw with h | h
      · exact (h y).le
      · exact (h y).le
    · have a := (b1 y A hA x hx).1
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact (le_max_right _ _).trans a
      · exact (L1 i' hi' y _ (R A hA).1 x (R.up hA hx)).trans ((le_max_left _ _).trans a)
    · have G2 := jp0 Pg' Gg' hW hw
      by_cases k : π A = π A'
      · exact (neg_nonpos.2 (mul_nonneg (ε0 y).le G2)).trans (b6 y A A' hW k w hw)
      · obtain ⟨t, t1, ht⟩ := b5 y A A' hW k
        have h1 := ht w hw
        have h2 := a3 y A A' hW k w hw
        have h3 := R.ge0 T1 T2 Pg Gg hW k hw
        have h4 := ((R A' hW.2.1).2 y w hw).dot (q := (f y (π A') - f y (π A)) + (ε y * (4 : ℝ)⁻¹) • (g y (π A') - g y (π A))) fun u hu => by
          have := B1 y _ _ (R.wall T1 hW k).1 u hu
          unfold Jp at this
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h4
        have h5 : Jp (fun _ => l i y) (π A) (π A') (v2 y w) = 0 := by unfold Jp; rw [sub_self, zero_dotProduct]
        obtain ⟨t2, t3⟩ := absle t1
        rw [h5, mul_zero, add_zero] at h1
        change 0 ≤ Jp (f y) (π A) (π A') (v2 y w) + ε y * (4 : ℝ)⁻¹ * Jp (g y) (π A) (π A') (v2 y w) at h4
        have h6 := mul_nonneg (show 0 ≤ (1 - t) / 2 by linarith) h4
        have h7 := mul_nonneg (show 0 ≤ (1 + t) / 2 by linarith) (mul_nonneg (q0 y).le h3)
        have h8 := mul_le_mul_of_nonneg_left h2 (ε0 y).le
        nlinarith

end PT4.CbL
