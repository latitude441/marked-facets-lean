/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.HeightTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Step 1 of the heights lemma: small stars.
Let t be the function with t = -theta lam_j on the marked cell j and t = N at the unmarked rays; theta > 0 is so small that theta lam_j < lam_j - lam_i and theta < 1 on the cell j, and N > 0 is so large that N + (lam_j - lam_i) > 0 and N + lam_j > 0 at the unmarked rays. Cut with f = 0 and l = t. Let A be a new cell with a ray u of the marked cell j. At u all rays are sure and t < 0, so the cut function is 0 on A. The cut function is at least t, so t <= 0 on A. The forms t + lam_j - lam_i and t + lam_j are > 0 at all rays of the old cell of A. So lam_j - lam_i > -t >= 0 and lam_j > 0 at each ray of A.

Notes on the statements. The function t is chosen with the forms lam_j, so no limit is needed, and g > 0 is not used.

=== STATEMENTS
* `Bs`: the base of the induction, a C-simplicial fan with a strictly convex g and forms lam_j that satisfy (P) at all rays of each cell that has a ray of the marked cell j.
* `kl_of`: how to give the classes.
* `shrink`: from (P) on the marked cells to `Bs` on a finer fan; the marked cells and the forms of g on them stay.
-/

/-! # Marked facets exact: small stars

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ch

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W}

/-- THE BASE: a C-simplicial fan with a strictly convex g; the forms lam_j satisfy (P) on the whole star of the marked cell j -/
structure Bs (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (g : S → Finset W → EV n) (lam : J → S → EV n) : Prop where
  T : TFan F v C
  K : Mrk C c
  Q : CSi v C c
  P : PLf F v C g
  G : SC v C g
  lF : ∀ j, CV F (lam j)
  PP : ∀ y, ∀ A ∈ C, ∀ j, Tc c A j → ∀ w ∈ A, 0 < lam j y ⬝ᵥ v y w ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ v y w < lam j y ⬝ᵥ v y w

theorem kl_of {τ : W → Cl} {lam : S → W → ℝ} (h : ∀ w, (τ w = .pos → ∀ y, 0 < lam y w) ∧ (τ w = .neg → ∀ y, lam y w < 0) ∧ (τ w = .zero → ∀ y, lam y w = 0)) : Kl τ lam := fun w => by
  have := h w
  cases q : τ w
  · exact this.1 q
  · exact this.2.1 q
  · exact this.2.2 q
  · exact trivial

/-- STEP 1, SMALL STARS: after one cut the forms satisfy (P) on the whole star of each marked cell -/
theorem shrink [Nonempty S] [Fintype J] (CUT : CutLemma) (hF : FunCls F) (T : TFan F v C) (K : Mrk C c) (Q : CSi v C c) {g : S → Finset W → EV n} (P : PLf F v C g) (G : SC v C g) {lam : J → S → EV n} (lF : ∀ j, CV F (lam j))
    (PP : ∀ y j, ∀ w ∈ c j, 0 < lam j y ⬝ᵥ v y w ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ v y w < lam j y ⬝ᵥ v y w) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (ι : W → W') (g' : S → Finset W' → EV n),
      Bs F v' C' (fun j => (c j).image ι) g' lam ∧ (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧ ∀ j y, ∀ w ∈ c j, v' y (ι w) = v y w := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  -- the forms that have to be > 0 on the star of j
  let ψ : J × Option J → S → EV n := fun k y => match k.2 with
    | none => lam k.1 y
    | some i => lam k.1 y - lam i y
  have ψF : ∀ k, CV F (ψ k) := by
    rintro ⟨j, _ | i⟩
    · exact lF j
    · exact CV.sub hF (lF j) (lF i)
  have ψ0 : ∀ y j o, o ≠ some j → ∀ w ∈ c j, 0 < ψ (j, o) y ⬝ᵥ v y w := by
    rintro y j (_ | i) h w hw
    · exact (PP y j w hw).1
    · show 0 < (lam j y - lam i y) ⬝ᵥ v y w
      rw [sub_dotProduct]; exact sub_pos.2 ((PP y j w hw).2 i fun q => h (by rw [q]))
  obtain ⟨θ, θF, θ0, hθ⟩ := small_F' hF (fun k : (J × Option J) × W => k.1.2 ≠ some k.1.1 ∧ k.2 ∈ c k.1.1) (a := fun k y => ((1 / 2 : ℚ) : ℝ) * (ψ k.1 y ⬝ᵥ v y k.2)) (b := fun k y => lam k.1.1 y ⬝ᵥ v y k.2)
    (fun k h => hF.mul _ (cq hF _) _ ((ψF _).dot hF (T.xF (K.1 _) h.2))) (fun k h => (lF _).dot hF (T.xF (K.1 _) h.2)) fun k h y => mul_pos (by norm_num) (ψ0 y k.1.1 k.1.2 h.1 _ h.2)
  obtain ⟨N, NF, N0, hN⟩ := big hF (a := fun y (k : (J × Option J) × W) => if ∃ A ∈ C, k.2 ∈ A then ψ k.1 y ⬝ᵥ v y k.2 else 0) (b := fun _ _ => 1)
    (fun k => by
      by_cases h : ∃ A ∈ C, k.2 ∈ A
      · simp only [h, ite_true]; obtain ⟨A, hA, hw⟩ := h; exact (ψF _).dot hF (T.xF hA hw)
      · simp only [h, ite_false]; exact cls_zero hF) (fun _ => cls_one hF) fun _ _ => one_pos
  obtain ⟨t, tP, t1, t2⟩ := interp hF T Q (fun j y => -(θ y • lam j y)) (fun j => by
    have : (fun y => -(θ y • lam j y)) = fun y => (0 : EV n) - θ y • lam j y := funext fun y => (zero_sub _).symm
    rw [this]; exact CV.sub hF (CV.zero hF) (CV.smul hF θF (lF j))) (fun _ => N) fun _ _ _ _ => NF
  obtain ⟨φ, hφ⟩ := vl_of tP
  have tv : ∀ y j, ∀ w ∈ c j, ∀ A ∈ C, w ∈ A → t y A ⬝ᵥ v y w = -(θ y * (lam j y ⬝ᵥ v y w)) := fun y j w hw A hA h => by
    rw [t1 y A hA j w h hw, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have tn : ∀ y j, ∀ w ∈ c j, ∀ A ∈ C, w ∈ A → t y A ⬝ᵥ v y w < 0 := fun y j w hw A hA h => by
    rw [tv y j w hw A hA h]; exact neg_lt_zero.2 (mul_pos (θ0 y) (PP y j w hw).1)
  let τ : W → Cl := fun w => if ∃ j, w ∈ c j then .neg else .any
  have τn : ∀ {w j}, w ∈ c j → τ w = .neg := fun {w j} h => ite_eq_left ⟨j, h⟩
  have τa : ∀ {w}, (¬ ∃ j, w ∈ c j) → τ w = .any := fun {w} h => ite_eq_right h
  obtain ⟨W', _, _, v', C', π, ι, g', h, T', R, K', Q', P', G', Ph, a1, -, -, b1, -, -, b4, -⟩ := CUT S F hF n W J v C c (fun _ _ => 0) t g φ τ (fun _ => 1) T K Q ⟨fun _ _ => CV.zero hF, fun _ _ _ _ _ _ _ _ => rfl⟩ tP P G
    (fun y A hA w hw => by show (t y A - 0) ⬝ᵥ _ = _; rw [sub_zero]; exact hφ y A hA w hw)
    (kl_of fun w => by
      by_cases k : ∃ j, w ∈ c j
      · obtain ⟨j, hj⟩ := k
        rw [τn hj]
        refine ⟨nofun, fun _ y => ?_, nofun⟩
        rw [← hφ y _ (K.1 j) w hj]; exact tn y j w hj _ (K.1 j) hj
      · rw [τa k]; exact ⟨nofun, nofun, nofun⟩)
    (fun j => Or.inr fun w hw => Or.inr (τn hw)) (cls_one hF) fun _ => one_pos
  refine ⟨W', inferInstance, inferInstance, v', C', ι, g', ⟨T', K'.2.1, Q', P', G', lF, fun y A hA j hj x hx => ?_⟩, a1, K'.1⟩
  obtain ⟨u, hu, hu'⟩ := hj
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu'
  have hB := (R A hA).1
  have e1 : v' y (ι w) = v y w := K'.1 j y w hw
  have wB : w ∈ π A := T.mem_of y (K.1 j) hB hw (by rw [← e1]; exact (R A hA).2 y _ hu)
  -- the cut function is 0 on this cell
  have h0 : h y A = 0 := by
    have e2 : ∑ u, (if u = w then (1 : ℝ) else 0) • v y u = v y w := by simp
    have := (b4 y A hA (fun u => if u = w then 1 else 0) (fun u => by split_ifs <;> norm_num) (fun u q => by
      have : u = w := by by_contra k; exact q (ite_eq_right k)
      rw [this, τn hw]; exact ⟨wB, by simp⟩) (by rw [e2, ← e1]; exact InS.ray hu)).2
    rw [e2] at this
    exact this (by rw [zero_dotProduct]; exact tn y j w hw _ hB wB)
  have x0 := ray_ne T' y hA hx
  have xB := (R A hA).2 y x hx
  have tx : t y (π A) ⬝ᵥ v' y x ≤ 0 := by
    have := (b1 y A hA _ (InS.ray hx)).1
    rw [h0, zero_dotProduct] at this
    exact (le_max_right _ _).trans this
  have key : ∀ o, o ≠ some j → 0 < ψ (j, o) y ⬝ᵥ v' y x := fun o ho => by
    have := pos_cone (q := ψ (j, o) y + t y (π A)) (fun u hu => ?_) xB x0
    · rw [add_dotProduct] at this; linarith
    · rw [add_dotProduct]
      by_cases k : ∃ i, u ∈ c i
      · obtain ⟨i, hi⟩ := k
        have : i = j := (Q _ hB).1 i j u hu hi w wB hw
        subst this
        rw [tv y i u hi _ hB hu]
        have h1 := hθ ((i, o), u) ⟨ho, hi⟩ y
        have h2 := ψ0 y i o ho u hi
        dsimp only at h1
        rw [abs_of_pos (PP y i u hi).1] at h1
        push_cast at h1; linarith
      · rw [t2 y _ hB u hu fun i hi => k ⟨i, hi⟩]
        have := hN y ((j, o), u)
        dsimp only at this
        rw [ite_eq_left ⟨_, hB, hu⟩, mul_one] at this; exact this
  refine ⟨key none (by simp), fun i ne => ?_⟩
  have := key (some i) fun q => ne (Option.some.inj q)
  change 0 < (lam j y - lam i y) ⬝ᵥ v' y x at this
  rw [sub_dotProduct] at this; exact sub_pos.1 this

end

end PT4.Ch
