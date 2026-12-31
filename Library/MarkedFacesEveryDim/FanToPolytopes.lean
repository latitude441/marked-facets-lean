/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
From the fan with strictly convex heights to the cones over polytopes (8.3), every n >= 1, with the property (*).
The vertices are (1, v_w / phi(w)) for the rays v_w, the facets are the cells A with the form k_A (1, -f_A); `fan_pol` says that this is a cone over a polytope and that the facet A has the vertices w in A. The marked list j is the facet c_j. (*): a facet A has rays of at most one marked cell (first half of `CSi`). If sum b_w (1, v_w / phi(w)) = 0 with b supported on A, the last n coordinates give sum (b_w / phi(w)) v_w = 0, so b_w / phi(w) = 0 for each unmarked w by the second half of `CSi`; phi(w) > 0.

Notes on the statements. `CSi v C c` is a hypothesis (the output of HEIGHTS for every n), and `StarT` is a part of the conclusion `ExtN`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `fanExtN`
-/

/-! # Marked faces every dim: fan to polytopes

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb

theorem fanExtN {n : ℕ} (hn : 1 ≤ n) : FanExtN n := by
  classical
  intro S F hF J _ U _ q lam a W _ _ v C f c T Pf G K Q Ls f1 f2 one a1 a2
  choose e e1 e2 e3 using Ls
  have hc : ∀ j u, e j u ∈ c j := fun j u => by rw [← e2 j]; exact Finset.mem_image_of_mem _ (mem_univ _)
  let ce : {w // ∃ A ∈ C, w ∈ A} → Finset W := fun w => w.2.choose
  have ce1 : ∀ w, ce w ∈ C := fun w => w.2.choose_spec.1
  have ce2 : ∀ w, w.1 ∈ ce w := fun w => w.2.choose_spec.2
  let φ : S → {w // ∃ A ∈ C, w ∈ A} → ℝ := fun y w => f y (ce w) ⬝ᵥ v y w.1
  have hφ : ∀ y w, ∀ A ∈ C, w.1 ∈ A → φ y w = f y A ⬝ᵥ v y w.1 := fun y w A hA hw => Pf.ag y _ (ce1 w) A hA _ (ce2 w) hw
  let k : S → {A // A ∈ C} → ℝ := fun y A => if h : ∃ j, c j = A.1 then a h.choose y else 1
  have k0 : ∀ y A, 0 < k y A := fun y A => by
    show 0 < dite _ _ _
    by_cases h : ∃ j, c j = A.1
    · rw [dif_pos h]; exact a2 _ _
    · rw [dif_neg h]; exact one_pos
  have kF : ∀ A, (fun y => k y A) ∈ F := fun A => by
    by_cases h : ∃ j, c j = A.1
    · have : (fun y => k y A) = a h.choose := funext fun y => dif_pos h
      rw [this]; exact a1 _
    · have : (fun y => k y A) = fun _ => (1 : ℝ) := funext fun y => dif_neg h
      rw [this]; exact cls_one hF
  have kj : ∀ y j, k y ⟨c j, K.1 j⟩ = a j y := fun y j => by
    have h : ∃ i, c i = c j := ⟨j, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    have : h.choose = j := by
      by_contra ne
      obtain ⟨u, hu⟩ := PT4.Cb.cell_ne T hn y (K.1 j)
      exact Finset.disjoint_left.1 (K.2 _ _ ne) (by rw [h.choose_spec]; exact hu) hu
    rw [this]
  have FP := fun y => fan_pol T Pf G hn y (f2 y) (hφ y) (k0 y)
  refine ⟨{w // ∃ A ∈ C, w ∈ A}, {A // A ∈ C}, inferInstance, inferInstance, fun y w => up 1 ((φ y w)⁻¹ • v y w.1), fun y A => k y A • up 1 (-f y A.1), fun A w => w.1 ∈ A.1, fun j u => ⟨e j u, c j, K.1 j, hc j u⟩, fun j => ⟨c j, K.1 j⟩,
    ⟨fun y => (FP y).1, fun y => (FP y).2, fun w => ?_, fun A => ?_⟩, fun y j u => ?_, fun y j => ?_, fun j w => ?_, fun j u u' h => e1 j (congrArg Subtype.val h), fun A => ⟨fun i j u u' h h' => (Q A.1 A.2).1 i j _ h (hc i u) _ h' (hc j u'), fun y b bA b0 w hw => ?_⟩⟩
  · exact CV.up (cls_one hF) (CV.smul hF (hF.inv _ (CV.dot hF (Pf.cv _ (ce1 w)) (T.xF (ce1 w) (ce2 w))) fun y => (f2 y _ (ce1 w) _ (ce2 w)).ne') (T.xF (ce1 w) (ce2 w)))
  · refine CV.smul hF (kF A) (CV.up (cls_one hF) fun i => ?_)
    exact cls_neg hF (Pf.cv A.1 A.2 i)
  · show up 1 ((φ y ⟨e j u, _⟩)⁻¹ • v y (e j u)) = up 1 (q y j u)
    rw [hφ y _ (c j) (K.1 j) (hc j u)]
    show up 1 ((f y (c j) ⬝ᵥ v y (e j u))⁻¹ • v y (e j u)) = _
    rw [f1, e3, one, inv_one, one_smul]
  · show k y ⟨c j, K.1 j⟩ • up 1 (-f y (c j)) = _
    rw [kj, f1]; rfl
  · show w.1 ∈ c j ↔ _
    rw [← e2 j, Finset.mem_image]
    exact ⟨fun ⟨u, _, h⟩ => ⟨u, Subtype.ext h.symm⟩, fun ⟨u, h⟩ => ⟨u, mem_univ _, (congrArg Subtype.val h).symm⟩⟩
  · -- the unmarked vertices of a facet are independent modulo the marked ones: from CSi for the coefficients b_w / φ_w
    have b1 : ∑ w, (b w * (φ y w)⁻¹) • v y w.1 = 0 := by
      have h : ∑ w : {w // ∃ A ∈ C, w ∈ A}, b w • up 1 ((φ y w)⁻¹ • v y w.1) = 0 := b0
      funext i
      have := congrFun h i.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, PT4.Jl.up, Fin.cons_succ] at this ⊢
      rw [← this]; exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _
    let β : W → ℝ := fun w => if h : ∃ A ∈ C, w ∈ A then b ⟨w, h⟩ * (φ y ⟨w, h⟩)⁻¹ else 0
    have βs : ∀ w : {w // ∃ A ∈ C, w ∈ A}, β w.1 = b w * (φ y w)⁻¹ := fun w => dite_eq_left w.2
    have p0 : φ y w ≠ 0 := by have := f2 y _ (ce1 w) _ (ce2 w); exact this.ne'
    have s : ∑ w, β w • v y w = 0 := by
      rw [← b1]
      have e : ∀ w' : {w // ∃ A ∈ C, w ∈ A}, (b w' * (φ y w')⁻¹) • v y w'.1 = β w'.1 • v y w'.1 := fun w' => by rw [βs]
      rw [Finset.sum_congr rfl fun w' _ => e w']
      rw [← Finset.sum_subtype (univ.filter fun w => ∃ A ∈ C, w ∈ A) (fun w => by simp) fun w => β w • v y w]
      refine (Finset.sum_subset (Finset.subset_univ _) fun w' _ h => ?_).symm
      have : ¬ ∃ A ∈ C, w' ∈ A := fun q => h (Finset.mem_filter.2 ⟨mem_univ _, q⟩)
      rw [show β w' = 0 from dite_eq_right this, zero_smul]
    have := (Q A.1 A.2).2 y β (fun w' h => ?_) s w.1 fun j h => ?_
    · rw [βs] at this; exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero p0)
    · by_cases r : ∃ A ∈ C, w' ∈ A
      · exact bA ⟨w', r⟩ fun q => h (by rw [βs ⟨w', r⟩, q, zero_mul])
      · exact absurd (dite_eq_right r) h
    · rw [← e2 j, Finset.mem_image] at h
      obtain ⟨u, -, hu⟩ := h
      exact hw j u (Subtype.ext hu.symm)

end PT4.Dg
