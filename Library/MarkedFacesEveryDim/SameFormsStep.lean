/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Leaf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The leaf lemma for a system and the step with the same forms, every n >= 1.
`leaf_sys` is the system lemma of `Library/MarkedFacesEveryDim/Leaf.lean` with the choice "same list up to names, or a leaf" for each cell. `step`: q and q' are two systems over R^s with one table for each cell, and the SAME forms lam_j satisfy (P) for q and q'. If q is good, q' is good. For each j, one after the other, enlarge the cell j over the points w_u = q'_(j,u) - k (E + E'), E the sum of the rays of the cell j, E' the sum of the q'_(j,u), k > 0 small. Then q'_(j,u) is a combination of the rays of the cell j and of the w_u with positive coefficients, so an inner point of the new cell j; (P) and the inner points of the other cells are kept. At the end q'_j is inside the cell j for each j, and over R^s each two bodies have a slab, so the leaf lemma puts q'_j in the place of the cell j.

Notes on the statements. `EnlargeN n`, `LeafFN n`, `SlabRnN n` are hypotheses of `step`; the first two are proved in `Enlarge.lean` and `Leaf.lean`, the third in `FlagAndSlab.lean`.

=== STATEMENTS
* `cell_ne`
* `leaf_sys`
* `step`
-/

/-! # Marked faces every dim: same forms step

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb PT4.Cbf

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} [NeZero n]

theorem cell_ne {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)} (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) : A.Nonempty := by
  by_contra q
  rw [Finset.not_nonempty_iff_eq_empty] at q
  have := T.ext y hA (q := 0) (q' := fun _ => 1) fun w hw => by simp [q] at hw
  exact zero_ne_one (congrFun this 0)

theorem leaf_sys [Nonempty S] (LF : LeafFN n) (hF : FunCls F) {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (U' j)] {q : S → ∀ j, U j → EV n} {q' : S → ∀ j, U' j → EV n}
    (G : Gd F q) (h : ∀ j, Smn (fun y => q y j) (fun y => q' y j) ∨ Lf F (fun y => q y j) fun y => q' y j) : Gd F q' := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have key : ∀ I : Finset J, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (g : S → Finset W → EV n) (c : J → Finset W),
      TFan F v C ∧ PLf F v C g ∧ SC v C g ∧ Mrk C c ∧ (∀ j, j ∉ I → Lst v (c j) fun y => q y j) ∧ ∀ j ∈ I, Lst v (c j) fun y => q' y j := fun I => by
    induction I using Finset.induction_on with
    | empty => obtain ⟨W, i1, i2, v, C, g, c, T, P, X, M, L⟩ := G; exact ⟨W, i1, i2, v, C, g, c, T, P, X, M, fun j _ => L j, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j0 I nj ih =>
      obtain ⟨W, i1, i2, v, C, g, c, T, P, X, M, L, L'⟩ := ih
      rcases h j0 with ⟨τ, hτ⟩ | h0
      · refine ⟨W, i1, i2, v, C, g, c, T, P, X, M, fun j hj => L j fun k => hj (Finset.mem_insert_of_mem k), fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · obtain ⟨e, e1, e2, e3⟩ := L j nj
          refine ⟨e ∘ τ.symm, e1.comp τ.symm.injective, ?_, fun y u => ?_⟩
          · rw [← e2]; ext w; simp only [Finset.mem_image, mem_univ, true_and, Function.comp]
            exact ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨τ a, by simpa using h⟩⟩
          · have := hτ y (τ.symm u); rw [τ.apply_symm_apply] at this; rw [this]; exact e3 y _
        · exact L' j hj
      · obtain ⟨e, e1, e2, e3⟩ := L j0 nj
        have me : ∀ u, e u ∈ c j0 := fun u => e2 ▸ Finset.mem_image_of_mem _ (mem_univ _)
        let E : U j0 ≃ {w // w ∈ c j0} := Equiv.ofBijective (fun u => ⟨e u, me u⟩) ⟨fun a b h => e1 (congrArg Subtype.val h), fun w => by
          obtain ⟨u, -, hu⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 e2 w.1).2 w.2); exact ⟨u, Subtype.ext hu⟩⟩
        have Ev : ∀ y w, v y w.1 = q y j0 (E.symm w) := fun y w =>
          (congrArg (v y) (congrArg Subtype.val (E.apply_symm_apply w)).symm).trans (e3 y (E.symm w))
        have hx : (fun y (w : {w // w ∈ c j0}) => v y w.1) = fun y w => q y j0 (E.symm w) := funext fun y => funext fun w => Ev y w
        obtain ⟨⟨f, f1, f2, f3⟩, f4⟩ := h0
        have LL : Lf F (fun y (w : {w // w ∈ c j0}) => v y w.1) fun y => q' y j0 := by
          rw [hx]
          exact ⟨⟨f, f1, fun y w => f2 y _, slab_names E.symm f3⟩, fun y u m m0 hm => f4 y u m m0 fun a => by have := hm (E a); dsimp only at this; rwa [E.symm_apply_apply] at this⟩
        obtain ⟨W', i1', i2', v', C', g', ι, A1, T', P', X', ι1, ι2, ι3, a1, a2, a3⟩ := LF S F hF W v C g (c j0) (U' j0) (fun y => q' y j0) T P X (M.1 j0) LL
        have ne : ∀ j, j ≠ j0 → c j ≠ c j0 := fun j hj q => by
          obtain ⟨w, hw⟩ := cell_ne T y0 (M.1 j)
          exact Finset.disjoint_left.1 (M.2 j j0 hj) hw (q ▸ hw)
        have nl : ∀ j, j ≠ j0 → Disjoint ((c j).image ι) A1 := fun j _ => Finset.disjoint_left.2 fun w hw h => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw; exact a2 u h
        have lift : ∀ j, j ≠ j0 → ∀ {V : Type} [Fintype V] {x : S → V → EV n}, Lst v (c j) x → Lst v' ((c j).image ι) x := fun j _ V _ x ⟨e, e1, e2, e3⟩ =>
          ⟨ι ∘ e, ι1.comp e1, by rw [← e2, Finset.image_image], fun y u => (ι2 y _).trans (e3 y u)⟩
        refine ⟨W', i1', i2', v', C', g', fun j => if j = j0 then A1 else (c j).image ι, T', P', X', ⟨fun j => ?_, fun i j hij => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
        · dsimp only; split_ifs with q
          · exact a1
          · exact ι3 _ (M.1 j) (ne j q)
        · dsimp only; split_ifs with q q' q'
          · exact absurd (q.trans q'.symm) hij
          · exact (nl j q').symm
          · exact nl i q
          · exact (Finset.disjoint_image ι1).2 (M.2 i j hij)
        · have q : j ≠ j0 := fun q => hj (q ▸ Finset.mem_insert_self _ _)
          dsimp only; rw [ite_eq_right q]; exact lift j q (L j fun k => hj (Finset.mem_insert_of_mem k))
        · by_cases q : j = j0
          · subst q; dsimp only; rw [ite_eq_left rfl]; exact a3
          · dsimp only; rw [ite_eq_right q]; exact lift j q (L' j ((Finset.mem_insert.1 hj).resolve_left q))
  obtain ⟨W, i1, i2, v, C, g, c, T, P, X, M, -, L⟩ := key univ
  exact ⟨W, i1, i2, v, C, g, c, T, P, X, M, fun j => L j (mem_univ j)⟩

end

section

variable {s : Type} [Fintype s] {n : ℕ} [NeZero n]

theorem step (EN : EnlargeN n) (LF : LeafFN n) (SL : SlabRnN n) {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (U' j)] {q : Rn s → ∀ j, U j → EV n} {q' : Rn s → ∀ j, U' j → EV n} {lam : J → Rn s → EV n}
    (G : Gd (Cu s) q) (o' : ∀ j, OneT (Cu s) fun y => q' y j) (lc : ∀ j, CV (Cu s) (lam j)) (P : ∀ y, Pp (q y) fun j => lam j y) (P' : ∀ y, Pp (q' y) fun j => lam j y) : Gd (Cu s) q' := by
  classical
  have hF : FunCls (Cu s) := cd_cls _
  let μ : J × J → Rn s → EV n := fun k y => if k.2 = k.1 then lam k.1 y else lam k.1 y - lam k.2 y
  have μc : ∀ k, CV (Cu s) (μ k) := fun k => by
    by_cases h : k.2 = k.1
    · have : μ k = lam k.1 := funext fun y => ite_eq_left h
      rw [this]; exact lc _
    · have : μ k = fun y => lam k.1 y - lam k.2 y := funext fun y => ite_eq_right h
      rw [this]; exact (lc _).sub hF (lc _)
  have μP : ∀ {V : Type} (j : J) (x : EV n) (y : Rn s), (0 < lam j y ⬝ᵥ x ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ x < lam j y ⬝ᵥ x) ↔ ∀ i, 0 < μ (j, i) y ⬝ᵥ x := fun {V} j x y => by
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases h : i = j
      · show 0 < (if i = j then _ else _) ⬝ᵥ x; rw [ite_eq_left h]; exact h1
      · show 0 < (if i = j then _ else _) ⬝ᵥ x; rw [ite_eq_right h, sub_dotProduct]; exact sub_pos.2 (h2 i h)
    · intro h
      refine ⟨by have := h j; simpa [μ] using this, fun i hi => ?_⟩
      have := h i; simp only [μ] at this; rw [ite_eq_right hi, sub_dotProduct] at this; exact sub_pos.1 this
  let p : (Σ j, U' j) → Rn s → EV n := fun b y => q' y b.1 b.2
  have pc : ∀ b, CV (Cu s) (p b) := fun b => oneT_xr (o' b.1) b.2
  have key : ∀ I : Finset J, ∃ (X : J → Type) (_ : ∀ j, Fintype (X j)) (r : Rn s → ∀ j, X j → EV n), Gd (Cu s) r ∧ (∀ y, Pp (r y) fun j => lam j y) ∧ ∀ j ∈ I, ∀ y u, Ins (r y j) (q' y j u) := fun I => by
    induction I using Finset.induction_on with
    | empty => exact ⟨U, inferInstance, q, G, P, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j0 I nj ih =>
      obtain ⟨X, iX, r, Gr, Pr, Ir⟩ := ih
      let E : Rn s → EV n := fun y => ∑ u, r y j0 u
      let E' : Rn s → EV n := fun y => ∑ u, q' y j0 u
      have Ec : CV (Cu s) E := CV.sum hF fun u => oneT_xr (gd_oneT Gr j0) u
      have Ec' : CV (Cu s) E' := CV.sum hF fun u => oneT_xr (o' j0) u
      have half : ∀ f ∈ Cu s, (fun y => f y * (2 : ℝ)⁻¹) ∈ Cu s := fun f hf => hF.mul _ hf _ (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (2⁻¹ : ℚ))))
      have mpos : ∀ (u : U' j0) i y, 0 < μ (j0, i) y ⬝ᵥ q' y j0 u := fun u i y => (μP (V := Unit) j0 _ y).1 (P' y j0 u) i
      obtain ⟨κ, κF, κ0, hκ⟩ := small_F hF (ι := Option (U' j0 × J)) (a := fun k y => k.elim ((1 : ℝ) * 2⁻¹) fun k => (μ (j0, k.2) y ⬝ᵥ q' y j0 k.1) * 2⁻¹) (b := fun k y => k.elim ((Fintype.card (U' j0) : ℤ) : ℝ) fun k => μ (j0, k.2) y ⬝ᵥ (E y + E' y))
        (fun k => by rcases k with _ | k; exacts [half _ (cls_one hF), half _ ((μc _).dot hF (pc ⟨j0, k.1⟩))]) (fun k => by rcases k with _ | k; exacts [cls_nat hF _, (μc _).dot hF (Ec.add hF Ec')])
        fun k y => by rcases k with _ | k; exacts [by norm_num, mul_pos (mpos _ _ _) (by norm_num)]
      let w : Rn s → U' j0 → EV n := fun y u => q' y j0 u - κ y • (E y + E' y)
      have wc : ∀ u, CV (Cu s) fun y => w y u := fun u => (pc ⟨j0, u⟩).sub hF (CV.smul hF κF (Ec.add hF Ec'))
      have wpos : ∀ u i y, 0 < μ (j0, i) y ⬝ᵥ w y u := fun u i y => by
        have h1 := hκ (some (u, i)) y
        have h2 := mul_le_mul_of_nonneg_left (le_abs_self (μ (j0, i) y ⬝ᵥ (E y + E' y))) (κ0 y).le
        have h3 := mpos u i y
        simp only [Option.elim] at h1
        show 0 < _ ⬝ᵥ (_ - _)
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
      obtain ⟨X', iX', r', Gr', -, k1, k2, k3⟩ := EN (Rn s) (Cu s) hF J X r lam j0 (U' j0) w (J × J) μ (Σ j, U' j) p Gr lc Pr wc (fun y u => (μP (V := Unit) j0 _ y).2 fun i => wpos u i y) μc pc
      refine ⟨X', iX', r', Gr', fun y j u => (μP (V := Unit) j _ y).2 fun i => k1 (j, i) j (fun y u => (μP (V := Unit) j _ y).1 (Pr y j u) i) (fun h y a => by subst h; exact wpos a i y) y u, fun j hj y u => ?_⟩
      by_cases h : j = j0
      · subst h
        have n1 : ∀ y, 0 < 1 - κ y * (Fintype.card (U' j) : ℝ) := fun y => by
          have := hκ none y
          simp only [Option.elim, Int.cast_natCast] at this
          rw [abs_of_nonneg (Nat.cast_nonneg _)] at this; linarith
        have dF : (fun y => κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹) ∈ Cu s := hF.mul _ κF _ (hF.inv _ (cls_sub hF (cls_one hF) (hF.mul _ κF _ (by have := cls_nat hF (Fintype.card (U' j) : ℤ); simpa using this))) fun y => (n1 y).ne')
        have d0 : ∀ y, 0 < κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹ := fun y => mul_pos (κ0 y) (inv_pos.2 (n1 y))
        refine k3 ⟨j, u⟩ ⟨fun y _ => κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹, fun y a => κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹ + if a = u then 1 else 0, fun _ => dF, fun a => hF.add _ dF _ (hF.con _ (by split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])),
          fun y _ => d0 y, fun y a => by have := d0 y; show 0 < _ + (if a = u then (1 : ℝ) else 0); split_ifs <;> linarith, fun y => ?_⟩ y
        show q' y j u = _
        have s1 : ∑ a, w y a = E' y - ((Fintype.card (U' j) : ℝ) * κ y) • (E y + E' y) := by
          show ∑ a, (q' y j a - κ y • (E y + E' y)) = _
          rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have s2 : (κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹) • E y + (κ y * (1 - κ y * (Fintype.card (U' j) : ℝ))⁻¹) • ∑ a, w y a = κ y • (E y + E' y) := by
          rw [s1]
          have e := mul_inv_cancel₀ (n1 y).ne'
          funext b
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          linear_combination (κ y * (E y b + E' y b)) * e
        simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]
        rw [← add_assoc, s2]
        show _ = _ + (q' y j u - κ y • (E y + E' y)); abel
      · exact k2 ⟨j, u⟩ j h (fun y => Ir j ((Finset.mem_insert.1 hj).resolve_left h) y u) y
  obtain ⟨X, iX, r, Gr, Pr, Ir⟩ := key univ
  exact leaf_sys LF hF Gr fun j => .inr ⟨⟨lam j, lc j, fun y u => (Pr y j u).1, SL s (X j) (U' j) (fun y => r y j) (fun y => q' y j) (lam j) (gd_oneT Gr j) (o' j) (lc j) (fun y u => (Pr y j u).1) fun y u => (P' y j u).1⟩, fun y u => Ir j (mem_univ j) y u⟩

end

end PT4.Dg
