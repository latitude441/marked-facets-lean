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
The leaf lemma (6.1), (6.2) for every n >= 2.
`leafFN`, one cell: the lemma `PT4.CbL.leaf_n`: the slab between the body A0 and the body A1 inside it is put in the cone of A0 as a fan; the cut lemma makes its function strictly convex and it is glued to g outside A0. `leaf_ofN`, a system: change the marked cells one after the other. Invariant for a set I of indices: one good fan whose marked cell j is listed by q'_j for j in I and by q_j for the others. For a new index: change the names, or use the lemma for one cell; the other marked cells stay cells under an injective map of names, and the new cell has none of the old names. Two marked cells are different because a cell has a ray (n >= 1).

Notes on the statements. `LeafFN n`, `LeafN n` for n >= 2.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `lf_reN`
* `leaf_ofN`
* `leafFN`
* `leafN`
-/

/-! # Marked faces every dim: leaf

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Dg

open PT4.Cb

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

theorem lf_reN (hF : FunCls F) {W V V' : Type} [Fintype V] [DecidableEq W] {v : S → W → EV n} {A : Finset W} {x : S → V → EV n} {x' : S → V' → EV n} (L : Lst v A x) (H : Lf F x x') : Lf F (fun y (w : {w // w ∈ A}) => v y w.1) x' := by
  obtain ⟨e, e1, e2, e3⟩ := L
  obtain ⟨⟨h, hh, h0, sl⟩, ins⟩ := H
  have he : ∀ u, e u ∈ A := fun u => by rw [← e2]; exact Finset.mem_image_of_mem _ (mem_univ _)
  have bij : Function.Bijective fun u => (⟨e u, he u⟩ : {w // w ∈ A}) := ⟨fun u u' q => e1 (congrArg Subtype.val q), fun w => by
    have this : w.1 ∈ univ.image e := by rw [e2]; exact w.2
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 this; exact ⟨u, Subtype.ext hu⟩⟩
  let σ : {w // w ∈ A} ≃ V := (Equiv.ofBijective _ bij).symm
  have hσ : ∀ y w, v y w.1 = x y (σ w) := fun y w => by
    rw [← e3]; exact congrArg (v y) (congrArg Subtype.val ((Equiv.ofBijective _ bij).apply_symm_apply w)).symm
  refine ⟨⟨h, hh, fun y w => by show 0 < h y ⬝ᵥ v y w.1; rw [hσ]; exact h0 y _, ?_⟩, fun y u m m0 hm => ins y u m m0 fun z => by rw [← e3]; exact hm ⟨e z, he z⟩⟩
  refine Slab.symm hF hh (Slab.rel hF (Slab.symm hF hh sl) σ (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun y w => ?_)
  rw [one_smul]; exact hσ y w

theorem leaf_ofN (hn : 0 < n) (hL : LeafFN n) : LeafN n := by
  classical
  intro S F hF J _ U U' _ _ q q' Q H
  rcases isEmpty_or_nonempty S with emp | ⟨⟨y0⟩⟩
  · 
    have z : ∀ {m : ℕ} (u : S → EV m), CV F u := fun u a => by
      have : (fun y => u y a) = fun _ => (0 : ℝ) := funext fun y => isEmptyElim y
      rw [this]; exact cls_zero hF
    let c : J → Finset (Σ j, U' j) := fun j => univ.image (Sigma.mk j)
    refine ⟨Σ j, U' j, inferInstance, inferInstance, fun y => isEmptyElim y, univ.image c, fun y => isEmptyElim y, c,
      ⟨fun A _ => ⟨Empty, inferInstance, fun y => isEmptyElim y, fun f _ => f.elim, ⟨fun y => isEmptyElim y, fun y => isEmptyElim y, fun w => z _, fun f => f.elim⟩⟩, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩,
      ⟨fun A _ => z _, fun y => isEmptyElim y⟩, fun y => isEmptyElim y, ⟨fun j => Finset.mem_image_of_mem _ (mem_univ _), fun i j ne => Finset.disjoint_left.2 fun a h h' => ?_⟩, fun j => ⟨Sigma.mk j, sigma_mk_injective, rfl, fun y => isEmptyElim y⟩⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨u', -, e⟩ := Finset.mem_image.1 h'
    exact ne (congrArg Sigma.fst e).symm
  have key : ∀ I : Finset J, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (g : S → Finset W → EV n) (c : J → Finset W),
      TFan F v C ∧ PLf F v C g ∧ SC v C g ∧ Mrk C c ∧ ∀ j, (j ∈ I → Lst v (c j) fun y => q' y j) ∧ (j ∉ I → Lst v (c j) fun y => q y j) := fun I => by
    refine Finset.induction_on I ?_ fun j0 I hj ih => ?_
    · obtain ⟨W, a1, a2, v, C, g, c, T, P, G, K, Ls⟩ := Q
      exact ⟨W, a1, a2, v, C, g, c, T, P, G, K, fun j => ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => Ls j⟩⟩
    · obtain ⟨W, _, _, v, C, g, c, T, P, G, K, Ls⟩ := ih
      have L0 := (Ls j0).2 hj
      rcases H j0 with ⟨τ, hτ⟩ | L
      · refine ⟨W, inferInstance, inferInstance, v, C, g, c, T, P, G, K, fun j => ?_⟩
        by_cases r : j = j0
        · subst r
          refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_insert_self _ _) h⟩
          obtain ⟨e, e1, e2, e3⟩ := L0
          refine ⟨e ∘ τ.symm, e1.comp τ.symm.injective, ?_, fun y u => ?_⟩
          · rw [← e2]; ext w; simp only [Finset.mem_image, mem_univ, true_and, Function.comp]
            exact ⟨fun ⟨u, h⟩ => ⟨_, h⟩, fun ⟨u, h⟩ => ⟨τ u, by rw [τ.symm_apply_apply]; exact h⟩⟩
          · show v y (e (τ.symm u)) = q' y j u
            rw [e3, ← hτ, τ.apply_symm_apply]
        · exact ⟨fun h => (Ls j).1 ((Finset.mem_insert.1 h).resolve_left r), fun h => (Ls j).2 fun h' => h (Finset.mem_insert_of_mem h')⟩
      · obtain ⟨W', i1, i2, v', C', g', ι, A1, T', P', G', ιi, ιv, ιC, hA1, ιA, L1⟩ := hL S F hF W v C g (c j0) (U' j0) (fun y => q' y j0) T P G (K.1 j0) (lf_reN hF L0 L)
        have ne0 : ∀ j, j ≠ j0 → c j ≠ c j0 := fun j r e => by
          have d := K.2 j j0 r
          rw [e, Finset.disjoint_self_iff_empty] at d
          have := T.span y0 (K.1 j0)
          have em : IsEmpty {w // w ∈ c j0} := ⟨fun w => Finset.eq_empty_iff_forall_notMem.1 d w.1 w.2⟩
          rw [Set.range_eq_empty, Submodule.span_empty] at this
          have := congrArg (fun T : Submodule ℝ (EV n) => finrank ℝ T) this
          simp at this; omega
        have tr : ∀ j {V : Type} [Fintype V] (x : S → V → EV n), Lst v (c j) x → Lst v' ((c j).image ι) x := fun j V _ x ⟨e, e1, e2, e3⟩ =>
          ⟨ι ∘ e, ιi.comp e1, by rw [← e2, Finset.image_image], fun y u => by show v' y (ι (e u)) = _; rw [ιv, e3]⟩
        let c' : J → Finset W' := fun j => if j = j0 then A1 else (c j).image ι
        have c0 : c' j0 = A1 := if_pos rfl
        have c1 : ∀ j, j ≠ j0 → c' j = (c j).image ι := fun j r => if_neg r
        have dj : ∀ j, Disjoint A1 ((c j).image ι) := fun j => Finset.disjoint_left.2 fun a h h' => by
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h'; exact ιA w h
        refine ⟨W', i1, i2, v', C', g', c', T', P', G', ⟨fun j => ?_, fun i j ne => ?_⟩, fun j => ?_⟩
        · by_cases r : j = j0
          · rw [r, c0]; exact hA1
          · rw [c1 j r]; exact ιC _ (K.1 j) (ne0 j r)
        · by_cases r : i = j0
          · have r' : j ≠ j0 := fun h => ne (r.trans h.symm)
            rw [r, c0, c1 j r']; exact dj j
          · by_cases r' : j = j0
            · rw [r', c0, c1 i r]; exact (dj i).symm
            · rw [c1 i r, c1 j r']; exact (Finset.disjoint_image ιi).2 (K.2 i j ne)
        · by_cases r : j = j0
          · subst r
            exact ⟨fun _ => by rw [c0]; exact L1, fun h => absurd (Finset.mem_insert_self _ _) h⟩
          · rw [c1 j r]
            exact ⟨fun h => tr j _ ((Ls j).1 ((Finset.mem_insert.1 h).resolve_left r)), fun h => tr j _ ((Ls j).2 fun h' => h (Finset.mem_insert_of_mem h'))⟩
  obtain ⟨W, a1, a2, v, C, g, c, T, P, G, K, Ls⟩ := key univ
  exact ⟨W, a1, a2, v, C, g, c, T, P, G, K, fun j => (Ls j).1 (mem_univ j)⟩

theorem leafFN {n : ℕ} (hn : 2 ≤ n) : LeafFN n := fun _ _ hF _ _ _ _ _ _ _ _ _ _ T P G h0 L => PT4.CbL.leaf_n globCvx cutLemma hF T P G h0 L

theorem leafN {n : ℕ} (hn : 2 ≤ n) : LeafN n := leaf_ofN (by omega) (leafFN hn)

end PT4.Dg
