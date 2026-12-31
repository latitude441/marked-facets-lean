/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MarkedFamilies

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
From the family of cones to "realized", for a finite set J of lists.
**Theorem.** *Let D >= 3, S = Basic E H not empty, J finite, and let P_y, y in S, be a regular family MFam of (D+1)-polytopes with the lists g_j. Let g_y,j be the vertices of a dm_j-polytope with the face list L_j, and no M_j all of P. Then g is realized over S itself: there are (D+1)-polytopes Q_y with one lattice, regular in y, with pairwise disjoint marked faces k_j(V_j) of the dimensions dm_j, whose faces are the k_j(Y), Y in L_j; the class space of each Q_y is S, regular in both directions; and in EVERY realization w of Q_y0, with y the point of S of its class, one linear bijection carries all (1, w(k_j(v))) to positive multiples of g_y,j(v).*
*Proof.* By the simplicial form of the family and `fam_top` there is a family TopFam with the same marked vectors, in which each M_j is a face. `glueAll` gives polytopes Q_y with one lattice, an injective map k of the marked names, the class space S, and for each realization w in the class y one linear bijection T with T(1, w(k(a))) a positive multiple of the marked vector a, for all marked a together. Each M_j stays a face of Q_y. T carries the marked face j to the list g_y,j. So its rank is dm_j + 1 and its faces are the k_j(Y), Y in L_j (`rk_joint`, `mark_face`). QED (`MFam.real`)

Notes on the statements. The hypothesis is a family MFam with REGULAR coordinates over S itself. The end of the statement is for ALL realizations of the combinatorial type of Q, not for realizations near one. The numbers U and the maps k do not depend on y.

=== STATEMENTS
* `MFam.real`: D >= 3, S = Basic E H not empty; a family `MFam` over S with lists g_y,j of the dimensions dm_j with the face lists L_j, no marked face contains all vertices. Then there are (D+1)-polytopes Q_y, y in S, with one lattice, regular in y, with disjoint marked faces e_j(V_j) of the dimensions dm_j, whose faces are the e_j(Y), Y in L_j; the class space of each Q_y is S, regular in both directions; and in EVERY realization w of Q_y0, with y = the point of S of its class, one linear bijection carries all (1, w(e_j(v))) to positive multiples of g_y,j(v).
-/

/-! # Marked faces every dim: realized lists

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Jq PT4.Dma.C1 PT4.Noc

open PT4.Fp (Reg)

open PT4.Fac (On Mp Cl Nb mkd FamT fam_top mark_face)

open PT4.GConv (Vf isFace_vf)

open PT4Fin (Eh hom)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} {J : Type} {V : J → Type}

namespace MFam

variable {g : Basic E H → ∀ j, V j → EV (D + 2)} {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : ∀ j, V j → W}

/-- **THE GLUE FOR m LISTS** -/
theorem real [Fintype s] [Fintype J] [∀ j, Fintype (V j)] [Nonempty (Σ j, V j)] (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {dm : J → ℕ} {L : ∀ j, Set (Set (V j))} (hL : ∀ y j, FacA (dm j) (L j) (g y j))
    (X0 : MFam (RegC E H) g x l Z e) (pr : ∀ j, ∃ w, ¬ mj e j w) :
    ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (k : ∀ j, V j → U), (∀ u a, Reg E H fun y => Q y u a) ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧
      (∀ j, Function.Injective (k j)) ∧ (∀ i j, i ≠ j → ∀ v v', k i v ≠ k j v') ∧ (∀ y j, PU6.IsFace (Q y) (Set.range (k j))) ∧
      (∀ y j, finrank ℝ (Submodule.span ℝ (Set.range fun v => hom (Q y) (k j v))) = dm j + 1) ∧
      (∀ y j Y, PU6.IsFace (Q y) (k j '' Y) ↔ Y ∈ L j) ∧
      ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧
        (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
        ∀ w : PT4.G.Real (Q y0), ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : ∀ j, V j → ℝ), ∀ j v, 0 < c j v ∧ T (hom w.1 (k j v)) = c j v • g (Θ (PT4.G.cl w)) j v := by
  let y1 : Basic E H := ⟨_, ne.some_mem⟩
  have : Nonempty J := ⟨(Classical.arbitrary (Σ j, V j)).1⟩
  obtain ⟨G, Φ', j1, j2, X, l', Z', T, tx, cl⟩ := fam_top y1 hD (X0.famT y1 (by omega) pr) fun m => .inl (X0.nb y1 (by omega) pr m)
  obtain ⟨U, fU, Q, k, a1, -, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := PT4.Dd.glueAll D hD s E H ne _ _ _ _ _ _ T 0
  have jt : ∀ y (w : U → Fin (D + 1) → ℝ), PU6.IsProjIso (Q y) w (Equiv.refl U) → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : ∀ j, V j → ℝ), ∀ j v, 0 < c j v ∧ T (hom w (k ⟨j, v⟩)) = c j v • g y j v := fun y w h => by
    obtain ⟨T0, c, t1, -⟩ := a7 y U w (Equiv.refl U) h
    exact ⟨T0, fun j v => c ⟨j, v⟩, fun j v => ⟨(t1 _).1, by have := (t1 ⟨j, v⟩).2; rw [tx] at this; exact this⟩⟩
  have fa : ∀ y j, PU6.IsFace (Q y) (Set.range fun v => k ⟨j, v⟩) := fun y j => by
    have := a8 _ (cl _ ⟨j, rfl⟩) y
    rwa [← Set.range_comp] at this
  have ki : ∀ j, Function.Injective fun v => k ⟨j, v⟩ := fun j v v' h => eq_of_heq (Sigma.mk.inj (a1 h)).2
  refine ⟨U, fU, Q, fun j v => k ⟨j, v⟩, a10, a3, a4, ki, fun i j h v v' q => h (Sigma.mk.inj (a1 q)).1, fa, fun y j => ?_, fun y j Y => ?_, fun y0 => ?_⟩
  · obtain ⟨T0, c, h⟩ := jt y (Q y) (PT4.G.proj_refl _)
    exact rk_joint T0 (h j) (hL y j)
  · obtain ⟨T0, c, h⟩ := jt y (Q y) (PT4.G.proj_refl _)
    exact (isFace_vf _ _).trans (mark_face (hL y j) (ki j) ((isFace_vf _ _).1 (fa y j)) T0 (h j) Y)
  · obtain ⟨Θ, b1, b2⟩ := a11 y0
    exact ⟨Θ, b1, b2, fun w => jt _ _ ((b2 w _).1 rfl)⟩

end MFam

end PT4.Dg
