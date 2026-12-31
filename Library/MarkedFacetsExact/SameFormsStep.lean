/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The step lemma.
For j = 1, .., m, one after the other, enlarge the cell j over the points w_u = q'_(j,u) - k (E + E'), E the sum of the rays of the cell j, E' the sum of the rays of q'_j, k > 0 small. Then q'_(j,u) is a combination of the rays of the cell j and of the w_u with positive coefficients, so it is an inner point of the new cell j. The forms lam_j still satisfy (P), and the inner points of the other cells stay inner points. At the end each cell q'_j is inside the cell j. Over R^n each two bodies have a slab (`SlabRn`), so the leaf lemma puts q'_j in the place of the cell j, for all j.

Notes on the statements. `Enlarge`, `LeafF`, `SlabRn` are the closed propositions of `Library/MarkedFacetsExact/Statements.lean` and are hypotheses here. The points inside are controlled by `Enlarge` directly.

=== STATEMENTS
* `lst_oneT`: a listed cell is a family with one table
* `slab_names`: the first list of a slab with other names
-/

/-! # Marked facets exact: same forms step

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

section

variable {S : Type} {F : Set (S → ℝ)}

/-- a listed cell is a family with one table -/
theorem lst_oneT {n : ℕ} {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] {v : S → W → EV n} {C : Finset (Finset W)} (T : TFan F v C) {A : Finset W} (hA : A ∈ C) {x : S → V → EV n} (L : Lst v A x) : OneT F x := by
  obtain ⟨e, e1, e2, e3⟩ := L
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  have me : ∀ u, e u ∈ A := fun u => e2 ▸ Finset.mem_image_of_mem _ (mem_univ _)
  let E : V ≃ {w // w ∈ A} := Equiv.ofBijective (fun u => ⟨e u, me u⟩) ⟨fun a b h => e1 (congrArg Subtype.val h), fun w => by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 e2 w.1).2 w.2); exact ⟨u, Subtype.ext hu⟩⟩
  have := H.reix E (Equiv.refl _)
  have q : (fun y w => v y (E w).1) = x := funext fun y => funext fun u => e3 y u
  rw [q] at this
  exact ⟨Φ, inferInstance, _, _, this⟩

theorem gd_oneT {n : ℕ} {J : Type} {U : J → Type} [∀ j, Fintype (U j)] {q : S → ∀ j, U j → EV n} (G : Gd F q) (j : J) : OneT F fun y => q y j := by
  obtain ⟨W, _, _, v, C, g, c, T, -, -, M, L⟩ := G
  exact lst_oneT T (M.1 j) (L j)

/-- the first list of a slab with other names -/
theorem slab_names {n : ℕ} {h : S → EV n} {V V' X : Type} {D : S → V → EV n} {D' : S → V' → EV n} (σ : X ≃ V) (H : Slab F h D D') : Slab F h (fun y a => D y (σ a)) D' := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := H
  exact ⟨W, Φ, inferInstance, inferInstance, x, l, Z, e ∘ σ, e', f0, f1, ⟨Q.fam, fun y v => Q.x0 y _, Q.x1, Q.l0, Q.l1, fun w => (Q.z0 w).trans ⟨fun ⟨v, h⟩ => ⟨σ.symm v, by simpa using h⟩, fun ⟨v, h⟩ => ⟨_, h⟩⟩, Q.z1, Q.ne, Q.dj, Q.i0.comp σ.injective, Q.i1⟩⟩

end

section

variable {s : Type} [Fintype s]

instance : Nonempty (Rn s) := ⟨⟨fun _ => 0, trivial⟩⟩

theorem oneT_xr {S : Type} {F : Set (S → ℝ)} {n : ℕ} {V : Type} [Fintype V] {x : S → V → EV n} (h : OneT F x) (u : V) : CV F fun y => x y u := by
  obtain ⟨Φ, _, m, Z, H⟩ := h; exact H.xr u

end

end PT4.Cbf
