/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Towers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Corollary 6.2 for finite sequences

The infinite case is `MarkedFacets.Marked.tower` (`MarkedFacets/Towers.lean`). This file has the finite case.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `finite_tower` is every clause of Corollary 6.2 for finite sequences; the infinite sequences are `tower` in Towers.lean, so the two theorems together are the printed corollary.
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

/-- **Corollary 6.2, finite sequences.**

Printed words: "Let `d ≥ 4`, and let `S₀ ← S₁ ← S₂ ← ⋯` be a finite or infinite sequence of non-empty basic sets and regular maps `f_i : S_{i+1} → S_i`. There are
polytopes `P₀, P₁, P₂, …`, where `P_i` has dimension `d + i`, and homeomorphisms `Θ_i : M(P_i) → S_i`, regular in both directions, such that `P_{i+1}` has a marked
facet `e_i` of the type of `P_i` and `Θ_i ∘ res_{e_i} = f_i ∘ Θ_{i+1}` for all `i`."

Hand proof. Let the sequence be `S₀ ← ⋯ ← S_N`. Corollary 1.2 with no marked face gives a `d`-polytope `P₀` with shape space `S₀` (`first_stage`). Let `i < N` and let
`P_i`, `Θ_i` be given. Corollary 1.2 in dimension `d + i + 1` with one marked face of the type of `P_i`, the coordinate `Θ_i` and the map `f_i : S_{i+1} → S_i` gives
`P_{i+1}`, `Θ_{i+1}` and a marked face of the type of `P_i` with the required restriction map; this face is a facet by its dimension (`next_stage`). Induction on `i`
up to `N` ends the proof.

Fidelity. The finite sequence is `S₀, …, S_N` with `N ≥ 0`, indexed by `Fin (N + 1)`, and the maps `f_0, …, f_{N-1}` are indexed by `Fin N`; the polytopes are
`P₀, …, P_N`, one for each set of the sequence. The empty sequence (no set at all), for which there is nothing to construct, is not a case of the statement. The set
`S_i` lies in `ℝ^{n i}`. `Stage (d + i) (S i)` is a `(d + i)`-polytope with a finite vertex type, a homeomorphism `Θ` from its shape space to `S_i`, and the
regularity of `Θ` in both directions. `IsStep (f i) A B` says: there are `e` and `ρ` such that `B` has the facet `Set.range e`, `ρ` is the restriction map to this
facet (of the type of `A`), and `A.Θ ∘ ρ = f_i ∘ B.Θ`. The proof does not continue the sequence by identity maps; it stops the induction of `tower` at `N`. The
infinite sequences of the print are `tower`, not this theorem. -/
theorem finite_tower {d : ℕ} (hd : 4 ≤ d) {N : ℕ} {n : Fin (N + 1) → ℕ} (S : ∀ i, Set (Fin (n i) → ℝ)) (hS : ∀ i, IsBasic (S i)) (ne : ∀ i, (S i).Nonempty)
    (f : ∀ i : Fin N, S i.succ → S i.castSucc) (hf : ∀ i, IsRegularMap (f i)) :
    ∃ A : ∀ i : Fin (N + 1), Stage (d + (i : ℕ)) (S i), ∀ i : Fin N, IsStep (f i) (A i.castSucc) (A i.succ) := by
  choose st hst using fun (i : Fin N) (A : Stage (d + (i : ℕ)) (S i.castSucc)) => next_stage (by omega : 4 ≤ d + (i : ℕ)) (hS i.succ) (ne i.succ) (hf i) A
  refine ⟨fun i => Fin.induction (motive := fun i => Stage (d + (i : ℕ)) (S i)) (first_stage hd (hS 0) (ne 0)).some (fun i a => st i a) i, fun i => ?_⟩
  exact hst i _

end MarkedFacets.Marked
