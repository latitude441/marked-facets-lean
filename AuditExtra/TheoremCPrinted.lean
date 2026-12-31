/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem C with the dimension condition of the print

Printed. Theorem C begins "Let `d ≥ 4`, and let `G_1, …, G_m` be polytopes of dimensions less than `d`", and this holds for both parts. In `MarkedFacets/Challenge.lean` the condition on the dimensions is in part (i) only
(`FamiliesOccurTogether`); part (ii) (`OnlyFamiliesOccur`) is stated without it.

Hand proof. A statement for all polytopes `G_j` holds in particular for those of dimensions less than `d`. So part (ii) of the formal theorem gives the printed part (ii). The other parts are the same.

Fidelity. `OnlyFamiliesOccurPrinted` is `OnlyFamiliesOccur` with the hypothesis `∀ j, r j < d`, and `Theorem_C_printed` is `Theorem_C` with it in the place of `OnlyFamiliesOccur`. The last clause, that (i) is false for each `d ≤ 3`, is unchanged.
-/

namespace AuditExtra.TheoremC

open MarkedFacets.Challenge

/-- Theorem C (ii) for the dimension `d`, with the hypothesis that the dimensions of the `G j` are less than `d`. -/
def OnlyFamiliesOccurPrinted (d : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
    ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Realization (G j), IsFaceWithShape G'.1 P (e j)) →
      ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Realization (G j)) (Θ : ShapeSpace P ≃ₜ S), IsBasic S ∧ S.Nonempty ∧
        (∀ j i a, IsRegularOn S fun y => (F j y).1 i a) ∧ IsBiregular Θ ∧ ∀ (w : Realization P) j, IsFaceWithShape (F j (Θ (classOf w))).1 w.1 (e j)

/-- **Theorem C**, with the dimension condition in both parts. -/
def Theorem_C_printed : Prop := (∀ d, 4 ≤ d → FamiliesOccurTogether d ∧ OnlyFamiliesOccurPrinted d) ∧ ∀ d, d ≤ 3 → ¬ FamiliesOccurTogether d

/-- The printed Theorem C follows from the formal one. -/
theorem theorem_C_printed : Theorem_C_printed :=
  have h := MarkedFacets.Solution.theorem_C
  ⟨fun d hd => ⟨(h.1 d hd).1, fun m I _ r G _ hG => (h.1 d hd).2 m I r G hG⟩, h.2⟩

end AuditExtra.TheoremC
