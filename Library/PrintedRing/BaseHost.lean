/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PrintedRing.Host
public import Library.MarkedFacetSteps.LockLayout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The polytope of Theorem J and the base host of the lock

=== SOURCE
Section A.10, "The polytope": "We take the base host of Section A.3 for S, without columns for further functions, that is, with the index set 𝓘 = ∅".

=== HAND PROOF
`Library/MarkedFacetSteps/LockLayout.lean` has the base host of Section A.3 for Step A.i, with the numbers k_0, N_1, c̄, b_0 and M_1 of the paper, for each finite index set 𝓘 and each H > 0. Take 𝓘 = ∅ and H = 9. The layout of `Library/PrintedRing/Host.lean` has the same places, caps and centre rows by definition, and the same N_1. Its number M_1 = 20(c̄ + 1) + 20 is b_0 + H + 2 = 20 c̄ + 20 + 2 · 9 + 2. A column of the host is P + x for a place P, so the sets of the columns are equal.

=== STATEMENTS
**`base_host`**.
FIDELITY. For each system E, each family x of points and each N: the numbers N_1 and M_1 of the two layouts are equal, the sets of the columns that are not integers are equal, and the caps of the arithmetic are equal. The rows 0, .., M_1 + 100, the integer columns 0, .., N_1 + 100 and the frame caps depend on N_1, M_1 and the number of the other columns only. `vm` and `mw` are the data of the window; for 𝓘 = ∅ there is only one choice.
-/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb PT4.GConv

namespace PT4.PrintedJ

/-- THE POLYTOPE IS THE BASE HOST OF THE LOCK for the index set ∅ and H = 9: the numbers N_1 and M_1, the columns and the caps of the arithmetic -/
theorem base_host {I K R Y : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (x : Y → I → ℝ) (vm : Empty → I) (mw : Empty → ℤ) (N : ℕ) :
    (lay E N).N1 = PaperM.Np I K R 9 N ∧ (lay E N).M1 = PaperM.Mp I K R Empty 9 ∧
      (∀ y (c : ℝ), c ∈ Xv E N (x y) ↔ ∃ a, PaperM.colP E x vm mw 9 N y a = c) ∧
      ∀ y κ, Cv E N (x y) κ = PaperM.capP E x vm mw 9 N y (.inl κ) := by
  have key : ∀ y (p : ℕ) (hp : p ∈ (lay E N).S), PaperM.colP E x vm mw 9 N y (.inl ⟨p, hp⟩) = vl (fv E (x y)) (2 * (p : ℤ) + 1) := fun y p hp => by
    rw [vl_odd]; show ((p : ℕ) : ℝ) + fv E (x y) (p : ℕ) = _; push_cast; rfl
  refine ⟨rfl, ?_, fun y c => ⟨fun h => ?_, ?_⟩, fun y κ => rfl⟩
  · show 20 * (Fintype.card (Qc' I K R ⊕ R) + 1) + 20 = 20 * (Fintype.card (Qc' I K R ⊕ R) + 2 * Fintype.card Empty) + 20 + 9 + 9 + 2
    rw [Fintype.card_empty]; omega
  · obtain ⟨p, hp, e⟩ := mem_XS.1 h
    exact ⟨.inl ⟨p, hp⟩, (key y p hp).trans e.symm⟩
  · rintro ⟨⟨p, hp⟩ | a, rfl⟩
    · exact mem_XS.2 ⟨p, hp, key y p hp⟩
    · exact a.elim

end PT4.PrintedJ
