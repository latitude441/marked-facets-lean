/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge
public import MarkedFacets.NormalizedMatrix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 3: the shape space and the normalized matrices

Printed (Section 3, after Step 3.a): "So w ↦ m(w) is regular on Real(P). Let S be the set of all real matrices m of the format V × 𝓕 with m(a,g) = 0 for a ∈ g, with m(a,g) = 1 for ag ∈ 𝒯, with m(a,g) > 0 for all other a ∉ g, and with rank at most d+1. The last condition says that all minors of size d+2 are 0. So S is a basic set. It contains all m(w), so it is not empty."
The end of the proof in Section 3 says that the classes of realizations correspond to the points of S by a homeomorphism that is regular in both directions.

Hand proof. This is the theorem `PT4.GConv.classes` of `Library/Restrict/Main.lean`; its hand proof is there. That theorem gives a bijection of the classes with `NF v T`, continuous in both directions and regular in both directions. The definitions of realization, class and "regular in both directions" in `Challenge.lean` unfold to those of the library. Here the bijection is written as a homeomorphism `ShapeSpace v ≃ₜ NF v T`.

Fidelity. `NF v T` is the printed S for the spanning forest T (see `NormalizedMatrix.lean`), with the topology of the space of all matrices. `ShapeSpace v` has the quotient topology. So the quotient topology of `M(P)` is the topology of the normalized slack matrices. `IsSlack w M` says that the matrix M is a slack matrix of w, up to positive factors of its rows and columns; so the homeomorphism takes the class of w to the normalized slack matrix of w. T is any spanning forest; one exists by `PT4.GConv.exists_forest`. No published theorem is a hypothesis.
-/

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge PT4.GConv

/-- **The shape space is the space of the normalized slack matrices.** For each `d`-polytope `v` with finitely many vertices and each spanning forest `T` there is a homeomorphism from the shape space `M(v)` onto the set `NF v T` of normalized slack matrices, regular in both directions, that takes the class of `w` to the normalized slack matrix of `w`. -/
theorem slack_homeo {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) :
    ∃ Φ : ShapeSpace v ≃ₜ NF v T, IsBiregular Φ ∧ ∀ (w : Realization v) (M : NF v T), Φ (classOf w) = M ↔ IsSlack w.1 M.1 := by
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨Θ, h1, -, -, h4, h5⟩ := classes hv hT hz
  exact ⟨⟨Θ, h4.1, h4.2⟩, h5, h1⟩

end MarkedFacets.Remarks
