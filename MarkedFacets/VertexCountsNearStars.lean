/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.VertexCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition A.3 (ii), first claim, with the form `h` free

=== SOURCE
Proposition A.3 (ii) of the paper, first claim: "If a star σ has hosts with every large number of vertices, then so has each star near σ".

=== HAND PROOF
Let ε > 0 serve for the star (h, p). Let (h', p') be a star whose coefficients differ from those of (h, p) by less than ε/2. A regular family of stars whose coefficients differ from those of (h', p') by less than ε/2 differs from (h, p) by less than ε, by the triangle inequality. So it has hosts with exactly n vertices for every n from some number n₁ on. Hence ε/2 serves for (h', p').

=== FIDELITY
`proposition_A_3_ii_near_full` says: if (h, p) is a star that has hosts with every large number of vertices (`FGoodStarLarge`), then there is a neighbourhood of the pair (h, p) in ℝ^m × (ℝ^m)^I such that each pair (h', p') in it that is a star has hosts with every large number of vertices. Both h' and p' are free.
The lock (H3) in `FServedCard` has one more clause than the print: if the given vectors have coordinates in a subfield L of ℝ, then so has the point y. So the hosts here, in the hypothesis and in the conclusion, are hosts with this clause.
It does not say how large the neighbourhood is (the proof gives the bound ε/2 on the coefficients). It is only the first claim of (ii); the second claim is `MarkedFacets.VertexCounts.proposition_A_3_ii_image`.
Reader. A separate AI reader read the statements of `proposition_A_3_ii_near_full` and their definitions without the proofs and compared them with the printed text: faithful to the first claim of (ii). In `FGoodStarLarge` the number from which on all numbers of vertices occur may depend on the regular family of stars near the given one; the reader did not see the printed definition of "hosts with every large number of vertices" and left this point open. The definition (Section A.9) says: "The number ε is chosen before the family, and n₁ after it." So Lean and print agree.
-/

namespace MarkedFacets.VertexCounts

open PT4.Dm PT4.Fdm Filter Topology

/-- **Proposition A.3 (ii), the first claim.** If a star has hosts with every large number of vertices, then so has each star near it; the form `h` and the forms `p` may both change. -/
theorem proposition_A_3_ii_near_full {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarLarge h p) :
    ∀ᶠ σ in 𝓝 (h, p), Star σ.1 σ.2 → FGoodStarLarge σ.1 σ.2 := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have key : ∀ {x y z : ℝ}, |x - y| < ε / 2 → |y - z| < ε / 2 → |x - z| < ε := fun {x y z} a b =>
    ((abs_sub_le x y z).trans_lt (add_lt_add a b)).trans_eq (add_halves ε)
  have near : ∀ f : EV m × (I → EV m) → ℝ, Continuous f → ∀ᶠ σ in 𝓝 (h, p), |f σ - f (h, p)| < ε / 2 := fun f hf => by
    have := hf.continuousAt.eventually (Metric.ball_mem_nhds (f (h, p)) (half_pos ε0))
    simpa [Real.dist_eq] using this
  have e1 : ∀ᶠ σ : EV m × (I → EV m) in 𝓝 (h, p), ∀ a, |σ.1 a - h a| < ε / 2 :=
    eventually_all.2 fun a => near (fun σ => σ.1 a) ((continuous_apply a).comp continuous_fst)
  have e2 : ∀ᶠ σ : EV m × (I → EV m) in 𝓝 (h, p), ∀ e a, |σ.2 e a - p e a| < ε / 2 :=
    eventually_all.2 fun e => eventually_all.2 fun a => near (fun σ => σ.2 e a) ((continuous_apply a).comp ((continuous_apply e).comp continuous_snd))
  filter_upwards [e1, e2] with σ h1 h2 S
  exact ⟨S, ε / 2, half_pos ε0, fun s _ E K hne hj pj ah ap nh np =>
    H s E K hne hj pj ah ap (fun y a => key (nh y a) (h1 a)) fun y e a => key (np y e a) (h2 e a)⟩

end MarkedFacets.VertexCounts
