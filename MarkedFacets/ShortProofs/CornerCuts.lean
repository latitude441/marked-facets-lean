/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CornerRows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. For D ≥ 2 and each R ≥ 3 there are positive rational vectors a^1, …, a^R in R^D such that (A) the polyhedron T of all z ≥ 0 with ⟨a^r, z⟩ ≥
1 for all r is simple and each of the D + R inequalities gives a facet, and (B) a^1_s - 2 a^2_s + a^3_s ≠ 0 for all s; and all lists near this one
have the same properties.

Take a^r = (2^r, 2^(-r), …, 2^(-r)).

Facets. Fix r, and take z > 0 with z_1 = 2^(-r) and z_2 + … + z_D = 2^r. Then ⟨a^s, z⟩ = 2^(s-r) + 2^(r-s), and this is least only at s = r. So after
scaling, z is a point of T where only the inequality r is tight. This persists for all lists near this one. For the coordinate facet z_s = 0, set z_s
= 0 and take the other coordinates large: then only this inequality is tight.

Condition (B). In each coordinate s the sequence r ↦ a^r_s is strictly convex and strictly monotone, and this holds for all lists near this one.
Strict convexity at r = 2 is (B).

Simplicity. Let z be a point of T. Then z ≠ 0, and r ↦ ⟨a^r, z⟩ is a sum of strictly convex functions with factors z_s ≥ 0, not all 0. So it is
strictly convex, and its least value 1 is taken at two places at most. So at most two cuts r, r' are tight at z. Now take a linear relation between
the linear parts of the tight inequalities, with factors g_r, g_r' for the cuts and d_s for the tight coordinates (z_s = 0). Evaluate it at z: the
coordinate parts give 0 and each tight cut gives its factor, so g_r + g_r' = 0. Take a coordinate with z_s > 0; it is not tight, so g_r (a^r_s -
a^(r')_s) = 0, and by monotonicity g_r = 0. (If only one cut is tight, then g_r = 0 at once.) So all factors are 0, and the tight forms are
independent. This is simplicity.

The steps of this proof are in `Library/MarkedFacetSteps/CornerRows.lean`.

=== STATEMENTS
* st_corner : for D ≥ 2 and a finite set μ there are a rational array a with rows named by three numbers and μ, and δ > 0, such that every real array
  within δ of a (entry by entry) satisfies `CornerOK`: positive entries, independence of the tight linear parts at each point of T, a point for each
  inequality at which only this one is tight, and (B). This is the statement of the paper with R = 3 + |μ|, so for each R ≥ 3. Differences: D ≥ 2 is
  enough (the paper has D ≥ 3); "simple" is written as independence of the tight forms, and "facet" as a point with exactly one tight inequality. The
  paper counts at most D tight inequalities; the proof here gives the independence itself, from the same two facts (convexity and monotonicity). No
  hypothesis is added.
-/

open Filter Topology PT4.Dm PT4.Fp PT4.Fdm PLM3

namespace MarkedFacetsShort.CornerCuts

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_corner (D : ℕ) (hD : 2 ≤ D) (μ : Type) [Fintype μ] : ∃ a : Fin 3 ⊕ μ → Fin D → ℚ, ∃ δ : ℝ, 0 < δ ∧
    ∀ α : Fin 3 ⊕ μ → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → CornerOK α := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
  let n : Fin 3 ⊕ μ → ℕ := Sum.elim (fun i => i) fun m => 3 + (Fintype.equivFin μ m : ℕ)
  have hn : Function.Injective n := by
    rintro (i | m) (j | m') e
    · exact congrArg _ (Fin.ext e)
    · have : (i : ℕ) = 3 + (Fintype.equivFin μ m' : ℕ) := e
      omega
    · have : 3 + (Fintype.equivFin μ m : ℕ) = (j : ℕ) := e
      omega
    · have : 3 + (Fintype.equivFin μ m : ℕ) = 3 + (Fintype.equivFin μ m' : ℕ) := e
      exact congrArg _ ((Fintype.equivFin μ).injective (Fin.ext (by omega)))
  let a : Fin 3 ⊕ μ → Fin (k + 2) → ℚ := fun r => Fin.cons ((2 : ℚ) ^ n r) fun _ => ((2 : ℚ) ^ n r)⁻¹
  have ha : (fun r s => (a r s : ℝ)) = row n := by
    funext r s
    refine Fin.cases ?_ (fun s => ?_) s <;> simp [a, row]
  obtain ⟨δ, d0, hδ⟩ := PT4.Pa.box (rows_open n (rows_row (k := k) n hn))
  exact ⟨a, δ, d0, fun α h => corner_of_rows hn (fun i => rfl) (hδ α fun r s => by rw [← ha]; exact h r s)⟩

end MarkedFacetsShort.CornerCuts
