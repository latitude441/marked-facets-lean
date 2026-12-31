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
# The example after Theorem B: the map t²

PRINTED (1.3, after Theorem B): "For example, take S = T = ℝ and f(t) = t². The theorem gives a 5-polytope P and a facet type G whose shapes are both parametrized by the real line. The shape of G with the parameter y is the shape of the marked facet for exactly two shapes of P if y > 0, for exactly one if y = 0, and for none if y < 0. So all three cases occur for one face lattice."

HAND PROOF. The line is a basic set (no equation, no inequality) and is not empty, and t² is a regular map from it to itself. Theorem B gives G, P, the two homeomorphisms Θ, Ψ, regular in both directions, and the restriction map ρ with Ψ ρ = f Θ. So the shapes c of P with ρ(c) = Ψ⁻¹(y) correspond under Θ to the real numbers t with t² = y. These are √y and -√y if y > 0, only 0 if y = 0, and none if y < 0.

LEAN. `square_map_counts` gives G, P, the names e of the marked facet, Θ, Ψ and ρ as in Theorem B with d = 5, the equation Ψ(ρ c) = Θ(c)², and for each real y the number of the shapes c of P with ρ(c) = Ψ⁻¹(y): 2, 1, or the empty set. The last printed sentence is the case of y = 1, 0, -1 for the one P.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `square_map_counts` SAME.
-/

open MvPolynomial MarkedFacets.Challenge

namespace MarkedFacets.Remarks

/-- The real line, as a set of points with one coordinate. -/
abbrev line : Set (Fin 1 → ℝ) := Set.univ

/-- The point of the line with the coordinate `y`. -/
def pt (y : ℝ) : line := ⟨fun _ => y, trivial⟩

theorem line_basic : IsBasic line := ⟨∅, ∅, by ext x; simp⟩

theorem line_nonempty : line.Nonempty := ⟨fun _ => 0, trivial⟩

/-- **After Theorem B**, the example `S = T = ℝ`, `f(t) = t²`. -/
theorem square_map_counts :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin 5 → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ line) (Ψ : ShapeSpace G ≃ₜ line)
      (ρ : ShapeSpace P → ShapeSpace G), IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRestrictionMap G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧
      (∀ c, (Ψ (ρ c)).1 0 = (Θ c).1 0 ^ 2) ∧
      ∀ y : ℝ, (0 < y → {c | ρ c = Ψ.symm (pt y)}.ncard = 2) ∧ (y = 0 → {c | ρ c = Ψ.symm (pt y)}.ncard = 1) ∧ (y < 0 → {c | ρ c = Ψ.symm (pt y)} = ∅) := by
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, hG, hP, hf, hr, bΘ, bΨ, h⟩ := Solution.theorem_B.1 5 le_rfl 1 1 line line line_basic line_nonempty line_basic line_nonempty
    (fun x => pt (x.1 0 ^ 2)) fun k => ⟨X 0 ^ 2, 1, fun x => by simp [pt]⟩
  have key : ∀ (y : ℝ) c, ρ c = Ψ.symm (pt y) ↔ (Θ c).1 0 ^ 2 = y := fun y c => by
    rw [← Ψ.injective.eq_iff, h, Homeomorph.apply_symm_apply, Subtype.ext_iff, funext_iff]
    exact ⟨fun q => q 0, fun q _ => q⟩
  have inv : ∀ c t, (Θ c).1 0 = t ↔ c = Θ.symm (pt t) := fun c t => by
    rw [← Θ.injective.eq_iff, Homeomorph.apply_symm_apply, Subtype.ext_iff, funext_iff]
    exact ⟨fun q k => by rw [Subsingleton.elim k 0]; exact q, fun q => q 0⟩
  refine ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, hG, hP, hf, hr, bΘ, bΨ, fun c => by rw [h]; rfl, fun y => ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩⟩
  · have : {c | ρ c = Ψ.symm (pt y)} = {Θ.symm (pt √y), Θ.symm (pt (-√y))} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, key, ← inv]
      rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hy.le]
    rw [this, Set.ncard_pair fun q => ?_]
    have q := congrFun (Subtype.ext_iff.1 (Θ.symm.injective q)) 0
    have := Real.sqrt_pos.2 hy
    simp only [pt] at q; linarith
  · have : {c | ρ c = Ψ.symm (pt y)} = {Θ.symm (pt 0)} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, key, ← inv, hy]
      exact pow_eq_zero_iff two_ne_zero
    rw [this, Set.ncard_singleton]
  · refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have := (key y c).1 hc
    nlinarith [sq_nonneg ((Θ c).1 0)]

end MarkedFacets.Remarks
