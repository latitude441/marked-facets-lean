/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Count

/-!
# The dimension of the cell: the number of the edges minus three
-/

@[expose] public section

open Finset Matrix

namespace LiftLemma

variable {I : Type}

/-- The edges of `x`: pairs of names that are faces. -/
def edges (x : I → Fin 3 → ℝ) : Set (Sym2 I) := {z | ∃ i j, z = s(i, j) ∧ i ≠ j ∧ IsFace x {i, j}}

/-- **The lift lemma with its dimension**: `Lifted x a b c` is homeomorphic to `ℝ^r`, where `r + 3` is the number of the edges. -/
theorem lift_lemma_edges [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) :
    ∃ r : ℕ, r + 3 = (edges x).ncard ∧ Nonempty (Lifted x a b c ≃ₜ (Fin r → ℝ)) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨g0, g1, g2, g3, _, _, h0⟩ := normalize ab ac bc P f
  set p0 : I → Fin 3 → ℝ := _ with hp0
  change p0 ∈ Lifted x a b c at h0
  have ti : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have F : Fc (um p0) (Set.range ![a, b, c]) := by
    rw [rg3]
    exact ⟨((comb_iff x p0).1 h0.1.2 _).1 ((face_iff x _).1 f.1), by by_contra n; push Not at n; exact f.2.1 (Set.eq_univ_of_forall n), a, b, c, by simp, by simp, by simp, ab, ac, bc⟩
  have K := sphere_of (cone_of h0.1.1) ti F (base_or h0.2.1 fun i h1 h2 h3 => (h0.2.2 i h1 h2 h3).1)
  have e : Lifted x a b c = Rl (webOf (um p0) ⟨_, F⟩) ⟨_, F⟩ ![a, b, c] := Set.ext fun p => ⟨fun h => fig_of ti h0 h F, fun h => of_fig ti h0 F h⟩
  have E : ∀ i j, Ed (um p0) i j ↔ i ≠ j ∧ IsFace x {i, j} := fun i j => and_congr Iff.rfl (((face_iff x _).trans ((comb_iff x p0).1 h0.1.2 _)).symm)
  refine ⟨(E0 (webOf (um p0) ⟨_, F⟩) ![a, b, c]).ncard, ?_, by rw [e]; exact lifted_homeo K ⟨p0, fig_of ti h0 h0 F⟩⟩
  have tri : ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 I)).ncard = 3 := Set.ncard_eq_three.2 ⟨_, _, _, by simp [ab, ac, bc, ab.symm, ac.symm, bc.symm], by simp [ab, ac, bc, ab.symm, ac.symm, bc.symm], by simp [ab, ac, bc, ab.symm, ac.symm, bc.symm], rfl⟩
  have dj : Disjoint (E0 (webOf (um p0) ⟨_, F⟩) ![a, b, c]) ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 I)) := by
    rw [Set.disjoint_left]
    intro z hz ht
    have a0 : ¬ (∀ d, a ≠ ![a, b, c] d) := fun q => q 0 rfl
    have b0 : ¬ (∀ d, b ≠ ![a, b, c] d) := fun q => q 1 rfl
    have c0 : ¬ (∀ d, c ≠ ![a, b, c] d) := fun q => q 2 rfl
    rcases ht with rfl | rfl | rfl
    · exact (e0_iff.1 hz).2.elim a0 b0
    · exact (e0_iff.1 hz).2.elim b0 c0
    · exact (e0_iff.1 hz).2.elim a0 c0
  have un : edges x = E0 (webOf (um p0) ⟨_, F⟩) ![a, b, c] ∪ {s(a, b), s(b, c), s(a, c)} := by
    have A01 := (E a b).1 (K.adj 0 1 (by decide))
    have A12 := (E b c).1 (K.adj 1 2 (by decide))
    have A02 := (E a c).1 (K.adj 0 2 (by decide))
    ext z
    constructor
    · rintro ⟨i, j, rfl, h⟩
      by_cases q : (∀ d, i ≠ ![a, b, c] d) ∨ ∀ d, j ≠ ![a, b, c] d
      · exact Or.inl (e0_iff.2 ⟨(E i j).2 h, q⟩)
      · push Not at q
        obtain ⟨⟨d, hd⟩, d', hd'⟩ := q
        right
        have ij := h.1
        subst hd hd'
        fin_cases d <;> fin_cases d' <;> simp at ij ⊢
    · rintro (h | h)
      · obtain ⟨i, j, rfl, h, _⟩ := h
        exact ⟨i, j, rfl, (E i j).1 h⟩
      · rcases h with rfl | rfl | rfl
        exacts [⟨a, b, rfl, A01⟩, ⟨b, c, rfl, A12⟩, ⟨a, c, rfl, A02⟩]
  rw [un, Set.ncard_union_eq dj (Set.toFinite _) (Set.toFinite _), tri]

end LiftLemma
