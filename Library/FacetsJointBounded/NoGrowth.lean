/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.WhichLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

No growth of the facets for m >= 3.
ratio: if l_i = r l_k on F_j then l_i - r l_k = m l_j; F_i gives m < 0 and F_k gives m > 0.
no_growth: l_i o T vanishes on G i, so l_i o T = m_i l_i with m_i > 0. Let M, m be the largest and the smallest value of l_i / l_k on the vertices of g j, at the vertices v+, v-. On G j all values are strictly between m and M. At v+: m_i l_i(G) = M m_k l_k(G) and l_i(G) < M l_k(G), so m_i > m_k. At v-: m_i < m_k. Contradiction.

Notes on the statements. The labels of the vertices are kept by the linear map. The two families have the same index types, which is the case of a copy c + r (F - c). For m = 2 the statement is false (one linear map makes the growth).

=== STATEMENTS
* form_uniq : No growth of the facets for m >= 3.
-/

/-! # Facets joint bounded: no growth

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedVariables false

namespace PT4.Mf

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf

/-- a form that vanishes on four independent directions of the hyperplane n = 0 is a multiple of n -/
theorem form_uniq {W : Type} {x : W → EV 5} (rk : 4 ≤ finrank ℝ (Submodule.span ℝ (Set.range x))) {n f z : EV 5} (hn : ∀ v, n ⬝ᵥ x v = 0) (hf : ∀ v, f ⬝ᵥ x v = 0) (hz : n ⬝ᵥ z ≠ 0) : ∀ y, f ⬝ᵥ y = f ⬝ᵥ z / n ⬝ᵥ z * n ⬝ᵥ y := fun y => by
  have le : ∀ m : EV 5, (∀ v, m ⬝ᵥ x v = 0) → Submodule.span ℝ (Set.range x) ≤ LinearMap.ker (vd m) := fun m h => Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h v)
  have lt : finrank ℝ (LinearMap.ker (vd n)) < finrank ℝ (EV 5) := Submodule.finrank_lt fun q => hz (LinearMap.mem_ker.1 (q ▸ Submodule.mem_top : z ∈ LinearMap.ker (vd n)))
  have e5 : finrank ℝ (EV 5) = 5 := by simp
  have eq := Submodule.eq_of_le_of_finrank_le (le n hn) (by omega)
  have mm : y - (n ⬝ᵥ y / n ⬝ᵥ z) • z ∈ Submodule.span ℝ (Set.range x) := by
    rw [eq]; show n ⬝ᵥ (y - (n ⬝ᵥ y / n ⬝ᵥ z) • z) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
  have : f ⬝ᵥ (y - (n ⬝ᵥ y / n ⬝ᵥ z) • z) = 0 := le f hf mm
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]; ring

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g G : ∀ j, V j → EV 5} {l : J → EV 5}

end PT4.Mf
