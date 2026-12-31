/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowNearB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file holds three tools for the choice of the numbers of the further columns.

inj_choice. Let n be the number of the indices. Take in each S i a finite set t i of exactly n elements. For a non-empty set s of indices the union of the sets t i, i in s, has at least n elements, so at least as many as s. By Hall's theorem there is an injective choice with f i in t i.

LL_cont3. LL b (y) is a polynomial in the coordinates of y divided by a number that depends on b only and is not 0.

lamt_cont. For a vector v the number (p_i + c(p)_i hz)(v) is a sum and a product of functions that are continuous at p'. At the vector of the first coordinate it is p'_i of that vector, because hz is 0 there, and this is positive by hypothesis. Each coordinate of lamt is a quotient of two such numbers with this one as the denominator, so it is continuous at p'.

=== STATEMENTS
* inj_choice : Let S_i, i in a finite set, be infinite sets. There is an injective function f with f(i) in S_i for all i.
* LL_cont3 : If the coordinate number 4 of the first part of b is not 0, then LL b is a continuous function of its three arguments.
* lamt_cont : If c is continuous at a list p' of linear forms, and each form of the list is positive at the vector with the first coordinate 1 and the other coordinates 0, then the map lamt with the correction c is continuous at p'.
-/

/-! # Marked facet steps: window near c

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

/-- one element from each of finitely many infinite sets, all different -/
theorem inj_choice {ι A : Type} [Finite ι] {S : ι → Set A} (h : ∀ i, (S i).Infinite) : ∃ f : ι → A, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  haveI := Fintype.ofFinite ι
  choose t h1 h2 using fun i => (h i).exists_subset_card_eq (Fintype.card ι)
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    rcases s.eq_empty_or_nonempty with q | ⟨i, hi⟩
    · subst q; simp
    · calc s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ = (t i).card := (h2 i).symm
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi)
  exact ⟨f, hf, fun i => h1 i (hm i)⟩

section pins

variable {r : ℕ} {I V : Type}

theorem LL_cont3 {b : FF r} (h : b.1 4 ≠ 0) : Continuous fun y : ℝ × ℝ × (Fin r → ℝ) => LL b y.1 y.2.1 y.2.2 := by
  unfold LL
  refine Continuous.div ?_ continuous_const fun _ => h
  fun_prop

end pins

section last

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}

/-- λ~ is continuous at the points p with positive coefficients at c -/
theorem lamt_cont {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p' : I → E →L[ℝ] ℝ} (hc : ContinuousAt c p') (hp : ∀ i, 0 < p' i (B.symm (1, 0, 0))) : ContinuousAt (lamt B c) p' := by
  refine continuousAt_pi.2 fun i => ?_
  have cv : ∀ v : E, ContinuousAt (fun p : I → E →L[ℝ] ℝ => (p i + c p i • hz B) v) p' := fun v => by
    have a : ContinuousAt (fun p : I → E →L[ℝ] ℝ => p i v) p' := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (continuous_apply i)).continuousAt
    exact a.add (((continuousAt_pi.1 hc) i).mul continuousAt_const)
  have ne : (p' i + c p' i • hz B) (B.symm (1, 0, 0)) ≠ 0 := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hz_app]; simpa using (hp i).ne'
  refine ContinuousAt.prodMk (ContinuousAt.prodMk (continuousAt_pi.2 fun k => ?_) (continuousAt_pi.2 fun j => ?_)) ?_
  · exact (cv _).div (cv _) ne
  · exact (cv _).div (cv _) ne
  · exact (cv _).div (cv _) ne

end last

end PaperM
