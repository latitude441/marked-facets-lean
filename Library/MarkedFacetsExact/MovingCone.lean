/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity
public import Library.CutLemma.ConvexSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

`ins_pos`: let p be the sum of the c_v x_v with c_v > 0, and let a form m other than 0 be >= 0 on all x_v. Then m(p) >= 0, and m(p) = 0 only if m is 0 on all x_v. The x_v span the space, so m would be 0.
`ins_forms`: if all facet forms are positive at p, they are >= 0 at p - e (sum of the x_v) for a small e > 0. So this vector is in the cone, p is a sum of the x_v with positive coefficients, and `ins_pos` applies.

=== STATEMENTS
* `ins_pos`: a sum of vectors that span the space, with positive coefficients, is an inner point of their cone.
* `ins_forms`: a point where all facet forms are positive is an inner point.
-/

/-! # Marked facets exact: moving cone

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

section

variable {n : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV n} {l : Φ → EV n}

theorem ins_pos (sp : Submodule.span ℝ (Set.range x) = ⊤) {c : V → ℝ} (c0 : ∀ v, 0 < c v) : Ins x (∑ v, c v • x v) := fun m m0 hm => by
  have t0 : ∀ v, 0 ≤ m ⬝ᵥ (c v • x v) := fun v => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 v).le (hm v)
  rw [dotProduct_sum]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun v _ => t0 v) fun q => m0 ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => t0 v).1 q.symm
  have z' : ∀ v, m ⬝ᵥ x v = 0 := fun v => by
    have := z v (mem_univ v); rw [dotProduct_smul, smul_eq_mul] at this; exact (mul_eq_zero.1 this).resolve_left (c0 v).ne'
  refine dotProduct_eq _ _ fun u => ?_
  have hu : u ∈ Submodule.span ℝ (Set.range x) := sp ▸ Submodule.mem_top
  rw [zero_dotProduct]
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨v, rfl⟩ := hu; exact z' v
  | zero => rw [dotProduct_zero]
  | add a b _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
  | smul t a _ h1 => rw [dotProduct_smul, h1, smul_zero]

/-- a point where all facet forms are positive is an inner point -/
theorem ins_forms (P : Pol x l) {p : EV n} (h : ∀ f, 0 < l f ⬝ᵥ p) : Ins x p := by
  -- p - e * (sum of the rays) is still in the cone
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ f, 0 ≤ l f ⬝ᵥ (p - e • ∑ v, x v) := by
    obtain ⟨e, -, e0, he⟩ := small_F (S := Unit) (F := Set.univ) (PT4.Jl.univ_cls Unit) (ι := Φ) (a := fun f _ => l f ⬝ᵥ p) (b := fun f _ => l f ⬝ᵥ ∑ v, x v) (fun _ => trivial) (fun _ => trivial) fun f _ => h f
    refine ⟨e (), e0 (), fun f => ?_⟩
    have h1 := he f ()
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (l f ⬝ᵥ ∑ v, x v)) (e0 ()).le
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
  obtain ⟨c, c0, hc⟩ := P.comp _ he
  have : p = ∑ v, (e + c v) • x v := by
    simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hc]; abel
  rw [this]; exact ins_pos (pol_span P) fun v => by have := c0 v; linarith

end

end PT4.Cbf
