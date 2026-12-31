/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Examples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 8.3: the joint classes in a family do not decide whether it is realized

Printed (Example 8.3): "The families for `k = 1` and `k = 2` pass through the same pairs of
tetrahedra, and only the second one is realized. So the set of the joint classes in a family does
not decide whether it is realized."

The family for `k` is `fam k` : over the circle, the pair `T₀, T₁(u_k, w_k)`, each tetrahedron
given by the four vectors `(1, x)` of `ℝ⁵` of its vertices, in order. No cited theorem.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `pairs_same`, `classes_same`, `joint_classes_same`, `only_second_realized` and `joint_classes_do_not_decide` SAME; `classes_do_not_decide` STRONGER.
-/

namespace MarkedFacets.TurnClasses

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples

/-- The family of Example 8.3 for `k`, over the circle. -/
noncomputable def fam (k : ℕ) (y : circle) : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ :=
  turnPair (re k y.1) (im k y.1)

/-- Two pairs of tetrahedra (as lists of vectors of `ℝ⁵`) have the same joint class: one linear
bijection takes each vector of the first to a positive multiple of the matching vector of the
second. -/
def SameClass (a b : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) : Prop :=
  ∃ (T : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) (κ : ∀ _ : Fin 2, Fin 4 → ℝ),
    ∀ j v, 0 < κ j v ∧ T (a j v) = κ j v • b j v

/-- The joint class of a pair: all pairs with the same joint class. -/
def jointClass (a : ∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) : Set (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) :=
  {b | SameClass a b}

/-- **Example 8.3.** Printed: "The families for `k = 1` and `k = 2` pass through the same pairs of
tetrahedra".

Hand proof. The member of the family for `k` at `y = u + iw` depends only on `y^k`, and is the
member for `k = 1` at `y^k`, which lies on the circle. So the pairs for `k = 2` are among those for
`k = 1`. Conversely each `z` of the circle has a square root `ζ` in `ℂ`, with `|ζ| = 1`, and the
member for `k = 2` at `ζ` is the member for `k = 1` at `z`.

Fidelity. "Pass through the same pairs" is read as equality of the two sets of values of the
families. A pair of tetrahedra is the ordered pair of the two lists of the vectors `(1, x)` of the
vertices in their order, so the equality is one of labelled pairs; it implies equality of the sets
of unlabelled pairs. -/
theorem pairs_same : Set.range (fam 1) = Set.range (fam 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq ((y.1 0 : ℂ) + Complex.I * (y.1 1 : ℂ)) two_pos
    have hy : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := y.2
    have nz : Complex.normSq ((y.1 0 : ℂ) + Complex.I * (y.1 1 : ℂ)) = 1 := by
      rw [mul_comm, Complex.normSq_add_mul_I]; exact hy
    have nζ : Complex.normSq ζ = 1 := by
      have h : Complex.normSq ζ ^ 2 = 1 := by rw [← map_pow, hζ, nz]
      nlinarith [Complex.normSq_nonneg ζ]
    have mem : ![ζ.re, ζ.im] ∈ circle := by
      show ζ.re ^ 2 + ζ.im ^ 2 = 1
      rw [Complex.normSq_apply] at nζ; nlinarith
    refine ⟨⟨_, mem⟩, ?_⟩
    have e : ((ζ.re : ℂ) + Complex.I * (ζ.im : ℂ)) = ζ := by rw [mul_comm]; exact Complex.re_add_im ζ
    have h2r : re 2 ![ζ.re, ζ.im] = y.1 0 := by
      simp only [re, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e, hζ]; simp
    have h2i : im 2 ![ζ.re, ζ.im] = y.1 1 := by
      simp only [im, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e, hζ]; simp
    show turnPair (re 2 ![ζ.re, ζ.im]) (im 2 ![ζ.re, ζ.im]) = turnPair (re 1 y.1) (im 1 y.1)
    rw [h2r, h2i, re_one, im_one]
  · rintro _ ⟨y, rfl⟩
    have mem : ![re 2 y.1, im 2 y.1] ∈ circle := pow_circle y.2 2
    refine ⟨⟨_, mem⟩, ?_⟩
    show turnPair (re 1 ![re 2 y.1, im 2 y.1]) (im 1 ![re 2 y.1, im 2 y.1]) = turnPair (re 2 y.1) (im 2 y.1)
    rw [re_one, im_one]; rfl

/-- **Example 8.3.** Printed: "the set of the joint classes in a family", the same for the two
families, for every notion of class `c` of a pair of tetrahedra.

Hand proof. The image under `c` of two equal sets is the same set.

Fidelity. `c` is any function of the labelled pair; the joint class is one such function
(`joint_classes_same`). -/
theorem classes_same {C : Type*} (c : (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) → C) :
    Set.range (c ∘ fam 1) = Set.range (c ∘ fam 2) := by
  rw [Set.range_comp, Set.range_comp, pairs_same]

/-- **Example 8.3.** Printed: the two families have the same "set of the joint classes".

Hand proof. `classes_same` for the function that gives the joint class.

Fidelity. The joint class of a pair is the set of the pairs that one linear bijection of `ℝ⁵`
reaches from it, with positive factors at all vertices (`SameClass`), as for `SameJointClass` of the
file `Examples`, here for the lists of vectors of `ℝ⁵` themselves. -/
theorem joint_classes_same : Set.range (jointClass ∘ fam 1) = Set.range (jointClass ∘ fam 2) :=
  classes_same jointClass

/-- **Example 8.3.** Printed: "and only the second one is realized".

Hand proof. `turns_realized_iff`: the family for `k` is realized if and only if `k` is even.

Fidelity. "Realized" is `IsRealized` over the circle (Definition 1.5). -/
theorem only_second_realized : ¬ IsRealized (S := circle) (fam 1) ∧ IsRealized (S := circle) (fam 2) :=
  ⟨(turns_realized_iff 1).not.2 (by decide), (turns_realized_iff 2).2 even_two⟩

/-- **Example 8.3.** Printed: "So the set of the joint classes in a family does not decide whether it
is realized."

Hand proof. Suppose that a property `Φ` of sets of classes holds for the set of the classes of each
of the two families exactly when that family is realized. The two sets are equal (`classes_same`),
so the first family is realized if and only if the second one is. This contradicts
`only_second_realized`.

Fidelity. "Does not decide" is: no property of the set of the classes is equivalent to being
realized, already on the two families for `k = 1` and `k = 2`. The statement holds for every notion
of class `c`, hence for the joint class (`joint_classes_do_not_decide`). -/
theorem classes_do_not_decide {C : Type*} (c : (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ) → C) :
    ¬ ∃ Φ : Set C → Prop, ∀ k ∈ ({1, 2} : Set ℕ),
      (IsRealized (S := circle) (fam k) ↔ Φ (Set.range (c ∘ fam k))) := by
  rintro ⟨Φ, h⟩
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  rw [classes_same c] at h1
  exact only_second_realized.1 (h1.2 (h2.1 only_second_realized.2))

/-- **Example 8.3.** Printed: "So the set of the joint classes in a family does not decide whether it
is realized."

Hand proof. `classes_do_not_decide` for the joint class.

Fidelity. As for `classes_do_not_decide` and `joint_classes_same`. -/
theorem joint_classes_do_not_decide :
    ¬ ∃ Φ : Set (Set (∀ _ : Fin 2, Fin 4 → Fin 5 → ℝ)) → Prop, ∀ k ∈ ({1, 2} : Set ℕ),
      (IsRealized (S := circle) (fam k) ↔ Φ (Set.range (jointClass ∘ fam k))) :=
  classes_do_not_decide jointClass

end MarkedFacets.TurnClasses
