/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.RestrictionExamples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem B, with the fibres (`restriction_fibres`), realizes each regular map f : S → T of non-empty basic sets: Ψ(res c) = f(Θ c) with Θ, Ψ regular in both directions, and Θ carries the fibre of res over c to the fibre of f over Ψ c. Apply it to four maps.
(a) z ↦ z^k on the unit circle: a number of modulus 1 has exactly k roots of order k, all of modulus 1. A continuous choice of a completion would be a continuous k-th root on the circle, and there is none for k ≥ 2 (`no_root`).
(b) z ↦ z^k on the plane: 0 has one root of order k, and each other number has k.
(c) (x, y) ↦ (x, xy): the fibre of (a, b) is the point (a, b/a) for a ≠ 0, empty for a = 0 ≠ b, and the line x = 0 for a = b = 0.
(d) The projection A × T → T: each fibre is A.

=== FIDELITY
Paper: Example 6.1. The printed text is in `CORRESPONDENCE.md`.
Lean: (a) `covering_map_example`, (b) `branched_map_example`, (c) `jump_map_example`, (d) `product_map_example`. Each states the restriction map by its formula in the coordinates Θ of M(P) and Ψ of M(G), which are regular in both directions, and then the fibres.
These are the statements of RestrictionExamples.lean with the map named; k ≥ 1 is allowed, and k ≥ 2 is a hypothesis only where it is needed. A × T is the set of the points of ℝ^(n+m) whose first n coordinates are in A and whose last m are in T.
`cx y` is the complex number y_0 + i y_1. A completion of the shape c is an element c' of M(P) with ρ c' = c.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `covering_map_example`, `branched_map_example`, `jump_map_example`, `product_map_example` SAME.

=== STATEMENTS
`covering_map_example` `branched_map_example` `jump_map_example` `product_map_example`
-/

open MarkedFacets.Challenge MvPolynomial

namespace MarkedFacets.Marked

/-- **Example (a), `f(z) = z^k` on the unit circle.** Let `d ≥ 5` and `k ≥ 1`. There is a `d`-polytope `P` with a marked facet of the type of `G` whose restriction map is `z ↦ z^k` in coordinates `Θ`, `Ψ` with values in the unit circle that are
regular in both directions. Each shape of the facet has exactly `k` completions, and for `k ≥ 2` there is no continuous choice of one completion for each shape. -/
theorem covering_map_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ circle) (Ψ : ShapeSpace G ≃ₜ circle),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, cx (Ψ (ρ c)).1 = cx (Θ c).1 ^ k) ∧ (∀ c, Nat.card {c' // ρ c' = c} = k) ∧
      (2 ≤ k → ¬ ∃ s : ShapeSpace G → ShapeSpace P, Continuous s ∧ ∀ c, ρ (s c) = c) := by
  let f : circle → circle := fun y => ⟨pt (cx y.1 ^ k), by rw [mem_circle, cx_pt, norm_pow, (mem_circle _).1 y.2, one_pow]⟩
  have ne : circle.Nonempty := ⟨pt 1, by rw [mem_circle, cx_pt, norm_one]⟩
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5⟩ := restriction_fibres hd circle_basic ne circle_basic ne f fun i => power_regular k circle i
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Θ, Ψ, h1, h2, h3, fun c => by rw [h4]; rfl, fun c => ?_, fun k2 ⟨s, cs, hs⟩ => ?_⟩
  · obtain ⟨E⟩ := h5 c
    have w1 : ‖cx (Ψ c).1‖ = 1 := (mem_circle _).1 (Ψ c).2
    rw [Nat.card_congr E.toEquiv, ← card_roots (by omega : 0 < k) (w := cx (Ψ c).1) fun q => by rw [q, norm_zero] at w1; exact zero_ne_one w1]
    refine Nat.card_congr ⟨fun y => ⟨cx y.1.1, ?_⟩, fun z => ⟨⟨pt z.1, ?_⟩, ?_⟩, fun y => ?_, fun z => rfl⟩
    · have := congrArg (fun y => cx y.1) y.2; exact this
    · rw [mem_circle, cx_pt]
      have := congrArg norm z.2
      rw [norm_pow, w1] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
    · refine Subtype.ext ?_
      show pt (cx (pt z.1) ^ k) = _
      rw [cx_pt, z.2, pt_cx]
    · exact Subtype.ext (Subtype.ext (pt_cx _))
  · refine no_root k2 (fun y => cx (Θ (s (Ψ.symm y))).1) (cx_continuous.comp (continuous_subtype_val.comp (Θ.continuous.comp (cs.comp Ψ.symm.continuous)))) fun y => ?_
    have := h4 (s (Ψ.symm y))
    rw [hs, Ψ.apply_symm_apply] at this
    have := congrArg (fun y => cx y.1) this
    exact this.symm

/-- **Example (b), `f(z) = z^k` on the plane.** One shape `c0` of the facet has exactly one completion, and each other shape has exactly `k`. -/
theorem branched_map_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ plane) (Ψ : ShapeSpace G ≃ₜ plane) (c0 : ShapeSpace G),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, cx (Ψ (ρ c)).1 = cx (Θ c).1 ^ k) ∧ Nat.card {c' // ρ c' = c0} = 1 ∧ ∀ c, c ≠ c0 → Nat.card {c' // ρ c' = c} = k := by
  let f : plane → plane := fun y => ⟨pt (cx y.1 ^ k), trivial⟩
  have ne : plane.Nonempty := ⟨0, trivial⟩
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5⟩ := restriction_fibres hd plane_basic ne plane_basic ne f fun i => power_regular k plane i
  have E : ∀ c, Nat.card {c' // ρ c' = c} = Nat.card {z : ℂ // z ^ k = cx (Ψ c).1} := fun c => by
    obtain ⟨E⟩ := h5 c
    refine (Nat.card_congr E.toEquiv).trans (Nat.card_congr ⟨fun y => ⟨cx y.1.1, ?_⟩, fun z => ⟨⟨pt z.1, trivial⟩, ?_⟩, fun y => ?_, fun z => rfl⟩)
    · have := congrArg (fun y => cx y.1) y.2; exact this
    · refine Subtype.ext ?_
      show pt (cx (pt z.1) ^ k) = _
      rw [cx_pt, z.2, pt_cx]
    · exact Subtype.ext (Subtype.ext (pt_cx _))
  have z0 : cx (0 : Fin 2 → ℝ) = 0 := rfl
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Θ, Ψ, Ψ.symm ⟨0, trivial⟩, h1, h2, h3, fun c => by rw [h4]; rfl, ?_, fun c hc => ?_⟩
  · rw [E, Ψ.apply_symm_apply, z0]
    have : Unique {z : ℂ // z ^ k = 0} := ⟨⟨⟨0, zero_pow (by omega)⟩⟩, fun z => Subtype.ext (pow_eq_zero_iff (by omega) |>.1 z.2)⟩
    exact Nat.card_unique
  · rw [E]
    refine card_roots (by omega) fun q => hc ?_
    rw [← Ψ.symm_apply_apply c]; congr 1
    exact Subtype.ext (cx_inj q)

/-- **Example (c), `f(x, y) = (x, xy)` on the plane.** The completions of the shape with the parameters `(a, b)` are one point for `a ≠ 0`, none for `a = 0 ≠ b`, and a line for `a = b = 0`. -/
theorem jump_map_example {d : ℕ} (hd : 5 ≤ d) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ plane) (Ψ : ShapeSpace G ≃ₜ plane),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, (Ψ (ρ c)).1 0 = (Θ c).1 0 ∧ (Ψ (ρ c)).1 1 = (Θ c).1 0 * (Θ c).1 1) ∧ (∀ c, (Ψ c).1 0 ≠ 0 → ∃! c', ρ c' = c) ∧ (∀ c, (Ψ c).1 0 = 0 → (Ψ c).1 1 ≠ 0 → ¬ ∃ c', ρ c' = c) ∧
      ∀ c, (Ψ c).1 0 = 0 → (Ψ c).1 1 = 0 → Nonempty ({c' // ρ c' = c} ≃ₜ ℝ) := by
  let f : plane → plane := fun y => ⟨![y.1 0, y.1 0 * y.1 1], trivial⟩
  have ne : plane.Nonempty := ⟨0, trivial⟩
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5⟩ := restriction_fibres hd plane_basic ne plane_basic ne f (fun i => by
    fin_cases i
    · exact ⟨X 0, 1, fun y => ⟨by simp, by simp [f]⟩⟩
    · exact ⟨X 0 * X 1, 1, fun y => ⟨by simp, by simp [f]⟩⟩)
  have fe : ∀ (y z : plane), f y = z ↔ y.1 0 = z.1 0 ∧ y.1 0 * y.1 1 = z.1 1 := fun y z => by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩; refine Subtype.ext (funext fun i => ?_); fin_cases i; exacts [a, b]
  have re : ∀ c' c, ρ c' = c ↔ (Θ c').1 0 = (Ψ c).1 0 ∧ (Θ c').1 0 * (Θ c').1 1 = (Ψ c).1 1 := fun c' c => by rw [← fe, ← h4]; exact Ψ.injective.eq_iff.symm
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Θ, Ψ, h1, h2, h3, fun c => by rw [h4]; exact ⟨rfl, rfl⟩, fun c hc => ⟨Θ.symm ⟨![(Ψ c).1 0, (Ψ c).1 1 / (Ψ c).1 0], trivial⟩, ?_, fun c' hc' => ?_⟩, fun c h0 h1' => ?_, fun c h0 h1' => ?_⟩
  · refine (re _ _).2 ?_
    rw [Θ.apply_symm_apply]; exact ⟨rfl, mul_div_cancel₀ _ hc⟩
  · obtain ⟨a, b⟩ := (re _ _).1 hc'
    rw [Homeomorph.eq_symm_apply]
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact a
    · show (Θ c').1 1 = (Ψ c).1 1 / (Ψ c).1 0
      rw [eq_div_iff hc, ← b, a, mul_comm]
  · rintro ⟨c', hc'⟩
    obtain ⟨a, b⟩ := (re _ _).1 hc'
    rw [h0] at a; rw [a, zero_mul] at b; exact h1' b.symm
  · obtain ⟨E⟩ := h5 c
    refine ⟨E.trans ⟨⟨fun y => y.1.1 1, fun t => ⟨⟨![0, t], trivial⟩, (fe _ _).2 ⟨h0.symm, by rw [h1']; exact zero_mul t⟩⟩, fun y => ?_, fun t => rfl⟩, ?_, ?_⟩⟩
    · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      fin_cases i
      · exact (((fe _ _).1 y.2).1.trans h0).symm
      · rfl
    · exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
      fin_cases i
      · exact continuous_const
      · exact continuous_id

/-- **Example (d), the projection `A × T → T`.** For non-empty basic sets `A` and `T` the completions of each shape of the facet form a space homeomorphic to `A`. -/
theorem product_map_example {d : ℕ} (hd : 5 ≤ d) {n m : ℕ} {A : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)} (hA : IsBasic A) (nA : A.Nonempty) (hT : IsBasic T) (nT : T.Nonempty) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G)
      (Θ : ShapeSpace P ≃ₜ {y : Fin (n + m) → ℝ | (fun i => y (Fin.castAdd m i)) ∈ A ∧ (fun j => y (Fin.natAdd n j)) ∈ T}) (Ψ : ShapeSpace G ≃ₜ T),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c j, (Ψ (ρ c)).1 j = (Θ c).1 (Fin.natAdd n j)) ∧ ∀ c, Nonempty ({c' // ρ c' = c} ≃ₜ A) := by
  classical
  let S : Set (Fin (n + m) → ℝ) := {y | (fun i => y (Fin.castAdd m i)) ∈ A ∧ (fun j => y (Fin.natAdd n j)) ∈ T}
  have hS : IsBasic S := by
    obtain ⟨E, H, rfl⟩ := hA
    obtain ⟨E', H', rfl⟩ := hT
    refine ⟨E.image (rename (Fin.castAdd m)) ∪ E'.image (rename (Fin.natAdd n)), H.image (rename (Fin.castAdd m)) ∪ H'.image (rename (Fin.natAdd n)), ?_⟩
    ext y
    simp only [S, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image, or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, aeval_rename]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  obtain ⟨a0, ha0⟩ := nA
  obtain ⟨t0, ht0⟩ := id nT
  let f : S → T := fun y => ⟨fun j => y.1 (Fin.natAdd n j), y.2.2⟩
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5⟩ := restriction_fibres hd hS ⟨Fin.append a0 t0, by simp only [S, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]; exact ⟨ha0, ht0⟩⟩ hT nT f
    fun j => ⟨X (Fin.natAdd n j), 1, fun y => ⟨by simp, by simp [f]⟩⟩
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Θ, Ψ, h1, h2, h3, fun c j => by rw [h4], fun c => ?_⟩
  obtain ⟨E⟩ := h5 c
  refine ⟨E.trans ⟨⟨fun y => ⟨fun i => y.1.1 (Fin.castAdd m i), y.1.2.1⟩, fun a => ⟨⟨Fin.append a.1 (Ψ c).1, ?_⟩, ?_⟩, fun y => ?_, fun a => ?_⟩, ?_, ?_⟩⟩
  · simp only [S, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]; exact ⟨a.2, (Ψ c).2⟩
  · exact Subtype.ext (funext fun j => Fin.append_right _ _ _)
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    refine Fin.addCases (fun i => Fin.append_left _ _ _) (fun j => ?_) i
    refine (Fin.append_right _ _ _).trans ?_
    have := y.2
    exact (congrFun (congrArg Subtype.val this) j).symm
  · exact Subtype.ext (funext fun i => Fin.append_left _ _ _)
  · exact Continuous.subtype_mk (continuous_pi fun i => (continuous_apply (Fin.castAdd m i)).comp (show Continuous fun y : {y : S // f y = Ψ c} => y.1.1 from continuous_subtype_val.comp continuous_subtype_val)) _
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_subtype_val
    · simp only [Fin.append_right]; exact continuous_const

end MarkedFacets.Marked
