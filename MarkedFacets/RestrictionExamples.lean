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
# Hand proof and fidelity statement

=== HAND PROOF
Theorem B realizes each regular map f : S → T of non-empty basic sets as a restriction map, and the homeomorphisms carry the fibres of the restriction map to the fibres of f (`restriction_fibres`). Apply it to four maps.
z ↦ z^k on the unit circle: each number of modulus 1 has exactly k roots of order k, all of modulus 1. A continuous section s would be a continuous k-th root on the circle; then z ↦ s(z^k)/z has values in the finite set of the k-th roots of unity, so it is constant,
and s(z^k) = ζz for all z; two different z with the same power give a contradiction for k ≥ 2.
z ↦ z^k on the plane: the fibre of 0 has one point, and each other fibre has k points.
(x, y) ↦ (x, xy) on the plane: the fibre of (a, b) is one point for a ≠ 0, empty for a = 0 ≠ b, and a line for a = b = 0.
The projection A × T → T: each fibre is A.

=== FIDELITY
Paper: Example 6.1. The printed text is in `CORRESPONDENCE.md`.Lean: (a) `covering_example`, (b) `branched_example`, (c) `jump_example`, (d) `product_example`.
`IsMarkedPair G P e ρ`: P is a d-polytope with a marked facet e of the type of the polytope G, and ρ is the restriction map in the sense of Challenge.lean. In (a) the shape spaces are homeomorphic to the circle x² + y² = 1, and in (b), (c) to the plane.
Fibres are subspaces of the shape space of P. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `restriction_fibres` SAME: Theorem B (existence, d ≥ 5) with the fibres. `covering_example`, `branched_example`, `jump_example` and `product_example` WEAKER: they give the fibres, but do not name the map. The theorems of `RestrictionMapExamples.lean` name it.

=== STATEMENTS
`restriction_fibres` `plane_basic` `circle_basic` `cx_inj` `cx_pt` `pt_cx` `pt_continuous` `cx_continuous` `power_poly` `power_regular` `mem_circle` `card_roots` `no_root` `covering_example` `branched_example` `jump_example` `product_example`
-/

open MarkedFacets.Challenge MvPolynomial

namespace MarkedFacets.Marked

/-- A `d`-polytope `P` with a marked facet `e` of the type of `G`, whose restriction map is `ρ`. -/
structure IsMarkedPair {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) : Prop where
  face : IsPolytope G
  whole : IsPolytope P
  facet : IsFacet P (Set.range e)
  restriction : IsRestrictionMap G P e ρ

/-- The restriction map of Theorem B with its fibres: over the class `c` the classes of the completions form a space that is homeomorphic to the fibre of `f`. -/
theorem restriction_fibres {d : ℕ} (hd : 5 ≤ d) {n m : ℕ} {S : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)} (hS : IsBasic S) (nS : S.Nonempty) (hT : IsBasic T) (nT : T.Nonempty) (f : S → T) (hf : IsRegularMap f) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace G ≃ₜ T) (ρ : ShapeSpace P → ShapeSpace G),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, Ψ (ρ c) = f (Θ c)) ∧ ∀ c, Nonempty ({c' // ρ c' = c} ≃ₜ {y // f y = Ψ c}) := by
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5, h6, h7⟩ := Solution.theorem_B.1 d hd n m S T hS nS hT nT f hf
  refine ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, ⟨h1, h2, h3, h4⟩, h5, h6, h7, fun c => ⟨Θ.subtype fun c' => ?_⟩⟩
  rw [← h7]; exact Ψ.injective.eq_iff.symm

/-- the plane as a set of points -/
def plane : Set (Fin 2 → ℝ) := Set.univ

theorem plane_basic : IsBasic plane := ⟨∅, ∅, by ext; simp [plane]⟩

/-- the unit circle -/
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}

theorem circle_basic : IsBasic circle := ⟨{X 0 ^ 2 + X 1 ^ 2 - 1}, ∅, by ext y; simp [circle, sub_eq_zero]⟩

/-- the complex number of a point -/
def cx (y : Fin 2 → ℝ) : ℂ := ⟨y 0, y 1⟩

theorem cx_inj : Function.Injective cx := fun y z h => by
  funext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- the point of a complex number -/
def pt (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

theorem cx_pt (z : ℂ) : cx (pt z) = z := rfl

theorem pt_cx (y : Fin 2 → ℝ) : pt (cx y) = y := by funext i; fin_cases i <;> rfl

theorem pt_continuous : Continuous pt := continuous_pi fun i => by fin_cases i; exacts [Complex.continuous_re, Complex.continuous_im]

theorem cx_continuous : Continuous cx := by
  have : cx = fun y => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by funext y; apply Complex.ext <;> simp [cx]
  rw [this]; fun_prop

/-- the polynomials of the real and imaginary parts of `z^k` -/
theorem power_poly (k : ℕ) : ∃ p q : MvPolynomial (Fin 2) ℚ, ∀ y : Fin 2 → ℝ, cx y ^ k = ⟨aeval y p, aeval y q⟩ := by
  induction k with
  | zero => exact ⟨1, 0, fun y => by apply Complex.ext <;> simp⟩
  | succ k ih =>
    obtain ⟨p, q, h⟩ := ih
    refine ⟨p * X 0 - q * X 1, p * X 1 + q * X 0, fun y => ?_⟩
    rw [pow_succ, h]; apply Complex.ext <;> simp [cx]

theorem power_regular (k : ℕ) (S : Set (Fin 2 → ℝ)) (i : Fin 2) : IsRegularOn S fun y => pt (cx y.1 ^ k) i := by
  obtain ⟨p, q, h⟩ := power_poly k
  fin_cases i
  · exact ⟨p, 1, fun y => ⟨by simp, by simp [h, pt]⟩⟩
  · exact ⟨q, 1, fun y => ⟨by simp, by simp [h, pt]⟩⟩

theorem mem_circle (y : Fin 2 → ℝ) : y ∈ circle ↔ ‖cx y‖ = 1 := by
  have : ‖cx y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; show y 0 * y 0 + y 1 * y 1 = _; ring
  constructor
  · intro h; have h' : y 0 ^ 2 + y 1 ^ 2 = 1 := h
    rw [h'] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · intro h; rw [h, one_pow] at this; exact this.symm

/-- the number of the `k`-th roots of a number that is not zero -/
theorem card_roots {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w ≠ 0) : Nat.card {z : ℂ // z ^ k = w} = k := by
  have hk' : k ≠ 0 := hk.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w hk
  classical
  have h := (Complex.isPrimitiveRoot_exp k hk').card_nthRoots w
  rw [ite_eq_left ⟨a, ha⟩] at h
  have nd := (Complex.isPrimitiveRoot_exp k hk').nthRoots_nodup hw
  have e : ∀ z : ℂ, z ^ k = w ↔ z ∈ (Polynomial.nthRoots k w).toFinset := fun z => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup nd, h]

/-- there is no continuous `k`-th root on the unit circle, `k ≥ 2` -/
theorem no_root {k : ℕ} (hk : 2 ≤ k) (s : circle → ℂ) (cs : Continuous s) (h : ∀ y, s y ^ k = cx y.1) : False := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let γ : ℝ → circle := fun t => ⟨pt (Complex.exp (t * Complex.I)), by rw [mem_circle, cx_pt]; exact Complex.norm_exp_ofReal_mul_I t⟩
  have cγ : Continuous γ := Continuous.subtype_mk (pt_continuous.comp (by fun_prop)) _
  let g : ℝ → ℂ := fun t => s (γ t) * Complex.exp (-(t * Complex.I) / k)
  have cg : Continuous g := (cs.comp cγ).mul (by fun_prop)
  have gk : ∀ t, g t ^ k = 1 := fun t => by
    show (s (γ t) * Complex.exp (-(t * Complex.I) / k)) ^ k = 1
    rw [mul_pow, h, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk0]
    show Complex.exp (t * Complex.I) * _ = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  -- `g` has finitely many values, so it is constant
  have fin : (Set.range g).Finite := by
    refine ((Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet).subset ?_
    rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact gk t
  have const : g (2 * Real.pi) = g 0 := fin.countable.isTotallyDisconnected _ subset_rfl (isPreconnected_range cg) ⟨_, rfl⟩ ⟨_, rfl⟩
  have e1 : γ (2 * Real.pi) = γ 0 := Subtype.ext (by
    show pt _ = pt _; congr 1; push_cast; rw [Complex.exp_two_pi_mul_I]; simp)
  have s0 : s (γ 0) ≠ 0 := fun q => by have := h (γ 0); rw [q, zero_pow (by omega)] at this; have h2 := (mem_circle _).1 (γ 0).2; rw [← this, norm_zero] at h2; exact zero_ne_one h2
  have e2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) / k) = 1 := by
    have : s (γ (2 * Real.pi)) * Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) / k) = s (γ 0) * Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I) / k) := const
    rw [e1] at this
    have := mul_left_cancel₀ s0 this
    rw [this]; simp
  have pr := Complex.isPrimitiveRoot_exp k (by omega)
  have e3 : Complex.exp (2 * Real.pi * Complex.I / k) = 1 := by
    have := congrArg (·⁻¹) e2
    simp only [← Complex.exp_neg, inv_one] at this
    rw [← this]; congr 1; push_cast; ring
  rw [e3] at pr
  have := pr.eq_orderOf
  simp at this; omega

/-- **A facet with `k` completions of each shape, and no continuous choice.** Let `d ≥ 5` and `k ≥ 1`. There is a `d`-polytope `P` with a marked facet such that the shape space of `P` and the shape space of the facet are
circles, and each shape of the facet belongs to exactly `k` shapes of `P`. If `k ≥ 2`, there is no continuous map that chooses for each shape of the facet a shape of `P` with this facet. -/
theorem covering_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G),
      IsMarkedPair G P e ρ ∧ Nonempty (ShapeSpace P ≃ₜ circle) ∧ Nonempty (ShapeSpace G ≃ₜ circle) ∧ (∀ c, Nat.card {c' // ρ c' = c} = k) ∧
      (2 ≤ k → ¬ ∃ s : ShapeSpace G → ShapeSpace P, Continuous s ∧ ∀ c, ρ (s c) = c) := by
  let f : circle → circle := fun y => ⟨pt (cx y.1 ^ k), by rw [mem_circle, cx_pt, norm_pow, (mem_circle _).1 y.2, one_pow]⟩
  have ne : circle.Nonempty := ⟨pt 1, by rw [mem_circle, cx_pt, norm_one]⟩
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, ρ, h1, h2, h3, h4, h5⟩ := restriction_fibres hd circle_basic ne circle_basic ne f fun i => power_regular k circle i
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, h1, ⟨Θ⟩, ⟨Ψ⟩, fun c => ?_, fun k2 ⟨s, cs, hs⟩ => ?_⟩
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

/-- **A branched restriction map.** Let `d ≥ 5` and `k ≥ 1`. There is a `d`-polytope `P` with a marked facet such that both shape spaces are planes, one shape of the facet belongs to exactly one shape of `P`, and each other shape
of the facet belongs to exactly `k` shapes of `P`. -/
theorem branched_example {d : ℕ} (hd : 5 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (c0 : ShapeSpace G),
      IsMarkedPair G P e ρ ∧ Nonempty (ShapeSpace P ≃ₜ plane) ∧ Nonempty (ShapeSpace G ≃ₜ plane) ∧ Nat.card {c' // ρ c' = c0} = 1 ∧ ∀ c, c ≠ c0 → Nat.card {c' // ρ c' = c} = k := by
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
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Ψ.symm ⟨0, trivial⟩, h1, ⟨Θ⟩, ⟨Ψ⟩, ?_, fun c hc => ?_⟩
  · rw [E, Ψ.apply_symm_apply, z0]
    have : Unique {z : ℂ // z ^ k = 0} := ⟨⟨⟨0, zero_pow (by omega)⟩⟩, fun z => Subtype.ext (pow_eq_zero_iff (by omega) |>.1 z.2)⟩
    exact Nat.card_unique
  · rw [E]
    refine card_roots (by omega) fun q => hc ?_
    rw [← Ψ.symm_apply_apply c]; congr 1
    exact Subtype.ext (cx_inj q)

/-- **A jump of the dimension of the fibre.** Let `d ≥ 5`. There is a `d`-polytope `P` with a marked facet such that both shape spaces are planes, and the shapes of the facet are of three kinds, each of which occurs: some shapes
belong to exactly one shape of `P`, some shapes belong to no shape of `P`, and one shape belongs to a space of shapes of `P` that is a line. -/
theorem jump_example {d : ℕ} (hd : 5 ≤ d) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Θ : ShapeSpace P ≃ₜ plane) (Ψ : ShapeSpace G ≃ₜ plane),
      IsMarkedPair G P e ρ ∧ IsBiregular Θ ∧ IsBiregular Ψ ∧ (∀ c, (Ψ c).1 0 ≠ 0 → ∃! c', ρ c' = c) ∧ (∀ c, (Ψ c).1 0 = 0 → (Ψ c).1 1 ≠ 0 → ¬ ∃ c', ρ c' = c) ∧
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
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Θ, Ψ, h1, h2, h3, fun c hc => ⟨Θ.symm ⟨![(Ψ c).1 0, (Ψ c).1 1 / (Ψ c).1 0], trivial⟩, ?_, fun c' hc' => ?_⟩, fun c h0 h1' => ?_, fun c h0 h1' => ?_⟩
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

/-- **Each basic set is a space of completions.** Let `d ≥ 5`, and let `A` and `T` be non-empty basic sets. There is a `d`-polytope `P` with a marked facet such that the shape space of the facet is `T`, and for each shape of the
facet the shapes of `P` with this facet form a space homeomorphic to `A`. -/
theorem product_example {d : ℕ} (hd : 5 ≤ d) {n m : ℕ} {A : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)} (hA : IsBasic A) (nA : A.Nonempty) (hT : IsBasic T) (nT : T.Nonempty) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (ρ : ShapeSpace P → ShapeSpace G) (Ψ : ShapeSpace G ≃ₜ T),
      IsMarkedPair G P e ρ ∧ IsBiregular Ψ ∧ ∀ c, Nonempty ({c' // ρ c' = c} ≃ₜ A) := by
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
  refine ⟨I, V, fI, fV, r, G, P, e, ρ, Ψ, h1, h3, fun c => ?_⟩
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
