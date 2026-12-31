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
Let x be a real algebraic number and p its minimal polynomial over ℚ. The other real zeros of p are finitely many, so there are rational numbers a < x < b such that x is the only zero of p in (a, b).
So {x} is the basic set p(t) = 0, t - a > 0, b - t > 0 in ℝ¹. Apply Theorem A(i) to the 0-polytope G (one point), the dimension d ≥ 4, the constant family over S = {x} and the number N. It gives a
d-polytope P with more than N vertices and a homeomorphism from M(P) to {x}, and a class is over L if and only if x is in L. So P has one class.
One class gives "projectively unique". Let w be a polytope and σ an isomorphism from the face lattice of P to that of w. Then w ∘ σ is a realization of P, so it is in the class of P, and the linear bijection
from this is the projective map that induces σ.
A number field K ⊆ ℝ is ℚ(x) for a primitive element x. A subfield L of ℝ contains x if and only if it contains K. So P has a realization over L if and only if K ⊆ L.
A sequence: take N = 0 first, and then N = the number of the vertices of the last polytope. The numbers of vertices increase strictly, so no two of the polytopes have a bijection of the vertices.

=== FIDELITY
Printed (the remark after Corollary 1.1): "Without the facet, two statements on projectively unique polytopes are contained in Theorem A. For every d ≥ 4 there are infinitely many of them, and for every real number
field K there are some that have a realization over a subfield L of ℝ if and only if K ⊆ L."
Lean: `infinitely_many_unique`: for d ≥ 4 there is a sequence of projectively unique d-polytopes, no two of them with isomorphic face lattices. `number_field_unique`: for d ≥ 4 and each subfield K of ℝ of finite degree over ℚ there is such a
sequence, and each of its polytopes has a realization with all coordinates in L if and only if K ⊆ L, for all subfields L of ℝ. This is stronger than "some". `number_field_many` is the form with more than N vertices.
Both are proved from Theorem A (`theorem_A`), as the remark says. "Projectively unique" is the definition of Challenge.lean. The sentences of the remark on earlier results of others are history and are not stated.
`point_basic`: for each real algebraic number x the set {x} in ℝ¹ is a basic set. Section 1.3 has the case x = √2 as an example ("the single point √2"), so the Lean statement says more. Its proof is the first paragraph above.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `infinitely_many_unique` SAME. `number_field_unique` STRONGER: it gives infinitely many polytopes, no two with isomorphic face lattices, where the remark has "some".
`number_field_many` STRONGER: as printed, and with more than N vertices.

Reader, against the printed text: `point_basic` STRONGER: every real algebraic number.
-/

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

theorem face_comp {V W : Type} {d : ℕ} (w : W → Fin d → ℝ) (σ : V ≃ W) (Z : Set V) : IsFace (fun i => w (σ i)) Z ↔ IsFace w (σ '' Z) := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun j => by simpa using h1 (σ.symm j), ?_⟩
    rw [h2]; ext j
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 (σ i), ?_⟩
    ext i
    have := Set.ext_iff.1 h2 (σ i)
    rwa [σ.injective.mem_set_image] at this

theorem polytope_comp {V W : Type} {d : ℕ} {w : W → Fin d → ℝ} (h : IsPolytope w) (σ : V ≃ W) : IsPolytope fun i => w (σ i) :=
  ⟨by rw [show (fun i => w (σ i)) = w ∘ σ from rfl, σ.surjective.range_comp]; exact h.1, h.2.comp_embedding σ.toEmbedding⟩

/-- A polytope with one class of realizations is projectively unique. -/
theorem unique_of_one_class {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (h : Subsingleton (ShapeSpace v)) : ProjectivelyUnique v := by
  intro W _ w hw σ hσ
  let r0 : Realization v := ⟨v, hv, fun Z => by simp⟩
  let r1 : Realization v := ⟨fun i => w (σ i), polytope_comp hw σ, fun Z => by
    rw [hσ Z, Equiv.coe_refl, Set.image_id]; exact (face_comp w σ Z).symm⟩
  obtain ⟨g, k, hk⟩ := classOf_eq.1 (Subsingleton.elim (classOf r0) (classOf r1))
  exact ⟨g, k, hk⟩

/-- One real algebraic number is a basic set. -/
theorem point_basic {x : ℝ} (hx : IsAlgebraic ℚ x) : IsBasic {y : Unit → ℝ | y () = x} := by
  classical
  let p := minpoly ℚ x
  have p0 : p ≠ 0 := minpoly.ne_zero hx.isIntegral
  let R : Set ℝ := ((p.aroots ℝ).toFinset : Set ℝ) \ {x}
  have fR : R.Finite := (Finset.finite_toSet _).subset Set.sdiff_subset
  have nR : Rᶜ ∈ nhds x := fR.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨l, u, ⟨hl, hu⟩, lu⟩ := mem_nhds_iff_exists_Ioo_subset.1 nR
  obtain ⟨a, la, ax⟩ := exists_rat_btwn hl
  obtain ⟨b, xb, bu⟩ := exists_rat_btwn hu
  have ev : ∀ y : Unit → ℝ, MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit ℚ) p) = Polynomial.aeval (y ()) p := fun y => by
    have := (Polynomial.aeval_algHom_apply (MvPolynomial.aeval y : MvPolynomial Unit ℚ →ₐ[ℚ] ℝ) (MvPolynomial.X ()) p)
    rw [MvPolynomial.aeval_X] at this
    exact this.symm
  refine ⟨{Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit ℚ) p}, {MvPolynomial.X () - MvPolynomial.C a, MvPolynomial.C b - MvPolynomial.X ()}, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Finset.mem_insert, forall_eq_or_imp, ev, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, eq_ratCast, sub_pos]
  constructor
  · intro h; rw [h]; exact ⟨minpoly.aeval ℚ x, ax, xb⟩
  · rintro ⟨h1, h2, h3⟩
    by_contra ne
    refine lu ⟨la.trans h2, h3.trans bu⟩ ⟨?_, ne⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨p0, h1⟩

/-- For each real algebraic number `x`: projectively unique `d`-polytopes with many vertices that are realized over `L` exactly if `x ∈ L`. -/
theorem point_many {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : IsAlgebraic ℚ x) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope P ∧ ProjectivelyUnique P ∧
    ∀ L : Subfield ℝ, (∃ w : Realization P, ∀ a k, w.1 a k ∈ L) ↔ x ∈ L := by
  let G : Unit → Fin 0 → ℝ := fun _ => 0
  have hG : IsPolytope G := ⟨eq_top_iff.2 fun y _ => subset_affineSpan ℝ _ ⟨(), Subsingleton.elim _ _⟩, Subsingleton.convexIndependent _⟩
  obtain ⟨V, fV, P, e, Θ, h1, h2, -, h3, -⟩ := ((theorem_A 0 d).2 ⟨by omega, hd⟩).1 Unit G hG Unit {y : Unit → ℝ | y () = x} (fun _ => ⟨G, hG, fun Z => by simp⟩) (point_basic hx) ⟨fun _ => x, rfl⟩ (fun _ a => a.elim0) N
  have s : Subsingleton {y : Unit → ℝ | y () = x} := ⟨fun y z => Subtype.ext (funext fun i => (y.2.trans z.2.symm : y.1 () = z.1 ()))⟩
  refine ⟨V, fV, P, h1, h2, unique_of_one_class h2 Θ.injective.subsingleton, fun L => ⟨fun ⟨w, hw⟩ => ?_, fun hL => ?_⟩⟩
  · have := (h3 (classOf w) L).1 ⟨w, rfl, hw⟩ ()
    rwa [show (Θ (classOf w)).1 () = x from (Θ (classOf w)).2] at this
  · obtain ⟨w, -, hw⟩ := (h3 (Θ.symm ⟨fun _ => x, rfl⟩) L).2 fun n => by rw [Θ.apply_symm_apply]; exact hL
    exact ⟨w, hw⟩

/-- **The remark after Corollary 1.1, the number field form**, with many vertices. -/
theorem number_field_many {d : ℕ} (hd : 4 ≤ d) (K : Subfield ℝ) [FiniteDimensional ℚ K] (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope P ∧ ProjectivelyUnique P ∧
    ∀ L : Subfield ℝ, (∃ w : Realization P, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℚ (θ : ℝ) := by
    have := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) θ)
    exact this.algHom (Subfield.subtype K).toRatAlgHom
  obtain ⟨V, fV, P, h1, h2, h3, h4⟩ := point_many hd al N
  refine ⟨V, fV, P, h1, h2, h3, fun L => (h4 L).trans ⟨fun hx y hy => ?_, fun h => h θ.2⟩⟩
  let L' : IntermediateField ℚ K := (L.comap K.subtype).toIntermediateField fun q => by
    show ((algebraMap ℚ K q : K) : ℝ) ∈ L
    rw [eq_ratCast]; push_cast; exact SubfieldClass.ratCast_mem L q
  have : IntermediateField.adjoin ℚ {θ} ≤ L' := IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hx)
  have t : (⟨y, hy⟩ : K) ∈ L' := this (hθ ▸ IntermediateField.mem_top)
  exact t

/-- From "more than `N` vertices for each `N`" to a sequence without two isomorphic members. -/
theorem sequence_of_many {d : ℕ} {Q : ∀ {V : Type}, (V → Fin d → ℝ) → Prop} (h : ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ), N < Fintype.card V ∧ Q P) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (P : ∀ n, V n → Fin d → ℝ), (∀ n, Q (P n)) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (P m) (P n) σ := by
  choose V fV P h1 h2 using h
  let a : ℕ → ℕ := fun n => Nat.rec 0 (fun _ N => @Fintype.card (V N) (fV N)) n
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n => h1 (a n)
  refine ⟨fun n => V (a n), fun n => fV (a n), fun n => P (a n), fun n => h2 _, fun m n mn σ _ => mn ?_⟩
  have c : a (m + 1) = a (n + 1) := @Fintype.card_congr _ _ (fV (a m)) (fV (a n)) σ
  exact Nat.succ_injective (mono.injective c)

/-- **The remark after Corollary 1.1, the number field form.** For `d ≥ 4` and each real number field `K` there are infinitely many projectively unique `d`-polytopes, no two with isomorphic
face lattices, that have a realization over a subfield `L` of `ℝ` if and only if `K ⊆ L`. -/
theorem number_field_unique (d : ℕ) (hd : 4 ≤ d) (K : Subfield ℝ) [FiniteDimensional ℚ K] : ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (P : ∀ n, V n → Fin d → ℝ),
    (∀ n, IsPolytope (P n) ∧ ProjectivelyUnique (P n) ∧ ∀ L : Subfield ℝ, (∃ w : Realization (P n), ∀ a k, w.1 a k ∈ L) ↔ K ≤ L) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (P m) (P n) σ :=
  sequence_of_many (Q := fun P => IsPolytope P ∧ ProjectivelyUnique P ∧ ∀ L : Subfield ℝ, (∃ w : Realization P, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L) (number_field_many hd K)

/-- **The remark after Corollary 1.1, the first statement.** For every `d ≥ 4` there are infinitely many projectively unique `d`-polytopes, no two with isomorphic face lattices. -/
theorem infinitely_many_unique (d : ℕ) (hd : 4 ≤ d) : ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (P : ∀ n, V n → Fin d → ℝ),
    (∀ n, IsPolytope (P n) ∧ ProjectivelyUnique (P n)) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (P m) (P n) σ :=
  sequence_of_many (Q := fun P => IsPolytope P ∧ ProjectivelyUnique P) fun N =>
    let ⟨V, fV, P, h1, h2, h3, _⟩ := point_many hd (isAlgebraic_zero (R := ℚ) (A := ℝ)) N
    ⟨V, fV, P, h1, h2, h3⟩

end MarkedFacets.Remarks
