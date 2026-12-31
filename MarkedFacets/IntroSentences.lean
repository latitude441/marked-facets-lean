/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PentagonCrossRatio
public import MarkedFacets.TwoTetrahedra

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `pentagon_has_cross_ratio`. Let u_i be the directions from the vertex e 0 to the vertices e 1, ..., e 4. No three vertices of a polytope are on one line (`no_three`): an affine relation of three vertices with
coefficients of sum 0 contradicts the affine function that is 0 at one vertex only and positive at the others. So u_i, u_j are linearly independent for i ≠ j. In the plane u_3 and u_4 are combinations of u_1, u_2, with
coefficients that are not 0, and the cross ratio is defined.
(2) `realizations_and_equivalent_members`. Take the constant family X_y = X_2 over the ray y > 1, with X_t the hull of the two tetrahedra (0, e1, e2, e3) at height 0 and (0, t e1, e2, e3) at height 1. All members are
equal, so they are equivalent. All X_t have one face lattice, so each X_t is a realization of X_2; X_t and X_t' are equivalent only for t = t'.
(3) Polygons with at most four vertices. For a triangle, three affinely independent points go to three affinely independent points by an affine map, for each bijection of the names. For a quadrilateral, its diagonals
meet in an inner point of both. Name the vertices so that the diagonals are the pairs of opposite names. Then there is one relation of the four vectors (1, v_i), with two positive and two negative coefficients, and
positive factors of the vectors carry one such relation to the other.

=== FIDELITY
Printed: "With this convention all triangles have one shape, all quadrilaterals have one shape, and the pentagons have a family of shapes of dimension two."
Printed: "For example, a pentagon carries numbers: the four lines that join one vertex to the other four vertices have a cross ratio."
Printed: "The polytopes $X_y$ themselves can have many more realizations, and different points $y$ can give equivalent polytopes $X_y$."
Lean: `pentagon_has_cross_ratio`: for each polytope with five vertices in the plane and each order `e` of the names, the four lines from the vertex e 0 to the others have a cross ratio (`IsCrossRatio`, `joins` of
PentagonCrossRatio.lean).
`realizations_and_equivalent_members`: there is a regular family over the ray t > 1 in which all members are equivalent, and each member has realizations R_t, t > 1, no two equivalent, and those with t ≠ 2 equivalent to
no member. The printed "can" is read as "there is a family".
`triangles_one_shape`: any two triangles are equivalent, for each bijection of the vertices. `quadrilaterals_one_shape`: any two quadrilaterals are equivalent for some bijection of the vertices. `quadrilateral_named`: a
polygon with at most four named vertices is projectively unique. The family of pentagons is in PentagonFamily.lean.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `pentagon_has_cross_ratio` SAME. `realizations_and_equivalent_members` SAME: the
printed "can" is an existence claim, and one family is given; it may be constant. `triangles_one_shape` SAME. `quadrilaterals_one_shape` SAME, for the reading without names, and `quadrilateral_named` SAME, for the reading with
names.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## Vertex forms -/

/-- For each vertex of a polytope there is an affine function that is `0` there and positive at the other vertices. -/
theorem vertex_form {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (h : IsPolytope v) (i : V) :
    ∃ (b : ℝ) (a : Fin d → ℝ), b + ∑ k, a k * v i k = 0 ∧ ∀ j, j ≠ i → 0 < b + ∑ k, a k * v j k := by
  obtain ⟨b, a, h0, h1⟩ := PT4.Face.point_face h.2 i
  refine ⟨b, a, ?_, fun j hj => lt_of_le_of_ne (h0 j) fun q => hj ?_⟩
  · have : i ∈ ({i} : Set V) := rfl
    rw [h1] at this; exact this
  · have : j ∈ ({i} : Set V) := by rw [h1]; exact q.symm
    exact this

/-- An affine function is applied to a relation of points with the coefficient sum `0`. -/
theorem relation_form {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {l : V → ℝ} (l0 : ∑ i, l i = 0) (l1 : ∀ k, ∑ i, l i * v i k = 0) (b : ℝ) (a : Fin d → ℝ) :
    ∑ i, l i * (b + ∑ k, a k * v i k) = 0 := by
  have : ∑ i, l i * (b + ∑ k, a k * v i k) = (∑ i, l i) * b + ∑ k, a k * ∑ i, l i * v i k := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this, l0]; simp [l1]

/-- Three different vertices of a polytope are not on one line. -/
theorem no_three {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (h : IsPolytope v) {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {a b : ℝ}
    (r : ∀ x, a * (v j x - v i x) + b * (v k x - v i x) = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ (c : ℝ) (f : Fin d → ℝ), a * ((c + ∑ x, f x * v j x) - (c + ∑ x, f x * v i x)) + b * ((c + ∑ x, f x * v k x) - (c + ∑ x, f x * v i x)) = 0 := fun c f => by
    have : a * ((c + ∑ x, f x * v j x) - (c + ∑ x, f x * v i x)) + b * ((c + ∑ x, f x * v k x) - (c + ∑ x, f x * v i x)) = ∑ x, f x * (a * (v j x - v i x) + b * (v k x - v i x)) := by
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; simp [r]
  obtain ⟨c1, f1, z1, p1⟩ := vertex_form h i
  obtain ⟨c2, f2, z2, p2⟩ := vertex_form h j
  obtain ⟨c3, f3, z3, p3⟩ := vertex_form h k
  have k1 := key c1 f1; have k2 := key c2 f2; have k3 := key c3 f3
  rw [z1] at k1; rw [z2] at k2; rw [z3] at k3
  have q1 := p1 j ij.symm; have q2 := p1 k ik.symm; have q3 := p2 i ij; have q4 := p2 k jk.symm; have q5 := p3 i ik; have q6 := p3 j jk
  set A := c1 + ∑ x, f1 x * v j x
  set B := c1 + ∑ x, f1 x * v k x
  set C := c2 + ∑ x, f2 x * v i x
  set D := c2 + ∑ x, f2 x * v k x
  set E := c3 + ∑ x, f3 x * v i x
  set F := c3 + ∑ x, f3 x * v j x
  -- a A + b B = 0, (a + b) C = b D, (a + b) E = a F
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 < b := by by_contra hb; push Not at hb; nlinarith [mul_pos (neg_pos.2 ha) q1, mul_nonneg (neg_nonneg.2 hb) q2.le]
    have s1 : 0 < a + b := by by_contra hs; push Not at hs; nlinarith [mul_pos hb q4, mul_nonneg (neg_nonneg.2 hs) q3.le]
    nlinarith [mul_pos s1 q5, mul_pos (neg_pos.2 ha) q6]
  · subst ha
    exact ⟨rfl, by simpa [q2.ne'] using k1⟩
  · have hb : b < 0 := by by_contra hb; push Not at hb; nlinarith [mul_pos ha q1, mul_nonneg hb q2.le]
    have s1 : a + b < 0 := by by_contra hs; push Not at hs; nlinarith [mul_pos (neg_pos.2 hb) q4, mul_nonneg hs q3.le]
    nlinarith [mul_pos (neg_pos.2 s1) q5, mul_pos ha q6]

/-! ## Every pentagon has a cross ratio at each vertex -/

/-- **After Corollary 1.1.** In every pentagon, the four lines that join one vertex `e 0` to the other four vertices `e 1, e 2, e 3, e 4`, in any order, have a cross ratio. -/
theorem pentagon_has_cross_ratio {V : Type} {G : V → Fin 2 → ℝ} (h : IsPolytope G) (e : Fin 5 ≃ V) : ∃ c, IsCrossRatio (joins G e) c := by
  have : Fintype V := Fintype.ofEquiv _ e
  let u := joins G e
  let D : Fin 4 → Fin 4 → ℝ := fun i j => u i 0 * u j 1 - u i 1 * u j 0
  have nD : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j ij h0 => by
    have n1 : e 0 ≠ e i.succ := e.injective.ne (Fin.succ_ne_zero i).symm
    have n2 : e 0 ≠ e j.succ := e.injective.ne (Fin.succ_ne_zero j).symm
    have n3 : e i.succ ≠ e j.succ := e.injective.ne fun q => ij (Fin.succ_injective _ q)
    have N : ∀ a b : ℝ, (∀ x, a * u i x + b * u j x = 0) → a = 0 ∧ b = 0 := fun a b r => no_three h n1 n2 n3 r
    have h0 : u i 0 * u j 1 - u i 1 * u j 0 = 0 := h0
    obtain ⟨a0, b0⟩ := N (u j 0) (-u i 0) (fun x => by fin_cases x <;> simp <;> linarith)
    obtain ⟨a1, b1⟩ := N (u j 1) (-u i 1) (fun x => by fin_cases x <;> simp <;> linarith)
    exact one_ne_zero (N 1 0 fun x => by fin_cases x <;> simp <;> linarith).1
  have d01 := nD 0 1 (by decide); have d02 := nD 0 2 (by decide); have d03 := nD 0 3 (by decide)
  have d21 := nD 2 1 (by decide); have d31 := nD 3 1 (by decide); have d23 := nD 2 3 (by decide)
  have cr : ∀ i, u i = (D i 1 / D 0 1) • u 0 + (D 0 i / D 0 1) • u 1 := fun i => by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d01]
    fin_cases x <;> simp [D] <;> ring
  refine ⟨_, LinearIndependent.pair_iff.2 fun a b r => ?_, D 2 1 / D 0 1, D 0 2 / D 0 1, D 3 1 / D 0 1, D 0 3 / D 0 1, cr 2, cr 3, div_ne_zero d21 d01, div_ne_zero d02 d01, div_ne_zero d31 d01, div_ne_zero d03 d01, ?_, rfl⟩
  · have r0 : a * u 0 0 + b * u 1 0 = 0 := by simpa using congrFun r 0
    have r1 : a * u 0 1 + b * u 1 1 = 0 := by simpa using congrFun r 1
    exact ⟨(mul_eq_zero.1 (show a * D 0 1 = 0 by simp only [D]; linear_combination u 1 1 * r0 - u 1 0 * r1)).resolve_right d01,
      (mul_eq_zero.1 (show b * D 0 1 = 0 by simp only [D]; linear_combination u 0 0 * r1 - u 0 1 * r0)).resolve_right d01⟩
  · rw [div_mul_div_comm, div_mul_div_comm, Ne, div_left_inj' (mul_ne_zero d01 d01)]
    intro q
    apply mul_ne_zero d01 d23
    simp only [D] at q ⊢
    linear_combination q

/-! ## The two sentences before the example `X_t` -/

/-- **Before the example `X_t`.** The family over the basic set `t > 1` with the one value `X_2` satisfies the hypotheses of Theorem D. All its members are equivalent, although the points `y` are different. And each member has many more
realizations: every `X_t`, `t > 1`, is one, no two of them are equivalent, and for `t ≠ 2` it is not equivalent to a member of the family. -/
theorem realizations_and_equivalent_members :
    ∃ X : ray → Fin 2 × Fin 4 → Fin 4 → ℝ, IsBasic ray ∧ (∃ y y' : ray, y ≠ y') ∧ (∀ y, IsPolytope (X y)) ∧ (∀ y y', IsCombIso (X y) (X y') (Equiv.refl _)) ∧ (∀ a k, IsRegularOn ray fun y => X y a k) ∧
      (∀ y j, IsFacet (X y) {v | v.1 = j}) ∧ (∀ y y', IsProjIso (X y) (X y') (Equiv.refl _)) ∧
      ∀ y, ∃ R : Set.Ioi (1 : ℝ) → Realization (X y), (∀ t t', IsProjIso (R t).1 (R t').1 (Equiv.refl _) → t = t') ∧ ∀ t, t.1 ≠ 2 → ∀ y', ¬ IsProjIso (R t).1 (X y') (Equiv.refl _) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have cf : ∀ {t t' : ℝ}, 1 < t → 1 < t' → IsCombIso (hullX t) (hullX t') (Equiv.refl _) := fun a b Z => by simpa using hullX_faces a b Z
  refine ⟨fun _ => hullX 2, ⟨∅, {MvPolynomial.X 0 - 1}, by ext y; simp [ray]⟩, ⟨⟨fun _ => 2, by simp [ray]⟩, ⟨fun _ => 3, by simp [ray]⟩, fun h => ?_⟩, fun _ => hullX_polytope two, fun _ _ => cf two two, fun a k => ?_, fun _ => hullX_facets two,
    fun _ _ => (example_X 2 2 two two).2.2.2.2 rfl, fun y => ⟨fun t => ⟨hullX t.1, hullX_polytope t.2, cf two t.2⟩, fun t t' h => Subtype.ext (pair_determines t.2 h), fun t ht y' h => ht (pair_determines t.2 h)⟩⟩
  · have := congrFun (Subtype.ext_iff.1 h) 0
    norm_num at this
  · have cn : ∀ r : ℚ, IsRegularOn ray fun _ => (r : ℝ) := fun r => ⟨MvPolynomial.C r, 1, fun y => by simp⟩
    have : ∃ r : ℚ, hullX 2 a k = r := by
      obtain ⟨j, i⟩ := a
      fin_cases j <;> fin_cases i <;> fin_cases k <;> first | (refine ⟨0, ?_⟩; simp [hullX, tetra]; done) | (refine ⟨1, ?_⟩; simp [hullX, tetra]; done) | (refine ⟨2, ?_⟩; simp [hullX, tetra]; done)
    obtain ⟨r, hr⟩ := this
    simpa only [hr] using cn r

/-! ## Triangles and quadrilaterals -/

/-- **All triangles have one shape**: for every bijection of the vertices of two triangles a projective map takes one to the other, vertex by vertex. -/
theorem triangles_one_shape {V W : Type} {v : V → Fin 2 → ℝ} {w : W → Fin 2 → ℝ} (cV : Nat.card V = 3) (hv : IsPolytope v) (hw : IsPolytope w) (σ : V ≃ W) : IsProjIso v w σ := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofEquiv V σ
  classical
  have cV' : Fintype.card V = 3 := by rw [← Nat.card_eq_fintype_card, cV]
  have cW' : Fintype.card W = 3 := by rw [← Fintype.card_congr σ, cV']
  have fr : finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3 := by simp
  let bv := basisOfTopLeSpanOfCardEqFinrank (fun i => ((1, v i) : ℝ × (Fin 2 → ℝ))) (PT4Fin.span_of_affine v hv.1).ge (by rw [cV', fr])
  let bw := basisOfTopLeSpanOfCardEqFinrank (fun i => ((1, w i) : ℝ × (Fin 2 → ℝ))) (PT4Fin.span_of_affine w hw.1).ge (by rw [cW', fr])
  refine ⟨bv.equiv bw σ, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  have := bv.equiv_apply (b' := bw) i σ
  simpa [bv, bw, coe_basisOfTopLeSpanOfCardEqFinrank] using this

/-- **All quadrilaterals have one shape.** Two quadrilaterals have one combinatorial type, and a projective map takes one to the other: there is a bijection of the vertices that is given by a projective map. -/
theorem quadrilaterals_one_shape {v w : Fin 4 → Fin 2 → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) : ∃ σ : Fin 4 ≃ Fin 4, IsProjIso v w σ := by
  -- the relation of the four vertices; its signs are two and two
  have R : ∀ {v : Fin 4 → Fin 2 → ℝ}, IsPolytope v → ∃ (l : Fin 4 → ℝ) (σ : Fin 4 ≃ Fin 4), 0 < l (σ 0) ∧ 0 < l (σ 1) ∧ l (σ 2) < 0 ∧ l (σ 3) < 0 ∧ ∑ i, l i • ((1, v i) : ℝ × (Fin 2 → ℝ)) = 0 := fun {v} hv => by
    have nl : ¬ LinearIndependent ℝ (fun i => ((1, v i) : ℝ × (Fin 2 → ℝ))) := fun h => by
      have := h.fintype_card_le_finrank
      simp at this
    obtain ⟨l, hl, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 nl
    have l0 : ∑ i, l i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hl
    have l1 : ∀ k, ∑ i, l i * v i k = 0 := fun k => by simpa [Prod.snd_sum, Finset.sum_apply] using congrFun (congrArg Prod.snd hl) k
    -- among the three numbers without the index `i` there is a positive one and a negative one
    have key : ∀ i, (∃ j, j ≠ i ∧ 0 < l j) ∧ ∃ j, j ≠ i ∧ l j < 0 := fun i => by
      obtain ⟨b, a, z, p⟩ := vertex_form hv i
      have s := relation_form l0 l1 b a
      have ex : ∃ j, j ≠ i ∧ l j ≠ 0 := by
        by_contra q; push Not at q
        have : l i = 0 := by rw [← l0, Finset.sum_eq_single i (fun j _ hj => q j hj) (by simp)]
        by_cases q' : i0 = i
        exacts [hi0 (q' ▸ this), hi0 (q i0 q')]
      obtain ⟨j0, j0i, lj0⟩ := ex
      constructor
      · by_contra q; push Not at q
        refine (Finset.sum_neg' (s := Finset.univ) (f := fun j => l j * (b + ∑ k, a k * v j k)) (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩).ne s
        · by_cases ji : j = i
          · subst ji; rw [z, mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg (q j ji) (p j ji).le
        · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (q j0 j0i) lj0) (p j0 j0i)
      · by_contra q; push Not at q
        refine (Finset.sum_pos' (s := Finset.univ) (f := fun j => l j * (b + ∑ k, a k * v j k)) (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩).ne' s
        · by_cases ji : j = i
          · subst ji; rw [z, mul_zero]
          · exact mul_nonneg (q j ji) (p j ji).le
        · exact mul_pos (lt_of_le_of_ne (q j0 j0i) lj0.symm) (p j0 j0i)
    obtain ⟨-, p1, -, lp1⟩ := key 0
    obtain ⟨⟨p0, -, lp0⟩, -⟩ := key 0
    obtain ⟨⟨p1, n1, lp1⟩, -⟩ := key p0
    obtain ⟨-, n0, -, ln0⟩ := key 0
    obtain ⟨-, n2, n3, ln2⟩ := key n0
    have a1 : p0 ≠ n0 := fun h => by rw [h] at lp0; linarith
    have a2 : p0 ≠ n2 := fun h => by rw [h] at lp0; linarith
    have a3 : p1 ≠ n0 := fun h => by rw [h] at lp1; linarith
    have a4 : p1 ≠ n2 := fun h => by rw [h] at lp1; linarith
    have inj : Function.Injective ![p0, p1, n0, n2] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact n1 h | exact n1 h.symm | exact n3 h | exact n3 h.symm | exact a1 h | exact a1 h.symm | exact a2 h | exact a2 h.symm | exact a3 h | exact a3 h.symm | exact a4 h | exact a4 h.symm
    exact ⟨l, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), lp0, lp1, ln0, ln2, hl⟩
  obtain ⟨l, σ, l0, l1, l2, l3, hl⟩ := R hv
  obtain ⟨m, τ, m0, m1, m2, m3, hm⟩ := R hw
  -- the first three vectors in the order of the signs are a basis
  have B : ∀ {v : Fin 4 → Fin 2 → ℝ} (_ : IsPolytope v) {l : Fin 4 → ℝ} {σ : Fin 4 ≃ Fin 4} (_ : l (σ 3) < 0) (_ : ∑ i, l i • ((1, v i) : ℝ × (Fin 2 → ℝ)) = 0),
      ∃ b : Basis (Fin 3) ℝ (ℝ × (Fin 2 → ℝ)), (∀ i, b i = (1, v (σ i.castSucc))) ∧ ((1, v (σ 3)) : ℝ × (Fin 2 → ℝ)) = ∑ i : Fin 3, (-(l (σ i.castSucc) / l (σ 3))) • ((1, v (σ i.castSucc)) : ℝ × (Fin 2 → ℝ)) := fun {v} hv {l σ} l3 hl => by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc] at hl
    have e : ((1, v (σ 3)) : ℝ × (Fin 2 → ℝ)) = ∑ i : Fin 3, (-(l (σ i.castSucc) / l (σ 3))) • ((1, v (σ i.castSucc)) : ℝ × (Fin 2 → ℝ)) := by
      rw [← smul_right_injective _ l3.ne |>.eq_iff]
      show l (σ 3) • _ = l (σ 3) • _
      rw [Finset.smul_sum, eq_comm, ← sub_eq_zero, ← neg_eq_zero, neg_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      refine (congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl).trans hl
      rw [smul_smul, ← neg_smul]; congr 1; field_simp [l3.ne]
    have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin 3 => ((1, v (σ i.castSucc)) : ℝ × (Fin 2 → ℝ))) := by
      rw [← PT4Fin.span_of_affine v hv.1, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      refine Fin.lastCases ?_ (fun i => Submodule.subset_span ⟨i, rfl⟩) i
      show ((1, v (σ 3)) : ℝ × (Fin 2 → ℝ)) ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨basisOfTopLeSpanOfCardEqFinrank _ sp (by simp), fun i => by simp, e⟩
  obtain ⟨b, hb, eb⟩ := B hv l3 hl
  obtain ⟨c, hc, ec⟩ := B hw m3 hm
  -- the factor of the vertex `σ i` is `m (τ i) / l (σ i)`, all of one sign
  have pos : ∀ i, 0 < m (τ i) / l (σ i) := fun i => by
    fin_cases i
    exacts [div_pos m0 l0, div_pos m1 l1, div_pos_of_neg_of_neg m2 l2, div_pos_of_neg_of_neg m3 l3]
  have ne : ∀ i, l (σ i) ≠ 0 := fun i h => by have := pos i; rw [h] at this; simp at this
  let g := b.equiv (c.isUnitSMul fun i : Fin 3 => (pos i.castSucc).ne'.isUnit) (Equiv.refl _)
  have hg : ∀ i : Fin 3, g (1, v (σ i.castSucc)) = (m (τ i.castSucc) / l (σ i.castSucc)) • ((1, w (τ i.castSucc)) : ℝ × (Fin 2 → ℝ)) := fun i => by
    rw [← hb, Basis.equiv_apply, Equiv.refl_apply, Basis.isUnitSMul_apply, hc]
  refine ⟨σ.symm.trans τ, g, fun i => m (τ (σ.symm i)) / l i, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective i
  simp only [Equiv.symm_apply_apply, Equiv.trans_apply]
  refine ⟨pos i, ?_⟩
  refine Fin.lastCases ?_ hg i
  show g (1, v (σ 3)) = (m (τ 3) / l (σ 3)) • ((1, w (τ 3)) : ℝ × (Fin 2 → ℝ))
  rw [eb, ec, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hg, smul_smul, smul_smul]
  congr 1
  have := ne i.castSucc; have := l3.ne; have := m3.ne
  field_simp

/-- Two quadrilaterals with the same faces: every isomorphism of the face lattices is given by a projective map. The same holds for triangles. -/
theorem quadrilateral_named {V : Type} [Fintype V] {v : V → Fin 2 → ℝ} (cV : Fintype.card V ≤ 4) (hv : IsPolytope v) : ProjectivelyUnique v := PT4.Dim3.few_vertices v hv cV

end MarkedFacets.Remarks
