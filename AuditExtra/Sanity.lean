/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Boundary examples for the definitions of the headline statements

For each definition small objects that satisfy it and, where a wrong definition would let too much through, small objects that do not.
-/

namespace AuditExtra.Sanity

open MvPolynomial Module Matrix
open MarkedFacets.Challenge AuditExtra.Challenge
open MarkedFacets.Marked.EveryDimension (InW)

/-! ## Polytopes, faces, facets -/

/-- One point in `ℝ^0`. -/
def point : Unit → Fin 0 → ℝ := fun _ => 0

/-- The segment `[0, 1]` in `ℝ^1`. -/
def seg : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]

/-- The points `0, 1, 2` of the line. -/
def three : Fin 3 → Fin 1 → ℝ := ![![0], ![1], ![2]]

theorem isPolytope_point : IsPolytope point :=
  ⟨by
    refine eq_top_iff.2 fun x _ => ?_
    rw [Subsingleton.elim x (point ())]
    exact subset_affineSpan ℝ _ ⟨(), rfl⟩, Subsingleton.convexIndependent point⟩

theorem isPolytope_seg : IsPolytope seg := by
  have ne : seg 0 ≠ seg 1 := fun h => by simpa [seg] using congrFun h 0
  have ai : AffineIndependent ℝ seg := by
    have := affineIndependent_of_ne ℝ ne
    convert this using 1
    ext i k; fin_cases i <;> rfl
  refine ⟨?_, fun s x h => ?_⟩
  swap
  · by_contra hx
    have sub : seg '' s ⊆ {seg (1 - x)} := by
      rintro _ ⟨i, hi, rfl⟩
      have : i = 1 - x := by
        have hne : i ≠ x := fun e => hx (e ▸ hi)
        fin_cases i <;> fin_cases x <;> simp at hne ⊢
      exact congrArg seg this
    have h1 := convexHull_min sub (convex_singleton _) h
    fin_cases x
    · exact ne h1
    · exact ne h1.symm
  rw [ai.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

/-- The middle one of three points of a line is not a vertex. -/
theorem not_isPolytope_three : ¬ IsPolytope three := by
  rintro ⟨-, h⟩
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by
    refine h {0, 2} 1 ?_
    rw [Set.image_pair]
    refine segment_subset_convexHull (x := three 0) (y := three 2) (by simp) (by simp) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k; fin_cases k; simp [three]
  simp at h1

/-- A segment in the plane does not span the plane: it is not a `2`-polytope. -/
theorem not_isPolytope_flat : ¬ IsPolytope (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ) := by
  rintro ⟨h, -⟩
  have h1 := finrank_vectorSpan_range_le ℝ (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ) (n := 1) (by simp)
  have h2 : vectorSpan ℝ (Set.range (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ)) = ⊤ := by rw [← direction_affineSpan, h, AffineSubspace.direction_top]
  rw [h2, finrank_top, finrank_fin_fun] at h1
  norm_num at h1

theorem isFace_seg_empty : IsFace seg ∅ := ⟨1, 0, by simp, by simp⟩

theorem isFace_seg_univ : IsFace seg Set.univ := ⟨0, 0, by simp, by simp⟩

theorem isFace_seg_zero : IsFace seg {0} := by
  refine ⟨0, fun _ => 1, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [seg]
  · ext i; fin_cases i <;> simp [seg]

/-- The middle one of three points of a line is not a face. -/
theorem not_isFace_three : ¬ IsFace three {1} := by
  rintro ⟨b, a, h, h'⟩
  have h0 := h 0
  have h2 := h 2
  have m0 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by simp
  have m1 : (1 : Fin 3) ∈ ({1} : Set (Fin 3)) := rfl
  rw [h'] at m0 m1
  simp [three] at h0 h2 m0 m1
  rcases h0.lt_or_eq with p | p
  · linarith
  · exact m0 p.symm

theorem isFacet_seg : IsFacet seg {0} := by
  refine ⟨isFace_seg_zero, fun h => ?_, fun Z' _ h => ?_⟩
  · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  · by_cases h1 : (1 : Fin 2) ∈ Z'
    · right; ext i; fin_cases i
      · simpa using h rfl
      · simpa using h1
    · left; ext i; fin_cases i
      · simpa using h rfl
      · simpa using h1

theorem not_isFacet_univ : ¬ IsFacet seg Set.univ := fun h => h.2.1 rfl

/-- The empty face of a segment is not a facet. -/
theorem not_isFacet_empty : ¬ IsFacet seg ∅ := fun h => by
  rcases h.2.2 {0} isFace_seg_zero (Set.empty_subset _) with h | h
  · simp at h
  · exact isFacet_seg.2.1 h

/-- The segment as a realization of itself; its class is over each subfield of `ℝ`, and `IsProjIso`, `IsCombIso` and `ShapeSpace` are not empty notions. -/
def segR : Realization seg := ⟨seg, isPolytope_seg, fun Z => by simp⟩

theorem isOver_seg (L : Subfield ℝ) : IsOver (classOf segR) L :=
  ⟨segR, rfl, fun a k => by
    show seg a k ∈ L
    fin_cases a <;> fin_cases k
    · simp [seg]
    · simp [seg]⟩

/-- The segments `[0,1]` and `[0,2]` are projectively equivalent. -/
theorem isProjIso_seg : IsProjIso seg (![![0], ![2]] : Fin 2 → Fin 1 → ℝ) (Equiv.refl _) := by
  refine ⟨LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) 2 two_ne_zero), fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  fin_cases i <;> ext k <;> simp [seg]

/-- A vertex of the segment is a face with the shape of a point. -/
theorem isFaceWithShape_vertex : IsFaceWithShape point seg fun _ => 0 := by
  refine ⟨fun _ _ _ => rfl, by rw [Set.range_const]; exact isFace_seg_zero, LinearMap.inl ℝ ℝ _ ∘ₗ LinearMap.fst ℝ ℝ _, fun _ => 1, ?_, fun i => ⟨one_pos, ?_⟩⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    have : a = b := by simpa using h
    exact Prod.ext this (Subsingleton.elim _ _)
  · ext k <;> simp [seg]

/-- The whole segment is a marked face of itself, and one vertex, named twice, is not a marked face. -/
theorem isMarkedFace_seg : IsMarkedFace seg seg id := ⟨Function.injective_id, by simpa using isFace_seg_univ, fun Z => by simp⟩

theorem not_isMarkedFace_twice : ¬ IsMarkedFace seg seg fun _ => 0 := fun h => by simpa using @h.1 0 1 rfl

/-! ## Basic sets, regular functions, semialgebraic sets -/

theorem isBasic_univ : IsBasic (Set.univ : Set (Fin 1 → ℝ)) := ⟨∅, ∅, by simp⟩

/-- The single point `√2` is a basic set. -/
theorem isBasic_sqrt_two : IsBasic ({fun _ => √2} : Set (Fin 1 → ℝ)) := by
  refine ⟨{X 0 ^ 2 - 2}, {X 0}, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq, map_sub, map_pow, aeval_X, map_ofNat]
  constructor
  · rintro rfl; exact ⟨by norm_num, by positivity⟩
  · rintro ⟨h1, h2⟩
    ext k
    rw [Subsingleton.elim k 0]
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) h2.le]
    linarith

/-- `1 / (1 + y²)` is regular on the line. -/
theorem isRegularOn_inv : IsRegularOn (Set.univ : Set (Fin 1 → ℝ)) fun y => 1 / (1 + y.1 0 ^ 2) :=
  ⟨1, 1 + X 0 ^ 2, fun y => ⟨by simpa using (by positivity : 1 + y.1 0 ^ 2 ≠ 0), by simp⟩⟩

/-- The constant `√2` is not regular on the set `{0}`: the coefficients are rational. -/
theorem not_isRegularOn_sqrt_two : ¬ IsRegularOn ({0} : Set (Fin 1 → ℝ)) fun _ => √2 := by
  rintro ⟨p, q, h⟩
  have h1 := (h ⟨0, rfl⟩).2
  have e : ∀ p : MvPolynomial (Fin 1) ℚ, aeval (0 : Fin 1 → ℝ) p = ((constantCoeff p : ℚ) : ℝ) := fun p => by simp [aeval_zero]
  refine irrational_sqrt_two ⟨constantCoeff p / constantCoeff q, ?_⟩
  rw [show √2 = _ from h1]
  push_cast
  rw [← e, ← e]

/-- A union of two rays is semialgebraic. -/
theorem isSemialgebraic_rays : IsSemialgebraic {y : Fin 1 → ℝ | y 0 ≠ 0} := by
  refine ⟨2, fun _ => ∅, ![{X 0}, {-X 0}], ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Fin.exists_fin_two]
  simp [lt_or_lt_iff_ne]
  exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

/-- `√2` is an explicit constant. -/
theorem isExplicit_sqrt_two (S : Set (Fin 1 → ℝ)) : IsExplicit S fun _ => √2 :=
  .sqrt (f := fun _ => 2) (.constant (by exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)) fun _ => two_pos

/-- The function `0` is continuous and semialgebraic. -/
theorem zero_mem_semialgebraicFunctions : (fun _ => 0) ∈ SemialgebraicFunctions (Set.univ : Set (Fin 1 → ℝ)) := by
  refine ⟨continuous_const, 1, fun _ => {X (.inr ())}, fun _ => ∅, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, aeval_X]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨0, rfl, by simp⟩
  · rintro ⟨-, h, -⟩
    refine ⟨⟨fun k => z (.inl k), trivial⟩, ?_⟩
    ext (k | k)
    · rfl
    · exact h

/-! ## Systems of faces, frames and the spaces of matrices -/

/-- One non-zero vector is the cone over a point, with the faces `∅` and the point. -/
theorem isConeOver_point : IsConeOver 0 (Set.univ : Set (Set Unit)) fun _ => (![1, 0] : Fin 2 → ℝ) where
  rank := by
    rw [Set.range_const]
    exact finrank_span_singleton fun h => by simpa using congrFun h 0
  pointed := trivial
  vertices _ := trivial
  faces Z := by
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_cases h : () ∈ Z
    · exact ⟨0, by simp, fun v hv => (hv h).elim⟩
    · exact ⟨![1, 0], fun v hv => (h hv).elim, by simp⟩

/-- The vector `0` is not the cone over a point. -/
theorem not_isConeOver_zero (L : Set (Set Unit)) : ¬ IsConeOver 0 L fun _ => (0 : Fin 2 → ℝ) := fun h => by
  have h1 := h.rank
  rw [Set.range_const, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot] at h1
  exact absurd h1 (by norm_num)

/-- A vector and its negative are not the edges of a pointed cone. -/
theorem not_isConeOver_line (a : ℕ) (L : Set (Set (Fin 2))) : ¬ IsConeOver a L (![![1, 0], ![-1, 0]] : Fin 2 → Fin 2 → ℝ) := fun h => by
  obtain ⟨q, -, h⟩ := (h.faces ∅).1 h.pointed
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp [dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

/-- The two unit vectors of the plane are a system of two points; the first form is `0` on the first one and positive on the second one. -/
theorem isFaceSystem_points : IsFaceSystem (J := Fin 2) (V := fun _ => Unit) 1 (fun _ => 0) (fun _ => Set.univ) fun j _ => (Pi.single j 1 : Fin 2 → ℝ) := by
  refine ⟨fun j => ⟨?_, trivial, fun _ => trivial, fun Z => ⟨fun _ => ?_, fun _ => trivial⟩⟩, fun j => Pi.single (1 - j) 1, ?_, ?_⟩
  · rw [Set.range_const]
    exact finrank_span_singleton fun h => by simpa using congrFun h j
  · by_cases h : () ∈ Z
    · exact ⟨0, by simp, fun v hv => (hv h).elim⟩
    · exact ⟨Pi.single j 1, fun v hv => (h hv).elim, by simp⟩
  · intro j _; fin_cases j <;> simp
  · intro i j ij _; fin_cases i <;> fin_cases j <;> simp at ij ⊢

/-- `scale s x` has the value `1` of the form `s`, if the value at `x` is not `0`. -/
theorem scale_value {n : ℕ} (s x : Fin n → ℝ) (h : s ⬝ᵥ x ≠ 0) : s ⬝ᵥ MarkedFacets.Marked.EveryDimension.scale s x = 1 := by
  simp [MarkedFacets.Marked.EveryDimension.scale, dotProduct_smul, h]

/-- On a set of names with the face list of a simplex, `(0, 1)` is a vertex flag of the segment and `(0, 0)` is not. -/
theorem isVertexFlag_seg : MarkedFacets.Marked.EveryDimension.IsVertexFlag (Set.univ : Set (Set (Fin 2))) ![0, 1] := by
  refine ⟨![{0}, Set.univ], fun _ => trivial, ?_, ?_, ?_, ?_⟩
  · intro i k ik
    fin_cases i <;> fin_cases k <;> simp at ik ⊢
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i; fin_cases i <;> simp
  · intro i k ik; fin_cases i <;> fin_cases k <;> simp at ik ⊢

theorem not_isVertexFlag_seg : ¬ MarkedFacets.Marked.EveryDimension.IsVertexFlag (Set.univ : Set (Set (Fin 2))) ![0, 0] := by
  rintro ⟨φ, -, -, -, h1, h2⟩
  exact h2 0 1 rfl (h1 0)

/-- Two columns with opposite directions are in the space `W(a)`, and two columns with the same direction are not. -/
theorem inFaceSpace_opposite : InFaceSpace (J := Fin 2) (d := 1) (fun _ => 0) ![fun _ _ => 1, fun _ _ => -1] := by
  refine ⟨fun j => ?_, fun i j ij t t0 h => ?_⟩
  · have : Subsingleton (Fin ((fun _ : Fin 2 => 0) j + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine LinearIndependent.of_subsingleton 0 fun h => ?_
    have := congrFun h 0
    fin_cases j <;> simp at this
  · have := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp at ij this <;> linarith

theorem not_inFaceSpace_same : ¬ InFaceSpace (J := Fin 2) (d := 1) (fun _ => 0) ![fun _ _ => 1, fun _ _ => 2] := fun h =>
  h.2 0 1 (by simp) (1 / 2) (by norm_num) (by ext r; simp)

/-- The same for the space `W_m`; the matrix of the first facet is `1`. -/
theorem inW_opposite : InW (J := Fin 2) (d := 1) 0 ![1, -1] := by
  refine ⟨fun j => ?_, rfl, fun i j ij t t0 h => ?_⟩
  · fin_cases j <;> simp
  · have := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp at ij this <;> linarith

theorem not_inW_same : ¬ InW (J := Fin 2) (d := 1) 0 ![1, 1] := fun h => h.2.2 0 1 (by simp) 1 one_pos (by simp)

/-- A constant map to `GL_3(ℝ)` is homotopic to one constant. On a space with two isolated points, a map whose determinants have different signs is not. -/
theorem homotopic_constant (S : Type) [TopologicalSpace S] : MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) fun _ : S => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨1, fun _ => 1, fun _ _ => continuous_const, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩

theorem not_homotopic_signs : ¬ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × Bool)) fun b : Bool => if b then (1 : Matrix (Fin 3) (Fin 3) ℝ) else -1 := by
  rintro ⟨K, H, h1, h2, h3, h4⟩
  have c : ∀ b, Continuous fun t : unitInterval => (H (t, b)).det := fun b =>
    Continuous.matrix_det (continuous_matrix fun i j => (h1 i j : Continuous _).comp (by fun_prop : Continuous fun t : unitInterval => (t, b)))
  have k : ∀ b, 0 < (H (0, b)).det ↔ 0 < (H (1, b)).det := fun b => by
    constructor <;> intro h <;> by_contra h' <;> push Not at h'
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c b) ⟨1, h'⟩ ⟨0, h.le⟩
      exact h2 _ ht
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c b) ⟨0, h'⟩ ⟨1, h.le⟩
      exact h2 _ ht
  have kt := k true
  have kf := k false
  rw [h3, h4] at kt kf
  have : ¬ 0 < (-1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [Matrix.det_neg]; norm_num
  simp only [ite_true, det_one, zero_lt_one, iff_true] at kt
  simp only [Bool.false_eq_true, ite_false] at kf
  exact this (kf.1 kt)

/-! ## The ring of a polytope -/

/-- Each polytope has a spanning forest, so Theorem J is not empty at this place. -/
theorem exists_isSpanningForest {V : Type} {d : ℕ} (P : V → Fin d → ℝ) : ∃ T, IsSpanningForest P T := by
  obtain ⟨T, h1, h2, h3⟩ := (offGraph P).exists_isAcyclic_reachable_eq_le
  exact ⟨T, h1, h2, fun x y h => by rw [h3]; exact h⟩

/-- `1 + y²` has no zero on the line, and `y` has one. -/
theorem mem_nonvanishing : (1 + X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) ∈ nonvanishing Set.univ := fun x _ => by
  simpa using (by positivity : 1 + x 0 ^ 2 ≠ 0)

theorem not_mem_nonvanishing : (X 0 : MvPolynomial (Fin 1) ℚ) ∉ nonvanishing Set.univ := fun h => h 0 trivial (by simp)

/-- The ideal `(y²)` has the one real zero `0`; the ideal `(1)` has none. -/
theorem realZeros_sq : realZeros (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)}) = {0} := by
  ext y
  constructor
  · intro h
    have := h _ (Ideal.subset_span rfl)
    ext k
    rw [Subsingleton.elim k 0]
    simpa using this
  · rintro rfl p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    simp

theorem realZeros_top : realZeros (⊤ : Ideal (MvPolynomial (Fin 1) ℚ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun y h => by simpa using h 1 trivial

/-- The value of a polynomial at a point is what it should be. -/
theorem evalAt_mk {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) (X : Set (σ → ℝ)) (x : σ → ℝ) (hx : x ∈ X) (hI : ∀ p ∈ I, aeval x p = (0 : ℝ)) (p : MvPolynomial σ ℚ) :
    evalAt I X x hx hI (algebraMap (MvPolynomial σ ℚ ⧸ I) (RingAt I X) (Ideal.Quotient.mk I p)) = aeval x p := by
  unfold evalAt
  rw [IsLocalization.lift_eq]
  rfl

/-- An element of `ℚ[x]/I` that becomes `0` in `RingAt I X` is annihilated by a polynomial without a zero on `X`. -/
theorem exists_of_eq_zero {σ : Type} (I : Ideal (MvPolynomial σ ℚ)) (X : Set (σ → ℝ)) (a : MvPolynomial σ ℚ ⧸ I) (h : algebraMap (MvPolynomial σ ℚ ⧸ I) (RingAt I X) a = 0) :
    ∃ s ∈ nonvanishing X, Ideal.Quotient.mk I s * a = 0 := by
  obtain ⟨⟨_, s, hs, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff ((nonvanishing X).map (Ideal.Quotient.mk I)) (RingAt I X) a).1 h
  exact ⟨s, hs, h⟩

/-- In the ring `B_I` of the ideal `(y²)` the element `y` is not `0`: multiplicities are kept. -/
theorem y_ne_zero : algebraMap (MvPolynomial (Fin 1) ℚ ⧸ Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)}) (IdealRing (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)})) (Ideal.Quotient.mk _ (X 0)) ≠ 0 := by
  intro h
  obtain ⟨s, hs, h⟩ := exists_of_eq_zero _ _ _ h
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_two] at h
  have h' : (X 0 : MvPolynomial (Fin 1) ℚ) ∣ s := by
    rwa [mul_dvd_mul_iff_right (X_ne_zero 0)] at h
  obtain ⟨t, rfl⟩ := h'
  exact hs 0 (by rw [realZeros_sq]; rfl) (by simp)

/-- The slack matrix of the segment: `1` at the pairs of a vertex and the opposite facet. It is normalized for each spanning forest. -/
theorem slack_seg (T : SimpleGraph (Fin 2 ⊕ Facet seg)) (hT : IsSpanningForest seg T) :
    (Function.uncurry fun a (g : Facet seg) => by classical exact if a ∈ g.1 then (0 : ℝ) else 1) ∈ normalizedSlack seg T := by
  classical
  refine ⟨fun a g h => by simp [h], fun a g h => by simp [h], fun a g h => ?_, fun r c => ?_⟩
  · have := hT.le h
    simp [offGraph] at this
    rcases this with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> simp [h']
  · obtain ⟨i, j, ij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
    exact Matrix.det_zero_of_row_eq ij (by ext k; simp [h])

/-- Each matrix with two rows belongs to the segment, because an affine function on the line has any two values at `0` and `1`. -/
theorem isSlackOf_seg (m : Fin 2 × Facet seg → ℝ) : IsSlackOf seg seg m := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun g => ⟨m (0, g), fun _ => m (1, g) - m (0, g), fun a => ?_⟩⟩
  fin_cases a <;> simp [seg]

/-! ## Positions -/

/-- The marked faces of a polytope are in the position of their own vectors. -/
theorem inPosition_self {d m : ℕ} {I : Fin m → Type} {V : Type} (w : V → Fin d → ℝ) (e : ∀ j, I j → V) (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) :
    InPosition w e fun j i => T (1, w (e j i)) := ⟨T, fun _ _ => 1, fun j i => ⟨one_pos, by simp⟩⟩

/-- Two segments in the plane, as lists of vectors of `ℝ^3`: the exchange of the two vertices of the first one changes the relative orientation, and neither value is `0`. -/
theorem relativeOrientation_exchange :
    relativeOrientation (d := 2) ![![1, 1, 0], ![0, 1, 0]] ![![1, 0, 1], ![0, 0, 1]] ![0, 1] ![0, 1] = -1 ∧
      relativeOrientation (d := 2) ![![0, 1, 0], ![1, 1, 0]] ![![1, 0, 1], ![0, 0, 1]] ![0, 1] ![0, 1] = 1 := by
  constructor <;> simp [relativeOrientation, Matrix.det_fin_three]

/-- The set of all lists is closed under linear bijections, and the empty set is excluded. -/
theorem isClosedUnderBijections_univ {d m : ℕ} {I : Fin m → Type} : IsClosedUnderBijections (Set.univ : Set (∀ j, I j → Fin (d + 1) → ℝ)) := ⟨⟨fun _ _ _ => 0, trivial⟩, fun _ _ _ _ => trivial⟩

theorem not_isClosedUnderBijections_empty {d m : ℕ} {I : Fin m → Type} : ¬ IsClosedUnderBijections (∅ : Set (∀ j, I j → Fin (d + 1) → ℝ)) := fun h => Set.not_nonempty_empty h.1

theorem isRationalSemialgebraic_univ {d m : ℕ} {I : Fin m → Type} : IsRationalSemialgebraic (Set.univ : Set (∀ j, I j → Fin (d + 1) → ℝ)) :=
  ⟨1, fun _ => ∅, fun _ => ∅, by ext; simp⟩

end AuditExtra.Sanity
