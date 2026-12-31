/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Sanity
public import MarkedFacets.TameFrameMap
public import MarkedFacets.StepTwelveFour
public import MarkedFacets.IndependentFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Objects that satisfy the hypotheses of the headline theorems

These objects show that no headline theorem is empty. The basic set is one point (the space `ℝ^0`). The systems are two tetrahedra in `ℝ^5` for the theorems on facets, and two segments with
independent spans for the theorems on faces. `Hypotheses.lean` states, for each theorem, that its hypotheses hold for some objects.
-/

set_option linter.unusedVariables false

namespace AuditExtra.Witness

open MvPolynomial Module Matrix
open MarkedFacets.Challenge AuditExtra.Challenge
open MarkedFacets.Marked

/-! ## One point -/

/-- The space `ℝ^0`, as a set of points. -/
abbrev S0 : Set (Fin 0 → ℝ) := Set.univ

theorem basic0 : IsBasic S0 := ⟨∅, ∅, by simp⟩
theorem ne0 : S0.Nonempty := ⟨0, trivial⟩
theorem compact0 : IsCompact S0 := Set.finite_univ.isCompact

theorem const_regular {ν : Type} {S : Set (ν → ℝ)} (q : ℚ) : IsRegularOn S fun _ => (q : ℝ) := ⟨C q, 1, fun y => by simp⟩

/-! ## Simplices -/

/-- The simplex with the vertices `0, e_1, …, e_n`. -/
def simplex (n : ℕ) : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 fun i => Pi.single i 1

theorem simplex_indep (n : ℕ) : AffineIndependent ℝ (simplex n) := by
  refine (affineIndependent_iff_of_fintype ℝ (simplex n)).2 fun w h0 h1 => ?_
  rw [Finset.weightedVSub_eq_linear_combination _ h0, Fin.sum_univ_succ] at h1
  have k : ∀ i : Fin n, w i.succ = 0 := fun i => by
    have := congrFun h1 i
    simpa [simplex, Finset.sum_apply, Pi.single_apply] using this
  intro i
  refine Fin.cases ?_ k i
  rw [Fin.sum_univ_succ] at h0
  simpa [k] using h0

theorem simplex_polytope (n : ℕ) : IsPolytope (simplex n) :=
  ⟨(simplex_indep n).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp), fun s x h => ((simplex_indep n).mem_affineSpan_iff x s).1 (convexHull_subset_affineSpan _ h)⟩

theorem simplex_rational (n : ℕ) (i : Fin (n + 1)) (k : Fin n) : ∃ q : ℚ, simplex n i k = q := by
  refine Fin.cases ⟨0, by simp [simplex]⟩ (fun i => ?_) i
  by_cases h : k = i
  · exact ⟨1, by simp [simplex, h]⟩
  · exact ⟨0, by simp [simplex, h]⟩

/-- A polytope as a realization of itself. -/
def self {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (h : IsPolytope v) : Realization v := ⟨v, h, fun Z => by simp⟩

/-- The vertices `e_1, …, e_n` are a facet of the simplex. -/
theorem simplex_facet (n : ℕ) : IsFacet (simplex n) {i | i ≠ 0} := by
  refine ⟨⟨1, fun _ => -1, fun i => ?_, ?_⟩, fun h => ?_, fun Z _ h => ?_⟩
  · refine Fin.cases (by simp [simplex]) (fun i => ?_) i
    simp [simplex, Pi.single_apply]
  · ext i
    refine Fin.cases (by simp [simplex]) (fun i => ?_) i
    simp [simplex, Pi.single_apply, Fin.succ_ne_zero]
  · have : (0 : Fin (n + 1)) ∈ {i : Fin (n + 1) | i ≠ 0} := h ▸ Set.mem_univ _
    exact this rfl
  · by_cases h0 : (0 : Fin (n + 1)) ∈ Z
    · right
      refine Set.eq_univ_of_forall fun i => ?_
      by_cases q : i = 0
      · rw [q]; exact h0
      · exact h q
    · left
      refine Set.Subset.antisymm (fun i hi q => h0 (q ▸ hi)) h

/-! ## Two tetrahedra in one position -/

/-- The vectors `e_0, …, e_3` and the vectors `e_0 + e_4, …, e_3 + e_4`. -/
def tetraQ : Fin 2 → Fin 4 → Fin 5 → ℚ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]], ![![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 1]]]

/-- The same with real entries. -/
def tetra (j : Fin 2) (v : Fin 4) (a : Fin 5) : ℝ := (tetraQ j v a : ℝ)

theorem tetra_li (j : Fin 2) : LinearIndependent ℝ (tetra j) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h' := congrFun h i.castSucc
  fin_cases j <;> fin_cases i <;> simpa [Fin.sum_univ_four, tetra, tetraQ] using h'

theorem tetra_list (j : Fin 2) : EveryDimension.IsFacetList 4 Set.univ (tetra j) := EveryDimension.facetList_iff.2 (PT4.Noc.facA_li (D := 3) (tetra_li j))

/-- The two forms: `x_4`, and `x_0 + x_1 + x_2 + x_3 - x_4`. -/
def forms : Fin 2 → Fin 5 → ℝ := ![![0, 0, 0, 0, 1], ![1, 1, 1, 1, -1]]

theorem tetra_forms : EveryDimension.ArePositionForms (d := 4) (V := fun _ => Fin 4) tetra forms := by
  constructor
  · intro j v; fin_cases j <;> fin_cases v <;> simp [dotProduct, Fin.sum_univ_five, tetra, tetraQ, forms]
  · intro i j ij v; fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (fin_cases v <;> simp [dotProduct, Fin.sum_univ_five, tetra, tetraQ, forms])

theorem tetra_family (ν : Type) (S : Set (ν → ℝ)) : EveryDimension.IsRegularFamily (V := fun _ : Fin 2 => Fin 4) 4 (fun _ => Set.univ) fun _ : S => tetra :=
  ⟨fun j v a => const_regular (tetraQ j v a), fun _ => ⟨tetra_list, forms, tetra_forms⟩⟩

theorem tetra_family' (ν : Type) (S : Set (ν → ℝ)) : IsRegularFamily (V := fun _ : Fin 2 => Fin 4) (fun _ => Set.univ) fun _ : S => tetra := EveryDimension.family_four.1 (tetra_family ν S)

/-- The functions with algebraic values. -/
theorem algebraic_cls (X : Type) : PT4.Jc.FunCls {f : X → ℝ | ∀ x, IsAlgebraic ℚ (f x)} where
  con _ h := fun _ => h
  add _ h _ h' := fun x => (h x).add (h' x)
  mul _ h _ h' := fun x => (h x).mul (h' x)
  inv _ h _ := fun x => (h x).inv
  sqrt f h p := fun x => IsAlgebraic.of_pow (n := 2) two_pos (by rw [Real.sq_sqrt (p x).le]; exact h x)

theorem tetra_algebraic (j v a) : IsAlgebraic ℚ (tetra j v a) := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (tetraQ j v a)

theorem semialgebraic0 : PT4.Jc.FunCls (SemialgebraicFunctions S0) := by
  obtain ⟨E, H, h⟩ := basic0
  have e : SemialgebraicFunctions S0 = PT4.Jc.CD S0 := PT4.Jf.csF_eq (by rw [show S0 = PT4.Ari.Basic E H from h]; exact PT4.Jc.basic_dn _ _)
  rw [e]; exact PT4.Jf.cd_cls S0

theorem homotopies0 : PT4.Jc.FunCls (SemialgebraicHomotopies S0) := by
  obtain ⟨E, H, h⟩ := basic0
  have e : SemialgebraicHomotopies S0 = PT4.Jc.CDT S0 := PT4.Jf.csG_eq (by rw [show S0 = PT4.Ari.Basic E H from h]; exact PT4.Jc.basic_dn _ _)
  rw [e]; exact (PT4.Jk.cdt_kcls S0).cls

/-- The constant family of two tetrahedra over one point is realized. -/
theorem tetra_realized : IsRealized (V := fun _ : Fin 2 => Fin 4) fun _ : S0 => tetra := by
  have F := tetra_family (Fin 0) S0
  have : Nonempty S0 := ⟨⟨0, trivial⟩⟩
  obtain ⟨⟨l, v, c1, c2, c3⟩, h⟩ := EveryDimension.frame_map_of_class 4 (S := S0) (by simp) (algebraic_cls S0) (F := fun _ => tetra) (L := fun _ => Set.univ) (fun j v a _ => tetra_algebraic j v a) F.2 (0 : Fin 2)
  obtain ⟨A, a1, -, a3, a4⟩ := h l v ⟨c1, c2, c3⟩
  have one : ∀ y : S0, y = ⟨0, trivial⟩ := fun y => Subsingleton.elim _ _
  refine EveryDimension.realized_four.1 ((EveryDimension.joint_every_dimension 4 le_rfl basic0 ne0 (by simp) F 0).1.2 ⟨l, v, A, ⟨fun j i => ?_, c2, c3⟩, a1, fun j => A j ⟨0, trivial⟩, fun j x => A j x.2, fun j a b => ?_, fun x => a3 _, fun j y => ?_, fun j y => rfl⟩)
  · have : (fun y => l j y i) = fun _ => l j ⟨0, trivial⟩ i := funext fun y => by rw [one y]
    rw [this]; exact semialgebraic0.con _ (c1 j i _)
  · have : (fun x : unitInterval × S0 => A j x.2 a b) = fun _ => A j ⟨0, trivial⟩ a b := funext fun x => by rw [one x.2]
    rw [this]; exact homotopies0.con _ (a4 j a b _)
  · exact congrArg (A j) (one y)

theorem tetra_bounded : IsBounded (V := fun _ : Fin 2 => Fin 4) (fun _ => Set.univ) fun _ : S0 => tetra := by
  refine ⟨fun _ => 1, fun _ _ _ => 1, {tetra}, fun _ => by simp, fun i n => ?_, fun j v => .constant isAlgebraic_one, fun _ _ _ => one_pos, isCompact_singleton, ?_, fun y => by simp⟩
  · by_cases h : i = n
    · subst h; simpa using IsExplicit.constant (S := S0) isAlgebraic_one
    · simpa [Matrix.one_apply_ne h] using IsExplicit.constant (S := S0) isAlgebraic_zero
  · rintro _ rfl; exact (tetra_family' (Fin 0) S0).2 ⟨0, trivial⟩

/-! ### A corner of a tetrahedron -/

theorem twoFace_iff {Z : Set (Fin 4)} : IsTwoFace Set.univ Z ↔ ∃ x, Z = {x}ᶜ := by
  constructor
  · rintro ⟨-, h, h'⟩
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem Z).1 h
    exact ⟨x, (h' {x}ᶜ trivial (fun q => (q ▸ Set.mem_univ x : x ∈ ({x}ᶜ : Set (Fin 4))) rfl) fun y hy q => hx (q ▸ hy)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨trivial, fun q => (q ▸ Set.mem_univ x : x ∈ ({x}ᶜ : Set (Fin 4))) rfl, fun Z' _ h h' => Set.Subset.antisymm (fun y hy q => h ?_) h'⟩
    refine Set.eq_univ_of_forall fun z => ?_
    by_cases k : z = x
    · rw [k, ← show y = x from q]; exact hy
    · exact h' k

theorem edge_iff {u v : Fin 4} : IsEdge Set.univ u v ↔ u ≠ v := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun w hw => ?_⟩⟩
  by_contra! q
  exact hw {w}ᶜ (twoFace_iff.2 ⟨w, rfl⟩) q.1.symm q.2.symm rfl

theorem corner : IsCorner (Set.univ : Set (Set (Fin 4))) 0 1 2 3 := by
  refine ⟨edge_iff.2 (by decide), edge_iff.2 (by decide), edge_iff.2 (by decide), by decide, by decide, by decide, {3}ᶜ, {2}ᶜ, twoFace_iff.2 ⟨3, rfl⟩, twoFace_iff.2 ⟨2, rfl⟩, by simp, by simp, fun Z hZ h0 h1 => ?_, fun w hw h => ?_, fun w hw h => ?_⟩
  · obtain ⟨x, rfl⟩ := twoFace_iff.1 hZ
    fin_cases x
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact .inr rfl
    · exact .inl rfl
  · have := edge_iff.1 hw
    fin_cases w <;> simp at this h ⊢
  · have := edge_iff.1 hw
    fin_cases w <;> simp at this h ⊢

/-- The joint frame map of the constant family of two tetrahedra, for constant forms and one corner of each tetrahedron. -/
theorem tetra_frameMap : ∃ A, IsJointFrameMap (V := fun _ : Fin 2 => Fin 4) (ContinuousFunctions S0) (fun _ => Set.univ) (fun _ : S0 => tetra) 0 A := by
  have : Nonempty S0 := ⟨⟨0, trivial⟩⟩
  have fl : ∀ j : Fin 2, EveryDimension.IsVertexFlag (Set.univ : Set (Set (Fin 4))) ![0, 1, 2, 3] := fun j => StepTwelve.corner_is_vertex_flag (tetra_list j) corner
  obtain ⟨-, h⟩ := EveryDimension.frame_map_of_class 4 (S := S0) (by simp) (EveryDimension.cls_continuous S0) (F := fun _ => tetra) (L := fun _ => Set.univ) (fun j v a => continuous_const) (tetra_family (Fin 0) S0).2 (0 : Fin 2)
  obtain ⟨A, a1, -⟩ := h (fun j _ => forms j) (fun _ => ![0, 1, 2, 3]) ⟨fun _ _ => continuous_const, fun _ => tetra_forms, fl⟩
  have e : ∀ j : Fin 2, frame (V := fun _ => Fin 4) forms tetra (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) j = EveryDimension.frame (d := 4) (V := fun _ => Fin 4) forms tetra (fun _ => ![0, 1, 2, 3]) j := fun j => by
    funext n; fin_cases n <;> rfl
  refine ⟨A, fun j _ => forms j, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3, ⟨fun _ _ => continuous_const, fun _ => tetra_forms, fun _ => corner⟩, fun y j n => ?_⟩
  have := a1 y j n
  simp only [e]
  exact this

/-! ## Two segments with independent spans -/

/-- The vectors `e_0, e_1` and the vectors `e_2, e_3`. -/
def segsQ : Fin 2 → Fin 2 → Fin 5 → ℚ := ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]], ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]]

/-- The same with real entries. -/
def segs (j v : Fin 2) (a : Fin 5) : ℝ := (segsQ j v a : ℝ)

theorem segs_li (j : Fin 2) : LinearIndependent ℝ (segs j) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  fin_cases j <;> fin_cases i <;> simp [Fin.sum_univ_two, segs, segsQ] at h0 h1 h2 h3 ⊢ <;> assumption

theorem segs_forms : EveryDimension.ArePositionForms (d := 4) (V := fun _ => Fin 2) segs ![![0, 0, 1, 1, 0], ![1, 1, 0, 0, 0]] := by
  constructor
  · intro j v; fin_cases j <;> fin_cases v <;> simp [dotProduct, Fin.sum_univ_five, segs, segsQ]
  · intro i j ij v; fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (fin_cases v <;> simp [dotProduct, Fin.sum_univ_five, segs, segsQ])

theorem segs_family : FacesEveryDimension.IsRegularFamilyOfFaces (V := fun _ : Fin 2 => Fin 2) 4 (fun _ => 1) (fun _ => Set.univ) fun _ : S0 => segs :=
  ⟨fun j v a => const_regular (segsQ j v a), fun _ => ⟨fun j => FacesEveryDimension.faceList_iff.2 (PT4.Noc.facA_li (D := 3) (a := 1) (segs_li j)), _, segs_forms⟩⟩

theorem segs_independent : iSupIndep fun j => Submodule.span ℝ (Set.range (segs j)) := by
  refine (iSupIndep_pair (i := (0 : Fin 2)) (j := 1) (by decide) fun k => by fin_cases k <;> simp).2 ?_
  have z : ∀ (j : Fin 2) (a : Fin 5), (∀ v, segs j v a = 0) → ∀ x ∈ Submodule.span ℝ (Set.range (segs j)), x a = 0 := fun j a h x hx => by
    have : Submodule.span ℝ (Set.range (segs j)) ≤ LinearMap.ker (LinearMap.proj a : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) := Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h v)
    exact this hx
  rw [Submodule.disjoint_def]
  intro x h0 h1
  funext a
  fin_cases a
  · exact z 1 0 (fun v => by fin_cases v <;> simp [segs, segsQ]) x h1
  · exact z 1 1 (fun v => by fin_cases v <;> simp [segs, segsQ]) x h1
  · exact z 0 2 (fun v => by fin_cases v <;> simp [segs, segsQ]) x h0
  · exact z 0 3 (fun v => by fin_cases v <;> simp [segs, segsQ]) x h0
  · exact z 0 4 (fun v => by fin_cases v <;> simp [segs, segsQ]) x h0

/-! ## The shape space of a point -/

theorem point_class (c : ShapeSpace (simplex 0)) : c = classOf (self (simplex_polytope 0)) := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep c
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => funext fun k => k.elim0))

/-- The shape space of a point is one point. -/
noncomputable def pointShape : ShapeSpace (simplex 0) ≃ₜ S0 where
  toFun _ := ⟨0, trivial⟩
  invFun _ := classOf (self (simplex_polytope 0))
  left_inv c := (point_class c).symm
  right_inv y := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

theorem pointShape_biregular : IsBiregular pointShape := ⟨fun n => n.elim0, fun _ => self (simplex_polytope 0), fun _ => rfl, fun _ k => k.elim0⟩

/-- The field of the rational numbers in `ℝ`. -/
noncomputable def ratField : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem ratField_finite : FiniteDimensional ℚ ratField :=
  Module.Finite.of_surjective (Algebra.linearMap ℚ ratField) (by
    rintro ⟨_, q, rfl⟩
    exact ⟨q, Subtype.ext (by simp)⟩)

end AuditExtra.Witness
