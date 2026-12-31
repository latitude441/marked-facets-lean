/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SolutionSystems
public import Library.FacetsJointBounded.EnoughFromWeld
public import Library.FacetsJointCompact.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`pol_cone`, `pol_same`, `pol_facet` translate the double description of a cone. Let x_w be the vertices and l_f the facet forms of a pointed cone in ℝ⁵ with interior, with the table Z(f, w) of the pairs with l_f(x_w) = 0.
(1) A form that is 0 at all vertices is 0, so the vertices span ℝ⁵. (2) A form that is ≥ 0 at all vertices is a sum Σ c_f l_f with c_f ≥ 0. So the faces are exactly the sets {w | Z(f, w) for all f in T}, where T is a set of facets: for the form
Σ c_f l_f take T = {f | c_f > 0}, and for T take the sum of its forms. These sets depend only on the table. So all members of a family with one table have the same faces. (3) The sum of all l_f is positive at each vertex, and the sum of the forms
that are 0 at x_v is 0 at x_v only. So the empty set and each vertex are faces. (4) The set of one facet f is a maximal proper face: a form that is 0 on it is a multiple of l_f.
`star`: the proof of (∗) of the paper is the proof of the library theorem `extC_w`, put together from the lemmas on the start (frames in one chart, triangles), the small copies, the stack, the fan, the motion of the cones, the push along the motion
and the weld at the marked facets; all of them are proved for a family that is only continuous, over any compact Hausdorff space. The hypothesis on the frame map is translated from the words of `Challenge.lean`. The result is a continuous family of
cones with one table, and (1) to (4) say that it is an extension. If S is empty there is nothing to prove.
`star_contractible`: over a contractible S the homotopy to a point, put before the frame map, joins it to a constant (`contr_null`).
`which_lists`. If the F_j are pairwise disjoint facets of a 4-polytope, then the form of the facet F_j is 0 on F_j and positive at each vertex outside F_j, so on each other F_i. Conversely let forms be given. The one system is a continuous
family over one point, and one point is contractible. So `star_contractible` gives a 4-polytope with the facets F_j.

=== FIDELITY
Printed (Section 10): "An extension of a family F_y, y ∈ S, of systems is a continuous family X_y of 4-polytopes with one face lattice that has the F_{1,y},…,F_{m,y} as pairwise disjoint facets. In this section we prove the following
statement. (∗) Let S be a compact semialgebraic set, and let F be a continuous family of systems of m ≥ 2 facets over S, with fixed face lists, whose joint frame map is homotopic to one constant. Then F has an extension."
Lean: `star`. S is any compact Hausdorff space, empty or not; a compact semialgebraic set is one. "Homotopic to one constant" is asked for one frame map A of the family, for some choice of continuous forms and of corners and some first facet j0, in the
words of `Challenge.lean`. `HasExtension`: vectors x_y(w) of ℝ⁵, continuous in y, that are for each y the vertices of a 4-polytope, as a cone in ℝ⁵ (Section 8: "a 4-polytope is a cone in E. Vertices are vectors up to positive factors"), with the
same faces for all y, and injective lists e_j of vertices without a common vertex, such that the vertices e_j are the vectors F_{j,y}, without a new factor, and form a facet.
`star_contractible` is not printed in the paper. It says that over a compact contractible space each continuous family has an extension. The proof of `which_lists` uses it for a space of one point.
Printed (Section 8.1): "Let F_1,…,F_m, m ≥ 2, be lists of vectors in E such that each F_j spans a hyperplane V_j of E and consists of the vertex vectors of the cone over a 3-polytope. We claim that F_1,…,F_m are pairwise disjoint facets of
some 4-polytope if and only if there are linear forms ℓ_1,…,ℓ_m with (1.3)."
Lean: `which_lists`, with the words of `Challenge.lean` for the lists and the forms. The library form with a polytope in ℝ⁴ is `PT4.Mf.sysM_iff`.
The printed proof takes the hull of the lists; the proof here takes the polytope from `star_contractible`.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `star` STRONGER, because S is any compact Hausdorff space. `which_lists` SAME. `PT4.Mf.sysM_iff` SAME, up to one linear bijection and positive factors.
-/

open Module Matrix unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## Cones over 4-polytopes, extensions -/

section
variable {W : Type}

/-- `Z` is the set of the names of the vertices of a face of the cone with the vertices `x`: the zero set of a linear form that is `≥ 0` on `x`. -/
def IsConeFace (x : W → Fin 5 → ℝ) (Z : Set W) : Prop := ∃ q : Fin 5 → ℝ, (∀ w ∈ Z, q ⬝ᵥ x w = 0) ∧ ∀ w, w ∉ Z → 0 < q ⬝ᵥ x w

/-- The vectors `x` of `ℝ⁵` are the vertices of a `4`-polytope, as a cone: they span `ℝ⁵`, and the empty set and each single vector are faces. -/
structure IsFourPolytope (x : W → Fin 5 → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = 5
  pointed : IsConeFace x ∅
  vertices : ∀ w, IsConeFace x {w}

/-- `Z` is the set of the names of the vertices of a facet: a maximal proper face. -/
def IsConeFacet (x : W → Fin 5 → ℝ) (Z : Set W) : Prop := IsConeFace x Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsConeFace x Z' → Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z
end

/-- The lists `F j` are pairwise disjoint facets, listed by `e`, of the `4`-polytope with the vertices `x`. -/
def AreDisjointFacets {W J : Type} {V : J → Type} (x : W → Fin 5 → ℝ) (e : ∀ j, V j → W) (F : ∀ j, V j → Fin 5 → ℝ) : Prop :=
  (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsConeFacet x (Set.range (e j))) ∧ ∀ j v, x (e j v) = F j v

/-- **An extension** of the family `F`: a continuous family `x` of `4`-polytopes with one face lattice that has the lists `F y j` as pairwise disjoint facets. -/
def HasExtension {S J : Type} [TopologicalSpace S] {V : J → Type} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (x : S → W → Fin 5 → ℝ) (e : ∀ j, V j → W), Continuous x ∧ (∀ y, IsFourPolytope (x y)) ∧ (∀ y y' Z, IsConeFace (x y) Z ↔ IsConeFace (x y') Z) ∧
    ∀ y, AreDisjointFacets (x y) e (F y)

section
open PT4.Dm PT4.Jl
variable {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV 5} {l : Φ → EV 5}

theorem sum_dot (c : Φ → ℝ) (z : EV 5) : (∑ f, c f • l f) ⬝ᵥ z = ∑ f, c f * (l f ⬝ᵥ z) := by
  rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]

/-- the faces from the table -/
theorem face_tab (P : Pol x l) {Z : Set W} : IsConeFace x Z ↔ ∃ T : Set Φ, Z = {w | ∀ f ∈ T, l f ⬝ᵥ x w = 0} := by
  classical
  constructor
  · rintro ⟨q, q0, q1⟩
    obtain ⟨c, c0, rfl⟩ := pol_dual P (y := q) fun w => by
      by_cases h : w ∈ Z
      · exact (q0 w h).ge
      · exact (q1 w h).le
    refine ⟨{f | 0 < c f}, Set.ext fun w => ⟨fun h f hf => ?_, fun h => ?_⟩⟩
    · have := q0 w h
      rw [sum_dot, Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (P.nn f w)] at this
      exact (mul_eq_zero.1 (this f (Finset.mem_univ f))).resolve_left (ne_of_gt hf)
    · by_contra n
      refine (q1 w n).ne' ?_
      rw [sum_dot]
      refine Finset.sum_eq_zero fun f _ => ?_
      rcases (c0 f).eq_or_lt with k | k
      · rw [← k, zero_mul]
      · rw [h f k, mul_zero]
  · rintro ⟨T, rfl⟩
    refine ⟨∑ f, (if f ∈ T then (1 : ℝ) else 0) • l f, fun w hw => ?_, fun w hw => ?_⟩
    · rw [sum_dot]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with h
      · rw [hw f h, mul_zero]
      · rw [zero_mul]
    · rw [sum_dot]
      simp only [Set.mem_ofPred_eq, not_forall] at hw
      obtain ⟨f, hf, h⟩ := hw
      refine Finset.sum_pos' (fun f _ => mul_nonneg (by split_ifs <;> norm_num) (P.nn f w)) ⟨f, Finset.mem_univ f, ?_⟩
      rw [ite_eq_left hf, one_mul]; exact pol_pos P h

theorem pol_cone (P : Pol x l) : IsFourPolytope x := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · have : Submodule.span ℝ (Set.range x) = ⊤ := by
      by_contra n
      obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
      have e : ∀ z : EV 5, f z = (fun i => f (Pi.single i 1)) ⬝ᵥ z := fun z => by
        rw [LinearMap.pi_apply_eq_sum_univ f z]; exact Finset.sum_congr rfl fun i _ => by
          rw [smul_eq_mul, mul_comm]; show _ = f (Pi.single i 1) * z i; congr 2; funext j; simp [Pi.single_apply, eq_comm]
      have z : (fun i => f (Pi.single i (1 : ℝ))) = 0 := PT4.JqT.spn0 P fun v => by
        rw [← e]; exact hf (Submodule.subset_span ⟨v, rfl⟩)
      exact f0 (LinearMap.ext fun y => by rw [e, z, zero_dotProduct]; rfl)
    rw [this, finrank_top]; simp
  · obtain ⟨q, hq⟩ := P.pos
    exact ⟨q, fun w h => h.elim, fun w _ => hq w⟩
  · refine (face_tab P).2 ⟨{f | l f ⬝ᵥ x v = 0}, Set.ext fun w => ⟨?_, fun h => ?_⟩⟩
    · rintro rfl f hf; exact hf
    · obtain ⟨c, hc⟩ := P.kv v (x w) h
      exact P.iv v w c hc

theorem pol_facet (P : Pol x l) (f : Φ) : IsConeFacet x {w | l f ⬝ᵥ x w = 0} := by
  refine ⟨⟨l f, fun w h => h, fun w h => pol_pos P h⟩, fun h => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := P.nz f
    exact hw.ne' (Set.eq_univ_iff_forall.1 h w)
  · rintro Z' ⟨q, q0, q1⟩ n s
    obtain ⟨c, rfl⟩ := P.kf f q fun w hw => q0 w (s hw)
    refine Set.Subset.antisymm (fun w hw => ?_) s
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 n
    have c0 : c ≠ 0 := by
      rintro rfl
      have := q1 u hu
      rw [zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this
    have := q0 w hw
    rw [smul_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left c0
end

section
open PT4.Dm PT4.Jl PT4.Jp PT4.Jq PT4.Mf
variable {S J : Type} [TopologicalSpace S] {V : J → Type}

/-- the library form of an extension gives an extension -/
theorem ext_of {l : J → S → EV 5} {F : S → ∀ j, V j → EV 5} (h : ExtM (Cn S) l F) : HasExtension F := by
  obtain ⟨W, Φ, fW, fΦ, x, m, Z, e, f, X, h1, -, h3, h4, h5⟩ := h
  have tab : ∀ y g, {w | m y g ⬝ᵥ x y w = 0} = {w | Z g w} := fun y g => Set.ext fun w => X.tab y g w
  refine ⟨W, fW, x, e, continuous_pi fun w => continuous_pi fun a => X.xr w a, fun y => pol_cone (X.pol y), fun y y' A => ?_, fun y => ⟨h4, fun i j ij v v' q => ?_, fun j => ?_, fun j v => h1 y j v⟩⟩
  · rw [face_tab (X.pol y), face_tab (X.pol y')]
    simp only [X.tab]
  · exact h5 i j ij (e i v) ((h3 i _).2 ⟨v, rfl⟩) ((h3 j _).2 ⟨v', q⟩)
  · have := pol_facet (X.pol y) (f j)
    rwa [tab, show {w | Z (f j) w} = Set.range (e j) from Set.ext fun w => (h3 j w).trans ⟨fun ⟨v, q⟩ => ⟨v, q.symm⟩, fun ⟨v, q⟩ => ⟨v, q.symm⟩⟩] at this

variable [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}

theorem ext_empty [IsEmpty S] (F : S → ∀ j, V j → Fin 5 → ℝ) : HasExtension F :=
  ⟨Σ j, V j, inferInstance, fun y => isEmptyElim y, fun j v => ⟨j, v⟩, continuous_of_const fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩

/-- **Statement (∗) of Section 10.** Let `S` be a compact Hausdorff space, for example a compact semialgebraic set, and let `F` be a continuous family of systems of at least two facets over `S`, with fixed face
lists, whose joint frame map is homotopic to one constant. Then `F` has an extension. -/
theorem star [CompactSpace S] [T2Space S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) (j0 : J) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) : HasExtension F := by
  rcases isEmpty_or_nonempty S with nS | nS
  · exact ext_empty F
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  choose B B' C using h3
  have N : NullFrMN j0 L F := ⟨l, a, b, c, d, B, B', A, h1, h2, C, r, h⟩
  obtain ⟨l', E⟩ := PT4.JqBd.extC_w PT4.JqE.weld S J j0 V L F J2 (fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF)))
    (fun y j => threePolytope_iff.1 ((hF y).1 j)) N
  exact ext_of E

/-- A supplement that the paper does not print. Over a compact contractible space each continuous family of systems of at least two facets has an extension. -/
theorem star_contractible [CompactSpace S] [T2Space S] [ContractibleSpace S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) : HasExtension F := by
  have c : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have j0 : J := Classical.choice (Fintype.card_pos_iff.1 (by omega))
  have sys : ∀ y, IsSysM (F y) := fun y => (sysM_iff J2 (K y)).2 ((hF y).2.imp fun _ => forms_iff.1)
  have nS : Nonempty S := inferInstance
  obtain ⟨l', E⟩ := PT4.JqBd.extC_w PT4.JqE.weld S J j0 V L F J2 c K (PT4.JqE.contr_null J2 c K sys j0)
  exact ext_of E
end

/-- **Section 8.1, which lists are systems.** Let `F j`, `j ∈ J`, be at least two lists of vectors, each with the vertices of a `3`-polytope. They are pairwise disjoint facets of some `4`-polytope if and only if there are
linear forms `l j` with `l j = 0` on `F j` and `l j > 0` on each other list. -/
theorem which_lists {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} (J2 : 2 ≤ Fintype.card J) {F : ∀ j, V j → Fin 5 → ℝ} (hF : ∀ j, IsThreePolytope (L j) (F j)) :
    (∃ (W : Type) (_ : Fintype W) (x : W → Fin 5 → ℝ) (e : ∀ j, V j → W), IsFourPolytope x ∧ AreDisjointFacets x e F) ↔ ∃ l, ArePositionForms F l := by
  constructor
  · rintro ⟨W, _, x, e, -, h1, h2, h3, h4⟩
    choose q q0 q1 using fun j => (h3 j).1
    refine ⟨q, fun j v => ?_, fun i j ij v => ?_⟩
    · rw [← h4]; exact q0 j _ ⟨v, rfl⟩
    · rw [← h4]; exact q1 i _ fun ⟨v', h⟩ => h2 i j ij v' v h
  · intro l
    obtain ⟨W, fW, x, e, -, h1, -, h3⟩ := star_contractible (S := Unit) (F := fun _ => F) J2 continuous_const fun _ => ⟨hF, l⟩
    exact ⟨W, fW, x (), e, h1 (), h3 ()⟩

end MarkedFacets.Remarks
