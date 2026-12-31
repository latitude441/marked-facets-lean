/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Witness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The hypotheses of the headline theorems can hold

Each theorem says that the hypotheses of one headline theorem hold for some objects. The objects are in `Witness.lean`.
-/

set_option linter.unusedVariables false

namespace AuditExtra.Hypotheses

open MvPolynomial AuditExtra.Witness

/-- `MarkedFacets.Solution.theorem_A` has no hypothesis on `j` and `d`; the values `j = 3`, `d = 4` are in the range. -/
theorem theorem_A : ∃ (j : ℕ) (d : ℕ), True := ⟨3, 4, trivial⟩

/-- The hypotheses of `MarkedFacets.Solution.corollary_1_1` hold. A tetrahedron with rational vertices, `d = 4`. -/
theorem corollary_1_1 :
    ∃ (d : ℕ),
      4 ≤ d ∧
        ∃ (I : Type) (inst : Fintype I) (G : I → Fin (d - 1) → ℝ),
          MarkedFacets.Challenge.IsPolytope G ∧
            ∃ (G' : I → Fin (d - 1) → ℝ),
              MarkedFacets.Challenge.IsPolytope G' ∧
                MarkedFacets.Challenge.IsProjIso G G' (Equiv.refl I) ∧
                  ∀ (i : I) (a : Fin (d - 1)), IsAlgebraic ℚ (G' i a) :=
  ⟨4, le_rfl, Fin 4, inferInstance, simplex 3, simplex_polytope 3, simplex 3, simplex_polytope 3,
    ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩, fun i a => by
      obtain ⟨q, hq⟩ := simplex_rational 3 i a
      rw [hq]; exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q⟩

/-- The hypotheses of `MarkedFacets.Solution.corollary_1_2` hold. One marked vertex, `d = 4`, over one point. -/
theorem corollary_1_2 :
    ∃ (d : ℕ),
      4 ≤ d ∧
        ∃ (n : ℕ) (S : Set (Fin n → ℝ)),
          MarkedFacets.Challenge.IsBasic S ∧
            S.Nonempty ∧
              ∃ (m : ℕ) (I : Fin m → Type),
                (∀ (j : Fin m), Finite (I j)) ∧
                  ∃ (r : Fin m → ℕ) (G : (j : Fin m) → I j → Fin (r j) → ℝ),
                    (∀ (j : Fin m), r j < d) ∧
                      (∀ (j : Fin m), MarkedFacets.Challenge.IsPolytope (G j)) ∧
                        ∃ (k : Fin m → ℕ) (T : (j : Fin m) → Set (Fin (k j) → ℝ)) (Ψ :
                          (j : Fin m) → MarkedFacets.Challenge.ShapeSpace (G j) ≃ₜ ↑(T j)),
                          (∀ (j : Fin m), MarkedFacets.Challenge.IsBiregular (Ψ j)) ∧
                            ∃ (f : (j : Fin m) → ↑S → ↑(T j)),
                              ∀ (j : Fin m), MarkedFacets.Challenge.IsRegularMap (f j) :=
  ⟨4, le_rfl, 0, S0, basic0, ne0, 1, fun _ => Fin 1, fun _ => inferInstance, fun _ => 0, fun _ => simplex 0, fun _ => by norm_num, fun _ => simplex_polytope 0,
    fun _ => 0, fun _ => S0, fun _ => pointShape, fun _ => pointShape_biregular, fun _ => id, fun _ k => k.elim0⟩

/-- The hypotheses of `MarkedFacets.Solution.corollary_1_3` hold. A triangle over the field of the rational numbers, `d = 4`. -/
theorem corollary_1_3 :
    ∃ (d : ℕ) (k : ℕ),
      4 ≤ d ∧
        1 ≤ k ∧
          ∃ (K : Fin k → Subfield ℝ),
            (∀ (i : Fin k), FiniteDimensional ℚ ↥(K i)) ∧
              ∃ (I : Type),
                Finite I ∧
                  ∃ (r : ℕ) (G : I → Fin r → ℝ),
                    r < d ∧
                      MarkedFacets.Challenge.IsPolytope G ∧
                        ∃ (F : Fin k → MarkedFacets.Challenge.Realization G),
                          ∀ (i : Fin k) (x : I) (a : Fin r), (F i).1 x a ∈ K i :=
  ⟨4, 1, le_rfl, le_rfl, fun _ => ratField, fun _ => ratField_finite, Fin 3, inferInstance, 2, simplex 2, by norm_num, simplex_polytope 2,
    fun _ => self (simplex_polytope 2), fun _ x a => by
      obtain ⟨q, hq⟩ := simplex_rational 2 x a
      exact ⟨q, (eq_ratCast (algebraMap ℚ ℝ) q).trans hq.symm⟩⟩

/-- The hypotheses of `MarkedFacets.Solution.corollary_1_4` hold. Two marked triangles, `d = 4`, and the set of all pairs of classes. -/
theorem corollary_1_4 :
    ∃ (d : ℕ),
      4 ≤ d ∧
        ∃ (m : ℕ) (I : Fin m → Type),
          (∀ (j : Fin m), Finite (I j)) ∧
            ∃ (r : Fin m → ℕ) (G : (j : Fin m) → I j → Fin (r j) → ℝ),
              (∀ (j : Fin m), r j < d) ∧
                (∀ (j : Fin m), MarkedFacets.Challenge.IsPolytope (G j)) ∧
                  ∃ (X : Set ((j : Fin m) → MarkedFacets.Challenge.ShapeSpace (G j))), True :=
  ⟨4, le_rfl, 2, fun _ => Fin 3, fun _ => inferInstance, fun _ => 2, fun _ => simplex 2, fun _ => by norm_num, fun _ => simplex_polytope 2, Set.univ, trivial⟩

/-- The hypotheses of `MarkedFacets.Solution.theorem_D` hold. A simplex of dimension 4 with one marked facet, over one point. -/
theorem theorem_D :
    ∃ (d : ℕ),
      4 ≤ d ∧
        ∃ (n : ℕ) (S : Set (Fin n → ℝ)),
          MarkedFacets.Challenge.IsBasic S ∧
            S.Nonempty ∧
              ∃ (A : Type),
                Finite A ∧
                  ∃ (X : ↑S → A → Fin d → ℝ),
                    (∀ (a : A) (k : Fin d), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) => X y a k) ∧
                      (∀ (y : ↑S), MarkedFacets.Challenge.IsPolytope (X y)) ∧
                        (∀ (y y' : ↑S) (Z : Set A),
                            MarkedFacets.Challenge.IsFace (X y) Z ↔ MarkedFacets.Challenge.IsFace (X y') Z) ∧
                          ∃ (𝓕 : Set (Set A)),
                            (∀ (y : ↑S), ∀ G ∈ 𝓕, MarkedFacets.Challenge.IsFacet (X y) G) ∧
                              (∀ G ∈ 𝓕, ∀ G' ∈ 𝓕, G ≠ G' → Disjoint G G') ∧ ∃ (N : ℕ), True :=
  ⟨4, le_rfl, 0, S0, basic0, ne0, Fin 5, inferInstance, fun _ => simplex 4, fun a k => by
      obtain ⟨q, hq⟩ := simplex_rational 4 a k
      simp only [hq]; exact const_regular q, fun _ => simplex_polytope 4, fun _ _ _ => Iff.rfl, {{i | i ≠ 0}},
    fun _ G hG => by rw [Set.mem_singleton_iff.1 hG]; exact simplex_facet 4,
    fun G hG G' hG' n => absurd ((Set.mem_singleton_iff.1 hG).trans (Set.mem_singleton_iff.1 hG').symm) n, 0, trivial⟩

/-- The hypotheses of `MarkedFacets.Solution.theorem_E` hold. Two tetrahedra in one position, over one point. -/
theorem theorem_E :
    ∃ (ν : Type) (inst : Fintype ν) (S : Set (ν → ℝ)),
      MarkedFacets.Challenge.IsBasic S ∧
        S.Nonempty ∧
          ∃ (J : Type) (inst : Fintype J),
            2 ≤ Fintype.card J ∧
              ∃ (V : J → Type) (inst : (j : J) → Fintype (V j)) (L : (j : J) → Set (Set (V j))) (F :
                ↑S → (j : J) → V j → Fin 5 → ℝ),
                MarkedFacets.Challenge.IsRegularFamily L F ∧
                  MarkedFacets.Challenge.IsRealized F ∧ ∃ (j0 : J), True :=
  ⟨Fin 0, inferInstance, S0, basic0, ne0, Fin 2, inferInstance, by simp, fun _ => Fin 4, fun _ => inferInstance, fun _ => Set.univ, fun _ => tetra, tetra_family' _ _, tetra_realized, 0, trivial⟩

/-- The hypotheses of `MarkedFacets.Solution.theorem_F` hold. Two tetrahedra in one position, over one point. -/
theorem theorem_F :
    ∃ (ν : Type) (inst : Fintype ν) (S : Set (ν → ℝ)),
      MarkedFacets.Challenge.IsBasic S ∧
        S.Nonempty ∧
          ∃ (V : Fin 2 → Type) (inst : (j : Fin 2) → Fintype (V j)) (L : (j : Fin 2) → Set (Set (V j))) (F :
            ↑S → (j : Fin 2) → V j → Fin 5 → ℝ), MarkedFacets.Challenge.IsRegularFamily L F :=
  ⟨Fin 0, inferInstance, S0, basic0, ne0, fun _ => Fin 4, fun _ => inferInstance, fun _ => Set.univ, fun _ => tetra, tetra_family' _ _⟩

/-- The hypotheses of `AuditExtra.Solution.theorem_G_a` hold. Two tetrahedra in one position, over one point. -/
theorem theorem_G_a :
    ∃ (ν : Type) (inst : Fintype ν) (S : Set (ν → ℝ)),
      MarkedFacets.Challenge.IsBasic S ∧
        S.Nonempty ∧
          IsCompact S ∧
            ∃ (J : Type) (inst : Fintype J),
              2 ≤ Fintype.card J ∧
                ∃ (V : J → Type) (inst_1 : (j : J) → Fintype (V j)) (L : (j : J) → Set (Set (V j))) (F :
                  ↑S → (j : J) → V j → Fin 5 → ℝ),
                  MarkedFacets.Challenge.IsRegularFamily L F ∧
                    ∃ (j0 : J) (A : J → ↑S → Matrix (Fin 4) (Fin 4) ℝ),
                      MarkedFacets.Challenge.IsJointFrameMap (MarkedFacets.Challenge.ContinuousFunctions ↑S) L F
                        j0 A :=
  by
  obtain ⟨A, hA⟩ := tetra_frameMap
  exact ⟨Fin 0, inferInstance, S0, basic0, ne0, compact0, Fin 2, inferInstance, by simp, fun _ => Fin 4, fun _ => inferInstance, fun _ => Set.univ, fun _ => tetra, tetra_family' _ _, 0, A, hA⟩

/-- The hypotheses of `MarkedFacets.Solution.theorem_G_b` hold. Two tetrahedra in one position, over one point. -/
theorem theorem_G_b :
    ∃ (ν : Type) (inst : Fintype ν) (S : Set (ν → ℝ)),
      MarkedFacets.Challenge.IsBasic S ∧
        S.Nonempty ∧
          ∃ (J : Type) (inst : Fintype J),
            2 ≤ Fintype.card J ∧
              ∃ (V : J → Type) (inst : (j : J) → Fintype (V j)) (L : (j : J) → Set (Set (V j))) (F :
                ↑S → (j : J) → V j → Fin 5 → ℝ),
                MarkedFacets.Challenge.IsRegularFamily L F ∧ MarkedFacets.Challenge.IsBounded L F :=
  ⟨Fin 0, inferInstance, S0, basic0, ne0, Fin 2, inferInstance, by simp, fun _ => Fin 4, fun _ => inferInstance, fun _ => Set.univ, fun _ => tetra, tetra_family' _ _, tetra_bounded⟩

/-- The hypotheses of `MarkedFacets.Solution.theorem_H` hold. Two tetrahedra in one position, `d = 4`, over one point. -/
theorem theorem_H :
    ∃ (d : ℕ),
      NeZero d ∧
        4 ≤ d ∧
          ∃ (ν : Type) (inst : Fintype ν) (S : Set (ν → ℝ)),
            MarkedFacets.Challenge.IsBasic S ∧
              S.Nonempty ∧
                ∃ (J : Type) (inst : Fintype J),
                  2 ≤ Fintype.card J ∧
                    ∃ (V : J → Type) (inst : (j : J) → Fintype (V j)) (L : (j : J) → Set (Set (V j))) (F :
                      ↑S → (j : J) → V j → Fin (d + 1) → ℝ),
                      MarkedFacets.Marked.EveryDimension.IsRegularFamily d L F ∧ ∃ (j0 : J), True :=
  ⟨4, inferInstance, le_rfl, Fin 0, inferInstance, S0, basic0, ne0, Fin 2, inferInstance, by simp, fun _ => Fin 4, fun _ => inferInstance, fun _ => Set.univ, fun _ => tetra, tetra_family _ _, 0, trivial⟩

/-- The hypotheses of `MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension` hold. Two segments with independent spans, `d = 4`, over one point. -/
theorem theorem_I :
    ∃ (ν : Type) (J : Type) (inst : Fintype ν) (inst : Fintype J) (V : J → Type) (inst_1 :
      (j : J) → Fintype (V j)) (S : Set (ν → ℝ)) (L : (j : J) → Set (Set (V j))) (d : ℕ),
      4 ≤ d ∧
        MarkedFacets.Challenge.IsBasic S ∧
          S.Nonempty ∧
            2 ≤ Fintype.card J ∧
              ∃ (a : J → ℕ) (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ),
                MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F :=
  ⟨Fin 0, Fin 2, inferInstance, inferInstance, fun _ => Fin 2, fun _ => inferInstance, S0, fun _ => Set.univ, 4, le_rfl, basic0, ne0, by simp, fun _ => 1, fun _ => segs, segs_family⟩

/-- The hypotheses of `MarkedFacets.Marked.FacesEveryDimension.independent_faces` hold. Two segments with independent spans, `d = 4`, over one point. -/
theorem corollary_1_6 :
    ∃ (ν : Type) (J : Type) (inst : Fintype ν) (inst : Fintype J) (V : J → Type) (inst_1 :
      (j : J) → Fintype (V j)) (S : Set (ν → ℝ)) (L : (j : J) → Set (Set (V j))) (d : ℕ),
      4 ≤ d ∧
        MarkedFacets.Challenge.IsBasic S ∧
          S.Nonempty ∧
            2 ≤ Fintype.card J ∧
              ∃ (a : J → ℕ) (F : ↑S → (j : J) → V j → Fin (d + 1) → ℝ),
                MarkedFacets.Marked.FacesEveryDimension.IsRegularFamilyOfFaces d a L F ∧
                  ∀ (y : ↑S), iSupIndep fun (j : J) => Submodule.span ℝ (Set.range (F y j)) :=
  ⟨Fin 0, Fin 2, inferInstance, inferInstance, fun _ => Fin 2, fun _ => inferInstance, S0, fun _ => Set.univ, 4, le_rfl, basic0, ne0, by simp, fun _ => 1, fun _ => segs, segs_family, fun _ => segs_independent⟩

/-- The hypotheses of `PT4.SlackRing.theorem_J_shape` hold. The ideal of `y^2` in one variable, `d = 4`. -/
theorem theorem_J :
    ∃ (d : ℕ), 4 ≤ d ∧ ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)), (∃ (y : Fin n → ℝ), ∀ f ∈ I, (aeval y) f = 0) ∧ ∃ (N : ℕ), True :=
  ⟨4, le_rfl, 1, Ideal.span {X 0 ^ 2}, ⟨0, fun f hf => by
      have : Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)} ≤ RingHom.ker (aeval (0 : Fin 1 → ℝ) : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℝ) := Ideal.span_le.2 (by rintro _ rfl; simp [RingHom.mem_ker])
      exact this hf⟩, 0, trivial⟩

/-- The hypotheses of `MarkedFacets.VertexCounts.every_large_number` hold. A constant family of tetrahedra over one point, `d = 4`. -/
theorem theorem_K :
    ∃ (j : ℕ) (d : ℕ), j < d ∧ 4 ≤ d ∧ ∃ (I : Type), Finite I ∧ ∃ (G : I → Fin j → ℝ), MarkedFacets.Challenge.IsPolytope G ∧ ∃ (ν : Type), Finite ν ∧ ∃ (S : Set (ν → ℝ)) (F : ↑S → MarkedFacets.Challenge.Realization G), MarkedFacets.Challenge.IsBasic S ∧ S.Nonempty ∧ ∀ (i : I) (a : Fin j), MarkedFacets.Challenge.IsRegularOn S fun (y : ↑S) => (F y).1 i a :=
  ⟨3, 4, by norm_num, le_rfl, Fin 4, inferInstance, simplex 3, simplex_polytope 3, Fin 0, inferInstance, S0, fun _ => self (simplex_polytope 3), basic0, ne0, fun i a => by
      obtain ⟨q, hq⟩ := simplex_rational 3 i a
      simp only [self, hq]; exact const_regular q⟩

end AuditExtra.Hypotheses
