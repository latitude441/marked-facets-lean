/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.IndependentFaces

@[expose] public section

/-!
# The spans of the marked faces are independent in every realization

Place: the long paper on marked facets, Section 1.5, the text after Corollary 1.6.

=== PRINTED TEXT
Corollary 1.6: "Let d ≥ 4 and m ≥ 2, let S be a non-empty basic set, and let F be a regular family of systems of m faces of d-polytopes on S. If for each y ∈ S the linear spans of F_{1,y}, …, F_{m,y} are independent, then F is realized."
After it: "In comparison with Theorem C(i) the corollary adds that the spans of the marked faces are independent in every realization of P."

=== HAND PROOF
Let P, the marked faces e_j, the model θ and the homeomorphism Θ' be as in the definition of "realized". Let w be a realization of P and y = θ(Θ'([w])). One linear bijection T of ℝ × ℝ^d onto ℝ^(d+1) takes each vector (1, w(e_j(v))) to a
positive multiple of F_{j,y}(v). So T takes the span of the vectors (1, w(e_j(v))), v a vertex of the face j, onto the span of F_{j,y}. A linear bijection is an isomorphism of the lattices of the subspaces. The spans of the F_{j,y} are
independent, so the spans of the marked faces of w are independent. The polytope P exists by Corollary 1.6 (`independent_faces`).

=== FIDELITY
* `spans_independent` : for every P, e, θ, Θ' as in the definition of "realized", so for each polytope that realizes F. The hypothesis on P is only the last clause of that definition.
* `independent_faces_spans` : the corollary with this addition. The conclusion is the definition `IsRealized`, word for word, with one more clause: for each realization w of P the spans of the marked faces are independent.
"The span of the marked face e_j in w" is the linear span of the vectors (1, w(e_j(v))) in ℝ × ℝ^d, as in the paper, where a system of faces has one vector on each edge of the cone over the face. "Independent" is `iSupIndep`: each span meets
the sum of the others only in 0. This is the notion in Corollary 1.6.
The words "in comparison with Theorem C(i)" say that Theorem C(i) as printed does not contain this clause. This is a remark on the two texts and has no formal content.
No cited theorem and no further hypothesis. Axioms: propext, Classical.choice, Quot.sound.
-/

open Module Matrix

namespace MarkedFacets.Marked.FacesEveryDimension
open MarkedFacets.Challenge (IsPolytope IsFace Realization ShapeSpace classOf IsBasic IsRegularMap IsBiregular)

/-- A linear bijection that takes the vectors of each list to positive multiples of the vectors of a second list carries the independence of the spans back.
HAND PROOF. The bijection takes the span of the first list `j` onto the span of the second list `j`, and it is an isomorphism of the lattices of the subspaces.
FIDELITY. An auxiliary statement, not printed. -/
theorem independent_of_equiv {J : Type*} {V : J → Type*} {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] (T : E ≃ₗ[ℝ] E') {x : ∀ j, V j → E} {g : ∀ j, V j → E'} {k : ∀ j, V j → ℝ}
    (h : ∀ j v, 0 < k j v ∧ T (x j v) = k j v • g j v) (ind : iSupIndep fun j => Submodule.span ℝ (Set.range (g j))) : iSupIndep fun j => Submodule.span ℝ (Set.range (x j)) := by
  have e : (Submodule.orderIsoMapComap T) ∘ (fun j => Submodule.span ℝ (Set.range (x j))) = fun j => Submodule.span ℝ (Set.range (g j)) := by
    funext j
    change (Submodule.span ℝ (Set.range (x j))).map T.toLinearMap = _
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      have h1 : T.toLinearMap (x j v) = k j v • g j v := (h j v).2
      change T.toLinearMap (x j v) ∈ _
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rintro _ ⟨v, rfl⟩
      have h1 : g j v = (k j v)⁻¹ • T.toLinearMap (x j v) := by
        rw [show T.toLinearMap (x j v) = k j v • g j v from (h j v).2, inv_smul_smul₀ (h j v).1.ne']
      change g j v ∈ _
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v, rfl⟩, rfl⟩)
  rw [← iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap T), e]; exact ind

variable {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)}

/-- **Section 1.5, the sentence on Theorem C(i) after Corollary 1.6, for each polytope that realizes the family.** Let `P`, `e`, `θ`, `Θ'` have the last property in the definition of "realized", and let the spans of the faces of `F` be independent
at each point. Then in every realization `w` of `P` the spans of the marked faces are independent.
HAND PROOF. `independent_of_equiv` for the bijection that belongs to `w`, at the point `y = θ (Θ' [w])`.
FIDELITY. See the head of the file. -/
theorem spans_independent {d : ℕ} {U ν' : Type} {P : U → Fin d → ℝ} {e : ∀ j, V j → U} {S' : Set (ν' → ℝ)} {θ : S' ≃ₜ S} {Θ' : ShapeSpace P ≃ₜ S'} {F : S → ∀ j, V j → Fin (d + 1) → ℝ}
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j)))
    (H : ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v)
    (w : Realization P) : iSupIndep fun j => Submodule.span ℝ (Set.range fun v => ((1 : ℝ), w.1 (e j v))) := by
  obtain ⟨T, k, h⟩ := H w
  exact independent_of_equiv T h (ind _)

variable [Fintype ν] [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **Corollary 1.6 with the addition of the text after it.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` faces of `d`-polytopes on `S`, with independent spans at each point.
Then there are a `d`-polytope `P`, disjoint marked faces `e j`, a model `θ` of `S` and a homeomorphism `Θ'` as in the definition of "realized", such that in every realization of `P` the spans of the marked faces are independent.
HAND PROOF. `independent_faces` and `spans_independent`.
FIDELITY. Printed: "In comparison with Theorem C(i) the corollary adds that the spans of the marked faces are independent in every realization of P." The first five lines of the conclusion are `IsRealized d a F`, word for word; the last line is the addition. -/
theorem independent_faces_spans (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F)
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) :
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S'),
      (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
        (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧
        IsBasic S' ∧ IsRegularMap θ ∧ IsBiregular Θ' ∧
        ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
          ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (θ (Θ' (classOf w))) j v) ∧
      ∀ w : Realization P, iSupIndep fun j => Submodule.span ℝ (Set.range fun v => ((1 : ℝ), w.1 (e j v))) := by
  obtain ⟨U, fU, P, e, ν', fν', S', θ, Θ', H⟩ := independent_faces d hd hS ne J2 hF ind
  exact ⟨U, fU, P, e, ν', fν', S', θ, Θ', H, spans_independent ind H.2.2.2.2.2.2.2⟩

end MarkedFacets.Marked.FacesEveryDimension
