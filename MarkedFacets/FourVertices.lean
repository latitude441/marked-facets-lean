/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.AffineShapes
public import MarkedFacets.FrameData

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `four_vertices_independent`. Take a relation m_0 a + m_1 b + m_2 c + m_3 b' = 0 with m_0 + m_1 + m_2 + m_3 = 0 in a realization. The realization has the same faces as P. Apply the affine form of a face to the relation.
The form of F is 0 at a, b, c and not at b', so m_3 = 0. The form of the edge {a, b} is not 0 at c, so m_2 = 0. The form of the edge {a, c} is not 0 at b, so m_1 = 0. The sum gives m_0 = 0.
(2) `four_vertices_exist`. P has more than one vertex, so a facet contains a. In a facet F with the vertex a there is a face H of rank two with {a} < H < F. By the diamond property there is a second one, H', and H and H' meet in a only.
A face of rank two has exactly two vertices, so H = {a, b}, H' = {a, c} and b is not c. F is not the whole of P, so there is a vertex b' outside F.
(3) `four_vertices_fixed`. Two lists of four affinely independent points of R^3 are taken to each other by an affine bijection. It keeps the faces and the class. The map w' -> [w'] is the quotient map on a subspace, so it is continuous.

=== FIDELITY
Printed (Section 5, the case j < d <= 3): "For $d=3$ take a vertex $a$ of $P$, two vertices $b,c$ that are joined to $a$ by edges of one $2$-face, and a vertex $b'$ outside this $2$-face. These four points are affinely independent in every realization. So every realization is affinely equivalent to one in which they are four fixed points, and $\M(P)$ is a continuous image of the space of these realizations."
Lean: `FourVertices v F a b c b'` is the printed choice, word by word: F is a facet of the 3-polytope, that is a 2-face; a, b, c are in F and different; {a, b} and {a, c} are faces, that is edges; b' is not in F.
`four_vertices_exist`: the choice is possible for each vertex a and each 2-face F that contains a, and there is such an F.
`four_vertices_independent`: a, b, c, b' are affinely independent in every realization.
`four_vertices_fixed`: for any four affinely independent points q, each realization w has an affine bijection A of R^3 and a realization w' = A w with a, b, c, b' at q and with the class of w. The map from the space of the realizations with a, b, c, b' at q to M(P) is continuous and surjective.
Not here: the open ball of the next sentences of the paper; it is the cited hypothesis `SteinitzOpenBall` of ConnectedShapes.lean. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `four_vertices_exist` STRONGER: for each vertex a and each 2-face through a, where the print needs one choice. `four_vertices_independent` SAME. `four_vertices_fixed` SAME.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-- The printed choice of four vertices: `a` is a vertex of the `2`-face `F`, the different vertices `b`, `c` of `F` are joined to `a` by edges, and `b'` is a vertex outside `F`. -/
structure FourVertices {V : Type} (v : V → Fin 3 → ℝ) (F : Set V) (a b c b' : V) : Prop where
  twoFace : IsFacet v F
  a_mem : a ∈ F
  b_mem : b ∈ F
  c_mem : c ∈ F
  b_ne_a : b ≠ a
  c_ne_a : c ≠ a
  b_ne_c : b ≠ c
  edge_ab : IsFace v {a, b}
  edge_ac : IsFace v {a, c}
  outside : b' ∉ F

variable {V : Type}

/-- **Section 5, `d = 3`.** The four vertices `a, b, c, b'` are affinely independent in every realization. -/
theorem four_vertices_independent {v : V → Fin 3 → ℝ} {F : Set V} {a b c b' : V} (h : FourVertices v F a b c b') (w : Realization v) : AffineIndependent ℝ (w.1 ∘ ![a, b, c, b']) := by
  have fr : ∀ {A : Set V}, IsFace v A → IsFace w.1 A := fun h => by
    have := (w.2.2 _).1 h; rwa [Equiv.coe_refl, Set.image_id] at this
  rw [affineIndependent_iff]
  intro s m m0 m1
  classical
  let m' : Fin 4 → ℝ := fun i => if i ∈ s then m i else 0
  have e0 : ∑ i, m' i = 0 := by simpa [m', Finset.sum_ite_mem] using m0
  have e1 : ∀ k, ∑ i, m' i * (w.1 ∘ ![a, b, c, b']) i k = 0 := fun k => by
    have := congrFun m1 k
    simpa [m', Finset.sum_apply, ite_mul, Finset.sum_ite_mem] using this
  -- the value of a face form at a vertex of the face, and outside
  have form : ∀ {A : Set V}, IsFace v A → ∃ f : V → ℝ, (∀ i ∈ A, f i = 0) ∧ (∀ i, i ∉ A → f i ≠ 0) ∧ m' 0 * f a + m' 1 * f b + m' 2 * f c + m' 3 * f b' = 0 := fun {A} hA => by
    obtain ⟨β, α, -, hz⟩ := fr hA
    refine ⟨fun i => β + ∑ k, α k * w.1 i k, fun i hi => by rw [hz] at hi; exact hi, fun i hi q => hi (by rw [hz]; exact q), ?_⟩
    have := relation_form (v := w.1 ∘ ![a, b, c, b']) e0 e1 β α
    rw [Fin.sum_univ_four] at this
    exact this
  have z3 : m' 3 = 0 := by
    obtain ⟨f, f0, f1, e⟩ := form h.twoFace.1
    rw [f0 a h.a_mem, f0 b h.b_mem, f0 c h.c_mem] at e
    exact (mul_eq_zero.1 (by linarith)).resolve_right (f1 b' h.outside)
  have z2 : m' 2 = 0 := by
    obtain ⟨f, f0, f1, e⟩ := form h.edge_ab
    rw [f0 a (by simp), f0 b (by simp), z3] at e
    exact (mul_eq_zero.1 (by linarith)).resolve_right (f1 c (by simp [h.c_ne_a, h.b_ne_c.symm]))
  have z1 : m' 1 = 0 := by
    obtain ⟨f, f0, f1, e⟩ := form h.edge_ac
    rw [f0 a (by simp), f0 c (by simp), z3] at e
    exact (mul_eq_zero.1 (by linarith)).resolve_right (f1 b (by simp [h.b_ne_a, h.b_ne_c]))
  have z0 : m' 0 = 0 := by rw [Fin.sum_univ_four, z1, z2, z3] at e0; linarith
  intro i hi
  have : m' i = 0 := by fin_cases i <;> assumption
  simpa [m', hi] using this

/-- The printed choice is possible: each vertex `a` is in a `2`-face, and for each `2`-face `F` with the vertex `a` there are `b`, `c` and `b'`. -/
theorem four_vertices_exist [Finite V] {v : V → Fin 3 → ℝ} (hv : IsPolytope v) (a : V) : (∃ F, IsFacet v F ∧ a ∈ F) ∧ ∀ F, IsFacet v F → a ∈ F → ∃ b c b', FourVertices v F a b c b' := by
  have pt : PT4.GConv.Vf (PT4Fin.hom v) {a} := (PT4.GConv.isFace_vf v _).1 (PT4Fin.face_vertex v hv.2 a)
  have vx : ∀ i, PT4.GConv.Vf (PT4Fin.hom v) {i} := fun i => (PT4.GConv.isFace_vf v _).1 (PT4Fin.face_vertex v hv.2 i)
  have r1 : PT4.GConv.rk (PT4Fin.hom v) {a} ≤ 1 := by
    unfold PT4.GConv.rk; rw [Set.image_singleton]; exact (finrank_span_le_card _).trans (by simp)
  have top := PT4.GConv.rk_univ hv
  refine ⟨?_, fun F hF aF => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ ({a} : Set V) := by
      by_contra q; push Not at q
      rw [show (Set.univ : Set V) = {a} from (Set.eq_univ_of_forall q).symm] at top; omega
    obtain ⟨Z, h1, -⟩ := PT4.GConv.fac_sep v {a} pt j hj
    exact ⟨Z.1, Z.2, h1 rfl⟩
  · have rF : PT4.GConv.rk (PT4Fin.hom v) F = 3 := PT4.GConv.rk_fac hv ⟨F, hF⟩
    have vF := (PT4.GConv.isFace_vf v F).1 hF.1
    have r0 := PT4.GConv.face_rk_lt (PT4.GConv.vf_empty v) (Set.empty_ssubset.2 (Set.singleton_nonempty a))
    rw [PT4.GConv.rk_empty] at r0
    have aF' : ({a} : Set V) ⊆ F := Set.singleton_subset_iff.2 aF
    obtain ⟨H, h1, h2, h3, h4⟩ := PT4.GConv.cover pt _ F rfl vF (PT4.Dm.Prm.ssub (x := PT4Fin.hom v) (by omega) aF')
    obtain ⟨H', k1, k2, k3, k4, k5⟩ := PT4.GConv.diamond pt h1 vF h2.1 (PT4.Dm.Prm.ssub (x := PT4Fin.hom v) (by omega) h3)
    obtain ⟨b, ba, rfl⟩ := edge_of_rank_two (PT4.GConv.vf_empty v) vx h1 (by omega) (h2.1 rfl)
    obtain ⟨c, ca, rfl⟩ := edge_of_rank_two (PT4.GConv.vf_empty v) vx k1 (by omega) (k2.1 rfl)
    obtain ⟨b', hb'⟩ := (Set.ne_univ_iff_exists_notMem F).1 hF.2.1
    exact ⟨b, c, b', hF, aF, h3 (by simp), k3 (by simp), ba, ca, fun q => ca (k4 c (by simp) (by simp [q])), (PT4.GConv.isFace_vf v _).2 h1, (PT4.GConv.isFace_vf v _).2 k1, hb'⟩

/-- **Section 5, `d = 3`.** Let `a, b, c, b'` be the four printed vertices and `q` any four affinely independent points of `ℝ³`. Every realization `w` is affinely equivalent to a realization `w'` with `a, b, c, b'` at the points `q`, and `w'` has the class of `w`.
So `M(P)` is the image of the space of these realizations under the continuous map `w' ↦ [w']`. -/
theorem four_vertices_fixed {v : V → Fin 3 → ℝ} {F : Set V} {a b c b' : V} (h : FourVertices v F a b c b') {q : Fin 4 → Fin 3 → ℝ} (hq : AffineIndependent ℝ q) :
    (∀ w : Realization v, ∃ (A : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (w' : Realization v), (∀ i, w'.1 i = A (w.1 i)) ∧ (w'.1 a = q 0 ∧ w'.1 b = q 1 ∧ w'.1 c = q 2 ∧ w'.1 b' = q 3) ∧ classOf w' = classOf w) ∧
    Continuous (fun w : {w : Realization v // w.1 a = q 0 ∧ w.1 b = q 1 ∧ w.1 c = q 2 ∧ w.1 b' = q 3} => classOf w.1) ∧
    Function.Surjective (fun w : {w : Realization v // w.1 a = q 0 ∧ w.1 b = q 1 ∧ w.1 c = q 2 ∧ w.1 b' = q 3} => classOf w.1) := by
  have key : ∀ w : Realization v, ∃ (A : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (w' : Realization v), (∀ i, w'.1 i = A (w.1 i)) ∧ (w'.1 a = q 0 ∧ w'.1 b = q 1 ∧ w'.1 c = q 2 ∧ w'.1 b' = q 3) ∧ classOf w' = classOf w := fun w => by
    obtain ⟨A, hA⟩ := affine_between (four_vertices_independent h w) hq
    exact ⟨A, moved w A, fun _ => rfl, ⟨hA 0, hA 1, hA 2, hA 3⟩, moved_class w A⟩
  refine ⟨key, continuous_quot_mk.comp continuous_subtype_val, fun c => ?_⟩
  obtain ⟨w, rfl⟩ := Quot.exists_rep c
  obtain ⟨A, w', -, h2, h3⟩ := key w
  exact ⟨⟨w', h2⟩, h3⟩

end MarkedFacets.Remarks
