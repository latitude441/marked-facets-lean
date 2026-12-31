/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PentagonFamily
public import Library.FacetEveryDimension.PrismFlag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
An affine bijection of R^d keeps faces, vertices and the span, and it is a projective map, so a realization and its affine image have one class. Take a complete flag and one new vertex in each face. In every realization these d +
1 vertices are affinely independent: apply the forms of the faces to a relation, from the last face down.
So each class contains a realization in which these vertices are given points (`class_with_fixed`).

=== FIDELITY
Printed: "These four points are affinely independent in every realization. So every realization is affinely equivalent to one in which they are four fixed points, and $\M(P)$ is a continuous image of the space of these
realizations."
Lean: `always_independent`: in each d-polytope there are d + 1 vertices that are affinely independent in every realization; the paper names four such vertices of a 3-polytope by edges of one 2-face, here they come from a complete
flag of any d-polytope. `class_with_fixed`: each point of M(P) is the class of a realization in which these vertices are where they are in P.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `always_independent` WEAKER: some d + 1 vertices are independent in every
realization; missing is that the printed four vertices have this property. `class_with_fixed` WEAKER: the equivalence is projective, the printed one is affine. The printed forms of both are `four_vertices_independent` and
`four_vertices_fixed` in FourVertices.lean.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

variable {V : Type} {d : ℕ}

theorem affine_form (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) : φ x = φ 0 + ∑ k, φ.linear (Pi.single k 1) * x k := by
  have h1 : φ x = φ.linear x + φ 0 := congrFun φ.decomp x
  have h2 : φ.linear x = ∑ k, φ.linear (Pi.single k 1) * x k := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single k (x k) : Fin d → ℝ) = x k • Pi.single k 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rw [h1, h2, add_comm]

/-- The affine function with the coefficients `b`, `a`. -/
noncomputable def toAffine (b : ℝ) (a : Fin d → ℝ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (∑ k, a k • LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).toAffineMap + AffineMap.const ℝ _ b

theorem toAffine_apply (b : ℝ) (a x : Fin d → ℝ) : toAffine b a x = b + ∑ k, a k * x k := by simp [toAffine, add_comm]

/-- An affine bijection carries faces to faces. -/
theorem face_affine {w : V → Fin d → ℝ} (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) {Z : Set V} (h : IsFace w Z) : IsFace (fun i => A (w i)) Z := by
  obtain ⟨b, a, h0, hz⟩ := h
  let φ := (toAffine b a).comp (A.symm : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
  have e : ∀ i, φ 0 + ∑ k, φ.linear (Pi.single k 1) * A (w i) k = b + ∑ k, a k * w i k := fun i => by
    rw [← affine_form, ← toAffine_apply]; simp [φ]
  exact ⟨φ 0, fun k => φ.linear (Pi.single k 1), fun i => by rw [e]; exact h0 i, by rw [hz]; ext i; simp only [Set.mem_ofPred_eq, e]⟩

theorem polytope_affine {w : V → Fin d → ℝ} (h : IsPolytope w) (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : IsPolytope fun i => A (w i) := by
  refine ⟨?_, ?_⟩
  · have : Set.range (fun i => A (w i)) = A '' Set.range w := (Set.range_comp A w)
    rw [this]
    have := congrArg (AffineSubspace.map (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ))) h.1
    rw [AffineSubspace.map_span] at this
    rw [show (A '' Set.range w) = ((A : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) '' Set.range w) from rfl, this]
    exact AffineMap.map_top_of_surjective _ A.surjective
  · intro s i hi
    refine h.2 s i ?_
    have : (fun i => A (w i)) '' s = (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) '' (w '' s) := by rw [Set.image_image]; rfl
    rw [this, ← AffineMap.image_convexHull] at hi
    obtain ⟨y, hy, e⟩ := hi
    exact A.injective e ▸ hy

/-- An affine bijection is a projective map. -/
theorem proj_affine (w : V → Fin d → ℝ) (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : IsProjIso w (fun i => A (w i)) (Equiv.refl V) := by
  let g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearMap.prod (LinearMap.fst ℝ ℝ _) (A.linear.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ _ + (LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (A 0))
  have ge : ∀ p, g p = (p.1, A.linear p.2 + p.1 • A 0) := fun p => rfl
  have gi : Function.Injective g := fun p q h => by
    rw [ge, ge] at h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h1] at h2
    exact Prod.ext h1 (A.linear.injective (add_right_cancel h2))
  refine ⟨LinearEquiv.ofInjectiveEndo g gi, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  rw [LinearEquiv.coe_ofInjectiveEndo, ge, one_smul]
  refine Prod.ext (by simp) ?_
  show A.linear (w i) + A 0 = (1 : ℝ) • A (w i)
  rw [one_smul]
  exact (congrFun (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).decomp (w i)).symm

/-- The image of a realization under an affine bijection. -/
def moved {v : V → Fin d → ℝ} (w : Realization v) (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : Realization v := ⟨fun i => A (w.1 i), polytope_affine w.2.1 A, fun Z => by
  rw [w.2.2 Z, Equiv.coe_refl, Set.image_id]
  refine ⟨fun h => face_affine A h, fun h => ?_⟩
  have := face_affine A.symm h
  simpa using this⟩

theorem moved_class {v : V → Fin d → ℝ} (w : Realization v) (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : classOf (moved w A) = classOf w := (Quot.sound (proj_affine w.1 A)).symm

/-- Two lists of `d + 1` affinely independent points of `ℝ^d` are taken to each other by an affine bijection. -/
theorem affine_between {p q : Fin (d + 1) → Fin d → ℝ} (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) : ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, A (p i) = q i := by
  have li : ∀ {p : Fin (d + 1) → Fin d → ℝ}, AffineIndependent ℝ p → LinearIndependent ℝ fun i : Fin d => p i.succ - p 0 := fun {p} h =>
    ((affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 h).comp (fun i : Fin d => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin (d + 1) // x ≠ 0})) fun i j e => Fin.succ_injective _ (congrArg Subtype.val e)
  let B := basisOfLinearIndependentOfCardEqFinrank' _ (li hp) (by simp)
  let C := basisOfLinearIndependentOfCardEqFinrank' _ (li hq) (by simp)
  have hB : ∀ i, B i = p i.succ - p 0 := fun i => by simp [B]
  have hC : ∀ i, C i = q i.succ - q 0 := fun i => by simp [C]
  let L := B.equiv C (Equiv.refl _)
  refine ⟨AffineEquiv.mk' (fun x => L (x - p 0) + q 0) L (p 0) fun x => by simp, fun i => ?_⟩
  show L (p i - p 0) + q 0 = q i
  refine Fin.cases (by simp) (fun i => ?_) i
  rw [← hB, Basis.equiv_apply, Equiv.refl_apply, hC, sub_add_cancel]

/-- One new vertex in each face of a complete chain of faces: these `d + 1` vertices are affinely independent in every realization. -/
theorem chain_picks {v : V → Fin d → ℝ} {Z : ℕ → Set V} (c : PT4.Dm.Prm.Ch (PT4Fin.hom v) (d + 1) Z) :
    ∃ b : Fin (d + 1) → V, (∀ i : Fin (d + 1), b i ∈ Z (i + 1)) ∧ ∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b) := by
  have st : ∀ i : Fin (d + 1), ∃ x, x ∈ Z (i + 1) ∧ x ∉ Z i := fun i => by
    by_contra q; push Not at q
    have : Z (i + 1) = Z i := le_antisymm q (c.2 i (i + 1) (by omega) (by omega))
    have h1 := (c.1 i (by omega)).2; have h2 := (c.1 (i + 1) (by omega)).2
    rw [this, h1] at h2; omega
  choose b b1 b0 using st
  refine ⟨b, b1, fun w => ?_⟩
  have fc : ∀ i : Fin (d + 1), IsFace w.1 (Z i) := fun i => by
    have := (w.2.2 (Z i)).1 ((PT4.GConv.isFace_vf v (Z i)).2 (c.1 i (by omega)).1)
    rwa [Equiv.coe_refl, Set.image_id] at this
  rw [affineIndependent_iff]
  intro s m m0 m1
  -- the coefficients vanish, from the last one down
  let m' : Fin (d + 1) → ℝ := fun i => if i ∈ s then m i else 0
  have e0 : ∑ i, m' i = 0 := by simpa [m', Finset.sum_ite_mem] using m0
  have e1 : ∀ k, ∑ i, m' i * w.1 (b i) k = 0 := fun k => by
    have := congrFun m1 k
    simpa [m', Finset.sum_apply, ite_mul, Finset.sum_ite_mem] using this
  have form : ∀ (β : ℝ) (a : Fin d → ℝ), ∑ i, m' i * (β + ∑ k, a k * w.1 (b i) k) = 0 := fun β a => relation_form (v := fun i => w.1 (b i)) e0 e1 β a
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), d - (i : ℕ) = n → m' i = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      obtain ⟨β, a, h0, hz⟩ := fc i
      have := form β a
      rw [Finset.sum_eq_single i] at this
      · refine (mul_eq_zero.1 this).resolve_right fun q => b0 i ?_
        rw [hz]; exact q
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with h | h
        · have : b j ∈ Z i := c.2 (j + 1) i (by have : (j : ℕ) < i := h; omega) (by omega) (b1 j)
          rw [hz] at this
          rw [show β + ∑ k, a k * w.1 (b j) k = 0 from this, mul_zero]
        · have h' : (i : ℕ) < j := h
          rw [ih (d - j) (by omega) j rfl, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
  intro i hi
  have := key _ i rfl
  simpa [m', hi] using this

/-- In every polytope there are `d + 1` vertices, one new vertex in each face of a complete flag, that are affinely independent in every realization. -/
theorem always_independent [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) : ∃ b : Fin (d + 1) → V, ∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b) := by
  obtain ⟨Z, c, -⟩ := PT4.Dm.Prm.ch_up (x := PT4Fin.hom v) (PT4.GConv.rk_univ hv) (d + 1) 0 (fun _ => ∅) (by omega)
    ⟨fun i hi => ⟨PT4.GConv.vf_empty v, by rw [PT4.GConv.rk_empty]; omega⟩, fun _ _ _ _ => le_rfl⟩
  obtain ⟨b, -, h⟩ := chain_picks c
  exact ⟨b, h⟩

/-- Each class contains a realization in which `d + 1` given vertices are given points. -/
theorem class_with_fixed {v : V → Fin d → ℝ} (hv : IsPolytope v) {b : Fin (d + 1) → V} (hb : ∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b)) (c : ShapeSpace v) :
    ∃ w : Realization v, (∀ i, w.1 (b i) = v (b i)) ∧ classOf w = c := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep c
  obtain ⟨A, hA⟩ := affine_between (hb w) (hb ⟨v, hv, fun Z => by rw [Equiv.coe_refl, Set.image_id]⟩)
  exact ⟨moved w A, hA, moved_class w A⟩

end MarkedFacets.Remarks
