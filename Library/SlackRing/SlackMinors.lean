/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.NormalizedSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the slack matrix of a realization as a table of determinants. This part holds for each polytope.

=== HAND PROOF
Let v be a d-polytope, Z a facet, and j_1, .., j_d vertices on Z from a flag of faces: j_1 is a vertex, j_2 is on an edge of the flag, and so on. For each vertex i off Z the vertices j_1, .., j_d, i are d + 1 independent points in each realization (`flag_fac`), since a minor of the slack matrix is triangular.
Let A be a test ring and X a realization over A of a realization w of v.
(1) `det_zero`: if d + 1 vertices are on one facet Z, then the determinant of their vectors is 0. The form of Z is 0 at them and has a coordinate that is a unit; multiply by the adjugate matrix.
(2) `det_unit`: if d + 1 vertices are independent in each realization, then the determinant of their vectors is a unit, since its residue is not 0.
(3) `table_eq`. Let D(i,Z) = det(X(j_1), .., X(j_d), X(i)). Let P_i, Q_Z be units with P_i D(i,Z) Q_Z = 1 on the spanning forest T. Let M be a normalized slack matrix over A whose realization is equivalent to X (the minors of equivalent families differ by units, `eqv_det`). Then P_i D(i,Z) Q_Z = M(i,Z) for all i, Z.
Proof: let g, u be the equivalence, g(X_M(i)) = u_i X(i). For fixed Z the function i ↦ u_i D(i,Z) is the value of a linear form at X_M(i), and it is 0 on Z. The form of Z with the values M(i,Z) is also 0 on Z. So u_i D(i,Z) = s_Z M(i,Z) for one s_Z (`prop_fac`). On an edge of T: u_i P_i⁻¹ = s_Z Q_Z.
A forest that spans the graph gives the same for all i not on Z. So P_i D Q_Z = M there, and on Z both sides are 0.
(4) `scale_units`: a table with units off the incidences can be scaled by units to 1 on a forest.

=== STATEMENTS
`flag_fac`, `det_last`, `det_zero`, `det_unit`, `eqv_det`, `form_table`, `table_eq`, `scale_units`.
FIDELITY. `Pt`, `Fm`, `Ctx` are those of `Library/LocalStructure/Matrices.lean`; `Eqv`, `AReal` those of `Library/LocalStructure/TestRings.lean`.
-/

open Module Matrix
set_option linter.unusedSectionVars false
namespace PT4.SlackRing

open PT4.LocSch PT4.GConv PT4.LocSco
open PU6 (IsPolytope IsFace)
open PT4.G (Real)
open PT4Fin (Eh hom)
variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

/-- d vertices on the facet Z that are independent together with each vertex off Z, in each realization -/
theorem flag_fac (hv : IsPolytope v) (Z : Fac v) : ∃ j : Fin d → V, (∀ k, j k ∈ Z.1) ∧ ∀ i0, i0 ∉ Z.1 → ∃ z : Fin (d + 1) → Fac v,
    ∀ M, Pos v M → (Matrix.of fun k l => M ((Fin.snoc j i0 : Fin (d + 1) → V) k, z l)).det ≠ 0 := by
  have fl : ∀ n, rk (hom v) Z.1 = n → ∃ (j : Fin n → V) (z : Fin n → Fac v), (∀ k, j k ∈ Z.1) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := by
    rintro _ rfl; exact flag (fac_sep v) (vf_empty v) ((isFace_vf v _).1 Z.2.1)
  obtain ⟨j, z, j1, j2, j3⟩ := fl d (rk_fac hv Z)
  refine ⟨j, j1, fun i0 h0 => ⟨Fin.snoc z Z, fun M hM => ?_⟩⟩
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa using (hM.pos _ _ h0).ne'
    · simpa using (hM.pos _ _ (j3 k)).ne'
  · intro k l hl
    have hl' : l < k := hl
    have hq : l ≠ Fin.last d := fun q => by rw [q] at hl'; exact absurd (Fin.le_last k) (not_le.2 hl')
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hq
    revert hl'
    refine Fin.lastCases ?_ (fun k => ?_) k
    · intro _; simpa using hM.zero _ _ (j1 l)
    · intro hl'; simpa using hM.zero _ _ (j2 k l (by simpa using hl'))

/-- the determinant is a linear form in the last row -/
theorem det_last {A : Type} [CommRing A] (r : Fin d → Fin (d + 1) → A) : ∃ β : Fin (d + 1) → A, ∀ y, β ⬝ᵥ y = (Matrix.of (Fin.snoc r y : Fin (d + 1) → Fin (d + 1) → A)).det := by
  let ℓ := (Matrix.detRowAlternating (R := A) (n := Fin (d + 1))).toMultilinearMap.toLinearMap (Fin.snoc r (0 : Fin (d + 1) → A)) (Fin.last d)
  have hℓ : ∀ y, ℓ y = (Matrix.of (Fin.snoc r y : Fin (d + 1) → Fin (d + 1) → A)).det := fun y => by
    show Matrix.det (Function.update (Fin.snoc r (0 : Fin (d + 1) → A) : Fin (d + 1) → Fin (d + 1) → A) (Fin.last d) y) = _
    rw [Fin.update_snoc_last]; rfl
  refine ⟨fun k => ℓ (Pi.single k 1), fun y => ?_⟩
  rw [← hℓ, LinearMap.pi_apply_eq_sum_univ ℓ y, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext l; rw [Pi.single_apply]; simp only [eq_comm]

section loc

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {w : Real v} {X : V → Fin (d + 1) → A}

/-- d + 1 vertices on one facet: the determinant is 0 -/
theorem det_zero (hX : AReal L w.1 X) (Z : Fac v) {b : Fin (d + 1) → V} (hb : ∀ s, b s ∈ Z.1) : (Matrix.of fun s => X (b s)).det = 0 := by
  obtain ⟨α, a1, a2, a3⟩ := hX.fac Z.1 ((fac_real w Z.1).2 Z.2)
  obtain ⟨i0, h0⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
  obtain ⟨k, hk⟩ : ∃ k, L.π (α k) ≠ 0 := by
    by_contra q
    push Not at q
    refine h0 ((a2 i0).1 ?_)
    rw [show L.pv α = 0 from funext q, zero_dotProduct]
  have e : (Matrix.of fun s => X (b s)) *ᵥ α = 0 := by
    funext s; rw [Matrix.mulVec, dotProduct_comm]; exact a3 _ (hb s)
  have e' := congrArg (fun y => (Matrix.of fun s => X (b s)).adjugate *ᵥ y) e
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at e'
  exact (L.unit hk).mul_left_eq_zero.1 (congrFun e' k)

/-- d + 1 vertices that are independent in each realization: the determinant is a unit -/
theorem det_unit (hX : AReal L w.1 X) {c : V × Fac v → ℝ} {k : V → ℝ} {a : Fac v → Fin (d + 1) → ℝ} (C : Ctx w c k a) {b : Fin (d + 1) → V} {z : Fin (d + 1) → Fac v}
    (hb : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) : IsUnit (Matrix.of fun s => X (b s)).det := by
  choose ρ hρ e using hX.res
  refine unit_det L _ ?_
  rw [show (Matrix.of fun s => X (b s)).map L.π = Matrix.of fun s => ρ (b s) • hz (w.1 (b s)) from by ext s l; exact congrFun (e (b s)) l, det_scale]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => (hρ _).ne') (C.ind hb).1

/-- equivalent families have the same minors up to units -/
theorem eqv_det {X Y : V → Fin (d + 1) → A} (e : Eqv L X Y) (b : Fin (d + 1) → V) : ∃ c : A, IsUnit c ∧ (Matrix.of fun s => Y (b s)).det = c * (Matrix.of fun s => X (b s)).det := by
  obtain ⟨g, u, hu⟩ := e
  let G := LinearMap.toMatrix' g.toLinearMap
  have hG : IsUnit G.det := by rw [LinearMap.det_toMatrix']; exact g.isUnit_det'
  have hp : IsUnit (∏ s, u (b s)) := L.unit (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => (hu (b s)).1.ne')
  have k : (∏ s, u (b s)) * (Matrix.of fun s => Y (b s)).det = (Matrix.of fun s => X (b s)).det * G.det := by
    rw [← det_scale, ← Matrix.det_transpose G, ← Matrix.det_mul]
    congr 1
    ext s l
    have h1 : g (X (b s)) = G *ᵥ X (b s) := by rw [LinearMap.toMatrix'_mulVec]; rfl
    have h2 := congrFun ((hu (b s)).2.symm.trans h1) l
    rw [Matrix.mul_apply]
    refine h2.trans ?_
    show ∑ m, G l m * X (b s) m = ∑ m, X (b s) m * G l m
    exact Finset.sum_congr rfl fun m _ => mul_comm (G l m) (X (b s) m)
  obtain ⟨t, ht⟩ := hp.exists_left_inv
  refine ⟨t * G.det, (IsUnit.of_mul_eq_one _ ht).mul hG, ?_⟩
  linear_combination t * k - (Matrix.of fun s => Y (b s)).det * ht

/-- a form that is 0 on the points of the facet Z has the values of the column Z, up to one factor and the factors of the equivalence -/
theorem form_table (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} {c : V × Fac v → ℝ} {k : V → ℝ} {a : Fac v → Fin (d + 1) → ℝ} (C : Ctx w c k a)
    {b : Fin (d + 1) → V} {z : Fin (d + 1) → Fac v} (hb : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (hz0 : (Wm a z).det ≠ 0)
    {M : V × Fac v → A} (hM : Pt L T c M) {g : (Fin (d + 1) → A) ≃ₗ[A] (Fin (d + 1) → A)} {u : V → A} (hu : ∀ i, 0 < L.π (u i) ∧ g (Fm z (Wm a z)⁻¹ M i) = u i • X i)
    (Z : Fac v) (β : Fin (d + 1) → A) (h0 : ∀ i ∈ Z.1, β ⬝ᵥ X i = 0) : ∃ s : A, ∀ i, u i * (β ⬝ᵥ X i) = s * M (i, Z) := by
  have hF : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (Fm z (Wm a z)⁻¹ M i) = ρ • hz (w.1 i) := fun i => ⟨k i, C.kp i, fm_res L C hz0 hM.res i⟩
  obtain ⟨α, hα⟩ := fm_form L hb C hz0 hM Z
  obtain ⟨i0, h1⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
  let G := LinearMap.toMatrix' g.toLinearMap
  have hG : ∀ i, (β ᵥ* G) ⬝ᵥ Fm z (Wm a z)⁻¹ M i = u i * (β ⬝ᵥ X i) := fun i => by
    have e1 : g (Fm z (Wm a z)⁻¹ M i) = G *ᵥ Fm z (Wm a z)⁻¹ M i := by rw [LinearMap.toMatrix'_mulVec]; rfl
    rw [← Matrix.dotProduct_mulVec, ← e1, (hu i).2, dotProduct_smul, smul_eq_mul]
  obtain ⟨s, hs⟩ := prop_fac L hv C hF Z h1 α (β ᵥ* G) (fun i hi => by rw [hα]; exact hM.zero i Z hi)
    (fun i hi => by rw [hG, h0 i hi, mul_zero]) (by rw [hα]; exact L.unit (by rw [hM.res]; exact (C.pos.pos i0 Z h1).ne'))
  exact ⟨s, fun i => by rw [← hG, hs, hα]⟩

/-- THE NORMALIZED TABLE OF THE DETERMINANTS IS THE NORMALIZED SLACK MATRIX -/
theorem table_eq (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {c : V × Fac v → ℝ} {k : V → ℝ} {a : Fac v → Fin (d + 1) → ℝ} (C : Ctx w c k a)
    {b : Fin (d + 1) → V} {z : Fin (d + 1) → Fac v} (hb : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (hz0 : (Wm a z).det ≠ 0)
    {M : V × Fac v → A} (hM : Pt L T c M) (e : Eqv L (Fm z (Wm a z)⁻¹ M) X) {j : Fac v → Fin d → V} (hj : ∀ Z k, j Z k ∈ Z.1) {P : V → Aˣ} {Q : Fac v → Aˣ}
    (h1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → (P i : A) * (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det * Q Z = 1) (i : V) (Z : Fac v) :
    (P i : A) * (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det * Q Z = M (i, Z) := by
  have dz : ∀ (Z : Fac v) i, i ∈ Z.1 → (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det = 0 := fun Z i hi => by
    obtain ⟨c', -, h⟩ := eqv_det e (Fin.snoc (j Z) i)
    rw [h, det_zero (fm_real L hb C hz0 hM) Z fun s => ?_, mul_zero]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simpa using hi
    · simpa using hj Z s
  obtain ⟨g, u, hu⟩ := e
  have key : ∀ Z : Fac v, ∃ s : A, ∀ i, u i * (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det = s * M (i, Z) := fun Z => by
    obtain ⟨β, hβ⟩ := det_last fun s => X (j Z s)
    have hβ' : ∀ i, β ⬝ᵥ X i = (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det := fun i => by
      rw [hβ]; congr 2; exact (Fin.comp_snoc X (j Z) i).symm
    obtain ⟨s, hs⟩ := form_table hv C hb hz0 hM hu Z β fun i hi => by rw [hβ', dz Z i hi]
    exact ⟨s, fun i => by rw [← hβ', hs]⟩
  choose s hs using key
  let q : V ⊕ Fac v → A := Sum.elim (fun i => u i * ((P i)⁻¹ : Aˣ)) fun Z => s Z * Q Z
  have eq : ∀ i Z, T.Adj (.inl i) (.inr Z) → q (.inl i) = q (.inr Z) := fun i Z ht => by
    have a1 := hs Z i
    rw [hM.one i Z ht, mul_one] at a1
    have a2 := h1 i Z ht
    have a3 : ((P i)⁻¹ : Aˣ).val * (P i).val = 1 := Units.inv_mul _
    show u i * ((P i)⁻¹ : Aˣ).val = s Z * Q Z
    linear_combination (Q Z : A) * a1 - u i * ((P i)⁻¹ : Aˣ).val * a2 + u i * (Matrix.of fun s => X ((Fin.snoc (j Z) i : Fin (d + 1) → V) s)).det * Q Z * a3
  have all := @forest_const _ _ _ _ hT q (fun x y hxy => by
    rcases graph_cases (hT.1 hxy) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
    · exact eq i Z hxy
    · exact (eq i Z hxy.symm).symm)
  by_cases hi : i ∈ Z.1
  · rw [dz Z i hi, hM.zero i Z hi, mul_zero, zero_mul]
  · have a1 : u i * ((P i)⁻¹ : Aˣ).val = s Z * Q Z := all ((graph_adj i Z).2 hi)
    have a2 := hs Z i
    have a3 : ((P i)⁻¹ : Aˣ).val * (P i).val = 1 := Units.inv_mul _
    refine (L.unit (hu i).1.ne').mul_left_cancel ?_
    linear_combination (P i : A) * Q Z * a2 - (P i : A) * M (i, Z) * a1 + u i * M (i, Z) * a3

end loc

/-- a table with units off the incidences can be scaled to 1 on the forest -/
theorem scale_units {B : Type} [CommRing B] {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) (N : V → Fac v → B) (hN : ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (N i Z)) :
    ∃ (p : V → Bˣ) (q : Fac v → Bˣ), ∀ i Z, T.Adj (.inl i) (.inr Z) → (p i : B) * N i Z * q Z = 1 := by
  classical
  let e : V → Fac v → Bˣ := fun i Z => if hi : i ∉ Z.1 then (hN i Z hi).unit else 1
  have he : ∀ i (Z : Fac v), i ∉ Z.1 → (e i Z : B) = N i Z := fun i Z hi => by
    have : e i Z = (hN i Z hi).unit := dite_eq_left hi
    rw [this]; rfl
  let co : V ⊕ Fac v → V ⊕ Fac v → Additive Bˣ := fun x y => match x, y with
    | .inl i, .inr Z => Additive.ofMul (e i Z)
    | .inr Z, .inl i => - Additive.ofMul (e i Z)
    | _, _ => 0
  obtain ⟨r, hr⟩ := potential co (fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [co]) _ T rfl hT.2.1
  refine ⟨fun i => (r (.inl i)).toMul, fun Z => (r (.inr Z)).toMul⁻¹, fun i Z ht => ?_⟩
  have h1 : (r (.inr Z)).toMul = (r (.inl i)).toMul * e i Z := by
    have := hr _ _ ht
    rw [this]; rfl
  have hi : i ∉ Z.1 := (graph_adj i Z).1 (hT.1 ht)
  show (((r (.inl i)).toMul : Bˣ) : B) * N i Z * (((r (.inr Z)).toMul⁻¹ : Bˣ) : B) = 1
  rw [← he i Z hi, h1, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel]; rfl

end PT4.SlackRing
