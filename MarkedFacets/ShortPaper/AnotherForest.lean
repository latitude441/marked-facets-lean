/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PrintedRing.Matrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Another spanning forest gives an isomorphic ring

=== SOURCE
The short paper on realization spaces. Section 1.2: "Another spanning forest gives an isomorphic ring." Proof of the theorem on rings, part "Another forest": "Let 𝒯' be another spanning forest. By the formula
in Section 4, which divides only by entries that are units, a matrix over (R, Ω) for 𝒯 becomes one for 𝒯', and conversely. These two maps are inverse to each other and compatible with maps of rings with
points. So the rings A_P for 𝒯 and 𝒯' are isomorphic, by the argument above. This holds for every polytope P of any dimension."

=== HAND PROOF
Let (R, Ω) be a ring with points: Ω is a non-empty set of homomorphisms R → ℝ, and an element without a zero on Ω is a unit. Let M be a matrix over (R, Ω) for 𝒯.
(1) `change_ex`. The entries M(a, g) with a ∉ g are positive at each point, so they are units. Go along the trees of 𝒯' from a root. This gives units r(a), s(g) with r(a) M(a, g) s(g) = 1 at the edges of 𝒯'.
Put M'(a, g) = r(a) M(a, g) s(g). It is 0 for a ∈ g. A minor of M' is the minor of M times a product of units, so it is 0. At a point p the numbers p(r(a)) and p(s(g)) have the same sign if ag is an edge of
𝒯', since p(M(a, g)) > 0. The components of 𝒯' are those of the graph, so they have the same sign for each pair a ∉ g, and p(M'(a, g)) > 0. So M' is a matrix over (R, Ω) for 𝒯'.
(2) `change_uniq`. Let M' and M'' be matrices for 𝒯' with M''(a, g) = r(a) M'(a, g) s(g) for units r(a), s(g). At the edges of 𝒯' we have r(a) s(g) = 1, that is r(a) = s(g)⁻¹. So the function that is r on the
vertices and s⁻¹ on the facets is constant on each component, r(a) s(g) = 1 for all a ∉ g, and M'' = M'.
(3) `forest_bij`. So M ↦ M' is a map from the matrices for 𝒯 to those for 𝒯'. If we apply the map for 𝒯' and 𝒯 to M', the result and M differ by units, so they are equal by (2). A map of rings with points takes
M' to a matrix for 𝒯' that arises from the image of M by units; by (2) it is the matrix of the image of M.
(4) `forest_ring`. By the library theorem `NatBij.iso`, a bijection of the matrices over all rings with points that is compatible with the maps comes from an isomorphism of the rings, and this isomorphism takes
points to points. The set M(P) is not empty (`mp_nonempty`): each facet has an affine form that is 0 on it and positive at the other vertices, and (1) with R = ℝ gives a normalized matrix. The homeomorphism of the
points is `PtIso.homeo`. The generic matrix of A_P for 𝒯 goes to r(a) m'(a, g) s(g), where m' is the generic matrix for 𝒯'. At a point this gives c(a, g) = r s c'(a, g) with real r, s ≠ 0, and the absolute values
of r and s have the same product, because c(a, g) and c'(a, g) are positive for a ∉ g and 0 for a ∈ g.

=== FIDELITY
`forest_ring` is the printed sentence. P is given by the list v of its vertices in ℝ^d; V is any finite set of names and d is any dimension. The statement does not use that the points v are in convex position or
that they span ℝ^d, so it is stated for each finite list v; for a polytope it is the printed statement. `Fac v` are the facets, `graph v` is the graph of the pairs (a, g) with a not on g, and `SpanForest T (graph v)`
says that T is a subgraph without cycles that has the same components. `AP v T` is the ring A_P of the release: the polynomials over ℚ in the entries modulo the equations (0 at the incidences, 1 on T, all minors of
size d + 2), with all elements inverted that have no zero on M(P). The isomorphism is one of ℚ-algebras. The theorem says more than the print: the entries go to the entries times units of the rows and the columns,
and the isomorphism belongs to a homeomorphism of the two sets of normalized slack matrices that takes each matrix to a matrix of the same class (positive factors of the rows and the columns).
`forest_bij` and `forest_matrix` are the two sentences of the printed proof. The formula of Section 4 is proved in PathFormula.lean; here the new matrix is described as the only matrix for 𝒯' that arises from M by units of the rows
and the columns, which the formula computes. There is no hypothesis other than the two forests, and no cited theorem.
-/

open scoped Matrix
open Module MvPolynomial PT4.LocSch PT4.GConv PT4.SlackRing PT4.PrintedJ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacets.ShortPaper

section change

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} {T T' : SimpleGraph (V ⊕ Fac v)}

section one

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- the matrix M' arises from M by units of the rows and the columns -/
def Scaled (M M' : V × Fac v → A) : Prop := ∃ (r : V → Aˣ) (s : Fac v → Aˣ), ∀ i Z, M' (i, Z) = r i * M (i, Z) * s Z

theorem Scaled.symm {M M' : V × Fac v → A} (h : Scaled M M') : Scaled M' M := by
  obtain ⟨r, s, e⟩ := h
  exact ⟨fun i => (r i)⁻¹, fun Z => (s Z)⁻¹, fun i Z => by rw [e]; simp [mul_assoc]⟩

theorem Scaled.trans {M M' M'' : V × Fac v → A} (h : Scaled M M') (h' : Scaled M' M'') : Scaled M M'' := by
  obtain ⟨r, s, e⟩ := h
  obtain ⟨r', s', e'⟩ := h'
  exact ⟨fun i => r' i * r i, fun Z => s Z * s' Z, fun i Z => by rw [e', e, Units.val_mul, Units.val_mul]; ring⟩

theorem Scaled.map {M M' : V × Fac v → A} (h : Scaled M M') {B : Type} [CommRing B] (g : A →+* B) : Scaled (fun q => g (M q)) fun q => g (M' q) := by
  obtain ⟨r, s, e⟩ := h
  exact ⟨fun i => Units.map (g : A →* B) (r i), fun Z => Units.map (g : A →* B) (s Z), fun i Z => by
    show g (M' (i, Z)) = g (r i) * g (M (i, Z)) * g (s Z)
    rw [e, map_mul, map_mul]⟩

/-- a function on the vertices and the facets that agrees at the edges of a spanning forest agrees at each pair (a, g) with a not on g -/
theorem same_pair {α : Type} (hT : SpanForest T (graph v)) (f : V → α) (g : Fac v → α) (h : ∀ i Z, T.Adj (.inl i) (.inr Z) → f i = g Z) (i : V) (Z : Fac v) (hi : i ∉ Z.1) : f i = g Z :=
  forest_const hT (Sum.elim f g) (fun y y' hab => by
    rcases graph_cases (hT.1 hab) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
    · exact h i Z hab
    · exact (h i Z hab.symm).symm) ((graph_adj i Z).2 hi)

/-- (1) A MATRIX FOR ONE FOREST BECOMES A MATRIX FOR THE OTHER ONE by units of the rows and the columns -/
theorem change_ex (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) : ∃ M', NR Ω v T' M' ∧ Scaled M M' := by
  obtain ⟨r, s, e⟩ := scale_units hT' (fun i Z => M (i, Z)) fun i Z hi => H.unit _ fun p hp => (hM.pos p hp i Z hi).ne'
  refine ⟨fun q => r q.1 * M q * s q.2, ⟨fun i Z hi => ?_, e, fun a b => ?_, fun p hp i Z hi => ?_⟩, r, s, fun i Z => rfl⟩
  · show (r i : A) * M (i, Z) * s Z = 0
    rw [hM.zero i Z hi, mul_zero, zero_mul]
  · have k : (Matrix.of fun x y => (r (a x) : A) * M (a x, b y) * s (b y)) = Matrix.diagonal (fun x => (r (a x) : A)) * (Matrix.of fun x y => M (a x, b y)) * Matrix.diagonal fun y => (s (b y) : A) := by
      ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl
    show (Matrix.of fun x y => (r (a x) : A) * M (a x, b y) * s (b y)).det = 0
    rw [k, Matrix.det_mul, Matrix.det_mul, hM.minor, mul_zero, zero_mul]
  · have nr : ∀ i, p (r i) ≠ 0 := fun i => ((r i).isUnit.map p).ne_zero
    have ns : ∀ Z, p (s Z) ≠ 0 := fun Z => ((s Z).isUnit.map p).ne_zero
    have sg : ∀ i Z, (0 < p (r i) ↔ 0 < p (s Z)) ↔ 0 < p (r i) * p (s Z) := fun i Z => by
      rcases lt_or_gt_of_ne (nr i) with x | x <;> rcases lt_or_gt_of_ne (ns Z) with y | y
      · simp [x.not_gt, y.not_gt, mul_pos_of_neg_of_neg x y]
      · simp [x.not_gt, y]
      · simp [x, y.not_gt]
      · simp [x, y]
    have k : (0 < p (r i)) = (0 < p (s Z)) := same_pair hT' (fun i => 0 < p (r i)) (fun Z => 0 < p (s Z)) (fun i Z ht => propext ((sg i Z).2 (by
      have a := congrArg p (e i Z ht)
      rw [map_mul, map_mul, map_one] at a
      have b := hM.pos p hp i Z ((graph_adj i Z).1 (hT'.1 ht))
      by_contra q
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 q)) b.le
      linarith))) i Z hi
    have := mul_pos ((sg i Z).1 (iff_of_eq k)) (hM.pos p hp i Z hi)
    show 0 < p ((r i : A) * M (i, Z) * s Z)
    rw [map_mul, map_mul]; linarith

/-- (2) TWO MATRICES FOR ONE FOREST THAT DIFFER BY UNITS OF THE ROWS AND THE COLUMNS ARE EQUAL -/
theorem change_uniq (hT' : SpanForest T' (graph v)) {M M' : V × Fac v → A} (hM : NR Ω v T' M) (hM' : NR Ω v T' M') (h : Scaled M M') : M = M' := by
  obtain ⟨r, s, e⟩ := h
  funext ⟨i, Z⟩
  by_cases hi : i ∈ Z.1
  · rw [hM.zero i Z hi, hM'.zero i Z hi]
  · have k : r i = (s Z)⁻¹ := same_pair hT' r (fun Z => (s Z)⁻¹) (fun i Z ht => by
      have a := e i Z
      rw [hM.one i Z ht, hM'.one i Z ht, mul_one] at a
      exact mul_eq_one_iff_eq_inv.1 (Units.ext a.symm)) i Z hi
    rw [e, k, mul_right_comm, Units.inv_mul, one_mul]

/-- **THE MATRIX FOR THE OTHER FOREST**: a matrix over (A, Ω) for T has exactly one matrix over (A, Ω) for T' that arises from it by units of the rows and the columns -/
theorem forest_matrix (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) : ∃! M', NR Ω v T' M' ∧ Scaled M M' := by
  obtain ⟨M', h, k⟩ := change_ex H hT' hM
  exact ⟨M', ⟨h, k⟩, fun N hN => change_uniq hT' hN.1 h (hN.2.symm.trans k)⟩

/-- the matrix for the forest T' that arises from M -/
noncomputable def change (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) : V × Fac v → A := Classical.choose (change_ex H hT' hM)

theorem change_nr (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) : NR Ω v T' (change H hT' hM) := (Classical.choose_spec (change_ex H hT' hM)).1

theorem change_scaled (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) : Scaled M (change H hT' hM) := (Classical.choose_spec (change_ex H hT' hM)).2

end one

/-- (3) **THE BIJECTION OF THE MATRICES FOR TWO FORESTS**, for all rings with points, compatible with their maps -/
noncomputable def forest_bij (hT : SpanForest T (graph v)) (hT' : SpanForest T' (graph v)) : NatBij (Mats v T) (Mats v T') where
  toFun A _ _ Ω H :=
    { toFun := fun M => ⟨change H hT' M.2, change_nr H hT' M.2⟩
      invFun := fun M => ⟨change H hT M.2, change_nr H hT M.2⟩
      left_inv := fun M => Subtype.ext (change_uniq hT (change_nr H hT (change_nr H hT' M.2)) M.2 ((change_scaled H hT' M.2).trans (change_scaled H hT (change_nr H hT' M.2))).symm)
      right_inv := fun M => Subtype.ext (change_uniq hT' (change_nr H hT' (change_nr H hT M.2)) M.2 ((change_scaled H hT M.2).trans (change_scaled H hT' (change_nr H hT M.2))).symm) }
  nat A _ _ Ω H B _ _ Ω' H' g hg M hM := change_uniq hT' (change_nr H' hT' hM) ((change_nr H hT' M.2).map g hg) ((change_scaled H' hT' hM).symm.trans ((change_scaled H hT' M.2).map g))

end change

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {T T' : SimpleGraph (V ⊕ Fac v)}

/-- the set of the normalized slack matrices is not empty -/
theorem mp_nonempty (hT : SpanForest T (graph v)) : (MP v T).Nonempty := by
  have HR : RealPointed ℝ {RingHom.id ℝ} := ⟨⟨_, rfl⟩, fun r hr => isUnit_iff_ne_zero.2 (hr _ rfl)⟩
  obtain ⟨M, hM, -⟩ := norm_ex HR hT (x := fun i => Fin.cons 1 (v i)) fun Z => by
    obtain ⟨b, a, h, e⟩ := Z.2.1
    have k : ∀ i, (Fin.cons b a : Fin (d + 1) → ℝ) ⬝ᵥ (Fin.cons 1 (v i) : Fin (d + 1) → ℝ) = b + ∑ k, a k * v i k := fun i => by
      simp [dotProduct, Fin.sum_univ_succ]
    refine ⟨Fin.cons b a, fun i hi => ?_, fun i hi p hp => ?_⟩
    · rw [k]; rw [e] at hi; exact hi
    · rw [Set.mem_singleton_iff.1 hp, RingHom.id_apply, k]
      exact lt_of_le_of_ne (h i) fun q => hi (by rw [e]; exact q.symm)
  obtain ⟨p, hp, -⟩ := nf_mp (hM.nf (p := RingHom.id ℝ) rfl)
  exact ⟨p, hp⟩

/-- (4) **ANOTHER SPANNING FOREST GIVES AN ISOMORPHIC RING.** Let P be a polytope of any dimension with the vertices v, and let T and T' be two spanning forests of the graph that joins each vertex to the facets on
which it does not lie. Then the ℚ-algebras A_P for T and for T' are isomorphic. The isomorphism φ takes the entry (a, g) to the entry (a, g) times units of the row and the column. It belongs to a homeomorphism Θ of
the two sets of normalized slack matrices: the value of φ(x) at Θ(c) is the value of x at c; and Θ(c) arises from c by positive factors of the rows and the columns. -/
theorem forest_ring (hT : SpanForest T (graph v)) (hT' : SpanForest T' (graph v)) :
    ∃ (φ : AP v T ≃ₐ[ℚ] AP v T') (Θ : NF v T ≃ₜ NF v T'),
      (∃ (r : V → (AP v T')ˣ) (s : Fac v → (AP v T')ˣ), ∀ i Z, φ (algebraMap (CP v T) (AP v T) (mk v T (X (i, Z)))) = r i * algebraMap (CP v T') (AP v T') (mk v T' (X (i, Z))) * s Z) ∧
      (∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (p' : CP v T' →ₐ[ℚ] ℝ) (hp' : p' ∈ MP v T'), (∀ q, p (mk v T (X q)) = c.1 q) → (∀ q, p' (mk v T' (X q)) = (Θ c).1 q) →
        ∀ x, atPt (MP v T') p' hp' (φ x) = atPt (MP v T) p hp x) ∧
      ∀ c : NF v T, ∃ (a : V → ℝ) (b : Fac v → ℝ), (∀ i, 0 < a i) ∧ (∀ Z, 0 < b Z) ∧ ∀ i Z, (Θ c).1 (i, Z) = a i * c.1 (i, Z) * b Z := by
  let K : NatBij (Pnt (W := slackEqs v T') (MP v T')) (Pnt (W := slackEqs v T) (MP v T)) :=
    (forest_bij hT' hT).congr (fun A _ _ Ω z => pnt_nr A Ω z) fun A _ _ Ω z => (pnt_nr A Ω z).symm
  obtain ⟨φ, hφ, hg⟩ := K.iso (mp_nonempty hT') (mp_nonempty hT)
  have H : RealPointed (At (MP v T')) (PtS (W := slackEqs v T') (MP v T')) := at_realPointed _ (mp_nonempty hT')
  have h1 : Pnt (W := slackEqs v T') (MP v T') (At (MP v T')) (PtS (MP v T')) (gen (MP v T')) := Pnt.ofHom (χ := RingHom.id _) fun p hp => by rwa [RingHom.comp_id]
  obtain ⟨r, s, e⟩ : Scaled (gen (W := slackEqs v T') (MP v T')) ((K.toFun _ _ H ⟨_, h1⟩).1) := change_scaled H hT ((pnt_nr _ _ _).1 h1)
  have hs : ∀ i Z, φ (algebraMap (CP v T) (AP v T) (mk v T (X (i, Z)))) = r i * algebraMap (CP v T') (AP v T') (mk v T' (X (i, Z))) * s Z := fun i Z => (hg H h1 (i, Z)).trans (e i Z)
  obtain ⟨Θ, hΘ⟩ := PtIso.homeo (W := slackEqs v T) (W' := slackEqs v T') hφ
  let Ψ : NF v T ≃ₜ NF v T' := (Homeomorph.setCongr nf_cd).trans (Θ.trans (Homeomorph.setCongr nf_cd.symm))
  have hΨ : ∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (p' : CP v T' →ₐ[ℚ] ℝ) (hp' : p' ∈ MP v T'), (∀ q, p (mk v T (X q)) = c.1 q) → (∀ q, p' (mk v T' (X q)) = (Ψ c).1 q) →
      ∀ x, atPt (MP v T') p' hp' (φ x) = atPt (MP v T) p hp x := fun c p hp p' hp' h h' x => hΘ ⟨c.1, nf_cd (v := v) ▸ c.2⟩ p hp p' hp' h h' x
  refine ⟨φ, Ψ, ⟨r, s, hs⟩, hΨ, fun c => ?_⟩
  obtain ⟨p, hp, h⟩ := nf_mp c.2
  obtain ⟨p', hp', h'⟩ := nf_mp (Ψ c).2
  have hX : ∀ q, p (mk v T (X q)) = c.1 q := fun q => (h _).trans (aeval_X _ _)
  have hX' : ∀ q, p' (mk v T' (X q)) = (Ψ c).1 q := fun q => (h' _).trans (aeval_X _ _)
  let π := atPt (MP v T') p' hp'
  have nr : ∀ i, π (r i) ≠ 0 := fun i => ((r i).isUnit.map π).ne_zero
  have ns : ∀ Z, π (s Z) ≠ 0 := fun Z => ((s Z).isUnit.map π).ne_zero
  have k : ∀ i Z, c.1 (i, Z) = π (r i) * (Ψ c).1 (i, Z) * π (s Z) := fun i Z => by
    have := hΨ c p hp p' hp' hX hX' (algebraMap (CP v T) (AP v T) (mk v T (X (i, Z))))
    rw [hs, map_mul, map_mul, atPt_alg, atPt_alg, hX, hX'] at this
    exact this.symm
  refine ⟨fun i => |π (r i)|⁻¹, fun Z => |π (s Z)|⁻¹, fun i => inv_pos.2 (abs_pos.2 (nr i)), fun Z => inv_pos.2 (abs_pos.2 (ns Z)), fun i Z => ?_⟩
  have k' : c.1 (i, Z) = |π (r i)| * (Ψ c).1 (i, Z) * |π (s Z)| := by
    have a := congrArg abs (k i Z)
    rw [abs_mul, abs_mul, abs_of_nonneg (c.2.1.nn i Z), abs_of_nonneg ((Ψ c).2.1.nn i Z)] at a
    exact a
  have a1 := abs_ne_zero.2 (nr i)
  have a2 := abs_ne_zero.2 (ns Z)
  rw [k']; field_simp

end MarkedFacets.ShortPaper
