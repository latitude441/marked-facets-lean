/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.IntroSentences
public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let w be a pentagon whose names follow the boundary, and let [ijk] be the determinant of the vertices i, j, k. Each edge is a face, so all [ijk], i < j < k, have one sign (`cyc_of_boundary`). Conversely, this sign
condition gives the faces: the empty set, the vertices, the edges {i, i+1} and all (`cyc_faces`).
Send the vertices 1, 2, 0, 3 by a projective map to the points (0,0), (0,1), (1,0), (1,1). The fifth vertex then has homogeneous coordinates (p - q + 1, p, 1) with p = [124][013]/([123][014]) and q =
[024][013]/([023][014]) (`param`). By the signs 1 < q < p (`param_mem`), and each such (p, q) occurs (`normal_cyc`, `param_normal`).
In p and in q each vertex occurs equally often above and below, so a projective map does not change them (`param_proj`), and pentagons with equal numbers are equivalent (`normal_equiv`). So the shape space is the open
set {1 < q < p} of the plane. Both directions are quotients of polynomials with rational coefficients.

=== FIDELITY
Printed: "With this convention all triangles have one shape, all quadrilaterals have one shape, and the pentagons have a family of shapes of dimension two."
Lean: `pentagon_shapes`: for each pentagon P whose names 0, ..., 4 follow the boundary, the shape space of P is homeomorphic to {(p, q) : 1 < q < p}, an open and non-empty subset of the plane, by a map that is regular in
both directions. This is read as "a family of shapes of dimension two". The hypothesis `FollowsBoundary P` only fixes the names. That the vertices of each pentagon can be named in this way is not stated.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `pentagon_shapes` SAME. The names follow the boundary; that each pentagon has
such names is not stated.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-- `0` on the line through the points `i`, `j`: the determinant of the vectors `(1, w i), (1, w j), (1, w k)` of three points of the plane. -/
def br {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : ℝ := (w j 0 - w i 0) * (w k 1 - w i 1) - (w j 1 - w i 1) * (w k 0 - w i 0)

/-- The names follow the boundary: the consecutive pairs are edges. -/
def FollowsBoundary (w : Fin 5 → Fin 2 → ℝ) : Prop := ∀ i : Fin 5, IsFace w {i, i + 1}

/-- The convex position in the cyclic order, up to a reflection. -/
def Cyc (w : Fin 5 → Fin 2 → ℝ) : Prop := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j k : Fin 5, i < j → j < k → 0 < s * br w i j k

theorem br_form (w : Fin 5 → Fin 2 → ℝ) (i j k : Fin 5) : br w i j k = (w i 0 * w j 1 - w i 1 * w j 0) + ∑ m, (![w i 1 - w j 1, w j 0 - w i 0] : Fin 2 → ℝ) m * w k m := by
  simp [br, Fin.sum_univ_two]; ring

/-- An affine function, multiplied by a determinant, is a combination of its values at three points. -/
theorem br_rel (w : Fin 5 → Fin 2 → ℝ) (b : ℝ) (a : Fin 2 → ℝ) (i j k l : Fin 5) :
    br w j k l * (b + ∑ m, a m * w i m) - br w i k l * (b + ∑ m, a m * w j m) + br w i j l * (b + ∑ m, a m * w k m) - br w i j k * (b + ∑ m, a m * w l m) = 0 := by
  simp [br, Fin.sum_univ_two]; ring

theorem cyc_of_boundary {w : Fin 5 → Fin 2 → ℝ} (h : IsPolytope w) (e : FollowsBoundary w) : Cyc w := by
  have ne : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → br w i j k ≠ 0 := fun i j k ij ik jk q => by
    have N := fun a b r => no_three h ij ik jk (a := a) (b := b) r
    unfold br at q
    obtain ⟨a0, b0⟩ := N (w k 0 - w i 0) (-(w j 0 - w i 0)) (fun x => by fin_cases x <;> simp <;> linarith)
    obtain ⟨a1, b1⟩ := N (w k 1 - w i 1) (-(w j 1 - w i 1)) (fun x => by fin_cases x <;> simp <;> linarith)
    exact one_ne_zero (N 1 0 fun x => by fin_cases x <;> simp <;> linarith).1
  -- on one side of the line of an edge
  have side : ∀ i k l : Fin 5, k ≠ i → k ≠ i + 1 → l ≠ i → l ≠ i + 1 → 0 < br w i (i + 1) k * br w i (i + 1) l := fun i k l k1 k2 l1 l2 => by
    obtain ⟨b, a, h0, hz⟩ := e i
    have ij : i ≠ i + 1 := (by decide : ∀ i : Fin 5, i ≠ i + 1) i
    have z1 : b + ∑ m, a m * w i m = 0 := by have : i ∈ ({i, i + 1} : Set (Fin 5)) := by simp
                                             rw [hz] at this; exact this
    have z2 : b + ∑ m, a m * w (i + 1) m = 0 := by have : i + 1 ∈ ({i, i + 1} : Set (Fin 5)) := by simp
                                                   rw [hz] at this; exact this
    have ps : ∀ k, k ≠ i → k ≠ i + 1 → 0 < b + ∑ m, a m * w k m := fun k k1 k2 => lt_of_le_of_ne (h0 k) fun q => by
      have : k ∈ ({i, i + 1} : Set (Fin 5)) := by rw [hz]; exact q.symm
      simp [k1, k2] at this
    have r := br_rel w b a i (i + 1) k l
    rw [z1, z2] at r
    have pk := ps k k1 k2; have pl := ps l l1 l2
    have nk := ne i (i + 1) k ij k1.symm k2.symm
    have r' : br w i (i + 1) l * (b + ∑ m, a m * w k m) = br w i (i + 1) k * (b + ∑ m, a m * w l m) := by linarith
    have : br w i (i + 1) k * br w i (i + 1) l * (b + ∑ m, a m * w k m) = br w i (i + 1) k ^ 2 * (b + ∑ m, a m * w l m) := by linear_combination br w i (i + 1) k * r'
    have q : 0 < br w i (i + 1) k ^ 2 * (b + ∑ m, a m * w l m) := by positivity
    rw [← this] at q
    exact pos_of_mul_pos_left q pk.le
  have rot : ∀ i j k, br w i j k = br w j k i := fun i j k => by unfold br; ring
  have A1 := side 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have A2 := side 0 2 4 (by decide) (by decide) (by decide) (by decide)
  have B1 := side 1 0 3 (by decide) (by decide) (by decide) (by decide)
  have B2 := side 1 0 4 (by decide) (by decide) (by decide) (by decide)
  have C1 := side 2 1 0 (by decide) (by decide) (by decide) (by decide)
  have C2 := side 2 1 4 (by decide) (by decide) (by decide) (by decide)
  have D1 := side 3 2 0 (by decide) (by decide) (by decide) (by decide)
  have D2 := side 3 2 1 (by decide) (by decide) (by decide) (by decide)
  have E2 := side 4 3 1 (by decide) (by decide) (by decide) (by decide)
  have E3 := side 4 3 2 (by decide) (by decide) (by decide) (by decide)
  simp only [show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl, show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl, show (4 : Fin 5) + 1 = 0 from rfl] at A1 A2 B1 B2 C1 C2 D1 D2 E2 E3
  rw [← rot 0 1 2] at B1 B2
  rw [← rot 1 2 3, ← rot 0 2 3] at C1
  rw [← rot 1 2 3] at C2
  rw [← rot 2 3 4, ← rot 0 3 4] at D1
  rw [← rot 2 3 4, ← rot 1 3 4] at D2
  rw [rot 4 0 3, rot 4 0 1] at E2
  rw [rot 4 0 3, rot 4 0 2] at E3
  have n := ne 0 1 2 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne n with n | n
  · have p1 := neg_of_mul_pos_right A1 n.le; have p2 := neg_of_mul_pos_right A2 n.le
    have p3 := neg_of_mul_pos_right B1 n.le; have p4 := neg_of_mul_pos_right B2 n.le
    have p5 := neg_of_mul_pos_right C1 p3.le; have p6 := neg_of_mul_pos_right C2 p3.le
    have p7 := neg_of_mul_pos_right D1 p6.le; have p8 := neg_of_mul_pos_right D2 p6.le
    have p9 := neg_of_mul_pos_right E3 p7.le
    refine ⟨-1, .inr rfl, fun i j k ij jk => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (exfalso; revert ij; decide) | (exfalso; revert jk; decide) | (simp at *; assumption)
  · have p1 := pos_of_mul_pos_right A1 n.le; have p2 := pos_of_mul_pos_right A2 n.le
    have p3 := pos_of_mul_pos_right B1 n.le; have p4 := pos_of_mul_pos_right B2 n.le
    have p5 := pos_of_mul_pos_right C1 p3.le; have p6 := pos_of_mul_pos_right C2 p3.le
    have p7 := pos_of_mul_pos_right D1 p6.le; have p8 := pos_of_mul_pos_right D2 p6.le
    have p9 := pos_of_mul_pos_right E3 p7.le
    refine ⟨1, .inl rfl, fun i j k ij jk => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (exfalso; revert ij; decide) | (exfalso; revert jk; decide) | (simp at *; assumption)

/-! ## The faces of a pentagon -/

theorem face_inter {V : Type} {d : ℕ} {w : V → Fin d → ℝ} {Z Z' : Set V} (h : IsFace w Z) (h' : IsFace w Z') : IsFace w (Z ∩ Z') := by
  obtain ⟨b, a, h, rfl⟩ := h
  obtain ⟨b', a', h', rfl⟩ := h'
  have e : ∀ i, b + b' + ∑ k, (a + a') k * w i k = (b + ∑ k, a k * w i k) + (b' + ∑ k, a' k * w i k) := fun i => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  refine ⟨b + b', a + a', fun i => by rw [e]; exact add_nonneg (h i) (h' i), Set.ext fun i => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [e]
  constructor
  · rintro ⟨q, q'⟩; rw [q, q', add_zero]
  · intro q; have := h i; have := h' i; constructor <;> linarith

theorem edge_face {w : Fin 5 → Fin 2 → ℝ} (h : Cyc w) (i : Fin 5) : IsFace w {i, i + 1} := by
  obtain ⟨s, -, h⟩ := h
  have rot : ∀ i j k, br w i j k = br w j k i := fun i j k => by unfold br; ring
  have pos : ∀ k, k ≠ i → k ≠ i + 1 → 0 < s * br w i (i + 1) k := fun k k1 k2 => by
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl k1 | exact absurd rfl k2 | exact h _ _ _ (by decide) (by decide) | exact (rot _ _ _ ▸ h _ _ _ (by decide) (by decide)) | exact (rot _ _ _ ▸ rot _ _ _ ▸ h _ _ _ (by decide) (by decide))
  have z1 : br w i (i + 1) i = 0 := by unfold br; ring
  have z2 : br w i (i + 1) (i + 1) = 0 := by unfold br; ring
  have e : ∀ k, s * (w i 0 * w (i + 1) 1 - w i 1 * w (i + 1) 0) + ∑ m, (s • (![w i 1 - w (i + 1) 1, w (i + 1) 0 - w i 0] : Fin 2 → ℝ)) m * w k m = s * br w i (i + 1) k := fun k => by
    rw [br_form, mul_add, Finset.mul_sum]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨s * (w i 0 * w (i + 1) 1 - w i 1 * w (i + 1) 0), s • ![w i 1 - w (i + 1) 1, w (i + 1) 0 - w i 0], fun k => ?_, Set.ext fun k => ?_⟩
  · rw [e]; by_cases k1 : k = i
    · rw [k1, z1, mul_zero]
    · by_cases k2 : k = i + 1
      · rw [k2, z2, mul_zero]
      · exact (pos k k1 k2).le
  · show (k = i ∨ k = i + 1) ↔ _ = _
    rw [e]
    constructor
    · rintro (rfl | rfl); exacts [by rw [z1, mul_zero], by rw [z2, mul_zero]]
    · intro q; by_contra n; push Not at n; exact (pos k n.1 n.2).ne' q

theorem closed_sets : ∀ Z : Finset (Fin 5), (∀ m : Fin 5, (m.succAbove 0 ∈ Z ∧ m.succAbove 2 ∈ Z → m.succAbove 1 ∈ Z ∧ m.succAbove 3 ∈ Z) ∧ (m.succAbove 1 ∈ Z ∧ m.succAbove 3 ∈ Z → m.succAbove 0 ∈ Z ∧ m.succAbove 2 ∈ Z)) →
    Z = Finset.univ ∨ Z = ∅ ∨ ∃ i, Z = {i} ∨ Z = {i, i + 1} := by
  decide +kernel

theorem two_edges : ∀ i k : Fin 5, k = i ↔ (k = i ∨ k = i + 1) ∧ (k = i + 4 ∨ k = i + 4 + 1) := by decide

/-- The faces of a pentagon in the cyclic order: the empty set, the whole, the vertices and the five edges. -/
theorem cyc_faces {w : Fin 5 → Fin 2 → ℝ} (h : Cyc w) (Z : Set (Fin 5)) : IsFace w Z ↔ Z = Set.univ ∨ Z = ∅ ∨ ∃ i, Z = {i} ∨ Z = {i, i + 1} := by
  classical
  constructor
  · rintro ⟨b, a, h0, hZ⟩
    obtain ⟨s, -, h⟩ := h
    let f : Fin 5 → ℝ := fun i => b + ∑ m, a m * w i m
    have h0 : ∀ i, 0 ≤ f i := h0
    have hZ : ∀ i, i ∈ Z ↔ f i = 0 := fun i => by rw [hZ]; rfl
    -- two opposite corners of four points in the cyclic order
    have quad : ∀ i j k l : Fin 5, i < j → j < k → k < l → (i ∈ Z ∧ k ∈ Z → j ∈ Z ∧ l ∈ Z) ∧ (j ∈ Z ∧ l ∈ Z → i ∈ Z ∧ k ∈ Z) := fun i j k l ij jk kl => by
      have r : s * br w j k l * f i - s * br w i k l * f j + s * br w i j l * f k - s * br w i j k * f l = 0 := by
        have := br_rel w b a i j k l
        linear_combination s * this
      have p1 := h j k l jk kl; have p2 := h i k l (ij.trans jk) kl; have p3 := h i j l ij (jk.trans kl); have p4 := h i j k ij jk
      simp only [hZ]
      constructor
      · rintro ⟨a, c⟩
        rw [a, c] at r
        have q1 := mul_nonneg p2.le (h0 j); have q2 := mul_nonneg p4.le (h0 l)
        exact ⟨(mul_eq_zero.1 (by linarith : s * br w i k l * f j = 0)).resolve_left p2.ne', (mul_eq_zero.1 (by linarith : s * br w i j k * f l = 0)).resolve_left p4.ne'⟩
      · rintro ⟨a, c⟩
        rw [a, c] at r
        have q1 := mul_nonneg p1.le (h0 i); have q2 := mul_nonneg p3.le (h0 k)
        exact ⟨(mul_eq_zero.1 (by linarith : s * br w j k l * f i = 0)).resolve_left p1.ne', (mul_eq_zero.1 (by linarith : s * br w i j l * f k = 0)).resolve_left p3.ne'⟩
    have hf : (Z.toFinset : Set (Fin 5)) = Z := Set.coe_toFinset Z
    rcases closed_sets Z.toFinset (fun m => by simpa only [Set.mem_toFinset] using quad (m.succAbove 0) (m.succAbove 1) (m.succAbove 2) (m.succAbove 3) (Fin.succAbove_lt_succAbove_iff.2 (by decide)) (Fin.succAbove_lt_succAbove_iff.2 (by decide)) (Fin.succAbove_lt_succAbove_iff.2 (by decide))) with q | q | ⟨i, q | q⟩ <;> rw [q] at hf <;> rw [← hf]
    · left; simp
    · right; left; simp
    · right; right; exact ⟨i, .inl (by simp)⟩
    · right; right; exact ⟨i, .inr (by simp)⟩
  · rintro (rfl | rfl | ⟨i, rfl | rfl⟩)
    · exact ⟨0, 0, fun _ => by simp, by ext; simp⟩
    · exact ⟨1, 0, fun _ => by simp, by ext; simp⟩
    · have := face_inter (edge_face h i) (edge_face h (i + 4))
      convert this using 1
      ext k; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_insert_iff]
      exact two_edges i k
    · exact edge_face h i

/-! ## The normal form -/

/-- The set of the parameters, an open set of the plane. -/
def pentagonSet : Set (Fin 2 → ℝ) := {y | 1 < y 1 ∧ y 1 < y 0}

/-- The pentagon with the vertices `(1, 0), (0, 0), (0, 1), (1, 1), (p, 1)/(p - q + 1)`. -/
noncomputable def normalPentagon (y : Fin 2 → ℝ) : Fin 5 → Fin 2 → ℝ := ![![1, 0], ![0, 0], ![0, 1], ![1, 1], ![y 0 / (y 0 - y 1 + 1), 1 / (y 0 - y 1 + 1)]]

theorem normal_cyc {y : Fin 2 → ℝ} (hy : y ∈ pentagonSet) : Cyc (normalPentagon y) := by
  obtain ⟨h1, h2⟩ := hy
  have t0 : 0 < y 0 - y 1 + 1 := by linarith
  refine ⟨-1, .inr rfl, fun i j k ij jk => ?_⟩
  have a1 : 0 < y 0 / (y 0 - y 1 + 1) := div_pos (by linarith) t0
  have a2 : 0 < (y 0 - y 1 + 1)⁻¹ := inv_pos.2 t0
  have a3 : 1 < y 0 / (y 0 - y 1 + 1) := (one_lt_div t0).2 (by linarith)
  have a4 : (y 0 - y 1 + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | (exfalso; revert ij; decide) | (exfalso; revert jk; decide)
    | (simp [br, normalPentagon]; done)
    | (simp [br, normalPentagon]; linarith)

theorem normal_polytope {y : Fin 2 → ℝ} (hy : y ∈ pentagonSet) : IsPolytope (normalPentagon y) := by
  refine ⟨PT4.Face.aff_of_cert fun l => ?_, PT4.Face.ci_of_faces fun i => (cyc_faces (normal_cyc hy) _).2 (.inr (.inr ⟨i, .inl rfl⟩))⟩
  fin_cases l
  · exact ⟨![1, -1, 0, 0, 0], by simp [Fin.sum_univ_five], fun k => by fin_cases k <;> simp [normalPentagon, Fin.sum_univ_five]⟩
  · exact ⟨![0, -1, 1, 0, 0], by simp [Fin.sum_univ_five], fun k => by fin_cases k <;> simp [normalPentagon, Fin.sum_univ_five]⟩

/-- The two parameters of a pentagon: cross ratios of its determinants. -/
noncomputable def param (w : Fin 5 → Fin 2 → ℝ) : Fin 2 → ℝ := ![br w 1 2 4 * br w 0 1 3 / (br w 1 2 3 * br w 0 1 4), br w 0 2 4 * br w 0 1 3 / (br w 0 2 3 * br w 0 1 4)]

theorem param_mem {w : Fin 5 → Fin 2 → ℝ} (h : Cyc w) : param w ∈ pentagonSet := by
  obtain ⟨s, hs, h⟩ := h
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have p123 := h 1 2 3 (by decide) (by decide); have p014 := h 0 1 4 (by decide) (by decide); have p023 := h 0 2 3 (by decide) (by decide)
  have p013 := h 0 1 3 (by decide) (by decide); have p012 := h 0 1 2 (by decide) (by decide); have p034 := h 0 3 4 (by decide) (by decide); have p234 := h 2 3 4 (by decide) (by decide)
  have P : ∀ a b, 0 < s * a → 0 < s * b → 0 < a * b := fun a b x y => by have := mul_pos x y; nlinarith
  have d1 := P _ _ p023 p014; have d2 := P _ _ p123 p014
  -- the two Plücker relations
  have r1 : br w 0 2 4 * br w 0 1 3 - br w 0 2 3 * br w 0 1 4 = br w 0 1 2 * br w 0 3 4 := by unfold br; ring
  have r2 : br w 1 2 4 * br w 0 2 3 - br w 0 2 4 * br w 1 2 3 = br w 0 1 2 * br w 2 3 4 := by unfold br; ring
  constructor
  · show 1 < br w 0 2 4 * br w 0 1 3 / (br w 0 2 3 * br w 0 1 4)
    rw [one_lt_div d1]; have := P _ _ p012 p034; linarith
  · show br w 0 2 4 * br w 0 1 3 / (br w 0 2 3 * br w 0 1 4) < br w 1 2 4 * br w 0 1 3 / (br w 1 2 3 * br w 0 1 4)
    rw [div_lt_div_iff₀ d1 d2]
    have q := mul_pos (P _ _ p012 p234) (P _ _ p013 p014)
    have : br w 1 2 4 * br w 0 1 3 * (br w 0 2 3 * br w 0 1 4) - br w 0 2 4 * br w 0 1 3 * (br w 1 2 3 * br w 0 1 4) = br w 0 1 2 * br w 2 3 4 * (br w 0 1 3 * br w 0 1 4) := by rw [← r2]; ring
    linarith

theorem param_normal {y : Fin 2 → ℝ} (hy : y ∈ pentagonSet) : param (normalPentagon y) = y := by
  obtain ⟨h1, h2⟩ := hy
  have t0 : y 0 - y 1 + 1 ≠ 0 := by linarith
  funext i
  fin_cases i
  · simp [param, br, normalPentagon]; field_simp
  · simp [param, br, normalPentagon]; field_simp; ring

/-- The parameters do not change under projective maps. -/
theorem param_proj {w w' : Fin 5 → Fin 2 → ℝ} (hw' : Cyc w') (h : IsProjIso w w' (Equiv.refl _)) : param w = param w' := by
  obtain ⟨g, k, h⟩ := h
  let G : Fin 3 → ℝ × (Fin 2 → ℝ) := ![g (1, 0), g (0, ![1, 0]), g (0, ![0, 1])]
  have hg : ∀ x : Fin 2 → ℝ, g (1, x) = G 0 + x 0 • G 1 + x 1 • G 2 := fun x => by
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]; congr 1
    refine Prod.ext (by simp) (funext fun i => ?_); fin_cases i <;> simp
  let C : ℝ := (G 0).1 * ((G 1).2 0 * (G 2).2 1 - (G 1).2 1 * (G 2).2 0) - (G 1).1 * ((G 0).2 0 * (G 2).2 1 - (G 0).2 1 * (G 2).2 0) + (G 2).1 * ((G 0).2 0 * (G 1).2 1 - (G 0).2 1 * (G 1).2 0)
  have c0 : ∀ i, k i = (G 0).1 + w i 0 * (G 1).1 + w i 1 * (G 2).1 := fun i => by
    have := congrArg Prod.fst (h i).2; rw [hg] at this; simpa using this.symm
  have c1 : ∀ i m, k i * w' i m = (G 0).2 m + w i 0 * (G 1).2 m + w i 1 * (G 2).2 m := fun i m => by
    have := congrFun (congrArg Prod.snd (h i).2) m; rw [hg] at this; simpa using this.symm
  have T : ∀ i j l, k i * k j * k l * br w' i j l = C * br w i j l := fun i j l => by
    have e : k i * k j * k l * br w' i j l = k i * ((k j * w' j 0) * (k l * w' l 1) - (k j * w' j 1) * (k l * w' l 0)) - k j * ((k i * w' i 0) * (k l * w' l 1) - (k i * w' i 1) * (k l * w' l 0)) + k l * ((k i * w' i 0) * (k j * w' j 1) - (k i * w' i 1) * (k j * w' j 0)) := by
      unfold br; ring
    rw [e, c1, c1, c1, c1, c1, c1, c0, c0, c0]; simp only [C, br]; ring
  have k0 := fun i => (h i).1.ne'
  have nz : ∀ {w : Fin 5 → Fin 2 → ℝ}, Cyc w → ∀ i j l : Fin 5, i < j → j < l → br w i j l ≠ 0 := fun ⟨s, _, q⟩ i j l a b z => by have := q i j l a b; rw [z, mul_zero] at this; exact lt_irrefl _ this
  have C0 : C ≠ 0 := fun z => by
    have := T 0 1 2; rw [z, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (k0 0) (k0 1)) (k0 2)) (nz hw' 0 1 2 (by decide) (by decide)) this
  have R : ∀ i j l, br w i j l = k i * k j * k l * br w' i j l / C := fun i j l => by rw [T, mul_div_cancel_left₀ _ C0]
  have := k0 0; have := k0 1; have := k0 2; have := k0 3; have := k0 4
  have := nz hw' 1 2 3 (by decide) (by decide); have := nz hw' 0 1 4 (by decide) (by decide); have := nz hw' 0 2 3 (by decide) (by decide)
  funext i
  fin_cases i
  · simp only [param, Fin.zero_eta, Matrix.cons_val_zero]; rw [R 1 2 4, R 0 1 3, R 1 2 3, R 0 1 4]; field_simp
  · simp only [param, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [R 0 2 4, R 0 1 3, R 0 2 3, R 0 1 4]; field_simp

/-- Every pentagon is projectively equivalent to its normal form. -/
theorem normal_equiv {w : Fin 5 → Fin 2 → ℝ} (h : Cyc w) : IsProjIso w (normalPentagon (param w)) (Equiv.refl _) := by
  have pm := param_mem h
  obtain ⟨s, hs, h⟩ := h
  have P : ∀ a b, 0 < s * a → 0 < s * b → 0 < a / b := fun a b x y => by
    have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rw [← mul_div_mul_left a b s0]; exact div_pos x y
  have p123 := h 1 2 3 (by decide) (by decide); have p014 := h 0 1 4 (by decide) (by decide); have p023 := h 0 2 3 (by decide) (by decide)
  have p013 := h 0 1 3 (by decide) (by decide); have p012 := h 0 1 2 (by decide) (by decide)
  have nz : ∀ {a}, 0 < s * a → a ≠ 0 := fun q z => by rw [z, mul_zero] at q; exact lt_irrefl _ q
  have n012 := nz p012; have n123 := nz p123; have n023 := nz p023; have n013 := nz p013; have n014 := nz p014
  -- a basis of three vectors
  have B : ∀ {v : Fin 5 → Fin 2 → ℝ}, br v 0 1 2 ≠ 0 → ∃ b : Basis (Fin 3) ℝ (ℝ × (Fin 2 → ℝ)), b 0 = (1, v 0) ∧ b 1 = (1, v 1) ∧ b 2 = (1, v 2) := fun {v} n => by
    have li : LinearIndependent ℝ (![(1, v 0), (1, v 1), (1, v 2)] : Fin 3 → ℝ × (Fin 2 → ℝ)) := by
      refine Fintype.linearIndependent_iff.2 fun c q => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q
      have q0 : c 0 + c 1 + c 2 = 0 := by simpa using congrArg Prod.fst q
      have qx : ∀ m, c 0 * v 0 m + c 1 * v 1 m + c 2 * v 2 m = 0 := fun m => by simpa using congrFun (congrArg Prod.snd q) m
      have x0 := qx 0; have x1 := qx 1
      have a2 : c 2 * br v 0 1 2 = 0 := by unfold br; linear_combination (v 1 0 - v 0 0) * x1 - (v 1 1 - v 0 1) * x0 - ((v 1 0 - v 0 0) * v 0 1 - (v 1 1 - v 0 1) * v 0 0) * q0
      have a1 : c 1 * br v 0 1 2 = 0 := by unfold br; linear_combination (v 2 1 - v 0 1) * x0 - (v 2 0 - v 0 0) * x1 - ((v 2 1 - v 0 1) * v 0 0 - (v 2 0 - v 0 0) * v 0 1) * q0
      have a2 := (mul_eq_zero.1 a2).resolve_right n; have a1 := (mul_eq_zero.1 a1).resolve_right n
      have a0 : c 0 = 0 := by rw [a1, a2] at q0; simpa using q0
      intro i; fin_cases i; exacts [a0, a1, a2]
    exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), by simp, by simp, by simp⟩
  obtain ⟨b, b0, b1, b2⟩ := B n012
  let y := param w
  obtain ⟨c, c0, c1, c2⟩ := B (v := normalPentagon y) (by simp [br, normalPentagon])
  let al := br w 1 2 3 / br w 0 1 2; let be := br w 0 2 3 / br w 0 1 2; let ga := br w 0 1 3 / br w 0 1 2
  have al0 : 0 < al := P _ _ p123 p012; have be0 : 0 < be := P _ _ p023 p012; have ga0 : 0 < ga := P _ _ p013 p012
  let u : Fin 3 → ℝ := ![al⁻¹, be⁻¹, ga⁻¹]
  have u0 : ∀ i, u i ≠ 0 := fun i => by fin_cases i; exacts [(inv_pos.2 al0).ne', (inv_pos.2 be0).ne', (inv_pos.2 ga0).ne']
  let g := b.equiv (c.isUnitSMul fun i => (u0 i).isUnit) (Equiv.refl _)
  have gb : ∀ i, g (b i) = u i • c i := fun i => by rw [Basis.equiv_apply, Equiv.refl_apply, Basis.isUnitSMul_apply]
  have g0 : g (1, w 0) = al⁻¹ • (1, normalPentagon y 0) := by rw [← b0, gb, c0]; rfl
  have g1 : g (1, w 1) = be⁻¹ • (1, normalPentagon y 1) := by rw [← b1, gb, c1]; rfl
  have g2 : g (1, w 2) = ga⁻¹ • (1, normalPentagon y 2) := by rw [← b2, gb, c2]; rfl
  -- the fourth and the fifth vector in this basis
  have ex : ∀ l, ((1, w l) : ℝ × (Fin 2 → ℝ)) = (br w 1 2 l / br w 0 1 2) • (1, w 0) - (br w 0 2 l / br w 0 1 2) • (1, w 1) + (br w 0 1 l / br w 0 1 2) • (1, w 2) := fun l => by
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp; field_simp; unfold br; ring
    · simp; field_simp; fin_cases m <;> simp [br] <;> ring
  have t0 : 0 < y 0 - y 1 + 1 := by have := pm.1; have := pm.2; linarith
  have y0 : y 0 = br w 1 2 4 * br w 0 1 3 / (br w 1 2 3 * br w 0 1 4) := rfl
  have y1 : y 1 = br w 0 2 4 * br w 0 1 3 / (br w 0 2 3 * br w 0 1 4) := rfl
  refine ⟨g, ![al⁻¹, be⁻¹, ga⁻¹, 1, br w 0 1 4 / br w 0 1 3 * (y 0 - y 1 + 1)], fun i => ?_⟩
  fin_cases i
  · exact ⟨inv_pos.2 al0, g0⟩
  · exact ⟨inv_pos.2 be0, g1⟩
  · exact ⟨inv_pos.2 ga0, g2⟩
  · refine ⟨one_pos, ?_⟩
    show g (1, w 3) = (1 : ℝ) • (1, normalPentagon y 3)
    rw [ex 3, map_add, map_sub, map_smul, map_smul, map_smul, g0, g1, g2, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ al0.ne', mul_inv_cancel₀ be0.ne', mul_inv_cancel₀ ga0.ne']
    refine Prod.ext (by simp) (funext fun m => ?_); fin_cases m <;> simp [normalPentagon]
  · refine ⟨mul_pos (P _ _ p014 p013) t0, ?_⟩
    show g (1, w 4) = (br w 0 1 4 / br w 0 1 3 * (y 0 - y 1 + 1)) • (1, normalPentagon y 4)
    have e1 : br w 1 2 4 / br w 0 1 2 * al⁻¹ = br w 0 1 4 / br w 0 1 3 * y 0 := by simp only [al]; rw [y0]; field_simp
    have e2 : br w 0 2 4 / br w 0 1 2 * be⁻¹ = br w 0 1 4 / br w 0 1 3 * y 1 := by simp only [be]; rw [y1]; field_simp
    have e3 : br w 0 1 4 / br w 0 1 2 * ga⁻¹ = br w 0 1 4 / br w 0 1 3 := by simp only [ga]; field_simp
    rw [ex 4, map_add, map_sub, map_smul, map_smul, map_smul, g0, g1, g2, smul_smul, smul_smul, smul_smul, e1, e2, e3]
    have t1 := t0.ne'
    refine Prod.ext (by simp [normalPentagon]; ring) (funext fun m => ?_); fin_cases m <;> simp [normalPentagon] <;> field_simp

/-! ## The shape space -/

theorem set_basic : IsBasic pentagonSet ∧ IsOpen pentagonSet ∧ pentagonSet.Nonempty := by
  refine ⟨⟨∅, {MvPolynomial.X 1 - 1, MvPolynomial.X 0 - MvPolynomial.X 1}, by ext y; simp [pentagonSet]⟩, ?_, ⟨![3, 2], by simp [pentagonSet]; norm_num⟩⟩
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) (continuous_apply 0))

/-- Pentagons whose names follow the boundary have the same faces. -/
theorem cyc_same {w w' : Fin 5 → Fin 2 → ℝ} (h : Cyc w) (h' : Cyc w') : IsCombIso w w' (Equiv.refl _) := fun Z => by
  rw [Equiv.coe_refl, Set.image_id, cyc_faces h, cyc_faces h']

/-- **The pentagons have a family of shapes of dimension two.** Let `P` be a pentagon whose names follow the boundary. Its shape space is homeomorphic, by a map that is regular in both directions, to the set `1 < q < p` of points `(p, q)`,
a non-empty open set of the plane. -/
theorem pentagon_shapes {P : Fin 5 → Fin 2 → ℝ} (hP : IsPolytope P) (hB : FollowsBoundary P) : IsOpen pentagonSet ∧ pentagonSet.Nonempty ∧ ∃ Θ : ShapeSpace P ≃ₜ pentagonSet, IsBiregular Θ := by
  have cP := cyc_of_boundary hP hB
  have cw : ∀ w : Realization P, Cyc w.1 := fun w => cyc_of_boundary w.2.1 fun i => by have := (w.2.2 {i, i + 1}).1 (hB i); rwa [Equiv.coe_refl, Set.image_id] at this
  let θ : Realization P → pentagonSet := fun w => ⟨param w.1, param_mem (cw w)⟩
  let W : pentagonSet → Realization P := fun y => ⟨normalPentagon y.1, normal_polytope y.2, cyc_same cP (normal_cyc y.2)⟩
  have θW : ∀ y, θ (W y) = y := fun y => Subtype.ext (param_normal y.2)
  let Θ : ShapeSpace P ≃ pentagonSet :=
    { toFun := Quot.lift θ fun w w' h => Subtype.ext (param_proj (cw w') h)
      invFun := fun y => classOf (W y)
      left_inv := fun c => by
        obtain ⟨w, rfl⟩ := Quot.exists_rep c
        exact (classOf_eq.2 (normal_equiv (cw w))).symm
      right_inv := θW }
  have nz : ∀ (w : Realization P) (i j l : Fin 5), i < j → j < l → br w.1 i j l ≠ 0 := fun w i j l a b z => by
    obtain ⟨s, -, q⟩ := cw w; have := q i j l a b; rw [z, mul_zero] at this; exact lt_irrefl _ this
  let X : Fin 5 → Fin 2 → MvPolynomial (Fin 5 × Fin 2) ℚ := fun i m => MvPolynomial.X (i, m)
  let bp : Fin 5 → Fin 5 → Fin 5 → MvPolynomial (Fin 5 × Fin 2) ℚ := fun i j k => (X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) * (X k 0 - X i 0)
  have hb : ∀ (w : Realization P) i j k, MvPolynomial.aeval (fun p : Fin 5 × Fin 2 => w.1 p.1 p.2) (bp i j k) = br w.1 i j k := fun w i j k => by simp [bp, X, br]
  have r1 : ∀ n, IsRegular (fun (w : Realization P) (p : Fin 5 × Fin 2) => w.1 p.1 p.2) fun w => (θ w).1 n := fun n => by
    fin_cases n
    · refine ⟨bp 1 2 4 * bp 0 1 3, bp 1 2 3 * bp 0 1 4, fun w => ?_⟩
      rw [map_mul, map_mul, hb, hb, hb, hb]
      exact ⟨mul_ne_zero (nz w 1 2 3 (by decide) (by decide)) (nz w 0 1 4 (by decide) (by decide)), rfl⟩
    · refine ⟨bp 0 2 4 * bp 0 1 3, bp 0 2 3 * bp 0 1 4, fun w => ?_⟩
      rw [map_mul, map_mul, hb, hb, hb, hb]
      exact ⟨mul_ne_zero (nz w 0 2 3 (by decide) (by decide)) (nz w 0 1 4 (by decide) (by decide)), rfl⟩
  have r2 : ∀ a k, IsRegularOn pentagonSet fun y => (W y).1 a k := fun a k => by
    have cn : ∀ r : ℚ, IsRegularOn pentagonSet fun _ => (r : ℝ) := fun r => ⟨MvPolynomial.C r, 1, fun y => by simp⟩
    have c0 : IsRegularOn pentagonSet fun _ => (0 : ℝ) := by simpa using cn 0
    have c1 : IsRegularOn pentagonSet fun _ => (1 : ℝ) := by simpa using cn 1
    have t0 : ∀ y : pentagonSet, y.1 0 - y.1 1 + 1 ≠ 0 := fun y => by have := y.2.1; have := y.2.2; linarith
    fin_cases a <;> fin_cases k <;> first | exact c0 | exact c1 | exact ⟨MvPolynomial.X 0, MvPolynomial.X 0 - MvPolynomial.X 1 + 1, fun y => by simpa [W, normalPentagon] using t0 y⟩ | exact ⟨1, MvPolynomial.X 0 - MvPolynomial.X 1 + 1, fun y => by simpa [W, normalPentagon] using t0 y⟩
  obtain ⟨⟨ct, ct'⟩, -⟩ := fields_and_topology_automatic (v := P) Θ θ (fun _ => rfl) r1 W (fun _ => rfl) r2
  exact ⟨set_basic.2.1, set_basic.2.2, ⟨Θ, ct, ct'⟩, r1, W, fun _ => rfl, r2⟩

end MarkedFacets.Remarks
