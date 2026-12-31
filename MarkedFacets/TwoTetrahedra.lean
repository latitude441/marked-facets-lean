/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import Library.KFields.Conv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
An affine function f on ℝ⁴ has the values b, b + a₁, b + a₂, b + a₃ at the vertices 0, e₁, e₂, e₃ of the first tetrahedron and B, B + ta₁, B + a₂, B + a₃ at the vertices of the second one, and b, B, a₁, a₂, a₃ are arbitrary (`value_X`).
ONE FACE LATTICE. Let t, t' > 1 and let f be ≥ 0 at the vertices of X_t. We look for numbers b', B', c₁, c₂, c₃ for t' with the same zeros and the other values positive (`signs_move`).
(1) b + a₁ > 0 and B + ta₁ > 0: change only a₁, to 1.
(2) b + a₁ = 0 = B + ta₁: then B = tb. Take B' = t'b and keep the rest. For b > 0 we have B + a₂ = (b + a₂) + (t - 1)b > 0, and the same for t' and for a₃. For b = 0 nothing changes.
(3) b + a₁ = 0 < B + ta₁: then B > tb ≥ b, so B, B + a₂, B + a₃ > 0. Take B' = B + t'b.
(4) b + a₁ > 0 = B + ta₁: then a₁ = -B/t and b > B/t. If B = 0, then a₁ = 0 and nothing changes. Let B > 0 and take c₁ = -B/t'. If b ≥ B, then b > B/t', and we keep the rest. If b < B, take b' = (B + B/t')/2, which is between B/t' and B, and keep the values b + a₂ and b + a₃;
the values B + a₂ and B + a₃ were positive because B > b, and they stay so because B > b'.
So each face of X_t is a face of X_t', and the other way (`hullX_faces`).
POLYTOPE AND FACETS. For each of the eight points there is an affine function that is 0 there and positive at the other seven, so the points are in convex position; differences of vertices give the four basis vectors. The last coordinate s and 1 - s show that the two tetrahedra are
faces. An affine function that is 0 on one tetrahedron is constant on the other one, so these faces are facets.
SHAPES. The linear map that multiplies the first coordinate by t'/t takes conv(0, te₁, e₂, e₃) × {1} to conv(0, t'e₁, e₂, e₃) × {1}. The first tetrahedron does not depend on t.
THE TWO TOGETHER (`pair_determines`). Let one linear bijection of ℝ⁵ take each vector (1, x) of X_t to a positive multiple of the vector of X_t'. Write p₀, …, p₃ and q₀, …, q₃ for the vectors of the two tetrahedra. The relation p₂ - p₀ = q₂ - q₀ goes over to a relation of the images; the
comparison of coordinates shows that the factors of p₀, p₂, q₀, q₂ are one number k. The relation t(p₁ - p₀) = q₁ - q₀ gives in the same way the factor k for q₁ and p₁, and then the first coordinate gives tk = kt'. So t = t'.
`position_carries`. Theorem D for the family X_t over the basic set t > 1 and the two tetrahedra gives P. If one projective map takes the marked facets of w to those of w', then with the maps of Theorem D one projective map takes the two tetrahedra for t to those for t', so t = t', and w
and w' have one class.

=== FIDELITY
Printed (after Theorem D): "The position can carry the parameter alone. For t>1 let X_t be the convex hull in R^4 of the tetrahedra conv(0,e_1,e_2,e_3)×{0} and conv(0,te_1,e_2,e_3)×{1}, where e_1,e_2,e_3 is the standard basis of R^3. These hulls have one face lattice.
Each tetrahedron has the same shape for all t, but the two together determine t."
Lean: `example_X`: for t, t' > 1: X_t is a 4-polytope with the eight points as its vertices, and the two tetrahedra are facets of it; X_t and X_t' have the same faces, with the names (j, i) of the vertices; for each j a projective map takes the tetrahedron j for t to the
tetrahedron j for t', vertex by vertex; and one projective map takes both tetrahedra for t to those for t', vertex by vertex, if and only if t = t'. `hullX_hull`: the convex hull of the eight points is the convex hull of the two tetrahedra.
`position_carries`: Theorem D for this family gives a 4-polytope P with two marked facets and a homeomorphism from its shape space onto the numbers t > 1; in the realizations with the parameter t the marked facets are together the two tetrahedra of X_t up to one projective map, and
two realizations with projectively equivalent positions of the marked facets have one class. This makes the sentence "The position can carry the parameter alone" exact; the shape of each marked facet is one for all t by `tetra_shape`.
Notes. (1) "Shape" is, as in the paper, up to projective maps vertex by vertex; so "determine t" is for the tetrahedra with the names of their vertices. (2) That X_t is a polytope with these facets is not printed; it is what Theorem D needs. (3) The two sentences before the
example (that X_y can have many more realizations, and that different y can give equivalent X_y) are `realizations_and_equivalent_members` in IntroSentences.lean. (4) A point x is the vector (1, x); the paper writes (x, 1).
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `example_X`, `hullX_polytope`, `hullX_facets`, `hullX_faces`, `hullX_hull` and `tetra_shape` SAME.
`pair_determines` STRONGER: t' is any real number. `position_carries` STRONGER: the exact form of "The position can carry the parameter alone", for one polytope P; the constant shape of each facet comes from `tetra_shape`.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-- The vertices `0, t e₁, e₂, e₃` in `ℝ³`, at the height `h` in `ℝ⁴`: the tetrahedron `conv(0, t e₁, e₂, e₃) × {h}`. -/
def tetra (t h : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, h], ![t, 0, 0, h], ![0, 1, 0, h], ![0, 0, 1, h]]

/-- The eight vertices of `X_t`: `(0, i)` is the vertex `i` of `conv(0, e₁, e₂, e₃) × {0}`, and `(1, i)` is the vertex `i` of `conv(0, t e₁, e₂, e₃) × {1}`. -/
def hullX (t : ℝ) : Fin 2 × Fin 4 → Fin 4 → ℝ := fun v => (![tetra 1 0, tetra t 1] : Fin 2 → Fin 4 → Fin 4 → ℝ) v.1 v.2

/-- The convex hull of the eight points is the convex hull of the two tetrahedra. -/
theorem hullX_hull (t : ℝ) : convexHull ℝ (Set.range (hullX t)) = convexHull ℝ (convexHull ℝ (Set.range (tetra 1 0)) ∪ convexHull ℝ (Set.range (tetra t 1))) := by
  rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  congr 1
  ext x; constructor
  · rintro ⟨⟨j, i⟩, rfl⟩
    fin_cases j
    exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨(0, i), rfl⟩, ⟨(1, i), rfl⟩]

/-- `y` is not negative, and it is `0` exactly if `x` is `0`. -/
def SameSign (x y : ℝ) : Prop := 0 ≤ y ∧ (y = 0 ↔ x = 0)

theorem SameSign.pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : SameSign x y := ⟨hy.le, by simp [hx.ne', hy.ne']⟩
theorem SameSign.eq {x y : ℝ} (hx : 0 ≤ x) (h : y = x) : SameSign x y := ⟨h ▸ hx, by rw [h]⟩
theorem SameSign.zero {x y : ℝ} (hx : x = 0) (h : y = 0) : SameSign x y := ⟨h.ge, by simp [hx, h]⟩

/-- An affine function with the values `b`, `b + a₁`, `b + a₂`, `b + a₃` on the first tetrahedron and `B`, `B + t a₁`, `B + a₂`, `B + a₃` on the second one can be changed into one for the number `t'` with the same signs. -/
theorem signs_move {t t' b B a₁ a₂ a₃ : ℝ} (ht : 1 < t) (ht' : 1 < t') (h0 : 0 ≤ b) (h1 : 0 ≤ b + a₁) (h2 : 0 ≤ b + a₂) (h3 : 0 ≤ b + a₃) (k0 : 0 ≤ B) (k1 : 0 ≤ B + t * a₁) (k2 : 0 ≤ B + a₂) (k3 : 0 ≤ B + a₃) :
    ∃ b' B' c₁ c₂ c₃ : ℝ, (SameSign b b' ∧ SameSign (b + a₁) (b' + c₁) ∧ SameSign (b + a₂) (b' + c₂) ∧ SameSign (b + a₃) (b' + c₃)) ∧
      SameSign B B' ∧ SameSign (B + t * a₁) (B' + t' * c₁) ∧ SameSign (B + a₂) (B' + c₂) ∧ SameSign (B + a₃) (B' + c₃) := by
  have t0 : 0 < t := by linarith
  have t0' : 0 < t' := by linarith
  rcases h1.eq_or_lt with h1 | h1
  · have e1 : a₁ = -b := by linarith
    subst e1
    rcases k1.eq_or_lt with k1 | k1
    · have eB : B = t * b := by linarith
      subst eB
      rcases h0.eq_or_lt with h0 | h0
      · subst h0
        exact ⟨0, 0, 0, a₂, a₃, ⟨.zero rfl rfl, .zero (by simp) (by simp), .eq h2 rfl, .eq h3 rfl⟩, .zero (by simp) rfl, .zero (by simp) (by simp), .eq k2 (by simp), .eq k3 (by simp)⟩
      · have m : 0 < (t - 1) * b := mul_pos (by linarith) h0
        have m' : 0 < (t' - 1) * b := mul_pos (by linarith) h0
        exact ⟨b, t' * b, -b, a₂, a₃, ⟨.eq h0.le rfl, .zero (by simp) (by simp), .eq h2 rfl, .eq h3 rfl⟩, .pos (by positivity) (by positivity), .zero (by ring) (by ring), .pos (by linarith) (by linarith), .pos (by linarith) (by linarith)⟩
    · have m : 0 ≤ (t - 1) * b := mul_nonneg (by linarith) h0
      have m' : 0 ≤ t' * b := mul_nonneg t0'.le h0
      have m2 : 0 ≤ t * b := mul_nonneg t0.le h0
      have B0 : 0 < B := by linarith
      exact ⟨b, B + t' * b, -b, a₂, a₃, ⟨.eq h0 rfl, .zero (by simp) (by simp), .eq h2 rfl, .eq h3 rfl⟩, .pos B0 (by linarith), .pos k1 (by linarith), .pos (by linarith) (by linarith), .pos (by linarith) (by linarith)⟩
  · rcases k1.eq_or_lt with k1 | k1
    · have eB : B = t * -a₁ := by linarith
      rcases k0.eq_or_lt with k0 | k0
      · subst k0
        have : a₁ = 0 := by have := mul_eq_zero.1 eB.symm; rcases this with h | h <;> linarith
        subst this
        exact ⟨b, 0, 0, a₂, a₃, ⟨.eq h0 rfl, .eq h1.le rfl, .eq h2 rfl, .eq h3 rfl⟩, .zero rfl rfl, .zero (by simp) (by simp), .eq k2 rfl, .eq k3 rfl⟩
      · have a0 : 0 < -a₁ := by by_contra h; nlinarith
        have b0 : 0 < b := by linarith
        have c1 : B + t' * (-(B / t')) = 0 := by field_simp; ring
        have q : B / t' < B := div_lt_self k0 ht'
        by_cases bB : B ≤ b
        · exact ⟨b, B, -(B / t'), a₂, a₃, ⟨.eq h0 rfl, .pos h1 (by linarith), .eq h2 rfl, .eq h3 rfl⟩, .eq k0.le rfl, .zero k1.symm c1, .eq k2 rfl, .eq k3 rfl⟩
        · push Not at bB
          have q0 : 0 < B / t' := div_pos k0 t0'
          exact ⟨(B + B / t') / 2, B, -(B / t'), b + a₂ - (B + B / t') / 2, b + a₃ - (B + B / t') / 2, ⟨.pos b0 (by linarith), .pos h1 (by linarith), .eq h2 (by ring), .eq h3 (by ring)⟩, .eq k0.le rfl, .zero k1.symm c1,
            .pos (by linarith) (by linarith), .pos (by linarith) (by linarith)⟩
    · exact ⟨b, B, 1, a₂, a₃, ⟨.eq h0 rfl, .pos h1 (by linarith), .eq h2 rfl, .eq h3 rfl⟩, .eq k0 rfl, .pos k1 (by linarith), .eq k2 rfl, .eq k3 rfl⟩

/-- the value of an affine function at the vertices of `X_t` -/
theorem value_X (t b : ℝ) (a : Fin 4 → ℝ) : (∀ i, b + ∑ k, a k * hullX t (0, i) k = ![b, b + a 0, b + a 1, b + a 2] i) ∧ ∀ i, b + ∑ k, a k * hullX t (1, i) k = ![b + a 3, b + a 3 + t * a 0, b + a 3 + a 1, b + a 3 + a 2] i := by
  constructor <;> intro i <;> fin_cases i <;> simp [hullX, tetra, Fin.sum_univ_four] <;> ring

theorem face_move {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') {Z : Set (Fin 2 × Fin 4)} (h : IsFace (hullX t) Z) : IsFace (hullX t') Z := by
  obtain ⟨b, a, h, rfl⟩ := h
  obtain ⟨v0, v1⟩ := value_X t b a
  have p := fun i => v0 i ▸ h (0, i)
  have q := fun i => v1 i ▸ h (1, i)
  obtain ⟨b', B', c₁, c₂, c₃, ⟨s0, s1, s2, s3⟩, r0, r1, r2, r3⟩ := signs_move ht ht' (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3)
  obtain ⟨w0, w1⟩ := value_X t' b' ![c₁, c₂, c₃, B' - b']
  have s : ∀ v, SameSign (b + ∑ k, a k * hullX t v k) (b' + ∑ k, (![c₁, c₂, c₃, B' - b'] : Fin 4 → ℝ) k * hullX t' v k) := by
    rintro ⟨j, i⟩
    fin_cases j
    · show SameSign (b + ∑ k, a k * hullX t (0, i) k) (b' + ∑ k, _ * hullX t' (0, i) k)
      rw [v0, w0]; fin_cases i; exacts [s0, s1, s2, s3]
    · show SameSign (b + ∑ k, a k * hullX t (1, i) k) (b' + ∑ k, _ * hullX t' (1, i) k)
      have e : b' + (B' - b') = B' := by ring
      rw [v1, w1]; fin_cases i <;> simp only [Matrix.cons_val, e] <;> assumption
  exact ⟨b', _, fun v => (s v).1, Set.ext fun v => (s v).2.symm⟩

/-- **These hulls have one face lattice.** For all `t, t' > 1` the lists `X_t` and `X_t'` have the same faces. -/
theorem hullX_faces {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (Z : Set (Fin 2 × Fin 4)) : IsFace (hullX t) Z ↔ IsFace (hullX t') Z := ⟨face_move ht ht', face_move ht' ht⟩

theorem face_of_values {t : ℝ} {Z : Set (Fin 2 × Fin 4)} (b : ℝ) (a : Fin 4 → ℝ) (h : ∀ v, v ∈ Z → b + ∑ k, a k * hullX t v k = 0) (h' : ∀ v, v ∉ Z → 0 < b + ∑ k, a k * hullX t v k) : IsFace (hullX t) Z := by
  refine ⟨b, a, fun v => ?_, Set.ext fun v => ⟨h v, fun q => by_contra fun n => (h' v n).ne' q⟩⟩
  by_cases q : v ∈ Z
  exacts [(h v q).ge, (h' v q).le]

/-- `X_t` is a `4`-polytope, and the eight points are its vertices. -/
theorem hullX_polytope {t : ℝ} (ht : 1 < t) : IsPolytope (hullX t) := by
  refine ⟨PT4.Face.aff_of_cert fun l => ?_, PT4.Face.ci_of_faces ?_⟩
  · let m : Fin 4 → Fin 2 × Fin 4 → ℝ := ![Pi.single (0, 1) 1 - Pi.single (0, 0) 1, Pi.single (0, 2) 1 - Pi.single (0, 0) 1, Pi.single (0, 3) 1 - Pi.single (0, 0) 1, Pi.single (1, 0) 1 - Pi.single (0, 0) 1]
    refine ⟨m l, ?_, fun k => ?_⟩
    · fin_cases l <;> simp [m]
    · fin_cases l <;> fin_cases k <;> simp [m, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hullX, tetra]
  · intro v
    have t0 : 0 < t := by linarith
    have ti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    have ti' : t⁻¹ * t = 1 := inv_mul_cancel₀ t0.ne'
    let b : Fin 2 × Fin 4 → ℝ := fun v => (![![0, 1, 1, 1], ![1, 1, 2, 2]] : Fin 2 → Fin 4 → ℝ) v.1 v.2
    let a : Fin 2 × Fin 4 → Fin 4 → ℝ := fun v => (![![![1, 1, 1, 1], ![-1, 1, 1, t], ![1, -1, 1, 1], ![1, 1, -1, 1]], ![![1, 1, 1, -1], ![-t⁻¹, 1, 1, 0], ![1, -1, 1, -1], ![1, 1, -1, -1]]] : Fin 2 → Fin 4 → Fin 4 → ℝ) v.1 v.2
    refine face_of_values (b v) (a v) ?_ ?_
    · rintro ⟨j, i⟩ rfl
      fin_cases j <;> fin_cases i <;> simp [b, a, hullX, tetra, Fin.sum_univ_four] <;> linarith
    · rintro ⟨j', i'⟩ n
      obtain ⟨j, i⟩ := v
      fin_cases j <;> fin_cases i <;> fin_cases j' <;> fin_cases i' <;> first | exact absurd rfl n | (simp [b, a, hullX, tetra, Fin.sum_univ_four] <;> linarith)

theorem two_ne : ∀ j : Fin 2, j + 1 ≠ j := by decide
theorem two_cases : ∀ i j : Fin 2, i = j ∨ i = j + 1 := by decide

/-- The two tetrahedra are facets of `X_t`. -/
theorem hullX_facets {t : ℝ} (ht : 1 < t) (j : Fin 2) : IsFacet (hullX t) {v | v.1 = j} := by
  have t0 : t ≠ 0 := by linarith
  refine ⟨?_, fun h => ?_, ?_⟩
  · fin_cases j
    · refine face_of_values 0 ![0, 0, 0, 1] ?_ ?_ <;> rintro ⟨j, i⟩ h <;> fin_cases j <;> fin_cases i <;> first | exact absurd rfl h | (revert h; simp [hullX, tetra, Fin.sum_univ_four])
    · refine face_of_values 1 ![0, 0, 0, -1] ?_ ?_ <;> rintro ⟨j, i⟩ h <;> fin_cases j <;> fin_cases i <;> first | exact absurd rfl h | (revert h; simp [hullX, tetra, Fin.sum_univ_four])
  · have : ((j + 1, 0) : Fin 2 × Fin 4) ∈ {v : Fin 2 × Fin 4 | v.1 = j} := h ▸ Set.mem_univ _
    exact two_ne j this
  · rintro Z' ⟨b, a, h1, rfl⟩ hZ
    obtain ⟨v0, v1⟩ := value_X t b a
    -- the function is constant on each of the two tetrahedra
    have cst : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
      have z := fun i => hZ (show ((j, i) : Fin 2 × Fin 4) ∈ _ from rfl)
      fin_cases j
      · have z' := fun i => (v0 i).symm.trans (z i)
        have z0 : b = 0 := z' 0
        have z1 : b + a 0 = 0 := z' 1
        have z2 : b + a 1 = 0 := z' 2
        have z3 : b + a 2 = 0 := z' 3
        exact ⟨by linarith, by linarith, by linarith⟩
      · have z' := fun i => (v1 i).symm.trans (z i)
        have z0 : b + a 3 = 0 := z' 0
        have z1 : b + a 3 + t * a 0 = 0 := z' 1
        have z2 : b + a 3 + a 1 = 0 := z' 2
        have z3 : b + a 3 + a 2 = 0 := z' 3
        exact ⟨(mul_eq_zero.1 (by linarith : t * a 0 = 0)).resolve_left t0, by linarith, by linarith⟩
    obtain ⟨c0, c1, c2⟩ := cst
    have val : ∀ v : Fin 2 × Fin 4, b + ∑ k, a k * hullX t v k = (![b, b + a 3] : Fin 2 → ℝ) v.1 := by
      rintro ⟨i, i'⟩
      fin_cases i
      · refine (v0 i').trans ?_; fin_cases i' <;> simp [c0, c1, c2]
      · refine (v1 i').trans ?_; fin_cases i' <;> simp [c0, c1, c2]
    have hj : (![b, b + a 3] : Fin 2 → ℝ) j = 0 := (val (j, 0)).symm.trans (hZ (show ((j, 0) : Fin 2 × Fin 4) ∈ _ from rfl))
    by_cases h : (![b, b + a 3] : Fin 2 → ℝ) (j + 1) = 0
    · right
      refine Set.eq_univ_of_forall fun v => (val v).trans ?_
      rcases two_cases v.1 j with q | q <;> rw [q] <;> assumption
    · left
      ext v
      refine ⟨fun q => by_contra fun n => h ?_, fun q => (val v).trans (by rw [show v.1 = j from q]; exact hj)⟩
      have : v.1 = j + 1 := (two_cases v.1 j).resolve_left n
      rw [← this]; exact (val v).symm.trans q

/-- **Each tetrahedron has the same shape for all `t`**: a projective map of `ℝ⁴` takes the tetrahedron for `t` to the tetrahedron for `t'`, vertex by vertex. -/
theorem tetra_shape {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (j : Fin 2) : IsProjIso (fun i => hullX t (j, i)) (fun i => hullX t' (j, i)) (Equiv.refl _) := by
  fin_cases j
  · exact ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp [hullX]⟩⟩
  · have u : t' / t ≠ 0 := div_ne_zero (by linarith) (by linarith)
    let c : Fin 4 → ℝ := ![t' / t, 1, 1, 1]
    have c0 : ∀ k, c k ≠ 0 := fun k => by fin_cases k <;> simp [c]; constructor <;> linarith
    refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfNeZero ℝ ℝ (c k) (c0 k)), fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
    have tn : t ≠ 0 := by linarith
    refine Prod.ext (by simp) (funext fun k => ?_)
    fin_cases i <;> fin_cases k <;> simp [hullX, tetra, c, tn]

/-- **The two together determine `t`**: if one projective map takes the two tetrahedra for `t` to the two tetrahedra for `t'`, vertex by vertex, then `t = t'`. -/
theorem pair_determines {t t' : ℝ} (ht : 1 < t) (h : IsProjIso (hullX t) (hullX t') (Equiv.refl _)) : t = t' := by
  obtain ⟨g, k, h⟩ := h
  have e := fun v => (h v).2
  have t0 : t ≠ 0 := by linarith
  -- the two relations between the vertices
  have r2 : ((1, hullX t (0, 2)) : ℝ × (Fin 4 → ℝ)) - (1, hullX t (0, 0)) = (1, hullX t (1, 2)) - (1, hullX t (1, 0)) := by
    refine Prod.ext (by simp) (funext fun k => ?_); fin_cases k <;> simp [hullX, tetra]
  have r1 : t • (((1, hullX t (0, 1)) : ℝ × (Fin 4 → ℝ)) - (1, hullX t (0, 0))) = (1, hullX t (1, 1)) - (1, hullX t (1, 0)) := by
    refine Prod.ext (by simp) (funext fun k => ?_); fin_cases k <;> simp [hullX, tetra]
  have s2 := congrArg g r2
  have s1 := congrArg g r1
  rw [map_sub, map_sub, e, e, e, e] at s2
  rw [map_smul, map_sub, map_sub, e, e, e, e] at s1
  have a1 := congrArg Prod.fst s2
  have a2 := congrFun (congrArg Prod.snd s2) 1
  have a3 := congrFun (congrArg Prod.snd s2) 3
  have b1 := congrArg Prod.fst s1
  have b2 := congrFun (congrArg Prod.snd s1) 0
  have b3 := congrFun (congrArg Prod.snd s1) 3
  simp [hullX, tetra] at a1 a2 a3 b1 b2 b3
  have p := (h (0, 0)).1
  have q1 : k (0, 1) = k (0, 0) := by
    have : t * (k (0, 1) - k (0, 0)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left t0]
  have q2 : k (1, 1) = k (0, 0) := by linarith
  rw [q1, q2] at b2
  have : k (0, 0) * (t - t') = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left p.ne']

/-- **The example after Theorem D.** For `t > 1` let `X_t` be the convex hull of the tetrahedra `conv(0, e₁, e₂, e₃) × {0}` and `conv(0, t e₁, e₂, e₃) × {1}`. The `X_t` are `4`-polytopes with these eight vertices and with one face
lattice, and the two tetrahedra are facets. Each tetrahedron has the same shape for all `t`, but the two together determine `t`. -/
theorem example_X (t t' : ℝ) (ht : 1 < t) (ht' : 1 < t') : (IsPolytope (hullX t) ∧ ∀ j, IsFacet (hullX t) {v | v.1 = j}) ∧ (∀ Z, IsFace (hullX t) Z ↔ IsFace (hullX t') Z) ∧
    (∀ j, IsProjIso (fun i => hullX t (j, i)) (fun i => hullX t' (j, i)) (Equiv.refl _)) ∧ (IsProjIso (hullX t) (hullX t') (Equiv.refl _) ↔ t = t') :=
  ⟨⟨hullX_polytope ht, hullX_facets ht⟩, hullX_faces ht ht', tetra_shape ht ht', pair_determines ht, fun h => h ▸ ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩⟩

theorem proj_flip {V : Type} {d : ℕ} {u v v' u' : V → Fin d → ℝ} (h : IsProjIso u v (Equiv.refl V)) (h' : IsProjIso v v' (Equiv.refl V)) (h'' : IsProjIso u' v' (Equiv.refl V)) : IsProjIso u u' (Equiv.refl V) := by
  obtain ⟨g, k, h⟩ := h
  obtain ⟨g', k', h'⟩ := h'
  obtain ⟨g'', k'', h''⟩ := h''
  refine ⟨(g.trans g').trans g''.symm, fun i => k i * k' i * (k'' i)⁻¹, fun i => ⟨mul_pos (mul_pos (h i).1 (h' i).1) (inv_pos.2 (h'' i).1), ?_⟩⟩
  have a := (h i).2; have b := (h' i).2; have c := (h'' i).2
  simp only [Equiv.refl_apply] at a b c ⊢
  show g''.symm (g' (g (1, u i))) = _
  rw [LinearEquiv.symm_apply_eq, a, map_smul, b, map_smul, c, smul_smul, smul_smul, inv_mul_cancel_right₀ (h'' i).1.ne']

/-- the numbers `t > 1` -/
def ray : Set (Fin 1 → ℝ) := {y | 1 < y 0}

/-- **The position can carry the parameter alone.** Theorem D for the polytopes `X_t`: there is a `4`-polytope `P` with two marked facets whose shape space is the ray `t > 1`. In every realization with the parameter `t` one linear bijection takes the
two tetrahedra of `X_t` together to the two marked facets, vertex by vertex, so the position of the two marked facets in a realization determines its class. -/
theorem position_carries : ∃ (V : Type) (_ : Fintype V) (P : V → Fin 4 → ℝ) (e : Fin 2 × Fin 4 → V) (Θ : ShapeSpace P ≃ₜ ray), IsPolytope P ∧ Function.Injective e ∧ IsBiregular Θ ∧ (∀ j, IsFacet P (e '' {v | v.1 = j})) ∧
    (∀ w : Realization P, IsProjIso (hullX ((Θ (classOf w)).1 0)) (fun v => w.1 (e v)) (Equiv.refl _)) ∧
    ∀ w w' : Realization P, IsProjIso (fun v => w.1 (e v)) (fun v => w'.1 (e v)) (Equiv.refl _) → classOf w = classOf w' := by
  have basic : IsBasic ray := ⟨∅, {MvPolynomial.X 0 - 1}, by ext y; simp [ray]⟩
  have ne : ray.Nonempty := ⟨fun _ => 2, by simp [ray]⟩
  have cn : ∀ r : ℚ, IsRegularOn ray fun _ => (r : ℝ) := fun r => ⟨MvPolynomial.C r, 1, fun y => by simp⟩
  have x0 : IsRegularOn ray fun _ => (0 : ℝ) := by simpa using cn 0
  have x1 : IsRegularOn ray fun _ => (1 : ℝ) := by simpa using cn 1
  have xt : IsRegularOn ray fun y => y.1 0 := ⟨MvPolynomial.X 0, 1, fun y => by simp⟩
  have reg : ∀ v k, IsRegularOn ray fun y => hullX (y.1 0) v k := by
    rintro ⟨j, i⟩ k
    fin_cases j <;> fin_cases i <;> fin_cases k
    exacts [x0, x0, x0, x0, x1, x0, x0, x0, x0, x1, x0, x0, x0, x0, x1, x0, x0, x0, x0, x1, xt, x0, x0, x1, x0, x1, x0, x1, x0, x0, x1, x1]
  let 𝓕 : Set (Set (Fin 2 × Fin 4)) := Set.range fun j => {v | v.1 = j}
  obtain ⟨V, fV, P, e, Θ, h1, -, h2, h3, h4, h5⟩ := theorem_D 4 le_rfl 1 ray basic ne (Fin 2 × Fin 4) (fun y => hullX (y.1 0)) reg (fun y => hullX_polytope y.2) (fun y y' Z => hullX_faces y.2 y'.2 Z) 𝓕
    (by rintro y _ ⟨j, rfl⟩; exact hullX_facets y.2 j)
    (by rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ n; exact Set.disjoint_left.2 fun v (a : v.1 = j) (b : v.1 = j') => n (by rw [← a, ← b])) 0
  have all : ∀ v : Fin 2 × Fin 4, ∃ G ∈ 𝓕, v ∈ G := fun v => ⟨_, ⟨v.1, rfl⟩, rfl⟩
  let e' : Fin 2 × Fin 4 → V := fun v => e ⟨v, all v⟩
  have pr : ∀ w : Realization P, IsProjIso (hullX ((Θ (classOf w)).1 0)) (fun v => w.1 (e' v)) (Equiv.refl _) := fun w => by
    obtain ⟨T, c, h⟩ := h5 w
    exact ⟨T, fun v => c ⟨v, all v⟩, fun v => h ⟨v, all v⟩⟩
  refine ⟨V, fV, P, e', Θ, h1, fun v v' h => congrArg Subtype.val (h2 h), h3, fun j => ?_, pr, fun w w' h => Θ.injective (Subtype.ext (funext fun i => ?_))⟩
  · have := (h4 _ ⟨j, rfl⟩).1
    convert this using 1
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, all v⟩, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, hv, rfl⟩
  · rw [Subsingleton.elim i 0]
    exact pair_determines (Θ (classOf w)).2 (proj_flip (pr w) h (pr w'))

end MarkedFacets.Remarks

#print axioms MarkedFacets.Remarks.example_X
#print axioms MarkedFacets.Remarks.position_carries
