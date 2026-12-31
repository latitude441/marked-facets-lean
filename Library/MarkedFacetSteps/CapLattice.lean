/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_points. Let l = psi(1), a = psi(x), b = psi(X). The values of psi at the sides number 0, n-2 and n-1 of A are b - (x_0+x_1) a + x_0 x_1 l >= 0, b - (x_(n-2)+x_(n-1)) a + x_(n-2) x_(n-1) l >= 0, b - (x_(n-1)+x_0) a + x_(n-1) x_0 l <= 0. The first minus the third gives a >= x_0 l, the second minus the third gives a <= x_(n-1) l. So l >= 0, and l = 0 gives a = 0 and b = 0. The same holds for B. If l > 0 let q be the point with the coordinates psi(x)/l, psi(X)/l, .., psi(s_i)/l. Then psi = l ev_q on the basis, so psi = l ev_q, all sides are >= 0 at q, so the plane parts of q are in A and in B (a convex polygon is the set where its sides are >= 0), and 0 <= s_i(q) <= 1. If l = 0, psi(s_i) = 0 and psi is 0 on the basis, so psi = 0.

st_polar. Let K be the cone of L. Some form is positive on L, so it is positive on K without 0, and K is pointed; L spans, so K has interior points. Let a be in L and a = u + w with u, w in K. Each vertex form psi with psi(a) = 0 is >= 0 at u and w, so it is 0 at u. So u = s a, and s >= 0 by the positive form. So a spans an extreme ray. Conversely let y = sum c_b b span an extreme ray; some c_a a is not 0, and it is a term of y with the rest in K, so c_a a = s y with s > 0. Facets: a face K with psi = 0 is spanned by the zeros of psi in L, so it has rank d exactly if psi is a vertex form (psi = 0 would give rank d + 1).

st_rank. An element of F has at the cell (x,z) the value c + b x + a x^2 + b' z + a' z^2. If it is 0 at the four cells, then subtracting the values at (x1,z1) and (x2,z1) gives b = -a (x1 + x2), in the same way b' = -a' (z1 + z2), and then c = a x1 x2 + a' z1 z2. So the value is a (x-x1)(x-x2) + a' (z-z1)(z-z2). The fifth cell gives a P + a' R = 0 with P = (x3-x1)(x3-x2), R = (z3-z1)(z3-z2), not both 0. For the cap A P + A' R = 0 with A, A' > 0; so P and R are both not 0, a' = -a P/R, A' = -A P/R, and the element is a/A times phi.

st_lattice. A point p of A x B is on the segment of two neighbours, or it has two independent free directions in A x B (`edge_or_wide`). No point has two negative caps phi_i, phi_j (`no_two`): among the points of A x B with the same value of phi_i take those with the least value of phi_j, and of these an extreme point q. With two free directions there is a direction with phi_i constant; then phi_j is constant on it, so q is not extreme. So q is on the segment of two neighbours; each of the two caps is negative at one of the two cells, against (S0) or (S1). Let p be a vertex of Q. If p has two free directions, then either the caps that are 0 at p have a common zero direction, and p is not extreme, or two of them decrease along one direction, against `no_two`. So p is on a segment of two neighbours: it is a cell, or some cap that is 0 at p is not constant on the segment, so it is negative at one end and positive at the other. Conversely a cell is an extreme point of A x B (X - 2yx + y^2 >= 0 on A with equality only at pt(y)), and the zero of a cap on such an edge is in Q by `no_two` and is extreme, because the edge is a face and the cap is not constant on it. At the zero another cap phi_j is not 0: it is positive at c by (S0), so it would be negative at c', against (S1).

st_lattice_same. The two sets of vertices are in bijection with the same set of names, and the functions that are 0 are read from the name and the table.

Definitions. `Pla`: The points (x, X) of one plane. `E4`: The points (x, X, z, Z). `Pt`: The points (x, X, z, Z; s), s in R^r, of R^d, d = r + 4. `pt`: The point (x, x^2) of the parabola. `nxt`: The next number in the cyclic order of 0, .., n-1. `affP`: The affine function c0 + c1 x + c2 X on the plane. `side`: THE SIDE number t of the polygon with the vertices pt (x 0), .., pt (x (n-1)): 0 at the numbers t, t+1 (cyclic), positive at all others; for t < n - 1 it is X - (x_t + x_{t+1}) x + x_t x_{t+1}, for t = n - 1 it is -(X - (x_t + x_0) x + x_t x_0). `poly`: The polygon A (or B) with the vertices pt (x t). `Cell`: a cell: a column number and a row number. `cel`: The point of a cell. `Nb`: neighbours: the same column and consecutive rows, or the same row and consecutive columns (cyclic order). `colSide`: The sides of A as elements of the space 𝓕 of the affine functions of (x, X, z, Z). `rowSide`: The sides of B. `IsCap`: a CAP in 𝓕: positive coefficients at X and Z. `sco`: The coordinate s_i on R^d. `lift`: An element of 𝓕 as an element of 𝓕_r. `cfn`: The coordinate functions of the two planes on R^d. `coneOf`: The cone of a finite list of vectors: all combinations with coefficients >= 0. `IsVertexForm`: a VERTEX FORM of L: not 0, non-negative on L, and its zeros in L have rank d. `IsExtremeRay`: y spans an extreme ray of the set K: y is not 0, and in each sum y = u + w with u, w in K both terms are multiples of y. `IsFacet`: a FACET of a cone K: a face {y in K : psi(y) = 0}, psi >= 0 on K, whose vectors have rank d. `S0`: (S0) at a cell in the hole of one cap all other caps are positive. `S1`: (S1) cells in the holes of two different caps are never neighbours. `Qp`: The polytope Q: the points p of A x B with phi(p) >= 0 for all caps phi. `sgn`: The signs of the caps at the cells. `VN`: NAMES of vertices: a cell, or a cap with a pair of cells. `VN.In`: The names that occur, read from the table s of signs: (a) the cells at which no cap is negative; (b) a cap and a pair of neighbours at which it is negative and positive. `VN.Zc`: The caps that are 0 at the vertex with this name, read from the signs. `VN.Zv`: The sides of A that are 0 at the vertex with this name. `VN.Zu`: The sides of B that are 0 at the vertex with this name. `VN.pnt`: The point with this name: the cell, or the zero of the cap on the segment between the two cells. `Wide`: Two free directions at p in P.

=== STATEMENTS
* side_sign : The signs of a side at the columns
* side_nonneg : The sides are non-negative on the polygon
* hrep : The polygon is the set where all sides are non-negative
* aff_basis : Every affine function on R^d in the basis 1, x, X, z, Z, s_i
* span_zeros : The zeros of a non-negative form on the cone are spanned by its zeros in L
* F_apply : The values of an element of 𝓕
* F_cell : The value of an element of 𝓕 at the cell (x, z), a polynomial of degree at most 2 in x plus one in z
* on_side : a point of the polygon on the line of a side is on that side
* inner_free : The open condition: at a point where all sides are positive each direction is free
* tri : a point of the polygon: a vertex, or inside of a side, or inside
* edge_or_wide : a point of A x B is on the segment of two neighbouring cells, or it has two free directions
* ker_dir : In a plane of directions each linear form has a zero direction
* no_two : No two caps are negative at one point of a x B
* par : The parabola: on the polygon X >= x^2, and X - 2 y x + y^2 is 0 only at pt y
* corner : a corner of the polygon is an extreme point
* side_face : a side of the polygon is a face
* edge_face : The segment of two neighbours is a face of A x B
* par01 : The parameter of the zero
* cut_mem : The point of a cut name is in Q and only its own cap is 0 there
* small : Small steps keep the positive caps positive
* not_wide : a vertex of Q is not a point with two free directions
-/

/-! # Marked facet steps: cap lattice

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Set

namespace PL.M1

/-! ## 1. Functions, cells, caps (Section A.2, "Functions, cells and caps") -/
/-- the points (x, X) of one plane -/
abbrev Pla := ℝ × ℝ

/-- the points (x, X, z, Z) -/
abbrev E4 := Pla × Pla

/-- the points (x, X, z, Z; s), s in R^r, of R^d, d = r + 4 -/
abbrev Pt (r : ℕ) := E4 × (Fin r → ℝ)

/-- the point (x, x^2) of the parabola -/
def pt (x : ℝ) : Pla := (x, x ^ 2)

/-- the next number in the cyclic order of 0, .., n-1 -/
def nxt {n : ℕ} (t : Fin n) : Fin n := ⟨if t.1 + 1 < n then t.1 + 1 else 0, by have := t.2; split_ifs <;> omega⟩

/-- the affine function c0 + c1 x + c2 X on the plane -/
def affP (c0 c1 c2 : ℝ) : Pla →ᵃ[ℝ] ℝ where
  toFun p := c0 + c1 * p.1 + c2 * p.2
  linear := c1 • LinearMap.fst ℝ ℝ ℝ + c2 • LinearMap.snd ℝ ℝ ℝ
  map_vadd' p v := by simp; ring

/-- THE SIDE number t of the polygon with the vertices pt (x 0), .., pt (x (n-1)): 0 at the numbers t, t+1 (cyclic), positive at all others;
for t < n - 1 it is X - (x_t + x_{t+1}) x + x_t x_{t+1}, for t = n - 1 it is -(X - (x_t + x_0) x + x_t x_0) -/
def side {n : ℕ} (x : Fin n → ℝ) (t : Fin n) : Pla →ᵃ[ℝ] ℝ :=
  (if t.1 + 1 < n then (1 : ℝ) else -1) • affP (x t * x (nxt t)) (-(x t + x (nxt t))) 1

/-- the polygon A (or B) with the vertices pt (x t) -/
def poly {n : ℕ} (x : Fin n → ℝ) : Set Pla := convexHull ℝ (range fun t => pt (x t))

/-- a cell: a column number and a row number -/
abbrev Cell (n m : ℕ) := Fin n × Fin m

/-- the point of a cell -/
def cel {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (σ : Cell n m) : E4 := (pt (x σ.1), pt (z σ.2))

/-- neighbours: the same column and consecutive rows, or the same row and consecutive columns (cyclic order) -/
def Nb {n m : ℕ} (σ σ' : Cell n m) : Prop :=
  (σ.1 = σ'.1 ∧ (σ'.2 = nxt σ.2 ∨ σ.2 = nxt σ'.2)) ∨ (σ.2 = σ'.2 ∧ (σ'.1 = nxt σ.1 ∨ σ.1 = nxt σ'.1))

/-- the sides of A as elements of the space 𝓕 of the affine functions of (x, X, z, Z) -/
def colSide {n : ℕ} (x : Fin n → ℝ) (t : Fin n) : E4 →ᵃ[ℝ] ℝ := (side x t).comp (AffineMap.fst (k := ℝ) (P1 := Pla) (P2 := Pla))

/-- the sides of B -/
def rowSide {m : ℕ} (z : Fin m → ℝ) (c : Fin m) : E4 →ᵃ[ℝ] ℝ := (side z c).comp (AffineMap.snd (k := ℝ) (P1 := Pla) (P2 := Pla))

/-- a CAP in 𝓕: positive coefficients at X and Z -/
def IsCap (φ : E4 →ᵃ[ℝ] ℝ) : Prop := 0 < φ.linear ((0, 1), (0, 0)) ∧ 0 < φ.linear ((0, 0), (0, 1))

theorem smA {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) (f : V →ᵃ[ℝ] ℝ) (p : V) : (c • f) p = c * f p := rfl

theorem adA {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : V →ᵃ[ℝ] ℝ) (p : V) : (f + g) p = f p + g p := rfl

theorem affP_apply (c0 c1 c2 : ℝ) (p : Pla) : affP c0 c1 c2 p = c0 + c1 * p.1 + c2 * p.2 := rfl

variable {n m : ℕ}

theorem side_apply (x : Fin n → ℝ) (t : Fin n) (p : Pla) :
    side x t p = (if t.1 + 1 < n then (1 : ℝ) else -1) * (p.2 - (x t + x (nxt t)) * p.1 + x t * x (nxt t)) := by
  simp only [side, smA, affP_apply]; ring

theorem side_pt (x : Fin n → ℝ) (t : Fin n) (y : ℝ) : side x t (pt y) = (if t.1 + 1 < n then (1 : ℝ) else -1) * ((y - x t) * (y - x (nxt t))) := by
  rw [side_apply]; unfold pt; ring

theorem colSide_apply (x : Fin n → ℝ) (t : Fin n) (p : E4) : colSide x t p = side x t p.1 := rfl

theorem rowSide_apply (z : Fin m → ℝ) (c : Fin m) (p : E4) : rowSide z c p = side z c p.2 := rfl

/-- the signs of a side at the columns -/
theorem side_sign {x : Fin n → ℝ} (hx : StrictMono x) (t s : Fin n) : 0 ≤ side x t (pt (x s)) ∧ (side x t (pt (x s)) = 0 ↔ s = t ∨ s = nxt t) := by
  rw [side_pt]
  have lt : ∀ a b : Fin n, a.1 < b.1 → x a < x b := fun a b h => hx h
  by_cases h : t.1 + 1 < n
  · rw [ite_eq_left h, one_mul]
    have e : (nxt t).1 = t.1 + 1 := by simp [nxt, h]
    rcases Nat.lt_trichotomy s.1 t.1 with k | k | k
    · have a := lt s t k; have b := lt s (nxt t) (by omega)
      have := mul_pos_of_neg_of_neg (sub_neg.2 a) (sub_neg.2 b)
      refine ⟨this.le, iff_of_false this.ne' ?_⟩
      rintro (q | q) <;> · have := congrArg Fin.val q; omega
    · have : s = t := Fin.ext k
      subst this; simp
    · by_cases k' : s.1 = t.1 + 1
      · have : s = nxt t := Fin.ext (by omega)
        rw [← this]; simp
      · have a := lt t s k; have b := lt (nxt t) s (by omega)
        have := mul_pos (sub_pos.2 a) (sub_pos.2 b)
        refine ⟨this.le, iff_of_false this.ne' ?_⟩
        rintro (q | q) <;> · have := congrArg Fin.val q; omega
  · rw [ite_eq_right h]
    have e : (nxt t).1 = 0 := by simp [nxt, h]
    have ht := t.2; have hs := s.2
    by_cases k : s.1 = t.1
    · have : s = t := Fin.ext k
      subst this; simp
    · by_cases k' : s.1 = 0
      · have : s = nxt t := Fin.ext (by omega)
        rw [← this]; simp
      · have a := lt s t (by omega); have b := lt (nxt t) s (by omega)
        have := mul_neg_of_neg_of_pos (sub_neg.2 a) (sub_pos.2 b)
        refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
        rintro (q | q) <;> · have := congrArg Fin.val q; omega

theorem pt_mem (x : Fin n → ℝ) (t : Fin n) : pt (x t) ∈ poly x := subset_convexHull _ _ ⟨t, rfl⟩

/-- the sides are non-negative on the polygon -/
theorem side_nonneg {x : Fin n → ℝ} (hx : StrictMono x) (t : Fin n) {p : Pla} (hp : p ∈ poly x) : 0 ≤ side x t p := by
  have : poly x ⊆ {p | 0 ≤ side x t p} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨s, rfl⟩; exact (side_sign hx t s).1
    · exact (convex_Ici (0 : ℝ)).affine_preimage (side x t)
  exact this hp

/-- the polygon is the set where all sides are non-negative -/
theorem hrep (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) {p : Pla} (h : ∀ t, 0 ≤ side x t p) : p ∈ poly x := by
  obtain ⟨u, U⟩ := p
  have cv : Convex ℝ (poly x) := convex_convexHull _ _
  let o : Fin n := ⟨0, by omega⟩
  let o1 : Fin n := ⟨1, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  let l1 : Fin n := ⟨n - 2, by omega⟩
  have low : ∀ (t : ℕ) (ht : t + 1 < n), 0 ≤ U - (x ⟨t, by omega⟩ + x ⟨t + 1, ht⟩) * u + x ⟨t, by omega⟩ * x ⟨t + 1, ht⟩ := by
    intro t ht
    have := h ⟨t, by omega⟩
    rw [side_apply] at this
    simp only [ht, ite_true, one_mul, nxt] at this
    exact this
  have hL : U - (x l + x o) * u + x l * x o ≤ 0 := by
    have := h l
    rw [side_apply] at this
    have c : ¬ l.1 + 1 < n := by simp only [l]; omega
    simp only [c, ite_false, nxt] at this
    linarith
  have ol : x o < x l := hx (by simp only [o, l, Fin.mk_lt_mk]; omega)
  have o1l : x o1 < x l := hx (by simp only [o1, l, Fin.mk_lt_mk]; omega)
  have ol1 : x o < x l1 := hx (by simp only [o, l1, Fin.mk_lt_mk]; omega)
  have h0 := low 0 (by omega)
  have h1 := low (n - 2) (by omega)
  have e1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = l := Fin.ext (by simp only [l]; omega)
  rw [e1] at h1
  have b0 : x o ≤ u := by
    by_contra k
    have h0' : 0 ≤ U - (x o + x o1) * u + x o * x o1 := h0
    nlinarith [mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 o1l)]
  have b1 : u ≤ x l := by
    by_contra k
    have h1' : 0 ≤ U - (x l1 + x l) * u + x l1 * x l := h1
    nlinarith [mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 ol1)]
  -- the pair of columns around u
  obtain ⟨t, ht, c1, c2⟩ : ∃ (t : ℕ) (ht : t + 1 < n), x ⟨t, by omega⟩ ≤ u ∧ u ≤ x ⟨t + 1, ht⟩ := by
    by_contra k
    push Not at k
    have : ∀ (t : ℕ) (ht : t < n), x ⟨t, ht⟩ ≤ u := by
      intro t
      induction t with
      | zero => intro _; exact b0
      | succ t ih => intro ht; exact (k t ht (ih (by omega))).le
    have a := k (n - 2) (by omega) (this _ _)
    rw [e1] at a
    linarith
  have seg : ∀ a b : Fin n, x a < x b → x a ≤ u → u ≤ x b → ((u, (x a + x b) * u - x a * x b) : Pla) ∈ poly x := by
    intro a b ab ha hb
    refine cv.segment_subset (pt_mem x a) (pt_mem x b) ⟨(x b - u) / (x b - x a), (u - x a) / (x b - x a), div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
    · have : x b - x a ≠ 0 := by linarith
      ext <;> simp only [pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  have p1 := seg _ _ (hx (show (⟨t, by omega⟩ : Fin n) < ⟨t + 1, ht⟩ by simp)) c1 c2
  have p2 := seg o l ol b0 b1
  have q1 := low t ht
  obtain ⟨V1, hV1⟩ : ∃ V, V = (x ⟨t, by omega⟩ + x ⟨t + 1, ht⟩) * u - x ⟨t, by omega⟩ * x ⟨t + 1, ht⟩ := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V, V = (x o + x l) * u - x o * x l := ⟨_, rfl⟩
  rw [← hV1] at p1
  rw [← hV2] at p2
  have g1 : V1 ≤ U := by linarith
  have g2 : U ≤ V2 := by linarith
  by_cases e : V2 = V1
  · have : U = V1 := by linarith
    rw [this]; exact p1
  · have g3 : V1 < V2 := lt_of_le_of_ne (by linarith) (Ne.symm e)
    refine cv.segment_subset p1 p2 ⟨(V2 - U) / (V2 - V1), (U - V1) / (V2 - V1), div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
    · have : V2 - V1 ≠ 0 := by linarith
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

/-! ## 2. Step st:points -/
/-- the coordinate s_i on R^d -/
def sco {r : ℕ} (i : Fin r) : Pt r →ᵃ[ℝ] ℝ := ((LinearMap.proj i).comp (LinearMap.snd ℝ E4 (Fin r → ℝ))).toAffineMap

/-- an element of 𝓕 as an element of 𝓕_r -/
def lift (r : ℕ) (φ : E4 →ᵃ[ℝ] ℝ) : Pt r →ᵃ[ℝ] ℝ := φ.comp (AffineMap.fst (k := ℝ) (P1 := E4) (P2 := Fin r → ℝ))

section points

variable {r : ℕ}

/-- the coordinate functions of the two planes on R^d -/
def cfn (r : ℕ) (k : Fin 4) : Pt r →ᵃ[ℝ] ℝ :=
  lift r ((![(LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Pla Pla), (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ Pla Pla),
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ Pla Pla), (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ Pla Pla)] k : E4 →ₗ[ℝ] ℝ).toAffineMap)

theorem cfn_apply (q : Pt r) : cfn r 0 q = q.1.1.1 ∧ cfn r 1 q = q.1.1.2 ∧ cfn r 2 q = q.1.2.1 ∧ cfn r 3 q = q.1.2.2 := ⟨rfl, rfl, rfl, rfl⟩

/-- every affine function on R^d in the basis 1, x, X, z, Z, s_i -/
theorem aff_basis (w : Pt r →ᵃ[ℝ] ℝ) : w = w 0 • AffineMap.const ℝ (Pt r) (1 : ℝ) + w.linear (((1, 0), (0, 0)), 0) • cfn r 0 + w.linear (((0, 1), (0, 0)), 0) • cfn r 1 +
    w.linear (((0, 0), (1, 0)), 0) • cfn r 2 + w.linear (((0, 0), (0, 1)), 0) • cfn r 3 + ∑ i, w.linear (0, Pi.single i 1) • sco i := by
  ext q
  have d := w.map_vadd 0 q
  simp only [vadd_eq_add, add_zero] at d
  rw [d]
  have dq : q = q.1.1.1 • (((1, 0), (0, 0)), 0) + q.1.1.2 • (((0, 1), (0, 0)), 0) + q.1.2.1 • (((0, 0), (1, 0)), 0) + q.1.2.2 • (((0, 0), (0, 1)), 0) +
      ∑ i, q.2 i • ((0 : E4), (Pi.single i 1 : Fin r → ℝ)) := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have sm : ∀ i, sco i q = q.2 i := fun i => rfl
  have cf := cfn_apply q
  simp only [adA, smA, AffineMap.const_apply, mul_one, cf.1, cf.2.1, cf.2.2.1, cf.2.2.2]
  have ss : (∑ i, w.linear (0, Pi.single i 1) • sco i : Pt r →ᵃ[ℝ] ℝ) q = ∑ i, w.linear (0, Pi.single i 1) * q.2 i := by
    have : ∀ T : Finset (Fin r), (∑ i ∈ T, w.linear (0, Pi.single i 1) • sco i : Pt r →ᵃ[ℝ] ℝ) q = ∑ i ∈ T, w.linear (0, Pi.single i 1) * q.2 i := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adA, ih, smA, sm]
    exact this _
  rw [ss]
  conv_lhs => rw [dq]
  simp only [map_add, map_smul, map_sum, smul_eq_mul]
  have : ∀ i, q.2 i * w.linear (0, Pi.single i 1) = w.linear (0, Pi.single i 1) * q.2 i := fun i => mul_comm _ _
  simp only [this]; ring

/-- SOURCE:  "A form psi, not 0, on F_r that is non-negative at all sides and at all s_i and
1 - s_i is lambda ev_q with lambda > 0 and q in A x B x [0,1]^r."
HAND PROOF.  Let l = psi(1), a = psi(x), b = psi(X).  The values of psi at the sides number 0, n-2 and n-1 of A are
b - (x_0+x_1) a + x_0 x_1 l >= 0, b - (x_(n-2)+x_(n-1)) a + x_(n-2) x_(n-1) l >= 0, b - (x_(n-1)+x_0) a + x_(n-1) x_0 l <= 0.  The first minus the third
gives a >= x_0 l, the second minus the third gives a <= x_(n-1) l.  So l >= 0, and l = 0 gives a = 0 and b = 0.  The same holds for B.  If l > 0 let q be the point with the
coordinates psi(x)/l, psi(X)/l, .., psi(s_i)/l.  Then psi = l ev_q on the basis, so psi = l ev_q, all sides are >= 0 at q, so the plane parts of q are in A
and in B (a convex polygon is the set where its sides are >= 0), and 0 <= s_i(q) <= 1.  If l = 0, psi(s_i) = 0 and psi is 0 on the basis, so psi = 0.
FIDELITY.  R^d = `Pt r`, d = r + 4; 𝓕_r = all affine functions on it (`Pt r →ᵃ[ℝ] ℝ`); a form is a linear map 𝓕_r -> R; `lift r` reads a function of
(x,X,z,Z) on R^d; the columns x_0 < .. < x_(n-1) and the rows z_0 < .. < z_(m-1) are any numbers, n, m >= 3 (else there is no polygon); A = `poly x`,
B = `poly z` are the convex hulls of the points (x_t, x_t^2), (z_c, z_c^2).  No difference to the paper. -/
theorem st_points (hn : 3 ≤ n) (hm : 3 ≤ m) {x : Fin n → ℝ} {z : Fin m → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (ψ : (Pt r →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ) (h0 : ψ ≠ 0) (hA : ∀ t, 0 ≤ ψ (lift r (colSide x t))) (hB : ∀ c, 0 ≤ ψ (lift r (rowSide z c)))
    (hs : ∀ i, 0 ≤ ψ (sco i)) (hs' : ∀ i, 0 ≤ ψ (AffineMap.const ℝ (Pt r) (1 : ℝ) - sco i)) :
    ∃ l : ℝ, 0 < l ∧ ∃ q : Pt r, q.1.1 ∈ poly x ∧ q.1.2 ∈ poly z ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧ ∀ w, ψ w = l * w q := by
  let one : Pt r →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Pt r) (1 : ℝ)
  -- the values at the sides
  have sg : ∀ {k : ℕ} (y : Fin k → ℝ) (t : Fin k) (p : Pla), side y t p = (if t.1 + 1 < k then (1 : ℝ) else -1) * (p.2 - (y t + y (nxt t)) * p.1 + y t * y (nxt t)) := fun y t p => side_apply y t p
  have vA : ∀ t, ψ (lift r (colSide x t)) = (if t.1 + 1 < n then (1 : ℝ) else -1) * (ψ (cfn r 1) - (x t + x (nxt t)) * ψ (cfn r 0) + x t * x (nxt t) * ψ one) := by
    intro t
    have : lift r (colSide x t) = (if t.1 + 1 < n then (1 : ℝ) else -1) • (cfn r 1 - (x t + x (nxt t)) • cfn r 0 + (x t * x (nxt t)) • one) := by
      ext q
      show side x t q.1.1 = _
      rw [sg]
      show _ = (if t.1 + 1 < n then (1 : ℝ) else -1) * (q.1.1.2 - (x t + x (nxt t)) * q.1.1.1 + (x t * x (nxt t)) * 1)
      ring
    rw [this]; simp only [map_smul, map_add, map_sub, smul_eq_mul]
  have vB : ∀ t, ψ (lift r (rowSide z t)) = (if t.1 + 1 < m then (1 : ℝ) else -1) * (ψ (cfn r 3) - (z t + z (nxt t)) * ψ (cfn r 2) + z t * z (nxt t) * ψ one) := by
    intro t
    have : lift r (rowSide z t) = (if t.1 + 1 < m then (1 : ℝ) else -1) • (cfn r 3 - (z t + z (nxt t)) • cfn r 2 + (z t * z (nxt t)) • one) := by
      ext q
      show side z t q.1.2 = _
      rw [sg]
      show _ = (if t.1 + 1 < m then (1 : ℝ) else -1) * (q.1.2.2 - (z t + z (nxt t)) * q.1.2.1 + (z t * z (nxt t)) * 1)
      ring
    rw [this]; simp only [map_smul, map_add, map_sub, smul_eq_mul]
  -- three sides of a polygon
  have three : ∀ {k : ℕ} (hk : 3 ≤ k) {y : Fin k → ℝ} (_ : StrictMono y) (a b l : ℝ), (∀ t : Fin k, 0 ≤ (if t.1 + 1 < k then (1 : ℝ) else -1) * (b - (y t + y (nxt t)) * a + y t * y (nxt t) * l)) →
      0 ≤ l ∧ (l = 0 → a = 0 ∧ b = 0) := by
    intro k hk y hy a b l h
    let o : Fin k := ⟨0, by omega⟩
    let o1 : Fin k := ⟨1, by omega⟩
    let e : Fin k := ⟨k - 1, by omega⟩
    let e1 : Fin k := ⟨k - 2, by omega⟩
    have h0 : 0 ≤ b - (y o + y o1) * a + y o * y o1 * l := by
      have := h o
      have c : o.1 + 1 < k := by simp only [o]; omega
      have c' : nxt o = o1 := Fin.ext (by simp only [nxt, o, o1]; rw [ite_eq_left (by omega)])
      rwa [ite_eq_left c, one_mul, c'] at this
    have h1 : 0 ≤ b - (y e1 + y e) * a + y e1 * y e * l := by
      have := h e1
      have c : e1.1 + 1 < k := by simp only [e1]; omega
      have c' : nxt e1 = e := Fin.ext (by simp only [nxt, e1, e]; rw [ite_eq_left (by omega)]; omega)
      rwa [ite_eq_left c, one_mul, c'] at this
    have h2 : b - (y e + y o) * a + y e * y o * l ≤ 0 := by
      have := h e
      have c : ¬ e.1 + 1 < k := by simp only [e]; omega
      have c' : nxt e = o := Fin.ext (by simp only [nxt, e, o]; rw [ite_eq_right (by omega)])
      rw [ite_eq_right c, c'] at this; linarith
    have g1 : y o < y e := hy (by simp only [o, e, Fin.mk_lt_mk]; omega)
    have g2 : y o1 < y e := hy (by simp only [o1, e, Fin.mk_lt_mk]; omega)
    have g3 : y o < y e1 := hy (by simp only [o, e1, Fin.mk_lt_mk]; omega)
    -- a >= x_0 l and a <= x_e l
    have q1 : 0 ≤ (y e - y o1) * (a - y o * l) := by linarith
    have q2 : 0 ≤ (y e1 - y o) * (y e * l - a) := by linarith
    have r1 := (mul_nonneg_iff_of_pos_left (sub_pos.2 g2)).1 q1
    have r2 := (mul_nonneg_iff_of_pos_left (sub_pos.2 g3)).1 q2
    have q3 : 0 ≤ (y e - y o) * l := by linarith
    refine ⟨(mul_nonneg_iff_of_pos_left (sub_pos.2 g1)).1 q3, fun hl => ?_⟩
    subst hl
    have : a = 0 := by linarith
    subst this
    exact ⟨rfl, by linarith⟩
  obtain ⟨l0, la⟩ := three hn hx _ _ _ (fun t => by rw [← vA]; exact hA t)
  obtain ⟨-, lb⟩ := three hm hz _ _ _ (fun t => by rw [← vB]; exact hB t)
  have s1 : ∀ i, 0 ≤ ψ (sco i) ∧ ψ (sco i) ≤ ψ one := fun i => ⟨hs i, by have := hs' i; rw [map_sub] at this; linarith⟩
  have ex : ∀ w : Pt r →ᵃ[ℝ] ℝ, ψ w = w 0 * ψ one + w.linear (((1, 0), (0, 0)), 0) * ψ (cfn r 0) + w.linear (((0, 1), (0, 0)), 0) * ψ (cfn r 1) +
      w.linear (((0, 0), (1, 0)), 0) * ψ (cfn r 2) + w.linear (((0, 0), (0, 1)), 0) * ψ (cfn r 3) + ∑ i, w.linear (0, Pi.single i 1) * ψ (sco i) := by
    intro w
    conv_lhs => rw [aff_basis w]
    simp only [map_add, map_smul, map_sum, smul_eq_mul]; rfl
  have lpos : 0 < ψ one := by
    refine lt_of_le_of_ne l0 fun e => h0 ?_
    obtain ⟨a1, a2⟩ := la e.symm
    obtain ⟨b1, b2⟩ := lb e.symm
    ext w
    rw [ex w, ← e, a1, a2, b1, b2]
    have : ∀ i, ψ (sco i) = 0 := fun i => le_antisymm (by rw [e]; exact (s1 i).2) (s1 i).1
    simp [this]
  generalize hl : ψ one = l at *
  refine ⟨l, lpos, (((ψ (cfn r 0) / l, ψ (cfn r 1) / l), (ψ (cfn r 2) / l, ψ (cfn r 3) / l)), fun i => ψ (sco i) / l), ?_, ?_, ?_, ?_⟩
  · refine hrep hn hx fun t => ?_
    have := hA t
    rw [vA] at this
    rw [sg]
    have e : (if t.1 + 1 < n then (1 : ℝ) else -1) * (ψ (cfn r 1) / l - (x t + x (nxt t)) * (ψ (cfn r 0) / l) + x t * x (nxt t)) =
        ((if t.1 + 1 < n then (1 : ℝ) else -1) * (ψ (cfn r 1) - (x t + x (nxt t)) * ψ (cfn r 0) + x t * x (nxt t) * l)) / l := by field_simp
    show 0 ≤ (if t.1 + 1 < n then (1 : ℝ) else -1) * (ψ (cfn r 1) / l - (x t + x (nxt t)) * (ψ (cfn r 0) / l) + x t * x (nxt t))
    rw [e]; exact div_nonneg this l0
  · refine hrep hm hz fun t => ?_
    have := hB t
    rw [vB] at this
    rw [sg]
    have e : (if t.1 + 1 < m then (1 : ℝ) else -1) * (ψ (cfn r 3) / l - (z t + z (nxt t)) * (ψ (cfn r 2) / l) + z t * z (nxt t)) =
        ((if t.1 + 1 < m then (1 : ℝ) else -1) * (ψ (cfn r 3) - (z t + z (nxt t)) * ψ (cfn r 2) + z t * z (nxt t) * l)) / l := by field_simp
    show 0 ≤ (if t.1 + 1 < m then (1 : ℝ) else -1) * (ψ (cfn r 3) / l - (z t + z (nxt t)) * (ψ (cfn r 2) / l) + z t * z (nxt t))
    rw [e]; exact div_nonneg this l0
  · exact fun i => ⟨div_nonneg (s1 i).1 l0, (div_le_one lpos).2 (s1 i).2⟩
  · intro w
    rw [ex w]
    generalize hq : (((ψ (cfn r 0) / l, ψ (cfn r 1) / l), (ψ (cfn r 2) / l, ψ (cfn r 3) / l)), fun i => ψ (sco i) / l) = q
    have e := congrArg (fun f : Pt r →ᵃ[ℝ] ℝ => f q) (aff_basis w)
    have ss : ∀ T : Finset (Fin r), (∑ i ∈ T, w.linear (0, Pi.single i 1) • sco i : Pt r →ᵃ[ℝ] ℝ) q = ∑ i ∈ T, w.linear (0, Pi.single i 1) * q.2 i := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adA, ih, smA]; rfl
    have cf := cfn_apply q
    simp only [adA, smA, ss, AffineMap.const_apply, mul_one, cf.1, cf.2.1, cf.2.2.1, cf.2.2.2] at e
    rw [e, ← hq]
    simp only [mul_add, Finset.mul_sum]
    have k : ∀ a b : ℝ, l * (a * (b / l)) = a * b := fun a b => by field_simp
    simp only [k]; rw [mul_comm l]

end points

section polar

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the cone of a finite list of vectors: all combinations with coefficients >= 0 -/
def coneOf (L : Finset E) : Set E := {y | ∃ c : E → ℝ, (∀ a ∈ L, 0 ≤ c a) ∧ y = ∑ a ∈ L, c a • a}

/-- a VERTEX FORM of L: not 0, non-negative on L, and its zeros in L have rank d -/
def IsVertexForm (d : ℕ) (L : Finset E) (ψ : Dual ℝ E) : Prop :=
  ψ ≠ 0 ∧ (∀ a ∈ L, 0 ≤ ψ a) ∧ finrank ℝ (Submodule.span ℝ {a | a ∈ L ∧ ψ a = 0}) = d

/-- y spans an extreme ray of the set K: y is not 0, and in each sum y = u + w with u, w in K both terms are multiples of y -/
def IsExtremeRay (K : Set E) (y : E) : Prop := y ∈ K ∧ y ≠ 0 ∧ ∀ u ∈ K, ∀ w ∈ K, u + w = y → ∃ s : ℝ, 0 ≤ s ∧ u = s • y

/-- a FACET of a cone K: a face {y in K : psi(y) = 0}, psi >= 0 on K, whose vectors have rank d -/
def IsFacet (d : ℕ) (K F : Set E) : Prop := ∃ ψ : Dual ℝ E, (∀ y ∈ K, 0 ≤ ψ y) ∧ F = {y | y ∈ K ∧ ψ y = 0} ∧ finrank ℝ (Submodule.span ℝ F) = d

theorem mem_coneOf {L : Finset E} {a : E} (h : a ∈ L) : a ∈ coneOf L := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, h]

theorem cone_nonneg {L : Finset E} {ψ : Dual ℝ E} (h : ∀ a ∈ L, 0 ≤ ψ a) {y : E} (hy : y ∈ coneOf L) : 0 ≤ ψ y := by
  obtain ⟨c, hc, rfl⟩ := hy
  rw [map_sum]; exact Finset.sum_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hc a ha) (h a ha)

/-- the zeros of a non-negative form on the cone are spanned by its zeros in L -/
theorem span_zeros {L : Finset E} {ψ : Dual ℝ E} (h : ∀ a ∈ L, 0 ≤ ψ a) :
    Submodule.span ℝ {y | y ∈ coneOf L ∧ ψ y = 0} = Submodule.span ℝ {a | a ∈ L ∧ ψ a = 0} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨⟨c, hc, rfl⟩, hy⟩
    rw [map_sum] at hy
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hc a ha) (h a ha)).1 hy
    refine Submodule.sum_mem _ fun a ha => ?_
    have := z a ha
    rw [map_smul, smul_eq_mul, mul_eq_zero] at this
    rcases this with e | e
    · rw [e, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ha, e⟩)
  · exact Submodule.span_mono fun a ha => ⟨mem_coneOf ha.1, ha.2⟩

/-- SOURCE:  "Let L in F_r be a finite set that spans F_r.  A vertex form of L is a form psi, not 0,
that is non-negative on L and whose zeros in L have rank d.  Suppose that some form is positive on L, that no two elements of L are proportional, and that
for each a in L the common zeros of all vertex forms psi with psi(a) = 0 are the multiples of a.  Then L is the list of the vertex vectors of a d-polytope
cone, and its facets are given by the vertex forms."
HAND PROOF.  Let K be the cone of L.  Some form is positive on L, so it is positive on K without 0, and K is pointed; L spans, so K has interior points.
Let a be in L and a = u + w with u, w in K.  Each vertex form psi with psi(a) = 0 is >= 0 at u and w, so it is 0 at u.  So u = s a, and s >= 0 by the
positive form.  So a spans an extreme ray.  Conversely let y = sum c_b b span an extreme ray; some c_a a is not 0, and it is a term of y with the rest in K,
so c_a a = s y with s > 0.  Facets: a face K with psi = 0 is spanned by the zeros of psi in L, so it has rank d exactly if psi is a vertex form (psi = 0
would give rank d + 1).
FIDELITY.  Stated for any real normed space E of dimension d + 1 in the place of 𝓕_r (which has dimension d + 1; every finite-dimensional real space has a
norm, and only the word "interior" uses it).  A d-polytope cone (paper, Section 2.1) is a pointed cone with interior points given by its extreme rays with
names: (1) pointed, as a form that is positive on the cone without 0; (2) interior points; (3) each a in L spans an extreme ray; (4) each extreme ray is
spanned by an element of L; (5) different elements span different rays (this is the hypothesis, repeated).  (6) The facets are exactly the sets K with
psi = 0 for the vertex forms psi.  No difference to the paper. -/
theorem st_polar {d : ℕ} [FiniteDimensional ℝ E] (hd : finrank ℝ E = d + 1) (L : Finset E) (span : Submodule.span ℝ (L : Set E) = ⊤)
    (pos : ∃ ψ : Dual ℝ E, ∀ a ∈ L, 0 < ψ a) (prop : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a)
    (zer : ∀ a ∈ L, ∀ y : E, (∀ ψ, IsVertexForm d L ψ → ψ a = 0 → ψ y = 0) ↔ ∃ k : ℝ, y = k • a) :
    (∃ ψ : Dual ℝ E, ∀ y ∈ coneOf L, y ≠ 0 → 0 < ψ y) ∧ (interior (coneOf L)).Nonempty ∧
    (∀ a ∈ L, IsExtremeRay (coneOf L) a) ∧ (∀ y, IsExtremeRay (coneOf L) y → ∃ a ∈ L, ∃ s : ℝ, 0 < s ∧ y = s • a) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a) ∧
    ∀ F : Set E, IsFacet d (coneOf L) F ↔ ∃ ψ, IsVertexForm d L ψ ∧ F = {y | y ∈ coneOf L ∧ ψ y = 0} := by
  classical
  obtain ⟨o, ho⟩ := pos
  have op : ∀ y ∈ coneOf L, y ≠ 0 → 0 < o y := by
    intro y hy h0
    refine lt_of_le_of_ne (cone_nonneg (fun a ha => (ho a ha).le) hy) fun e => h0 ?_
    obtain ⟨c, hc, rfl⟩ := hy
    rw [map_sum] at e
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hc a ha) (ho a ha).le).1 e.symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have := z a ha
    rw [map_smul, smul_eq_mul, mul_eq_zero] at this
    rw [this.resolve_right (ho a ha).ne', zero_smul]
  have zK : (0 : E) ∈ coneOf L := ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  have cvx : Convex ℝ (coneOf L) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ s t hs ht -
    refine ⟨fun a => s * c a + t * c' a, fun a ha => add_nonneg (mul_nonneg hs (hc a ha)) (mul_nonneg ht (hc' a ha)), ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, smul_smul]
  refine ⟨⟨o, op⟩, ?_, ?_, ?_, prop, ?_⟩
  · rw [cvx.interior_nonempty_iff_affineSpan_eq_top, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, zK⟩, eq_top_iff, ← span, Submodule.span_le]
    intro a ha
    have := vsub_mem_vectorSpan ℝ (mem_coneOf ha) zK
    simpa using this
  · intro a ha
    refine ⟨mem_coneOf ha, fun e => by have := ho a ha; rw [e, map_zero] at this; exact lt_irrefl _ this, fun u hu w hw e => ?_⟩
    obtain ⟨k, hk⟩ := (zer a ha u).1 fun ψ hψ h0 => by
      have h1 := cone_nonneg hψ.2.1 hu
      have h2 := cone_nonneg hψ.2.1 hw
      rw [← e, map_add] at h0; linarith
    refine ⟨k, ?_, hk⟩
    have h1 := cone_nonneg (fun a ha => (ho a ha).le) hu
    rw [hk, map_smul, smul_eq_mul] at h1
    exact (mul_nonneg_iff_of_pos_right (ho a ha)).1 h1
  · rintro y ⟨⟨c, hc, rfl⟩, h0, ex⟩
    obtain ⟨a, ha, hn⟩ : ∃ a ∈ L, c a • a ≠ 0 := by
      by_contra k; push Not at k; exact h0 (Finset.sum_eq_zero k)
    have cp : 0 < c a := lt_of_le_of_ne (hc a ha) fun e => hn (by rw [← e, zero_smul])
    obtain ⟨s, hs, e⟩ := ex (c a • a) ⟨fun b => if b = a then c a else 0, fun b _ => by dsimp only; split_ifs <;> [exact cp.le; exact le_rfl], by simp [ite_smul, ha]⟩
      (∑ b ∈ L.erase a, c b • b) ⟨fun b => if b = a then 0 else c b, fun b hb => by dsimp only; split_ifs <;> [exact le_rfl; exact hc b hb], by
        rw [← Finset.add_sum_erase L _ ha]
        simp only [ite_true, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb)]⟩ (Finset.add_sum_erase L (fun b => c b • b) ha)
    have sp : 0 < s := lt_of_le_of_ne hs fun k => hn (by rw [e, ← k, zero_smul])
    refine ⟨a, ha, s⁻¹ * c a, mul_pos (inv_pos.2 sp) cp, ?_⟩
    rw [mul_smul, e, smul_smul, inv_mul_cancel₀ sp.ne', one_smul]
  · intro F
    constructor
    · rintro ⟨ψ, h1, rfl, h3⟩
      have hL : ∀ a ∈ L, 0 ≤ ψ a := fun a ha => h1 a (mem_coneOf ha)
      refine ⟨ψ, ⟨fun e => ?_, hL, by rw [← span_zeros hL]; exact h3⟩, rfl⟩
      rw [span_zeros hL] at h3
      have : {a | a ∈ L ∧ ψ a = 0} = (L : Set E) := by ext a; simp [e]
      rw [this, span, finrank_top, hd] at h3
      omega
    · rintro ⟨ψ, h, rfl⟩
      exact ⟨ψ, fun y hy => cone_nonneg h.2.1 hy, rfl, by rw [span_zeros h.2.1]; exact h.2.2⟩

end polar

/-! ## 4. Step st:rank -/
/-- the values of an element of 𝓕 -/
theorem F_apply (φ : E4 →ᵃ[ℝ] ℝ) (p : E4) : φ p = φ 0 + φ.linear ((1, 0), (0, 0)) * p.1.1 + φ.linear ((0, 1), (0, 0)) * p.1.2 +
    φ.linear ((0, 0), (1, 0)) * p.2.1 + φ.linear ((0, 0), (0, 1)) * p.2.2 := by
  have d := φ.map_vadd 0 p
  simp only [vadd_eq_add, add_zero] at d
  have dp : p = p.1.1 • (((1, 0), (0, 0)) : E4) + p.1.2 • (((0, 1), (0, 0)) : E4) + p.2.1 • (((0, 0), (1, 0)) : E4) + p.2.2 • (((0, 0), (0, 1)) : E4) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp
  rw [d]
  conv_lhs => rw [dp]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- the value of an element of 𝓕 at the cell (x, z), a polynomial of degree at most 2 in x plus one in z -/
theorem F_cell (φ : E4 →ᵃ[ℝ] ℝ) (x z : ℝ) : φ (pt x, pt z) = φ 0 + φ.linear ((1, 0), (0, 0)) * x + φ.linear ((0, 1), (0, 0)) * x ^ 2 +
    φ.linear ((0, 0), (1, 0)) * z + φ.linear ((0, 0), (0, 1)) * z ^ 2 := F_apply φ _

/-- SOURCE:  "Let phi in F be a cap that is 0 at the cells {x1,x2} x {z1,z2}, x1 /= x2, z1 /= z2,
and at one more cell (x3,z3).  Then each element of F that is 0 at these five cells is a multiple of phi."
HAND PROOF.  An element of F has at the cell (x,z) the value c + b x + a x^2 + b' z + a' z^2.  If it is 0 at the four cells, then subtracting the values at
(x1,z1) and (x2,z1) gives b = -a (x1 + x2), in the same way b' = -a' (z1 + z2), and then c = a x1 x2 + a' z1 z2.  So the value is
a (x-x1)(x-x2) + a' (z-z1)(z-z2).  The fifth cell gives a P + a' R = 0 with P = (x3-x1)(x3-x2), R = (z3-z1)(z3-z2), not both 0.  For the cap A P + A' R = 0
with A, A' > 0; so P and R are both not 0, a' = -a P/R, A' = -A P/R, and the element is a/A times phi.
FIDELITY.  𝓕 = the affine functions of (x,X,z,Z); the five cells are any points of the two parabolas (they need not be columns and rows of a list, so this
is more general); "one more cell" is: x3 is not x1, x2 or z3 is not z1, z2.  No other difference. -/
theorem st_rank {φ ψ : E4 →ᵃ[ℝ] ℝ} (hφ : IsCap φ) {x1 x2 x3 z1 z2 z3 : ℝ} (hx : x1 ≠ x2) (hz : z1 ≠ z2) (h5 : ¬ ((x3 = x1 ∨ x3 = x2) ∧ (z3 = z1 ∨ z3 = z2)))
    (h11 : φ (pt x1, pt z1) = 0) (h12 : φ (pt x1, pt z2) = 0) (h21 : φ (pt x2, pt z1) = 0) (_h22 : φ (pt x2, pt z2) = 0) (h33 : φ (pt x3, pt z3) = 0)
    (g11 : ψ (pt x1, pt z1) = 0) (g12 : ψ (pt x1, pt z2) = 0) (g21 : ψ (pt x2, pt z1) = 0) (_g22 : ψ (pt x2, pt z2) = 0) (g33 : ψ (pt x3, pt z3) = 0) :
    ∃ k : ℝ, ψ = k • φ := by
  -- the normal form
  have nf : ∀ f : E4 →ᵃ[ℝ] ℝ, f (pt x1, pt z1) = 0 → f (pt x1, pt z2) = 0 → f (pt x2, pt z1) = 0 → f (pt x3, pt z3) = 0 →
      f.linear ((1, 0), (0, 0)) = -(f.linear ((0, 1), (0, 0)) * (x1 + x2)) ∧ f.linear ((0, 0), (1, 0)) = -(f.linear ((0, 0), (0, 1)) * (z1 + z2)) ∧
      f 0 = f.linear ((0, 1), (0, 0)) * (x1 * x2) + f.linear ((0, 0), (0, 1)) * (z1 * z2) ∧
      f.linear ((0, 1), (0, 0)) * ((x3 - x1) * (x3 - x2)) + f.linear ((0, 0), (0, 1)) * ((z3 - z1) * (z3 - z2)) = 0 := by
    intro f a1 a2 a3 a4
    rw [F_cell] at a1 a2 a3 a4
    generalize f.linear ((1, 0), (0, 0)) = b at *
    generalize f.linear ((0, 1), (0, 0)) = a at *
    generalize f.linear ((0, 0), (1, 0)) = b' at *
    generalize f.linear ((0, 0), (0, 1)) = a' at *
    generalize f 0 = c at *
    have e1 : b = -(a * (x1 + x2)) := by
      have : (x1 - x2) * (b + a * (x1 + x2)) = 0 := by linear_combination a1 - a3
      linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx)
    have e2 : b' = -(a' * (z1 + z2)) := by
      have : (z1 - z2) * (b' + a' * (z1 + z2)) = 0 := by linear_combination a1 - a2
      linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz)
    subst e1 e2
    have e3 : c = a * (x1 * x2) + a' * (z1 * z2) := by linear_combination a1
    subst e3
    exact ⟨rfl, rfl, rfl, by linear_combination a4⟩
  obtain ⟨p1, p2, p3, p4⟩ := nf φ h11 h12 h21 h33
  obtain ⟨q1, q2, q3, q4⟩ := nf ψ g11 g12 g21 g33
  obtain ⟨cA, cB⟩ := hφ
  have nz : (z3 - z1) * (z3 - z2) ≠ 0 := by
    intro e
    rw [e, mul_zero, add_zero] at p4
    have := (mul_eq_zero.1 p4).resolve_left cA.ne'
    apply h5
    rcases mul_eq_zero.1 this with u | u <;> rcases mul_eq_zero.1 e with w | w <;> constructor <;> first | (left; linarith) | (right; linarith)
  refine ⟨ψ.linear ((0, 1), (0, 0)) / φ.linear ((0, 1), (0, 0)), ?_⟩
  have key : ψ.linear ((0, 0), (0, 1)) = ψ.linear ((0, 1), (0, 0)) / φ.linear ((0, 1), (0, 0)) * φ.linear ((0, 0), (0, 1)) := by
    rw [div_mul_eq_mul_div, eq_div_iff cA.ne']
    apply mul_right_cancel₀ nz
    linear_combination φ.linear ((0, 1), (0, 0)) * q4 - ψ.linear ((0, 1), (0, 0)) * p4
  have k1 : ψ.linear ((0, 1), (0, 0)) = ψ.linear ((0, 1), (0, 0)) / φ.linear ((0, 1), (0, 0)) * φ.linear ((0, 1), (0, 0)) := (div_mul_cancel₀ _ cA.ne').symm
  generalize ψ.linear ((0, 1), (0, 0)) / φ.linear ((0, 1), (0, 0)) = k at *
  ext p
  rw [smA, F_apply ψ, F_apply φ, q1, q2, q3, p1, p2, p3, key, k1]; ring

section lattice

variable {κ : Type*}

/-- (S0) at a cell in the hole of one cap all other caps are positive -/
def S0 (x : Fin n → ℝ) (z : Fin m → ℝ) (φ : κ → E4 →ᵃ[ℝ] ℝ) : Prop := ∀ i j, i ≠ j → ∀ σ : Cell n m, φ i (cel x z σ) < 0 → 0 < φ j (cel x z σ)

/-- (S1) cells in the holes of two different caps are never neighbours -/
def S1 (x : Fin n → ℝ) (z : Fin m → ℝ) (φ : κ → E4 →ᵃ[ℝ] ℝ) : Prop := ∀ i j, i ≠ j → ∀ σ σ' : Cell n m, φ i (cel x z σ) < 0 → φ j (cel x z σ') < 0 → ¬ Nb σ σ'

/-- the polytope Q: the points p of A x B with phi(p) >= 0 for all caps phi -/
def Qp (x : Fin n → ℝ) (z : Fin m → ℝ) (φ : κ → E4 →ᵃ[ℝ] ℝ) : Set E4 := {p | p ∈ poly x ×ˢ poly z ∧ ∀ i, 0 ≤ φ i p}

/-- the signs of the caps at the cells -/
noncomputable def sgn (x : Fin n → ℝ) (z : Fin m → ℝ) (φ : κ → E4 →ᵃ[ℝ] ℝ) (i : κ) (σ : Cell n m) : SignType := SignType.sign (φ i (cel x z σ))

/-- NAMES of vertices: a cell, or a cap with a pair of cells -/
inductive VN (κ : Type*) (n m : ℕ)
  | cell (σ : Cell n m)
  | cut (i : κ) (σ σ' : Cell n m)

/-- the names that occur, read from the table s of signs: (a) the cells at which no cap is negative; (b) a cap and a pair of neighbours at which it is
negative and positive -/
def VN.In (s : κ → Cell n m → SignType) : VN κ n m → Prop
  | .cell σ => ∀ i, s i σ ≠ -1
  | .cut i σ σ' => Nb σ σ' ∧ s i σ = -1 ∧ s i σ' = 1

/-- the caps that are 0 at the vertex with this name, read from the signs -/
def VN.Zc (s : κ → Cell n m → SignType) : VN κ n m → κ → Prop
  | .cell σ, j => s j σ = 0
  | .cut i _ _, j => j = i

/-- the sides of A that are 0 at the vertex with this name -/
def VN.Zv : VN κ n m → Fin n → Prop
  | .cell σ, t => σ.1 = t ∨ σ.1 = nxt t
  | .cut _ σ σ', t => (σ.1 = t ∨ σ.1 = nxt t) ∧ (σ'.1 = t ∨ σ'.1 = nxt t)

/-- the sides of B that are 0 at the vertex with this name -/
def VN.Zu : VN κ n m → Fin m → Prop
  | .cell σ, c => σ.2 = c ∨ σ.2 = nxt c
  | .cut _ σ σ', c => (σ.2 = c ∨ σ.2 = nxt c) ∧ (σ'.2 = c ∨ σ'.2 = nxt c)

/-- the point with this name: the cell, or the zero of the cap on the segment between the two cells -/
noncomputable def VN.pnt (x : Fin n → ℝ) (z : Fin m → ℝ) (φ : κ → E4 →ᵃ[ℝ] ℝ) : VN κ n m → E4
  | .cell σ => cel x z σ
  | .cut i σ σ' => AffineMap.lineMap (cel x z σ) (cel x z σ') (φ i (cel x z σ) / (φ i (cel x z σ) - φ i (cel x z σ')))

variable {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}

theorem nxt_val (t : Fin n) : (nxt t).1 = if t.1 + 1 < n then t.1 + 1 else 0 := rfl

theorem nxt_ne (hn : 3 ≤ n) (t : Fin n) : nxt t ≠ t ∧ nxt (nxt t) ≠ t := by
  have h := t.2
  constructor <;> intro e <;> have := congrArg Fin.val e
  · rw [nxt_val] at this; split_ifs at this <;> omega
  · rw [nxt_val, nxt_val] at this; split_ifs at this <;> omega

theorem nxt_inj (_hn : 3 ≤ n) {s t : Fin n} (h : nxt s = nxt t) : s = t := by
  have e := congrArg Fin.val h
  have := s.2; have := t.2
  rw [nxt_val, nxt_val] at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem nxt_sur (t : Fin n) : ∃ s, nxt s = t := by
  have := t.2
  by_cases h : t.1 = 0
  · exact ⟨⟨n - 1, by omega⟩, Fin.ext (by simp only [nxt]; rw [ite_eq_right (by omega), h])⟩
  · exact ⟨⟨t.1 - 1, by omega⟩, Fin.ext (by simp only [nxt]; rw [ite_eq_left (by omega)]; omega)⟩

theorem afd (f : E4 →ᵃ[ℝ] ℝ) (p d : E4) (s : ℝ) : f (p + s • d) = f p + s * f.linear d := by
  have := f.map_vadd p (s • d)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
  rw [add_comm, this, add_comm]

theorem afl (f : E4 →ᵃ[ℝ] ℝ) (p q : E4) (s : ℝ) : f (AffineMap.lineMap p q s) = (1 - s) * f p + s * f q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']; ring

theorem afl' (f : Pla →ᵃ[ℝ] ℝ) (p q : Pla) (s : ℝ) : f (AffineMap.lineMap p q s) = (1 - s) * f p + s * f q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']; ring

/-- a point of the polygon on the line of a side is on that side -/
theorem on_side (hx : StrictMono x) {t : Fin n} {p : Pla} (hp : p ∈ poly x) (h : side x t p = 0) : p ∈ segment ℝ (pt (x t)) (pt (x (nxt t))) := by
  classical
  unfold poly at hp
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at hp
  obtain ⟨w, w0, w1, e⟩ := Finset.mem_convexHull'.1 hp
  have k : side x t p = ∑ y ∈ Finset.univ.image (fun t => pt (x t)), w y * side x t y := by
    have : ∀ q : Pla, side x t q = (if t.1 + 1 < n then (1 : ℝ) else -1) * (q.2 - (x t + x (nxt t)) * q.1 + x t * x (nxt t)) := side_apply x t
    simp only [this]
    rw [← e]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have q : ∀ y : Pla, w y * ((if t.1 + 1 < n then (1 : ℝ) else -1) * (y.2 - (x t + x (nxt t)) * y.1 + x t * x (nxt t))) =
      (if t.1 + 1 < n then (1 : ℝ) else -1) * (w y * y.2) - (if t.1 + 1 < n then (1 : ℝ) else -1) * (x t + x (nxt t)) * (w y * y.1) + (if t.1 + 1 < n then (1 : ℝ) else -1) * (x t * x (nxt t)) * w y := fun y => by ring
    simp only [q]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, w1]; ring
  rw [h] at k
  have nn : ∀ y ∈ Finset.univ.image (fun t => pt (x t)), 0 ≤ w y * side x t y := fun y hy => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
    exact mul_nonneg (w0 _ hy) (side_sign hx t s).1
  have zz := (Finset.sum_eq_zero_iff_of_nonneg nn).1 k.symm
  have mA : pt (x t) ∈ Finset.univ.image (fun t => pt (x t)) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have mB : pt (x (nxt t)) ∈ Finset.univ.image (fun t => pt (x t)) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have out : ∀ y ∈ Finset.univ.image (fun t => pt (x t)), y ∉ ({pt (x t), pt (x (nxt t))} : Finset Pla) → w y = 0 := by
    intro y hy hn
    have z := zz y hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
    refine (mul_eq_zero.1 z).resolve_right fun q => hn ?_
    rcases (side_sign hx t s).2.1 q with q | q <;> rw [q] <;> simp
  have sub : ({pt (x t), pt (x (nxt t))} : Finset Pla) ⊆ Finset.univ.image (fun t => pt (x t)) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact mA
    · rw [Finset.mem_singleton.1 hy]; exact mB
  rw [← Finset.sum_subset sub out] at w1
  rw [← Finset.sum_subset sub fun y h1 h2 => by rw [out y h1 h2, zero_smul]] at e
  by_cases ab : pt (x t) = pt (x (nxt t))
  · rw [← ab] at w1 e ⊢
    simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at w1 e
    rw [← e, w1, one_smul]; exact left_mem_segment _ _ _
  · rw [Finset.sum_pair ab] at w1 e
    exact ⟨w _, w _, w0 _ mA, w0 _ mB, w1, e⟩

/-- the open condition: at a point where all sides are positive each direction is free -/
theorem inner_free (hn : 3 ≤ n) (hx : StrictMono x) {p : Pla} (h : ∀ t, 0 < side x t p) (d : Pla) : ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → p + s • d ∈ poly x := by
  have o : IsOpen {s : ℝ | ∀ t, 0 < side x t (p + s • d)} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun t => ?_
    exact isOpen_lt continuous_const ((side x t).continuous_of_finiteDimensional.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 o 0 (by simpa using h)
  refine ⟨ε / 2, by positivity, fun s hs => hrep hn hx fun t => (he (?_ : s ∈ Metric.ball 0 ε) t).le⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith

theorem seg_free {V : Type*} [AddCommGroup V] [Module ℝ V] {a b p : V} (h : p ∈ openSegment ℝ a b) (β : ℝ) : ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → p + s • (β • (b - a)) ∈ segment ℝ a b := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h
  refine ⟨min u v / (|β| + 1), by positivity, fun s hs => ?_⟩
  have k : |s * β| ≤ min u v := by
    rw [abs_mul]
    have := abs_nonneg β; have := abs_nonneg s
    rw [le_div_iff₀ (by positivity)] at hs
    nlinarith
  have k1 := abs_le.1 k
  have k2 := min_le_left u v; have k3 := min_le_right u v
  refine ⟨u - s * β, v + s * β, by linarith, by linarith, by linarith, ?_⟩
  simp only [sub_smul, add_smul, smul_sub, smul_smul]; abel

/-- two free directions at p in P -/
def Wide (P : Set E4) (p : E4) : Prop := ∃ d1 d2 : E4, (∀ a b : ℝ, a • d1 + b • d2 = 0 → a = 0 ∧ b = 0) ∧ ∀ a b : ℝ, ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → p + s • (a • d1 + b • d2) ∈ P

theorem pt_ne (hx : StrictMono x) {s t : Fin n} (h : s ≠ t) : pt (x s) ≠ pt (x t) := fun e => h (hx.injective (congrArg Prod.fst e))

theorem seg_sub (x : Fin n → ℝ) (s t : Fin n) : segment ℝ (pt (x s)) (pt (x t)) ⊆ poly x := (convex_convexHull _ _).segment_subset (pt_mem x s) (pt_mem x t)

/-- a point of the polygon: a vertex, or inside of a side, or inside -/
theorem tri (hx : StrictMono x) {p : Pla} (hp : p ∈ poly x) : (∃ t, p = pt (x t)) ∨ (∃ t, p ∈ openSegment ℝ (pt (x t)) (pt (x (nxt t)))) ∨ ∀ t, 0 < side x t p := by
  by_cases h : ∃ t, side x t p = 0
  · obtain ⟨t, h⟩ := h
    have := on_side hx hp h
    rw [← insert_endpoints_openSegment] at this
    rcases this with e | e | e
    · exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr (Or.inl ⟨t, e⟩)
  · push Not at h
    exact Or.inr (Or.inr fun t => lt_of_le_of_ne (side_nonneg hx t hp) (h t).symm)

theorem nb_symm {σ σ' : Cell n m} (h : Nb σ σ') : Nb σ' σ := by
  rcases h with ⟨a, b | b⟩ | ⟨a, b | b⟩
  · exact Or.inl ⟨a.symm, Or.inr b⟩
  · exact Or.inl ⟨a.symm, Or.inl b⟩
  · exact Or.inr ⟨a.symm, Or.inr b⟩
  · exact Or.inr ⟨a.symm, Or.inl b⟩

theorem seg_fst {a b : Pla} {p : Pla} (h : p ∈ segment ℝ a b) (q : Pla) : ((p, q) : E4) ∈ segment ℝ ((a, q) : E4) (b, q) := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h
  refine ⟨u, v, u0, v0, uv, Prod.ext (by simp) ?_⟩
  show u • q + v • q = q
  rw [← add_smul, uv, one_smul]

theorem seg_snd {a b : Pla} {p : Pla} (h : p ∈ segment ℝ a b) (q : Pla) : ((q, p) : E4) ∈ segment ℝ ((q, a) : E4) (q, b) := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h
  refine ⟨u, v, u0, v0, uv, Prod.ext ?_ (by simp)⟩
  show u • q + v • q = q
  rw [← add_smul, uv, one_smul]

/-- a point of A x B is on the segment of two neighbouring cells, or it has two free directions -/
theorem edge_or_wide (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) {p : E4} (hp : p ∈ poly x ×ˢ poly z) :
    (∃ σ σ' : Cell n m, Nb σ σ' ∧ p ∈ segment ℝ (cel x z σ) (cel x z σ')) ∨ Wide (poly x ×ˢ poly z) p := by
  obtain ⟨p, q⟩ := p
  obtain ⟨hp, hq⟩ := hp
  replace hp : p ∈ poly x := hp
  replace hq : q ∈ poly z := hq
  have stay : ∀ {k : ℕ} {y : Fin k → ℝ} {a : Pla} (_ : a ∈ poly y), ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → a + s • (0 : Pla) ∈ poly y := fun {k y a} h => ⟨1, one_pos, fun s _ => by simpa using h⟩
  have both : ∀ (d e : Pla), (∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → p + s • d ∈ poly x) → (∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → q + s • e ∈ poly z) →
      ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ((p, q) : E4) + s • (d, e) ∈ poly x ×ˢ poly z := by
    rintro d e ⟨ε, e0, h⟩ ⟨ε', e0', h'⟩
    exact ⟨min ε ε', lt_min e0 e0', fun s hs => ⟨h s (hs.trans (min_le_left _ _)), h' s (hs.trans (min_le_right _ _))⟩⟩
  have wA : (∀ t, 0 < side x t p) → Wide (poly x ×ˢ poly z) (p, q) := by
    intro h
    refine ⟨((1, 0), 0), ((0, 1), 0), fun a b e => ?_, fun a b => ?_⟩
    · have := congrArg Prod.fst e
      simpa using this
    · have := both (a, b) 0 (inner_free hn hx h _) (stay hq)
      simpa using this
  have wB : (∀ t, 0 < side z t q) → Wide (poly x ×ˢ poly z) (p, q) := by
    intro h
    refine ⟨(0, (1, 0)), (0, (0, 1)), fun a b e => ?_, fun a b => ?_⟩
    · have := congrArg Prod.snd e
      simpa using this
    · have := both 0 (a, b) (stay hp) (inner_free hm hz h _)
      simpa using this
  rcases tri hx hp with ⟨t, e⟩ | ⟨t, e⟩ | h
  · rcases tri hz hq with ⟨c, e'⟩ | ⟨c, e'⟩ | h
    · left
      refine ⟨(t, c), (t, nxt c), Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [e, e']; exact left_mem_segment _ _ _
    · left
      refine ⟨(t, c), (t, nxt c), Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [e]; exact seg_snd (openSegment_subset_segment _ _ _ e') _
    · exact Or.inr (wB h)
  · rcases tri hz hq with ⟨c, e'⟩ | ⟨c, e'⟩ | h
    · left
      refine ⟨(t, c), (nxt t, c), Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [e']; exact seg_fst (openSegment_subset_segment _ _ _ e) _
    · right
      have na := sub_ne_zero.2 (pt_ne hx (nxt_ne hn t).1)
      have nb := sub_ne_zero.2 (pt_ne hz (nxt_ne hm c).1)
      refine ⟨(pt (x (nxt t)) - pt (x t), 0), (0, pt (z (nxt c)) - pt (z c)), fun a b k => ?_, fun a b => ?_⟩
      · have k1 := congrArg Prod.fst k; have k2 := congrArg Prod.snd k
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at k1 k2
        exact ⟨(smul_eq_zero.1 k1).resolve_right na, (smul_eq_zero.1 k2).resolve_right nb⟩
      · obtain ⟨ε, e0, h⟩ := seg_free e a
        obtain ⟨ε', e0', h'⟩ := seg_free e' b
        have := both _ _ ⟨ε, e0, fun s hs => seg_sub x _ _ (h s hs)⟩ ⟨ε', e0', fun s hs => seg_sub z _ _ (h' s hs)⟩
        simpa using this
    · exact Or.inr (wB h)
  · exact Or.inr (wA h)

theorem prod_compact (x : Fin n → ℝ) (z : Fin m → ℝ) : IsCompact (poly x ×ˢ poly z) :=
  ((Set.finite_range _).isCompact_convexHull ℝ).prod ((Set.finite_range _).isCompact_convexHull ℝ)

theorem prod_convex (x : Fin n → ℝ) (z : Fin m → ℝ) : Convex ℝ (poly x ×ˢ poly z) := (convex_convexHull _ _).prod (convex_convexHull _ _)

/-- in a plane of directions each linear form has a zero direction -/
theorem ker_dir {d1 d2 : E4} (h : ∀ a b : ℝ, a • d1 + b • d2 = 0 → a = 0 ∧ b = 0) (f : E4 →ₗ[ℝ] ℝ) : ∃ a b : ℝ, a • d1 + b • d2 ≠ 0 ∧ f (a • d1 + b • d2) = 0 := by
  by_cases k : f d1 = 0
  · exact ⟨1, 0, fun e => one_ne_zero (h _ _ e).1, by simp [k]⟩
  · refine ⟨f d2, -f d1, fun e => k (neg_eq_zero.1 (h _ _ e).2), ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]; ring

theorem ext_dir {K : Set E4} {p d : E4} (h : p ∈ extremePoints ℝ K) {ε : ℝ} (e0 : 0 < ε) (h1 : p + ε • d ∈ K) (h2 : p + (-ε) • d ∈ K) : d = 0 := by
  have : p ∈ openSegment ℝ (p + ε • d) (p + (-ε) • d) := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    simp only [smul_add, neg_smul, smul_neg]
    rw [show ∀ a b : E4, a + b + (a + -b) = a + a from fun a b => by abel, ← add_smul]; norm_num⟩
  have := h.2 h1 h2 this
  have := add_eq_left.1 this
  exact (smul_eq_zero.1 this).resolve_left e0.ne'

/-- NO TWO CAPS ARE NEGATIVE AT ONE POINT of A x B -/
theorem no_two (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) {i j : κ} (ij : i ≠ j) {p : E4} (hp : p ∈ poly x ×ˢ poly z) :
    ¬ (φ i p < 0 ∧ φ j p < 0) := by
  rintro ⟨a, b⟩
  have ci := (φ i).continuous_of_finiteDimensional
  have cj := (φ j).continuous_of_finiteDimensional
  have cK : IsCompact ((poly x ×ˢ poly z) ∩ φ i ⁻¹' {φ i p}) := (prod_compact x z).inter_right (isClosed_singleton.preimage ci)
  obtain ⟨q0, hq0, mn⟩ := cK.exists_isMinOn ⟨p, hp, rfl⟩ cj.continuousOn
  have cK' : IsCompact (((poly x ×ˢ poly z) ∩ φ i ⁻¹' {φ i p}) ∩ φ j ⁻¹' {φ j q0}) := cK.inter_right (isClosed_singleton.preimage cj)
  obtain ⟨q, hq⟩ := cK'.extremePoints_nonempty ⟨q0, hq0, rfl⟩
  obtain ⟨⟨qP, qi⟩, qj⟩ := hq.1
  have qi' : φ i q = φ i p := qi
  have qj' : φ j q = φ j q0 := qj
  have ai : φ i q < 0 := by rw [qi']; exact a
  have bj : φ j q < 0 := by rw [qj']; exact lt_of_le_of_lt (mn ⟨hp, rfl⟩) b
  rcases edge_or_wide hn hm hx hz qP with ⟨σ, σ', nb, sg⟩ | ⟨d1, d2, li, fr⟩
  · rw [segment_eq_image_lineMap] at sg
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := sg
    rw [afl] at ai bj
    have pick : ∀ {u v : ℝ}, (1 - s) * u + s * v < 0 → u < 0 ∨ v < 0 := fun {u v} h => by
      by_contra k; push Not at k; nlinarith [mul_nonneg (sub_nonneg.2 s1) k.1, mul_nonneg s0 k.2]
    rcases pick ai with u | u <;> rcases pick bj with w | w
    · exact absurd (h0 i j ij _ u) (not_lt.2 w.le)
    · exact h1 i j ij _ _ u w nb
    · exact h1 i j ij _ _ u w (nb_symm nb)
    · exact absurd (h0 i j ij _ u) (not_lt.2 w.le)
  · obtain ⟨u, v, ne, k⟩ := ker_dir li (φ i).linear
    obtain ⟨ε, e0, h⟩ := fr u v
    generalize u • d1 + v • d2 = d at *
    have h1' := h ε (by rw [abs_of_pos e0])
    have h2' := h (-ε) (by rw [abs_neg, abs_of_pos e0])
    have m1 : φ j q0 ≤ φ j (q + ε • d) := mn ⟨h1', by show φ i _ = _; rw [afd, k, mul_zero, add_zero, qi']⟩
    have m2 : φ j q0 ≤ φ j (q + (-ε) • d) := mn ⟨h2', by show φ i _ = _; rw [afd, k, mul_zero, add_zero, qi']⟩
    rw [afd, qj'] at m1 m2
    have z : (φ j).linear d = 0 := by
      have : ε * (φ j).linear d = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left e0.ne'
    refine ne (ext_dir hq e0 ⟨⟨h1', ?_⟩, ?_⟩ ⟨⟨h2', ?_⟩, ?_⟩)
    · show φ i _ = _; rw [afd, k, mul_zero, add_zero, qi']
    · show φ j _ = _; rw [afd, z, mul_zero, add_zero, qj']
    · show φ i _ = _; rw [afd, k, mul_zero, add_zero, qi']
    · show φ j _ = _; rw [afd, z, mul_zero, add_zero, qj']

/-- the parabola: on the polygon X >= x^2, and X - 2 y x + y^2 is 0 only at pt y -/
theorem par {p : Pla} (hp : p ∈ poly x) (y : ℝ) : 0 ≤ p.2 - 2 * y * p.1 + y ^ 2 ∧ (p.2 - 2 * y * p.1 + y ^ 2 = 0 → p = pt y) := by
  have k : ∀ w : ℝ, 0 ≤ p.2 - 2 * w * p.1 + w ^ 2 := by
    intro w
    have : poly x ⊆ {q | 0 ≤ affP (w ^ 2) (-(2 * w)) 1 q} := by
      refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage _)
      rintro _ ⟨s, rfl⟩
      show 0 ≤ w ^ 2 + -(2 * w) * x s + 1 * x s ^ 2
      nlinarith [sq_nonneg (x s - w)]
    have : 0 ≤ w ^ 2 + -(2 * w) * p.1 + 1 * p.2 := this hp
    linarith
  refine ⟨k y, fun e => ?_⟩
  have a := k p.1
  have : (p.1 - y) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have b : p.1 = y := by have := pow_eq_zero_iff (two_ne_zero) |>.1 this; linarith
  exact Prod.ext b (by show p.2 = y ^ 2; rw [b] at e; linarith)

/-- a corner of the polygon is an extreme point -/
theorem corner {t : Fin n} {a b : Pla} (ha : a ∈ poly x) (hb : b ∈ poly x) (h : pt (x t) ∈ openSegment ℝ a b) : a = pt (x t) ∧ b = pt (x t) := by
  obtain ⟨u, v, u0, v0, uv, e⟩ := h
  have pa := par ha (x t); have pb := par hb (x t)
  have e1 : u * a.1 + v * b.1 = x t := congrArg Prod.fst e
  have e2 : u * a.2 + v * b.2 = x t ^ 2 := congrArg Prod.snd e
  have s : u * (a.2 - 2 * x t * a.1 + x t ^ 2) + v * (b.2 - 2 * x t * b.1 + x t ^ 2) = 0 := by linear_combination e2 - 2 * x t * e1 + x t ^ 2 * uv
  have q1 := mul_nonneg u0.le pa.1; have q2 := mul_nonneg v0.le pb.1
  exact ⟨pa.2 ((mul_eq_zero.1 (by linarith)).resolve_left u0.ne'), pb.2 ((mul_eq_zero.1 (by linarith)).resolve_left v0.ne')⟩

/-- a side of the polygon is a face -/
theorem side_face (hx : StrictMono x) {t : Fin n} {p a b : Pla} (hp : p ∈ segment ℝ (pt (x t)) (pt (x (nxt t)))) (ha : a ∈ poly x) (hb : b ∈ poly x) (h : p ∈ openSegment ℝ a b) :
    a ∈ segment ℝ (pt (x t)) (pt (x (nxt t))) ∧ b ∈ segment ℝ (pt (x t)) (pt (x (nxt t))) := by
  have zp : side x t p = 0 := by
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨s, -, rfl⟩ := hp
    rw [afl', (side_sign hx t t).2.2 (Or.inl rfl), (side_sign hx t (nxt t)).2.2 (Or.inr rfl)]; ring
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := h
  rw [afl'] at zp
  have q1 := mul_nonneg (sub_pos.2 s1).le (side_nonneg hx t ha); have q2 := mul_nonneg s0.le (side_nonneg hx t hb)
  exact ⟨on_side hx ha ((mul_eq_zero.1 (by linarith)).resolve_left (sub_pos.2 s1).ne'), on_side hx hb ((mul_eq_zero.1 (by linarith)).resolve_left s0.ne')⟩

theorem os_fst {p a b : E4} (h : p ∈ openSegment ℝ a b) : p.1 ∈ openSegment ℝ a.1 b.1 := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h; exact ⟨u, v, u0, v0, uv, rfl⟩

theorem os_snd {p a b : E4} (h : p ∈ openSegment ℝ a b) : p.2 ∈ openSegment ℝ a.2 b.2 := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h; exact ⟨u, v, u0, v0, uv, rfl⟩

/-- the segment of two neighbours is a face of A x B -/
theorem edge_face (hx : StrictMono x) (hz : StrictMono z) {σ σ' : Cell n m} (nb : Nb σ σ') {p a b : E4} (hp : p ∈ segment ℝ (cel x z σ) (cel x z σ'))
    (ha : a ∈ poly x ×ˢ poly z) (hb : b ∈ poly x ×ˢ poly z) (h : p ∈ openSegment ℝ a b) : a ∈ segment ℝ (cel x z σ) (cel x z σ') ∧ b ∈ segment ℝ (cel x z σ) (cel x z σ') := by
  have one : ∀ {σ σ' : Cell n m}, ((σ.1 = σ'.1 ∧ σ'.2 = nxt σ.2) ∨ (σ.2 = σ'.2 ∧ σ'.1 = nxt σ.1)) → p ∈ segment ℝ (cel x z σ) (cel x z σ') →
      a ∈ segment ℝ (cel x z σ) (cel x z σ') ∧ b ∈ segment ℝ (cel x z σ) (cel x z σ') := by
    rintro ⟨t, c⟩ ⟨t', c'⟩ (⟨e, e'⟩ | ⟨e, e'⟩) hp
    · dsimp only at e e'; subst e e'
      obtain ⟨u, v, u0, v0, uv, rfl⟩ := hp
      have h1 := os_fst h
      have h2 := os_snd h
      have k : (u • cel x z (t, c) + v • cel x z (t, nxt c)).1 = pt (x t) := by
        show u • pt (x t) + v • pt (x t) = _
        rw [← add_smul, uv, one_smul]
      rw [k] at h1
      obtain ⟨a1, b1⟩ := corner ha.1 hb.1 h1
      obtain ⟨a2, b2⟩ := side_face hz ⟨u, v, u0, v0, uv, rfl⟩ ha.2 hb.2 h2
      rw [show a = (pt (x t), a.2) from Prod.ext a1 rfl, show b = (pt (x t), b.2) from Prod.ext b1 rfl]
      exact ⟨seg_snd a2 _, seg_snd b2 _⟩
    · dsimp only at e e'; subst e e'
      obtain ⟨u, v, u0, v0, uv, rfl⟩ := hp
      have h1 := os_fst h
      have h2 := os_snd h
      have k : (u • cel x z (t, c) + v • cel x z (nxt t, c)).2 = pt (z c) := by
        show u • pt (z c) + v • pt (z c) = _
        rw [← add_smul, uv, one_smul]
      rw [k] at h2
      obtain ⟨a1, b1⟩ := corner ha.2 hb.2 h2
      obtain ⟨a2, b2⟩ := side_face hx ⟨u, v, u0, v0, uv, rfl⟩ ha.1 hb.1 h1
      rw [show a = (a.1, pt (z c)) from Prod.ext rfl a1, show b = (b.1, pt (z c)) from Prod.ext rfl b1]
      exact ⟨seg_fst a2 _, seg_fst b2 _⟩
  rcases nb with ⟨a, b | b⟩ | ⟨a, b | b⟩
  · exact one (Or.inl ⟨a, b⟩) hp
  · rw [segment_symm] at hp ⊢; exact one (Or.inl ⟨a.symm, b⟩) hp
  · exact one (Or.inr ⟨a, b⟩) hp
  · rw [segment_symm] at hp ⊢; exact one (Or.inr ⟨a.symm, b⟩) hp

theorem cel_mem (x : Fin n → ℝ) (z : Fin m → ℝ) (σ : Cell n m) : cel x z σ ∈ poly x ×ˢ poly z := ⟨pt_mem x _, pt_mem z _⟩

theorem sgn_neg {i : κ} {σ : Cell n m} : sgn x z φ i σ = -1 ↔ φ i (cel x z σ) < 0 := sign_eq_neg_one_iff

theorem sgn_pos {i : κ} {σ : Cell n m} : sgn x z φ i σ = 1 ↔ 0 < φ i (cel x z σ) := sign_eq_one_iff

theorem sgn_zero {i : κ} {σ : Cell n m} : sgn x z φ i σ = 0 ↔ φ i (cel x z σ) = 0 := sign_eq_zero_iff

/-- the parameter of the zero -/
theorem par01 {a b : ℝ} (ha : a < 0) (hb : 0 < b) : 0 < a / (a - b) ∧ a / (a - b) < 1 ∧ (1 - a / (a - b)) * a + a / (a - b) * b = 0 := by
  have : a - b < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg ha this, ?_, ?_⟩
  · rw [div_lt_one_of_neg this]; linarith
  · field_simp [this.ne]; ring

/-- the point of a cut name is in Q and only its own cap is 0 there -/
theorem cut_mem (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) {i : κ} {σ σ' : Cell n m} (nb : Nb σ σ')
    (a : φ i (cel x z σ) < 0) (b : 0 < φ i (cel x z σ')) : (VN.cut i σ σ').pnt x z φ ∈ Qp x z φ ∧ ∀ j, φ j ((VN.cut i σ σ').pnt x z φ) = 0 ↔ j = i := by
  obtain ⟨s0, s1, e⟩ := par01 a b
  have inP : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → AffineMap.lineMap (cel x z σ) (cel x z σ') s ∈ poly x ×ˢ poly z := fun s h h' =>
    (prod_convex x z).segment_subset (cel_mem x z σ) (cel_mem x z σ') (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨h, h'⟩, rfl⟩)
  have zi : φ i ((VN.cut i σ σ').pnt x z φ) = 0 := by show φ i (AffineMap.lineMap _ _ _) = 0; rw [afl]; exact e
  refine ⟨⟨inP _ s0.le s1.le, fun j => ?_⟩, fun j => ⟨fun h => ?_, fun h => h ▸ zi⟩⟩
  · by_cases ji : j = i
    · rw [ji, zi]
    by_contra k
    push Not at k
    -- move to sigma
    have c : Continuous fun s : ℝ => φ j (AffineMap.lineMap (cel x z σ) (cel x z σ') s) := (φ j).continuous_of_finiteDimensional.comp AffineMap.lineMap_continuous
    have o := c.isOpen_preimage _ (isOpen_Iio (a := (0 : ℝ)))
    obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 o _ (show φ i (cel x z σ) / (φ i (cel x z σ) - φ i (cel x z σ')) ∈ _ from k)
    generalize φ i (cel x z σ) / (φ i (cel x z σ) - φ i (cel x z σ')) = s at *
    have d0 : 0 < min (ε / 2) (s / 2) := by positivity
    have d1 := min_le_left (ε / 2) (s / 2); have d2 := min_le_right (ε / 2) (s / 2)
    generalize min (ε / 2) (s / 2) = δ at *
    have m1 : φ j (AffineMap.lineMap (cel x z σ) (cel x z σ') (s - δ)) < 0 := he (by rw [Metric.mem_ball, Real.dist_eq, show s - δ - s = -δ by ring, abs_neg, abs_of_pos d0]; linarith)
    refine no_two hn hm hx hz h0 h1 ji (inP (s - δ) (by linarith) (by linarith)) ⟨m1, ?_⟩
    rw [afl]
    nlinarith [mul_pos d0 (sub_pos.2 (a.trans b))]
  · by_contra ji
    have p := h0 i j (fun e => ji e.symm) σ a
    have h' : φ j (AffineMap.lineMap (cel x z σ) (cel x z σ') _) = 0 := h
    rw [afl] at h'
    have q : φ j (cel x z σ') < 0 := by
      by_contra k; push Not at k
      nlinarith [mul_pos (sub_pos.2 s1) p, mul_nonneg s0.le k]
    exact h1 i j (fun e => ji e.symm) σ σ' a q nb

/-- small steps keep the positive caps positive -/
theorem small [Finite κ] {p d : E4} (h : ∀ i, 0 ≤ φ i p) (hd : ∀ i, φ i p = 0 → (φ i).linear d = 0) : ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ∀ i, 0 ≤ φ i (p + s • d) := by
  have o : IsOpen {s : ℝ | ∀ i, 0 < φ i p → 0 < φ i (p + s • d)} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const ((φ i).continuous_of_finiteDimensional.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 o 0 (by intro i hi; simpa using hi)
  refine ⟨ε / 2, by positivity, fun s hs i => ?_⟩
  rcases (h i).eq_or_lt with e | e
  · rw [afd, hd i e.symm, ← e]; simp
  · exact (he (show s ∈ Metric.ball 0 ε by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith) i e).le

/-- a vertex of Q is not a point with two free directions -/
theorem not_wide [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) {p : E4} (hp : p ∈ extremePoints ℝ (Qp x z φ)) :
    ¬ Wide (poly x ×ˢ poly z) p := by
  rintro ⟨d1, d2, li, fr⟩
  -- a common zero direction
  have key : ∃ a b : ℝ, a • d1 + b • d2 ≠ 0 ∧ ∀ i, φ i p = 0 → (φ i).linear (a • d1 + b • d2) = 0 := by
    by_cases tr : ∀ i, φ i p = 0 → (φ i).linear d1 = 0 ∧ (φ i).linear d2 = 0
    · exact ⟨1, 0, fun e => one_ne_zero (li _ _ e).1, fun i hi => by simp [(tr i hi).1]⟩
    push Not at tr
    obtain ⟨i, hi, ti⟩ := tr
    refine ⟨(φ i).linear d2, -(φ i).linear d1, fun e => ?_, fun j hj => ?_⟩
    · obtain ⟨u, v⟩ := li _ _ e
      exact ti (neg_eq_zero.1 v) u
    · by_cases ij : i = j
      · subst ij; simp only [map_add, map_smul, smul_eq_mul]; ring
      by_contra D
      simp only [map_add, map_smul, smul_eq_mul] at D
      -- a direction along which both decrease
      generalize ha : (φ i).linear d1 = a at *
      generalize hb : (φ i).linear d2 = b at *
      generalize hc : (φ j).linear d1 = c at *
      generalize he : (φ j).linear d2 = e at *
      have D' : b * c + -a * e ≠ 0 := D
      obtain ⟨ε, e0, h⟩ := fr ((e - b) / (b * c + -a * e)) ((a - c) / (b * c + -a * e))
      have hh := h ε (by rw [abs_of_pos e0])
      refine no_two hn hm hx hz h0 h1 ij hh ⟨?_, ?_⟩
      · rw [afd, hi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]
        have : (e - b) / (b * c + -a * e) * a + (a - c) / (b * c + -a * e) * b = -1 := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff D']; ring
        rw [this]; linarith
      · rw [afd, hj, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc, he]
        have : (e - b) / (b * c + -a * e) * c + (a - c) / (b * c + -a * e) * e = -1 := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff D']; ring
        rw [this]; linarith
  obtain ⟨a, b, ne, zr⟩ := key
  obtain ⟨ε, e0, h⟩ := fr a b
  generalize a • d1 + b • d2 = d at *
  obtain ⟨ε', e0', h'⟩ := small hp.1.2 zr
  have m0 : 0 < min ε ε' := lt_min e0 e0'
  have q : ∀ s : ℝ, |s| ≤ min ε ε' → p + s • d ∈ Qp x z φ := fun s hs => ⟨h s (hs.trans (min_le_left _ _)), h' s (hs.trans (min_le_right _ _))⟩
  exact ne (ext_dir hp m0 (q _ (by rw [abs_of_pos m0])) (q _ (by rw [abs_neg, abs_of_pos m0])))

/-- SOURCE:  "Let C in F be a finite set of caps such that (S0) at a cell in the hole of one cap all
other caps are positive; (S1) cells in the holes of two different caps are never neighbours.  Then the vertices of Q = {p in A x B : phi(p) >= 0 for phi in
C} are (a) the cells at which no cap is negative, and (b) for each phi in C and each pair of neighbours c, c' with phi(c) < 0 < phi(c') the zero of phi on
the edge cc' of A x B.  In (b) the functions that are 0 are phi and the three sides that are 0 on the edge.  So the list of all vertices, with the functions
that are 0 there, depends only on the signs of the caps at the cells."
HAND PROOF.  A point p of A x B is on the segment of two neighbours, or it has two independent free directions in A x B (`edge_or_wide`).  No point has two
negative caps phi_i, phi_j (`no_two`): among the points of A x B with the same value of phi_i take those with the least value of phi_j, and of these an
extreme point q.  With two free directions there is a direction with phi_i constant; then phi_j is constant on it, so q is not extreme.  So q is on the
segment of two neighbours; each of the two caps is negative at one of the two cells, against (S0) or (S1).  Let p be a vertex of Q.  If p has two free
directions, then either the caps that are 0 at p have a common zero direction, and p is not extreme, or two of them decrease along one direction, against
`no_two`.  So p is on a segment of two neighbours: it is a cell, or some cap that is 0 at p is not constant on the segment, so it is negative at one end and
positive at the other.  Conversely a cell is an extreme point of A x B (X - 2yx + y^2 >= 0 on A with equality only at pt(y)), and the zero of a cap on such
an edge is in Q by `no_two` and is extreme, because the edge is a face and the cap is not constant on it.  At the zero another cap phi_j is not 0: it is
positive at c by (S0), so it would be negative at c', against (S1).
FIDELITY.  The columns x_0 < .. and the rows z_0 < .. are any numbers, n, m >= 3 of them.  "Neighbours" is `Nb`, cyclic, as in the paper.  "Vertices" =
extreme points.  The caps are a finite family with index set κ; positivity of the coefficients at X and Z is not needed, so it is not assumed (more
general).  (1) states: the map name -> point is a bijection from the set `VN.In` of the names, which is read from the table of signs, to the vertices; the
names are the cells of (a) and the pairs of (b), and `pnt` is the cell or the zero of the cap on the edge ((4) says that it is the only zero there).
(2), (3) give all functions (caps, sides of A, sides of B) that are 0 at the vertex, read from the name and the table; (5) says that in (b) exactly three
sides are 0.  The last sentence of the paper is the fact that `VN.In`, `VN.Zc`, `VN.Zv`, `VN.Zu` take only the table; see also `st_lattice_same`. -/
theorem st_lattice [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) :
    BijOn (VN.pnt x z φ) {N | N.In (sgn x z φ)} (extremePoints ℝ (Qp x z φ)) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → ∀ j, φ j (N.pnt x z φ) = 0 ↔ N.Zc (sgn x z φ) j) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → (∀ t, colSide x t (N.pnt x z φ) = 0 ↔ N.Zv t) ∧ ∀ c, rowSide z c (N.pnt x z φ) = 0 ↔ N.Zu c) ∧
    (∀ i (σ σ' : Cell n m), Nb σ σ' → φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → ∀ p ∈ segment ℝ (cel x z σ) (cel x z σ'), φ i p = 0 ↔ p = (VN.cut i σ σ').pnt x z φ) ∧
    ∀ (i : κ) (σ σ' : Cell n m), Nb σ σ' → {t | (VN.cut i σ σ').Zv t}.ncard + {c | (VN.cut i σ σ').Zu c}.ncard = 3 := by
  -- zero of a cap on the edge
  have uz : ∀ i (σ σ' : Cell n m), φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → ∀ p ∈ segment ℝ (cel x z σ) (cel x z σ'), φ i p = 0 ↔ p = (VN.cut i σ σ').pnt x z φ := by
    intro i σ σ' a b p hp
    obtain ⟨s0, s1, e⟩ := par01 a b
    constructor
    · intro h
      rw [segment_eq_image_lineMap] at hp
      obtain ⟨s, -, rfl⟩ := hp
      rw [afl] at h
      have : s = φ i (cel x z σ) / (φ i (cel x z σ) - φ i (cel x z σ')) := by rw [eq_div_iff (by linarith)]; linarith
      rw [this]; rfl
    · rintro rfl; show φ i (AffineMap.lineMap _ _ _) = 0; rw [afl]; exact e
  have zc : ∀ N : VN κ n m, N.In (sgn x z φ) → ∀ j, φ j (N.pnt x z φ) = 0 ↔ N.Zc (sgn x z φ) j := by
    rintro (σ | ⟨i, σ, σ'⟩) hN j
    · exact sgn_zero.symm
    · exact (cut_mem hn hm hx hz h0 h1 hN.1 (sgn_neg.1 hN.2.1) (sgn_pos.1 hN.2.2)).2 j
  have mix : ∀ {s u v : ℝ}, 0 < s → s < 1 → 0 ≤ u → 0 ≤ v → ((1 - s) * u + s * v = 0 ↔ u = 0 ∧ v = 0) := by
    intro s u v s0 s1 hu hv
    constructor
    · intro e
      have q1 := mul_nonneg (sub_pos.2 s1).le hu; have q2 := mul_nonneg s0.le hv
      exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left (sub_pos.2 s1).ne', (mul_eq_zero.1 (by linarith)).resolve_left s0.ne'⟩
    · rintro ⟨rfl, rfl⟩; ring
  have zs : ∀ N : VN κ n m, N.In (sgn x z φ) → (∀ t, colSide x t (N.pnt x z φ) = 0 ↔ N.Zv t) ∧ ∀ c, rowSide z c (N.pnt x z φ) = 0 ↔ N.Zu c := by
    rintro (σ | ⟨i, σ, σ'⟩) hN
    · exact ⟨fun t => (side_sign hx t σ.1).2, fun c => (side_sign hz c σ.2).2⟩
    · obtain ⟨s0, s1, -⟩ := par01 (sgn_neg.1 hN.2.1) (sgn_pos.1 hN.2.2)
      constructor
      · intro t
        show colSide x t (AffineMap.lineMap _ _ _) = 0 ↔ _
        rw [afl, colSide_apply, colSide_apply]; refine (mix s0 s1 (side_sign hx t σ.1).1 (side_sign hx t σ'.1).1).trans ?_
        exact and_congr (side_sign hx t σ.1).2 (side_sign hx t σ'.1).2
      · intro c
        show rowSide z c (AffineMap.lineMap _ _ _) = 0 ↔ _
        rw [afl, rowSide_apply, rowSide_apply]; refine (mix s0 s1 (side_sign hz c σ.2).1 (side_sign hz c σ'.2).1).trans ?_
        exact and_congr (side_sign hz c σ.2).2 (side_sign hz c σ'.2).2
  -- the sides that are 0 at a cell and on an edge
  have two : ∀ {k : ℕ} (_ : 3 ≤ k) (t : Fin k), {s : Fin k | t = s ∨ t = nxt s}.ncard = 2 := by
    intro k hk t
    obtain ⟨p, hp⟩ := nxt_sur t
    have : {s : Fin k | t = s ∨ t = nxt s} = {t, p} := by
      ext s
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (nxt_inj hk (h.symm.trans hp.symm))
      · rintro (rfl | h)
        · exact Or.inl rfl
        · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hp.symm
    rw [this, Set.ncard_pair]
    intro e; rw [← e] at hp; exact (nxt_ne hk t).1 hp
  have on1 : ∀ {k : ℕ} (_ : 3 ≤ k) (t s : Fin k), ((t = s ∨ t = nxt s) ∧ (nxt t = s ∨ nxt t = nxt s)) ↔ s = t := by
    intro k hk t s
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1.symm
      · exact h1.symm
      · rw [← h2] at h1; exact absurd h1.symm (nxt_ne hk t).2
      · exact (nxt_inj hk h2).symm
    · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
  have card : ∀ (i : κ) (σ σ' : Cell n m), Nb σ σ' → {t | (VN.cut i σ σ').Zv t}.ncard + {c | (VN.cut i σ σ').Zu c}.ncard = 3 := by
    rintro i ⟨t, c⟩ ⟨t', c'⟩ h
    show {s | (t = s ∨ t = nxt s) ∧ (t' = s ∨ t' = nxt s)}.ncard + {s | (c = s ∨ c = nxt s) ∧ (c' = s ∨ c' = nxt s)}.ncard = 3
    rcases h with ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> dsimp only at e h <;> subst e h
    · simp only [and_self, two hn, on1 hm, Set.ofPred_eq_eq_singleton, Set.ncard_singleton]
    · simp only [and_self, two hn]
      simp only [and_comm (a := nxt _ = _ ∨ _), on1 hm, Set.ofPred_eq_eq_singleton, Set.ncard_singleton]
    · simp only [and_self, two hm, on1 hn, Set.ofPred_eq_eq_singleton, Set.ncard_singleton]
    · simp only [and_self, two hm]
      simp only [and_comm (a := nxt _ = _ ∨ _), on1 hn, Set.ofPred_eq_eq_singleton, Set.ncard_singleton]
  refine ⟨⟨?_, ?_, ?_⟩, zc, zs, fun i σ σ' _ => uz i σ σ', card⟩
  · rintro (σ | ⟨i, σ, σ'⟩) hN
    · refine ⟨⟨cel_mem x z σ, fun i => not_lt.1 fun h => hN i (sgn_neg.2 h)⟩, fun a ha b hb h => ?_⟩
      have h1 := corner ha.1.1 hb.1.1 (os_fst h)
      have h2 := corner ha.1.2 hb.1.2 (os_snd h)
      exact Prod.ext h1.1 h2.1
    · obtain ⟨nb, sa, sb⟩ := hN
      have mem := cut_mem hn hm hx hz h0 h1 nb (sgn_neg.1 sa) (sgn_pos.1 sb)
      have zi := (mem.2 i).2 rfl
      have sg : (VN.cut i σ σ').pnt x z φ ∈ segment ℝ (cel x z σ) (cel x z σ') := by
        obtain ⟨s0, s1, -⟩ := par01 (sgn_neg.1 sa) (sgn_pos.1 sb)
        rw [segment_eq_image_lineMap]; exact ⟨_, ⟨s0.le, s1.le⟩, rfl⟩
      refine ⟨mem.1, fun a ha b hb h => ?_⟩
      have f := edge_face hx hz nb sg ha.1 hb.1 h
      refine (uz i σ σ' (sgn_neg.1 sa) (sgn_pos.1 sb) a f.1).1 ?_
      rw [openSegment_eq_image_lineMap] at h
      obtain ⟨s, ⟨s0, s1⟩, e⟩ := h
      rw [← e, afl] at zi
      exact ((mix s0 s1 (ha.2 i) (hb.2 i)).1 zi).1
  · -- different names give different points
    have cinj : ∀ {σ τ : Cell n m}, cel x z σ = cel x z τ → σ = τ := fun h => by
      have a := congrArg (fun p : E4 => p.1.1) h; have b := congrArg (fun p : E4 => p.2.1) h
      exact Prod.ext (hx.injective a) (hz.injective b)
    have cor : ∀ {ρ σ τ : Cell n m}, cel x z ρ ∈ openSegment ℝ (cel x z σ) (cel x z τ) → ρ = σ ∧ ρ = τ := fun {ρ σ τ} h => by
      have h1 := corner (cel_mem x z σ).1 (cel_mem x z τ).1 (os_fst h)
      have h2 := corner (cel_mem x z σ).2 (cel_mem x z τ).2 (os_snd h)
      exact ⟨cinj (Prod.ext h1.1.symm h2.1.symm), cinj (Prod.ext h1.2.symm h2.2.symm)⟩
    have ends : ∀ {ρ σ τ : Cell n m}, cel x z ρ ∈ segment ℝ (cel x z σ) (cel x z τ) → ρ = σ ∨ ρ = τ := fun {ρ σ τ} h => by
      rw [← insert_endpoints_openSegment] at h
      rcases h with e | e | e
      · exact Or.inl (cinj e)
      · exact Or.inr (cinj e)
      · exact Or.inl (cor e).1
    have os : ∀ {i} {σ σ' : Cell n m}, φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → (VN.cut i σ σ').pnt x z φ ∈ openSegment ℝ (cel x z σ) (cel x z σ') := fun {i σ σ'} a b => by
      obtain ⟨s0, s1, -⟩ := par01 a b
      rw [openSegment_eq_image_lineMap]; exact ⟨_, ⟨s0, s1⟩, rfl⟩
    have cc : ∀ {ρ : Cell n m} {i} {σ σ' : Cell n m}, φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → cel x z ρ ≠ (VN.cut i σ σ').pnt x z φ := fun {ρ i σ σ'} a b h => by
      have := os a b
      rw [← h] at this
      obtain ⟨u, v⟩ := cor this
      rw [← u] at a; rw [← v] at b; exact lt_asymm a b
    rintro (ρ | ⟨i, σ, σ'⟩) hN (τ | ⟨j, τ, τ'⟩) hN' h
    · exact congrArg VN.cell (cinj h)
    · exact absurd h (cc (sgn_neg.1 hN'.2.1) (sgn_pos.1 hN'.2.2))
    · exact absurd h.symm (cc (sgn_neg.1 hN.2.1) (sgn_pos.1 hN.2.2))
    · have ij : i = j := by
        have := (zc (.cut i σ σ') hN i).2 rfl
        rw [h] at this
        exact (zc (.cut j τ τ') hN' i).1 this
      subst ij
      obtain ⟨-, a, b⟩ := hN
      obtain ⟨nb, a', b'⟩ := hN'
      rw [sgn_neg] at a a'; rw [sgn_pos] at b b'
      have o1 := os a b
      rw [h] at o1
      obtain ⟨u, v⟩ := edge_face hx hz nb (openSegment_subset_segment ℝ _ _ (os a' b')) (cel_mem x z σ) (cel_mem x z σ') o1
      have e1 : σ = τ := (ends u).resolve_right fun e => by rw [e] at a; exact lt_asymm a b'
      have e2 : σ' = τ' := (ends v).resolve_left fun e => by rw [e] at b; exact lt_asymm a' b
      rw [e1, e2]
  · intro p hp
    rcases edge_or_wide hn hm hx hz hp.1.1 with ⟨σ, σ', nb, sg⟩ | w
    swap
    · exact absurd w (not_wide hn hm hx hz h0 h1 hp)
    rw [← insert_endpoints_openSegment] at sg
    have cellcase : ∀ σ : Cell n m, p = cel x z σ → p ∈ VN.pnt x z φ '' {N | N.In (sgn x z φ)} := by
      rintro σ rfl
      exact ⟨.cell σ, fun i h => not_lt.2 (hp.1.2 i) (sgn_neg.1 h), rfl⟩
    rcases sg with e | e | sg
    · exact cellcase _ e
    · exact cellcase _ e
    have sg' := openSegment_subset_segment ℝ _ _ sg
    -- a cap that is 0 at p and not constant
    obtain ⟨i, hi, ne⟩ : ∃ i, φ i p = 0 ∧ φ i (cel x z σ) ≠ φ i (cel x z σ') := by
      by_contra k
      push Not at k
      have dz : ∀ i, φ i p = 0 → (φ i).linear (cel x z σ' - cel x z σ) = 0 := by
        intro i hi
        have := (φ i).linear_apply_vsub (cel x z σ') (cel x z σ)
        rw [vsub_eq_sub, vsub_eq_sub, k i hi, sub_self] at this
        exact this
      obtain ⟨ε, e0, h⟩ := seg_free sg 1
      obtain ⟨ε', e0', h'⟩ := small hp.1.2 dz
      rw [one_smul] at h
      have m0 : 0 < min ε ε' := lt_min e0 e0'
      have q : ∀ s : ℝ, |s| ≤ min ε ε' → p + s • (cel x z σ' - cel x z σ) ∈ Qp x z φ := fun s hs =>
        ⟨(prod_convex x z).segment_subset (cel_mem x z σ) (cel_mem x z σ') (h s (hs.trans (min_le_left _ _))), h' s (hs.trans (min_le_right _ _))⟩
      have := ext_dir hp m0 (q _ (by rw [abs_of_pos m0])) (q _ (by rw [abs_neg, abs_of_pos m0]))
      have e := (sub_eq_zero.1 this).symm
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      rcases nb with ⟨a, b | b⟩ | ⟨a, b | b⟩
      · exact pt_ne hz (by rw [b]; exact (nxt_ne hm _).1.symm) e2
      · exact pt_ne hz (by rw [b]; exact (nxt_ne hm _).1) e2
      · exact pt_ne hx (by rw [b]; exact (nxt_ne hn _).1.symm) e1
      · exact pt_ne hx (by rw [b]; exact (nxt_ne hn _).1) e1
    have k := sg
    rw [openSegment_eq_image_lineMap] at k
    obtain ⟨s, ⟨s0, s1⟩, e⟩ := k
    have zi := hi
    rw [← e, afl] at zi
    rcases lt_or_ge (φ i (cel x z σ)) 0 with a | a
    · have b : 0 < φ i (cel x z σ') := by
        by_contra b; push Not at b
        nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 s1) a, mul_nonneg s0.le (neg_nonneg.2 b)]
      exact ⟨.cut i σ σ', ⟨nb, sgn_neg.2 a, sgn_pos.2 b⟩, ((uz i σ σ' a b p sg').1 hi).symm⟩
    · have b : φ i (cel x z σ') < 0 := by
        by_contra b; push Not at b
        obtain ⟨u, v⟩ := (mix s0 s1 a b).1 zi
        exact ne (u.trans v.symm)
      have a' : 0 < φ i (cel x z σ) := by
        by_contra a'
        have : φ i (cel x z σ) = 0 := le_antisymm (not_lt.1 a') a
        rw [this] at zi
        nlinarith [mul_neg_of_pos_of_neg s0 b]
      rw [segment_symm] at sg'
      exact ⟨.cut i σ' σ, ⟨nb_symm nb, sgn_neg.2 b, sgn_pos.2 a'⟩, ((uz i σ' σ b a' p sg').1 hi).symm⟩

/-- SOURCE: the last sentence of step st:lattice: "So the list of all vertices, with the functions that are 0 there, depends only on the
signs of the caps at the cells."
HAND PROOF.  The two sets of vertices are in bijection with the same set of names, and the functions that are 0 are read from the name and the table.
FIDELITY.  Two systems with the same numbers of columns, rows and caps and with the same signs of the caps at the cells: the vertices correspond, and at
corresponding vertices the same caps, sides of A and sides of B are 0. -/
theorem st_lattice_same [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) {x' : Fin n → ℝ} {z' : Fin m → ℝ} {φ' : κ → E4 →ᵃ[ℝ] ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hx' : StrictMono x') (hz' : StrictMono z') (h0 : S0 x z φ) (h1 : S1 x z φ) (h0' : S0 x' z' φ') (h1' : S1 x' z' φ') (same : sgn x z φ = sgn x' z' φ') :
    ∃ e : extremePoints ℝ (Qp x z φ) ≃ extremePoints ℝ (Qp x' z' φ'), ∀ p, (∀ j, φ j p.1 = 0 ↔ φ' j (e p).1 = 0) ∧
      (∀ t, colSide x t p.1 = 0 ↔ colSide x' t (e p).1 = 0) ∧ ∀ c, rowSide z c p.1 = 0 ↔ rowSide z' c (e p).1 = 0 := by
  obtain ⟨b, zc, zs, -⟩ := st_lattice hn hm hx hz h0 h1
  obtain ⟨b', zc', zs', -⟩ := st_lattice hn hm hx' hz' h0' h1'
  rw [← same] at b' zc' zs'
  refine ⟨(b.equiv _).symm.trans (b'.equiv _), fun p => ?_⟩
  obtain ⟨N, rfl⟩ := (b.equiv _).surjective p
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨fun j => (zc _ N.2 j).trans (zc' _ N.2 j).symm, fun t => ((zs _ N.2).1 t).trans ((zs' _ N.2).1 t).symm, fun c => ((zs _ N.2).2 c).trans ((zs' _ N.2).2 c).symm⟩

end lattice

end PL.M1
