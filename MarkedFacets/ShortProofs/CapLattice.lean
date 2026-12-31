/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CapLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. A is the convex polygon with the corners (x_i, x_i²) for the columns x_i, and B the one with the corners (z_j, z_j²) for the rows z_j. The
cells are the vertices of A × B, and two cells are neighbours if they are the ends of an edge of A × B. 𝒞 is a finite set of caps with (S0): at a cell
in the hole of one cap all other caps are positive, and (S1): cells in the holes of two different caps are never neighbours. Then the vertices of Q,
the set of the points of A × B at which all caps are non-negative, are (a) the cells at which no cap is negative, and (b) for each cap φ and each pair
of neighbours c, c' with φ(c) < 0 < φ(c') the zero of φ on the edge cc'. At the vertices in (b) exactly φ and three sides are 0. So the list of the
vertices with their zeros depends only on the signs of the caps at the cells.

Two caps are not negative together. Suppose that two different caps are negative at a point of A × B, and take such a point on a face Ξ of least
dimension. If dim Ξ ≥ 2, there is a direction in Ξ along which the one cap is constant and the other does not increase. Move in this direction to the
relative boundary of Ξ. Both caps are still negative, against the choice of Ξ. If dim Ξ = 0, the point is a cell in two holes, against (S0). If dim Ξ
= 1, each of the two caps is affine on the edge and is negative at one of its ends. If it is the same end, this is against (S0), and if the ends are
different, against (S1).

Vertices. Let p ∈ Q, and let Ξ be the smallest face of A × B that contains p. Look at the linear parts on Ξ of the caps that are 0 at p. If two of
them were independent, there would be a direction in which both decrease, and near p both caps would be negative. So their rank is at most 1. The
directions in Ξ in which these linear parts are 0 are exactly those in which one can move from p a little both ways inside Q. So p is a vertex of Q if
and only if the rank equals dim Ξ. So dim Ξ is 0 or 1. If it is 0, p is a cell at which no cap is negative. If it is 1, p is on an edge, and some cap
is 0 at p and not constant on the edge, so it is negative at one end and positive at the other.

The crossings. Let φ(c) < 0 < φ(c') for neighbours c, c'. Every other cap is positive at c by (S0), and non-negative at c' by (S1). So it is positive
at all inner points of the edge. So the zero of φ on the edge is in Q, and it is a vertex. The caps that are 0 there are φ alone, and the sides that
are 0 are the three sides that are 0 on the edge.

=== STATEMENTS
* st_lattice_names : for at least three columns and three rows, any increasing numbers x and z, and finitely many affine functions φ on R^4 with (S0)
  and (S1): names, which are read from the signs of the caps at the cells, are in bijection with the extreme points of Q; at each vertex a cap or a
  side is 0 exactly if the name says so; for neighbours with φ < 0 at the one and φ > 0 at the other the zero of φ on the edge is the named point, and
  it is the only one; and at such a point exactly three sides are 0.
* st_lattice_same : two such data with the same signs at all cells have a bijection between their vertices that keeps the zeros of all caps and of all
  sides.
Together these are the statement of the paper. Differences: the caps are any affine functions, the condition on the signs of their coefficients is not
needed; "neighbours" is cyclic; the face of least dimension is taken as a point with a largest set of sides that are 0. No hypothesis is added.
* disjoint_holes : the first paragraph of the proof, that two different caps are never negative at one point of A × B.
-/

open Set PL.M1

namespace MarkedFacetsShort.CapLattice

variable {n m : ℕ} {κ : Type*} {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}

/-- the sides of `A × B` -/
noncomputable def sd (x : Fin n → ℝ) (z : Fin m → ℝ) : Fin n ⊕ Fin m → E4 →ᵃ[ℝ] ℝ := Sum.elim (colSide x) (rowSide z)

theorem mem_iff_sd (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) {p : E4} : p ∈ poly x ×ˢ poly z ↔ ∀ k, 0 ≤ sd x z k p := by
  constructor
  · rintro ⟨h1, h2⟩ (t | c)
    exacts [side_nonneg hx t h1, side_nonneg hz c h2]
  · intro h
    exact ⟨hrep hn hx fun t => h (.inl t), hrep hm hz fun c => h (.inr c)⟩

/-- the descent: if two free directions exist, move along a level line of one cap, so that the other does not increase, to a smaller face (more sides are 0) -/
theorem descend (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) {i j : κ} {p : E4} (hp : p ∈ poly x ×ˢ poly z) (w : Wide (poly x ×ˢ poly z) p) :
    ∃ q ∈ poly x ×ˢ poly z, φ i q = φ i p ∧ φ j q ≤ φ j p ∧ {k | sd x z k p = 0} ⊂ {k | sd x z k q = 0} := by
  obtain ⟨d1, d2, li, fr⟩ := w
  -- a level direction of φ i in the face, along which φ j does not increase
  obtain ⟨d, d0, di, dj, ε, e0, hd⟩ : ∃ d : E4, d ≠ 0 ∧ (φ i).linear d = 0 ∧ (φ j).linear d ≤ 0 ∧ ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → p + s • d ∈ poly x ×ˢ poly z := by
    obtain ⟨a, b, ne, k⟩ := ker_dir li (φ i).linear
    obtain ⟨ε, e0, h⟩ := fr a b
    rcases le_total ((φ j).linear (a • d1 + b • d2)) 0 with q | q
    · exact ⟨_, ne, k, q, ε, e0, h⟩
    · refine ⟨-(a • d1 + b • d2), neg_ne_zero.2 ne, by rw [map_neg, k, neg_zero], by rw [map_neg]; linarith, ε, e0, fun s hs => ?_⟩
      have := h (-s) (by rwa [abs_neg])
      rwa [neg_smul, ← smul_neg] at this
  have P := @mem_iff_sd n m x z hn hm hx hz
  -- the sides that are 0 at p stay 0
  have st : ∀ k, sd x z k p = 0 → (sd x z k).linear d = 0 := fun k hk => by
    have h1 := P.1 (hd ε (by rw [abs_of_pos e0])) k
    have h2 := P.1 (hd (-ε) (by rw [abs_neg, abs_of_pos e0])) k
    rw [afd, hk] at h1 h2
    nlinarith
  -- the ray leaves the compact set, so some side decreases
  obtain ⟨k0, hk0⟩ : ∃ k, (sd x z k).linear d < 0 := by
    by_contra q
    push Not at q
    obtain ⟨C, hC⟩ := (prod_compact x z).isBounded.exists_norm_le
    have dn : 0 < ‖d‖ := norm_pos_iff.2 d0
    have C0 : 0 ≤ C := (norm_nonneg p).trans (hC p hp)
    have s0 : 0 ≤ (‖p‖ + C + 1) / ‖d‖ := by positivity
    have := hC (p + ((‖p‖ + C + 1) / ‖d‖) • d) (P.2 fun k => by rw [afd]; have := P.1 hp k; have := mul_nonneg s0 (q k); linarith)
    have t := norm_sub_le (p + ((‖p‖ + C + 1) / ‖d‖) • d) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0, div_mul_cancel₀ _ dn.ne'] at t
    linarith
  classical
  obtain ⟨k1, h1, mn⟩ := (Finset.univ.filter fun k => (sd x z k).linear d < 0).exists_min_image (fun k => sd x z k p / -(sd x z k).linear d) ⟨k0, by simp [hk0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 mn
  have p1 : 0 < sd x z k1 p := lt_of_le_of_ne (P.1 hp k1) fun e => h1.ne (st k1 e.symm)
  obtain ⟨t, ht⟩ : ∃ t, t = sd x z k1 p / -(sd x z k1).linear d := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos p1 (by linarith)
  have z1 : sd x z k1 (p + t • d) = 0 := by rw [afd, ht]; field_simp [h1.ne]; ring
  refine ⟨p + t • d, P.2 fun k => ?_, by rw [afd, di, mul_zero, add_zero], by rw [afd]; nlinarith, fun k hk => ?_, fun h => ?_⟩
  · rw [afd]
    rcases lt_or_ge ((sd x z k).linear d) 0 with q | q
    · have := mn k q
      rw [← ht, le_div_iff₀ (by linarith)] at this; linarith
    · have := P.1 hp k; have := mul_nonneg t0.le q; linarith
  · show sd x z k (p + t • d) = 0
    rw [afd, st k hk, mul_zero, add_zero]; exact hk
  · exact p1.ne' (h z1)

/-- NO TWO DISTINCT CAPS ARE NEGATIVE TOGETHER in `A × B`: take a face of least dimension (most sides 0) where this occurs; it is a cell or an edge, against (S0) or (S1) -/
theorem disjoint_holes (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) {i j : κ} (ij : i ≠ j) {p : E4} (hp : p ∈ poly x ×ˢ poly z) :
    ¬ (φ i p < 0 ∧ φ j p < 0) := by
  intro neg
  obtain ⟨Z, ⟨q, qP, ⟨ai, bj⟩, rfl⟩, mx⟩ : ∃ Z, Maximal (· ∈ {Z | ∃ q ∈ poly x ×ˢ poly z, (φ i q < 0 ∧ φ j q < 0) ∧ {k | sd x z k q = 0} = Z}) Z :=
    (Set.toFinite _).exists_maximal ⟨_, p, hp, neg, rfl⟩
  rcases edge_or_wide hn hm hx hz qP with ⟨σ, σ', nb, sg⟩ | w
  · -- in dimension at most 1 each cap is negative at an end
    rw [segment_eq_image_lineMap] at sg
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := sg
    rw [afl] at ai bj
    have pick : ∀ {u v : ℝ}, (1 - s) * u + s * v < 0 → u < 0 ∨ v < 0 := fun {u v} h => by
      by_contra k; push Not at k; nlinarith [mul_nonneg (sub_nonneg.2 s1) k.1, mul_nonneg s0 k.2]
    rcases pick ai with u | u <;> rcases pick bj with w | w
    · exact absurd (h0 i j ij _ u) (not_lt.2 w.le)
    · exact h1 i j ij _ _ u w nb
    · exact h1 i j ij _ _ u w (nb_symm nb)
    · exact absurd (h0 i j ij _ u) (not_lt.2 w.le)
  · obtain ⟨q', q'P, e1, e2, lt⟩ := descend (φ := φ) (i := i) (j := j) hn hm hx hz qP w
    exact lt.2 (mx ⟨q', q'P, ⟨by rw [e1]; exact ai, by linarith⟩, rfl⟩ lt.1)

/-- the rank bound: the linear parts of the caps that are 0 at `p` have rank at most one, because two independent ones could decrease together; so a vertex has no two free directions -/
theorem rank_bound [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) {p : E4} (hp : p ∈ extremePoints ℝ (Qp x z φ)) :
    ¬ Wide (poly x ×ˢ poly z) p := by
  rintro ⟨d1, d2, li, fr⟩
  -- every 2 x 2 minor on the two directions is 0
  have mnr : ∀ i j, φ i p = 0 → φ j p = 0 → (φ i).linear d1 * (φ j).linear d2 - (φ i).linear d2 * (φ j).linear d1 = 0 := by
    intro i j hi hj
    by_cases ij : i = j
    · subst ij; ring
    by_contra D
    generalize ha : (φ i).linear d1 = a at *
    generalize hb : (φ i).linear d2 = b at *
    generalize hc : (φ j).linear d1 = c at *
    generalize he : (φ j).linear d2 = e at *
    obtain ⟨ε, e0, h⟩ := fr ((b - e) / (a * e - b * c)) ((c - a) / (a * e - b * c))
    refine disjoint_holes hn hm hx hz h0 h1 ij (h ε (by rw [abs_of_pos e0])) ⟨?_, ?_⟩
    · rw [afd, hi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb,
        show (b - e) / (a * e - b * c) * a + (c - a) / (a * e - b * c) * b = -1 by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff D]; ring]
      linarith
    · rw [afd, hj, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc, he,
        show (b - e) / (a * e - b * c) * c + (c - a) / (a * e - b * c) * e = -1 by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff D]; ring]
      linarith
  -- so the common kernel is not 0
  obtain ⟨a, b, ne, zr⟩ : ∃ a b : ℝ, a • d1 + b • d2 ≠ 0 ∧ ∀ i, φ i p = 0 → (φ i).linear (a • d1 + b • d2) = 0 := by
    by_cases tr : ∃ i, φ i p = 0 ∧ ¬ ((φ i).linear d1 = 0 ∧ (φ i).linear d2 = 0)
    · obtain ⟨i, hi, ti⟩ := tr
      refine ⟨(φ i).linear d2, -(φ i).linear d1, fun e => ti ?_, fun j hj => ?_⟩
      · obtain ⟨u, v⟩ := li _ _ e
        exact ⟨neg_eq_zero.1 v, u⟩
      · have := mnr i j hi hj
        simp only [map_add, map_smul, smul_eq_mul]; linarith
    · push Not at tr
      exact ⟨1, 0, fun e => one_ne_zero (li _ _ e).1, fun i hi => by simp [(tr i hi).1]⟩
  -- small moves both ways in Q
  obtain ⟨ε, e0, h⟩ := fr a b
  generalize a • d1 + b • d2 = d at *
  obtain ⟨ε', e0', h'⟩ := small hp.1.2 zr
  have m0 : 0 < min ε ε' := lt_min e0 e0'
  have q : ∀ s : ℝ, |s| ≤ min ε ε' → p + s • d ∈ Qp x z φ := fun s hs => ⟨h s (hs.trans (min_le_left _ _)), h' s (hs.trans (min_le_right _ _))⟩
  exact ne (ext_dir hp m0 (q _ (by rw [abs_of_pos m0])) (q _ (by rw [abs_neg, abs_of_pos m0])))

/-- every crossing is feasible: another cap is positive at `c` by (S0) and non-negative at `c'` by (S1), hence positive inside the edge -/
theorem cut_inside (h0 : S0 x z φ) (h1 : S1 x z φ) (_hx : StrictMono x) (_hz : StrictMono z) {i : κ} {σ σ' : Cell n m} (nb : Nb σ σ')
    (a : φ i (cel x z σ) < 0) (b : 0 < φ i (cel x z σ')) : (VN.cut i σ σ').pnt x z φ ∈ Qp x z φ ∧ ∀ j, φ j ((VN.cut i σ σ').pnt x z φ) = 0 ↔ j = i := by
  obtain ⟨s0, s1, e⟩ := par01 a b
  have zi : φ i ((VN.cut i σ σ').pnt x z φ) = 0 := by show φ i (AffineMap.lineMap _ _ _) = 0; rw [afl]; exact e
  have ps : ∀ j, j ≠ i → 0 < φ j ((VN.cut i σ σ').pnt x z φ) := fun j ji => by
    have p := h0 i j ji.symm σ a
    have q : 0 ≤ φ j (cel x z σ') := not_lt.1 fun k => h1 i j ji.symm σ σ' a k nb
    show 0 < φ j (AffineMap.lineMap _ _ _)
    rw [afl]
    have := mul_pos (sub_pos.2 s1) p; have := mul_nonneg s0.le q
    linarith
  refine ⟨⟨(prod_convex x z).segment_subset (cel_mem x z σ) (cel_mem x z σ') (by rw [segment_eq_image_lineMap]; exact ⟨_, ⟨s0.le, s1.le⟩, rfl⟩), fun j => ?_⟩, fun j => ⟨fun h => ?_, fun h => h ▸ zi⟩⟩
  · by_cases ji : j = i
    · rw [ji, zi]
    · exact (ps j ji).le
  · by_contra ji
    exact (ps j ji).ne' h

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_lattice_names [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) :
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
    · exact (cut_inside h0 h1 hx hz hN.1 (sgn_neg.1 hN.2.1) (sgn_pos.1 hN.2.2)).2 j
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
      have mem := cut_inside h0 h1 hx hz nb (sgn_neg.1 sa) (sgn_pos.1 sb)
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
    · exact absurd w (rank_bound hn hm hx hz h0 h1 hp)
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

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_lattice_same [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) {x' : Fin n → ℝ} {z' : Fin m → ℝ} {φ' : κ → E4 →ᵃ[ℝ] ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hx' : StrictMono x') (hz' : StrictMono z') (h0 : S0 x z φ) (h1 : S1 x z φ) (h0' : S0 x' z' φ') (h1' : S1 x' z' φ') (same : sgn x z φ = sgn x' z' φ') :
    ∃ e : extremePoints ℝ (Qp x z φ) ≃ extremePoints ℝ (Qp x' z' φ'), ∀ p, (∀ j, φ j p.1 = 0 ↔ φ' j (e p).1 = 0) ∧
      (∀ t, colSide x t p.1 = 0 ↔ colSide x' t (e p).1 = 0) ∧ ∀ c, rowSide z c p.1 = 0 ↔ rowSide z' c (e p).1 = 0 := by
  obtain ⟨b, zc, zs, -⟩ := st_lattice_names hn hm hx hz h0 h1
  obtain ⟨b', zc', zs', -⟩ := st_lattice_names hn hm hx' hz' h0' h1'
  rw [← same] at b' zc' zs'
  refine ⟨(b.equiv _).symm.trans (b'.equiv _), fun p => ?_⟩
  obtain ⟨N, rfl⟩ := (b.equiv _).surjective p
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨fun j => (zc _ N.2 j).trans (zc' _ N.2 j).symm, fun t => ((zs _ N.2).1 t).trans ((zs' _ N.2).1 t).symm, fun c => ((zs _ N.2).2 c).trans ((zs' _ N.2).2 c).symm⟩

end MarkedFacetsShort.CapLattice
