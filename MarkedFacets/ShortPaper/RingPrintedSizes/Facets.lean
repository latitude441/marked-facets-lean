/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Values

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# The facet forms over a ring with points

=== SOURCE
Section A.10, proof of (R2), "the forms of the facets": the facets of the polytope are (a) the valid cells σ, with the form ev_σ, and (b) the zeros of a cap on an edge of the grid, with the form φ(σ')ev_σ - φ(σ)ev_σ', where σ, σ' are neighbours and the cap φ has different signs there. The values of these forms at the vectors of a solution over the ring are 0 at the incidences and positive at the points off them.

=== HAND PROOF
Let z be a solution over (A, Ω), and x_v(z) in A^5 the vectors of the sides and of the caps at z.
(1) `cell_sign`: at each point p of Ω the value of the form of the cell (t, r) at x_v has the same sign as at one fixed real solution v₀: for a side this is a statement on the order of the numbers t; for a cap the signs of all caps at all cells are the same for all real solutions. If the sign is 0, the value is 0 in A (`cellR`), by `rimR` for the caps.
(2) `liftR`: over ℝ an extreme form is (a) the form of a cell, or (b) (1 - θ) ev_σ + θ ev_σ' for neighbours σ, σ' and a cap c with (1 - θ) c(σ) + θ c(σ') = 0, c(σ) ≠ c(σ'). In (b) the values c(σ), c(σ') have different signs, so c(σ) - c(σ') is a unit of A and θ = c(σ) / (c(σ) - c(σ')) is an element of A between 0 and 1 at each point. The form over A is 0 at the cap c. At all other vectors both terms are ≥ 0 at v₀, because the hole of a cap has no other hole or rim beside it; so the sum is 0 only if both terms are 0, and else it is positive at each point.
(3) `facetR`: each facet is the zero set of an extreme form, because each form that is ≥ 0 on the vectors is a sum of extreme ones.

=== STATEMENTS
`xR`, `xR_res`, `cell_sign`, `liftR`, **`facetR`**.
FIDELITY. `xR E N z` are the vectors of the polytope at z: the sides of the polygon with the vertices (c, c^2) for the columns c, the sides of the second polygon, and the caps. `facetR` is for each facet Z of the polytope of v₀: a form over A that is 0 at x_v for v in Z and positive at each point for v not in Z.
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed)

section engine

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- a side over A at a cell -/
theorem sideR_zero {n : ℕ} (f : ℕ → A) {i t : ℕ} (hc : t = i ∨ t = i + 1 ∨ (t = 0 ∧ i + 1 = n)) (ht : t < n) :
    sideA n f i 0 + f t * sideA n f i 1 + f t ^ 2 * sideA n f i 2 = 0 := by
  unfold sideA
  by_cases q : i + 1 < n
  · simp only [q, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hc with rfl | rfl | ⟨-, k⟩
    · ring
    · ring
    · omega
  · simp only [q, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hc with rfl | rfl | ⟨rfl, -⟩
    · ring
    · omega
    · ring

/-- the data over A and the real data at the points and at one base point -/
structure GridR {κ : Type} (Ω : Set (A →+* ℝ)) (n m : ℕ) (f g : ℕ → A) (E : κ → Fin 5 → A) (f0 g0 : ℕ → ℝ) (E0 : κ → Ell) : Prop where
  base : Grid n m f0 g0 E0
  rim : ∀ c t r, t < n → r < m → (E0 c).F (f0 t) (g0 r) = 0 → tR (f t) (g r) ⬝ᵥ E c = 0
  at_ : ∀ p ∈ Ω, ∃ (f1 g1 : ℕ → ℝ) (E1 : κ → Ell), Grid n m f1 g1 E1 ∧ Same n m f0 g0 f1 g1 E0 E1 ∧ (∀ t, t < n → p (f t) = f1 t) ∧ (∀ r, r < m → p (g r) = g1 r) ∧ ∀ c j, p (E c j) = (E1 c).vec j

variable {κ : Type} {n m : ℕ} [NeZero n] [NeZero m] {f g : ℕ → A} {E : κ → Fin 5 → A} {f0 g0 : ℕ → ℝ} {E0 : κ → Ell}

theorem p_side {n : ℕ} [NeZero n] {f : ℕ → A} {f1 : ℕ → ℝ} {p : A →+* ℝ} (h : ∀ t, t < n → p (f t) = f1 t) {t : ℕ} (ht : t < n) (k : Fin 3) : p (sideA n f t k) = side n f1 t k := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold sideA side
  split_ifs with q
  · fin_cases k <;> simp [h _ ht, h _ q]
  · fin_cases k <;> simp [h _ ht, h _ n0]

/-- the vectors at a point -/
theorem p_gvec {f1 g1 : ℕ → ℝ} {E1 : κ → Ell} {p : A →+* ℝ} (h1 : ∀ t, t < n → p (f t) = f1 t) (h2 : ∀ r, r < m → p (g r) = g1 r) (h3 : ∀ c j, p (E c j) = (E1 c).vec j) (v : ZMod n ⊕ ZMod m ⊕ κ) (j : Fin 5) :
    p (gvecA n m f g E v j) = gvec n m f1 g1 E1 v j := by
  rcases v with t | r | c
  · fin_cases j <;> simp [gvecA, gvec, p_side h1 (ZMod.val_lt t)]
  · fin_cases j <;> simp [gvecA, gvec, p_side h2 (ZMod.val_lt r)]
  · exact h3 c j

theorem p_tR (p : A →+* ℝ) (a b : A) (x : Fin 5 → A) : p (tR a b ⬝ᵥ x) = T (pt (p a)) (pt (p b)) fun j => p (x j) := by
  rw [tR_dot]; simp [T, pt]

/-- AT A CELL THE FORM OVER A IS 0 AT ALL VECTORS WHERE THE REAL FORM IS 0 -/
theorem cellR (G : GridR Ω n m f g E f0 g0 E0) {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m ⊕ κ)
    (h : T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) = 0) : tR (f t) (g r) ⬝ᵥ gvecA n m f g E v = 0 := by
  rcases v with i | j | c
  · rw [T_A] at h
    have := sideR_zero f ((sv_pt G.base.hf G.base.hn (ZMod.val_lt i) ht).2.1 h) ht
    rw [tR_dot]
    simp only [gvecA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination this
  · rw [T_B] at h
    have := sideR_zero g ((sv_pt G.base.hg G.base.hm (ZMod.val_lt j) hr).2.1 h) hr
    rw [tR_dot]
    simp only [gvecA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination this
  · rw [T_C, T_vec] at h
    exact G.rim c t r ht hr h

/-- THE SIGN OF THE VALUE OF A CELL AT A VECTOR IS THE SAME AT ALL POINTS -/
theorem cell_sign (G : GridR Ω n m f g E f0 g0 E0) {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m ⊕ κ) {p : A →+* ℝ} (hp : p ∈ Ω) :
    (T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) < 0 ↔ p (tR (f t) (g r) ⬝ᵥ gvecA n m f g E v) < 0) ∧
      (T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) = 0 ↔ p (tR (f t) (g r) ⬝ᵥ gvecA n m f g E v) = 0) := by
  obtain ⟨f1, g1, E1, G1, S, h1, h2, h3⟩ := G.at_ p hp
  have e : p (tR (f t) (g r) ⬝ᵥ gvecA n m f g E v) = T (pt (f1 t)) (pt (g1 r)) (gvec n m f1 g1 E1 v) := by
    rw [p_tR, h1 t ht, h2 r hr]; congr 1; funext j; exact p_gvec h1 h2 h3 v j
  rw [e]
  rcases v with i | j | c
  · rw [T_A, T_A]
    have a := sv_pt G.base.hf G.base.hn (ZMod.val_lt i) ht
    have b := sv_pt G1.hf G1.hn (ZMod.val_lt i) ht
    exact ⟨iff_of_false (not_lt.2 a.1) (not_lt.2 b.1), a.2.trans b.2.symm⟩
  · rw [T_B, T_B]
    have a := sv_pt G.base.hg G.base.hm (ZMod.val_lt j) hr
    have b := sv_pt G1.hg G1.hm (ZMod.val_lt j) hr
    exact ⟨iff_of_false (not_lt.2 a.1) (not_lt.2 b.1), a.2.trans b.2.symm⟩
  · rw [T_C, T_C, T_vec, T_vec]
    exact S c t r ht hr

theorem cell_nn (G : GridR Ω n m f g E f0 g0 E0) {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m ⊕ κ) {p : A →+* ℝ} (hp : p ∈ Ω)
    (h : 0 ≤ T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v)) : 0 ≤ p (tR (f t) (g r) ⬝ᵥ gvecA n m f g E v) :=
  not_lt.1 fun k => not_lt.2 h ((cell_sign G ht hr v hp).1.2 k)

theorem cell_pos (G : GridR Ω n m f g E f0 g0 E0) {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m ⊕ κ) {p : A →+* ℝ} (hp : p ∈ Ω)
    (h : 0 < T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v)) : 0 < p (tR (f t) (g r) ⬝ᵥ gvecA n m f g E v) :=
  lt_of_le_of_ne (cell_nn G ht hr v hp h.le) fun k => h.ne' ((cell_sign G ht hr v hp).2.2 k.symm)

/-- EACH EXTREME FORM HAS A FORM OVER A WITH THE SAME ZEROS THAT IS POSITIVE AT THE POINTS OFF THEM -/
theorem liftR (H : RealPointed A Ω) (G : GridR Ω n m f g E f0 g0 E0) (φ : Dual ℝ (Fin 5 → ℝ)) (h0 : φ ≠ 0) (h : ∀ v, 0 ≤ φ (gvec n m f0 g0 E0 v))
    (hr : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, φ (gvec n m f0 g0 E0 v) = 0 → D (gvec n m f0 g0 E0 v) = 0) → ∃ c : ℝ, D = c • φ) :
    ∃ w : Fin 5 → A, (∀ v, φ (gvec n m f0 g0 E0 v) = 0 → w ⬝ᵥ gvecA n m f g E v = 0) ∧ ∀ v, φ (gvec n m f0 g0 E0 v) ≠ 0 → ∀ p ∈ Ω, 0 < p (w ⬝ᵥ gvecA n m f g E v) := by
  have G0 := G.base
  obtain ⟨k, p, q, k0, e⟩ := norm_form G0 h0 h
  have val : ∀ x, φ x = k * T p q x := fun v => by rw [e]; rfl
  have nn : ∀ v, 0 ≤ T p q (gvec n m f0 g0 E0 v) := fun v => nonneg_of_mul_nonneg_right (by rw [← val]; exact h v) k0
  have z : ∀ v, φ (gvec n m f0 g0 E0 v) = 0 ↔ T p q (gvec n m f0 g0 E0 v) = 0 := fun v => by rw [val, mul_eq_zero]; exact ⟨fun x => x.resolve_left k0.ne', Or.inr⟩
  have hp : PG n f0 p := fun t ht => by have := nn (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
  have hq : PG m g0 q := fun t ht => by have := nn (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
  have rk : Rk n m f0 g0 E0 p q := by
    intro D hD
    obtain ⟨c, hc⟩ := hr D fun v x => hD v ((z v).1 x)
    exact ⟨c * k, by rw [hc, e, smul_smul]⟩
  simp only [ne_eq, z]
  rcases extreme G0 hp hq rk with ⟨t, r, ht, hr', ep, eq⟩ | ⟨t, r, t', r', θ, c, ht, hr', ht', hr'', h1, h2, h3, h4, h5, t0, t1, ex, e0, ne⟩
  · refine ⟨tR (f t) (g r), fun v hv => ?_, fun v hv p' hp' => ?_⟩
    · rw [ep, eq] at hv; exact cellR G ht hr' v hv
    · have := nn v
      rw [ep, eq] at hv this
      exact cell_pos G ht hr' v hp' (lt_of_le_of_ne this (Ne.symm hv))
  · -- the values of the cap c at the two cells
    set x1 := (E0 c).F (f0 t) (g0 r) with hx1
    set x2 := (E0 c).F (f0 t') (g0 r') with hx2
    set a1 := tR (f t) (g r) ⬝ᵥ E c with ha1
    set a2 := tR (f t') (g r') ⬝ᵥ E c with ha2
    have s1 : ∀ p ∈ Ω, (x1 < 0 ↔ p a1 < 0) ∧ (x1 = 0 ↔ p a1 = 0) := fun p hp => by
      have := cell_sign G ht hr' (.inr (.inr c)) hp
      rw [T_C, T_vec] at this; exact this
    have s2 : ∀ p ∈ Ω, (x2 < 0 ↔ p a2 < 0) ∧ (x2 = 0 ↔ p a2 = 0) := fun p hp => by
      have := cell_sign G ht' hr'' (.inr (.inr c)) hp
      rw [T_C, T_vec] at this; exact this
    have θ1 : 0 < 1 - θ := by linarith
    have opp : (x1 < 0 ∧ 0 < x2) ∨ (0 < x1 ∧ x2 < 0) := by
      rcases lt_trichotomy x1 0 with x | x | x
      · refine Or.inl ⟨x, ?_⟩
        by_contra k
        have := mul_pos_of_neg_of_neg (neg_lt_zero.2 θ1) x
        have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 t0.le) (not_lt.1 k)
        linarith
      · rw [x, mul_zero, zero_add, mul_eq_zero] at e0
        exact absurd (x.trans (e0.resolve_left t0.ne').symm) ne
      · refine Or.inr ⟨x, ?_⟩
        by_contra k
        have := mul_pos θ1 x
        have := mul_nonneg t0.le (not_lt.1 k)
        linarith
    have oppP : ∀ p ∈ Ω, (p a1 < 0 ∧ 0 < p a2) ∨ (0 < p a1 ∧ p a2 < 0) := fun p hp => by
      obtain ⟨u1, u2⟩ := s1 p hp
      obtain ⟨w1, w2⟩ := s2 p hp
      rcases opp with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨u1.1 x, lt_of_le_of_ne (not_lt.1 fun k => not_lt.2 y.le (w1.2 k)) fun k => y.ne' (w2.2 k.symm)⟩
      · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun k => not_lt.2 x.le (u1.2 k)) fun k => x.ne' (u2.2 k.symm), w1.1 y⟩
    have hd : IsUnit (a1 - a2) := H.unit _ fun p hp => by
      rw [map_sub]
      rcases oppP p hp with ⟨x, y⟩ | ⟨x, y⟩
      · exact (by linarith : p a1 - p a2 < 0).ne
      · exact (by linarith : 0 < p a1 - p a2).ne'
    set θA := a1 * Ring.inverse (a1 - a2) with hθA
    have m1 : θA * (a1 - a2) = a1 := by rw [hθA, mul_assoc, Ring.inverse_mul_cancel _ hd, mul_one]
    have hθ : (1 - θA) * a1 + θA * a2 = 0 := by linear_combination (-1 : A) * m1
    have πθ : ∀ p ∈ Ω, 0 < p θA ∧ p θA < 1 := fun p hp => by
      have m2 := congrArg p m1
      rw [map_mul, map_sub] at m2
      rcases oppP p hp with ⟨x, y⟩ | ⟨x, y⟩
      · constructor <;> by_contra k <;> nlinarith
      · constructor <;> by_contra k <;> nlinarith
    -- at each vector other than c the two real values are ≥ 0
    have two : ∀ v, v ≠ .inr (.inr c) → 0 ≤ T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) ∧ 0 ≤ T (pt (f0 t')) (pt (g0 r')) (gvec n m f0 g0 E0 v) := by
      rintro (i | j | c') hv
      · rw [T_A, T_A]; exact ⟨(sv_pt G0.hf G0.hn (ZMod.val_lt i) ht).1, (sv_pt G0.hf G0.hn (ZMod.val_lt i) ht').1⟩
      · rw [T_B, T_B]; exact ⟨(sv_pt G0.hg G0.hm (ZMod.val_lt j) hr').1, (sv_pt G0.hg G0.hm (ZMod.val_lt j) hr'').1⟩
      · have hcc : c ≠ c' := fun x => hv (by rw [x])
        rw [T_C, T_C, T_vec, T_vec]
        rcases opp with ⟨x, -⟩ | ⟨-, y⟩
        · exact ⟨(G0.nb0 c c' hcc t r ht hr' x).le, G0.nb c c' hcc t t' r r' ht ht' hr' hr'' h1 h2 h3 h4 h5 x⟩
        · exact ⟨G0.nb c c' hcc t' t r' r ht' ht hr'' hr' h2 h1 h4 h3 (h5.imp Eq.symm Eq.symm) y, (G0.nb0 c c' hcc t' r' ht' hr'' y).le⟩
    have cz : ((1 - θA) • tR (f t) (g r) + θA • tR (f t') (g r')) ⬝ᵥ gvecA n m f g E (.inr (.inr c)) = 0 := by
      show ((1 - θA) • tR (f t) (g r) + θA • tR (f t') (g r')) ⬝ᵥ E c = 0
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← ha1, ← ha2]
      exact hθ
    refine ⟨(1 - θA) • tR (f t) (g r) + θA • tR (f t') (g r'), fun v hv => ?_, fun v hv p' hp' => ?_⟩
    · by_cases hc : v = .inr (.inr c)
      · rw [hc]; exact cz
      · obtain ⟨x, y⟩ := two v hc
        rw [ex] at hv
        have x1 := mul_nonneg θ1.le x
        have x2 := mul_nonneg t0.le y
        have a := (mul_eq_zero.1 (le_antisymm (by linarith) x1)).resolve_left θ1.ne'
        have b := (mul_eq_zero.1 (le_antisymm (by linarith) x2)).resolve_left t0.ne'
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, cellR G ht hr' v a, cellR G ht' hr'' v b, smul_zero, smul_zero, add_zero]
    · by_cases hc : v = .inr (.inr c)
      · exfalso
        apply hv
        rw [hc, ex, T_C, T_C, T_vec, T_vec]; exact e0
      · obtain ⟨x, y⟩ := two v hc
        obtain ⟨b1, b2⟩ := πθ p' hp'
        have b3 : 0 < 1 - p' θA := by linarith
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_sub, map_one]
        have x' := cell_nn G ht hr' v hp' x
        have y' := cell_nn G ht' hr'' v hp' y
        rcases x.lt_or_eq with k | k
        · exact add_pos_of_pos_of_nonneg (mul_pos b3 (cell_pos G ht hr' v hp' k)) (mul_nonneg b1.le y')
        · rcases y.lt_or_eq with l | l
          · exact add_pos_of_nonneg_of_pos (mul_nonneg b3.le x') (mul_pos b1 (cell_pos G ht' hr'' v hp' l))
          · exact absurd (by rw [ex, ← k, ← l]; ring) hv

end engine

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] {E : ES I K J}
variable {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)} {z : I → A}

/-- the names of the vertices of the polytope -/
abbrev Vz (E : ES I K J) (N : ℕ) : Type := VV (Qc' I K J ⊕ J) (lay E N).N1 (lay E N).M1 (lay E N).S.card

variable (E) in
/-- THE VECTORS OF THE POLYTOPE AT A SOLUTION z OVER THE RING -/
noncomputable def xR (N : ℕ) (z : I → A) : Vz E N → Fin 5 → A := gvecA (nc E N) (mm (lay E N).M1) (cR E N z) (fun k => (k : A)) (eR E N z)

/-- the real vectors at a real solution -/
noncomputable abbrev gz (E : ES I K J) (N : ℕ) (v : I → ℝ) : Vz E N → Fin 5 → ℝ := gv (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v)

/-- all real solutions have the same signs -/
theorem same_sl (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 v1 : I → ℝ} (h0 : E.Sl v0) (h1 : E.Sl v1) :
    Same (nc E N) (mm (lay E N).M1) (col (lay E N).N1 (Xv E N v0)) (fun k => (k : ℝ)) (col (lay E N).N1 (Xv E N v1)) (fun k => (k : ℝ))
      (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v1) (Cv E N v1)) :=
  (lay_input E N h (Y := {v : I → ℝ // E.Sl v}) Subtype.val (fun y => y.2) (fun y => hn _ y.2) Subtype.val_injective fun v hv => ⟨⟨v, hv⟩, rfl⟩).same ⟨v0, h0⟩ ⟨v1, h1⟩

theorem gridR (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (H : RealPointed A Ω) (S : SolR Ω E z) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) :
    GridR Ω (nc E N) (mm (lay E N).M1) (cR E N z) (fun k => (k : A)) (eR E N z) (col (lay E N).N1 (Xv E N v0)) (fun k => (k : ℝ)) (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) where
  base := (lay_grid N h h0 (hn v0 h0)).2.2
  rim κ _ r ht _ zr := rimR h hn H S N h0 κ ht r zr
  at_ p hp := ⟨_, _, _, (lay_grid N h (S.sl hp) (hn _ (S.sl hp))).2.2, same_sl h hn N h0 (S.sl hp), fun _ ht => cR_res h H S ht hp, fun r _ => map_natCast p r, fun κ j => eR_res h H S κ j hp⟩

/-- the vectors at a point are the real vectors of the solution at the point -/
theorem xR_res (h : E.Ok) (H : RealPointed A Ω) (S : SolR Ω E z) (N : ℕ) {p : A →+* ℝ} (hp : p ∈ Ω) (v : Vz E N) (j : Fin 5) : p (xR E N z v j) = gz E N (pz p z) v j :=
  p_gvec (n := nc E N) (m := mm (lay E N).M1) (fun _ ht => cR_res h H S ht hp) (fun r _ => map_natCast p r) (fun κ j => eR_res h H S κ j hp) v j

/-- THE FACET FORMS OVER THE RING -/
theorem facetR (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (H : RealPointed A Ω) (S : SolR Ω E z) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {Z : Set (Vz E N)} (hZ : PT4Fin.IsFacet (PS N h hn h0) Z) :
    ∃ w : Fin 5 → A, (∀ v ∈ Z, w ⬝ᵥ xR E N z v = 0) ∧ ∀ v, v ∉ Z → ∀ p ∈ Ω, 0 < p (w ⬝ᵥ xR E N z v) := by
  have G := gridR h hn H S N h0
  obtain ⟨hA, hc, G0⟩ := lay_grid N h h0 (hn v0 h0)
  obtain ⟨θ, ρ, hθ⟩ := chart_c (ι := Qc' I K J ⊕ J) hA hc
  obtain ⟨φ, h1, h2⟩ := (face_vec hθ Z).1 hZ.1
  have key := cone_ind (gz E N v0) (span_grid G0) (fun Z => PU6.IsFace (PS N h hn h0) Z ∧ (PT4Fin.IsFacet (PS N h hn h0) Z →
      ∃ w : Fin 5 → A, (∀ v ∈ Z, w ⬝ᵥ xR E N z v = 0) ∧ ∀ v, v ∉ Z → ∀ p ∈ Ω, 0 < p (w ⬝ᵥ xR E N z v)))
    ⟨(face_vec hθ _).2 ⟨0, fun v => le_rfl, fun v => by simp⟩, fun k => absurd rfl k.2.1⟩
    (by
      rintro Z Z' ⟨a, a'⟩ ⟨b, b'⟩
      obtain ⟨α, a1, a2⟩ := (face_vec hθ Z).1 a
      obtain ⟨β, b1, b2⟩ := (face_vec hθ Z').1 b
      refine ⟨(face_vec hθ _).2 ⟨α + β, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩, fun k => ?_⟩
      · rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
      · rcases k.2.2 Z a Set.inter_subset_left with e | e
        · rw [← e] at k ⊢; exact a' k
        · rcases k.2.2 Z' b Set.inter_subset_right with e' | e'
          · rw [← e'] at k ⊢; exact b' k
          · exact absurd (by rw [e, e', Set.univ_inter]) k.2.1)
    (fun φ h0' hn' hr => ⟨(face_vec hθ _).2 ⟨φ, hn', fun v => Iff.rfl⟩, fun _ => by
      obtain ⟨w, k1, k2⟩ := liftR H G φ h0' hn' hr
      exact ⟨w, k1, k2⟩⟩) φ h1
  have eZ : {v | φ (gz E N v0 v) = 0} = Z := Set.ext h2
  rw [eZ] at key
  exact key.2 hZ

end

end PT4.PrintedJ
