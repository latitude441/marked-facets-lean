/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Normalized
public import MarkedFacets.ShortPaper.RingPrintedSizes.Arithmetic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# From the normalized matrices to the solutions

=== SOURCE
Section A.10, proof of (R2): each normalized matrix over a ring with points (A, Ω) is m(x) for a solution x of Σ over (A, Ω): the planes, the integer points, the arithmetic, the comparison.

=== HAND PROOF
Let M be a normalized matrix over (A, Ω).
(1) Vectors and forms. Five facets z(l) and five vertices have a minor of M that is a unit, because its value at each point is a triangular determinant with positive diagonal. Put s(i) = (M(i, z(l)))_l in A^5. The minors of size 6 are 0, so each column of M is a linear form q(Z) at the vectors s(i) (Cramer). So the vectors s and the forms q(Z) of the valid cells are a table over A (`TabR`).
(2) At a point p of Ω the matrix p(M) is the normalized matrix of a real realization of the polytope. By the real theorem this realization is projectively equivalent to the polytope of a real solution y_p (`real_pt`).
(3) The planes: `normalR` gives a basis of A^5 in which the form of the cell (t, r) is a unit times [a(t), b(r)] with points a(t), b(r) of A². At p the two forms of the cell are proportional, so a(t) and (x, x²), x the number of the column t at y_p, differ by an affine map that does not depend on t (`affine_pt`).
(4) Normalization over A. The points a(0), a(1), a(2) are not collinear at each point, so an affine map of A² takes them to (0, 0), (1, 1), (2, 4) (`affN`); the same for the rows. After this map a(t) is (x, x²) at each point p, x the number of the column t at y_p.
(5) The integer points (`intR`): `integer_pointsR` for the caps of the grid gives a(t) = (k, k²) in A for the integer columns k and b(r) = (r, r²) for all rows.
(6) The arithmetic: `planarR` and `solveR` give a solution z over (A, Ω) with a(t) = (c, c²), c the column t at z.
(7) The comparison: the vector of (3) at the vertex i and x_i(z) are both in the kernel of the forms of the cells at i. At each point this kernel is a line. So over A the kernel is the free module of rank 1 on x_i(z) (`ker_eq`), and the two vectors are unit multiples. So M is a scaled table of forms at the vectors x(z).

=== STATEMENTS
`lay_comb`, `real_pt`, `affine_pt`, `affN`, `intR`, **`reverse`**.
FIDELITY. `reverse`: for each normalized matrix M over a ring with points there is a solution z of the step system over the ring with `Rel (xR E N z) M`; by `norm_uniq` M is then the matrix m(z). The real theorem that is used at the points is the theorem of the release on the real realizations (`engine_Qc`).
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.GConv

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed cell_fac ker_eq)
open PT4.LocSb (ker_c form_c gv_ne)
open PU6 (IsPolytope)

section layout

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- the cell (t, r) is on the rim of the cap κ -/
def rimc (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (κ : ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) : Prop := Incc N1 M1 c X C t r (.inr (.inr κ))

/-- the facts of the lock -/
theorem lay_comb (hA : Sys0 N1 M1 X C) (h : X.card = c) :
    Comb (okc N1 M1 c X C) (rimc N1 M1 c X C) ∧ Comb (fun r t => okc N1 M1 c X C t r) (fun κ r t => rimc N1 M1 c X C κ t r) ∧ Conn (okc N1 M1 c X C) := by
  subst h
  have o : okc N1 M1 X.card X C = ok N1 M1 X C := funext₂ fun t r => propext (okc_iff t r)
  have ic : rimc N1 M1 X.card X C = rim N1 M1 X C := by
    funext κ t r
    show ((EE N1 M1 X.card X C κ).F (col N1 X t.val) (r.val : ℝ) = 0) = _
    rw [EE_cap]; rfl
  have L := layout0 hA
  rw [o, ic]
  exact ⟨⟨L.off, L.row, L.dom⟩, ⟨fun κ => by obtain ⟨t, r, a, b⟩ := L.off κ; exact ⟨r, t, a, b⟩, L.colu, L.dom'⟩, L.conn⟩

/-- a real form that is 0 at the vectors of a valid cell is a multiple of the form of the cell -/
theorem cell_formc (hA : Sys0 N1 M1 X C) (h : X.card = c) {t : ZMod (N1 + c + 100 + 1)} {r : ZMod (mm M1)} (o : okc N1 M1 c X C t r) (D : Fin 5 → ℝ)
    (hD : ∀ v, Incc N1 M1 c X C t r v → D ⬝ᵥ gv N1 M1 c X C v = 0) (x : Fin 5 → ℝ) : D ⬝ᵥ x = D 0 * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) x := by
  subst h
  refine cell_form hA ((okc_iff t r).1 o) D (fun v hv => ?_) x
  have := hD v (by
    rcases v with i | j | κ
    · exact hv
    · exact hv
    · show (EE N1 M1 X.card X C κ).F (col N1 X t.val) (r.val : ℝ) = 0
      rw [EE_cap]; exact hv)
  have e : gv N1 M1 X.card X C v = vec N1 M1 X C v := gv_vec v
  rwa [e] at this

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- a list of integer cells in the rim of a cap gives a cap over the ring -/
theorem capR_of (hA : Sys0 N1 M1 X C) {a : ZMod (N1 + X.card + 100 + 1) → A × A} {b : ZMod (mm M1) → A × A} {G : VV ι N1 M1 X.card → Fin 5 → A}
    (van : ∀ t r v, okc N1 M1 X.card X C t r → Incc N1 M1 X.card X C t r v → tPR (a t) (b r) ⬝ᵥ G v = 0) (un : ∀ κ, IsUnit (G (.inr (.inr κ)) 2) ∧ IsUnit (G (.inr (.inr κ)) 4)) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : PT4.Arith.HasRim N1 M1 X C R) :
    CapR (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := by
  obtain ⟨κ, hc⟩ := puLayOf (layout0 hA) hR h
  refine ⟨(G (.inr (.inr κ)) 0, G (.inr (.inr κ)) 1, G (.inr (.inr κ)) 2), (0, G (.inr (.inr κ)) 3, G (.inr (.inr κ)) 4), fun p hp => ?_, (un κ).1, (un κ).2⟩
  have := van _ _ (.inr (.inr κ)) ((okc_iff _ _).2 (hc p hp).1) (by
    show (EE N1 M1 X.card X C κ).F _ _ = 0
    rw [EE_cap]; exact (hc p hp).2)
  rw [tPR_dot] at this
  simp only [afR]
  linear_combination this

/-- THE INTEGER POINTS OF THE COLUMNS AND ROWS OVER THE RING -/
theorem intR (H : RealPointed A Ω) (hA : Sys0 N1 M1 X C) (h : X.card = c) {a : ZMod (N1 + c + 100 + 1) → A × A} {b : ZMod (mm M1) → A × A} {G : VV ι N1 M1 c → Fin 5 → A}
    (van : ∀ t r v, okc N1 M1 c X C t r → Incc N1 M1 c X C t r v → tPR (a t) (b r) ⬝ᵥ G v = 0) (un : ∀ κ, IsUnit (G (.inr (.inr κ)) 2) ∧ IsUnit (G (.inr (.inr κ)) 4))
    (ra : ∀ p ∈ Ω, ∀ t, ∀ k : ℕ, col N1 X t.val = k → p (a t).1 = k ∧ p (a t).2 = (k : ℝ) ^ 2) (rb : ∀ p ∈ Ω, ∀ r, p (b r).1 = (r.val : ℝ) ∧ p (b r).2 = (r.val : ℝ) ^ 2)
    (a3 : ∀ t, ∀ k : ℕ, k ≤ 2 → col N1 X t.val = k → a t = ptR (k : A)) (b3 : ∀ r, r.val ≤ 2 → b r = ptR (r.val : A)) :
    (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = ptR (k : A)) ∧ ∀ r, b r = ptR (r.val : A) := by
  subst h
  have La := layout0 hA
  have cap : ∀ {R : List (ℤ × ℤ)}, (∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) → PT4.Arith.HasRim N1 M1 X C R →
      CapR (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := fun hR hr => capR_of hA van un hR hr
  have ca : ∀ k : ℕ, k ≤ N1 + 100 → col N1 X (puIota N1 X (k : ℤ)).val = k := fun k hk => by
    have := puIotaCol La (k := (k : ℤ)) (by positivity) (by exact_mod_cast hk); exact_mod_cast this
  have cb : ∀ k : ℕ, k ≤ M1 + 100 → (puIota' M1 (k : ℤ)).val = k := fun k hk => by
    have := puIota'Val (M1 := M1) (k := (k : ℤ)) (by positivity) (by exact_mod_cast hk); exact_mod_cast this
  have a3' : ∀ k : ℕ, k ≤ 2 → a (puIota N1 X (k : ℤ)) = ptR (k : A) := fun k hk => a3 _ k hk (ca k (by omega))
  have b3' : ∀ k : ℕ, k ≤ 2 → b (puIota' M1 (k : ℤ)) = ptR (k : A) := fun k hk => by have := b3 (puIota' M1 (k : ℤ)) (by rw [cb k (by omega)]; exact hk); rw [cb k (by omega)] at this; exact this
  obtain ⟨eA, eB⟩ := integer_pointsR (Ω := Ω) H (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) (by omega) (by omega)
    (X := fun k => (a (puIota N1 X k)).1) (Y := fun k => (a (puIota N1 X k)).2) (X' := fun k => (b (puIota' M1 k)).1) (Y' := fun k => (b (puIota' M1 k)).2)
    ⟨fun p hp k k0 k1 => by
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0
        have := ra p hp (puIota N1 X (m : ℤ)) m (ca m (by omega)); simpa using this,
      by have := a3' 0 (by omega); simp only [Nat.cast_zero] at this; simp only [this, ptR]; simp,
      by have := a3' 1 (by omega); simp only [Nat.cast_one] at this; simp only [this, ptR]; simp,
      by have := a3' 2 (by omega); simp only [Nat.cast_ofNat] at this; simp only [this, ptR]; norm_num⟩
    ⟨fun p hp k k0 k1 => by
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0
        have := rb p hp (puIota' M1 (m : ℤ)); rw [cb m (by omega)] at this; simpa using this,
      by have := b3' 0 (by omega); simp only [Nat.cast_zero] at this; simp only [this, ptR]; simp,
      by have := b3' 1 (by omega); simp only [Nat.cast_one] at this; simp only [this, ptR]; simp,
      by have := b3' 2 (by omega); simp only [Nat.cast_ofNat] at this; simp only [this, ptR]; norm_num⟩
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := La.capD i h1 h2
      exact ⟨j, cap (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := La.capX i h1 h2
      exact ⟨j, cap (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := La.capD' j h1 h2
      exact ⟨i, cap (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := La.capX' j h1 h2
      exact ⟨i, cap (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (cap (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL1)
    (cap (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL2)
    (cap (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL3)
  refine ⟨fun t k hk => ?_, fun r => ?_⟩
  · have k1 : k ≤ N1 + 100 := by
      rcases La.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
      · exact absurd hk (fun e => (hA.hX _ hX).2.2 k (by exact_mod_cast e))
      · rw [hk] at e'; have : k = k' := by exact_mod_cast e'
        omega
    have et : puIota N1 X (k : ℤ) = t := ZMod.val_injective _ (puColInj La (ZMod.val_lt _) (ZMod.val_lt t) (by rw [ca k k1, hk]))
    have e := eA (k : ℤ) (by positivity) (by exact_mod_cast k1)
    simp only [et, Int.cast_natCast] at e
    exact Prod.ext e.1 e.2
  · have lt := ZMod.val_lt r
    have e := eB (r.val : ℤ) (by positivity) (by simp only [mm] at lt; omega)
    have er : puIota' M1 (r.val : ℤ) = r := ZMod.val_injective _ (cb r.val (by simp only [mm] at lt; omega))
    simp only [er, Int.cast_natCast] at e
    exact Prod.ext e.1 e.2

end layout

section affine

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- THE AFFINE NORMALIZATION: points that are affine images of (x, x^2) at each point, with x = 0, 1, 2 at three of them, are affine images over A of points with (0, 0), (1, 1), (2, 4) there and with (x, x^2) at each point -/
theorem affN (H : RealPointed A Ω) {τ : Type} (a : τ → A × A) (i0 i1 i2 : τ) (f : (A →+* ℝ) → τ → ℝ) (hf : ∀ p ∈ Ω, f p i0 = 0 ∧ f p i1 = 1 ∧ f p i2 = 2)
    (haff : ∀ p ∈ Ω, ∃ e1 e2 l11 l12 l21 l22 : ℝ, ∀ t, f p t = e1 + p (a t).1 * l11 + p (a t).2 * l21 ∧ f p t ^ 2 = e2 + p (a t).1 * l12 + p (a t).2 * l22) :
    ∃ px py ux uy wx wy : A, IsUnit (ux * wy - uy * wx) ∧ ∃ a' : τ → A × A, (∀ t, (a t).1 = px + (a' t).1 * ux + (a' t).2 * wx ∧ (a t).2 = py + (a' t).1 * uy + (a' t).2 * wy) ∧
      (a' i0 = ptR 0 ∧ a' i1 = ptR 1 ∧ a' i2 = ptR 2) ∧ ∀ p ∈ Ω, ∀ t, p (a' t).1 = f p t ∧ p (a' t).2 = f p t ^ 2 := by
  obtain ⟨hh, h2⟩ : ∃ hh : A, hh * 2 = 1 := (num_unit H 2).exists_left_inv
  obtain ⟨d1x, hd1x⟩ : ∃ x, x = (a i1).1 - (a i0).1 := ⟨_, rfl⟩
  obtain ⟨d1y, hd1y⟩ : ∃ x, x = (a i1).2 - (a i0).2 := ⟨_, rfl⟩
  obtain ⟨d2x, hd2x⟩ : ∃ x, x = (a i2).1 - (a i0).1 := ⟨_, rfl⟩
  obtain ⟨d2y, hd2y⟩ : ∃ x, x = (a i2).2 - (a i0).2 := ⟨_, rfl⟩
  have uD : IsUnit (d1x * d2y - d1y * d2x) := H.unit _ fun p hp q => by
    obtain ⟨e1, e2, l11, l12, l21, l22, hl⟩ := haff p hp
    obtain ⟨f0, f1, f2⟩ := hf p hp
    have h0 := hl i0; have h1 := hl i1; have h2 := hl i2
    rw [f0] at h0; rw [f1] at h1; rw [f2] at h2
    simp only [hd1x, hd1y, hd2x, hd2y, map_sub, map_mul] at q
    have z1 : (p (a i1).1 - p (a i0).1) * l11 + (p (a i1).2 - p (a i0).2) * l21 = 1 := by linear_combination h0.1 - h1.1
    have z2 : (p (a i2).1 - p (a i0).1) * l11 + (p (a i2).2 - p (a i0).2) * l21 = 2 := by linear_combination h0.1 - h2.1
    have z3 : (p (a i1).1 - p (a i0).1) * l12 + (p (a i1).2 - p (a i0).2) * l22 = 1 := by linear_combination h0.2 - h1.2
    have z4 : (p (a i2).1 - p (a i0).1) * l12 + (p (a i2).2 - p (a i0).2) * l22 = 4 := by linear_combination h0.2 - h2.2
    have : (2 : ℝ) = 0 := by
      linear_combination (l11 * l22 - l12 * l21) * q - ((p (a i2).1 - p (a i0).1) * l12 + (p (a i2).2 - p (a i0).2) * l22) * z1 - z4 + ((p (a i2).1 - p (a i0).1) * l11 + (p (a i2).2 - p (a i0).2) * l21) * z3 + z2
    norm_num at this
  -- the affine map
  obtain ⟨wx, hwx⟩ : ∃ x, x = hh * d2x - d1x := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ x, x = hh * d2y - d1y := ⟨_, rfl⟩
  obtain ⟨ux, hux⟩ : ∃ x, x = d1x - wx := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ x, x = d1y - wy := ⟨_, rfl⟩
  have eu : ux * wy - uy * wx = hh * (d1x * d2y - d1y * d2x) := by rw [hux, huy, hwx, hwy]; ring
  have u : IsUnit (ux * wy - uy * wx) := by rw [eu]; exact (IsUnit.of_mul_eq_one 2 h2).mul uD
  obtain ⟨i, hi⟩ := u.exists_left_inv
  have g1x : ux + wx = d1x := by rw [hux]; ring
  have g1y : uy + wy = d1y := by rw [huy]; ring
  have g2x : 2 * ux + 4 * wx = d2x := by rw [hux, hwx]; linear_combination d2x * h2
  have g2y : 2 * uy + 4 * wy = d2y := by rw [huy, hwy]; linear_combination d2y * h2
  let a' : τ → A × A := fun t => (i * (wy * ((a t).1 - (a i0).1) - wx * ((a t).2 - (a i0).2)), i * (-uy * ((a t).1 - (a i0).1) + ux * ((a t).2 - (a i0).2)))
  have ea : ∀ t, (a t).1 = (a i0).1 + (a' t).1 * ux + (a' t).2 * wx ∧ (a t).2 = (a i0).2 + (a' t).1 * uy + (a' t).2 * wy := fun t =>
    ⟨by show _ = _ + (i * (wy * ((a t).1 - (a i0).1) - wx * ((a t).2 - (a i0).2))) * ux + (i * (-uy * ((a t).1 - (a i0).1) + ux * ((a t).2 - (a i0).2))) * wx
        linear_combination -((a t).1 - (a i0).1) * hi,
      by show _ = _ + (i * (wy * ((a t).1 - (a i0).1) - wx * ((a t).2 - (a i0).2))) * uy + (i * (-uy * ((a t).1 - (a i0).1) + ux * ((a t).2 - (a i0).2))) * wy
         linear_combination -((a t).2 - (a i0).2) * hi⟩
  refine ⟨(a i0).1, (a i0).2, ux, uy, wx, wy, u, a', ea, ⟨?_, ?_, ?_⟩, fun p hp t => ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp [a', ptR]
  · refine Prod.ext ?_ ?_
    · show i * (wy * ((a i1).1 - (a i0).1) - wx * ((a i1).2 - (a i0).2)) = 1
      rw [← hd1x, ← hd1y, ← g1x, ← g1y]; linear_combination hi
    · show i * (-uy * ((a i1).1 - (a i0).1) + ux * ((a i1).2 - (a i0).2)) = 1 ^ 2
      rw [← hd1x, ← hd1y, ← g1x, ← g1y]; linear_combination hi
  · refine Prod.ext ?_ ?_
    · show i * (wy * ((a i2).1 - (a i0).1) - wx * ((a i2).2 - (a i0).2)) = 2
      rw [← hd2x, ← hd2y, ← g2x, ← g2y]; linear_combination 2 * hi
    · show i * (-uy * ((a i2).1 - (a i0).1) + ux * ((a i2).2 - (a i0).2)) = 2 ^ 2
      rw [← hd2x, ← hd2y, ← g2x, ← g2y]; linear_combination 4 * hi
  · obtain ⟨e1, e2, l11, l12, l21, l22, hl⟩ := haff p hp
    obtain ⟨f0, f1, f2⟩ := hf p hp
    have h0 := hl i0; have h1 := hl i1; have h2 := hl i2; have ht := hl t
    rw [f0] at h0; rw [f1] at h1; rw [f2] at h2
    have k1 := congrArg p (g1x.trans hd1x); have k2 := congrArg p (g1y.trans hd1y); have k3 := congrArg p (g2x.trans hd2x); have k4 := congrArg p (g2y.trans hd2y)
    have m1 := congrArg p (ea t).1; have m2 := congrArg p (ea t).2
    simp only [map_add, map_mul, map_sub, map_ofNat] at k1 k2 k3 k4 m1 m2
    generalize p (a' t).1 = x at *
    generalize p (a' t).2 = y at *
    -- the values of the linear part
    have r1 : p ux * l11 + p uy * l21 + (p wx * l11 + p wy * l21) = 1 := by linear_combination l11 * k1 + l21 * k2 + h0.1 - h1.1
    have r2 : 2 * (p ux * l11 + p uy * l21) + 4 * (p wx * l11 + p wy * l21) = 2 := by linear_combination l11 * k3 + l21 * k4 + h0.1 - h2.1
    have r3 : p ux * l12 + p uy * l22 + (p wx * l12 + p wy * l22) = 1 := by linear_combination l12 * k1 + l22 * k2 + h0.2 - h1.2
    have r4 : 2 * (p ux * l12 + p uy * l22) + 4 * (p wx * l12 + p wy * l22) = 4 := by linear_combination l12 * k3 + l22 * k4 + h0.2 - h2.2
    constructor
    · linear_combination -ht.1 + h0.1 - l11 * m1 - l21 * m2 - x * (2 * r1 - r2 / 2) - y * (r2 / 2 - r1)
    · linear_combination -ht.2 + h0.2 - l12 * m1 - l22 * m2 - x * (2 * r3 - r4 / 2) - y * (r4 / 2 - r3)

/-- the matrix of two affine maps on the coordinates (1, x, x', z, z') -/
def HmR (px py ux uy wx wy qx qy ux' uy' wx' wy' : A) : Matrix (Fin 5) (Fin 5) A :=
  !![1, px, py, qx, qy; 0, ux, uy, 0, 0; 0, wx, wy, 0, 0; 0, 0, 0, ux', uy'; 0, 0, 0, wx', wy']

theorem hmR_dot {px py ux uy wx wy qx qy ux' uy' wx' wy' : A} {a a'' b b'' : A × A} (ha : a.1 = px + a''.1 * ux + a''.2 * wx ∧ a.2 = py + a''.1 * uy + a''.2 * wy)
    (hb : b.1 = qx + b''.1 * ux' + b''.2 * wx' ∧ b.2 = qy + b''.1 * uy' + b''.2 * wy') (x : Fin 5 → A) : tPR a'' b'' ⬝ᵥ (HmR px py ux uy wx wy qx qy ux' uy' wx' wy' *ᵥ x) = tPR a b ⬝ᵥ x := by
  rw [tPR_dot, tPR_dot, ha.1, ha.2, hb.1, hb.2]
  simp [HmR, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  ring

theorem hmR_det (px py ux uy wx wy qx qy ux' uy' wx' wy' : A) : (HmR px py ux uy wx wy qx qy ux' uy' wx' wy').det = (ux * wy - uy * wx) * (ux' * wy' - uy' * wx') := by
  simp [HmR, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end affine

/-- over ℝ: a block matrix that takes the form [a, b] to a multiple of the form of the cell (x, r) gives an affine map from a to (x, x^2) -/
theorem affine_pt {Q : Matrix (Fin 5) (Fin 5) ℝ} (h1 : Q 3 0 = 0 ∧ Q 3 1 = 0 ∧ Q 3 2 = 0 ∧ Q 4 0 = 0 ∧ Q 4 1 = 0 ∧ Q 4 2 = 0) (h2 : Q 1 0 = 0 ∧ Q 1 3 = 0 ∧ Q 1 4 = 0 ∧ Q 2 0 = 0 ∧ Q 2 3 = 0 ∧ Q 2 4 = 0)
    {a b : ℝ × ℝ} {x r : ℝ} (e : ∀ y, tPR a b ⬝ᵥ (Q *ᵥ y) = (tPR a b ᵥ* Q) 0 * T (pt x) (pt r) y) :
    x * Q 0 0 = Q 0 1 + a.1 * Q 1 1 + a.2 * Q 2 1 ∧ x ^ 2 * Q 0 0 = Q 0 2 + a.1 * Q 1 2 + a.2 * Q 2 2 ∧ r * Q 0 0 = Q 0 3 + b.1 * Q 3 3 + b.2 * Q 4 3 ∧ r ^ 2 * Q 0 0 = Q 0 4 + b.1 * Q 3 4 + b.2 * Q 4 4 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  have e0 : (tPR a b ᵥ* Q) 0 = Q 0 0 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, tPR, a1, a4, b1, b4]
  rw [e0] at e
  have k1 := e (Pi.single 1 1); have k2 := e (Pi.single 2 1); have k3 := e (Pi.single 3 1); have k4 := e (Pi.single 4 1)
  simp [dotProduct, Fin.sum_univ_five, tPR, T, pt, *] at k1 k2 k3 k4
  exact ⟨by linear_combination -k1, by linear_combination -k2, by linear_combination -k3, by linear_combination -k4⟩

theorem tR_dot' {A : Type} [CommRing A] (p : A →+* ℝ) (a b : A) (w : Fin 5 → ℝ) : (fun j => p (tR a b j)) ⬝ᵥ w = T (pt (p a)) (pt (p b)) w := by
  simp [tR, dotProduct, Fin.sum_univ_five, T, pt]

theorem dual_vec {n : ℕ} (φ : Dual ℝ (Fin n → ℝ)) : ∃ b : Fin n → ℝ, ∀ x, φ x = b ⬝ᵥ x := by
  refine ⟨fun j => φ (Pi.single j 1), fun x => ?_⟩
  have ex : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ex, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] {E : ES I K J}

/-- A REAL NORMALIZED MATRIX COMES FROM A REAL SOLUTION -/
theorem real_pt (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0)))
    {M : Vz E N × Fac (PS N h hn h0) → ℝ} (hM : M ∈ NF (PS N h hn h0) T) :
    ∃ y : I → ℝ, E.Sl y ∧ ∃ (k : Vz E N → ℝ) (β : Fac (PS N h hn h0) → Fin 5 → ℝ), (∀ i, 0 < k i) ∧ ∀ i Z, M (i, Z) = k i * (β Z ⬝ᵥ gz E N y i) := by
  let _ : Fintype (Vz E N) := Fintype.ofFinite _
  let inp := lay_input E N h (Y := {v : I → ℝ // E.Sl v}) Subtype.val (fun y => y.2) (fun y => hn _ y.2) Subtype.val_injective fun v hv => ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨e1, e2, -, e4, -⟩ := PT4.Eng.engine_Qc inp
  let y0 : {v : I → ℝ // E.Sl v} := ⟨v0, h0⟩
  obtain ⟨Θ, t1, -⟩ := classes_are_matrices (polyS h hn N h0) hT
  obtain ⟨w0, hw⟩ := PT4.G.cl_surj (Θ.symm ⟨M, hM⟩)
  obtain ⟨y, hy, -⟩ := e4 y0 _ w0.1 (Equiv.refl _) w0.2.2
  have s := (t1 ⟨inp.Q y, e1 y, e2 y0 y⟩ ⟨M, hM⟩).1 (by
    rw [show PT4.G.cl (⟨inp.Q y, e1 y, e2 y0 y⟩ : PT4.G.Real (PS N h hn h0)) = PT4.G.cl w0 from PT4.G.cl_eq.2 hy, hw, Equiv.apply_symm_apply])
  obtain ⟨k, a, k0, ka⟩ := s
  obtain ⟨hA, hc, -⟩ := lay_grid N h y.2 (hn _ y.2)
  obtain ⟨θ, ρ, hθ⟩ := chart_c (ι := Qc' I K J ⊕ J) hA hc
  choose β hβ using fun Z => dual_vec ((a Z).comp θ.symm.toLinearMap)
  refine ⟨y.1, y.2, fun i => k i * (ρ i)⁻¹, β, fun i => mul_pos (k0 i) (inv_pos.2 (hθ i).1), fun i Z => ?_⟩
  have e : gz E N y.1 i = ρ i • θ (1, inp.Q y i) := (hθ i).2
  rw [← hβ, e]
  refine (ka i Z).trans ?_
  show k i * a Z (1, inp.Q y i) = k i * (ρ i)⁻¹ * a Z (θ.symm (ρ i • θ (1, inp.Q y i)))
  rw [map_smul, map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul]
  have := (hθ i).1.ne'
  field_simp

variable {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

/-- VECTORS AND FORMS OF A NORMALIZED MATRIX: M is a table of forms at vectors over A, and at each point the vectors are the vectors of a real solution, up to positive factors and one invertible matrix -/
theorem frame_vec (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (H : RealPointed A Ω) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0)))
    {M : Vz E N × Fac (PS N h hn h0) → A} (hM : NR Ω (PS N h hn h0) T M) :
    ∃ (s : Vz E N → Fin 5 → A) (q : Fac (PS N h hn h0) → Fin 5 → A), (∀ i Z, M (i, Z) = q Z ⬝ᵥ s i) ∧ ∀ p ∈ Ω, ∃ y : I → ℝ, E.Sl y ∧ ∃ (k : Vz E N → ℝ) (B : Matrix (Fin 5) (Fin 5) ℝ),
      B.det ≠ 0 ∧ (∀ i, 0 < k i) ∧ ∀ i, pp p (s i) = k i • (B *ᵥ gz E N y i) := by
  let _ : Fintype (Vz E N) := Fintype.ofFinite _
  obtain ⟨b, z, hb⟩ := PT4.LocSco.frame0 (polyS h hn N h0)
  have ud : IsUnit ((Matrix.of fun i Z => M (i, Z)).submatrix b z).det := det_unitR H _ fun p hp => hb _ (hM.posM hp)
  choose q hq using (PT4.LocSco.minors_iff (Matrix.of fun i Z => M (i, Z)) b z ud).1 fun a c => hM.minor a c
  refine ⟨fun i l => M (i, z l), q, fun i Z => (hq Z i).trans (dotProduct_comm _ _), fun p hp => ?_⟩
  have nf : (fun x => p (M x)) ∈ NF (PS N h hn h0) T := ⟨hM.posM hp, (rank_le_iff _ _).2 fun a c => (hM.map (Ω' := {RingHom.id ℝ}) p fun _ e => by rw [Set.mem_singleton_iff.1 e]; exact hp).minor a c, fun i Z ht => by show p (M (i, Z)) = 1; rw [hM.one i Z ht, map_one]⟩
  obtain ⟨y, hy, k, β, k0, e⟩ := real_pt h hn N h0 hT nf
  have ev : ∀ i, pp p (fun l => M (i, z l)) = k i • ((Matrix.of fun l => β (z l)) *ᵥ gz E N y i) := fun i => by
    funext l; exact e i (z l)
  refine ⟨y, hy, k, Matrix.of fun l => β (z l), fun d => ?_, k0, ev⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine hb _ (hM.posM hp) (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩)
  funext m
  show (fun l => p (M (b m, z l))) ⬝ᵥ v = 0
  have := ev (b m)
  rw [show (fun l => p (M (b m, z l))) = pp p (fun l => M (b m, z l)) from rfl, this, smul_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec, hv, zero_dotProduct, smul_zero]

theorem gz_col (h : E.Ok) (N : ℕ) {y : I → ℝ} (hy : E.Sl y) (s : ℕ) (hs : s ≤ 2) : gz E N y (.inl ((s : ℕ) : ZMod (nc E N))) = ![(s : ℝ) * (s + 1), -((s : ℝ) + (s + 1)), 1, 0, 0] := by
  have big : 100 < nc E N := by show 100 < (lay E N).N1 + (lay E N).S.card + 100 + 1; omega
  have v : ((s : ℕ) : ZMod (nc E N)).val = s := ZMod.val_cast_of_lt (by omega)
  have w := lay_small N h (v := y) ⟨hy.bd, hy.ln⟩
  simp only [gz, gv, gvec, PT4.Arith.side, v, show s + 1 < nc E N by omega, ite_true, w s (by omega), w (s + 1) (by omega)]
  push_cast; rfl

theorem gz_row (N : ℕ) (y : I → ℝ) (s : ℕ) (hs : s ≤ 2) : gz E N y (.inr (.inl ((s : ℕ) : ZMod (mm (lay E N).M1)))) = ![(s : ℝ) * (s + 1), 0, 0, -((s : ℝ) + (s + 1)), 1] := by
  have big : 100 < mm (lay E N).M1 := by simp only [mm]; omega
  have v : ((s : ℕ) : ZMod (mm (lay E N).M1)).val = s := ZMod.val_cast_of_lt (by omega)
  simp only [gz, gv, gvec, PT4.Arith.side, v, show s + 1 < mm (lay E N).M1 by omega, ite_true]
  push_cast; rfl

/-- three vectors of the first polygon kill the coefficients of e₀, e₁, e₂ -/
theorem three_zero {x y z : ℝ} (k : ∀ s : ℕ, s ≤ 2 → x * ((s : ℝ) * (s + 1)) + y * (-((s : ℝ) + (s + 1))) + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have k0 := k 0 (by omega); have k1 := k 1 (by omega); have k2 := k 2 (by omega)
  norm_num at k0 k1 k2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- EACH NORMALIZED MATRIX IS THE MATRIX OF A SOLUTION -/
theorem reverse (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (H : RealPointed A Ω) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {Tr : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest Tr (graph (PS N h hn h0)))
    {M : Vz E N × Fac (PS N h hn h0) → A} (hM : NR Ω (PS N h hn h0) Tr M) : ∃ z : I → A, SolR Ω E z ∧ Rel (xR E N z) M := by
  classical
  obtain ⟨s, q, hq, hs⟩ := frame_vec h hn H N h0 hT hM
  obtain ⟨hA, hc, G0⟩ := lay_grid N h h0 (hn v0 h0)
  have n4 : 4 ≤ nc E N := by show 4 ≤ (lay E N).N1 + (lay E N).S.card + 100 + 1; omega
  have m4 : 4 ≤ mm (lay E N).M1 := by simp only [mm]; omega
  -- the forms of the valid cells
  have exF : ∀ t r, ∃ f : Fin 5 → A, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r →
      (∀ i, Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i → f ⬝ᵥ s i = 0) ∧ ∀ i, ¬ Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i → ∀ p ∈ Ω, 0 < p (f ⬝ᵥ s i) := fun t r => by
    by_cases o : okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r
    · obtain ⟨Z, hZ⟩ : ∃ Z : Fac (PS N h hn h0), ∀ i, i ∈ Z.1 ↔ Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i := ⟨⟨_, cell_fac hA hc o⟩, fun i => Iff.rfl⟩
      exact ⟨q Z, fun _ => ⟨fun i hi => by rw [← hq]; exact hM.zero i Z ((hZ i).2 hi), fun i hi p hp => by rw [← hq]; exact hM.pos p hp i Z fun k => hi ((hZ i).1 k)⟩⟩
    · exact ⟨0, fun k => absurd k o⟩
  choose F hF using exF
  obtain ⟨C1, C2, C3⟩ := lay_comb hA hc
  have Tb : TabR Ω (okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) (rimc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0))
      (fun t => s (.inl t)) (fun r => s (.inr (.inl r))) (fun κ => s (.inr (.inr κ))) F :=
    ⟨fun t r o i hi => (hF t r o).1 (.inl i) hi, fun t r o j hj => (hF t r o).1 (.inr (.inl j)) hj, fun t r o κ hκ => (hF t r o).1 (.inr (.inr κ)) hκ,
      fun t r o i hi => (hF t r o).2 (.inl i) hi, fun t r o j hj => (hF t r o).2 (.inr (.inl j)) hj, fun t r o κ hκ => (hF t r o).2 (.inr (.inr κ)) hκ⟩
  obtain ⟨Mx, a, b, k, uMx, bV, bU, nf⟩ := normalR H n4 m4 C1 C2 C3 Tb
  have van0 : ∀ t r i, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r → Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i →
      tPR (a t) (b r) ⬝ᵥ (Mx *ᵥ s i) = 0 := fun t r i o hi => by
    have e := (hF t r o).1 i hi
    rw [(nf t r o).2, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul] at e
    exact (H.unit _ fun p hp => ((nf t r o).1 p hp).ne' : IsUnit (k t r)).mul_right_eq_zero.1 e
  -- the real solutions at the points
  choose! y hy κ' B hB κ0 hsB using hs
  have okp : ∀ p ∈ Ω, ∀ t r, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r ↔ okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N (y p)) (Cv E N (y p)) t r := fun p hp t r =>
    okc_same (same_sl h hn N h0 (hy p hp)) t r
  have icp : ∀ p ∈ Ω, ∀ t r i, Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i ↔ Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N (y p)) (Cv E N (y p)) t r i := fun p hp t r i =>
    incc_same (same_sl h hn N h0 (hy p hp)) t r i
  let Q : (A →+* ℝ) → Matrix (Fin 5) (Fin 5) ℝ := fun p => Mx.map p * B p
  have hQ : ∀ p ∈ Ω, (Q p).det ≠ 0 := fun p hp => by
    show (Mx.map p * B p).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (by have := (uMx.map p).ne_zero; rwa [RingHom.map_det] at this) (hB p hp)
  have pQ : ∀ p ∈ Ω, ∀ i, pp p (Mx *ᵥ s i) = κ' p i • (Q p *ᵥ gz E N (y p) i) := fun p hp i => by
    rw [pp_mulVec, hsB p hp i, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have dQ : ∀ p ∈ Ω, ∀ i j, (Mx *ᵥ s i) j = 0 → (Q p *ᵥ gz E N (y p) i) j = 0 := fun p hp i j e => by
    have k := congrFun (pQ p hp i) j
    rw [show pp p (Mx *ᵥ s i) j = p ((Mx *ᵥ s i) j) from rfl, e, map_zero, Pi.smul_apply, smul_eq_mul] at k
    exact (mul_eq_zero.1 k.symm).resolve_left (κ0 p hp i).ne'
  have b1 : ∀ p ∈ Ω, Q p 3 0 = 0 ∧ Q p 3 1 = 0 ∧ Q p 3 2 = 0 ∧ Q p 4 0 = 0 ∧ Q p 4 1 = 0 ∧ Q p 4 2 = 0 := fun p hp => by
    have k3 := three_zero (x := Q p 3 0) (y := Q p 3 1) (z := Q p 3 2) fun u hu => by
      have := dQ p hp (.inl ((u : ℕ) : ZMod (nc E N))) 3 (bV _).1
      rw [gz_col h N (hy p hp) u hu] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using this
    have k4 := three_zero (x := Q p 4 0) (y := Q p 4 1) (z := Q p 4 2) fun u hu => by
      have := dQ p hp (.inl ((u : ℕ) : ZMod (nc E N))) 4 (bV _).2
      rw [gz_col h N (hy p hp) u hu] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using this
    exact ⟨k3.1, k3.2.1, k3.2.2, k4.1, k4.2.1, k4.2.2⟩
  have b2 : ∀ p ∈ Ω, Q p 1 0 = 0 ∧ Q p 1 3 = 0 ∧ Q p 1 4 = 0 ∧ Q p 2 0 = 0 ∧ Q p 2 3 = 0 ∧ Q p 2 4 = 0 := fun p hp => by
    have k3 := three_zero (x := Q p 1 0) (y := Q p 1 3) (z := Q p 1 4) fun u hu => by
      have := dQ p hp (.inr (.inl ((u : ℕ) : ZMod (mm (lay E N).M1)))) 1 (bU _).1
      rw [gz_row N (y p) u hu] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using this
    have k4 := three_zero (x := Q p 2 0) (y := Q p 2 3) (z := Q p 2 4) fun u hu => by
      have := dQ p hp (.inr (.inl ((u : ℕ) : ZMod (mm (lay E N).M1)))) 2 (bU _).2
      rw [gz_row N (y p) u hu] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using this
    exact ⟨k3.1, k3.2.1, k3.2.2, k4.1, k4.2.1, k4.2.2⟩
  have q0 : ∀ p ∈ Ω, Q p 0 0 ≠ 0 := fun p hp e => hQ p hp (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by
    obtain ⟨a1, -, -, a4, -, -⟩ := b1 p hp
    obtain ⟨c1, -, -, c4, -, -⟩ := b2 p hp
    fin_cases i
    · exact e
    · exact c1
    · exact c4
    · exact a1
    · exact a4)
  have aff : ∀ p ∈ Ω, ∀ t r, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r → ∀ x', tPR (p (a t).1, p (a t).2) (p (b r).1, p (b r).2) ⬝ᵥ (Q p *ᵥ x') =
      (tPR (p (a t).1, p (a t).2) (p (b r).1, p (b r).2) ᵥ* Q p) 0 * T (pt (col (lay E N).N1 (Xv E N (y p)) t.val)) (pt (r.val : ℝ)) x' := fun p hp t r o x' => by
    obtain ⟨hA', hc', -⟩ := lay_grid N h (hy p hp) (hn _ (hy p hp))
    rw [Matrix.dotProduct_mulVec]
    refine cell_formc hA' hc' ((okp p hp t r).1 o) _ (fun i hi => ?_) x'
    have e := congrArg p (van0 t r i o ((icp p hp t r i).2 hi))
    rw [map_zero, pp_dot, pQ p hp i, dotProduct_smul, smul_eq_mul] at e
    have e' := (mul_eq_zero.1 e).resolve_left (κ0 p hp i).ne'
    rw [← Matrix.dotProduct_mulVec]
    have et : pp p (tPR (a t) (b r)) = tPR (p (a t).1, p (a t).2) (p (b r).1, p (b r).2) := by
      funext j; fin_cases j <;> simp [pp, tPR]
    rw [← et]; exact e'
  -- the normalization
  have big : 100 < nc E N := by show 100 < (lay E N).N1 + (lay E N).S.card + 100 + 1; omega
  have big' : 100 < mm (lay E N).M1 := by simp only [mm]; omega
  have vn : ∀ u : ℕ, u ≤ 4 → ((u : ℕ) : ZMod (nc E N)).val = u := fun u hu => ZMod.val_cast_of_lt (by omega)
  have vm : ∀ u : ℕ, u ≤ 4 → ((u : ℕ) : ZMod (mm (lay E N).M1)).val = u := fun u hu => ZMod.val_cast_of_lt (by omega)
  have sm : ∀ {y : I → ℝ}, E.Sl y → ∀ u : ℕ, u ≤ 4 → col (lay E N).N1 (Xv E N y) ((u : ℕ) : ZMod (nc E N)).val = u := fun hy u hu => by rw [vn u hu]; exact lay_small N h ⟨hy.bd, hy.ln⟩ u hu
  obtain ⟨px, py, ux, uy, wx, wy, un1, a', ea, ⟨a0, a1, a2⟩, ra⟩ := affN H a ((0 : ℕ) : ZMod (nc E N)) ((1 : ℕ) : ZMod (nc E N)) ((2 : ℕ) : ZMod (nc E N)) (fun p t => col (lay E N).N1 (Xv E N (y p)) t.val)
    (fun p hp => ⟨by have := sm (hy p hp) 0 (by omega); rw [Nat.cast_zero (R := ℝ)] at this; exact this, by have := sm (hy p hp) 1 (by omega); rw [Nat.cast_one (R := ℝ)] at this; exact this, by have := sm (hy p hp) 2 (by omega); rw [Nat.cast_ofNat (R := ℝ)] at this; exact this⟩)
    fun p hp => ⟨Q p 0 1 / Q p 0 0, Q p 0 2 / Q p 0 0, Q p 1 1 / Q p 0 0, Q p 1 2 / Q p 0 0, Q p 2 1 / Q p 0 0, Q p 2 2 / Q p 0 0, fun t => by
      obtain ⟨r, o, -⟩ := C2.row t 0 0
      obtain ⟨e1, e2, -, -⟩ := affine_pt (b1 p hp) (b2 p hp) (aff p hp t r o)
      have := q0 p hp
      constructor
      · field_simp; linear_combination e1
      · field_simp; linear_combination e2⟩
  obtain ⟨qx, qy, ux', uy', wx', wy', un2, b', eb, ⟨c0, c1, c2⟩, rb⟩ := affN H b ((0 : ℕ) : ZMod (mm (lay E N).M1)) ((1 : ℕ) : ZMod (mm (lay E N).M1)) ((2 : ℕ) : ZMod (mm (lay E N).M1)) (fun _ r => (r.val : ℝ))
    (fun p hp => ⟨by simp only [vm 0 (by omega)]; simp, by simp only [vm 1 (by omega)]; simp, by simp only [vm 2 (by omega)]; simp⟩)
    fun p hp => ⟨Q p 0 3 / Q p 0 0, Q p 0 4 / Q p 0 0, Q p 3 3 / Q p 0 0, Q p 3 4 / Q p 0 0, Q p 4 3 / Q p 0 0, Q p 4 4 / Q p 0 0, fun r => by
      obtain ⟨t, o, -⟩ := C1.row r 0 0
      obtain ⟨-, -, e1, e2⟩ := affine_pt (b1 p hp) (b2 p hp) (aff p hp t r o)
      have := q0 p hp
      constructor
      · field_simp; linear_combination e1
      · field_simp; linear_combination e2⟩
  let Nm := HmR px py ux uy wx wy qx qy ux' uy' wx' wy' * Mx
  have uN : IsUnit Nm.det := by
    show IsUnit (HmR px py ux uy wx wy qx qy ux' uy' wx' wy' * Mx).det
    rw [Matrix.det_mul, hmR_det]; exact (un1.mul un2).mul uMx
  let G : Vz E N → Fin 5 → A := fun i => Nm *ᵥ s i
  have sG : ∀ i, s i = Nm⁻¹ *ᵥ G i := fun i => by
    show s i = Nm⁻¹ *ᵥ (Nm *ᵥ s i)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uN, Matrix.one_mulVec]
  have van : ∀ t r i, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r → Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r i → tPR (a' t) (b' r) ⬝ᵥ G i = 0 := fun t r i o hi => by
    show tPR (a' t) (b' r) ⬝ᵥ ((HmR px py ux uy wx wy qx qy ux' uy' wx' wy' * Mx) *ᵥ s i) = 0
    rw [← Matrix.mulVec_mulVec, hmR_dot (ea t) (eb r)]; exact van0 t r i o hi
  -- the vectors at the points
  have G1 : ∀ p ∈ Ω, ∀ i, pp p (G i) ≠ 0 := fun p hp i e => by
    obtain ⟨Z, -, hZ⟩ := fac_sep (PS N h hn h0) ∅ (vf_empty _) i (Set.notMem_empty i)
    have k := hM.pos p hp i Z hZ
    rw [hq, sG, Matrix.dotProduct_mulVec, pp_dot, e, dotProduct_zero] at k
    exact lt_irrefl _ k
  have Gp : ∀ p ∈ Ω, ∀ i, ∃ l : ℝ, l ≠ 0 ∧ pp p (G i) = l • gz E N (y p) i := fun p hp i => by
    obtain ⟨hA', hc', -⟩ := lay_grid N h (hy p hp) (hn _ (hy p hp))
    obtain ⟨l, hl⟩ := ker_c hA' hc' i (pp p (G i)) fun t r o hi => by
      have e := congrArg p (van t r i ((okp p hp t r).2 o) ((icp p hp t r i).2 hi))
      rw [map_zero, pp_dot] at e
      rw [← e, show pp p (tPR (a' t) (b' r)) = tPR (p (a' t).1, p (a' t).2) (p (b' r).1, p (b' r).2) by funext j; fin_cases j <;> simp [pp, tPR], tPR_dot, (ra p hp t).1, (ra p hp t).2, (rb p hp r).1, (rb p hp r).2]
      simp [T, pt]
    exact ⟨l, fun e => G1 p hp i (by rw [hl, e, zero_smul]), hl⟩
  have un : ∀ κ, IsUnit (G (.inr (.inr κ)) 2) ∧ IsUnit (G (.inr (.inr κ)) 4) := fun κ => by
    refine ⟨H.unit _ fun p hp => ?_, H.unit _ fun p hp => ?_⟩ <;> obtain ⟨l, l0, e⟩ := Gp p hp (.inr (.inr κ))
    · have k := congrFun e 2
      rw [show p (G (.inr (.inr κ)) 2) = _ from k]
      exact mul_ne_zero l0 ((lay_grid N h (hy p hp) (hn _ (hy p hp))).2.2.pos κ).1.ne'
    · have k := congrFun e 4
      rw [show p (G (.inr (.inr κ)) 4) = _ from k]
      exact mul_ne_zero l0 ((lay_grid N h (hy p hp) (hn _ (hy p hp))).2.2.pos κ).2.ne'
  -- the integer points
  have O := lay_ok E N h
  have f0 := fv_fr E h0.bd
  have colp : ∀ p ∈ Ω, ∀ t : ZMod (nc E N), ∀ k : ℕ, col (lay E N).N1 (Xv E N v0) t.val = k → col (lay E N).N1 (Xv E N (y p)) t.val = k := fun p hp t k hk => by
    have fp := fv_fr E (hy p hp).bd
    have ht : t.val < nc E N := ZMod.val_lt t
    have c0 := col_code f0 O.slt (t := t.val) (by simp only [nn, card_XS f0]; exact ht)
    have c1 := col_code fp O.slt (t := t.val) (by simp only [nn, card_XS fp]; exact ht)
    have ex : xi (col (lay E N).N1 (Xv E N v0) t.val) = 2 * (k : ℤ) := by have := xi_vl f0 (2 * (k : ℤ)); rw [vl_even] at this; rw [hk]; simpa using this
    rw [c1.1, ← cd_eq f0 fp O.slt ht]
    have : xi (col (lay E N).N1 (XS (lay E N).S (fv E v0)) t.val) = 2 * (k : ℤ) := ex
    rw [this, vl_even]; simp
  obtain ⟨eA, eB⟩ := intR H hA hc van un (fun p hp t k hk => by have e := colp p hp t k hk; have := ra p hp t; rw [e] at this; exact this) rb
    (fun t k hk e => by
      have ht : t = ((k : ℕ) : ZMod (nc E N)) := ZMod.val_injective _ (by
        have e' := sm h0 k (by omega)
        rw [vn k (by omega)] at e' ⊢
        have lt := ZMod.val_lt t
        rcases lt_trichotomy t.val k with q | q | q
        · exact absurd (e.trans e'.symm) (G0.hf _ _ q (by omega)).ne
        · exact q
        · exact absurd (e'.trans e.symm) (G0.hf _ _ q lt).ne)
      rw [ht]
      interval_cases k
      · rw [a0]; simp
      · rw [a1]; simp
      · rw [a2]; simp)
    fun r hr => by
      have hr' : r = ((r.val : ℕ) : ZMod (mm (lay E N).M1)) := (ZMod.natCast_zmod_val r).symm
      generalize r.val = k at hr hr'
      rw [hr']
      interval_cases k
      · rw [c0]; simp
      · rw [c1]; simp
      · rw [c2]; simp
  -- the arithmetic
  obtain ⟨P, HP, aP⟩ := planarR (Ω := Ω) (D := lay E N) (fr := fv E v0) (frp := fun p => fv E (y p)) H O (lay_val E N h h0 (hn v0 h0)) (fun p hp => fv_fr E (hy p hp).bd) a' (fun i => G (.inr (.inr (.inl i))))
    (fun i => (un (.inl i)).1) (fun p hp t => (ra p hp t).1) eA fun i t r o F0 => by
      have := van t r (.inr (.inr (.inl i))) o F0
      rw [eB r, tPR_dot] at this
      unfold cvR
      simp only [ptR] at this
      linear_combination this
  obtain ⟨z, S, -, Pz⟩ := solveR H N h hy HP
  refine ⟨z, S, ?_⟩
  have at' : ∀ t, a' t = ptR (cR E N z t.val) := fun t => (aP t).trans (cR_code h N h0 H S (ZMod.val_lt t) HP.ev Pz)
  -- the comparison
  have Gr := gridR h hn H S N h0
  have cmp : ∀ i, ∃ u : A, IsUnit u ∧ G i = u • xR E N z i := fun i => by
    let J' := {x : ZMod (nc E N) × ZMod (mm (lay E N).M1) // okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) x.1 x.2 ∧ Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) x.1 x.2 i}
    have : Fintype J' := Fintype.ofFinite J'
    let Φ : Matrix J' (Fin 5) A := Matrix.of fun x => tR (cR E N z x.1.1.val) (x.1.2.val : A)
    let X1 : Matrix (Fin 5) (Fin 1) A := Matrix.of fun j _ => xR E N z i j
    have xp : ∀ p ∈ Ω, ∀ w : Fin 1 → ℝ, X1.map p *ᵥ w = w 0 • gz E N (pz p z) i := fun p hp w => by
      funext j
      simp [X1, Matrix.mulVec, dotProduct, xR_res h H S N hp i j, mul_comm]
    obtain ⟨w, hw⟩ := ker_eq H X1 Φ (by
        ext x j
        show (fun j => tR (cR E N z x.1.1.val) (x.1.2.val : A) j) ⬝ᵥ (fun j => xR E N z i j) = 0
        exact cellR Gr (ZMod.val_lt _) (ZMod.val_lt _) i (form_c hA hc i x.2.1 x.2.2))
      (fun p hp w hw => by
        rw [xp p hp] at hw
        have hA' := lay_grid N h (S.sl hp) (hn _ (S.sl hp))
        funext j; fin_cases j
        exact (smul_eq_zero.1 hw).resolve_right (gv_ne hA'.1 hA'.2.1 i))
      (fun p hp w hw => by
        have hA' := lay_grid N h (S.sl hp) (hn _ (S.sl hp))
        obtain ⟨l, hl⟩ := ker_c hA'.1 hA'.2.1 i w fun t r o hi => by
          have sg := same_sl h hn N h0 (S.sl hp)
          have := congrFun hw ⟨(t, r), (okc_same sg t r).2 o, (incc_same sg t r i).2 hi⟩
          rw [← cR_res h H S (ZMod.val_lt t) hp, ← map_natCast p r.val]
          rw [← show _ = T (pt (p (cR E N z t.val))) (pt (p (r.val : A))) w from tR_dot' p _ _ w]
          exact this
        exact ⟨fun _ => l, by rw [xp p hp]; exact hl⟩)
      (z := G i) (by
        funext x
        have := van x.1.1 x.1.2 i x.2.1 x.2.2
        rw [at', eB] at this
        exact this)
    have e : G i = w 0 • xR E N z i := by
      rw [hw]; funext j; simp [X1, Matrix.mulVec, dotProduct, mul_comm]
    exact ⟨w 0, H.unit _ fun p hp k => G1 p hp i (by rw [e, pp_smul, k, zero_smul]), e⟩
  choose u hu1 hu2 using cmp
  refine ⟨u, fun Z => q Z ᵥ* Nm⁻¹, hu1, fun i Z => ?_⟩
  rw [hq, sG, hu2, Matrix.dotProduct_mulVec, dotProduct_smul, smul_eq_mul]

end

end PT4.PrintedJ
