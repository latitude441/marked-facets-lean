/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Values
public import Library.PrintedRing.IntegerPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# The arithmetic over a ring with points

=== SOURCE
Section A.10, proof of (R2), "the arithmetic": the home caps, the copy caps, the caps of the sums and the square caps give, over the ring, a solution x of Σ with a(z) = (z(x), z(x)^2) for all columns z.

=== HAND PROOF
The columns are addressed by codes: 2m for the integer column m, 2p + 1 for the column with the integer part p.
(1) A chord cap has two columns in one row and two in the next one, so the two chords are parallel, because the coefficient of the square is a unit (`crossR`). A square cap gives the equation (2+u)² + (m-2)² = (14+w)(u+m), because 10 and 14+w are units (`sq_algR`).
(2) Three chords give a(4+P+x) = (u+4, (u+4)²) and a(P+x) = (u, u²) for the home columns of a variable (`homeR`), two chords the same for each copy (`copyR`), one chord the sum: the difference of the two sides times two units is 0.
(3) u + m = 2/3 is a consequence of the sums at the real points, so it is true over the ring (`um_R`). With the equation of the square cap this is the square step of Σ.
Each element that is divided by is not 0 at the points of Ω, because it is not 0 at the real solutions.

=== STATEMENTS
`PAR`, **`planarR`**, **`solveR`**.
FIDELITY. The hypotheses of `planarR` are: points a(t) over A that are the integer points at the integer columns, vectors W of the caps with a unit as the coefficient of the square, zeros at the rims. `solveR` gives a solution over (A, Ω) in the sense of `SolR`, whose value at each point p is the given real solution.
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed)

section

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- the value of the vector W at the cell (p, (r, r^2)) -/
def cvR (p : A × A) (r : A) (W : Fin 5 → A) : A := W 0 + p.1 * W 1 + p.2 * W 2 + r * W 3 + r ^ 2 * W 4

/-- CROSS RULE OVER A: two chords in level lines of one form are parallel -/
theorem crossR {W : Fin 5 → A} (hu : IsUnit (W 2)) {p1 p2 p3 p4 : A × A} {r r' : A} (h1 : cvR p1 r W = 0) (h2 : cvR p2 r W = 0) (h3 : cvR p3 r' W = 0) (h4 : cvR p4 r' W = 0) :
    (p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1) = 0 := by
  unfold cvR at *
  refine hu.mul_right_eq_zero.1 ?_
  linear_combination (p2.1 - p1.1) * (h4 - h3) - (p4.1 - p3.1) * (h2 - h1)

/-- SQUARE RULE OVER A -/
theorem sq_algR (H : RealPointed A Ω) {W : Fin 5 → A} (hu : IsUnit (W 2)) {E T u m w : A} (hq : IsUnit (14 + w))
    (r1 : cvR (ptR E) (T + 5) W = 0) (r2 : cvR (ptR E) (T - 5) W = 0) (r3 : cvR (ptR (E + (14 + w))) (T + 5) W = 0) (r4 : cvR (ptR (E + (2 + u))) (T + 7) W = 0)
    (r5 : cvR (ptR (E + (-2 + m))) (T + 1) W = 0) : (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m) := by
  simp only [cvR, ptR] at *
  have u10 : IsUnit (10 : A) := num_unit H 10
  have g1 : W 3 + 2 * T * W 4 = 0 := u10.mul_right_eq_zero.1 (by linear_combination r1 - r2)
  have f1 : W 1 + W 2 * (2 * E + (14 + w)) = 0 := hq.mul_right_eq_zero.1 (by linear_combination r3 - r1)
  refine sub_eq_zero.1 (hu.mul_right_eq_zero.1 ?_)
  linear_combination r4 + r5 - 2 * r1 + 2 * g1 - (u + m) * f1

/-- HOME CAPS OVER A -/
theorem homeR (H : RealPointed A Ω) {P u v u' v' : A} (h1 : (u' - (P - 5)) * (v - (P - 1) ^ 2) - (v' - (P - 5) ^ 2) * (u - (P - 1)) = 0) (h2 : (u' - (P - 4)) * (v - P ^ 2) - (v' - (P - 4) ^ 2) * (u - P) = 0)
    (h3 : (u' - (P - 3)) * ((P + 1) ^ 2 - v) - (v' - (P - 3) ^ 2) * ((P + 1) - u) = 0) : u' = u + 4 ∧ v' = (u + 4) ^ 2 ∧ v = u ^ 2 := by
  have u2 : IsUnit (2 : A) := num_unit H 2
  have u8 : IsUnit (8 : A) := num_unit H 8
  have a : u' = u + 4 := sub_eq_zero.1 (u2.mul_right_eq_zero.1 (by linear_combination (h3 - h1) + 2 * h2))
  subst a
  have b : v' = v + 8 * u + 16 := sub_eq_zero.1 (u2.mul_right_eq_zero.1 (by linear_combination -(h3 + h1)))
  subst b
  have c : v = u ^ 2 := sub_eq_zero.1 (u8.mul_right_eq_zero.1 (by linear_combination h2))
  exact ⟨rfl, by rw [c]; ring, c⟩

/-- COPY CAPS OVER A -/
theorem copyR {u U V i D : A} (h1 : ((i + D) - u) * (V - i ^ 2) - ((i + D) ^ 2 - u ^ 2) * (U - i) = 0) (h2 : ((i + 1 + D) - u) * (V - (i + 1) ^ 2) - ((i + 1 + D) ^ 2 - u ^ 2) * (U - (i + 1)) = 0)
    (n1 : IsUnit (i + D - u)) (n2 : IsUnit (i + 1 + D - u)) : U = u + D ∧ V = (u + D) ^ 2 := by
  have a : V - i ^ 2 - (i + D + u) * (U - i) = 0 := n1.mul_right_eq_zero.1 (by linear_combination h1)
  have b : V - (i + 1) ^ 2 - (i + 1 + D + u) * (U - (i + 1)) = 0 := n2.mul_right_eq_zero.1 (by linear_combination h2)
  have c : U = u + D := by linear_combination a - b
  exact ⟨c, by rw [c] at a; linear_combination a⟩

/-! ## The points of the columns, by codes -/

/-- planar points over A for the codes of the columns -/
structure PAR (Ω : Set (A →+* ℝ)) {Q R : Type} (D : Dat Q R) (frp : (A →+* ℝ) → ℤ → ℝ) (P : ℤ → A × A) : Prop where
  ev : ∀ m : ℕ, m ≤ D.N1 + 100 → P (2 * m) = ptR (m : A)
  res : ∀ p ∈ Ω, ∀ y, Cd D.N1 D.S y → p (P y).1 = vl (frp p) y
  crs : ∀ q, ((P (D.o2 q)).1 - (P (D.o1 q)).1) * ((P (D.o4 q)).2 - (P (D.o3 q)).2) - ((P (D.o2 q)).2 - (P (D.o1 q)).2) * ((P (D.o4 q)).1 - (P (D.o3 q)).1) = 0
  sq : ∀ r, ∀ u m w : A, P (2 * D.e r + 5) = ptR ((D.e r : A) + (2 + u)) → P (2 * D.e r + -3) = ptR ((D.e r : A) + (-2 + m)) → P (2 * D.e r + 29) = ptR ((D.e r : A) + (14 + w)) → IsUnit (14 + w) →
    (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m)

theorem PAR.evz {Q R : Type} {D : Dat Q R} {frp : (A →+* ℝ) → ℤ → ℝ} {P : ℤ → A × A} (h : PAR Ω D frp P) (m : ℤ) (h1 : 0 ≤ m) (h2 : m ≤ D.N1 + 100) : P (2 * m) = ptR (m : A) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [h.ev k (by omega)]; simp

section

variable {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ} {frp : (A →+* ℝ) → ℤ → ℝ}
/-- FROM THE COLUMNS AND THE CAPS TO THE POINTS BY CODES -/
theorem planarR (H : RealPointed A Ω) (O : D.Ok) (V : D.Val fr) (Vp : ∀ p ∈ Ω, Fr (frp p)) (a : ZMod (D.N1 + D.S.card + 100 + 1) → A × A) (W : Q ⊕ R → Fin 5 → A) (hu : ∀ i, IsUnit (W i 2))
    (ra : ∀ p ∈ Ω, ∀ t, p (a t).1 = col D.N1 (XS D.S (frp p)) t.val)
    (ha : ∀ t, ∀ k : ℕ, col D.N1 (XS D.S fr) t.val = k → a t = ptR (k : A))
    (hc : ∀ (i : Q ⊕ R) t r, okc D.N1 D.M1 D.S.card (XS D.S fr) (D.C fr) t r → (D.C fr i).F (col D.N1 (XS D.S fr) t.val) (r.val : ℝ) = 0 → cvR (a t) (r.val : A) (W i) = 0) :
    ∃ P : ℤ → A × A, PAR Ω D frp P ∧ ∀ t : ZMod (D.N1 + D.S.card + 100 + 1), a t = P (xi (col D.N1 (XS D.S fr) t.val)) := by
  have hX : (XS D.S fr).card = D.S.card := card_XS V.f _
  have hlt := O.slt
  have co := Dat.code O V
  have S0 := Dat.sys O V
  have nneq : nn D.N1 (XS D.S fr) = D.N1 + D.S.card + 100 + 1 := by simp only [nn, hX]
  have cc := fun (t : ZMod (D.N1 + D.S.card + 100 + 1)) => col_code V.f hlt (t := t.val) (by rw [nneq]; exact ZMod.val_lt t)
  have tau : ∀ y, Cd D.N1 D.S y → ∃ t : ZMod (D.N1 + D.S.card + 100 + 1), xi (col D.N1 (XS D.S fr) t.val) = y ∧ col D.N1 (XS D.S fr) t.val = vl fr y := by
    intro y hy
    obtain ⟨t, h1, h2, h3⟩ := code_surj V.f hlt hy
    rw [nneq] at h1
    have v : ((t : ℕ) : ZMod (D.N1 + D.S.card + 100 + 1)).val = t := ZMod.val_cast_of_lt h1
    exact ⟨(t : ZMod _), by rw [v]; exact ⟨h3, h2⟩⟩
  choose! τ hτ using tau
  have mono : ∀ t t' : ZMod (D.N1 + D.S.card + 100 + 1), t.val < t'.val → xi (col D.N1 (XS D.S fr) t.val) < xi (col D.N1 (XS D.S fr) t'.val) :=
    fun t t' q => code_lt V.f hlt q (by rw [nneq]; exact ZMod.val_lt t')
  have inj : ∀ (t : ZMod (D.N1 + D.S.card + 100 + 1)) (y : ℤ), Cd D.N1 D.S y → xi (col D.N1 (XS D.S fr) t.val) = y → t = τ y := by
    intro t y hy e
    apply ZMod.val_injective
    rcases Nat.lt_trichotomy t.val (τ y).val with q | q | q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
    · exact q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
  have ev : ∀ m : ℕ, m ≤ D.N1 + 100 → a (τ (2 * m)) = ptR (m : A) := by
    intro m hm
    refine ha _ m ?_
    rw [(hτ (2 * m) (Or.inl ⟨m, hm, rfl⟩)).2, vl_even]; simp
  have rval : ∀ z : ℕ, z < mm D.M1 → ((z : ℕ) : ZMod (mm D.M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have V0 : ∀ (i : Q ⊕ R), ∀ y, Cd D.N1 D.S y → ∀ z : ℕ, z < mm D.M1 → D.Rm i y z → cvR (a (τ y)) (z : A) (W i) = 0 := by
    intro i y hy z hz hR
    have F0 : (D.C fr i).F (col D.N1 (XS D.S fr) (τ y).val) (((z : ℕ) : ZMod (mm D.M1)).val : ℝ) = 0 := by
      rw [rval z hz, (hτ y hy).2]; exact (co.zero i y hy z).2 hR
    have q := hc i (τ y) (z : ZMod (mm D.M1)) (rim_okc S0 hX i _ _ F0) F0
    rwa [rval z hz] at q
  refine ⟨fun y => a (τ y), ⟨ev, fun p hp y hy => by
    have ht : (τ y).val < D.N1 + D.S.card + 100 + 1 := ZMod.val_lt _
    have k := (col_code (Vp p hp) O.slt (t := (τ y).val) (by simp only [nn, card_XS (Vp p hp)]; exact ht)).1
    rw [← cd_eq V.f (Vp p hp) O.slt ht, (hτ y hy).1] at k
    rw [ra p hp]; exact k, ?_, ?_⟩, fun t => ?_⟩
  · -- chord caps
    intro q
    have l := O.low (.inl q)
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inl q) := ⟨(D.T (.inl q)).toNat, by unfold Dat.T; omega⟩
    have hT' : T + 1 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have o := O.ord q
    have R0 : ∀ y : ℤ, (D.Rm (.inl q) y (T : ℕ) ↔ y = D.o1 q ∨ y = D.o2 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; omega
    have R1 : ∀ y : ℤ, (D.Rm (.inl q) y (T + 1 : ℕ) ↔ y = D.o3 q ∨ y = D.o4 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; push_cast; omega
    obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    exact crossR (hu (.inl q)) (V0 _ _ c1.cd T (by omega) ((R0 _).2 (Or.inl rfl))) (V0 _ _ c2.cd T (by omega) ((R0 _).2 (Or.inr rfl)))
      (V0 _ _ c3.cd (T + 1) hT' ((R1 _).2 (Or.inl rfl))) (V0 _ _ c4.cd (T + 1) hT' ((R1 _).2 (Or.inr rfl)))
  · -- square caps
    intro r u m w hu' hm hw hq
    have l := O.low (.inr r)
    have e3 := O.e3 r
    obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inr r) := ⟨(D.T (.inr r)).toNat, by unfold Dat.T; omega⟩
    have hT' : 5 ≤ T ∧ T + 7 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have h5 : ((T - 5 : ℕ) : A) = (T : A) - 5 := by rw [Nat.cast_sub hT'.1]; norm_num
    have hE : a (τ (2 * D.e r)) = ptR (D.e r : A) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, D.e r = n := ⟨(D.e r).toNat, by omega⟩
      rw [hn, ev n (by omega)]; simp
    have Rs : ∀ y z : ℤ, D.Rm (.inr r) y z ↔ QR (y - 2 * D.e r) (z - D.T (.inr r)) := fun y z => Iff.rfl
    have r1 := V0 _ _ c0.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r2 := V0 _ _ c0.cd (T - 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r3 := V0 _ _ c3.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r4 := V0 _ _ c1.cd (T + 7) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r5 := V0 _ _ c2.cd (T + 1) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    rw [hE] at r1 r2
    rw [hw] at r3; rw [hu'] at r4; rw [hm] at r5
    rw [h5] at r2
    push_cast at r1 r3 r4 r5
    exact sq_algR H (hu (.inr r)) hq r1 r2 r3 r4 r5
  · show a t = a (τ _)
    rw [← inj t _ (cc t).2 rfl]

end

end

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] {E : ES I K J} {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

/-- u + m = 2/3 over A -/
theorem um_R (h : E.Ok) {v0 : I → ℝ} (h0 : v0 ∈ Lw E) {z : I → A} (ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)) (r : J) :
    3 * (z (E.m r) + z (E.u r)) = 2 := by
  have k := vanQ h0 ln (3 * (X (E.m r) + X (E.u r)) - 2) fun y hy => by
    have := h.um y hy.1 hy.2 r
    simp only [map_sub, map_mul, map_add, map_ofNat, aeval_X]
    rw [this]; ring
  simp only [map_sub, map_mul, map_add, map_ofNat, aeval_X] at k
  linear_combination k

/-- THE SOLUTION OF PLANAR DATA OVER THE RING -/
theorem solveR (H : RealPointed A Ω) (N : ℕ) (h : E.Ok) {vp : (A →+* ℝ) → I → ℝ} (hsl : ∀ p ∈ Ω, E.Sl (vp p)) {P : ℤ → A × A} (HP : PAR Ω (lay E N) (fun p => fv E (vp p)) P) :
    ∃ z : I → A, SolR Ω E z ∧ (∀ p ∈ Ω, pz p z = vp p) ∧ ∀ j : Jc I K J, P (2 * (pl j : ℤ) + 1) = ptR ((pl j : A) + z (E.nm j)) := by
  have O := lay_ok E N h
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ J)) + 100 := rfl
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  have Hm : ∀ i : I, ∃ x : A, P (2 * (hp i : ℤ) + 1) = ptR ((hp i : A) + x) ∧ P (2 * ((hp i : ℤ) + 4) + 1) = ptR ((hp i : A) + 4 + x) := by
    intro i
    have b1 := hp_lt' i; have b2 := h15 i
    have a1 := HP.crs (.inl (i, .x)); have a2 := HP.crs (.inl (i, .y)); have a3 := HP.crs (.inl (i, .z))
    simp only [lay, o1, o2, o3, o4] at a1 a2 a3
    rw [HP.evz _ (by omega) (by omega), HP.evz _ (by omega) (by omega)] at a1 a2 a3
    simp only [ptR] at a1 a2 a3
    push_cast at a1 a2 a3
    obtain ⟨r1, r2, r3⟩ := homeR H (P := (hp i : A)) (u := (P (2 * (hp i : ℤ) + 1)).1) (v := (P (2 * (hp i : ℤ) + 1)).2) (u' := (P (2 * ((hp i : ℤ) + 4) + 1)).1) (v' := (P (2 * ((hp i : ℤ) + 4) + 1)).2)
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
    refine ⟨(P (2 * (hp i : ℤ) + 1)).1 - hp i, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [ptR]; ring
    · simp only [ptR]; rw [r3]; ring
    · simp only [ptR]; rw [r1]; ring
    · simp only [ptR]; rw [r2]; ring
  choose z h1 h4 using Hm
  have res : ∀ p ∈ Ω, ∀ i, p (z i) = vp p i := fun p hp' i => by
    have k := HP.res p hp' _ (cbO E N (.inl (i, false))).cd
    have e : (2 * (pl (.inl (i, false) : Jc I K J) : ℤ) + 1) = 2 * (hp i : ℤ) + 1 := rfl
    simp only [e] at k
    rw [h1 i, vl_odd, fv_h] at k
    simp only [ptR, map_add, map_natCast, Int.cast_natCast] at k
    linarith
  have cp : ∀ t s, P (2 * (sl I t s : ℤ) + 1) = ptR ((sl I t s : A) + z (E.nt t s)) := by
    intro t s
    have b1 := hp_lt (E.nt t s) t s; have b2 := h15 (E.nt t s); have b3 := sl_lt (I := I) t s
    have c1 := cm_bd E t s false; have c2 := cm_bd E t s true
    have a1 := HP.crs (.inr (.inl (t, s, false))); have a2 := HP.crs (.inr (.inl (t, s, true)))
    have cc : cm E t s true = cm E t s false + 1 := by unfold cm; simp
    simp only [lay, o1, o2, o3, o4] at a1 a2
    rw [HP.evz _ (by omega) (by omega), HP.evz _ (by omega) (by omega), h1] at a1 a2
    rw [cc] at a2
    simp only [ptR] at a1 a2
    push_cast at a1 a2
    have m2 : (hp (E.nt t s) : ℝ) + 2 ≤ cm E t s false := by exact_mod_cast c1.1
    have D0 : (hp (E.nt t s) : ℝ) + 24 ≤ sl I t s := by exact_mod_cast b1
    obtain ⟨r1, r2⟩ := copyR (u := (hp (E.nt t s) : A) + z (E.nt t s)) (U := (P (2 * (sl I t s : ℤ) + 1)).1) (V := (P (2 * (sl I t s : ℤ) + 1)).2) (i := (cm E t s false : A)) (D := (sl I t s : A) - hp (E.nt t s))
      (by linear_combination a1) (by linear_combination a2)
      (H.unit _ fun p hp' => by have k := (hsl p hp').bd (E.nt t s); simp only [map_sub, map_add, map_natCast, map_intCast, res p hp']; intro q; linarith)
      (H.unit _ fun p hp' => by have k := (hsl p hp').bd (E.nt t s); simp only [map_sub, map_add, map_natCast, map_intCast, map_one, res p hp']; intro q; linarith)
    exact Prod.ext (by rw [r1]; simp only [ptR]; ring) (by rw [r2]; simp only [ptR]; ring)
  have ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A) := by
    intro k
    have a := HP.crs (.inr (.inr k))
    have g := h.g01 k
    have b3 := sl_lt (I := I) (Sum.inl k : K ⊕ J) .x
    simp only [lay, o1, o2, o3, o4] at a
    rw [cp, cp, cp, HP.evz _ (by omega) (by simp only [sl, PT4.Gf.off] at b3; omega)] at a
    simp only [ptR, sl, PT4.Gf.off, ES.nt] at a
    push_cast at a
    have g0 : (0 : ℝ) ≤ E.g k := by rcases g with q | q <;> rw [q] <;> norm_num
    have v1 : IsUnit (28 + (E.g k : A) - z (E.c k)) := H.unit _ fun p hp' => by have a3 := (hsl p hp').bd (E.c k); simp only [map_sub, map_add, map_intCast, map_ofNat, res p hp']; intro q; linarith
    have v2 : IsUnit (4 + z (E.b k) - z (E.a k)) := H.unit _ fun p hp' => by have a1 := (hsl p hp').bd (E.a k); have a2 := (hsl p hp').bd (E.b k); simp only [map_sub, map_add, map_ofNat, res p hp']; intro q; linarith
    have key : ((28 + (E.g k : A) - z (E.c k)) * (4 + z (E.b k) - z (E.a k))) * (z (E.a k) + z (E.b k) - z (E.c k) - E.g k) = 0 := by linear_combination a
    have := (v1.mul v2).mul_right_eq_zero.1 key
    linear_combination this
  obtain ⟨o, ho⟩ := H.ne
  refine ⟨z, ⟨ln, fun r => ?_, fun p hp' i => by rw [res p hp' i]; exact (hsl p hp').bd i⟩, fun p hp' => funext (res p hp'), ?_⟩
  · have x1 := cp (.inr r) .x; have x2 := cp (.inr r) .y; have x3 := cp (.inr r) .z
    have q := HP.sq r (z (E.u r)) (z (E.m r)) (z (E.w r))
      (by have e : 2 * (lay E N).e r + 5 = 2 * (sl I (Sum.inr r : K ⊕ J) .y : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x2]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + -3 = 2 * (sl I (Sum.inr r : K ⊕ J) .x : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x1]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + 29 = 2 * (sl I (Sum.inr r : K ⊕ J) .z : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x3]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (H.unit _ fun p hp' => by have k := (hsl p hp').bd (E.w r); simp only [map_add, map_ofNat, res p hp']; intro q; linarith)
    have um := um_R h ⟨(hsl o ho).bd, (hsl o ho).ln⟩ ln r
    linear_combination -3 * q - (14 + z (E.w r)) * um
  · rintro (⟨i, b⟩ | ⟨t, s⟩)
    · cases b
      · exact h1 i
      · have := h4 i
        simp only [pl, ES.nm]; push_cast; exact this
    · exact cp t s

end

end PT4.PrintedJ
