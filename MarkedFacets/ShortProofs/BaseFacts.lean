/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.BaseHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. The four facts (B1) to (B4) about the base host with its cap family 𝒞.

(B1). By Step A.f the arithmetic caps are not positive only in bands of rows, which are not neighbours of each other and lie in 2 ≤ z ≤ M_0 - 22,
below the window. These cells and all their neighbours are in the region x ≤ N_1 - 2, z ≤ M_1 - 1, in which all frame caps are positive by Step A.g.
The window is in this region also. So a hole cell of an arithmetic cap is no hole or rim cell of a frame cap or a neighbour of one, and (S0) and (S1)
hold for the whole family. In the window all caps are positive. The bounds of the window are integers, so it is fixed by the order of the columns
which cells belong to it. The signs of the caps at the cells do not depend on y. So by Step A.e the vertices of the set where all caps are
non-negative and their zero lists do not depend on y either, as sets of names.

(B2). 𝒪 is the set of the cells at which no cap is negative, outside the window. At a rim cell no other cap is negative, by (S0), and a rim cell is
not in the window. So the rim cells are in 𝒪. The extreme rows and columns have no hole cells and are outside the window, so they are in 𝒪. So each
cell of 𝒪 has the cell of its row in the first column as a neighbour in the chain, and all cells of the first column are in 𝒪. So any two cells of 𝒪
are joined by a chain. Three cells of 𝒪 in each row and in each column: two are the border cells, and the third is a rim cell, at (i - 1, j) for the
caps D(i, j) and at (ξ, j - 1) for the caps E(ξ, j).

(B3). For a row j that is not the first or the last take the frame caps of the family (1). Their pairs (i, i + 1) of consecutive integer columns start
four apart, so there are three pairs with no two starts equal or cyclically consecutive. By substitution each of these caps is 0 at (i, j ± 1), at (i
+ 1, j ± 1), and at (t, j) for one more column t. For the columns take the family (4) in the same way.

(B4). Let a be a cap in 𝒞, and let φ be a function of the family that is 0 at all cells of 𝒪 at which a is 0. The rim of a contains the four corners
of a rectangle and one more cell in general position. So by Step A.d φ is a multiple of a. Let a be the side v_t, which is 0 at the columns t and t +
1. A function of the family at a fixed column is a quadratic function of z with a coefficient that is common to all columns. Three zeros in the column
t make it 0 for all z, so φ does not depend on z there. What is left is a quadratic function of x that is 0 at both columns, so it is a multiple of
the side. The sides u_c are treated in the same way.

=== STATEMENTS
* st_basefacts : for the input data `Base` with the assumptions `Base.Ok` (any index set Y, any values with the stated equations and bounds), (B1) to
  (B4) as one theorem. (B1) has three parts: each column has one name for all y; (S0), (S1) and positivity in the window; and for y, y' the same
  signs, the same set 𝒪 (`Out`), and a bijection of the vertices that keeps all zero lists. (B2): the cells where a cap is 0 are in 𝒪; three different
  cells of 𝒪 in each row and in each column; the border cells; and the chain, as a path in 𝒪 in which consecutive cells have a common row or column.
  (B3) is stated for rows and for columns, with `nxt` for the next column in the cyclic order. (B4) for caps, for the sides v_t and for the sides u_c.
  This is the statement of the paper. Difference: Y is any set of values with the printed equations and bounds. No hypothesis is added. Used from the
  library: Steps A.d, A.e, A.f and A.g.
-/

open Set
open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)
open PT4.Cls (Od EE Grid Sys0 chord Ch)
open PT4.Gf (kq sqc)
open PT4.Per (cv In XF Names)
open PL.M1 PL.M1.Base

namespace MarkedFacetsShort.BaseFacts

variable {B : Base}

/-- every cap that is not positive at a cell of the arithmetic: the place `10 ≤ x ≤ N_1 - 3`, and a band `[c - 8, c + 8]` within `[2, M_0 - 22]`; two bands are not adjacent -/
theorem band (O : B.Ok) (y : B.Y) (κ : B.AC) (σ : Cell B.nC (mm B.M1)) (h : B.cap y (.inl κ) (cel (B.xc y) B.zc σ) ≤ 0) :
    10 ≤ B.xc y σ.1 ∧ B.xc y σ.1 ≤ B.N1 - 3 ∧ (B.ce κ : ℤ) - 8 ≤ σ.2.1 ∧ (σ.2.1 : ℤ) ≤ B.ce κ + 8 := by
  obtain ⟨τ, ⟨-, e⟩, -⟩ := col_nm O y σ.1
  have := (st_arsign O).2.1 y κ τ σ.2.1 (by rw [← e]; exact h)
  rwa [← e] at this

theorem band_ne {κ κ' : B.AC} (ne : κ ≠ κ') : (B.ce κ : ℤ) + 20 ≤ B.ce κ' ∨ (B.ce κ' : ℤ) + 20 ≤ B.ce κ := by
  have : (B.rk κ).1 ≠ (B.rk κ').1 := fun e => ne (B.rk.injective (Fin.ext e))
  unfold Base.ce; push_cast; omega

/-- the positivity region of the frame -/
theorem fr_pos (O : B.Ok) (y : B.Y) (d) (σ : Cell B.nC (mm B.M1)) (h : B.xc y σ.1 < B.N1) (h' : σ.2.1 + 1 ≤ B.M1) : 0 < B.cap y (.inr d) (cel (B.xc y) B.zc σ) :=
  (st_frameok (N1 := B.N1) (M1 := B.M1) (frame O y) (cardL O y)).2.2 d σ h (by show (σ.2.1 : ℝ) ≤ B.M1 - 1; have : (σ.2.1 : ℝ) + 1 ≤ B.M1 := (by exact_mod_cast h'); linarith)

/-- a hole or rim cell of the arithmetic and each neighbour of it are in the positivity region of the frame -/
theorem band_nb (O : B.Ok) (y : B.Y) (κ : B.AC) (σ σ' : Cell B.nC (mm B.M1)) (h : B.cap y (.inl κ) (cel (B.xc y) B.zc σ) ≤ 0) (nb : σ' = σ ∨ PL.M1.Nb σ σ') :
    B.xc y σ'.1 < B.N1 ∧ σ'.2.1 + 1 ≤ B.M1 := by
  obtain ⟨a1, a2, a3, a4⟩ := band O y κ σ h
  have b := ce_bd κ
  have m := M1_eq (B := B)
  have mv : mm B.M1 = B.M1 + 100 + 1 := rfl
  have H0 := O.H0
  have hg := (names O).good y
  rcases nb with rfl | nb
  · exact ⟨by linarith, by omega⟩
  obtain ⟨⟨t, ht⟩, ⟨r, hr⟩⟩ := σ
  obtain ⟨⟨t', ht'⟩, ⟨r', hr'⟩⟩ := σ'
  dsimp only at a1 a2 a3 a4 ⊢
  rcases nb with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩
  · have q := congrArg Fin.val e; have q' := congrArg Fin.val e'; rw [nxt_val] at q'; dsimp only at q q'
    subst q; refine ⟨by linarith, ?_⟩; split_ifs at q' <;> omega
  · have q := congrArg Fin.val e; have q' := congrArg Fin.val e'; rw [nxt_val] at q'; dsimp only at q q'
    subst q; refine ⟨by linarith, ?_⟩; split_ifs at q' <;> omega
  · have q := congrArg Fin.val e; have q' := congrArg Fin.val e'; rw [nxt_val] at q'; dsimp only at q q'
    subst q; refine ⟨?_, by omega⟩
    split_ifs at q' with c
    · subst q'
      have n := (col_next hg (t := t) (lt_nn O y ⟨t + 1, ht'⟩)).2
      have x1 := (PT4.Arith.le_iff_xi (B.xc y ⟨t, ht⟩) ((B.N1 : ℤ) - 3)).1 (by push_cast; exact a2)
      refine (PT4.Arith.lt_iff_xi (B.xc y ⟨t + 1, ht'⟩) (B.N1 : ℤ)).2 ?_
      have x1 : xi (col B.N1 (XF (B.ξ y)) t) ≤ 2 * ((B.N1 : ℤ) - 3) := x1
      show xi (col B.N1 (XF (B.ξ y)) (t + 1)) < _
      omega
    · subst q'
      have z : B.xc y ⟨0, ht'⟩ = 0 := col_first hg
      rw [z]; linarith
  · have q := congrArg Fin.val e; have q' := congrArg Fin.val e'; rw [nxt_val] at q'; dsimp only at q q'
    subst q; refine ⟨?_, by omega⟩
    split_ifs at q' with c
    · have : B.xc y ⟨t', ht'⟩ < B.xc y ⟨t, ht⟩ := xc_mono O y (by show t' < t; omega)
      linarith
    · subst q'
      have z : B.xc y ⟨0, ht⟩ = 0 := col_first hg
      rw [z] at a1; linarith

theorem nb_comm {n m : ℕ} {σ σ' : Cell n m} (h : PL.M1.Nb σ σ') : PL.M1.Nb σ' σ := by
  rcases h with ⟨e, a⟩ | ⟨e, a⟩
  · exact Or.inl ⟨e.symm, a.symm⟩
  · exact Or.inr ⟨e.symm, a.symm⟩

/-- (B1): (S0) and (S1) for all caps, and the hole cells are inside -/
theorem S_new (O : B.Ok) (y : B.Y) : S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧
    ∀ κ (σ : Cell B.nC (mm B.M1)), B.cap y κ (cel (B.xc y) B.zc σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < B.nC ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm B.M1 := by
  have mv : mm B.M1 = B.M1 + 100 + 1 := rfl
  have m := M1_eq (B := B)
  have ins : ∀ κ (σ : Cell B.nC (mm B.M1)), B.cap y κ (cel (B.xc y) B.zc σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < B.nC ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm B.M1 := by
    rintro (κ | d) σ h
    · obtain ⟨a1, a2, a3, a4⟩ := band O y κ σ h.le
      have b := ce_bd κ
      refine ⟨Nat.pos_of_ne_zero fun q => ?_, ?_, by omega, by omega⟩
      · have : B.xc y σ.1 = 0 := by show col _ _ _ = _; rw [q]; exact col_first ((names O).good y)
        linarith
      · by_contra q
        have c := PT4.Arith.col_cases ((names O).good y) (lt_nn O y σ.1)
        rw [cardL O y] at c
        have e : σ.1.1 = B.N1 + B.cL + 100 := by have := σ.1.2; have : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                                                 omega
        rcases c with c | c
        · omega
        · have : B.xc y σ.1 = (σ.1.1 : ℝ) - B.cL := c.2.2
          rw [e] at this; push_cast at this; linarith
    · exact (st_frameok (N1 := B.N1) (M1 := B.M1) (frame O y) (cardL O y)).1.2.2 d σ h
  refine ⟨?_, ?_, ins⟩
  · rintro (κ | d) (κ' | d') ne σ h
    · by_contra k
      have a := band O y κ σ h.le; have b := band O y κ' σ (not_lt.1 k)
      have := band_ne (fun q => ne (by rw [q]) : κ ≠ κ')
      omega
    · obtain ⟨a, b⟩ := band_nb O y κ σ σ h.le (Or.inl rfl)
      exact fr_pos O y d' σ a b
    · by_contra k
      obtain ⟨a, b⟩ := band_nb O y κ' σ σ (not_lt.1 k) (Or.inl rfl)
      exact lt_asymm h (fr_pos O y d σ a b)
    · exact (st_frameok (N1 := B.N1) (M1 := B.M1) (frame O y) (cardL O y)).1.1 d d' (fun q => ne (by rw [q])) σ h
  · rintro (κ | d) (κ' | d') ne σ σ' h h' nb
    · have a := band O y κ σ h.le; have b := band O y κ' σ' h'.le
      have := band_ne (fun q => ne (by rw [q]) : κ ≠ κ')
      have i := ins _ σ h; have i' := ins _ σ' h'
      rcases nb with ⟨-, e | e⟩ | ⟨e, -⟩
      · have q := congrArg Fin.val e; rw [nxt_val] at q; split_ifs at q <;> omega
      · have q := congrArg Fin.val e; rw [nxt_val] at q; split_ifs at q <;> omega
      · have q := congrArg Fin.val e; omega
    · obtain ⟨a, b⟩ := band_nb O y κ σ σ' h.le (Or.inr nb)
      exact lt_asymm h' (fr_pos O y d' σ' a b)
    · obtain ⟨a, b⟩ := band_nb O y κ' σ' σ h'.le (Or.inr (nb_comm nb))
      exact lt_asymm h (fr_pos O y d σ a b)
    · exact (st_frameok (N1 := B.N1) (M1 := B.M1) (frame O y) (cardL O y)).1.2.1 d d' (fun q => ne (by rw [q])) σ σ' h h' nb

/-- the window is above all bands and in the positivity region of the frame -/
theorem win_new (O : B.Ok) (y : B.Y) (κ : B.Cp) (σ : Cell B.nC (mm B.M1)) (h : B.Win y σ) : 0 < B.cap y κ (cel (B.xc y) B.zc σ) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  have zz : B.zc σ.2 = (σ.2.1 : ℝ) := rfl
  have b0 : (B.b0 : ℝ) = B.M0 + B.H := by unfold Base.b0; push_cast; ring
  have m1 : (B.M1 : ℝ) = B.b0 + B.H + 2 := by unfold Base.M1; push_cast; ring
  have z1 : B.M0 ≤ σ.2.1 := by have : (B.M0 : ℝ) ≤ (σ.2.1 : ℝ) := by linarith
                               exact_mod_cast this
  have z2 : σ.2.1 + 1 ≤ B.M1 := by have : (σ.2.1 : ℝ) + 1 ≤ B.M1 := by linarith
                                   exact_mod_cast this
  rcases κ with κ | d
  · by_contra k
    have := band O y κ σ (not_lt.1 k); have := ce_bd κ; omega
  · refine fr_pos O y d σ ?_ z2
    have : (B.N1 : ℝ) = 2 * (B.k0 + B.H) + 10 + B.N := by unfold Base.N1; push_cast; ring
    have : (0 : ℝ) ≤ B.k0 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B.H := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
    linarith

/-- the rims are in `𝓞` -/
theorem rim_new (O : B.Ok) (y : B.Y) (κ : B.Cp) (σ : Cell B.nC (mm B.M1)) (h : B.cap y κ (cel (B.xc y) B.zc σ) = 0) : σ ∈ B.Out y := by
  refine ⟨fun w => (win_new O y κ σ w).ne' h, fun κ' => not_lt.1 fun k => ?_⟩
  by_cases e : κ' = κ
  · rw [e, h] at k; exact lt_irrefl _ k
  · exact ((S_new O y).1 κ' κ e σ k).ne' h

/-- the extreme rows and columns are in `𝓞`: no hole is there, and the window is inside -/
theorem ext_new (O : B.Ok) (y : B.Y) (σ : Cell B.nC (mm B.M1)) (h : σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1) : σ ∈ B.Out y := by
  refine ⟨fun w => ?_, fun κ => not_lt.1 fun k => by have := (S_new O y).2.2 κ σ k; omega⟩
  obtain ⟨w1, w2⟩ := w
  rw [abs_le] at w1 w2
  have H0 : (1 : ℝ) ≤ B.H := by exact_mod_cast O.H0
  have k0' : 24 * (B.H : ℝ) + 3 ≤ B.k0 := by exact_mod_cast k0_ge B
  have zz : B.zc σ.2 = (σ.2.1 : ℝ) := rfl
  have b0 : (B.b0 : ℝ) = B.M0 + B.H := by unfold Base.b0; push_cast; ring
  have m1 : (B.M1 : ℝ) = B.b0 + B.H + 2 := by unfold Base.M1; push_cast; ring
  rcases h with h | h | h | h
  · have : B.xc y σ.1 = 0 := by show col _ _ _ = _; rw [h]; exact col_first ((names O).good y)
    linarith
  · have c := PT4.Arith.col_cases ((names O).good y) (lt_nn O y σ.1)
    rw [cardL O y] at c
    have e : σ.1.1 = B.N1 + B.cL + 100 := by have : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                                             omega
    rcases c with c | c
    · omega
    · have : B.xc y σ.1 = (σ.1.1 : ℝ) - B.cL := c.2.2
      rw [e] at this; push_cast at this
      have : (B.N1 : ℝ) = 2 * (B.k0 + B.H) + 10 + B.N := by unfold Base.N1; push_cast; ring
      have : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
      linarith
  · rw [h] at zz; push_cast at zz
    have : (20 : ℝ) ≤ B.M0 := by exact_mod_cast (by unfold Base.M0; omega : 20 ≤ B.M0)
    linarith
  · have : σ.2.1 = B.M1 + 100 := by simp only [mm] at h; omega
    rw [this] at zz; push_cast at zz; linarith

/-- (B3), rows: the caps `D(i, j)` of the family (1), at three pairs of consecutive integers `i, i + 1` that start four apart; the third zero is in the inner column `i - 1` -/
theorem pairs_row (O : B.Ok) (y : B.Y) (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1) :
    ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
      ∃ t, (0 < t.1 ∧ t.1 + 1 < B.nC) ∧ t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0 := by
  have hg := (names O).good y
  have hc := cardL O y
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have hp := PT4.Arith.PR_spec B.N1 B.M1 j
  have cc : ∀ a : ℕ, B.N1 ≤ a → a ≤ B.N1 + 100 → col B.N1 (XF (B.ξ y)) (a + B.cL) = a := fun a h h' => by
    have := PT4.Arith.col_int hg h h'; rwa [hc] at this
  have jm : (((j - 1 : ℕ) : ℝ)) = j - 1 := by rw [Nat.cast_sub h0]; norm_num
  have jp : (((j + 1 : ℕ) : ℝ)) = j + 1 := by push_cast; ring
  have a0 : ∀ s : Fin 3, PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL + 1 < B.nC := fun s => by have := s.2; omega
  refine ⟨fun s => ⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩, fun s s' ne => ⟨fun e => ?_, fun e => ?_⟩, fun s => ?_⟩
  · have := congrArg Fin.val e; dsimp only at this; exact ne (Fin.ext (by omega))
  · have := congrArg Fin.val e; rw [nxt_val] at this; dsimp only at this; rw [ite_eq_left (a0 s)] at this; omega
  · have nx : nxt (⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩ : Fin B.nC) = ⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + 1 + B.cL, by have := a0 s; omega⟩ :=
      Fin.ext (by rw [nxt_val]; dsimp only; rw [ite_eq_left (a0 s)]; omega)
    have b := s.2
    have ok : (Ix0.rdom j s).Ok B.N1 B.M1 B.cL := by simp only [Ix0.Ok]; simp only [mm] at h1; omega
    have e1 := cc (PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2)) (by omega) (by omega)
    have e2 := cc (PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + 1) (by omega) (by omega)
    have e3 := cc (PR B.N1 B.M1 j + 4 * (s : ℕ) + 2 * (j % 2)) (by omega) (by omega)
    refine ⟨.inr ⟨.rdom j s, ok⟩, ?_, ?_, ?_, ?_, ⟨PR B.N1 B.M1 j + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩, ⟨by have : 10 ≤ B.N1 := (by unfold Base.N1; omega); dsimp only; omega, by dsimp only; have := a0 s; omega⟩, ?_, ?_, ?_⟩
    · rw [frame_at]; dsimp only; rw [e1, jm]; simp only [cap0, eD, Ell.F]; ring
    · rw [frame_at]; dsimp only; rw [e1, jp]; simp only [cap0, eD, Ell.F]; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jm]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jp]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [nx]; intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [frame_at]; dsimp only; rw [e3]; simp only [cap0, eD, Ell.F]; push_cast; ring

/-- (B3), columns: the caps `E(ξ, h)` of the family (4), at three pairs of consecutive rows `h, h + 1` that start four apart; the third zero is in the inner row `h - 1` -/
theorem pairs_col (O : B.Ok) (y : B.Y) (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC) :
    ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
      ∃ r, (0 < r.1 ∧ r.1 + 1 < mm B.M1) ∧ r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0 := by
  have hg := (names O).good y
  have hc := cardL O y
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have n' : nn B.N1 (XF (B.ξ y)) = B.nC := by simp only [nn, hc]
  have hp := PT4.Arith.PC_spec (B.N1 + B.cL) B.M1 t
  have m1 := PT4.Arith.col_mono hg (by omega : t - 1 < t) (by omega)
  have m2 := PT4.Arith.col_mono hg (by omega : t < t + 1) (by omega)
  have a0 : ∀ s : Fin 3, PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) + 1 < mm B.M1 := fun s => by have := s.2; simp only [mm]; omega
  refine ⟨fun s => ⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩, fun s s' ne => ⟨fun e => ?_, fun e => ?_⟩, fun s => ?_⟩
  · have := congrArg Fin.val e; dsimp only at this; exact ne (Fin.ext (by omega))
  · have := congrArg Fin.val e; rw [nxt_val] at this; dsimp only at this; rw [ite_eq_left (a0 s)] at this; omega
  · have nx : nxt (⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩ : Fin (mm B.M1)) = ⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) + 1, a0 s⟩ :=
      Fin.ext (by rw [nxt_val]; dsimp only; rw [ite_eq_left (a0 s)])
    have b := s.2
    have ok : (Ix0.cdom t s).Ok B.N1 B.M1 B.cL := by simp only [Ix0.Ok]; omega
    have FF : ∀ x z : ℝ, (cap0 B.N1 B.M1 (XF (B.ξ y)) (.cdom t s)).F x z = _ := fun x z => PT4.Arith.eC_F m1 m2 x _ z
    rw [hc] at FF
    refine ⟨.inr ⟨.cdom t s, ok⟩, ?_, ?_, ?_, ?_, ⟨PC (B.N1 + B.cL) B.M1 t + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩, ⟨by have : 2 ≤ B.M1 := (by unfold Base.M1; omega); dsimp only; omega, by dsimp only; have := a0 s; omega⟩, ?_, ?_, ?_⟩
    · rw [frame_at, FF]; dsimp only; ring
    · rw [frame_at, FF]; dsimp only; ring
    · rw [nx, frame_at, FF]; dsimp only; push_cast; ring
    · rw [nx, frame_at, FF]; dsimp only; push_cast; ring
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [nx]; intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [frame_at, FF]; dsimp only
      have p1 : col B.N1 (XF (B.ξ y)) t - col B.N1 (XF (B.ξ y)) (t - 1) ≠ 0 := by linarith
      have p2 : col B.N1 (XF (B.ξ y)) (t + 1) - col B.N1 (XF (B.ξ y)) t ≠ 0 := by linarith
      rw [show (col B.N1 (XF (B.ξ y)) t - col B.N1 (XF (B.ξ y)) (t - 1)) * (col B.N1 (XF (B.ξ y)) t - col B.N1 (XF (B.ξ y)) (t + 1)) =
        -((col B.N1 (XF (B.ξ y)) t - col B.N1 (XF (B.ξ y)) (t - 1)) * (col B.N1 (XF (B.ξ y)) (t + 1) - col B.N1 (XF (B.ξ y)) t)) by ring, neg_div, div_self (mul_ne_zero p1 p2)]
      push_cast; ring


/-- (B2): the two boundary cells of a row and the zero `(i - 1, j)` of a cap of the family (1) -/
theorem three_row (O : B.Ok) (y : B.Y) (r : Fin (mm B.M1)) : ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y := by
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have bd : ∀ t : Fin B.nC, t.1 = 0 ∨ t.1 + 1 = B.nC → (t, r) ∈ B.Out y := fun t h => ext_new O y _ (by dsimp only; omega)
  obtain ⟨t, ⟨t0, t1⟩, h⟩ : ∃ t : Fin B.nC, (0 < t.1 ∧ t.1 + 1 < B.nC) ∧ (t, r) ∈ B.Out y := by
    by_cases q : r.1 = 0 ∨ r.1 + 1 = mm B.M1
    · exact ⟨⟨1, by omega⟩, ⟨by norm_num, by dsimp only; omega⟩, ext_new O y _ (Or.inr (Or.inr q))⟩
    · have := r.2
      obtain ⟨i, -, h⟩ := pairs_row O y r.1 (by omega) (by omega)
      obtain ⟨κ, -, -, -, -, t, a, -, -, z⟩ := h 0
      exact ⟨t, a, rim_new O y κ _ z⟩
  exact ⟨⟨0, by omega⟩, ⟨B.nC - 1, by omega⟩, t, by simp only [ne_eq, Fin.mk.injEq]; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega,
    bd _ (Or.inl rfl), bd _ (Or.inr (by dsimp only; omega)), h⟩

theorem three_col (O : B.Ok) (y : B.Y) (t : Fin B.nC) : ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y := by
  have n : mm B.M1 = B.M1 + 100 + 1 := rfl
  have bd : ∀ r : Fin (mm B.M1), r.1 = 0 ∨ r.1 + 1 = mm B.M1 → (t, r) ∈ B.Out y := fun r h => ext_new O y _ (by dsimp only; omega)
  obtain ⟨r, ⟨t0, t1⟩, h⟩ : ∃ r : Fin (mm B.M1), (0 < r.1 ∧ r.1 + 1 < mm B.M1) ∧ (t, r) ∈ B.Out y := by
    by_cases q : t.1 = 0 ∨ t.1 + 1 = B.nC
    · exact ⟨⟨1, by omega⟩, ⟨by norm_num, by dsimp only; omega⟩, ext_new O y _ (by dsimp only; omega)⟩
    · have := t.2
      obtain ⟨i, -, h⟩ := pairs_col O y t.1 (by omega) (by omega)
      obtain ⟨κ, -, -, -, -, r, a, -, -, z⟩ := h 0
      exact ⟨r, a, rim_new O y κ _ z⟩
  exact ⟨⟨0, by omega⟩, ⟨mm B.M1 - 1, by omega⟩, r, by simp only [ne_eq, Fin.mk.injEq]; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega, fun e => by have := congrArg Fin.val e; dsimp only at this; omega,
    bd _ (Or.inl rfl), bd _ (Or.inr (by dsimp only; omega)), h⟩

/-- (B4) for the sides of `A`: three cells in the column `x_t` eliminate the part in `z`, and the quadratic function of `x` vanishes at both columns of the side -/
theorem side_col (O : B.Ok) (y : B.Y) (t : Fin B.nC) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • colSide (B.xc y) t := by
  have n3 : 3 ≤ B.nC := by have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                           omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := three_col O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := three_col O y (nxt t)
  have z : ∀ r, colSide (B.xc y) t (cel (B.xc y) B.zc (t, r)) = 0 := fun r => (side_sign mo t t).2.2 (Or.inl rfl)
  have z' : colSide (B.xc y) t (cel (B.xc y) B.zc (nxt t, r)) = 0 := (side_sign mo t (nxt t)).2.2 (Or.inr rfl)
  have h1 := h _ o1 (z _); have h2 := h _ o2 (z _); have h3 := h _ o3 (z _); have h4 := h _ o4 z'
  simp only [cel] at h1 h2 h3 h4
  rw [F_cell] at h1 h2 h3 h4
  have rn : ∀ {r r' : Fin (mm B.M1)}, r ≠ r' → B.zc r ≠ B.zc r' := fun h e => h (zc_mono.injective e)
  have f1 := F_apply f
  generalize f.linear ((1, 0), (0, 0)) = b at *
  generalize f.linear ((0, 1), (0, 0)) = a at *
  generalize f.linear ((0, 0), (1, 0)) = b' at *
  generalize f.linear ((0, 0), (0, 1)) = a' at *
  generalize f 0 = c at *
  obtain ⟨q1, q2, q3⟩ := quad0 (c := c + b * B.xc y t + a * B.xc y t ^ 2) (b := b') (a := a') (rn n12) (rn n13) (rn n23) h1 h2 h3
  subst q2 q3
  obtain ⟨e1, e2⟩ := line2 (fun e => (nxt_ne n3 t).1 (mo.injective e).symm) q1 (by linear_combination h4 : c + b * B.xc y (nxt t) + a * B.xc y (nxt t) ^ 2 = 0)
  refine ⟨a * (if t.1 + 1 < B.nC then (1 : ℝ) else -1), ?_⟩
  ext p
  rw [f1 p, smA, colSide_apply, side_apply, e1, e2]
  split_ifs <;> ring


/-- (B4) for the sides of `B` -/
theorem side_row (O : B.Ok) (y : B.Y) (t : Fin (mm B.M1)) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, rowSide B.zc t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • rowSide B.zc t := by
  have n3 : 3 ≤ mm B.M1 := by simp only [mm]; omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := three_row O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := three_row O y (nxt t)
  have z : ∀ r, rowSide B.zc t (cel (B.xc y) B.zc (r, t)) = 0 := fun r => (side_sign zc_mono t t).2.2 (Or.inl rfl)
  have z' : rowSide B.zc t (cel (B.xc y) B.zc (r, nxt t)) = 0 := (side_sign zc_mono t (nxt t)).2.2 (Or.inr rfl)
  have h1 := h _ o1 (z _); have h2 := h _ o2 (z _); have h3 := h _ o3 (z _); have h4 := h _ o4 z'
  simp only [cel] at h1 h2 h3 h4
  rw [F_cell] at h1 h2 h3 h4
  have rn : ∀ {r r' : Fin B.nC}, r ≠ r' → B.xc y r ≠ B.xc y r' := fun h e => h (mo.injective e)
  have f1 := F_apply f
  generalize f.linear ((1, 0), (0, 0)) = b at *
  generalize f.linear ((0, 1), (0, 0)) = a at *
  generalize f.linear ((0, 0), (1, 0)) = b' at *
  generalize f.linear ((0, 0), (0, 1)) = a' at *
  generalize f 0 = c at *
  obtain ⟨q1, q2, q3⟩ := quad0 (c := c + b' * B.zc t + a' * B.zc t ^ 2) (b := b) (a := a) (rn n12) (rn n13) (rn n23) (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  subst q2 q3
  obtain ⟨e1, e2⟩ := line2 (fun e => (nxt_ne n3 t).1 (zc_mono.injective e).symm) q1 (by linear_combination h4 : c + b' * B.zc (nxt t) + a' * B.zc (nxt t) ^ 2 = 0)
  refine ⟨a' * (if t.1 + 1 < mm B.M1 then (1 : ℝ) else -1), ?_⟩
  ext p
  rw [f1 p, smA, rowSide_apply, side_apply, e1, e2]
  split_ifs <;> ring


/-- (B4) for a cap with a rectangle and a further row in its rim: Step A (rank) -/
theorem five (O : B.Ok) (y : B.Y) (κ : B.Cp) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0)
    {x1 x2 x3 : ℝ} {z1 z2 z3 : ℕ} (hx1 : ∃ t, B.xc y t = x1) (hx2 : ∃ t, B.xc y t = x2) (hx3 : ∃ t, B.xc y t = x3) (hz1 : z1 < mm B.M1) (hz2 : z2 < mm B.M1) (hz3 : z3 < mm B.M1)
    (nx : x1 ≠ x2) (nz : z1 ≠ z2) (n1 : z3 ≠ z1) (n2 : z3 ≠ z2)
    (h11 : B.cap y κ (pt x1, pt (z1 : ℝ)) = 0) (h12 : B.cap y κ (pt x1, pt (z2 : ℝ)) = 0) (h21 : B.cap y κ (pt x2, pt (z1 : ℝ)) = 0) (h22 : B.cap y κ (pt x2, pt (z2 : ℝ)) = 0) (h33 : B.cap y κ (pt x3, pt (z3 : ℝ)) = 0) :
    ∃ k : ℝ, f = k • B.cap y κ := by
  have cp : IsCap (B.cap y κ) := by
    rw [cap_EE]
    have q := PT4.Cls.cap_pos (sys0 O y) (match κ with | .inl i => .inl i | .inr d => .inr ⟨d.1, by rw [cardL O y]; exact d.2⟩)
    rcases κ with κ | d
    · exact ⟨by simp only [capF]; simp; exact q.1, by simp only [capF]; simp; exact q.2⟩
    · exact ⟨by simp only [capF]; simp; exact q.1, by simp only [capF]; simp; exact q.2⟩
  have g : ∀ {x : ℝ} {z : ℕ}, (∃ t, B.xc y t = x) → z < mm B.M1 → B.cap y κ (pt x, pt (z : ℝ)) = 0 → f (pt x, pt (z : ℝ)) = 0 := by
    rintro x z ⟨t, rfl⟩ hz e
    exact h (t, ⟨z, hz⟩) (rim_new O y κ _ e) e
  refine PL.M1.st_rank cp nx (by exact_mod_cast nz : (z1 : ℝ) ≠ z2) (fun q => ?_) h11 h12 h21 h22 h33 (g hx1 hz1 h11) (g hx1 hz2 h12) (g hx2 hz1 h21) (g hx2 hz2 h22) (g hx3 hz3 h33)
  rcases q.2 with q | q
  · exact n1 (by exact_mod_cast q)
  · exact n2 (by exact_mod_cast q)

theorem int_col (O : B.Ok) (y : B.Y) {a : ℕ} (h : a ≤ B.N1 + 100) {x : ℝ} (e : x = a) : ∃ t, B.xc y t = x := by
  obtain ⟨t, h1, h2⟩ := PT4.Arith.col_surj ((names O).good y) (Or.inr ⟨a, h, rfl⟩ : (a : ℝ) ∈ Cols (B.N1 + 100) (XF (B.ξ y)))
  exact ⟨⟨t, by simpa only [nn, cardL O y] using h1⟩, by rw [e]; exact h2⟩

theorem nm_col (O : B.Ok) (y : B.Y) (τ : ℕ ⊕ B.L) (h : cv (B.ξ y) τ ≤ B.N1) : ∃ t, B.xc y t = cv (B.ξ y) τ := by
  have q : cv (B.ξ y) τ ∈ Cols (B.N1 + 100) (XF (B.ξ y)) := by
    rcases in_cols y τ h with q | ⟨k, k1, k2⟩
    · exact Or.inl q
    · exact Or.inr ⟨k, by omega, k2⟩
  obtain ⟨t, h1, h2⟩ := PT4.Arith.col_surj ((names O).good y) q
  exact ⟨⟨t, by simpa only [nn, cardL O y] using h1⟩, h2⟩

/-- (B4) for the caps: every listed rim contains a rectangle and another cell -/
theorem side_cap (O : B.Ok) (y : B.Y) (κ : B.Cp) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • B.cap y κ := by
  have mv : mm B.M1 = B.M1 + 100 + 1 := rfl
  have m := M1_eq (B := B)
  have hc := cardL O y
  have hg := (names O).good y
  rcases κ with (q | j) | ⟨d, hd⟩
  · -- chord caps: {ξ3, ξ4} x {c ± 1}, (ξ1, c)
    have Z := (st_arsign O).2.2.1 y q
    have b := ce_bd (B := B) (.inl q)
    have k := allowed O y q
    have rng : ∀ τ z, capF (B.C y (.inl q)) (pt (cv (B.ξ y) τ), pt ((z : ℕ) : ℝ)) = 0 → cv (B.ξ y) τ ≤ B.N1 := fun τ z e => by
      have := ((st_arsign O).2.1 y (.inl q) τ z e.le).2.1; linarith
    have a1 := (Z (B.o q 2) (B.ce (.inl q) - 1)).2 (Or.inr ⟨Or.inl rfl, Or.inr (by omega)⟩)
    have a2 := (Z (B.o q 2) (B.ce (.inl q) + 1)).2 (Or.inr ⟨Or.inl rfl, Or.inl (by omega)⟩)
    have a3 := (Z (B.o q 3) (B.ce (.inl q) - 1)).2 (Or.inr ⟨Or.inr rfl, Or.inr (by omega)⟩)
    have a4 := (Z (B.o q 3) (B.ce (.inl q) + 1)).2 (Or.inr ⟨Or.inr rfl, Or.inl (by omega)⟩)
    have a5 := (Z (B.o q 0) (B.ce (.inl q))).2 (Or.inl ⟨Or.inl rfl, rfl⟩)
    exact five O y (.inl (.inl q)) f h (nm_col O y _ (rng _ _ a1)) (nm_col O y _ (rng _ _ a3)) (nm_col O y _ (rng _ _ a5)) (by omega) (by omega) (by omega) (by obtain ⟨u1, u2, u3⟩ := k; intro e; linarith) (by omega) (by omega) (by omega) a1 a2 a3 a4 a5
  · -- square caps: {e, e + 14 + χ} x {c ± 5}, (e + 2 + ς, c + 7)
    have Z := (st_arsign O).2.2.2 y j
    have b := ce_bd (B := B) (.inr j)
    have rng : ∀ τ z, capF (B.C y (.inr j)) (pt (cv (B.ξ y) τ), pt ((z : ℕ) : ℝ)) = 0 → cv (B.ξ y) τ ≤ B.N1 := fun τ z e => by
      have := ((st_arsign O).2.1 y (.inr j) τ z e.le).2.1; linarith
    have a1 := (Z (.inl (B.ee j)) (B.ce (.inr j) - 5)).2 (Or.inl ⟨Or.inl rfl, Or.inr (by omega)⟩)
    have a2 := (Z (.inl (B.ee j)) (B.ce (.inr j) + 5)).2 (Or.inl ⟨Or.inl rfl, Or.inl (by omega)⟩)
    have a3 := (Z (.inr (.inr (.inl (.inr j, 2)))) (B.ce (.inr j) - 5)).2 (Or.inl ⟨Or.inr rfl, Or.inr (by omega)⟩)
    have a4 := (Z (.inr (.inr (.inl (.inr j, 2)))) (B.ce (.inr j) + 5)).2 (Or.inl ⟨Or.inr rfl, Or.inl (by omega)⟩)
    have a5 := (Z (.inr (.inr (.inl (.inr j, 1)))) (B.ce (.inr j) + 7)).2 (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
    exact five O y (.inl (.inr j)) f h (nm_col O y _ (rng _ _ a1)) (nm_col O y _ (rng _ _ a3)) (nm_col O y _ (rng _ _ a5)) (by omega) (by omega) (by omega)
      (fun e => by have := (names O).cv_inj y e; cases this) (by omega) (by omega) (by omega) a1 a2 a3 a4 a5
  -- the frame caps: the value at a point
  have V : ∀ x z : ℝ, B.cap y (.inr ⟨d, hd⟩) (pt x, pt z) = (cap0 B.N1 B.M1 (XF (B.ξ y)) d).F x z := fun x z => capF_cel _ _ _
  cases d with
  | rdom j s =>
    have q := PT4.Arith.PR_spec B.N1 B.M1 j; have := s.2; simp only [Ix0.Ok] at hd
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine five O y _ f h (x1 := ((PR B.N1 B.M1 (j + 1) + 1 + 4 * (s : ℕ) + 2 * ((j + 1) % 2) : ℕ) : ℝ)) (x2 := ((PR B.N1 B.M1 (j + 1) + 1 + 4 * (s : ℕ) + 2 * ((j + 1) % 2) : ℕ) : ℝ) + 1) (x3 := ((PR B.N1 B.M1 (j + 1) + 1 + 4 * (s : ℕ) + 2 * ((j + 1) % 2) : ℕ) : ℝ) - 1)
      (z1 := j) (z2 := j + 2) (z3 := j + 1) (int_col O y (by omega) rfl) (int_col O y (a := PR B.N1 B.M1 (j + 1) + 2 + 4 * (s : ℕ) + 2 * ((j + 1) % 2)) (by omega) (by push_cast; ring))
      (int_col O y (a := PR B.N1 B.M1 (j + 1) + 4 * (s : ℕ) + 2 * ((j + 1) % 2)) (by omega) (by push_cast; ring)) (by omega) (by omega) (by omega) (by simp) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      (rw [V]; simp only [cap0, eD, Ell.F]; generalize ((PR B.N1 B.M1 (j + 1) + 1 + 4 * (s : ℕ) + 2 * ((j + 1) % 2) : ℕ) : ℝ) = i; push_cast; ring)
  | rD j =>
    have q := PT4.Arith.PR_spec B.N1 B.M1 j; simp only [Ix0.Ok] at hd
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine five O y _ f h (x1 := ((PR B.N1 B.M1 (j + 1) + 15 + 3 * ((j + 1) % 3) : ℕ) : ℝ) - 1) (x2 := ((PR B.N1 B.M1 (j + 1) + 15 + 3 * ((j + 1) % 3) : ℕ) : ℝ) + 1) (x3 := ((PR B.N1 B.M1 (j + 1) + 15 + 3 * ((j + 1) % 3) : ℕ) : ℝ))
      (z1 := j + 1) (z2 := j + 2) (z3 := j) (int_col O y (a := PR B.N1 B.M1 (j + 1) + 14 + 3 * ((j + 1) % 3)) (by omega) (by push_cast; ring)) (int_col O y (a := PR B.N1 B.M1 (j + 1) + 16 + 3 * ((j + 1) % 3)) (by omega) (by push_cast; ring))
      (int_col O y (by omega) rfl) (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      (rw [V]; simp only [cap0, eD', Ell.F]; generalize ((PR B.N1 B.M1 (j + 1) + 15 + 3 * ((j + 1) % 3) : ℕ) : ℝ) = i; push_cast; ring)
  | rX j =>
    have q := PT4.Arith.PR_spec B.N1 B.M1 j; simp only [Ix0.Ok] at hd
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine five O y _ f h (x1 := ((PR B.N1 B.M1 (j + 1) + 24 + 3 * ((j + 1) % 4) : ℕ) : ℝ) - 1) (x2 := ((PR B.N1 B.M1 (j + 1) + 24 + 3 * ((j + 1) % 4) : ℕ) : ℝ) + 1) (x3 := ((PR B.N1 B.M1 (j + 1) + 24 + 3 * ((j + 1) % 4) : ℕ) : ℝ))
      (z1 := j) (z2 := j + 2) (z3 := j + 3) (int_col O y (a := PR B.N1 B.M1 (j + 1) + 23 + 3 * ((j + 1) % 4)) (by omega) (by push_cast; ring)) (int_col O y (a := PR B.N1 B.M1 (j + 1) + 25 + 3 * ((j + 1) % 4)) (by omega) (by push_cast; ring))
      (int_col O y (by omega) rfl) (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      (rw [V]; simp only [cap0, eX', Ell.F]; generalize ((PR B.N1 B.M1 (j + 1) + 24 + 3 * ((j + 1) % 4) : ℕ) : ℝ) = i; push_cast; ring)
  | cdom t s =>
    have q := PT4.Arith.PC_spec (B.N1 + B.cL) B.M1 t; have := s.2; simp only [Ix0.Ok] at hd
    have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
    have n' : nn B.N1 (XF (B.ξ y)) = B.nC := by simp only [nn, hc]
    have m1 := PT4.Arith.col_mono hg (by omega : t - 1 < t) (by omega)
    have m2 := PT4.Arith.col_mono hg (by omega : t < t + 1) (by omega)
    have FF : ∀ x z : ℝ, (cap0 B.N1 B.M1 (XF (B.ξ y)) (.cdom t s)).F x z = _ := fun x z => PT4.Arith.eC_F m1 m2 x _ z
    rw [hc] at FF
    have p1 : col B.N1 (XF (B.ξ y)) t - col B.N1 (XF (B.ξ y)) (t - 1) ≠ 0 := by linarith
    have p2 : col B.N1 (XF (B.ξ y)) (t + 1) - col B.N1 (XF (B.ξ y)) t ≠ 0 := by linarith
    refine five O y _ f h (x1 := col B.N1 (XF (B.ξ y)) (t - 1)) (x2 := col B.N1 (XF (B.ξ y)) (t + 1)) (x3 := col B.N1 (XF (B.ξ y)) t)
      (z1 := PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2)) (z2 := PC (B.N1 + B.cL) B.M1 t + 2 + 4 * (s : ℕ) + 2 * (t % 2)) (z3 := PC (B.N1 + B.cL) B.M1 t + 4 * (s : ℕ) + 2 * (t % 2))
      ⟨⟨t - 1, by omega⟩, rfl⟩ ⟨⟨t + 1, by omega⟩, rfl⟩ ⟨⟨t, by omega⟩, rfl⟩ (by omega) (by omega) (by omega) (by linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [V, FF]; push_cast; ring
    · rw [V, FF]; push_cast; ring
    · rw [V, FF]; push_cast; ring
    · rw [V, FF]; push_cast; ring
    · rw [V, FF]; push_cast; field_simp; ring
  | cD i =>
    have q := PT4.Arith.PC_spec B.N1 B.M1 i; simp only [Ix0.Ok] at hd
    refine five O y _ f h (x1 := (i : ℝ)) (x2 := (i : ℝ) + 1) (x3 := (i : ℝ) - 1)
      (z1 := PC B.N1 B.M1 i + 14 + 3 * (i % 3)) (z2 := PC B.N1 B.M1 i + 16 + 3 * (i % 3)) (z3 := PC B.N1 B.M1 i + 15 + 3 * (i % 3)) (int_col O y (by omega) rfl) (int_col O y (a := i + 1) (by omega) (by push_cast; ring))
      (int_col O y (a := i - 1) (by omega) (by rw [Nat.cast_sub hd.1]; norm_num)) (by omega) (by omega) (by omega) (by simp) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      (rw [V]; simp only [cap0, eD, Ell.F]; push_cast; ring)
  | cX i =>
    have q := PT4.Arith.PC_spec B.N1 B.M1 i; simp only [Ix0.Ok] at hd
    refine five O y _ f h (x1 := (i : ℝ) - 1) (x2 := (i : ℝ) + 1) (x3 := (i : ℝ) + 2)
      (z1 := PC B.N1 B.M1 i + 23 + 3 * (i % 4)) (z2 := PC B.N1 B.M1 i + 25 + 3 * (i % 4)) (z3 := PC B.N1 B.M1 i + 24 + 3 * (i % 4)) (int_col O y (a := i - 1) (by omega) (by rw [Nat.cast_sub (by omega)]; norm_num)) (int_col O y (a := i + 1) (by omega) (by push_cast; ring))
      (int_col O y (a := i + 2) (by omega) (by push_cast; ring)) (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;>
      (rw [V]; simp only [cap0, eX, Ell.F]; push_cast; ring)
  | L1 =>
    refine five O y _ f h (x1 := (B.N1 : ℝ) + 39) (x2 := (B.N1 : ℝ) + 41) (x3 := (B.N1 : ℝ) + 40) (z1 := B.M1 + 38) (z2 := B.M1 + 52) (z3 := B.M1 + 53)
      (int_col O y (a := B.N1 + 39) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 41) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 40) (by omega) (by push_cast; ring))
      (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;> (rw [V]; simp only [cap0, Ell.F]; push_cast; ring)
  | L2 =>
    refine five O y _ f h (x1 := (B.N1 : ℝ) + 46) (x2 := (B.N1 : ℝ) + 50) (x3 := (B.N1 : ℝ) + 48) (z1 := B.M1 + 38) (z2 := B.M1 + 52) (z3 := B.M1 + 53)
      (int_col O y (a := B.N1 + 46) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 50) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 48) (by omega) (by push_cast; ring))
      (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;> (rw [V]; simp only [cap0, Ell.F]; push_cast; ring)
  | L3 =>
    refine five O y _ f h (x1 := (B.N1 : ℝ) + 40) (x2 := (B.N1 : ℝ) + 54) (x3 := (B.N1 : ℝ) + 55) (z1 := B.M1 + 55) (z2 := B.M1 + 57) (z3 := B.M1 + 56)
      (int_col O y (a := B.N1 + 40) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 54) (by omega) (by push_cast; ring)) (int_col O y (a := B.N1 + 55) (by omega) (by push_cast; ring))
      (by omega) (by omega) (by omega) (by intro e; linarith) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ <;> (rw [V]; simp only [cap0, Ell.F]; push_cast; ring)

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_basefacts (O : B.Ok) :
    -- (B1)
    ((∀ (_y : B.Y) (t : Fin B.nC), ∃! τ, In B.N1 τ ∧ ∀ y', B.xc y' t = cv (B.ξ y') τ) ∧
      (∀ y : B.Y, S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧ ∀ κ σ, B.Win y σ → 0 < B.cap y κ (cel (B.xc y) B.zc σ)) ∧
      ∀ y y' : B.Y, sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') ∧ B.Out y = B.Out y' ∧
        ∃ e : extremePoints ℝ (Qp (B.xc y) B.zc (B.cap y)) ≃ extremePoints ℝ (Qp (B.xc y') B.zc (B.cap y')), ∀ p, (∀ κ, B.cap y κ p.1 = 0 ↔ B.cap y' κ (e p).1 = 0) ∧
          (∀ t, colSide (B.xc y) t p.1 = 0 ↔ colSide (B.xc y') t (e p).1 = 0) ∧ ∀ r, rowSide B.zc r p.1 = 0 ↔ rowSide B.zc r (e p).1 = 0) ∧
    -- (B2)
    (∀ y : B.Y, (∀ κ σ, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → σ ∈ B.Out y) ∧
      (∀ r, ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y) ∧
      (∀ t, ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y) ∧
      (∀ σ : Cell B.nC (mm B.M1), σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1 → σ ∈ B.Out y) ∧
      ∀ σ ∈ B.Out y, ∀ σ' ∈ B.Out y, Relation.ReflTransGen (fun a b => a ∈ B.Out y ∧ b ∈ B.Out y ∧ (a.1 = b.1 ∨ a.2 = b.2)) σ σ') ∧
    -- (B3)
    (∀ y : B.Y, (∀ (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1), ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
        ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0) ∧
      ∀ (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC), ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
        ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0) ∧
    -- (B4)
    ∀ (y : B.Y) (f : E4 →ᵃ[ℝ] ℝ), (∀ t, (∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • colSide (B.xc y) t) ∧
      (∀ r, (∀ σ ∈ B.Out y, rowSide B.zc r (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • rowSide B.zc r) ∧
      ∀ κ, (∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • B.cap y κ := by
  have n3 : 3 ≤ B.nC := by have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                           omega
  have m3 : 3 ≤ mm B.M1 := by simp only [mm]; omega
  refine ⟨⟨col_nm O, fun y => ⟨(S_new O y).1, (S_new O y).2.1, win_new O y⟩, fun y y' => ⟨sgn_eq O y y', out_eq O y y', ?_⟩⟩, fun y => ⟨rim_new O y, three_row O y, three_col O y, ext_new O y, ?_⟩,
    fun y => ⟨fun j h0 h1 => ?_, fun t h0 h1 => ?_⟩, fun y f => ⟨fun t => side_col O y t f, fun r => side_row O y r f, fun κ => side_cap O y κ f⟩⟩
  · exact st_lattice_same n3 m3 (xc_mono O y) zc_mono (xc_mono O y') zc_mono (S_new O y).1 (S_new O y).2.1 (S_new O y').1 (S_new O y').2.1 (sgn_eq O y y')
  · intro σ h σ' h'
    have b : ∀ r : Fin (mm B.M1), ((⟨0, by omega⟩ : Fin B.nC), r) ∈ B.Out y := fun r => ext_new O y _ (Or.inl rfl)
    exact (((Relation.ReflTransGen.single ⟨h, b σ.2, Or.inr rfl⟩).tail ⟨b σ.2, b σ'.2, Or.inl rfl⟩).tail ⟨b σ'.2, h', Or.inr rfl⟩)
  · obtain ⟨i, a, b⟩ := pairs_row O y j h0 h1
    exact ⟨i, a, fun s => by obtain ⟨κ, c1, c2, c3, c4, t, -, d⟩ := b s; exact ⟨κ, c1, c2, c3, c4, t, d⟩⟩
  · obtain ⟨i, a, b⟩ := pairs_col O y t h0 h1
    exact ⟨i, a, fun s => by obtain ⟨κ, c1, c2, c3, c4, t, -, d⟩ := b s; exact ⟨κ, c1, c2, c3, c4, t, d⟩⟩

end MarkedFacetsShort.BaseFacts
