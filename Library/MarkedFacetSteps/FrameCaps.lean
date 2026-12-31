/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PerClass.Core
public import Library.MarkedFacetSteps.CapLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_frameok. Write xi(x) = 2 floor(x), plus 1 for a column that is not an integer. The sign of a cap of the types 1, 2, 3, 5, 6, 7 at a column depends on xi only, that of a cap of type 4 on the number of the column; this is (b). The lists of the cells at which a cap is <= 0 are finite boxes: the caps of the types 1, 2, 3 are in the regions I, II, those of the types 4, 5, 6 in III, IV, those of type 7 in V, and cells of different regions are at least 2 apart in x or in z. Inside one region the caps of different types have columns (rows) in different intervals, and two caps of one type have the remainders of their numbers modulo 2, 3 or 4 in their columns (rows). The remaining pairs (5, 5), (5, 6), (6, 6) in neighbouring rows would need a column with a place that is 2 mod 3 or not 3 mod 4, and all places are 3 or 7 mod 12. All these cases are linear inequalities between integers. A cell at which a cap is <= 0 has its column >= N_1 or its row >= M_1; this is (c). The library module Library.Classes.Host (sep1, bord), Library.Classes.Code (c0_same), Library.NumberFields.Separation (non_out) hold these lists.

Definitions. `capF`: The element la (x - c)^2 + mu (z - d)^2 - rho of 𝓕, written in 1, x, X, z, Z. `FrameCols`: The columns 0, .., N1 + 100 and X, X without integers, below N1 - 5, and all integer parts are 3 or 7 mod 12. `Fur`: The conditions on the further caps C of a system. `nc`: Number of columns. `xs`: The columns x_0 < .. < x_l, l = N1 + 100 + |X| (the integers 0, .., N1 + 100 and X, in their order). `zs`: The rows 0, .., M1 + 100. `mv`: 𝗆(x) of the paper, by the value of the column. `nv`: 𝗇(z) of the paper. `frameVal`: THE LIST OF THE FRAME CAPS as printed (types 1 to 7), by the value at the cell (x, z); xi t = column number t. Types: rdom z s = 1, rD j = 2, rX j = 3, cdom t s = 4, cD i = 5, cX i = 6, L1, L2, L3 = 7; the ranges of the numbers are `Ix0.Ok`. `frameF`: The frame cap with the name d, as an element of 𝓕.

=== STATEMENTS
* capF_cel : Its value at the cell (x, z)
* gen_S : (S0), (S1) and no hole cell in the first or last row or column
* col_low : The columns N1 - 3, N1 - 2, N1 - 1 have the numbers N1 + c - 3, ..
* mv_col : 𝗆 by the number of the column
* fur_empty : The empty system of further caps
* frame_in : The frame caps are positive at the columns < N1 and the rows < M1
* frame_same : The frame caps have the same signs in two systems with the same places
-/

/-! # Marked facet steps: frame caps

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Set

open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)

open PT4.Cls (Od EE Grid Sys0)

namespace PL.M1

/-! ## 1. A cap from its coefficients -/
/-- the element la (x - c)^2 + mu (z - d)^2 - rho of 𝓕, written in 1, x, X, z, Z -/
noncomputable def capF (w : Ell) : E4 →ᵃ[ℝ] ℝ where
  toFun p := (w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho) + (-2 * w.la * w.c) * p.1.1 + w.la * p.1.2 + (-2 * w.mu * w.d) * p.2.1 + w.mu * p.2.2
  linear := (-2 * w.la * w.c) • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Pla Pla) + w.la • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ Pla Pla)
    + (-2 * w.mu * w.d) • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ Pla Pla) + w.mu • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ Pla Pla)
  map_vadd' p v := by simp; ring

theorem capF_apply (w : Ell) (p : E4) : capF w p = (w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho) + (-2 * w.la * w.c) * p.1.1 + w.la * p.1.2 + (-2 * w.mu * w.d) * p.2.1 + w.mu * p.2.2 := rfl

/-- its value at the cell (x, z) -/
theorem capF_cel (w : Ell) (x z : ℝ) : capF w (pt x, pt z) = w.F x z := by rw [capF_apply]; simp only [pt, Ell.F]; ring

/-! ## 2. The columns with places = 3, 7 mod 12 -/
/-- the columns 0, .., N1 + 100 and X, X without integers, below N1 - 5, and all integer parts are 3 or 7 mod 12 -/
structure FrameCols (N1 : ℕ) (X : Finset ℝ) : Prop where
  big : 10 ≤ N1
  pl : ∀ x ∈ X, x < N1 - 5 ∧ ∃ p : ℕ, (p % 12 = 3 ∨ p % 12 = 7) ∧ (p : ℝ) < x ∧ x < p + 1

section gen

variable {N1 M1 c : ℕ} {X : Finset ℝ}

theorem FrameCols.xi (h : FrameCols N1 X) {x : ℝ} (hx : x ∈ X) : ∃ p : ℕ, (p % 12 = 3 ∨ p % 12 = 7) ∧ PT4.Arith.xi x = 2 * (p : ℤ) + 1 := by
  obtain ⟨-, p, h0, h1, h2⟩ := h.pl x hx
  have a1 := (PT4.Cls.gt_iff_xi x p).1 (by push_cast; exact h1)
  have a2 := (PT4.Arith.lt_iff_xi x (p + 1)).1 (by push_cast; exact h2)
  exact ⟨p, h0, by omega⟩

theorem FrameCols.good (h : FrameCols N1 X) : Good N1 X := by
  intro x hx
  obtain ⟨h1, p, h2, h3, h4⟩ := h.pl x hx
  have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  refine ⟨by linarith, by linarith, fun k e => ?_⟩
  rw [e] at h3 h4
  have a : (p : ℤ) < k := by exact_mod_cast h3
  have b : k < (p : ℤ) + 1 := by exact_mod_cast h4
  omega

theorem FrameCols.od (h : FrameCols N1 X) : ∀ x ∈ X, Od (PT4.Arith.xi x) := by
  intro x hx
  obtain ⟨p, h0, e⟩ := h.xi hx
  unfold Od; omega

theorem col0 (hg : Good N1 X) {t : ℕ} (ht : t < nn N1 X) : 0 ≤ col N1 X t ∧ col N1 X t ≤ N1 + 100 := by
  rcases PT4.Arith.col_mem hg ht with h | ⟨k, hk, e⟩
  · have := hg _ h; constructor <;> linarith
  · rw [e]; exact ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩

theorem col_first (hg : Good N1 X) : col N1 X 0 = 0 := by
  obtain ⟨s, s1, s2⟩ := PT4.Arith.col_surj hg (Or.inr ⟨0, by omega, rfl⟩ : ((0 : ℕ) : ℝ) ∈ Cols (N1 + 100) X)
  rcases Nat.eq_zero_or_pos s with e | e
  · rw [e] at s2; simpa using s2
  · have a := PT4.Arith.col_mono hg e s1
    have b := (col0 hg (t := 0) (by omega)).1
    rw [s2] at a; simp only [Nat.cast_zero] at a; linarith

theorem col_od (hg : Good N1 X) (od : ∀ x ∈ X, Od (xi x)) {t : ℕ} (ht : t < nn N1 X) : Od (xi (col N1 X t)) := by
  rcases PT4.Arith.col_mem hg ht with h | ⟨k, hk, e⟩
  · exact od _ h
  · rw [e]; have := PT4.Arith.xi_int k; push_cast at this; rw [this]; left; omega

theorem col_next (hg : Good N1 X) {t : ℕ} (ht : t + 1 < nn N1 X) :
    xi (col N1 X t) ≤ xi (col N1 X (t + 1)) ∧ xi (col N1 X (t + 1)) ≤ 2 * (xi (col N1 X t) / 2) + 2 := by
  have lt := PT4.Arith.col_mono hg (show t < t + 1 by omega) ht
  have p0 := (col0 hg (t := t) (by omega)).1
  have p1 := (col0 hg ht).2
  constructor
  · by_contra k
    rcases Int.emod_two_eq_zero_or_one (xi (col N1 X t)) with q | q
    · have a := (PT4.Arith.lt_iff_xi (col N1 X (t + 1)) (xi (col N1 X t) / 2)).2 (by omega)
      have b := (PT4.Cls.ge_iff_xi (col N1 X t) (xi (col N1 X t) / 2)).2 (by omega)
      linarith
    · have a := (PT4.Arith.le_iff_xi (col N1 X (t + 1)) (xi (col N1 X t) / 2)).2 (by omega)
      have b := (PT4.Cls.gt_iff_xi (col N1 X t) (xi (col N1 X t) / 2)).2 (by omega)
      linarith
  · by_contra k
    have a := (PT4.Arith.lt_iff_xi (col N1 X t) (xi (col N1 X t) / 2 + 1)).2 (by omega)
    have b := (PT4.Cls.gt_iff_xi (col N1 X (t + 1)) (xi (col N1 X t) / 2 + 1)).2 (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = xi (col N1 X t) / 2 + 1 := by
      refine ⟨(xi (col N1 X t) / 2 + 1).toNat, Int.toNat_of_nonneg ?_⟩
      have : (0 : ℝ) < ((xi (col N1 X t) / 2 + 1 : ℤ) : ℝ) := by linarith
      exact (by exact_mod_cast this : (0 : ℤ) < _).le
    rw [← hm] at a b
    have mb : m ≤ N1 + 100 := by
      have : (m : ℝ) < ((N1 + 100 : ℕ) : ℝ) := by push_cast at b ⊢; linarith
      exact (by exact_mod_cast this : m < N1 + 100).le
    obtain ⟨s, s1, s2⟩ := PT4.Arith.col_surj hg (Or.inr ⟨m, mb, rfl⟩ : (m : ℝ) ∈ Cols (N1 + 100) X)
    have s2' : col N1 X s = ((m : ℤ) : ℝ) := by rw [s2]; push_cast; rfl
    rw [← s2'] at a b
    have c1 := (PT4.Arith.col_lt_iff hg (by omega) s1).1 a
    have c2 := (PT4.Arith.col_lt_iff hg s1 ht).1 b
    omega

/-- the conditions on the further caps C of a system -/
structure Fur {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  sys : Sys0 N1 M1 X C
  bx : ∀ i {t r : ℕ}, t < nn N1 X → (C i).F (col N1 X t) r < 0 → 1 ≤ xi (col N1 X t) ∧ xi (col N1 X t) + 2 ≤ 2 * N1 ∧ 1 ≤ r ∧ r + 1 ≤ M1
  sep : ∀ i j {t t' r r' : ℕ}, t < nn N1 X → t' < nn N1 X → (C i).F (col N1 X t) r < 0 → (C j).F (col N1 X t') r' < 0 → r ≤ r' + 1 → r' ≤ r + 1 → i = j

theorem gen_grid {ι : Type} {C : ι → Ell} (hF : FrameCols N1 X) (h : Fur N1 M1 X C) (hc : X.card = c) :
    Grid (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C) := by
  subst hc
  have hg := hF.good
  have hA := h.sys
  have odx := fun {t : ℕ} (ht : t < nn N1 X) => col_od hg hF.od ht
  have nex := fun {t : ℕ} (ht : t + 1 < nn N1 X) => col_next hg ht
  have f0 := col_first hg
  have inn : ∀ (κ : Kap ι N1 M1 X) {t r : ℕ}, t < nn N1 X → (EE N1 M1 X.card X C κ).F (col N1 X t) r < 0 → 1 ≤ t ∧ t + 1 < nn N1 X ∧ 1 ≤ r ∧ r + 1 < mm M1 := by
    intro κ t r ht hh
    have ce := PT4.Arith.cell hg ht
    have f1 : t = 0 → xi (col N1 X t) = 0 := fun e => by rw [e, f0]; have := PT4.Arith.xi_int 0; push_cast at this; exact this
    simp only [nn, mm] at ht ⊢
    rcases κ with i | d
    · have b := h.bx i ht hh
      unfold Cl at ce
      have : t ≠ 0 := fun e => by have := f1 e; omega
      omega
    · have b := PT4.Cls.bord ce (fun e => by rw [f1 (by omega)]) ((PT4.Arith.c0_signs hg d.2 (by simpa only [nn] using ht) r).1 hh) d.2
      omega
  refine { hn := by omega, hm := by simp only [mm]; omega, hf := fun a b k k' => PT4.Arith.col_mono hg k k', hg := fun a b k _ => Nat.cast_lt.2 k, pos := fun κ => by rw [PT4.Cls.EE_cap]; exact PT4.Cls.cap_pos hA κ, nb0 := ?_, nb := ?_, bdA := ?_, bdB := ?_ }
  · intro κ κ' ne t r ht hr hh
    by_contra k
    rw [PT4.Cls.EE_cap] at hh k
    exact ne (PT4.Cls.disj hA κ κ' ht r hh (not_lt.1 k))
  · intro κ κ' ne t t' r r' ht ht' hr hr' a1 a2 b1 b2 e hh
    by_contra k
    rw [not_le] at k
    apply ne
    have nbr : PT4.Cls.Nb t (xi (col N1 X t)) r t' (xi (col N1 X t')) r' := by
      unfold PT4.Cls.Nb
      by_cases tt : t = t'
      · left; rw [tt]; omega
      · have e' : r = r' := e.resolve_left tt
        rcases Nat.lt_or_ge t t' with q | q
        · right; left
          have s : t' = t + 1 := by omega
          subst s
          have := nex ht'
          omega
        · right; right
          have s : t = t' + 1 := by omega
          subst s
          have := nex ht
          omega
    have ce := PT4.Arith.cell hg ht
    have ce' := PT4.Arith.cell hg ht'
    have od := odx ht
    have od' := odx ht'
    rcases κ with i | d <;> rcases κ' with j | d'
    · exact congrArg Sum.inl (h.sep i j ht ht' hh k b1 b2)
    · exfalso
      have b := h.bx i ht hh
      have o := PT4.Arith.hol_out ce' ((PT4.Arith.c0_signs hg d'.2 ht' r').1 k)
      unfold PT4.Cls.Nb at nbr; omega
    · exfalso
      have b := h.bx j ht' k
      have o := PT4.Arith.hol_out ce ((PT4.Arith.c0_signs hg d.2 ht r).1 hh)
      unfold PT4.Cls.Nb at nbr; omega
    · exact congrArg Sum.inr (Subtype.ext (PT4.Cls.sep1 ce ce' od od' nbr ((PT4.Arith.c0_signs hg d.2 ht r).1 hh) (PT4.Cls.rf_of hh) ((PT4.Arith.c0_signs hg d'.2 ht' r').1 k) (PT4.Cls.rf_of k)))
  · intro κ r hr
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (t := 0) (by simp only [nn]; omega) k; omega
    · have := inn κ (t := N1 + X.card + 100 + 1 - 1) (by simp only [nn]; omega) k; simp only [nn] at this; omega
  · intro κ t ht
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (r := 0) ht k; omega
    · have := inn κ (r := mm M1 - 1) ht k; omega

/-- number of columns -/
abbrev nc (N1 c : ℕ) : ℕ := N1 + c + 100 + 1

/-- the columns x_0 < .. < x_l, l = N1 + 100 + |X| (the integers 0, .., N1 + 100 and X, in their order) -/
noncomputable def xs (N1 : ℕ) (X : Finset ℝ) (c : ℕ) (t : Fin (nc N1 c)) : ℝ := col N1 X t

/-- the rows 0, .., M1 + 100 -/
def zs (M1 : ℕ) (r : Fin (mm M1)) : ℝ := (r.1 : ℝ)

theorem xs_mono (hg : Good N1 X) (hc : X.card = c) : StrictMono (xs N1 X c) := fun a b h => PT4.Arith.col_mono hg h (by rw [show nn N1 X = nc N1 c by simp only [nn, hc]]; exact b.2)

theorem zs_mono (M1 : ℕ) : StrictMono (zs M1) := fun _ _ h => Nat.cast_lt.2 h

/-- (S0), (S1) and no hole cell in the first or last row or column -/
theorem gen_S {ι : Type} {C : ι → Ell} (hF : FrameCols N1 X) (h : Fur N1 M1 X C) (hc : X.card = c) :
    S0 (xs N1 X c) (zs M1) (fun κ => capF (EE N1 M1 c X C κ)) ∧ S1 (xs N1 X c) (zs M1) (fun κ => capF (EE N1 M1 c X C κ)) ∧
    ∀ κ (σ : Cell (nc N1 c) (mm M1)), capF (EE N1 M1 c X C κ) (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1 := by
  have G := gen_grid hF h hc
  have bd : ∀ κ (σ : Cell (nc N1 c) (mm M1)), capF (EE N1 M1 c X C κ) (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1 := by
    rintro κ ⟨⟨t, ht⟩, ⟨r, hr⟩⟩ hh
    have hh : capF (EE N1 M1 c X C κ) (pt (col N1 X t), pt (r : ℝ)) < 0 := hh
    rw [capF_cel] at hh
    have a := G.bdA κ r hr; have b := G.bdB κ t ht
    refine ⟨Nat.pos_of_ne_zero fun e => ?_, ?_, Nat.pos_of_ne_zero fun e => ?_, ?_⟩
    · dsimp only at e; subst e; exact absurd hh (not_lt.2 a.1)
    · by_contra k; have : t = N1 + c + 100 + 1 - 1 := by have e : nc N1 c = N1 + c + 100 + 1 := rfl; dsimp only at k; omega
      rw [this] at hh; exact absurd hh (not_lt.2 a.2)
    · dsimp only at e; subst e; exact absurd hh (not_lt.2 b.1)
    · by_contra k; have : r = mm M1 - 1 := by simp only at *; omega
      rw [this] at hh; exact absurd hh (not_lt.2 b.2)
  refine ⟨?_, ?_, bd⟩
  · rintro κ κ' ne ⟨⟨t, ht⟩, ⟨r, hr⟩⟩ hh
    have hh : capF (EE N1 M1 c X C κ) (pt (col N1 X t), pt (r : ℝ)) < 0 := hh
    show 0 < capF (EE N1 M1 c X C κ') (pt (col N1 X t), pt (r : ℝ))
    rw [capF_cel] at hh ⊢
    exact G.nb0 κ κ' ne t r ht hr hh
  · intro κ κ' ne σ σ' hh hh' nb
    have b1 := bd κ σ hh; have b2 := bd κ' σ' hh'
    obtain ⟨⟨t, ht⟩, ⟨r, hr⟩⟩ := σ
    obtain ⟨⟨t', ht'⟩, ⟨r', hr'⟩⟩ := σ'
    have hh : capF (EE N1 M1 c X C κ) (pt (col N1 X t), pt (r : ℝ)) < 0 := hh
    have hh' : capF (EE N1 M1 c X C κ') (pt (col N1 X t'), pt (r' : ℝ)) < 0 := hh'
    rw [capF_cel] at hh hh'
    dsimp only at b1 b2
    have nv : ∀ {k : ℕ} (a b : Fin k), b = nxt a → 0 < b.1 → b.1 = a.1 + 1 := by
      intro k a b e h
      have := congrArg Fin.val e
      rw [nxt_val] at this; split_ifs at this <;> omega
    refine absurd hh' (not_lt.2 (G.nb κ κ' ne t t' r r' ht ht' hr hr' ?_ ?_ ?_ ?_ ?_ hh))
    all_goals
      rcases nb with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩ <;> have q1 := congrArg Fin.val e <;> have q2 := nv _ _ e' (by first | exact b1.1 | exact b1.2.2.1 | exact b2.1 | exact b2.2.2.1) <;> dsimp only at q1 q2 <;> omega

end gen

/-! ## 3. The frame caps -/
/-- 𝗆(x) of the paper, by the value of the column -/
noncomputable def mv (N1 M1 : ℕ) (x : ℝ) : ℕ := open Classical in if (N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37 then M1 + 60 else M1

/-- 𝗇(z) of the paper -/
def nv (N1 M1 z : ℕ) : ℕ := if M1 + 57 ≤ z ∧ z ≤ M1 + 97 then N1 + 60 else N1

/-- THE LIST OF THE FRAME CAPS as printed (types 1 to 7), by the value at the cell (x, z); xi t = column number t. Types: rdom z s = 1, rD j = 2, rX j = 3, cdom t s = 4, cD i = 5,
cX i = 6, L1, L2, L3 = 7; the ranges of the numbers are `Ix0.Ok` -/
noncomputable def frameVal (N1 M1 : ℕ) (ξ : ℕ → ℝ) : Ix0 → ℝ → ℝ → ℝ
  | .rdom j s, x, z => let i : ℝ := (nv N1 M1 j + 1 + 4 * s.1 + 2 * (j % 2) : ℕ); 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1
  | .rD j, x, z => let i : ℝ := (nv N1 M1 j + 15 + 3 * (j % 3) : ℕ); (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1)
  | .rX j, x, z => let i : ℝ := (nv N1 M1 j + 24 + 3 * (j % 4) : ℕ); (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1)
  | .cdom t s, x, z => let j : ℝ := (mv N1 M1 (ξ t) + 1 + 4 * s.1 + 2 * (t % 2) : ℕ)
      (x - ξ (t - 1)) * (x - ξ (t + 1)) / ((ξ t - ξ (t - 1)) * (ξ (t + 1) - ξ t)) + 1 / 2 * (z - j) * (z - j - 1)
  | .cD i, x, z => let j : ℝ := (mv N1 M1 i + 15 + 3 * (i % 3) : ℕ); 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1
  | .cX i, x, z => let j : ℝ := (mv N1 M1 i + 24 + 3 * (i % 4) : ℕ); 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1
  | .L1, x, z => 15 * (x - (N1 + 40)) ^ 2 + (z - (M1 + 45)) ^ 2 - 64
  | .L2, x, z => 15 * (x - (N1 + 48)) ^ 2 + 4 * (z - (M1 + 45)) ^ 2 - 256
  | .L3, x, z => (x - (N1 + 47)) ^ 2 + 15 * (z - (M1 + 56)) ^ 2 - 64

section frame

variable {N1 M1 c : ℕ} {X : Finset ℝ}

/-- the columns N1 - 3, N1 - 2, N1 - 1 have the numbers N1 + c - 3, .. -/
theorem col_low (hF : FrameCols N1 X) (j : ℕ) (hj : j ≤ 5) : col N1 X (N1 + X.card - j) = ((N1 - j : ℕ) : ℝ) := by
  have hg := hF.good
  have big := hF.big
  induction j with
  | zero => have := PT4.Arith.col_big hg 0 (by omega); simpa using this
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨t, h1, h2⟩ := PT4.Arith.col_surj hg (Or.inr ⟨N1 - (j + 1), by omega, rfl⟩ : (((N1 - (j + 1) : ℕ) : ℝ)) ∈ Cols (N1 + 100) X)
    have h3 : t < N1 + X.card - j := by
      rw [← PT4.Arith.col_lt_iff hg h1 (by simp only [nn]; omega), h2, ih]
      exact_mod_cast (by omega : N1 - (j + 1) < N1 - j)
    rcases Nat.lt_or_eq_of_le (by omega : t ≤ N1 + X.card - (j + 1)) with h | h
    · exfalso
      have h4 := PT4.Arith.col_mono hg h (by simp only [nn]; omega)
      have h5 := PT4.Arith.col_mono hg (by omega : N1 + X.card - (j + 1) < N1 + X.card - j) (by simp only [nn]; omega)
      rw [h2] at h4
      rw [ih] at h5
      have h6 : (N1 : ℝ) - 5 ≤ ((N1 - (j + 1) : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; have : (j : ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
                                                              linarith
      rcases PT4.Arith.col_mem hg (t := N1 + X.card - (j + 1)) (by simp only [nn]; omega) with q | ⟨k, -, k2⟩
      · have := (hF.pl _ q).1; linarith
      · rw [k2] at h4 h5
        have h7 : N1 - (j + 1) < k := by exact_mod_cast h4
        have h8 : k < N1 - j := by exact_mod_cast h5
        omega
    · rw [← h]; exact h2

/-- 𝗆 by the number of the column -/
theorem mv_col (hF : FrameCols N1 X) {t : ℕ} (ht : t < nn N1 X) : PC (N1 + X.card) M1 t = mv N1 M1 (col N1 X t) := by
  have hg := hF.good
  have big := hF.big
  unfold PC mv
  have a := col_low hF 3 (by omega)
  have b := PT4.Arith.col_big hg 37 (by omega)
  rw [Nat.cast_sub (by omega)] at a
  push_cast at a b
  have e : (N1 + X.card ≤ t + 3 ∧ t ≤ N1 + X.card + 37) ↔ ((N1 : ℝ) - 3 ≤ col N1 X t ∧ col N1 X t ≤ N1 + 37) := by
    rw [← a, ← b, ← not_lt (b := col N1 X (N1 + X.card - 3)), ← not_lt (b := col N1 X t), PT4.Arith.col_lt_iff hg ht (by simp only [nn]; omega), PT4.Arith.col_lt_iff hg (by simp only [nn]; omega) ht]
    omega
  simp only [e]

theorem mv_int (i : ℕ) : PC N1 M1 i = mv N1 M1 i := by
  unfold PC mv
  have e : (N1 ≤ i + 3 ∧ i ≤ N1 + 37) ↔ ((N1 : ℝ) - 3 ≤ (i : ℝ) ∧ (i : ℝ) ≤ N1 + 37) := by
    rw [sub_le_iff_le_add]; exact_mod_cast Iff.rfl
  simp only [e]

/-- the frame cap with the name d, as an element of 𝓕 -/
noncomputable def frameF (N1 M1 : ℕ) (X : Finset ℝ) (c : ℕ) (d : {d : Ix0 // d.Ok N1 M1 c}) : E4 →ᵃ[ℝ] ℝ := capF (cap0 N1 M1 X d.1)

/-- FIDELITY LEMMA: the frame caps have the values of the printed list -/
theorem frame_values (hF : FrameCols N1 X) (hc : X.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) (x z : ℝ) : frameF N1 M1 X c d (pt x, pt z) = frameVal N1 M1 (col N1 X) d.1 x z := by
  subst hc
  obtain ⟨d, hd⟩ := d
  show capF (cap0 N1 M1 X d) (pt x, pt z) = _
  rw [capF_cel]
  cases d with
  | rdom j s => simp only [cap0, eD, Ell.F, frameVal, show nv N1 M1 j = PR N1 M1 j from rfl]; ring
  | rD j => simp only [cap0, eD', Ell.F, frameVal, show nv N1 M1 j = PR N1 M1 j from rfl]; ring
  | rX j => simp only [cap0, eX', Ell.F, frameVal, show nv N1 M1 j = PR N1 M1 j from rfl]; ring
  | cdom t s =>
    simp only [Ix0.Ok] at hd
    have hg := hF.good
    have m1 := PT4.Arith.col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
    have m2 := PT4.Arith.col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
    simp only [cap0, frameVal]
    rw [PT4.Arith.eC_F m1 m2, mv_col hF (by simp only [nn]; omega)]; ring
  | cD i => simp only [cap0, eD, Ell.F, frameVal, ← mv_int]; ring
  | cX i => simp only [cap0, eX, Ell.F, frameVal, ← mv_int]; ring
  | L1 => simp only [cap0, Ell.F, frameVal]; ring
  | L2 => simp only [cap0, Ell.F, frameVal]
  | L3 => simp only [cap0, Ell.F, frameVal]; ring

/-- the empty system of further caps -/
theorem fur_empty (hF : FrameCols N1 X) : Fur N1 M1 X (fun e : Empty => e.elim) :=
  ⟨⟨hF.good, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, fun i => i.elim, fun i => i.elim⟩

theorem frame_pos (hF : FrameCols N1 X) (hc : X.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) {t r : ℕ} (ht : t < nc N1 c)
    (h : ¬ Non N1 M1 c t (xi (col N1 X t)) r d.1) : 0 < (cap0 N1 M1 X d.1).F (col N1 X t) r := by
  subst hc
  by_contra k
  exact h ((PT4.Arith.c0_signs hF.good d.2 ht r).2 (not_lt.1 k))

/-- the frame caps are positive at the columns < N1 and the rows < M1 -/
theorem frame_in (hF : FrameCols N1 X) (hc : X.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) {t r : ℕ} (ht : t < nc N1 c) (h1 : col N1 X t < N1) (h2 : r < M1) :
    0 < (cap0 N1 M1 X d.1).F (col N1 X t) r := by
  refine frame_pos hF hc d ht fun k => ?_
  subst hc
  have := PT4.Arith.non_out (PT4.Arith.cell hF.good ht) k
  have q := (PT4.Arith.lt_iff_xi (col N1 X t) N1).1 (by push_cast; exact h1)
  omega

/-- the frame caps have the same signs in two systems with the same places -/
theorem frame_same {X' : Finset ℝ} (hF : FrameCols N1 X) (hF' : FrameCols N1 X') (hc : X.card = c) (hc' : X'.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) {t : ℕ} (ht : t < nc N1 c)
    (e : xi (col N1 X t) = xi (col N1 X' t)) (r : ℕ) : SignType.sign ((cap0 N1 M1 X d.1).F (col N1 X t) r) = SignType.sign ((cap0 N1 M1 X' d.1).F (col N1 X' t) r) := by
  subst hc
  have := PT4.Cls.c0_same (M1 := M1) hF.good hF'.good hc' ht e d.2 r
  exact sgn_ext this.1 this.2
where
  sgn_ext {a b : ℝ} (h1 : a < 0 ↔ b < 0) (h2 : a = 0 ↔ b = 0) : SignType.sign a = SignType.sign b := by
    rcases lt_trichotomy a 0 with h | h | h
    · rw [sign_neg h, sign_neg (h1.1 h)]
    · rw [h, h2.1 h]
    · have : 0 < b := lt_of_le_of_ne (not_lt.1 fun k => lt_asymm h (h1.2 k)) fun k => h.ne' (h2.2 k.symm)
      rw [sign_pos h, sign_pos this]

/-- SOURCE:  "(a) The frame caps satisfy (S0)
(S1), and no hole cell is in the first or last row or column.  (b) Their signs at the cells depend only on N_1, M_1 and the order of the columns.  (c) They are
positive at all cells with x <= N_1 - 2 and z <= M_1 - 1."
HAND PROOF.  Write xi(x) = 2 floor(x), plus 1 for a column that is not an integer.  The sign of a cap of the types 1, 2, 3, 5, 6, 7 at a column depends on xi
only, that of a cap of type 4 on the number of the column; this is (b).  The lists of the cells at which a cap is <= 0 are finite boxes: the caps of the types
1, 2, 3 are in the regions I, II, those of the types 4, 5, 6 in III, IV, those of type 7 in V, and cells of different regions are at least 2 apart in x or in
z.  Inside one region the caps of different types have columns (rows) in different intervals, and two caps of one type have the remainders of their numbers
modulo 2, 3 or 4 in their columns (rows).  The remaining pairs (5, 5), (5, 6), (6, 6) in neighbouring rows would need a column with a place that is 2 mod 3 or
not 3 mod 4, and all places are 3 or 7 mod 12.  All these cases are linear inequalities between integers.  A cell at which a cap is <= 0 has its column >= N_1
or its row >= M_1; this is (c).  The library module Library.Classes.Host (sep1, bord), Library.Classes.Code (c0_same), Library.NumberFields.Separation (non_out) hold these lists.
FIDELITY.  The columns are the integers 0, .., N1 + 100 and a finite set X of c numbers with the properties that the paper uses for the frame caps
(`FrameCols`: no integer, below N1 - 5, places 3 or 7 mod 12, N1 >= 10); the base host has them (`Base.frame` in Library.MarkedFacetSteps.BaseHost), so this is more general.  `xs`, `zs`
are the columns and rows in their order, M = M1 + 100.  The caps are `frameF`; `frame_values` proves that their values at all (x,z) are the printed ones
(`frameVal`), with n(z) and m(x) as printed.  (S0), (S1), neighbours (cyclic) are those of M1Caps.  (a): the last part says that a hole cell has a column
number and a row number that are not the first and not the last one.  (b): "the order of the columns" is: at each number t the two columns have the same
position relative to all integers (the integers are columns with fixed names).  (c) is proved for x < N1, which is a little more. -/
theorem st_frameok (hF : FrameCols N1 X) (hc : X.card = c) :
    (S0 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧ S1 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧
      ∀ d (σ : Cell (nc N1 c) (mm M1)), frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1) ∧
    (∀ X' : Finset ℝ, FrameCols N1 X' → X'.card = c → (∀ t (k : ℤ), (xs N1 X c t < k ↔ xs N1 X' c t < k) ∧ ((k : ℝ) < xs N1 X c t ↔ (k : ℝ) < xs N1 X' c t)) →
      sgn (xs N1 X c) (zs M1) (frameF N1 M1 X c) = sgn (xs N1 X' c) (zs M1) (frameF N1 M1 X' c)) ∧
    ∀ d (σ : Cell (nc N1 c) (mm M1)), xs N1 X c σ.1 < N1 → zs M1 σ.2 ≤ M1 - 1 → 0 < frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) := by
  obtain ⟨h0, h1, h2⟩ := gen_S (M1 := M1) hF (fur_empty hF) hc
  refine ⟨⟨fun d d' ne => h0 (.inr d) (.inr d') fun e => ne (Sum.inr_injective e), fun d d' ne => h1 (.inr d) (.inr d') fun e => ne (Sum.inr_injective e), fun d => h2 (.inr d)⟩, ?_, ?_⟩
  · intro X' hF' hc' ord
    funext d ⟨t, r⟩
    show SignType.sign (capF _ (pt (col N1 X t), pt (r.1 : ℝ))) = SignType.sign (capF _ (pt (col N1 X' t), pt (r.1 : ℝ)))
    rw [capF_cel, capF_cel]
    refine frame_same hF hF' hc hc' d t.2 ?_ r
    -- the integer xi is known from the order
    have o := ord t
    simp only [xs] at o
    have a1 := fun k : ℤ => (PT4.Arith.lt_iff_xi (col N1 X t) k).symm.trans ((o k).1.trans (PT4.Arith.lt_iff_xi _ k))
    have a2 := fun k : ℤ => (PT4.Cls.gt_iff_xi (col N1 X t) k).symm.trans ((o k).2.trans (PT4.Cls.gt_iff_xi _ k))
    have b1 := a1 (xi (col N1 X t) / 2); have b2 := a1 (xi (col N1 X t) / 2 + 1); have b3 := a2 (xi (col N1 X t) / 2)
    omega
  · intro d σ h h'
    show 0 < capF _ (pt (col N1 X σ.1), pt (σ.2.1 : ℝ))
    rw [capF_cel]
    refine frame_in hF hc d σ.1.2 h ?_
    have : (σ.2.1 : ℝ) + 1 ≤ M1 := by have : (σ.2.1 : ℝ) ≤ M1 - 1 := h'
                                      linarith
    exact_mod_cast this

end frame

end PL.M1
