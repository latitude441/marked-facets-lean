/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.FrameCaps
public import Library.Universal.Caps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_arsign. Chord caps: the first summand is 0 at xi_1, xi_2, it is -1 at xi_3, xi_4 and more than -4 everywhere. So the cap is negative exactly for xi_1 < x < xi_2 in the row c and for xi_3 < x < xi_4 in the rows c +- 1, and 0 exactly at the ends. The order of the columns does not depend on y. Square caps: with i = x - e and k = (2+varsigma)(12+chi-varsigma)/24 the value is i(i-14-chi) + k((z-c)^2-25). At i = 0, 14+chi the first summand is 0, at i = 2+varsigma it is -24k, and by the equation (square) it is 24k at i = -2+varrho. So there the zeros are z-c = +-5, +-7, +-1. At an integer i /= 0 the bounds (near) give 1.2391 < k < 1.2439 and put the first summand strictly between two consecutive values k(25-b^2); `bt`, `sq_int`). The other columns have places <= e-10 or >= e+22; there the cap is positive. Position: the least column is P_1 - 5 = 10; pi + Delta and P°_j + 32 and e + 16 are at most N_1 - 3.

st_basefacts. (B1) Two caps of the arithmetic are <= 0 only in rows with a distance >= 4, only at columns in [10, N_1 - 3] and rows in [2, M_0 - 22] (st_arsign). A frame cap that is negative has its column > N_1 or its row > M_1. With the frame caps (st_frameok, `gen_S`) this gives (S0), (S1). The window has rows from M_0 to M_1 - 2 and columns < N_1. The number of each column has the same name for all y, because the order does not depend on y (`col_nm`); the signs at a name do not depend on y; st_lattice_same gives the vertices. (B2) At a zero of a cap no other cap is negative by (S0). No hole and no window cell is in the first or last row or column. A third cell of a row: column N_1 + 97, for the rows M_1, .., M_1 + 34 column N_1 + 35. A third cell of a column: row M_1 + 97, for the columns N_1, .., N_1 + 34 row M_1 + 59, for N_1 + 60, .., N_1 + 94 row M_1 + 45. No cap is <= 0 there. Chain: go in the row to the first column. (B3) The caps of type 1 (rows) and 4 (columns). (B4) Sides: three cells of O in the column x_t make the part in z constant, and one more cell in the next column fixes the rest. Caps: all zeros are in O, and a cap is known from its zeros up to a factor (`kernel` of the module Library.Classes.Exist for the frame caps; for the arithmetic caps the systems of linear equations at (xi_1,c), (xi_2,c), (xi_3,c+-1), and at (e,c+-5), (e+14+chi,c+5), (e+2+varsigma,c+7)).

Definitions. `Base`: THE INPUT OF THE BASE HOST: a system Sigma with nb names, m1 sum equations x_i + x_i' = x_l + g and m2 equations (square), numbered 1, .., m1 + m2 by `num`; for each point y of a set Y the values v y of the names; the finite set I with the functions theta, their names jI and the integers m; H, N; the numbering `rk` of the centre rows of the caps of the arithmetic. `Ok`: The assumptions of the paper on the input. `P`: P_i = 12 i + 3, i = 1, .., nb. `Po`: P°_j = 12 nb + 24 j, for the equation with the number j = 1, .., m1 + m2. `k0`: k_0. `N1`: N_1. `cb`: The number of the caps of the arithmetic. `L`: The names of the columns that are not integers: (i, 0), (i, 1) = the home columns P_i + x_i, P_i + 4 + x_i; (e, 0), (e, 1), (e, 2) = the three columns of the equation e; the columns of I. `off`: The offsets of the columns of an equation from P°: 3, 15, 19 for a sum; -2, 2, 14 from e = P° + 5 for (square). `nam`: The names in the columns of an equation: x_l, x_i, x_i' for a sum; varrho, varsigma, chi for (square). `pl`: The place of a column. `fr`: The column minus its place. `ξ`: THE COLUMNS that are not integers. `K`: The copies: the columns that are not integers and not home columns, `Sum.inr c` in `L`. `cn`: The name x_i of which c is a copy. `Q`: The names of the chord caps: three home caps for each name, two copy caps for each copy, one sum cap for each sum equation. `AC`: The names of the caps of the arithmetic. `Δ`: Delta = p - P_i of a copy. `pi`: Pi = P_i + floor(Delta / 3) + epsilon, epsilon = 2, 3. `o`: The four columns xi_1, xi_2, xi_3, xi_4 of the chord cap H[xi_1, xi_2 | xi_3, xi_4] (integers `inl`, further columns `inr`). `ce`: The centre rows 10, 30, 50, . `C`: THE CAPS OF THE ARITHMETIC: `chord ξ1 ξ2 ξ3 c` is (x-ξ1)(x-ξ2)/((ξ3-ξ1)(ξ2-ξ3)) + (z-c)^2; `sqc e u w c` is (x-e)(x-e-14-w) + ((2+u)(12+w-u)/24) ((z-c)^2 - 25). `ee`: The integer e of an equation (square). `cL`: The number of the columns that are not integers. `Cp`: The names of all caps of 𝓒: the caps of the arithmetic and the frame caps. `nC`: The number of the columns; the number of the rows is `mm B.M1` = M + 1, M = M_1 + 100. `xc`: The columns x_0 < .. < x_l of y: the integers 0, .., l_0 = N_1 + 100 and the numbers `ξ y`, in their order. `zc`: The rows 0, .., M. `cap`: The set 𝓒(y) of the caps. `Win`: The window. `Out`: THE OUTER CELLS 𝓞: the cells outside of the window at which no cap of 𝓒 is negative.

=== STATEMENTS
* places : "All places are 3 or 7 mod 12, and they are in [15, k_0 + H]"
* pl_inj : Different names, but for two names of I, have different places
* names : The columns with names, "The order of all columns does not depend on y"
* allowed : "The chord caps are allowed": xi_1 < xi_3 < xi_4 < xi_2, xi_1 + xi_2 = xi_3 + xi_4, 2 (xi_4 - xi_3) <= xi_2 - xi_1
* o_bd : The columns of a chord cap are in [10, N1 - 3]
* chord_sg : The signs of a chord cap
* near_e : The columns near e
* rim_v : The values of the square cap at the columns of its equation
* sq_sg : The signs of a square cap, by the integer xi of the column
* box : Where the caps are <= 0
* sq_zero : The names of the zeros of a square cap
* col_nm : The column number t has the same name for all y
* sgn_eq : The signs of all caps do not depend on y
* win_pos : All caps are positive at the cells of the window
* rim_out : The zeros of the caps are in 𝓞
* free_out : a cell with column >= N1 or row >= M1 at which no frame cap is <= 0 is in 𝓞
* border_out : The cells of the first and last row and column are in 𝓞
* row3 : Each row has three cells in 𝓞
* col3 : Each column has three cells in 𝓞
* frame_at : a frame cap at the cell with the numbers t, r
* quad0 : a polynomial of degree 2 with three zeros is 0
* line2 : The line through two columns
* ker_col : (B4) for the sides of A
* ker_row : (B4) for the sides of B
* cap_ker : a cap of a system is known from its zeros, up to a factor
* ker_cap : (B4) for the caps
-/

/-! # Marked facet steps: base host

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Set

open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)

open PT4.Cls (Od EE Grid Sys0 chord Ch)

open PT4.Gf (kq sqc)

open PT4.Per (cv In XF Names)

namespace PL.M1

/-! ## 1. The input and the lists -/
/-- THE INPUT OF THE BASE HOST: a system Sigma with nb names, m1 sum equations x_i + x_i' = x_l + g and m2 equations (square), numbered 1, .., m1 + m2 by `num`; for each point y
of a set Y the values v y of the names; the finite set I with the functions theta, their names jI and the integers m; H, N; the numbering `rk` of the centre rows of the caps of the arithmetic -/
structure Base where
  nb : ℕ
  m1 : ℕ
  m2 : ℕ
  /-- the sum equations -/
  si : Fin m1 → Fin nb
  si' : Fin m1 → Fin nb
  sl : Fin m1 → Fin nb
  g : Fin m1 → Fin 2
  /-- the names varsigma, varrho, chi of the equations (square) -/
  vs : Fin m2 → Fin nb
  vr : Fin m2 → Fin nb
  vc : Fin m2 → Fin nb
  num : Fin m1 ⊕ Fin m2 ≃ Fin (m1 + m2)
  Y : Type
  v : Y → Fin nb → ℝ
  I : Type
  [fI : Fintype I]
  θ : Y → I → ℝ
  /-- the name of the function theta_a in Sigma -/
  jI : I → Fin nb
  m : I → ℤ
  H : ℕ
  N : ℕ
  rk : ((Fin nb × Fin 3) ⊕ ((((Fin m1 ⊕ Fin m2) × Fin 3) ⊕ I) × Fin 2) ⊕ Fin m1) ⊕ Fin m2 ≃ Fin (3 * nb + 7 * (m1 + m2) + 2 * Fintype.card I)

attribute [instance] Base.fI

namespace Base

variable (B : Base)

/-- the assumptions of the paper on the input -/
structure Ok : Prop where
  v01 : ∀ y i, 0 < B.v y i ∧ B.v y i < 1
  sum : ∀ y j, B.v y (B.si j) + B.v y (B.si' j) = B.v y (B.sl j) + (B.g j).1
  /-- the equation (square) -/
  sq : ∀ y j, (2 + B.v y (B.vs j)) ^ 2 + (-2 + B.v y (B.vr j)) ^ 2 = (14 + B.v y (B.vc j)) * (B.v y (B.vs j) + B.v y (B.vr j))
  /-- the bounds (near) -/
  near : ∀ y j, |B.v y (B.vs j) - 1 / 2| < 1 / 1000 ∧ |B.v y (B.vc j) - 5 / 12| < 14 / 1000
  /-- theta_a is one of the names of Sigma -/
  θj : ∀ y a, B.θ y a = B.v y (B.jI a)
  m12 : ∀ a, (12 : ℤ) ∣ B.m a
  H0 : 0 < B.H
  mH : ∀ a, |B.m a| + 1 < B.H
  dist : ∀ y a b, (B.m a : ℝ) + B.θ y a = B.m b + B.θ y b → a = b
  ord : ∀ y y' a b, (B.m a : ℝ) + B.θ y a < B.m b + B.θ y b → (B.m a : ℝ) + B.θ y' a < B.m b + B.θ y' b

/-- P_i = 12 i + 3, i = 1, .., nb -/
def P (i : Fin B.nb) : ℕ := 12 * (i.1 + 1) + 3

/-- P°_j = 12 nb + 24 j, for the equation with the number j = 1, .., m1 + m2 -/
def Po (e : Fin B.m1 ⊕ Fin B.m2) : ℕ := 12 * B.nb + 24 * ((B.num e).1 + 1)

/-- k_0 -/
def k0 : ℕ := 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3

/-- N_1 -/
def N1 : ℕ := 2 * (B.k0 + B.H) + 10 + B.N

/-- the number of the caps of the arithmetic -/
def cb : ℕ := 3 * B.nb + 7 * (B.m1 + B.m2) + 2 * Fintype.card B.I

def M0 : ℕ := 20 * B.cb + 20

def b0 : ℕ := B.M0 + B.H

def M1 : ℕ := B.b0 + B.H + 2

/-- the names of the columns that are not integers: (i, 0), (i, 1) = the home columns P_i + x_i, P_i + 4 + x_i; (e, 0), (e, 1), (e, 2) = the three columns of the equation e; the columns of I -/
abbrev L : Type := (Fin B.nb × Fin 2) ⊕ ((Fin B.m1 ⊕ Fin B.m2) × Fin 3) ⊕ B.I

/-- the offsets of the columns of an equation from P°: 3, 15, 19 for a sum; -2, 2, 14 from e = P° + 5 for (square) -/
def off : Fin B.m1 ⊕ Fin B.m2 → Fin 3 → ℕ
  | .inl _ => ![3, 15, 19]
  | .inr _ => ![3, 7, 19]

/-- the names in the columns of an equation: x_l, x_i, x_i' for a sum; varrho, varsigma, chi for (square) -/
def nam : Fin B.m1 ⊕ Fin B.m2 → Fin 3 → Fin B.nb
  | .inl j => ![B.sl j, B.si j, B.si' j]
  | .inr j => ![B.vr j, B.vs j, B.vc j]

/-- the place of a column -/
def pl : B.L → ℕ
  | .inl (i, b) => B.P i + 4 * b.1
  | .inr (.inl (e, k)) => B.Po e + B.off e k
  | .inr (.inr a) => (B.k0 + B.m a).toNat

/-- the column minus its place -/
def fr (y : B.Y) : B.L → ℝ
  | .inl (i, _) => B.v y i
  | .inr (.inl (e, k)) => B.v y (B.nam e k)
  | .inr (.inr a) => B.θ y a

/-- THE COLUMNS that are not integers -/
def ξ (y : B.Y) (a : B.L) : ℝ := B.pl a + B.fr y a

/-- the copies: the columns that are not integers and not home columns, `Sum.inr c` in `L` -/
abbrev K : Type := ((Fin B.m1 ⊕ Fin B.m2) × Fin 3) ⊕ B.I

/-- the name x_i of which c is a copy -/
def cn : B.K → Fin B.nb
  | .inl (e, k) => B.nam e k
  | .inr a => B.jI a

/-- the names of the chord caps: three home caps for each name, two copy caps for each copy, one sum cap for each sum equation -/
abbrev Q : Type := (Fin B.nb × Fin 3) ⊕ (B.K × Fin 2) ⊕ Fin B.m1

/-- the names of the caps of the arithmetic -/
abbrev AC : Type := B.Q ⊕ Fin B.m2

/-- Delta = p - P_i of a copy -/
def Δ (c : B.K) : ℕ := B.pl (.inr c) - B.P (B.cn c)

/-- pi = P_i + floor(Delta / 3) + epsilon, epsilon = 2, 3 -/
def pi (c : B.K) (ε : Fin 2) : ℕ := B.P (B.cn c) + B.Δ c / 3 + (2 + ε.1)

/-- the four columns xi_1, xi_2, xi_3, xi_4 of the chord cap H[xi_1, xi_2 | xi_3, xi_4] (integers `inl`, further columns `inr`) -/
def o : B.Q → Fin 4 → ℕ ⊕ B.L
  | .inl (i, 0) => ![.inl (B.P i - 5), .inr (.inl (i, 1)), .inl (B.P i - 1), .inr (.inl (i, 0))]
  | .inl (i, 1) => ![.inl (B.P i - 4), .inr (.inl (i, 1)), .inl (B.P i), .inr (.inl (i, 0))]
  | .inl (i, 2) => ![.inl (B.P i - 3), .inr (.inl (i, 1)), .inr (.inl (i, 0)), .inl (B.P i + 1)]
  | .inr (.inl (c, ε)) => ![.inr (.inl (B.cn c, 0)), .inl (B.pi c ε + B.Δ c), .inl (B.pi c ε), .inr (.inr c)]
  | .inr (.inr j) => ![.inr (.inr (.inl (.inl j, 0))), .inl (B.Po (.inl j) + 31 + (B.g j).1), .inr (.inr (.inl (.inl j, 1))), .inr (.inr (.inl (.inl j, 2)))]

/-- the centre rows 10, 30, 50, .. -/
def ce (κ : B.AC) : ℕ := 10 + 20 * (B.rk κ).1

/-- THE CAPS OF THE ARITHMETIC: `chord ξ1 ξ2 ξ3 c` is (x-ξ1)(x-ξ2)/((ξ3-ξ1)(ξ2-ξ3)) + (z-c)^2; `sqc e u w c` is (x-e)(x-e-14-w) + ((2+u)(12+w-u)/24) ((z-c)^2 - 25) -/
noncomputable def C (y : B.Y) : B.AC → Ell
  | .inl q => chord (cv (B.ξ y) (B.o q 0)) (cv (B.ξ y) (B.o q 1)) (cv (B.ξ y) (B.o q 2)) (B.ce (.inl q))
  | .inr j => sqc ((B.Po (.inr j) + 5 : ℕ) : ℝ) (B.v y (B.vs j)) (B.v y (B.vc j)) (B.ce (.inr j))

variable {B}

/-! ## 2. Places and names -/
theorem off3 (e : Fin B.m1 ⊕ Fin B.m2) (k : Fin 3) : (B.off e k = 3 ∧ k = 0) ∨ (B.off e k = 15 ∧ k = 1 ∧ e.isLeft) ∨ (B.off e k = 7 ∧ k = 1 ∧ e.isRight) ∨ (B.off e k = 19 ∧ k = 2) := by
  rcases e with j | j <;> fin_cases k <;> simp [off]

theorem Po_bd (e : Fin B.m1 ⊕ Fin B.m2) : 12 * B.nb + 24 ≤ B.Po e ∧ B.Po e ≤ 12 * B.nb + 24 * (B.m1 + B.m2) := by
  have := (B.num e).2; unfold Po; omega

theorem Po_od (e : Fin B.m1 ⊕ Fin B.m2) : B.Po e % 12 = 0 := by unfold Po; omega

theorem Po_far {e e' : Fin B.m1 ⊕ Fin B.m2} (h : e ≠ e') : B.Po e + 24 ≤ B.Po e' ∨ B.Po e' + 24 ≤ B.Po e := by
  have : (B.num e).1 ≠ (B.num e').1 := fun k => h (B.num.injective (Fin.ext k))
  unfold Po; omega

theorem P_bd (i : Fin B.nb) : 15 ≤ B.P i ∧ B.P i ≤ 12 * B.nb + 3 := by have := i.2; unfold P; omega

theorem P_od (i : Fin B.nb) : B.P i % 12 = 3 := by unfold P; omega

theorem P_far {i i' : Fin B.nb} (h : i ≠ i') : B.P i + 12 ≤ B.P i' ∨ B.P i' + 12 ≤ B.P i := by
  have : i.1 ≠ i'.1 := fun k => h (Fin.ext k)
  unfold P; omega

theorem pl_win (O : B.Ok) (a : B.I) : (B.pl (.inr (.inr a)) : ℤ) = B.k0 + B.m a ∧ B.k0 + 2 ≤ B.pl (.inr (.inr a)) + B.H ∧ B.pl (.inr (.inr a)) + 2 ≤ B.k0 + B.H := by
  have h := O.mH a
  have a1 := neg_abs_le (B.m a); have a2 := le_abs_self (B.m a)
  have : (B.pl (.inr (.inr a)) : ℤ) = B.k0 + B.m a := by
    show ((B.k0 + B.m a).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg]; unfold k0; push_cast; omega
  omega

theorem pl_eq (e : Fin B.m1 ⊕ Fin B.m2) (k : Fin 3) : B.pl (.inr (.inl (e, k))) = B.Po e + B.off e k := rfl

theorem pl_home (i : Fin B.nb) (b : Fin 2) : B.pl (.inl (i, b)) = B.P i + 4 * b.1 := rfl

/-- "All places are 3 or 7 mod 12, and they are in [15, k_0 + H]" -/
theorem places (O : B.Ok) (a : B.L) : (B.pl a % 12 = 3 ∨ B.pl a % 12 = 7) ∧ 15 ≤ B.pl a ∧ B.pl a + 2 ≤ B.k0 + B.H := by
  have H0 := O.H0
  rcases a with ⟨i, b⟩ | ⟨e, k⟩ | a
  · have h1 := P_bd i; have h2 := P_od i; have := b.2
    rw [pl_home]; unfold k0; omega
  · have h1 := Po_bd e; have h2 := Po_od e; have h3 := off3 e k
    rw [pl_eq]; unfold k0; omega
  · obtain ⟨h1, h2, h3⟩ := pl_win O a
    obtain ⟨d, hd⟩ := O.m12 a
    have : (B.k0 : ℤ) = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := by unfold k0; push_cast; ring
    have : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
    omega

theorem fr01 (O : B.Ok) (y : B.Y) (a : B.L) : 0 < B.fr y a ∧ B.fr y a < 1 := by
  rcases a with ⟨i, b⟩ | ⟨e, k⟩ | a
  · exact O.v01 y i
  · exact O.v01 y _
  · show 0 < B.θ y a ∧ B.θ y a < 1
    rw [O.θj]; exact O.v01 y _

/-- different names, but for two names of I, have different places -/
theorem pl_inj (O : B.Ok) {a b : B.L} (h : B.pl a = B.pl b) : a = b ∨ ∃ i j, a = .inr (.inr i) ∧ b = .inr (.inr j) := by
  have H0 := O.H0
  have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
  rcases a with ⟨i, b1⟩ | ⟨e, k1⟩ | a <;> rcases b with ⟨i', b2⟩ | ⟨e', k2⟩ | b
  · left
    rw [pl_home, pl_home] at h
    have := b1.2; have := b2.2
    by_cases q : i = i'
    · subst q; have : b1 = b2 := Fin.ext (by omega)
      rw [this]
    · have := P_far q; omega
  · exfalso; rw [pl_home, pl_eq] at h; have := P_bd i; have := Po_bd e'; have := b1.2; have := off3 e' k2; omega
  · exfalso; rw [pl_home] at h; have := P_bd i; have := b1.2; have := pl_win O b; omega
  · exfalso; rw [pl_home, pl_eq] at h; have := P_bd i'; have := Po_bd e; have := b2.2; have := off3 e k1; omega
  · left
    rw [pl_eq, pl_eq] at h
    have h1 := off3 e k1; have h2 := off3 e' k2
    by_cases q : e = e'
    · subst q
      have : k1 = k2 := by rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> first | (exfalso; omega) | (rw [h1.2, h2.2]) | (rw [h1.2.1, h2.2.1])
      rw [this]
    · have := Po_far q; omega
  · exfalso; rw [pl_eq] at h; have := Po_bd e; have := off3 e k1; have := pl_win O b; omega
  · exfalso; rw [pl_home] at h; have := P_bd i'; have := b2.2; have := pl_win O a; omega
  · exfalso; rw [pl_eq] at h; have := Po_bd e'; have := off3 e' k2; have := pl_win O a; omega
  · exact Or.inr ⟨a, b, rfl, rfl⟩

theorem xi_win (O : B.Ok) (y : B.Y) (a : B.I) : B.ξ y (.inr (.inr a)) = B.k0 + ((B.m a : ℝ) + B.θ y a) := by
  have h : ((B.pl (.inr (.inr a)) : ℤ) : ℝ) = ((B.k0 + B.m a : ℤ) : ℝ) := by rw [(pl_win O a).1]
  push_cast at h
  show (B.pl (.inr (.inr a)) : ℝ) + B.θ y a = _
  rw [h]; ring

/-- the columns with names, "The order of all columns does not depend on y" -/
theorem names (O : B.Ok) : Names B.N1 B.pl B.ξ where
  pl4 := fun a => by have := places O a; unfold N1; omega
  od := fun a => (places O a).1
  bd := fun y a => by have := fr01 O y a; unfold ξ; constructor <;> linarith
  ord := by
    intro y y' a b h
    rcases Nat.lt_trichotomy (B.pl a) (B.pl b) with k | k | k
    · have k' : (B.pl a : ℝ) + 1 ≤ B.pl b := by exact_mod_cast k
      have := fr01 O y' a; have := fr01 O y' b; unfold ξ; linarith
    · rcases pl_inj O k with e | ⟨i, j, rfl, rfl⟩
      · rw [e] at h; exact absurd h (lt_irrefl _)
      · rw [xi_win O, xi_win O] at h ⊢
        have := O.ord y y' i j (by linarith); linarith
    · exfalso
      have k' : (B.pl b : ℝ) + 1 ≤ B.pl a := by exact_mod_cast k
      have := fr01 O y a; have := fr01 O y b; unfold ξ at h; linarith
  inx := by
    intro y a b h
    have k : B.pl a = B.pl b := by
      have := fr01 O y a; have := fr01 O y b
      unfold ξ at h
      have a1 : (B.pl a : ℝ) < B.pl b + 1 := by linarith
      have a2 : (B.pl b : ℝ) < B.pl a + 1 := by linarith
      have a1 : B.pl a < B.pl b + 1 := by exact_mod_cast a1
      have a2 : B.pl b < B.pl a + 1 := by exact_mod_cast a2
      omega
    rcases pl_inj O k with e | ⟨i, j, rfl, rfl⟩
    · exact e
    · rw [xi_win O, xi_win O] at h
      rw [O.dist y i j (by linarith)]

theorem frame (O : B.Ok) (y : B.Y) : FrameCols B.N1 (XF (B.ξ y)) where
  big := by unfold N1; omega
  pl := by
    intro x hx
    obtain ⟨a, rfl⟩ := PT4.Per.mem_XF.1 hx
    have h := places O a
    have b := (names O).bd y a
    refine ⟨?_, B.pl a, h.1, b.1, b.2⟩
    have : (B.pl a : ℝ) + 6 ≤ B.N1 := by exact_mod_cast (by unfold N1; omega : B.pl a + 6 ≤ B.N1)
    linarith [b.2]

/-! ## 3. The caps of the arithmetic -/
theorem Δ_bd (O : B.Ok) (c : B.K) : 24 ≤ B.Δ c ∧ B.P (B.cn c) + B.Δ c = B.pl (.inr c) ∧ B.pl (.inr c) + 2 ≤ B.k0 + B.H := by
  have h2 := (places O (.inr c)).2.2
  have h3 := P_bd (B.cn c)
  have H0 := O.H0
  have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
  have h1 : 12 * B.nb + 27 ≤ B.pl (.inr c) := by
    rcases c with ⟨e, k⟩ | a
    · have := Po_bd e; have := off3 e k
      rw [pl_eq]; omega
    · have := pl_win O a; omega
  unfold Δ; omega

theorem fr_copy (O : B.Ok) (y : B.Y) (c : B.K) : B.fr y (.inr c) = B.v y (B.cn c) := by
  rcases c with ⟨e, k⟩ | a
  · rfl
  · exact O.θj y a

/-- "The chord caps are allowed": xi_1 < xi_3 < xi_4 < xi_2, xi_1 + xi_2 = xi_3 + xi_4, 2 (xi_4 - xi_3) <= xi_2 - xi_1 -/
theorem allowed (O : B.Ok) (y : B.Y) (q : B.Q) : Ch (cv (B.ξ y) (B.o q 0)) (cv (B.ξ y) (B.o q 1)) (cv (B.ξ y) (B.o q 2)) (cv (B.ξ y) (B.o q 3)) := by
  rcases q with ⟨i, s⟩ | ⟨c, ε⟩ | j
  · have h := O.v01 y i
    have p := P_bd i
    have c5 : ((B.P i - 5 : ℕ) : ℝ) = B.P i - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    have c4 : ((B.P i - 4 : ℕ) : ℝ) = B.P i - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    have c3 : ((B.P i - 3 : ℕ) : ℝ) = B.P i - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have c1 : ((B.P i - 1 : ℕ) : ℝ) = B.P i - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    fin_cases s <;> simp [o, cv, ξ, pl, fr] <;> simp only [c5, c4, c3, c1] <;> constructor <;> linarith
  · have h := O.v01 y (B.cn c)
    obtain ⟨d1, d2, -⟩ := Δ_bd O c
    have d2' : (B.P (B.cn c) : ℝ) + B.Δ c = B.pl (.inr c) := by exact_mod_cast d2
    have d3 : (24 : ℝ) ≤ B.Δ c := by exact_mod_cast d1
    have d4 : ((B.Δ c / 3 : ℕ) : ℝ) * 3 ≤ B.Δ c := by exact_mod_cast Nat.div_mul_le_self _ _
    have d5 : (B.Δ c : ℝ) ≤ ((B.Δ c / 3 : ℕ) : ℝ) * 3 + 2 := by exact_mod_cast (by omega : B.Δ c ≤ B.Δ c / 3 * 3 + 2)
    have pe : ((B.pi c ε : ℕ) : ℝ) = B.P (B.cn c) + ((B.Δ c / 3 : ℕ) : ℝ) + (2 + (ε.1 : ℝ)) := by unfold pi; push_cast; ring
    have e0 : (0 : ℝ) ≤ (ε.1 : ℝ) := Nat.cast_nonneg _
    have e1 : (ε.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : ε.1 ≤ 1)
    have v0 : cv (B.ξ y) (B.o (.inr (.inl (c, ε))) 0) = B.P (B.cn c) + B.v y (B.cn c) := by simp [o, cv, ξ, pl, fr]
    have v1 : cv (B.ξ y) (B.o (.inr (.inl (c, ε))) 1) = (B.pi c ε : ℝ) + B.Δ c := by simp [o, cv]
    have v2 : cv (B.ξ y) (B.o (.inr (.inl (c, ε))) 2) = (B.pi c ε : ℝ) := by simp [o, cv]
    have v3 : cv (B.ξ y) (B.o (.inr (.inl (c, ε))) 3) = B.P (B.cn c) + B.Δ c + B.v y (B.cn c) := by
      show (B.pl (.inr c) : ℝ) + B.fr y (.inr c) = _
      rw [fr_copy O, d2']
    rw [v0, v1, v2, v3, pe]
    constructor <;> linarith
  · have h1 := O.v01 y (B.si j); have h2 := O.v01 y (B.si' j); have h3 := O.v01 y (B.sl j)
    have s := O.sum y j
    have e0 : (0 : ℝ) ≤ ((B.g j).1 : ℝ) := Nat.cast_nonneg _
    simp [o, cv, ξ, pl, fr, off, nam]
    constructor <;> linarith

theorem cv_mono_le (O : B.Ok) (y : B.Y) (a : B.L) : (B.pl a : ℝ) < cv (B.ξ y) (.inr a) ∧ cv (B.ξ y) (.inr a) < B.pl a + 1 := (names O).bd y a

/-- the columns of a chord cap are in [10, N1 - 3] -/
theorem o_bd (O : B.Ok) (y : B.Y) (q : B.Q) : 10 ≤ cv (B.ξ y) (B.o q 0) ∧ cv (B.ξ y) (B.o q 1) ≤ B.N1 - 3 := by
  have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
  have n : B.N1 = 2 * (B.k0 + B.H) + 10 + B.N := rfl
  have lo : ∀ a : B.L, (10 : ℝ) ≤ cv (B.ξ y) (.inr a) := fun a => by
    have h1 := (cv_mono_le O y a).1; have h2 := (places O a).2.1
    have : (10 : ℝ) ≤ B.pl a := by exact_mod_cast (by omega : 10 ≤ B.pl a)
    linarith
  have hi : ∀ a : B.L, cv (B.ξ y) (.inr a) ≤ B.N1 - 3 := fun a => by
    have h1 := (cv_mono_le O y a).2; have h2 := (places O a).2.2
    have : (B.pl a : ℝ) + 4 ≤ B.N1 := by exact_mod_cast (by omega : B.pl a + 4 ≤ B.N1)
    linarith
  rcases q with ⟨i, s⟩ | ⟨c, ε⟩ | j
  · have p := P_bd i
    have lo' : ∀ d : ℕ, d ≤ 5 → (10 : ℝ) ≤ cv (B.ξ y) (.inl (B.P i - d) : ℕ ⊕ B.L) := fun d hd => by
      show (10 : ℝ) ≤ ((B.P i - d : ℕ) : ℝ); exact_mod_cast (by omega : 10 ≤ B.P i - d)
    fin_cases s
    · exact ⟨lo' 5 le_rfl, hi _⟩
    · exact ⟨lo' 4 (by omega), hi _⟩
    · exact ⟨lo' 3 (by omega), hi _⟩
  · refine ⟨lo _, ?_⟩
    show ((B.pi c ε + B.Δ c : ℕ) : ℝ) ≤ B.N1 - 3
    have h1 := Δ_bd O c; have := ε.2; have h4 := P_bd (B.cn c)
    have : B.pi c ε + B.Δ c + 3 ≤ B.N1 := by unfold pi; omega
    have : ((B.pi c ε + B.Δ c : ℕ) : ℝ) + 3 ≤ B.N1 := by exact_mod_cast this
    linarith
  · refine ⟨lo _, ?_⟩
    show ((B.Po (.inl j) + 31 + (B.g j).1 : ℕ) : ℝ) ≤ B.N1 - 3
    have h2 := Po_bd (B := B) (.inl j); have := (B.g j).2
    have : B.Po (.inl j) + 31 + (B.g j).1 + 3 ≤ B.N1 := by have := (B.num (.inl j)).2; omega
    have : ((B.Po (.inl j) + 31 + (B.g j).1 : ℕ) : ℝ) + 3 ≤ B.N1 := by exact_mod_cast this
    linarith

/-- the signs of a chord cap -/
theorem chord_sg (O : B.Ok) (y : B.Y) (q : B.Q) (τ : ℕ ⊕ B.L) (z : ℕ) :
    ((B.C y (.inl q)).F (cv (B.ξ y) τ) z < 0 ↔ ((z : ℤ) = B.ce (.inl q) ∧ cv (B.ξ y) (B.o q 0) < cv (B.ξ y) τ ∧ cv (B.ξ y) τ < cv (B.ξ y) (B.o q 1)) ∨
      (((z : ℤ) = B.ce (.inl q) + 1 ∨ (z : ℤ) = B.ce (.inl q) - 1) ∧ cv (B.ξ y) (B.o q 2) < cv (B.ξ y) τ ∧ cv (B.ξ y) τ < cv (B.ξ y) (B.o q 3))) ∧
    ((B.C y (.inl q)).F (cv (B.ξ y) τ) z = 0 ↔ ((z : ℤ) = B.ce (.inl q) ∧ (τ = B.o q 0 ∨ τ = B.o q 1)) ∨
      (((z : ℤ) = B.ce (.inl q) + 1 ∨ (z : ℤ) = B.ce (.inl q) - 1) ∧ (τ = B.o q 2 ∨ τ = B.o q 3))) := by
  have k := allowed O y q
  have inj : ∀ s, cv (B.ξ y) τ = cv (B.ξ y) (B.o q s) ↔ τ = B.o q s := fun s => ⟨(names O).cv_inj y, fun e => by rw [e]⟩
  show ((chord _ _ _ _).F _ _ < 0 ↔ _) ∧ ((chord _ _ _ _).F _ _ = 0 ↔ _)
  generalize B.ce (.inl q) = c at *
  by_cases e : z = c
  · subst e
    have := PT4.Cls.ch0 (T := (z : ℝ)) (X := cv (B.ξ y) τ) k
    rw [this.1, this.2, inj, inj]
    constructor <;> constructor <;> intro h
    · exact Or.inl ⟨rfl, h⟩
    · rcases h with h | h
      · exact h.2
      · omega
    · exact Or.inl ⟨rfl, h⟩
    · rcases h with h | h
      · exact h.2
      · omega
  by_cases e1 : (z : ℤ) = c + 1 ∨ (z : ℤ) = c - 1
  · have hz : ((z : ℝ) - c) ^ 2 = 1 := by
      rcases e1 with e1 | e1
      · have : (z : ℝ) = c + 1 := by exact_mod_cast e1
        rw [this]; ring
      · have : (z : ℝ) = c - 1 := by exact_mod_cast e1
        rw [this]; ring
    have := PT4.Cls.ch1 (X := cv (B.ξ y) τ) k hz
    rw [this.1, this.2, inj, inj]
    constructor <;> constructor <;> intro h
    · exact Or.inr ⟨e1, h⟩
    · rcases h with h | h
      · omega
      · exact h.2
    · exact Or.inr ⟨e1, h⟩
    · rcases h with h | h
      · omega
      · exact h.2
  · have hz : (4 : ℝ) ≤ ((z : ℝ) - c) ^ 2 := by
      have : (z : ℤ) - c ≤ -2 ∨ 2 ≤ (z : ℤ) - c := by omega
      rcases this with q | q
      · have q' : (z : ℝ) - c ≤ -2 := by exact_mod_cast q
        nlinarith
      · have q' : (2 : ℝ) ≤ (z : ℝ) - c := by exact_mod_cast q
        nlinarith
    have p := PT4.Cls.ch_far (X := cv (B.ξ y) τ) k hz
    refine ⟨iff_of_false (not_lt.2 p.le) ?_, iff_of_false p.ne' ?_⟩
    · rintro (h | h)
      · omega
      · exact e1 h.1
    · rintro (h | h)
      · omega
      · exact e1 h.1

/-- the integer e of an equation (square) -/
def ee (j : Fin B.m2) : ℕ := B.Po (.inr j) + 5

/-- the columns near e -/
theorem near_e (O : B.Ok) (j : Fin B.m2) (a : B.L) (h1 : B.ee j ≤ B.pl a + 3) (h2 : B.pl a ≤ B.ee j + 17) :
    (a = .inr (.inl (.inr j, 0)) ∧ B.pl a + 2 = B.ee j) ∨ (a = .inr (.inl (.inr j, 1)) ∧ B.pl a = B.ee j + 2) ∨ (a = .inr (.inl (.inr j, 2)) ∧ B.pl a = B.ee j + 14) := by
  have H0 := O.H0
  have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
  have b := Po_bd (B := B) (.inr j)
  unfold ee at *
  rcases a with ⟨i, b1⟩ | ⟨e, k1⟩ | a
  · exfalso; rw [pl_home] at h1 h2; have := P_bd i; have := b1.2; omega
  · rw [pl_eq] at h1 h2 ⊢
    by_cases q : e = .inr j
    · subst q
      fin_cases k1
      · left; exact ⟨rfl, by simp [off]⟩
      · right; left; exact ⟨rfl, by simp [off]⟩
      · right; right; exact ⟨rfl, by simp [off]⟩
    · exfalso; have := off3 e k1; have := Po_far q; omega
  · exfalso; have := pl_win O a; omega

/-- the values of the square cap at the columns of its equation -/
theorem rim_v (O : B.Ok) (y : B.Y) (j : Fin B.m2) :
    (2 + B.v y (B.vs j)) * (2 + B.v y (B.vs j) - (14 + B.v y (B.vc j))) = kq (B.v y (B.vs j)) (B.v y (B.vc j)) * (25 - ((7 : ℤ) : ℝ) ^ 2) ∧
    (-2 + B.v y (B.vr j)) * (-2 + B.v y (B.vr j) - (14 + B.v y (B.vc j))) = kq (B.v y (B.vs j)) (B.v y (B.vc j)) * (25 - ((1 : ℤ) : ℝ) ^ 2) := by
  have h := O.sq y j
  unfold kq
  constructor
  · push_cast; ring
  · push_cast; linear_combination h

/-- the signs of a square cap, by the integer xi of the column -/
theorem sq_sg (O : B.Ok) (y : B.Y) (j : Fin B.m2) (τ : ℕ ⊕ B.L) (z : ℕ) :
    ((B.C y (.inr j)).F (cv (B.ξ y) τ) z < 0 ↔ PT4.Gf.QH (xi (cv (B.ξ y) τ) - 2 * B.ee j) ((z : ℤ) - B.ce (.inr j))) ∧
    ((B.C y (.inr j)).F (cv (B.ξ y) τ) z = 0 ↔ PT4.Gf.QR (xi (cv (B.ξ y) τ) - 2 * B.ee j) ((z : ℤ) - B.ce (.inr j))) := by
  obtain ⟨hu, hw⟩ := O.near y j
  obtain ⟨k1, k2⟩ := PT4.Gf.kq_bd hu hw
  have hr := rim_v O y j
  have FF : (B.C y (.inr j)).F (cv (B.ξ y) τ) z = (cv (B.ξ y) τ - B.ee j) * (cv (B.ξ y) τ - B.ee j - (14 + B.v y (B.vc j))) + kq (B.v y (B.vs j)) (B.v y (B.vc j)) * ((((z : ℤ) - B.ce (.inr j) : ℤ) : ℝ) ^ 2 - 25) := by
    show (sqc _ _ _ _).F _ _ = _
    rw [PT4.Gf.sqc_F]; unfold ee; push_cast; ring
  rw [FF]
  generalize (z : ℤ) - B.ce (.inr j) = ζ
  rcases τ with m | a
  · have := PT4.Gf.sq_int hu hw ((m : ℤ) - B.ee j) ζ
    have q := PT4.Arith.xi_int (m : ℤ)
    push_cast at q
    show ((((m : ℕ) : ℝ) - _) * _ + _ < 0 ↔ PT4.Gf.QH (xi ((m : ℕ) : ℝ) - _) _) ∧ ((((m : ℕ) : ℝ) - _) * _ + _ = 0 ↔ PT4.Gf.QR (xi ((m : ℕ) : ℝ) - _) _)
    rw [q, show 2 * (m : ℤ) - 2 * (B.ee j : ℤ) = 2 * ((m : ℤ) - B.ee j) by ring, ← this.1, ← this.2]
    push_cast
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have q := (names O).xi_eq y a
    show ((B.ξ y a - _) * (B.ξ y a - _ - _) + _ < 0 ↔ PT4.Gf.QH (xi (B.ξ y a) - _) _) ∧ ((B.ξ y a - _) * (B.ξ y a - _ - _) + _ = 0 ↔ PT4.Gf.QR (xi (B.ξ y a) - _) _)
    rw [q]
    have hf := cv_mono_le O y a
    have hf1 : (B.pl a : ℝ) < B.ξ y a := hf.1
    have hf2 : B.ξ y a < B.pl a + 1 := hf.2
    generalize hk : kq (B.v y (B.vs j)) (B.v y (B.vc j)) = k at *
    have k0 : 0 < k := by linarith
    have fin : ∀ {c b : ℤ} {g : ℝ}, 2 * (B.pl a : ℤ) + 1 - 2 * B.ee j = c → B.ξ y a - B.ee j = g → 0 < b → PT4.Gf.bt c = b → (PT4.Gf.QR c ζ ↔ ζ = b ∨ ζ = -b) → g * (g - (14 + B.v y (B.vc j))) = k * (25 - (b : ℝ) ^ 2) →
        ((B.ξ y a - B.ee j) * (B.ξ y a - B.ee j - (14 + B.v y (B.vc j))) + k * ((ζ : ℝ) ^ 2 - 25) < 0 ↔ PT4.Gf.QH (2 * (B.pl a : ℤ) + 1 - 2 * B.ee j) ζ) ∧
        ((B.ξ y a - B.ee j) * (B.ξ y a - B.ee j - (14 + B.v y (B.vc j))) + k * ((ζ : ℝ) ^ 2 - 25) = 0 ↔ PT4.Gf.QR (2 * (B.pl a : ℤ) + 1 - 2 * B.ee j) ζ) := by
      intro c b g h1 h2 b0 hb hR hg
      rw [h1, h2, hR]
      have := PT4.Gf.s_rim (z := ζ) k0 b0 hg
      rw [this.1, this.2]
      exact ⟨by unfold PT4.Gf.QH; rw [hb], Iff.rfl⟩
    by_cases h1 : B.pl a + 3 < B.ee j ∨ B.ee j + 17 < B.pl a
    · have g0 : 25 * k < (B.ξ y a - B.ee j) * (B.ξ y a - B.ee j - (14 + B.v y (B.vc j))) := by
        rw [abs_lt] at hw
        rcases h1 with h | h
        · have : (B.pl a : ℝ) + 4 ≤ B.ee j := by exact_mod_cast h
          nlinarith
        · have : (B.ee j : ℝ) + 18 ≤ B.pl a := by exact_mod_cast h
          nlinarith
      have := PT4.Gf.s_gap (g := (B.ξ y a - B.ee j) * (B.ξ y a - B.ee j - (14 + B.v y (B.vc j)))) (z := ζ) (b := 0) k0 le_rfl (by have g1 := g0; push_cast at g1 ⊢; linarith) (fun h => absurd h (lt_irrefl _))
      have hb : PT4.Gf.bt (2 * (B.pl a : ℤ) + 1 - 2 * B.ee j) = 0 := PT4.Gf.bt_out (by omega)
      rw [this.1, this.2]
      refine ⟨by unfold PT4.Gf.QH; rw [hb], iff_of_false id ?_⟩
      unfold PT4.Gf.QR; omega
    · rcases near_e O j a (by omega) (by omega) with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
      · have h' : (B.pl a : ℝ) + 2 = B.ee j := by exact_mod_cast h
        refine fin (c := -3) (b := 1) (g := -2 + B.v y (B.vr j)) (by omega) ?_ (by norm_num) (by decide) (by unfold PT4.Gf.QR; omega) hr.2
        have : B.ξ y a = B.pl a + B.v y (B.vr j) := by rw [e]; rfl
        rw [this]; linarith
      · have h' : (B.pl a : ℝ) = B.ee j + 2 := by exact_mod_cast h
        refine fin (c := 5) (b := 7) (g := 2 + B.v y (B.vs j)) (by omega) ?_ (by norm_num) (by decide) (by unfold PT4.Gf.QR; omega) hr.1
        have : B.ξ y a = B.pl a + B.v y (B.vs j) := by rw [e]; rfl
        rw [this]; linarith
      · have h' : (B.pl a : ℝ) = B.ee j + 14 := by exact_mod_cast h
        refine fin (c := 29) (b := 5) (g := 14 + B.v y (B.vc j)) (by omega) ?_ (by norm_num) (by decide) (by unfold PT4.Gf.QR; omega) (by push_cast; ring)
        have : B.ξ y a = B.pl a + B.v y (B.vc j) := by rw [e]; rfl
        rw [this]; linarith

theorem sgn_ext {a b : ℝ} (h1 : a < 0 ↔ b < 0) (h2 : a = 0 ↔ b = 0) : SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h, sign_neg (h1.1 h)]
  · rw [h, h2.1 h]
  · have : 0 < b := lt_of_le_of_ne (not_lt.1 fun k => lt_asymm h (h1.2 k)) fun k => h.ne' (h2.2 k.symm)
    rw [sign_pos h, sign_pos this]

theorem same (O : B.Ok) (y y' : B.Y) (κ : B.AC) (τ : ℕ ⊕ B.L) (z : ℕ) :
    ((B.C y κ).F (cv (B.ξ y) τ) z < 0 ↔ (B.C y' κ).F (cv (B.ξ y') τ) z < 0) ∧ ((B.C y κ).F (cv (B.ξ y) τ) z = 0 ↔ (B.C y' κ).F (cv (B.ξ y') τ) z = 0) := by
  rcases κ with q | j
  · have a := chord_sg O y q τ z; have b := chord_sg O y' q τ z
    have i := fun s t => (names O).ordt_iff y y' s t
    refine ⟨a.1.trans (Iff.trans ?_ b.1.symm), a.2.trans b.2.symm⟩
    rw [i, i, i, i]
  · have a := sq_sg O y j τ z; have b := sq_sg O y' j τ z
    rw [(names O).xi_same y y' τ] at a
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem ce_bd (κ : B.AC) : 10 ≤ B.ce κ ∧ B.ce κ + 30 ≤ B.M0 := by
  have := (B.rk κ).2; unfold ce M0 cb; omega

/-- where the caps are <= 0 -/
theorem box (O : B.Ok) (y : B.Y) (κ : B.AC) (τ : ℕ ⊕ B.L) (z : ℕ) (h : (B.C y κ).F (cv (B.ξ y) τ) z ≤ 0) :
    10 ≤ cv (B.ξ y) τ ∧ cv (B.ξ y) τ ≤ B.N1 - 3 ∧ (B.ce κ : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ B.ce κ + 8 := by
  rcases κ with q | j
  · have k := allowed O y q
    have b := o_bd O y q
    have a := chord_sg O y q τ z
    have k1 := k.a; have k2 := k.b; have k3 := k.c
    rcases h.lt_or_eq with h | h
    · rcases a.1.1 h with ⟨r, p1, p2⟩ | ⟨r, p1, p2⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
    · rcases a.2.1 h with ⟨r, rfl | rfl⟩ | ⟨r, rfl | rfl⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
      · exact ⟨by linarith, by linarith, by omega, by omega⟩
  · have a := sq_sg O y j τ z
    have c : -3 ≤ xi (cv (B.ξ y) τ) - 2 * B.ee j ∧ xi (cv (B.ξ y) τ) - 2 * B.ee j ≤ 32 ∧ (B.ce (.inr j) : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ B.ce (.inr j) + 8 := by
      rcases h.lt_or_eq with h | h
      · have := a.1.1 h
        have t := PT4.Gf.bt_all (xi (cv (B.ξ y) τ) - 2 * B.ee j)
        unfold PT4.Gf.QH at this; omega
      · have := a.2.1 h
        unfold PT4.Gf.QR at this; omega
    have b := Po_bd (B := B) (.inr j)
    have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
    have n : B.N1 = 2 * (B.k0 + B.H) + 10 + B.N := rfl
    have e : B.ee j = B.Po (.inr j) + 5 := rfl
    have l1 := (PT4.Cls.ge_iff_xi (cv (B.ξ y) τ) 10).2 (by omega)
    have l2 := (PT4.Arith.le_iff_xi (cv (B.ξ y) τ) ((B.N1 : ℤ) - 3)).2 (by omega)
    push_cast at l1 l2
    exact ⟨l1, l2, c.2.2.1, c.2.2.2⟩

/-- the names of the zeros of a square cap -/
theorem sq_zero (O : B.Ok) (y : B.Y) (j : Fin B.m2) (τ : ℕ ⊕ B.L) (z : ℕ) :
    (B.C y (.inr j)).F (cv (B.ξ y) τ) z = 0 ↔
      ((τ = .inl (B.ee j) ∨ τ = .inr (.inr (.inl (.inr j, 2)))) ∧ ((z : ℤ) = B.ce (.inr j) + 5 ∨ (z : ℤ) = B.ce (.inr j) - 5)) ∨
      (τ = .inr (.inr (.inl (.inr j, 1))) ∧ ((z : ℤ) = B.ce (.inr j) + 7 ∨ (z : ℤ) = B.ce (.inr j) - 7)) ∨
      (τ = .inr (.inr (.inl (.inr j, 0))) ∧ ((z : ℤ) = B.ce (.inr j) + 1 ∨ (z : ℤ) = B.ce (.inr j) - 1)) := by
  rw [(sq_sg O y j τ z).2]
  have x0 : xi (cv (B.ξ y) τ) - 2 * B.ee j = 0 ↔ τ = .inl (B.ee j) := by
    rcases τ with m | a
    · have q := PT4.Arith.xi_int (m : ℤ)
      push_cast at q
      show xi (m : ℝ) - _ = 0 ↔ _
      rw [q, Sum.inl.injEq]; omega
    · have q := (names O).xi_eq y a
      show xi (B.ξ y a) - _ = 0 ↔ _
      rw [q]; constructor
      · intro h; omega
      · intro h; cases h
  have xk : ∀ (k : Fin 3) (d : ℤ), (B.pl (.inr (.inl (.inr j, k))) : ℤ) = B.ee j + d → (xi (cv (B.ξ y) τ) - 2 * B.ee j = 2 * d + 1 ↔ τ = .inr (.inr (.inl (.inr j, k)))) := by
    intro k d hd
    rcases τ with m | a
    · have q := PT4.Arith.xi_int (m : ℤ)
      push_cast at q
      show xi (m : ℝ) - _ = _ ↔ _
      rw [q]; constructor
      · intro h; omega
      · intro h; cases h
    · have q := (names O).xi_eq y a
      show xi (B.ξ y a) - _ = _ ↔ _
      rw [q]; constructor
      · intro h
        have e : B.pl a = B.pl (.inr (.inl (.inr j, k))) := by omega
        rcases pl_inj O e with e | ⟨_, _, _, e⟩
        · rw [e]
        · cases e
      · intro h
        rw [Sum.inr.inj h]; omega
  have a0 := xk 0 (-2) (by show ((B.Po (.inr j) + 3 : ℕ) : ℤ) = ((B.Po (.inr j) + 5 : ℕ) : ℤ) + _; push_cast; ring)
  have a1 := xk 1 2 (by show ((B.Po (.inr j) + 7 : ℕ) : ℤ) = ((B.Po (.inr j) + 5 : ℕ) : ℤ) + _; push_cast; ring)
  have a2 := xk 2 14 (by show ((B.Po (.inr j) + 19 : ℕ) : ℤ) = ((B.Po (.inr j) + 5 : ℕ) : ℤ) + _; push_cast; ring)
  rw [← x0, ← a0, ← a1, ← a2]
  unfold PT4.Gf.QR
  omega

/-- SOURCE:  "The signs of
the caps of the arithmetic at all cells do not depend on y.  These caps are <= 0 only at columns in [10, N_1 - 3] and only in the rows c-8, .., c+8 around
their centre rows.  A chord cap is 0 exactly at (xi_1,c), (xi_2,c), (xi_3,c+-1), (xi_4,c+-1).  A square cap is 0 exactly at (e,c+-5), (e+14+chi,c+-5)
(e+2+varsigma,c+-7), (e-2+varrho,c+-1)."
HAND PROOF.  Chord caps: the first summand is 0 at xi_1, xi_2, it is -1 at xi_3, xi_4 and more than -4 everywhere.  So the cap is negative exactly for
xi_1 < x < xi_2 in the row c and for xi_3 < x < xi_4 in the rows c +- 1, and 0 exactly at the ends.  The order of the columns does not depend on y.  Square
caps: with i = x - e and k = (2+varsigma)(12+chi-varsigma)/24 the value is i(i-14-chi) + k((z-c)^2-25).  At i = 0, 14+chi the first summand is 0, at
i = 2+varsigma it is -24k, and by the equation (square) it is 24k at i = -2+varrho.  So there the zeros are z-c = +-5, +-7, +-1.  At an integer i /= 0 the
bounds (near) give 1.2391 < k < 1.2439 and put the first summand strictly between two consecutive values k(25-b^2); `bt`, `sq_int`).  The other columns have places <= e-10 or >= e+22; there the cap is positive.  Position: the least column is
P_1 - 5 = 10; pi + Delta and P°_j + 32 and e + 16 are at most N_1 - 3.
FIDELITY.  `Base` is the input of the base host, `Base.Ok` the assumptions.  The equations of Sigma are given as m1 sum equations and m2 equations (square)
with one numbering 1, .., m1 + m2 (`num`); the numbering of the centre rows (`rk`) is any bijection, since the paper fixes none.  The paper takes for v(y) the
solution of Sigma at the point y of the basic set S; here Y is any set and v any values in (0,1) that satisfy the equations and (near), so this is more
general (S, regularity and the uniqueness of the solution are not used).  theta_a is the value of the name `jI a` of Sigma (st:basic gives such a name), so each
column k_0 + m_a + theta_a is a copy with two copy caps, as in the paper; the number of caps is 3 nb + 7 (m1 + m2) + 2 |I|.  Rows are all integers >= 0, columns all names (`ℕ ⊕ L`: integers and the further
columns `ξ`), a superset of the cells.  `C` is the list of the caps with the printed values (`chord_F`, `sqc_F` in the library), `o` the printed quadruples,
`allowed` proves that the chord caps are allowed, `names` that the order of the columns does not depend on y, `places` the printed facts on the places. -/
theorem st_arsign (O : B.Ok) :
    (∀ y y' κ τ (z : ℕ), SignType.sign (capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z)) = SignType.sign (capF (B.C y' κ) (pt (cv (B.ξ y') τ), pt z))) ∧
    (∀ y κ τ (z : ℕ), capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z) ≤ 0 → 10 ≤ cv (B.ξ y) τ ∧ cv (B.ξ y) τ ≤ B.N1 - 3 ∧ (B.ce κ : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ B.ce κ + 8) ∧
    (∀ y (q : B.Q) τ (z : ℕ), capF (B.C y (.inl q)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = B.o q 0 ∨ τ = B.o q 1) ∧ (z : ℤ) = B.ce (.inl q)) ∨ ((τ = B.o q 2 ∨ τ = B.o q 3) ∧ ((z : ℤ) = B.ce (.inl q) + 1 ∨ (z : ℤ) = B.ce (.inl q) - 1))) ∧
    ∀ y (j : Fin B.m2) τ (z : ℕ), capF (B.C y (.inr j)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = .inl (B.ee j) ∨ τ = .inr (.inr (.inl (.inr j, 2)))) ∧ ((z : ℤ) = B.ce (.inr j) + 5 ∨ (z : ℤ) = B.ce (.inr j) - 5)) ∨
      (τ = .inr (.inr (.inl (.inr j, 1))) ∧ ((z : ℤ) = B.ce (.inr j) + 7 ∨ (z : ℤ) = B.ce (.inr j) - 7)) ∨
      (τ = .inr (.inr (.inl (.inr j, 0))) ∧ ((z : ℤ) = B.ce (.inr j) + 1 ∨ (z : ℤ) = B.ce (.inr j) - 1)) := by
  simp only [capF_cel]
  refine ⟨fun y y' κ τ z => sgn_ext (same O y y' κ τ z).1 (same O y y' κ τ z).2, fun y κ τ z => box O y κ τ z, fun y q τ z => ?_, fun y j τ z => sq_zero O y j τ z⟩
  rw [(chord_sg O y q τ z).2]
  exact or_congr and_comm and_comm

/-! ## 4. The system of all caps -/
/-- the number of the columns that are not integers -/
def cL (B : Base) : ℕ := Fintype.card B.L

theorem cardL (O : B.Ok) (y : B.Y) : (XF (B.ξ y)).card = B.cL := (names O).card y

theorem in_cols (y : B.Y) (τ : ℕ ⊕ B.L) (h : cv (B.ξ y) τ ≤ B.N1) : cv (B.ξ y) τ ∈ Cols B.N1 (XF (B.ξ y)) := by
  rcases τ with m | a
  · have h' : (m : ℝ) ≤ B.N1 := h
    exact Or.inr ⟨m, by exact_mod_cast h', rfl⟩
  · exact Or.inl (PT4.Per.mem_XF.2 ⟨a, rfl⟩)

theorem cols_in {y : B.Y} {x : ℝ} (h : x ∈ Cols B.N1 (XF (B.ξ y))) : ∃ τ, x = cv (B.ξ y) τ := by
  rcases h with h | ⟨m, -, rfl⟩
  · obtain ⟨a, rfl⟩ := PT4.Per.mem_XF.1 h; exact ⟨.inr a, rfl⟩
  · exact ⟨.inl m, rfl⟩

theorem M1_eq : B.M1 = B.M0 + 2 * B.H + 2 := by unfold M1 b0; ring

theorem near_ce {κ κ' : B.AC} {z z' : ℤ} (h : (B.ce κ : ℤ) - 8 ≤ z ∧ z ≤ B.ce κ + 8) (h' : (B.ce κ' : ℤ) - 8 ≤ z' ∧ z' ≤ B.ce κ' + 8) (a : z ≤ z' + 1) (b : z' ≤ z + 1) : κ = κ' := by
  apply B.rk.injective; apply Fin.ext; unfold ce at h h'; push_cast at h h'; omega

theorem sys0 (O : B.Ok) (y : B.Y) : Sys0 B.N1 B.M1 (XF (B.ξ y)) (B.C y) := by
  have big : (0 : ℝ) ≤ B.N1 := Nat.cast_nonneg _
  refine ⟨(names O).good y, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (q | j)
    · have k := allowed O y q
      exact ⟨div_pos one_pos k.D, one_pos, div_pos (div_pos (pow_pos (by linarith [k.a, k.b, k.c]) 2) (by norm_num)) k.D⟩
    · obtain ⟨hu, hw⟩ := O.near y j
      obtain ⟨k1, k2⟩ := PT4.Gf.kq_bd hu hw
      refine ⟨one_pos, by show 0 < kq _ _; linarith, ?_⟩
      show 0 < (14 + B.v y (B.vc j)) ^ 2 / 4 + 25 * kq _ _
      nlinarith [sq_nonneg (14 + B.v y (B.vc j))]
  · rintro (q | j) x z hxz
    · have k := allowed O y q
      show 0 < (chord _ _ _ _).F x z
      rcases hxz with h | h
      · exact PT4.Cls.ch_right k (by linarith [(o_bd O y q).2])
      · refine PT4.Cls.ch_far k ?_
        have l := (ce_bd (B := B) (.inl q)).2
        have : (B.ce (.inl q) : ℝ) + 2 ≤ B.M1 := by exact_mod_cast (by rw [M1_eq]; omega : B.ce (.inl q) + 2 ≤ B.M1)
        nlinarith
    · obtain ⟨hu, hw⟩ := O.near y j
      obtain ⟨k1, k2⟩ := PT4.Gf.kq_bd hu hw
      rw [abs_lt] at hw
      show 0 < (sqc _ _ _ _).F x z
      rw [PT4.Gf.sqc_F]
      generalize kq _ _ = k at *
      rcases hxz with h | h
      · have : ((B.Po (.inr j) + 5 : ℕ) : ℝ) + 20 ≤ B.N1 := by
          have := Po_bd (B := B) (.inr j)
          have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
          have n : B.N1 = 2 * (B.k0 + B.H) + 10 + B.N := rfl
          exact_mod_cast (by omega : B.Po (.inr j) + 5 + 20 ≤ B.N1)
        generalize ((B.Po (.inr j) + 5 : ℕ) : ℝ) = E at *
        have a : 25 * k < (x - E) * (x - E - (14 + B.v y (B.vc j))) := by nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ k) (sq_nonneg (z - B.ce (.inr j)))]
      · have l := (ce_bd (B := B) (.inr j)).2
        have : (B.ce (.inr j) : ℝ) + 10 ≤ B.M1 := by exact_mod_cast (by rw [M1_eq]; omega : B.ce (.inr j) + 10 ≤ B.M1)
        have a : 100 ≤ (z - B.ce (.inr j)) ^ 2 := by nlinarith
        have b : k * 100 ≤ k * (z - B.ce (.inr j)) ^ 2 := mul_le_mul_of_nonneg_left a (by linarith)
        nlinarith [sq_nonneg (2 * (x - ((B.Po (.inr j) + 5 : ℕ) : ℝ)) - (14 + B.v y (B.vc j)))]
  · intro κ
    have l := (ce_bd κ).2
    have zz : B.ce κ ≤ B.M1 := by rw [M1_eq]; omega
    rcases κ with q | j
    · have k := allowed O y q
      have b := o_bd O y q
      exact ⟨_, in_cols y (B.o q 2) (by linarith [k.b, k.c]), B.ce (.inl q), zz, (PT4.Cls.ch0 k).1.2 ⟨k.a, by linarith [k.b, k.c]⟩⟩
    · have e : (B.ee j : ℝ) ≤ B.N1 := by
        have := Po_bd (B := B) (.inr j)
        have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
        have n : B.N1 = 2 * (B.k0 + B.H) + 10 + B.N := rfl
        exact_mod_cast (by unfold ee; omega : B.ee j ≤ B.N1)
      refine ⟨_, in_cols y (.inl (B.ee j)) e, B.ce (.inr j), zz, ?_⟩
      refine (sq_sg O y j (.inl (B.ee j)) (B.ce (.inr j))).1.2 ?_
      have q := PT4.Arith.xi_int (B.ee j : ℤ)
      push_cast at q
      show PT4.Gf.QH (xi ((B.ee j : ℕ) : ℝ) - _) _
      rw [q, sub_self, sub_self]; unfold PT4.Gf.QH; decide
  · intro κ κ' ne x hx z _ hh
    by_contra q
    obtain ⟨τ, rfl⟩ := cols_in hx
    exact ne (near_ce (box O y κ τ z hh.le).2.2 (box O y κ' τ z (not_lt.1 q)).2.2 (by omega) (by omega))
  · intro κ e he
    have l := ce_bd κ
    have row : ∀ d : ℤ, -8 ≤ d → d ≤ 8 → ∃ z : ℕ, z ≤ B.M1 ∧ (z : ℤ) = B.ce κ + d ∧ (z : ℝ) = (B.ce κ : ℝ) + d := by
      intro d h1 h2
      have t : ((B.ce κ + d).toNat : ℤ) = B.ce κ + d := by omega
      have t' : (((B.ce κ + d).toNat : ℤ) : ℝ) = ((B.ce κ + d : ℤ) : ℝ) := by rw [t]
      push_cast at t'
      exact ⟨(B.ce κ + d).toNat, by rw [M1_eq]; omega, t, t'⟩
    rcases κ with q | j
    · have k := allowed O y q
      have b := o_bd O y q
      have P : ∀ s d, -8 ≤ d → d ≤ 8 → ((d = 0 ∧ (s = 0 ∨ s = 1)) ∨ ((d = 1 ∨ d = -1) ∧ s = 2)) →
          e 0 + e 1 * cv (B.ξ y) (B.o q s) + e 2 * cv (B.ξ y) (B.o q s) ^ 2 + e 3 * ((B.ce (.inl q) : ℝ) + (d : ℤ)) + e 4 * ((B.ce (.inl q) : ℝ) + (d : ℤ)) ^ 2 = 0 := by
        intro s d h1 h2 hs
        obtain ⟨z, z1, z2, z3⟩ := row d h1 h2
        have := he _ (in_cols y (B.o q s) (by
          have := k.a; have := k.b; have := k.c
          rcases hs with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> linarith)) z z1 ((chord_sg O y q _ z).2.2 (by
          rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
          · exact Or.inl ⟨by omega, Or.inl rfl⟩
          · exact Or.inl ⟨by omega, Or.inr rfl⟩
          · exact Or.inr ⟨by omega, Or.inl rfl⟩
          · exact Or.inr ⟨by omega, Or.inl rfl⟩))
        rwa [z3] at this
      have p0 := P 0 0 (by norm_num) (by norm_num) (by simp)
      have p1 := P 1 0 (by norm_num) (by norm_num) (by simp)
      have p2 := P 2 1 (by norm_num) (by norm_num) (by simp)
      have p3 := P 2 (-1) (by norm_num) (by norm_num) (by simp)
      push_cast at p0 p1 p2 p3
      rw [add_zero] at p0 p1
      rw [← sub_eq_add_neg] at p3
      exact PT4.Cls.ch_I3 k e p0 p1 p2 p3
    · have e0 : B.ee j + 20 ≤ B.N1 := by
        have := Po_bd (B := B) (.inr j)
        have k : B.k0 = 12 * (B.nb + 2 * (B.m1 + B.m2) + 2 * B.H) + 3 := rfl
        have n : B.N1 = 2 * (B.k0 + B.H) + 10 + B.N := rfl
        unfold ee; omega
      have e0' : (B.ee j : ℝ) + 20 ≤ B.N1 := by exact_mod_cast e0
      have x1 : cv (B.ξ y) (.inr (.inr (.inl (.inr j, 1)))) = B.ee j + 2 + B.v y (B.vs j) := by
        show ((B.Po (.inr j) + 7 : ℕ) : ℝ) + B.v y (B.vs j) = _
        unfold ee; push_cast; ring
      have x2 : cv (B.ξ y) (.inr (.inr (.inl (.inr j, 2)))) = B.ee j + 14 + B.v y (B.vc j) := by
        show ((B.Po (.inr j) + 19 : ℕ) : ℝ) + B.v y (B.vc j) = _
        unfold ee; push_cast; ring
      have b1 := O.v01 y (B.vs j); have b2 := O.v01 y (B.vc j)
      have P : ∀ τ d, -8 ≤ d → d ≤ 8 → cv (B.ξ y) τ ≤ B.N1 →
          (((τ = .inl (B.ee j) ∨ τ = .inr (.inr (.inl (.inr j, 2)))) ∧ (d = 5 ∨ d = -5)) ∨ (τ = .inr (.inr (.inl (.inr j, 1))) ∧ (d = 7 ∨ d = -7))) →
          e 0 + e 1 * cv (B.ξ y) τ + e 2 * cv (B.ξ y) τ ^ 2 + e 3 * ((B.ce (.inr j) : ℝ) + (d : ℤ)) + e 4 * ((B.ce (.inr j) : ℝ) + (d : ℤ)) ^ 2 = 0 := by
        intro τ d h1 h2 h3 hs
        obtain ⟨z, z1, z2, z3⟩ := row d h1 h2
        have := he _ (in_cols y τ h3) z z1 ((sq_zero O y j τ z).2 (by
          rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr (Or.inl ⟨h, by omega⟩)))
        rwa [z3] at this
      have a1 := P (.inl (B.ee j)) 5 (by norm_num) (by norm_num) (by show (B.ee j : ℝ) ≤ _; linarith) (by simp)
      have a2 := P (.inl (B.ee j)) (-5) (by norm_num) (by norm_num) (by show (B.ee j : ℝ) ≤ _; linarith) (by simp)
      have a3 := P (.inr (.inr (.inl (.inr j, 2)))) 5 (by norm_num) (by norm_num) (by rw [x2]; linarith) (by simp)
      have a4 := P (.inr (.inr (.inl (.inr j, 1)))) 7 (by norm_num) (by norm_num) (by rw [x1]; linarith) (by simp)
      rw [x2] at a3; rw [x1] at a4
      rw [show cv (B.ξ y) (.inl (B.ee j)) = (B.ee j : ℝ) from rfl] at a1 a2
      have h1 := (rim_v O y j).1
      have hq0 : 14 + B.v y (B.vc j) ≠ 0 := by linarith
      show ∃ k : ℝ, ∀ x z : ℝ, _ = k * (sqc _ _ _ _).F x z
      simp only [PT4.Gf.sqc_F, show ((B.Po (.inr j) + 5 : ℕ) : ℝ) = B.ee j from rfl]
      generalize kq _ _ = k at *
      generalize (B.ee j : ℝ) = E at *
      generalize (B.ce (.inr j) : ℝ) = T at *
      generalize B.v y (B.vs j) = u at *
      generalize B.v y (B.vc j) = w at *
      push_cast at a1 a2 a3 a4 h1
      have b3 : e 3 = -(2 * T) * e 4 := by linear_combination (a1 - a2) / 10
      have b1 : e 1 = -(e 2) * (2 * E + (14 + w)) := by
        have : (14 + w) * (e 1 + e 2 * (2 * E + (14 + w))) = 0 := by linear_combination a3 - a1
        linear_combination (mul_eq_zero.1 this).resolve_left hq0
      have b4 : e 4 = k * e 2 := by
        rw [b1, b3] at a1 a4
        linear_combination (a4 - a1) / 24 - e 2 / 24 * h1
      refine ⟨e 2, fun x z => ?_⟩
      rw [b4] at b3 a1 ⊢
      rw [b1, b3] at a1 ⊢
      linear_combination a1

theorem fur (O : B.Ok) (y : B.Y) : Fur B.N1 B.M1 (XF (B.ξ y)) (B.C y) where
  sys := sys0 O y
  bx := by
    intro κ t r ht h
    obtain ⟨τ, -, e⟩ := (names O).col_name y (by rw [← (names O).nn_eq y]; exact ht)
    rw [e] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := box O y κ τ r h.le
    have a1 := (PT4.Cls.ge_iff_xi (cv (B.ξ y) τ) 10).1 (by push_cast; exact h1)
    have a2 := (PT4.Arith.le_iff_xi (cv (B.ξ y) τ) ((B.N1 : ℤ) - 3)).1 (by push_cast; exact h2)
    have l := ce_bd κ
    have := M1_eq (B := B)
    omega
  sep := by
    intro κ κ' t t' r r' ht ht' h h' a b
    obtain ⟨τ, -, e⟩ := (names O).col_name y (by rw [← (names O).nn_eq y]; exact ht)
    obtain ⟨τ', -, e'⟩ := (names O).col_name y (by rw [← (names O).nn_eq y]; exact ht')
    rw [e] at h; rw [e'] at h'
    exact near_ce (box O y κ τ r h.le).2.2 (box O y κ' τ' r' h'.le).2.2 (by omega) (by omega)

variable (B)

/-- the names of all caps of 𝓒: the caps of the arithmetic and the frame caps -/
abbrev Cp : Type := B.AC ⊕ {d : Ix0 // d.Ok B.N1 B.M1 B.cL}

/-- the number of the columns; the number of the rows is `mm B.M1` = M + 1, M = M_1 + 100 -/
abbrev nC : ℕ := nc B.N1 B.cL

/-- the columns x_0 < .. < x_l of y: the integers 0, .., l_0 = N_1 + 100 and the numbers `ξ y`, in their order -/
noncomputable abbrev xc (y : B.Y) : Fin B.nC → ℝ := xs B.N1 (XF (B.ξ y)) B.cL

/-- the rows 0, .., M -/
abbrev zc : Fin (mm B.M1) → ℝ := zs B.M1

/-- THE SET 𝓒(y) OF THE CAPS -/
noncomputable def cap (y : B.Y) : B.Cp → E4 →ᵃ[ℝ] ℝ
  | .inl κ => capF (B.C y κ)
  | .inr d => frameF B.N1 B.M1 (XF (B.ξ y)) B.cL d

/-- the window -/
def Win (y : B.Y) (σ : Cell B.nC (mm B.M1)) : Prop := |B.xc y σ.1 - B.k0| ≤ B.H ∧ |B.zc σ.2 - B.b0| ≤ B.H

/-- THE OUTER CELLS 𝓞: the cells outside of the window at which no cap of 𝓒 is negative -/
def Out (y : B.Y) : Set (Cell B.nC (mm B.M1)) := {σ | ¬ B.Win y σ ∧ ∀ κ, 0 ≤ B.cap y κ (cel (B.xc y) B.zc σ)}

variable {B}

theorem cap_EE (y : B.Y) : B.cap y = fun κ => capF (EE B.N1 B.M1 B.cL (XF (B.ξ y)) (B.C y) κ) := by
  funext κ; rcases κ with κ | d <;> rfl

theorem finL : Finite {d : Ix0 // d.Ok B.N1 B.M1 B.cL} := by
  let f : (Fin (mm B.M1 + B.N1 + B.cL + 200) × Fin 3 × Fin 9) → Ix0 := fun p => match p.2.2 with
    | 0 => .rdom p.1 p.2.1 | 1 => .rD p.1 | 2 => .rX p.1 | 3 => .cdom p.1 p.2.1 | 4 => .cD p.1 | 5 => .cX p.1 | 6 => .L1 | 7 => .L2 | 8 => .L3
  refine (Set.finite_coe_iff (s := {d : Ix0 | d.Ok B.N1 B.M1 B.cL})).2 (Set.Finite.subset (Set.finite_range f) ?_)
  intro d hd
  have hd : d.Ok B.N1 B.M1 B.cL := hd
  have z : 0 < mm B.M1 + B.N1 + B.cL + 200 := by omega
  cases d with
  | rdom j s => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, s, 0), rfl⟩
  | rD j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 1), rfl⟩
  | rX j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 2), rfl⟩
  | cdom j s => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, s, 3), rfl⟩
  | cD j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 4), rfl⟩
  | cX j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 5), rfl⟩
  | L1 => exact ⟨(⟨0, z⟩, 0, 6), rfl⟩
  | L2 => exact ⟨(⟨0, z⟩, 0, 7), rfl⟩
  | L3 => exact ⟨(⟨0, z⟩, 0, 8), rfl⟩

instance : Finite B.Cp := by have := finL (B := B); unfold Cp; infer_instance

theorem xc_mono (O : B.Ok) (y : B.Y) : StrictMono (B.xc y) := xs_mono (names O |>.good y) (cardL O y)

theorem zc_mono : StrictMono B.zc := zs_mono _

theorem lt_nn (O : B.Ok) (y : B.Y) (t : Fin B.nC) : t.1 < nn B.N1 (XF (B.ξ y)) := by have := t.2; simp only [nn, cardL O y]; exact this

/-- the column number t has the same name for all y -/
theorem col_nm (O : B.Ok) (y : B.Y) (t : Fin B.nC) : ∃! τ, In B.N1 τ ∧ ∀ y', B.xc y' t = cv (B.ξ y') τ := by
  obtain ⟨τ, i, e⟩ := (names O).col_name y t.2
  refine ⟨τ, ⟨i, fun y' => ?_⟩, fun τ' h => ?_⟩
  · obtain ⟨τ', -, e1, e2⟩ := (names O).col_tau y y' t.2
    have : τ' = τ := (names O).cv_inj y (by rw [← e1, e])
    rw [← this]; exact e2
  · exact (names O).cv_inj y (by rw [← h.2 y]; exact e)

theorem xi_eq (O : B.Ok) (y y' : B.Y) (t : Fin B.nC) : xi (B.xc y t) = xi (B.xc y' t) := by
  obtain ⟨τ, ⟨-, h⟩, -⟩ := col_nm O y t
  rw [h, h]; exact (names O).xi_same y y' τ

/-- the signs of all caps do not depend on y -/
theorem sgn_eq (O : B.Ok) (y y' : B.Y) : sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') := by
  funext κ ⟨t, r⟩
  show SignType.sign (B.cap y κ (pt (B.xc y t), pt (r.1 : ℝ))) = SignType.sign (B.cap y' κ (pt (B.xc y' t), pt (r.1 : ℝ)))
  rcases κ with κ | d
  · obtain ⟨τ, ⟨-, h⟩, -⟩ := col_nm O y t
    show SignType.sign (capF _ _) = SignType.sign (capF _ _)
    rw [h, h, capF_cel, capF_cel]
    exact sgn_ext (same O y y' κ τ r).1 (same O y y' κ τ r).2
  · show SignType.sign (capF _ _) = SignType.sign (capF _ _)
    rw [capF_cel, capF_cel]
    exact frame_same (frame O y) (frame O y') (cardL O y) (cardL O y') d t.2 (xi_eq O y y' t) r

theorem win_eq (O : B.Ok) (y y' : B.Y) (σ : Cell B.nC (mm B.M1)) : B.Win y σ ↔ B.Win y' σ := by
  have e := xi_eq O y y' σ.1
  have k : ∀ x : ℝ, |x - B.k0| ≤ B.H ↔ 2 * ((B.k0 : ℤ) - B.H) ≤ xi x ∧ xi x ≤ 2 * ((B.k0 : ℤ) + B.H) := by
    intro x
    rw [abs_le, ← PT4.Cls.ge_iff_xi, ← PT4.Arith.le_iff_xi]; push_cast
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  unfold Win; rw [k, k, e]

theorem out_eq (O : B.Ok) (y y' : B.Y) : B.Out y = B.Out y' := by
  have s := sgn_eq O y y'
  ext σ
  have h : ∀ κ, 0 ≤ B.cap y κ (cel (B.xc y) B.zc σ) ↔ 0 ≤ B.cap y' κ (cel (B.xc y') B.zc σ) := fun κ => by
    have := congrFun (congrFun s κ) σ
    rw [← not_lt, ← not_lt, ← sgn_neg (φ := B.cap y), ← sgn_neg (φ := B.cap y'), this]
  show (¬ _ ∧ ∀ κ, _) ↔ (¬ _ ∧ ∀ κ, _)
  rw [win_eq O y y']; simp only [h]

theorem S_all (O : B.Ok) (y : B.Y) : S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧
    ∀ κ (σ : Cell B.nC (mm B.M1)), B.cap y κ (cel (B.xc y) B.zc σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < B.nC ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm B.M1 := by
  rw [cap_EE]; exact gen_S (frame O y) (fur O y) (cardL O y)

/-- all caps are positive at the cells of the window -/
theorem win_pos (O : B.Ok) (y : B.Y) (κ : B.Cp) (σ : Cell B.nC (mm B.M1)) (h : B.Win y σ) : 0 < B.cap y κ (cel (B.xc y) B.zc σ) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  have z1 : (B.M0 : ℝ) ≤ (σ.2.1 : ℝ) := by
    have : (B.b0 : ℝ) = B.M0 + B.H := by unfold b0; push_cast; ring
    have : B.zc σ.2 = (σ.2.1 : ℝ) := rfl
    linarith
  have z2 : (σ.2.1 : ℝ) + 2 ≤ B.M1 := by
    have : (B.M1 : ℝ) = B.b0 + B.H + 2 := by unfold M1; push_cast; ring
    have : B.zc σ.2 = (σ.2.1 : ℝ) := rfl
    linarith
  have z1 : B.M0 ≤ σ.2.1 := by exact_mod_cast z1
  have z2 : σ.2.1 + 2 ≤ B.M1 := by exact_mod_cast z2
  rcases κ with κ | d
  · show 0 < capF (B.C y κ) (pt (B.xc y σ.1), pt (σ.2.1 : ℝ))
    rw [capF_cel]
    obtain ⟨τ, ⟨-, e⟩, -⟩ := col_nm O y σ.1
    rw [e]
    by_contra k
    have := (box O y κ τ σ.2.1 (not_lt.1 k)).2.2
    have := ce_bd κ
    omega
  · show 0 < capF _ (pt (col B.N1 (XF (B.ξ y)) σ.1), pt (σ.2.1 : ℝ))
    rw [capF_cel]
    refine frame_in (frame O y) (cardL O y) d σ.1.2 ?_ (by omega)
    have : (B.N1 : ℝ) = 2 * (B.k0 + B.H) + 10 + B.N := by unfold N1; push_cast; ring
    have : col B.N1 (XF (B.ξ y)) σ.1 = B.xc y σ.1 := rfl
    have : (0 : ℝ) ≤ B.k0 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B.H := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
    linarith

/-- the zeros of the caps are in 𝓞 -/
theorem rim_out (O : B.Ok) (y : B.Y) (κ : B.Cp) (σ : Cell B.nC (mm B.M1)) (h : B.cap y κ (cel (B.xc y) B.zc σ) = 0) : σ ∈ B.Out y := by
  refine ⟨fun w => (win_pos O y κ σ w).ne' h, fun κ' => ?_⟩
  by_contra k
  by_cases e : κ' = κ
  · rw [e, h] at k; exact k le_rfl
  · exact ((S_all O y).1 κ' κ e σ (not_le.1 k)).ne' h

theorem k0_ge (B : Base) : 24 * B.H + 3 ≤ B.k0 := by unfold k0; omega

/-- a cell with column >= N1 or row >= M1 at which no frame cap is <= 0 is in 𝓞 -/
theorem free_out (O : B.Ok) (y : B.Y) (σ : Cell B.nC (mm B.M1)) (h : B.N1 + B.cL ≤ σ.1.1 ∨ B.M1 ≤ σ.2.1)
    (k : ∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL σ.1.1 (xi (B.xc y σ.1)) σ.2.1 d) : σ ∈ B.Out y := by
  have hc := cardL O y
  have cc : B.N1 + B.cL ≤ σ.1.1 → (B.N1 : ℝ) ≤ B.xc y σ.1 := fun h => by
    have q := PT4.Arith.col_cases ((names O).good y) (lt_nn O y σ.1)
    rw [hc] at q
    rcases q with q | q
    · omega
    · show _ ≤ col _ _ _
      rw [q.2.2]
      have : ((B.N1 + B.cL : ℕ) : ℝ) ≤ σ.1.1 := by exact_mod_cast h
      push_cast at this; linarith
  refine ⟨fun w => ?_, fun κ => ?_⟩
  · obtain ⟨w1, w2⟩ := w
    rw [abs_le] at w1 w2
    rcases h with h | h
    · have := cc h
      have : (B.N1 : ℝ) = 2 * (B.k0 + B.H) + 10 + B.N := by unfold N1; push_cast; ring
      have : (0 : ℝ) ≤ B.k0 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ B.H := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
      linarith
    · have : (B.M1 : ℝ) ≤ (σ.2.1 : ℝ) := by exact_mod_cast h
      have : (B.M1 : ℝ) = B.b0 + B.H + 2 := by unfold M1; push_cast; ring
      have : B.zc σ.2 = (σ.2.1 : ℝ) := rfl
      linarith
  · rcases κ with κ | d
    · show 0 ≤ capF (B.C y κ) (pt (B.xc y σ.1), pt (σ.2.1 : ℝ))
      rw [capF_cel]
      refine ((sys0 O y).I1 κ _ _ ?_).le
      rcases h with h | h
      · exact Or.inl (cc h)
      · right; exact_mod_cast h
    · show 0 ≤ capF _ (pt (col B.N1 (XF (B.ξ y)) σ.1), pt (σ.2.1 : ℝ))
      rw [capF_cel]
      exact (frame_pos (frame O y) hc d σ.1.2 (k d.1)).le

/-- the cells of the first and last row and column are in 𝓞 -/
theorem border_out (O : B.Ok) (y : B.Y) (σ : Cell B.nC (mm B.M1)) (h : σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1) : σ ∈ B.Out y := by
  refine ⟨fun w => ?_, fun κ => not_lt.1 fun k => by have := (S_all O y).2.2 κ σ k; omega⟩
  obtain ⟨w1, w2⟩ := w
  rw [abs_le] at w1 w2
  have H0 : (1 : ℝ) ≤ B.H := by exact_mod_cast O.H0
  have k0' : 24 * (B.H : ℝ) + 3 ≤ B.k0 := by exact_mod_cast k0_ge B
  rcases h with h | h | h | h
  · have : B.xc y σ.1 = 0 := by show col _ _ _ = _; rw [h]; exact col_first ((names O).good y)
    linarith
  · have q := PT4.Arith.col_cases ((names O).good y) (lt_nn O y σ.1)
    rw [cardL O y] at q
    have e : σ.1.1 = B.N1 + B.cL + 100 := by have : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                                             omega
    rcases q with q | q
    · omega
    · have : B.xc y σ.1 = (σ.1.1 : ℝ) - B.cL := q.2.2
      rw [e] at this; push_cast at this
      have : (B.N1 : ℝ) = 2 * (B.k0 + B.H) + 10 + B.N := by unfold N1; push_cast; ring
      have : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
      linarith
  · have a : B.zc σ.2 = 0 := by show (σ.2.1 : ℝ) = 0; rw [h]; norm_num
    have : (B.b0 : ℝ) = B.M0 + B.H := by unfold b0; push_cast; ring
    have : (20 : ℝ) ≤ B.M0 := by exact_mod_cast (by unfold M0; omega : 20 ≤ B.M0)
    linarith
  · have a : B.zc σ.2 = B.M1 + 100 := by show (σ.2.1 : ℝ) = _; have : σ.2.1 = B.M1 + 100 := by simp only [mm] at h; omega
                                         rw [this]; push_cast; ring
    have : (B.M1 : ℝ) = B.b0 + B.H + 2 := by unfold M1; push_cast; ring
    linarith

section free

variable {N1 M1 k : ℕ}

theorem fr_row {z : ℕ} (hz : M1 ≤ z ∧ z ≤ M1 + 34) (c : Ix0) : ¬ Non N1 M1 k ((N1 + 35 + k : ℕ) : ℤ) (2 * (N1 + 35 : ℤ)) z c := by
  intro h
  have p := PT4.Arith.non_pl (Or.inr ⟨by push_cast; omega, by push_cast; ring⟩) h
  cases c <;> simp only [Pl] at p <;> push_cast at p
  case rdom j s => have := PT4.Arith.PR_spec N1 M1 j; omega
  case rD j => have := PT4.Arith.PR_spec N1 M1 j; omega
  case rX j => have := PT4.Arith.PR_spec N1 M1 j; omega
  case cdom j s => have := PT4.Arith.PC_spec (N1 + k) M1 j; omega
  case cD j => have := PT4.Arith.PC_spec N1 M1 j; omega
  case cX j => have := PT4.Arith.PC_spec N1 M1 j; omega
  all_goals omega

theorem fr_col {t : ℕ} {y : ℤ} (hc : Cl N1 k t y) {z : ℕ}
    (hz : (z = M1 + 97 ∧ (t < N1 + k ∨ (N1 + k + 34 < t ∧ t < N1 + k + 60) ∨ N1 + k + 94 < t)) ∨ (z = M1 + 59 ∧ N1 + k ≤ t ∧ t ≤ N1 + k + 34) ∨ (z = M1 + 45 ∧ N1 + k + 60 ≤ t ∧ t ≤ N1 + k + 94))
    (c : Ix0) : ¬ Non N1 M1 k t y z c := by
  intro h
  have p := PT4.Arith.non_pl hc h
  unfold Cl at hc
  cases c <;> simp only [Pl] at p
  case rdom j s => have := PT4.Arith.PR_spec N1 M1 j; omega
  case rD j => have := PT4.Arith.PR_spec N1 M1 j; omega
  case rX j => have := PT4.Arith.PR_spec N1 M1 j; omega
  case cdom j s => have := PT4.Arith.PC_spec (N1 + k) M1 j; omega
  case cD j => have := PT4.Arith.PC_spec N1 M1 j; omega
  case cX j => have := PT4.Arith.PC_spec N1 M1 j; omega
  all_goals omega

end free

/-- each row has three cells in 𝓞 -/
theorem row3 (O : B.Ok) (y : B.Y) (r : Fin (mm B.M1)) : ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y := by
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have key : ∀ q : ℕ, 0 < q → q < 100 → (∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL ((B.N1 + q + B.cL : ℕ) : ℤ) (2 * (B.N1 + q : ℤ)) (r.1 : ℕ) d) →
      ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y := by
    intro q q0 q1 h
    refine ⟨⟨0, by omega⟩, ⟨B.N1 + B.cL + 100, by omega⟩, ⟨B.N1 + q + B.cL, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega,
      border_out O y _ (Or.inl rfl), border_out O y _ (Or.inr (Or.inl rfl)), free_out O y _ (Or.inl (by dsimp only; omega)) fun d => ?_⟩
    have e : xi (B.xc y ⟨B.N1 + q + B.cL, by omega⟩) = 2 * (B.N1 + q : ℤ) := by
      have := (PT4.Arith.free_col ((names O).good y) (q := q) (by omega)).2
      rw [cardL O y] at this; exact this
    dsimp only
    rw [e]; exact h d
  by_cases hr : B.M1 ≤ r.1 ∧ r.1 ≤ B.M1 + 34
  · exact key 35 (by norm_num) (by norm_num) fun d => by have := fr_row (N1 := B.N1) (k := B.cL) hr d; push_cast at this ⊢; exact this
  · exact key 97 (by norm_num) (by norm_num) fun d => by have := PT4.Arith.free1 (N1 := B.N1) (M1 := B.M1) (k := B.cL) (q := 97) (z := r.1) (by omega) (by omega) d; push_cast at this ⊢; exact this

/-- each column has three cells in 𝓞 -/
theorem col3 (O : B.Ok) (y : B.Y) (t : Fin B.nC) : ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y := by
  have ce := PT4.Arith.cell ((names O).good y) (lt_nn O y t)
  rw [cardL O y] at ce
  have mv : mm B.M1 = B.M1 + 100 + 1 := rfl
  have key : ∀ q : ℕ, 0 < q → q < 100 → (∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL t.1 (xi (B.xc y t)) ((B.M1 + q : ℕ) : ℤ) d) →
      ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y := by
    intro q q0 q1 h
    refine ⟨⟨0, by omega⟩, ⟨B.M1 + 100, by omega⟩, ⟨B.M1 + q, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega,
      border_out O y _ (Or.inr (Or.inr (Or.inl rfl))), border_out O y _ (Or.inr (Or.inr (Or.inr rfl))), free_out O y _ (Or.inr (by dsimp only; omega)) h⟩
  by_cases h1 : B.N1 + B.cL ≤ t.1 ∧ t.1 ≤ B.N1 + B.cL + 34
  · exact key 59 (by norm_num) (by norm_num) (fr_col ce (Or.inr (Or.inl ⟨rfl, h1⟩)))
  by_cases h2 : B.N1 + B.cL + 60 ≤ t.1 ∧ t.1 ≤ B.N1 + B.cL + 94
  · exact key 45 (by norm_num) (by norm_num) (fr_col ce (Or.inr (Or.inr ⟨rfl, h2⟩)))
  · exact key 97 (by norm_num) (by norm_num) (fr_col ce (Or.inl ⟨rfl, by omega⟩))

/-- a frame cap at the cell with the numbers t, r -/
theorem frame_at (y : B.Y) (d : {d : Ix0 // d.Ok B.N1 B.M1 B.cL}) (t : Fin B.nC) (r : Fin (mm B.M1)) :
    B.cap y (.inr d) (cel (B.xc y) B.zc (t, r)) = (cap0 B.N1 B.M1 (XF (B.ξ y)) d.1).F (col B.N1 (XF (B.ξ y)) t) (r.1 : ℝ) := by
  show capF _ (pt (col B.N1 (XF (B.ξ y)) t), pt (r.1 : ℝ)) = _
  rw [capF_cel]

theorem three_rows (O : B.Ok) (y : B.Y) (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1) :
    ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
      ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0 := by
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
    refine ⟨.inr ⟨.rdom j s, ok⟩, ?_, ?_, ?_, ?_, ⟨PR B.N1 B.M1 j + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩, ?_, ?_, ?_⟩
    · rw [frame_at]; dsimp only; rw [e1, jm]; simp only [cap0, eD, Ell.F]; ring
    · rw [frame_at]; dsimp only; rw [e1, jp]; simp only [cap0, eD, Ell.F]; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jm]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jp]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [nx]; intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [frame_at]; dsimp only; rw [e3]; simp only [cap0, eD, Ell.F]; push_cast; ring

theorem three_cols (O : B.Ok) (y : B.Y) (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC) :
    ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
      ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0 := by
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
    refine ⟨.inr ⟨.cdom t s, ok⟩, ?_, ?_, ?_, ?_, ⟨PC (B.N1 + B.cL) B.M1 t + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩, ?_, ?_, ?_⟩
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

/-- a polynomial of degree 2 with three zeros is 0 -/
theorem quad0 {c b a z1 z2 z3 : ℝ} (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3) (h1 : c + b * z1 + a * z1 ^ 2 = 0) (h2 : c + b * z2 + a * z2 ^ 2 = 0) (h3 : c + b * z3 + a * z3 ^ 2 = 0) :
    c = 0 ∧ b = 0 ∧ a = 0 := by
  have e1 : b + a * (z1 + z2) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 : (z1 - z2) * (b + a * (z1 + z2)) = 0)).resolve_left (sub_ne_zero.2 h12)
  have e2 : b + a * (z1 + z3) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h3 : (z1 - z3) * (b + a * (z1 + z3)) = 0)).resolve_left (sub_ne_zero.2 h13)
  have e3 : a = 0 := (mul_eq_zero.1 (by linear_combination e1 - e2 : (z2 - z3) * a = 0)).resolve_left (sub_ne_zero.2 h23)
  subst e3
  have e4 : b = 0 := by linear_combination e1
  subst e4
  exact ⟨by linear_combination h1, rfl, rfl⟩

/-- the line through two columns -/
theorem line2 {c b a x1 x2 : ℝ} (h : x1 ≠ x2) (h1 : c + b * x1 + a * x1 ^ 2 = 0) (h2 : c + b * x2 + a * x2 ^ 2 = 0) : b = -(a * (x1 + x2)) ∧ c = a * (x1 * x2) := by
  have e1 : b + a * (x1 + x2) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 : (x1 - x2) * (b + a * (x1 + x2)) = 0)).resolve_left (sub_ne_zero.2 h)
  have e2 : b = -(a * (x1 + x2)) := by linear_combination e1
  subst e2
  exact ⟨rfl, by linear_combination h1⟩

/-- (B4) for the sides of A -/
theorem ker_col (O : B.Ok) (y : B.Y) (t : Fin B.nC) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • colSide (B.xc y) t := by
  have n3 : 3 ≤ B.nC := by have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                           omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := col3 O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := col3 O y (nxt t)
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

/-- (B4) for the sides of B -/
theorem ker_row (O : B.Ok) (y : B.Y) (t : Fin (mm B.M1)) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, rowSide B.zc t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • rowSide B.zc t := by
  have n3 : 3 ≤ mm B.M1 := by simp only [mm]; omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := row3 O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := row3 O y (nxt t)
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

/-- a cap of a system is known from its zeros, up to a factor -/
theorem cap_ker {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hc : X.card = c) (hS : Sys0 N1 M1 X C) (κ : ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) (f : E4 →ᵃ[ℝ] ℝ)
    (h : ∀ t < nc N1 c, ∀ r < mm M1, (EE N1 M1 c X C κ).F (col N1 X t) (r : ℝ) = 0 → f (pt (col N1 X t), pt (r : ℝ)) = 0) : ∃ k : ℝ, f = k • capF (EE N1 M1 c X C κ) := by
  subst hc
  rw [PT4.Cls.EE_cap] at *
  let e : Fin 5 → ℝ := ![f 0, f.linear ((1, 0), (0, 0)), f.linear ((0, 1), (0, 0)), f.linear ((0, 0), (1, 0)), f.linear ((0, 0), (0, 1))]
  obtain ⟨k, hk⟩ := PT4.Cls.kernel hS κ e fun t r q => by
    have := h t.val (ZMod.val_lt t) r.val (ZMod.val_lt r) q
    rw [F_apply] at this
    show e 0 + _ * e 1 + _ * e 2 + _ * e 3 + _ * e 4 = 0
    simp only [e, Matrix.cons_val]
    simp only [pt] at this
    simp only [PT4.Arith.pt]
    linear_combination this
  refine ⟨k, ?_⟩
  ext p
  have v := fun i => congrFun hk i
  have v0 := v 0; have v1 := v 1; have v2 := v 2; have v3 := v 3; have v4 := v 4
  simp only [e, Matrix.cons_val, Pi.smul_apply, Ell.vec, smul_eq_mul] at v0 v1 v2 v3 v4
  rw [F_apply, smA, capF_apply, v0, v1, v2, v3, v4]; ring

/-- (B4) for the caps -/
theorem ker_cap (O : B.Ok) (y : B.Y) (κ : B.Cp) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • B.cap y κ := by
  rw [cap_EE]
  refine cap_ker (cardL O y) (sys0 O y) κ f fun t ht r hr q => ?_
  have q' : B.cap y κ (cel (B.xc y) B.zc (⟨t, ht⟩, ⟨r, hr⟩)) = 0 := by
    rw [cap_EE]; show capF _ (pt (col B.N1 (XF (B.ξ y)) t), pt (r : ℝ)) = 0
    rw [capF_cel]; exact q
  exact h _ (rim_out O y κ _ q') q'

/-- SOURCE:
"(B1) C satisfies (S0) and (S1), and all caps of C are positive at the cells of the window.  The signs of the caps at the cells, the set O, and the vertices
of {p in A x B : C >= 0} with their lists do not depend on y, as sets of names.
(B2) The rim cells of the caps of C are in O.  Each row and each column has three cells in O, and in particular all cells of the first and last row and
column are in O.  Two cells in O are joined by a chain in O in which consecutive cells have a common row or a common column.
(B3) For each row j except the first and the last one there are three columns i_1, i_2, i_3, no two of them equal or cyclically consecutive, and for each
i = i_s a cap in C that is 0 at (i,j+-1), (i^+,j+-1) and at (t,j) for some column t /= i, i^+, where i^+ is the next column.  The same holds with rows and
columns exchanged.
(B4) Let a be a side or an element of C.  An element of F that is 0 at all cells of O at which a is 0 is a multiple of a."
HAND PROOF.  (B1) Two caps of the arithmetic are <= 0 only in rows with a distance >= 4, only at columns in [10, N_1 - 3] and rows in [2, M_0 - 22]
(st_arsign).  A frame cap that is negative has its column > N_1 or its row > M_1.  With the frame caps (st_frameok, `gen_S`) this gives (S0), (S1).  The window has
rows from M_0 to M_1 - 2 and columns < N_1.  The number of each column has the same name for all y, because the order does not depend on y (`col_nm`); the signs
at a name do not depend on y; st_lattice_same gives the vertices.  (B2) At a zero of a cap no other cap is negative by (S0).  No hole and no window cell is in the
first or last row or column.  A third cell of a row: column N_1 + 97, for the rows M_1, .., M_1 + 34 column N_1 + 35.  A third cell of a column: row M_1 + 97,
for the columns N_1, .., N_1 + 34 row M_1 + 59, for N_1 + 60, .., N_1 + 94 row M_1 + 45.  No cap is <= 0 there.  Chain: go in the row to the first column.
(B3) The caps of type 1 (rows) and 4 (columns).  (B4) Sides: three cells of O in the column x_t make the part in z constant, and one more cell in the next column fixes the
rest.  Caps: all zeros are in O, and a cap is known from its zeros up to a factor (`kernel` of the module Library.Classes.Exist for the frame caps; for the
arithmetic caps the systems of linear equations at (xi_1,c), (xi_2,c), (xi_3,c+-1), and at (e,c+-5), (e+14+chi,c+5), (e+2+varsigma,c+7)).
FIDELITY.  `Base` and `Base.Ok` as in st_arsign (more general than the paper: any index set Y and any values with the stated equations and bounds).
`cap y` is the family of all caps, `xc y`, `zc` the columns and rows by number, `Win` the window, `Out` the set O.  (B1): "names" of the columns are given by
the first statement: the column number t has one name τ for all y; so sets of numbers are sets of names.  The vertices: a bijection e between the vertices for
y and for y' such that the same caps and sides are 0; that the vertices are those of st:lattice is `st_lattice`, whose hypotheses are (S0), (S1).  In (B2) the chain is a path of
steps inside O.  (B3): the row j has the number j, 1 <= j, j + 1 <= M; `nxt` is the next column, cyclic; for the columns the three rows are i_s, i_s + 1 and
the neighbouring columns t - 1, t + 1.  (B4) is stated for the sides of A, the sides of B and the caps.  No other difference. -/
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
  refine ⟨⟨col_nm O, fun y => ⟨(S_all O y).1, (S_all O y).2.1, win_pos O y⟩, fun y y' => ⟨sgn_eq O y y', out_eq O y y', ?_⟩⟩, fun y => ⟨rim_out O y, row3 O y, col3 O y, border_out O y, ?_⟩,
    fun y => ⟨three_rows O y, three_cols O y⟩, fun y f => ⟨fun t => ker_col O y t f, fun r => ker_row O y r f, fun κ => ker_cap O y κ f⟩⟩
  · exact st_lattice_same n3 m3 (xc_mono O y) zc_mono (xc_mono O y') zc_mono (S_all O y).1 (S_all O y).2.1 (S_all O y').1 (S_all O y').2.1 (sgn_eq O y y')
  · intro σ h σ' h'
    have b : ∀ r : Fin (mm B.M1), ((⟨0, by omega⟩ : Fin B.nC), r) ∈ B.Out y := fun r => border_out O y _ (Or.inl rfl)
    exact (((Relation.ReflTransGen.single ⟨h, b σ.2, Or.inr rfl⟩).tail ⟨b σ.2, b σ'.2, Or.inl rfl⟩).tail ⟨b σ'.2, h', Or.inr rfl⟩)

end Base

end PL.M1
