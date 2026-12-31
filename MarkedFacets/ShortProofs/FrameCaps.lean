/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.FrameCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. (a) The frame caps satisfy (S0) and (S1), and no hole cell is in the first or last row or column. (b) Their signs at the cells depend only
on N_1, M_1 and the order of the columns. (c) They are positive at all cells with x ≤ N_1 - 2 and z ≤ M_1 - 1.

Coordinates. Put (a, b) = (x - N_1, z - M_1). For the families (1) to (3) use (u, v) = (z, a), and for (4) to (6) use (u, v) = (x, b). Call the three
types in each triple T, D, X. Let (i, h) be the arguments of the cap in these coordinates, and let δ ∈ {0, 60} be the shift that the numbers 𝗇 or 𝗆
give. Call a cell at which a cap is not positive a support cell of this cap; it is a hole cell if the cap is negative and a rim cell if it is 0.

The supports. A column that is not an integer has a < -3, and there the caps of (1) to (3) and (7) are positive. By substitution: T has the hole cells
{i} × {h, h + 1}, and its rim is the set of their outer neighbours. D has the support slice [i - 1, i + 2] at v = h and [i, i + 1] at v = h ± 1. X has
[i - 2, i + 2] at v = h and [i - 1, i + 1] at v = h ± 1. In each slice the two ends are rim cells and the inner cells are hole cells. So the numbers v
- δ of the support cells are in [0, 13] for T, in [14, 22] for D and in [23, 34] for X. The supports of the three caps in (7) are in the (a, b) boxes
[38, 42] × [37, 53], [44, 52] × [37, 53] and [39, 55] × [54, 58]. This gives (b) and (c), and no hole cell is in the first or last row or column. So
cyclic neighbours across the border do not occur.

The caps (7). The three boxes have distance at least two from the supports of both triples. The first two boxes have distance two from each other. The
first two caps have no hole cell in the row b = 53, so their holes are not neighbours of the third box.

Opposite orientations. Suppose that a cap of the first triple with shift p and one of the second with shift q have a common support cell or
neighbouring hole cells. As |u - i| ≤ 2 on the supports, and as the intervals [0, 34] and [60, 94], made larger by three on both sides, are exactly
the two switching intervals of the construction, this gives q = 60 if and only if p = 0, and p = 60 if and only if q = 60. This is a contradiction.

One orientation. Different shifts are separated. Let the shift be one number. In hole cells v - δ is never 13, and it is never 22, because 22 would
need a place i ≡ 2 mod 3. So caps of different types have no common support cell that is a hole cell of one of them, and no neighbouring hole cells.
For two caps of the type T: the holes on one line u = i start at least four apart, and on two consecutive lines their projections are disjoint by
parity. For two caps of the type D, or of the type X: if the heights h are equal, the numbers i differ by at least three, or four, so there is an
integer between them and they have at most end cells in common, which are rim cells. If the heights are different, only outer slices can be
neighbours, when the heights differ by three. Their inner parts are disjoint, except possibly for X at i and i + 1. A common coordinate then needs a
place i ≡ 3 mod 4, where the heights differ by nine. So (S0) and (S1) hold.

=== STATEMENTS
* st_frameok : for the columns 0, …, N_1 + 100 and a set X of c further numbers with the properties `FrameCols`, and the rows of the construction:
  first, (S0) and (S1) with cyclic neighbours, and a hole cell is not in the first or last row or column; second, for another set X' with the same
  number of elements and the same position of each column between the integers, the signs of all frame caps at all cells agree; third, all frame caps
  are positive at the cells with x < N_1 and z ≤ M_1 - 1. This is the statement of the paper. Differences: in (b) "the order of the columns" is
  written as the position of each column relative to all integers; (c) is proved for x < N_1, which contains the printed range x ≤ N_1 - 2. No
  hypothesis is added. Used from the library: the substitution tables of the single caps.
-/

open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC PR_spec PC_spec Good xi Hol Non Cl hD nD hD' nD' hX nX hX' nX' hC nC bx)
open PT4.Cls (Od Rf Nb)
open PL.M1 hiding Nb

namespace MarkedFacetsShort.FrameCaps

/-- the three types in one orientation: `T` = (1), (4); `D` = (2), (5); `X` = (3), (6) -/
inductive Ty
  | T (s : ℕ)
  | D
  | X

/-- the height `h` without the shift, by the index `i` -/
def off : Ty → ℤ → ℤ
  | .T s, i => 1 + 4 * s + 2 * (i % 2)
  | .D, i => 15 + 3 * (i % 3)
  | .X, i => 24 + 3 * (i % 4)

/-- holes. `U` is the number of the line `u`, `Y` twice its place (plus 1 if the column is not an integer), `V` the coordinate `v`. `T` has the hole `{i} × {h, h+1}`; `D`, `X` have the interiors of the slices of the table -/
def Hl : Ty → ℤ → ℤ → ℤ → ℤ → ℤ → Prop
  | .T _, i, h, U, _, V => U = i ∧ (V = h ∨ V = h + 1)
  | .D, i, h, _, Y, V => (V = h ∧ 2 * (i - 1) < Y ∧ Y < 2 * (i + 2)) ∨ ((V = h - 1 ∨ V = h + 1) ∧ 2 * i < Y ∧ Y < 2 * (i + 1))
  | .X, i, h, _, Y, V => (V = h ∧ 2 * (i - 2) < Y ∧ Y < 2 * (i + 2)) ∨ ((V = h - 1 ∨ V = h + 1) ∧ 2 * (i - 1) < Y ∧ Y < 2 * (i + 1))

/-- supports (holes and rims): `T` has the exterior neighbours as rim; `D`: the slices `[i-1,i+2]` for `v = h` and `[i,i+1]` for `v = h ± 1`; `X`: `[i-2,i+2]` and `[i-1,i+1]` -/
def Sp : Ty → ℤ → ℤ → ℤ → ℤ → ℤ → Prop
  | .T _, i, h, U, _, V => (U = i ∧ h - 1 ≤ V ∧ V ≤ h + 2) ∨ ((U = i + 1 ∨ U = i - 1) ∧ (V = h ∨ V = h + 1))
  | .D, i, h, _, Y, V => (V = h ∧ 2 * (i - 1) ≤ Y ∧ Y ≤ 2 * (i + 2)) ∨ ((V = h - 1 ∨ V = h + 1) ∧ 2 * i ≤ Y ∧ Y ≤ 2 * (i + 1))
  | .X, i, h, _, Y, V => (V = h ∧ 2 * (i - 2) ≤ Y ∧ Y ≤ 2 * (i + 2)) ∨ ((V = h - 1 ∨ V = h + 1) ∧ 2 * (i - 1) ≤ Y ∧ Y ≤ 2 * (i + 1))

/-- the strips of the supports -/
def StS : Ty → ℤ → Prop
  | .T _, w => 0 ≤ w ∧ w ≤ 13
  | .D, w => 14 ≤ w ∧ w ≤ 22
  | .X, w => 23 ≤ w ∧ w ≤ 34

/-- the strips of the holes -/
def StH : Ty → ℤ → Prop
  | .T _, w => 1 ≤ w ∧ w ≤ 12
  | .D, w => 14 ≤ w ∧ w ≤ 21
  | .X, w => 23 ≤ w ∧ w ≤ 34

/-- the supports of the types lie in `v - δ ∈ [0,13], [14,22], [23,34]`; neither 13 nor 22 occurs in holes -/
theorem sp_strip {τ : Ty} {i δ U Y V : ℤ} (hs : ∀ s, τ = .T s → s < 3) (h : Sp τ i (δ + off τ i) U Y V) :
    StS τ (V - δ) := by
  rcases τ with s | _ | _
  · have := hs s rfl; simp only [Sp, off, StS, StH] at h ⊢; omega
  · simp only [Sp, off, StS, StH] at h ⊢; omega
  · simp only [Sp, off, StS, StH] at h ⊢; omega

theorem hl_strip {τ : Ty} {i δ U Y V : ℤ} (hs : ∀ s, τ = .T s → s < 3) (od : Od Y) (h : Hl τ i (δ + off τ i) U Y V) :
    StH τ (V - δ) := by
  unfold Od at od
  rcases τ with s | _ | _
  · have := hs s rfl; simp only [Hl, off, StS, StH] at h ⊢; omega
  · simp only [Hl, off, StS, StH] at h ⊢; omega
  · simp only [Hl, off, StS, StH] at h ⊢; omega

/-- neighbours, or the same cell, in the coordinates of one orientation -/
def An (U Y V U' Y' V' : ℤ) : Prop :=
  (U = U' ∧ Y = Y' ∧ V ≤ V' + 1 ∧ V' ≤ V + 1) ∨ (V = V' ∧ U' = U + 1 ∧ Y ≤ Y' ∧ Y' ≤ 2 * (Y / 2) + 2) ∨ (V = V' ∧ U = U' + 1 ∧ Y' ≤ Y ∧ Y ≤ 2 * (Y' / 2) + 2)

/-- ONE ORIENTATION: a hole of one cap does not meet, and is not next to, a hole of another cap, and it does not meet its support -/
theorem same_ori {τ τ' : Ty} {i i' δ δ' U Y V U' Y' V' : ℤ} (hs : ∀ s, τ = .T s → s < 3) (hs' : ∀ s, τ' = .T s → s < 3) (dδ : δ = 0 ∨ δ = 60) (dδ' : δ' = 0 ∨ δ' = 60)
    (od : Od Y) (od' : Od Y') (nb : An U Y V U' Y' V') (h : Hl τ i (δ + off τ i) U Y V)
    (h' : Hl τ' i' (δ' + off τ' i') U' Y' V' ∨ ((U = U' ∧ Y = Y' ∧ V = V') ∧ Sp τ' i' (δ' + off τ' i') U' Y' V')) : τ = τ' ∧ i = i' := by
  have a := hl_strip hs od h
  -- different shifts are separated and different types have separated strips
  have key : StS τ' (V' - δ') ∧ (StH τ' (V' - δ') ∨ V = V') := by
    rcases h' with q | ⟨e, q⟩
    · have b := hl_strip hs' od' q
      refine ⟨?_, Or.inl b⟩
      rcases τ' with s | _ | _ <;> simp only [StS, StH] at b ⊢ <;> omega
    · exact ⟨sp_strip hs' q, Or.inr e.2.2⟩
  have vv : V ≤ V' + 1 ∧ V' ≤ V + 1 := by unfold An at nb; omega
  have dd : δ = δ' := by
    rcases τ with s | _ | _ <;> rcases τ' with s' | _ | _ <;> simp only [StS, StH] at a key <;> omega
  subst dd
  unfold Od at od od'
  rcases τ with s | _ | _ <;> rcases τ' with s' | _ | _ <;> simp only [StS, StH] at a key
  · -- T, T: on one line the holes start at least four apart; on consecutive lines their projections are disjoint by parity
    have k := hs s rfl; have k' := hs' s' rfl
    have e : i = i' := by
      unfold An at nb; simp only [Hl, Sp, off] at h h'
      rcases h' with h' | h' <;> rcases nb with nb | nb | nb <;> omega
    subst e
    have e : s = s' := by
      unfold An at nb; simp only [Hl, Sp, off] at h h'
      rcases h' with h' | h' <;> rcases nb with nb | nb | nb <;> omega
    exact ⟨by rw [e], rfl⟩
  · omega
  · omega
  · omega
  · -- D, D: equal heights give indices three apart
    refine ⟨rfl, ?_⟩
    unfold An at nb; simp only [Hl, Sp, off] at h h'
    rcases h' with h' | h' <;> rcases nb with nb | nb | nb <;> omega
  · omega
  · omega
  · omega
  · -- X, X: equal heights give indices four apart; heights that differ by three need a place 3 mod 4
    refine ⟨rfl, ?_⟩
    unfold An at nb; simp only [Hl, Sp, off] at h h'
    rcases h' with h' | h' <;> rcases nb with nb | nb | nb <;> omega

/-! ## the caps in the coordinates of their orientation -/

/-- vertical caps (1)-(3), horizontal caps (4)-(6), with type and index -/
def nmV : Ix0 → Option (Ty × ℕ)
  | .rdom j s => some (.T s, j)
  | .rD j => some (.D, j)
  | .rX j => some (.X, j)
  | _ => none

def nmH : Ix0 → Option (Ty × ℕ)
  | .cdom t s => some (.T s, t)
  | .cD i => some (.D, i)
  | .cX i => some (.X, i)
  | _ => none

variable {N1 M1 k : ℕ} {t y z t' y' z' : ℤ}

/-- the shift of a vertical cap: `60` exactly for `57 ≤ j - M1 ≤ 97` -/
def ShV (M1 j : ℕ) (δ : ℤ) : Prop := (δ = 60 ∧ M1 + 57 ≤ j ∧ j ≤ M1 + 97) ∨ (δ = 0 ∧ (j < M1 + 57 ∨ M1 + 97 < j))

theorem vert (hc : Cl N1 k t y) {c : Ix0} {τ : Ty} {j : ℕ} (e : nmV c = some (τ, j)) : (∀ s, τ = .T s → s < 3) ∧ ∃ δ : ℤ, ShV M1 j δ ∧
    (Hol N1 M1 k t y z c → Hl τ j (δ + off τ j) z (2 * z) (y / 2 - N1) ∧ y % 2 = 0) ∧ (Non N1 M1 k t y z c → Sp τ j (δ + off τ j) z (2 * z) (y / 2 - N1) ∧ y % 2 = 0) := by
  unfold Cl at hc; unfold ShV
  cases c <;> simp only [nmV, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  case rdom j0 s =>
    obtain ⟨rfl, rfl⟩ := e
    have ks := s.isLt; have q := PR_spec N1 M1 j0
    refine ⟨fun s' h => (by cases h; exact ks), (PR N1 M1 j0 : ℤ) - N1, by omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hD, Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nD, Sp, off] at h ⊢; push_cast at h; omega
  case rD j0 =>
    obtain ⟨rfl, rfl⟩ := e
    have q := PR_spec N1 M1 j0
    refine ⟨fun s' h => (by cases h), (PR N1 M1 j0 : ℤ) - N1, by omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hD', Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nD', Sp, off] at h ⊢; push_cast at h; omega
  case rX j0 =>
    obtain ⟨rfl, rfl⟩ := e
    have q := PR_spec N1 M1 j0
    refine ⟨fun s' h => (by cases h), (PR N1 M1 j0 : ℤ) - N1, by omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hX', Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nX', Sp, off] at h ⊢; push_cast at h; omega

/-- the shift of a horizontal cap: `60` exactly if its line has a place in `[N1 - 3, N1 + 37]` (for `T` the line is the column number, which has `k` further columns before it) -/
def ShH (N1 k : ℕ) (τ : Ty) (i : ℕ) (δ : ℤ) : Prop :=
  match τ with
  | .T _ => (δ = 60 ∧ N1 + k ≤ i + 3 ∧ i ≤ N1 + k + 37) ∨ (δ = 0 ∧ (i + 3 < N1 + k ∨ N1 + k + 37 < i))
  | _ => (δ = 60 ∧ N1 ≤ i + 3 ∧ i ≤ N1 + 37) ∨ (δ = 0 ∧ (i + 3 < N1 ∨ N1 + 37 < i))

theorem horiz {c : Ix0} {τ : Ty} {i : ℕ} (e : nmH c = some (τ, i)) : (∀ s, τ = .T s → s < 3) ∧ ∃ δ : ℤ, ShH N1 k τ i δ ∧
    (Hol N1 M1 k t y z c → Hl τ i (δ + off τ i) t y (z - M1)) ∧ (Non N1 M1 k t y z c → Sp τ i (δ + off τ i) t y (z - M1)) := by
  cases c <;> simp only [nmH, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  case cdom j0 s =>
    obtain ⟨rfl, rfl⟩ := e
    have ks := s.isLt; have q := PC_spec (N1 + k) M1 j0
    refine ⟨fun s' h => (by cases h; exact ks), (PC (N1 + k) M1 j0 : ℤ) - M1, by simp only [ShH]; omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hC, Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nC, Sp, off] at h ⊢; push_cast at h; omega
  case cD j0 =>
    obtain ⟨rfl, rfl⟩ := e
    have q := PC_spec N1 M1 j0
    refine ⟨fun s' h => (by cases h), (PC N1 M1 j0 : ℤ) - M1, by simp only [ShH]; omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hD, Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nD, Sp, off] at h ⊢; push_cast at h; omega
  case cX j0 =>
    obtain ⟨rfl, rfl⟩ := e
    have q := PC_spec N1 M1 j0
    refine ⟨fun s' h => (by cases h), (PC N1 M1 j0 : ℤ) - M1, by simp only [ShH]; omega, fun h => ?_, fun h => ?_⟩
    · simp only [Hol, hX, Hl, off] at h ⊢; push_cast at h; omega
    · simp only [Non, nX, Sp, off] at h ⊢; push_cast at h; omega

theorem hl_sp {τ : Ty} {i h U Y V : ℤ} (q : Hl τ i h U Y V) : Sp τ i h U Y V := by
  rcases τ with s | _ | _ <;> simp only [Hl, Sp] at q ⊢ <;> omega

/-- `|u - i| ≤ 2` on supports, and `v - δ ∈ [0,34]` -/
theorem sp_near {τ : Ty} {i δ U Y V : ℤ} (hs : ∀ s, τ = .T s → s < 3) (h : Sp τ i (δ + off τ i) U Y V) :
    δ ≤ V ∧ V ≤ δ + 34 ∧ match τ with | .T _ => i - 1 ≤ U ∧ U ≤ i + 1 | _ => 2 * i - 4 ≤ Y ∧ Y ≤ 2 * i + 4 := by
  have a := sp_strip hs h
  rcases τ with s | _ | _ <;> simp only [Sp, StS] at a h ⊢ <;> omega

/-- OPPOSITE ORIENTATIONS: their shifts `p`, `q` satisfy `q = 60 ↔ p = 0` and `p = 60 ↔ q = 60`, a contradiction -/
theorem opposite (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') {c c' : Ix0} {τ τ' : Ty} {j i : ℕ} (e : nmV c = some (τ, j)) (e' : nmH c' = some (τ', i))
    (h : Non N1 M1 k t y z c) (h' : Non N1 M1 k t' y' z' c') : False := by
  obtain ⟨hs, p, sp, -, q⟩ := vert (M1 := M1) (z := z) hc e
  obtain ⟨hs', q', sq, -, r⟩ := horiz (N1 := N1) (M1 := M1) (k := k) (t := t') (y := y') (z := z') e'
  have a := sp_near hs (q h).1
  have b := sp_near hs' (r h')
  have ev := (q h).2
  have near : (z - j ≤ 2 ∧ j - z ≤ 2) := by rcases τ with s | _ | _ <;> simp only at a <;> omega
  unfold ShV at sp; unfold Nb at nb; unfold Cl at hc hc'
  -- the line `i` of the horizontal cap is within three of the column of the vertical one
  have s1 : q' = 60 ↔ p = 0 := by
    rcases τ' with s | _ | _ <;> simp only [ShH] at b sq
    · rcases nb with nb | nb | nb <;> omega
    · rcases nb with nb | nb | nb <;> omega
    · rcases nb with nb | nb | nb <;> omega
  have s2 : p = 60 ↔ q' = 60 := by
    have : q' = 0 ∨ q' = 60 := by rcases τ' with s | _ | _ <;> simp only [ShH] at sq <;> omega
    rcases nb with nb | nb | nb <;> omega
  omega

/-- the boxes of the caps (7) have distance at least two from both orientations -/
theorem level (hc : Cl N1 k t y) (nb : Nb t y z t' y' z' ∨ Nb t' y' z' t y z) {c c' : Ix0} (e : c = .L1 ∨ c = .L2 ∨ c = .L3) (e' : ¬ (c' = .L1 ∨ c' = .L2 ∨ c' = .L3)) (hc' : Cl N1 k t' y')
    (h : Non N1 M1 k t y z c) (h' : Non N1 M1 k t' y' z' c') : False := by
  have L : 2 * (N1 : ℤ) + 76 ≤ y ∧ y ≤ 2 * N1 + 111 ∧ (M1 : ℤ) + 37 ≤ z ∧ z ≤ M1 + 58 := by
    unfold Cl at hc
    rcases e with rfl | rfl | rfl <;> simp only [Non, bx] at h <;> omega
  have o : (∃ τ j, nmV c' = some (τ, j)) ∨ ∃ τ j, nmH c' = some (τ, j) := by
    cases c' <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact absurd (by simp) e'
  unfold Nb at nb
  rcases o with ⟨τ, j, q⟩ | ⟨τ, i, q⟩
  · obtain ⟨hs, p, sp, -, r⟩ := vert (M1 := M1) (z := z') hc' q
    have a := sp_near hs (r h').1
    have near : (z' - j ≤ 2 ∧ j - z' ≤ 2) := by rcases τ with s | _ | _ <;> simp only at a <;> omega
    unfold ShV at sp
    omega
  · obtain ⟨hs, p, sp, -, r⟩ := horiz (N1 := N1) (M1 := M1) (k := k) (t := t') (y := y') (z := z') q
    have a := sp_near hs (r h')
    have : p = 0 ∨ p = 60 := by rcases τ with s | _ | _ <;> simp only [ShH] at sp <;> omega
    omega

theorem nb_sym (nb : Nb t y z t' y' z') : Nb t' y' z' t y z := by unfold Nb at nb ⊢; omega

/-- holes of different frame caps are not neighbours, and a hole does not meet the support of another cap -/
theorem separated (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (od : Od y) (od' : Od y') (nb : Nb t y z t' y' z') {c c' : Ix0} (h : Hol N1 M1 k t y z c) (r : Rf M1 z c)
    (h' : (Hol N1 M1 k t' y' z' c' ∧ Rf M1 z' c') ∨ ((t = t' ∧ y = y' ∧ z = z') ∧ Non N1 M1 k t' y' z' c')) : c = c' := by
  have n := PT4.Arith.hol_non h
  have n' : Non N1 M1 k t' y' z' c' := by rcases h' with q | q; exacts [PT4.Arith.hol_non q.1, q.2]
  have ov : ∀ z : ℤ, Od (2 * z) := fun z => by unfold Od; omega
  by_cases l : c = .L1 ∨ c = .L2 ∨ c = .L3
  · by_cases l' : c' = .L1 ∨ c' = .L2 ∨ c' = .L3
    · -- the first two boxes are two apart, and they have no hole in the row 53, so they do not touch the third one
      unfold Nb at nb; unfold Cl at hc hc'
      rcases l with rfl | rfl | rfl <;> rcases l' with rfl | rfl | rfl <;> first | rfl | (exfalso; simp only [Hol, Non, bx, Rf] at h h' r n n'; omega)
    · exact (level hc (Or.inl nb) l l' hc' n n').elim
  by_cases l' : c' = .L1 ∨ c' = .L2 ∨ c' = .L3
  · exact (level hc' (Or.inr nb) l' l hc n' n).elim
  have o : ∀ c : Ix0, ¬ (c = .L1 ∨ c = .L2 ∨ c = .L3) → (∃ τ j, nmV c = some (τ, j)) ∨ ∃ τ j, nmH c = some (τ, j) := fun c e => by
    cases c <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact absurd (by simp) e
  have injV : ∀ {c c' : Ix0} {a : Ty × ℕ}, nmV c = some a → nmV c' = some a → c = c' := by
    intro c c' a q q'
    rw [← q'] at q
    cases c <;> cases c' <;> simp only [nmV, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Ty.T.injEq, false_and, true_and] at q q' ⊢
    · rw [Fin.ext q.1, q.2]
    · rw [q]
    · rw [q]
  have injH : ∀ {c c' : Ix0} {a : Ty × ℕ}, nmH c = some a → nmH c' = some a → c = c' := by
    intro c c' a q q'
    rw [← q'] at q
    cases c <;> cases c' <;> simp only [nmH, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Ty.T.injEq, false_and, true_and] at q q' ⊢
    · rw [Fin.ext q.1, q.2]
    · rw [q]
    · rw [q]
  rcases o c l with ⟨τ, j, q⟩ | ⟨τ, j, q⟩ <;> rcases o c' l' with ⟨τ', j', q'⟩ | ⟨τ', j', q'⟩
  · obtain ⟨hs, δ, sh, a, b⟩ := vert (M1 := M1) (z := z) hc q
    obtain ⟨hs', δ', sh', a', b'⟩ := vert (M1 := M1) (z := z') hc' q'
    have ev := (a h).2; have ev' := (b' n').2
    have := same_ori (δ := δ) (δ' := δ') hs hs' (by unfold ShV at sh; omega) (by unfold ShV at sh'; omega) (ov z) (ov z') (U := z) (U' := z') (V := y / 2 - N1) (V' := y' / 2 - N1)
      (by unfold Nb at nb; unfold An; omega) (a h).1 (by
        rcases h' with p | p
        · exact Or.inl (a' p.1).1
        · exact Or.inr ⟨by omega, (b' p.2).1⟩)
    obtain ⟨rfl, e⟩ := this
    have : j = j' := by exact_mod_cast e
    subst this
    exact injV q q'
  · exact (opposite hc hc' nb q q' n n').elim
  · exact (opposite hc' hc (nb_sym nb) q' q n' n).elim
  · obtain ⟨hs, δ, sh, a, b⟩ := horiz (N1 := N1) (M1 := M1) (k := k) (t := t) (y := y) (z := z) q
    obtain ⟨hs', δ', sh', a', b'⟩ := horiz (N1 := N1) (M1 := M1) (k := k) (t := t') (y := y') (z := z') q'
    have dl : ∀ {τ i δ}, ShH N1 k τ i δ → δ = 0 ∨ δ = 60 := fun {τ i δ} sh => by rcases τ with s | _ | _ <;> simp only [ShH] at sh <;> omega
    have := same_ori (δ := δ) (δ' := δ') hs hs' (dl sh) (dl sh') od od' (U := t) (U' := t') (V := z - M1) (V' := z' - M1) (by unfold Nb at nb; unfold An; omega) (a h) (by
        rcases h' with p | p
        · exact Or.inl (a' p.1)
        · exact Or.inr ⟨by omega, b' p.2⟩)
    obtain ⟨rfl, e⟩ := this
    have : j = j' := by exact_mod_cast e
    subst this
    exact injH q q'

/-- a cell of a support has its column `≥ N1` or its row `≥ M1` -/
theorem supp_out (hc : Cl N1 k t y) {c : Ix0} (h : Non N1 M1 k t y z c) : 2 * (N1 : ℤ) ≤ y ∨ (M1 : ℤ) ≤ z := by
  by_cases l : c = .L1 ∨ c = .L2 ∨ c = .L3
  · rcases l with rfl | rfl | rfl <;> simp only [Non, bx] at h <;> omega
  have o : (∃ τ j, nmV c = some (τ, j)) ∨ ∃ τ j, nmH c = some (τ, j) := by
    cases c <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact absurd (by simp) l
  rcases o with ⟨τ, j, q⟩ | ⟨τ, i, q⟩
  · obtain ⟨hs, p, sp, -, r⟩ := vert (M1 := M1) (z := z) hc q
    have a := sp_near hs (r h).1; have := (r h).2; unfold ShV at sp; omega
  · obtain ⟨hs, p, sp, -, r⟩ := horiz (N1 := N1) (M1 := M1) (k := k) (t := t) (y := y) (z := z) q
    have a := sp_near hs (r h)
    have : p = 0 ∨ p = 60 := by rcases τ with s | _ | _ <;> simp only [ShH] at sp <;> omega
    omega

variable {c : ℕ} {X : Finset ℝ}

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_frameok (hF : FrameCols N1 X) (hc : X.card = c) :
    (S0 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧ S1 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧
      ∀ d (σ : Cell (nc N1 c) (mm M1)), frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1) ∧
    (∀ X' : Finset ℝ, FrameCols N1 X' → X'.card = c → (∀ t (k : ℤ), (xs N1 X c t < k ↔ xs N1 X' c t < k) ∧ ((k : ℝ) < xs N1 X c t ↔ (k : ℝ) < xs N1 X' c t)) →
      sgn (xs N1 X c) (zs M1) (frameF N1 M1 X c) = sgn (xs N1 X' c) (zs M1) (frameF N1 M1 X' c)) ∧
    ∀ d (σ : Cell (nc N1 c) (mm M1)), xs N1 X c σ.1 < N1 → zs M1 σ.2 ≤ M1 - 1 → 0 < frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) := by
  subst hc
  have hg := hF.good
  have tn : ∀ t : Fin (nc N1 X.card), t.1 < nn N1 X := fun t => t.2
  have val : ∀ d (σ : Cell (nc N1 X.card) (mm M1)), frameF N1 M1 X X.card d (cel (xs N1 X X.card) (zs M1) σ) = (cap0 N1 M1 X d.1).F (col N1 X σ.1.1) (σ.2.1 : ℕ) := fun d σ => capF_cel _ _ _
  have hol : ∀ d (σ : Cell (nc N1 X.card) (mm M1)), frameF N1 M1 X X.card d (cel (xs N1 X X.card) (zs M1) σ) < 0 → Hol N1 M1 X.card σ.1.1 (xi (col N1 X σ.1.1)) σ.2.1 d.1 ∧ Rf M1 σ.2.1 d.1 := fun d σ h => by
    rw [val] at h; exact ⟨(PT4.Arith.c0_signs hg d.2 (tn σ.1) _).1 h, PT4.Cls.rf_of h⟩
  have non : ∀ d (σ : Cell (nc N1 X.card) (mm M1)), frameF N1 M1 X X.card d (cel (xs N1 X X.card) (zs M1) σ) ≤ 0 → Non N1 M1 X.card σ.1.1 (xi (col N1 X σ.1.1)) σ.2.1 d.1 := fun d σ h => by
    rw [val] at h; exact (PT4.Arith.c0_signs hg d.2 (tn σ.1) _).2 h
  have bd : ∀ d (σ : Cell (nc N1 X.card) (mm M1)), frameF N1 M1 X X.card d (cel (xs N1 X X.card) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 X.card ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1 := fun d σ h => by
    have b := PT4.Cls.bord (PT4.Arith.cell hg (tn σ.1)) (fun e => by
      have : σ.1.1 = 0 := by omega
      rw [this, col_first hg]; have := PT4.Arith.xi_int 0; push_cast at this; rw [this]) (hol d σ h).1 d.2
    simp only [mm, nc]; omega
  refine ⟨⟨fun d d' ne σ h => ?_, fun d d' ne σ σ' h h' nb => ?_, bd⟩, fun X' hF' hc' ord => ?_, fun d σ h h' => ?_⟩
  · -- (S0)
    by_contra q
    have a := hol d σ h
    have ce := PT4.Arith.cell hg (tn σ.1); have od := col_od hg hF.od (tn σ.1)
    exact ne (Subtype.ext (separated ce ce od od (by unfold PT4.Cls.Nb; omega) a.1 a.2 (Or.inr ⟨⟨rfl, rfl, rfl⟩, non d' σ (not_lt.1 q)⟩)))
  · -- (S1): the hole cells are inside, so there is no cyclic adjacency across the boundary
    have a := hol d σ h; have a' := hol d' σ' h'
    have b := bd d σ h; have b' := bd d' σ' h'
    have nx : ∀ {k : ℕ} (p q : Fin k), q = nxt p → 0 < q.1 → q.1 = p.1 + 1 := by
      intro k p q e h
      have := congrArg Fin.val e
      rw [nxt_val] at this; split_ifs at this <;> omega
    refine ne (Subtype.ext (separated (PT4.Arith.cell hg (tn σ.1)) (PT4.Arith.cell hg (tn σ'.1)) (col_od hg hF.od (tn σ.1)) (col_od hg hF.od (tn σ'.1)) ?_ a.1 a.2 (Or.inl a')))
    obtain ⟨⟨t, ht⟩, ⟨r, hr⟩⟩ := σ
    obtain ⟨⟨t', ht'⟩, ⟨r', hr'⟩⟩ := σ'
    dsimp only at b b' ⊢
    have ht : t < nn N1 X := ht
    have ht' : t' < nn N1 X := ht'
    unfold PT4.Cls.Nb
    rcases nb with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩
    · have q1 := congrArg Fin.val e; have q2 := nx _ _ e' b'.2.2.1; dsimp only at q1 q2
      subst q1; left; omega
    · have q1 := congrArg Fin.val e; have q2 := nx _ _ e' b.2.2.1; dsimp only at q1 q2
      subst q1; left; omega
    · have q1 := congrArg Fin.val e; have q2 := nx _ _ e' b'.1; dsimp only at q1 q2
      subst q2; have := col_next hg ht'; right; left; omega
    · have q1 := congrArg Fin.val e; have q2 := nx _ _ e' b.1; dsimp only at q1 q2
      subst q2; have := col_next hg ht; right; right; omega
  · -- (b): the sign tables read only the integer `xi` of a column, which the order gives
    funext d σ
    have o := ord σ.1
    simp only [xs] at o
    have a1 := fun k : ℤ => (PT4.Arith.lt_iff_xi (col N1 X σ.1) k).symm.trans ((o k).1.trans (PT4.Arith.lt_iff_xi _ k))
    have a2 := fun k : ℤ => (PT4.Cls.gt_iff_xi (col N1 X σ.1) k).symm.trans ((o k).2.trans (PT4.Cls.gt_iff_xi _ k))
    have b1 := a1 (xi (col N1 X σ.1) / 2); have b2 := a1 (xi (col N1 X σ.1) / 2 + 1); have b3 := a2 (xi (col N1 X σ.1) / 2)
    have e : xi (col N1 X σ.1) = xi (col N1 X' σ.1) := by omega
    have s := PT4.Cls.c0_same (M1 := M1) hg hF'.good hc' (tn σ.1) e d.2 σ.2.1
    show SignType.sign (capF _ (pt _, pt _)) = SignType.sign (capF _ (pt _, pt _))
    rw [capF_cel, capF_cel]
    show SignType.sign ((cap0 N1 M1 X d.1).F (col N1 X σ.1) σ.2.1) = SignType.sign ((cap0 N1 M1 X' d.1).F (col N1 X' σ.1) σ.2.1)
    rcases lt_trichotomy ((cap0 N1 M1 X d.1).F (col N1 X σ.1) σ.2.1) 0 with h | h | h
    · rw [sign_neg h, sign_neg (s.1.1 h)]
    · rw [h, s.2.1 h]
    · have : 0 < (cap0 N1 M1 X' d.1).F (col N1 X' σ.1) σ.2.1 := lt_of_le_of_ne (not_lt.1 fun k => lt_asymm h (s.1.2 k)) fun k => h.ne' (s.2.2 k.symm)
      rw [sign_pos h, sign_pos this]
  · -- (c)
    by_contra q
    have a := supp_out (PT4.Arith.cell hg (tn σ.1)) (non d σ (not_lt.1 q))
    have q1 := (PT4.Arith.lt_iff_xi (col N1 X σ.1) N1).1 (by push_cast; exact h)
    have q2 : (σ.2.1 : ℝ) + 1 ≤ M1 := by have : (σ.2.1 : ℝ) ≤ M1 - 1 := h'
                                         linarith
    have q3 : σ.2.1 + 1 ≤ M1 := by exact_mod_cast q2
    omega

end MarkedFacetsShort.FrameCaps
