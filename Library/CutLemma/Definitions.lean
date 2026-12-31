/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.WallBend
public import Library.FacetsJointCompact.TableFamily
public import Library.FacetsJointCompact.Chambers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The statements: one-table fans, Lemma 2.2 (`Derived`), Lemma 3.1 on the whole fan (`AbsFan`), Lemma 3.2 (`CutLemma`).
None in this file: it has definitions only.

Notes on the statements. (1) The class of csa functions is any class F with `PT4.Jc.FunCls F` (algebraic constants, sum, product, inverse of a function without zero, root of a positive function). The class of csa functions has these properties, so the statement here is more general. (2) One table: each cell is a family `PT4.Jl.Fam` with one incidence table for all y; the faces of a cell are the intersections of its facets, so the face lists are constant. (3) Two marked cells meet only in 0 exactly if they have no common ray, because two cells meet in the cone over the common rays (`ftf`). (4) The bend `Jp` is bend_W/alpha': put x = u'; then alpha u + alpha' u' = z is in the wall, where the two forms agree. (5) A sure class is a map tau: W -> Cl that is the same for all y; `any` puts no condition, so a sure ray may be called unsure. (6) The number t of (M4) and (b) is only said to exist with abs(t) <= 1; in the proof t = E sgn X(w). In case 2 of (M4) the fan statement gives t = 0 and bend >= 0, which is less than the bound abs(bend lam) that the proof gives; Lemma 3.2 needs no more. (7) (M5) is stated for a point whose rays are all sure; the signs need not agree. This contains the case that the cut lemma needs. (8) q > 0 at new walls inside an old cell is (M3). (9) g is any strictly convex function; g > 0 is not used.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `InS`: x is in the cone over the rays with the names in A
* `len`: the length of a vector
* `TFan`: A ONE-TABLE FAN over S: the rays `v y w`, the maximal cells `A ∈ C` (sets of names of rays), the same for all y. Each cell is a family of cones with ONE table in the class F (`Fam`, cones over polytopes with one incidence table); the cells cover the space; two cells meet in the common face with the common rays.
* `PLf`: a function in the class F that is linear on each cell: `p y A` is its linear form on the cell A
* `Wl`: A and A' are the two cells at a wall: two cells whose common rays span a hyperplane
* `Jp`: THE BEND from the cell A to the cell A' at the vector x of A': the value of the form of A' less the value of the form of A. For x = u' and al u + al' u' = z in the wall it is bend_W/al'.
* `SC`: strictly convex on the fan: positive bend at each wall
* `Mrk`: MARKED CELLS that meet pairwise only in 0
* `CSi`: C-SIMPLICIAL: a cell has rays of at most one marked cell, and its unmarked rays are independent modulo its marked rays
* `Rf`: the fan (v', C') refines (v, C): the cell A' is in the cell `π A'`
* `Kp`: the marked cells are cells of the new fan, with the same rays; `ι` gives the new names
* `Kl`: THE CLASSES of the rays for the function with the values `lam y w`: `any` says nothing
* `Mc`: the condition of Lemma 3.1 on the marked cells: no unsure ray, and not both signs in one cell
* `Vl`: the value of a function at a ray, read in some cell
* `Derived`: (2.2) THE RELATIVE DERIVED SUBDIVISION
* `AbsFan`: LEMMA 3.1 ON THE WHOLE FAN: the chambers of the averaged absolute value M are a one-table fan; `mM` are the linear forms of M; q = sum x_b sqrt(a_b^2 - lam_b^2)
* `CutLemma`: LEMMA 3.2, THE CUT LEMMA. `f`, `l`, `g`: the linear forms on the cells; `τ`: the sure rays of lam = l - f, chosen in advance
-/

/-! # Cut lemma: definitions

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Jl

set_option linter.unusedSectionVars false

namespace PT4.Ca

section

variable {n : ℕ} {W : Type} [Fintype W]

/-- x is in the cone over the rays with the names in A -/
def InS (v : W → EV n) (A : Finset W) (x : EV n) : Prop := ∃ b : W → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ w, b w ≠ 0 → w ∈ A) ∧ x = ∑ w, b w • v w

/-- the length of a vector -/
noncomputable def len (x : EV n) : ℝ := Real.sqrt (x ⬝ᵥ x)

end

section

variable {S : Type} (F : Set (S → ℝ)) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- A ONE-TABLE FAN over S: the rays `v y w`, the maximal cells `A ∈ C` (sets of names of rays), the same for all y. Each cell is a family of cones with ONE table in the class F (`Fam`); the cells cover the space; two cells meet in the common face with the common rays. -/
structure TFan (v : S → W → EV n) (C : Finset (Finset W)) : Prop where
  cell : ∀ A ∈ C, ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → {w // w ∈ A} → Prop), Fam F (fun y (w : {w // w ∈ A}) => v y w.1) m Z
  cov : ∀ y x, ∃ A ∈ C, InS (v y) A x
  fac : ∀ y, ∀ A ∈ C, ∀ A' ∈ C, ∃ q : EV n, ∀ w ∈ A, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ A')
  ftf : ∀ y, ∀ A ∈ C, ∀ A' ∈ C, ∀ x, InS (v y) A x → InS (v y) A' x → InS (v y) (A ∩ A') x

/-- a function in the class F that is linear on each cell: `p y A` is its linear form on the cell A -/
structure PLf (v : S → W → EV n) (C : Finset (Finset W)) (p : S → Finset W → EV n) : Prop where
  cv : ∀ A ∈ C, CV F fun y => p y A
  ag : ∀ y, ∀ A ∈ C, ∀ A' ∈ C, ∀ w ∈ A, w ∈ A' → p y A ⬝ᵥ v y w = p y A' ⬝ᵥ v y w

/-- A and A' are the two cells at a wall: two cells whose common rays span a hyperplane -/
def Wl (v : W → EV n) (C : Finset (Finset W)) (A A' : Finset W) : Prop :=
  A ∈ C ∧ A' ∈ C ∧ A ≠ A' ∧ finrank ℝ (Submodule.span ℝ (v '' {w | w ∈ A ∧ w ∈ A'})) + 1 = n

/-- THE BEND from the cell A to the cell A' at the vector x of A': the value of the form of A' less the value of the form of A. For x = u' and al u + al' u' = z in the wall it is bend_W/al'. -/
def Jp {W : Type} (p : Finset W → EV n) (A A' : Finset W) (x : EV n) : ℝ := (p A' - p A) ⬝ᵥ x

/-- strictly convex on the fan: positive bend at each wall -/
def SC (v : S → W → EV n) (C : Finset (Finset W)) (p : S → Finset W → EV n) : Prop :=
  ∀ y A A', Wl (v y) C A A' → ∀ w ∈ A', w ∉ A → 0 < Jp (p y) A A' (v y w)

/-- MARKED CELLS that meet pairwise only in 0 -/
def Mrk {J : Type} (C : Finset (Finset W)) (c : J → Finset W) : Prop := (∀ j, c j ∈ C) ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- C-SIMPLICIAL: a cell has rays of at most one marked cell, and its unmarked rays are independent modulo its marked rays -/
def CSi {J : Type} (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) : Prop :=
  ∀ A ∈ C, (∀ i j, ∀ w ∈ A, w ∈ c i → ∀ w' ∈ A, w' ∈ c j → i = j) ∧
    ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → w ∈ A) → ∑ w, b w • v y w = 0 → ∀ w, (∀ j, w ∉ c j) → b w = 0

/-- the fan (v', C') refines (v, C): the cell A' is in the cell `π A'` -/
def Rf {W' : Type} (v : S → W → EV n) (C : Finset (Finset W)) (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) : Prop :=
  ∀ A' ∈ C', π A' ∈ C ∧ ∀ y, ∀ w' ∈ A', InS (v y) (π A') (v' y w')

/-- the marked cells are cells of the new fan, with the same rays; `ι` gives the new names -/
def Kp {W' : Type} [DecidableEq W'] {J : Type} (v : S → W → EV n) (c : J → Finset W) (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') : Prop :=
  (∀ j y, ∀ w ∈ c j, v' y (ι w) = v y w) ∧ Mrk C' (fun j => (c j).image ι) ∧ ∀ j, π ((c j).image ι) = c j

/-- THE CLASSES of the rays for the function with the values `lam y w`: `any` says nothing -/
def Kl (τ : W → Cl) (lam : S → W → ℝ) : Prop := ∀ w, match τ w with
  | .pos => ∀ y, 0 < lam y w
  | .neg => ∀ y, lam y w < 0
  | .zero => ∀ y, lam y w = 0
  | .any => True

/-- the condition of Lemma 3.1 on the marked cells: no unsure ray, and not both signs in one cell -/
def Mc {J : Type} (τ : W → Cl) (c : J → Finset W) : Prop := ∀ j, (∀ w ∈ c j, τ w = .zero ∨ τ w = .pos) ∨ ∀ w ∈ c j, τ w = .zero ∨ τ w = .neg

/-- the value of a function at a ray, read in some cell -/
def Vl (v : S → W → EV n) (C : Finset (Finset W)) (p : S → Finset W → EV n) (φ : S → W → ℝ) : Prop := ∀ y, ∀ A ∈ C, ∀ w ∈ A, p y A ⬝ᵥ v y w = φ y w

end

/-- (2.2) THE RELATIVE DERIVED SUBDIVISION -/
def Derived : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (g : S → Finset W → EV n) (e : S → ℝ),
  TFan F v C → Mrk C c → PLf F v C g → SC v C g → e ∈ F → (∀ y, 0 < e y) →
  ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (g' : S → Finset W' → EV n),
    TFan F v' C' ∧ Rf v C v' C' π ∧ Kp v c v' C' π ι ∧ CSi v' C' (fun j => (c j).image ι) ∧ PLf F v' C' g' ∧ SC v' C' g' ∧
    (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
    (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
    ∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → ∀ w ∈ A', (1 - e y) * Jp (g y) (π A) (π A') (v' y w) ≤ Jp (g' y) A A' (v' y w)

/-- LEMMA 3.1 ON THE WHOLE FAN: the chambers of the averaged absolute value M are a one-table fan; `mM` are the linear forms of M; q = sum x_b sqrt(a_b^2 - lam_b^2) -/
def AbsFan : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (p : S → Finset W → EV n) (lam a : S → W → ℝ) (τ : W → Cl),
  TFan F v C → Mrk C c → CSi v C c → PLf F v C p → Vl v C p lam → Kl τ lam → Mc τ c → (∀ w, (fun y => lam y w) ∈ F) → (∀ w, (fun y => a y w) ∈ F) → (∀ y, Pat τ (lam y) (a y)) →
  ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (mM : S → Finset W' → EV n),
    TFan F v' C' ∧ Rf v C v' C' π ∧ Kp v c v' C' π ι ∧ PLf F v' C' mM ∧
    -- (M1) the function is E abs(X), and it is abs(lam) on the marked cells
    (∀ y, ∀ A' ∈ C', ∀ x (b : W → ℝ), InS (v' y) A' x → (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ π A') → x = ∑ w, b w • v y w → mM y A' ⬝ᵥ x = M (lam y) (a y) 0 b) ∧
    (∀ y j, ∀ w ∈ c j, mM y ((c j).image ι) ⬝ᵥ v y w = |lam y w|) ∧
    -- (M3) positive bend at each wall inside an old cell
    (∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ w ∈ A', w ∉ A → 0 < Jp (mM y) A A' (v' y w)) ∧
    -- (M4) the bend at a piece of an old wall: `D` are the coordinates of the vector u' of the new side in the cell of the other side
    (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → ∃ t : ℝ, |t| ≤ 1 ∧ ∀ w ∈ π A', w ∉ π A → ∀ D : W → ℝ, (∀ b, D b ≠ 0 → b ∈ π A) → v y w = ∑ b, D b • v y b →
      t * Jp (p y) (π A) (π A') (v y w) - ∑ b, |D b| * Real.sqrt (a y b ^ 2 - lam y b ^ 2) ≤ Jp (mM y) A A' (v y w)) ∧
    -- (M5) all rays of the point are sure and lam is not 0 there
    ∀ y, ∀ A' ∈ C', ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ π A' ∧ τ w ≠ .any) → InS (v' y) A' (∑ w, b w • v y w) →
      (0 < p y (π A') ⬝ᵥ ∑ w, b w • v y w → mM y A' = p y (π A')) ∧ (p y (π A') ⬝ᵥ ∑ w, b w • v y w < 0 → mM y A' = -p y (π A'))

/-- LEMMA 3.2, THE CUT LEMMA. `f`, `l`, `g`: the linear forms on the cells; `τ`: the sure rays of lam = l - f, chosen in advance -/
def CutLemma : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (f l g : S → Finset W → EV n) (lam : S → W → ℝ) (τ : W → Cl) (e : S → ℝ),
  TFan F v C → Mrk C c → CSi v C c → PLf F v C f → PLf F v C l → PLf F v C g → SC v C g → Vl v C (fun y A => l y A - f y A) lam → Kl τ lam → Mc τ c → e ∈ F → (∀ y, 0 < e y) →
  ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (g' h : S → Finset W' → EV n),
    TFan F v' C' ∧ Rf v C v' C' π ∧ Kp v c v' C' π ι ∧ CSi v' C' (fun j => (c j).image ι) ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ PLf F v' C' h ∧
    -- g'
    (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
    (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
    (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → ∀ w ∈ A', Jp (g y) (π A) (π A') (v' y w) / 2 ≤ Jp (g' y) A A' (v' y w)) ∧
    -- (a)
    (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) ≤ h y A' ⬝ᵥ x ∧ h y A' ⬝ᵥ x ≤ max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) + e y * len x) ∧
    (∀ y j, ∀ w ∈ c j, h y ((c j).image ι) ⬝ᵥ v y w = max (f y (c j) ⬝ᵥ v y w) (l y (c j) ⬝ᵥ v y w)) ∧
    (∀ y, ∀ A' ∈ C', ∀ w ∈ π A', τ w ≠ .any → InS (v' y) A' (v y w) → h y A' ⬝ᵥ v y w = max (f y (π A') ⬝ᵥ v y w) (l y (π A') ⬝ᵥ v y w)) ∧
    (∀ y, ∀ A' ∈ C', ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ π A' ∧ τ w ≠ .any) → InS (v' y) A' (∑ w, b w • v y w) →
      (f y (π A') ⬝ᵥ ∑ w, b w • v y w < l y (π A') ⬝ᵥ ∑ w, b w • v y w → h y A' = l y (π A')) ∧ (l y (π A') ⬝ᵥ ∑ w, b w • v y w < f y (π A') ⬝ᵥ ∑ w, b w • v y w → h y A' = f y (π A'))) ∧
    -- (b)
    (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → ∃ t : ℝ, |t| ≤ 1 ∧ ∀ w ∈ A',
      (1 - t) / 2 * Jp (f y) (π A) (π A') (v' y w) + (1 + t) / 2 * Jp (l y) (π A) (π A') (v' y w) - e y * Jp (g y) (π A) (π A') (v' y w) ≤ Jp (h y) A A' (v' y w)) ∧
    ∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ w ∈ A', 0 ≤ Jp (h y) A A' (v' y w)

end PT4.Ca
