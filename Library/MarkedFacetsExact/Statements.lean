/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Subdivision
public import Library.FacetsJointCompact.ExactFromWeld

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The statements of the cutting proof for marked facets, sections 4 to 8.
`Pp`: condition (P). `Ins x p`: p is inside the cone over x. `Lst`: a cell of a fan is listed by x. `Gd` (2.3): the cones are cells of ONE fan with one table and a strictly convex function. `Lf`: the hypothesis of the leaf lemma. `JF`: the data of 8.1 in R^4.

Notes on the statements. (1) `Slab F h x x'` stands for "the relative frame map is null-homotopic": `slab_frame` gives it from a frame map that is a product of elementary matrices. So 5.2, the corners in 5.1 (E2), and steps a to e of 6.2 are not needed one by one. (2) In 5.1 the sizes c are hidden: finitely many strict inequalities and inner points that are given in advance stay true. (3) The class F is any `FunCls` in 4.1, 5.1, 6.1, 6.2; in 7.2 and 8.2 it is the class CD of the continuous semialgebraic functions.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `GlobCvx`: positive bends at the walls give global convexity.
* `Tie` (Tietze extension, [BCR] 2.6.9).
* `Pp`: (P): lam_j is the greatest of the forms, and positive, on the cone j
* `Ins`: p is an inner point of the cone over the vectors x
* `Lst`: the cell A of a fan with the rays v is listed by the family x, without repetition
* `Gd`: (2.3) GOOD: the cones q_j are cells of one fan with one table and a strictly convex function, and they meet pairwise only in 0
* `OneT`: a family of cones with one table
* `Lf`: THE HYPOTHESIS OF THE LEAF LEMMA: the cone over x' is inside the cone over x, and a slab joins the two bodies in the hyperplanes h = const
* `Smn`: the same list with other names
* `Rn`: R^n as the closed basic set without conditions
* `Cu`: the continuous semialgebraic functions on R^n
-/

/-! # Marked facets exact: statements

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Ca unitInterval

open PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cb

section

variable {n : ℕ}

/-- (P): lam_j is the greatest of the forms, and positive, on the cone j -/
def Pp {J : Type} {U : J → Type} (q : ∀ j, U j → EV n) (lam : J → EV n) : Prop := ∀ j u, 0 < lam j ⬝ᵥ q j u ∧ ∀ i, i ≠ j → lam i ⬝ᵥ q j u < lam j ⬝ᵥ q j u

/-- p is an inner point of the cone over the vectors x -/
def Ins {V : Type} (x : V → EV n) (p : EV n) : Prop := ∀ m : EV n, m ≠ 0 → (∀ v, 0 ≤ m ⬝ᵥ x v) → 0 < m ⬝ᵥ p

variable {S : Type}

/-- the cell A of a fan with the rays v is listed by the family x, without repetition -/
def Lst {W V : Type} [Fintype V] [DecidableEq W] (v : S → W → EV n) (A : Finset W) (x : S → V → EV n) : Prop :=
  ∃ e : V → W, Function.Injective e ∧ univ.image e = A ∧ ∀ y u, v y (e u) = x y u

/-- (2.3) GOOD: the cones q_j are cells of one fan with one table and a strictly convex function, and they meet pairwise only in 0 -/
def Gd (F : Set (S → ℝ)) {J : Type} {U : J → Type} [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (g : S → Finset W → EV n) (c : J → Finset W),
    TFan F v C ∧ PLf F v C g ∧ SC v C g ∧ Mrk C c ∧ ∀ j, Lst v (c j) fun y => q y j

/-- a family of cones with one table -/
def OneT (F : Set (S → ℝ)) {V : Type} [Fintype V] (x : S → V → EV n) : Prop := ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → V → Prop), Fam F x m Z

/-- THE HYPOTHESIS OF THE LEAF LEMMA: the cone over x' is inside the cone over x, and a slab joins the two bodies in the hyperplanes h = const -/
def Lf (F : Set (S → ℝ)) {V V' : Type} (x : S → V → EV n) (x' : S → V' → EV n) : Prop :=
  (∃ h : S → EV n, CV F h ∧ (∀ y v, 0 < h y ⬝ᵥ x y v) ∧ Slab F h x x') ∧ ∀ y v, Ins (x y) (x' y v)

/-- the same list with other names -/
def Smn {V V' : Type} (x : S → V → EV n) (x' : S → V' → EV n) : Prop := ∃ τ : V ≃ V', ∀ y v, x' y (τ v) = x y v

end

/-- R^n as the closed basic set without conditions -/
abbrev Rn (s : Type) : Type := {y : s → ℝ // y ∈ (Set.univ : Set (s → ℝ))}

/-- the continuous semialgebraic functions on R^n -/
abbrev Cu (s : Type) : Set (Rn s → ℝ) := CD (Set.univ : Set (s → ℝ))

/-! ## Section 2: a tool -/
/-- positive bends at the walls: the form of a cell B is greater than each other form at the rays of B -/
def GlobCvx : Prop := ∀ (S : Type) (F : Set (S → ℝ)) (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (v : S → W → EV n) (C : Finset (Finset W)) (g : S → Finset W → EV n),
  TFan F v C → PLf F v C g → SC v C g → ∀ y, ∀ A ∈ C, ∀ B ∈ C, ∀ w ∈ B, w ∉ A → 0 < Jp (g y) A B (v y w)

/-! ## Sections 1 and 7 -/
/-- EXTENSION FROM A CLOSED SET, [BCR] 2.6.9 (Bochnak, Coste, Roy, Real Algebraic Geometry) -/
def Tie : Prop := ∀ (k : Type) [Fintype k] (T : Set (k → ℝ)), IsClosed T → (Dn fun x => x ∈ T) → ∀ f ∈ CD T, ∃ f' ∈ CD (Set.univ : Set (k → ℝ)), ∀ x : T, f' ⟨x.1, trivial⟩ = f x

end PT4.Cb
