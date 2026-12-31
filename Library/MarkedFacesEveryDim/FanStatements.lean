/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The cones over a closed base in every dimension d = n = D + 1: the definitions and the exact statements.
Hypotheses: `FlagSlab D` (the flag simplex), `SlabRnN n` (slabs over R^s), `MoveN n` (small cones).
Conclusions: `HeightsN`, `EnlargeN`, `LeafFN`, `LeafN` (heights, enlargement, leaf lemma), `RFreeN` (free systems), `ThmGN`, `StartN` (the good system), and `FanA D`.

Notes on the statements. This file claims nothing: propositions only.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `Fcs`: the faces of a table: the common vertices of sets of facets
* `StarT`: THE PROPERTY (*) of the marked faces e_j(V_j): each facet has vertices of at most one marked face, and its unmarked vertices are independent modulo its marked vertices
* `ExtN`: a family of pointed cones in the class F with one table, in which the lists g_j are the vertex lists of facets with the forms l_j, with (*)
* `MoveN`: SMALL CONES: over R^s, a nowhere zero csa vector z has csa vectors d_0, .., d_(n-1) orthogonal to z with the sum 0 that span the orthogonal complement of z
* `FlagSlab`: THE FLAG SIMPLEX: the vertices v_0, .., v_D of a vertex flag are a basis, and a slab joins the body and the simplex
* `SlabRnN`: SLABS OVER R^s: any two families of bodies over R^s are joined by a slab
* `HeightsN`: (4.1) HEIGHTS
* `EnlargeN`: (5.1), (5.2) ENLARGEMENT
* `LeafFN`: (6.1), (6.2) THE LEAF LEMMA FOR ONE CELL
* `LeafN`: THE LEAF LEMMA FOR A SYSTEM
* `RFreeN`: (7.2) THEOREM R: over R^s each system of cones with one table each and with forms that satisfy (P) is good
* `JFD`: (8.1) THE DATA IN R^d, d = D + 1: the bodies q_j with the tables Z_j in the hyperplanes lam_j = 1; the other bodies are on the side lam_j < 1; the matrix A_j has the mean of the vertices of the body j as its first column and the frame of a vertex flag as the other columns; the family (A_j) is null-homotopic in W_m
* `lfN`: the form a (1, -lam) of R^(n+1)
* `StartN`: (8.1) from the marked lists in R^(D+2) to the data in R^(D+1), and back for an extension
* `ThmGN`: (8.2) THEOREM G: over a closed basic set, under the null-homotopy, the system is good
* `FanExtN`: (8.3) FROM THE FAN TO THE CONES over polytopes: the cells are the facets, with (*)
* `FanA`: over a closed basic set, a csa family of facet lists with the null-homotopy of Theorem A is the list of marked facets of ONE csa family of cones over (D+1)-polytopes with one table and the property (*)
-/

/-! # Marked faces every dim: fan statements

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix unitInterval

open PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca PT4.Cb

open PT4.Mx (CrnX)

open PT4.Noc (FacA)

open PT4.Dw (NullWD NFrMD PosMD)

/-! ## Words -/
/-- the faces of a table: the common vertices of sets of facets -/
def Fcs {V Φ : Type} (Z : Φ → V → Prop) : Set (Set V) := {X | ∃ T : Set Φ, ∀ w, w ∈ X ↔ ∀ f ∈ T, Z f w}

/-- THE PROPERTY (*) of the marked faces e_j(V_j): each facet has vertices of at most one marked face, and its unmarked vertices are independent modulo its marked vertices -/
def StarT {S : Type} {n : ℕ} {J : Type} {V : J → Type} {W Φ : Type} [Fintype W] (x : S → W → EV n) (Z : Φ → W → Prop) (e : ∀ j, V j → W) : Prop :=
  ∀ f, (∀ i j v v', Z f (e i v) → Z f (e j v') → i = j) ∧ ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → Z f w) → ∑ w, b w • x y w = 0 → ∀ w, (∀ j v, w ≠ e j v) → b w = 0

/-- a family of pointed cones in the class F with one table, in which the lists g_j are the vertex lists of facets with the forms l_j, with (*) -/
def ExtN {S : Type} (F : Set (S → ℝ)) {n : ℕ} {J : Type} {V : J → Type} (l : J → S → EV n) (g : S → ∀ j, V j → EV n) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV n) (m : S → Φ → EV n) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ StarT x Z e

/-! ## Inputs -/
/-- SMALL CONES: over R^s, a nowhere zero csa vector z has csa vectors d_0, .., d_(n-1) orthogonal to z with the sum 0 that span the orthogonal complement of z -/
def MoveN (n : ℕ) : Prop := ∀ (s : Type) [Fintype s] (z : Rn s → EV n), CV (Cu s) z → (∀ y, z y ≠ 0) →
  ∃ d : Rn s → Fin n → EV n, (∀ u, CV (Cu s) fun y => d y u) ∧ (∀ y u, z y ⬝ᵥ d y u = 0) ∧ (∀ y, ∑ u, d y u = 0) ∧ ∀ y (c : EV n), (∀ u, c ⬝ᵥ d y u = 0) → ∃ t : ℝ, c = t • z y

/-- THE FLAG SIMPLEX: the vertices v_0, .., v_D of a vertex flag are a basis, and a slab joins the body and the simplex -/
def FlagSlab (D : ℕ) : Prop := ∀ (S : Type) [Nonempty S] (F : Set (S → ℝ)), FunCls F → ∀ (V Φ : Type) [Fintype V] [Fintype Φ] (x : S → V → EV (D + 1)) (l : S → Φ → EV (D + 1)) (Z : Φ → V → Prop) (h : S → EV (D + 1)) (v : Fin (D + 1) → V),
  Fam F x l Z → CV F h → (∀ y w, 0 < h y ⬝ᵥ x y w) → CrnX (Fcs Z) v → PT4.Jl.Good F h (fun y k => x y (v k)) ∧ Slab F h x fun y k => x y (v k)

/-- SLABS OVER R^s: any two families of bodies over R^s are joined by a slab -/
def SlabRnN (n : ℕ) : Prop := ∀ (s : Type) [Fintype s] (V V' : Type) [Fintype V] [Fintype V'] (x : Rn s → V → EV n) (x' : Rn s → V' → EV n) (h : Rn s → EV n),
  OneT (Cu s) x → OneT (Cu s) x' → CV (Cu s) h → (∀ y v, 0 < h y ⬝ᵥ x y v) → (∀ y v, 0 < h y ⬝ᵥ x' y v) → Slab (Cu s) h x x'

/-! ## Heights, enlargement and the leaf lemma -/
/-- (4.1) HEIGHTS -/
def HeightsN (n : ℕ) : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J] (U : J → Type) [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (lam : J → S → EV n),
  Gd F q → (∀ j, CV F (lam j)) → (∀ y, Pp (q y) fun j => lam j y) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (f : S → Finset W → EV n) (c : J → Finset W),
    TFan F v C ∧ PLf F v C f ∧ SC v C f ∧ Mrk C c ∧ (∀ j, Lst v (c j) fun y => q y j) ∧ CSi v C c ∧ (∀ y j, f y (c j) = lam j y) ∧ ∀ y, ∀ A ∈ C, ∀ w ∈ A, 0 < f y A ⬝ᵥ v y w

/-- (5.1), (5.2) ENLARGEMENT -/
def EnlargeN (n : ℕ) : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J] (U : J → Type) [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (j0 : J) (R : Type) [Fintype R] (w : S → R → EV n)
  (M : Type) [Fintype M] (μ : M → S → EV n) (B : Type) [Fintype B] (p : B → S → EV n),
  Gd F q → (∀ j, CV F (lam j)) → (∀ y, Pp (q y) fun j => lam j y) → (∀ r, CV F fun y => w y r) → (∀ y r, 0 < lam j0 y ⬝ᵥ w y r ∧ ∀ i, i ≠ j0 → lam i y ⬝ᵥ w y r < lam j0 y ⬝ᵥ w y r) → (∀ a, CV F (μ a)) → (∀ b, CV F (p b)) →
  ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV n), Gd F q' ∧ (∀ j, Slab F (lam j) (fun y => q y j) fun y => q' y j) ∧
    (∀ a j, (∀ y u, 0 < μ a y ⬝ᵥ q y j u) → (j = j0 → ∀ y r, 0 < μ a y ⬝ᵥ w y r) → ∀ y u, 0 < μ a y ⬝ᵥ q' y j u) ∧
    (∀ b j, j ≠ j0 → (∀ y, Ins (q y j) (p b y)) → ∀ y, Ins (q' y j) (p b y)) ∧
    ∀ b, (∃ (β : S → U j0 → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧ (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ ∀ y, p b y = ∑ u, β y u • q y j0 u + ∑ r, γ y r • w y r) →
      ∀ y, Ins (q' y j0) (p b y)

/-- (6.1), (6.2) THE LEAF LEMMA FOR ONE CELL -/
def LeafFN (n : ℕ) : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (W : Type) [Fintype W] [DecidableEq W] (v : S → W → EV n) (C : Finset (Finset W)) (g : S → Finset W → EV n) (A0 : Finset W) (V' : Type) [Fintype V'] (x' : S → V' → EV n),
  TFan F v C → PLf F v C g → SC v C g → A0 ∈ C → Lf F (fun y (w : {w // w ∈ A0}) => v y w.1) x' →
  ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (g' : S → Finset W' → EV n) (ι : W → W') (A1 : Finset W'),
    TFan F v' C' ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ Function.Injective ι ∧ (∀ y w, v' y (ι w) = v y w) ∧ (∀ A ∈ C, A ≠ A0 → A.image ι ∈ C') ∧ A1 ∈ C' ∧ (∀ w, ι w ∉ A1) ∧ Lst v' A1 x'

/-- THE LEAF LEMMA FOR A SYSTEM -/
def LeafN (n : ℕ) : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J] (U U' : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (U' j)] (q : S → ∀ j, U j → EV n) (q' : S → ∀ j, U' j → EV n),
  Gd F q → (∀ j, Smn (fun y => q y j) (fun y => q' y j) ∨ Lf F (fun y => q y j) fun y => q' y j) → Gd F q'

/-! ## Systems over the whole space -/
/-- (7.2) THEOREM R: over R^s each system of cones with one table each and with forms that satisfy (P) is good -/
def RFreeN (n : ℕ) : Prop := ∀ (s : Type) [Fintype s] (J : Type) [Fintype J] (U : J → Type) [∀ j, Fintype (U j)] (q : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n),
  (∀ j, OneT (Cu s) fun y => q y j) → (∀ j, CV (Cu s) (lam j)) → (∀ y, Pp (q y) fun j => lam j y) → Gd (Cu s) q

/-! ## The data and the good system -/
/-- (8.1) THE DATA IN R^d, d = D + 1: the bodies q_j with the tables Z_j in the hyperplanes lam_j = 1; the other bodies are on the side lam_j < 1; the matrix A_j has the mean of the vertices of the body j as its first column and the frame of a vertex flag as the other columns; the family (A_j) is null-homotopic in W_m -/
structure JFD {D : ℕ} {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) {J : Type} (j0 : J) {V Φ : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (Φ j)] (q : S → ∀ j, V j → EV (D + 1)) (m : S → ∀ j, Φ j → EV (D + 1)) (Z : ∀ j, Φ j → V j → Prop)
    (lam : J → S → EV (D + 1)) (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : Prop where
  fam : ∀ j, Fam F (fun y => q y j) (fun y => m y j) (Z j)
  lc : ∀ j, CV F (lam j)
  one : ∀ y j v, lam j y ⬝ᵥ q y j v = 1
  lt : ∀ y i j, i ≠ j → ∀ v, lam i y ⬝ᵥ q y j v < 1
  cor : ∀ j, ∃ v : Fin (D + 1) → V j, CrnX (Fcs (Z j)) v ∧ ∀ y i (k : Fin D), A j y i k.succ = q y j (v k.succ) i - q y j (v 0) i
  mean : ∀ y j, (fun i => A j y i 0) = (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, q y j v
  null : NullWD j0 G A

/-- the form a (1, -lam) of R^(n+1) -/
def lfN {n : ℕ} {S J : Type} (lam : J → S → EV n) (a : J → S → ℝ) (j : J) (y : S) : EV (n + 1) := a j y • up 1 (-lam j y)

/-- (8.1) from the marked lists in R^(D+2) to the data in R^(D+1), and back for an extension -/
def StartN (D : ℕ) : Prop := ∀ (S : Type) [Nonempty S] (F : Set (S → ℝ)) (G : Set (I × S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v, CV F fun y => g y j v) → (∀ y j, FacA D (L j) (g y j)) → NFrMD j0 F G L g →
  ∃ (Φ : J → Type) (_ : ∀ j, Fintype (Φ j)) (q : S → ∀ j, V j → EV (D + 1)) (m : S → ∀ j, Φ j → EV (D + 1)) (Z : ∀ j, Φ j → V j → Prop) (lam : J → S → EV (D + 1)) (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (a : J → S → ℝ) (l : J → S → EV (D + 2)),
    JFD F G j0 q m Z lam A ∧ (∀ j, a j ∈ F) ∧ (∀ j y, 0 < a j y) ∧ (∀ j, CV F (l j)) ∧ (∀ y, PosMD (g y) fun j => l j y) ∧ (ExtN F (lfN lam a) (fun y j v => up 1 (q y j v)) → ExtN F l g)

/-- (8.2) THEOREM G: over a closed basic set, under the null-homotopy, the system is good -/
def ThmGN (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsClosed (Basic E H) → ∀ (J : Type) [Fintype J] (j0 : J) (V Φ : J → Type) [∀ j, Fintype (V j)] [∀ j, Fintype (Φ j)]
  (q : Basic E H → ∀ j, V j → EV (D + 1)) (m : Basic E H → ∀ j, Φ j → EV (D + 1)) (Z : ∀ j, Φ j → V j → Prop) (lam : J → Basic E H → EV (D + 1)) (A : J → Basic E H → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), 2 ≤ Fintype.card J →
  JFD (CD (Basic E H)) (CDT (Basic E H)) j0 q m Z lam A → Gd (CD (Basic E H)) q

/-- (8.3) FROM THE FAN TO THE CONES over polytopes: the cells are the facets, with (*) -/
def FanExtN (n : ℕ) : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J] (U : J → Type) [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (a : J → S → ℝ)
  (W : Type) [Fintype W] [DecidableEq W] (v : S → W → EV n) (C : Finset (Finset W)) (f : S → Finset W → EV n) (c : J → Finset W),
  TFan F v C → PLf F v C f → SC v C f → Mrk C c → CSi v C c → (∀ j, Lst v (c j) fun y => q y j) → (∀ y j, f y (c j) = lam j y) → (∀ y, ∀ A ∈ C, ∀ w ∈ A, 0 < f y A ⬝ᵥ v y w) → (∀ y j u, lam j y ⬝ᵥ q y j u = 1) → (∀ j, a j ∈ F) → (∀ j y, 0 < a j y) →
  ExtN F (lfN lam a) fun y j u => up 1 (q y j u)

/-- THE FAMILY OF CONES: over a closed basic set, a csa family of facet lists with the null-homotopy of Theorem A is the list of marked facets of ONE csa family of cones over (D+1)-polytopes with one table and the property (*) -/
def FanA (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsClosed (Basic E H) → ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v, CV (CD (Basic E H)) fun y => g y j v) → (∀ y j, FacA D (L j) (g y j)) → NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g →
  ∃ l : J → Basic E H → EV (D + 2), (∀ j, CV (CD (Basic E H)) (l j)) ∧ (∀ y, PosMD (g y) fun j => l j y) ∧ ExtN (CD (Basic E H)) l g

end PT4.Dg
