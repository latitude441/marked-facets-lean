/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DisjointFacesFree.Definitions
public import Library.MarkedFacetsExact.FanToPolytopes
public import Library.MarkedFacetsExact.GoodSystem
public import Library.MarkedFacetsExact.StartData
public import Library.MarkedFacetsExact.StepProduct
public import Library.MarkedFacetsExact.Heights
public import Library.MarkedFacetsExact.LeafOneCell
public import Library.MarkedFacetsExact.FreeSystem
public import Library.MarkedFacetsExact.Approximation
public import Library.MarkedFacetsExact.Enlarge
public import Library.FacetsJointBounded.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Separate marked faces in every dimension d = D + 1: the definitions and the two statements.
R^5, 4 x 4 and dimension 3 of the definitions for 4-polytopes are replaced by EV (D+2), (D+1) x (D+1) and D. `FacA a L g`: g lists the vertices of an a-polytope in R^(D+2), L is its face list. `CrnX L v`: a corner (vertex flag v_0, .., v_a), it has no fixed dimension.

Notes on the statements. The columns: the first column of the matrix of the face j is c_j - p, the others are v_k - v_0. In Theorem A the matrices have the size d x d = (D+1) x (D+1), not (d-1) x (d-1).
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `JointMD`: the marked vertices of w are the vectors g up to ONE linear bijection and positive factors
* `PosMD`: POSITION: l_j is 0 on the list j and > 0 on the other lists
* `SameJD`: the same joint class
* `MkdD`: pairwise disjoint marked faces of the dimensions dm j of a (D+1)-polytope
* `RealizedXD`: the family is realized with marked faces of the dimensions dm j
* `RealizedMD`: the family is realized with marked facets
* `InXD`: the space X(dm): columns independent, first columns pairwise not positive multiples
* `sgD`: sigma, the sum of the forms
* `ctD`: c_j: the mean of the vertices of the list j on sigma = 1
* `pD`: p: the mean of the c_j
* `mXD`: the partial frame of the list j: c_j - p; v_1 - v_0, .., v_a - v_0
* `NAtD`: (N) at one choice of forms and corners: the coordinates of the partial frames in ONE basis r of sigma = 0 are joined to ONE constant list
* `NullWD`: A is joined to ONE constant list by a homotopy in W_m, the lists of invertible (D+1) x (D+1) matrices with B_j0 = 1 and first columns pairwise not positive multiples
* `NFrAt`: the joint frame map of facet lists, at one choice of forms and corners, is null-homotopic in W_m
* `NFrMD`: the condition of Theorem A
* `NFrMAD`: the condition of Theorem A for EVERY choice of the forms and of the corners
* `TheoremA`: **THEOREM A, dimension d = D + 1**: m >= 2 marked FACETS, g itself regular
* `TheoremAEvery`: the last sentence of Theorem A: if the family is realized, the condition holds for every choice
* `OnlyIfA`: the halves "only if"
-/

/-! # Marked faces every dim: definitions

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dw

open PT4.Dm PT4.Fp PT4.Jf unitInterval

open PT4.Jc (IsModel)

open PT4.Mx (CrnX)

open PT4.Dma.C1 (nr)

open PT4.Noc (FacA)

open PT4Fin (Eh hom)

variable {D : ℕ} {J : Type} {V : J → Type}

/-- the marked vertices of w are the vectors g up to ONE linear bijection and positive factors -/
def JointMD {U : Type} (g : ∀ j, V j → EV (D + 2)) (w : U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (hom w (e j v)) = k j v • g j v

/-- POSITION: l_j is 0 on the list j and > 0 on the other lists -/
structure PosMD (g : ∀ j, V j → EV (D + 2)) (l : J → EV (D + 2)) : Prop where
  z : ∀ j v, l j ⬝ᵥ g j v = 0
  p : ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ g j v

/-- the same joint class -/
def SameJD (g h : ∀ j, V j → EV (D + 2)) : Prop := ∃ (T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (g j v) = k j v • h j v

/-- pairwise disjoint marked faces of the dimensions dm j of a (D+1)-polytope -/
structure MkdD {U : Type} (P : U → Fin (D + 1) → ℝ) (dm : J → ℕ) (e : ∀ j, V j → U) : Prop where
  inj : ∀ j, Function.Injective (e j)
  dis : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v'
  fac : ∀ j, PU6.IsFace P (Set.range (e j))
  rk : ∀ j, finrank ℝ (Submodule.span ℝ (Set.range fun v => hom P (e j v))) = dm j + 1

/-- the family is realized with marked faces of the dimensions dm j -/
def RealizedXD {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : Basic E H → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ y, MkdD (Q y) dm e) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointMD (g (Θ (PT4.G.cl w))) w.1 e

/-- the family is realized with marked facets -/
def RealizedMD {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ y j, PT4Fin.IsFacet (Q y) (Set.range (e j))) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointMD (g (Θ (PT4.G.cl w))) w.1 e

/-- the space X(dm): columns independent, first columns pairwise not positive multiples -/
def InXD {dm : J → ℕ} (A : ∀ j, Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ) : Prop :=
  (∀ j, LinearIndependent ℝ fun n a => A j a n) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => A i a 0) ≠ t • fun a => A j a 0

section

variable [Fintype J] [∀ j, Fintype (V j)]

/-- sigma, the sum of the forms -/
def sgD (l : J → EV (D + 2)) : EV (D + 2) := ∑ j, l j

/-- c_j: the mean of the vertices of the list j on sigma = 1 -/
noncomputable def ctD (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (j : J) : EV (D + 2) := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, nr (sgD l) (g j) v

/-- p: the mean of the c_j -/
noncomputable def pD (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) : EV (D + 2) := (Fintype.card J : ℝ)⁻¹ • ∑ j, ctD l g j

/-- the partial frame of the list j: c_j - p; v_1 - v_0, .., v_a - v_0 -/
noncomputable def mXD {dm : J → ℕ} (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (v : ∀ j, Fin (dm j + 1) → V j) (j : J) : Fin (dm j + 1) → EV (D + 2) :=
  Fin.cons (ctD l g j - pD l g) fun i : Fin (dm j) => nr (sgD l) (g j) (v j i.succ) - nr (sgD l) (g j) (v j 0)

/-- (N) at one choice of forms and corners: the coordinates of the partial frames in ONE basis r of sigma = 0 are joined to ONE constant list -/
def NAtD {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) {dm : J → ℕ} (g : S → ∀ j, V j → EV (D + 2)) (l : J → S → EV (D + 2)) (v : ∀ j, Fin (dm j + 1) → V j) : Prop :=
  ∃ (r : S → Fin (D + 1) → EV (D + 2)) (A : ∀ j, S → Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ), (∀ k a, (fun y => r y k a) ∈ F) ∧ (∀ y, LinearIndependent ℝ (r y)) ∧ (∀ y k, sgD (fun j => l j y) ⬝ᵥ r y k = 0) ∧
    (∀ y j n, mXD (fun j => l j y) (g y) v j n = ∑ k, A j y k n • r y k) ∧
    ∃ (K : ∀ j, Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ) (H : ∀ j, I × S → Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ), (∀ j a n, (fun z => H j z a n) ∈ G) ∧ (∀ z, InXD fun j => H j z) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

/-- A is joined to ONE constant list by a homotopy in W_m, the lists of invertible (D+1) x (D+1) matrices with B_j0 = 1 and first columns pairwise not positive multiples -/
def NullWD {S : Type} (j0 : J) (G : Set (I × S → ℝ)) (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : Prop :=
  ∃ (K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (H : J → I × S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), (∀ j a b, (fun x => H j x a b) ∈ G) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

/-- the joint frame map of facet lists, at one choice of forms and corners, is null-homotopic in W_m -/
def NFrAt {S : Type} (j0 : J) (G : Set (I × S → ℝ)) (g : S → ∀ j, V j → EV (D + 2)) (l : J → S → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j) : Prop :=
  ∃ A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ y j n, mXD (dm := fun _ => D) (fun j => l j y) (g y) v j n = ∑ i, A j y i n • mXD (dm := fun _ => D) (fun j => l j y) (g y) v j0 i) ∧ NullWD j0 G A

/-- the condition of Theorem A -/
def NFrMD {S : Type} (j0 : J) (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (l : J → S → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j), (∀ j i, (fun y => l j y i) ∈ F) ∧ (∀ y, PosMD (g y) fun j => l j y) ∧ (∀ j, CrnX (L j) (v j)) ∧ NFrAt j0 G g l v

/-- the condition of Theorem A for EVERY choice of the forms and of the corners -/
def NFrMAD {S : Type} (j0 : J) (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV (D + 2)) : Prop :=
  ∀ (l : J → S → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j), (∀ j i, (fun y => l j y i) ∈ F) → (∀ y, PosMD (g y) fun j => l j y) → (∀ j, CrnX (L j) (v j)) → NFrAt j0 G g l v

end

/-- **THEOREM A, dimension d = D + 1**: m >= 2 marked FACETS, g itself regular -/
def TheoremA (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (RealizedMD E H L g ↔ (∀ y j, FacA D (L j) (g y j)) ∧ NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g)

/-- the last sentence of Theorem A: if the family is realized, the condition holds for every choice -/
def TheoremAEvery (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → RealizedMD E H L g → NFrMAD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g

/-- the halves "only if" -/
def OnlyIfA (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → RealizedMD E H L g → (∀ y j, FacA D (L j) (g y j)) ∧ NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g

end PT4.Dw
