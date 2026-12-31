/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.OnlyIf
public import Library.MarkedFacesEveryDim.RealizedEnd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions, and the half "realized implies a table" (`table_of_realized`): take the realization Q_y itself in the last clause of `RealizedT`. Its class goes to y, so its marked vertices have the joint class g_y.

=== STATEMENTS
Data: a finite set M of names of marked vertices; a non-empty family of subsets B_j of M (j in J) that covers M; numbers a_j; lists L_j of subsets of B_j; a non-empty basic set S; for each y in S a list g_y of vectors of R^(d+1), one for each name in M. The B_j may meet in any way.
* `MkT P B a L e`: the d-polytope P CONTAINS THE FIGURE. e gives distinct vertices of P to the names; for each j the vertices e(B_j) are the vertices of a face of P, of dimension a_j, and L_j is the list of the faces of P inside it.
* `JointT g w e`: ONE linear bijection carries the vectors (1, vertex) of the marked vertices of w to positive multiples of the vectors g.
* `TableT`, sentence (2): over a model of S there is a family Q_y of d-polytopes, y in S, with one face lattice and with regular vertices, that contains the figure, and the marked vertices of Q_y have the joint class g_y.
* `RealizedT N`, sentence (1): there is such a family Q_y with more than N vertices so that, moreover, for each y0 the space of ALL realizations of Q_y0 modulo projective maps is S: a homeomorphism Theta to S, which over the model is biregular; the class of Q_y goes to y; and in EVERY realization w of the class y the marked vertices have the joint class g_y.
* `outT P B e`: the boundary of P without the marked faces. `FreeT P B e`: (U1) this set is connected and not empty; (U2) each marked vertex is in its closure (no marked vertex is an inner point of the union of the marked faces in the boundary).
* THE STATEMENT `TouchThm D`: (a) RealizedT N implies TableT, for every figure; (b) if one polytope Q_y of a table satisfies FreeT, then RealizedT N holds for every N; (c) so if every polytope that contains the figure satisfies FreeT, then TableT <=> RealizedT N, for each N.

=== FIDELITY
(i) d = D + 1 and D >= 3. (ii) S = `Basic E H`: the real solutions of finitely many polynomial equations and strict inequalities over Q; it can be unbounded, not closed, not connected. It is not empty. (iii) Model: a basic set S' and a homeomorphism S' -> S with regular coordinates (`IsModel`). (iv) No condition on g is asked: `TableT` forces each list g_y|B_j to be, up to positive factors, the vertex list of an a_j-polytope. (v) (U1), (U2) are in topological words, not on names. (vi) The vertices of Q_y are regular over a model. No published theorem is a hypothesis.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Tou
open PT4.Dm PT4.Fp
open PT4.Jc (IsModel)
open PT4Fin (Eh hom)

variable {D : ℕ} {M J : Type}

/-- the polytope P contains the figure (B, a, L), the marked vertices are e -/
structure MkT {U : Type} (P : U → Fin (D + 1) → ℝ) (B : J → Set M) (a : J → ℕ) (L : ∀ j, Set (Set (B j))) (e : M → U) : Prop where
  inj : Function.Injective e
  fac : ∀ j, PU6.IsFace P (e '' B j)
  rk : ∀ j, finrank ℝ (Submodule.span ℝ (Set.range fun v : B j => hom P (e v))) = a j + 1
  ls : ∀ j (Z : Set (B j)), PU6.IsFace P ((fun v : B j => e v) '' Z) ↔ Z ∈ L j

/-- the marked vertices of w are the vectors g up to ONE linear bijection and positive factors -/
def JointT {U : Type} (g : M → EV (D + 2)) (w : U → Fin (D + 1) → ℝ) (e : M → U) : Prop :=
  ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : M → ℝ), ∀ m, 0 < c m ∧ T (hom w (e m)) = c m • g m

/-- one table of polytopes over the model θ of S; it contains the figure -/
structure TabT {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)} (θ : Basic E' H' ≃ₜ Basic E H) (B : J → Set M) (a : J → ℕ) (L : ∀ j, Set (Set (B j)))
    {U : Type} (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : M → U) : Prop where
  mod : IsModel E H E' H' θ
  reg : ∀ u k, Reg E' H' fun y => Q (θ y) u k
  pol : ∀ y, PU6.IsPolytope (Q y)
  cmb : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)
  fig : ∀ y, MkT (Q y) B a L e

/-- sentence (2) -/
def TableT {s : Type} (E H : Finset (MvPolynomial s ℚ)) (B : J → Set M) (a : J → ℕ) (L : ∀ j, Set (Set (B j))) (g : Basic E H → M → EV (D + 2)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : M → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    TabT θ B a L Q e ∧ ∀ y, JointT (g y) (Q y) e

/-- sentence (1), with more than N vertices -/
def RealizedT (N : ℕ) {s : Type} (E H : Finset (MvPolynomial s ℚ)) (B : J → Set M) (a : J → ℕ) (L : ∀ j, Set (Set (B j))) (g : Basic E H → M → EV (D + 2)) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : M → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    TabT θ B a L Q e ∧ N < Fintype.card U ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointT (g (Θ (PT4.G.cl w))) w.1 e

/-- the boundary of P without the marked faces -/
def outT {U : Type} (P : U → Fin (D + 1) → ℝ) (B : J → Set M) (e : M → U) : Set (Fin (D + 1) → ℝ) :=
  frontier (convexHull ℝ (Set.range P)) \ ⋃ j, convexHull ℝ (P '' (e '' B j))

/-- (U1): the boundary without the marked faces is connected and not empty; (U2): each marked vertex is in its closure -/
def FreeT {U : Type} (P : U → Fin (D + 1) → ℝ) (B : J → Set M) (e : M → U) : Prop := IsConnected (outT P B e) ∧ ∀ m, P (e m) ∈ _root_.closure (outT P B e)

/-- (a), (b), (c) of the head comment -/
def TouchThm (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (M J : Type) [Fintype M] [Nonempty J] (B : J → Set M) (a : J → ℕ) (L : ∀ j, Set (Set (B j))) (g : Basic E H → M → EV (D + 2)), (∀ m, ∃ j, m ∈ B j) →
    (∀ N, RealizedT N E H B a L g → TableT E H B a L g) ∧
    (∀ (U : Type) [Fintype U] (Q : Basic E H → U → Fin (D + 1) → ℝ) (e : M → U) (s' : Type) [Fintype s'] (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
      TabT θ B a L Q e → (∀ y, JointT (g y) (Q y) e) → (∃ y, FreeT (Q y) B e) → ∀ N, RealizedT N E H B a L g) ∧
    ((∀ (U : Type) [Fintype U] (P : U → Fin (D + 1) → ℝ) (e : M → U), PU6.IsPolytope P → MkT P B a L e → FreeT P B e) → ∀ N, (RealizedT N E H B a L g ↔ TableT E H B a L g))

/-- (a): the class space clause at the realization Q_y itself -/
theorem table_of_realized {N : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {B : J → Set M} {a : J → ℕ} {L : ∀ j, Set (Set (B j))} {g : Basic E H → M → EV (D + 2)} (R : RealizedT N E H B a L g) : TableT E H B a L g := by
  obtain ⟨U, fU, Q, e, s', fs, E', H', θ, T, -, K⟩ := R
  refine ⟨U, fU, Q, e, s', fs, E', H', θ, T, fun y => ?_⟩
  obtain ⟨Θ, -, t1, t2⟩ := K y
  let w : PT4.G.Real (Q y) := ⟨Q y, T.pol y, T.cmb y y⟩
  have := t2 w
  rwa [(t1 w y).2 (PT4.G.proj_refl _)] at this

end PT4.Tou
