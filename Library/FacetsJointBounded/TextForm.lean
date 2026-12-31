/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Enough

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The form of the text: a bounded family, any semialgebraic null-homotopy, with the published retraction.
D(z) = the product of all det z_j and all phi(z_i, z_j), i ≠ j, phi(A, B) = |(b.b) a - (a.b) b|^2 + min(a.b, 0)^2 for the first columns a, b. D(z) ≠ 0 if and only if z is in W_m (`D_iff`, from `ray_iff`). So Y = {(z, u) : z_(j0) = 1, u D(z) = 1} is a closed definable set, a closed model of the part z_(j0) = 1 of W_m. `Retract` for Y gives r and h_q. The part |.| <= r of Y is compact. The matrices of the systems of K0 are a compact set, because they are continuous functions on K0 (`A_ex`, `A_uniq`). The new homotopy: H'(t, y) = h_(q(t))(H(p(t), y)) with p(t) = min(2t, 1), q(t) = min(1, 2 - 2t). For t <= 1/2 it is h_1 of something, so in the part |.| <= r; for t >= 1/2 it is h_(q(t))(A y), in the compact image of [0,1] x K0. At t = 0 it is constant, at t = 1 it is A.

=== STATEMENTS
* BndT : The family is bounded (a compact set K0 of systems in position with the face lists L; explicit linear maps and factors take each member into K0), and the joint frame map A satisfies `NullW` with a continuous semialgebraic homotopy; nothing is asked about the size of the homotopy.
* IfBT : S any non-empty basic set, g regular, `BndT`: realized.
-/

/-! # Facets joint bounded: text form

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- the data of a bounded family, without a homotopy -/
structure BndS {S : Type} (F : Set (S → ℝ)) (j0 : J) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) (l : J → S → EV 5) (a b c d : ∀ j, V j) (B B' : ∀ j, Ft (L j)) (A : J → S → M4)
    (P R : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) (K0 : Set ((∀ j, V j → EV 5) × (J → EV 5))) : Prop where
  lF : ∀ j, CV F (l j)
  pos : ∀ y, PosM (g y) fun j => l j y
  cor : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)
  rel : ∀ y j n, mM (fun j => l j y) (g y) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (g y) a b c d j0 i
  pF : ∀ i n, (fun y => P y i n) ∈ F
  rF : ∀ i n, (fun y => R y i n) ∈ F
  rp : ∀ y, R y * P y = 1
  kF : ∀ j v, (fun y => k y j v) ∈ F
  k0 : ∀ y j v, 0 < k y j v
  cK : IsCompact K0
  sK : ∀ x ∈ K0, PosM x.1 x.2 ∧ ∀ j, Fac3 (L j) (x.1 j)
  mK : ∀ y, (fun j v => k y j v • (P y *ᵥ g y j v), fun j => l j y ᵥ* R y) ∈ K0

/-- the family is bounded and its joint frame map is null-homotopic in W_m, semialgebraic -/
def BndT {s : Type} {E H : Finset (MvPolynomial s ℚ)} (j0 : J) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ l a b c d B B' A P R k K0, BndS {f | Expl E H f} j0 L g l a b c d B B' A P R k K0 ∧ NullW j0 (CsG (Basic E H)) A

end

/-- **THEOREM 2(b), k BOUNDED**, the form of the text -/
def IfBT : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → BndT j0 L g → RealizedM E H L g

end PT4.JqBd
