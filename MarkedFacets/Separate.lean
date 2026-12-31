/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockSteps
public import MarkedFacets.LargeLayout
public import MarkedFacets.VertexCounts
public import MarkedFacets.VertexCountsNearStars
public import MarkedFacets.VertexCountsPrintedLock

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the numbered theorems, corollaries and steps of the paper Universality for projective realization spaces of polytopes and the joint position of marked facets that have a proof here.

Each theorem of this file is one use of the theorem with the same content in the library, and the statement is a copy of the one there. The hand proofs stand in the library files, at the head of the file or beside the theorem. So this file has no argument of its own. The three theorems are in a file of their own, because their library file cannot be imported together with the others. The file LargeLayout.lean (Definition A.1 and Proposition A.2) has the same limit, and so has the file VertexCounts.lean (Theorem K and Proposition A.3) with VertexCountsNearStars.lean (the first claim of Proposition A.3 (ii)). So they are imported here and not with the others.

=== STATEMENTS
* st_lock : Step A.i. The printed statement (the correspondence file has the differences): For each host system there are a point $y'\in S$ and a linear bijection $\hat\Psi\colon\mathcal P_r\to \mathcal G$ such that $\hat\Psi(a)$ is a positive multiple of $a^*$ for each side $a$, each $a\in\mathcal H(y')$ and each $a=s_i,1-s_i$, and such that $F_{\sigma,J}\circ\hat\Psi$ is a positive multiple of $\mathrm{ev}_{\sigma,J}$, for the cells of $y'$, for all valid $(\sigma,J)$.
* st_integers_host : Step A.j. The printed statement (the correspondence file has the differences): There are affine bijections of the two planes that take $a_k$ to $\mathrm{pt}(k)$ for $0\le k\le\ell_0$ and $b_k$ to $\mathrm{pt}(k)$ for $0\le k\le M$.
* st_arith : Step A.k. The printed statement (the correspondence file has the differences): There is a point $y'\in S$ such that $A'$ is the polygon of the columns for $y'$, name by name.
-/

/-!
# Universality for projective realization spaces of polytopes and the joint position of marked facets: the numbered statements

The statements of the paper that have a proof in Lean. A statement with several parts can be several theorems. Each proof is one use of the theorem of the same name in
`Library/`, and the statement is a copy of the one there. `CLAIMS.tsv` lists the printed numbers, and `CORRESPONDENCE.md` compares each statement with the printed text.
-/

namespace MarkedFacets

section
open Module
open PaperM
open PT4.Dim (Base F5 FF Ix TL)
open PT4.Dim.K (Mx plane ok_valid)
open PT4.Red (Poly T)
open PT4.Arith (mm col pt Ell Ix0)
open PT4.Per (XF)
open PT4.Gf (ES)
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
  {g : Ix (nP E Wn H N) (mm (Mp I K R Wn H)) (capN E Wn H N) r Λu → G} {F : ZMod (nP E Wn H N) → ZMod (mm (Mp I K R Wn H)) → Finset (Fin r) → Dual ℝ G}

/-- **Step A.i.** -/
theorem st_lock (h : HostInput E x vm mw H) (L : Y → Λu → FF r) (c1 : ∀ y, (PB E x vm mw H N y).C1 (L y))
    (c2 : ∀ y, C2W (Np I K R H N) (Mp I K R Wn H) (colP E x vm mw H N) (capP E x vm mw H N) (kz I K R H) (bz I K R Wn H) H (L y) y)
    (hv : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → (PB E x vm mw H N y').valid (L y') t c S)
    (hz : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → ∀ i, TL ((PB E x vm mw H N y).A t c) S (L y i) = 0 → TL ((PB E x vm mw H N y').A t c) S (L y' i) = 0)
    (y : Y) (hS : (PB E x vm mw H N y).GSys (L y) g F) :
    ∃ (y' : Y) (Ψ : FF r ≃ₗ[ℝ] G), (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Ψ ((PB E x vm mw H N y').vec (L y') i) = k • g i) ∧
      ∀ t c S, (PB E x vm mw H N y).valid (L y) t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Ψ e) = k * TL ((PB E x vm mw H N y').A t c) S e :=
  PaperM.st_lock h L c1 c2 hv hz y hS

end

section
open Module
open PaperM
open PT4.Dim (Base F5 FF Ix TL)
open PT4.Dim.K (Mx plane ok_valid)
open PT4.Red (Poly T)
open PT4.Arith (mm col pt Ell Ix0)
open PT4.Per (XF)
open PT4.Gf (ES)
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
  {g : Ix (nP E Wn H N) (mm (Mp I K R Wn H)) (capN E Wn H N) r Λu → G} {F : ZMod (nP E Wn H N) → ZMod (mm (Mp I K R Wn H)) → Finset (Fin r) → Dual ℝ G}

/-- **Step A.j.** -/
theorem st_integers_host (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F) :
    (∃ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ) ∧
    ∀ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ → ∃ α β : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      (∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → α (a t) = ((k : ℝ), (k : ℝ) ^ 2)) ∧ ∀ c, β (b c) = ((c.val : ℝ), (c.val : ℝ) ^ 2) :=
  PaperM.st_integers_host h y c1 hS

end

section
open Module
open PaperM
open PT4.Dim (Base F5 FF Ix TL)
open PT4.Dim.K (Mx plane ok_valid)
open PT4.Red (Poly T)
open PT4.Arith (mm col pt Ell Ix0)
open PT4.Per (XF)
open PT4.Gf (ES)
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}
variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
  {g : Ix (nP E Wn H N) (mm (Mp I K R Wn H)) (capN E Wn H N) r Λu → G} {F : ZMod (nP E Wn H N) → ZMod (mm (Mp I K R Wn H)) → Finset (Fin r) → Dual ℝ G}

/-- **Step A.k.** -/
theorem st_arith (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F)
    {a : ZMod (nP E Wn H N) → ℝ × ℝ} {b : ZMod (mm (Mp I K R Wn H)) → ℝ × ℝ} {Φ : Mx g ≃ₗ[ℝ] (Fin 5 → ℝ)} (P : Pres (PB E x vm mw H N y) (FV g F) a b Φ)
    (ha : ∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → a t = pt (k : ℝ)) (hb : ∀ c, b c = pt (c.val : ℝ)) :
    ∃ y' : Y, ∀ t, a t = pt (col (Np I K R H N) (XF (colP E x vm mw H N y')) t.val) :=
  PaperM.st_arith h y c1 hS P ha hb

end

end MarkedFacets
