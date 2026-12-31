/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Tops
public import Library.DisjointFacesFree.SharpBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

The unmarked vertices are connected.
(onf) Two unmarked vertices of one facet f: f meets only F_j, so the vertices of f with q_j > 0 are its unmarked vertices; they are connected inside f (`conn_in`). (ngh) Let [v, w], [v', w'] be edges with v, v' in F_j and w, w' not. Cut F_j off by q_j >= eps: the new facet is a polytope and its vertices are these edges, so there is a path of its edges; each edge of the new facet is on one more facet, which is a facet f of P with both edges [v, w], [v', w'], so w, w' are connected by (onf). (con) Go along a path of P from u to u'. A part of the path in F_j is replaced by (ngh).

Notes on the statements. P need not be simple. No cited theorem.

=== STATEMENTS
* ef : An edge is on two facets
-/

/-! # Disjoint faces free: all connected

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Noc

open PT4.Dm PT4.Jq PT4.Dma.C1

open PT4.Fac (On Ed EW eZ ex cp cm CutAt Sgn cut_pol' e_tab cp_dot conn_in StepIn US sepV)

/-- an edge is on two facets -/
theorem ef {n : ℕ} (hn : 4 ≤ n) {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {v w : W} (e : Ed Z v w) (f0 : Φ) : ∃ f, f ≠ f0 ∧ Z f v ∧ Z f w := by
  by_contra no; push Not at no
  refine few P f0 (k := 2) (by omega) ![v, w] fun u hu => ?_
  rcases e.2 u fun f a b => by
    by_cases q : f = f0
    · subst q; exact (tb _ _).1 hu
    · exact (no f q a b).elim with q | q
  exacts [⟨0, q⟩, ⟨1, q⟩]

section

variable {n : ℕ} {W Φ K : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} {mk : K → W → Prop} {q : K → EV n}

abbrev Mk1 (mk : K → W → Prop) (w : W) : Prop := ∃ k, mk k w

theorem onf1 (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j) {f : Φ} {w w' : W} (h : Z f w) (h' : Z f w') (m : ¬ Mk1 mk w) (m' : ¬ Mk1 mk w') : Relation.ReflTransGen (US Z (Mk1 mk)) w w' := by
  obtain ⟨j, hj⟩ := bl f
  have pos : ∀ {u}, ¬ Mk1 mk u → 0 < q j ⬝ᵥ x u := fun {u} hu => lt_of_le_of_ne (q0 j u).1 fun e => hu ⟨j, (q0 j u).2.1 e.symm⟩
  have um : ∀ {u}, On Z {f} u → 0 < q j ⬝ᵥ x u → ¬ Mk1 mk u := fun {u} a b ⟨k, hk⟩ => by
    have := hj k u (a f rfl) hk; subst this; exact b.ne' ((q0 _ u).2.2 hk)
  have key := conn_in P tb {f} (q j) (v := w) (w := w') (by rintro _ rfl; exact h) (by rintro _ rfl; exact h') (pos m) (pos m')
  have up : ∀ u, Relation.ReflTransGen (StepIn x Z {f} (q j)) w u → Relation.ReflTransGen (US Z (Mk1 mk)) w u := fun u k => by
    induction k with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail ⟨um s.2.1.1 s.2.1.2, um s.2.2.1 s.2.2.2, s.1⟩
  exact up _ key

theorem uq (hn : 4 ≤ n) (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j) {j : K} {v w : W} (e : Ed Z v w) (hv : mk j v) (hw : ¬ mk j w) : ¬ Mk1 mk w := fun ⟨k, hk⟩ => by
  obtain ⟨f0, -⟩ := sepV P tb e.1
  obtain ⟨f, -, a, b⟩ := ef hn P tb e f0
  obtain ⟨i, hi⟩ := bl f
  rw [hi k w b hk, ← hi j v a hv] at hk
  exact hw hk

end

end PT4.Noc
