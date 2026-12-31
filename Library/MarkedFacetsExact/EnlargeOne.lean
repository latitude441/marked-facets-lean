/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.EnlargeSlab
public import Library.MarkedFacetsExact.EnlargeSizes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Lemmas 5.1 and 5.2 for one point w.
(1) `Heights` gives a fan with a strictly convex f > 0 that is lam_j on the cell j; P = {f <= 1}. (2) `dual`: the normal fan N(P), with the support function h_P; lam_j is a ray, h_P(lam_j) = 1. (3) `derived` without marked cells: a simplicial refinement with a strictly convex g0. (4) om = w/(lam_j0 . w); om . lam_j0 = 1, om . lam_j < 1. K = 1 + sum (1 + |g0_A|^2), so |g(x)| <= K |x| if e <= 1. c > 0 in the class, below finitely many thresholds divided by K; e = c/3. (5) `CutLemma` for h_P and om, with the sure rays lam_j and the error e: a refinement, h >= max(h_P, om), h <= max + e|x|, h(lam_j) = 1, and g with |g - g0| <= e|x|. (6) p = h + c g is strictly convex: at old walls bend >= (c/2 - e) bend(g0) > 0, at new walls c bend(g) > 0; p > 0 since |x| <= R h_P(x) and c K R <= 1/2. (7) The new system: the cell j is the set of the forms p_A, A a new cell at the ray lam_j. By `dual` for p these are cells of one fan with a strictly convex function; two rays lam_i, lam_j are in no common new cell, since the old cells i, j have no common ray. (8) Slabs: `slab_rf` for N(P) and the new fan at lam_j. (9) Inner points: if m >= 0 on the new cell j, then m . z >= -c K |m| for each vertex z of the facet j of P, and for z = om if j = j0 (go from lam_j in the direction -m, `near`); then `ins_thr`. (10) Positive forms: each p_A, A at lam_j, satisfies the conditions of `pos_thr` with the vertices of P and om.

Notes on the statements. The class F is each `FunCls`. The new system is a list of cones with forms p_A; its size is not given, as in `Enlarge`. The order of the choices is K, then c, then e, so no number depends on itself.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `zp`: the points of the hull: the vertices of the polytope f <= 1, and the new point
* `ac`: the points in the facet j
-/

/-! # Marked facets exact: enlarge one

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

section

variable {S : Type} {F : Set (S → ℝ)}

/-- the points of the hull: the vertices of the polytope f <= 1, and the new point -/
noncomputable def zp {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (v : S → W → EV n) (C : Finset (Finset W)) (f : S → Finset W → EV n) (ω : S → EV n) : Option {r // Us C r} → S → EV n
  | none => ω
  | some r => fun y => ux v C f y r.1

/-- the points in the facet j -/
def ac {W J : Type} [Fintype W] [DecidableEq W] (C : Finset (Finset W)) (c : J → Finset W) (j0 j : J) : Option {r // Us C r} → Prop
  | none => j = j0
  | some r => r.1 ∈ c j

end

end PT4.Cg
