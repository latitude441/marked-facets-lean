/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Parts
public import Library.FacetAllDim.Flower
public import Library.FacetAllDim.Lay
public import Library.FacetAllDim.Put

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

THEOREM A FOR EVERY DIMENSION d >= 4, and its strong form (neighbours prescribed, locked outside the facet).

The parts, each with its hand proof in its own file: the flower and the first caps with their pins; the steep caps and the linking caps; the place in a base host; the Host Lemma; polarity and the end.

2. The proof as Lean uses it.

d = 4 + r. FF r = the affine functions a0 + a1 x + a2 X + a3 z + a4 Z + sum b_j s_j. T(y) = value at the point y.

1. HOST LEMMA. A base (two polygons, caps C_T, a set OK of cells) with the facts (1.2), (B2), (B3), and a family C2 with (C1): positive at all OK cells at all corners, and (C2): two linking caps for each s_j. Then each system for the valid cells at the corners is a linear image of the vectors, up to positive factors.
2. BASE WITH A WINDOW. The window theorem is used with a GHOST CAP x^2 + z^2 - (2q+2)^2, moved to the centre of the window. OK = the cells valid for the system with the ghost cap; so OK avoids the window. The ghost cap is not a vector of the base. (B3) holds without it, because condition (I4) holds from the other caps alone.
3. FLOWER AND PINS (l-dflo). A linear isomorphism J carries h to a point q0 and each g_R to a point q_R, all inner points of KK_r. The first caps: J(f_i), and for each R one cap that is 0 at q_R and positive at q0 and at the other q_R'. Each first cap has d pins on the boundary of KK_r where it is 0 and all other first caps are positive; the pins of a cap determine it. The columns (type 1) and rows (type 2) of all pins are rational and different.
4. STEEP CAPS AND LINKING CAPS (l-dlay). For each pin r + 2 steep caps that are 0 at it; each is known from cells at corners; with the two sides at the column (row) they determine the pin. Linking caps: (x-m)^2 + z^2 - 4 + 3 s_j, two integers m for each j.
5. The substitution x = (x' - b)/N, z = (z' - k)/N, N a multiple of all denominators of the rows and large. An inner point is a convex combination of points of the parabola over the columns j, j+1, -q, q of the window when N^2 (X - x^2) > 1/4; so all base vectors are positive there. Order of recovery without the form of q0: linking and steep caps from cells; pins from sides and steep caps; first caps from their pins.
6. POLARITY AND THE END (l-dpol). The vectors are the vertices of a d-polytope, its facets are the zero sets of the vertex forms; the Host Lemma and the order of recovery give "locked outside the facet"; every algebraic polytope has an algebraic flower.
7.

- Rows of the base host are integers (source: also prescribed algebraic rows). So the rows of all cells and of the pins of type 2 must be rational. The proof of l-dflo and l-dlay gives this.
- One layer of steep caps in place of the fibre pins and petals.
- A convex combination of four columns in place of "the mesh goes to 0" in (6.1).

AA = the field of the real algebraic numbers. A polytope is ALGEBRAIC if it is projectively equivalent to one with vertices over AA. Let P be a d-polytope, e a list of its vertices and G a polytope with a list of its vertices. "e IS THE FACE G IN EVERY REALIZATION" means: in each realization P* of the face lattice of P the vertices with the names e are exactly the vertices of a face of P*, and a linear bijection carries the ray of each vertex vector of G to the ray of the vertex vector of P* with the same name.

THEOREM A. Let d >= 4 and let G be a (d-1)-polytope that is algebraic. There is a projectively unique d-polytope P with a facet that is G in every realization of P. More exactly (LOCKS): the hyperplanes of the neighbours of the facet G can be prescribed too (any algebraic flower, (1.4)), and P is rigid also without the hyperplane of G. (G can have moduli. The smallest case that is not already covered by d = 4 is d = 5, G a simplicial 4-polytope with 7 vertices; it has 4 moduli.) THEOREM 4 (locks). Let (h_i; F_i; g_(i,R)), i = 1..N, be algebraic flowers in spaces E_i of dimension d+1, d >= 4. There are a d-polytope P over AA in a space E and linear isomorphisms J_i : E_i -> E with
(a) for each i the vectors J_i(f), f in F_i, are, up to positive factors, the vertex vectors of a facet of P with the form h_i o J_i^(-1) >= 0 on P; these N facets have pairwise no common vertex; (b) the second facet of P at the ridge J_i(R) has the form g_(i,R) o J_i^(-1);
(c) P is locked outside each subset of these N facets; (d) the forms of all other facets have rank d at each vertex of P, and they span the dual space. Theorem A follows (N = 1). For N = 1 write h, F, g_R, J. We work first with KK_r in place of a polytope: fibre points of ALL real cells are allowed. All numbers are chosen in AA; this is possible, because each choice is one from an open semialgebraic set over AA, or a root. PROOF OF THEOREM A. G is projectively equivalent to a polytope over AA. Let F be its vertex vectors, in the hyperplane ker h of a space E of dimension d+1, and choose any g_R over AA. Theorem 4 gives P. In a realization P* the isomorphism Phi of (1.5) carries the facet T(q0) of P, that is J(F), to the facet of P* with the same names.

Notes on the statements. `theoremADim : TheoremADim` : for every d >= 4 and every (d-1)-polytope G (a finite family of points in ℝ^(d-1) that affinely spans and is convexly independent) that is projectively equivalent, vertex by vertex, to one with real algebraic coordinates, there is a projectively unique d-polytope v and an injection e of the vertices of G such that range e is a facet of v and, in each polytope that is combinatorially equivalent to v, this facet is projectively equivalent to G by the same names. No hypothesis is left, no cited theorem. `theoremALock` is the strong form.

=== STATEMENTS
* theoremADim, parts : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0; a facet is a maximal face that is not the whole polytope. A bijection of the vertex names of two d-polytopes that carries faces to faces in both directions is an isomorphism of the face lattices. The polytopes are projectively equivalent by this bijection if a linear isomorphism of R x R^d carries each (1,v_i) to a POSITIVE multiple of (1,w_i') (a projective map that is defined on the whole polytope). v is projectively unique if every d-polytope with the faces of v, by any bijection, is projectively equivalent to v by this bijection. A realization of v is a d-polytope with the names and the faces of v; a class of v is a class of realizations up to projective maps with names. Algebraic = algebraic over Q. (1) THE FORCED FACET IN EVERY DIMENSION (`theoremADim`, with the definitions `TheoremADim`, `TheoremA d`, `AlgPoly`). Let d >= 4 and let G be a (d-1)-polytope that is projectively equivalent, vertex by vertex, to a polytope with real algebraic coordinates. Then there are a projectively unique d-polytope v and a list e of vertices of v, one for each vertex of G, such that the e(i) are exactly the vertices of one facet of v, and in EVERY realization of v the e(i) are the vertices of a face onto which one injective linear map R x R^(d-1) -> R x R^d carries each (1,G_i) to a positive multiple of (1,w_e(i)). So this face is a projective copy of G with the vertex i at e(i).
-/

/-! # Facet all dim

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Dim

theorem parts : Parts where
  first := fun r I _ G φ h g W => by
    obtain ⟨F, hF⟩ := Flo.first_caps_rat G φ h g W.poly W.algG W.inj W.algφ W.h0 W.hφ W.hg
    exact ⟨F, fun c a => Flo.rat_row F.pins hF c a⟩
  layers := fun _ _ _ _ _ _ _ LA hLA ty y hy halg hrat htag g hg => Lay.layers LA hLA ty y hy halg hrat htag g hg
  place := fun _ _ _ _ _ _ _ W F hF _ _ HL => put W F hF HL

/-- THEOREM A: every algebraic (d-1)-polytope is a facet, forced in shape, of a projectively unique d-polytope, for every d ≥ 4 -/
theorem theoremADim : TheoremADim := (theoremADim_of_parts parts).1

end PT4.Dim
