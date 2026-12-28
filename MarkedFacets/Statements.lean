/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.FaceExactDim.Main
import Library.FacetAllDim.Main
import Library.FacetsJointCompact.Approximation
import Library.FacetsJointCompact.ExtensionReal
import Library.Family.Host
import Library.MarkedFaces.NumberFields
import Library.MarkedFacetSteps.AnalysisSteps
import Library.MarkedFacetSteps.BaseHost
import Library.MarkedFacetSteps.BasicSquare
import Library.MarkedFacetSteps.CapLattice
import Library.MarkedFacetSteps.CarrierPolytope
import Library.MarkedFacetSteps.CarrierSum
import Library.MarkedFacetSteps.CompactDeformation
import Library.MarkedFacetSteps.ConstantPattern
import Library.MarkedFacetSteps.ConvexRefinement
import Library.MarkedFacetSteps.CornerStar
import Library.MarkedFacetSteps.CutShape
import Library.MarkedFacetSteps.FacetChange
import Library.MarkedFacetSteps.FacetForms
import Library.MarkedFacetSteps.FlagFrames
import Library.MarkedFacetSteps.FrameCaps
import Library.MarkedFacetSteps.GluedFamily
import Library.MarkedFacetSteps.GluedLattice
import Library.MarkedFacetSteps.JointChoices
import Library.MarkedFacetSteps.JointFacets
import Library.MarkedFacetSteps.MarkedFaces
import Library.MarkedFacetSteps.Motions
import Library.MarkedFacetSteps.NullHomotopic
import Library.MarkedFacetSteps.OneLattice
import Library.MarkedFacetSteps.PointsFrames
import Library.MarkedFacetSteps.Preparation
import Library.MarkedFacetSteps.Prism
import Library.MarkedFacetSteps.SaHomotopy
import Library.MarkedFacetSteps.SecantMaps
import Library.MarkedFacetSteps.ShapeSets
import Library.MarkedFacetSteps.SlabCuts
import Library.MarkedFacetSteps.SlabMatrices
import Library.MarkedFacetSteps.SlabRules
import Library.MarkedFacetSteps.SlackFlag
import Library.MarkedFacetSteps.StarFrame
import Library.MarkedFacetSteps.StarWindow
import Library.MarkedFacetSteps.SteepCaps
import Library.MarkedFacetSteps.StraightFamily
import Library.MarkedFacetSteps.Triangles
import Library.MarkedFacetSteps.Truncation
import Library.MarkedFacetsExact.Approximation

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the numbered theorems, corollaries and steps of the paper Universality for projective realization spaces of polytopes and the joint position of marked facets that have a proof here.

Each theorem of this file is one use of the theorem with the same content in the library, and the statement is a copy of the one there. The hand proofs stand in the library files, at the head of the file or beside the theorem. So this file has no argument of its own. The label at the start of each line below is the printed one. Two theorems have the theorem of Bochnak, Coste and Roy on retractions of semialgebraic sets (Real Algebraic Geometry, 1998, Corollary 9.3.7 with Proposition 5.2.3) as a hypothesis with a name: sa_homotopy (Step 8.d) and null_homotopic_changes_cited (Step 9.f). All others have no such hypothesis.

The proofs of the theorems that the head of their library file does not name:

face_theorem (Theorem A). Let j < d and d >= 4. For j = d - 1 the family F of the facet G occurs by the facet theorem. For smaller j replace G by the pyramid over G, and F_y by the pyramid over F_y with the new coordinates 0 and 1. This is a regular family of (j+1)-polytopes, and F_y is a face of the pyramid. So (i) for j + 1 gives (i) for j, because a face of a face is a face. (ii): the classes of the realizations of P are the points of the set of the normalized slack matrices of P, which is a basic set, and the marked face of a realization is given by regular functions of this matrix. For the range let (i) hold for (j, d). Take a simplex as G and the constant family over two rational points. It gives a d-polytope with two classes, so d >= 4. If the marked face were the whole polytope, there would be one class only. So j < d.

families_host (Theorem 4.2). Let (h0; p0) be the star. Choose a coordinate i with h0(e_i) not 0, and let h1 be the coordinate form of e_i, which is rational. The map b(p) = p - (p(e_i)/h0(e_i)) (h0 - h1) is a linear bijection, b(p + c h0) = b(p) + c h1, and (h1; b(p)) is the image of the star (h0; p) under a linear bijection of the space. So it is enough to serve stars (h1; q) with a rational form h1. Near b(p0) there is a point Q such that all stars (h1; q + c'(q) h1) with q near Q have one window lattice and satisfy the strict conditions of the window. For these the host with the window gives the polytope, and all its data are regular in q. For a regular family (h_y; p_y) near (h0; p0) the forms b_y(p_y) are regular in y and near Q, and the linear bijections are regular in y. So the family is served.

prism_table (Step 4.b). This is the proof of `prism`: the forms of the prism are the forms (4.1) with e_i = (e/2)^(i+1) and a small function e(y); the vertices of the top are the solutions of the equations of the complete flags, so by the rule of Cramer they are regular in y; the zeros of the forms at the vertices are the same for all y. `prism` keeps from this only the result, and `prism_table` also gives the table of the zeros with the regular forms and vertices.

mu_reg (Step 4.e). The coordinates of a form in the basis H(v), 1 of the dual space are the products of the form with the columns of the inverse of the matrix of this basis. The entries of the matrix are regular in y and its determinant is never 0. So by the rule of Cramer the entries of the inverse, and the coordinates, are regular in y.

prep_trunc (Step 7.b). Step 7.a (`prep`) adds vertices until the hypotheses of `trunc` hold: each face meets the union of the marked facets in a face or not at all, and the marked facets stay facets. Then `trunc` gives small functions e_r. They satisfy the inequalities with a factor K(y) >= 1, so also with the factor 1.

realModel (Step 7.c (a)). Let theta : S' -> S be the model, and let the pull-back be realized by P with a model theta' : S'' -> S' and the homeomorphism from M(P) to S'. The composition of two models is a model, and the composition of the homeomorphism with theta goes from M(P) to S. The marked facets of a realization in the class of y are those of the pull-back at theta^(-1)(y), so they are the facets at y.

extRealK, extRealC (Step 7.c (b)). Let X_y be the given extension, a continuous family, with a semialgebraic one in the second case. First cut X_y as in Step 7.b, so that in each facet the vertices outside the marked facets are independent modulo the marked vertices in it. Then a small motion of the vertices outside the marked facets does not change the lattice; the allowed size is a positive function d(y) of the same class. S compact: d has a positive lower bound, and by the theorem of Stone and Weierstrass there are polynomials with rational coefficients that are nearer than this bound to the coordinates of these vertices. S closed: over a model of S there are regular functions that differ from these coordinates by at most d (the approximation of part (c)). So there is a family with the given marked facets, one lattice and regular vertices, over S or over a model of S. By Step 6.a it is realized; over a model use (a).

tri_enough (Step 10.b). Let F be a system with a frame map homotopic to one constant. `tri` gives a system F' over the same space with triangles only, whose frame map is also homotopic to one constant, and a rule that makes an extension of F from each extension of F'. By hypothesis F' has an extension.

frame_values (Step A.g). The caps are linear combinations of 1, x, X, z, Z. Insert X = x^2 and Z = z^2 in each of the seven types and compare with the printed list. In the types with a column number the columns of the set X and the integers have the printed values, because the order of the columns is the order of their numbers. The rest is an identity of polynomials for each type.

The following theorems of `Library/` have a row in `CLAIMS.tsv`, and the head of their file does not have their proof or their printed text.

`PT4.Dma.faces_only`, `PL4F.bOnly` (the last sentence of Section 3: "Both proofs work for every d >= 1"). Theorem C(ii) for each natural number d. Proof: for a realization w take the matrix of the values of the facet forms at the vertices, and scale rows and columns to the value 1 on a spanning forest of the graph of its non-zero entries. The normal forms are a basic set, two realizations are equivalent if and only if their normal forms are equal, and each normal form comes from a realization with regular coordinates. The vertices of a marked face are regular functions of the normal form, also in the coordinates of the space of the face. No step uses a bound on d. `faces_only` also says which fields contain the coordinates of a realization in a class. `bOnly` leaves this out and gives the names 0, .., n - 1 to the coordinates of S. The printed sentence is on the two proofs of Section 3; the theorems say that the results hold for every d.

`PT4.Mp.res_regular` (the text after Theorem B: "That restriction maps are regular in such coordinates follows from Theorem C(ii)."). Let Theta be coordinates of M(P) on S and Psi coordinates of M(G) on T, each regular in both directions. The map x -> Psi(rho(Theta^(-1)(x))) is a composition: a realization W(x) of P with regular coordinates; the point of its class in the basic set of `faces_only`; the realization F of G at this point; the coordinates Psi of its class. Each of them is regular, so the composition is regular. The theorem is for a marked face of any dimension.

`PT4.Jk.expl_sa` (Section 1.5: explicit functions are semialgebraic). A regular function is p/q with q not 0, and a real algebraic constant is a root of a rational polynomial, so their graphs are semialgebraic. Sums, products, inverses and square roots of functions with semialgebraic graphs have semialgebraic graphs by the theorem of Tarski and Seidenberg. Each explicit function is made from the first ones by finitely many of these operations.

`PT4.GConv.nrm_mem` (Section 3, the normalized matrix). The normal form of a matrix M multiplies the entry (a, g) by powers of entries of M on the forest. For the slack matrix of a realization all these entries are positive. So the zeros and the signs do not change, the factors are one factor for each row and one for each column, the rank stays at most d + 1, and on the forest the entries become 1. These are the conditions of the set of the normal forms.

`PT4.Gf.sq_near` (Appendix A.1). Let |p - 2/3| < 1/1000 and 2(q + 3) = (p + 2)^2. With a = p - 2/3 we have q = 5/9 + (8/3) a + a^2/2, so |q - 5/9| < 27/10000. The new name is 6q - 3p - 11/12 = 5/12 + 13a + 3a^2, and its distance from 5/12 is less than 14/1000. This is the second half of (A.2).

`PT4.Gf.big_ok` (Appendix A.1). In each sum equation of the new system the integer part is 0 or 1. The values of the new names are forced by the sums. For a square step at x = p the two names in the squares of (A.3) are p - 1/6 and 5/6 - p, and their sum is 2/3. These are the two conditions that `big_ok` states for the new system.

`PaperM.ev_w0`, `PaperM.evq_w0`, `PaperM.evq_Lam0`, `PaperM.ray_Lam0`, `PaperM.Lam0_sur`, `PaperM.gi_start` (Appendix A.5). w_0 = (X + Z - 2)/2 has the value (X + Z - 2)/2 at each point, so 0 at q_0 = (0, 1, 0, 1; 1/2, .., 1/2). At q_0 also x, X - Z, z and s_j - 1/2 are 0, so Lambda(c, f, 0) is 0 there. On the ray q_0 + t d_i insert the coordinates of d_i in the formula of Lambda(c, f, 0): kappa and delta cancel, and the value is t (c + m^i . f). Conversely let w be 0 at q_0. Take c = w_X + w_Z and read f from the coefficients of w at x, X - Z, z and s_j; the constant coefficient of w is then the right one because w is 0 at q_0. So each such w is Lambda(c, f, 0) (`Lam0_sur`). `gi_start`: the mean of the w_nu with nu in i is 0 at r_i, so at the start value of G_i the function g_i is this mean plus gamma (1 - w_0/t_i). The printed text has these formulas as (A.9) and in the lines round it; it gives no proof of the last one.

=== STATEMENTS
* face_theorem : Theorem A. A d-polytope is given by the finite list of its vertices in R^d: convex position, affine span R^d, each vertex listed once; the vertices have names. A REALIZATION of a d-polytope v is any d-polytope in R^d with the same names and the same faces (sets of names), not only one near v. Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. The CLASS SPACE Cl(v) is the set of the classes of the realizations of v with the quotient topology. A class is OVER a subfield L of R if SOME realization in it has all coordinates in L. A BASIC SET is the set of all points of R^n, n finite, that solve finitely many polynomial equations and finitely many strict polynomial inequalities, all with rational coefficients. A real function on a set with given coordinates is REGULAR OVER Q if it is ONE quotient of two polynomials with rational coefficients in these coordinates and the denominator has no zero on the set. A bijection Th from Cl(v) to a set S of points is REGULAR OVER Q IN BOTH DIRECTIONS if the coordinates of Th(class of w) are regular over Q in the coordinates of the realization w, on the set of ALL realizations w of v, and if there is a choice of a realization in the class of each point y of S whose coordinates are regular over Q in y. A marked FACE of a polytope w with the shape of a polytope G is a list e of vertices of w, one for each name of G, pairwise different, that is the set of all vertices of a face of w, such that this face is projectively equivalent to G, vertex by vertex. "Face" includes the full polytope. A marked FACET is a marked face whose set of names is a maximal proper face of w. (1) ONE FACET, EVERY DIMENSION (`one_facet_dim`). Let D >= 3 and let g be a D-polytope with a finite set of names. The restriction maps of (D+1)-polytopes to one marked facet of the type of g are exactly the regular maps over Q from non-empty basic sets to the shapes of g: (i) EACH ONE OCCURS. Let S be a non-empty basic set and let F(y), y in S, be realizations of g whose coordinates are regular over Q in y. Let N be a natural number. Then there are a (D+1)-polytope v with more than N vertices, a list e of its vertices and a homeomorphism Th from Cl(v) to S, such that Th is regular over Q in both directions; a class c is over L exactly if all coordinates of Th(c) are in L, for each subfield L of R; and in EVERY realization w of v the list e is a marked facet of w with the shape of F(Th(class of w)). (ii) NOTHING ELSE OCCURS. Let v be any (D+1)-polytope and e a list of its vertices that is a marked facet of v with the shape of some realization of g. Then there are a non-empty basic set S, realizations F(y), y in S, of g whose coordinates are regular over Q in y, and a homeomorphism Th from Cl(v) to S with all the properties in (i). (2) ONE FACE OF ANY DIMENSION (`one_face_dim`). Let j and d be natural numbers with j < d and d >= 4. Then (i) and (ii) hold for every j-polytope g and for d-polytopes v with one marked FACE of the type of g in the place of the facet, with the same clauses on Th, on the fields and on N. For natural numbers j and d the statement "for every j-polytope g, (i) and (ii) hold for d-polytopes and one marked face of the type of g" is true if and only if j < d and d >= 4.
* theoremADim : Corollary 1.1. Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0; a facet is a maximal face that is not the whole polytope. A bijection of the vertex names of two d-polytopes that carries faces to faces in both directions is an isomorphism of the face lattices. The polytopes are projectively equivalent by this bijection if a linear isomorphism of R x R^d carries each (1,v_i) to a POSITIVE multiple of (1,w_i') (a projective map that is defined on the whole polytope). v is projectively unique if every d-polytope with the faces of v, by any bijection, is projectively equivalent to v by this bijection. A realization of v is a d-polytope with the names and the faces of v; a class of v is a class of realizations up to projective maps with names. Algebraic = algebraic over Q. (1) THE FORCED FACET IN EVERY DIMENSION (`theoremADim`, with the definitions `TheoremADim`, `TheoremA d`, `AlgPoly`). Let d >= 4 and let G be a (d-1)-polytope that is projectively equivalent, vertex by vertex, to a polytope with real algebraic coordinates. Then there are a projectively unique d-polytope v and a list e of vertices of v, one for each vertex of G, such that the e(i) are exactly the vertices of one facet of v, and in EVERY realization of v the e(i) are the vertices of a face onto which one injective linear map R x R^(d-1) -> R x R^d carries each (1,G_i) to a positive multiple of (1,w_e(i)). So this face is a projective copy of G with the vertex i at e(i).
* corollary_maps : Theorem B, Corollary 1.2. Part (i) (`MapsI d`) holds for each d >= 4, part (ii) (`MapsII d`) holds for each d >= 5, and part (ii) is false for each d <= 4. Note: As printed; the last part is for every natural d <= 4, 0 included. `IsRes G P e res` : in every realization w of P the list e is a face that is projectively equivalent to a realization of G, and res takes the class of w to the class of each such realization. `RegMap f` : the coordinates of f are regular on S.
* theorem_B : Theorem C. For d >= 4 the clauses (i) (`BOccurs d`) and (ii) (`BOnly d`) hold; for no d <= 3 does (i) hold for all data. Note: As printed. m, n are natural numbers, S is a subset of R^n. `FaceAs G w e` : e is an injective list of the vertices of a face of w, and an injective linear map takes the vectors (1, G_i) to positive multiples of the vectors (1, w_(e i)), so the face is projectively equivalent to G vertex by vertex. `Real G` : the realizations of G. The theorem also gives the field clause, which the paper prints only for one face.
* corollary_C : Corollary 1.3. The file proves two statements as one theorem, `corollary_C`; its two parts are statement_C and statement_C_least in this order. A d-POLYTOPE is given by the finite list of its vertices in R^d (convex position, affine span R^d, each vertex listed once); the vertices have names. A FACE is the set of the names of the vertices where an affine function that is >= 0 on all vertices is 0. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v. CLASS WITH NAMES: two realizations are in one class if a linear bijection of R x R^d carries each vector (1, vertex) to a positive multiple of the vector (1, vertex) with the same name. CLASS WITHOUT NAMES: the same, but by any bijection of the names. PROJECTIVELY EQUIVALENT, WITH NAMES: in one class with names. MARKED FACE of w: a list e of different names, one for each vertex of a given r-polytope G, such that these names are the names of a face of w. It has the SHAPE G if an injective linear map R x R^r -> R x R^d carries each (1, vertex i of G) to a positive multiple of (1, vertex e(i) of w). NO SYMMETRY: each bijection of the names that carries faces to faces, in both directions, is the identity. A class with names is OVER a subfield L of R if it has a realization with all coordinates in L. Statement C: Let d >= 4 and k >= 1. Let K_1, .., K_k be subfields of R of finite degree over Q; some of them can be equal. Let J be a finite set. For each j in J let F_1j, .., F_kj be polytopes of one dimension r_j < d with the same names and the same faces. Then (a) and (b) are equivalent. (a) For each N there are a d-polytope v with more than N vertices and without a symmetry, a numbering c_1, .., c_k of all its classes with names (each class once), and marked faces e_j (j in J) of v that are pairwise disjoint, such that: v has exactly k classes without names; for each i and each subfield L of R, c_i is over L if and only if L contains K_i; for all i and j, the marked face e_j has the shape F_ij in every realization of the class c_i. (b) For all i and j, F_ij is projectively equivalent, with names, to a polytope with all coordinates in K_i. Statement on least fields: Let v be a d-polytope (any d) with finitely many classes with names. For each class c with names there is a subfield K of R of finite degree over Q such that, for each subfield L of R, c is over L if and only if L contains K. Read with care: - r_j can be 0. J can be empty. - v depends on N and on all the data.
* corollary_sets : Corollary 1.4. d >= 4, G_1, .., G_m polytopes of dimensions less than d, X a set of lists of classes. There is a d-polytope P with pairwise disjoint marked faces of the types of the G_j whose shapes, in all realizations of P, are together exactly the lists in X, if and only if X is not empty and the set of all lists of realizations with classes in X is semialgebraic, with real algebraic coefficients. Note: As printed. A list of realizations is one point of the space of all coordinates (j, i, a). `Apart e` : the marked lists are pairwise disjoint. `FaceAs G' w e` : e lists the vertices of a face of w that is projectively equivalent to G', vertex by vertex.
* one_lattice : Theorem D. d >= 4, S a non-empty basic set, X_y, y in S, d-polytopes with the same names and the same faces and with coordinates regular on S, F a set, possibly empty, of pairwise disjoint facets of the X_y, N a natural number. There are a d-polytope P with more than N vertices, an injective map e from the vertices of the facets in F to the vertices of P, and a homeomorphism Theta : M(P) -> S, regular in both directions, such that (a) for G in F the set e(G) is a facet of P and e takes the faces of G to faces of P; (b) for each realization w of P and y = Theta([w]) one linear bijection of R^(d+1) takes (X_(y,a), 1) to a positive multiple of (w_(e(a)), 1) for all vertices a of the facets in F together. Note: As printed. The vectors are (1, x) in R x R^d, not (x, 1) in R^(d+1). The faces of G are the faces of X_y inside G. The names of the vertices are a finite type A.
* theorem_onlyif : Theorem E. m >= 2, S a non-empty basic set, F a regular family of systems of m facets on S. If F is realized, then its joint frame map is homotopic to one constant, for EVERY choice of continuous forms and of corners; and for some semialgebraic choice of the forms and some choice of the corners the homotopy is semialgebraic. Note: As printed. `choice_ex` and `frame_ex` say that choices and frame maps exist.
* theorem_two : Theorem F. S a non-empty basic set, F a regular family of systems of two facets on S. For every choice of semialgebraic forms and of corners, F is realized if and only if the frame map S -> GL_3(R) is homotopic to one constant by a semialgebraic homotopy. If S is compact, the same holds for every choice of continuous forms and with continuous homotopies. Note: As printed, for every choice. `NullG` is a homotopy in GL_3(R) to a map with one value. `frame2_ex` says that a semialgebraic frame map exists.
* theorem_compact : Theorem G. Let S be compact. Then F is realized if and only if its joint frame map, for any choice of continuous forms and of corners, is homotopic to one constant. If S is also contractible, every such family is realized. (The paper does not print this last sentence.) Note: As printed, for every choice. `ContractibleSpace` is Mathlib's word.
* theorem_bounded : Theorem G. Let F be bounded. Then F is realized if and only if, for some semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy contracts S to a point, every bounded family is realized. Note: As printed. The contraction is a map c : [0,1] x S -> S with continuous semialgebraic coordinates, c(0, .) one point, c(1, .) the identity.
* fields_and_topology_automatic : Step 2.a. The printed statement (the correspondence file has the differences): Let $\Theta\colon\mathcal M(P)\to S$ be a bijection that is regular in both directions. That is, there are a map $\theta\colon\mathrm{Real}(P)\to S$, regular in the coordinates, that induces $\Theta$, and realizations $W(y)$ in the class $\Theta^{-1}(y)$ with coordinates regular on $S$. Then $\Theta$ is a homeomorphism, and a class is over $L$ if and only if its image has all coordinates in $L$.
* closed_model_and_bounded_coordinates : Step 2.b. The printed statement (the correspondence file has the differences): Let $S=\{g_a=0,\ h_b>0\}\subset\mathbb R^n$. The set $$S_1=\{(y,z): \ g_a(y)=0,\ z_bh_b(y)=1,\ z_b>0\}$$ is basic and closed, because on $z_bh_b=1$ the conditions $z_b>0$ and $z_b\ge0$ are the same. The map $y\mapsto(y,1/h_b(y))$ is a biregular bijection $S\to S_1$. For a closed basic set $S\subset\mathbb R^n$ let $$\tag{2.1} u(y)=\frac{(y,1)}{1+|y|^2}\in[-1,1]^{n+1}.$$ The point $y$ is a regular function of $u(y)$: it is the quotient of the first $n$ coordinates by the last one, which is positive.
* small_functions : Step 2.c. The printed statement (the correspondence file has the differences): Let $S\subset\mathbb R^n$ be closed, non-empty and semialgebraic, and let $\Gamma\subset S\times(0,1]$ be semialgebraic over $\mathbb Q$. Suppose that each $y^*\in S$ has a neighbourhood $O$ and a number $\varepsilon^*>0$ such that $(y,\varepsilon)\in\Gamma$ for all $y\in O\cap S$ and $0<\varepsilon<\varepsilon^*$. Then there are positive integers $C,N$ such that $(y,\varepsilon)\in\Gamma$ for all $y\in S$ and all $0<\varepsilon\le\bigl(C(1+|y|^2)^N\bigr)^{-1}$.
* facet_forms : Step 2.d. The printed statement (the correspondence file has the differences): The function $n_g$ is a form of the facet $g$: it is affine in $x$, non-negative on the polytope $w$, and $0$ on the facet $g$ and nowhere else on $w$. Its coefficients are polynomials with integer coefficients in the coordinates of $w$.
* slack1 : Step 3.a. The printed statement (the correspondence file has the differences): Two realizations $w,w'$ of $P$ are equivalent if and only if $M_{w'}(a,g)=r_as_gM_w(a,g)$ with positive numbers $r_a,s_g$.
* flag_step : Step 3.b. The printed statement (the correspondence file has the differences): Let $\varnothing=\tau_{-1}<\tau_0<\dots<\tau_d=V$ be a complete flag of faces of $P$. For $i=0,\dots,d$ choose $a_i\in\tau_i\setminus\tau_{i-1}$ and a facet $g_i\supseteq\tau_{i-1}$ with $a_i\notin g_i$. For $m\in S$ the matrix $(m(a_i,g_k))_{i,k}$ is triangular with a non-zero diagonal, the rank of $m$ is $d+1$, and each column of $m$ is a linear combination of the columns $g_0,\dots,g_d$ with coefficients that are regular on $S$.
* slack2 : Step 3.c. The printed statement (the correspondence file has the differences): Let $m\in S$. The rows $x_a=(m(a,g_0),\dots,m(a,g_d))\in\mathbb R^{d+1}$ are, up to positive factors, the vertex vectors of a realization of $P$ with the normalized matrix $m$.
* families_host : Theorem 4.2. Let m = r + 5, r any natural number. Vectors and linear forms are lists of m real numbers; [g,z] is the sum of g_i z_i. The polytopes are given by their cones in R^m, so they have the dimension m - 1 >= 4 and the marked facet has the dimension m - 2 >= 3. CONE OF A POLYTOPE: finite lists of rays x_a and forms g_b such that (1) [g_b,x_a] >= 0 always; (2) some form is > 0 at every x_a; (3) each g_b is > 0 at some x_a; (4) every vector that is zero on all forms that are zero at x_a is a multiple of x_a; (5) every form that is zero at all rays on which g_b is zero is a multiple of g_b; (6) no x_a' with another name is a real multiple of x_a; (7) the same for the forms; (8) every z with all [g_b,z] >= 0 is a combination of the x_a with coefficients >= 0. STAR: a form h and a finite list of forms p_e such that (1) only z = 0 has [h,z] = 0 and all [p_e,z] = 0; (2) at every z not 0 with [h,z] = 0 and all [p_e,z] >= 0, the indexed list of h and those p_e that are zero at z is linearly independent; (3) for each e some z has [h,z] = 0, [p_e,z] = 0 and [p_e',z] > 0 for every other e'; (4) some u has [h,u] < 0 and all [p_e,u] > 0. In words: h = 0, p_e >= 0 is the cone over a SIMPLE (m-2)-polytope whose facets are exactly the p_e. LIST OF FACET FORMS of h, p_e and further forms f_k: -h (the marked facet), all p_e, all f_k. BASIC SET: the set S of all points of R^n, n finite, at which each of finitely many polynomials is 0 and each of finitely many further polynomials is > 0, all with rational coefficients. REGULAR: a real function on S that is ONE quotient a/b of two polynomials with rational coefficients, b without a zero on S. SERVED FAMILY: for a number N and forms h(y), p_e(y), y in S, there are finite sets U and K, rays x_u(y) (u in U), forms f_k(y) (k in K) and one table Z of facets against rays, U, K and Z the same for all y, such that (a) U has at least N members; (b) for each y the rays x_u(y) and the list -h(y), p_e(y), f_k(y) are the cone of a polytope; (c) for each y a facet form is zero at a ray exactly if Z says so; (d) for each y every f_k(y) is >= 0 on the cone h(y) = 0, p_e(y) >= 0; (e) if u is on the marked facet and u' is on every p_e-facet that u is on, then u' = u; (f) for each u there is a positive function c on S such that every coordinate of c(y) x_u(y) is regular; (g) for ANY vectors w_u in R^m and ANY forms t_k such that [t_k,w_u] >= 0 always, with value 0 exactly if Z says so for (f_k, u), there are a point y of S, an invertible linear map Psi of R^m and numbers c_u > 0 with w_u = c_u Psi(x_u(y)) for all u, and every subfield of R that has all coordinates of all w_u has all coordinates of this y. GOOD STAR: a star (h0, p0) for which there is ONE eps > 0 such that for every non-empty basic set S, every N, and all families h(y), p_e(y) on S with regular coordinates, each at distance < eps from the same coordinate of h0, p0_e for every y in S, the family is served for N. THEOREM. Let I be a finite set, h0 a form, p0 = (p0_e), e in I, a list of forms, and c a function that gives to each list p of forms one real number c_e(p) for each e. Suppose c is continuous at every p in some neighbourhood of p0, and h0 with the forms p0_e + c_e(p0) h0 is a star. Let G be the set of the lists p for which h0 with the forms p_e + c_e(p) h0 is a good star. Then p0 is in the closure of the interior of G: every neighbourhood of p0 contains a non-empty open set of lists p, all in G.
* good_near : Step 4.a. The printed statement (the correspondence file has the differences): If $\sigma$ is good with the number $\varepsilon$, each star whose coefficients differ by less than $\varepsilon/2$ from those of $\sigma$ is good. A linear bijection of $E$ with rational matrix, and rational positive factors at the single forms, take good stars to good stars.
* good_image : Step 4.a. The printed statement (the correspondence file has the differences): If $\sigma$ is good with the number $\varepsilon$, each star whose coefficients differ by less than $\varepsilon/2$ from those of $\sigma$ is good. A linear bijection of $E$ with rational matrix, and rational positive factors at the single forms, take good stars to good stars.
* prism : Step 4.b, Step 4.c. The printed statement (the correspondence file has the differences): There is a small function $e(y)$ such that for $e_i=(e(y)/2)^{i+1}$, $0\le i\le D-2$, and every $y\in S$ the following holds. $X_y$ is a $d$-polytope. Its facets are the bottom $t=0$, the top $\Pi=\{t=1\}$, and one facet for each $W_\tau$. Its vertices are the points $(f_i(y),0)$ and one point $u_c$ with $t=1$ for each complete flag $c=(\tau_0<\dots<\tau_{D-1})$ of proper faces of $G$. The facets that contain $u_c$ are $\Pi$ and the $W_\tau$, $\tau\in c$, and their $d$ forms are independent. The facets that contain $(f_i(y),0)$ are the bottom and the $W_\tau$ with $i\in\tau$. One edge at $u_c$ does not lie in $\Pi$, and it ends at $(f_i(y),0)$, $\tau_0=\{i\}$. All vertices are regular in $y$.
* prism_table : Step 4.b. The printed statement (the correspondence file has the differences): There is a small function $e(y)$ such that for $e_i=(e(y)/2)^{i+1}$, $0\le i\le D-2$, and every $y\in S$ the following holds. $X_y$ is a $d$-polytope. Its facets are the bottom $t=0$, the top $\Pi=\{t=1\}$, and one facet for each $W_\tau$. Its vertices are the points $(f_i(y),0)$ and one point $u_c$ with $t=1$ for each complete flag $c=(\tau_0<\dots<\tau_{D-1})$ of proper faces of $G$. The facets that contain $u_c$ are $\Pi$ and the $W_\tau$, $\tau\in c$, and their $d$ forms are independent. The facets that contain $(f_i(y),0)$ are the bottom and the $W_\tau$ with $i\in\tau$. One edge at $u_c$ does not lie in $\Pi$, and it ends at $(f_i(y),0)$, $\tau_0=\{i\}$. All vertices are regular in $y$.
* corner_many : Step 4.d. The printed statement (the correspondence file has the differences): There are rational vectors $a^1,\dots,a^R$ in $\mathbb R^D$ with positive entries such that **(A)** the polyhedron $T=\{z\in\mathbb R^D: \ z\ge0,\ \langle a^r,z\rangle\ge1,\ r=1,\dots,R\}$ is simple, and each of its $D+R$ inequalities gives a facet; **(B)** $a^1_s-2a^2_s+a^3_s\ne0$ for $s=1,\dots,D$. All lists of vectors near $(a^1,\dots,a^R)$ have the same properties.
* star_formula : Step 4.e. The printed statement (the correspondence file has the differences): The forms $H\in H(v)$ and $1$ are a basis of $E^*$. In the coordinates $z_H=H/\varepsilon$ and $1$ the list $\sigma_v(y)=\bigl(h_v/\varepsilon;\ (p/\varepsilon)_{p\in I_v}\bigr)$ is $$\tag{4.7} \frac{h_v}\varepsilon=\sum_Hz_H-\omega,\quad \frac H\varepsilon=z_H,\quad \frac{E^r_l}\varepsilon=\sum_sa^r_{l,s}z_{H_s}-1-\kappa\eta_r(y)\theta_l(v)-\kappa\eta_r(y)\,\varepsilon\sum_H\mu_H(y)z_H,$$ where $\theta_l=\theta_l(v)+\sum_H\mu_H(y)H$, and the $\mu_H$ are regular in $y$. For $\kappa=\varepsilon=0$ this list is a rational star $\sigma_v^0$ that depends only on the vectors $a^r_l$, $l\ni v$. There are rational vectors $a^r_l$, as near to the $a^r$ as we like, such that $\sigma_v^0$ is good for all $v$.
* mu_reg : Step 4.e. The printed statement (the correspondence file has the differences): The forms $H\in H(v)$ and $1$ are a basis of $E^*$. In the coordinates $z_H=H/\varepsilon$ and $1$ the list $\sigma_v(y)=\bigl(h_v/\varepsilon;\ (p/\varepsilon)_{p\in I_v}\bigr)$ is $$\tag{4.7} \frac{h_v}\varepsilon=\sum_Hz_H-\omega,\quad \frac H\varepsilon=z_H,\quad \frac{E^r_l}\varepsilon=\sum_sa^r_{l,s}z_{H_s}-1-\kappa\eta_r(y)\theta_l(v)-\kappa\eta_r(y)\,\varepsilon\sum_H\mu_H(y)z_H,$$ where $\theta_l=\theta_l(v)+\sum_H\mu_H(y)H$, and the $\mu_H$ are regular in $y$. For $\kappa=\varepsilon=0$ this list is a rational star $\sigma_v^0$ that depends only on the vectors $a^r_l$, $l\ni v$. There are rational vectors $a^r_l$, as near to the $a^r$ as we like, such that $\sigma_v^0$ is good for all $v$.
* starw : Step 4.e. The printed statement (the correspondence file has the differences): The forms $H\in H(v)$ and $1$ are a basis of $E^*$. In the coordinates $z_H=H/\varepsilon$ and $1$ the list $\sigma_v(y)=\bigl(h_v/\varepsilon;\ (p/\varepsilon)_{p\in I_v}\bigr)$ is $$\tag{4.7} \frac{h_v}\varepsilon=\sum_Hz_H-\omega,\quad \frac H\varepsilon=z_H,\quad \frac{E^r_l}\varepsilon=\sum_sa^r_{l,s}z_{H_s}-1-\kappa\eta_r(y)\theta_l(v)-\kappa\eta_r(y)\,\varepsilon\sum_H\mu_H(y)z_H,$$ where $\theta_l=\theta_l(v)+\sum_H\mu_H(y)H$, and the $\mu_H$ are regular in $y$. For $\kappa=\varepsilon=0$ this list is a rational star $\sigma_v^0$ that depends only on the vectors $a^r_l$, $l\ni v$. There are rational vectors $a^r_l$, as near to the $a^r$ as we like, such that $\sigma_v^0$ is good for all $v$.
* good_vectors : Step 4.e. The printed statement (the correspondence file has the differences): The forms $H\in H(v)$ and $1$ are a basis of $E^*$. In the coordinates $z_H=H/\varepsilon$ and $1$ the list $\sigma_v(y)=\bigl(h_v/\varepsilon;\ (p/\varepsilon)_{p\in I_v}\bigr)$ is $$\tag{4.7} \frac{h_v}\varepsilon=\sum_Hz_H-\omega,\quad \frac H\varepsilon=z_H,\quad \frac{E^r_l}\varepsilon=\sum_sa^r_{l,s}z_{H_s}-1-\kappa\eta_r(y)\theta_l(v)-\kappa\eta_r(y)\,\varepsilon\sum_H\mu_H(y)z_H,$$ where $\theta_l=\theta_l(v)+\sum_H\mu_H(y)H$, and the $\mu_H$ are regular in $y$. For $\kappa=\varepsilon=0$ this list is a rational star $\sigma_v^0$ that depends only on the vectors $a^r_l$, $l\ni v$. There are rational vectors $a^r_l$, as near to the $a^r$ as we like, such that $\sigma_v^0$ is good for all $v$.
* shape : Step 4.f. The printed statement (the correspondence file has the differences): There is a small function $\varepsilon(y)$ such that for $\varepsilon=\varepsilon(y)$ and every $y\in S$: **(a)** $K_y$ is a $d$-polytope. Its vertices are the vertices $(f_i(y),0)$ of $X_y$, near which $K_y=X_y$, and the vertices of the facets $P_v=K_y\cap\{h_v=0\}$. The facets of $K_y$ are given by the $h_v$, the $E^r_l$ and all facet forms of $X_y$. Which vertices lie on which facets does not depend on $y$. **(b)** $P_v$ is a simple $D$-polytope, and its facets are given by exactly the forms in $I_v$. **(c)** The $U_v$ are $d$-polytopes and pairwise disjoint, $U_v\cap K_y=P_v$, and all facet forms of $X_y$ outside $H(v)$, all $E^r_l$ with $v\notin l$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v$. **(d)** The coefficients of $\sigma_v(y)$ differ from those of $\sigma_v^0$ by less than $\varepsilon_v$.
* frame_bracket : Step 4.g. The printed statement (the correspondence file has the differences): Let $l$ be an edge of $\Gamma_0$, and let $[p,p']=\det(H_1,\dots,H_D,p,p')$ for two forms on $E$. For all $r,r'$ we have $[E^r_l,E^{r'}_l]=\lambda\,(\eta_{r'}(y)-\eta_r(y))$ with a number $\lambda\ne0$ that does not depend on $r,r'$. So for $r>3$ $$\tag{4.9} \chi_r:=\frac{[E^1_l,E^r_l]\,[E^2_l,E^3_l]}{[E^2_l,E^r_l]\,[E^1_l,E^3_l]}=\frac{\eta_r}{2(\eta_r-1)},\qquad \eta_r=\frac{2\chi_r}{2\chi_r-1}.$$ If a linear bijection of $E^*$ has all of $H_1,\dots,H_D,E^1_l,\dots,E^R_l$ as eigenvectors, it is a multiple of the identity.
* frame_cross : Step 4.g. The printed statement (the correspondence file has the differences): Let $l$ be an edge of $\Gamma_0$, and let $[p,p']=\det(H_1,\dots,H_D,p,p')$ for two forms on $E$. For all $r,r'$ we have $[E^r_l,E^{r'}_l]=\lambda\,(\eta_{r'}(y)-\eta_r(y))$ with a number $\lambda\ne0$ that does not depend on $r,r'$. So for $r>3$ $$\tag{4.9} \chi_r:=\frac{[E^1_l,E^r_l]\,[E^2_l,E^3_l]}{[E^2_l,E^r_l]\,[E^1_l,E^3_l]}=\frac{\eta_r}{2(\eta_r-1)},\qquad \eta_r=\frac{2\chi_r}{2\chi_r-1}.$$ If a linear bijection of $E^*$ has all of $H_1,\dots,H_D,E^1_l,\dots,E^R_l$ as eigenvectors, it is a multiple of the identity.
* frame_eigen : Step 4.g. The printed statement (the correspondence file has the differences): Let $l$ be an edge of $\Gamma_0$, and let $[p,p']=\det(H_1,\dots,H_D,p,p')$ for two forms on $E$. For all $r,r'$ we have $[E^r_l,E^{r'}_l]=\lambda\,(\eta_{r'}(y)-\eta_r(y))$ with a number $\lambda\ne0$ that does not depend on $r,r'$. So for $r>3$ $$\tag{4.9} \chi_r:=\frac{[E^1_l,E^r_l]\,[E^2_l,E^3_l]}{[E^2_l,E^r_l]\,[E^1_l,E^3_l]}=\frac{\eta_r}{2(\eta_r-1)},\qquad \eta_r=\frac{2\chi_r}{2\chi_r-1}.$$ If a linear bijection of $E^*$ has all of $H_1,\dots,H_D,E^1_l,\dots,E^R_l$ as eigenvectors, it is a multiple of the identity.
* union_one_lattice : Step 4.h. The printed statement (the correspondence file has the differences): $J_y$ is a $d$-polytope. Its vertices are the vertices of $K_y$ and those of all $R_v(y)$. Its facets are the bottom, one facet $M_p$ for each form $p\in\bigcup_vI_v$, and the facets $q_k=0$ of all $R_v(y)$. The facet $M_p$ contains the vertices of $K_y$ on $p=0$ and the vertices on $p=0$ of all $R_v(y)$ with $p\in I_v$. The facet $q_k=0$ of $R_v(y)$ keeps its vertices. So the face lattice of $J_y$ does not depend on $y$.
* whole : Step 4.h, Step 4.k. The printed statement (the correspondence file has the differences): $J_y$ is a $d$-polytope. Its vertices are the vertices of $K_y$ and those of all $R_v(y)$. Its facets are the bottom, one facet $M_p$ for each form $p\in\bigcup_vI_v$, and the facets $q_k=0$ of all $R_v(y)$. The facet $M_p$ contains the vertices of $K_y$ on $p=0$ and the vertices on $p=0$ of all $R_v(y)$ with $p\in I_v$. The facet $q_k=0$ of $R_v(y)$ keeps its vertices. So the face lattice of $J_y$ does not depend on $y$.
* ev1 : Step 4.i. The printed statement (the correspondence file has the differences): Fix a vertex $v$ of $\Gamma_0$. The facets $q_k=0$ of $R_v$ are facets of $P$ with the same vertices, by Step 4.h. So their forms for $w$, and the vectors $\hat w_a$ for the names $a$ of the vertices of $R_v$, satisfy the hypothesis of the lock (H3). Hence there are a point $y_v\in S$ and a linear bijection $\Psi_v\colon E\to\mathbb R^{d+1}$ that takes the vertex vectors of $R_v(y_v)$ to positive multiples of the vectors $\hat w_a$. Moreover, for each $p\in I_v$ the form $M_p^*\circ\Psi_v$ is a positive multiple of the form $p$ at the point $y_v$.
* ev2 : Step 4.j. The printed statement (the correspondence file has the differences): All points $y_v$ are one point $y\in S$, and after a change by positive factors all $\Psi_v$ are one map $\Psi$.
* ev3 : Step 4.k. The printed statement (the correspondence file has the differences): $\Psi$ takes the vertex vectors of $J_y$ to positive multiples of the vectors $\hat w_a$. So $w$ is equivalent to $J_y$.
* every : Step 4.k. The printed statement (the correspondence file has the differences): $\Psi$ takes the vertex vectors of $J_y$ to positive multiples of the vectors $\hat w_a$. So $w$ is equivalent to $J_y$.
* every_carrier_has_a_polytope : Step 6.a. The printed statement (the correspondence file has the differences): Let $X_y$, $y\in S$, be a carrier and $N$ a number. There are a $d$-polytope $P$ with more than $N$ vertices, realizations $J_y\subseteq X_y$ of $P$ with vertices regular in $y$, and a bijection $\Theta\colon\mathcal M(P)\to S$, regular in both directions, such that every realization in the class $\Theta^{-1}(y)$ is equivalent to $J_y$. Each face of $X_y$ without a vertex in $V_0$ is a face of $J_y$, with the same names.
* gluing_two_carriers : Step 6.b. The printed statement (the correspondence file has the differences): Let $X_y,X'_y$ be carriers over $S$ with tops $\Pi,\Pi'$. Let $u$ be a vertex of $\Pi$ and $u'$ a vertex of $\Pi'$. There is a carrier $X_y\#X'_y$ over $S$ whose vertices are those of $X_y$ except $u$ and those of $X'_y$ except $u'$, up to linear bijections for each of the two parts. Its top is a sum of $\Pi$ and $\Pi'$. The facets of $X_y$ without $u$ and the facets of $X'_y$ without $u'$ are facets of the sum, and their shapes do not change.
* prep : Step 7.a. The printed statement (the correspondence file has the differences): After adding vertices that are regular in $y$ we may assume the following. (i) For each proper face $\tau$ of $X_y$ the set $\tau\cap|\mathcal A|$ is empty or one face in $\mathcal A$. (ii) The vertices outside $|\mathcal A|$ and the edges between them form a connected graph with at least one edge.
* trunc : Step 7.b. The printed statement (the correspondence file has the differences): For each facet $G$ let $l_G$ be its form, regular in $y$. For a face $\tau$, also for $\tau=\varnothing$, let $\alpha_\tau=\sum_{G\supseteq\tau}l_G$. For a proper face $\tau$ let $\tau_{\mathcal A}=\tau\cap|\mathcal A|$. For $e_0,\dots,e_{D-1}>0$ and $e_D=0$ let $$W_\tau=\alpha_\tau-e_{\dim\tau}\,\alpha_{\tau_{\mathcal A}}\quad(\tau\notin\mathcal A\text{ proper, non-empty}),\qquad X'_y=\{\text{all }W_\tau\ge0,\ l_F\ge0\ (F\in\mathcal F)\}.$$ There are small functions $e_0,\dots,e_{D-1}$ of $y$ such that $X'_y\subseteq X_y$ is a $d$-polytope with a lattice that does not depend on $y$. Its vertices are those in $|\mathcal A|$ and one vertex $u_\phi$ for each complete flag $\phi=(\tau_0<\tau_1<\dots<\tau_D)$ of proper faces of $X_y$ with $\tau_0\notin\mathcal A$. The $F\in\mathcal F$ are facets of $X'_y$. With the set $V_0$ of all $u_\phi$ the family $X'_y$ is a carrier.
* prep_trunc : Step 7.b. The printed statement (the correspondence file has the differences): For each facet $G$ let $l_G$ be its form, regular in $y$. For a face $\tau$, also for $\tau=\varnothing$, let $\alpha_\tau=\sum_{G\supseteq\tau}l_G$. For a proper face $\tau$ let $\tau_{\mathcal A}=\tau\cap|\mathcal A|$. For $e_0,\dots,e_{D-1}>0$ and $e_D=0$ let $$W_\tau=\alpha_\tau-e_{\dim\tau}\,\alpha_{\tau_{\mathcal A}}\quad(\tau\notin\mathcal A\text{ proper, non-empty}),\qquad X'_y=\{\text{all }W_\tau\ge0,\ l_F\ge0\ (F\in\mathcal F)\}.$$ There are small functions $e_0,\dots,e_{D-1}$ of $y$ such that $X'_y\subseteq X_y$ is a $d$-polytope with a lattice that does not depend on $y$. Its vertices are those in $|\mathcal A|$ and one vertex $u_\phi$ for each complete flag $\phi=(\tau_0<\tau_1<\dots<\tau_D)$ of proper faces of $X_y$ with $\tau_0\notin\mathcal A$. The $F\in\mathcal F$ are facets of $X'_y$. With the set $V_0$ of all $u_\phi$ the family $X'_y$ is a carrier.
* realModel : Step 7.c. The printed statement (the correspondence file has the differences): **(a)** If the pull-back of a regular family of systems to a model $\theta\colon S'\to S$ is realized, then the family is realized. **(b)** Let $S$ be closed, and let $X_y$, $y\in S$, be a continuous semialgebraic family of $4$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$ that form a regular family of systems. Then this family of systems is realized. If $S$ is compact, the word "semialgebraic" can be dropped.
* extRealC : Step 7.c. The printed statement (the correspondence file has the differences): **(a)** If the pull-back of a regular family of systems to a model $\theta\colon S'\to S$ is realized, then the family is realized. **(b)** Let $S$ be closed, and let $X_y$, $y\in S$, be a continuous semialgebraic family of $4$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$ that form a regular family of systems. Then this family of systems is realized. If $S$ is compact, the word "semialgebraic" can be dropped.
* extRealK : Step 7.c. The printed statement (the correspondence file has the differences): **(a)** If the pull-back of a regular family of systems to a model $\theta\colon S'\to S$ is realized, then the family is realized. **(b)** Let $S$ be closed, and let $X_y$, $y\in S$, be a continuous semialgebraic family of $4$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$ that form a regular family of systems. Then this family of systems is realized. If $S$ is compact, the word "semialgebraic" can be dropped.
* directions : Step 8.a. The printed statement (the correspondence file has the differences): Let $p$ be any point with $\sigma(p)=1$ and $\ell_i(p)>0$ for all $i$. For $i\ne j$ the vector $c_i-p$ is not a positive multiple of $c_j-p$.
* choices_continuous : Step 8.b. The printed statement (the correspondence file has the differences): Whether $\Omega$ is homotopic to one constant does not depend on the choice of the forms $\ell_j$ and of the corners. In the definition of $M_j$ we may also take for $\sigma$ any continuous form that is positive on all $F_i$, and any continuous $c_j$ and $p$ with $\sigma(c_j)=\sigma(p)=1$, $\ell_j(c_j)=0$, $\ell_i(c_j)>0$ for $i\ne j$, and $\ell_i(p)>0$ for all $i$. The same holds for semialgebraic homotopies if all choices are semialgebraic. The map $\Omega$ does not change if linear bijections of $E$ and positive factors are applied to the system, and the forms are transported.
* choices_semialgebraic : Step 8.b. The printed statement (the correspondence file has the differences): Whether $\Omega$ is homotopic to one constant does not depend on the choice of the forms $\ell_j$ and of the corners. In the definition of $M_j$ we may also take for $\sigma$ any continuous form that is positive on all $F_i$, and any continuous $c_j$ and $p$ with $\sigma(c_j)=\sigma(p)=1$, $\ell_j(c_j)=0$, $\ell_i(c_j)>0$ for $i\ne j$, and $\ell_i(p)>0$ for all $i$. The same holds for semialgebraic homotopies if all choices are semialgebraic. The map $\Omega$ does not change if linear bijections of $E$ and positive factors are applied to the system, and the forms are transported.
* split : Step 8.c. The printed statement (the correspondence file has the differences): A continuous map $(1,B_2,\dots,B_m)\colon S\to\mathcal W_m$, with $x_j$ the first column of $B_j$, is homotopic to one constant if and only if **(a)** $(x_2/|x_2|,\dots,x_m/|x_m|)$ is homotopic to one constant in the space $\mathcal C_{m-1}$ of lists of $m-1$ different points of $S^3\setminus\{e_1\}\cong\mathbb R^3$, and **(b)** each $\gamma(B_j)\colon S\to\mathrm{GL}_3(\mathbb R)$, $j\ge2$, is homotopic to one constant.
* sa_homotopy : Step 8.d. The printed statement (the correspondence file has the differences): Let $S$ be a closed semialgebraic set, $\mathcal W$ an open semialgebraic subset of some $\mathbb R^k$, and $f\colon S\to\mathcal W$ a continuous semialgebraic map that is homotopic to one constant. Then there is a semialgebraic homotopy in $\mathcal W$ from $f$ to one constant.
* sa_homotopy_compact : Step 8.d. The printed statement (the correspondence file has the differences): Let $S$ be a closed semialgebraic set, $\mathcal W$ an open semialgebraic subset of some $\mathbb R^k$, and $f\colon S\to\mathcal W$ a continuous semialgebraic map that is homotopic to one constant. Then there is a semialgebraic homotopy in $\mathcal W$ from $f$ to one constant.
* flags : Step 8.e. The printed statement (the correspondence file has the differences): For complete flags $\phi=(\tau_0<\tau_1<\tau_2<\tau_3<\tau_4=P)$ and $\psi$ of the lattice let $B_\phi=(b_{\tau_0},\dots,b_{\tau_4})$. Then $B_\phi^{-1}B_\psi\colon S\to\mathrm{GL}_5(\mathbb R)$ is homotopic to one constant.
* two_facets : Step 8.f. The printed statement (the correspondence file has the differences): Let $F_1$ and $F_j$ be disjoint facets of $X_y$. Their frame map $M=M_{1j}\colon S\to\mathrm{GL}_3(\mathbb R)$ is homotopic to one constant.
* disjoint_facets : Step 8.g. The printed statement (the correspondence file has the differences): Let $F_1,\dots,F_m$ be pairwise disjoint facets of $X_y$. Then the joint frame map of $(F_1,\dots,F_m)$ is homotopic to one constant.
* rules_for_slabs : Step 9.a. The printed statement (the correspondence file has the differences): **(a)** If $D\sim D'$, then $AD+b\sim sAD'+b'$ for all explicit $A\colon S\to\mathrm{GL}_3(\mathbb R)$, $s>0$ and $b,b'$. **(b)** If $D\sim D'$, then $D'\sim D$. **(c)** If $D\sim K$ and $K\sim D'$, then $D\sim D'$. The union of the two slabs, one after the other, is a slab from $D$ to $D'$. Its facets are the facets of the two slabs except the common facet $K$.
* cuts : Step 9.b. The printed statement (the correspondence file has the differences): Let $D$ be a body and $\lambda$ an explicit affine function on $\mathbb R^3$ that is not $0$ at any vertex of $D$, such that the set $Z$ of the vertices with $\lambda<0$ does not depend on $y$ and is not the set of all vertices. Then $D\sim D\cap\{\lambda\ge0\}$.
* to_tetrahedron : Step 9.c. The printed statement (the correspondence file has the differences): Let $T_0$ be the tetrahedron with the vertices $0,e_1,e_2,e_3$. For each body $D$ there are an explicit $A\colon S\to\mathrm{GL}_3(\mathbb R)$ and an explicit $b$ with $D\sim AT_0+b$.
* single_matrices : Step 9.d. The printed statement (the correspondence file has the differences): Let $B=[-1,1]^3$. **(a)** Any two constant bodies with real algebraic vertices are related by $\sim$. **(b)** $B\sim AB$ for $A=\mathrm{diag}(a_1,a_2,a_3)$ with explicit $a_i>0$. **(c)** $B\sim AB$ if $A$ is a unit matrix with one more entry $f$ off the diagonal, for each explicit $f$.
* finitely_many_small_steps : Step 9.e. The printed statement (the correspondence file has the differences): Let $H\colon S\times[0,1]\to\mathbb R^N$ be a continuous semialgebraic map with bounded values, and let $\delta>0$. There are a number $n$ and continuous semialgebraic maps $w_0,\dots,w_n\colon S\to\mathbb R^N$ with $w_0=H(\cdot,0)$, $w_n=H(\cdot,1)$, $|w_i-w_{i+1}|\le\delta$, and $w_i(y)\in H(\{y\}\times[0,1])$ for all $y$.
* null_homotopic_changes_cited : Step 9.f. The printed statement (the correspondence file has the differences): Let $A\colon S\to\mathrm{GL}_3(\mathbb R)$ be explicit and homotopic to one constant. Then there is a model $\theta\colon S'\to S$ such that $(A\circ\theta)B\sim B$ on $S'$.
* change : Step 10.a. The printed statement (the correspondence file has the differences): Let $X_y$ be a continuous family of $4$-polytopes with one lattice and with disjoint marked facets $K_1,\dots,K_m$. For each $j$ let $F_j(y)$ be a body in the relative interior of $K_j$, let $c_j$ be an inner point of $F_j$, and let $Q_j$ be a slab from $F_j-c_j$ to $K_j-c_j$ such that $$\tag{10.1} \varphi(p_1)>\varphi(p_0)\quad\text{for each facet form $\varphi$ of $Q_j$ other than those of the two ends.}$$ Then there is a continuous family of $4$-polytopes with one lattice that has $F_1,\dots,F_m$ as disjoint facets.
* tri : Step 10.b. The printed statement (the correspondence file has the differences): It is enough to prove $(\ast)$ for systems in which all $2$-faces of all facets are triangles.
* tri_enough : Step 10.b. The printed statement (the correspondence file has the differences): It is enough to prove $(\ast)$ for systems in which all $2$-faces of all facets are triangles.
* refine_fan : Step 10.c. The printed statement (the correspondence file has the differences): Let $\Sigma$ be a fan of this kind, for one $y$. There is a piecewise linear convex function $h$ on $\mathbb R^4$, positive outside $0$, equal to $1$ at the vertices of all $F_j$ and linear on each cone $F_j$, such that its domains of linearity are the cones $F_j$ and cones that each lie in one cone of $\Sigma$.
* straight : Step 10.d. The printed statement (the correspondence file has the differences): If there is a straight family over $S$, then $F$ has an extension.
* motions : Step 10.e. The printed statement (the correspondence file has the differences): Let $C_1,\dots,C_m$ be closed convex cones in $\mathbb R^4$ that contain no line and are continuous in $y\in S$. Let $L_j(y,q)\in\mathrm{GL}_4(\mathbb R)$, $0\le q\le1$, be continuous with $L_j(y,0)=1$, such that for all $(y,q)$ the cones $L_j(y,q)C_j(y)$ meet pairwise in $0$ only. Then there are homogeneous homeomorphisms $\Upsilon_y$ of $\mathbb R^4$, continuously differentiable outside $0$ with invertible derivative, with $\Upsilon_y$ and $D\Upsilon_y$ continuous in $(y,x)$, such that $\Upsilon_y=L_j(y,1)$ in a neighbourhood of $C_j(y)\setminus\{0\}$.
* secant : Step 10.f. The printed statement (the correspondence file has the differences): Let $\Upsilon_y$ be as in Step 10.e, and let $a\ge1$, $\vartheta>0$. There is $\mu_0>0$ with the following property. Let $\Delta_y$, $y\in S$, be complete fans with one table and with continuous generators of length in $[1/a,a]$. Let $\Upsilon_y$ be linear on some of the cones of dimension $4$, and let each other cone of dimension $4$ be simplicial, with generators $v_1,\dots,v_4$ whose simplex has a distance of at least $1/a$ from $0$ and a diameter $\mu\le\mu_0$. Suppose that each vector $x$ is $\alpha_1v_1+\sum_{i>1}\alpha_i(v_i-v_1)$ with $|\alpha_1|\le|x|/\vartheta$ and $|\alpha_i|\le|x|/(\vartheta\mu)$. Then the map that is linear on each cone and equal to $\Upsilon_y$ at the generators is a homeomorphism $g_y$ of $\mathbb R^4$. So the images of the cones form a complete fan with the same table.
* deform : Step 11.a. The printed statement (the correspondence file has the differences): Let $\mathcal C_{m-1}(\mathbb R^3)$ be the space of lists $z=(z_2,\dots,z_m)$ of different points of $\mathbb R^3$, and let $\mathcal Q=\mathcal C_{m-1}(\mathbb R^3)\times\mathrm{GL}_3(\mathbb R)^{m-1}$. Let $e(u)=u/|u|$ for $u\ne0$ and $e(0)=0$. For $(z;\gamma)\in\mathcal Q$ and $0\le q\le1$ let $$f_j(z)=\sum_{k=2}^me(z_j-z_k),\qquad z_j^q=(1-q)z_j+q\,f_j(z),\qquad\gamma_j^q=(1-q)\gamma_j+q\,G(\gamma_j),$$ where $G(\gamma)$ is the orthogonal matrix that the process of Gram and Schmidt makes from the columns of $\gamma$. This is a continuous semialgebraic homotopy in $\mathcal Q$ from the identity to a map $\rho$ with values in the compact set $\mathcal Q^c=\{|z_j|\le m,\ |z_i-z_j|\ge2\ (i\ne j),\ \gamma_j\in O(3)\}$.
* st_basic : Step A.a. The printed statement (the correspondence file has the differences): Let $S$ be a basic set and let $f_1,\dots,f_s$ be regular functions on $S$ with values in $(0,1)$. There are finitely many *names* $1,\dots,n_0$, finitely many equations of the forms $$\tag{A.1} x_i+x_j=x_l+g\quad(g\in\{0,1\}),\qquad 2(x_j+3)=(x_i+2)^2,$$ and a bijection $y\mapsto x(y)$ from $S$ to the set of all solutions $x\in(0,1)^{n_0}$, regular in both directions, such that each $f_l(y)$ is one of the coordinates $x_i(y)$, and such that $|x_i-\frac23|<\frac1{1000}$ in each equation of the second form, for each solution.
* st_points : Step A.b. The printed statement (the correspondence file has the differences): A form $\psi\ne0$ on $\mathcal P_r$ that is non-negative at all sides and at all $s_i$ and $1-s_i$ is $\lambda\mathrm{ev}_q$ with $\lambda>0$ and $q\in A\times B\times[0,1]^r$.
* st_polar : Step A.c. The printed statement (the correspondence file has the differences): Let $\mathcal L\subset\mathcal P_r$ be a finite set that spans $\mathcal P_r$. A *vertex form* of $\mathcal L$ is a form $\psi\ne0$ that is non-negative on $\mathcal L$ and whose zeros in $\mathcal L$ have rank $d$. Suppose that some form is positive on $\mathcal L$, that no two elements of $\mathcal L$ are proportional, and that for each $a\in\mathcal L$ the common zeros of all vertex forms $\psi$ with $\psi(a)=0$ are the multiples of $a$. Then $\mathcal L$ is the list of the vertex vectors of a $d$-polytope cone, and its facets are given by the vertex forms.
* st_rank : Step A.d. The printed statement (the correspondence file has the differences): Let $\phi\in\mathcal P$ be a cap that is $0$ at the cells $\{x_1,x_2\}\times\{z_1,z_2\}$, $x_1\ne x_2$, $z_1\ne z_2$, and at one more cell $(x_3,z_3)$. Then each element of $\mathcal P$ that is $0$ at these five cells is a multiple of $\phi$.
* st_lattice : Step A.e. The printed statement (the correspondence file has the differences): Let $\mathcal H\subset\mathcal P$ be a finite set of caps such that **(S0)** at a cell in the hole of one cap all other caps are positive; **(S1)** cells in the holes of two different caps are never neighbours. Then the vertices of $Q=\{p\in A\times B: \phi(p)\ge0\text{ for }\phi\in\mathcal H\}$ are (a) the cells at which no cap is negative, and (b) for each $\phi\in\mathcal H$ and each pair of neighbours $c,c'$ with $\phi(c)<0<\phi(c')$ the zero of $\phi$ on the edge $cc'$ of $A\times B$. In (b) the functions that are $0$ are $\phi$ and the three sides that are $0$ on the edge. So the list of all vertices, with the functions that are $0$ there, depends only on the signs of the caps at the cells.
* st_lattice_same : Step A.e. The printed statement (the correspondence file has the differences): Let $\mathcal H\subset\mathcal P$ be a finite set of caps such that **(S0)** at a cell in the hole of one cap all other caps are positive; **(S1)** cells in the holes of two different caps are never neighbours. Then the vertices of $Q=\{p\in A\times B: \phi(p)\ge0\text{ for }\phi\in\mathcal H\}$ are (a) the cells at which no cap is negative, and (b) for each $\phi\in\mathcal H$ and each pair of neighbours $c,c'$ with $\phi(c)<0<\phi(c')$ the zero of $\phi$ on the edge $cc'$ of $A\times B$. In (b) the functions that are $0$ are $\phi$ and the three sides that are $0$ on the edge. So the list of all vertices, with the functions that are $0$ there, depends only on the signs of the caps at the cells.
* st_arsign : Step A.f. The printed statement (the correspondence file has the differences): The signs of the caps of the arithmetic at all cells do not depend on $y$. These caps are $\le0$ only at columns in $[10,N_1-3]$ and only in the rows $c-8,\dots,c+8$ around their centre rows. A chord cap is $0$ exactly at $(\xi_1,c),(\xi_2,c),(\xi_3,c\pm1),(\xi_4,c\pm1)$. A square cap is $0$ exactly at $$(e,c\pm5),\quad(e+14+\chi,c\pm5),\quad(e+2+\varsigma,c\pm7),\quad(e-2+\varrho,c\pm1).$$
* st_frameok : Step A.g. The printed statement (the correspondence file has the differences): (a) The frame caps satisfy (S0) and (S1), and no hole cell is in the first or last row or column. (b) Their signs at the cells depend only on $N_1$, $M_1$ and the order of the columns. (c) They are positive at all cells with $x\le N_1-2$ and $z\le M_1-1$.
* frame_values : Step A.g. The printed statement (the correspondence file has the differences): (a) The frame caps satisfy (S0) and (S1), and no hole cell is in the first or last row or column. (b) Their signs at the cells depend only on $N_1$, $M_1$ and the order of the columns. (c) They are positive at all cells with $x\le N_1-2$ and $z\le M_1-1$.
* st_basefacts : Step A.h. The printed statement (the correspondence file has the differences): **(B1)** $\mathcal H$ satisfies (S0) and (S1), and all caps of $\mathcal H$ are positive at the cells of the window. The signs of the caps at the cells, the set $\mathcal O$, and the vertices of $\{p\in A\times B: \mathcal H\ge0\}$ with their lists do not depend on $y$, as sets of names. **(B2)** The rim cells of the caps of $\mathcal H$ are in $\mathcal O$. Each row and each column has three cells in $\mathcal O$, and in particular all cells of the first and last row and column are in $\mathcal O$. Two cells in $\mathcal O$ are joined by a chain in $\mathcal O$ in which consecutive cells have a common row or a common column. **(B3)** For each row $j$ except the first and the last one there are three columns $i_1,i_2,i_3$, no two of them equal or cyclically consecutive, and for each $i=i_s$ a cap in $\mathcal H$ that is $0$ at $(i,j\pm1)$, $(i^+,j\pm1)$ and at $(t,j)$ for some column $t\ne i,i^+$, where $i^+$ is the next column. The same holds with rows and columns exchanged. **(B4)** Let $a$ be a side or an element of $\mathcal H$. An element of $\mathcal P$ that is $0$ at all cells of $\mathcal O$ at which $a$ is $0$ is a multiple of $a$.
* st_start_star : Step A.l. The printed statement (the correspondence file has the differences): Let $\varepsilon_2>0$. For suitable $\varkappa,\delta,K_0,\gamma$ the following holds at $\lambda^1$ and the start values of $G$. All elements of $\mathcal B$ differ from $w_0$ by less than $\varepsilon_2$ in each coefficient, and the segments $[q_0,r_i]$ are in the $\varepsilon_2$-ball of $q_0$. At $q_0$ the $w_\nu$ are $0$ and the $g_i$ are positive. At $r_i$ the $w_\nu$ with $\nu\in i$ and $g_i$ are $0$ and all other elements of $\mathcal B$ are positive. For each $\mathsf b\in\mathcal B$ write $\mathsf b=\beta_{\mathsf b}(Z-L_{\mathsf b}(x,z,s))$ on $X=x^2$. The open set $$O_{\mathsf b}=\{(x,z,s): \ L_{\mathsf b}>L_{\mathsf b'}\text{ for all other }\mathsf b'\in\mathcal B,\ L_{\mathsf b}>z^2+\tfrac12,\ s\in(0,1)^r\}$$ contains points with $|x|$ within $\varepsilon_2$ of $1$, $|z|<\varepsilon_2$ and $|s_j-\frac12|<\varepsilon_2$.
* st_steep_abd : Step A.m. The printed statement (the correspondence file has the differences): (a) At the rim cells of $Y_i$ all other $Y_l$ of this pin are positive. (b) An element of $\mathcal P_r$ that is $0$ at the $d$ rim cells of $Y_i$ is a multiple of $Y_i$. (c) After a small change of the start values the numbers $\xi_{i,k}$, $1\le k\le r+3$, are rational, and if we keep them fixed, then $c_i$, $\Delta_i$ and $\xi_{i,-}$ are regular functions of the height $Z_0$. (d) The $d$ functions $v,v',Y_0,\dots,Y_{r+1}$ are independent, where $v,v'$ are two independent functions of $(x,X)$ that are $0$ at $\mathrm{pt}(x_0)$. (e) There is a positive integer $H_0$, given by $r$ and $\rho$ only, such that for small $\varepsilon_2$ and all $K\ge1$: if some element of $\mathcal B$ or some $Y_i$ is $\le0$ at a point with $X\ge x^2$, $Z\ge z^2$ and $s\in[0,1]^r$, then $|x|,|z|<H_0$ and $X,Z<H_0^2$ there.
* st_steep_c : Step A.m. The printed statement (the correspondence file has the differences): (a) At the rim cells of $Y_i$ all other $Y_l$ of this pin are positive. (b) An element of $\mathcal P_r$ that is $0$ at the $d$ rim cells of $Y_i$ is a multiple of $Y_i$. (c) After a small change of the start values the numbers $\xi_{i,k}$, $1\le k\le r+3$, are rational, and if we keep them fixed, then $c_i$, $\Delta_i$ and $\xi_{i,-}$ are regular functions of the height $Z_0$. (d) The $d$ functions $v,v',Y_0,\dots,Y_{r+1}$ are independent, where $v,v'$ are two independent functions of $(x,X)$ that are $0$ at $\mathrm{pt}(x_0)$. (e) There is a positive integer $H_0$, given by $r$ and $\rho$ only, such that for small $\varepsilon_2$ and all $K\ge1$: if some element of $\mathcal B$ or some $Y_i$ is $\le0$ at a point with $X\ge x^2$, $Z\ge z^2$ and $s\in[0,1]^r$, then $|x|,|z|<H_0$ and $X,Z<H_0^2$ there.
* st_steep_e : Step A.m. The printed statement (the correspondence file has the differences): (a) At the rim cells of $Y_i$ all other $Y_l$ of this pin are positive. (b) An element of $\mathcal P_r$ that is $0$ at the $d$ rim cells of $Y_i$ is a multiple of $Y_i$. (c) After a small change of the start values the numbers $\xi_{i,k}$, $1\le k\le r+3$, are rational, and if we keep them fixed, then $c_i$, $\Delta_i$ and $\xi_{i,-}$ are regular functions of the height $Z_0$. (d) The $d$ functions $v,v',Y_0,\dots,Y_{r+1}$ are independent, where $v,v'$ are two independent functions of $(x,X)$ that are $0$ at $\mathrm{pt}(x_0)$. (e) There is a positive integer $H_0$, given by $r$ and $\rho$ only, such that for small $\varepsilon_2$ and all $K\ge1$: if some element of $\mathcal B$ or some $Y_i$ is $\le0$ at a point with $X\ge x^2$, $Z\ge z^2$ and $s\in[0,1]^r$, then $|x|,|z|<H_0$ and $X,Z<H_0^2$ there.
* st_pattern : Step A.n. The printed statement (the correspondence file has the differences): Let $x^\circ$ be a finite list of vectors that spans a space of dimension $d+1$ and on which some form is positive. Let $x$ run through lists near $x^\circ$. Suppose that for each vertex form of $x^\circ$ with the zero set $T$ the vectors of $x$ with names in $T$ have rank at most $d$. Then for $x$ near $x^\circ$ the lists $x$ and $x^\circ$ have the same pattern.
* st_onecut_star : Step A.o. The printed statement (the correspondence file has the differences): At and near the start values each vertex form of $x(\lambda,G)$ is $0$ at most at one $g_i$.
* st_thin_star : Step A.p. The printed statement (the correspondence file has the differences): Let $(p',G')$ be near the start values, and suppose that the set of the independent subsets of $x(\tilde\lambda(p),G)$, as sets of names, is constant for $(p,G)$ near $(p',G')$. Then the pattern of $x(\lambda,G')$ is constant for *all* $\lambda$ near $\lambda':=\tilde\lambda(p')$.

=== FIDELITY
What the Lean statements say that the printed text does not, and what they leave out; and the file with the hand proof. The printed statements are quoted above and in `CORRESPONDENCE.md`.
* face_theorem : One Lean equivalence for all `j` and `d` gives (i), (ii) and the range (iii). Hand proof: `Library/FaceExactDim/Main.lean`.
* theoremADim : The Lean statement says "projectively unique" for the labelled polytope. Hand proof: `Library/FacetAllDim/Main.lean`.
* corollary_maps : Theorem B (restriction to a facet): The theorem is the last two of the three parts of `corollary_maps`: `MapsII d` for `d ≥ 5`, and its negation for each `d ≤ 4`. Corollary 1.2: The first of the three parts of the Lean theorem. The other two are Theorem B. Hand proof: `Library/MarkedFacetSteps/MarkedFaces.lean`.
* theorem_B : (ii) holds in Lean for each `d` and without the bound on the dimensions of the faces. Hand proof: `Library/MarkedFacetSteps/MarkedFaces.lean`.
* corollary_C : The Lean theorem is for a list of marked faces. The printed statement is the case of one face. Hand proof: `Library/MarkedFaces/NumberFields.lean`.
* corollary_sets : Semialgebraic sets are given by polynomials with real algebraic coefficients. The library proves that these are the same sets as with rational coefficients (`semiAlgA_iff`). Hand proof: `Library/MarkedFacetSteps/ShapeSets.lean`.
* one_lattice : The vectors are `(1, x)` in Lean and `(x, 1)` in print. Hand proof: `Library/MarkedFacetSteps/OneLattice.lean`.
* theorem_onlyif : The first sentence holds in Lean for each continuous choice of the forms and each choice of the corners. The facets are indexed by any finite set with at least two elements, and the reference facet is any of them. Hand proof: `Library/MarkedFacetSteps/JointFacets.lean`.
* theorem_two : Holds in Lean for each semialgebraic choice of the forms, and for compact `S` for each continuous choice. The two facets have the indices 0 and 1. Hand proof: `Library/MarkedFacetSteps/JointFacets.lean`.
* theorem_compact : The last line of `Theorem_G_a`, and the last part of `theorem_compact`, on a contractible `S`, are not printed in the paper. There the Lean statement says more. One Lean theorem for each of the two parts. The facets are indexed by any finite set with at least two elements. Hand proof: `Library/MarkedFacetSteps/JointFacets.lean`.
* theorem_bounded : The facets are indexed by any finite set with at least two elements. Hand proof: `Library/MarkedFacetSteps/JointFacets.lean`.
* fields_and_topology_automatic : Holds in Lean for each set `S` of points, not only for basic sets. Hand proof: `Library/MarkedFacetSteps/AnalysisSteps.lean`.
* closed_model_and_bounded_coordinates : No difference in content. Hand proof: `Library/MarkedFacetSteps/AnalysisSteps.lean`.
* small_functions : "Semialgebraic" is: a finite union of sets given by polynomials with real algebraic coefficients. Hand proof: `Library/MarkedFacetSteps/AnalysisSteps.lean`.
* facet_forms : One list of integer polynomials serves for all realizations. The form is `≥ 0` on the polytope and 0 exactly on the convex hull of the facet. Hand proof: `Library/MarkedFacetSteps/FacetForms.lean`.
* slack1 : Holds in Lean for each dimension `d ≥ 1`, with the forms of the paper. Hand proof: `Library/MarkedFacetSteps/SlackFlag.lean`.
* flag_step : Holds in Lean for each dimension. Hand proof: `Library/MarkedFacetSteps/SlackFlag.lean`.
* slack2 : Holds in Lean for each dimension `d ≥ 1`. The proof in `Library/` counts ranks for the faces of the cone and does not use induction on `d`. Hand proof: `Library/MarkedFacetSteps/SlackFlag.lean`.
* families_host : The space of the paper has the dimension `r + 5` with `r = d - 4`. A star is given by the list of its forms (`PT4.Dm.Star`): the forms have the common kernel 0; at each point of the cone the forms that are 0 there are independent, together with `h`; each form has a facet; some vector has `h < 0 < p_i`. That this is the printed Definition 4.1, with the words "simple polytope", is `star_iff` in `PrintedStar.lean`. "Every neighbourhood of `p^0` contains a non-empty open set" is written as: `p^0` lies in the closure of the interior. Lean does not ask that the members of the family are stars, and it says over which fields the points are. Hand proof: `Library/Family/Host.lean`.
* good_near : The first sentence has the number `ε/2`. The second one is for each linear bijection with a rational matrix and rational positive factors. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* good_image : The first sentence has the number `ε/2`. The second one is for each linear bijection with a rational matrix and rational positive factors. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* prism : Step 4.b: `prism_table` adds the table of `X_y` that the later steps use. The dimension is `D ≥ 2` in Lean, and `D ≥ 3` in print. Step 4.c: A part of the Lean theorem of Step 4.b. Hand proof: `Library/MarkedFacetSteps/Prism.lean`.
* prism_table : `prism_table` adds the table of `X_y` that the later steps use. The dimension is `D ≥ 2` in Lean, and `D ≥ 3` in print. Hand proof: `Library/MarkedFacetSteps/Prism.lean`.
* corner_many : Holds in Lean for each number `R ≥ 3` of the points and for `D ≥ 2`. The proof in `Library/` is by general position. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* star_formula : Four Lean theorems. The Lean bound for `ω` is weaker than the printed one. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/CutShape.lean`.
* mu_reg : The sentence that the coordinates are regular in `y`. The printed list has four Lean theorems. Hand proof: `Library/MarkedFacetSteps/CutShape.lean`.
* starw : Four Lean theorems. The Lean bound for `ω` is weaker than the printed one. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/CornerStar.lean`.
* good_vectors : Four Lean theorems. The Lean bound for `ω` is weaker than the printed one. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/CornerStar.lean`.
* shape : Parts (a) to (d) are one Lean theorem, for each `κ` below a bound. The Lean conditions on `β` and `ω` are weaker than the printed ones. The proof of (b) in `Library/` uses the good stars. Hand proof: `Library/MarkedFacetSteps/CutShape.lean`.
* frame_bracket : One Lean theorem for each of the three sentences, with the numbers of the paper. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* frame_cross : One Lean theorem for each of the three sentences, with the numbers of the paper. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* frame_eigen : One Lean theorem for each of the three sentences, with the numbers of the paper. Hand proof: `Library/MarkedFacetSteps/StarFrame.lean`.
* union_one_lattice : The claims are on the cones over the polytopes. The data of the construction (the tables of the polytopes `X_y`, the slope forms, the small number `ε`, the hosts with their properties) are the hypothesis `Gluing`. The theorems `gluing_exists` and `whole` prove that such data exist for the prisms of Step 4.b and each regular family over a closed non-empty `S`, in dimension at least 3. Polytopes are cones in `ℝ^(D+2)`. Hand proof: `Library/MarkedFacetSteps/GluedLattice.lean`.
* whole : Step 4.h: The claims are on the cones over the polytopes. The hypothesis `Gluing` is explained at `union_one_lattice`. Step 4.k: Equivalence is written with one linear bijection and positive factors. Hand proof: `Library/MarkedFacetSteps/GluedFamily.lean`.
* ev1 : A realization is given by the vectors of its vertices and the forms of its facets. The hypothesis `Gluing` is explained at `union_one_lattice`. Hand proof: `Library/MarkedFacetSteps/GluedLattice.lean`.
* ev2 : Holds for all data with the conclusion of Step 4.i. The hypothesis `Gluing` is explained at `union_one_lattice`. Hand proof: `Library/MarkedFacetSteps/GluedLattice.lean`.
* ev3 : Equivalence is written with one linear bijection and positive factors. The hypothesis `Gluing` is explained at `union_one_lattice`. Hand proof: `Library/MarkedFacetSteps/GluedLattice.lean`.
* every : Equivalence is written with one linear bijection and positive factors. The hypothesis `Gluing` is explained at `union_one_lattice`. Hand proof: `Library/MarkedFacetSteps/GluedLattice.lean`.
* every_carrier_has_a_polytope : Holds in Lean for each non-empty basic set `S`, for `d ≥ 4`. Hand proof: `Library/MarkedFacetSteps/CarrierPolytope.lean`.
* gluing_two_carriers : The complete list of the facets of the sum is a part of the Lean statement. Holds for each non-empty basic set `S`. Hand proof: `Library/MarkedFacetSteps/CarrierSum.lean`.
* prep : `S` need not be closed. The printed statement does not name the new vertices. The proof in `Library/` takes other points than the printed proof. Hand proof: `Library/MarkedFacetSteps/Preparation.lean`.
* trunc : `trunc` states the claim for every regular list `e` with `K e_(i+1) ≤ e_i`, for one regular function `K`. `truncation_with_small_functions` in `CarrierSentences.lean` gives Steps 7.a and 7.b together, for a non-empty closed `S`, with small functions of the printed form `1/(C(1+|y|^2)^N)`. `small_list` there is only the list of these functions. `truncation_with_small_functions` does not state that `X'_y` lies in `X_y`; it follows from `e_D = 0`. Hand proof: `Library/MarkedFacetSteps/Truncation.lean`.
* prep_trunc : Steps 7.a and 7.b together: the hypotheses are those of Step 7.a only, and there are regular functions `e_r` with the properties. The notes at `trunc` hold here also. Hand proof: `Library/MarkedFacetSteps/Truncation.lean`.
* realModel : In part (c) `f` is semialgebraic coordinate by coordinate. `SemialgebraicFunctions` (`Challenge.lean`) are the continuous functions with a semialgebraic graph, with real algebraic coefficients. `IsModel` is the word of Definition 1.5, and the length is the Euclidean one. The paper cites theorems of real algebraic geometry for (c); the Lean proof has none as a hypothesis. (a) is `realModel`, for any number of facets. (b) is `extRealC` for closed `S` and semialgebraic families, and `extRealK` for compact `S` and continuous families, for at least two facets. `extRealC_all` and `extRealK_all` are part (b) for every number of facets, also for one facet and for none. The hypothesis gives the facet forms in the same class of functions and vectors that are exactly those of the family. A printed family always has them (Step 2.d and a positive rescaling); this remark has no Lean statement. Hand proof: `Library/FacetsJointCompact/ExtensionReal.lean`.
* extRealC : Part (b) for a closed `S` and a semialgebraic family, for at least two facets. The notes at `realModel` hold here also. Hand proof: `Library/MarkedFacetsExact/Approximation.lean`.
* extRealK : Part (b) for a compact `S` and a continuous family, for at least two facets. The notes at `realModel` hold here also. Hand proof: `Library/FacetsJointCompact/Approximation.lean`.
* directions : Holds for each number `m ≥ 2` of facets. Hand proof: `Library/MarkedFacetSteps/JointChoices.lean`.
* choices_continuous : Two Lean theorems: `S` is any topological space, or `S` is any semialgebraic set. The statement on linear bijections and positive factors is stated once, in the first theorem. Hand proof: `Library/MarkedFacetSteps/JointChoices.lean`.
* choices_semialgebraic : Two Lean theorems: `S` is any topological space, or `S` is any semialgebraic set. The statement on linear bijections and positive factors is stated once, in the first theorem. Hand proof: `Library/MarkedFacetSteps/JointChoices.lean`.
* split : `S` is any topological space, and the number of facets is any finite number. Hand proof: `Library/MarkedFacetSteps/PointsFrames.lean`.
* sa_homotopy : One hypothesis: `BCR937`, that is Corollary 9.3.7 with Proposition 5.2.3 (p. 99) of Bochnak, Coste and Roy, *Real Algebraic Geometry* (Springer 1998). The hypothesis asks for less than the two together give: the points of the smaller set need not stay fixed. The coefficients in the hypothesis are real algebraic numbers. The corollary holds over the field of these numbers, and the proposition carries it to the real numbers. For compact `S` the second theorem has no such hypothesis. Hand proof: `Library/MarkedFacetSteps/SaHomotopy.lean`.
* sa_homotopy_compact : The case of a compact `S`. It has no cited hypothesis. Hand proof: `Library/MarkedFacetSteps/SaHomotopy.lean`.
* flags : `S` is any topological space. Hand proof: `Library/MarkedFacetSteps/FlagFrames.lean`.
* two_facets : `S` is any topological space, and the forms and corners are any choice. The two Lean proofs use no cited theorem. The printed one does. Hand proof: `Library/MarkedFacetSteps/FlagFrames.lean`.
* disjoint_facets : `S` is any topological space. The proof in `Library/` moves points along paths of edges. The printed one uses another argument. Hand proof: `Library/MarkedFacetSteps/FlagFrames.lean`.
* rules_for_slabs : Holds for each class of functions that is closed as the explicit functions are. Hand proof: `Library/MarkedFacetSteps/SlabRules.lean`.
* cuts : The case of no negative vertex is included. Holds for each class of functions that is closed as the explicit functions are. Hand proof: `Library/MarkedFacetSteps/SlabCuts.lean`.
* to_tetrahedron : The matrix and the vector are given by a corner of the body. Holds for each class of functions that is closed as the explicit functions are. Hand proof: `Library/MarkedFacetSteps/SlabCuts.lean`.
* single_matrices : The proof in `Library/` uses corners of bodies. Holds for each class of functions that is closed as the explicit functions are. Hand proof: `Library/MarkedFacetSteps/SlabMatrices.lean`.
* finitely_many_small_steps : `S` is any semialgebraic set. The Lean proof does not use the cited theorem of the print. Hand proof: `Library/MarkedFacetSteps/AnalysisSteps.lean`.
* null_homotopic_changes_cited : One hypothesis: `BCR937`, that is Corollary 9.3.7 with Proposition 5.2.3 (p. 99) of Bochnak, Coste and Roy, *Real Algebraic Geometry* (Springer 1998). The hypothesis asks for less than the two together give: the points of the smaller set need not stay fixed. The coefficients in the hypothesis are real algebraic numbers. The corollary holds over the field of these numbers, and the proposition carries it to the real numbers. The hypothesis is used only for a set `S` that is not compact: the second part of the Lean theorem, for compact `S`, does not have it. Hand proof: `Library/MarkedFacetSteps/NullHomotopic.lean`.
* change : `S` is any topological space. Two hypotheses of the print are not needed: that `F_j` lies in the relative interior of `K_j`, and that `c_j` is an inner point of `F_j`. Hand proof: `Library/MarkedFacetSteps/FacetChange.lean`.
* tri : `S` is compact and Hausdorff. Lean says that the joint frame map of the new family is null-homotopic. It does not say that the joint frame maps of the two families are homotopic to each other. The proof of the null-homotopy in `Library/` uses the sufficiency theorem for compact `S`. Hand proof: `Library/MarkedFacetSteps/Triangles.lean`.
* tri_enough : The printed sentence itself, for a compact Hausdorff space `S`: if each system with triangles only and a null-homotopic frame map has an extension, then each system with a null-homotopic frame map has one. Hand proof: `Library/MarkedFacetSteps/Triangles.lean`.
* refine_fan : The function `h` of the Lean proof is another one than in print. The printed statement asks only that one exists. Hand proof: `Library/MarkedFacetSteps/ConvexRefinement.lean`.
* straight : `S` is compact, Hausdorff and not empty. The Lean proof is not the printed one. Hand proof: `Library/MarkedFacetSteps/StraightFamily.lean`.
* motions : Holds in each Euclidean space, for each compact `S`. Hand proof: `Library/MarkedFacetSteps/Motions.lean`.
* secant : Holds in each finite dimension, and the cones need not be simplicial. The Lean proof uses a contraction in the place of the invariance of domain. Hand proof: `Library/MarkedFacetSteps/SecantMaps.lean`.
* deform : No difference in content. Hand proof: `Library/MarkedFacetSteps/CompactDeformation.lean`.
* st_basic : No difference in content. Hand proof: `Library/MarkedFacetSteps/BasicSquare.lean`.
* st_points : No difference in content. Hand proof: `Library/MarkedFacetSteps/CapLattice.lean`.
* st_polar : Holds in each real normed space of dimension `d + 1`. Hand proof: `Library/MarkedFacetSteps/CapLattice.lean`.
* st_rank : No difference in content. Hand proof: `Library/MarkedFacetSteps/CapLattice.lean`.
* st_lattice : The condition on the signs of the coefficients is not needed in Lean. Hand proof: `Library/MarkedFacetSteps/CapLattice.lean`.
* st_lattice_same : The condition on the signs of the coefficients is not needed in Lean. Hand proof: `Library/MarkedFacetSteps/CapLattice.lean`.
* st_arsign : `Y` is any set of values with the printed equations and bounds. Hand proof: `Library/MarkedFacetSteps/BaseHost.lean`.
* st_frameok : (c) is proved for all `x < N_1`. The print has `x ≤ N_1 - 2`. Hand proof: `Library/MarkedFacetSteps/FrameCaps.lean`.
* frame_values : Not a printed sentence. It shows that the caps of `st_frameok` have the values of the printed list of the frame caps. Hand proof: `Library/MarkedFacetSteps/FrameCaps.lean`.
* st_basefacts : (B1) to (B4) are one Lean theorem. `Y` is any set of values with the printed equations and bounds. Hand proof: `Library/MarkedFacetSteps/BaseHost.lean`.
* st_start_star : The star is given in the coordinates of the paper. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/StarWindow.lean`.
* st_steep_abd : Three Lean theorems, for (a), (b), (d), for (c) and for (e). The number `ρ` is any real number. Hand proof: `Library/MarkedFacetSteps/SteepCaps.lean`.
* st_steep_c : Three Lean theorems, for (a), (b), (d), for (c) and for (e). The number `ρ` is any real number. Hand proof: `Library/MarkedFacetSteps/SteepCaps.lean`.
* st_steep_e : Three Lean theorems, for (a), (b), (d), for (c) and for (e). The number `ρ` is any real number. Hand proof: `Library/MarkedFacetSteps/SteepCaps.lean`.
* st_pattern : The positive form of the print is not needed. Hand proof: `Library/MarkedFacetSteps/ConstantPattern.lean`.
* st_onecut_star : Lean says "for all small `γ`". The print fixes one small `γ`. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/StarWindow.lean`.
* st_thin_star : The rows `R_k` are real numbers with the printed bounds. That `n_* R_k` is an integer comes from the choice of `N` and has no statement here. Stars are given as in `families_host`. Hand proof: `Library/MarkedFacetSteps/StarWindow.lean`.
-/

/-!
# Universality for projective realization spaces of polytopes and the joint position of marked facets: the numbered statements

The statements of the paper that have a proof in Lean. A statement with several parts can be several theorems. Each proof is one use of the theorem of the same name in
`Library/`, and the statement is a copy of the one there. `CLAIMS.tsv` lists the printed numbers, and `CORRESPONDENCE.md` compares each statement with the printed text.
-/

namespace MarkedFacets

section
open MvPolynomial Module
open PT4.Hd
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G PT4.GConv
open PT4Fin (hom)

/-- **Theorem A.** -/
theorem face_theorem : FaceTheorem :=
  PT4.Hd.face_theorem

end

section
open PT4.Dim

/-- **Corollary 1.1.** -/
theorem theoremADim : TheoremADim :=
  PT4.Dim.theoremADim

end

section
open MvPolynomial Module
open PL4F
open PT4.G PT4.GConv PT4.Mp
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (hom IsFacet)

/-- **Theorem B, Corollary 1.2.** -/
theorem corollary_maps : (∀ d, 4 ≤ d → MapsI d) ∧ (∀ d, 5 ≤ d → MapsII d) ∧ ∀ d, d ≤ 4 → ¬ MapsII d :=
  PL4F.corollary_maps

end

section
open MvPolynomial Module
open PL4F
open PT4.G PT4.GConv PT4.Mp
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (hom IsFacet)

/-- **Theorem C.** -/
theorem theorem_B : (∀ d, 4 ≤ d → BOccurs d ∧ BOnly d) ∧ ∀ d, d ≤ 3 → ¬ BOccurs d :=
  PL4F.theorem_B

end

section
open Module PT4.G
open PT4.Cor
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Dma (IsFacesMap faces_only)

/-- **Corollary 1.3.** -/
theorem corollary_C : FieldsTheorem ∧ LeastFields :=
  PT4.Cor.corollary_C

end

section
open MvPolynomial Module
open PL4S
open PT4.G PT4.Sa
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- **Corollary 1.4.** -/
theorem corollary_sets (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (hr : ∀ j, r j < d) (G : ∀ j, I j → Fin (r j) → ℝ) (hG : ∀ j, IsPolytope (G j)) (X : Set (∀ j, Cls (G j))) :
    (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ Apart e ∧ (∀ (w : Real P) j, ∃ G' : Real (G j), FaceAs G'.1 w.1 (e j)) ∧
      {c | ∃ w : Real P, ∀ j, ∃ G' : Real (G j), cl G' = c j ∧ FaceAs G'.1 w.1 (e j)} = X) ↔ X.Nonempty ∧ SemiAlgA (Lists X) :=
  PL4S.corollary_sets d hd m I r hr G hG X

end

section
open Module MvPolynomial
open PL4O
open PT4.G PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom IsFacet)

/-- **Theorem D.** -/
theorem one_lattice (d : ℕ) (hd : 4 ≤ d) (n : ℕ) (S : Set (Fin n → ℝ)) (hS : Basic S) (ne : S.Nonempty) (A : Type) [Finite A] (X : S → A → Fin d → ℝ)
    (Xr : ∀ a k, Reg (Subtype.val : S → Fin n → ℝ) fun y => X y a k) (hX : ∀ y, IsPolytope (X y)) (Xf : ∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z)
    (F : Set (Set A)) (hF : ∀ y, ∀ G ∈ F, IsFacet (X y) G) (dis : ∀ G ∈ F, ∀ G' ∈ F, G ≠ G' → Disjoint G G') (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ F, a ∈ G} → V) (Θ : Cls P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ Function.Injective e ∧ Biregular Θ.toEquiv ∧
      (∀ G ∈ F, IsFacet P (e '' {a | a.1 ∈ G}) ∧ ∀ y, ∀ Z ⊆ G, IsFace (X y) Z → IsFace P (e '' {a | a.1 ∈ Z})) ∧
      ∀ w : Real P, ∃ (T : Eh d ≃ₗ[ℝ] Eh d) (c : {a // ∃ G ∈ F, a ∈ G} → ℝ), ∀ a, 0 < c a ∧ T (hom (X (Θ (cl w))) a.1) = c a • hom w.1 (e a) :=
  PL4O.one_lattice d hd n S hS ne A X Xr hX Xf F hF dis N

end

section
open Module Matrix PT4.Ari unitInterval
open PL4J
open PT4.Dm (EV)
open PT4.Fp (Reg)
open PT4.Jc (IsModel Expl CD CDT basic_dn)
open PT4.Jl (Fc Fac3 Ft Cor CV Pos2 frm nr IsSys RealizedF JointF)
open PT4.Jf (CsF CsG NullG M3 csF_eq csG_eq)
open PT4.Mf (JointM IsSysM PosM RealizedM mM sgm NullW NullFrMG NullFrMN M4 sysM_iff)
open PT4.JqE (RelA AllFr A_uniq A_ex)
open PT4.G (Cls cl cl_eq cl_surj comb_symm comb_trans proj_symm proj_refl Biregular)
open PT4Fin (Eh hom IsFacet)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- **Theorem E.** -/
theorem theorem_onlyif (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (R : Realized E H g) (j0 : J) :
    (∀ A, IsFrameMap (Ct (Basic E H)) L g j0 A → NullW j0 (Ct (I × Basic E H)) A) ∧ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A :=
  PL4J.theorem_onlyif ne J2 S R j0

end

section
open Module Matrix PT4.Ari unitInterval
open PL4J
open PT4.Dm (EV)
open PT4.Fp (Reg)
open PT4.Jc (IsModel Expl CD CDT basic_dn)
open PT4.Jl (Fc Fac3 Ft Cor CV Pos2 frm nr IsSys RealizedF JointF)
open PT4.Jf (CsF CsG NullG M3 csF_eq csG_eq)
open PT4.Mf (JointM IsSysM PosM RealizedM mM sgm NullW NullFrMG NullFrMN M4 sysM_iff)
open PT4.JqE (RelA AllFr A_uniq A_ex)
open PT4.G (Cls cl cl_eq cl_surj comb_symm comb_trans proj_symm proj_refl Biregular)
open PT4Fin (Eh hom IsFacet)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}
variable {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- **Theorem F.** -/
theorem theorem_two (ne : (Basic E H).Nonempty) (S : SysFam E H L g) :
    (∀ M, IsFrame2 (CsF (Basic E H)) L g M → (Realized E H g ↔ NullG (CsG (Basic E H)) M)) ∧ (IsCompact (Basic E H) → ∀ M, IsFrame2 (Ct (Basic E H)) L g M → (Realized E H g ↔ NullG (Ct (I × Basic E H)) M)) :=
  PL4J.theorem_two ne S

end

section
open Module Matrix PT4.Ari unitInterval
open PL4J
open PT4.Dm (EV)
open PT4.Fp (Reg)
open PT4.Jc (IsModel Expl CD CDT basic_dn)
open PT4.Jl (Fc Fac3 Ft Cor CV Pos2 frm nr IsSys RealizedF JointF)
open PT4.Jf (CsF CsG NullG M3 csF_eq csG_eq)
open PT4.Mf (JointM IsSysM PosM RealizedM mM sgm NullW NullFrMG NullFrMN M4 sysM_iff)
open PT4.JqE (RelA AllFr A_uniq A_ex)
open PT4.G (Cls cl cl_eq cl_surj comb_symm comb_trans proj_symm proj_refl Biregular)
open PT4Fin (Eh hom IsFacet)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- **Theorem G.** -/
theorem theorem_compact (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) :
    (∀ j0 A, IsFrameMap (Ct (Basic E H)) L g j0 A → (Realized E H g ↔ NullW j0 (Ct (I × Basic E H)) A)) ∧ (ContractibleSpace (Basic E H) → Realized E H g) :=
  PL4J.theorem_compact ne co J2 S

end

section
open Module Matrix PT4.Ari unitInterval
open PL4J
open PT4.Dm (EV)
open PT4.Fp (Reg)
open PT4.Jc (IsModel Expl CD CDT basic_dn)
open PT4.Jl (Fc Fac3 Ft Cor CV Pos2 frm nr IsSys RealizedF JointF)
open PT4.Jf (CsF CsG NullG M3 csF_eq csG_eq)
open PT4.Mf (JointM IsSysM PosM RealizedM mM sgm NullW NullFrMG NullFrMN M4 sysM_iff)
open PT4.JqE (RelA AllFr A_uniq A_ex)
open PT4.G (Cls cl cl_eq cl_surj comb_symm comb_trans proj_symm proj_refl Biregular)
open PT4Fin (Eh hom IsFacet)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- **Theorem G.** -/
theorem theorem_bounded (ne : (Basic E H).Nonempty) (J2 : 2 ≤ Fintype.card J) (S : SysFam E H L g) (B : Bounded E H L g) :
    (∀ j0, Realized E H g ↔ ∃ A, IsFrameMap (CsF (Basic E H)) L g j0 A ∧ NullW j0 (CsG (Basic E H)) A) ∧
    ((∃ (c : I × Basic E H → Basic E H) (y0 : Basic E H), (∀ i, (fun x => (c x).1 i) ∈ CsG (Basic E H)) ∧ (∀ y, c (0, y) = y0) ∧ ∀ y, c (1, y) = y) → Realized E H g) :=
  PL4J.theorem_bounded ne J2 S B

end

section
open MvPolynomial Filter Topology
open PaperM

/-- **Step 2.a.** -/
theorem fields_and_topology_automatic {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : PT4.G.Cls v ≃ S)
    (θ : PT4.G.Real v → S) (hθ : ∀ w, Θ (PT4.G.cl w) = θ w) (θr : ∀ n, PT4.G.Reg (PT4.G.coord (v := v)) fun w => (θ w).1 n)
    (W : S → PT4.G.Real v) (hW : ∀ y, PT4.G.cl (W y) = Θ.symm y) (Wr : ∀ x i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i) :
    (Continuous Θ ∧ Continuous Θ.symm) ∧ ∀ (c : PT4.G.Cls v) (L : Subfield ℝ), PT4.G.Over c L ↔ ∀ n, (Θ c).1 n ∈ L :=
  PaperM.fields_and_topology_automatic Θ θ hθ θr W hW Wr

end

section
open MvPolynomial Filter Topology
open PaperM
variable {s α β : Type}

/-- **Step 2.b.** -/
theorem closed_model_and_bounded_coordinates [Finite s] [Finite α] [Finite β] (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) :
    PT4.G.Basic (modelSet g h) ∧ IsClosed (modelSet g h) ∧
    (∀ (y : sysSet g h), (∀ i, (toModel g h y).1 (.inl i) = y.1 i) ∧ ∀ b, (toModel g h y).1 (.inr b) = 1 / aeval y.1 (h b)) ∧
    ((∀ n, PT4.G.Reg (Subtype.val : sysSet g h → s → ℝ) fun y => (toModel g h y).1 n) ∧
      ∀ i, PT4.G.Reg (Subtype.val : modelSet g h → s ⊕ β → ℝ) fun x => ((toModel g h).symm x).1 i) ∧
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)), (∀ y ∈ S, ∀ k, uCoord y k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ y ∈ S, 0 < uCoord y (Fin.last n)) ∧
      (∀ y ∈ S, ∀ i : Fin n, y i = uCoord y i.castSucc / uCoord y (Fin.last n)) ∧
      (∀ i : Fin n, PT4.G.Reg (fun y : S => uCoord y.1) fun y => y.1 i) ∧ ∀ k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => uCoord y.1 k :=
  PaperM.closed_model_and_bounded_coordinates g h

end

section
open MvPolynomial Filter Topology
open PaperM

/-- **Step 2.c.** -/
theorem small_functions {k : Type} [Fintype k] {S : Set (k → ℝ)} (hS : IsClosed S) (_hne : S.Nonempty) (sS : PT4.Jc.SAlg S)
    {Γ : Set (k ⊕ Unit → ℝ)} (sΓ : PT4.Jc.SAlg Γ) (_hΓ : ∀ (y : k → ℝ) (ε : ℝ), (Sum.elim y fun _ => ε) ∈ Γ → y ∈ S ∧ 0 < ε ∧ ε ≤ 1)
    (H : ∀ y0 ∈ S, ∃ O ∈ 𝓝 y0, ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ y ∈ O ∩ S, ∀ ε : ℝ, 0 < ε → ε < ε0 → (Sum.elim y fun _ => ε) ∈ Γ) :
    ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ((C : ℝ) * (1 + ∑ i, y i ^ 2) ^ N)⁻¹ → (Sum.elim y fun _ => ε) ∈ Γ :=
  PaperM.small_functions hS _hne sS sΓ _hΓ H

end

section
open Module Matrix
open PaperM
open PaperM.Car
open PT4.Dm (EV Pol)
open PT4.Dma.C1 (ve)
open PU6 (IsPolytope)
open PT4Fin (IsFacet)

/-- **Step 2.d.** -/
theorem facet_forms {n : ℕ} {V : Type} [Fintype V] (g : Set V) (k : V) :
    (∃ p : Fin (n + 2) → MvPolynomial (V × Fin (n + 1)) ℤ, ∀ (w : V → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ),
      ng w g k x = MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p 0) + ∑ i, MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p i.succ) * x i) ∧
    ∀ w : V → Fin (n + 1) → ℝ, IsPolytope w → IsFacet w g → k ∉ g →
      (∀ x ∈ convexHull ℝ (Set.range w), 0 ≤ ng w g k x) ∧ (∀ x ∈ convexHull ℝ (Set.range w), ng w g k x = 0 ↔ x ∈ convexHull ℝ (w '' g)) ∧ ∀ v, ng w g k (w v) = 0 ↔ v ∈ g :=
  PaperM.facet_forms g k

end

section
open Module MvPolynomial
open PL.M5
open PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G (Reg coord)
open PT4Fin (Eh hom)
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- **Step 3.a.** -/
theorem slack1 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1) (w w' : PT4.G.Real v) :
    IsProjIso w.1 w'.1 (Equiv.refl V) ↔ ∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, Mw (v := v) w'.1 k (a, g) = r a * s g * Mw (v := v) w.1 k (a, g) :=
  PL.M5.slack1 hv hk w w'

end

section
open Module MvPolynomial
open PL.M5
open PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G (Reg coord)
open PT4Fin (Eh hom)
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- **Step 3.b.** -/
theorem flag_step [Finite V] (hv : IsPolytope v) (T : SimpleGraph (V ⊕ Fac v)) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) :
    (∀ m ∈ NF v T, (∀ i k, i < k → m (a i, g k) = 0) ∧ (∀ i, m (a i, g i) ≠ 0) ∧ (Matrix.of fun i Z => m (i, Z)).rank = d + 1) ∧
    ∃ c : Fac v → Fin (d + 1) → NF v T → ℝ, (∀ h k, Reg (Subtype.val : NF v T → V × Fac v → ℝ) (c h k)) ∧ ∀ (m : NF v T) h i, m.1 (i, h) = ∑ k, c h k m * m.1 (i, g k) :=
  PL.M5.flag_step hv T F A

end

section
open Module MvPolynomial
open PL.M5
open PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G (Reg coord)
open PT4Fin (Eh hom)
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- **Step 3.c.** -/
theorem slack2 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1)
    {t : Fin (n + 1 + 2) → Set V} (F : CFlag v t) {a : Fin (n + 1 + 1) → V} {g : Fin (n + 1 + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (hm : m ∈ NF v T) :
    ∃ (w : PT4.G.Real v) (B : Eh (n + 1) ≃ₗ[ℝ] (Fin (n + 1 + 1) → ℝ)) (c : V → ℝ), (∀ i, 0 < c i ∧ B (1, w.1 i) = c i • fun j => m (i, g j)) ∧
      (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) ∧
      ∀ m' ∈ NF v T, (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m' (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) → m' = m :=
  PL.M5.slack2 hv hT hk F A hm

end

section
open PT4.Fh

/-- **Theorem 4.2.** -/
theorem families_host : ∀ r : ℕ, PT4.Fdm.FamHostR (r + 5) :=
  PT4.Fh.families_host

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)

/-- **Step 4.a.** -/
theorem good_near {m : ℕ} {I : Type} [Fintype I] {ε : ℝ} {h0 h : EV m} {p0 p : I → EV m} (G : GoodWith ε h0 p0) (S : Star h p)
    (hh : ∀ a, |h a - h0 a| < ε / 2) (hp : ∀ e a, |p e a - p0 e a| < ε / 2) : GoodWith (ε / 2) h p :=
  PLM3.good_near G S hh hp

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)

/-- **Step 4.a.** -/
theorem good_image {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarR h p) (L : EV m ≃ₗ[ℝ] EV m) (Lr : ∀ i j, ∃ x : ℚ, L (Pi.single j 1) i = x)
    {a : ℚ} {b : I → ℚ} (a0 : 0 < a) (b0 : ∀ e, 0 < b e) (hh : ∀ y, h' ⬝ᵥ L y = a * (h ⬝ᵥ y)) (hp : ∀ e y, p' e ⬝ᵥ L y = b e * (p e ⬝ᵥ y)) : FGoodStarR h' p' :=
  PLM3.good_image G L Lr a0 b0 hh hp

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.Fdm PT4.GConv PT4.Mk
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsFace IsCombIso)
open PT4.Fa (Reg.one Reg.zero)
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]

/-- **Step 4.b, Step 4.c.** -/
theorem prism (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ ∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y) :=
  PLM3.prism hD cl F hF hc hr y0 n nr hn

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.Fdm PT4.GConv PT4.Mk
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsFace IsCombIso)
open PT4.Fa (Reg.one Reg.zero)
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]

/-- **Step 4.b.** -/
theorem prism_table (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ (∀ o a, Reg E0 H0 fun y => pf (n y) (e y / 2) o a) ∧
      (∃ (_ : Fintype (Flags (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O), ∀ y, Rlz C (fun nn => pf (n y) (e y / 2) (some nn)) (pf (n y) (e y / 2) none) (sht D) (fun c => Prm.em (1, U y c) 1) fun i => Prm.em (1, F y i) 0) ∧
      ∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y) :=
  PLM3.prism_table hD cl F hF hc hr y0 n nr hn

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)

/-- **Step 4.d.** -/
theorem corner_many (D : ℕ) (hD : 2 ≤ D) (μ : Type) [Fintype μ] : ∃ a : Fin 3 ⊕ μ → Fin D → ℚ, ∃ δ : ℝ, 0 < δ ∧
    ∀ α : Fin 3 ⊕ μ → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → CornerOK α :=
  PLM3.corner_many D hD μ

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}

/-- **Step 4.e.** -/
theorem star_formula (R : Rlz C H ph s u f) (e0 : 0 < ε) (v : G) :
    (∀ t : EV (D + 2), ∃! c : (Fin (D + 1) → ℝ) × ℝ, t = ∑ m, c.1 m • H (C.Hv v m) + c.2 • s) ∧
    (∀ t y : EV (D + 2), t ⬝ᵥ y = (t ⬝ᵥ u v) * (s ⬝ᵥ y) + ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (H (C.Hv v m) ⬝ᵥ y)) ∧
    (∀ y, cap C H s ω ε v ⬝ᵥ y / ε = ∑ m, H (C.Hv v m) ⬝ᵥ y / ε - ω * (s ⬝ᵥ y)) ∧
    ∀ a r y, KF C T H ph s th ε κ w (.inr (C.ed v a, r)) ⬝ᵥ y / ε = ∑ i, T (C.ed v a) r i * (H (C.Hv v (C.q v a i)) ⬝ᵥ y / ε) - s ⬝ᵥ y - κ * eta w r * (th (C.ed v a) ⬝ᵥ u v) * (s ⬝ᵥ y)
      - κ * eta w r * ε * ∑ m : Fin (D + 1), dc C H s v (th (C.ed v a)) m.castSucc * (H (C.Hv v m) ⬝ᵥ y / ε) :=
  PLM3.star_formula R e0 v

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}

/-- **Step 4.e.** -/
theorem mu_reg (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)) (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a) (v : G) (l : L) (i) :
    Reg E0 H0 fun y => dc C (Hy y) (sy y) v (ty y l) i :=
  PLM3.mu_reg R Hr sr tr v l i

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Dm.Ct (QP QP.bij QP.split QP.cases QP.other s5)
open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont box box_nhds)
open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)
variable {D : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)
include Q

/-- **Step 4.e.** -/
theorem starw (hD : 2 ≤ D) {l ω : ℝ} (l0 : 0 < l) (hω : (D : ℝ) + 1 < l * (ω - 1)) {τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, Tw l (τ a)) : Star (hw D ω) (LSR q τ) :=
  PLM3.starw Q hD l0 hω hτ

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Dm.Ct (QP QP.bij QP.split QP.cases QP.other s5)
open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont box box_nhds)
open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)
variable {D : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)
variable {ω : ℝ} [hw0 : Fact (0 < ω)]
variable {G N L B : Type} {C : Comb D G N L B}
variable {G N L B : Type} {C : Comb D G N L B}

/-- **Step 4.e.** -/
theorem good_vectors [Finite G] [Finite L] (hD : 3 ≤ D) {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : (D : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ)) :=
  PLM3.good_vectors hD ha l0 hl hω ρ0

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {th : L → EV (D + 2)} {ε κ ω β lam : ℝ} {w : μ → ℝ}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}

/-- **Step 4.f.** -/
theorem shape [Nonempty G] (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y))
    (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (pr : ∀ a, Reg E0 H0 fun y => phy y a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (ur : ∀ v a, Reg E0 H0 fun y => uy y v a) (fr : ∀ b a, Reg E0 H0 fun y => fy y b a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (hw' : ∀ y m, |wy y m| ≤ 1)
    {T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {ω' : ℕ} {a0 κ0 : ℝ} (lo : ∀ l r i, a0 ≤ T' l r i) (h01 : κ0 ≤ 1) (hκ0 : KapOK (fun l r i => (T' l r i : ℝ)) κ0) (β0 : 0 < β) (hβ : 1 + 4 * κ0 < a0 * β) (om : 2 * β < (ω' : ℝ))
    {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ κ0) {εv : ℝ} (hε : 8 * κ < εv) (gd : ∀ v, GoodWith εv (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) [Fintype (PV C (fun l r i => (T' l r i : ℝ)) (ω' : ℝ))] :
    ∃ ε : Basic E0 H0 → ℝ, Small ε ∧ ∀ y, ∃ x, ShapeAt C (fun l r i => (T' l r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ (wy y) ω' εv x :=
  PLM3.shape hD cl R Hr pr sr ur fr tr t0 t1 hw' lo h01 hκ0 β0 hβ om k0 k1 hε gd

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- **Step 4.g.** -/
theorem frame_bracket (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = lam * (eta u r' - eta u r) :=
  PLM3.frame_bracket F e0 k0

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- **Step 4.g.** -/
theorem frame_cross (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    let χ := brk H (E (.inl 0)) (E (.inr m)) * brk H (E (.inl 1)) (E (.inl 2)) / (brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)))
    let η := eta u (.inr m)
    brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 ∧ 2 * (η - 1) ≠ 0 ∧ χ = η / (2 * (η - 1)) ∧ 2 * χ - 1 ≠ 0 ∧ η = 2 * χ / (2 * χ - 1) :=
  PLM3.frame_cross F e0 k0 m hu

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (eqm eqm_apply)
open PT4.Fa (qr RQ rq_rat)
variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}
variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- **Step 4.g.** -/
theorem frame_eigen (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (hB : ∀ s, a (.inl 0) s - 2 * a (.inl 1) s + a (.inl 2) s ≠ 0) (A : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h1 : ∀ s, ∃ c : ℝ, A (H s) = c • H s) (h2 : ∀ r, ∃ c : ℝ, A (cut a ε κ u H S θ r) = c • cut a ε κ u H S θ r) : ∃ c : ℝ, ∀ z, A z = c • z :=
  PLM3.frame_eigen F e0 k0 hB A h1 h2

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)
open PT4.Du (Eqv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- **Step 4.h.** -/
theorem union_one_lattice (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (y : Basic E0 H0) : JAt C T Hy phy sy fy ty ε κ ω wy xh sh Z y :=
  PLM3.one_lattice Q hD y

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PT4.Dm.Prm PT4.GConv PT4.Mk
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsCombIso)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv)
open PT4.Du (Eqv)
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O] {μ : Type} [Fintype μ]

/-- **Step 4.h, Step 4.k.** -/
theorem whole (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w)
    {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l β : ℝ} (hl : ∀ r i, l < a r i) (β0 : 0 < β) (hβ : 1 < l * β) {ω : ℕ} (hω : ((D : ℝ) + 1) * β + 1 < ω) {ρ : ℝ} (ρ0 : 0 < ρ) (M : ℕ) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U0 : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U0 y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U0 y)) ∧
      ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O),
      let Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2) := fun y nn => pf (n y) (e y / 2) (some nn)
      let phy : Basic E0 H0 → EV (D + 2) := fun y => pf (n y) (e y / 2) none
      let sy : Basic E0 H0 → EV (D + 2) := fun _ => sht D
      let uy : Basic E0 H0 → Flags (F y0) → EV (D + 2) := fun y c => Prm.em (1, U0 y c) 1
      let fy : Basic E0 H0 → O → EV (D + 2) := fun y i => Prm.em (1, F y i) 0
      let ty : Basic E0 H0 → L → EV (D + 2) := fun y l => thp (sht D) (uy y (C.e0 l)) (uy y (C.e1 l))
      ∃ (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (κ' : ℚ) (lam : ℝ) (ε : Basic E0 H0 → ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
        (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
        (∀ e r i, |(T' e r i : ℝ) - a r i| < ρ) ∧ Small ε ∧ Gluing C (fun e r i => (T' e r i : ℝ)) Hy phy sy uy fy ty ε κ' ω β lam w xh sh Z ∧ (∀ v, M ≤ Fintype.card (U v)) ∧
        (∀ v u, ∃ k : Basic E0 H0 → ℝ, (∀ y, 0 < k y) ∧ ∀ i, Reg E0 H0 fun y => k y * xh v y u i) ∧
        (∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ (∀ v, GoodWith εv (hw D ω) (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) ∧
          ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (w y) ω εv x) ∧
        (∀ y, JAt C (fun e r i => (T' e r i : ℝ)) Hy phy sy fy ty ε κ' ω w xh sh Z y) ∧
        ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M' : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M' F ⬝ᵥ wh V ∧ (M' F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) → ∃! y, Eqv (XV fy xh y) wh :=
  PLM3.whole hD cl F hF hc hr y0 n nr hn w wr w1 wi ha hl β0 hβ hω ρ0 M

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)
open PT4.Du (Eqv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- **Step 4.i.** -/
theorem ev1 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) (v : G) :
    ∃ (y : Basic E0 H0) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), (∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ (xh v y a)) ∧
      ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z) :=
  PLM3.ev1 Q hD wh M hM v

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)
open PT4.Du (Eqv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- **Step 4.j.** -/
theorem ev2 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (yv : G → Basic E0 H0) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy (yv v)) (phy (yv v)) (sy (yv v)) (ty (yv v)) (ε (yv v)) κ (wy (yv v)) (rrR C v i) ⬝ᵥ z)) :
    ∃ (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), ∀ v, yv v = y ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z :=
  PLM3.ev2 Q hD M yv Ψ h

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)
open PT4.Du (Eqv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- **Step 4.k.** -/
theorem ev3 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V))
    (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (hΨ : ∀ v, ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z) (h1 : ∀ v, ∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ v (xh v y a))
    (h2 : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z)) :
    (∀ V, ∃ c : ℝ, 0 < c ∧ Ψ0 (XV fy xh y V) = c • wh V) ∧ Eqv (XV fy xh y) wh :=
  PLM3.ev3 Q hD wh M hM y Ψ0 Ψ hΨ h1 h2

end

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Pa (iv iv_mul mul_iv)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)
open PT4.Du (Eqv)
variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- **Step 4.k.** -/
theorem every (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) :
    ∃! y, Eqv (XV fy xh y) wh :=
  PLM3.every Q hD wh M hM

end

section
open Module Matrix PT4.Ari
open PaperM
open PaperM.Car
open PT4.Dm (EV Pol)
open PT4.Fp (Reg)
open PT4.Dma.C1 (Fc ve)
open PT4.Coo (hpoly_ve vf_ve jd_ve Jd)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (IsFacet)

/-- **Step 6.a.** -/
theorem every_carrier_has_a_polytope {D : ℕ} (hD : 3 ≤ D) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W : Type} [Fintype W]
    {X : Basic E H → W → Fin (D + 1) → ℝ} {V0 : Set W} (C : Carrier E H X V0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin (D + 1) → ℝ) (J : Basic E H → V → Fin (D + 1) → ℝ) (e : {a // a ∉ V0} → V) (Θ : PT4.G.Cls P ≃ₜ Basic E H),
      IsPolytope P ∧ N < Fintype.card V ∧
      (∀ y, IsPolytope (J y) ∧ IsCombIso P (J y) (Equiv.refl V) ∧ convexHull ℝ (Set.range (J y)) ⊆ convexHull ℝ (Set.range (X y))) ∧
      (∀ v k, Reg E H fun y => J y v k) ∧
      PT4.G.Biregular Θ.toEquiv ∧
      (∀ (w : PT4.G.Real P) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ IsProjIso (J y) w.1 (Equiv.refl V)) ∧
      Function.Injective e ∧ (∀ y a, J y (e a) = X y a.1) ∧
      ∀ y, ∀ F : Set W, IsFace (X y) F → (∀ v ∈ F, v ∉ V0) → IsFace (J y) (e '' {a | a.1 ∈ F}) :=
  PaperM.every_carrier_has_a_polytope hD ne C N

end

section
open Module Matrix PT4.Ari
open PaperM
open PaperM.Car
open PT4.Dm (EV Pol)
open PT4.Fp (Reg)
open PT4.Dma.C1 (Fc ve)
open PT4.Dd (Cor1 eh ez eh_ez xs ls pol_sum)
open PT4.Dma (hS shE shF shE_app sh_dot big)
open PT4.Pa (iv iv_mul mul_iv)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (IsFacet)

/-- **Step 6.b.** -/
theorem gluing_two_carriers {D : ℕ} (hD : 3 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W W' : Type} [Fintype W] [Fintype W']
    {X : Basic E H → W → Fin (D + 1) → ℝ} {X' : Basic E H → W' → Fin (D + 1) → ℝ} {Pi : Set W} {Pi' : Set W'} (C : Carrier E H X Pi) (C' : Carrier E H X' Pi')
    (hP : ∀ y, IsFacet (X y) Pi) (hP' : ∀ y, IsFacet (X' y) Pi') {u : W} (hu : u ∈ Pi) {u' : W'} (hu' : u' ∈ Pi') :
    ∃ (Y : Basic E H → {v // v ≠ u} ⊕ {v // v ≠ u'} → Fin (D + 1) → ℝ) (P : Fin (D + 1) → Set W) (P' : Fin (D + 1) → Set W'),
      Carrier E H Y (jn Pi Pi') ∧ (∀ y, IsFacet (Y y) (jn Pi Pi')) ∧
      (∀ y, ∃ (T T' : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : {v // v ≠ u} → ℝ) (c' : {v // v ≠ u'} → ℝ), (∀ v, 0 < c v ∧ T (ve (X y v.1)) = c v • ve (Y y (.inl v))) ∧ ∀ v, 0 < c' v ∧ T' (ve (X' y v.1)) = c' v • ve (Y y (.inr v))) ∧
      (Function.Injective P ∧ P 0 = Pi ∧ ∀ y F, IsFacet (X y) F ∧ u ∈ F ↔ ∃ i, F = P i) ∧
      (Function.Injective P' ∧ P' 0 = Pi' ∧ ∀ y F, IsFacet (X' y) F ∧ u' ∈ F ↔ ∃ i, F = P' i) ∧
      ∀ y B, IsFacet (Y y) B ↔ (∃ F, IsFacet (X y) F ∧ u ∉ F ∧ B = Sum.inl '' {v | v.1 ∈ F}) ∨ (∃ F, IsFacet (X' y) F ∧ u' ∉ F ∧ B = Sum.inr '' {v | v.1 ∈ F}) ∨ ∃ i, B = jn (P i) (P' i) :=
  PaperM.gluing_two_carriers hD ne C C' hP hP' hu hu'

end

section
open Module Matrix PT4.Ari
open PL.M6.Prep
open PT4.Dm PT4.Jq PT4.Dg PT4.Ef
open PT4.Dma.C1 (ve)
open PT4.Coo (vf_ve hpoly_ve)
open PT4.Fp (Reg)
open PT4.Jl (Fam)
open PT4.Fac (fam_pol fcv On Ed Cl Nb US mkd FamT fam_cut cN cO EW CutAt eT eN out_edge)

/-- **Step 7.a.** -/
theorem prep (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Prepared w Mk x l Z i :=
  PL.M6.Prep.prep D hD s E H ne A w wr hw wc Mk mk dis

end

section
open Module Matrix PT4.Ari
open PL.M6.Trunc
open PT4.Dm
open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono zero_span)
open PT4.Mk (Cov inter_face eq_of_rk coatom dec)
open PT4.Au (Fl Adj)
open PT4.Fac (fcv US Ed)
open PT4.Fp (Reg)
open PT4.Jc (Edg TopFam)
open PT4.Fa (Reg.dot Reg.inv Reg.iv Reg.one Reg.zero)
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

/-- **Step 7.b.** -/
theorem trunc (hD : 3 ≤ D) (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) (y0 : Basic E H)
    (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (two : ∃ q q', q ∉ mA T Mk ∧ q' ∉ mA T Mk ∧ Ed T q q') :
    ∃ K : Basic E H → ℝ, Reg E H K ∧ (∀ y, 1 ≤ K y) ∧
      (∃ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) ∧ ∀ y, Ep D (K y) fun r => e r y) ∧
      ∀ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) → (∀ y, Ep D (K y) fun r => e r y) →
        TopFam E H (fun y => Xv (D := D) (x y) (l y) T Mk fun r => e r y) (fun y => Wf T Mk (l y) (rk (x y)) fun r => e r y) (Tb T Mk D) ∧
        (∀ y z, (∀ ψ, 0 ≤ Wf T Mk (l y) (rk (x y)) (fun r => e r y) ψ ⬝ᵥ z) → ∀ f, 0 ≤ l y f ⬝ᵥ z) ∧
        ∀ τ, Fa T τ → InA T Mk τ → Fa (Tb T Mk D) {i | ∃ a, i = .inl a ∧ a.1 ∈ τ} :=
  PL.M6.Trunc.trunc hD pol tab xr lr y0 dis one two

end

section
open Module Matrix PT4.Ari
open PL.M6.Trunc
open PT4.Dm
open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono zero_span)
open PT4.Mk (Cov inter_face eq_of_rk coatom dec)
open PT4.Au (Fl Adj)
open PT4.Fac (fcv US Ed)
open PT4.Fp (Reg)
open PT4.Jc (Edg TopFam)
open PT4.Fa (Reg.dot Reg.inv Reg.iv Reg.one Reg.zero)
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

/-- **Step 7.b.** -/
theorem prep_trunc (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {A : Type} [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared w Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ r, Reg E H (e r)) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D) :=
  PL.M6.Trunc.prep_trunc hD ne w wr hw wc Nk mk dis

end

section
open Module Matrix PT4.Ari
open PT4.Jp
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf

/-- **Step 7.c.** -/
theorem realModel : RealModel :=
  PT4.Jp.realModel

end

section
open Polynomial Filter Topology PT4.Ari
open PT4.Cx
open PT4.Fp PT4.Jc PT4.Jm
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- **Step 7.c.** -/
theorem extRealC : PT4.Jp.ExtRealC :=
  PT4.Cx.extRealC

end

section
open Module Matrix PT4.Ari
open PT4.Jp
open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Mf

/-- **Step 7.c.** -/
theorem extRealK : ExtRealK :=
  PT4.Jp.extRealK

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Ari
open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **Step 8.a.** -/
theorem directions (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) {p : EV 5} (_ : sgm l ⬝ᵥ p = 1) (hp : ∀ i, 0 < l i ⬝ᵥ p) {i j : J} (ij : i ≠ j) {t : ℝ} (t0 : 0 < t) :
    ctr l g i - p ≠ t • (ctr l g j - p) :=
  PL.M5.directions J2 K P (by assumption) hp ij t0

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Ari
open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **Step 8.b.** -/
theorem choices_continuous {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, Continuous fun y => l j y i) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') →
        IsCh {f : S → ℝ | Continuous f} L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh {f : S → ℝ | Continuous f} L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, Continuous fun y => A j y i n) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    (∀ D D' A A', IsCh {f : S → ℝ | Continuous f} L g D → IsCh {f : S → ℝ | Continuous f} L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 {f : I × S → ℝ | Continuous f} A ↔ NullW j0 {f : I × S → ℝ | Continuous f} A')) ∧
    ∀ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (k : S → ∀ j, V j → ℝ) (g' : S → ∀ j, V j → EV 5), (∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) →
      (∀ D D', Trans T D D' → ∀ A, IsOm D' g' j0 A ↔ IsOm D g j0 A) ∧
      ∀ (l l' : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) → Trans T (stdD l g a b c' d) (stdD l' g' a b c' d) :=
  PL.M5.choices_continuous J2 j0 gc K

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Ari
open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **Step 8.b.** -/
theorem choices_semialgebraic {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : SAlg S) (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, (fun y => g y j v i) ∈ CsF S) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, (fun y => l j y i) ∈ CsF S) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') → IsCh (CsF S) L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh (CsF S) L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, (fun y => A j y i n) ∈ CsF S) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    ∀ D D' A A', IsCh (CsF S) L g D → IsCh (CsF S) L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 (CsG S) A ↔ NullW j0 (CsG S) A') :=
  PL.M5.choices_semialgebraic hS J2 j0 gc K

end

section
open Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
variable {S J : Type} [TopologicalSpace S]

/-- **Step 8.c.** -/
theorem split [Fintype J] (j0 : J) {B : J → S → M4} (hB : ∀ j a b, Continuous fun y => B j y a b) (b1 : ∀ y, B j0 y = 1) (b2 : ∀ j y, (B j y).det ≠ 0) (b3 : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i y a 0) ≠ t • fun a => B j y a 0) :
    NullW j0 {f : I × S → ℝ | Continuous f} B ↔ NullPts j0 (fun j y => un (fcol (B j y))) ∧ ∀ j, j ≠ j0 → NullG {f : I × S → ℝ | Continuous f} fun y => gam (B j y) :=
  PL.M5.split j0 hB b1 b2 b3

end

section
open unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf
open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)
variable {S : Type} {k : ℕ} {G : Set (I × S → ℝ)} {W : Set (Fin k → ℝ)}

/-- **Step 8.d.** -/
theorem sa_homotopy (B : BCR937) {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsClosed S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) (_ : SAlg W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c :=
  PL.M5.sa_homotopy B cS hS oW (by assumption) hf fW h

end

section
open unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf
open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)
variable {S : Type} {k : ℕ} {G : Set (I × S → ℝ)} {W : Set (Fin k → ℝ)}

/-- **Step 8.d.** -/
theorem sa_homotopy_compact {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsCompact S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c :=
  PL.M5.sa_homotopy_compact cS hS oW hf fW h

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Jk (HCls KCls bc VF)
open PT4.Jo (M5 Ok colM bs flw Chn)
variable {S U : Type} [Fintype U] [TopologicalSpace S]

/-- **Step 8.e.** -/
theorem flags {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {m : S → EV 5} (mc : Continuous m) (m0 : ∀ y u, 0 < m y ⬝ᵥ x y u) {φ ψ : ℕ → Set U} (hφ : ∀ y, Flg (x y) φ) (hψ : ∀ y, Flg (x y) ψ) :
    (∀ y, (colM (flw (nr (m y) (x y)) φ)).det ≠ 0 ∧ (colM (flw (nr (m y) (x y)) ψ)).det ≠ 0) ∧
    ∃ (K : M5) (H : I × S → M5), (∀ i j, Continuous fun z => H z i j) ∧ (∀ z, (H z).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = (colM (flw (nr (m y) (x y)) φ))⁻¹ * colM (flw (nr (m y) (x y)) ψ) :=
  PL.M5.flags X mc m0 hφ hψ

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Jk (HCls KCls bc VF)
open PT4.Jo (M5 Ok colM bs flw Chn)
variable {S U V V' : Type} [Fintype U] [Fintype V] [Fintype V'] [TopologicalSpace S]

/-- **Step 8.f.** -/
theorem two_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v') (h : ∀ y, Fct (x y) e) (h' : ∀ y, Fct (x y) e')
    {L : Set (Set V)} {L' : Set (Set V')} (hL : ∀ y Z, Z ∈ L ↔ Vf (x y) (e '' Z)) (hL' : ∀ y Z, Z ∈ L' ↔ Vf (x y) (e' '' Z)) {l1 l2 : S → EV 5} (c1 : Continuous l1) (c2 : Continuous l2) (P : ∀ y, Pos2 (fun v => x y (e v)) (fun v => x y (e' v)) (l1 y) (l2 y))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {a' b' c' d' : V'} {A' B' : Ft L'} (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') :
    (∀ y j, l1 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d j = 0 ∧ l1 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0 ∧ l2 y ⬝ᵥ PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = 0) ∧
    ∃! M : S → M3, (∀ y j, PT4.Jl.frm (l2 y) (fun v => x y (e' v)) a' b' c' d' j = ∑ i, M y i j • PT4.Jl.frm (l1 y) (fun v => x y (e v)) a b c d i) ∧ (∀ i j, Continuous fun y => M y i j) ∧ (∀ y, (M y).det ≠ 0) ∧ NullG {f : I × S → ℝ | Continuous f} M :=
  PL.M5.two_facets X ie ie' hd h h' hL hL' c1 c2 P C C'

end

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Jk (HCls KCls bc VF)
open PT4.Jo (M5 Ok colM bs flw Chn)
variable {S U J : Type} [Fintype U] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [TopologicalSpace S]

/-- **Step 8.g.** -/
theorem disjoint_facets {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) (J2 : 2 ≤ Fintype.card J) (j0 : J) {e : ∀ j, V j → U} (ie : ∀ j, Function.Injective (e j)) (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (h : ∀ y j, Fct (x y) (e j))
    {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, Z ∈ L j ↔ Vf (x y) (e j '' Z)) {l : J → S → EV 5} (lc : ∀ j, Continuous (l j)) (P : ∀ y, PosM (fun j v => x y (e j v)) fun j => l j y)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    (∃! A : J → S → M4, IsOm (stdD l (fun y j v => x y (e j v)) a b c d) (fun y j v => x y (e j v)) j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A) ∧
    ∀ D A, IsCh {f : S → ℝ | Continuous f} L (fun y j v => x y (e j v)) D → IsOm D (fun y j v => x y (e j v)) j0 A → NullW j0 {f : I × S → ℝ | Continuous f} A :=
  PL.M5.disjoint_facets X J2 j0 ie hd h hL lc P C

end

section
open Module Matrix
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls)
open PT4.Jl
variable {S : Type} {F : Set (S → ℝ)} {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}

/-- **Step 9.a.** -/
theorem rules_for_slabs (hF : FunCls F) [Nonempty S] (B : Body F D) (BC : Body F C) (B' : Body F D') :
    (Rel F D D' → ∀ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (s : S → ℝ) (b b' : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) → (∀ y, (A y).det ≠ 0) → s ∈ F → (∀ y, 0 < s y) → CV F b → CV F b' →
      Rel F (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel F D D' → Rel F D' D) ∧
    (Rel F D C → Rel F C D' → Rel F D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab F D C X i j → IsSlab F C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) :=
  PaperM.rules_for_slabs hF B BC B'

end

section
open Module Matrix
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls Expl CDT)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jf (M3)
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-- **Step 9.b.** -/
theorem cuts (hF : FunCls F) [Nonempty S] (B : Body F D) {c : S → ℝ} {a : S → EV 3} (cr : c ∈ F) (ar : CV F a) (h0 : ∀ y v, c y + a y ⬝ᵥ D y v ≠ 0)
    (Zs : Set V) (hZ : ∀ y v, c y + a y ⬝ᵥ D y v < 0 ↔ v ∈ Zs) (hn : Zs ≠ Set.univ) :
    ∃ (W : Type) (_ : Fintype W) (D1 : S → W → EV 3), Body F D1 ∧ (∀ y, convexHull ℝ (Set.range (D1 y)) = convexHull ℝ (Set.range (D y)) ∩ {p | 0 ≤ c y + a y ⬝ᵥ p}) ∧ Rel F D D1 :=
  PaperM.cuts hF B cr ar h0 Zs hZ hn

end

section
open Module Matrix
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls Expl CDT)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jf (M3)
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-- **Step 9.c.** -/
theorem to_tetrahedron (hF : FunCls F) [Nonempty S] (B : Body F D) :
    ∃ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (b : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) ∧ (∀ y, (A y).det ≠ 0) ∧ CV F b ∧ Rel F D fun y t => A y *ᵥ tet t + b y :=
  PaperM.to_tetrahedron hF B

end

section
open Module Matrix unitInterval
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls Expl CD CDT)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jf (M3 NullG)
variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-- **Step 9.d.** -/
theorem single_matrices (hF : FunCls F) [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel F (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, CV F a → (∀ y i, 0 < a y i) → Rel F (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ F, Rel F (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v :=
  PaperM.single_matrices hF

end

section
open MvPolynomial Filter Topology
open PaperM
open PT4.Jc
variable {k : Type}

/-- **Step 9.e.** -/
theorem finitely_many_small_steps [Finite k] {S : Set (k → ℝ)} (sS : SAlg S) {N : ℕ} (H : S × unitInterval → Fin N → ℝ) (Hc : Continuous H)
    (Hs : ∀ i, SAlg (graphST H i)) (Hb : ∃ B : ℝ, ∀ x i, |H x i| ≤ B) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (n : ℕ) (w : ℕ → S → Fin N → ℝ), (∀ i ≤ n, Continuous (w i) ∧ ∀ j, SAlg (Grf fun y => w i y j)) ∧
      (∀ y, w 0 y = H (y, 0)) ∧ (∀ y, w n y = H (y, 1)) ∧
      (∀ i < n, ∀ y, Real.sqrt (∑ j, (w i y j - w (i + 1) y j) ^ 2) ≤ δ) ∧ ∀ i ≤ n, ∀ y, ∃ t : unitInterval, w i y = H (y, t) :=
  PaperM.finitely_many_small_steps sS H Hc Hs Hb δ0

end

section
open Module Matrix unitInterval
open PaperM
open PT4.Jc (Expl CD CDT DF Dn)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jf (M3 NullG csF_eq csG_eq)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- **Step 9.f.** -/
theorem null_homotopic_changes_cited (cl : IsClosed (Basic E H)) (ne : (Basic E H).Nonempty) (A : Basic E H → M3) (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (N : NullG {g : I × Basic E H → ℝ | Continuous g} A) :
    (PL.M5.BCR937 → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) ∧
    (IsCompact (Basic E H) → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) :=
  PaperM.null_homotopic_changes_cited cl ne A hA A0 N

end

section
open Module Matrix
open PL.M6.Change
open PT4.Dm PT4.Jc PT4.Jl PT4.Mf PT4.Jp

/-- **Step 10.a.** -/
theorem change {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V U : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] {σ : S → EV 5} {l c : J → S → EV 5} {b : J → S → Fin 3 → EV 5} {D : ∀ j, S → V j → EV 3} {D' : ∀ j, S → U j → EV 3}
    (σr : ∀ a, Continuous fun y => σ y a) (cr : ∀ j a, Continuous fun y => c j y a) (br : ∀ j k a, Continuous fun y => b j y k a) (cl : ∀ j y, l j y ⬝ᵥ c j y = 0) (cs : ∀ j y, σ y ⬝ᵥ c j y = 1) (bl : ∀ j y k, l j y ⬝ᵥ b j y k = 0) (bs : ∀ j y k, σ y ⬝ᵥ b j y k = 0)
    (bi : ∀ j y, LinearIndependent ℝ (b j y)) (X : Core {f : S → ℝ | Continuous f} σ l fun y j v => c j y + ∑ k, D' j y v k • b j y k) (Q : ∀ j, SlabGrow (D j) (D' j)) : ExtM {f : S → ℝ | Continuous f} l fun y j v => c j y + ∑ k, D j y v k • b j y k :=
  PL.M6.Change.change σr cr br cl cs bl bs bi X Q

end

section
open Module Matrix
open PL.M6.Tri
open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq
open PT4.Jp (ExtM ExtM.pos)
open PT4.Jc (FunCls)
open PL.M6.Straight (sum_dot form_dot)

/-- **Step 10.b.** -/
theorem tri {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gc : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j (A : Ft (L' j)), A.1.ncard = 3) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g) :=
  PL.M6.Tri.tri j0 J2 gc fac N

end

section
open Module Matrix
open PL.M6.Tri
open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq
open PT4.Jp (ExtM ExtM.pos)
open PT4.Jc (FunCls)
open PL.M6.Straight (sum_dot form_dot)

/-- **Step 10.b.** -/
theorem tri_enough (H : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → (∀ j (A : Ft (L j)), A.1.ncard = 3) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g) :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g :=
  PL.M6.Tri.tri_enough H

end

section
open Module Matrix Filter Topology
open PL.M6.Refine
open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq
open PL.M6.Straight
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]
variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}
variable (C : Cfg p m Z φ a c) {y : S} {v : W → EV 4} (H : IsStraight (p y) v K e)
include C H

/-- **Step 10.c.** -/
theorem refine_fan [Nonempty J] : ∃ (T : Finset (EV 4)) (h : EV 4 → ℝ), IsMax T h ∧ (∀ x, x ≠ 0 → 0 < h x) ∧ (∀ j u, h (p y j u) = 1) ∧ (∀ t ∈ T, (interior {x | t ⬝ᵥ x = h x}).Nonempty) ∧
    (∀ j, φ j y ∈ T ∧ {x | φ j y ⬝ᵥ x = h x} = cone v (Set.range (e j))) ∧ ∀ t ∈ T, (∀ j, t ≠ φ j y) → ∃ s ∈ K, {x | t ⬝ᵥ x = h x} ⊆ cone v s :=
  PL.M6.Refine.refine_fan C H

end

section
open Module Matrix PT4.Ari Filter Topology
open PL.M6.Straight
open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq
open PT4.Jp (ExtM)
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]
variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}
variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}

/-- **Step 10.d.** -/
theorem straight [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (H : Straight p) : ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v) :=
  PL.M6.Straight.straight J2 C H

end

section
open Filter Topology Metric Set unitInterval
open PL.M6.Motion
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X Y S F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type} [Fintype J]

/-- **Step 10.e.** -/
theorem motions [CompactSpace S] (C : J → S → Set E) (hC : ∀ j y, Cone (C j y)) (nl : ∀ j y, ∀ x ∈ C j y, -x ∈ C j y → x = 0) (dC : ∀ j, DistCont (C j))
    (L : J → S × I → E →L[ℝ] E) (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z)) (L0 : ∀ j y, L j (y, 0) = 1)
    (dis : ∀ (y : S) (q : I) i j, i ≠ j → (L i (y, q) '' C i y) ∩ (L j (y, q) '' C j y) = {0}) :
    ∃ Υ : S → E ≃ₜ E, IsMotion Υ ∧ ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j (y, 1) x :=
  PL.M6.Motion.motions C hC nl dC L Lc Lu L0 dis

end

section
open Filter Topology Metric Set
open PL.M6.Motion
open PL.M6.Secant
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type} [Fintype W]
variable [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]

/-- **Step 10.f.** -/
theorem secant {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {Υ : S → E ≃ₜ E} (h : IsMotion Υ) {a ϑ : ℝ} (a1 : 1 ≤ a) (ϑ0 : 0 < ϑ) :
    ∃ μ0 : ℝ, 0 < μ0 ∧ ∀ (W : Type) [Fintype W] (K : Set (Set W)) (v : S → W → E), (∀ y, IsFan (v y) K) → (∀ y w, 1 / a ≤ ‖v y w‖ ∧ ‖v y w‖ ≤ a) →
      (∀ y, ∀ s ∈ K, Submodule.span ℝ (v y '' s) = ⊤ → (∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, Υ y x = M x) ∨ Small k a ϑ μ0 (v y) s) →
      ∀ y, ∃ g : E ≃ₜ E, (∀ s ∈ K, ∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) s, g x = M x) ∧ (∀ w, {w} ∈ K → g (v y w) = Υ y (v y w)) ∧
        IsFan (fun w => Υ y (v y w)) K ∧ ∀ s ∈ K, g '' cone (v y) s = cone (fun w => Υ y (v y w)) s :=
  PL.M6.Secant.secant hk h a1 ϑ0

end

section
open Matrix unitInterval PT4.JrT PT4.Jf
open PT4.Jc
open PL.M6.Deform
variable {J : Type} [Fintype J]

/-- **Step 11.a.** -/
theorem deform (J : Type) [Fintype J] :
    IsCompact (QC J) ∧ QC J ⊆ QQ J ∧
    (∀ x ∈ QQ J, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → hT q x ∈ QQ J) ∧ (∀ x : Co J → ℝ, hT 0 x = x) ∧ (∀ x ∈ QQ J, hT 1 x ∈ QC J) ∧
    (∀ p : Co J, (fun s : I × QQ J => hT s.1 s.2.1 p) ∈ CsG (QQ J)) ∧
    ∀ γ : Matrix (Fin 3) (Fin 3) ℝ, γ.det ≠ 0 → (GS γ)ᵀ * GS γ = 1 ∧ ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U.BlockTriangular id ∧ (∀ i, 0 < U i i) ∧ GS γ = γ * U :=
  PL.M6.Deform.deform J

end

section
open MvPolynomial PT4.Ari
open PL.M1
open scoped Classical

/-- **Step A.a.** -/
theorem st_basic {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ)
    (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → Fin n → ℝ) (Y : (Fin n → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (Solutions L Q) ∧ Set.InvOn Y X (Basic E H) (Solutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (Solutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y i) ∧
      ∀ x ∈ Solutions L Q, ∀ r ∈ Q, |x r.1 - 2 / 3| < 1 / 1000 :=
  PL.M1.st_basic E H f hf h01

end

section
open Set
open PL.M1
variable {n m : ℕ}
variable {r : ℕ}

/-- **Step A.b.** -/
theorem st_points (hn : 3 ≤ n) (hm : 3 ≤ m) {x : Fin n → ℝ} {z : Fin m → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (ψ : (Pt r →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ) (h0 : ψ ≠ 0) (hA : ∀ t, 0 ≤ ψ (lift r (colSide x t))) (hB : ∀ c, 0 ≤ ψ (lift r (rowSide z c)))
    (hs : ∀ i, 0 ≤ ψ (sco i)) (hs' : ∀ i, 0 ≤ ψ (AffineMap.const ℝ (Pt r) (1 : ℝ) - sco i)) :
    ∃ l : ℝ, 0 < l ∧ ∃ q : Pt r, q.1.1 ∈ poly x ∧ q.1.2 ∈ poly z ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧ ∀ w, ψ w = l * w q :=
  PL.M1.st_points hn hm hx hz ψ h0 hA hB hs hs'

end

section
open Set
open PL.M1
open Module
variable {n m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Step A.c.** -/
theorem st_polar {d : ℕ} [FiniteDimensional ℝ E] (hd : finrank ℝ E = d + 1) (L : Finset E) (span : Submodule.span ℝ (L : Set E) = ⊤)
    (pos : ∃ ψ : Dual ℝ E, ∀ a ∈ L, 0 < ψ a) (prop : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a)
    (zer : ∀ a ∈ L, ∀ y : E, (∀ ψ, IsVertexForm d L ψ → ψ a = 0 → ψ y = 0) ↔ ∃ k : ℝ, y = k • a) :
    (∃ ψ : Dual ℝ E, ∀ y ∈ coneOf L, y ≠ 0 → 0 < ψ y) ∧ (interior (coneOf L)).Nonempty ∧
    (∀ a ∈ L, IsExtremeRay (coneOf L) a) ∧ (∀ y, IsExtremeRay (coneOf L) y → ∃ a ∈ L, ∃ s : ℝ, 0 < s ∧ y = s • a) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ ∃ k : ℝ, b = k • a) ∧
    ∀ F : Set E, IsFacet d (coneOf L) F ↔ ∃ ψ, IsVertexForm d L ψ ∧ F = {y | y ∈ coneOf L ∧ ψ y = 0} :=
  PL.M1.st_polar hd L span pos prop zer

end

section
open Set
open PL.M1
variable {n m : ℕ}

/-- **Step A.d.** -/
theorem st_rank {φ ψ : E4 →ᵃ[ℝ] ℝ} (hφ : IsCap φ) {x1 x2 x3 z1 z2 z3 : ℝ} (hx : x1 ≠ x2) (hz : z1 ≠ z2) (h5 : ¬ ((x3 = x1 ∨ x3 = x2) ∧ (z3 = z1 ∨ z3 = z2)))
    (h11 : φ (pt x1, pt z1) = 0) (h12 : φ (pt x1, pt z2) = 0) (h21 : φ (pt x2, pt z1) = 0) (_h22 : φ (pt x2, pt z2) = 0) (h33 : φ (pt x3, pt z3) = 0)
    (g11 : ψ (pt x1, pt z1) = 0) (g12 : ψ (pt x1, pt z2) = 0) (g21 : ψ (pt x2, pt z1) = 0) (_g22 : ψ (pt x2, pt z2) = 0) (g33 : ψ (pt x3, pt z3) = 0) :
    ∃ k : ℝ, ψ = k • φ :=
  PL.M1.st_rank hφ hx hz h5 h11 h12 h21 _h22 h33 g11 g12 g21 _g22 g33

end

section
open Set
open PL.M1
variable {n m : ℕ}
variable {κ : Type*}
variable {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}

/-- **Step A.e.** -/
theorem st_lattice [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : StrictMono x) (hz : StrictMono z) (h0 : S0 x z φ) (h1 : S1 x z φ) :
    BijOn (VN.pnt x z φ) {N | N.In (sgn x z φ)} (extremePoints ℝ (Qp x z φ)) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → ∀ j, φ j (N.pnt x z φ) = 0 ↔ N.Zc (sgn x z φ) j) ∧
    (∀ N : VN κ n m, N.In (sgn x z φ) → (∀ t, colSide x t (N.pnt x z φ) = 0 ↔ N.Zv t) ∧ ∀ c, rowSide z c (N.pnt x z φ) = 0 ↔ N.Zu c) ∧
    (∀ i (σ σ' : Cell n m), Nb σ σ' → φ i (cel x z σ) < 0 → 0 < φ i (cel x z σ') → ∀ p ∈ segment ℝ (cel x z σ) (cel x z σ'), φ i p = 0 ↔ p = (VN.cut i σ σ').pnt x z φ) ∧
    ∀ (i : κ) (σ σ' : Cell n m), Nb σ σ' → {t | (VN.cut i σ σ').Zv t}.ncard + {c | (VN.cut i σ σ').Zu c}.ncard = 3 :=
  PL.M1.st_lattice hn hm hx hz h0 h1

end

section
open Set
open PL.M1
variable {n m : ℕ}
variable {κ : Type*}
variable {x : Fin n → ℝ} {z : Fin m → ℝ} {φ : κ → E4 →ᵃ[ℝ] ℝ}

/-- **Step A.e.** -/
theorem st_lattice_same [Finite κ] (hn : 3 ≤ n) (hm : 3 ≤ m) {x' : Fin n → ℝ} {z' : Fin m → ℝ} {φ' : κ → E4 →ᵃ[ℝ] ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hx' : StrictMono x') (hz' : StrictMono z') (h0 : S0 x z φ) (h1 : S1 x z φ) (h0' : S0 x' z' φ') (h1' : S1 x' z' φ') (same : sgn x z φ = sgn x' z' φ') :
    ∃ e : extremePoints ℝ (Qp x z φ) ≃ extremePoints ℝ (Qp x' z' φ'), ∀ p, (∀ j, φ j p.1 = 0 ↔ φ' j (e p).1 = 0) ∧
      (∀ t, colSide x t p.1 = 0 ↔ colSide x' t (e p).1 = 0) ∧ ∀ c, rowSide z c p.1 = 0 ↔ rowSide z' c (e p).1 = 0 :=
  PL.M1.st_lattice_same hn hm hx hz hx' hz' h0 h1 h0' h1' same

end

section
open Set
open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)
open PT4.Cls (Od EE Grid Sys0 chord Ch)
open PT4.Gf (kq sqc)
open PT4.Per (cv In XF Names)
open PL.M1
open Base
variable (B : Base)
variable {B}

/-- **Step A.f.** -/
theorem st_arsign (O : B.Ok) :
    (∀ y y' κ τ (z : ℕ), SignType.sign (capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z)) = SignType.sign (capF (B.C y' κ) (pt (cv (B.ξ y') τ), pt z))) ∧
    (∀ y κ τ (z : ℕ), capF (B.C y κ) (pt (cv (B.ξ y) τ), pt z) ≤ 0 → 10 ≤ cv (B.ξ y) τ ∧ cv (B.ξ y) τ ≤ B.N1 - 3 ∧ (B.ce κ : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ B.ce κ + 8) ∧
    (∀ y (q : B.Q) τ (z : ℕ), capF (B.C y (.inl q)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = B.o q 0 ∨ τ = B.o q 1) ∧ (z : ℤ) = B.ce (.inl q)) ∨ ((τ = B.o q 2 ∨ τ = B.o q 3) ∧ ((z : ℤ) = B.ce (.inl q) + 1 ∨ (z : ℤ) = B.ce (.inl q) - 1))) ∧
    ∀ y (j : Fin B.m2) τ (z : ℕ), capF (B.C y (.inr j)) (pt (cv (B.ξ y) τ), pt z) = 0 ↔
      ((τ = .inl (B.ee j) ∨ τ = .inr (.inr (.inl (.inr j, 2)))) ∧ ((z : ℤ) = B.ce (.inr j) + 5 ∨ (z : ℤ) = B.ce (.inr j) - 5)) ∨
      (τ = .inr (.inr (.inl (.inr j, 1))) ∧ ((z : ℤ) = B.ce (.inr j) + 7 ∨ (z : ℤ) = B.ce (.inr j) - 7)) ∨
      (τ = .inr (.inr (.inl (.inr j, 0))) ∧ ((z : ℤ) = B.ce (.inr j) + 1 ∨ (z : ℤ) = B.ce (.inr j) - 1)) :=
  PL.M1.Base.st_arsign O

end

section
open Set
open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)
open PT4.Cls (Od EE Grid Sys0)
open PL.M1
variable {N1 M1 c : ℕ} {X : Finset ℝ}

/-- **Step A.g.** -/
theorem st_frameok (hF : FrameCols N1 X) (hc : X.card = c) :
    (S0 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧ S1 (xs N1 X c) (zs M1) (frameF N1 M1 X c) ∧
      ∀ d (σ : Cell (nc N1 c) (mm M1)), frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < nc N1 c ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm M1) ∧
    (∀ X' : Finset ℝ, FrameCols N1 X' → X'.card = c → (∀ t (k : ℤ), (xs N1 X c t < k ↔ xs N1 X' c t < k) ∧ ((k : ℝ) < xs N1 X c t ↔ (k : ℝ) < xs N1 X' c t)) →
      sgn (xs N1 X c) (zs M1) (frameF N1 M1 X c) = sgn (xs N1 X' c) (zs M1) (frameF N1 M1 X' c)) ∧
    ∀ d (σ : Cell (nc N1 c) (mm M1)), xs N1 X c σ.1 < N1 → zs M1 σ.2 ≤ M1 - 1 → 0 < frameF N1 M1 X c d (cel (xs N1 X c) (zs M1) σ) :=
  PL.M1.st_frameok hF hc

end

section
open Set
open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)
open PT4.Cls (Od EE Grid Sys0)
open PL.M1
variable {N1 M1 c : ℕ} {X : Finset ℝ}

/-- **Step A.g.** -/
theorem frame_values (hF : FrameCols N1 X) (hc : X.card = c) (d : {d : Ix0 // d.Ok N1 M1 c}) (x z : ℝ) : frameF N1 M1 X c d (pt x, pt z) = frameVal N1 M1 (col N1 X) d.1 x z :=
  PL.M1.frame_values hF hc d x z

end

section
open Set
open PT4.Arith (Ell Ix0 col nn mm cap0 PR PC eD eD' eX eX' eC Cols Good xi Kap cap Cl Hol Non Pl)
open PT4.Cls (Od EE Grid Sys0 chord Ch)
open PT4.Gf (kq sqc)
open PT4.Per (cv In XF Names)
open PL.M1
open Base
variable (B : Base)
variable {B}
variable (B)
variable {B}

/-- **Step A.h.** -/
theorem st_basefacts (O : B.Ok) :
    
    ((∀ (_y : B.Y) (t : Fin B.nC), ∃! τ, In B.N1 τ ∧ ∀ y', B.xc y' t = cv (B.ξ y') τ) ∧
      (∀ y : B.Y, S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧ ∀ κ σ, B.Win y σ → 0 < B.cap y κ (cel (B.xc y) B.zc σ)) ∧
      ∀ y y' : B.Y, sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') ∧ B.Out y = B.Out y' ∧
        ∃ e : extremePoints ℝ (Qp (B.xc y) B.zc (B.cap y)) ≃ extremePoints ℝ (Qp (B.xc y') B.zc (B.cap y')), ∀ p, (∀ κ, B.cap y κ p.1 = 0 ↔ B.cap y' κ (e p).1 = 0) ∧
          (∀ t, colSide (B.xc y) t p.1 = 0 ↔ colSide (B.xc y') t (e p).1 = 0) ∧ ∀ r, rowSide B.zc r p.1 = 0 ↔ rowSide B.zc r (e p).1 = 0) ∧
    
    (∀ y : B.Y, (∀ κ σ, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → σ ∈ B.Out y) ∧
      (∀ r, ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y) ∧
      (∀ t, ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y) ∧
      (∀ σ : Cell B.nC (mm B.M1), σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1 → σ ∈ B.Out y) ∧
      ∀ σ ∈ B.Out y, ∀ σ' ∈ B.Out y, Relation.ReflTransGen (fun a b => a ∈ B.Out y ∧ b ∈ B.Out y ∧ (a.1 = b.1 ∨ a.2 = b.2)) σ σ') ∧
    
    (∀ y : B.Y, (∀ (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1), ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
        ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0) ∧
      ∀ (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC), ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
        ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0) ∧
    
    ∀ (y : B.Y) (f : E4 →ᵃ[ℝ] ℝ), (∀ t, (∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • colSide (B.xc y) t) ∧
      (∀ r, (∀ σ ∈ B.Out y, rowSide B.zc r (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • rowSide B.zc r) ∧
      ∀ κ, (∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • B.cap y κ :=
  PL.M1.Base.st_basefacts O

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)

/-- **Step A.l.** -/
theorem st_start_star {r : ℕ} {I V : Type} [Fintype I] [Fintype V] {m : I → FV r} {s : I → ℝ} (S : StarCoord m s) {f : V → FV r} (H : IsVert m f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ka δ K0 γ : ℚ, 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ StartOK ε ka δ K0 γ (onf m f) m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ (onf m f) f fun i => (m i, s i))) :=
  PaperM.st_start_star S H hε

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)
variable {r : ℕ}

/-- **Step A.m.** -/
theorem st_steep_abd {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
      (∀ i c, rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P i)) = 0) ∧
      (∀ i l, l ≠ i → ∀ c, 0 < rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P l))) ∧
      (∀ i (e : FF r), (∀ c, rcell R K x0 z0 Z0 s0 (P i) c e = 0) → ∃ a : ℝ, e = a • Yc K x0 z0 Z0 s0 (P i)) ∧
      ∀ v v' : FF r, (v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.2 = 0) → (v'.1 3 = 0 ∧ v'.1 4 = 0 ∧ v'.2 = 0) → LinearIndependent ℝ ![v, v'] → LinearIndependent ℝ (Sum.elim ![v, v'] fun i => Yc K x0 z0 Z0 s0 (P i)) :=
  PaperM.st_steep_abd h hp

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)
variable {r : ℕ}

/-- **Step A.m.** -/
theorem st_steep_c {ρ : ℝ} {R : RP r → ℚ} (h : RimRows ρ fun k => (R k : ℝ)) {z0 : ℚ} {Z0 : ℝ} {s0 : Fin r → ℚ} (hp : PinNear ρ z0 Z0 fun j => (s0 j : ℝ)) {U : Set (Fin (r + 2) → SP r)} (hU : U ∈ 𝓝 (p0 (r := r) ρ (z0 : ℝ))) :
    ∃ ξ : Fin (r + 2) → RP r → ℚ, (fun i => pX (fun k => (R k : ℝ)) z0 Z0 (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∈ U ∧ ∀ i,
      (∀ᶠ Z in 𝓝 Z0, (∀ k, rt (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) k = ξ i k) ∧
        rm (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) = 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0) ∧
        ∀ p : SP r, (∀ k, (ξ i k : ℝ) ^ 2 - 2 * p.1 * ξ i k + Dk (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) p k = 0) → p = pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1) ∧ RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.1) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.1) ∧ (∀ j, RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.2 j)) ∧
      RegH Z0 (fun Z => 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0)) :=
  PaperM.st_steep_c h hp hU

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)
variable {r : ℕ}

/-- **Step A.m.** -/
theorem st_steep_e (r : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (H0 : ℕ) (ε : ℝ), 0 < H0 ∧ 0 < ε ∧ ∀ (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
      (∀ b : FF r, (∀ k, |b.1 k - (w0 (r := r)).1 k| ≤ ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| ≤ ε) → ev x X z Z s b ≤ 0 → |x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧
      ∀ (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ), 1 ≤ K → |x0| ≤ 2 → |z0| ≤ 1 → |Z0| ≤ 2 → (∀ j, |s0 j| ≤ 1) → ∀ (i : Fin (r + 2)) (p : SP r), ‖p - p0 ρ z0 i‖ ≤ 1 / 2 → ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0 →
        (|x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧ K * |x - x0| < H0 :=
  PaperM.st_steep_e r ρ hρ

end

section
open Module Matrix Filter Topology
open PaperM
variable {U E : Type}

/-- **Step A.n.** -/
theorem st_pattern [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite U] (x0 : U → E) (hs : Submodule.span ℝ (Set.range x0) = ⊤) (_hp : ∃ ψ : Dual ℝ E, ∀ u, 0 < ψ (x0 u)) :
    ∀ᶠ x in 𝓝 x0, (∀ ψ, IsVF x0 ψ → finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x0 u) = 0})) + 1 ≤ finrank ℝ E) → SamePat x x0 :=
  PaperM.st_pattern x0 hs _hp

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)

/-- **Step A.o.** -/
theorem st_onecut_star {r : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Finite J] (D : LD r (V ⊕ I) J) (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (hk : 0 < D.ka) (hd : 0 < D.δ) (hK : 0 < D.K0) {la : I → FV r × ℝ}
    (S : StarCoord (fun i => (la i).1) fun i => (la i).2) {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (la i).1) F) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G0 D.ka D.δ D.K0 γ (onf (fun i => (la i).1) (F fun i => (la i).1)) (F fun i => (la i).1) la), (∀ i, evq (x.2 i) = 0) →
      ∀ ψ : FF r →ₗ[ℝ] ℝ, IsVF (xL D F x.1 x.2) ψ → ∀ i k, ψ (xL D F x.1 x.2 (.inr (.inr i))) = 0 → ψ (xL D F x.1 x.2 (.inr (.inr k))) = 0 → i = k :=
  PaperM.st_onecut_star D hn hH hk hd hK S H

end

section
open Module Filter Topology
open PaperM
open PT4.Dim (F5 FF)
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}

/-- **Step A.p.** -/
theorem st_thin_star [Fintype V] [Fintype I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N)
    {h0 : E →L[ℝ] ℝ} {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p)
    (S : IsStar (h0 : E →ₗ[ℝ] ℝ) fun i => ((p0 i + c p0 i • h0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (hB : Frame B h0 fun i => p0 i + c p0 i • h0)
    {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (lamt B c p0 i).1) F) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ (onf (fun i => (lamt B c p0 i).1) (F fun i => (lamt B c p0 i).1)) (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2)) :=
  PaperM.st_thin_star B hR iR hN hc S hB H

end

end MarkedFacets
