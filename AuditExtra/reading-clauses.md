# The printed text and the formal statements, clause by clause

The first AI reader wrote these tables for the 18 items of `reading-items.txt`. The names D1, D2, ... are those of the item. "same" means that the formal part says the printed clause.

## I002: Corollary 1.3

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4; G a polytope of dimension less than d | 4 ≤ d; r < d; D6 G | same |
| K_1..K_k, k ≥ 1, subfields of R of finite degree over Q | 1 ≤ k; K : Fin k → Subfield ℝ; FiniteDimensional ℚ (K i) | same |
| F_i a realization of G with all coordinates in K_i | F i : D8 G; ∀ x a, (F i) x a ∈ K i | same |
| there is a d-polytope P with a marked face of the type of G | ∃ V P e, D6 P; the face condition is in D4 | same |
| M(P) has exactly k elements c_1..c_k | c : Fin k ≃ D9 P (a bijection) | same |
| the marked face is projectively equivalent to F_i in every realization in c_i | ∀ i w, D10 w = c i → D4 (F i) w e | same |
| c_i is over L if and only if K_i ⊆ L | ∀ i L, D5 (c i) L ↔ K i ≤ L | same |

Verdict: MATCH.

## I003: Theorem G (a)

| Printed clause | Formal part | Agrees |
|---|---|---|
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set, S compact | `D5 S`, `S.Nonempty`, `IsCompact S` | yes |
| F a regular family of systems of m facets on S | `D18 L F`: regular coordinates (D20, D17), system with face lists L for each y (D21, D22/D23, D2) | yes |
| its joint frame map Ω = (A_j), M_j = M_1 A_j | `D13 (D3 S) L F j0 A`: continuous forms, corners (D9), M_j = (c_j − p, b−a, c−a, d−a) (D31), any j0 as the first facet | yes, for every choice |
| realized if and only if homotopic to one constant | `D16 F ↔ D4 j0 (D3 (I × S)) A`; D4: det ≠ 0, H_j0 = 1, first columns not positive multiples for i ≠ j, constant at 0, A at 1 | yes |
| if this holds: realized without a model, S' = S, θ = id | `D4 ... A → D35 4 F`; D35 has Θ : M(P) ≃ₜ S, regular in both directions, no model | yes |

## I011: Theorem I

| Printed clause | Formal part | Agrees |
|---|---|---|
| d ≥ 4 | `4 ≤ d` | yes |
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set | `D1 S`, `S.Nonempty` | yes |
| F a regular family of systems of m faces of dimensions a_j | `D28 d a L F`: regular coordinates, span of rank a_j + 1 and face list L_j (D25/D26), forms (D18); a_j < d follows from the forms and m ≥ 2 | yes |
| F is realized, with disjoint marked faces of dimensions a_j | `D27 d a F`: D4 face, rank of the lifted points a_j + 1, disjoint, injective, model, Θ' (D2), one T with positive multiples | yes |
| if and only if there are a model θ : S' → S and a family F' | `D27 d a F ↔ ∃ ν' S' θ F', D1 S' ∧ D8 θ ∧ ...` | yes |
| F' regular, with the same names, faces and dimensions | `D28 d a L F'` with the same V, L, a | yes |
| F' contractible | `D24 d a L F'`: semialgebraic forms, vertex flags (D19), semialgebraic basis R of ker σ, M_j = R B_j (D31), semialgebraic homotopy in W(a) (D23: independent columns, first columns not positive multiples) to a constant | yes |
| for each y' one linear bijection takes F'_{y'} to positive multiples of F_{θ(y')} | `∀ y', D30 (F' y') (F (θ y'))` | yes |

## I013: Theorem B

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 5 | ∀ d, d ≥ 5 → D1 d | same |
| all non-empty basic S, T and every regular f : S → T | D1: basic and non-empty S, T; f regular (D11) | same |
| a d-polytope P with a marked facet e of the type of a polytope G | D1: ∃ G, P, e; facet (D7); restriction map (D13) | same |
| homeomorphisms Theta, Psi regular in both directions | Θ, Ψ with D3 | same |
| Psi ∘ res_e = f ∘ Theta | ∀ c, Ψ (res c) = f (Θ c) | same |
| for d ≤ 4 this is false | ∀ d ≤ 4, ¬D1 d | same |

Verdict: MATCH.

## I016: Corollary 1.1

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4; G a (d−1)-polytope | 4 ≤ d; G : I → Fin (d − 1) → ℝ, D6 G | same |
| G is projectively equivalent to one with real algebraic coordinates | ∃ G', D6 G' ∧ D7 G G' (identity of names) ∧ all coordinates IsAlgebraic ℚ | same |
| a projectively unique d-polytope P | D6 P ∧ D8 P | same |
| with a facet | D5 P (Set.range e) | same |
| that is projectively equivalent to G in every realization | ∀ w : D9 P, D4 G w e | same |

Verdict: MATCH.

## I018: Theorem E

| Printed clause | Formal part | Agrees |
|---|---|---|
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set | `D4 S`, `S.Nonempty` | yes |
| F a regular family of systems of m facets on S | `D17 L F` | yes |
| F is realized (hypothesis) | `D15 F →` | yes |
| then its joint frame map is homotopic to one constant | `∀ A, D12 (D2 S) L F j0 A → D3 j0 (D2 (I × S)) A`: all continuous forms and all corners | yes |
| for some continuous semialgebraic forms and some corners the homotopy can be taken semialgebraic | `∃ A, D12 (D26 S) L F j0 A ∧ D3 j0 (D27 S) A` | yes |

## I020: Theorem K

| Printed clause | Formal part | Result |
|---|---|---|
| j < d, d ≥ 4, G a j-polytope | j < d, 4 ≤ d, D7 G | same |
| S a non-empty basic set; F_y realizations of G, coordinates regular on S | D1 S, S.Nonempty, F : S → D12 G, D10 for each coordinate | same |
| there is n_0 that depends only on d, G, S and the family | ∃ n₀ after these data and before n | same |
| for every integer n ≥ n_0 | ∀ n, n₀ ≤ n → | same |
| there are a d-polytope P, a list e of vertices and a homeomorphism Theta | ∃ V P e Θ | same |
| P has exactly n vertices | Fintype.card V = n, D7 P | same |
| Theta regular in both directions | D2 Θ (in D11) | same |
| in every realization e lists the vertices of a face that a projective map takes to F_y, y = Theta([w]) | last part of D11: ∀ w, D5 (F (Θ [w])) w e | same |
| a class is over L if and only if its image has all coordinates in L | middle part of D11: D6 c L ↔ ∀ n, (Θ c) n ∈ L | same |

Verdict: MATCH.

## I022: Theorem C

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4 | ∀ d, 4 ≤ d → D1 d ∧ D11 d | same |
| m ≥ 0; G_1..G_m polytopes of dimensions less than d | all m; r j < d in D1. D11 does not ask r j < d, so part (ii) is more general than the print | same (formal more general in (ii)) |
| (i) S, F_{j,y} regular, N | D1: basic non-empty S, regular families, ∀ N | same |
| (i) P with more than N vertices, pairwise disjoint lists e_j, Theta regular in both directions | D1: N < card V, D12 disjoint, D3 Θ | same |
| (i) in every realization e_j is a face projectively equivalent to F_{j,y}, y = Theta([w]) | D1: ∀ w j, D6 | same |
| (ii) for given P with marked faces, common vertices allowed: S, F_{j,y}, Theta | D11: no disjointness hypothesis; basic non-empty S, regular families, D3 Θ, D6 for all w and j | same |
| for no d ≤ 3 does (i) hold for all data | ∀ d ≤ 3, ¬D1 d | same |

Verdict: MATCH.

## I023: Corollary 1.7

Differing clause: none

| Printed clause | Formal part | Agrees |
|---|---|---|
| d ≥ 4, m ≥ 2 | `4 ≤ d`, `2 ≤ m` (`NeZero d` follows from `4 ≤ d`) | yes |
| G_1,…,G_m are polytopes of dimensions less than d | `Finite (I j)`, `r j < d`, `D12 (G j)`: the points span R^(r j) affinely, none in the hull of the others | yes |
| Z is a set of lists F, one vector of R^(d+1) for each vertex of G_j | `Z : Set ((j : Fin m) → I j → Fin (d + 1) → ℝ)` | yes |
| There is a d-polytope P with pairwise disjoint marked faces of the types of G_j | `D7`: finite `V`, `D12 P`, `D13 e` (disjoint ranges), `D5 (G j) P (e j)` (injective, image is a face, faces of G_j correspond to faces of P; faces are `D11`) | yes |
| Z is exactly the set of the positions in all realizations of P | `D7`: `Z = {F | ∃ w : D14 P, D3 w e F}`; `D14`: polytopes with the same names and faces; `D3`: linear bijection T, k > 0, T(1, w a) = k • F a | yes |
| if and only if (1), (2), (3), (4) | `D7 d G Z ↔ D4 Z ∧ D1 G Z ∧ D6 Z ∧ D2 G Z` | yes |
| (1) Z not empty, closed under one linear bijection up to positive factors | `D4`: `Z.Nonempty`, and T F = k • F' with k > 0 gives F' ∈ Z | yes |
| (2) each F in Z is the position of marked faces of these types in some d-polytope | `D1`: for each F ∈ Z there are V, P, e with `D12`, `D13`, `D5`, `D3 P e F` | yes |
| (3) finite union of sets given by polynomial equations and strict inequalities, rational coefficients | `D6`: n pieces, finite sets E s, Q s over ℚ, p = 0 on E s, 0 < p on Q s | yes |
| (4) any two marked facets have, for the same vertex flags, the same relative orientation in all members of Z | `D2`: i ≠ j, `r i + 1 = d`, `r j + 1 = d`, vertex flags v, v' (`D15` on the faces of G_i, G_j), equal `D9` for all F, F' ∈ Z | yes |
| Relative orientation: sign of det(F_j(v'_0), F_i(v_0..v_(d-1))) · det(F_i(v_0), F_j(v'_0..v'_(d-1))) | `D9 (F i) (F j) v v'`: sign of the product of the same two determinants | yes |
| For d = 4 and two tetrahedra | `G : Fin 2 → Fin 4 → Fin 3 → ℝ` with `D12 (G j)`, d = 4 (for all such pairs) | yes |
| condition (4) cannot be left out | `∃ Z, D4 Z ∧ D1 G Z ∧ D6 Z ∧ ¬D7 4 G Z` | yes |

## I024: Theorem G (b)

| Printed clause | Formal part | Agrees |
|---|---|---|
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set | `D3 S`, `S.Nonempty` | yes |
| F a regular family of systems of m facets on S | `D24 L F` | yes |
| F is bounded | `D5 L F`: U(y) with det ≠ 0, k > 0, both explicit (D10 with D11 to D16), K compact, each member a system with lists L (D28), scaled system in K for each y | yes |
| realized iff, for some continuous semialgebraic forms and some corners, the joint frame map is homotopic to one constant by a semialgebraic homotopy | `∀ j0, D22 F ↔ ∃ A, D19 (D33 S) L F j0 A ∧ D2 j0 (D34 S) A`; D19 holds the ∃ over forms and corners | yes |
| if a semialgebraic homotopy contracts S to a point, every bounded family is realized | `(∃ c y0, coordinates of c in D34 S, c(0,y)=y0, c(1,y)=y) → D22 F`, for each bounded F | yes |

## I027: Theorem J

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4 | 4 ≤ d | same |
| I an ideal of Q[y_1..y_n] with a non-empty set S of real zeros; N a natural number | I : Ideal (MvPolynomial (Fin n) ℚ), ∃ y, ∀ f ∈ I, f(y) = 0; ∀ N | same |
| a d-polytope P with more than N vertices | D31 v, N < Fintype.card V | same |
| normalized slack matrices: zero and positive entries, entry 1 on a spanning forest, minors of size d+2 zero | D12, D13, D14 (entries), D15 T (D16 v) (spanning forest), rank ≤ d + 1; equations D26 | same |
| A_P: the quotient ring with all elements without a zero on M(P) inverted | D18 v T = localization D19 (D22 v T) with D23 | same |
| another spanning forest gives an isomorphic ring | the statement holds for every spanning forest T | same |
| B_I: Q[y]/I with all elements without a zero on S inverted | D20 I = localization D19 at all real points | same |
| an isomorphism of Q-algebras A_P ≅ B_I | φ : D18 v T ≃ₐ[ℚ] D20 I | same |
| that induces a homeomorphism M(P) → S | Θ : D2 v ≃ₜ zero set; evaluation at Θ [w] of φ r = evaluation at the slack matrix of w of r (D11, D24) | same |
| regular in both directions | D1 Θ | same |

Verdict: MATCH.

## I028: Corollary 1.4

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4; G_1..G_m polytopes of dimensions less than d | 4 ≤ d; D5 (G j); r j < d | same |
| X ⊆ M(G_1) × ... × M(G_m) | X : Set ((j) → D10 (G j)) | same |
| a d-polytope P with pairwise disjoint marked faces of the types of G_j | ∃ V P e, D5 P ∧ D8 e ∧ ∀ w j, ∃ G', D4 G' w (e j) | same |
| whose shapes, in all realizations of P, are together exactly the lists in X | {c \| ∃ w, ∀ j, ∃ G', [G'] = c j ∧ D4 G' w (e j)} = X | same |
| if and only if X is not empty | ↔ X.Nonempty ∧ ... | same |
| and the set of all lists of realizations with classes in X is semialgebraic | D7 {z \| ∃ w, classes of w in X, coordinates of w = z} | same |

Verdict: MATCH.

## I031: Corollary 1.2

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4, m ≥ 0, S a non-empty basic set | 4 ≤ d, ∀ m : ℕ, D2 S, S.Nonempty | same |
| G_j a polytope of dimension less than d | D7 (G j), r j < d | same |
| Psi_j : M(G_j) → T_j a homeomorphism onto a set in some R^{n_j}, regular in both directions | T j : Set (Fin (k j) → ℝ), Ψ j : D15 (G j) ≃ₜ T j, D3 (Ψ j) | same |
| f_j : S → T_j regular | D10 (f j) | same |
| a d-polytope P with pairwise disjoint marked faces e_j of the types of G_j | D7 P, D13 e, D12 (G j) P (e j) (res j) | same |
| Theta : M(P) → S a homeomorphism regular in both directions | Θ : D15 P ≃ₜ S, D3 Θ | same |
| Psi_j ∘ res_{e_j} = f_j ∘ Theta for all j | ∀ j c, Ψ j (res j c) = f j (Θ c) | same |

Verdict: MATCH.

## I034: Theorem D

| Printed clause | Formal part | Result |
|---|---|---|
| d ≥ 4; S a non-empty basic set | 4 ≤ d; D1 S; S.Nonempty | same |
| X_y d-polytopes with the same names and faces, coordinates regular on S | D9 for each coordinate; D6 (X y); D4 (X y) Z ↔ D4 (X y') Z | same |
| 𝓕 a set, possibly empty, of pairwise disjoint facets; N a natural number | ∀ y, ∀ G ∈ 𝓕, D5 (X y) G; pairwise Disjoint; no nonempty hypothesis; ∀ N | same |
| a d-polytope P with more than N vertices | D6 P, N < Fintype.card V | same |
| an injective map e from the vertices of the facets in 𝓕 to the vertices of P | e on {a // ∃ G ∈ 𝓕, a ∈ G}, Function.Injective e | same |
| Theta : M(P) → S a homeomorphism regular in both directions | Θ : D11 P ≃ₜ S, D2 Θ | same |
| (a) e(F) is a facet of P and e takes faces of F to faces of P | D5 P (image of G); ∀ y, Z ⊆ G, D4 (X y) Z → D4 P (image of Z) | same |
| (b) for every realization w one linear bijection takes (X_{y,a},1) to a multiple of (w_{e(a)},1), y = Theta([w]) | ∀ w : D10 P, ∃ T c, T (1, X (Θ [w]) a) = c a • (1, w (e a)) | same |
| (b) the multiple is positive | 0 < c a | same |
| (b) for all vertices a of the facets in 𝓕 together | ∀ a in {a // ∃ G ∈ 𝓕, a ∈ G} | same |

Verdict: MATCH.

## I037: Theorem A

| Printed clause | Formal part | Result |
|---|---|---|
| (i) S, F_y, N; P with more than N vertices, e, Theta regular in both directions, marked face, subfields | D1 d G | same |
| (i) more than N vertices | N < card V in D1 | same |
| (ii) for a given P and e: S, F_y and Theta with the two properties of (i) | D12 d G | same |
| (iii) j and d any natural numbers, no hypothesis | ∀ j d : ℕ | same |
| (iii) (i) and (ii) both hold for every j-polytope G | (∀ I G, D8 G → D1 d G) ∧ (∀ I G, D8 G → D12 d G) | same |
| (iii) if and only if j < d and d ≥ 4 | ↔ j < d ∧ 4 ≤ d | same |
| (i), (ii) under j < d and d ≥ 4 | the direction from right to left of (iii) | same |

Verdict: MATCH.

## I043: Theorem F

| Printed clause | Formal part | Agrees |
|---|---|---|
| S a non-empty basic set | `D3 S`, `S.Nonempty`; D3: finitely many rational polynomials = 0 and > 0 | yes |
| F a regular family of systems of two facets | index type `Fin 2`; `D16 L F`: regular coordinates (D18, D15) and a system for each y (D20: face list L, rank 4, D21/D22, and forms, D1) | yes |
| frame map M = β₁⁻¹β₂ : S → GL₃(ℝ) | `D11 C L F M`: forms in C, one corner in each facet (D7), vectors scaled to σ = 1 (D34), list 1 = list 0 times M (D31) | yes |
| F is realized | `D14 F`: 4-polytope (D12), disjoint injective facet markings (D10), model S' with regular θ, homeomorphism Θ' regular in both directions (D4), one linear bijection T with positive multiples | yes |
| if and only if | `D14 F ↔ D24 ...` | yes |
| homotopic to one constant by a semialgebraic homotopy | `D24 (D27 S) M`: H in GL₃ for all (t,y), H(0,·)=K, H(1,·)=M, entries continuous with semialgebraic graph (D19, real algebraic constants); forms from `D26 S` | yes |
| S compact: homotopic to one constant is enough | `IsCompact S → ∀ M, D11 (D2 S) L F M → (D14 F ↔ D24 (D2 (I × S)) M)`: only continuous forms and homotopy | yes (the formal text gives the equivalence) |

## I044: Theorem H

| Printed clause | Formal part | Agrees |
|---|---|---|
| d ≥ 4 | `4 ≤ d` | yes |
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set | `D2 S`, `S.Nonempty` | yes |
| F a regular family of systems of m facets of d-polytopes | `D30 d L F`: regular coordinates, span of rank d (D26/D27), forms (D22) | yes |
| realized iff, for some continuous semialgebraic forms and some vertex flags, the joint frame map is homotopic to one constant by a semialgebraic homotopy | `D29 d F ↔ ∃ l v A, D25 (D14 S) L F l v ∧ D28 F l v j0 A ∧ D23 j0 (D15 S) A`; flags D32, frame D35, target space D24 | yes |
| if this holds for one choice, it holds for every choice | `(∃ l v A, ...) → ∀ l v A, D25 (D14 S) ... → D28 ... → D23 j0 (D15 S) A` | yes |
| S compact: continuous forms and any homotopy to one constant are enough | `IsCompact S → ∀ l v A, D25 (D1 S) ... → D28 ... → (D29 d F ↔ D23 j0 (D1 (I × S)) A)` | yes |
| then F is realized without a model | `D23 j0 (D1 (I × S)) A → D21 d F`; Θ : M(P) ≃ₜ S | yes |

## I048: Corollary 1.6

| Printed clause | Formal part | Agrees |
|---|---|---|
| d ≥ 4 | `4 ≤ d` | yes |
| m ≥ 2 facets / faces | `2 ≤ Fintype.card J` | yes |
| S a non-empty basic set | `D1 S`, `S.Nonempty` | yes |
| F a regular family of systems of m faces of d-polytopes | `D19 d a L F`, for all dimensions a | yes |
| for each y the linear spans of F_{1,y}, ..., F_{m,y} are independent | `∀ y, iSupIndep fun j => span (range (F y j))` | yes |
| then F is realized | `D18 d a F`: disjoint marked faces of dimensions a_j, model, Θ', one T with positive multiples | yes |
