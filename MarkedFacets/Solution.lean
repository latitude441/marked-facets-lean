/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MarkedFacets.Challenge
import MarkedFacets.Statements

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems A to G and Corollaries 1.1 to 1.4 of the paper Universality for projective realization spaces of polytopes and the joint position of marked facets. (The file also proves that the frame maps of Theorems E, F and G exist.)

The file connects two lists of definitions. MarkedFacets.Challenge states the theorems with its own definitions, made only from the basic library. The files of the library use other names. For polytopes, faces, realizations, shape spaces, basic sets and regular functions the two forms unfold to the same terms, so a theorem for one list is a theorem for the other. For the systems of facets the two lists have different records with the same fields, so the file proves that the notions are equivalent, one by one (threePolytope_iff, forms_iff, system_iff, realized_iff, edge_iff, corner_iff, choice_iff, frameMap_iff, pairFrameMap_iff, explicit_of, bounded_of). In each of these proofs the fields of one record are put into the places of the other one.

classOf_eq. The relation "projectively equivalent, name by name" is reflexive (the identity), symmetric (the inverse linear map, the inverse factors) and transitive (the composition, the products of the factors). So two realizations have one class in the quotient if and only if they are equivalent.

theorem_A, theorem_B, theorem_C, corollary_1_2, corollary_1_4, theorem_D. Each is the theorem of the library with this content.

corollary_1_1. This is the library theorem theoremADim. For G equivalent to a polytope with real algebraic coordinates it gives a projectively unique d-polytope P and a list e of vertices of P that is a facet, such that e has the shape of G in each realization of each class of P. Each realization w is in its own class, so e has the shape of G in w. The hand proof of theoremADim is at the head of Library/FacetAllDim/Main.lean.

corollary_1_3. This is the statement on several marked faces and k classes for one marked face. All F_i are realizations of one G, so they have the same faces, as the general statement asks. In the class number i the marked face has the shape F_i, and the class is over L if and only if K_i is contained in L.

theorem_E, theorem_F, theorem_G_a, theorem_G_b. A basic set is written with its two finite sets of polynomials. Then the theorems of the library on the systems over this set apply, and the equivalences above translate the hypotheses and the conclusions. In theorem_G_b the explicit functions are translated by induction on their construction.

frameMapsExist. The forms: for each facet F_j the sum over the other facets of the forms of Step 2.d is a form that is 0 on F_j and positive on the others, with regular, so semialgebraic, coefficients. The corners: each 3-polytope has a vertex with two neighbouring 2-faces, and their common edge and the two next edges at this vertex are a corner; it is read from the face lists, so it serves for all y. The four vectors of the first facet are independent, so the matrices A_j are the solutions of linear systems, and they exist.

=== STATEMENTS
* classOf_eq : For two realizations w, w' of v: they have the same class in M(v) if and only if a linear bijection of R x R^d carries each (1, w_i) to a positive multiple of (1, w'_i).
* theorem_A : For `j < d` and `d ≥ 4` the statements (i) and (ii) hold for every `j`-polytope `G`, and for no other pair `(j, d)` do both hold for every `j`-polytope. This one equivalence is the printed (i), (ii) and (iii). Here (i) says: for each regular family F_y of realizations of G over a non-empty basic set S and each N there are a d-polytope P with more than N vertices, a marked face e and a homeomorphism from M(P) to S, regular in both directions, such that a class is over a subfield L of R if and only if its point has all coordinates in L, and e has the shape F_y in every realization over y. And (ii) says: for a d-polytope P with a marked face that has the shape of a realization of G there are such S, F and homeomorphism for this P and this face.
* theorem_B : Let `d ≥ 5`. Every regular map between two non-empty basic sets is the restriction map of a `d`-polytope to a marked facet, in coordinates that are regular in both directions. For `d ≤ 4` this is false. In detail: for regular f : S -> T there are a polytope G, a d-polytope P with a marked facet e of the type of G and homeomorphisms from M(P) to S and from M(G) to T, both regular in both directions, that carry the restriction map to f.
* corollary_1_1 : Let `d ≥ 4`, and let `G` be a `(d - 1)`-polytope that is projectively equivalent to one with real algebraic coordinates. There is a projectively unique `d`-polytope with a facet that is projectively equivalent to `G` in every realization.
* theorem_C : For `d ≥ 4` the statements (i) and (ii) hold. For no `d ≤ 3` does (i) hold for all data. Here (i) says: for polytopes G_j of dimensions less than d, j < m, m >= 0, regular families F_j of realizations of G_j over one non-empty basic set S and each N there are a d-polytope P with more than N vertices, pairwise disjoint marked faces e_j and a homeomorphism from M(P) to S, regular in both directions, such that each e_j has the shape F_j(y) in every realization over y. And (ii) says: for a d-polytope P with marked faces of the types of polytopes G_j, with common vertices or not, there are a non-empty basic set S, regular families F_j and such a homeomorphism.
* corollary_1_2 : Let `d ≥ 4`, and let `S` be a non-empty basic set. For `j < m` let `G j` be a polytope of dimension less than `d`, let `Ψ j` be a homeomorphism from its shape space onto a set `T j` that is regular in both directions, and let `f j : S → T j` be regular. There are a `d`-polytope `P` with pairwise disjoint marked faces `e j` of the types of the `G j` and a homeomorphism `Θ` from its shape space onto `S`, regular in both directions, with `Ψ j ∘ res j = f j ∘ Θ` for all `j`.
* corollary_1_3 : Let `d ≥ 4`, let `G` be a polytope of dimension less than `d`, let `K i`, `i < k`, `k ≥ 1`, be subfields of `ℝ` of finite degree over `ℚ`, and let `F i` be a realization of `G` with all coordinates in `K i`. There is a `d`-polytope `P` with a marked face `e` whose shape space has exactly `k` elements `c i`; the marked face has the shape `F i` in every realization in the class `c i`; and `c i` is over a subfield `L` of `ℝ` if and only if `K i ⊆ L`.
* corollary_1_4 : Let `d ≥ 4`, let `G j`, `j < m`, be polytopes of dimensions less than `d`, and let `X` be a set of lists of classes, one class of each `G j`. There is a `d`-polytope `P` with pairwise disjoint marked faces of the types of the `G j` whose shapes, in all realizations of `P`, are together exactly the lists in `X`, if and only if `X` is not empty and the set of all lists of realizations of the `G j` with classes in `X` is semialgebraic. A list of realizations is one point, with the coordinates `(j, i, a)`.
* theorem_D : Let `d ≥ 4`, let `S` be a non-empty basic set, and let `X y`, `y ∈ S`, be `d`-polytopes with the same names and the same faces whose coordinates are regular on `S`. Let `𝓕` be a set, possibly empty, of pairwise disjoint facets of the `X y`, and let `N` be a natural number. There are a `d`-polytope `P` with more than `N` vertices, an injective map `e` from the set of all vertices of the facets in `𝓕` to the vertices of `P`, and a homeomorphism `Θ` from the shape space of `P` onto `S`, regular in both directions, such that (a) for `G ∈ 𝓕` the set `e(G)` is a facet of `P`, and `e` takes the faces of `G` to faces of `P`; (b) for any realization `w` of `P` and `y = Θ [w]` one linear bijection takes the vector `(1, X y a)` to a positive multiple of `(1, w (e a))` for all vertices `a` of the facets in `𝓕` together.
* theorem_E : Let `S` be a non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. If `F` is realized, then its joint frame map is homotopic to one constant, for each continuous choice of the forms and each choice of the corners; and for some semialgebraic choice of the forms and some choice of the corners the homotopy can be taken semialgebraic.
* theorem_F : Let `S` be a non-empty basic set and let `F` be a regular family of systems of two facets on `S`. For each semialgebraic choice of the forms and each choice of the corners, `F` is realized if and only if its frame map `S → GL_3(ℝ)` is homotopic to one constant by a semialgebraic homotopy. If `S` is compact, every continuous choice and every continuous homotopy can be used.
* theorem_G_a : Let `S` be a compact non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. For each continuous choice of the forms and each choice of the corners, `F` is realized if and only if its joint frame map is homotopic to one constant. If `S` is also contractible, every such family is realized. (The paper does not print this last sentence.)
* theorem_G_b : Let `S` be a non-empty basic set and let `F` be a bounded regular family of systems of at least two facets on `S`. Then `F` is realized if and only if, for some semialgebraic choice of the forms and some choice of the corners, its joint frame map is homotopic to one constant by a semialgebraic homotopy. If a semialgebraic homotopy `c` contracts `S` to a point, every bounded family is realized.
* frameMapsExist : The frame maps in Theorems E, F and G exist, for some semialgebraic choice of the forms and some choice of the corners. So these theorems are not empty. The paper proves this where it defines the frame map.
-/

/-!
# The theorems of `Challenge.lean`, proved

Each theorem here has a statement of `Challenge.lean` as its type. The first lemmas compare the notions of `Challenge.lean` with those of `Library/`; all other
definitions agree by unfolding.
-/

namespace MarkedFacets.Solution

open MarkedFacets.Challenge PT4.Ari

/-- Two realizations have the same class if and only if they are projectively equivalent, vertex by vertex. -/
theorem classOf_eq {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {w w' : Realization v} : classOf w = classOf w' ↔ IsProjIso w.1 w'.1 (Equiv.refl V) :=
  PT4.G.cl_eq (v := v)

theorem theorem_A : Theorem_A := face_theorem

theorem theorem_B : Theorem_B := corollary_maps.2

theorem corollary_1_1 : Corollary_1_1 := fun d hd I _ G h h' =>
  let ⟨V, fV, P, e, a, b, c, r⟩ := theoremADim d hd I G ⟨h, h'⟩
  ⟨V, fV, P, e, a, b, c, fun w => r (classOf w) w rfl⟩

theorem theorem_C : Theorem_C := MarkedFacets.theorem_B

theorem corollary_1_2 : Corollary_1_2 := corollary_maps.1

theorem corollary_1_3 : Corollary_1_3 := by
  intro d k hd hk K hK I _ r G hr hG F hF
  obtain ⟨V, fV, P, e, c, -, h1, -, -, h2, -, h3⟩ := (corollary_C.1 d k hd hk K hK Unit (fun _ => I) (fun _ => r) (fun _ => hr) (fun i _ => (F i).1) (fun i _ => (F i).2.1)
    (fun i i' _ => PT4.G.comb_trans (PT4.G.comb_symm (F i).2.2) (F i').2.2)).2 (fun i _ => ⟨(F i).1, hF i, PT4.G.proj_refl _⟩) 0
  exact ⟨V, fV, P, e (), c, h1, fun i w hw => h3 i () w hw, h2⟩

theorem corollary_1_4 : Corollary_1_4 := fun d hd m I _ r G hr hG X => corollary_sets d hd m I r hr G hG X

theorem theorem_D : Theorem_D := fun d hd n S hS ne A _ X Xr hX Xf F hF dis N => one_lattice d hd n S hS ne A X Xr hX Xf F hF dis N

/-! ## The notions of Theorems E, F and G -/
section compare
variable {s J : Type} {V : J → Type} {E H : Finset (MvPolynomial s ℚ)} {L : ∀ j, Set (Set (V j))}

lemma threePolytope_iff {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} : IsThreePolytope L g ↔ PT4.Jl.Fac3 L g :=
  ⟨fun h => ⟨h.rank, (h.faces _).1 h.pointed, fun v => (h.faces _).1 (h.vertices v), fun Z => (h.faces Z).symm⟩,
    fun h => ⟨h.rk, (h.ls _).1 h.pt, fun v => (h.ls _).1 (h.vt v), fun Z => (h.ls Z).symm⟩⟩

lemma forms_iff {F : ∀ j, V j → Fin 5 → ℝ} {l : J → Fin 5 → ℝ} : ArePositionForms F l ↔ PT4.Mf.PosM F l := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.z, h.p⟩⟩

lemma system_iff {F : ∀ j, V j → Fin 5 → ℝ} : IsSystem L F ↔ PL4J.Sys L F :=
  ⟨fun h => ⟨fun j => threePolytope_iff.1 (h.1 j), h.2.imp fun _ => forms_iff.1⟩, fun h => ⟨fun j => threePolytope_iff.2 (h.fac j), h.frm.imp fun _ => forms_iff.2⟩⟩

lemma family_of {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} (h : IsRegularFamily L F) : PL4J.SysFam E H L F := ⟨h.1, fun y => system_iff.1 (h.2 y)⟩

lemma realized_iff {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} : IsRealized F ↔ PL4J.Realized E H F := by
  constructor
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, h4, ⟨E', H', h5⟩, h6, h7, h8⟩
    have h5' : S' = Basic E' H' := h5
    subst h5'
    exact ⟨U, fU, P, e, s', fs, E', H', θ, Θ', h1, h2, h3, h4, h6, h7, h8⟩
  · rintro ⟨U, fU, P, e, s', fs, E', H', θ, Θ', h1, h2, h3, h4, h6, h7, h8⟩
    exact ⟨U, fU, P, e, s', fs, _, θ, Θ', h1, h2, h3, h4, ⟨E', H', rfl⟩, h6, h7, h8⟩

lemma edge_iff {A : Type} {L : Set (Set A)} {u v : A} : IsEdge L u v ↔ PT4.Jl.Ed (fun (f : PT4.Jl.Ft L) v => v ∈ f.1) u v :=
  ⟨fun h => ⟨h.1.symm, fun w hw => h.2 w fun Z hZ => hw ⟨Z, hZ⟩⟩, fun h => ⟨h.1.symm, fun w hw => h.2 w fun Z => hw Z.1 Z.2⟩⟩

lemma corner_iff {A : Type} {L : Set (Set A)} {a b c d : A} :
    IsCorner L a b c d ↔ ∃ B B', PT4.Jl.Cor (fun (f : PT4.Jl.Ft L) v => v ∈ f.1) a b c d B B' := by
  constructor
  · rintro ⟨e1, e2, e3, n1, n2, n3, Z, Z', hZ, hZ', ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, t, i1, i2⟩
    exact ⟨⟨Z, hZ⟩, ⟨Z', hZ'⟩, edge_iff.1 e1, edge_iff.1 e2, edge_iff.1 e3, n1, n2, n3, a1, a2, a3, b1, b2, b3,
      fun f h h' => (t f.1 f.2 h h').imp Subtype.ext Subtype.ext, fun w hw => i1 w (edge_iff.2 hw), fun w hw => i2 w (edge_iff.2 hw)⟩
  · rintro ⟨B, B', h⟩
    exact ⟨edge_iff.2 h.eb, edge_iff.2 h.ec, edge_iff.2 h.ed, h.bc, h.bd, h.cd, B.1, B'.1, B.2, B'.2, ⟨h.Aa, h.Ab, h.Ac⟩, ⟨h.Ba, h.Bb, h.Bd⟩,
      fun Z hZ p q => (h.two ⟨Z, hZ⟩ p q).imp (congrArg Subtype.val) (congrArg Subtype.val), fun w hw => h.inA w (edge_iff.1 hw), fun w hw => h.inB w (edge_iff.1 hw)⟩

lemma choice_iff {S : Type} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} {l : J → S → Fin 5 → ℝ} {a b c d : ∀ j, V j} :
    IsChoice C L F l a b c d ↔ PL4J.IsChoice C L F l a b c d :=
  ⟨fun h => ⟨h.1, fun y => forms_iff.1 (h.2.1 y), fun j => corner_iff.1 (h.2.2 j)⟩, fun h => ⟨h.1, fun y => forms_iff.2 (h.2.1 y), fun j => corner_iff.2 (h.2.2 j)⟩⟩

lemma frameMap_iff [Fintype J] [∀ j, Fintype (V j)] {S : Type} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} {j0 : J} {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} :
    IsJointFrameMap C L F j0 A ↔ PL4J.IsFrameMap C L F j0 A :=
  ⟨fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.1 h, r⟩, fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.2 h, r⟩⟩

lemma pairFrameMap_iff {S : Type} {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ}
    {M : S → Matrix (Fin 3) (Fin 3) ℝ} : IsPairFrameMap C L F M ↔ PL4J.IsFrame2 C L F M :=
  ⟨fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.1 h, r⟩, fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.2 h, r⟩⟩

lemma explicit_of {f : Basic E H → ℝ} (h : IsExplicit (Basic E H) f) : PT4.Jc.Expl E H f := by
  induction h with
  | regular h => exact .reg h
  | constant h => exact .con h
  | add _ _ h h' => exact .add h h'
  | mul _ _ h h' => exact .mul h h'
  | inv _ h0 h => exact .inv h h0
  | sqrt _ h0 h => exact .sqrt h h0

lemma bounded_of {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} (h : IsBounded L F) : PL4J.Bounded E H L F :=
  let ⟨U, k, K, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨U, k, K, h1, fun i n => explicit_of (h2 i n), fun j v => explicit_of (h3 j v), h4, h5, fun x hx => system_iff.1 (h6 x hx), h7⟩

end compare

theorem theorem_E : Theorem_E := by
  rintro ν _ S ⟨E, H, hS⟩ ne J _ J2 V _ L F hF R j0
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, A, h2, h3⟩ := theorem_onlyif ne J2 (family_of hF) (realized_iff.1 R) j0
  exact ⟨fun A hA => h1 A (frameMap_iff.1 hA), A, frameMap_iff.2 h2, h3⟩

theorem theorem_F : Theorem_F := by
  rintro ν _ S ⟨E, H, hS⟩ ne V _ L F hF
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, h2⟩ := theorem_two ne (family_of hF)
  exact ⟨fun M hM => realized_iff.trans (h1 M (pairFrameMap_iff.1 hM)), fun co M hM => realized_iff.trans (h2 co M (pairFrameMap_iff.1 hM))⟩

theorem theorem_G_a : Theorem_G_a := by
  rintro ν _ S ⟨E, H, hS⟩ ne co J _ J2 V _ L F hF
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, h2⟩ := theorem_compact ne co J2 (family_of hF)
  exact ⟨fun j0 A hA => realized_iff.trans (h1 j0 A (frameMap_iff.1 hA)), fun h => realized_iff.2 (h2 h)⟩

theorem theorem_G_b : Theorem_G_b := by
  rintro ν _ S ⟨E, H, hS⟩ ne J _ J2 V _ L F hF hB
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, h2⟩ := theorem_bounded ne J2 (family_of hF) (bounded_of hB)
  refine ⟨fun j0 => realized_iff.trans ((h1 j0).trans ⟨?_, ?_⟩), fun h => realized_iff.2 (h2 h)⟩
  · rintro ⟨A, h3, h4⟩; exact ⟨A, frameMap_iff.2 h3, h4⟩
  · rintro ⟨A, h3, h4⟩; exact ⟨A, frameMap_iff.1 h3, h4⟩

theorem frameMapsExist : FrameMapsExist := by
  constructor
  · rintro ν _ S ⟨E, H, hS⟩ ne J _ J2 V _ L F hF j0
    have hS' : S = Basic E H := hS
    subst hS'
    obtain ⟨l, a, b, c, d, h⟩ := PL4J.choice_ex ne J2 (family_of hF)
    obtain ⟨A, r, -⟩ := PL4J.frame_ex J2 (family_of hF) j0 ⟨fun j i => (h.1 j i).1, h.2⟩
    exact ⟨A, l, a, b, c, d, choice_iff.2 h, r⟩
  · rintro ν _ S ⟨E, H, hS⟩ ne V _ L F hF
    have hS' : S = Basic E H := hS
    subst hS'
    obtain ⟨M, h⟩ := PL4J.frame2_ex ne (family_of hF)
    exact ⟨M, pairFrameMap_iff.2 h⟩

end MarkedFacets.Solution
