# Which formal proofs follow the printed proof

Paper: *Universality for projective realization spaces of polytopes and the joint position of marked facets*. The numbers are the printed ones. The list was made from the files of the release `marked-facets-v2.1`. `marked-facets-v2.2` has two second proofs less, for Steps 7.a and 7.c; no verdict here rests on them. `marked-facets-v2.3` has new proofs for Theorem J, Proposition A.3 and Step 8.d; their rows were written again.

Each formal proof was read beside the printed proof of the same result. The list says whether the formal proof is the printed one, and if not, where it differs. A difference is not a gap: Lean checks each formal proof, and the formal statements are those that `CORRESPONDENCE.md` compares with the print.

## The words

- **follows**: the formal proof has the steps of the printed proof in the same order. Routine details can differ.
- **partly**: the plan is the printed one, but at least one step is proved in another way. The last column names the step. "Small" means that the change is one short argument.
- **other route**: the argument is another one.

If a result has two formal proofs, the verdict is for the one that is nearer to the print, and the last column says what the other one does. If the parts of a result have different verdicts, each part has its own row, and the result counts as "partly".

## How the list was made

An AI system read the printed proofs and compared them with the hand proofs in the comments of the Lean files, and at single places with the Lean code. A second AI reader compared 39 of the results with the Lean code, without this list; three verdicts were changed after that. The rows of Theorem J, Proposition A.3 and Steps 8.d and 9.f are newer, and no second reader has checked them in this form. No person has checked the list. The list is about the route of a proof only. It says nothing about the statements.

## Counts

| | Results | follows | partly | other route |
|---|---|---|---|---|
| Theorems, corollaries, propositions and examples | 33 | 17 | 15 | 1 |
| Lettered steps | 65 | 54 | 9 | 2 |
| Together | 98 | 71 | 24 | 3 |

The 5 definitions (1.5, 11.1, 4.1, 8.1, A.1) have no proof and no row. Steps that only version 1 of the paper prints have no row.

Results that do not follow the print in all parts: A, B, C, F, G, H, I, J, 1.1, 1.3, 1.7, 4.2, 8.4, 12.1, A.2, A.3, 2.c, 4.b, 4.c, 7.a, 7.c, 9.e, 12.b, 12.c, 12.d, 12.h, 12.i.

## The list

### Theorems A to K

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Theorem A | partly | `MarkedFacets.face_theorem` | - | (i): the printed plan (a prism with corners cut and a host at each corner), written with a triangular system and explicit bounds, and with the hosts of the formal proof of Theorem 4.2. (ii) follows the print. (iii): that a dimension `d` at most 3 is not possible is shown with an example of exactly two classes; the print uses that `M(P)` is connected. (`Library/FacetFamilyDim/`) |
| Theorem B | partly | `MarkedFacets.corollary_maps` | - | Only the statement that `d` at least 5 is needed: it comes from the same example of exactly two classes, and not from the connected space `M(P)`. |
| Theorem C | partly | `MarkedFacets.theorem_B` | - | Only the statement that `d` at least 4 is needed: the same example, and not the connected space `M(P)`. |
| Theorem D | follows | `MarkedFacets.one_lattice` | - | - |
| Theorem E | follows | `MarkedFacets.theorem_onlyif`, `MarkedFacets.Marked.StepTwelve.contains_E` | - | `contains_E` is the printed deduction from Theorem H. `theorem_onlyif` is a separate proof. |
| Theorem F | partly | `MarkedFacets.theorem_two`, `MarkedFacets.Marked.StepTwelve.contains_F` | - | `contains_F` is the printed deduction from Theorem H, but for a compact `S` it uses Step 8.d and not the last sentence of Theorem H. `theorem_two` is a separate proof. (`MarkedFacets/StepTwelveContains.lean`) |
| Theorem G | partly | `MarkedFacets.theorem_compact`, `MarkedFacets.theorem_bounded` and 3 more | - | `contains_G_a` and `contains_G_b` are the printed deductions from Theorem H, but for a compact `S` part (a) uses Step 8.d and not the last sentence of Theorem H. `theorem_compact` and `theorem_bounded` are separate proofs. (`MarkedFacets/StepTwelveContains.lean`) |
| Theorem H | partly | `MarkedFacets.Marked.EveryDimension.joint_every_dimension`, `MarkedFacets.Marked.EveryDimension.realized_four` and 3 more | - | "Only if" is the printed walk, with all points moving at the same time. "If" has the printed plan, with Steps 12.h and 12.i proved in another way (below), and the vertices are made regular at the end and not at the start (Step 12.c). The sentence on compact `S` follows the print. |
| Theorem I | partly | `MarkedFacets.Marked.FacesEveryDimension.joint_faces_every_dimension` | - | "Only if" follows the print. "If": the new vectors stay semialgebraic, the cones are built, and the vertices are made regular at the end; the print makes the vectors regular first and uses Theorem H. |
| Theorem J | partly (small) | `PT4.SlackRing.theorem_J`, `PT4.SlackRing.theorem_J_shape` and 3 more | `PT4.SlackRing.question_all` | The proof is that of Section A.10, with the facts (R1) and (R2) for all rings with points. One difference: the facts on the real polytope (that it is a polytope, its facets, and all its realizations) are the theorems of the author's paper on projectively unique polytopes for such polytopes (`PT4.Cls.poly_c`, `PT4.Eng.engine_Qc`), and the print uses Steps A.c and A.i. The step to larger `d` by pyramids follows the print. The second proof, for `d = 4`, computes in the local rings at the real points. (`Library/PrintedRing/TheoremJ.lean`, `Library/SlackRing/EveryDimension.lean`) |
| Theorem K | follows | `MarkedFacets.VertexCounts.every_large_number` | - | It uses Proposition A.3 (below). |

### Corollaries, Theorem 4.2, examples and propositions

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Corollary 1.1 | other route | `MarkedFacets.theoremADim` | - | Print: Theorem A (i) for the set with one point. Lean: a direct construction of one polytope over the real algebraic numbers. (`Library/FacetAllDim/`) |
| Corollary 1.2 | follows | `MarkedFacets.corollary_maps` | - | - |
| Corollary 1.3 | partly (small) | `MarkedFacets.corollary_C` | - | The basic set has the coordinates of all shapes as further coordinates; the print finds them with Lagrange polynomials. (`Library/MarkedFaces/NumberFields.lean`) |
| Corollary 1.4 | follows | `MarkedFacets.corollary_sets` | `MarkedFacetsShort.RealizationSets.corollary_sets` | The second proof is the printed one. The main proof uses another basic set. |
| Corollary 1.6 | follows | `MarkedFacets.Marked.FacesEveryDimension.independent_faces` | - | The sum of forms at a vertex is over one flag of the vertex and not over all flags. |
| Corollary 1.7 | partly | `MarkedFacets.Marked.JointPositions.sets_of_joint_positions`, `MarkedFacets.Marked.JointPositions.orientation_needed` | - | Statement (4) comes from the homotopy of Theorem I with all realizations as the set of parameters; the print uses complete flags of the face lattice. For polygons: compactness of the orthogonal matrices in place of Gaussian elimination. The rest follows the print. (`MarkedFacets/JointPositionSteps/`) |
| Corollary 3.1 | follows | `MarkedFacets.Marked.matrix_universality` | - | - |
| Theorem 4.2 | partly | `MarkedFacets.families_host` | - | The printed plan (a base host with a lock, a window with the star, a density argument, thin sets). But the form `h` is first made rational by a linear map, the base host is rescaled and has one more cap that is not cut, and the steep caps are other ones, with six rim cells. (`Library/Family/Host.lean`, `Library/FacetFamilyDim/`) |
| Example 6.1 | follows | `MarkedFacets.Marked.covering_map_example`, `MarkedFacets.Marked.branched_map_example` and 3 more | - | - |
| Corollary 6.2 | follows | `MarkedFacets.Marked.tower`, `MarkedFacets.Marked.finite_tower` | - | - |
| Corollary 6.3 | follows | `MarkedFacets.Marked.levels` | - | - |
| Corollary 7.1 | follows | `MarkedFacets.Marked.affine_universality` | - | - |
| Corollary 7.2 | follows | `MarkedFacets.Marked.no_hypersurface`, `MarkedFacets.Marked.not_scribable_shape` and 2 more | - | - |
| Corollary 7.3 | follows | `MarkedFacets.Marked.subpolytope` | - | - |
| Corollary 7.4 | follows | `MarkedFacets.Marked.not_subpolytope_of_stacked` | - | - |
| Example 8.2 | follows | `MarkedFacets.Examples.turn_forms`, `MarkedFacets.Examples.turn_directions` and 10 more | - | - |
| Example 8.3 | follows | `MarkedFacets.Examples.re_two`, `MarkedFacets.Examples.M_pow` and 17 more | - | - |
| Example 8.4 | partly | `MarkedFacets.Examples.three_values`, `MarkedFacets.Examples.three_forms` and 15 more | - | For two facets the homotopies are explicit; the print uses that the second homotopy group of the rotation group is 0. For three facets a homotopy is used and not a bundle. |
| Example 8.5 | follows | `MarkedFacets.Marked.three_sphere_family`, `MarkedFacets.Marked.three_sphere_restricted` and 3 more | - | - |
| Example 12.1 | partly (small) | `MarkedFacets.Marked.FacesEveryDimension.model_needed`, `MarkedFacets.Marked.FacesEveryDimension.not_without_model` and 1 more | - | Last step: descent on the degree of the denominator; the print takes a limit at 0. |
| Proposition A.2 | partly | `MarkedFacets.LargeLayouts.proposition_A_2_i`, `MarkedFacets.LargeLayouts.proposition_A_2_ii` and 3 more | - | The base host is the printed one, with free sizes. The window has the steep caps of the formal proof of Theorem 4.2, and the bounds are stated in another form first. |
| Proposition A.3 | partly | `MarkedFacets.VertexCounts.PrintedLock.printed_i`, `MarkedFacets.VertexCounts.PrintedLock.printed_ii_near` and 5 more | - | (i) has the printed count, with the steep caps and the window of the formal proof of Theorem 4.2. (ii) follows the print. The lock (H3) is the printed one. The four theorems `proposition_A_3` are the same with one more clause in the lock, and (i) is deduced from the first of them. (`MarkedFacets/VertexCountsPrintedLock.lean`) |

### Lettered steps

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Step 2.a | follows | `MarkedFacets.fields_and_topology_automatic` | - | - |
| Step 2.b | follows | `MarkedFacets.closed_model_and_bounded_coordinates` | - | - |
| Step 2.c | partly | `MarkedFacets.small_functions` | - | Constant signs of polynomials for large `r`; the print uses one function `γ(r)` and a polynomial relation for it. |
| Step 2.d | follows | `MarkedFacets.facet_forms` | - | - |
| Step 3.a | follows | `MarkedFacets.slack1` | - | - |
| Step 3.b | follows | `MarkedFacets.flag_step` | - | - |
| Step 3.c | follows | `MarkedFacets.slack2` | `MarkedFacetsShort.SlackRealization.slack2` | The second proof is the printed one. The main proof counts ranks and uses no induction. |
| Step 4.a | follows | `MarkedFacets.good_near`, `MarkedFacets.good_image` | - | - |
| Step 4.b | partly | `MarkedFacets.prism`, `MarkedFacets.prism_table` | - | The vertex of each flag comes from a triangular system with explicit bounds; the print uses that the flags are connected and Step 2.c. (`Library/FacetFamilyDim/`) |
| Step 4.c | other route | `MarkedFacets.prism` | - | The common zeros come from the triangular systems of two flags that differ in one face; the print computes them from the facet forms. |
| Step 4.d | follows | `MarkedFacets.corner_many` | `MarkedFacetsShort.CornerCuts.st_corner` | The second proof is the printed one. The main proof uses an open dense set. |
| Step 4.e | follows | `MarkedFacets.star_formula`, `MarkedFacets.mu_reg` and 2 more | - | - |
| Step 4.f | follows | `MarkedFacets.shape` | `MarkedFacetsShort.SectionPolytope.shape` | The second proof is the printed one. The main proof has explicit bounds. |
| Step 4.g | follows | `MarkedFacets.frame_bracket`, `MarkedFacets.frame_cross` and 1 more | `MarkedFacetsShort.CrossFrame.frame_bracket_short`, `MarkedFacetsShort.CrossFrame.frame_cross_short` and 1 more | The second proof is the printed one. The main proof has a small difference. |
| Step 4.h | follows | `MarkedFacets.union_one_lattice`, `MarkedFacets.whole` | `MarkedFacetsShort.UnionOneLattice.union_one_lattice` | The second proof is the printed one. |
| Step 4.i | follows | `MarkedFacets.ev1` | - | - |
| Step 4.j | follows | `MarkedFacets.ev2` | - | - |
| Step 4.k | follows | `MarkedFacets.ev3`, `MarkedFacets.every` and 1 more | - | A positive factor comes from the form of a cut. |
| Step 6.a | follows | `MarkedFacets.every_carrier_has_a_polytope` | - | - |
| Step 6.b | follows | `MarkedFacets.gluing_two_carriers` | `MarkedFacetsShort.GluedSum.gluing_two_carriers` | The second proof is the printed one. The main proof describes the sum by its facets and its vertices. |
| Step 7.a | partly | `MarkedFacets.prep` | `MarkedFacetsShort.PreparedBoundary.Pr.st_prep` | The second proof is the printed one, but that a set is connected comes from a lemma on graphs and not from Alexander duality. The main proof adds the points in another order. (`MarkedFacets/ShortProofs/PreparedBoundary.lean`) |
| Step 7.b | follows | `MarkedFacets.trunc`, `MarkedFacets.prep_trunc` and 2 more | `MarkedFacetsShort.Truncation.Tr.trunc`, `MarkedFacetsShort.Truncation.Tr.prep_trunc` | The second proof is the printed one. The main proof has another order. |
| Step 7.c | partly | `MarkedFacets.realModel`, `MarkedFacets.extRealC` and 6 more | `MarkedFacetsShort.RealModels.Mo.realModel`, `MarkedFacetsShort.RealModels.Mo.extRealK` and 1 more | (a) and (b) follow the print. (c) for closed `S` is proved without Nash functions. The second proof of (b) is the printed one. (`MarkedFacets/ShortProofs/RealModels.lean`) |
| Step 7.d | follows | `MarkedFacets.Marked.small_simplices`, `MarkedFacets.Marked.smallSimplex_indep` and 2 more | - | - |
| Step 8.a | follows | `MarkedFacets.directions` | - | - |
| Step 8.b | follows | `MarkedFacets.choices_continuous`, `MarkedFacets.choices_semialgebraic` | `MarkedFacetsShort.CornerChoices.choices_continuous_short`, `MarkedFacetsShort.CornerChoices.choices_semialgebraic_short` | The second proof is the printed one. The main proof has another order of the moves. |
| Step 8.c | follows | `MarkedFacets.split` | - | - |
| Step 8.d | follows | `MarkedFacets.sa_homotopy`, `MarkedFacets.sa_homotopy_compact` and 1 more | - | At one place the print cites a published theorem, that `S` can be retracted to a compact set. Lean proves what is needed of it (`PL.M5.closed_deformation`), by an induction on the dimension; the points of the compact set need not stay fixed. |
| Step 9.a | follows | `MarkedFacets.rules_for_slabs` | `MarkedFacetsShort.SlabRules.rules_for_slabs_short` | The second proof is the printed one. |
| Step 9.b | follows | `MarkedFacets.cuts` | - | - |
| Step 9.d | follows | `MarkedFacets.single_matrices` | `MarkedFacetsShort.SlabMatrices.single_matrices_short` | The second proof is the printed one. The main proof is a chain of cuts through tetrahedra. |
| Step 9.e | partly | `MarkedFacets.finitely_many_small_steps` | - | The idea is the printed one, an increasing bounded function of time that is cut into equal parts. The function is another one: the largest sum of jumps; the print uses the total variation and the monotonicity theorem. |
| Step 9.f | follows | `MarkedFacets.null_homotopic_changes_cited` | `MarkedFacetsShort.NullHomotopicSlabs.null_homotopic_changes_short` | The second proof is the printed one; a diagonal matrix has entries 1 and -1. |
| Step 12.a | follows | `MarkedFacets.Marked.StepTwelve.choices_do_not_matter`, `MarkedFacets.Marked.StepTwelve.forms_and_vertex_flags_do_not_matter` and 5 more | - | - |
| Step 12.b | partly (small) | `MarkedFacets.Marked.StepTwelve.walk`, `MarkedFacets.Marked.StepTwelve.walk_wide` | - | All points move at the same time, with different heights; the print moves one point after the other. |
| Step 12.c | other route | `MarkedFacets.Marked.StepTwelve.tame_family_is_enough` | - | It is deduced from Step 12.b and Theorem H. The print moves the vertices to regular functions and uses this step for Theorem H. The proof of Theorem H does not use the Lean theorem of this step, so there is no circle. |
| Step 12.d | partly | `MarkedFacets.FanSteps.step_derived` | - | The star steps are made at each set of two or more old rays, in any order; the print makes them at the cones, from large ones to small ones, and uses that a cell is a direct sum. |
| Step 12.e | follows | `MarkedFacets.Average.average_of_absolute_values` | - | - |
| Step 12.f | follows | `MarkedFacets.FanSteps.step_maximum` | - | - |
| Step 12.g | follows | `MarkedFacets.ConeSteps.step_heights` | - | - |
| Step 12.h | partly | `MarkedFacets.SlabSteps.slabs_from_frames` | - | The slab goes from the given polytope to the simplex of a vertex flag, and the matrix is a product of elementary, diagonal and permutation matrices. The print cuts to a simple vertex and uses the walk of Step 12.b for the matrix. |
| Step 12.i | partly | `MarkedFacets.SlabSteps.slabs_from_refinements` | - | The facet forms of the slab are written down and Farkas' lemma is used. The print finds the faces of the convex hull of the two ends. |
| Step 12.j | follows | `MarkedFacets.ConeSteps.step_enlargement` | - | - |
| Step 12.k | follows | `MarkedFacets.ConeSteps.step_cone_in_cell`, `MarkedFacets.ConeSteps.step_cones_in_cells` | - | - |
| Step 12.l | follows | `MarkedFacets.SystemSteps.step_12l` | - | - |
| Step 12.m | follows | `MarkedFacets.SmallConeSteps.moving_a_small_cone`, `MarkedFacets.SmallConeSteps.exists_rot` and 5 more | - | - |
| Step 12.n | follows | `MarkedFacets.SmallConeSteps.small_cones_everywhere` | - | - |
| Step 12.o | follows | `MarkedFacets.SystemSteps.step_12o` | - | - |
| Step 12.p | follows | `MarkedFacets.SystemSteps.step_12p` | - | - |
| Step A.a | follows | `MarkedFacets.st_basic` | `MarkedFacetsShort.BasicNormalForm.st_basic` | The second proof is the printed one. |
| Step A.b | follows | `MarkedFacets.st_points` | - | - |
| Step A.c | follows | `MarkedFacets.st_polar` | - | - |
| Step A.d | follows | `MarkedFacets.st_rank` | - | - |
| Step A.e | follows | `MarkedFacets.st_lattice`, `MarkedFacets.st_lattice_same` | `MarkedFacetsShort.CapLattice.st_lattice_names`, `MarkedFacetsShort.CapLattice.st_lattice_same` | The second proof is the printed one. The main proof uses extreme points. |
| Step A.f | follows | `MarkedFacets.st_arsign` | - | - |
| Step A.g | follows | `MarkedFacets.st_frameok`, `MarkedFacets.frame_values` | `MarkedFacetsShort.FrameCaps.st_frameok` | The second proof is the printed one. |
| Step A.h | follows | `MarkedFacets.st_basefacts` | `MarkedFacetsShort.BaseFacts.st_basefacts` | The second proof is the printed one. |
| Step A.i | follows | `MarkedFacets.st_lock` | - | - |
| Step A.j | follows | `MarkedFacets.st_integers_host` | - | - |
| Step A.k | follows | `MarkedFacets.st_arith` | - | - |
| Step A.l | follows | `MarkedFacets.st_start_star` | - | - |
| Step A.m | follows | `MarkedFacets.st_steep_abd`, `MarkedFacets.st_steep_c` and 1 more | `MarkedFacetsShort.SteepRims.st_steep_abd`, `MarkedFacetsShort.SteepRims.st_steep_c` and 1 more | The second proof is the printed one. The main proof makes another small change in (c). |
| Step A.n | follows | `MarkedFacets.st_pattern` | `MarkedFacetsShort.StablePattern.st_pattern` | The second proof is the printed one. |
| Step A.o | follows | `MarkedFacets.st_onecut_star` | - | - |
| Step A.p | follows | `MarkedFacets.st_thin_star` | - | - |

`CLAIMS.tsv` has all Lean names of a row that ends with "more".

## The statement that rests on a cited theorem

No row of `CLAIMS.tsv` has a published theorem as a hypothesis. Until `marked-facets-v2.8` one row had one:

| Place | Lean | Theorem that the paper cites | Since `marked-facets-v2.9` |
|---|---|---|---|
| text of Section 5 (M(P) is connected for d ≤ 3) | `MarkedFacets.Remarks.shapes_connected` and 9 more | for d = 3: the realization space of a 3-polytope with a fixed affine basis is an open ball; Richter-Gebert and Ziegler, Realization spaces of 4-polytopes are universal, Bull. Amer. Math. Soc. 32 (1995), Definition 2 and Section 2, first consequence of Steinitz's Theorem; Steinitz and Rademacher (1934); until `marked-facets-v2.8` as the named hypothesis SteinitzOpenBall. For d ≤ 2: none | proved for every 3-polytope by another route (`Library/LiftLemma/`): the realizations over a fixed triangular facet form a cell, and polarity gives the polytopes without such a facet. That the realizations with four fixed vertices form an open ball is not proved, and no theorem uses it |

## Two more notes

- The example with the ideal `(y^m)` after Theorem J has two formal proofs. `PT4.PrintedJ.example_printed` gets it from the theorem, as the print does, with the ring of Laurent polynomials (`PT4.SlackRing.laurent`). `PT4.SlackRing.example_pow` and `example_not_radical` have a proof of their own.
- The formula for the number of the vertices, (A.11), has no formal statement of its own. The count is a step inside the formal proof of Proposition A.3.
