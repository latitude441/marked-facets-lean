/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Statements
public import MarkedFacets.ShortProofs.BaseFacts
public import MarkedFacets.ShortProofs.BasicNormalForm
public import MarkedFacets.ShortProofs.CapLattice
public import MarkedFacets.ShortProofs.ChangeOfFacets
public import MarkedFacets.ShortProofs.ConeMotions
public import MarkedFacets.ShortProofs.CornerChoices
public import MarkedFacets.ShortProofs.CornerCuts
public import MarkedFacets.ShortProofs.CrossFrame
public import MarkedFacets.ShortProofs.FrameCaps
public import MarkedFacets.ShortProofs.FrameNecessity
public import MarkedFacets.ShortProofs.GluedSum
public import MarkedFacets.ShortProofs.NullHomotopicSlabs
public import MarkedFacets.ShortProofs.PointNecessity
public import MarkedFacets.ShortProofs.PreparedBoundary
public import MarkedFacets.ShortProofs.RealModels
public import MarkedFacets.ShortProofs.RealizationSets
public import MarkedFacets.ShortProofs.SectionPolytope
public import MarkedFacets.ShortProofs.SlabMatrices
public import MarkedFacets.ShortProofs.SlabRules
public import MarkedFacets.ShortProofs.SlackRealization
public import MarkedFacets.ShortProofs.StablePattern
public import MarkedFacets.ShortProofs.SteepRims
public import MarkedFacets.ShortProofs.TriangularFaces
public import MarkedFacets.ShortProofs.Truncation
public import MarkedFacets.ShortProofs.UnionOneLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The statements of the second proofs are the statements of the paper

Each line says that a theorem of this folder has the type of the theorem of `MarkedFacets/Statements.lean` with the same content. Lean checks it by
unfolding definitions. The file has no theorem of its own.
-/

set_option maxHeartbeats 4000000

example : type_of% @MarkedFacets.corollary_sets := @MarkedFacetsShort.RealizationSets.corollary_sets
example : type_of% @MarkedFacets.slack2 := @MarkedFacetsShort.SlackRealization.slack2
example : type_of% @MarkedFacets.corner_many := @MarkedFacetsShort.CornerCuts.st_corner
example : type_of% @MarkedFacets.shape := @MarkedFacetsShort.SectionPolytope.shape
example : type_of% @MarkedFacets.frame_bracket := @MarkedFacetsShort.CrossFrame.frame_bracket_short
example : type_of% @MarkedFacets.frame_cross := @MarkedFacetsShort.CrossFrame.frame_cross_short
example : type_of% @MarkedFacets.frame_eigen := @MarkedFacetsShort.CrossFrame.st_frame_eigen
example : type_of% @MarkedFacets.union_one_lattice := @MarkedFacetsShort.UnionOneLattice.union_one_lattice
example : type_of% @MarkedFacets.gluing_two_carriers := @MarkedFacetsShort.GluedSum.gluing_two_carriers
example : type_of% @MarkedFacets.prep := @MarkedFacetsShort.PreparedBoundary.Pr.st_prep
example : type_of% @MarkedFacets.trunc := @MarkedFacetsShort.Truncation.Tr.trunc
example : type_of% @MarkedFacets.prep_trunc := @MarkedFacetsShort.Truncation.Tr.prep_trunc
example : type_of% @MarkedFacets.realModel := @MarkedFacetsShort.RealModels.Mo.realModel
example : type_of% @MarkedFacets.extRealK := @MarkedFacetsShort.RealModels.Mo.extRealK
example : type_of% @MarkedFacets.extRealC := @MarkedFacetsShort.RealModels.Mo.extRealC
example : type_of% @MarkedFacets.choices_continuous := @MarkedFacetsShort.CornerChoices.choices_continuous_short
example : type_of% @MarkedFacets.choices_semialgebraic := @MarkedFacetsShort.CornerChoices.choices_semialgebraic_short
example : type_of% @MarkedFacets.two_facets := @MarkedFacetsShort.FrameNecessity.two_facets_short
example : type_of% @MarkedFacets.disjoint_facets := @MarkedFacetsShort.PointNecessity.disjoint_facets_short
example : type_of% @MarkedFacets.rules_for_slabs := @MarkedFacetsShort.SlabRules.rules_for_slabs_short
example : type_of% @MarkedFacets.single_matrices := @MarkedFacetsShort.SlabMatrices.single_matrices_short
example : type_of% @MarkedFacets.null_homotopic_changes_cited := @MarkedFacetsShort.NullHomotopicSlabs.null_homotopic_changes_short
example : type_of% @MarkedFacets.change := @MarkedFacetsShort.ChangeOfFacets.change_short
example : type_of% @MarkedFacets.tri := @MarkedFacetsShort.TriangularFaces.tri_short
example : type_of% @MarkedFacets.tri_enough := @MarkedFacetsShort.TriangularFaces.tri_enough_short
example : type_of% @MarkedFacets.motions := @MarkedFacetsShort.ConeMotions.motions_short
example : type_of% @MarkedFacets.st_basic := @MarkedFacetsShort.BasicNormalForm.st_basic
example : type_of% @MarkedFacets.st_lattice := @MarkedFacetsShort.CapLattice.st_lattice_names
example : type_of% @MarkedFacets.st_lattice_same := @MarkedFacetsShort.CapLattice.st_lattice_same
example : type_of% @MarkedFacets.st_frameok := @MarkedFacetsShort.FrameCaps.st_frameok
example : type_of% @MarkedFacets.st_basefacts := @MarkedFacetsShort.BaseFacts.st_basefacts
example : type_of% @MarkedFacets.st_steep_abd := @MarkedFacetsShort.SteepRims.st_steep_abd
example : type_of% @MarkedFacets.st_steep_c := @MarkedFacetsShort.SteepRims.st_steep_c
example : type_of% @MarkedFacets.st_steep_e := @MarkedFacetsShort.SteepRims.st_steep_e
example : type_of% @MarkedFacets.st_pattern := @MarkedFacetsShort.StablePattern.st_pattern
