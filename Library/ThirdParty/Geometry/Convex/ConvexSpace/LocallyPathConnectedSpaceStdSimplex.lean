/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Library.ThirdParty.Analysis.Convex.StdSimplex

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/LocallyPathConnectedSpaceStdSimplex.lean). An extract: this file holds only the declarations that the theorems of the paper folder use. -/

public section

namespace Convexity.StdSimplex

/-- The standard simplex on a finite type is locally path connected, being homeomorphic to a
convex subset of `M → ℝ`. -/
instance locallyPathConnectedSpace (M : Type*) [Finite M] :
    LocallyPathConnectedSpace (StdSimplex ℝ M) := by
  have := Fintype.ofFinite M
  have := (convex_range_toFun_comp_weights ℝ M).locallyPathConnectedSpace
  exact (isEmbedding_toFun_comp_weights ℝ M).toHomeomorph.symm.locallyPathConnectedSpace

end Convexity.StdSimplex
