/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge
public import MarkedFacets.VertexCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem K of `AuditExtra/Challenge.lean`, derived from `MarkedFacets.VertexCounts.every_large_number`

It has a file of its own, because `MarkedFacets/VertexCounts.lean` cannot be imported together with `MarkedFacets/Solution.lean`.
-/

namespace AuditExtra.SolutionK

open AuditExtra.Challenge

theorem theorem_K : Theorem_K := fun _ _ hj hd _ _ _ hG _ _ _ hS ne F hF => MarkedFacets.VertexCounts.every_large_number hj hd hG F hS ne hF

end AuditExtra.SolutionK
