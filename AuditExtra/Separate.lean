/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.SolutionK

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
This file has no theorem. It names, for `check.sh`, the module that cannot be imported together with the others: `MarkedFacets/VertexCounts.lean` and `MarkedFacets/Solution.lean` import two library files that declare one name.
-/
