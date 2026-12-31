/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedMixCompact.Defs
public import Library.FacetsJointOnlyIf.FrameNull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

If f(t, y) = g(y) is in the class on [0,1] x S, put t = 0: then g is continuous and definable. The other inclusion holds because a function of y is also a function of (t, y).

=== STATEMENTS
* `bc_cdt`: a function of y alone is in the class on [0,1] x S if and only if it is in the class on S.
-/

/-! # Marked mix compact: only if

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf rk face_rk_lt rk_univ rk_fac fac_sep isFace_vf vf_empty vf_univ cover)

open PT4.Au (Fl Adj)

open PT4.Jc

open PT4.Jl PT4.Dm PT4.Fp PT4.Jf PT4.Mf PT4.Mx

open PT4.Ari (Basic)

open PT4.Jo (Ok colM vf_form Chn flw)

open PT4Fin (Eh hom)

/-- a function of y alone in CDT is in CD -/
theorem bc_cdt {k : Type} [Finite k] {S : Set (k → ℝ)} : bc (CDT S) = CD S := by
  refine Set.ext fun f => ⟨fun ⟨c, f', f1, f2⟩ => ?_, fun h => cdt_snd h⟩
  refine ⟨c.comp (continuous_const.prodMk continuous_id : Continuous fun y : S => ((0 : I), y)), _, f1.comp (f := Sum.elim (fun i z => z i) fun _ _ => ((0 : ℚ) : ℝ)) (by rintro (i | i); exacts [DF.crd _, DF.rat 0]), fun y => ?_⟩
  refine Eq.trans (congrArg f' (funext fun i => ?_)) (f2 (0, y))
  rcases i with i | i; exacts [rfl, by simp]

end PT4.Jk
