/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a few facts that other files of `Library/` use.

The file has definitions only, so there is nothing to prove.

=== STATEMENTS
* `nr l g v`: the vector g(v), scaled to the value 1 of the form l.
* `NullG G M`: the matrix function M is joined to ONE constant matrix by a homotopy in GL_D(R) with entries in the class G.
-/

/-! # Two facets joint any dim: null homotopic

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

namespace PT4.Dma.C1

open PT4.Ari PT4.Fp PT4.Dm

open PT4Fin (Eh hom)

variable {D : ℕ}

/-- the vertex v on the plane l = 1 -/
noncomputable def nr {m : ℕ} {V : Type} (l : EV m) (g : V → EV m) (v : V) : EV m := (l ⬝ᵥ g v)⁻¹ • g v

/-- M is joined to ONE constant matrix by a homotopy in GL_D(R) with entries in the class G -/
def NullG {S : Type} (G : Set (I × S → ℝ)) (M : S → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ (K : Matrix (Fin D) (Fin D) ℝ) (H : I × S → Matrix (Fin D) (Fin D) ℝ), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y

end PT4.Dma.C1
