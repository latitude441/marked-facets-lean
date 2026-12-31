/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let S be a non-empty basic set, F a regular family of systems of two facets on S, and M its frame map for semialgebraic forms and some corners.
(1) `pair_entries`. The entries of M are continuous semialgebraic functions: the three vectors of each corner are such functions of y, they are linearly independent, and M is the only solution of the linear equations between them (the rule of Cramer).
(2) `null_semialgebraic`. Let f : S → GL₃(ℝ) have continuous semialgebraic entries, and let Z be a continuous homotopy from a constant to f. By Step 2.b there are a closed basic set S' and a homeomorphism θ : S' → S with regular coordinates.
Then Z(t, θ(x)) is a continuous homotopy from a constant to f ∘ θ on the closed set S'. By Step 8.d there is a semialgebraic one, Z'. The inverse of θ is continuous and semialgebraic, because its graph is that of θ. So Z'(t, θ⁻¹(y)) is a
semialgebraic homotopy from a constant to f on S.
(3) `every_continuous_homotopy`. If F is realized, Theorem F gives a semialgebraic homotopy, and this is a continuous one. If there is a continuous homotopy, (1) and (2) give a semialgebraic one, and Theorem F says that F is realized.

=== FIDELITY
Printed (Theorem F and the sentence after it): "Let S be a non-empty basic set and let F be a regular family of systems of two facets on S. Then F is realized if and only if its frame map S → GL_3(R) is homotopic to one constant by a semialgebraic
homotopy. If S is compact, it is enough that the frame map is homotopic to one constant." The sentence after it: for semialgebraic forms ℓ_j and any choice of the corners "the last sentence of the theorem then holds for each S", by Steps 2.b and 8.d.
Lean: `every_continuous_homotopy`: for each non-empty basic set S (compact or not, closed or not), each regular family F of systems of two facets, each choice of semialgebraic forms and of corners with the frame map M: F is realized if and only if M is
homotopic to one constant in GL₃(ℝ) by a continuous homotopy. `continuous_iff_semialgebraic`: for such M a continuous homotopy exists if and only if a semialgebraic one exists.
The last sentence is read as in the statement of Theorem F in Challenge.lean: "it is enough that the frame map is homotopic to one constant" means that the criterion holds with continuous homotopies in the place of semialgebraic ones.
"Semialgebraic" functions are continuous with a semialgebraic graph over the real algebraic numbers (`SemialgebraicFunctions`).
No cited theorem is a hypothesis. The proof of Step 8.d in the paper cites Bochnak, Coste and Roy, Real Algebraic Geometry (Springer 1998), Corollary 9.3.7 with Proposition 5.2.3; the part that is needed is proved in `Library/MarkedFacetSteps/BoundedDeformation.lean`.
Reader verdict, for the statements of `marked-facets-v2.1`, which had this cited theorem as a hypothesis (the Lean statements were read without the printed text, and then compared with it): `continuous_iff_semialgebraic` SAME and `every_continuous_homotopy` SAME. The statements here are the same without the hypothesis.
-/

open Module Matrix unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution PT4.Ari

open PT4.Jc (CD CDT IsModel basic_dn)

open PT4.Jm (close_step)

open PT4.Jf (M3 NullG CsF CsG csF_eq csG_eq)

section
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- The entries of a frame map of a pair, for semialgebraic forms, are continuous semialgebraic functions. -/
theorem pair_entries {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → Fin 5 → ℝ} (S : PL4J.SysFam E H L g) {M : Basic E H → M3}
    (hM : PL4J.IsFrame2 (CsF (Basic E H)) L g M) : ∀ i j, (fun y => M y i j) ∈ CD (Basic E H) := by
  obtain ⟨l, a, b, c, d, ⟨h1, h2, h3⟩, r⟩ := hM
  obtain ⟨B0, B0', C0⟩ := h3 0
  obtain ⟨B1, B1', C1⟩ := h3 1
  rw [csF_eq (basic_dn E H)] at h1
  have r' := fun y j => by have := r y j; rw [PL4J.frm1 (h2 y), PL4J.frm0 (h2 y)] at this; exact this
  obtain ⟨M', m1, -, e⟩ := PT4.Jl.frm_rel (F := CD (Basic E H)) (PT4.Jf.cd_cls _) (g := fun y => g y 0) (g' := fun y => g y 1) (fun v a => PT4.Jc.expl_cd (.reg (S.reg 0 v a))) (fun v a => PT4.Jc.expl_cd (.reg (S.reg 1 v a)))
    (fun y => (S.sys y).fac 0) (fun y => (S.sys y).fac 1) (h1 1) (h1 0) (fun y => PL4J.pos2 (h2 y)) C0 C1
  have : M = M' := by
    funext y; ext i j
    have z : ∑ i, (M y i j - M' y i j) • PT4.Jl.frm (l 1 y) (g y 0) (a 0) (b 0) (c 0) (d 0) i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← e, ← r', sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (PT4.Jl.frm_li ((S.sys y).fac 0) (PL4J.pos2 (h2 y)).a1 C0) _ z i)
  rw [this]; exact m1

/-- On every basic set, closed or not: a continuous semialgebraic map to `GL₃(ℝ)` that is homotopic to one constant is so by a semialgebraic homotopy. -/
theorem null_semialgebraic {f : Basic E H → M3} (hf : ∀ i j, (fun y => f y i j) ∈ CD (Basic E H)) (N : NullG {g : I × Basic E H → ℝ | Continuous g} f) : NullG (CsG (Basic E H)) f := by
  obtain ⟨E', H', θ, cl, mo⟩ := close_step E H
  obtain ⟨K, Z, z1, z2, z3, z4⟩ := N
  have f0 : ∀ y, (f y).det ≠ 0 := fun y => by rw [← z4]; exact z2 _
  obtain ⟨K', Z', w1, w2, w3, w4⟩ := PaperM.semialgebraic_homotopies cl (fun y => f (θ y)) (fun i j => PT4.Jc.cd_pull θ.continuous mo (hf i j)) (fun y => f0 _)
    ⟨K, fun x => Z (x.1, θ x.2), fun i j => (z1 i j).comp (continuous_fst.prodMk (θ.continuous.comp continuous_snd)), fun x => z2 _, fun y => z3 _, fun y => z4 _⟩
  rw [csG_eq (basic_dn E H)]
  exact ⟨K', fun x => Z' (x.1, θ.symm x.2), fun i j => PT4.Jf.cdt_pullD (φ := θ.symm) (PT4.Jf.symm_cd θ mo) (w1 i j), fun x => w2 _, fun y => w3 _, fun y => (w4 _).trans (congrArg f (θ.apply_symm_apply y))⟩

end

/-- **The sentence after Theorem F.** Let `S` be any non-empty basic set and let `F` be a regular family of systems of two facets on `S`. For each choice of semialgebraic forms and each choice of the corners every
continuous homotopy can be used: `F` is realized if and only if its frame map is homotopic to one constant in `GL₃(ℝ)` by a continuous homotopy. -/
theorem every_continuous_homotopy (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (M : S → Matrix (Fin 3) (Fin 3) ℝ) (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M) :
    IsRealized F ↔ MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M := by
  refine ((theorem_F ν S hS ne V L F hF).1 M hM).trans ⟨fun ⟨K, H, h1, h2⟩ => ⟨K, H, fun i j => (h1 i j).1, h2⟩, fun h => ?_⟩
  obtain ⟨E, H, hS⟩ := hS
  have hS' : S = Basic E H := hS
  subst hS'
  exact null_semialgebraic (pair_entries (family_of hF) (pairFrameMap_iff.1 hM)) h

/-- The two kinds of homotopy agree: for semialgebraic forms the frame map is homotopic to one constant by a continuous homotopy if and only if it is so by a semialgebraic one. -/
theorem continuous_iff_semialgebraic (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (V : Fin 2 → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (M : S → Matrix (Fin 3) (Fin 3) ℝ) (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M) :
    MatrixHomotopicToOneConstant (ContinuousFunctions (unitInterval × S)) M ↔ MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M :=
  (every_continuous_homotopy ν S hS ne V L F hF M hM).symm.trans ((theorem_F ν S hS ne V L F hF).1 M hM)

end MarkedFacets.Remarks

#print axioms MarkedFacets.Remarks.every_continuous_homotopy
