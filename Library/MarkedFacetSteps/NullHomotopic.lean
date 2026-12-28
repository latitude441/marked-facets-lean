/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MarkedFacetSteps.SlabMatrices
import Library.MarkedFacetSteps.SaHomotopy

/-!
# Hand proof and fidelity statement

=== HAND PROOF
homotopies_of_BCR. Number the coordinates of `S` and of the 3 x 3 matrices. Then this is st:sahom (`PL.M5.sa_homotopy`; here its main lemma `PL.M5.core`) for the open set of the lists of 9 numbers with a determinant that is not 0. The homotopy there goes from the map to the constant; turn the time around.

null_homotopic_changes_cited. By st:sahom the homotopy may be taken semialgebraic (`homotopies_of_BCR`). Then the proof of `null_homotopic_changes`: Gram and Schmidt give A = R U; for such factors use st:mat.

=== STATEMENTS
* homotopies_of_BCR : st:sahom for `GL₃(ℝ)` and `S = Basic E H`, from the cited theorem `PL.M5.BCR937` (Bochnak, Coste, Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3). Note: A bridge between two forms of one statement; the only hypothesis is the cited theorem.
-/

/-! # Marked facet steps: null homotopic

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PaperM

open PT4.Jc (Expl CD CDT DF Dn)

open PT4.Jl

open PT4.Ari (Basic)

open PT4.Jf (M3 NullG csF_eq csG_eq)

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- st:sahom for `GL₃(ℝ)` and `S = Basic E H`, from the cited theorem `PL.M5.BCR937` (Bochnak, Coste, Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3).
HAND PROOF. Number the coordinates of `S` and of the 3 x 3 matrices. Then this is st:sahom (`PL.M5.sa_homotopy`; here its main lemma `PL.M5.core`) for the open set of the lists of 9 numbers with a determinant that is not 0. The homotopy there goes from the map to the constant; turn the time around.
FIDELITY. A bridge between two forms of one statement; the only hypothesis is the cited theorem. -/
theorem homotopies_of_BCR (B : PL.M5.BCR937) (cl : IsClosed (Basic E H)) : SemialgebraicHomotopies E H := by
  intro f hf f0 ⟨K, N, n1, n2, n3, n4⟩
  let e := Fintype.equivFin s
  let S' : Set (Fin (Fintype.card s) → ℝ) := {v | (fun i => v (e i)) ∈ Basic E H}
  have cre : Continuous fun (v : Fin (Fintype.card s) → ℝ) i => v (e i) := continuous_pi fun i => continuous_apply _
  have cS' : IsClosed S' := cl.preimage cre
  have dS' : Dn fun y => y ∈ S' := (PT4.Jc.basic_dn E H).sub e
  have aS' : PT4.Jc.SAlg S' := PT4.Jc.dn_to dS'
  let φ : S' → Basic E H := fun v => ⟨fun i => v.1 (e i), v.2⟩
  have cφ : Continuous φ := (cre.comp continuous_subtype_val).subtype_mk _
  let ψ : Basic E H → S' := fun y => ⟨fun a => y.1 (e.symm a), by
    show (fun i => y.1 (e.symm (e i))) ∈ Basic E H
    simp only [Equiv.symm_apply_apply]; exact y.2⟩
  have cψ : Continuous ψ := Continuous.subtype_mk (f := fun (y : Basic E H) a => y.1 (e.symm a)) (continuous_pi fun a => (continuous_apply (e.symm a)).comp continuous_subtype_val) _
  have φψ : ∀ y, φ (ψ y) = y := fun y => Subtype.ext (funext fun i => congrArg y.1 (e.symm_apply_apply i))
  let q : Fin (3 * 3) ≃ Fin 3 × Fin 3 := finProdFinEquiv.symm
  let mt : (Fin (3 * 3) → ℝ) → M3 := fun v i j => v (q.symm (i, j))
  let vc : M3 → Fin (3 * 3) → ℝ := fun m k => m (q k).1 (q k).2
  have mv : ∀ m, mt (vc m) = m := fun m => by funext i j; show m (q (q.symm (i, j))).1 (q (q.symm (i, j))).2 = _; rw [q.apply_symm_apply]
  have cmt : Continuous mt := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  let W : Set (Fin (3 * 3) → ℝ) := {v | (mt v).det ≠ 0}
  have oW : IsOpen W := isOpen_ne.preimage cmt.matrix_det
  obtain ⟨S0, R, -, D⟩ := B _ S' cS' aS'
  obtain ⟨c, G, g1, g2, g3, g4⟩ := PL.M5.core (W := W) aS' D oW (f := fun v => vc (f (φ v))) (fun k => by
      rw [csF_eq dS']
      obtain ⟨a, f', b, c⟩ := hf (q k).1 (q k).2
      exact ⟨a.comp cφ, fun v => f' fun i => v (e i), b.sub' e, fun y => c (φ y)⟩)
    (fun y => by show (mt (vc _)).det ≠ 0; rw [mv]; exact f0 _) (H := fun z => vc (N (σ z.1, φ z.2)))
    (continuous_pi fun k => (n1 _ _).comp ((continuous_symm.comp continuous_fst).prodMk (cφ.comp continuous_snd)))
    (fun z => by show (mt (vc _)).det ≠ 0; rw [mv]; exact n2 _) (fun y => by show vc (N (σ 0, φ y)) = _; rw [symm_zero, n4]) (c := vc K) fun y => by show vc (N (σ 1, φ y)) = _; rw [symm_one, n3]
  refine ⟨mt c, fun z => mt (G (σ z.1, ψ z.2)), fun i j => ?_, fun z => g2 _, fun y => ?_, fun y => ?_⟩
  · have := g1 (q.symm (i, j))
    rw [csG_eq dS'] at this
    obtain ⟨a, g', b, d⟩ := this
    refine ⟨a.comp ((continuous_symm.comp continuous_fst).prodMk (cψ.comp continuous_snd)), fun w => g' (Sum.elim (fun a => w (.inl (e.symm a))) fun _ => ((1 : ℚ) : ℝ) - w (.inr ())), ?_, fun x => ?_⟩
    · have := b.comp (k := s ⊕ Unit) (f := Sum.elim (fun a w => w (.inl (e.symm a))) fun _ w => ((1 : ℚ) : ℝ) - w (.inr ())) (by
        rintro (a | a)
        · exact DF.crd _
        · exact (DF.rat 1).sub (DF.crd _))
      convert this using 3 with w
      funext i; rcases i with i | i <;> rfl
    · have h := d (σ x.1, ψ x.2)
      show g' _ = G (σ x.1, ψ x.2) (q.symm (i, j))
      refine Eq.trans (congrArg g' ?_) h
      funext i; rcases i with i | i
      · rfl
      · show ((1 : ℚ) : ℝ) - x.1.1 = 1 - x.1.1; rw [Rat.cast_one]
  · show mt (G (σ 0, ψ y)) = _; rw [symm_zero, g4]
  · show mt (G (σ 1, ψ y)) = _; rw [symm_one, g3]; show mt (vc (f (φ (ψ y)))) = _; rw [φψ, mv]

/-- SOURCE. S is closed in the whole section. In plain words: let A : S -> GL_3(R) be explicit and homotopic to one constant. Then there is a model theta : S' -> S such that (A o theta) B ~ B on S'.
HAND PROOF. By st:sahom the homotopy may be taken semialgebraic (`homotopies_of_BCR`). Then the proof of `null_homotopic_changes`: Gram and Schmidt give A = R U; for such factors use st:mat.
FIDELITY. S = `Basic E H` is a closed non-empty basic set, `Expl` are the explicit functions, B is the cube [-1, 1]^3 (`cube`, as in st:mat), `Rel` is the relation ~. `NullG` with the continuous functions is a continuous homotopy in GL_3(R) between A and one constant matrix. The model is a closed basic set with a homeomorphism to S with regular coordinates. (1) has ONE HYPOTHESIS from the literature, `PL.M5.BCR937`: Bochnak, Coste, Roy, Real Algebraic Geometry, Springer 1998, Corollary 9.3.7 with Proposition 5.2.3, the citation of the paper in st:sahom, in a weaker form. (2) has no hypothesis: S compact. -/
theorem null_homotopic_changes_cited (cl : IsClosed (Basic E H)) (ne : (Basic E H).Nonempty) (A : Basic E H → M3) (hA : ∀ i j, Expl E H fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (N : NullG {g : I × Basic E H → ℝ | Continuous g} A) :
    (PL.M5.BCR937 → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) ∧
    (IsCompact (Basic E H) → ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ Rel {f | Expl E' H' f} (fun y v => A (θ y) *ᵥ cube v) fun _ => cube) :=
  ⟨fun B => (null_homotopic_changes cl ne A hA A0).1 (homotopies_of_BCR B cl) N, fun hc => (null_homotopic_changes cl ne A hA A0).2.1 hc N⟩

end PaperM
