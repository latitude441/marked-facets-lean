/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.RealizedLists
public import Library.MarkedFacesEveryDim.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

"realized" in the words of the final statement, every dimension d = D + 1 >= 4.
- *Models.* Let th: S' -> S be a model and let the regular family live over S', with lists g'_z in the joint class of g_th(z). Then g is realized over the model S' of S. Transport Q by th^(-1); the class space of Q_y is S' and then S by th; compose T with the bijection of the joint classes. (`real_model`)
- *Explicit functions.* If the coordinates are only explicit functions on S' (sums, products, inverses, square roots of regular functions, algebraic constants), the theorem `modelEx` gives a model S'' of S' on which all of them are regular. Then use the first point for the composed model. (`real_expl`)
- *Facets.* A face of a (D+1)-polytope with the rank D + 1 is a facet. So with all dm_j = D "realized with marked faces" and "realized with marked facets" are the same. S is not empty. (`xd_md`)
- *What is left.* `FamA D`: under the condition (N) of Theorem A there is, over a model of S, an explicit family MFam with the lists of g. `FamB D`: the same for faces of any dimensions (`RealizedLists.lean`). From FamA and the half "only if" follows Theorem A; from FamB and the half "only if" follows Theorem B, for every D >= 3. (`theoremA_of`, `theoremB_of`) FamA, FamB and the halves "only if" are hypotheses there. They are proved in other files.

Notes on the statements. `FamA`, `FamB`, `OnlyIfA`, `OnlyIfB` are hypotheses here; they are not proved in this file. The definitions are those of `Library/MarkedFacesEveryDim/Definitions.lean`. `xd_md` needs S not empty; the theorems A and B have this hypothesis.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `real_model`: a regular family MFam over a model of S whose lists have the joint classes of g gives RealizedXD for g.
* `real_expl`: the same if the functions of the family are explicit only (sums, products, inverses, square roots of regular functions, algebraic constants).
* `xd_md`: marked faces of dimension D are marked facets.
* `FamA D`, `FamB D`: the ONLY input that is left for the halves "if": under the condition (N) there is, over a model of S, an explicit family MFam with the lists of g.
* `theoremA_of`, `theoremB_of`: the theorems from this input and the halves "only if".
* `facA_ne`: a list that is the vertex set of a polytope is not empty
-/

/-! # Marked faces every dim: realized end

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Jf

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Jc (IsModel Expl)

open PT4.Noc (FacA)

open PT4.Dw

open PT4Fin (Eh hom)

variable {D : ℕ} {J : Type} {V : J → Type}

/-- a list that is the vertex set of a polytope is not empty -/
theorem facA_ne {a : ℕ} {V : Type} {L : Set (Set V)} {g : V → EV (D + 2)} (h : FacA a L g) : Nonempty V := by
  by_contra k
  rw [not_nonempty_iff] at k
  have := h.rk
  rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this
  omega

/-- **FROM A REGULAR FAMILY OF CONES OVER A MODEL TO "REALIZED"** -/
theorem real_model [Fintype J] [∀ j, Fintype (V j)] (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) {s s' : Type} [Fintype s'] {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)} (ne : (Basic E H).Nonempty) {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ)
    {dm : J → ℕ} {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV (D + 2)} {g' : Basic E' H' → ∀ j, V j → EV (D + 2)} (hL : ∀ y j, FacA (dm j) (L j) (g' y j)) (hg : ∀ y, SameJD (g' y) (g (θ y)))
    {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E' H' → W → EV (D + 2)} {l : Basic E' H' → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : ∀ j, V j → W} (X : MFam (RegC E' H') g' x l Z e) : RealizedXD E H L dm g := by
  let y1 : Basic E' H' := θ.symm ⟨_, ne.some_mem⟩
  have : ∀ j, Nonempty (V j) := fun j => facA_ne (hL y1 j)
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Σ j, V j) := ⟨⟨Classical.arbitrary J, Classical.arbitrary _⟩⟩
  obtain ⟨U, fU, Q, k, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := X.real hD ⟨_, y1.2⟩ hL (X.prop_two (by omega) y1 fun j => Fintype.exists_ne_of_one_lt_card (by omega) j)
  refine ⟨U, fU, fun y => Q (θ.symm y), k, s', inferInstance, E', H', θ, hθ, fun u a => ?_, fun y => r2 _, fun y y' => r3 _ _, fun y => ⟨r4, r5, r6 _, r7 _⟩, fun y => r8 _, fun y0 => ?_⟩
  · simpa using r1 u a
  · obtain ⟨Θ, t1, t2, t3⟩ := r9 (θ.symm y0)
    refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => ?_⟩
    · rw [← t2]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]
    · obtain ⟨T, c, hc⟩ := t3 w
      obtain ⟨T', c', hc'⟩ := hg (Θ (PT4.G.cl w))
      refine ⟨T.trans T', fun j v => c j v * c' j v, fun j v => ⟨mul_pos (hc j v).1 (hc' j v).1, ?_⟩⟩
      show T' (T _) = _ • g (θ (Θ _)) j v
      rw [(hc j v).2, map_smul, (hc' j v).2, smul_smul]

/-- **THE SAME WITH EXPLICIT FUNCTIONS** -/
theorem real_expl [Fintype J] [∀ j, Fintype (V j)] (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) {s s' : Type} [Fintype s'] {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)} (ne : (Basic E H).Nonempty) {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ)
    {dm : J → ℕ} {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV (D + 2)} {g' : Basic E' H' → ∀ j, V j → EV (D + 2)} (hL : ∀ y j, FacA (dm j) (L j) (g' y j)) (hg : ∀ y, SameJD (g' y) (g (θ y)))
    {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E' H' → W → EV (D + 2)} {l : Basic E' H' → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : ∀ j, V j → W} (X : MFam {f | Expl E' H' f} g' x l Z e) : RealizedXD E H L dm g := by
  classical
  let ix := (W × Fin (D + 2)) ⊕ (Φ × Fin (D + 2))
  let τ := Fintype.equivFin ix
  let φ : ix → Basic E' H' → ℝ := Sum.elim (fun q y => x y q.1 q.2) fun q y => l y q.1 q.2
  obtain ⟨s2, _, E2, H2, θ2, -, h2, hr⟩ := PT4.Jm.modelEx s' E' H' (Fintype.card ix) (fun n => φ (τ.symm n)) fun n => by
    rcases τ.symm n with q | q
    exacts [X.fam.xr q.1 q.2, X.fam.lr q.1 q.2]
  have xr : ∀ w a, Reg E2 H2 fun y => x (θ2 y) w a := fun w a => by simpa [φ] using hr (τ (.inl (w, a)))
  have lr : ∀ f a, Reg E2 H2 fun y => l (θ2 y) f a := fun f a => by simpa [φ] using hr (τ (.inr (f, a)))
  exact real_model hD J2 ne (PT4.Jm.isM_trans hθ h2) (g' := fun y => g' (θ2 y)) (fun y => hL _) (fun y => hg _) (x := fun y => x (θ2 y)) (l := fun y => l (θ2 y)) (Z := Z) (e := e)
    ⟨⟨fun y => X.fam.pol _, fun y => X.fam.tab _, xr, lr⟩, fun y => X.ex _, X.inj, X.fac, X.one⟩

/-- marked faces of the dimension D of (D+1)-polytopes are marked facets -/
theorem xd_md {s : Type} {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV (D + 2)} : RealizedXD E H L (fun _ => D) g ↔ RealizedMD E H L g := by
  have key : ∀ {U : Type} [Fintype U] {P : U → Fin (D + 1) → ℝ} (_ : PU6.IsPolytope P) (e : ∀ j, V j → U) (j : J), PT4Fin.IsFacet P (Set.range (e j)) ↔ PU6.IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => hom P (e j v))) = D + 1 := fun {U _ P} hP e j => by
    rw [PT4Fin.isFacet_iff P hP, ← Set.range_comp]; rfl
  constructor
  · rintro ⟨U, fU, Q, e, s', _, E', H', θ, h1, h2, h3, h4, h5, h6, h7⟩
    have m := h5 ⟨_, ne.some_mem⟩
    exact ⟨U, fU, Q, e, s', inferInstance, E', H', θ, h1, h2, h3, h4, m.inj, m.dis, fun y j => (key (h3 y) e j).2 ⟨(h5 y).fac j, (h5 y).rk j⟩, h6, h7⟩
  · rintro ⟨U, fU, Q, e, s', _, E', H', θ, h1, h2, h3, h4, i1, i2, h5, h6, h7⟩
    exact ⟨U, fU, Q, e, s', inferInstance, E', H', θ, h1, h2, h3, h4, fun y => ⟨i1, i2, fun j => ((key (h3 y) e j).1 (h5 y j)).1, fun j => ((key (h3 y) e j).1 (h5 y j)).2⟩, h6, h7⟩

/-- the input for the half "if" of Theorem A; it is proved in `Main.lean` -/
def FamA (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, FacA D (L j) (g y j)) → NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g →
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E' H' → W → EV (D + 2)) (l : Basic E' H' → Φ → EV (D + 2)) (Z : Φ → W → Prop) (e : ∀ j, V j → W),
    IsModel E H E' H' θ ∧ MFam {f | Expl E' H' f} (fun y => g (θ y)) x l Z e

theorem sameJD_refl (g : ∀ j, V j → EV (D + 2)) : SameJD g g := ⟨LinearEquiv.refl _ _, fun _ _ => 1, fun j v => ⟨one_pos, by rw [one_smul]; rfl⟩⟩

/-- Theorem A from the families and the half "only if" -/
theorem theoremA_of (hD : 3 ≤ D) (h : FamA D) (o : OnlyIfA D) : TheoremA D := fun s _ E H ne J _ j0 V _ L g J2 gr =>
  ⟨o s E H ne J j0 V L g J2 gr, fun ⟨hL, hN⟩ => by
    obtain ⟨s', _, E', H', θ, W, Φ, _, _, x, l, Z, e, hθ, X⟩ := h s E H ne J j0 V L g J2 gr hL hN
    exact (xd_md ne).1 (real_expl hD J2 ne hθ (fun y => hL _) (fun y => sameJD_refl _) X)⟩

end PT4.Dg
