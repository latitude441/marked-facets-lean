/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.UnmarkedConnected
public import Library.TwoFacesMeeting.Tops
public import Library.FacesAnyDim.FamilySum
public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.FacesAnyDim.Block
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.FacesAnyDim.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`MFam F g x l Z e`: x y is a family, in a class F of functions, of (n-1)-polytopes (cones in R^n) with one table Z and facet forms in F; for each j the vertices e_j(v) are the vectors g_y,j(v) and are the vertices of a face; no facet has vertices of two of these faces.

From a regular family of cones with the marked lists to the hypotheses of the truncation theorem `fam_top`.
Section 3.
Let S be a set, F a class of functions on S. `MFam F g x l Z e`: a family over S of polytopes P_y with ONE table Z and with all coordinates of x_w(y), l_f(y) in F. For each j the vertices e_j(v), v in V_j, are pairwise different, are the vectors g_y,j(v), and are the vertex set of a face M_j. (one) holds.
- *Disjoint.* Each vertex is on a facet (n >= 2). So (one) gives M_i n M_j empty for i /= j. (`dis`)
- *(mp)* For a non-empty set Psi of facets, the marked vertices on all of Psi are the vertices of a face. Take f in Psi and the M_j with vertices on f. The marked vertices on Psi are the vertices on all facets of Psi and of T_j. (`mp_any`)
- *(nb)* Let v be in M_j, M_j not all of P. By (F2) with T empty, z = q_j, there is an edge vw with w not in M_j. By (1a) w is unmarked. (`nb_any`)
- *(un)* follows from (nb). *(cl)* M_j is the common vertex set of the facets of T_j. *(con)* is Theorem 1.
- If there are two or more lists and no list is empty, no M_j is all of P. So for n >= 4 and F = the regular functions the family has all hypotheses of the truncation theorem `fam_top`. (`famT`, `nb`)

Notes on the statements. The marked faces may have any dimension. The independence of the unmarked rays of a facet is not used. `MFam` is a hypothesis on a family; this file does not build one. `sub` goes to smaller marked faces.

=== STATEMENTS
* famT, nb : From a regular family of cones with the marked lists to the hypotheses of the truncation theorem `fam_top`. `MFam F g x l Z e`: x y is a family, in a class F of functions, of (n-1)-polytopes (cones in R^n) with one table Z and facet forms in F; for each j the vertices e_j(v) are the vectors g_y,j(v) and are the vertices of a face; no facet has vertices of two of these faces.
* nb_any : Each vertex of a marked face is on an edge with an unmarked vertex
* mp_any : For each face the marked vertices on it are a face
* dis : Two marked faces have no common vertex
* frm : The forms of the marked faces
* of_facets : MARKED FACETS: the property (*) of the proof 2.6 in its first half (`one`: a facet has marked rays of at most one marked facet) is enough
-/

/-! # Marked faces every dim: truncation input

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Jq PT4.Dma.C1

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Fac (On Ed US sepV sumT Mp Cl Nb mkd FamT)

open PT4.Noc (Mk1 uq)

section

variable {n : ℕ} {W Φ K : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} {mk : K → W → Prop} {q : K → EV n}

/-- each vertex of a marked face is on an edge with an unmarked vertex -/
theorem nb_any (hn : 4 ≤ n) (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j)
    {j : K} {v w : W} (hv : mk j v) (hw : ¬ mk j w) : Nb Z (Mk1 mk) v := by
  obtain ⟨u, -, a, b⟩ := ed_in P tb q0 (T := ∅) hv (fun f h => h.elim) (fun f h => h.elim) hw
  exact ⟨u, uq hn P tb bl a hv b, a⟩

/-- for each face the marked vertices on it are a face -/
theorem mp_any (hT : ∀ j, ∃ T : Set Φ, ∀ w, On Z T w ↔ mk j w) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j) : Mp Z (Mk1 mk) := fun Ψ ⟨f, hf⟩ => by
  obtain ⟨j, hj⟩ := bl f
  obtain ⟨T, hT⟩ := hT j
  refine ⟨Ψ ∪ T, fun v => ⟨fun h => ⟨⟨j, (hT v).1 fun g hg => h g (.inr hg)⟩, fun g hg => h g (.inl hg)⟩, ?_⟩⟩
  rintro ⟨⟨k, hk⟩, h⟩ g (hg | hg)
  · exact h g hg
  · obtain rfl := hj k v (h f hf) hk; exact (hT v).2 hk g hg

end

variable {J : Type} {V : J → Type}

/-- **THE FAMILY OF CONES** with the marked lists g_j, in the class F of functions: one table; each list is the vertex set of a face; no facet has vertices of two of these faces -/
structure MFam {S : Type} (F : Set (S → ℝ)) {n : ℕ} (g : S → ∀ j, V j → EV n) {W Φ : Type} [Fintype W] [Fintype Φ] (x : S → W → EV n) (l : S → Φ → EV n) (Z : Φ → W → Prop) (e : ∀ j, V j → W) : Prop where
  fam : Fam F x l Z
  ex : ∀ y j v, x y (e j v) = g y j v
  inj : ∀ j, Function.Injective (e j)
  fac : ∀ j, ∃ T : Set Φ, ∀ w, On Z T w ↔ ∃ v, w = e j v
  one : ∀ f i j v v', Z f (e i v) → Z f (e j v') → i = j

/-- the regular functions on S -/
abbrev RegC {s : Type} (E H : Finset (MvPolynomial s ℚ)) : Set (Basic E H → ℝ) := {f | Reg E H f}

namespace MFam

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {g : S → ∀ j, V j → EV n} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop} {e : ∀ j, V j → W}

/-- the marked face j -/
abbrev mj (e : ∀ j, V j → W) (j : J) (w : W) : Prop := ∃ v, w = e j v

/-- the names of all marked vertices -/
abbrev all (e : ∀ j, V j → W) (m : Σ j, V j) : W := e m.1 m.2

theorem mkd_all : mkd (all e) = Mk1 (mj e) := funext fun _ => propext ⟨fun ⟨m, h⟩ => ⟨m.1, m.2, h.symm⟩, fun ⟨j, v, h⟩ => ⟨⟨j, v⟩, h.symm⟩⟩

theorem bl [Nonempty J] (X : MFam F g x l Z e) (f : Φ) : ∃ j, ∀ k w, Z f w → mj e k w → k = j := by
  by_cases h : ∃ j v, Z f (e j v)
  · obtain ⟨j, v, h⟩ := h
    exact ⟨j, fun k w hw ⟨v', h'⟩ => X.one f k j v' v (h' ▸ hw) h⟩
  · exact ⟨Classical.arbitrary J, fun k w hw ⟨v', h'⟩ => (h ⟨k, v', h' ▸ hw⟩).elim⟩

/-- two marked faces have no common vertex -/
theorem dis (hn : 2 ≤ n) (X : MFam F g x l Z e) (y0 : S) {i j : J} (h : i ≠ j) (v v') : e i v ≠ e j v' := fun k => by
  obtain ⟨f, hf⟩ : ∃ f, Z f (e i v) := by
    by_contra q; push Not at q
    have a : (⊤ : Submodule ℝ (EV n)) ≤ Submodule.span ℝ {x y0 (e i v)} := fun z _ => by
      obtain ⟨c, hc⟩ := (X.fam.pol y0).kv _ z fun f hf => (q f ((X.fam.tab _ _ _).1 hf)).elim
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    have b := (Submodule.finrank_mono a).trans (finrank_span_le_card ({x y0 (e i v)} : Set (EV n)))
    rw [Set.toFinset_singleton, Finset.card_singleton, finrank_top, Module.finrank_fin_fun] at b
    omega
  exact h (X.one f i j v v' hf (k ▸ hf))

theorem inj_all (hn : 2 ≤ n) (X : MFam F g x l Z e) (y0 : S) : Function.Injective (all e) := by
  rintro ⟨i, v⟩ ⟨j, v'⟩ h
  by_cases k : i = j
  · subst k; exact congrArg _ (X.inj i h)
  · exact (dis hn X y0 k v v' h).elim

/-- the forms of the marked faces -/
theorem frm (X : MFam F g x l Z e) (y : S) : ∃ q : J → EV n, ∀ j w, 0 ≤ q j ⬝ᵥ x y w ∧ (q j ⬝ᵥ x y w = 0 ↔ mj e j w) := by
  choose T hT using X.fac
  choose q hq using fun j => sumT (X.fam.pol y) (X.fam.tab y) (T j)
  exact ⟨q, fun j w => ⟨(hq j w).1, (hq j w).2.trans (hT j w)⟩⟩

/-- a marked vertex is on an edge with an unmarked one -/
theorem nb [Nonempty J] (X : MFam F g x l Z e) (y0 : S) (hn : 4 ≤ n) (pr : ∀ j, ∃ w, ¬ mj e j w) (m : Σ j, V j) : Nb Z (mkd (all e)) (all e m) := by
  obtain ⟨q, hq⟩ := X.frm y0
  obtain ⟨w, hw⟩ := pr m.1
  rw [mkd_all]; exact nb_any hn (X.fam.pol y0) (X.fam.tab y0) hq X.bl ⟨m.2, rfl⟩ hw

/-- **THE HYPOTHESES OF THE TRUNCATION THEOREM**, a regular family of polytopes of dimension n - 1 >= 3 -/
theorem famT {s : Type} {E H : Finset (MvPolynomial s ℚ)} {g : Basic E H → ∀ j, V j → EV n} {x : Basic E H → W → EV n} {l : Basic E H → Φ → EV n} [Nonempty (Σ j, V j)] (X : MFam (RegC E H) g x l Z e) (y0 : Basic E H) (hn : 4 ≤ n) (pr : ∀ j, ∃ w, ¬ mj e j w) :
    FamT E H (fun y (m : Σ j, V j) => g y m.1 m.2) (Set.range fun j => Set.range (Sigma.mk j : V j → Σ j, V j)) x l Z (all e) := by
  have : Nonempty J := ⟨(Classical.arbitrary (Σ j, V j)).1⟩
  obtain ⟨q, hq⟩ := X.frm y0
  refine ⟨X.fam.pol, X.fam.tab, X.fam.xr, X.fam.lr, inj_all (by omega) X y0, fun y m => X.ex y m.1 m.2, ?_, ?_, ?_, ?_⟩
  · rw [mkd_all]; exact mp_any X.fac X.bl
  · rw [mkd_all]; exact fun u u' hu hu' => con_any hn (X.fam.pol y0) (X.fam.tab y0) hq X.bl hu hu'
  · obtain ⟨u, hu, -⟩ := X.nb y0 hn pr (Classical.arbitrary _); exact ⟨u, hu⟩
  · rintro _ ⟨j, rfl⟩ w hw
    obtain ⟨T, hT⟩ := X.fac j
    obtain ⟨v, hv⟩ := (hT w).1 fun f hf => hw f (by rintro _ ⟨v, rfl⟩; exact (hT _).2 ⟨v, rfl⟩ f hf)
    exact ⟨⟨j, v⟩, ⟨v, rfl⟩, hv⟩

/-- MARKED FACETS: the property (*) of the proof 2.6 in its first half (`one`: a facet has marked rays of at most one marked facet) is enough -/
theorem of_facets (h : Fam F x l Z) (ex : ∀ y j v, x y (e j v) = g y j v) (inj : ∀ j, Function.Injective (e j)) (f : J → Φ) (hf : ∀ j w, Z (f j) w ↔ ∃ v, w = e j v) (one : ∀ f i j v v', Z f (e i v) → Z f (e j v') → i = j) : MFam F g x l Z e :=
  ⟨h, ex, inj, fun j => ⟨{f j}, fun w => ⟨fun k => (hf j w).1 (k _ rfl), fun k g hg => by rw [Set.mem_singleton_iff.1 hg]; exact (hf j w).2 k⟩⟩, one⟩

end MFam

end PT4.Dg
