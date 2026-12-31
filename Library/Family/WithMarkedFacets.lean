/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Family.WithMarkedFacetsPairCuts
public import Library.MarkedFacesJoint.OnePolytope
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

`facetsEveryDim (D) (hD : 3 <= D) : FacetsEveryDim D`, d = D + 1. Let S be a non-empty basic set, w_y, y in S, d-polytopes in R^d with one finite set A of names, one face list and coordinates regular in y, and Mk a set of facets, pairwise without a common vertex. Then for each N there are a finite set V with more than N elements, d-polytopes Q_y, y in S, with the names V, one face list and regular coordinates, and an injective map e of the marked names to V with: (a) a face of w_y in a marked facet goes to a face of each Q_y'; (b) for each y0 there is a homeomorphism Theta from the class space of Q_y0 onto S, regular in both directions, with Theta(class of w') = y exactly if w' and Q_y are in one class; (c) for EVERY realization w' of Q_y0, with y = Theta(class of w'), ONE linear bijection T and numbers c_a > 0 have T(1, w'(e(a))) = c_a (1, w_y(a)) for all marked a together. `preparation (D) (hD : 3 <= D) : Preparation D` is the use of Lemma 2.1 in the words of cones: from w_y a regular family of polytopes with the same and finitely many more vertices, in which the marked facets are facets, their faces are faces, no facet has vertices of two marked facets, and the unmarked vertices are connected by edges.

Regular families of disjoint marked facets are realized, in every dimension d >= 4.
The facet forms of w_y are regular in y. A marked facet F is the zero set of one of them: F is a face and is not all, so there is a facet form that is 0 on F and not everywhere; its zero set is a face that contains F, so it is F. The truncation theorem `PT4.Fac.fam_top` cuts the unmarked part to a family with simple vertices outside the marked facets, and keeps the marked vectors and the closed sets. The glue theorem `PT4.Dd.glueAll` gives Q_y, e, Theta, more than N vertices, and for each realization w' in the class of Q_y one linear bijection that takes (1, w'(e(a))) to positive multiples of the marked vectors. These are the vectors (1, w_y(a)). If no facet is marked, mark one and forget it at the end.

Notes on the statements. S need not be closed, bounded or connected. Mk may be empty or have one member. The claims are for ALL realizations of Q_y0, not only for those near one. "Regular" is one quotient of polynomials over Q with a denominator without zeros on the set; for Theta the set is the set of all realizations. (a) says only the direction from w to Q. Hypothesis: Mk are facets of w_y; marked faces of smaller dimension are not in this statement. In `Preparation` the vertices are vectors in R^(d+1) up to positive factors, no new vertex is normed. The condition (i) of Lemma 2.1 (a proper face meets the marked part in one marked face or not at all) follows from "no facet has vertices of two marked facets"; it is not written out. No cited theorem, no hypothesis besides 3 <= D.

=== STATEMENTS
* facetsEveryDim : - POLYTOPE. A d-polytope is given by the finite list of its vertices in R^d (convex position, affine span R^d, each vertex listed once); the vertices have names. A FACE is the set of the names of the vertices where an affine function that is >= 0 on all vertices is 0. So the empty set and the set of all names are faces also. A FACET is a face that is not the set of all names and is in no other face but itself and the set of all names. - REALIZATION of the polytope v: ANY d-polytope in R^d with the same names and the same faces, not only one near v. - CLASS. Two realizations are in one class if a linear bijection of R x R^d carries each vector (1, vertex) to a positive multiple of the vector (1, vertex) with the same name. Cl(v) is the set of the classes with the quotient topology. - BASIC SET. The set S of the real solutions of finitely many polynomial equations f = 0 (f in E) and strict inequalities f > 0 (f in H) with rational coefficients, in finitely many coordinates. It need not be bounded, closed or connected. - REGULAR. A real function on a set with given coordinates is regular if it is ONE quotient of two polynomials with rational coefficients in these coordinates and the denominator has no zero on the set. - REGULAR IN BOTH DIRECTIONS (`Bi`), for a bijection Th from Cl(v) to S: the coordinates of Th(class of w) are regular in the coordinates of the realization w, on ALL realizations w of v; and there is a choice of a realization in the class Th^-1(y), for each y in S, with coordinates regular in y. Proposition A (d >= 4) THE DATUM. - (H1) S is a non-empty basic set. - (H2) w_y, y in S, are d-polytopes with one finite set A of names, with coordinates regular in y. - (H3) All w_y have the same faces. - (H4) M is a set of sets of names; for each y each member of M is a facet of w_y; two different members of M have no common name. - (H5) N is a natural number. A name is MARKED if it is in a member of M. CLAIM. There are a finite set V of MORE THAN N names, d-polytopes Q_y, y in S, with the names V, and an injective map e from the marked names to V, such that - (a) all Q_y have the same faces, and the coordinates of Q_y are regular in y; - (b) if F is in M and R is a subset of F that is a face of some w_y (F itself is one such R), then e(R) is a face of each Q_y'; - (c) for each y0 in S there is a homeomorphism Th from Cl(Q_y0) onto S, regular in both directions, such that for each realization w' of Q_y0 and each y: Th(class of w') = y exactly if Q_y and w' are in one class; - (d) for this Th and EVERY realization w' of Q_y0, with y = Th(class of w'), there is ONE linear bijection T of R x R^d and there are numbers c_a > 0 such that T(1, w'(e(a))) = c_a (1, w_y(a)) for ALL marked names a together. ORDER of the quantifiers: S, the family w, M, N; then V, Q, e; then y0; then Th; then w'; then T and c. V, Q and e do not depend on y0. READ WITH CARE. - M can be empty or have one member. If M is empty, (b) and (d) say nothing. - The w_y are WHOLE polytopes. It is not asked, and not said, which families of lists of facets come from such a family. (An theorem on lists alone, for two lists or more, has the condition that a joint frame map is null-homotopic. Whole polytopes with one table fulfil it.) - The w_y need not be in different classes for different y. The Q_y are, by (c). - (b) goes in one direction: faces of w_y in a marked facet go to faces of Q. It says face, not facet. - (d) says nothing on the unmarked names of w_y, and w_y need not be a part of Q_y. Marked faces that are no facets; marked facets with common names; d <= 3; an upper bound for the number of names; that Q is unique; that the statement is new. [NOTE. Polynomials with coefficients in a larger field are not in the claim. (3) w_y and Q_y have the same dimension d.
* pre : The polar family with no two vertices of different marked facets in a common facet
* facets_ne : The case of one marked facet or more
-/

/-! # Family: with marked facets

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Ef

open PT4.Dm PT4.Jq PT4.Dg

open PT4.Dma.C1 (ve)

open PT4.Coo (Jd jd_ve vf_ve hpoly_ve)

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Fac (fam_top fam_pol fcv)

open PT4Fin (Eh hom)

/-- **DISJOINT MARKED FACETS OF A FAMILY, EVERY DIMENSION d = D + 1.** For each family w_y, y in S, of (D+1)-polytopes with one face list, with coordinates regular in y, and each set Mk of pairwise disjoint facets, and each N, there are (D+1)-polytopes Q_y with one face list, with more than N vertices, regular in y, that keep the vertices of the marked facets and all faces of the marked facets; for EVERY realization w' of the type of Q the marked facets stand in w', all together, as in w_y for one y = Θ(class of w'), and the space of classes of realizations is S by Θ, regular in both directions -/
def FacetsEveryDim (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ),
  (∀ a k, Reg E H fun y => w y a k) → (∀ y, PU6.IsPolytope (w y)) → (∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A)) →
  ∀ Mk : Set (Set A), (∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) → (∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') → ∀ N : ℕ,
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : {a // ∃ F ∈ Mk, a ∈ F} → V), N < Fintype.card V ∧ Function.Injective e ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ v k, Reg E H fun y => Q y v k) ∧
    (∀ F ∈ Mk, ∀ ρ ⊆ F, ∀ y, PU6.IsFace (w y) ρ → ∀ y', PU6.IsFace (Q y') (e '' {a | a.1 ∈ ρ})) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ (∀ (w' : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w') = y ↔ PU6.IsProjIso (Q y) w'.1 (Equiv.refl V)) ∧
      ∀ w' : PT4.G.Real (Q y0), ∃ (T : Eh (D + 1) ≃ₗ[ℝ] Eh (D + 1)) (c : {a // ∃ F ∈ Mk, a ∈ F} → ℝ), ∀ a, 0 < c a ∧ T (hom w'.1 (e a)) = c a • hom (w (Θ (PT4.G.cl w'))) a.1

theorem facesEq {A : Type} {d : ℕ} {v v' : A → Fin d → ℝ} (h : PU6.IsCombIso v v' (Equiv.refl A)) (Z : Set A) : PU6.IsFace v Z ↔ PU6.IsFace v' Z := by
  have := h Z; rwa [Equiv.coe_refl, Set.image_id] at this

/-- the polar family with no two vertices of different marked facets in a common facet -/
theorem pre {D : ℕ} (hD : 3 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (y0 : Basic E H) {A : Type} [Fintype A] {w : Basic E H → A → Fin (D + 1) → ℝ}
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    {Mk : Set (Set A)} (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') (Mne : Mk.Nonempty) :
    ∃ (ξ : Basic E H → (Σ _ : Mk, Unit) → EV (D + 2)) (BB : Set (Set (Σ _ : Mk, Unit))) (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (X : Basic E H → W → EV (D + 2)) (L : Basic E H → Φ → EV (D + 2)) (Z : Φ → W → Prop) (e : (Σ _ : Mk, Unit) → W) (i : A → Φ),
      Inv E H (fun y a => ve (w y a)) (fun m : Σ _ : Mk, Unit => m.1.1) {ρ | ∃ F ∈ Mk, ρ ⊆ F ∧ PU6.IsFace (w y0) ρ} ξ BB X L Z e i ∧ NS (fun m : Σ _ : Mk, Unit => m.1.1) Z i = ∅ ∧
      Nonempty (Σ m : (Σ _ : Mk, Unit), (m.1.1 : Set A)) := by
  classical
  let a0 : Basic E H → A → EV (D + 2) := fun y a => ve (w y a)
  have xr : ∀ a k, Reg E H fun y => a0 y a k := fun a k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact PT4.Fa.Reg.one
    · exact wr a k
  let LL : Set (Set A) := {Z | PU6.IsFace (w y0) Z}
  have ls : ∀ y Z, PT4.Dma.C1.Fc (a0 y) Z ↔ Z ∈ LL := fun y Z => fcv.symm.trans ((vf_ve _ _).trans (facesEq (wc y y0) Z))
  have emp : (∅ : Set A) ∈ LL := (PT4.GConv.isFace_vf _ _).2 ⟨LinearMap.fst ℝ ℝ (Fin (D + 1) → ℝ), by simp, fun v _ => by show (0 : ℝ) < 1; exact one_pos⟩
  have An : Nonempty A := by
    by_contra k
    have := not_nonempty_iff.1 k
    have h := (hpoly_ve (hw y0)).1
    rw [Set.range_eq_empty, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨Φ, _, l0, Z0, P, tb, lr, cl0⟩ := fam_pol (n := D + 2) (x := a0) (L := LL) xr y0 (fun y => (hpoly_ve (hw y)).1) ls emp fun a => PT4Fin.face_vertex _ (hw y0).2 a
  have Fm : Fam (RegC E H) a0 l0 Z0 := ⟨P, tb, xr, lr⟩
  -- the form of a marked facet
  have hf : ∀ F : Mk, ∃ f : Φ, ∀ a, Z0 f a ↔ a ∈ F.1 := fun F => by
    obtain ⟨h1, h2, h3⟩ := mk y0 _ F.2
    obtain ⟨a, ha⟩ : ∃ a, a ∉ F.1 := by by_contra k; push Not at k; exact h2 (Set.eq_univ_of_forall k)
    obtain ⟨f, f1, f2⟩ := cl0 _ h1 a ha
    have hz : PU6.IsFace (w y0) {b | Z0 f b} := (ls y0 _).1 ⟨l0 y0 f, fun v hv => (tb y0 f v).2 hv, fun v hv => lt_of_le_of_ne ((P y0).nn f v) fun k => hv ((tb y0 f v).1 k.symm)⟩
    rcases h3 _ hz f1 with k | k
    · exact ⟨f, fun b => Set.ext_iff.1 k b⟩
    · exact (f2 (Set.eq_univ_iff_forall.1 k a)).elim
  choose f hf using hf
  have : Nonempty Mk := Mne.to_subtype
  let mF : (Σ _ : Mk, Unit) → Set A := fun m => m.1.1
  let RR : Set (Set A) := {ρ | ∃ F ∈ Mk, ρ ⊆ F ∧ ρ ∈ LL}
  have d1 : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m' := by
    rintro ⟨m, ⟨⟩⟩ ⟨m', ⟨⟩⟩ a h h'
    obtain rfl : m = m' := Subtype.ext (dis _ m.2 _ m'.2 a h h')
    rfl
  obtain ⟨BB, V0⟩ := start (RR := RR) y0 (by omega) Fm (mF := fun m : Mk => m.1) (f := f) hf (fun m m' a h h' => Subtype.ext (dis _ m.2 _ m'.2 a h h')) fun ρ hρ a ha => cl0 ρ hρ.choose_spec.2.2 a ha
  have Vn : Nonempty (Σ m, mF m) := by
    obtain ⟨F, hF⟩ := Mne
    obtain ⟨a, ha⟩ := on_one (PT4.Jl.Pol.sw (P y0)) (by omega) (f ⟨F, hF⟩)
    exact ⟨⟨⟨⟨F, hF⟩, ()⟩, a, (hf ⟨F, hF⟩ a).1 ((tb y0 _ _).1 (by rw [dotProduct_comm]; exact ha))⟩⟩
  obtain ⟨W, Φ', i1, i2, X, L, Z, e, i, V1, e0⟩ := loop (mF := mF) (RR := RR) y0 d1 (fun ρ hρ => ⟨⟨⟨hρ.choose, hρ.choose_spec.1⟩, ()⟩, hρ.choose_spec.2.1⟩) _ _ _ _ _ _ _ _ _ _ V0 le_rfl
  exact ⟨_, _, W, Φ', i1, i2, X, L, Z, e, i, V1, e0, Vn⟩

/-- the case of one marked facet or more -/
theorem facets_ne {D : ℕ} (hD : 3 ≤ D) (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') (Mne : Mk.Nonempty) (N : ℕ) :
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : {a // ∃ F ∈ Mk, a ∈ F} → V), N < Fintype.card V ∧ Function.Injective e ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ v k, Reg E H fun y => Q y v k) ∧
    (∀ F ∈ Mk, ∀ ρ ⊆ F, ∀ y, PU6.IsFace (w y) ρ → ∀ y', PU6.IsFace (Q y') (e '' {a | a.1 ∈ ρ})) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ (∀ (w' : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w') = y ↔ PU6.IsProjIso (Q y) w'.1 (Equiv.refl V)) ∧
      ∀ w' : PT4.G.Real (Q y0), ∃ (T : Eh (D + 1) ≃ₗ[ℝ] Eh (D + 1)) (c : {a // ∃ F ∈ Mk, a ∈ F} → ℝ), ∀ a, 0 < c a ∧ T (hom w'.1 (e a)) = c a • hom (w (Θ (PT4.G.cl w'))) a.1 := by
  classical
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  obtain ⟨ξ, BB, W, Φ', _, _, X, L, Z, e, i, V1, e0, Vn⟩ := pre hD y0 wr hw wc mk dis Mne
  let mF : (Σ _ : Mk, Unit) → Set A := fun m => m.1.1
  have d1 : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m' := by
    rintro ⟨m, ⟨⟩⟩ ⟨m', ⟨⟩⟩ a h h'
    obtain rfl : m = m' := Subtype.ext (dis _ m.2 _ m'.2 a h h')
    rfl
  have Vn : Nonempty (Σ m, mF m) := Vn
  obtain ⟨FT, nb⟩ := back y0 (by omega) V1 e0
  obtain ⟨G, Φ1, _, _, X', l', Z', TF, tx, cl⟩ := fam_top y0 hD FT fun v => .inl (nb v)
  obtain ⟨U, fU, Q, k, a1, aN, a3, a4, -, -, a7, a8, -, a10, a11⟩ := PT4.Dd.glueAll D hD s E H ne _ _ _ _ _ _ TF N
  -- the names of the marked vertices
  choose F1 F2 F3 using fun a : {a // ∃ F ∈ Mk, a ∈ F} => a.2
  let ι : {a // ∃ F ∈ Mk, a ∈ F} → Σ m, mF m := fun a => ⟨⟨⟨F1 a, F2 a⟩, ()⟩, ⟨a.1, F3 a⟩⟩
  have uq : ∀ v v' : Σ m, mF m, v.2.1 = v'.2.1 → v = v' := by
    rintro ⟨m, a, h⟩ ⟨m', a', h'⟩ q
    obtain rfl : a = a' := q
    obtain rfl := d1 _ _ _ h h'
    rfl
  refine ⟨U, fU, Q, fun a => k (ι a), aN, fun a b h => Subtype.ext (congrArg (fun v : Σ m, mF m => v.2.1) (a1 h)), a3, a4, a10, fun F hF ρ hρ y h y' => ?_, fun y1 => ?_⟩
  · have := a8 _ (cl _ ⟨⟨⟨F, hF⟩, ()⟩, ρ, ⟨F, hF, hρ, (facesEq (wc y y0) ρ).1 h⟩, hρ, rfl⟩) y'
    have eq : (fun a => k (ι a)) '' {a | a.1 ∈ ρ} = k '' (Sigma.mk (β := fun m => mF m) ⟨⟨F, hF⟩, ()⟩ '' (Subtype.val ⁻¹' ρ)) := by
      ext v; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨⟨a.1, hρ ha⟩, ha, rfl⟩, congrArg k (uq _ _ rfl)⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨⟨a.1, F, hF, a.2⟩, ha, congrArg k (uq _ _ rfl)⟩
    rw [eq]; exact this
  · obtain ⟨Θ, b1, b2⟩ := a11 y1
    refine ⟨Θ, b1, b2, fun w' => ?_⟩
    obtain ⟨T, c, t1, -⟩ := a7 _ U w'.1 (Equiv.refl U) ((b2 w' _).1 rfl)
    refine ⟨T.trans Jd.symm, fun a => c (ι a), fun a => ⟨(t1 _).1, ?_⟩⟩
    have := (t1 (ι a)).2
    rw [tx] at this
    rw [LinearEquiv.trans_apply, show hom w'.1 (k (ι a)) = hom w'.1 ((Equiv.refl U) (k (ι a))) from rfl, this, map_smul]
    congr 1

/-- **THEOREM A, EVERY DIMENSION d = D + 1 >= 4** -/
theorem facetsEveryDim (D : ℕ) (hD : 3 ≤ D) : FacetsEveryDim D := by
  intro s _ E H ne A _ w wr hw wc Mk mk dis N
  rcases Mk.eq_empty_or_nonempty with rfl | Mne
  swap
  · exact facets_ne hD s E H ne A w wr hw wc Mk mk dis Mne N
  -- no marked facet: mark one facet and forget it
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  obtain ⟨F, hF⟩ : ∃ F, PT4Fin.IsFacet (w y0) F := by
    have emp : PU6.IsFace (w y0) ∅ := (PT4.GConv.isFace_vf _ _).2 ⟨LinearMap.fst ℝ ℝ (Fin (D + 1) → ℝ), by simp, fun v _ => by show (0 : ℝ) < 1; exact one_pos⟩
    obtain ⟨F, hF⟩ := (Set.toFinite {Z : Set A | PU6.IsFace (w y0) Z ∧ Z ≠ Set.univ}).exists_maximal ⟨∅, emp, fun k => by
      have h := (hpoly_ve (hw y0)).1
      have := Set.univ_eq_empty_iff.1 k.symm
      rw [Set.range_eq_empty, Submodule.span_empty] at h
      exact bot_ne_top h⟩
    refine ⟨F, hF.1.1, hF.1.2, fun Z hZ s => ?_⟩
    by_cases q : Z = Set.univ
    · exact .inr q
    · exact .inl (Set.Subset.antisymm (hF.2 ⟨hZ, q⟩ s) s)
  have hF' : ∀ y, PT4Fin.IsFacet (w y) F := fun y => ⟨(facesEq (wc y0 y) F).1 hF.1, hF.2.1, fun Z hZ s => hF.2.2 Z ((facesEq (wc y0 y) Z).2 hZ) s⟩
  obtain ⟨V, i1, Q, e, h1, -, h2, h3, h4, -, h5⟩ := facets_ne hD s E H ne A w wr hw wc {F} (by rintro y _ rfl; exact hF' y) (by rintro _ rfl _ rfl _ _ _; rfl) ⟨F, rfl⟩ N
  have no : IsEmpty {a : A // ∃ F ∈ (∅ : Set (Set A)), a ∈ F} := ⟨fun a => by obtain ⟨_, h, _⟩ := a.2; exact h⟩
  refine ⟨V, i1, Q, fun a => (no.false a).elim, h1, fun a => (no.false a).elim, h2, h3, h4, fun _ h => h.elim, fun y1 => ?_⟩
  obtain ⟨Θ, b1, b2, b3⟩ := h5 y1
  exact ⟨Θ, b1, b2, fun w' => ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun a => (no.false a).elim⟩⟩

end PT4.Ef
