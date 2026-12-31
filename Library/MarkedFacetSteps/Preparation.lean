/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Family.WithMarkedFacets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
prep. New points are added in another order than in the paper. In the polar polytope a new vertex beyond some facets is a cut. (1) If 𝓕 is not empty, add two vertices, one after the other, each beyond one facet that is not marked (there is one, because the marked facets are disjoint). So there are at least two unmarked vertices. (2) As long as a facet has a vertex a of one marked facet and a vertex b of another one, add a vertex beyond all facets that contain a and b. The marked facets are not among them. Each new facet is the hull of the new vertex and the intersection of two old facets G ∋ a, b and G' that does not contain both; so no new pair (a, b) comes, and this one is gone. After finitely many steps there is no such pair. In (1) and (2) the marked facets stay facets with the same vertices, and each face of a marked facet stays a face: if u is a vertex that is not in the face ρ of F, some facet contains ρ and not u. (3) Then a proper face τ lies in a facet, which meets at most one F ∈ 𝓕, so τ ∩ |𝓐| = τ ∩ F, an intersection of faces of X_y; this is (i). (4) The unmarked vertices are connected by edges: There are two unmarked vertices, so there is an edge. If 𝓕 is empty, nothing is added.

Definitions. `PFace`: a set of vertices that is the vertex set of a proper face (or empty): the vertices on all facets of a non-empty set Ψ. `Prepared`: THE RESULT OF THE PREPARATION for the family w_y with the marked facets Mk. The polytopes X_y (as cones: vertices x, facet forms l, one table Z, all regular in y) have the vertices of w_y, with the names i(a), and finitely many more; the marked facets F are facets with the same vertices, and each face of F is a face; `one` is (i) and `con`, `edge` are (ii) of the paper.

=== STATEMENTS
* two_dim : The vectors orthogonal to one vector are not all multiples of one vector
* add : ONE NEW VERTEX beyond one facet q that is not marked; the new vertex has the name `none`
* rename : All vertices as names
* edge_of : a connected relation on a set with two elements has a pair
-/

/-! # Marked facet steps: preparation

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PL.M6.Prep

open PT4.Dm PT4.Jq PT4.Dg PT4.Ef

open PT4.Dma.C1 (ve)

open PT4.Coo (vf_ve hpoly_ve)

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Fac (fam_pol fcv On Ed Cl Nb US mkd FamT fam_cut cN cO EW CutAt eT eN out_edge)

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {A M : Type} {a0 : Basic E H → A → EV n} {mF : M → Set A} {RR : Set (Set A)} {ξ : Basic E H → M → EV n} {BB : Set (Set M)}

/-- the vectors orthogonal to one vector are not all multiples of one vector -/
theorem two_dim (hn : 4 ≤ n) (u v : EV n) (h : ∀ y : EV n, y ⬝ᵥ u = 0 → ∃ c : ℝ, y = c • v) : False := by
  let φ : EV n →ₗ[ℝ] ℝ := { toFun := fun y => y ⬝ᵥ u, map_add' := fun a b => add_dotProduct _ _ _, map_smul' := fun c a => smul_dotProduct _ _ _ }
  have h1 := φ.finrank_range_add_finrank_ker
  have h2 : finrank ℝ (LinearMap.range φ) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  have h3 : LinearMap.ker φ ≤ Submodule.span ℝ {v} := fun y hy => by
    obtain ⟨c, rfl⟩ := h y hy; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h4 := (Submodule.finrank_mono h3).trans (finrank_span_le_card ({v} : Set (EV n)))
  rw [Set.toFinset_singleton, Finset.card_singleton] at h4
  rw [finrank_fin_fun] at h1
  omega

/-- ONE NEW VERTEX beyond one facet q that is not marked; the new vertex has the name `none` -/
theorem add (y0 : Basic E H) (hn : 4 ≤ n) (hR : ∀ ρ ∈ RR, ∃ m, ρ ⊆ mF m) {W Φ : Type} [Fintype W] [Fintype Φ] {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W} {i : A → Φ}
    (V : Inv E H a0 mF RR ξ BB X L Z e i) :
    ∃ (W' : Type) (_ : Fintype W') (X' : Basic E H → W' → EV n) (L' : Basic E H → Option Φ → EV n) (Z' : Option Φ → W' → Prop) (e' : M → W'), Inv E H a0 mF RR ξ BB X' L' Z' e' fun a => some (i a) := by
  classical
  obtain ⟨q, hq⟩ := V.F.un
  let T : Set Φ := {φ | Z φ q}
  have onq : On Z T q := fun f hf => hf
  have onT : ∀ w, On Z T w → w = q := fun w h => by
    obtain ⟨c, hc⟩ := (V.F.pol y0).kv q (X y0 w) fun f hf => (V.F.tab _ _ _).2 (h f ((V.F.tab _ _ _).1 hf))
    exact (V.F.pol y0).iv q w c hc
  have mT : ∀ m, ¬ On Z T (e m) := fun m h => hq ⟨m, onT _ h⟩
  have um : ∀ w, On Z T w → ¬ mkd e w := by rintro _ h ⟨m, rfl⟩; exact mT m h
  have Tn : T.Nonempty := by
    obtain ⟨f, hf⟩ := on_one (V.F.pol y0) (by omega) q
    exact ⟨f, (V.F.tab _ _ _).1 hf⟩
  have nf : ∀ f, ∃ w, Z f w ∧ ¬ On Z T w := fun f => by
    by_contra k; push Not at k
    exact two_dim hn (X y0 q) (L y0 f) fun y hy => (V.F.pol y0).kf f y fun w hw => by rw [onT w (k w ((V.F.tab _ _ _).1 hw))]; exact hy
  have : Fintype (EW Z (cN Z (mkd e) T) (cO Z (mkd e) T)) := Fintype.ofFinite _
  obtain ⟨h, C, F'⟩ := fam_cut y0 V.F (T := T) Tn ⟨q, hq, onq⟩ nf
  refine ⟨_, _, _, _, _, _, ⟨F', ?_, ?_, ?_, ?_⟩⟩
  · exact fun a b q => V.ii (Option.some_injective _ q)
  · exact fun y a => V.iL y a
  · rintro m (_ | φ)
    · exact iff_of_false (fun h' => mT m h'.1) (by rintro ⟨_, _, q⟩; cases q)
    · exact (V.mrk m φ).trans ⟨fun ⟨a, ha, q⟩ => ⟨a, ha, congrArg some q⟩, fun ⟨a, ha, q⟩ => ⟨a, ha, Option.some_injective _ q⟩⟩
  · intro ρ hρ φ hφ
    obtain ⟨m, hm⟩ := hR ρ hρ
    have em : ∀ b ∈ ρ, Z (i b) (e m) := fun b hb => (V.mrk m _).2 ⟨b, hm hb, rfl⟩
    rcases φ with _ | φ
    · exact ⟨eN Z e T m, fun b hb => em b hb, fun h' => mT m h'.1⟩
    · obtain ⟨w, w1, w2⟩ := V.cl ρ hρ φ fun b hb q => hφ b hb (congrArg some q)
      by_cases k : cN Z (mkd e) T w
      · obtain ⟨w', a1, a2⟩ := out_edge (V.F.pol y0) (V.F.tab y0) (C y0) k (mT m) (i '' ρ) (by rintro _ ⟨b, hb, rfl⟩; exact w1 b hb) (by rintro _ ⟨b, hb, rfl⟩; exact em b hb)
        exact ⟨.inr ⟨(w, w'), a2⟩, fun b hb => ⟨w1 b hb, a1 _ ⟨b, hb, rfl⟩⟩, fun h' => w2 h'.1⟩
      · exact ⟨.inl ⟨w, k⟩, w1, w2⟩

/-- all vertices as names -/
theorem rename {W Φ : Type} [Fintype W] [Fintype Φ] {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W} {i : A → Φ} (V : Inv E H a0 mF RR ξ BB X L Z e i) :
    Inv E H L (fun m => i '' mF m) (Set.image i '' RR) ξ BB X L Z e id := by
  refine ⟨V.F, Function.injective_id, fun _ _ => rfl, fun m φ => (V.mrk m φ).trans ⟨fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩, ?_⟩, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro _ ⟨ρ, hρ, rfl⟩ φ hφ
    obtain ⟨w, h1, h2⟩ := V.cl ρ hρ φ fun b hb => hφ _ ⟨b, hb, rfl⟩
    exact ⟨w, by rintro _ ⟨b, hb, rfl⟩; exact h1 b hb, h2⟩

end

/-- a set of vertices that is the vertex set of a proper face (or empty): the vertices on all facets of a non-empty set Ψ -/
def PFace {W U : Type} (Z : W → U → Prop) (τ : Set U) : Prop := ∃ Ψ : Set W, Ψ.Nonempty ∧ ∀ u, u ∈ τ ↔ ∀ f ∈ Ψ, Z f u

/-- THE RESULT OF THE PREPARATION for the family w_y with the marked facets Mk. The polytopes X_y (as cones: vertices x, facet forms l, one table Z, all regular in y) have the vertices of w_y, with the names i(a), and finitely many more; the marked facets F are facets with the same vertices,
and each face of F is a face; `one` is (i) and `con`, `edge` are (ii) of the paper -/
structure Prepared {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} {A : Type} (w : Basic E H → A → Fin (D + 1) → ℝ) (Mk : Set (Set A)) {U W : Type} [Fintype U] [Fintype W] (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f u, l y f ⬝ᵥ x y u = 0 ↔ Z f u
  xr : ∀ u k, Reg E H fun y => x y u k
  lr : ∀ f k, Reg E H fun y => l y f k
  inj : Function.Injective i
  old : ∀ y a, x y (i a) = ve (w y a)
  fac : ∀ F ∈ Mk, ∃ f, ∀ u, Z f u ↔ u ∈ i '' F
  sub : ∀ F ∈ Mk, ∀ ρ ⊆ F, (∃ y, PU6.IsFace (w y) ρ) → PFace Z (i '' ρ)
  one : ∀ τ, PFace Z τ → τ ∩ i '' ⋃₀ Mk = ∅ ∨ ∃ F ∈ Mk, τ ∩ i '' ⋃₀ Mk ⊆ i '' F ∧ PFace Z (τ ∩ i '' ⋃₀ Mk)
  con : ∀ u u', u ∉ i '' ⋃₀ Mk → u' ∉ i '' ⋃₀ Mk → Relation.ReflTransGen (fun u u' => u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ Ed Z u u') u u'
  edge : ∃ u u', u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ Ed Z u u'

/-- a connected relation on a set with two elements has a pair -/
theorem edge_of {U : Type} {r : U → U → Prop} {u u' : U} (n : u ≠ u') (h : Relation.ReflTransGen r u u') : ∃ a b, r a b := by
  rcases Relation.ReflTransGen.cases_head h with q | ⟨c, hc, -⟩
  exacts [(n q).elim, ⟨_, _, hc⟩]

theorem rt_mono {U : Type} {r r' : U → U → Prop} (h : ∀ a b, r a b → r' a b) {u u' : U} (k : Relation.ReflTransGen r u u') : Relation.ReflTransGen r' u u' := by
  induction k with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

/--
SOURCE. X_y, y ∈ S, is a family of d-polytopes with one lattice, regular in y, d - 1 = D ≥ 3; 𝓕 is a set of pairwise disjoint facets, 𝓐 the set of all non-empty faces of the facets F ∈ 𝓕 (the F included), |𝓐| the union of the F. After adding vertices that are regular in y we may assume: (i) for each proper face τ of X_y the
set τ ∩ |𝓐| is empty or one face in 𝓐; (ii) the vertices outside |𝓐| and the edges between them form a connected graph with at least one edge.
HAND PROOF. New points are added in another order than in the paper. In the polar polytope a new vertex beyond some facets is a cut. (1) If 𝓕 is not empty, add two vertices, one after the other, each beyond one facet that is not marked (there is one, because the marked facets are disjoint). So there are at least two unmarked vertices. (2) As long as a facet has a vertex a of one marked facet and
a vertex b of another one, add a vertex beyond all facets that contain a and b. The marked facets are not among them. Each new facet is the hull of the new vertex and the intersection of two old facets G ∋ a, b and G' that does not contain both; so no new pair (a, b) comes, and this one is gone. After finitely many steps there is no such pair. In (1) and (2) the marked facets stay facets with the same vertices, and each
face of a marked facet stays a face: if u is a vertex that is not in the face ρ of F, some facet contains ρ and not u. (3) Then a proper face τ lies in a facet, which meets at most one F ∈ 𝓕, so τ ∩ |𝓐| = τ ∩ F, an intersection of faces of X_y; this is (i). (4) The unmarked vertices are connected by edges: There are two unmarked vertices, so there is an edge. If 𝓕 is empty, nothing is added.
FIDELITY. S = `Basic E H` is any non-empty basic set (the paper assumes S closed). The polytopes w_y in R^(D+1) have one set A of names and the same faces for all y; the marked facets are the sets of the names in `Mk`, pairwise without a common name; `Mk` may be empty. `ve a` is the vector (1, a). `Prepared` says in words of cones: X_y is a family of polytopes with one table Z, regular in y; it has
the vertices of w_y and finitely many more; F ∈ `Mk` are facets; faces of F stay faces. A face is given by the set of its vertices, so τ ∩ |𝓐| is the set of the marked vertices in τ, and a face in 𝓐 is a face with all vertices in one F. The points that are added are not the points w_τ of the paper; the statement of the step does not name them. The proof of the paper uses the explicit list of faces after all
subdivisions only for (i), (ii). -/
theorem prep (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Prepared w Mk x l Z i := by
  classical
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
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
  rcases Mk.eq_empty_or_nonempty with rfl | Mne
  · -- no marked facet
    have no : ∀ u : A, u ∉ id '' ⋃₀ (∅ : Set (Set A)) := fun u => by simp
    obtain ⟨p, hp⟩ := (P y0).pos
    have con : ∀ u u' : A, Relation.ReflTransGen (US Z0 fun _ => False) u u' := fun u u' => by
      have := con_any (K := Unit) (mk := fun _ _ => False) (q := fun _ => p) (by omega) (P y0) (tb y0) (fun _ w => ⟨(hp w).le, iff_of_false (hp w).ne' not_false⟩) (fun f => ⟨(), fun _ _ _ h => h.elim⟩) (u := u) (u' := u') (by simp [PT4.Noc.Mk1]) (by simp [PT4.Noc.Mk1])
      exact rt_mono (fun a b h => ⟨not_false, not_false, h.2.2⟩) this
    have con' : ∀ u u' : A, Relation.ReflTransGen (fun u u' => u ∉ id '' ⋃₀ (∅ : Set (Set A)) ∧ u' ∉ id '' ⋃₀ (∅ : Set (Set A)) ∧ Ed Z0 u u') u u' := fun u u' => rt_mono (fun a b h => ⟨no a, no b, h.2.2⟩) (con u u')
    refine ⟨A, Φ, inferInstance, inferInstance, a0, l0, Z0, id, P, tb, xr, lr, Function.injective_id, fun _ _ => rfl, fun F hF => hF.elim, fun F hF => hF.elim, fun τ _ => .inl (by simp), fun u u' _ _ => con' u u', ?_⟩
    obtain ⟨a⟩ := An
    obtain ⟨f, hf⟩ := on_one (P y0) (by omega) a
    obtain ⟨b, hb⟩ := (P y0).nz f
    have n : a ≠ b := by rintro rfl; exact hb.ne' hf
    exact edge_of n (con' a b)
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
  let M := Σ _ : Mk, Unit
  let mF : M → Set A := fun m => m.1.1
  let RR : Set (Set A) := {ρ | ∃ F ∈ Mk, ρ ⊆ F ∧ ρ ∈ LL}
  have d1 : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m' := by
    rintro ⟨m, ⟨⟩⟩ ⟨m', ⟨⟩⟩ a h h'
    obtain rfl : m = m' := Subtype.ext (dis _ m.2 _ m'.2 a h h')
    rfl
  have hR : ∀ ρ ∈ RR, ∃ m, ρ ⊆ mF m := fun ρ ⟨F, hF, h, _⟩ => ⟨⟨⟨F, hF⟩, ()⟩, h⟩
  obtain ⟨BB, V0⟩ := start (RR := RR) y0 (by omega) Fm (mF := fun m : Mk => m.1) (f := f) hf (fun m m' a h h' => Subtype.ext (dis _ m.2 _ m'.2 a h h')) fun ρ hρ a ha => cl0 ρ hρ.choose_spec.2.2 a ha
  obtain ⟨W1, _, X1, L1, Z1, e1, V1⟩ := add (mF := mF) y0 (by omega) hR V0
  obtain ⟨W2, _, X2, L2, Z2, e2, V2⟩ := add (mF := mF) y0 (by omega) hR V1
  let i2 : A → Option (Option A) := fun a => some (some a)
  have V2 : Inv E H a0 mF RR _ BB X2 L2 Z2 e2 i2 := V2
  have i2j : Function.Injective i2 := fun a b h => Option.some_injective _ (Option.some_injective _ h)
  have V2' := rename V2
  obtain ⟨W, U, i1, iU, X, L, Z, e, j, V, e0⟩ := loop (mF := fun m => i2 '' mF m) y0 (by rintro m m' _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩; obtain rfl := i2j h; exact d1 m m' _ ha hb)
    (by rintro _ ⟨ρ, hρ, rfl⟩; obtain ⟨m, hm⟩ := hR ρ hρ; exact ⟨m, Set.image_mono hm⟩) _ _ _ _ _ _ _ _ _ _ V2' le_rfl
  have Vn : Nonempty (Σ m, (fun m => i2 '' mF m) m) := by
    obtain ⟨F, hF⟩ := Mne
    obtain ⟨a, ha⟩ := on_one (PT4.Jl.Pol.sw (P y0)) (by omega) (f ⟨F, hF⟩)
    exact ⟨⟨⟨⟨F, hF⟩, ()⟩, i2 a, a, (hf ⟨F, hF⟩ a).1 ((tb y0 _ _).1 (by rw [dotProduct_comm]; exact ha)), rfl⟩⟩
  obtain ⟨FT, -⟩ := back y0 (by omega) V e0
  let i : A → U := fun a => j (i2 a)
  have ij : Function.Injective i := V.ii.comp i2j
  -- the marked vertices
  have mq : ∀ u, mkd (fun v : Σ m : M, (i2 '' mF m : Set _) => j v.2.1) u ↔ u ∈ i '' ⋃₀ Mk := fun u => by
    constructor
    · rintro ⟨⟨m, _, a, ha, rfl⟩, rfl⟩; exact ⟨a, ⟨m.1.1, m.1.2, ha⟩, rfl⟩
    · rintro ⟨a, ⟨F, hF, ha⟩, rfl⟩; exact ⟨⟨⟨⟨F, hF⟩, ()⟩, i2 a, a, ha, rfl⟩, rfl⟩
  have fac : ∀ F, ∀ hF : F ∈ Mk, ∀ u, Z u (e ⟨⟨F, hF⟩, ()⟩) ↔ u ∈ i '' F := fun F hF u => (V.mrk ⟨⟨F, hF⟩, ()⟩ u).trans
    ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
  have con : ∀ u u', u ∉ i '' ⋃₀ Mk → u' ∉ i '' ⋃₀ Mk → Relation.ReflTransGen (fun u u' => u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ Ed (fun f u => Z u f) u u') u u' := fun u u' h h' =>
    rt_mono (fun a b r => ⟨fun k => r.1 ((mq a).2 k), fun k => r.2.1 ((mq b).2 k), r.2.2⟩) (FT.con u u' (fun k => h ((mq u).1 k)) fun k => h' ((mq u').1 k))
  have um : ∀ o : Option (Option A), (∀ a, o ≠ i2 a) → j o ∉ i '' ⋃₀ Mk := by
    rintro o h ⟨a, -, q⟩; exact h a (V.ii q).symm
  refine ⟨U, W, iU, i1, L, X, fun f u => Z u f, i, FT.pol, FT.tab, FT.xr, FT.lr, ij, fun y a => ?_, fun F hF => ⟨e ⟨⟨F, hF⟩, ()⟩, fac F hF⟩, fun F hF ρ hρ hy => ?_, ?_, con, ?_⟩
  · exact (V.iL y (i2 a)).trans (V2.iL y a)
  · obtain ⟨y, hy⟩ := hy
    have hρ' : ρ ∈ RR := ⟨F, hF, hρ, (facesEq (wc y y0) ρ).1 hy⟩
    refine ⟨{f | ∀ a ∈ ρ, Z (i a) f}, ⟨e ⟨⟨F, hF⟩, ()⟩, fun a ha => (fac F hF _).2 ⟨a, hρ ha, rfl⟩⟩, fun u => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩ f hf; exact hf a ha
    · by_contra k
      obtain ⟨w', w1, w2⟩ := V.cl (i2 '' ρ) ⟨ρ, hρ', rfl⟩ u (by rintro _ ⟨a, ha, rfl⟩ q; exact k ⟨a, ha, q.symm⟩)
      exact w2 (h w' fun a ha => w1 _ ⟨a, ha, rfl⟩)
  · rintro τ ⟨Ψ, ⟨g, hg⟩, hτ⟩
    rcases (τ ∩ i '' ⋃₀ Mk).eq_empty_or_nonempty with q | ⟨_, h1, a, ⟨F, hF, ha⟩, rfl⟩
    · exact .inl q
    · have sub : τ ∩ i '' ⋃₀ Mk ⊆ i '' F := by
        rintro _ ⟨h2, b, ⟨F', hF', hb⟩, rfl⟩
        by_cases k : F = F'
        · exact ⟨b, k ▸ hb, rfl⟩
        · exfalso
          have : (i2 a, i2 b) ∈ NS (fun m => i2 '' mF m) Z j := ⟨⟨⟨⟨F, hF⟩, ()⟩, ⟨⟨F', hF'⟩, ()⟩, fun q => k (congrArg (fun m : M => m.1.1) q), ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, g, (hτ _).1 h1 g hg, (hτ _).1 h2 g hg⟩
          rw [e0] at this; exact this
      refine .inr ⟨F, hF, sub, insert (e ⟨⟨F, hF⟩, ()⟩) Ψ, ⟨_, .inl rfl⟩, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rintro f' (rfl | h')
        exacts [(fac F hF u).2 (sub h), (hτ u).1 h.1 f' h']
      · obtain ⟨b, hb, rfl⟩ := (fac F hF u).1 (h _ (.inl rfl))
        exact ⟨(hτ _).2 fun f' h' => h f' (.inr h'), b, ⟨F, hF, hb⟩, rfl⟩
  · have n : j none ≠ j (some none) := fun h => by cases V.ii h
    exact edge_of n (con _ _ (um _ fun a h => by cases h) (um _ fun a h => by cases Option.some_injective _ h))

end PL.M6.Prep
