/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.TruncationInput
public import Library.TwoFacesMeeting.Forms
public import Library.FacesAnyDim.Glue
public import Library.TwoFacetsJointAnyDim.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A regular family of polytopes with one table is given by its polar: the points X_w are the facets, the forms L_u are the vertices.

One new point for each bad pair of vertices.
Let a be in F, b in F', two different marked facets, and let T be the set of the facets that contain a and b; it is not empty. No marked facet is in T, because the marked facets are pairwise disjoint. Not all facets through a vertex v are in T, because no two vertices are equal. So one new point p, regular in y, can be put beyond the facets in T and beneath all others (`fam_cut`, in the polar: the face of the polar on which the forms a and b are 0 is cut off). The facets after it are: the facets G not in T; and for each edge [G, G'] of the polar with G in T and G' not in T the set p, G n G'.
(1) The marked facets are not in T, so they stay, with the same vertices.
(2) The old vertices of each new facet are in one old facet, so there is no new pair. The facets not in T do not contain both a and b, and G n G' is a part of G', which is not in T. So the pair (a, b) is gone.
(3) Let rho be a closed set in the marked facet F and u a vertex that is not in rho. If u = p, then F contains rho and not p. If u is an old vertex, there is an old facet G that contains rho and not u. If G is not in T, it is still there. If G is in T: the form a + b of the polar is 0 at G and is > 0 at F, and G and F are on the face of the polar that belongs to rho; so on this face there is an edge from G to a facet G' that is not in T (`out_edge`). The new facet p, G n G' contains rho and not u. So rho is closed again. A is finite, so after finitely many steps no pair is left (`loop`). Then no facet has vertices of two marked facets, and `famT` and `nb` give all hypotheses of the truncation theorem.

Notes on the statements. The marked sets are facets here. The text makes new points at ALL unmarked faces and gets a table that is written out, (2.1); here new points are made only at pairs, and no table is written out. The new points are vectors in R^(d+1), positive factors are not normed. All facts are for all y in S together. No cited theorem. The marked sets are facets here. The text makes new points at ALL unmarked faces and gets a table that is written out, (2.1); here new points are made only at pairs, and no table is written out. The new points are vectors in R^(d+1), positive factors are not normed. All facts are for all y in S together. No cited theorem. `loop`: after finitely many steps there is no pair. `back`: a family without a pair has the hypotheses `FamT` of the truncation theorem for all marked facets together, and each marked vertex has an unmarked neighbour. `start`: the polar of a regular family with disjoint marked facets is a family of this kind.

=== STATEMENTS
* loop, back, start : One new point for each bad pair of vertices. A regular family of polytopes with one table is given by its polar: the points X_w are the facets, the forms L_u are the vertices.
* Inv : The family has the old vertices a0 with the names i(a), a in A; each marked facet m is the point e(m) and its vertices are exactly the i(a), a in mF(m); each set rho in RR is closed (a vertex that is in all facets through rho is in rho).
* NS : The pairs (a, b) of vertices of two different marked facets that are in a common facet.
* step : If (a, b) is such a pair, there is a new family with `Inv`, with no new pair and without the pair (a, b).
* on_one : Each vertex is on a facet
-/

/-! # Family: with marked facets pair cuts

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Ef

open PT4.Dm PT4.Jq PT4.Dg

open PT4.Fp (Reg)

open PT4.Jl (Fam)

open PT4.Fac (On Ed Cl Nb mkd FamT fam_cut cN cO EW CutAt eT eN out_edge)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {A M : Type}

/-- THE POLAR FAMILY. The points X_w are the facets, the forms L_φ are the vertices of the polytope; a0 are the old vertices, with the names i; the marked facet m is the point e m, its vertices are the i a, a in mF m; each set of RR is closed -/
structure Inv (E H : Finset (MvPolynomial s ℚ)) (a0 : Basic E H → A → EV n) (mF : M → Set A) (RR : Set (Set A)) (ξ : Basic E H → M → EV n) (BB : Set (Set M)) {W Φ : Type} [Fintype W] [Fintype Φ]
    (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W) (i : A → Φ) : Prop where
  F : FamT E H ξ BB X L Z e
  ii : Function.Injective i
  iL : ∀ y a, L y (i a) = a0 y a
  mrk : ∀ m φ, Z φ (e m) ↔ ∃ a ∈ mF m, φ = i a
  cl : ∀ ρ ∈ RR, ∀ φ, (∀ b ∈ ρ, φ ≠ i b) → ∃ w, (∀ b ∈ ρ, Z (i b) w) ∧ ¬ Z φ w

/-- the pairs of vertices of two different marked facets that are in a common facet -/
def NS {W Φ : Type} (mF : M → Set A) (Z : Φ → W → Prop) (i : A → Φ) : Set (A × A) := {p | (∃ m m', m ≠ m' ∧ p.1 ∈ mF m ∧ p.2 ∈ mF m') ∧ ∃ w, Z (i p.1) w ∧ Z (i p.2) w}

variable {a0 : Basic E H → A → EV n} {mF : M → Set A} {RR : Set (Set A)} {ξ : Basic E H → M → EV n} {BB : Set (Set M)}

/-- ONE NEW POINT beyond the facets that contain both a and b -/
theorem step (y0 : Basic E H) (dis : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m') (hR : ∀ ρ ∈ RR, ∃ m, ρ ⊆ mF m) {W Φ : Type} [Fintype W] [Fintype Φ] {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W} {i : A → Φ}
    (V : Inv E H a0 mF RR ξ BB X L Z e i) {a b : A} (hab : (a, b) ∈ NS mF Z i) :
    ∃ (W' Φ' : Type) (_ : Fintype W') (_ : Fintype Φ') (X' : Basic E H → W' → EV n) (L' : Basic E H → Φ' → EV n) (Z' : Φ' → W' → Prop) (e' : M → W') (i' : A → Φ'), Inv E H a0 mF RR ξ BB X' L' Z' e' i' ∧ NS mF Z' i' ⊆ NS mF Z i ∧ (a, b) ∉ NS mF Z' i' := by
  classical
  obtain ⟨⟨m1, m2, m12, am, bm⟩, w0, wa, wb⟩ := hab
  have am : a ∈ mF m1 := am
  have bm : b ∈ mF m2 := bm
  have ne : a ≠ b := by rintro rfl; exact m12 (dis _ _ _ am bm)
  let T : Set Φ := {i a, i b}
  have onT : ∀ w, On Z T w ↔ Z (i a) w ∧ Z (i b) w := fun w => ⟨fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩, by rintro ⟨h1, h2⟩ f (rfl | rfl); exacts [h1, h2]⟩
  have mT : ∀ m, ¬ On Z T (e m) := fun m h => by
    obtain ⟨h1, h2⟩ := (onT _).1 h
    obtain ⟨a', ha', q⟩ := (V.mrk m _).1 h1
    obtain ⟨b', hb', q'⟩ := (V.mrk m _).1 h2
    rw [← V.ii q] at ha'; rw [← V.ii q'] at hb'
    exact m12 ((dis _ _ _ am ha').trans (dis _ _ _ hb' bm))
  have um : ∀ w, On Z T w → ¬ mkd e w := by rintro _ h ⟨m, rfl⟩; exact mT m h
  have nf : ∀ f, ∃ w, Z f w ∧ ¬ On Z T w := fun f => by
    by_contra k; push Not at k
    have g : ∀ c, c ∈ T → c = f := fun c hc => by
      obtain ⟨r, hr⟩ := (V.F.pol y0).kf f (L y0 c) fun w hw => (V.F.tab _ _ _).2 (k w ((V.F.tab _ _ _).1 hw) c hc)
      exact (V.F.pol y0).jf f c r hr
    exact ne (V.ii ((g _ (.inl rfl)).trans (g _ (.inr rfl)).symm))
  have : Fintype (EW Z (cN Z (mkd e) T) (cO Z (mkd e) T)) := Fintype.ofFinite _
  obtain ⟨h, C, F'⟩ := fam_cut y0 V.F (T := T) ⟨_, .inl rfl⟩ ⟨w0, um w0 ((onT _).2 ⟨wa, wb⟩), (onT _).2 ⟨wa, wb⟩⟩ nf
  refine ⟨_, _, _, _, _, _, _, _, fun a => some (i a), ⟨F', ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · rintro p ⟨p1, w, h1, h2⟩
    refine ⟨p1, ?_⟩
    rcases w with w | r
    exacts [⟨w.1, h1, h2⟩, ⟨_, h1.1, h2.1⟩]
  · rintro ⟨-, w, h1, h2⟩
    rcases w with w | r
    · have o := (onT w.1).2 ⟨h1, h2⟩
      exact w.2 ⟨o, um _ o⟩
    · have o := (onT r.1.2).2 ⟨h1.2, h2.2⟩
      exact r.2.2.1.1 ⟨o, um _ o⟩

/-- ALL PAIRS -/
theorem loop [Finite A] (y0 : Basic E H) (dis : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m') (hR : ∀ ρ ∈ RR, ∃ m, ρ ⊆ mF m) (N : ℕ) : ∀ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W) (i : A → Φ),
    Inv E H a0 mF RR ξ BB X L Z e i → (NS mF Z i).ncard ≤ N →
    ∃ (W : Type) (Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W) (i : A → Φ), Inv E H a0 mF RR ξ BB X L Z e i ∧ NS mF Z i = ∅ := by
  induction N with
  | zero => exact fun W Φ i1 i2 X L Z e i V h => ⟨W, Φ, i1, i2, X, L, Z, e, i, V, (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 h)⟩
  | succ N ih =>
    intro W Φ i1 i2 X L Z e i V h
    rcases (NS mF Z i).eq_empty_or_nonempty with q | ⟨⟨a, b⟩, hab⟩
    · exact ⟨W, Φ, i1, i2, X, L, Z, e, i, V, q⟩
    · obtain ⟨W', Φ', j1, j2, X', L', Z', e', i', V', s1, s2⟩ := step y0 dis hR V hab
      refine ih W' Φ' j1 j2 X' L' Z' e' i' V' ?_
      have := Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨s1, _, hab, s2⟩) (Set.toFinite _)
      omega

/-- BACK TO THE POLYTOPES: the hypotheses of the truncation theorem for all marked facets together, with all faces of RR closed -/
theorem back [Fintype A] (y0 : Basic E H) (hn : 4 ≤ n) [Nonempty (Σ m, mF m)] {W Φ : Type} [Fintype W] [Fintype Φ] {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W} {i : A → Φ}
    (V : Inv E H a0 mF RR ξ BB X L Z e i) (e0 : NS mF Z i = ∅) :
    FamT E H (fun y (v : Σ m, mF m) => a0 y v.2.1) {B | ∃ m, ∃ ρ ∈ RR, ρ ⊆ mF m ∧ B = Sigma.mk m '' (Subtype.val ⁻¹' ρ)} L X (fun w φ => Z φ w) (fun v => i v.2.1) ∧
      ∀ v : Σ m, mF m, Nb (fun w φ => Z φ w) (mkd fun v : Σ m, mF m => i v.2.1) (i v.2.1) := by
  have : Nonempty M := ⟨(Classical.arbitrary (Σ m, mF m)).1⟩
  have Fa : Fam (RegC E H) L X fun w φ => Z φ w := ⟨fun y => PT4.Jl.Pol.sw (V.F.pol y), fun y f w => by rw [dotProduct_comm]; exact V.F.tab y w f, V.F.lr, V.F.xr⟩
  have X0 : MFam (RegC E H) (fun y m (v : mF m) => a0 y v.1) L X (fun w φ => Z φ w) (fun m v => i v.1) :=
    MFam.of_facets Fa (fun y m v => V.iL y v.1) (fun m v v' h => Subtype.ext (V.ii h)) e (fun m φ => (V.mrk m φ).trans ⟨fun ⟨a, ha, q⟩ => ⟨⟨a, ha⟩, q⟩, fun ⟨v, q⟩ => ⟨v.1, v.2, q⟩⟩) fun w m m' v v' h h' => by
      by_contra k
      have : (v.1, v'.1) ∈ NS mF Z i := ⟨⟨m, m', k, v.2, v'.2⟩, w, h, h'⟩
      rw [e0] at this; exact this
  have pr : ∀ m, ∃ φ, ¬ MFam.mj (fun m (v : mF m) => i v.1) m φ := fun m => by
    obtain ⟨φ, hφ⟩ := (Fa.pol y0).nz (e m)
    refine ⟨φ, fun ⟨v, q⟩ => hφ.ne' ?_⟩
    exact (Fa.tab y0 (e m) φ).2 ((V.mrk m φ).2 ⟨v.1, v.2, q⟩)
  refine ⟨{ X0.famT y0 hn pr with cl := ?_ }, fun v => X0.nb y0 hn pr v⟩
  rintro B ⟨m, ρ, hρ, hm, rfl⟩ φ hφ
  by_contra k
  obtain ⟨w, w1, w2⟩ := V.cl ρ hρ φ fun b hb q => k ⟨⟨m, ⟨b, hm hb⟩⟩, ⟨⟨b, hm hb⟩, hb, rfl⟩, q⟩
  exact w2 (hφ w (by rintro _ ⟨v, hv, rfl⟩; exact w1 v.1 hv))

/-- each vertex is on a facet -/
theorem on_one {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} (P : Pol x l) (hn : 2 ≤ n) (v : W) : ∃ f, l f ⬝ᵥ x v = 0 := by
  by_contra q; push Not at q
  have a : (⊤ : Submodule ℝ (EV n)) ≤ Submodule.span ℝ {x v} := fun z _ => by
    obtain ⟨c, hc⟩ := P.kv v z fun f hf => (q f hf).elim
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have b := (Submodule.finrank_mono a).trans (finrank_span_le_card ({x v} : Set (EV n)))
  rw [Set.toFinset_singleton, Finset.card_singleton, finrank_top, Module.finrank_fin_fun] at b
  omega

/-- THE START: the polar of a regular family with marked facets f m -/
theorem start [Fintype A] {M0 Φ : Type} [Fintype Φ] [Nonempty M0] (y0 : Basic E H) (hn : 4 ≤ n) {l0 : Basic E H → Φ → EV n} {Z0 : Φ → A → Prop} (P : Fam (RegC E H) a0 l0 Z0) {mF : M0 → Set A} {f : M0 → Φ} (hf : ∀ m a, Z0 (f m) a ↔ a ∈ mF m)
    (dis : ∀ m m' a, a ∈ mF m → a ∈ mF m' → m = m') (cl0 : ∀ ρ ∈ RR, ∀ a, a ∉ ρ → ∃ g, (∀ b ∈ ρ, Z0 g b) ∧ ¬ Z0 g a) :
    ∃ BB, Inv E H a0 (fun m : Σ _ : M0, Unit => mF m.1) RR (fun y m => l0 y (f m.1)) BB l0 a0 (fun a φ => Z0 φ a) (fun m => f m.1) id := by
  have Fa : Fam (RegC E H) l0 a0 fun a φ => Z0 φ a := ⟨fun y => PT4.Jl.Pol.sw (P.pol y), fun y f w => by rw [dotProduct_comm]; exact P.tab y w f, P.lr, P.xr⟩
  have X0 : MFam (RegC E H) (fun y m (_ : Unit) => l0 y (f m)) l0 a0 (fun a φ => Z0 φ a) (fun m _ => f m) := by
    refine ⟨Fa, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun j => ⟨mF j, fun φ => ⟨fun h => ⟨(), ?_⟩, ?_⟩⟩, fun a i j _ _ h h' => dis i j a ((hf _ _).1 h) ((hf _ _).1 h')⟩
    · obtain ⟨c, hc⟩ := (P.pol y0).kf (f j) (l0 y0 φ) fun a ha => (P.tab _ _ _).2 (h a ((hf _ _).1 ((P.tab _ _ _).1 ha)))
      exact (P.pol y0).jf _ _ c hc
    · rintro ⟨-, rfl⟩ a ha; exact (hf _ _).2 ha
  have pr : ∀ j, ∃ φ, ¬ MFam.mj (fun m (_ : Unit) => f m) j φ := fun j => by
    obtain ⟨a, ha⟩ := (P.pol y0).nz (f j)
    obtain ⟨φ, hφ⟩ := on_one (P.pol y0) (by omega) a
    exact ⟨φ, fun ⟨_, q⟩ => ha.ne' (by have q : φ = f j := q; rw [← q]; exact hφ)⟩
  have : Nonempty (Σ _ : M0, Unit) := ⟨⟨Classical.arbitrary M0, ()⟩⟩
  refine ⟨_, X0.famT y0 hn pr, Function.injective_id, fun _ _ => rfl, fun m a => ?_, fun ρ hρ a ha => cl0 ρ hρ a fun h => ha a h rfl⟩
  exact (hf m.1 a).trans ⟨fun h => ⟨a, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩

end PT4.Ef
