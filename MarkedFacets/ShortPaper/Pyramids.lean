/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.PyramidRing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma 4.4 of the short paper on realization spaces (st:pyr): slack matrices of a pyramid
-/

open Module MvPolynomial PT4.GConv PT4.LocSch
open PU6 (IsPolytope IsFace ProjectivelyUnique)
open PT4.G (pyr)

namespace MarkedFacets.ShortPaper

open PT4.SlackRing

/-- the minors of size `n` of a matrix -/
def minors {R C A : Type} [CommRing A] (n : ℕ) (x : R × C → A) : Set A := {r | ∃ (a : Fin n → R) (b : Fin n → C), r = (Matrix.of fun s l => x (a s, b l)).det}

/-- the set `𝒮_P` of the normalized slack matrices for a spanning forest `T`: 0 at the incidences, 1 at the edges of `T`, positive at the other pairs, and all minors of size `d + 2` are 0 -/
def NormSlack {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Set (V × Fac v → ℝ) :=
  {m | (∀ i (Z : Fac v), i ∈ Z.1 → m (i, Z) = 0) ∧ (∀ i Z, T.Adj (.inl i) (.inr Z) → m (i, Z) = 1) ∧ (∀ i (Z : Fac v), i ∉ Z.1 → 0 < m (i, Z)) ∧ ∀ r ∈ minors (d + 1 + 1) m, r = 0}

theorem map_minor {R C A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : R × C → A) (a : Fin n → R) (b : Fin n → C) :
    f (Matrix.of fun s l => x (a s, b l)).det = (Matrix.of fun s l => f (x (a s, b l))).det := by rw [RingHom.map_det]; rfl

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- **Lemma 4.4 (pyramids).** Let `P'` be the pyramid over the polytope with the vertices `v`.
1. There is a spanning forest `T` for `P'`, and for each `T` its restriction `dF T` to the pairs of `P` is a spanning forest for `P`.
2. A matrix with the entry 0 at the incidences of `P'` and 1 at the edges of `T` is the matrix `xt' x` for exactly one `x`: this is the matrix `x` for `P` with one more row and one more column, which are 0 but for the entry 1 at their common place; and `x` has the entry 0 at the incidences of `P` and 1 at the edges of `dF T`.
3. For each such `x` the minors of size `d + 3` of `xt' x` and the minors of size `d + 2` of `x` generate the same ideal.
4. The normalized slack matrices of `P'` are the matrices `xt' m`, `m` a normalized slack matrix of `P`.
HAND PROOF. The facets of `P'` are the base, which contains all vertices but the apex, and the pyramids over the facets of `P`, which contain the apex. So the edge from the apex to the base is a component of the graph of the pairs `a ∉ g`, and the rest is the graph of `P`. This gives 1 and 2. For 3 let `I` be the ideal of the minors
of `x`. Modulo `I` all minors of size `d + 2` of `x` are 0, so all minors of size `d + 3` of `xt' x` are 0: a minor with the new row and the new column is a minor of `x` up to the sign, one with only one of them is 0, and one with none of them is a combination of minors of `x`. For the converse take the ideal of the
minors of `xt' x` in the same way: each minor of `x` is a minor of `xt' x` with the new row and column. Part 4 follows from 2 and 3 over `ℝ`; the entries at the pairs `a ∉ g` of `P'` are those of `P` and the 1.
FIDELITY. The printed lemma for the pyramid `pyr v` of the library (apex `(0, 1)`, base in the hyperplane `x_(d+1) = 0`). In part 3 the ring is any commutative ring; for the printed "matrix of the unknown entries" take the polynomial ring in the entries that are not 0 or 1. "A suitable spanning forest" is any spanning forest here. That `v` is a polytope is not used. -/
theorem lemma_pyramids :
    (∃ T, SpanForest T (graph (pyr v))) ∧ ∀ T : SimpleGraph (Option V ⊕ Fac (pyr v)), SpanForest T (graph (pyr v)) → SpanForest (dF T) (graph v) ∧
      (∀ (A : Type) [CommRing A] (y : Option V × Fac (pyr v) → A),
        ((∀ i (Z : Fac (pyr v)), i ∈ Z.1 → y (i, Z) = 0) ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → y (i, Z) = 1) →
        ∃! x : V × Fac v → A, y = xt' x ∧ (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) ∧ ∀ i Z, (dF T).Adj (.inl i) (.inr Z) → x (i, Z) = 1) ∧
      (∀ (A : Type) [CommRing A] (x : V × Fac v → A), (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) → (∀ i Z, (dF T).Adj (.inl i) (.inr Z) → x (i, Z) = 1) →
        Ideal.span (minors (d + 1 + 1 + 1) (xt' x)) = Ideal.span (minors (d + 1 + 1) x)) ∧
      NormSlack (pyr v) T = xt' '' NormSlack v (dF T) := by
  classical
  refine ⟨forest_ex _, fun T hT => ?_⟩
  -- part 2: only the first two conditions are used in `xt_rs`
  have two : ∀ (A : Type) [CommRing A] (y : Option V × Fac (pyr v) → A), (∀ i (Z : Fac (pyr v)), i ∈ Z.1 → y (i, Z) = 0) → (∀ i Z, T.Adj (.inl i) (.inr Z) → y (i, Z) = 1) → xt' (rs y) = y := by
    intro A _ y h0 h1
    funext q
    obtain ⟨i, Z⟩ := q
    by_cases hn : none ∈ Z.1
    · rcases i with _ | i
      · rw [xt_n0 _ hn, h0 _ _ hn]
      · rw [xt_s _ _ hn]; show y (some i, pf (dn Z hn)) = _; rw [pf_dn]
    · have hZ := eq_bf hn
      rcases i with _ | i
      · rw [xt_n1 _ hn, hZ, h1 _ _ (apex_edge hT)]
      · rw [xt_s0 _ _ hn, h0 _ _ (by rw [hZ]; exact mem_bf i)]
  have rs0 : ∀ (A : Type) [CommRing A] (y : Option V × Fac (pyr v) → A), (∀ i (Z : Fac (pyr v)), i ∈ Z.1 → y (i, Z) = 0) → ∀ i (Z : Fac v), i ∈ Z.1 → rs y (i, Z) = 0 := fun A _ y h0 i Z hi => h0 _ _ (some_pf.2 hi)
  have rs1 : ∀ (A : Type) [CommRing A] (y : Option V × Fac (pyr v) → A), (∀ i Z, T.Adj (.inl i) (.inr Z) → y (i, Z) = 1) → ∀ i Z, (dF T).Adj (.inl i) (.inr Z) → rs y (i, Z) = 1 := fun A _ y h1 i Z hi => h1 _ _ hi
  -- `xt' x` satisfies the first two conditions
  have xt0 : ∀ (A : Type) [CommRing A] (x : V × Fac v → A), (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) → ∀ i (Z : Fac (pyr v)), i ∈ Z.1 → xt' x (i, Z) = 0 := by
    intro A _ x h0 i Z hi
    rcases i with _ | i
    · exact xt_n0 _ hi
    · by_cases hn : none ∈ Z.1
      · rw [xt_s _ _ hn]; exact h0 _ _ hi
      · exact xt_s0 _ _ hn
  have xt1 : ∀ (A : Type) [CommRing A] (x : V × Fac v → A), (∀ i Z, (dF T).Adj (.inl i) (.inr Z) → x (i, Z) = 1) → ∀ i Z, T.Adj (.inl i) (.inr Z) → xt' x (i, Z) = 1 := by
    intro A _ x h1 i Z hi
    have hni := (graph_adj i Z).1 (hT.1 hi)
    rcases i with _ | i
    · exact xt_n1 _ hni
    · have hn : none ∈ Z.1 := by
        by_contra hn
        rw [eq_bf hn] at hni; exact hni (mem_bf i)
      rw [xt_s _ _ hn]
      refine h1 _ _ ?_
      show T.Adj (.inl (some i)) (.inr (pf (dn Z hn)))
      rwa [pf_dn]
  have three : ∀ (A : Type) [CommRing A] (x : V × Fac v → A), (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) → (∀ i Z, (dF T).Adj (.inl i) (.inr Z) → x (i, Z) = 1) →
      Ideal.span (minors (d + 1 + 1 + 1) (xt' x)) = Ideal.span (minors (d + 1 + 1) x) := by
    intro A _ x h0 h1
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨a, b, rfl⟩
      let π := Ideal.Quotient.mk (Ideal.span (minors (d + 1 + 1) x))
      have hs : Sl v (dF T) fun q => π (x q) := ⟨fun i Z hi => by show π (x (i, Z)) = 0; rw [h0 i Z hi, map_zero], fun i Z hi => by show π (x (i, Z)) = 1; rw [h1 i Z hi, map_one], fun a b => by
        rw [← map_minor π x a b]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, b, rfl⟩)⟩
      have h := (xt_sl hT.1 hs).2.2 a b
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
      rw [map_minor (Ideal.Quotient.mk (Ideal.span (minors (d + 1 + 1) x))) (xt' x) a b, ← h]
      congr 2
      funext s l
      exact xt_map π x _
    · rw [Ideal.span_le]
      rintro _ ⟨a, b, rfl⟩
      let π := Ideal.Quotient.mk (Ideal.span (minors (d + 1 + 1 + 1) (xt' x)))
      have hs : Sl (pyr v) T fun q => π (xt' x q) := ⟨fun i Z hi => by show π (xt' x (i, Z)) = 0; rw [xt0 A x h0 i Z hi, map_zero], fun i Z hi => by show π (xt' x (i, Z)) = 1; rw [xt1 A x h1 i Z hi, map_one], fun a b => by
        rw [← map_minor π (xt' x) a b]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, b, rfl⟩)⟩
      have h := (rs_sl hT hs).2.2 a b
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
      rw [map_minor (Ideal.Quotient.mk (Ideal.span (minors (d + 1 + 1 + 1) (xt' x)))) x a b, ← h]
      congr 2
      funext s l
      show π (x _) = π (rs (xt' x) _)
      rw [rs_xt]
  refine ⟨dF_span hT, fun A _ y ⟨h0, h1⟩ => ⟨rs y, ⟨(two A y h0 h1).symm, rs0 A y h0, rs1 A y h1⟩, fun x hx => by rw [hx.1, rs_xt]⟩, three, ?_⟩
  ext y
  constructor
  · rintro ⟨h0, h1, hp, hm⟩
    have e := two ℝ y h0 h1
    refine ⟨rs y, ⟨rs0 ℝ y h0, rs1 ℝ y h1, fun i Z hi => hp _ _ fun h => hi (some_pf.1 h), fun r hr => ?_⟩, e⟩
    have h2 := three ℝ (rs y) (rs0 ℝ y h0) (rs1 ℝ y h1)
    rw [e] at h2
    have h3 : Ideal.span (minors (d + 1 + 1 + 1) y) = ⊥ := Ideal.span_eq_bot.2 hm
    exact Ideal.span_eq_bot.1 (h2.symm.trans h3) r hr
  · rintro ⟨x, ⟨h0, h1, hp, hm⟩, rfl⟩
    refine ⟨xt0 ℝ x h0, xt1 ℝ x h1, fun i Z hi => ?_, Ideal.span_eq_bot.1 ((three ℝ x h0 h1).trans (Ideal.span_eq_bot.2 hm))⟩
    rcases i with _ | i
    · rw [xt_n1 _ hi]; exact one_pos
    · have hn : none ∈ Z.1 := by
        by_contra hn
        rw [eq_bf hn] at hi; exact hi (mem_bf i)
      rw [xt_s _ _ hn]; exact hp _ _ hi

end MarkedFacets.ShortPaper
