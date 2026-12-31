/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.StarFrame
public import Library.MarkedFacetSteps.StarsTable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
star_transfer. Two hosts with one table: at the first, a star, the tight sets of the vertices on h = 0 are exactly the vertex sets of the star, since each of the two lists of vectors generates the cone. So they have m - 2 elements. At the second, the forms h and p_e, e in such a set, have common zeros on a line, so they are independent. Each point of the second cone has its tight set in one of these sets. This gives independence there, and the same vertex sets. An inner point is the sum of all vertices of the host.

good_ball. Let r be a rational number with |p - p0| < r < ε. All lists p' with |p' - p0| < r are one regular family over an open basic set, so they are served: there are hosts with one table Z. The table at p0 gives the claims for p (`star_transfer`).

Definitions. `Mem`: One member of a host family: a polytope with the table Z, the marked facet h = 0 with the second facets p.

=== STATEMENTS
* star_of_vtx : a list with the vertices of a star, independent tight forms and an outer point is a star
* Mem.gen : a point of the cone {h = 0, p ≥ 0} is a sum of the vertices on h = 0
* Mem.line : The common zeros of h and the forms of p that are tight at a vertex on h = 0 are a line
* li_of_line : m - 1 forms with common zeros on a line are independent
-/

/-! # Marked facet steps: host ball

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PLM3

open PT4.Dm PT4.Fp PT4.Fdm

/-- a list with the vertices of a star, independent tight forms and an outer point is a star -/
theorem star_of_vtx {m : ℕ} {I : Type} [Fintype I] {h h0 : EV m} {p p0 : I → EV m} (S0 : Star h0 p0) (hm : 4 ≤ m)
    (pt : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → y = 0) (ind : ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ (a : ℝ) (c : I → ℝ), (∀ e, p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e, c e • p e = 0 → a = 0 ∧ ∀ e, c e = 0)
    (up : ∃ u, h ⬝ᵥ u < 0 ∧ ∀ e, 0 < p e ⬝ᵥ u) (V : ∀ W, Vtx h p W ↔ Vtx h0 p0 W) : Star h p := by
  classical
  refine ⟨pt, ind, fun e => ?_, up⟩
  -- in the first star the facets at the vertices on e have only e in common
  have sep : ∀ e', e' ≠ e → ∃ W, Vtx h0 p0 W ∧ e ∈ W ∧ e' ∉ W := fun e' he => by
    letI : Fintype {V // Vtx h0 p0 V} := Fintype.ofFinite _
    choose x hx using fun V : {V // Vtx h0 p0 V} => V.2.2
    obtain ⟨y, y1, y2, y3⟩ := S0.fac e
    have yn : ∀ e', 0 ≤ p0 e' ⬝ᵥ y := fun e' => by by_cases k : e' = e; exacts [by rw [k, y2], (y3 e' k).le]
    obtain ⟨c, c0, hc⟩ := star_gen S0 x hx y y1 yn
    by_contra k; push Not at k
    have s : ∑ V, c V * (p0 e ⬝ᵥ x V) = 0 := by have := y2; rw [hc, dotProduct_sum] at this; simpa only [dotProduct_smul, smul_eq_mul] using this
    have s' := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => mul_nonneg (c0 V) ((hx V).2.2.1 e)).1 s
    have := y3 e' he
    rw [hc, dotProduct_sum, Finset.sum_eq_zero fun V _ => ?_] at this
    · exact lt_irrefl _ this
    · rw [dotProduct_smul, smul_eq_mul]
      rcases mul_eq_zero.1 (s' V (Finset.mem_univ V)) with q | q
      · rw [q, zero_mul]
      · rw [((hx V).2.2.2 e').2 (k V.1 V.2 (((hx V).2.2.2 e).1 q)), mul_zero]
  letI : Fintype {W // Vtx h p W ∧ e ∈ W} := Fintype.ofFinite _
  choose x hx using fun W : {W // Vtx h p W ∧ e ∈ W} => W.2.1.2
  refine ⟨∑ W, x W, ?_, ?_, fun e' he => ?_⟩
  · rw [dotProduct_sum]; exact Finset.sum_eq_zero fun W _ => (hx W).2.1
  · rw [dotProduct_sum]; exact Finset.sum_eq_zero fun W _ => ((hx W).2.2.2 e).2 W.2.2
  · obtain ⟨W, h1, h2, h3⟩ := sep e' he
    rw [dotProduct_sum]
    exact Finset.sum_pos' (fun W _ => (hx W).2.2.1 e') ⟨⟨W, (V W).2 h1, h2⟩, Finset.mem_univ _, lt_of_le_of_ne ((hx _).2.2.1 e') fun q => h3 (((hx ⟨W, (V W).2 h1, h2⟩).2.2.2 e').1 q.symm)⟩

section host

variable {m : ℕ} {I S U : Type} [Fintype I] [Fintype S] [Fintype U] {h : EV m} {p : I → EV m} {x : U → EV m} {f : S → EV m} {Z : Option I ⊕ S → U → Prop}

/-- one member of a host family: a polytope with the table Z, the marked facet h = 0 with the second facets p -/
structure Mem (h : EV m) (p : I → EV m) (x : U → EV m) (f : S → EV m) (Z : Option I ⊕ S → U → Prop) : Prop where
  pol : Pol x (fct h p f)
  tab : ∀ g u, fct h p f g ⬝ᵥ x u = 0 ↔ Z g u
  phi : ∀ z, h ⬝ᵥ z = 0 → (∀ e, 0 ≤ p e ⬝ᵥ z) → ∀ σ, 0 ≤ f σ ⬝ᵥ z
  uni : ∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u

theorem Mem.x0 (M : Mem h p x f Z) (u) : x u ≠ 0 := fun k => by
  obtain ⟨l, hl⟩ := M.pol.pos; have := hl u; rw [k, dotProduct_zero] at this; exact lt_irrefl _ this

theorem Mem.pn (M : Mem h p x f Z) (e u) : 0 ≤ p e ⬝ᵥ x u := M.pol.nn (.inl (some e)) u

theorem Mem.pz (M : Mem h p x f Z) (e u) : p e ⬝ᵥ x u = 0 ↔ Z (.inl (some e)) u := M.tab (.inl (some e)) u

theorem Mem.hz (M : Mem h p x f Z) (u) : h ⬝ᵥ x u = 0 ↔ Z (.inl none) u := by
  rw [← M.tab (.inl none) u]; show _ ↔ -h ⬝ᵥ _ = 0; rw [neg_dotProduct, neg_eq_zero]

/-- a point of the cone {h = 0, p ≥ 0} is a sum of the vertices on h = 0 -/
theorem Mem.gen (M : Mem h p x f Z) {y : EV m} (h1 : h ⬝ᵥ y = 0) (h2 : ∀ e, 0 ≤ p e ⬝ᵥ y) : ∃ c : U → ℝ, (∀ u, 0 ≤ c u) ∧ y = ∑ u, c u • x u ∧ ∀ u, c u ≠ 0 → Z (.inl none) u ∧ ∀ e, p e ⬝ᵥ y = 0 → Z (.inl (some e)) u := by
  obtain ⟨c, c0, hc⟩ := M.pol.comp y (by
    rintro ((_ | e) | σ)
    · show 0 ≤ -h ⬝ᵥ y; rw [neg_dotProduct, h1, neg_zero]
    · exact h2 e
    · exact M.phi y h1 h2 σ)
  have z : ∀ g, fct h p f g ⬝ᵥ y = 0 → ∀ u, c u ≠ 0 → Z g u := fun g hg u hu => by
    rw [hc, dotProduct_sum] at hg
    simp only [dotProduct_smul, smul_eq_mul] at hg
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (c0 u) (M.pol.nn g u)).1 hg u (Finset.mem_univ u)
    exact (M.tab g u).1 ((mul_eq_zero.1 this).resolve_left hu)
  refine ⟨c, c0, hc, fun u hu => ⟨z (.inl none) (by show -h ⬝ᵥ y = 0; rw [neg_dotProduct, h1, neg_zero]) u hu, fun e he => z (.inl (some e)) he u hu⟩⟩

theorem Mem.ex (M : Mem h p x f Z) {y : EV m} (y0 : y ≠ 0) (h1 : h ⬝ᵥ y = 0) (h2 : ∀ e, 0 ≤ p e ⬝ᵥ y) : ∃ u, Z (.inl none) u ∧ ∀ e, p e ⬝ᵥ y = 0 → Z (.inl (some e)) u := by
  obtain ⟨c, -, hc, h3⟩ := M.gen h1 h2
  by_contra k; push Not at k
  refine y0 (hc.trans (Finset.sum_eq_zero fun u _ => ?_))
  by_cases q : c u = 0
  · rw [q, zero_smul]
  · obtain ⟨a, b⟩ := h3 u q; obtain ⟨e, h4, h5⟩ := k u a; exact absurd (b e h4) h5

/-- the common zeros of h and the forms of p that are tight at a vertex on h = 0 are a line -/
theorem Mem.line (M : Mem h p x f Z) {u : U} (hu : Z (.inl none) u) {z : EV m} (h1 : h ⬝ᵥ z = 0) (h2 : ∀ e, Z (.inl (some e)) u → p e ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • x u := by
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, 0 ≤ p e ⬝ᵥ (x u + t • z) := eventually_all.2 fun e => by
    by_cases k : Z (.inl (some e)) u
    · exact Eventually.of_forall fun t => by rw [dotProduct_add, (M.pz e u).2 k, dotProduct_smul, h2 e k, smul_zero, add_zero]
    · have p1 : 0 < p e ⬝ᵥ (x u + (0 : ℝ) • z) := by rw [zero_smul, add_zero]; exact lt_of_le_of_ne (M.pn e u) fun q => k ((M.pz e u).1 q.symm)
      have c : Continuous fun t : ℝ => p e ⬝ᵥ (x u + t • z) := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
      exact ((c.continuousAt.eventually (lt_mem_nhds p1)).filter_mono nhdsWithin_le_nhds).mono fun t h => h.le
  obtain ⟨t, ht, t0⟩ := (ev.and self_mem_nhdsWithin).exists
  have t0 : (0 : ℝ) < t := t0
  obtain ⟨c, -, hc, h3⟩ := M.gen (y := x u + t • z) (by rw [dotProduct_add, (M.hz u).2 hu, dotProduct_smul, h1, smul_zero, add_zero]) ht
  have on : ∀ u', c u' ≠ 0 → u' = u := fun u' k => M.uni u u' hu fun e he => (h3 u' k).2 e (by rw [dotProduct_add, (M.pz e u).2 he, dotProduct_smul, h2 e he, smul_zero, add_zero])
  rw [Finset.sum_eq_single u (fun u' _ k => by rw [not_not.1 fun q => k (on u' q), zero_smul]) (by simp)] at hc
  refine ⟨t⁻¹ * (c u - 1), ?_⟩
  rw [mul_smul, sub_smul, one_smul, ← hc, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]

theorem Mem.pt (M : Mem h p x f Z) (y : EV m) (h1 : h ⬝ᵥ y = 0) (h2 : ∀ e, p e ⬝ᵥ y = 0) : y = 0 := by
  obtain ⟨l, hl⟩ := M.pol.pos
  have k : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → 0 ≤ l ⬝ᵥ y ∧ (l ⬝ᵥ y = 0 → y = 0) := fun y h1 h2 => by
    obtain ⟨c, c0, hc, -⟩ := M.gen h1 fun e => (h2 e).ge
    have e : l ⬝ᵥ y = ∑ u, c u * (l ⬝ᵥ x u) := by rw [hc, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
    refine ⟨by rw [e]; exact Finset.sum_nonneg fun u _ => mul_nonneg (c0 u) (hl u).le, fun q => ?_⟩
    rw [e] at q
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (c0 u) (hl u).le).1 q
    rw [hc]; exact Finset.sum_eq_zero fun u hu => by rw [(mul_eq_zero.1 (this u hu)).resolve_right (hl u).ne', zero_smul]
  have a := k y h1 h2
  have b := (k (-y) (by rw [dotProduct_neg, h1, neg_zero]) fun e => by rw [dotProduct_neg, h2 e, neg_zero]).1
  rw [dotProduct_neg] at b
  exact a.2 (le_antisymm (by linarith) a.1)

/-- m - 1 forms with common zeros on a line are independent -/
theorem li_of_line {κ : Type} [Fintype κ] {g : κ → EV m} (hc : Fintype.card κ + 1 = m) {x0 : EV m} (H : ∀ z, (∀ k, g k ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • x0) : LinearIndependent ℝ g := by
  classical
  let A : Matrix κ (Fin m) ℝ := Matrix.of g
  have kr : LinearMap.ker A.mulVecLin ≤ ℝ ∙ x0 := fun z hz => by
    obtain ⟨c, rfl⟩ := H z fun k => congrFun (LinearMap.mem_ker.1 hz) k
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have a1 := (Submodule.finrank_mono kr).trans (finrank_span_le_card ({x0} : Set (EV m)))
  have a2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_fin_fun] at a2
  have a3 : A.rank = finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  have a4 : A.rank = (Set.range g).finrank ℝ := A.rank_eq_finrank_span_row
  rw [Set.toFinset_singleton, Finset.card_singleton] at a1
  refine linearIndependent_iff_card_le_finrank_span.2 ?_
  rw [← a4, a3]; omega

/-- HAND PROOF. Two hosts with one table: at the first, a star, the tight sets of the vertices on h = 0 are exactly the vertex sets of the star, since each of the two lists of vectors generates the cone. So they have m - 2 elements. At the second, the forms h and p_e, e in such a set, have common zeros on a line, so they are independent.
Each point of the second cone has its tight set in one of these sets. This gives independence there, and the same vertex sets. An inner point is the sum of all vertices of the host. -/
theorem star_transfer {h0 : EV m} {p0 : I → EV m} {x0 : U → EV m} {f0 : S → EV m} (hm : 4 ≤ m) (S0 : Star h0 p0) (M0 : Mem h0 p0 x0 f0 Z) (M : Mem h p x f Z) : Star h p ∧ ∀ W, Vtx h p W ↔ Vtx h0 p0 W := by
  classical
  let tg : U → Finset I := fun u => Finset.univ.filter fun e => Z (.inl (some e)) u
  have mt : ∀ u e, e ∈ tg u ↔ Z (.inl (some e)) u := fun u e => by simp [tg]
  letI : Fintype {V // Vtx h0 p0 V} := Fintype.ofFinite _
  choose q hq using fun V : {V // Vtx h0 p0 V} => V.2.2
  -- the tight sets at the vertices on h = 0
  have A : ∀ u, Z (.inl none) u → Vtx h0 p0 (tg u) := fun u hu => by
    have zu : h0 ⬝ᵥ x0 u = 0 := (M0.hz u).2 hu
    obtain ⟨c, c0, hc⟩ := star_gen S0 q hq (x0 u) zu fun e => M0.pn e u
    obtain ⟨V, hV⟩ : ∃ V, c V ≠ 0 := by
      by_contra k; push Not at k
      exact M0.x0 u (hc.trans (Finset.sum_eq_zero fun V _ => by rw [k V, zero_smul]))
    have s1 : tg u ⊆ V.1 := fun e he => by
      have h1 := (M0.pz e u).2 ((mt u e).1 he)
      rw [hc, dotProduct_sum] at h1
      simp only [dotProduct_smul, smul_eq_mul] at h1
      have := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => mul_nonneg (c0 V) ((hq V).2.2.1 e)).1 h1 V (Finset.mem_univ V)
      exact ((hq V).2.2.2 e).1 ((mul_eq_zero.1 this).resolve_left hV)
    obtain ⟨u', h1, h2⟩ := M0.ex (hq V).1 (hq V).2.1 (hq V).2.2.1
    have e : u' = u := M0.uni u u' hu fun e he => h2 e (((hq V).2.2.2 e).2 (s1 ((mt u e).2 he)))
    subst e
    have s2 : V.1 ⊆ tg u' := fun e he => (mt u' e).2 (h2 e (((hq V).2.2.2 e).2 he))
    rw [Finset.Subset.antisymm s1 s2]; exact V.2
  have B : ∀ (h' : EV m) (p' : I → EV m) (x' : U → EV m) (f' : S → EV m), Mem h' p' x' f' Z → ∀ W, Vtx h' p' W ↔ ∃ u, Z (.inl none) u ∧ W = tg u := fun h' p' x' f' M' W => by
    constructor
    · rintro ⟨cW, y, y0, y1, y2, y3⟩
      obtain ⟨u, h1, h2⟩ := M'.ex y0 y1 y2
      refine ⟨u, h1, Finset.eq_of_subset_of_card_le (fun e he => (mt u e).2 (h2 e ((y3 e).2 he))) ?_⟩
      have := (A u h1).1; omega
    · rintro ⟨u, h1, rfl⟩
      exact ⟨(A u h1).1, x' u, M'.x0 u, (M'.hz u).2 h1, fun e => M'.pn e u, fun e => (M'.pz e u).trans (mt u e).symm⟩
  have V : ∀ W, Vtx h p W ↔ Vtx h0 p0 W := fun W => (B h p x f M W).trans (B h0 p0 x0 f0 M0 W).symm
  refine ⟨star_of_vtx S0 hm M.pt (fun y y0 y1 y2 a c hc hs => ?_) ?_ V, V⟩
  · obtain ⟨u, h1, h2⟩ := M.ex y0 y1 y2
    have li : LinearIndependent ℝ (fam h p (tg u)) := li_of_line (by rw [fam_card]; have := (A u h1).1; omega) (x0 := x u) fun z hz => by
      obtain ⟨z1, z2⟩ := fam_z.1 hz
      exact M.line h1 z1 fun e he => z2 e ((mt u e).2 he)
    have cz : ∀ e, e ∉ tg u → c e = 0 := fun e he => hc e fun q => he ((mt u e).2 (h2 e q))
    have := Fintype.linearIndependent_iff.1 li (fun o => o.elim a fun e => c e.1) (by
      rw [Fintype.sum_option]
      show a • h + ∑ e : tg u, c e.1 • p e.1 = 0
      rw [Finset.sum_coe_sort (tg u) fun e => c e • p e, Finset.sum_subset (Finset.subset_univ _) fun e _ he => by rw [cz e he, zero_smul]]
      exact hs)
    exact ⟨this none, fun e => by
      by_cases k : e ∈ tg u
      · exact this (some ⟨e, k⟩)
      · exact cz e k⟩
  · refine ⟨∑ u, x u, ?_, fun e => ?_⟩
    · obtain ⟨u, hu⟩ := M.pol.nz (.inl none)
      have : 0 < fct h p f (.inl none) ⬝ᵥ ∑ u, x u := by rw [dotProduct_sum]; exact Finset.sum_pos' (fun u _ => M.pol.nn _ u) ⟨u, Finset.mem_univ u, hu⟩
      have k : (-h) ⬝ᵥ ∑ u, x u = -(h ⬝ᵥ ∑ u, x u) := neg_dotProduct _ _
      change 0 < (-h) ⬝ᵥ ∑ u, x u at this
      linarith
    · obtain ⟨u, hu⟩ := M.pol.nz (.inl (some e))
      show 0 < fct h p f (.inl (some e)) ⬝ᵥ ∑ u, x u
      rw [dotProduct_sum]; exact Finset.sum_pos' (fun u _ => M.pol.nn _ u) ⟨u, Finset.mem_univ u, hu⟩

end host

/-- SOURCE. Used in st:K (b) and (d): the lists σ_v(y) are at distance < ε_v from the good rational star σ_v^0; they are simple polytopes with the tight sets of σ_v^0.
HAND PROOF. Let r be a rational number with |p - p0| < r < ε. All lists p' with |p' - p0| < r are one regular family over an open basic set, so they are served: there are hosts with one table Z. The table at p0 gives the claims for p (`star_transfer`).
FIDELITY. h0 and p0 are rational, as σ_v^0 is; ε is any number for the good star in the sense of the paper (`GoodWith`). So the condition 8κ < ε_v alone gives stars with the vertices of σ_v^0. -/
theorem good_ball {m : ℕ} {I : Type} [Fintype I] (hm : 4 ≤ m) {h0 : EV m} {p0 : I → EV m} (qh : ∀ a, ∃ q : ℚ, (q : ℝ) = h0 a) (qp : ∀ e a, ∃ q : ℚ, (q : ℝ) = p0 e a) {ε : ℝ} (G : GoodWith ε h0 p0)
    {p : I → EV m} (hp : ∀ e a, |p e a - p0 e a| < ε) : Star h0 p ∧ ∀ W, Vtx h0 p W ↔ Vtx h0 p0 W := by
  classical
  obtain ⟨S0, ε0, H⟩ := G
  choose qh' hqh using qh
  choose qp' hqp using qp
  obtain ⟨r, r0, r1, r2⟩ : ∃ r : ℚ, (0 : ℝ) < r ∧ (r : ℝ) < ε ∧ ∀ e a, |p e a - p0 e a| < r := by
    have ev : ∀ᶠ t : ℝ in 𝓝[<] ε, 0 < t ∧ ∀ e a, |p e a - p0 e a| < t :=
      ((lt_mem_nhds ε0).and (eventually_all.2 fun e => eventually_all.2 fun a => lt_mem_nhds (hp e a))).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := ε)).1 ev
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show l < ε from hl)
    have := hs ⟨h1, h2⟩
    exact ⟨r, this.1, h2, this.2⟩
  let H0 : Finset (MvPolynomial (I × Fin m) ℚ) := Finset.univ.image fun s : (I × Fin m) × Bool => if s.2 then MvPolynomial.C r - (MvPolynomial.X s.1 - MvPolynomial.C (qp' s.1.1 s.1.2)) else MvPolynomial.C r + (MvPolynomial.X s.1 - MvPolynomial.C (qp' s.1.1 s.1.2))
  have mb : ∀ y : I × Fin m → ℝ, y ∈ Basic ∅ H0 ↔ ∀ e a, |y (e, a) - p0 e a| < r := fun y => by
    constructor
    · intro h e a
      have h1 := h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((e, a), true)))
      have h2 := h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((e, a), false)))
      simp [ev, hqp] at h1 h2
      rw [abs_lt]; constructor <;> linarith
    · intro h
      refine ⟨by simp, fun g hg => ?_⟩
      obtain ⟨⟨⟨e, a⟩, b⟩, -, rfl⟩ := Finset.mem_image.1 hg
      have := abs_lt.1 (h e a)
      cases b <;> simp [ev, hqp] <;> linarith [this.1, this.2]
  let y0 : Basic (∅ : Finset (MvPolynomial (I × Fin m) ℚ)) H0 := ⟨fun s => p0 s.1 s.2, (mb _).2 fun e a => by rw [sub_self, abs_zero]; exact r0⟩
  let y1 : Basic (∅ : Finset (MvPolynomial (I × Fin m) ℚ)) H0 := ⟨fun s => p s.1 s.2, (mb _).2 r2⟩
  obtain ⟨U, S, iU, iS, x, f, Z, -, h1, h2, h3, h4, -⟩ := H (I × Fin m) ∅ H0 ⟨y0.1, y0.2⟩ 0 (fun _ => h0) (fun y e a => y.1 (e, a)) (fun a => by rw [← hqh a]; exact Reg.const _) (fun e a => Reg.coord (e, a)) (fun y a => by rw [sub_self, abs_zero]; exact ε0) fun y e a => ((mb y.1).1 y.2 e a).trans r1
  exact star_transfer (Z := Z) (x0 := x y0) (f0 := f y0) (x := x y1) (f := f y1) hm S0 ⟨h1 y0, h2 y0, h3 y0, h4⟩ ⟨h1 y1, h2 y1, h3 y1, h4⟩

end PLM3
