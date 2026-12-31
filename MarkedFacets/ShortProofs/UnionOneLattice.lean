/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.GluedLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. J_y is the union of K_y and of all the hosts R_v(y). It is a d-polytope. Its vertices are those of K_y and of all R_v(y); its facets are
the bottom, one facet M_p for each p ∈ ⋃ I_v, and the facets q_k = 0 of all R_v(y). The incidences are as listed, so the face lattice does not depend
on y.

By Step 4.f and the prism, the bottom and the forms in ⋃ I_v define exactly the facets of K_y other than the P_v. By the conditions (H1), (H2) on the
hosts, R_v ⊆ U_v, and P_v is a facet of R_v. So all listed forms are non-negative on K_y and on the hosts for the forms in I_v, and they are strictly
positive on R_v for the forms outside I_v, by Step 4.f(c). It remains to look at a further facet q = 0 of a host R_v.

One segment through the wall (`hidden_pos`). Let x be a relatively interior point of the facet q = 0 of R_v, and let z ∈ J_y be outside R_v. By Step
4.f(c) h_v(z) > 0. We have h_v(x) < 0, and each p ∈ I_v is positive at x. So the segment [x, z] crosses h_v = 0 at a point where all p ∈ I_v are
positive, that is in the relative interior of P_v. The facets q = 0 and P_v of R_v are different, so q > 0 at this point. As q(x) = 0, this gives q(z)
> 0. So q ≥ 0 on all of J_y, and q > 0 on J_y outside R_v.

Conversely let a point satisfy all listed inequalities. If h_v ≤ 0 at the point for some v, then it satisfies all inequalities of R_v, so it is in
R_v. If all h_v are positive, it satisfies all inequalities of K_y, so it is in K_y. So J_y is the polyhedron of the listed inequalities. It is convex
and compact, and each listed inequality gives a facet, because the facet contains a facet of one of the pieces.

Vertices. Each vertex of J_y is a vertex of a piece that contains it. A vertex of a piece that is on no P_v has a neighbourhood in J_y that lies in
that piece, so it is a vertex of J_y. Let a be a vertex of some P_v, and let a segment in J_y have a in its interior (`wall_vertex`). The forms p ∈
I_v that are 0 at a are 0 on the whole segment, and one half of the segment lies in R_v. By (H2) the facets of R_v given by these p meet in the point
a only. So the segment is the point a, and a is a vertex.

Incidences. For the vertices of K_y they are those of Step 4.f, for those of the hosts they are those of (H1), and the vertices on P_v are matched by
the set of the incident forms of I_v. None of this depends on y. The vertex sets of the facets determine the face lattice.

=== STATEMENTS
* union_one_lattice : for the data `Gluing` of the construction (the prism, the cuts, the small ε, the hosts with (H1) to (H3)), D > 0 and each y,
  `JAt` holds: J_y is a polytope with the listed vertices and facets, each once; it is the union of K_y and the hosts; the incidences are given by one
  table without y; R_v ∩ {h_v = 0} = P_v; each vertex of a P_v is a vertex of R_v; and the facet q_k = 0 of R_v keeps its vertices. This is the
  statement of the paper. Differences in form: all bodies are cones in R^(D+2), D = d - 1; the data of the construction are the hypothesis `Gluing`,
  and the library proves separately that such data exist for each regular family over a closed non-empty S in dimension at least 3. No other
  hypothesis.
-/

open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PT4Fin PT4.Sm2

set_option linter.unusedSectionVars false

namespace MarkedFacetsShort.UnionOneLattice

section one

variable {μ : ℕ} {I U S : Type} [Fintype I] [Fintype U] [Fintype S] {h : EV μ} {p : I → EV μ} {s : S → EV μ} {x : U → EV μ}

/-- a form that is ≥ 0 at the vertices of a facet and 0 at an interior point of this facet belongs to the facet -/
theorem inner_pos (R : Pol x (fct h p s)) (σ : S) {g : Option I ⊕ S} (hg : g ≠ .inr σ) [DecidablePred fun u => s σ ⬝ᵥ x u = 0] : 0 < fct h p s g ⬝ᵥ ∑ u ∈ Finset.univ.filter (fun u => s σ ⬝ᵥ x u = 0), x u := by
  have n : ∀ u ∈ Finset.univ.filter (fun u => s σ ⬝ᵥ x u = 0), 0 ≤ fct h p s g ⬝ᵥ x u := fun u _ => R.nn g u
  rw [dotProduct_sum]
  refine lt_of_le_of_ne (Finset.sum_nonneg n) fun e => ?_
  obtain ⟨c, hc⟩ := R.kf (.inr σ) (fct h p s g) fun u hu => (Finset.sum_eq_zero_iff_of_nonneg n).1 e.symm u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
  exact hg (R.jf (.inr σ) g c hc)

/-- ONE SEGMENT. X is relatively interior to the further facet q = 0 of R_v, and h(z) > 0. The segment [X, z] crosses h = 0 at a point of the relative interior of P_v, where q > 0 because the facets are distinct. So q(z) > 0. -/
theorem hidden_pos (R : Pol x (fct h p s)) (hf : ∀ y, h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ σ, 0 ≤ s σ ⬝ᵥ y) (σ : S) {z : EV μ} (hz : 0 < h ⬝ᵥ z) (hp : ∀ e, 0 ≤ p e ⬝ᵥ z) : 0 < s σ ⬝ᵥ z := by
  classical
  set X : EV μ := ∑ u ∈ Finset.univ.filter (fun u => s σ ⬝ᵥ x u = 0), x u with hX
  have X1 : h ⬝ᵥ X < 0 := by
    have : 0 < (-h) ⬝ᵥ X := inner_pos R σ (g := .inl none) (by simp)
    rw [neg_dotProduct] at this; linarith
  have X2 : ∀ e, 0 < p e ⬝ᵥ X := fun e => inner_pos R σ (g := .inl (some e)) (by simp)
  have X3 : s σ ⬝ᵥ X = 0 := by rw [hX, dotProduct_sum]; exact Finset.sum_eq_zero fun u hu => (Finset.mem_filter.1 hu).2
  -- the point of the segment on the wall
  let m : EV μ := (h ⬝ᵥ z) • X + (-(h ⬝ᵥ X)) • z
  have mv : ∀ g : EV μ, g ⬝ᵥ m = (h ⬝ᵥ z) * (g ⬝ᵥ X) + (-(h ⬝ᵥ X)) * (g ⬝ᵥ z) := fun g => by simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have m1 : h ⬝ᵥ m = 0 := by rw [mv]; ring
  have m2 : ∀ e, 0 < p e ⬝ᵥ m := fun e => by rw [mv]; exact add_pos_of_pos_of_nonneg (mul_pos hz (X2 e)) (mul_nonneg (by linarith) (hp e))
  have m3 : 0 < s σ ⬝ᵥ m := by
    refine lt_of_le_of_ne (hf m m1 (fun e => (m2 e).le) σ) fun e0 => ?_
    obtain ⟨c, hc⟩ := R.kf (.inl none) (s σ) (fun w hw => by
      have hw' : h ⬝ᵥ x w = 0 := by have : (-h) ⬝ᵥ x w = 0 := hw; rw [neg_dotProduct] at this; linarith
      obtain ⟨ε, ε0, he⟩ := small (fun e => p e ⬝ᵥ m) (fun e => -(p e ⬝ᵥ x w)) fun e => ⟨(m2 e).le, fun q => absurd q (m2 e).ne'⟩
      have h1 := hf (m - ε • x w) (by rw [dotProduct_sub, dotProduct_smul, m1, hw']; simp) (fun e => by
        have := he e
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith) σ
      rw [dotProduct_sub, dotProduct_smul, ← e0, smul_eq_mul, zero_sub] at h1
      have h2 : 0 ≤ s σ ⬝ᵥ x w := R.nn (.inr σ) w
      have h3 := mul_nonneg ε0.le h2
      exact (mul_eq_zero.1 (by linarith : ε * (s σ ⬝ᵥ x w) = 0)).resolve_left ε0.ne')
    exact absurd (R.jf (.inl none) (.inr σ) c hc) (by simp)
  rw [mv, X3, mul_zero, zero_add] at m3
  exact pos_of_mul_pos_right m3 (by linarith)

/-- A VERTEX OF THE WALL. The incident I_v-facets of the vertex a of P_v meet R_v only at a. One half of a segment with a inside lies in R_v, so in this intersection; so the segment is the point a. -/
theorem wall_vertex (R : Pol x (fct h p s)) {w : U} (hw : h ⬝ᵥ x w = 0) (uni : ∀ u', (∀ e, p e ⬝ᵥ x w = 0 → p e ⬝ᵥ x u' = 0) → u' = w) {y : EV μ}
    (hy : ∀ e, p e ⬝ᵥ x w = 0 → p e ⬝ᵥ y = 0) (hs : ∀ σ, s σ ⬝ᵥ x w = 0 → s σ ⬝ᵥ y = 0) : ∃ c : ℝ, y = c • x w := by
  classical
  -- the half with h ≤ 0
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, t ≠ 0 ∧ h ⬝ᵥ (t • y) ≤ 0 := by
    rcases le_total (h ⬝ᵥ y) 0 with q | q
    · exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_smul, dotProduct_neg]; linarith⟩
  obtain ⟨ε, ε0, he⟩ := small (κ := I ⊕ S) (Sum.elim (fun e => p e ⬝ᵥ x w) fun σ => s σ ⬝ᵥ x w) (Sum.elim (fun e => p e ⬝ᵥ (t • y)) fun σ => s σ ⬝ᵥ (t • y)) (by
    rintro (e | σ)
    · exact ⟨R.nn (.inl (some e)) w, fun q => by show 0 ≤ p e ⬝ᵥ (t • y); rw [dotProduct_smul, hy e q, smul_zero]⟩
    · exact ⟨R.nn (.inr σ) w, fun q => by show 0 ≤ s σ ⬝ᵥ (t • y); rw [dotProduct_smul, hs σ q, smul_zero]⟩)
  have zv : ∀ g : EV μ, g ⬝ᵥ (x w + ε • (t • y)) = g ⬝ᵥ x w + ε * (g ⬝ᵥ (t • y)) := fun g => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  obtain ⟨c, c0, hc⟩ := R.comp (x w + ε • (t • y)) (by
    rintro ((_ | e) | σ)
    · show 0 ≤ (-h) ⬝ᵥ _
      rw [neg_dotProduct, zv, hw]; have := mul_nonneg ε0.le (neg_nonneg.2 ht); linarith
    · have := he (.inl e); simp only [Sum.elim_inl] at this
      show 0 ≤ p e ⬝ᵥ _; rw [zv]; linarith
    · have := he (.inr σ); simp only [Sum.elim_inr] at this
      show 0 ≤ s σ ⬝ᵥ _; rw [zv]; linarith)
  -- the point is in the intersection of the incident facets, so it is a multiple of x w
  have on : ∀ u, u ≠ w → c u = 0 := fun u hu => by
    by_contra cu
    refine hu (uni u fun e q => ?_)
    have h1 : p e ⬝ᵥ (x w + ε • (t • y)) = 0 := by rw [zv, q, dotProduct_smul, hy e q]; simp
    rw [hc, dotProduct_sum] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 u) (R.nn (.inl (some e)) u)).1 h1 u (Finset.mem_univ u)
    rw [dotProduct_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left cu
  rw [Finset.sum_eq_single w (fun u _ hu => by rw [on u hu, zero_smul]) fun q => absurd (Finset.mem_univ w) q] at hc
  refine ⟨(ε * t)⁻¹ * (c w - 1), ?_⟩
  have h3 : (ε * t) • y = (c w - 1) • x w := by rw [sub_smul, one_smul, ← hc, mul_smul]; abel
  rw [mul_smul, ← h3, inv_smul_smul₀ (mul_ne_zero ε0.ne' t0)]

end one

section glue

variable {D : ℕ} {K : Type} {P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I]

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

variable {A : K → P → (EV (D + 2))} {h : K → G → (EV (D + 2))} {f : K → B → (EV (D + 2))} {r : G → I → P} {p0 : P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → (EV (D + 2))} {s : ∀ v, K → S v → (EV (D + 2))} {Z : ∀ v, Option I ⊕ S v → U v → Prop}

variable (HH : Hst A h r x s Z)

include HH

/-- a further facet of R_v is positive on the rest of J_y -/
theorem beyond (v j σ) {q : (EV (D + 2))} (h1 : ∀ p, 0 ≤ A j p ⬝ᵥ q) (h2 : 0 < h j v ⬝ᵥ q) : 0 < s v j σ ⬝ᵥ q :=
  hidden_pos (HH.pol v j) (HH.phi v j) σ h2 fun _ => h1 _

variable (GG : Geo A h f r p0 Zf adj)

include GG

theorem J_nn (j F V) : 0 ≤ HF A s j F ⬝ᵥ XV f x j V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).1
  · exact x_A HH GG v' j u p
  · exact (beyond HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).le
  · by_cases e : v = v'
    · subst e; exact (HH.pol v j).nn (.inr σ) u
    · exact (beyond HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).le

theorem J_tab (j F V) : HF A s j F ⬝ᵥ XV f x j V = 0 ↔ Tb r Zf Z F V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).2
  · show A j p ⬝ᵥ x v' j u = 0 ↔ ∃ i, r v' i = p ∧ Z v' (.inl (some i)) u
    constructor
    · intro e
      by_contra hc
      push Not at hc
      by_cases q : ∃ i, r v' i = p
      · obtain ⟨i, rfl⟩ := q
        exact hc i rfl ((HH.tab v' j (.inl (some i)) u).1 e)
      · push Not at q; exact ((x_far HH GG v' j u).1 p q).ne' e
    · rintro ⟨i, rfl, hi⟩; exact (HH.tab v' j (.inl (some i)) u).2 hi
  · exact iff_of_false (beyond HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).ne' id
  · show s v j σ ⬝ᵥ x v' j u = 0 ↔ ∃ u0 : U v, (⟨v', u⟩ : Σ v, U v) = ⟨v, u0⟩ ∧ Z v (.inr σ) u0
    by_cases e : v = v'
    · subst e
      constructor
      · intro q; exact ⟨u, rfl, (HH.tab v j (.inr σ) u).1 q⟩
      · rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact (HH.tab v j (.inr σ) u).2 hu
    · refine iff_of_false (beyond HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).ne' ?_
      rintro ⟨u0, q, -⟩; exact e (congrArg Sigma.fst q).symm

/-- the double description of J_y -/
theorem J_pol (j : K) : Pol (XV f x j) (HF A s j) := by
  classical
  obtain ⟨l, hl⟩ := GG.ln j
  obtain ⟨v1, -, -⟩ := GG.edge
  have fne : ∀ b, f j b ≠ 0 := fun b e => by have := GG.fh j v1 b; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have lp : ∀ V, 0 < l ⬝ᵥ XV f x j V := by
    rintro (b | ⟨v, u⟩)
    · exact hl _ (fne b) fun p => (GG.fn j p b).1
    · exact hl _ (x_ne HH v j u) fun p => x_A HH GG v j u p
  -- the forms at a corner
  have live : ∀ F : P ⊕ (Σ v, S v), F = .inl p0 ∨ ∃ v g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ F = nmF r p0 v g := by
    rintro (p | ⟨v, σ⟩)
    · by_cases q : p = p0
      · exact .inl (congrArg _ q)
      · obtain ⟨v, i, rfl⟩ := GG.cov p q; exact .inr ⟨v, .inl (some i), rfl, rfl⟩
    · exact .inr ⟨v, .inr σ, rfl, rfl⟩
  have off : ∀ (F : P ⊕ (Σ v, S v)) v u, HF A s j F ⬝ᵥ x v j u = 0 → ∃ g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ F = nmF r p0 v g := by
    rintro (p | ⟨v', σ⟩) v u e
    · obtain ⟨i, rfl, -⟩ := (J_tab HH GG j (.inl p) (.inr ⟨v, u⟩)).1 e
      exact ⟨.inl (some i), rfl, rfl⟩
    · obtain ⟨u0, q, -⟩ := (J_tab HH GG j (.inr ⟨v', σ⟩) (.inr ⟨v, u⟩)).1 e
      obtain rfl : v = v' := congrArg Sigma.fst q
      exact ⟨.inr σ, rfl, rfl⟩
  have nz : ∀ F, ∃ V, 0 < HF A s j F ⬝ᵥ XV f x j V := by
    intro F
    rcases live F with rfl | ⟨v, g, e, -⟩
    · obtain ⟨u, -⟩ := (HH.pol v1 j).nz (.inl none)
      exact ⟨.inr ⟨v1, u⟩, (x_far HH GG v1 j u).1 p0 fun i => GG.unc v1 i⟩
    · obtain ⟨u, hu⟩ := (HH.pol v j).nz g
      exact ⟨.inr ⟨v, u⟩, by rw [e]; exact hu⟩
  refine ⟨J_nn HH GG j, ⟨l, lp⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · -- kv
    rintro (b | ⟨v, u⟩) y hy
    · exact GG.fk j b y fun v i hz => hy (.inl (r v i)) ((GG.fn j _ b).2.2 hz)
    · by_cases e : h j v ⬝ᵥ x v j u = 0
      · refine wall_vertex (HH.pol v j) e (fun u' hu' => ?_) (fun i q => hy (.inl (r v i)) q) fun σ q => hy (.inr ⟨v, σ⟩) q
        refine HH.uni v u u' ((HH.tab v j (.inl none) u).1 (by show (-h j v) ⬝ᵥ _ = 0; rw [neg_dotProduct, e, neg_zero])) fun i hi => ?_
        exact (HH.tab v j (.inl (some i)) u').1 (hu' i ((HH.tab v j (.inl (some i)) u).2 hi))
      · refine (HH.pol v j).kv u y ?_
        rintro ((_ | i) | σ) q
        · exfalso
          have q' : (-h j v) ⬝ᵥ x v j u = 0 := q
          rw [neg_dotProduct] at q'; exact e (by linarith)
        · exact hy (.inl (r v i)) q
        · exact hy (.inr ⟨v, σ⟩) q
  · -- kf
    intro F y hy
    rcases live F with rfl | ⟨v, g, e, -⟩
    · exact GG.k0 j y fun b => hy (.inl b) ((GG.fn j p0 b).2.2 (GG.z0 b))
    · rw [e]
      exact (HH.pol v j).kf g y fun u hu => hy (.inr ⟨v, u⟩) (by rw [e]; exact hu)
  · -- iv
    intro V V' c hc
    have cp : 0 < c := by
      have := lp V'
      rw [hc, dotProduct_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_left this (lp V).le
    rcases V with b | ⟨v, u⟩ <;> rcases V' with b' | ⟨v', u'⟩
    · refine congrArg _ (GG.fi b b' fun p hp => (GG.fn j p b').2.1 ?_)
      have hc' : f j b' = c • f j b := hc
      rw [hc', dotProduct_smul, (GG.fn j p b).2.2 hp, smul_zero]
    · exfalso
      have hc' : x v' j u' = c • f j b := hc
      have h1 := x_h HH v' j u'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_pos cp (GG.fh j v' b); linarith
    · exfalso
      have hc' : f j b' = c • x v j u := hc
      have h1 := GG.fh j v b'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
    · have hc' : x v' j u' = c • x v j u := hc
      by_cases e : v = v'
      · subst e; rw [(HH.pol v j).iv u u' c hc']
      · exfalso
        have h1 := (x_far HH GG v' j u').2 v e
        rw [hc', dotProduct_smul, smul_eq_mul] at h1
        have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
  · -- jf
    intro F F' c hc
    rcases live F with rfl | ⟨v, g, e, e'⟩
    · rcases live F' with rfl | ⟨v, g, e, e'⟩
      · rfl
      · exfalso
        obtain ⟨u, hu⟩ := fac_zero HH v j g
        rw [← e, hc, smul_dotProduct, smul_eq_mul] at hu
        have h1 : 0 < HF A s j (.inl p0) ⬝ᵥ x v j u := (x_far HH GG v j u).1 p0 fun i => GG.unc v i
        have c0 := (mul_eq_zero.1 hu).resolve_right h1.ne'
        obtain ⟨V, hV⟩ := nz F'
        rw [hc, c0, zero_smul, zero_dotProduct] at hV; exact lt_irrefl _ hV
    · obtain ⟨u, hu⟩ := fac_zero HH v j g
      obtain ⟨g', e1, e2⟩ := off F' v u (by rw [hc, smul_dotProduct, e, hu, smul_zero])
      have := (HH.pol v j).jf g g' c (by rw [← e1, hc, e])
      rw [e2, e', this]
  · -- comp
    intro y hy
    by_cases hv : ∀ v, 0 ≤ h j v ⬝ᵥ y
    · obtain ⟨c, z, c0, hz, e⟩ := GG.k1 j y (fun p => hy (.inl p)) hv
      choose d d0 hd using fun v => (HH.pol v j).comp (z v) (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ z v; rw [neg_dotProduct, (hz v).1, neg_zero]
        · exact (hz v).2 i
        · exact HH.phi v j _ (hz v).1 (hz v).2 σ)
      refine ⟨Sum.elim c fun q => d q.1 q.2, ?_, ?_⟩
      · rintro (b | ⟨v, u⟩); exacts [c0 b, d0 v u]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, e]
        congr 1
        exact Finset.sum_congr rfl fun v _ => hd v
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨d, d0, hd⟩ := (HH.pol v j).comp y (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ y; rw [neg_dotProduct]; linarith
        · exact hy (.inl (r v i))
        · exact hy (.inr ⟨v, σ⟩))
      refine ⟨Sum.elim (fun _ => 0) fun q => if e : q.1 = v then d (e ▸ q.2) else 0, ?_, ?_⟩
      · rintro (b | ⟨v', u⟩)
        · exact le_rfl
        · simp only [Sum.elim_inr]; split_ifs with e
          exacts [d0 _, le_rfl]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single v]
        · simp only [Sum.elim_inl, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr, dite_true]
          exact hd
        · intro v' _ hne
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [Sum.elim_inr, dite_eq_right hne, zero_smul]
        · intro q; exact absurd (Finset.mem_univ v) q

end glue

section main

variable {μ : Type} [Fintype μ] {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}
variable [Nonempty G]

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem union_one_lattice (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (y : Basic E0 H0) : JAt C T Hy phy sy fy ty ε κ ω wy xh sh Z y := by
  classical
  have GG := Q.geo hD
  have HH := Q.HH
  have tb := J_tab HH GG y
  have fr := fun v z (z0 : z ≠ 0) h1 h2 => far (Q.P y) v z z0 h1 h2
  refine ⟨J_pol HH GG y, fun z => ⟨fun h => ?_, ?_⟩, tb, fun v z => ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.le, h.2⟩, HH.phi v y z h.1 h.2⟩, h.1⟩⟩, fun v W z cW z0 h1 h2 h3 => ?_, fun v k V h => ?_⟩
  · by_cases k : ∀ v, 0 ≤ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z
    · left; rintro (p | v); exacts [h (.inl p), k v]
    · right; push Not at k; obtain ⟨v, hv⟩ := k
      exact ⟨v, ⟨hv.le, fun i => h (.inl _)⟩, fun k => h (.inr ⟨v, k⟩)⟩
  · by_cases z0 : z = 0
    · intro _ F; rw [z0, dotProduct_zero]
    rintro (h | ⟨v, ⟨h1, h2⟩, h3⟩)
    · rintro (p | ⟨v, k⟩)
      · exact h (.inl p)
      · rcases (h (.inr v)).lt_or_eq with q | q
        · exact (beyond HH v y k (fun p => h (.inl p)) q).le
        · exact HH.phi v y z q.symm (fun i => h (.inl _)) k
    · obtain ⟨-, a1, a2⟩ := fr v z z0 h1 h2
      have a3 : ∀ p, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) p ⬝ᵥ z := fun p => by
        by_cases k : ∃ i, rrR C v i = p
        · obtain ⟨i, rfl⟩ := k; exact h2 i
        · push Not at k; exact (a1 p k).le
      rintro (p | ⟨v', k⟩)
      · exact a3 p
      · by_cases e : v' = v
        · subst e; exact h3 k
        · exact (beyond HH v' y k a3 (a2 v' e)).le
  · obtain ⟨c, c0, hc⟩ := (HH.pol v y).comp z (by
      rintro ((_ | i) | k)
      · show 0 ≤ (-cap C (Hy y) (sy y) ω (ε y) v) ⬝ᵥ z; rw [neg_dotProduct, h1, neg_zero]
      · exact h2 i
      · exact HH.phi v y z h1 h2 k)
    obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra k; push Not at k; exact z0 (by rw [hc]; exact Finset.sum_eq_zero fun a _ => by rw [k a, zero_smul])
    have van : ∀ g : EV (D + 2), (∀ a, 0 ≤ g ⬝ᵥ xh v y a) → g ⬝ᵥ z = 0 → g ⬝ᵥ xh v y a = 0 := fun g hg h => by
      rw [hc, dotProduct_sum] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 a) (hg a)).1 h a (Finset.mem_univ a)
      rw [dotProduct_smul, smul_eq_mul] at this; exact (mul_eq_zero.1 this).resolve_left ha
    have b1 : cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ xh v y a = 0 := by
      have := van (-cap C (Hy y) (sy y) ω (ε y) v) (fun a => (HH.pol v y).nn (.inl none) a) (by rw [neg_dotProduct, h1, neg_zero])
      rwa [neg_dotProduct, neg_eq_zero] at this
    obtain ⟨d, hd⟩ := star_line (Q.st y v) (V := W) (by omega) (x_ne HH v y a) ⟨b1, fun i => (HH.pol v y).nn (.inl (some i)) a, fun i hi => van _ (fun a => (HH.pol v y).nn (.inl (some i)) a) ((h3 i).2 hi)⟩ h1 fun i hi => (h3 i).2 hi
    refine ⟨a, d, ?_, hd⟩
    have p1 := (fr v z z0 h1.le h2).1
    have p2 := (fr v _ (x_ne HH v y a) (x_h HH v y a) (x_r HH v y a)).1
    rw [hd, dotProduct_smul, smul_eq_mul] at p1
    exact pos_of_mul_pos_left p1 p2.le
  · rcases V with b | ⟨v', a⟩
    · exact absurd ((tb _ _).1 h) id
    · obtain ⟨a', e, ha⟩ := (tb _ _).1 h
      exact ⟨a', congrArg Sum.inr e, ha⟩

end main

end MarkedFacetsShort.UnionOneLattice
