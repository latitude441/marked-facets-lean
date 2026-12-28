/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MarkedFacetSteps.Preparation

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. X_y is a regular family of d-polytopes over S with one lattice, d = D + 1 ≥ 4, with pairwise disjoint marked facets; 𝒜 is the set of the
faces of the marked facets, and |𝒜| their union. After adding vertices that are regular in y: (i) for each proper face τ of X_y the set τ ∩ |𝒜| is
empty or one face in 𝒜; (ii) the vertices outside |𝒜| and the edges between them form a connected graph with at least one edge.

The new vertices. Take the original proper faces τ ∉ 𝒜 that have at least two vertices, in the order of decreasing size, and add for each one the
point w_τ = b_τ + ε (b_τ - b_X), where b_τ and b_X are the means of the vertices of the current τ and the current polytope, and 1/ε = 1 + Σ
n_H(b_X)/n_H(b_τ), the sum over all current facets H that do not contain τ, with their forms n_H (`wt`, `eps`). This is regular in y (`wt_reg`). For H
⊇ τ we get n_H(w_τ) = -ε n_H(b_X) < 0. For the other H we have ε n_H(b_X) < n_H(b_τ), so n_H(w_τ) > 0 (`wt_sg`). So exactly the facets that contain τ
disappear, and the new facets are the pyramids with apex w_τ over the ridges between a facet that contains τ and one that does not (`step`). This rule
does not depend on y, so the new family has one lattice.

The facets at the end. When τ is processed, all larger unmarked faces are done. So a facet G ⊇ τ has as its original vertices, its base, exactly those
of τ. A ridge of G that does not contain τ contains all apices of G, and its base is a facet of τ. So the new facet has a smaller base and one more
apex, and it is a pyramid over the rest from each of its apices. At the end the base of each facet is a face in 𝒜, or one vertex, or empty, and each
facet is the join of its base and a simplex of new vertices (`Pre.adj`).

(i) A facet that contains a vertex of the marked facet F has a base in F, so its marked vertices are all in F. So for a proper face τ that meets |𝒜|
in F we have τ ∩ |𝒜| = τ ∩ F, and this is a face of F.

(ii) An edge. An original vertex is on at least d ≥ 4 original facets, and at most one of them is marked. The others give different new vertices, so
there are at least two unmarked vertices. As the graph is connected (next paragraph), it has an edge.

Connectedness. If there is no marked facet, the graph is the graph of a polytope. In general the boundary of X_y without |𝒜| is connected, because |𝒜|
is a union of disjoint compact contractible sets in a sphere of dimension D ≥ 3 (Alexander duality). By (i) each proper face is the join of a face in
𝒜, or of nothing, and a simplex of unmarked vertices. On each join divide the weights of the unmarked vertices by their sum. These projections agree
on common faces, and straight segments deform the boundary without |𝒜| onto the subcomplex of the unmarked vertices. So this subcomplex is connected,
and so is its graph.

=== STATEMENTS
* Pr.st_prep : for D ≥ 3, any non-empty basic set S, a regular family of polytopes in R^(D+1) with one lattice and a set of pairwise disjoint marked
  facets, there are a regular family X_y with one table that has the vertices of the given family and finitely many more, in which the marked facets
  and their faces stay, and which satisfies (i) and (ii) (the structure `Prepared` of the library). This is the statement of the paper. Differences: S
  need not be closed. The connectedness in (ii) comes here from a lemma of the library, a graph argument for marked faces such that each facet meets
  one of them at most, and not from Alexander duality. No hypothesis is added.
* Pr.st_prep_alexander : the same statement with the proof of the text in this point also. It has one named hypothesis, `AlexanderConn`: the
  complement in the sphere S^m, m ≥ 2, of finitely many disjoint subsets that are homeomorphic to non-empty compact convex sets is connected. This is
  Hatcher, Algebraic Topology, Corollary 3.45, in degree 0. The hypothesis is not proved here, and `Pr.st_prep` does not use it. In place of the
  deformation retraction of the text this proof uses two closed sets: if the unmarked vertices fell into two parts without an edge between them, the
  joins would split the boundary without |𝒜| into two disjoint non-empty relatively closed sets.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacetsShort.PreparedBoundary.Pr

open PT4.Dm PT4.Jq PT4.Dg PT4.Ef
open PT4.Dma.C1 (ve)
open PT4.Coo (vf_ve hpoly_ve)
open PT4.Fp (Reg)
open PT4.Fa (Reg.dot Reg.inv Reg.one Reg.zero)
open PT4.Jl (Fam)
open PT4.Fac (fam_pol fcv On Ed US EW CutAt ex eZ cp_dot out_edge cut_pol' e_tab sepV fac_big)
open PL.M6.Prep (Prepared PFace two_dim edge_of rt_mono)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {A : Type}

/-! ## 1. The new point w_τ = b_τ + ε (b_τ - b_X) -/
section point

variable {W Φ : Type} [Fintype W] [Fintype Φ]

open Classical in
/-- the mean of the vectors with the names in T -/
noncomputable def bar (L : Φ → EV n) (T : Set Φ) : EV n := ((Finset.univ.filter (· ∈ T)).card : ℝ)⁻¹ • ∑ φ ∈ Finset.univ.filter (· ∈ T), L φ

open Classical in
/-- ε, with ε⁻¹ = 1 + the sum of n_H(b_X) / n_H(b_τ) over the facets H that do not contain τ -/
noncomputable def eps (X : W → EV n) (L : Φ → EV n) (Z : Φ → W → Prop) (T : Set Φ) : ℝ :=
  (1 + ∑ w, if On Z T w then 0 else (bar L Set.univ ⬝ᵥ X w) / (bar L T ⬝ᵥ X w))⁻¹

/-- the point w_τ -/
noncomputable def wt (X : W → EV n) (L : Φ → EV n) (Z : Φ → W → Prop) (T : Set Φ) : EV n := bar L T + eps X L Z T • (bar L T - bar L Set.univ)

variable {X : W → EV n} {L : Φ → EV n} {Z : Φ → W → Prop} {T : Set Φ}

theorem bar_dot (w : W) : bar L T ⬝ᵥ X w = by classical exact ((Finset.univ.filter (· ∈ T)).card : ℝ)⁻¹ * ∑ φ ∈ Finset.univ.filter (· ∈ T), L φ ⬝ᵥ X w := by
  classical
  unfold bar; rw [smul_dotProduct, sum_dotProduct, smul_eq_mul]

theorem card_pos (Tn : T.Nonempty) : by classical exact (0 : ℝ) < ((Finset.univ.filter (· ∈ T)).card : ℝ) := by
  classical
  obtain ⟨t, ht⟩ := Tn
  exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨t, by simp [ht]⟩)

/-- a facet form is ≥ 0 at the mean, and 0 exactly if the facet contains all of T -/
theorem bar_sg (P : Pol X L) (tb : ∀ φ w, L φ ⬝ᵥ X w = 0 ↔ Z φ w) (Tn : T.Nonempty) (w : W) : 0 ≤ bar L T ⬝ᵥ X w ∧ (bar L T ⬝ᵥ X w = 0 ↔ On Z T w) := by
  classical
  have c := card_pos Tn
  rw [bar_dot]
  have t : ∀ φ ∈ Finset.univ.filter (· ∈ T), 0 ≤ L φ ⬝ᵥ X w := fun φ _ => P.nn φ w
  refine ⟨mul_nonneg (inv_nonneg.2 c.le) (Finset.sum_nonneg t), ?_⟩
  rw [mul_eq_zero, or_iff_right (inv_ne_zero c.ne'), Finset.sum_eq_zero_iff_of_nonneg t]
  exact ⟨fun h φ hφ => (tb _ _).1 (h φ (by simp [hφ])), fun h φ hφ => (tb _ _).2 (h φ (by simpa using hφ))⟩

/-- w_τ is strictly beyond the facets that contain τ and strictly beneath all others -/
theorem wt_sg (P : Pol X L) (tb : ∀ φ w, L φ ⬝ᵥ X w = 0 ↔ Z φ w) (Tn : T.Nonempty) (nu : ∀ w, ∃ φ, ¬ Z φ w) (w : W) :
    (On Z T w → wt X L Z T ⬝ᵥ X w < 0) ∧ (¬ On Z T w → 0 < wt X L Z T ⬝ᵥ X w) := by
  classical
  have Un : (Set.univ : Set Φ).Nonempty := Tn.mono (Set.subset_univ _)
  have bX : ∀ w, 0 < bar L Set.univ ⬝ᵥ X w := fun w => lt_of_le_of_ne (bar_sg P tb Un w).1 fun k => by
    obtain ⟨φ, hφ⟩ := nu w; exact hφ ((bar_sg P tb Un w).2.1 k.symm φ trivial)
  let q : W → ℝ := fun w => if On Z T w then 0 else (bar L Set.univ ⬝ᵥ X w) / (bar L T ⬝ᵥ X w)
  have q0 : ∀ w, 0 ≤ q w := fun w => by simp only [q]; split_ifs; exacts [le_rfl, div_nonneg (bX w).le (bar_sg P tb Tn w).1]
  have hs : 0 < 1 + ∑ w, q w := by have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => q0 w; linarith
  have e0 : eps X L Z T = (1 + ∑ w, q w)⁻¹ := rfl
  have ep : 0 < eps X L Z T := by rw [e0]; exact inv_pos.2 hs
  have ed : wt X L Z T ⬝ᵥ X w = bar L T ⬝ᵥ X w + eps X L Z T * (bar L T ⬝ᵥ X w - bar L Set.univ ⬝ᵥ X w) := by
    unfold wt; rw [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  rw [ed]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(bar_sg P tb Tn w).2.2 h]; nlinarith [bX w]
  · have a : 0 < bar L T ⬝ᵥ X w := lt_of_le_of_ne (bar_sg P tb Tn w).1 fun k => h ((bar_sg P tb Tn w).2.1 k.symm)
    have b : q w < 1 + ∑ w, q w := by have := Finset.single_le_sum (fun w _ => q0 w) (Finset.mem_univ w); linarith
    have b : (bar L Set.univ ⬝ᵥ X w) / (bar L T ⬝ᵥ X w) < 1 + ∑ w, q w := by simpa only [q, ite_eq_right h] using b
    rw [div_lt_iff₀ a] at b
    have c : eps X L Z T * (bar L Set.univ ⬝ᵥ X w) < bar L T ⬝ᵥ X w := by
      rw [e0, inv_mul_lt_iff₀ hs]; exact b
    have := mul_pos ep a
    nlinarith

theorem bar_reg {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} (lr : ∀ φ k, Reg E H fun y => L y φ k) (T : Set Φ) (k : Fin n) : Reg E H fun y => bar (L y) T k := by
  classical
  have e : (fun y => bar (L y) T k) = fun y => ((Finset.univ.filter (· ∈ T)).card : ℝ)⁻¹ * ∑ φ ∈ Finset.univ.filter (· ∈ T), L y φ k := by
    funext y; unfold bar; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [e]
  exact (PT4.Fm.reg_rat ⟨((Finset.univ.filter (· ∈ T)).card : ℚ)⁻¹, by push_cast; rfl⟩).mul (Reg.sum _ fun φ => lr φ k)

/-- w_τ is regular in y -/
theorem wt_reg {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} (P : ∀ y, Pol (X y) (L y)) (tb : ∀ y φ w, L y φ ⬝ᵥ X y w = 0 ↔ Z φ w) (xr : ∀ w k, Reg E H fun y => X y w k) (lr : ∀ φ k, Reg E H fun y => L y φ k)
    (Tn : T.Nonempty) (k : Fin n) : Reg E H fun y => wt (X y) (L y) Z T k := by
  classical
  have b := fun T => bar_reg (X := X) lr T
  have q0 : ∀ y w, 0 ≤ if On Z T w then 0 else (bar (L y) Set.univ ⬝ᵥ X y w) / (bar (L y) T ⬝ᵥ X y w) := fun y w => by
    split_ifs; exacts [le_rfl, div_nonneg (bar_sg (P y) (tb y) (Tn.mono (Set.subset_univ _)) w).1 (bar_sg (P y) (tb y) Tn w).1]
  have er : Reg E H fun y => eps (X y) (L y) Z T := by
    unfold eps
    refine Reg.inv (Reg.one.add (Reg.sum _ fun w => ?_)) fun y => ?_
    · by_cases h : On Z T w
      · simp only [ite_eq_left h]; exact Reg.zero
      · simp only [ite_eq_right h]
        exact Reg.div (Reg.dot (b _) (xr w)) (Reg.dot (b _) (xr w)) fun y k' => h ((bar_sg (P y) (tb y) Tn w).2.1 k')
    · have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => q0 y w
      exact (by linarith : (0 : ℝ) < _).ne'
  exact (b T k).add (er.mul ((b T k).sub (b _ k)))

theorem bar_one {o : Fin n} (h : ∀ φ, L φ o = 1) (Tn : T.Nonempty) : bar L T o = 1 := by
  classical
  have c := card_pos Tn
  unfold bar
  rw [Pi.smul_apply, Finset.sum_apply, Finset.sum_congr rfl fun φ _ => h φ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ c.ne']

theorem wt_one {o : Fin n} (h : ∀ φ, L φ o = 1) (Tn : T.Nonempty) : wt X L Z T o = 1 := by
  show bar L T o + _ * (bar L T o - bar L Set.univ o) = 1
  rw [bar_one h Tn, bar_one h (Tn.mono (Set.subset_univ _))]; ring

end point

/-! ## 2. The state after some of the subdivisions -/

/-- a set of original vertices that is the vertex set of a face (the empty set and the whole polytope included): the common vertices of a set of original facets -/
def Fa {Ω : Type} (Z0 : Ω → A → Prop) (ρ : Set A) : Prop := ∃ Ψ : Set Ω, ∀ a, a ∈ ρ ↔ ∀ f ∈ Ψ, Z0 f a

theorem Fa.inter {Ω : Type} {Z0 : Ω → A → Prop} {ρ ρ' : Set A} (h : Fa Z0 ρ) (h' : Fa Z0 ρ') : Fa Z0 (ρ ∩ ρ') := by
  obtain ⟨Ψ, h⟩ := h; obtain ⟨Ψ', h'⟩ := h'
  exact ⟨Ψ ∪ Ψ', fun a => ⟨fun k f hf => hf.elim ((h a).1 k.1 f) ((h' a).1 k.2 f), fun k => ⟨(h a).2 fun f hf => k f (.inl hf), (h' a).2 fun f hf => k f (.inr hf)⟩⟩⟩

/-- the faces that are subdivided: the original proper faces that are not in 𝒜 and are not a vertex or empty -/
def Cd {Ω : Type} (Z0 : Ω → A → Prop) (Mk : Set (Set A)) : Set (Set A) := {τ | Fa Z0 τ ∧ τ ≠ Set.univ ∧ (∀ F ∈ Mk, ¬ τ ⊆ F) ∧ ∃ a ∈ τ, ∃ b ∈ τ, a ≠ b}

/-- THE STATE. X y w: the facet forms; L y φ: the vertices, all with coordinate 1 at the place o; Z φ w: the vertex φ is on the facet w; i a: the original vertex a; e F: the marked facet F; Dn: the faces that are done.
`od`, `pr`, `nd`: the BASE of each facet (its original vertices) is an original proper face, or empty, that is not done; `cl`: each original proper face that is not done is a face; `up`: with a face all larger ones that have to be subdivided are done; `ap`: the apices are different and are not original vertices; `pv`: each facet is a pyramid over the rest for each of its apices; `sx`: the apices of a facet are a face, they are joined to the base -/
structure St {Ω : Type} (Z0 : Ω → A → Prop) (Mk : Set (Set A)) (a0 : Basic E H → A → EV n) (o : Fin n) (Dn : Set (Set A)) {W Φ : Type} [Fintype W] [Fintype Φ]
    (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : Mk → W) (i : A → Φ) : Prop where
  pol : ∀ y, Pol (X y) (L y)
  tab : ∀ y φ w, L y φ ⬝ᵥ X y w = 0 ↔ Z φ w
  xr : ∀ w k, Reg E H fun y => X y w k
  lr : ∀ φ k, Reg E H fun y => L y φ k
  one : ∀ y φ, L y φ o = 1
  ii : Function.Injective i
  iL : ∀ y a, L y (i a) = a0 y a
  mrk : ∀ (F : Mk) φ, Z φ (e F) ↔ ∃ a ∈ F.1, φ = i a
  od : ∀ w, Fa Z0 {a | Z (i a) w}
  pr : ∀ w, ∃ a, ¬ Z (i a) w
  nd : ∀ w, {a | Z (i a) w} ∉ Dn
  cl : ∀ ρ, Fa Z0 ρ → ρ ≠ Set.univ → ρ ∉ Dn → ∀ φ, (∀ b ∈ ρ, φ ≠ i b) → ∃ w, (∀ b ∈ ρ, Z (i b) w) ∧ ¬ Z φ w
  dc : Dn ⊆ Cd Z0 Mk
  up : ∀ ρ ∈ Dn, ∀ ρ' ∈ Cd Z0 Mk, ρ ⊆ ρ' → ρ' ∈ Dn
  ap : ∃ g : Set A → Φ, Set.InjOn g Dn ∧ ∀ τ ∈ Dn, ∀ a, g τ ≠ i a
  pv : ∀ w u, Z u w → (∀ a, u ≠ i a) → ∃ g, (∀ u', Z u' w → u' ≠ u → Z u' g) ∧ ¬ Z u g
  sx : ∀ w a, ∃ g, (∀ u, Z u w → (∀ b, u ≠ i b) → Z u g) ∧ ¬ Z (i a) g

variable {Ω : Type} {Z0 : Ω → A → Prop} {Mk : Set (Set A)} {a0 : Basic E H → A → EV n} {o : Fin n} {Dn : Set (Set A)}

/-- ONE STELLAR SUBDIVISION, at a largest face τ that is not done -/
theorem step (y0 : Basic E H) {W Φ : Type} [Fintype W] [Fintype Φ] {X : Basic E H → W → EV n} {L : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : Mk → W} {i : A → Φ}
    (V : St Z0 Mk a0 o Dn X L Z e i) {τ : Set A} (tc : τ ∈ Cd Z0 Mk) (tn : τ ∉ Dn) (mx : ∀ ρ ∈ Cd Z0 Mk, τ ⊂ ρ → ρ ∈ Dn) :
    ∃ (W' Φ' : Type) (_ : Fintype W') (_ : Fintype Φ') (X' : Basic E H → W' → EV n) (L' : Basic E H → Φ' → EV n) (Z' : Φ' → W' → Prop) (e' : Mk → W') (i' : A → Φ'),
      St Z0 Mk a0 o (insert τ Dn) X' L' Z' e' i' := by
  classical
  obtain ⟨tf, tu, tm, a1, ha1, a2, ha2, a12⟩ := tc
  let T : Set Φ := i '' τ
  have Tn : T.Nonempty := ⟨_, a1, ha1, rfl⟩
  have onT : ∀ w, On Z T w ↔ τ ⊆ {a | Z (i a) w} := fun w => ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h ha⟩
  -- larger faces are done
  have lg : ∀ ρ, Fa Z0 ρ → ρ ≠ Set.univ → ρ ∉ Dn → τ ⊆ ρ → ρ = τ := fun ρ h1 h2 h3 h4 => by
    by_contra k
    exact h3 (mx ρ ⟨h1, h2, fun F hF h => tm F hF (h4.trans h), a1, h4 ha1, a2, h4 ha2, a12⟩ (lt_of_le_of_ne h4 fun q => k q.symm))
  have pu : ∀ w, {a | Z (i a) w} ≠ Set.univ := fun w h => by
    obtain ⟨a, ha⟩ := V.pr w; exact ha (Set.eq_univ_iff_forall.1 h a)
  -- the facets that contain τ have the base τ
  have bs : ∀ w, On Z T w → {a | Z (i a) w} = τ := fun w h => lg _ (V.od w) (pu w) (V.nd w) ((onT w).1 h)
  have mT : ∀ F, ¬ On Z T (e F) := fun F h => tm F.1 F.2 fun a ha => by
    obtain ⟨b, hb, q⟩ := (V.mrk F _).1 ((onT _).1 h ha)
    rw [V.ii q]; exact hb
  let N : W → Prop := On Z T
  let O : W → Prop := fun _ => False
  let h : Basic E H → EV n := fun y => wt (X y) (L y) Z T
  have sg := fun y w => wt_sg (V.pol y) (V.tab y) Tn (fun w => by obtain ⟨a, ha⟩ := V.pr w; exact ⟨_, ha⟩) w
  have C : ∀ y, CutAt (X y) Z T (h y) N O := fun y => by
    refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun w => ⟨.inl, fun k => k.elim id False.elim⟩, ?_, fun f => ?_⟩
    · by_cases k : On Z T w
      · exact iff_of_true ((sg y w).1 k) k
      · exact iff_of_false ((sg y w).2 k).not_gt k
    · by_cases k : On Z T w
      · exact iff_of_false ((sg y w).1 k).ne id
      · exact iff_of_false ((sg y w).2 k).ne' id
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ τ := by by_contra k; push Not at k; exact tu (Set.eq_univ_of_forall k)
      obtain ⟨w, hw, -⟩ := V.cl τ tf tu tn (i a) fun b hb q => ha (V.ii q ▸ hb)
      exact ⟨w, (onT w).2 hw⟩
    · by_contra k; push Not at k
      have g : ∀ c, c ∈ T → c = f := fun c hc => by
        obtain ⟨r, hr⟩ := (V.pol y0).kf f (L y0 c) fun w hw => (V.tab _ _ _).2 (k w ((V.tab _ _ _).1 hw) c hc)
        exact (V.pol y0).jf f c r hr
      exact a12 (V.ii ((g _ ⟨a1, ha1, rfl⟩).trans (g _ ⟨a2, ha2, rfl⟩).symm))
  have : Fintype (EW Z N O) := Fintype.ofFinite _
  -- a face that is not done after the step has a facet that does not contain τ
  have cl' : ∀ ρ, Fa Z0 ρ → ρ ≠ Set.univ → ρ ∉ insert τ Dn → ∃ w, (∀ b ∈ ρ, Z (i b) w) ∧ ¬ On Z T w := fun ρ h1 h2 h3 => by
    have h4 : ¬ τ ⊆ ρ := fun k => h3 (.inl (lg ρ h1 h2 (fun q => h3 (.inr q)) k))
    obtain ⟨a, ha, na⟩ := Set.not_subset.1 h4
    obtain ⟨w, w1, w2⟩ := V.cl ρ h1 h2 (fun q => h3 (.inr q)) (i a) fun b hb q => na (V.ii q ▸ hb)
    exact ⟨w, w1, fun k => w2 ((onT w).1 k ha)⟩
  obtain ⟨g, g1, g2⟩ := V.ap
  refine ⟨EW Z N O, Option Φ, inferInstance, inferInstance, fun y => ex (X y) Z (h y) N O, fun y => PT4.Fac.cm (L y) (h y), eZ Z N O, fun F => .inl ⟨e F, mT F⟩, fun a => some (i a), ?_⟩
  refine ⟨fun y => cut_pol' (V.pol y) (V.tab y) (C y), fun y φ w => (e_tab (Z := Z) (V.pol y) (V.tab y) (C y).sg φ w).2, ?_, ?_, ?_, fun a b q => V.ii (Option.some_injective _ q), fun y a => V.iL y a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have dr : ∀ w, Reg E H fun y => h y ⬝ᵥ X y w := fun w => Reg.dot (wt_reg V.pol V.tab V.xr V.lr Tn) (V.xr w)
    rintro (w | r) k
    · exact V.xr _ _
    · exact ((dr _).mul (V.xr _ k)).sub ((dr _).mul (V.xr _ k))
  · rintro (_ | f) k
    exacts [wt_reg V.pol V.tab V.xr V.lr Tn k, V.lr f k]
  · rintro y (_ | f)
    exacts [wt_one (V.one y) Tn, V.one y f]
  · rintro F (_ | φ)
    · exact iff_of_false id (by rintro ⟨_, _, q⟩; cases q)
    · exact (V.mrk F φ).trans ⟨fun ⟨a, ha, q⟩ => ⟨a, ha, congrArg some q⟩, fun ⟨a, ha, q⟩ => ⟨a, ha, Option.some_injective _ q⟩⟩
  · rintro (w | r)
    exacts [V.od w.1, (V.od r.1.1).inter (V.od r.1.2)]
  · rintro (w | r)
    · exact V.pr w.1
    · obtain ⟨a, ha⟩ := V.pr r.1.1; exact ⟨a, fun k => ha k.1⟩
  · -- the base of a new facet is a smaller face of τ
    rintro (w | r)
    · rintro (k | k)
      · exact w.2 ((onT _).2 (Set.Subset.antisymm_iff.1 k).2)
      · exact V.nd w.1 k
    · have b1 : {a | eZ Z N O (some (i a)) (.inr r)} ⊆ τ := fun a ha => by rw [← bs r.1.1 r.2.1]; exact ha.1
      rintro (k | k)
      · exact r.2.2.1.1 ((onT _).2 fun a ha => by rw [← k] at ha; exact ha.2)
      · exact tn (V.up _ k τ ⟨tf, tu, tm, a1, ha1, a2, ha2, a12⟩ b1)
  · intro ρ h1 h2 h3 φ hφ
    obtain ⟨w0, w1, w2⟩ := cl' ρ h1 h2 h3
    rcases φ with _ | φ
    · exact ⟨.inl ⟨w0, w2⟩, w1, id⟩
    · obtain ⟨w, v1, v2⟩ := V.cl ρ h1 h2 (fun q => h3 (.inr q)) φ fun b hb q => hφ b hb (congrArg some q)
      by_cases k : On Z T w
      · obtain ⟨w', c1, c2⟩ := out_edge (V.pol y0) (V.tab y0) (C y0) (q := w) k w2 (i '' ρ) (by rintro _ ⟨b, hb, rfl⟩; exact v1 b hb) (by rintro _ ⟨b, hb, rfl⟩; exact w1 b hb)
        exact ⟨.inr ⟨(w, w'), c2⟩, fun b hb => ⟨v1 b hb, c1 _ ⟨b, hb, rfl⟩⟩, fun q => v2 q.1⟩
      · exact ⟨.inl ⟨w, k⟩, v1, v2⟩
  · rintro ρ (rfl | k)
    exacts [⟨tf, tu, tm, a1, ha1, a2, ha2, a12⟩, V.dc k]
  · rintro ρ (rfl | k) ρ' h1 h2
    · by_cases q : ρ' = ρ
      exacts [.inl q, .inr (mx ρ' h1 (lt_of_le_of_ne h2 fun k => q k.symm))]
    · exact .inr (V.up ρ k ρ' h1 h2)
  · refine ⟨fun ρ => if ρ = τ then none else some (g ρ), ?_, ?_⟩
    · intro ρ h1 ρ' h2 q
      by_cases k : ρ = τ <;> by_cases k' : ρ' = τ
      · exact k.trans k'.symm
      · simp [k, k'] at q
      · simp [k, k'] at q
      · simp only [ite_eq_right k, ite_eq_right k'] at q
        exact g1 (h1.resolve_left k) (h2.resolve_left k') (Option.some_injective _ q)
    · intro ρ h1 a q
      by_cases k : ρ = τ
      · simp [k] at q
      · simp only [ite_eq_right k] at q
        exact g2 ρ (h1.resolve_left k) a (Option.some_injective _ q)
  · -- each facet is a pyramid for each apex
    rintro (w | r) (_ | u) hu na
    · exact hu.elim
    · obtain ⟨g, k1, k2⟩ := V.pv w.1 u hu fun a q => na a (congrArg some q)
      by_cases k : On Z T g
      · obtain ⟨g', c1, c2⟩ := out_edge (V.pol y0) (V.tab y0) (C y0) (q := g) k w.2 {u' | Z u' w.1 ∧ u' ≠ u} (fun u' h => k1 u' h.1 h.2) fun u' h => h.1
        refine ⟨.inr ⟨(g, g'), c2⟩, ?_, fun q => k2 q.1⟩
        rintro (_ | u') h1 h2
        exacts [h1.elim, ⟨k1 u' h1 fun q => h2 (congrArg some q), c1 u' ⟨h1, fun q => h2 (congrArg some q)⟩⟩]
      · refine ⟨.inl ⟨g, k⟩, ?_, k2⟩
        rintro (_ | u') h1 h2
        exacts [h1.elim, k1 u' h1 fun q => h2 (congrArg some q)]
    · refine ⟨.inl ⟨r.1.2, r.2.2.1.1⟩, ?_, id⟩
      rintro (_ | u') h1 h2
      exacts [(h2 rfl).elim, h1.2]
    · obtain ⟨g, k1, k2⟩ := V.pv r.1.1 u hu.1 fun a q => na a (congrArg some q)
      have k : On Z T g := by
        rintro _ ⟨a, ha, rfl⟩
        exact k1 _ (r.2.1 _ ⟨a, ha, rfl⟩) fun q => na a (congrArg some q.symm)
      obtain ⟨g', c1, c2⟩ := out_edge (V.pol y0) (V.tab y0) (C y0) (q := g) k r.2.2.1.1 {u' | (Z u' r.1.1 ∧ Z u' r.1.2) ∧ u' ≠ u} (fun u' h => k1 u' h.1.1 h.2) fun u' h => h.1.2
      refine ⟨.inr ⟨(g, g'), c2⟩, ?_, fun q => k2 q.1⟩
      rintro (_ | u') h1 h2
      exacts [trivial, ⟨k1 u' h1.1 fun q => h2 (congrArg some q), c1 u' ⟨h1, fun q => h2 (congrArg some q)⟩⟩]
  · -- the apices of a facet are a face
    rintro (w | r) a
    · obtain ⟨g, k1, k2⟩ := V.sx w.1 a
      by_cases k : On Z T g
      · obtain ⟨g', c1, c2⟩ := out_edge (V.pol y0) (V.tab y0) (C y0) (q := g) k w.2 {u' | Z u' w.1 ∧ ∀ b, u' ≠ i b} (fun u' h => k1 u' h.1 h.2) fun u' h => h.1
        refine ⟨.inr ⟨(g, g'), c2⟩, ?_, fun q => k2 q.1⟩
        rintro (_ | u') h1 h2
        exacts [h1.elim, ⟨k1 u' h1 fun b q => h2 b (congrArg some q), c1 u' ⟨h1, fun b q => h2 b (congrArg some q)⟩⟩]
      · refine ⟨.inl ⟨g, k⟩, ?_, k2⟩
        rintro (_ | u') h1 h2
        exacts [h1.elim, k1 u' h1 fun b q => h2 b (congrArg some q)]
    · by_cases ha : a ∈ τ
      · -- a ridge of the facet over a face of τ without a
        obtain ⟨w0, k1, k2⟩ := V.sx r.1.1 a
        obtain ⟨g', c1, c2, c3⟩ := PT4.Fac.edge_in (V.pol y0) (V.tab y0) (φ := L y0 (i a)) ((V.tab _ _ _).2 (r.2.1 _ ⟨a, ha, rfl⟩)) _ {u' | Z u' r.1.1 ∧ ∀ b, u' ≠ i b} le_rfl (fun u' h => h.1) w0 (fun u' h => k1 u' h.1 h.2)
          (lt_of_le_of_ne ((V.pol y0).nn _ _) fun q => k2 ((V.tab _ _ _).1 q.symm))
        have ng : ¬ Z (i a) g' := fun q => c3.ne' ((V.tab _ _ _).2 q)
        refine ⟨.inr ⟨(r.1.1, g'), r.2.1, ⟨fun q => ng (q _ ⟨a, ha, rfl⟩), id⟩, c2⟩, ?_, fun q => ng q.2⟩
        rintro (_ | u') h1 h2
        exacts [trivial, ⟨h1.1, c1 u' ⟨h1.1, fun b q => h2 b (congrArg some q)⟩⟩]
      · exact ⟨.inr r, fun u h _ => h, fun q => ha (by have : a ∈ {a | Z (i a) r.1.1} := q.1
                                                       rwa [bs r.1.1 r.2.1] at this)⟩

/-- ALL SUBDIVISIONS, in the order of decreasing size of the faces -/
theorem loop [Finite A] (y0 : Basic E H) (N : ℕ) : ∀ (Dn : Set (Set A)) (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : Mk → W) (i : A → Φ),
    St Z0 Mk a0 o Dn X L Z e i → (Cd Z0 Mk \ Dn).ncard ≤ N →
    ∃ (W : Type) (Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (X : Basic E H → W → EV n) (L : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : Mk → W) (i : A → Φ), St Z0 Mk a0 o (Cd Z0 Mk) X L Z e i := by
  induction N with
  | zero =>
    intro Dn W Φ i1 i2 X L Z e i V h
    have := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 h)
    obtain rfl : Dn = Cd Z0 Mk := V.dc.antisymm (Set.sdiff_eq_empty.1 this)
    exact ⟨W, Φ, i1, i2, X, L, Z, e, i, V⟩
  | succ N ih =>
    intro Dn W Φ i1 i2 X L Z e i V h
    rcases (Cd Z0 Mk \ Dn).eq_empty_or_nonempty with q | q
    · obtain rfl : Dn = Cd Z0 Mk := V.dc.antisymm (Set.sdiff_eq_empty.1 q)
      exact ⟨W, Φ, i1, i2, X, L, Z, e, i, V⟩
    · obtain ⟨τ, ht, mx⟩ := Set.exists_max_image _ Set.ncard (Set.toFinite _) q
      obtain ⟨W', Φ', j1, j2, X', L', Z', e', i', V'⟩ := step y0 V ht.1 ht.2 fun ρ h1 h2 => by
        by_contra k
        exact absurd (mx ρ ⟨h1, k⟩) (Set.ncard_lt_ncard h2 (Set.toFinite _)).not_ge
      refine ih _ W' Φ' j1 j2 X' L' Z' e' i' V' ?_
      have : (Cd Z0 Mk \ insert τ Dn).ncard < (Cd Z0 Mk \ Dn).ncard :=
        Set.ncard_lt_ncard ⟨fun ρ h => ⟨h.1, fun k => h.2 (.inr k)⟩, fun k => (k ht).2 (.inl rfl)⟩ (Set.toFinite _)
      omega

/-! ## 3. The start and the end -/

/-- THE STATE AFTER ALL SUBDIVISIONS. x: the vertices, l: the facet forms, i a: the original vertex a. `base`: the original vertices of a facet are in one marked facet, or there is at most one; `adj`: two unmarked vertices of one facet are joined by an edge (the facet is the join of its marked part and a simplex);
`two`: there are two unmarked vertices -/
structure Pre {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} {A : Type} (w : Basic E H → A → Fin (D + 1) → ℝ) (Mk : Set (Set A)) {U W : Type} [Fintype U] [Fintype W] (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f u, l y f ⬝ᵥ x y u = 0 ↔ Z f u
  xr : ∀ u k, Reg E H fun y => x y u k
  lr : ∀ f k, Reg E H fun y => l y f k
  inj : Function.Injective i
  old : ∀ y a, x y (i a) = ve (w y a)
  fac : ∀ F ∈ Mk, ∃ f, ∀ u, Z f u ↔ u ∈ i '' F
  sub : ∀ F ∈ Mk, ∀ ρ ⊆ F, (∃ y, PU6.IsFace (w y) ρ) → PFace Z (i '' ρ)
  one : ∀ τ, PFace Z τ → τ ∩ i '' ⋃₀ Mk = ∅ ∨ ∃ F ∈ Mk, τ ∩ i '' ⋃₀ Mk ⊆ i '' F ∧ PFace Z (τ ∩ i '' ⋃₀ Mk)
  crd : ∀ y u, x y u 0 = 1
  base : ∀ f, (∃ F ∈ Mk, ∀ a, Z f (i a) → a ∈ F) ∨ ∀ a b, Z f (i a) → Z f (i b) → a = b
  dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F'
  adj : ∀ f u u', Z f u → Z f u' → u ∉ i '' ⋃₀ Mk → u' ∉ i '' ⋃₀ Mk → u ≠ u' → Ed Z u u'
  two : ∃ u u', u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ u ≠ u'

/-- all of Step 7.a without the connectedness in (ii) -/
theorem ends (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Pre w Mk x l Z i := by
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
  obtain ⟨Ω, _, l0, Z0, P, tb, lr, cl0⟩ := fam_pol (n := D + 2) (x := a0) (L := LL) xr y0 (fun y => (hpoly_ve (hw y)).1) ls emp fun a => PT4Fin.face_vertex _ (hw y0).2 a
  -- each face is a set of common vertices of facets
  have fa : ∀ ρ ∈ LL, Fa Z0 ρ := fun ρ h => ⟨{f | ∀ b ∈ ρ, Z0 f b}, fun a => ⟨fun ha f hf => hf a ha, fun k => by
    by_contra na
    obtain ⟨f, f1, f2⟩ := cl0 ρ h a na
    exact f2 (k f f1)⟩⟩
  have Pw := PT4.Jl.Pol.sw (P y0)
  have tw : ∀ a f, a0 y0 a ⬝ᵥ l0 y0 f = 0 ↔ Z0 f a := fun a f => by rw [dotProduct_comm]; exact tb y0 f a
  have nz : ∀ f, ∃ a, ¬ Z0 f a := fun f => by
    obtain ⟨a, ha⟩ := (P y0).nz f; exact ⟨a, fun k => ha.ne' ((tb _ _ _).2 k)⟩
  have inj0 : ∀ f f', (∀ a, Z0 f a → Z0 f' a) → f' = f := fun f f' h => by
    obtain ⟨c, hc⟩ := (P y0).kf f (l0 y0 f') fun a ha => (tb _ _ _).2 (h a ((tb _ _ _).1 ha))
    exact (P y0).jf f f' c hc
  -- the form of a marked facet
  have hf : ∀ F : Mk, ∃ f : Ω, ∀ a, Z0 f a ↔ a ∈ F.1 := fun F => by
    obtain ⟨h1, h2, h3⟩ := mk y0 _ F.2
    obtain ⟨a, ha⟩ : ∃ a, a ∉ F.1 := by by_contra k; push Not at k; exact h2 (Set.eq_univ_of_forall k)
    obtain ⟨f, f1, f2⟩ := cl0 _ h1 a ha
    have hz : PU6.IsFace (w y0) {b | Z0 f b} := (ls y0 _).1 ⟨l0 y0 f, fun v hv => (tb y0 f v).2 hv, fun v hv => lt_of_le_of_ne ((P y0).nn f v) fun k => hv ((tb y0 f v).1 k.symm)⟩
    rcases h3 _ hz f1 with k | k
    · exact ⟨f, fun b => Set.ext_iff.1 k b⟩
    · exact (f2 (Set.eq_univ_iff_forall.1 k a)).elim
  choose f hf using hf
  -- the start: nothing is done
  have V0 : St Z0 Mk a0 (0 : Fin (D + 2)) ∅ l0 a0 (fun a g => Z0 g a) f id := by
    refine ⟨fun y => PT4.Jl.Pol.sw (P y), fun y a g => by rw [dotProduct_comm]; exact tb y g a, lr, xr, fun _ _ => rfl, Function.injective_id, fun _ _ => rfl, fun F a => (hf F a).trans ⟨fun h => ⟨a, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩,
      fun g => ⟨{g}, fun a => ⟨by rintro h _ rfl; exact h, fun h => h g rfl⟩⟩, nz, fun _ h => h, fun ρ hρ _ _ a ha => ?_, Set.empty_subset _, fun _ h => h.elim, ⟨fun _ => Classical.arbitrary A, fun _ h => h.elim, fun _ h => h.elim⟩, fun _ u _ h => (h u rfl).elim, fun _ a => ?_⟩
    · obtain ⟨Ψ, h⟩ := hρ
      by_contra k; push Not at k
      exact ha a ((h a).2 fun g hg => k g fun b hb => (h b).1 hb g hg) rfl
    · obtain ⟨g, hg⟩ := Pw.nz a
      exact ⟨g, fun u _ h => (h u rfl).elim, fun k => hg.ne' ((tw _ _).2 k)⟩
  obtain ⟨W, U, i1, iU, X, L, Z, e, i, V⟩ := loop y0 _ _ _ _ _ _ _ _ _ _ _ V0 le_rfl
  -- the bases at the end
  have base : ∀ g, (∃ F ∈ Mk, ∀ a, Z (i a) g → a ∈ F) ∨ ∀ a b, Z (i a) g → Z (i b) g → a = b := fun g => by
    by_contra k; push Not at k
    obtain ⟨k1, a, b, k2, k3, k4⟩ := k
    refine V.nd g ⟨V.od g, fun q => ?_, fun F hF h => ?_, a, k2, b, k3, k4⟩
    · obtain ⟨c, hc⟩ := V.pr g; exact hc (Set.eq_univ_iff_forall.1 q c)
    · obtain ⟨c, c1, c2⟩ := k1 F hF; exact c2 (h c1)
  -- each facet has the marked vertices of one marked facet at most
  have onF : ∀ g, ∀ F ∈ Mk, ∀ a ∈ F, Z (i a) g → ∀ F' ∈ Mk, ∀ b ∈ F', Z (i b) g → F' = F := fun g F hF a ha h1 F' hF' b hb h2 => by
    rcases base g with ⟨G, hG, k⟩ | k
    · exact (dis F' hF' G hG b hb (k b h2)).trans (dis F hF G hG a ha (k a h1)).symm
    · rw [k b a h2 h1] at hb; exact dis F' hF' F hF a hb ha
  have fac : ∀ F, ∀ hF : F ∈ Mk, ∀ u, Z u (e ⟨F, hF⟩) ↔ u ∈ i '' F := fun F hF u => (V.mrk ⟨F, hF⟩ u).trans
    ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩⟩
  -- the unmarked vertices of a facet are a simplex
  have adj : ∀ g u u', Z u g → Z u' g → u ∉ i '' ⋃₀ Mk → u' ∉ i '' ⋃₀ Mk → u ≠ u' → Ed (fun f u => Z u f) u u' := fun g u u' h1 h2 m1 m2 ne => by
    refine ⟨ne, fun v hv => ?_⟩
    by_contra k; push Not at k
    have hg := hv g h1 h2
    by_cases ap : ∀ a, v ≠ i a
    · obtain ⟨g', k1, k2⟩ := V.pv g v hg ap
      exact k2 (hv g' (k1 u h1 (Ne.symm k.1)) (k1 u' h2 (Ne.symm k.2)))
    · push Not at ap
      obtain ⟨a, rfl⟩ := ap
      -- an unmarked vertex on a facet with the original vertex a is an apex, or it is a
      have q : ∀ z, Z z g → z ∉ i '' ⋃₀ Mk → i a ≠ z → ∀ b, z ≠ i b := by
        rintro _ hz mz nz b rfl
        rcases base g with ⟨F, hF, k'⟩ | k'
        · exact mz ⟨b, ⟨F, hF, k' b hz⟩, rfl⟩
        · exact nz (congrArg i (k' a b hg hz))
      obtain ⟨g', k1, k2⟩ := V.sx g a
      exact k2 (hv g' (k1 u h1 (q u h1 m1 k.1)) (k1 u' h2 (q u' h2 m2 k.2)))
  -- the apices of two unmarked facets through one original vertex
  have cd : ∀ (a : A) g, Z0 g a → (∀ F : Mk, g ≠ f F) → {b | Z0 g b} ∈ Cd Z0 Mk := fun a g ha ng => by
    refine ⟨⟨{g}, fun a => ⟨by rintro h _ rfl; exact h, fun h => h g rfl⟩⟩, fun q => ?_, fun F hF h => ng ⟨F, hF⟩ ?_, a, ha, ?_⟩
    · obtain ⟨b, hb⟩ := nz g; exact hb (Set.eq_univ_iff_forall.1 q b)
    · exact (inj0 g _ fun b hb => (hf ⟨F, hF⟩ b).2 (h hb)).symm
    · by_contra k; push Not at k
      exact two_dim (by omega) (a0 y0 a) (l0 y0 g) fun z hz => (P y0).kf g z fun b hb => by rw [← k b ((tb _ _ _).1 hb)]; exact hz
  have two : ∃ u u', u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ u ≠ u' := by
    obtain ⟨a⟩ := An
    obtain ⟨m0, hm⟩ : ∃ m0, ∀ g, Z0 g a → g ≠ m0 → ∀ F : Mk, g ≠ f F := by
      by_cases k : ∃ F : Mk, a ∈ F.1
      · obtain ⟨F, hF⟩ := k
        refine ⟨f F, fun g h1 h2 F' q => h2 ?_⟩
        rw [q] at h1 ⊢
        exact congrArg f (Subtype.ext (dis _ F'.2 _ F.2 a ((hf F' a).1 h1) hF))
      · obtain ⟨g0, -⟩ := on_one (P y0) (by omega) a
        exact ⟨g0, fun g h1 _ F q => k ⟨F, (hf F a).1 (q ▸ h1)⟩⟩
    obtain ⟨g1, g11, g12, -⟩ := fac_big Pw (by omega) a m0 m0
    obtain ⟨g2, g21, g22, g23⟩ := fac_big Pw (by omega) a m0 g1
    have c1 := cd a g1 ((tw _ _).1 g11) (hm g1 ((tw _ _).1 g11) g12)
    have c2 := cd a g2 ((tw _ _).1 g21) (hm g2 ((tw _ _).1 g21) g22)
    obtain ⟨g, gi, go⟩ := V.ap
    have n : g {b | Z0 g1 b} ≠ g {b | Z0 g2 b} := fun q => g23 (inj0 g1 g2 fun b hb => (Set.ext_iff.1 (gi c1 c2 q) b).1 hb)
    have um : ∀ τ ∈ Cd Z0 Mk, g τ ∉ i '' ⋃₀ Mk := by rintro τ ht ⟨a, -, q⟩; exact go τ ht a q.symm
    exact ⟨_, _, um _ c1, um _ c2, n⟩
  refine ⟨U, W, iU, i1, L, X, fun f u => Z u f, i, ⟨fun y => PT4.Jl.Pol.sw (V.pol y), fun y g u => by rw [dotProduct_comm]; exact V.tab y u g, V.lr, V.xr, V.ii, V.iL, fun F hF => ⟨e ⟨F, hF⟩, fac F hF⟩, fun F hF ρ hρ hy => ?_, ?_, V.one, base, dis, adj, two⟩⟩
  · obtain ⟨y, hy⟩ := hy
    have h1 := fa ρ ((facesEq (wc y y0) ρ).1 hy)
    refine ⟨{g | ∀ a ∈ ρ, Z (i a) g}, ⟨e ⟨F, hF⟩, fun a ha => (fac F hF _).2 ⟨a, hρ ha, rfl⟩⟩, fun u => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩ g hg; exact hg a ha
    · by_contra k
      obtain ⟨g, w1, w2⟩ := V.cl ρ h1 (fun q => (mk y0 F hF).2.1 (Set.eq_univ_of_univ_subset (q ▸ hρ))) (fun q => q.2.2.1 F hF hρ) u fun b hb q => k ⟨b, hb, q.symm⟩
      exact w2 (h g w1)
  · -- (i)
    rintro τ ⟨Ψ, ⟨g, hg⟩, hτ⟩
    rcases (τ ∩ i '' ⋃₀ Mk).eq_empty_or_nonempty with q | ⟨_, h1, a, ⟨F, hF, ha⟩, rfl⟩
    · exact .inl q
    · have sub : τ ∩ i '' ⋃₀ Mk ⊆ i '' F := by
        rintro _ ⟨h2, b, ⟨F', hF', hb⟩, rfl⟩
        rw [onF g F hF a ha ((hτ _).1 h1 g hg) F' hF' b hb ((hτ _).1 h2 g hg)] at hb
        exact ⟨b, hb, rfl⟩
      refine .inr ⟨F, hF, sub, insert (e ⟨F, hF⟩) Ψ, ⟨_, .inl rfl⟩, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rintro f' (rfl | h')
        exacts [(fac F hF u).2 (sub h), (hτ u).1 h.1 f' h']
      · obtain ⟨b, hb, rfl⟩ := (fac F hF u).1 (h _ (.inl rfl))
        exact ⟨(hτ _).2 fun f' h' => h f' (.inr h'), b, ⟨F, hF, hb⟩, rfl⟩

/-! ## 4. Connectedness of the graph of the unmarked vertices -/
section conn

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} {A : Type} {w : Basic E H → A → Fin (D + 1) → ℝ} {Mk : Set (Set A)} {U W : Type} [Fintype U] [Fintype W] {x : Basic E H → U → EV (D + 2)} {l : Basic E H → W → EV (D + 2)} {Z : W → U → Prop} {i : A → U}

/-- a relation of the unmarked vertices -/
abbrev UE (Mk : Set (Set A)) (Z : W → U → Prop) (i : A → U) (u u' : U) : Prop := u ∉ i '' ⋃₀ Mk ∧ u' ∉ i '' ⋃₀ Mk ∧ Ed Z u u'

/-- each facet has the marked vertices of one marked facet at most -/
theorem Pre.onF (V : Pre w Mk x l Z i) {g F F' a b} (hF : F ∈ Mk) (ha : a ∈ F) (h1 : Z g (i a)) (hF' : F' ∈ Mk) (hb : b ∈ F') (h2 : Z g (i b)) : F' = F := by
  rcases V.base g with ⟨G, hG, k⟩ | k
  · exact (V.dis F' hF' G hG b hb (k b h2)).trans (V.dis F hF G hG a ha (k a h1)).symm
  · rw [k b a h2 h1] at hb; exact V.dis F' hF' F hF a hb ha

/-- the whole step from the connectedness -/
theorem Pre.done (V : Pre w Mk x l Z i) (con : ∀ u u', u ∉ i '' ⋃₀ Mk → u' ∉ i '' ⋃₀ Mk → Relation.ReflTransGen (UE Mk Z i) u u') : Prepared w Mk x l Z i := by
  obtain ⟨u, u', h, h', n⟩ := V.two
  exact ⟨V.pol, V.tab, V.xr, V.lr, V.inj, V.old, V.fac, V.sub, V.one, con, edge_of n (con u u' h h')⟩

/-- the boundary of the polytope X_y, in the hyperplane "coordinate 0 is 1" -/
def Bd (l : W → EV (D + 2)) : Set (Fin (D + 1) → ℝ) := {p | (∀ g, 0 ≤ l g ⬝ᵥ ve p) ∧ ∃ g, l g ⬝ᵥ ve p = 0}

/-- the points of the facet g -/
def Ft (l : W → EV (D + 2)) (g : W) : Set (Fin (D + 1) → ℝ) := {p | (∀ g, 0 ≤ l g ⬝ᵥ ve p) ∧ l g ⬝ᵥ ve p = 0}

theorem ve_cont (v : EV (D + 2)) : Continuous fun p : Fin (D + 1) → ℝ => v ⬝ᵥ ve p := by
  have : (fun p : Fin (D + 1) → ℝ => v ⬝ᵥ ve p) = fun p => v 0 * 1 + ∑ k, v (Fin.succ k) * p k := by
    funext p; unfold ve; rw [dotProduct, Fin.sum_univ_succ]; simp
  rw [this]; fun_prop

theorem Ft_closed (l : W → EV (D + 2)) (g : W) : IsClosed (Ft l g) := by
  have : Ft l g = (⋂ g, {p | 0 ≤ l g ⬝ᵥ ve p}) ∩ {p | l g ⬝ᵥ ve p = 0} := by ext p; simp [Ft]
  rw [this]
  exact (isClosed_iInter fun g => isClosed_le continuous_const (ve_cont _)).inter (isClosed_eq (ve_cont _) continuous_const)

/-- ∂X without the marked facets is connected ⟹ the graph of the unmarked vertices is connected. The facets with an unmarked vertex in one component of the graph, and those with one outside, cover ∂X ∖ |𝒜|; a common point has a positive weight at an unmarked vertex of both -/
theorem Pre.con_top (V : Pre w Mk x l Z i) (y : Basic E H) (hc : IsPreconnected (Bd (l y) \ {p | ∃ F ∈ Mk, ∃ f, (∀ u, Z f u ↔ u ∈ i '' F) ∧ p ∈ Ft (l y) f})) {u u' : U} (hu : u ∉ i '' ⋃₀ Mk) (hu' : u' ∉ i '' ⋃₀ Mk) :
    Relation.ReflTransGen (UE Mk Z i) u u' := by
  classical
  by_contra nr
  let R : U → Prop := fun v => Relation.ReflTransGen (UE Mk Z i) u v
  let G1 : Set W := {g | ∃ v, Z g v ∧ v ∉ i '' ⋃₀ Mk ∧ R v}
  let G2 : Set W := {g | ∃ v, Z g v ∧ v ∉ i '' ⋃₀ Mk ∧ ¬ R v}
  have P := V.pol y
  have tb := V.tab y
  have cl : ∀ G : Set W, IsClosed (⋃ g ∈ G, Ft (l y) g) := fun G => (Set.toFinite G).isClosed_biUnion fun g _ => Ft_closed _ g
  -- the point of a vertex
  let pt : U → Fin (D + 1) → ℝ := fun v k => x y v k.succ
  have vp : ∀ v, ve (pt v) = x y v := fun v => funext fun k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (V.crd y v).symm
    · rfl
  have onx : ∀ v, ∃ g, Z g v := fun v => by
    obtain ⟨g, hg⟩ := on_one P (by omega) v; exact ⟨g, (tb _ _).1 hg⟩
  have mem : ∀ v g, Z g v → pt v ∈ Ft (l y) g := fun v g h => ⟨fun g => by rw [vp]; exact P.nn g v, by rw [vp]; exact (tb _ _).2 h⟩
  have off : ∀ v, v ∉ i '' ⋃₀ Mk → pt v ∈ Bd (l y) \ {p | ∃ F ∈ Mk, ∃ f, (∀ u, Z f u ↔ u ∈ i '' F) ∧ p ∈ Ft (l y) f} := fun v hv => by
    obtain ⟨g, hg⟩ := onx v
    refine ⟨⟨(mem v g hg).1, g, (mem v g hg).2⟩, ?_⟩
    rintro ⟨F, hF, f, hf, h⟩
    obtain ⟨a, ha, q⟩ := (hf v).1 ((tb _ _).1 (by rw [← vp]; exact h.2))
    exact hv ⟨a, ⟨F, hF, ha⟩, q⟩
  have key := isPreconnected_closed_iff.1 hc _ _ (cl G1) (cl G2) ?_ ?_ ?_
  · obtain ⟨p, ⟨⟨p1, -⟩, p2⟩, h1, h2⟩ := key
    simp only [Set.mem_iUnion] at h1 h2
    obtain ⟨g1, ⟨v1, a1, b1, c1⟩, h1⟩ := h1
    obtain ⟨g2, ⟨v2, a2, b2, c2⟩, h2⟩ := h2
    obtain ⟨c, c0, hp⟩ := P.comp _ p1
    -- the vertices with positive weight are on each facet of the point
    have on : ∀ g, l y g ⬝ᵥ ve p = 0 → ∀ v, c v ≠ 0 → Z g v := fun g h v hv => by
      rw [hp, dotProduct_sum] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 v) (P.nn g v)).1 h v (Finset.mem_univ v)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (tb _ _).1 ((mul_eq_zero.1 this).resolve_left hv)
    have un : ∃ v, c v ≠ 0 ∧ v ∉ i '' ⋃₀ Mk := by
      by_contra k; push Not at k
      have z0 : ∃ v, c v ≠ 0 := by
        by_contra q; push Not at q
        have : ve p = 0 := by rw [hp]; exact Finset.sum_eq_zero fun v _ => by rw [q v, zero_smul]
        exact one_ne_zero (congrFun this 0)
      obtain ⟨v, hv⟩ := z0
      obtain ⟨a, ⟨F, hF, ha⟩, rfl⟩ := k v hv
      obtain ⟨f, hf⟩ := V.fac F hF
      refine p2 ⟨F, hF, f, hf, p1, ?_⟩
      rw [hp, dotProduct_sum]
      refine Finset.sum_eq_zero fun v' _ => ?_
      by_cases q : c v' = 0
      · rw [q, zero_smul, dotProduct_zero]
      · obtain ⟨b, ⟨F', hF', hb⟩, rfl⟩ := k v' q
        have := V.onF hF ha (on g1 h1.2 _ hv) hF' hb (on g1 h1.2 _ q)
        rw [dotProduct_smul, (tb _ _).2 ((hf _).2 ⟨b, this ▸ hb, rfl⟩), smul_zero]
    obtain ⟨v, hv, mv⟩ := un
    have r1 : R v := by
      by_cases q : v1 = v
      · exact q ▸ c1
      · exact c1.tail ⟨b1, mv, V.adj g1 v1 v a1 (on g1 h1.2 v hv) b1 mv q⟩
    refine c2 ?_
    by_cases q : v = v2
    · exact q ▸ r1
    · exact r1.tail ⟨mv, b2, V.adj g2 v v2 (on g2 h2.2 v hv) a2 mv b2 q⟩
  · -- the cover
    rintro p ⟨⟨p1, g, hg⟩, p2⟩
    have : ∃ v, Z g v ∧ v ∉ i '' ⋃₀ Mk := by
      by_contra k; push Not at k
      obtain ⟨v0, hv0⟩ : ∃ v, Z g v := by
        obtain ⟨v, hv⟩ := on_one (PT4.Jl.Pol.sw P) (by omega) g
        exact ⟨v, (tb _ _).1 (by rw [dotProduct_comm]; exact hv)⟩
      obtain ⟨a, ⟨F, hF, ha⟩, rfl⟩ := k v0 hv0
      obtain ⟨f, hf⟩ := V.fac F hF
      obtain ⟨c, hc⟩ := P.kf g (l y f) fun v hv => (tb _ _).2 ((hf v).2 (by
        obtain ⟨b, ⟨F', hF', hb⟩, rfl⟩ := k v ((tb _ _).1 hv)
        exact ⟨b, V.onF hF ha hv0 hF' hb ((tb _ _).1 hv) ▸ hb, rfl⟩))
      exact p2 ⟨F, hF, f, hf, p1, by rw [hc, smul_dotProduct, hg, smul_zero]⟩
    obtain ⟨v, v1, v2⟩ := this
    by_cases q : R v
    · exact .inl (Set.mem_biUnion (show g ∈ G1 from ⟨v, v1, v2, q⟩) ⟨p1, hg⟩)
    · exact .inr (Set.mem_biUnion (show g ∈ G2 from ⟨v, v1, v2, q⟩) ⟨p1, hg⟩)
  · obtain ⟨g, hg⟩ := onx u
    exact ⟨pt u, off u hu, Set.mem_biUnion (show g ∈ G1 from ⟨u, hg, hu, .refl⟩) (mem u g hg)⟩
  · obtain ⟨g, hg⟩ := onx u'
    exact ⟨pt u', off u' hu', Set.mem_biUnion (show g ∈ G2 from ⟨u', hg, hu', nr⟩) (mem u' g hg)⟩

/-- the unconditional connectedness: the library lemma on polytopes with marked faces such that each facet meets one of them at most -/
theorem Pre.con_lib (hD : 3 ≤ D) (V : Pre w Mk x l Z i) (y : Basic E H) {u u' : U} (hu : u ∉ i '' ⋃₀ Mk) (hu' : u' ∉ i '' ⋃₀ Mk) : Relation.ReflTransGen (UE Mk Z i) u u' := by
  classical
  choose f hf using V.fac
  let mq : Option Mk → U → Prop := fun j u => match j with | none => False | some F => u ∈ i '' F.1
  have m1 : ∀ u, PT4.Noc.Mk1 mq u ↔ u ∈ i '' ⋃₀ Mk := fun u => by
    constructor
    · rintro ⟨_ | F, h⟩
      · exact h.elim
      · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, ⟨F.1, F.2, ha⟩, rfl⟩
    · rintro ⟨a, ⟨F, hF, ha⟩, rfl⟩; exact ⟨some ⟨F, hF⟩, a, ha, rfl⟩
  obtain ⟨p, hp⟩ := (V.pol y).pos
  have := con_any (mk := mq) (q := fun j => match j with | none => p | some F => l y (f F.1 F.2)) (by omega) (V.pol y) (V.tab y) (fun j u => by
      rcases j with _ | F
      · exact ⟨(hp u).le, iff_of_false (hp u).ne' id⟩
      · exact ⟨(V.pol y).nn _ _, (V.tab y _ _).trans (hf F.1 F.2 u)⟩) (fun g => by
      by_cases k : ∃ F ∈ Mk, ∃ a ∈ F, Z g (i a)
      · obtain ⟨F, hF, a, ha, h1⟩ := k
        refine ⟨some ⟨F, hF⟩, ?_⟩
        rintro (_ | F') u h2 h3
        · exact h3.elim
        · obtain ⟨b, hb, rfl⟩ := h3
          exact congrArg some (Subtype.ext (V.onF hF ha h1 F'.2 hb h2))
      · refine ⟨none, ?_⟩
        rintro (_ | F') u h2 h3
        · rfl
        · obtain ⟨b, hb, rfl⟩ := h3
          exact (k ⟨F'.1, F'.2, b, hb, h2⟩).elim) (u := u) (u' := u') (fun k => hu ((m1 u).1 k)) fun k => hu' ((m1 u').1 k)
  exact rt_mono (fun a b r => ⟨fun k => r.1 ((m1 a).2 k), fun k => r.2.1 ((m1 b).2 k), r.2.2⟩) this

end conn

/-! ## 5. Alexander duality as a cited hypothesis -/

/-- A CITED THEOREM, NOT PROVED HERE. Alexander duality, Hatcher, Algebraic Topology, Corollary 3.45, in degree 0: if K is a compact, locally contractible, non-empty, proper subspace of the sphere S^m, the reduced group H_0(S^m ∖ K) is isomorphic to the reduced group H^(m-1)(K). For a finite union K of disjoint subspaces that are homeomorphic to
non-empty compact convex sets this is 0 when m ≥ 2, so S^m ∖ K is connected. (It is empty or all of S^m in the trivial cases, and then the statement holds too.) -/
def AlexanderConn : Prop := ∀ (m : ℕ), 2 ≤ m → ∀ (J : Type) [Finite J] (K : J → Set (EuclideanSpace ℝ (Fin (m + 1)))), (∀ j, K j ⊆ Metric.sphere 0 1) →
  (∀ j, ∃ C : Set (EuclideanSpace ℝ (Fin (m + 1))), Convex ℝ C ∧ IsCompact C ∧ C.Nonempty ∧ Nonempty (K j ≃ₜ C)) → (∀ j j', j ≠ j' → Disjoint (K j) (K j')) → IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 \ ⋃ j, K j)

theorem ve_dot {D : ℕ} (v : EV (D + 2)) (p : Fin (D + 1) → ℝ) : v ⬝ᵥ ve p = v 0 + ∑ k, v (Fin.succ k) * p k := by
  unfold ve; rw [dotProduct, Fin.sum_univ_succ]; simp

theorem ve_line {D : ℕ} (v : EV (D + 2)) (p q : Fin (D + 1) → ℝ) (t : ℝ) : v ⬝ᵥ ve (p + t • (q - p)) = v ⬝ᵥ ve p + t * (v ⬝ᵥ ve q - v ⬝ᵥ ve p) := by
  simp only [ve_dot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have : ∑ k, v (Fin.succ k) * (p k + t * (q k - p k)) = ∑ k, v (Fin.succ k) * p k + t * (∑ k, v (Fin.succ k) * q k - ∑ k, v (Fin.succ k) * p k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

section top

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} {A : Type} {w : Basic E H → A → Fin (D + 1) → ℝ} {Mk : Set (Set A)} {U W : Type} [Fintype U] [Fintype W] {x : Basic E H → U → EV (D + 2)} {l : Basic E H → W → EV (D + 2)} {Z : W → U → Prop} {i : A → U}

/-- ∂X without the disjoint marked facets is connected, by Alexander duality -/
theorem Pre.top_conn (AX : AlexanderConn) (hD : 2 ≤ D) (V : Pre w Mk x l Z i) [Finite A] [Nonempty U] (y : Basic E H) :
    IsPreconnected (Bd (l y) \ {p | ∃ F ∈ Mk, ∃ f, (∀ u, Z f u ↔ u ∈ i '' F) ∧ p ∈ Ft (l y) f}) := by
  classical
  have P := V.pol y
  have tb := V.tab y
  let c := EuclideanSpace.equiv (Fin (D + 1)) ℝ
  let S : Set (EuclideanSpace ℝ (Fin (D + 1))) := {p | ∀ g, 0 ≤ l y g ⬝ᵥ ve (c p)}
  have co : ∀ g, Continuous fun p : EuclideanSpace ℝ (Fin (D + 1)) => l y g ⬝ᵥ ve (c p) := fun g => (ve_cont _).comp c.continuous
  have Sc : IsClosed S := by
    have : S = ⋂ g, {p | 0 ≤ l y g ⬝ᵥ ve (c p)} := by ext p; simp [S]
    rw [this]; exact isClosed_iInter fun g => isClosed_le continuous_const (co g)
  have cv : ∀ (v : EV (D + 2)) (p q : EuclideanSpace ℝ (Fin (D + 1))) (a b : ℝ), a + b = 1 → v ⬝ᵥ ve (c (a • p + b • q)) = a * (v ⬝ᵥ ve (c p)) + b * (v ⬝ᵥ ve (c q)) := fun v p q a b hab => by
    have e : c (a • p + b • q) = c p + b • (c q - c p) := by
      rw [map_add, map_smul, map_smul, eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]; abel
    rw [e, ve_line, eq_sub_of_add_eq hab]; ring
  have Sv : Convex ℝ S := fun p hp q hq a b ha hb hab g => by
    rw [cv _ _ _ _ _ hab]; exact add_nonneg (mul_nonneg ha (hp g)) (mul_nonneg hb (hq g))
  -- the vertices as points; X is in their hull
  let pt : U → EuclideanSpace ℝ (Fin (D + 1)) := fun v => c.symm fun k => x y v k.succ
  have hull : S ⊆ convexHull ℝ (Set.range pt) := fun p hp => by
    obtain ⟨a, a0, ha⟩ := P.comp _ hp
    have h1 : ∑ v, a v = 1 := by
      have := congrFun ha 0
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, V.crd, smul_eq_mul, mul_one] at this
      exact this.symm
    have h2 : p = ∑ v, a v • pt v := c.injective (funext fun k => by
      have := congrFun ha k.succ
      rw [Finset.sum_apply] at this
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, pt, ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply] at this ⊢
      exact this)
    rw [h2]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => a0 v) h1 fun v _ => subset_convexHull ℝ _ ⟨v, rfl⟩
  have Sb : Bornology.IsBounded S := ((isBounded_convexHull.2 (Set.finite_range pt).isBounded)).subset hull
  have Sk : IsCompact S := Metric.isCompact_of_isClosed_isBounded Sc Sb
  -- an inner point
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin (D + 1)), ∀ g, 0 < l y g ⬝ᵥ ve (c q) := by
    obtain ⟨p, hp⟩ := PT4.Dd.inner_vec P
    obtain ⟨a, a0, ha⟩ := P.comp p fun g => (hp g).le
    have p0 : p 0 = ∑ v, a v := by
      rw [ha, Finset.sum_apply]; exact Finset.sum_congr rfl fun v _ => by rw [Pi.smul_apply, V.crd, smul_eq_mul, mul_one]
    have pp : 0 < p 0 := by
      refine lt_of_le_of_ne (p0 ▸ Finset.sum_nonneg fun v _ => a0 v) fun k => ?_
      rw [p0] at k
      have z := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => a0 v).1 k.symm
      have : p = 0 := by rw [ha]; exact Finset.sum_eq_zero fun v hv => by rw [z v hv, zero_smul]
      obtain ⟨g, -⟩ := on_one P (by omega) (Classical.arbitrary U)
      have hg := hp g
      rw [this, dotProduct_zero] at hg
      exact lt_irrefl _ hg
    refine ⟨c.symm fun k => (p 0)⁻¹ * p k.succ, fun g => ?_⟩
    have e : ve (c (c.symm fun k => (p 0)⁻¹ * p k.succ)) = (p 0)⁻¹ • p := funext fun k => by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine Fin.cases ?_ (fun k => ?_) k
      · show (1 : ℝ) = (p 0)⁻¹ * p 0; rw [inv_mul_cancel₀ pp.ne']
      · rfl
    rw [e, dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 pp) (hp g)
  have op : IsOpen {p : EuclideanSpace ℝ (Fin (D + 1)) | ∀ g, 0 < l y g ⬝ᵥ ve (c p)} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun g => isOpen_lt continuous_const (co g)
  have inn : interior S = {p | ∀ g, 0 < l y g ⬝ᵥ ve (c p)} := by
    refine Set.Subset.antisymm (fun p hp g => ?_) (interior_maximal (fun p hp g => (hp g).le) op)
    refine lt_of_le_of_ne (interior_subset hp g) fun k => ?_
    -- a point of the interior on a facet: go on beyond it, away from q
    have t : Filter.Tendsto (fun t : ℝ => (1 + t) • p + (-t) • q) (nhds 0) (nhds p) := by
      have : Continuous fun t : ℝ => (1 + t) • p + (-t) • q := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 (t.eventually (mem_interior_iff_mem_nhds.1 hp))
    have h := he (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith) g
    rw [cv _ _ _ _ _ (by ring), ← k] at h
    have := hq g
    nlinarith
  have fr : ∀ p, p ∈ frontier S ↔ c p ∈ Bd (l y) := fun p => by
    rw [frontier, Sc.closure_eq, inn]
    constructor
    · rintro ⟨h1, h2⟩
      have h2 : ¬ ∀ g, 0 < l y g ⬝ᵥ ve (c p) := h2
      push Not at h2
      obtain ⟨g, hg⟩ := h2
      exact ⟨h1, g, le_antisymm hg (h1 g)⟩
    · rintro ⟨h1, g, hg⟩; exact ⟨h1, fun h => (h g).ne' hg⟩
  obtain ⟨φ, -, -, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall Sv ⟨q, inn ▸ hq⟩ Sb
  have : Finite Mk := Subtype.finite
  choose f hf using V.fac
  let K0 : Mk → Set (EuclideanSpace ℝ (Fin (D + 1))) := fun F => {p | c p ∈ Ft (l y) (f F.1 F.2)}
  have K0S : ∀ F, K0 F ⊆ S := fun F p hp => hp.1
  have K0f : ∀ F, K0 F ⊆ frontier S := fun F p hp => (fr p).2 ⟨hp.1, _, hp.2⟩
  have K0c : ∀ F, IsClosed (K0 F) := fun F => (Ft_closed _ _).preimage c.continuous
  have R := AX D hD Mk (fun F => φ '' K0 F) (fun F => by rw [← h3]; exact Set.image_mono (K0f F)) (fun F => ?_) (fun F F' n => ?_)
  · -- back to ∂X
    have e : Bd (l y) \ {p | ∃ F ∈ Mk, ∃ f, (∀ u, Z f u ↔ u ∈ i '' F) ∧ p ∈ Ft (l y) f} = (fun z => c (φ.symm z)) '' (Metric.sphere 0 1 \ ⋃ F, φ '' K0 F) := by
      ext p; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨φ (c.symm p), ⟨?_, fun k => h2 ?_⟩, by simp⟩
        · rw [← h3]; exact ⟨_, (fr _).2 (by simpa using h1), rfl⟩
        · obtain ⟨F, p', hp', q⟩ := Set.mem_iUnion.1 k
          have : p' = c.symm p := φ.injective q
          subst this
          exact ⟨F.1, F.2, f F.1 F.2, hf F.1 F.2, by simpa [K0] using hp'⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        rw [← h3] at h1
        obtain ⟨p, hp, rfl⟩ := h1
        simp only [Homeomorph.symm_apply_apply]
        refine ⟨(fr p).1 hp, ?_⟩
        rintro ⟨F, hF, g, hg, k⟩
        refine h2 (Set.mem_iUnion.2 ⟨⟨F, hF⟩, p, ?_, rfl⟩)
        obtain ⟨r, hr⟩ := P.kf g (l y (f F hF)) fun v hv => (tb _ _).2 ((hf F hF v).2 ((hg v).1 ((tb _ _).1 hv)))
        exact ⟨k.1, by rw [hr, smul_dotProduct, k.2, smul_zero]⟩
    rw [e]
    exact R.image _ (c.continuous.comp φ.symm.continuous).continuousOn
  · -- each marked facet is a compact convex set
    refine ⟨K0 F, fun p hp q hq a b ha hb hab => ⟨Sv (K0S F hp) (K0S F hq) ha hb hab, ?_⟩, Sk.of_isClosed_subset (K0c F) (K0S F), ?_, ⟨(φ.image (K0 F)).symm⟩⟩
    · rw [cv _ _ _ _ _ hab, hp.2, hq.2]; ring
    · obtain ⟨v, hv⟩ := on_one (PT4.Jl.Pol.sw P) (by omega) (f F.1 F.2)
      have e : ve (c (pt v)) = x y v := funext fun k => by
        simp only [pt, ContinuousLinearEquiv.apply_symm_apply]
        refine Fin.cases ?_ (fun k => ?_) k
        · exact (V.crd y v).symm
        · rfl
      exact ⟨pt v, fun g => by rw [e]; exact P.nn g v, by rw [e, dotProduct_comm]; exact hv⟩
  · -- the marked facets are disjoint
    rw [Set.disjoint_image_iff φ.injective, Set.disjoint_left]
    intro p h1 h2
    obtain ⟨a, a0, ha⟩ := P.comp _ h1.1
    have on : ∀ g, l y g ⬝ᵥ ve (c p) = 0 → ∀ v, a v ≠ 0 → Z g v := fun g h v hv => by
      rw [ha, dotProduct_sum] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (a0 v) (P.nn g v)).1 h v (Finset.mem_univ v)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (tb _ _).1 ((mul_eq_zero.1 this).resolve_left hv)
    obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
      by_contra q; push Not at q
      have : ve (c p) = 0 := by rw [ha]; exact Finset.sum_eq_zero fun v _ => by rw [q v, zero_smul]
      exact one_ne_zero (congrFun this 0)
    obtain ⟨b, hb, q1⟩ := (hf F.1 F.2 v).1 (on _ h1.2 v hv)
    obtain ⟨b', hb', q2⟩ := (hf F'.1 F'.2 v).1 (on _ h2.2 v hv)
    have : b' = b := V.inj (q2.trans q1.symm)
    subst this
    exact n (Subtype.ext (V.dis _ F.2 _ F'.2 _ hb hb'))

end top

/-! ## 6. The step -/

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_prep (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Prepared w Mk x l Z i := by
  obtain ⟨U, W, i1, i2, x, l, Z, i, V⟩ := ends D hD s E H ne A w wr hw wc Mk mk dis
  exact ⟨U, W, i1, i2, x, l, Z, i, V.done fun u u' h h' => V.con_lib hD ⟨_, ne.some_mem⟩ h h'⟩

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_prep_alexander (AX : AlexanderConn) (D : ℕ) (hD : 3 ≤ D) (s : Type) (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (A : Type) [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ)
    (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Mk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Mk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U), Prepared w Mk x l Z i := by
  obtain ⟨U, W, i1, i2, x, l, Z, i, V⟩ := ends D hD s E H ne A w wr hw wc Mk mk dis
  obtain ⟨u0, -⟩ := V.two
  have : Nonempty U := ⟨u0⟩
  exact ⟨U, W, i1, i2, x, l, Z, i, V.done fun u u' h h' => V.con_top ⟨_, ne.some_mem⟩ (V.top_conn AX (by omega) _) h h'⟩

end MarkedFacetsShort.PreparedBoundary.Pr
