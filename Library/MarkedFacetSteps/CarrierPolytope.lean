/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CarrierDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
every_carrier_has_a_polytope. (1) The facet forms of X_y are regular functions of y after a suitable choice (`Carrier.tab`), and (P1), (P2), (P3) become statements on the table "facet f contains vertex v". here `Glue.glueAllx`, the same proof with one more clause): each vertex v in V_0 is cut off and replaced by the end of a polytope that carries the coordinates of y along the edges of the graph; the vertices outside V_0 stay. It gives polytopes Q_y with one face lattice, regular in y, whose class space is S, and vectors Jc_y(v) in the cone over X_y, regular in y, that are the image of the cone over Q_y under one linear bijection for each y. (3) The first coordinate of Jc_y(v) is positive, because Jc_y(v) is a non-zero combination of the (1, X_y(w)) with non-negative coefficients. Divide by it: this gives the point J_y(v) in the convex hull of X_y, regular in y, and Q_y is projectively equivalent to J_y. So J_y is a polytope with the same faces. (4) For a vertex a outside V_0 the vector is a positive multiple of (1, X_y(a)), so J_y(a) = X_y(a). A face of X_y without a vertex in V_0 contains all vertices that lie on each facet through it, so it is a face of Q_y and of J_y.

=== STATEMENTS
* Car.proj_of_ve : a linear bijection of the cones is a projective map of the slices
-/

/-! # Marked facet steps: carrier polytope

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PaperM

open PaperM.Car

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PT4.Dma.C1 (Fc ve)

open PT4.Coo (hpoly_ve vf_ve jd_ve Jd)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (IsFacet)

/-- a linear bijection of the cones is a projective map of the slices -/
theorem Car.proj_of_ve {D : ℕ} {V : Type} {q j : V → Fin (D + 1) → ℝ} (T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (k : V → ℝ) (h : ∀ v, 0 < k v ∧ T (ve (q v)) = k v • ve (j v)) : IsProjIso q j (Equiv.refl V) := by
  refine ⟨((Jd (D := D)).trans T).trans Jd.symm, k, fun v => ⟨(h v).1, ?_⟩⟩
  show Jd.symm (T (ve (q v))) = k v • ((1, j v) : ℝ × (Fin (D + 1) → ℝ))
  rw [(h v).2, map_smul]; rfl

/-- SOURCE. In plain words: let X_y (y in S) be a carrier of dimension d >= 4 with the set V_0 of names, and let N be a number. Then there is a d-polytope P with more than N vertices, there are realizations J_y of P inside X_y with vertices regular in y, and a bijection from the classes of the realizations of P to S that is regular in both directions; each realization in the class of y is projectively equivalent to J_y; and each face of X_y without a vertex in V_0 is a face of J_y, with the same names.
HAND PROOF. (1) The facet forms of X_y are regular functions of y after a suitable choice (`Carrier.tab`), and (P1), (P2), (P3) become statements on the table "facet f contains vertex v". here `Glue.glueAllx`, the same proof with one more clause): each vertex v in V_0 is cut off and replaced by the end of a polytope that carries the coordinates of y along the edges of the graph; the vertices outside V_0 stay. It gives polytopes Q_y with one face lattice, regular in y, whose class space is S, and vectors Jc_y(v) in the cone over X_y, regular in y, that are the image of the cone over Q_y under one linear bijection for each y. (3) The first coordinate of Jc_y(v) is positive, because Jc_y(v) is a non-zero combination of the (1, X_y(w)) with non-negative coefficients. Divide by it: this gives the point J_y(v) in the convex hull of X_y, regular in y, and Q_y is projectively equivalent to J_y. So J_y is a polytope with the same faces. (4) For a vertex a outside V_0 the vector is a positive multiple of (1, X_y(a)), so J_y(a) = X_y(a). A face of X_y without a vertex in V_0 contains all vertices that lie on each facet through it, so it is a face of Q_y and of J_y.
FIDELITY. d = D + 1 with D >= 3. S is any non-empty basic set; the paper has a closed one, so this is more. `Carrier` is the list of the paper: polytopes, regular vertices, one face lattice, (P1) with the number of the facets at v, (P2) with the graph on V_0 whose edges are the edges of X_y with both ends in V_0, (P3) with the rank (the dimension of the span) of the forms of the facets through a that meet V_0. P is a polytope with the names V. `PT4.G.Cls P` is the space of the classes of the realizations of P with the quotient topology, `Biregular` is "regular in both directions" (step st:auto then gives fields and topology; the theorem also gives a homeomorphism). "J_y inside X_y" is the inclusion of the convex hulls. "The same names" is the injective map e of the vertices outside V_0, and the theorem gives more: J_y(e a) = X_y(a). The clause on faces is for every set of names without a name in V_0 that is a face of X_y. No cited theorem and no hypothesis. Uniform in d, S and the carrier. -/
theorem every_carrier_has_a_polytope {D : ℕ} (hD : 3 ≤ D) {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W : Type} [Fintype W]
    {X : Basic E H → W → Fin (D + 1) → ℝ} {V0 : Set W} (C : Carrier E H X V0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin (D + 1) → ℝ) (J : Basic E H → V → Fin (D + 1) → ℝ) (e : {a // a ∉ V0} → V) (Θ : PT4.G.Cls P ≃ₜ Basic E H),
      IsPolytope P ∧ N < Fintype.card V ∧
      (∀ y, IsPolytope (J y) ∧ IsCombIso P (J y) (Equiv.refl V) ∧ convexHull ℝ (Set.range (J y)) ⊆ convexHull ℝ (Set.range (X y))) ∧
      (∀ v k, Reg E H fun y => J y v k) ∧
      PT4.G.Biregular Θ.toEquiv ∧
      (∀ (w : PT4.G.Real P) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ IsProjIso (J y) w.1 (Equiv.refl V)) ∧
      Function.Injective e ∧ (∀ y a, J y (e a) = X y a.1) ∧
      ∀ y, ∀ F : Set W, IsFace (X y) F → (∀ v ∈ F, v ∉ V0) → IsFace (J y) (e '' {a | a.1 ∈ F}) := by
  classical
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  obtain ⟨Φ, _, l, Z, T, cl⟩ := C.tab y0
  let A := {a // a ∉ V0}
  let G := {a // a ∈ V0}
  let χ : A ⊕ G → W := Sum.elim Subtype.val Subtype.val
  have χb : Function.Bijective χ := by
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
      · obtain rfl : a = b := h; rfl
      · obtain rfl : a = b := h; exact absurd hb ha
      · obtain rfl : a = b := h; exact absurd ha hb
      · obtain rfl : a = b := h; rfl
    · intro w; by_cases h : w ∈ V0
      · exact ⟨.inr ⟨w, h⟩, rfl⟩
      · exact ⟨.inl ⟨w, h⟩, rfl⟩
  let χe : A ⊕ G ≃ W := Equiv.ofBijective χ χb
  have TF : PT4.Jc.TopFam E H (fun y v => ve (X y (χ v))) l fun f v => Z f (χ v) := by
    refine ⟨fun y => ?_, fun y f v => T.tab y f _, fun v a => T.xr _ a, T.lr, fun g => T.P1 _ g.2, ⟨fun g g' => ?_, ?_⟩, fun y a z hz => ?_⟩
    · have P := T.pol y
      refine ⟨fun f i => P.nn f _, ?_, fun f => ?_, fun i y' h => P.kv _ _ h, fun f y' h => P.kf f y' fun i hi => ?_, fun i j c h => χb.1 (P.iv _ _ c h), P.jf, fun y' h => ?_⟩
      · obtain ⟨p, hp⟩ := P.pos; exact ⟨p, fun i => hp _⟩
      · obtain ⟨i, hi⟩ := P.nz f; obtain ⟨j, rfl⟩ := χb.2 i; exact ⟨j, hi⟩
      · obtain ⟨j, rfl⟩ := χb.2 i; exact h j hi
      · obtain ⟨c, c0, hc⟩ := P.comp y' h
        exact ⟨fun j => c (χ j), fun j => c0 _, hc.trans (χe.sum_comp fun i => c i • ve (X y i)).symm⟩
    · have key : ∀ g g', Relation.ReflTransGen (fun g g' => g ∈ V0 ∧ g' ∈ V0 ∧ g ≠ g' ∧ ∀ u, (∀ f, Z f g → Z f g' → Z f u) → u = g ∨ u = g') g g' → ∀ (h : g ∈ V0) (h' : g' ∈ V0),
          Relation.ReflTransGen (PT4.Jc.Edg fun f v => Z f (χ v)) (⟨g, h⟩ : G) ⟨g', h'⟩ := fun g g' h => by
        induction h with
        | refl => intro h h'; exact .refl
        | tail _ hab ih =>
          intro h h'
          refine (ih h hab.1).tail ⟨fun q => hab.2.2.1 (congrArg Subtype.val q), fun u hu => ?_⟩
          rcases hab.2.2.2 (χ u) hu with k | k
          · exact .inl (χb.1 k)
          · exact .inr (χb.1 k)
      exact key _ _ (T.P2.1 _ g.2 _ g'.2) g.2 g'.2
    · obtain ⟨g, g', h1, h2, h3, h4⟩ := T.P2.2
      refine ⟨⟨g, h1⟩, ⟨g', h2⟩, fun q => h3 (congrArg Subtype.val q), fun u hu => ?_⟩
      rcases h4 (χ u) hu with k | k
      · exact .inl (χb.1 k)
      · exact .inr (χb.1 k)
    · exact T.P3 y a.1 a.2 z fun f h1 ⟨g, h2, h3⟩ => hz f h1 ⟨⟨g, h2⟩, h3⟩
  obtain ⟨V, iV, Q, e, a1, aN, a3, a4, -, -, -, a8, -, a10, ⟨Jc, j1, j2⟩, a11⟩ := Glue.glueAllx D hD s E H ne _ _ _ _ _ _ TF N
  -- the vectors are in the cone over X_y
  have co : ∀ y v, ∃ c : W → ℝ, (∀ i, 0 ≤ c i) ∧ Jc y v = ∑ i, c i • ve (X y i) := fun y v => (T.pol y).comp _ fun f => (j2 y).2.1 f v
  have c1 : ∀ y v (c : W → ℝ), Jc y v = ∑ i, c i • ve (X y i) → Jc y v 0 = ∑ i, c i := fun y v c h => by
    rw [h, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_one (c i)
  have pos : ∀ y v, 0 < Jc y v 0 := fun y v => by
    obtain ⟨c, c0, hc⟩ := co y v
    rw [c1 y v c hc]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => c0 i) fun k => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => c0 i).1 k.symm
    obtain ⟨-, -, T', hT⟩ := j2 y
    have : T' (ve (Q y v)) = 0 := by rw [hT, hc]; exact Finset.sum_eq_zero fun i hi => by rw [z i hi, zero_smul]
    exact ve_ne _ ((map_eq_zero_iff T' T'.injective).1 this)
  let J : Basic E H → V → Fin (D + 1) → ℝ := fun y v k => (Jc y v 0)⁻¹ * Jc y v k.succ
  have vJ : ∀ y v, Jc y v = Jc y v 0 • ve (J y v) := fun y v => by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (mul_one _).symm
    · exact (mul_inv_cancel_left₀ (pos y v).ne' _).symm
  have QJ : ∀ y, IsProjIso (Q y) (J y) (Equiv.refl V) := fun y => by
    obtain ⟨-, -, T', hT⟩ := j2 y
    exact Car.proj_of_ve T' (fun v => Jc y v 0) fun v => ⟨pos y v, (hT v).trans (vJ y v)⟩
  have JQ : ∀ y, IsProjIso (J y) (Q y) (Equiv.refl V) := fun y => PT4.G.proj_symm (QJ y)
  have QJc : ∀ y, IsCombIso (Q y) (J y) (Equiv.refl V) := fun y => PT4.G.proj_comb (QJ y)
  obtain ⟨Θ, b1, b2⟩ := a11 y0
  refine ⟨V, iV, Q y0, J, e, Θ, a3 y0, aN, fun y => ⟨PT4.Face.proj_polytope (a3 y) (QJ y), PT4.G.comb_trans (a4 y0 y) (QJc y), ?_⟩, fun v k => PT4.Fp.Reg.mul (PT4.Fa.Reg.inv (j1 v 0) fun y => (pos y v).ne') (j1 v k.succ), b1, fun w y => ?_, a1, fun y a => ?_, fun y F hF h0 => ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨v, rfl⟩
    obtain ⟨c, c0, hc⟩ := co y v
    have e1 : J y v = ∑ i, ((Jc y v 0)⁻¹ * c i) • X y i := by
      funext k
      show (Jc y v 0)⁻¹ * Jc y v k.succ = _
      have : Jc y v k.succ = ∑ i, c i * X y i k := by rw [hc, Finset.sum_apply]; rfl
      rw [this, Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [e1]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_pos.2 (pos y v)).le (c0 i)) ?_ fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [← Finset.mul_sum, ← c1 y v c hc]; exact inv_mul_cancel₀ (pos y v).ne'
  · rw [b2 w y]
    exact ⟨fun h => PT4.G.proj_trans (JQ y) h, fun h => PT4.G.proj_trans (QJ y) h⟩
  · obtain ⟨c, c0, hc⟩ := (j2 y).1 a
    have h0 : Jc y (e a) 0 = c := by rw [hc]; exact mul_one c
    funext k
    show (Jc y (e a) 0)⁻¹ * Jc y (e a) k.succ = _
    rw [h0, hc]; exact inv_mul_cancel_left₀ c0.ne' _
  · have hF0 : IsFace (X y0) F := (facesEq (C.same y y0) F).1 hF
    refine (facesEq (QJc y) _).1 (a8 _ (fun v hv => ?_) y)
    have hm : χ v ∈ F := by
      by_contra k
      obtain ⟨f, f1, f2⟩ := cl F hF0 (χ v) k
      exact f2 (hv f fun a ha => f1 _ ha)
    rcases v with a | g
    · exact ⟨a, hm, rfl⟩
    · exact absurd g.2 (h0 _ hm)

end PaperM
