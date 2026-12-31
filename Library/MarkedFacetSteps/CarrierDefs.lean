/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.GlueInside
public import Library.Family.WithMarkedFacets
public import Library.FacetLists.Reg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `IsForm`: `h` is a form of the facet `F` of `x`: an affine function (coefficients: constant term first) that is non-negative on the vertices and zero exactly on the vertices in `F`. `Eg`: The edges of the graph `Γ_0`: the edges of the polytope with both ends in `V0`. `Carrier`: a CARRIER over the basic set `S = Basic E H`, of dimension `d = D + 1`: a family of `d`-polytopes with vertices regular in `y` and one face lattice, and a set `V0` of names with (P1), (P2), (P3). `Tab`: The words (P1), (P2), (P3) on a table.

=== STATEMENTS
* zero_facet : The zero sets of the forms of a double description are the facets
* facet_zero : Each facet is the zero set of a form of the double description
* line_of_rank : The vectors that are zero on a space of forms of rank `D + 1` are a line
* card_tab : The number of the facets at a vertex, read from the table
* Carrier.tab : The table of a carrier, with the closure of each face
* closure_of : The closure of a face in a double description: a vertex outside the face is off some form through the face
-/

/-! # Marked facet steps: carrier defs

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PaperM.Car

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PT4.Dma.C1 (Fc ve)

open PT4.Coo (hpoly_ve vf_ve jd_ve Jd)

open PT4.Fac (fcv fam_pol)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (IsFacet)

section

variable {D : ℕ} {W : Type}

/-- `h` is a form of the facet `F` of `x`: an affine function (coefficients: constant term first) that is non-negative on the vertices and zero exactly on the vertices in `F` -/
def IsForm (x : W → Fin (D + 1) → ℝ) (F : Set W) (h : EV (D + 2)) : Prop := (∀ v, 0 ≤ h ⬝ᵥ ve (x v)) ∧ ∀ v, h ⬝ᵥ ve (x v) = 0 ↔ v ∈ F

/-- the edges of the graph `Γ_0`: the edges of the polytope with both ends in `V0` -/
def Eg (x : W → Fin (D + 1) → ℝ) (V0 : Set W) (v v' : W) : Prop := v ∈ V0 ∧ v' ∈ V0 ∧ v ≠ v' ∧ IsFace x {v, v'}

/-- a CARRIER over the basic set `S = Basic E H`, of dimension `d = D + 1`: a family of `d`-polytopes with vertices regular in `y` and one face lattice, and a set `V0` of names with (P1), (P2), (P3) -/
structure Carrier {s : Type} (E H : Finset (MvPolynomial s ℚ)) (X : Basic E H → W → Fin (D + 1) → ℝ) (V0 : Set W) : Prop where
  poly : ∀ y, IsPolytope (X y)
  same : ∀ y y', IsCombIso (X y) (X y') (Equiv.refl W)
  reg : ∀ v k, Reg E H fun y => X y v k
  P1 : ∀ y, ∀ v ∈ V0, Nat.card {F : Set W // IsFacet (X y) F ∧ v ∈ F} = D + 1
  P2 : ∀ y, (∀ v ∈ V0, ∀ v' ∈ V0, Relation.ReflTransGen (Eg (X y) V0) v v') ∧ ∃ v v', Eg (X y) V0 v v'
  P3 : ∀ y, ∀ a ∉ V0, finrank ℝ (Submodule.span ℝ {h : EV (D + 2) | ∃ F, IsFacet (X y) F ∧ a ∈ F ∧ (∃ v ∈ V0, v ∈ F) ∧ IsForm (X y) F h}) = D + 1

theorem fc_ve [Fintype W] (x : W → Fin (D + 1) → ℝ) (Z : Set W) : Fc (fun v => ve (x v)) Z ↔ IsFace x Z := fcv.symm.trans (vf_ve x Z)

theorem ve_ne (p : Fin (D + 1) → ℝ) : ve p ≠ 0 := fun h => by
  have := congrFun h 0
  exact one_ne_zero (show (1 : ℝ) = 0 from this)

/-- the zero sets of the forms of a double description are the facets -/
theorem zero_facet [Fintype W] {Φ : Type} [Fintype Φ] {x : W → Fin (D + 1) → ℝ} {l : Φ → EV (D + 2)} {Z : Φ → W → Prop} (P : Pol (fun v => ve (x v)) l) (tb : ∀ f v, l f ⬝ᵥ ve (x v) = 0 ↔ Z f v) (f : Φ) : IsFacet x {v | Z f v} := by
  have pz : ∀ v, ¬ Z f v → 0 < l f ⬝ᵥ ve (x v) := fun v h => lt_of_le_of_ne (P.nn f v) fun k => h ((tb f v).1 k.symm)
  refine ⟨(fc_ve x _).1 ⟨l f, fun v hv => (tb f v).2 hv, fun v hv => pz v hv⟩, fun k => ?_, fun Z' hZ s => ?_⟩
  · obtain ⟨v, hv⟩ := P.nz f
    have : Z f v := by have : v ∈ {v | Z f v} := by rw [k]; trivial
                       exact this
    rw [(tb f v).2 this] at hv; exact lt_irrefl _ hv
  · obtain ⟨q, q0, q1⟩ := (fc_ve x Z').2 hZ
    obtain ⟨c, rfl⟩ := P.kf f q fun v hv => q0 v (s ((tb f v).1 hv))
    by_cases c0 : c = 0
    · right
      refine Set.eq_univ_of_forall fun v => ?_
      by_contra k
      have := q1 v k
      rw [c0, zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this
    · left
      refine Set.Subset.antisymm (fun v hv => ?_) s
      have := q0 v hv
      rw [smul_dotProduct, smul_eq_mul] at this
      exact (tb f v).1 ((mul_eq_zero.1 this).resolve_left c0)

theorem zero_inj [Fintype W] {Φ : Type} [Fintype Φ] {x : W → EV (D + 2)} {l : Φ → EV (D + 2)} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) {f g : Φ} (h : ∀ v, Z f v ↔ Z g v) : f = g := by
  obtain ⟨c, hc⟩ := P.kf g (l f) fun v hv => (tb f v).2 ((h v).2 ((tb g v).1 hv))
  exact P.jf g f c hc

/-- each facet is the zero set of a form of the double description -/
theorem facet_zero [Fintype W] {Φ : Type} [Fintype Φ] {x : W → Fin (D + 1) → ℝ} {l : Φ → EV (D + 2)} {Z : Φ → W → Prop} (P : Pol (fun v => ve (x v)) l) (tb : ∀ f v, l f ⬝ᵥ ve (x v) = 0 ↔ Z f v)
    {F : Set W} (hF : IsFacet x F) : ∃ f, ∀ v, Z f v ↔ v ∈ F := by
  obtain ⟨q, q0, q1⟩ := (fc_ve x F).2 hF.1
  obtain ⟨a, ha⟩ : ∃ a, a ∉ F := by by_contra k; push Not at k; exact hF.2.1 (Set.eq_univ_of_forall k)
  -- a form that is zero on F and not at a
  have ex : ∃ f, (∀ v ∈ F, Z f v) ∧ ¬ Z f a := by
    by_contra k; push Not at k
    -- the sum of the vertices in F lies on every form through F, so a does also
    obtain ⟨b, hb⟩ : ∃ b : EV (D + 2), b = ∑ v ∈ (Set.toFinite F).toFinset, ve (x v) := ⟨_, rfl⟩
    have b0 : ∀ f, l f ⬝ᵥ b = 0 → l f ⬝ᵥ ve (x a) = 0 := fun f hf => by
      rw [hb, dotProduct_sum] at hf
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => P.nn f v).1 hf
      exact (tb f a).2 (k f fun v hv => (tb f v).1 (this v ((Set.toFinite F).mem_toFinset.2 hv)))
    have qb : q ⬝ᵥ b = 0 := by rw [hb, dotProduct_sum]; exact Finset.sum_eq_zero fun v hv => q0 v ((Set.toFinite F).mem_toFinset.1 hv)
    -- b - t a is in the cone for small t
    have bn : ∀ f, 0 ≤ l f ⬝ᵥ b := fun f => by rw [hb, dotProduct_sum]; exact Finset.sum_nonneg fun v _ => P.nn f v
    have big : ∃ M : ℝ, 0 < M ∧ ∀ f, 0 ≤ l f ⬝ᵥ (M • b - ve (x a)) := by
      classical
      refine ⟨1 + ∑ f, l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b, by have : 0 ≤ ∑ f, l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b := Finset.sum_nonneg fun f _ => div_nonneg (P.nn f a) (bn f); linarith, fun f => ?_⟩
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rcases (bn f).eq_or_lt with h | h
      · rw [b0 f h.symm, ← h, mul_zero, sub_zero]
      · have h1 : l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b ≤ ∑ f, l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b := Finset.single_le_sum (f := fun f => l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b) (fun f _ => div_nonneg (P.nn f a) (bn f)) (Finset.mem_univ f)
        have h2 : l f ⬝ᵥ ve (x a) = l f ⬝ᵥ ve (x a) / l f ⬝ᵥ b * l f ⬝ᵥ b := (div_mul_cancel₀ _ h.ne').symm
        nlinarith [mul_le_mul_of_nonneg_right h1 h.le]
    obtain ⟨M, M0, hM⟩ := big
    obtain ⟨c, c0, hc⟩ := P.comp _ hM
    have := congrArg (q ⬝ᵥ ·) hc
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, qb, mul_zero, zero_sub, dotProduct_sum] at this
    have h1 : 0 ≤ ∑ v, c v * q ⬝ᵥ ve (x v) := Finset.sum_nonneg fun v _ => mul_nonneg (c0 v) (by
      by_cases hv : v ∈ F
      · rw [q0 v hv]
      · exact (q1 v hv).le)
    have h2 := q1 a ha
    linarith
  obtain ⟨f, f1, f2⟩ := ex
  rcases hF.2.2 _ (zero_facet P tb f).1 f1 with k | k
  · exact ⟨f, fun v => Set.ext_iff.1 k v⟩
  · exact (f2 (Set.eq_univ_iff_forall.1 k a)).elim

/-- the vectors that are zero on a space of forms of rank `D + 1` are a line -/
theorem line_of_rank {A : Set (EV (D + 2))} (h : finrank ℝ (Submodule.span ℝ A) = D + 1) {p : EV (D + 2)} (hp : p ≠ 0) (p0 : ∀ a ∈ A, a ⬝ᵥ p = 0) {z : EV (D + 2)} (z0 : ∀ a ∈ A, a ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • p := by
  let T := dotProductEquiv ℝ (Fin (D + 2))
  let U : Submodule ℝ (Dual ℝ (EV (D + 2))) := (Submodule.span ℝ A).map T.toLinearMap
  have hU : finrank ℝ U = D + 1 := by rw [← h]; exact LinearEquiv.finrank_map_eq T _
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  rw [hU, finrank_fin_fun] at h1
  have mem : ∀ z : EV (D + 2), (∀ a ∈ A, a ⬝ᵥ z = 0) → z ∈ U.dualCoannihilator := fun z hz => by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨u, hu, rfl⟩
    show u ⬝ᵥ z = 0
    induction hu using Submodule.span_induction with
    | mem a ha => exact hz a ha
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (show finrank ℝ U.dualCoannihilator = 1 by omega) (x := ⟨p, mem p p0⟩) (fun k => hp (congrArg Subtype.val k)) ⟨z, mem z z0⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem rank_of_line {A : Set (EV (D + 2))} {p : EV (D + 2)} (hp : p ≠ 0) (p0 : ∀ a ∈ A, a ⬝ᵥ p = 0) (h : ∀ z : EV (D + 2), (∀ a ∈ A, a ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • p) : finrank ℝ (Submodule.span ℝ A) = D + 1 := by
  let T := dotProductEquiv ℝ (Fin (D + 2))
  let U : Submodule ℝ (Dual ℝ (EV (D + 2))) := (Submodule.span ℝ A).map T.toLinearMap
  have hU : finrank ℝ U = finrank ℝ (Submodule.span ℝ A) := LinearEquiv.finrank_map_eq T _
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  rw [hU, finrank_fin_fun] at h1
  have e : U.dualCoannihilator = Submodule.span ℝ {p} := by
    ext z
    rw [Submodule.mem_dualCoannihilator, Submodule.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := h z fun a ha => hz (T a) ⟨a, Submodule.subset_span ha, rfl⟩
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩ _ ⟨u, hu, rfl⟩
      show u ⬝ᵥ c • p = 0
      rw [dotProduct_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      induction hu using Submodule.span_induction with
      | mem a ha => exact p0 a ha
      | zero => exact zero_dotProduct _
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  rw [e, finrank_span_singleton hp] at h1
  omega

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- the words (P1), (P2), (P3) on a table -/
structure Tab [Fintype W] {Φ : Type} [Fintype Φ] (x : Basic E H → W → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → W → Prop) (V0 : Set W) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ Z f v
  xr : ∀ v a, Reg E H fun y => x y v a
  lr : ∀ f a, Reg E H fun y => l y f a
  P1 : ∀ g ∈ V0, Nat.card {f // Z f g} = D + 1
  P2 : (∀ g ∈ V0, ∀ g' ∈ V0, Relation.ReflTransGen (fun g g' => g ∈ V0 ∧ g' ∈ V0 ∧ g ≠ g' ∧ ∀ u, (∀ f, Z f g → Z f g' → Z f u) → u = g ∨ u = g') g g') ∧
    ∃ g g', g ∈ V0 ∧ g' ∈ V0 ∧ g ≠ g' ∧ ∀ u, (∀ f, Z f g → Z f g' → Z f u) → u = g ∨ u = g'
  P3 : ∀ y, ∀ a ∉ V0, ∀ z, (∀ f, Z f a → (∃ g ∈ V0, Z f g) → l y f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • x y a

theorem facesEq {x x' : W → Fin (D + 1) → ℝ} (h : IsCombIso x x' (Equiv.refl W)) (Z : Set W) : IsFace x Z ↔ IsFace x' Z := by
  have := h Z; rwa [show (Equiv.refl W) '' Z = Z from Set.image_id Z] at this

theorem empty_face (x : W → Fin (D + 1) → ℝ) : IsFace x ∅ := (PT4.GConv.isFace_vf _ _).2 ⟨LinearMap.fst ℝ ℝ (Fin (D + 1) → ℝ), by simp, fun v _ => by show (0 : ℝ) < 1; exact one_pos⟩

/-- the number of the facets at a vertex, read from the table -/
theorem card_tab [Fintype W] {Φ : Type} [Fintype Φ] {x : W → Fin (D + 1) → ℝ} {l : Φ → EV (D + 2)} {Z : Φ → W → Prop} (P : Pol (fun v => ve (x v)) l) (tb : ∀ f v, l f ⬝ᵥ ve (x v) = 0 ↔ Z f v) (v : W) :
    Nat.card {f // Z f v} = Nat.card {F : Set W // IsFacet x F ∧ v ∈ F} := by
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨{u | Z f.1 u}, zero_facet P tb f.1, f.2⟩) ⟨fun f g h => ?_, fun F => ?_⟩)
  · exact Subtype.ext (zero_inj P tb fun u => Set.ext_iff.1 (congrArg Subtype.val h) u)
  · obtain ⟨f, hf⟩ := facet_zero P tb F.2.1
    exact ⟨⟨f, (hf v).2 F.2.2⟩, Subtype.ext (Set.ext hf)⟩

/-- the table of a carrier, with the closure of each face -/
theorem Carrier.tab [Fintype W] {X : Basic E H → W → Fin (D + 1) → ℝ} {V0 : Set W} (C : Carrier E H X V0) (y0 : Basic E H) :
    ∃ (Φ : Type) (_ : Fintype Φ) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → W → Prop), Tab (fun y v => ve (X y v)) l Z V0 ∧ ∀ B, IsFace (X y0) B → ∀ w, w ∉ B → ∃ f, (∀ b ∈ B, Z f b) ∧ ¬ Z f w := by
  classical
  have xr : ∀ v a, Reg E H fun y => ve (X y v) a := fun v a => by
    refine Fin.cases ?_ (fun k => ?_) a
    · exact PT4.Fa.Reg.one
    · exact C.reg v k
  have : Nonempty W := (C.P2 y0).2.elim fun v _ => ⟨v⟩
  obtain ⟨Φ, i, l, Z, P, tb, lr, cl⟩ := fam_pol (n := D + 2) (x := fun y v => ve (X y v)) (L := {Z | IsFace (X y0) Z}) xr y0 (fun y => (hpoly_ve (C.poly y)).1) (fun y Z => (fc_ve _ _).trans (facesEq (C.same y y0) Z)) (empty_face _) fun a => PT4Fin.face_vertex _ (C.poly y0).2 a
  have eg : ∀ {g g'}, Eg (X y0) V0 g g' → g ∈ V0 ∧ g' ∈ V0 ∧ g ≠ g' ∧ ∀ u, (∀ f, Z f g → Z f g' → Z f u) → u = g ∨ u = g' := fun {g g'} h => ⟨h.1, h.2.1, h.2.2.1, fun u hu => by
    by_contra k
    obtain ⟨f, f1, f2⟩ := cl _ h.2.2.2 u k
    exact f2 (hu f (f1 g (.inl rfl)) (f1 g' (.inr rfl)))⟩
  refine ⟨Φ, i, l, Z, ⟨P, tb, xr, lr, fun g hg => (card_tab (P y0) (tb y0) g).trans (C.P1 y0 g hg), ⟨fun g hg g' hg' => Relation.ReflTransGen.mono (fun _ _ h => eg h) _ _ ((C.P2 y0).1 g hg g' hg'), ?_⟩, fun y a ha z hz => ?_⟩, cl⟩
  · obtain ⟨g, g', h⟩ := (C.P2 y0).2; exact ⟨g, g', eg h⟩
  · refine line_of_rank (C.P3 y a ha) (ve_ne _) (fun h hh => ?_) fun h hh => ?_
    · obtain ⟨F, -, h2, -, h4⟩ := hh; exact (h4.2 a).2 h2
    · obtain ⟨F, h1, h2, ⟨g, g1, g2⟩, h4⟩ := hh
      obtain ⟨f, hf⟩ := facet_zero (P y) (tb y) h1
      obtain ⟨c, rfl⟩ := (P y).kf f h fun v hv => (h4.2 v).2 ((hf v).1 ((tb y f v).1 hv))
      rw [smul_dotProduct, hz f ((hf a).2 h2) ⟨g, g1, (hf g).2 g2⟩, smul_zero]

/-- the closure of a face in a double description: a vertex outside the face is off some form through the face -/
theorem closure_of [Fintype W] {Φ : Type} [Fintype Φ] {x : W → EV (D + 2)} {l : Φ → EV (D + 2)} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) {B : Set W} (h : ∀ w, w ∉ B → ∃ f, (∀ b ∈ B, Z f b) ∧ ¬ Z f w) : Fc x B := by
  classical
  refine ⟨∑ f ∈ Finset.univ.filter fun f => ∀ b ∈ B, Z f b, l f, fun v hv => ?_, fun v hv => ?_⟩
  · rw [sum_dotProduct]; exact Finset.sum_eq_zero fun f hf => (tb f v).2 ((Finset.mem_filter.1 hf).2 v hv)
  · obtain ⟨f, f1, f2⟩ := h v hv
    rw [sum_dotProduct]
    exact Finset.sum_pos' (fun f _ => P.nn f v) ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, f1⟩, lt_of_le_of_ne (P.nn f v) fun k => f2 ((tb f v).1 k.symm)⟩

end

end PaperM.Car
