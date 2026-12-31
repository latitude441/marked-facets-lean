/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CarrierDefs
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.MarkedFacets
public import Library.DisjointFacesFree.EdgeLemmas

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `ix`: The names of the facets, those at the corner first. `Nm`: The coordinates in which the constant form `h_0 + .. + h_D` is the first one.

=== STATEMENTS
* pol_lin : a linear image of a double description, with the vertices scaled by positive numbers
* closure_fwd : a face contains each vertex that lies on all facets through the face
* carrier_of_tables : Polytopes with one table of facets, all vertices of one facet simple, and (P3): a carrier whose set `V0` is this facet
* corner : THE FRAME AT A CHOSEN SIMPLE VERTEX `u` WITH A CHOSEN FIRST FACET `f0`: the corner goes to `t e`, the facet forms at `u` to the first coordinates
* two_facets : In the frame of a corner of dimension at least 3, two facets at the corner have another common vertex
* shear : The shear of a corner
-/

/-! # Marked facet steps: carrier sum tools

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PaperM.Car

open PT4.Dm (EV Pol dv vd dv_dot)

open PT4.Fp (Reg)

open PT4.Dma.C1 (Fc ve)

open PT4.Dd (Cor1 eh ez eh_ez)

open PT4.Dma (hS shE shF shE_app sh_dot pol_sh hS_ez fm fm_det fm_reg fm_l fm_c vm_app pol_tr pol_rn)

open PT4.Pa (iv iv_mul mul_iv)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (IsFacet)

/-! ## 1. Linear images -/
/-- a linear image of a double description, with the vertices scaled by positive numbers -/
theorem pol_lin {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x x2 : V → EV m} {l : Φ → EV m} (P : Pol x l) (T : EV m ≃ₗ[ℝ] EV m) {c : V → ℝ} (c0 : ∀ v, 0 < c v) (h : ∀ v, T (x v) = c v • x2 v) :
    ∃ l2 : Φ → EV m, Pol x2 l2 ∧ ∀ f z, l2 f ⬝ᵥ T z = l f ⬝ᵥ z := by
  let l2 : Φ → EV m := fun f => dv ((vd (l f)).comp T.symm.toLinearMap)
  have e2 : ∀ f z, l2 f ⬝ᵥ T z = l f ⬝ᵥ z := fun f z => by
    show dv _ ⬝ᵥ T z = _
    rw [dv_dot]; show l f ⬝ᵥ T.symm (T z) = _; rw [T.symm_apply_apply]
  have ex : ∀ (q : EV m) v, q ⬝ᵥ T (x v) = c v * q ⬝ᵥ x2 v := fun q v => by rw [h, dotProduct_smul, smul_eq_mul]
  have ev : ∀ f v, l f ⬝ᵥ x v = c v * l2 f ⬝ᵥ x2 v := fun f v => by rw [← e2, ex]
  have z0 : ∀ f v, l2 f ⬝ᵥ x2 v = 0 → l f ⬝ᵥ x v = 0 := fun f v k => by rw [ev, k, mul_zero]
  have z1 : ∀ f v, l f ⬝ᵥ x v = 0 → l2 f ⬝ᵥ x2 v = 0 := fun f v k => by rw [ev] at k; exact (mul_eq_zero.1 k).resolve_left (c0 v).ne'
  have xe : ∀ v, x2 v = (c v)⁻¹ • T (x v) := fun v => by rw [h, smul_smul, inv_mul_cancel₀ (c0 v).ne', one_smul]
  refine ⟨l2, ⟨fun f i => ?_, ?_, fun f => ?_, fun i y k => ?_, fun f y k => ?_, fun i j k hk => ?_, fun f g k hk => ?_, fun y k => ?_⟩, e2⟩
  · exact nonneg_of_mul_nonneg_right (by rw [← ev]; exact P.nn f i) (c0 i)
  · obtain ⟨p, hp⟩ := P.pos
    refine ⟨dv ((vd p).comp T.symm.toLinearMap), fun i => ?_⟩
    rw [xe, dotProduct_smul, dv_dot]
    refine mul_pos (inv_pos.2 (c0 i)) ?_
    show 0 < p ⬝ᵥ T.symm (T (x i)); rw [T.symm_apply_apply]; exact hp i
  · obtain ⟨i, hi⟩ := P.nz f
    exact ⟨i, pos_of_mul_pos_right (by rw [← ev]; exact hi) (c0 i).le⟩
  · obtain ⟨y, rfl⟩ := T.surjective y
    obtain ⟨a, ha⟩ := P.kv i y fun f hf => by have := k f (z1 f i hf); rwa [e2] at this
    exact ⟨a * c i, by rw [ha, map_smul, h, smul_smul]⟩
  · obtain ⟨a, ha⟩ := P.kf f (dv ((vd y).comp T.toLinearMap)) fun i hi => by
      rw [dv_dot]; show y ⬝ᵥ T (x i) = 0; rw [ex, k i (z1 f i hi), mul_zero]
    refine ⟨a, dotProduct_eq _ _ fun z => ?_⟩
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [smul_dotProduct, e2, ← smul_dotProduct, ← ha, dv_dot]; rfl
  · refine P.iv i j (c j * k * (c i)⁻¹) (T.injective ?_)
    rw [h, hk, map_smul, h, smul_smul, smul_smul, inv_mul_cancel_right₀ (c0 i).ne']
  · refine P.jf f g k (dotProduct_eq _ _ fun z => ?_)
    rw [← e2, hk, smul_dotProduct, e2, smul_dotProduct]
  · obtain ⟨y, rfl⟩ := T.surjective y
    obtain ⟨a, a0, ha⟩ := P.comp y fun f => by rw [← e2]; exact k f
    refine ⟨fun i => a i * c i, fun i => mul_nonneg (a0 i) (c0 i).le, ?_⟩
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_smul]

section

variable {D : ℕ} {W : Type} [Fintype W]

/-- a face contains each vertex that lies on all facets through the face -/
theorem closure_fwd {m : ℕ} {Φ : Type} [Fintype Φ] {x : W → EV m} {l : Φ → EV m} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) {B : Set W} (hB : Fc x B) (a : W) (ha : a ∉ B) :
    ∃ f, (∀ v ∈ B, Z f v) ∧ ¬ Z f a := by
  classical
  obtain ⟨q, q0, q1⟩ := hB
  by_contra k; push Not at k
  let b : EV m := ∑ v ∈ (Set.toFinite B).toFinset, x v
  have hb : ∀ q : EV m, q ⬝ᵥ b = ∑ v ∈ (Set.toFinite B).toFinset, q ⬝ᵥ x v := fun q => dotProduct_sum _ _ _
  have b0 : ∀ f, l f ⬝ᵥ b = 0 → l f ⬝ᵥ x a = 0 := fun f hf => by
    rw [hb] at hf
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => P.nn f v).1 hf
    exact (tb f a).2 (k f fun v hv => (tb f v).1 (this v ((Set.toFinite B).mem_toFinset.2 hv)))
  have qb : q ⬝ᵥ b = 0 := by rw [hb]; exact Finset.sum_eq_zero fun v hv => q0 v ((Set.toFinite B).mem_toFinset.1 hv)
  have bn : ∀ f, 0 ≤ l f ⬝ᵥ b := fun f => by rw [hb]; exact Finset.sum_nonneg fun v _ => P.nn f v
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ f, 0 ≤ l f ⬝ᵥ (M • b - x a) := by
    refine ⟨∑ f, l f ⬝ᵥ x a / l f ⬝ᵥ b, fun f => ?_⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases (bn f).eq_or_lt with h | h
    · rw [b0 f h.symm, ← h, mul_zero, sub_zero]
    · have h1 : l f ⬝ᵥ x a / l f ⬝ᵥ b ≤ ∑ f, l f ⬝ᵥ x a / l f ⬝ᵥ b := Finset.single_le_sum (f := fun f => l f ⬝ᵥ x a / l f ⬝ᵥ b) (fun f _ => div_nonneg (P.nn f a) (bn f)) (Finset.mem_univ f)
      have h2 : l f ⬝ᵥ x a = l f ⬝ᵥ x a / l f ⬝ᵥ b * l f ⬝ᵥ b := (div_mul_cancel₀ _ h.ne').symm
      nlinarith [mul_le_mul_of_nonneg_right h1 h.le]
  obtain ⟨c, c0, hc⟩ := P.comp _ hM
  have := congrArg (q ⬝ᵥ ·) hc
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, qb, mul_zero, zero_sub, dotProduct_sum] at this
  have h1 : 0 ≤ ∑ v, c v * q ⬝ᵥ x v := Finset.sum_nonneg fun v _ => mul_nonneg (c0 v) (by
    by_cases hv : v ∈ B
    · rw [q0 v hv]
    · exact (q1 v hv).le)
  have h2 := q1 a ha
  linarith

theorem poly_of_ve {x : W → Fin (D + 1) → ℝ} (h : PU6.HPoly fun v => ve (x v)) : IsPolytope x := by
  refine ⟨PT4Fin.affine_of_span x ?_, PT4Fin.convexIndependent_of_faces x fun j => ?_⟩
  · have := (PT4.Dm.W.hpoly_map h (PT4.Coo.Jd (D := D)).symm).span
    convert this using 3
    funext i; exact (PT4.Coo.Jd (D := D)).eq_symm_apply.2 rfl
  · obtain ⟨H, a, b⟩ := h.vert j
    exact (PT4.Coo.vf_ve x {j}).1 ⟨H, fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact a, fun i hi => b i hi⟩

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- polytopes with one table of facets, all vertices of one facet simple, and (P3): a carrier whose set `V0` is this facet -/
theorem carrier_of_tables {Φ : Type} [Fintype Φ] {Y : Basic E H → W → Fin (D + 1) → ℝ} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} (hD : 1 ≤ D) (yr : ∀ v k, Reg E H fun y => Y y v k)
    (P : ∀ y, Pol (fun v => ve (Y y v)) (l y)) (tb : ∀ y f v, l y f ⬝ᵥ ve (Y y v) = 0 ↔ Z f v) (f0 : Φ) (g0 : W) (hg : Z f0 g0) (p1 : ∀ v, Z f0 v → Nat.card {f // Z f v} = D + 1)
    (p3 : ∀ y a, ¬ Z f0 a → ∀ z, (∀ f, Z f a → (∃ g, Z f0 g ∧ Z f g) → l y f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • ve (Y y a)) :
    Carrier E H Y {v | Z f0 v} ∧ ∀ y B, IsFacet (Y y) B ↔ ∃ f, B = {v | Z f v} := by
  classical
  have : Nonempty W := ⟨g0⟩
  have fa : ∀ y B, IsFacet (Y y) B ↔ ∃ f, B = {v | Z f v} := fun y B => by
    constructor
    · intro h; obtain ⟨f, hf⟩ := facet_zero (P y) (tb y) h; exact ⟨f, Set.ext fun v => (hf v).symm⟩
    · rintro ⟨f, rfl⟩; exact zero_facet (P y) (tb y) f
  have fc : ∀ y B, IsFace (Y y) B ↔ ∀ w, w ∉ B → ∃ f, (∀ b ∈ B, Z f b) ∧ ¬ Z f w := fun y B => (fc_ve _ _).symm.trans ⟨fun h => closure_fwd (P y) (tb y) h, fun h => closure_of (P y) (tb y) h⟩
  refine ⟨⟨fun y => poly_of_ve (PaperM.pol_hp (P y)), fun y y' B => ?_, yr, fun y v hv => (card_tab (P y) (tb y) v).symm.trans (p1 v hv), fun y => ?_, fun y a ha => ?_⟩, fa⟩
  · rw [show (Equiv.refl W) '' B = B from Set.image_id B, fc, fc]
  · obtain ⟨q, hq⟩ := (P y).pos
    have con : ∀ v ∈ {v | Z f0 v}, ∀ v' ∈ {v | Z f0 v}, Relation.ReflTransGen (Eg (Y y) {v | Z f0 v}) v v' := fun v hv v' hv' => by
      refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _ (PT4.NocE.conn_in (P y) (tb y) {f0} q (v := v) (w := v') (by rintro _ rfl; exact hv) (by rintro _ rfl; exact hv') (hq v) (hq v'))
      refine ⟨h.2.1.1 f0 rfl, h.2.2.1 f0 rfl, h.1.1, (fc y _).2 fun w hw => ?_⟩
      by_contra k; push Not at k
      exact hw (h.1.2 w fun f h1 h2 => k f (by rintro b (rfl | rfl) <;> assumption))
    refine ⟨con, ?_⟩
    -- a second vertex of the facet
    obtain ⟨g1, h1, h2⟩ : ∃ g1, Z f0 g1 ∧ g1 ≠ g0 := by
      by_contra k; push Not at k
      have c1 := p1 g0 hg
      have : Nontrivial {f // Z f g0} := by rw [← Finite.one_lt_card_iff_nontrivial, c1]; omega
      obtain ⟨⟨f1, hf1⟩, h1⟩ := exists_ne (⟨f0, hg⟩ : {f // Z f g0})
      obtain ⟨c, hc⟩ := (P y).kf f0 (l y f1) fun i hi => by rw [k i ((tb y f0 i).1 hi)]; exact (tb y f1 g0).2 hf1
      exact h1 (Subtype.ext ((P y).jf f0 f1 c hc))
    rcases (con g0 hg g1 h1).cases_head with k | ⟨c, k, -⟩
    · exact absurd k.symm h2
    · exact ⟨g0, c, k⟩
  · refine rank_of_line (ve_ne (Y y a)) (fun h hh => ?_) fun z hz => p3 y a ha z fun f h1 ⟨g, h2, h3⟩ => hz (l y f) ⟨_, (fa y _).2 ⟨f, rfl⟩, h1, ⟨g, h2, h3⟩, (P y).nn f, fun v => tb y f v⟩
    obtain ⟨F, -, h2, -, h4⟩ := hh; exact (h4.2 a).2 h2

end

section

variable {D : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem ez_reg (a : Fin (D + 2)) : Reg E H fun _ => ez D a := by
  simp only [ez, Pi.single_apply]; split_ifs
  · exact PT4.Fa.Reg.one
  · exact PT4.Fa.Reg.zero

theorem hS_reg (a : Fin (D + 2)) : Reg E H fun _ => hS D a := by
  simp only [hS, Finset.sum_apply]
  exact PT4.Fp.Reg.sum _ fun j => by
    simp only [eh, Pi.single_apply]; split_ifs
    · exact PT4.Fa.Reg.one
    · exact PT4.Fa.Reg.zero

/-- the names of the facets, those at the corner first -/
def ix {W Φ : Type} {Z : Φ → W → Prop} {u : W} (En : Fin (D + 1) ≃ {f // Z f u}) : Fin (D + 1) ⊕ {f // ¬ Z f u} → Φ := Sum.elim (fun j => (En j).1) Subtype.val

theorem ix_surj {W Φ : Type} {Z : Φ → W → Prop} {u : W} (En : Fin (D + 1) ≃ {f // Z f u}) (f : Φ) : ∃ e, ix En e = f := by
  by_cases h : Z f u
  · exact ⟨.inl (En.symm ⟨f, h⟩), by show (En (En.symm ⟨f, h⟩)).1 = f; rw [En.apply_symm_apply]⟩
  · exact ⟨.inr ⟨f, h⟩, rfl⟩

theorem ix_inj {W Φ : Type} {Z : Φ → W → Prop} {u : W} (En : Fin (D + 1) ≃ {f // Z f u}) : Function.Injective (ix En) := by
  rintro (j | k) (j' | k') h
  · exact congrArg Sum.inl (En.injective (Subtype.ext h))
  · exact absurd (by rw [← show (En j).1 = k'.1 from h]; exact (En j).2) k'.2
  · exact absurd (by rw [show k.1 = (En j').1 from h]; exact (En j').2) k.2
  · exact congrArg Sum.inr (Subtype.ext h)

/-- THE FRAME AT A CHOSEN SIMPLE VERTEX `u` WITH A CHOSEN FIRST FACET `f0`: the corner goes to `t e`, the facet forms at `u` to the first coordinates -/
theorem corner {W Φ : Type} [Fintype W] [Fintype Φ] [DecidableEq W] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {V0 : Set W} (T : Tab x l Z V0)
    {u : W} [Fintype {f // ¬ Z f u}] (hu : u ∈ V0) {f0 : Φ} (hf : Z f0 u) {t : ℚ} (t0 : (t : ℝ) ≠ 0) :
    ∃ (En : Fin (D + 1) ≃ {f // Z f u}) (M : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ), (En 0).1 = f0 ∧ (∀ y, (M y).det ≠ 0) ∧ (∀ a b, Reg E H fun y => M y a b) ∧
      ∀ y, Cor1 (t : ℝ) (fun o : Option {v // v ≠ u} => M y *ᵥ x y (Equiv.optionSubtypeNe u o)) fun f : Fin (D + 1) ⊕ {f // ¬ Z f u} => l y (ix En f) ᵥ* iv (M y) := by
  classical
  have : Finite {f // Z f u} := Finite.of_fintype _
  let E0 : Fin (D + 1) ≃ {f // Z f u} := (Finite.equivFinOfCardEq (T.P1 u hu)).symm
  let En : Fin (D + 1) ≃ {f // Z f u} := (Equiv.swap 0 (E0.symm ⟨f0, hf⟩)).trans E0
  let eF : Fin (D + 1) ⊕ {f // ¬ Z f u} ≃ Φ := Equiv.ofBijective (ix En) ⟨ix_inj En, ix_surj En⟩
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (T.pol y).dc.zx v
    rw [show s y ⬝ᵥ x y v = ∑ f, l y f ⬝ᵥ x y v from sum_dotProduct _ _ _]
    exact Finset.sum_pos' (fun f _ => (T.pol y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((T.pol y).nn f v) hf.symm⟩
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact PT4.Fp.Reg.sum _ fun f => T.lr f a
  let sN : Basic E H → EV (D + 2) := fun y => ((t : ℝ) * (s y ⬝ᵥ x y u)⁻¹) • s y
  have sN0 : ∀ y, sN y ⬝ᵥ x y u = t := fun y => by rw [smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (sp y _).ne', mul_one]
  have sNr : ∀ a, Reg E H fun y => sN y a := fun a => ((PT4.Fp.Reg.const t).mul (PT4.Fa.Reg.inv (PT4.Fa.Reg.dot sr (T.xr _)) fun y => (sp y _).ne')).mul (sr a)
  let M : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => fm (fun m => l y (En m).1) (sN y)
  have Md : ∀ y, (M y).det ≠ 0 := fun y => fm_det (x := x y u) (by rw [sN0]; exact t0) fun z hz => (T.pol y).kv _ z fun f hf => by
    have := hz (En.symm ⟨f, (T.tab y f _).1 hf⟩); rwa [En.apply_symm_apply] at this
  have Mr : ∀ a b, Reg E H fun y => M y a b := fm_reg (fun m a => T.lr _ a) sNr
  refine ⟨En, M, by show (E0 (Equiv.swap 0 (E0.symm ⟨f0, hf⟩) 0)).1 = f0; rw [Equiv.swap_apply_left, E0.apply_symm_apply], Md, Mr, fun y => ⟨pol_rn (pol_tr (T.pol y) (Md y)) (Equiv.optionSubtypeNe u) eF, ?_, fun m => ?_, fun k => ?_⟩⟩
  · show M y *ᵥ x y (Equiv.optionSubtypeNe u none) = _
    rw [Equiv.optionSubtypeNe_none]
    funext a
    refine Fin.lastCases ?_ (fun m => ?_) a
    · rw [fm_l, sN0]; simp [ez]
    · rw [fm_c, (T.tab y _ _).2 (En m).2]; simp [ez, Fin.castSucc_ne_last]
  · funext a
    have e : (l y (En m).1 ᵥ* iv (M y)) a = l y (En m).1 ⬝ᵥ (iv (M y) *ᵥ Pi.single a 1) := vm_app _ _ _
    show (l y (En m).1 ᵥ* iv (M y)) a = _
    rw [e, ← fm_c (fun m => l y (En m).1) (sN y), Matrix.mulVec_mulVec, mul_iv (Md y), Matrix.one_mulVec, eh, Pi.single_apply, Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  · show 0 < (l y k.1 ᵥ* iv (M y)) ⬝ᵥ (M y *ᵥ x y (Equiv.optionSubtypeNe u none))
    rw [PT4.Jc.iv_dot' (Md y), Equiv.optionSubtypeNe_none]; exact lt_of_le_of_ne ((T.pol y).nn _ _) fun q => k.2 ((T.tab y _ _).1 q.symm)

/-- in the frame of a corner of dimension at least 3, two facets at the corner have another common vertex -/
theorem two_facets {V K : Type} [Fintype V] [Fintype K] {t : ℝ} {x : Option V → EV (D + 2)} {l : Fin (D + 1) ⊕ K → EV (D + 2)} (C : Cor1 t x l) (hD : 2 ≤ D) (j j' : Fin (D + 1)) : ∃ v, eh D j ⬝ᵥ x (some v) = 0 ∧ eh D j' ⬝ᵥ x (some v) = 0 := by
  classical
  obtain ⟨i, i1, i2⟩ : ∃ i : Fin (D + 1), i ≠ j ∧ i ≠ j' := by
    have : ({j, j'} : Finset (Fin (D + 1))).card < Fintype.card (Fin (D + 1)) := by
      rw [Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {j, j'}) (t := Finset.univ) (by rwa [Finset.card_univ])
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ⟨i, hi.2.1, hi.2.2⟩
  have ee : ∀ a b : Fin (D + 1), eh D a ⬝ᵥ eh D b = if a = b then 1 else 0 := fun a b => by
    simp only [eh, single_dotProduct, one_mul, Pi.single_apply, Fin.castSucc_inj]
  obtain ⟨M, hM⟩ := PT4.NocE.lift_v (Z := fun f v => l f ⬝ᵥ x v = 0) C.pol (fun _ _ => Iff.rfl) none (z := eh D i) fun f hf => by
    rcases f with a | k
    · rw [C.lh, ee]; split_ifs
      · exact zero_le_one
      · exact le_rfl
    · exact absurd hf (C.k0 k).ne'
  obtain ⟨c, c0, hc⟩ := C.pol.comp _ hM
  by_contra k; push Not at k
  have nn : ∀ a o, 0 ≤ eh D a ⬝ᵥ x o := fun a o => by rw [← C.lh]; exact C.pol.nn _ _
  have h0 : ∀ a, eh D a ⬝ᵥ x none = 0 := fun a => by rw [← C.lh]; exact C.h0 a
  have hz : ∀ a, a ≠ i → ∀ o, c o * eh D a ⬝ᵥ x o = 0 := fun a ha o => by
    have := congrArg (eh D a ⬝ᵥ ·) hc
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] at this
    rw [ee, ite_eq_right ha, h0, mul_zero, add_zero] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun o _ => mul_nonneg (c0 o) (nn a o)).1 this.symm o (Finset.mem_univ o)
  have cz : ∀ v, c (some v) = 0 := fun v => by
    by_contra q
    exact k v ((mul_eq_zero.1 (hz j i1.symm (some v))).resolve_left q) ((mul_eq_zero.1 (hz j' i2.symm (some v))).resolve_left q)
  have := congrArg (eh D i ⬝ᵥ ·) hc
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] at this
  rw [ee, ite_eq_left rfl, h0, mul_zero, add_zero, Fintype.sum_option, h0, mul_zero, zero_add, Finset.sum_eq_zero fun v _ => by rw [cz, zero_mul]] at this
  exact one_ne_zero this

/-- the shear of a corner -/
theorem shear {V K : Type} [Fintype V] [Fintype K] {t : ℝ} {x : Option V → EV (D + 2)} {l : Fin (D + 1) ⊕ K → EV (D + 2)} (C : Cor1 t x l) (n : ℝ) : Cor1 t (fun o => shE D n (x o)) fun f => shF D n (l f) := by
  refine ⟨pol_sh C.pol _, ?_, fun j => ?_, fun k => ?_⟩
  · rw [shE_app, C.v0, dotProduct_smul, hS_ez, smul_zero, mul_zero, zero_smul, add_zero]
  · rw [shF, C.lh, eh_ez, mul_zero, zero_smul, sub_zero]
  · rw [sh_dot]; exact C.k0 k

/-- the coordinates in which the constant form `h_0 + .. + h_D` is the first one -/
noncomputable def Nm (D : ℕ) : EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := LinearEquiv.ofInjectiveEndo
  { toFun := fun z => Fin.cons (hS D ⬝ᵥ z) fun k => z k.succ
    map_add' := fun (a b : EV (D + 2)) => by
      funext i; refine Fin.cases ?_ (fun k => ?_) i
      · exact dotProduct_add (hS D) a b
      · rfl
    map_smul' := fun (c : ℝ) (a : EV (D + 2)) => by
      funext i; refine Fin.cases ?_ (fun k => ?_) i
      · exact dotProduct_smul c (hS D) a
      · rfl } (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h0 : hS D ⬝ᵥ z = 0 := congrFun hz 0
    have h1 : ∀ k : Fin (D + 1), z k.succ = 0 := fun k => congrFun hz k.succ
    have h2 : z 0 = 0 := by
      rw [hS, sum_dotProduct, Finset.sum_congr rfl fun j _ => show eh D j ⬝ᵥ z = z j.castSucc by simp [eh], Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by rw [← Fin.succ_castSucc]; exact h1 _, add_zero] at h0
      exact h0
    funext i; refine Fin.cases h2 h1 i)

theorem Nm_app (z : EV (D + 2)) : Nm D z = Fin.cons (hS D ⬝ᵥ z) fun k => z k.succ := rfl

end

end PaperM.Car
