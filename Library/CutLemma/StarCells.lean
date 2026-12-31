/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.CutFromSubdivision

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The cells of one star step.
Let theta be the form of f divided by its value at u. The cone is given by theta >= 0 and by m_g - m_g(u) theta >= 0 for the other facets g. A form that is 0 on f and at u is 0.

Notes on the statements. The vector u is the plain sum, which is also in the inner part of the face and in F.

=== STATEMENTS
* `star_facet`: let the cell A contain the set T of rays, and let u be the sum of the rays in T. For each facet f of A that does not contain T the cone over u and the facet f is described by forms with a constant table.
* `star_old`: a cell that does not contain T keeps its table.
* `CD`: a cone with the generators x_o, o in c, that is described by forms with a constant table
* `xs`: the names after a star step: `none` is the new ray, the sum of the rays in τ
-/

/-! # Cut lemma: star cells

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

/-- a cone with the generators x_o, o in c, that is described by forms with a constant table -/
def CD {S : Type} (F : Set (S → ℝ)) {n : ℕ} {N : Type} [Fintype N] (x : S → N → EV n) (c : Finset N) : Prop :=
  ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → N → Prop), (∀ f, CV F fun y => m y f) ∧ (∀ y f, ∀ w ∈ c, 0 ≤ m y f ⬝ᵥ x y w) ∧ (∀ y f, ∀ w ∈ c, m y f ⬝ᵥ x y w = 0 ↔ Z f w) ∧ (∀ f, ∃ w ∈ c, ¬ Z f w) ∧
    (∀ y z, (∀ f, 0 ≤ m y f ⬝ᵥ z) → InS (x y) c z) ∧ ∀ y (q : EV n), (∀ w ∈ c, q ⬝ᵥ x y w = 0) → q = 0

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- the names after a star step: `none` is the new ray, the sum of the rays in τ -/
def xs (v : S → W → EV n) (τ : Finset W) (y : S) (o : Option W) : EV n := o.elim (∑ w ∈ τ, v y w) (v y)

variable {v : S → W → EV n} {τ : Finset W}

theorem span_of {N : Type} {x : N → EV n} {c : Finset N} (h : ∀ q : EV n, (∀ w ∈ c, q ⬝ᵥ x w = 0) → q = 0) : Submodule.span ℝ (Set.range fun w : {w // w ∈ c} => x w.1) = ⊤ := by
  by_contra q
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 q) inferInstance
  obtain ⟨u, hu⟩ : ∃ u : EV n, ∀ z, u ⬝ᵥ z = φ z := rep φ
  have := h u fun w hw => by
    rw [hu]
    have : φ (x w) ∈ (Submodule.span ℝ (Set.range fun w : {w // w ∈ c} => x w.1)).map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
    rwa [hφ, Submodule.mem_bot] at this
  exact φ0 (LinearMap.ext fun z => by rw [← hu, this, zero_dotProduct]; rfl)

/-- the new cell over the facet f of a cell A that contains τ -/
theorem star_facet (hF : FunCls F) {A : Finset W} {Φ : Type} [Fintype Φ] {m : S → Φ → EV n} {Z : Φ → {w // w ∈ A} → Prop} (H : Fam F (fun y (w : {w // w ∈ A}) => v y w.1) m Z) (hτ : τ ⊆ A) (f : Φ) (hf : ∃ w : {w // w ∈ A}, w.1 ∈ τ ∧ ¬ Z f w) :
    ∃ (cc : Finset (Option W)) (θ : S → EV n), CV F θ ∧ CD F (xs v τ) cc ∧ none ∈ cc ∧ (∀ y w, some w ∈ cc ↔ w ∈ A ∧ θ y ⬝ᵥ v y w = 0) ∧ (∀ y, θ y ⬝ᵥ xs v τ y none = 1) ∧ (∀ y, ∀ w ∈ A, 0 ≤ θ y ⬝ᵥ v y w) ∧ ∀ y, ∃ t : ℝ, 0 < t ∧ θ y = t • m y f := by
  classical
  let u : S → EV n := fun y => ∑ w ∈ τ, v y w
  have uF : CV F u := by
    have : u = fun y => ∑ w, (fun _ : S => if w ∈ τ then (1 : ℝ) else 0) y • (if w ∈ τ then v y w else 0) := funext fun y => by
      show ∑ w ∈ τ, v y w = _
      rw [← Finset.sum_subset (Finset.subset_univ τ) fun w _ k => by simp only [k, if_false]; rw [zero_smul]]
      exact Finset.sum_congr rfl fun w hw => by simp only [hw, if_true]; rw [one_smul]
    rw [this]
    refine CV.sum hF fun w => ?_
    by_cases k : w ∈ τ
    · simp only [k, if_true]; exact CV.smul hF (cls_one hF) (H.xr ⟨w, hτ k⟩)
    · simp only [k, if_false]; exact CV.smul hF (cls_zero hF) (CV.zero hF)
  have nn : ∀ y g, ∀ w ∈ A, 0 ≤ m y g ⬝ᵥ v y w := fun y g w hw => (H.pol y).nn g ⟨w, hw⟩
  have mu : ∀ y, 0 < m y f ⬝ᵥ u y := fun y => by
    obtain ⟨w, h1, h2⟩ := hf
    show 0 < m y f ⬝ᵥ ∑ w ∈ τ, v y w
    rw [dotProduct_sum]
    exact Finset.sum_pos' (fun w hw => nn y f w (hτ hw)) ⟨w.1, h1, lt_of_le_of_ne (nn y f _ w.2) fun q => h2 ((H.tab y f w).1 q.symm)⟩
  let θ : S → EV n := fun y => (m y f ⬝ᵥ u y)⁻¹ • m y f
  have θu : ∀ y, θ y ⬝ᵥ u y = 1 := fun y => by show ((m y f ⬝ᵥ u y)⁻¹ • m y f) ⬝ᵥ u y = 1; rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (mu y).ne']
  have θw : ∀ y (w : {w // w ∈ A}), θ y ⬝ᵥ v y w.1 = 0 ↔ Z f w := fun y w => by
    show ((m y f ⬝ᵥ u y)⁻¹ • m y f) ⬝ᵥ v y w.1 = 0 ↔ _
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, ← H.tab y f w]; exact ⟨fun h => h.resolve_left (inv_pos.2 (mu y)).ne', Or.inr⟩
  let cc : Finset (Option W) := insert none ((A.filter fun w => ∃ h : w ∈ A, Z f ⟨w, h⟩).image some)
  have mc : ∀ w, some w ∈ cc ↔ ∃ h : w ∈ A, Z f ⟨w, h⟩ := fun w => by
    simp only [cc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (h | ⟨w', h, e⟩)
      · exact absurd h (by simp)
      · obtain rfl := Option.some.inj e; exact h.2
    · exact fun h => Or.inr ⟨w, ⟨h.1, h⟩, rfl⟩
  have mn : none ∈ cc := Finset.mem_insert_self _ _
  have θF : CV F θ := CV.smul hF (hF.inv _ ((H.lr f).dot hF uF) fun y => (mu y).ne') (H.lr f)
  refine ⟨cc, θ, θF, ?_, mn, fun y w => (mc w).trans ⟨fun ⟨h, k⟩ => ⟨h, (θw y ⟨w, h⟩).2 k⟩, fun ⟨h, k⟩ => ⟨h, (θw y ⟨w, h⟩).1 k⟩⟩, θu, fun y w hw => ?_, fun y => ⟨_, inv_pos.2 (mu y), rfl⟩⟩
  · let Φ' := Option {g : Φ // ∃ w, Z f w ∧ ¬ Z g w}
    let m' : S → Φ' → EV n := fun y o => match o with
      | none => θ y
      | some g => m y g.1 - (m y g.1 ⬝ᵥ u y) • θ y
    let Z' : Φ' → Option W → Prop := fun o w => match o, w with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some g, some w => ∃ h : w ∈ A, Z g.1 ⟨w, h⟩
    have val : ∀ y (g : Φ), ∀ w, some w ∈ cc → (m y g - (m y g ⬝ᵥ u y) • θ y) ⬝ᵥ v y w = m y g ⬝ᵥ v y w := fun y g w hw => by
      obtain ⟨h, k⟩ := (mc w).1 hw
      rw [sub_dotProduct, smul_dotProduct, (θw y ⟨w, h⟩).2 k, smul_zero, sub_zero]
    have va0 : ∀ y (g : Φ), (m y g - (m y g ⬝ᵥ u y) • θ y) ⬝ᵥ u y = 0 := fun y g => by rw [sub_dotProduct, smul_dotProduct, θu, smul_eq_mul, mul_one, sub_self]
    refine ⟨Φ', inferInstance, m', Z', fun o => ?_, fun y o w hw => ?_, fun y o w hw => ?_, fun o => ?_, fun y z hz => ?_, fun y q hq => ?_⟩
    · rcases o with _ | g
      · exact θF
      · exact CV.sub hF (H.lr g.1) (CV.smul hF ((H.lr g.1).dot hF uF) θF)
    · rcases o with _ | g <;> rcases w with _ | w
      · exact (θu y).symm ▸ zero_le_one
      · obtain ⟨h, k⟩ := (mc w).1 hw; exact ((θw y ⟨w, h⟩).2 k).ge
      · exact (va0 y g.1).ge
      · obtain ⟨h, k⟩ := (mc w).1 hw; exact (nn y g.1 w h).trans_eq (val y g.1 w hw).symm
    · rcases o with _ | g <;> rcases w with _ | w
      · exact ⟨fun h => one_ne_zero ((θu y).symm.trans h), fun h => h.elim⟩
      · obtain ⟨h, k⟩ := (mc w).1 hw; exact ⟨fun _ => trivial, fun _ => (θw y ⟨w, h⟩).2 k⟩
      · exact ⟨fun _ => trivial, fun _ => va0 y g.1⟩
      · obtain ⟨h, k⟩ := (mc w).1 hw
        exact (Eq.congr_left (val y g.1 w hw)).trans ((H.tab y g.1 ⟨w, h⟩).trans ⟨fun k => ⟨h, k⟩, fun ⟨_, k⟩ => k⟩)
    · rcases o with _ | g
      · exact ⟨none, mn, fun h => h⟩
      · obtain ⟨w, h1, h2⟩ := g.2
        exact ⟨some w.1, (mc _).2 ⟨w.2, h1⟩, fun ⟨h, k⟩ => h2 k⟩
    · -- the forms describe the cone
      have z0 : 0 ≤ θ y ⬝ᵥ z := hz none
      let z1 : EV n := z - (θ y ⬝ᵥ z) • u y
      have h1 : ∀ g, 0 ≤ m y g ⬝ᵥ z1 := fun g => by
        have e : m y g ⬝ᵥ z1 = (m y g - (m y g ⬝ᵥ u y) • θ y) ⬝ᵥ z := by
          show _ ⬝ᵥ (z - _) = _
          rw [dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct (m y g ⬝ᵥ u y) (θ y) z, smul_eq_mul, smul_eq_mul, mul_comm]
        by_cases k : ∃ w, Z f w ∧ ¬ Z g w
        · rw [e]; exact hz (some ⟨g, k⟩)
        · push Not at k
          obtain ⟨t, ht⟩ := (H.pol y).kf f (m y g) fun w hw => (H.tab y g w).2 (k w ((H.tab y f w).1 hw))
          have t0 : m y f ⬝ᵥ z1 = 0 := by
            have : θ y ⬝ᵥ z1 = 0 := by show _ ⬝ᵥ (z - _) = _; rw [dotProduct_sub, dotProduct_smul, θu, smul_eq_mul, mul_one, sub_self]
            have : (m y f ⬝ᵥ u y)⁻¹ * (m y f ⬝ᵥ z1) = 0 := by rw [← smul_eq_mul, ← smul_dotProduct]; exact this
            exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (mu y)).ne'
          rw [ht, smul_dotProduct, t0, smul_zero]
      obtain ⟨b, b0, hb⟩ := (H.pol y).comp z1 h1
      have h2 : θ y ⬝ᵥ z1 = 0 := by show _ ⬝ᵥ (z - _) = _; rw [dotProduct_sub, dotProduct_smul, θu, smul_eq_mul, mul_one, sub_self]
      have h3 : ∀ w : {w // w ∈ A}, b w ≠ 0 → Z f w := fun w hw => by
        rw [hb, dotProduct_sum] at h2
        have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
          show 0 ≤ θ y ⬝ᵥ (b w • v y w.1)
          rw [dotProduct_smul]; exact mul_nonneg (b0 w) (by show 0 ≤ ((m y f ⬝ᵥ u y)⁻¹ • m y f) ⬝ᵥ v y w.1; rw [smul_dotProduct]; exact mul_nonneg (inv_pos.2 (mu y)).le (nn y f _ w.2))).1 h2 w (mem_univ w)
        rw [dotProduct_smul] at this
        exact (θw y w).1 ((mul_eq_zero.1 this).resolve_left hw)
      have e : z = (θ y ⬝ᵥ z) • xs v τ y none + ∑ w, b w • xs v τ y (some w.1) := by
        have : z = (θ y ⬝ᵥ z) • u y + z1 := by show z = _ + (z - _); rw [add_sub_cancel]
        rw [hb] at this; exact this
      rw [e]
      refine ((InS.ray mn).smul z0).add (InS.sum _ fun w _ => ?_)
      by_cases k : b w = 0
      · rw [k, zero_smul]; exact InS.zero _
      · exact (InS.ray ((mc _).2 ⟨w.2, h3 w k⟩)).smul (b0 w)
    · obtain ⟨t, ht⟩ := (H.pol y).kf f q fun w hw => hq (some w.1) ((mc _).2 ⟨w.2, (H.tab y f w).1 hw⟩)
      have h1 : q ⬝ᵥ u y = 0 := hq none mn
      rw [ht, smul_dotProduct, smul_eq_mul] at h1
      rw [ht, (mul_eq_zero.1 h1).resolve_right (mu y).ne', zero_smul]
  · show 0 ≤ ((m y f ⬝ᵥ u y)⁻¹ • m y f) ⬝ᵥ v y w
    rw [smul_dotProduct]; exact mul_nonneg (inv_pos.2 (mu y)).le (nn y f w hw)

/-- an old cell that does not contain τ -/
theorem star_old (hF : FunCls F) {A : Finset W} {Φ : Type} [Fintype Φ] {m : S → Φ → EV n} {Z : Φ → {w // w ∈ A} → Prop} (H : Fam F (fun y (w : {w // w ∈ A}) => v y w.1) m Z) [Nonempty S] : CD F (xs v τ) (A.image some) := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have mi : ∀ {o : Option W}, o ∈ A.image some → ∃ w, ∃ h : w ∈ A, o = some w := fun h => by obtain ⟨w, h', e⟩ := Finset.mem_image.1 h; exact ⟨w, h', e.symm⟩
  refine ⟨Φ, inferInstance, m, fun f o => ∃ w : {w // w ∈ A}, o = some w.1 ∧ Z f w, H.lr, fun y f o ho => ?_, fun y f o ho => ?_, fun f => ?_, fun y z hz => ?_, fun y q hq => ?_⟩
  · obtain ⟨w, h, rfl⟩ := mi ho; exact (H.pol y).nn f ⟨w, h⟩
  · obtain ⟨w, h, rfl⟩ := mi ho
    refine (H.tab y f ⟨w, h⟩).trans ⟨fun k => ⟨⟨w, h⟩, rfl, k⟩, ?_⟩
    rintro ⟨w', e, k⟩
    obtain rfl := Option.some.inj e; exact k
  · obtain ⟨w, hw⟩ := (H.pol y0).nz f
    refine ⟨some w.1, Finset.mem_image_of_mem _ w.2, ?_⟩
    rintro ⟨w', e, k⟩
    obtain rfl : w = w' := Subtype.ext (Option.some.inj e)
    exact hw.ne' ((H.tab y0 f w).2 k)
  · obtain ⟨b, b0, rfl⟩ := (H.pol y).comp z hz
    refine InS.sum _ fun w _ => (InS.smul (b0 w) (InS.ray (v := xs v τ y) (Finset.mem_image_of_mem some w.2)))
  · have sp := pol_span (H.pol y)
    refine dotProduct_eq _ _ fun z => ?_
    have hz : z ∈ Submodule.span ℝ (Set.range fun w : {w // w ∈ A} => v y w.1) := sp ▸ Submodule.mem_top
    rw [zero_dotProduct]
    exact (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact hq _ (Finset.mem_image_of_mem some w.2)) : _ ≤ LinearMap.ker (vd q)) hz

end

end PT4.Ca
