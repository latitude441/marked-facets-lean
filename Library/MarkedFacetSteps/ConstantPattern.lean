/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.LatConst

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_pattern. A form that is non-negative on x0 is a sum of vertex forms, so its zero set is an intersection of zero sets of vertex forms. for x near x0 with the rank condition, the zero sets of the forms that are non-negative on x and on x0 are the same sets. The zero sets of the vertex forms are the largest ones among those that are not the whole list: a form that kills the zeros of a vertex form is a multiple of it, and each non-negative form that is not 0 has its zeros in the zero set of a vertex form. So the patterns agree.

Definitions. `IsVF`: a form that is not 0, is non-negative on the list, and whose zeros in the list have rank dim E - 1. `SamePat`: THE SAME PATTERN (paper): the zero sets of the vertex forms are the same sets of names. `fv`: The form of a vector.

=== STATEMENTS
* IsVF.uniq : a form that kills the zeros of a vertex form is a multiple of it
* IsVF.of_uniq : The converse: a form that is determined by its zeros is a vertex form
* pat_of : If the zero sets of the non-negative forms agree, the patterns agree
* span_near : Lists near a spanning list span
* st_pattern : IN WORDS. Let x0 be a finite list of vectors that spans a space E of dimension d+1 and on which some form is positive. Let x run through lists near x0. Suppose that for each vertex form of x0 with the zero set T the vectors of x with names in T have rank at most d. Then for x near x0 the lists x and x0 have the same pattern: the zero sets of their vertex forms are the same sets of names. Note: E is any normed space of finite dimension (the lists are points of U -> E with its usual topology); `rank at most d` is `finrank + 1 <= finrank E`. "For x near x0" is the filter 𝓝 x0; the hypothesis on the rank is made for the list x itself, so the statement applies to each family of lists that converges to x0. The hypothesis that some form is positive on x0 is in the paper and is not needed (`_hp`).
-/

/-! # Marked facet steps: constant pattern

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology

namespace PaperM

variable {U E : Type}

section defs

variable [AddCommGroup E] [Module ℝ E]

/-- a form that is not 0, is non-negative on the list, and whose zeros in the list have rank dim E - 1 -/
def IsVF (x : U → E) (ψ : Dual ℝ E) : Prop :=
  ψ ≠ 0 ∧ (∀ u, 0 ≤ ψ (x u)) ∧ finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x u) = 0})) + 1 = finrank ℝ E

/-- THE SAME PATTERN (paper): the zero sets of the vertex forms are the same sets of names -/
def SamePat (x x' : U → E) : Prop :=
  ∀ T : Set U, (∃ ψ, IsVF x ψ ∧ {u | ψ (x u) = 0} = T) ↔ ∃ ψ, IsVF x' ψ ∧ {u | ψ (x' u) = 0} = T

variable [FiniteDimensional ℝ E]

/-- a form that kills the zeros of a vertex form is a multiple of it -/
theorem IsVF.uniq {x : U → E} {ψ : Dual ℝ E} (h : IsVF x ψ) {φ : Dual ℝ E} (hφ : ∀ u, ψ (x u) = 0 → φ (x u) = 0) : ∃ c : ℝ, φ = c • ψ := by
  obtain ⟨W, hW⟩ : ∃ W, W = Submodule.span ℝ (x '' {u | ψ (x u) = 0}) := ⟨_, rfl⟩
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have f1 : finrank ℝ W.dualAnnihilator = 1 := by have := h.2.2; rw [← hW] at this; omega
  have m : ∀ χ : Dual ℝ E, (∀ u, ψ (x u) = 0 → χ (x u) = 0) → χ ∈ W.dualAnnihilator := fun χ hχ => by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have : W ≤ LinearMap.ker χ := hW ▸ Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact hχ u hu)
    exact this hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨ψ, m ψ fun _ h => h⟩ : W.dualAnnihilator) (fun e => h.1 (congrArg Subtype.val e))).1 f1 ⟨φ, m φ hφ⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- the converse: a form that is determined by its zeros is a vertex form -/
theorem IsVF.of_uniq {x : U → E} {ψ : Dual ℝ E} (h0 : ψ ≠ 0) (hn : ∀ u, 0 ≤ ψ (x u)) (h : ∀ φ : Dual ℝ E, (∀ u, ψ (x u) = 0 → φ (x u) = 0) → ∃ c : ℝ, φ = c • ψ) : IsVF x ψ := by
  refine ⟨h0, hn, ?_⟩
  set W := Submodule.span ℝ (x '' {u | ψ (x u) = 0}) with hW
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have mem : ψ ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have : W ≤ LinearMap.ker ψ := Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact hu)
    exact this hw
  have f1 : finrank ℝ W.dualAnnihilator = 1 := by
    refine (finrank_eq_one_iff_of_nonzero' (⟨ψ, mem⟩ : W.dualAnnihilator) (fun e => h0 (congrArg Subtype.val e))).2 fun φ => ?_
    obtain ⟨c, hc⟩ := h φ.1 fun u hu => (Submodule.mem_dualAnnihilator φ.1).1 φ.2 _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    exact ⟨c, Subtype.ext hc.symm⟩
  omega

end defs

section vec

variable {μ : ℕ}

open PT4.Dm (Extr Sph)

open PT4.Dm (EV)

/-- the form of a vector -/
noncomputable def fv (z : EV μ) : Dual ℝ (EV μ) where
  toFun y := z ⬝ᵥ y
  map_add' a b := dotProduct_add _ _ _
  map_smul' a b := by simp [dotProduct_smul]

theorem fv_sur (φ : Dual ℝ (EV μ)) : ∃ z : EV μ, φ = fv z := ⟨fun i => φ (Pi.single i 1), by
  ext i
  simp [fv]⟩

theorem fv_ne {z : EV μ} : fv z ≠ 0 ↔ z ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · funext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [fv] using this
  · subst h; ext i; simp [fv]

theorem extr_iff {x : U → EV μ} {z : EV μ} : Extr x z ↔ IsVF x (fv z) := by
  constructor
  · rintro ⟨h0, hn, h⟩
    refine IsVF.of_uniq (fv_ne.2 h0) hn fun φ hφ => ?_
    obtain ⟨y, rfl⟩ := fv_sur φ
    obtain ⟨c, rfl⟩ := h y hφ
    exact ⟨c, by ext i; simp [fv]⟩
  · intro h
    refine ⟨fv_ne.1 h.1, h.2.1, fun D hD => ?_⟩
    obtain ⟨c, hc⟩ := h.uniq (φ := fv D) hD
    refine ⟨c, ?_⟩
    funext i
    have := LinearMap.congr_fun hc (Pi.single i 1)
    simpa [fv] using this

/-- if the zero sets of the non-negative forms agree, the patterns agree -/
theorem pat_of [Finite U] {x x' : U → EV μ} (hs : ∀ D : EV μ, (∀ u, D ⬝ᵥ x u = 0) → D = 0) (hs' : ∀ D : EV μ, (∀ u, D ⬝ᵥ x' u = 0) → D = 0)
    (h1 : ∀ z : EV μ, (∀ u, 0 ≤ z ⬝ᵥ x u) → ∃ z' : EV μ, ∀ u, 0 ≤ z' ⬝ᵥ x' u ∧ (z' ⬝ᵥ x' u = 0 ↔ z ⬝ᵥ x u = 0))
    (h2 : ∀ z : EV μ, (∀ u, 0 ≤ z ⬝ᵥ x' u) → ∃ z' : EV μ, ∀ u, 0 ≤ z' ⬝ᵥ x u ∧ (z' ⬝ᵥ x u = 0 ↔ z ⬝ᵥ x' u = 0)) (T : Set U) (h : ∃ ψ, IsVF x ψ ∧ {u | ψ (x u) = 0} = T) :
    ∃ ψ, IsVF x' ψ ∧ {u | ψ (x' u) = 0} = T := by
  obtain ⟨ψ, hψ, rfl⟩ := h
  obtain ⟨z, rfl⟩ := fv_sur ψ
  obtain ⟨z', hz'⟩ := h1 z hψ.2.1
  have key := PT4.Dm.cone_dot x' hs' (fun A => A = Set.univ ∨ ∃ y, Extr x' y ∧ A ⊆ {u | y ⬝ᵥ x' u = 0}) (Or.inl rfl) (fun A B hA hB => by
    rcases hA with rfl | ⟨y, hy, k⟩
    · rw [Set.univ_inter]; exact hB
    · exact Or.inr ⟨y, hy, Set.inter_subset_left.trans k⟩) (fun y hy => Or.inr ⟨y, hy, subset_rfl⟩) z' fun u => (hz' u).1
  rcases key with key | ⟨y, hy, sub⟩
  · exfalso
    refine fv_ne.1 hψ.1 (hs z fun u => (hz' u).2.1 ?_)
    have : u ∈ {u | z' ⬝ᵥ x' u = 0} := by rw [key]; trivial
    exact this
  · obtain ⟨y', hy'⟩ := h2 y hy.2.1
    have y'0 : y' ≠ 0 := by
      rintro rfl
      exact hy.1 (hs' y fun u => (hy' u).2.1 (zero_dotProduct _))
    obtain ⟨c, hc⟩ := hψ.uniq (φ := fv y') fun u hu => (hy' u).2.2 (sub ((hz' u).2.2 hu))
    have c0 : c ≠ 0 := by rintro rfl; exact fv_ne.2 y'0 (by rw [hc, zero_smul])
    refine ⟨fv y, extr_iff.1 hy, Set.ext fun u => ?_⟩
    show y ⬝ᵥ x' u = 0 ↔ fv z (x u) = 0
    rw [← (hy' u).2]
    show fv y' (x u) = 0 ↔ _
    rw [hc, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right c0]

/-- lists near a spanning list span -/
theorem span_near [Finite U] (x0 : U → EV μ) (hs : ∀ D : EV μ, (∀ u, D ⬝ᵥ x0 u = 0) → D = 0) : ∀ᶠ x in 𝓝 x0, ∀ D : EV μ, (∀ u, D ⬝ᵥ x u = 0) → D = 0 := by
  have t := PT4.Dm.tube x0 (fun x z => ∃ u, z ⬝ᵥ x u ≠ 0) fun z hz => by
    have : ∃ u, z ⬝ᵥ x0 u ≠ 0 := by
      by_contra k
      push Not at k
      exact PT4.Dm.sph_ne hz (hs z k)
    obtain ⟨u, hu⟩ := this
    exact ((PT4.Dm.dot_cont u).continuousAt.eventually (isOpen_ne.mem_nhds hu)).mono fun q hq => ⟨u, hq⟩
  filter_upwards [t] with x hx D hD
  by_contra k
  obtain ⟨c, c0, hc⟩ := PT4.Dm.sph_scale k
  obtain ⟨u, hu⟩ := hx _ hc
  exact hu (by rw [smul_dotProduct, hD u, smul_zero])

theorem pattern_vec [Finite U] (x0 : U → EV μ) (hs : ∀ D : EV μ, (∀ u, D ⬝ᵥ x0 u = 0) → D = 0) :
    ∀ᶠ x in 𝓝 x0, (∀ z0, Extr x0 z0 → ∃ z : EV μ, z ≠ 0 ∧ ∀ u, z0 ⬝ᵥ x0 u = 0 → z ⬝ᵥ x u = 0) → SamePat x x0 := by
  filter_upwards [PT4.Dm.lc x0 hs, span_near x0 hs] with x h1 h2 h
  obtain ⟨a, b⟩ := h1 h
  exact fun T => ⟨pat_of h2 hs b a T, pat_of hs h2 a b T⟩

end vec

/--
IN WORDS. Let x0 be a finite list of vectors that spans a space E of dimension d+1 and on which some form is positive. Let x run through lists near x0. Suppose that for each vertex form of x0 with the zero set T
the vectors of x with names in T have rank at most d. Then for x near x0 the lists x and x0 have the same pattern: the zero sets of their vertex forms are the same sets of names.
HAND PROOF. A form that is non-negative on x0 is a sum of vertex forms, so its zero set is an intersection of zero sets of vertex forms. for x near x0 with the rank condition, the zero sets of the forms that are non-negative on x and on x0 are the same sets. The zero sets of the vertex forms are the largest ones among
those that are not the whole list: a form that kills the zeros of a vertex form is a multiple of it, and each non-negative form that is not 0 has its zeros in the zero set of a vertex form. So the patterns agree.
FIDELITY. E is any normed space of finite dimension (the lists are points of U -> E with its usual topology); `rank at most d` is `finrank + 1 <= finrank E`. "For x near x0" is the filter 𝓝 x0; the hypothesis on the rank is
made for the list x itself, so the statement applies to each family of lists that converges to x0. The hypothesis that some form is positive on x0 is in the paper and is not needed (`_hp`). -/
theorem st_pattern [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite U] (x0 : U → E) (hs : Submodule.span ℝ (Set.range x0) = ⊤) (_hp : ∃ ψ : Dual ℝ E, ∀ u, 0 < ψ (x0 u)) :
    ∀ᶠ x in 𝓝 x0, (∀ ψ, IsVF x0 ψ → finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x0 u) = 0})) + 1 ≤ finrank ℝ E) → SamePat x x0 := by
  let e : E ≃L[ℝ] PT4.Dm.EV (finrank ℝ E) := (finBasis ℝ E).equivFunL
  -- the transfer to coordinates
  have vf : ∀ (x : U → E) (ψ : Dual ℝ E), IsVF x ψ ↔ IsVF (fun u => e (x u)) (ψ.comp e.symm.toLinearMap) := fun x ψ => by
    have ev : ∀ u, (ψ.comp e.symm.toLinearMap) (e (x u)) = ψ (x u) := fun u => by simp
    unfold IsVF
    simp only [ev]
    refine and_congr (not_congr ⟨fun h => by rw [h, LinearMap.zero_comp], fun h => ?_⟩) (and_congr Iff.rfl ?_)
    · ext v
      have := LinearMap.congr_fun h (e v)
      simpa using this
    · have : Submodule.span ℝ ((fun u => e (x u)) '' {u | ψ (x u) = 0}) = (Submodule.span ℝ (x '' {u | ψ (x u) = 0})).map e.toLinearEquiv.toLinearMap := by
        rw [Submodule.map_span, ← Set.image_comp]; rfl
      have s : {u | (ψ.comp e.symm.toLinearMap) (e (x u)) = 0} = {u | ψ (x u) = 0} := Set.ext fun u => by show _ = _ ↔ _ = _; rw [ev]
      rw [s, this, finrank_fin_fun]
      have := LinearEquiv.finrank_map_eq e.toLinearEquiv (Submodule.span ℝ (x '' {u | ψ (x u) = 0}))
      rw [show finrank ℝ ((Submodule.span ℝ (x '' {u | ψ (x u) = 0})).map e.toLinearEquiv.toLinearMap) = _ from this]
  have back : ∀ φ : Dual ℝ (PT4.Dm.EV (finrank ℝ E)), ∃ ψ : Dual ℝ E, φ = ψ.comp e.symm.toLinearMap := fun φ => ⟨φ.comp e.toLinearMap, by ext v; simp⟩
  have pat : ∀ x x' : U → E, SamePat (fun u => e (x u)) (fun u => e (x' u)) → SamePat x x' := by
    have one : ∀ (x : U → E) (T : Set U), (∃ ψ, IsVF x ψ ∧ {u | ψ (x u) = 0} = T) ↔ ∃ ψ, IsVF (fun u => e (x u)) ψ ∧ {u | ψ (e (x u)) = 0} = T := fun x T => by
      constructor
      · rintro ⟨ψ, h1, h2⟩
        exact ⟨_, (vf x ψ).1 h1, by simpa using h2⟩
      · rintro ⟨φ, h1, h2⟩
        obtain ⟨ψ, rfl⟩ := back φ
        exact ⟨ψ, (vf x ψ).2 h1, by simpa using h2⟩
    intro x x' h T
    rw [one, one]; exact h T
  have hs' : ∀ D : PT4.Dm.EV (finrank ℝ E), (∀ u, D ⬝ᵥ e (x0 u) = 0) → D = 0 := fun D hD => by
    by_contra k
    refine fv_ne.2 k ?_
    obtain ⟨ψ, hψ⟩ := back (fv D)
    have : ψ = 0 := by
      refine LinearMap.ext_on_range hs fun u => ?_
      have : (fv D) (e (x0 u)) = 0 := hD u
      rw [hψ] at this
      simpa using this
    rw [hψ, this, LinearMap.zero_comp]
  have cont : ContinuousAt (fun x : U → E => fun u => e (x u)) x0 := by
    refine continuousAt_pi.2 fun u => ?_
    exact e.continuous.continuousAt.comp (continuous_apply u).continuousAt
  filter_upwards [cont.eventually (pattern_vec _ hs')] with x hx h
  refine pat _ _ (hx fun z0 hz0 => ?_)
  obtain ⟨ψ, hψ⟩ := back (fv z0)
  have v := extr_iff.1 hz0
  rw [hψ] at v
  have r := h ψ ((vf x0 ψ).2 v)
  set W := Submodule.span ℝ (x '' {u | ψ (x0 u) = 0}) with hW
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have : 0 < finrank ℝ W.dualAnnihilator := by omega
  have : Nontrivial W.dualAnnihilator := finrank_pos_iff.1 this
  obtain ⟨⟨χ, hχ⟩, χ0⟩ := exists_ne (0 : W.dualAnnihilator)
  obtain ⟨z, hz⟩ := fv_sur (χ.comp e.symm.toLinearMap)
  refine ⟨z, fv_ne.1 fun k => χ0 (Subtype.ext ?_), fun u hu => ?_⟩
  · rw [← hz] at k
    ext v
    have := LinearMap.congr_fun k (e v)
    simpa using this
  · have a : ψ (x0 u) = 0 := by
      have : fv z0 (e (x0 u)) = 0 := hu
      rw [hψ] at this; simpa using this
    have b : χ (x u) = 0 := (Submodule.mem_dualAnnihilator χ).1 hχ _ (Submodule.subset_span ⟨u, a, rfl⟩)
    show fv z (e (x u)) = 0
    rw [← hz]; simpa using b

end PaperM
