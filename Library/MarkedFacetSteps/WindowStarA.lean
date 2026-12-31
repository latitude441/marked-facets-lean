/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowNearC
public import Library.FacetEveryDimension.Star

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `IsStar`: It is the definition `PT4.Dm.Star`, written for forms on any space (see `isStar_dot`). pt: the cone Φ = {h = 0, p_i ≥ 0} is pointed. ind: at each point y ≠ 0 of Φ the form h and the forms p_i with p_i(y) = 0 are independent, so the polytope is simple. fac: each p_i = 0 is a facet, and different i give different facets. up: some vector has h < 0 and all p_i > 0. `vec`: The coefficient vector of a form after a linear bijection to R^n. `dtl`: The form f ↦ m·f. `hco`: The form h∘B = -t of (eq:starcoord). `pco`: The form p_i∘B = c + m·f + s t of (eq:starcoord). `StarCoord`: λ = (m^i,s_i) is the parameter of a star. star: the forms h = -t and p_i = c + m^i·f + s_i t are a star. cpos: the cone Φ lies in c > 0. spos: s_i > 0. m1: m^i_1 ≠ 0. The point c = 1, f = 0 is an inner point of Φ, because there p_i = 1. `slice`: The polytope Φ ∩ {c = 1} in the coordinates f.

=== STATEMENTS
* isStar_vec : a star on W is a star in the sense on R^n
* isStar_comp : a linear bijection takes stars to stars
* isStar_scale : Positive factors at the p_i keep a star
* star_poly : The facts of `StarPoly` for the vertices of a star and for all vectors m near those of the star; the vertices are continuous functions of m
-/

/-! # Marked facet steps: window star a

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology Matrix

namespace PaperM

open PT4.Dm (EV Extr)

section star

variable {W : Type} [AddCommGroup W] [Module ℝ W] {I : Type} [Fintype I]

/-- It is the definition `PT4.Dm.Star`, written for forms on any space (see `isStar_dot`).
pt: the cone Φ = {h = 0, p_i ≥ 0} is pointed. ind: at each point y ≠ 0 of Φ the form h and the forms p_i with p_i(y) = 0 are independent, so the polytope is simple. fac: each p_i = 0 is a facet, and different i give different facets. up: some vector has h < 0 and all p_i > 0. -/
structure IsStar (h : W →ₗ[ℝ] ℝ) (p : I → W →ₗ[ℝ] ℝ) : Prop where
  pt : ∀ y, h y = 0 → (∀ i, p i y = 0) → y = 0
  ind : ∀ y, y ≠ 0 → h y = 0 → (∀ i, 0 ≤ p i y) → ∀ (a : ℝ) (c : I → ℝ), (∀ i, p i y ≠ 0 → c i = 0) → a • h + ∑ i, c i • p i = 0 → a = 0 ∧ ∀ i, c i = 0
  fac : ∀ i, ∃ y, h y = 0 ∧ p i y = 0 ∧ ∀ i', i' ≠ i → 0 < p i' y
  up : ∃ u, h u < 0 ∧ ∀ i, 0 < p i u

/-- the coefficient vector of a form after a linear bijection to R^n -/
noncomputable def vec {n : ℕ} (T : W ≃ₗ[ℝ] EV n) (φ : W →ₗ[ℝ] ℝ) : EV n := fun a => φ (T.symm (Pi.single a 1))

theorem vec_dot {n : ℕ} (T : W ≃ₗ[ℝ] EV n) (φ : W →ₗ[ℝ] ℝ) (y : EV n) : vec T φ ⬝ᵥ y = φ (T.symm y) := by
  have e : y = ∑ a, y a • (Pi.single a (1 : ℝ) : EV n) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

/-- a star on W is a star in the sense on R^n -/
theorem isStar_vec {n : ℕ} (T : W ≃ₗ[ℝ] EV n) {h : W →ₗ[ℝ] ℝ} {p : I → W →ₗ[ℝ] ℝ} : IsStar h p ↔ PT4.Dm.Star (vec T h) fun i => vec T (p i) := by
  have sm : ∀ (a : ℝ) (c : I → ℝ), a • vec T h + ∑ i, c i • vec T (p i) = vec T (a • h + ∑ i, c i • p i) := fun a c => by
    funext b; simp [vec, Finset.sum_apply]
  have z : ∀ φ : W →ₗ[ℝ] ℝ, vec T φ = 0 ↔ φ = 0 := fun φ => ⟨fun e => LinearMap.ext fun y => by
    have := vec_dot T φ (T y); rw [e, zero_dotProduct, LinearEquiv.symm_apply_apply] at this; exact this.symm, fun e => by funext b; simp [vec, e]⟩
  constructor
  · intro S
    refine ⟨fun y h1 h2 => ?_, fun y h0 h1 h2 a c h3 h4 => ?_, fun i => ?_, ?_⟩
    · have := S.pt (T.symm y) (by rw [← vec_dot]; exact h1) fun e => by rw [← vec_dot]; exact h2 e
      simpa using this
    · rw [sm, z] at h4
      exact S.ind (T.symm y) (by simpa using h0) (by rw [← vec_dot]; exact h1) (fun e => by rw [← vec_dot]; exact h2 e) a c (fun e q => h3 e (by rw [vec_dot]; exact q)) h4
    · obtain ⟨y, h1, h2, h3⟩ := S.fac i
      exact ⟨T y, by simpa [vec_dot] using h1, by simpa [vec_dot] using h2, fun e q => by simpa [vec_dot] using h3 e q⟩
    · obtain ⟨u, h1, h2⟩ := S.up
      exact ⟨T u, by simpa [vec_dot] using h1, fun e => by simpa [vec_dot] using h2 e⟩
  · intro S
    refine ⟨fun y h1 h2 => ?_, fun y h0 h1 h2 a c h3 h4 => ?_, fun i => ?_, ?_⟩
    · have := S.pt (T y) (by simpa [vec_dot] using h1) fun e => by simpa [vec_dot] using h2 e
      simpa using this
    · refine S.ind (T y) (by simpa using h0) (by simpa [vec_dot] using h1) (fun e => by simpa [vec_dot] using h2 e) a c (fun e q => h3 e (by simpa [vec_dot] using q)) ?_
      rw [sm, z]; exact h4
    · obtain ⟨y, h1, h2, h3⟩ := S.fac i
      exact ⟨T.symm y, by rw [← vec_dot]; exact h1, by rw [← vec_dot]; exact h2, fun e q => by rw [← vec_dot]; exact h3 e q⟩
    · obtain ⟨u, h1, h2⟩ := S.up
      exact ⟨T.symm u, by rw [← vec_dot]; exact h1, fun e => by rw [← vec_dot]; exact h2 e⟩

/-- a linear bijection takes stars to stars -/
theorem isStar_comp {W' : Type} [AddCommGroup W'] [Module ℝ W'] (B : W ≃ₗ[ℝ] W') {h : W →ₗ[ℝ] ℝ} {p : I → W →ₗ[ℝ] ℝ} (S : IsStar h p) : IsStar (h ∘ₗ B.symm.toLinearMap) fun i => p i ∘ₗ B.symm.toLinearMap where
  pt y h1 h2 := by simpa using S.pt (B.symm y) h1 h2
  ind y h0 h1 h2 a c h3 h4 := S.ind (B.symm y) (by simpa using h0) h1 h2 a c h3 (LinearMap.ext fun x => by
    have := LinearMap.congr_fun h4 (B x); simpa [LinearMap.sum_apply] using this)
  fac i := by obtain ⟨y, h1, h2, h3⟩ := S.fac i; exact ⟨B y, by simpa using h1, by simpa using h2, fun e q => by simpa using h3 e q⟩
  up := by obtain ⟨u, h1, h2⟩ := S.up; exact ⟨B u, by simpa using h1, fun e => by simpa using h2 e⟩

/-- positive factors at the p_i keep a star -/
theorem isStar_scale {h : W →ₗ[ℝ] ℝ} {p : I → W →ₗ[ℝ] ℝ} {a : I → ℝ} (ha : ∀ i, 0 < a i) (S : IsStar h fun i => a i • p i) : IsStar h p where
  pt y h1 h2 := S.pt y h1 fun i => by simp [h2 i]
  ind y h0 h1 h2 b c h3 h4 := by
    obtain ⟨x, z⟩ := S.ind y h0 h1 (fun i => mul_nonneg (ha i).le (h2 i)) b (fun i => c i / a i) (fun i q => by
      rw [h3 i fun e => q (by simp [e]), zero_div]) (by rw [← h4]; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_mul_cancel₀ _ (ha i).ne'])
    exact ⟨x, fun i => by have := z i; rw [div_eq_zero_iff] at this; exact this.resolve_right (ha i).ne'⟩
  fac i := by
    obtain ⟨y, h1, h2, h3⟩ := S.fac i
    exact ⟨y, h1, (mul_eq_zero.1 h2).resolve_left (ha i).ne', fun e q => (mul_pos_iff_of_pos_left (ha e)).1 (h3 e q)⟩
  up := by obtain ⟨u, h1, h2⟩ := S.up; exact ⟨u, h1, fun e => (mul_pos_iff_of_pos_left (ha e)).1 (h2 e)⟩

end star

section coord

variable {r : ℕ}

/-- the form f ↦ m·f -/
noncomputable def dtl (m : FV r) : FV r →ₗ[ℝ] ℝ where
  toFun f := dt m f
  map_add' x y := by simp [dt, mul_add, Finset.sum_add_distrib]; ring
  map_smul' a x := by simp only [dt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]; congr 1; · ring
                      exact Finset.sum_congr rfl fun j _ => by ring

theorem dt_lin (m f : FV r) : dt m f = dtl m f := rfl

theorem dt_comm (m f : FV r) : dt m f = dt f m := by unfold dt; simp only [mul_comm]

/-- the form h∘B = -t of (eq:starcoord) -/
noncomputable def hco : ℝ × FV r × ℝ →ₗ[ℝ] ℝ := -(LinearMap.snd ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ))

/-- the form p_i∘B = c + m·f + s t of (eq:starcoord) -/
noncomputable def pco (m : FV r) (s : ℝ) : ℝ × FV r × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (FV r × ℝ) + dtl m ∘ₗ LinearMap.fst ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ) + s • (LinearMap.snd ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ))

theorem hco_app (v : ℝ × FV r × ℝ) : hco v = -v.2.2 := rfl

theorem pco_app (m : FV r) (s : ℝ) (v : ℝ × FV r × ℝ) : pco m s v = v.1 + dt m v.2.1 + s * v.2.2 := rfl

variable {I : Type}

/-- λ = (m^i,s_i) is the parameter of a star. star: the forms h = -t and p_i = c + m^i·f + s_i t are a star. cpos: the cone Φ lies in c > 0. spos: s_i > 0. m1: m^i_1 ≠ 0. The point c = 1, f = 0 is an inner point of Φ, because there p_i = 1. -/
structure StarCoord [Fintype I] (m : I → FV r) (s : I → ℝ) : Prop where
  star : IsStar hco fun i => pco (m i) (s i)
  cpos : ∀ y : ℝ × FV r × ℝ, y ≠ 0 → hco y = 0 → (∀ i, 0 ≤ pco (m i) (s i) y) → 0 < y.1
  spos : ∀ i, 0 < s i
  m1 : ∀ i, (m i).1 0 ≠ 0

/-- the polytope Φ ∩ {c = 1} in the coordinates f -/
def slice (m : I → FV r) : Set (FV r) := {f | ∀ i, 0 ≤ 1 + dt (m i) f}

/-- the facts of `StarPoly` for the vertices of a star and for all vectors m near those of the star; the vertices are continuous functions of m -/
theorem star_poly [Fintype I] {m0 : I → FV r} {s : I → ℝ} (S : StarCoord m0 s) :
    ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (F : (I → FV r) → V → FV r), ∀ᶠ m in 𝓝 m0, StarPoly m (F m) inc ∧ ContinuousAt F m := by
  classical
  let T : (ℝ × FV r × ℝ) ≃ₗ[ℝ] EV (r + 3 + 2) := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let P : (I → FV r) → I → EV (r + 3 + 2) := fun m i => vec T (pco (m i) (s i))
  have cP : Continuous P := by
    refine continuous_pi fun i => continuous_pi fun a => ?_
    show Continuous fun m : I → FV r => pco (m i) (s i) (T.symm (Pi.single a 1))
    simp only [pco_app, dt]; fun_prop
  obtain ⟨V, fV, inc, w, -, cw, -, inj, deg, ex, ev⟩ := PT4.Dm.starVert (n := r + 3) (by omega) I (vec T hco) (P m0) ((isStar_vec T).1 S.star)
  let U : (I → FV r) → V → ℝ × FV r × ℝ := fun m ν => T.symm (w (P m) ν)
  have cU : ∀ ν, Continuous fun m => U m ν := fun ν => (LinearMap.continuous_of_finiteDimensional T.symm.toLinearMap).comp ((cw ν).comp cP)
  have ev := cP.continuousAt.eventually ev
  have dU : ∀ (φ : ℝ × FV r × ℝ →ₗ[ℝ] ℝ) m ν, vec T φ ⬝ᵥ w (P m) ν = φ (U m ν) := fun φ m ν => vec_dot T φ _
  have c0 : ∀ ν, 0 < (U m0 ν).1 := fun ν => by
    obtain ⟨-, h, -⟩ := ev.self_of_nhds
    obtain ⟨h1, h2, h3⟩ := h ν
    exact S.cpos _ (fun e => h1 (by simpa [U] using e)) (by rw [← dU]; exact h2) fun i => by rw [← dU]; exact (h3 i).1
  have c1 : ∀ᶠ m in 𝓝 m0, ∀ ν, 0 < (U m ν).1 := eventually_all.2 fun ν => (continuous_fst.comp (cU ν)).continuousAt.eventually (lt_mem_nhds (c0 ν))
  refine ⟨V, fV, inc, fun m ν => (U m ν).1⁻¹ • (U m ν).2.1, ?_⟩
  filter_upwards [ev, c1] with m ⟨St, h, gen⟩ hc
  obtain ⟨F, hF⟩ : ∃ F : V → FV r, F = fun ν => (U m ν).1⁻¹ • (U m ν).2.1 := ⟨_, rfl⟩
  have t0 : ∀ ν, (U m ν).2.2 = 0 := fun ν => by have := (h ν).2.1; rw [dU, hco_app] at this; linarith
  have f1 : ∀ ν, (U m ν).2.1 = (U m ν).1 • F ν := fun ν => by rw [hF]; beta_reduce; rw [smul_smul, mul_inv_cancel₀ (hc ν).ne', one_smul]
  have val : ∀ i ν, P m i ⬝ᵥ w (P m) ν = (U m ν).1 * (1 + dt (m i) (F ν)) := fun i ν => by
    rw [dU, pco_app, t0, f1, dt_lin, map_smul, smul_eq_mul, ← dt_lin]; ring
  have tab : ∀ i ν, 0 ≤ 1 + dt (m i) (F ν) ∧ (1 + dt (m i) (F ν) = 0 ↔ inc ν i) := fun i ν => by
    have := (h ν).2.2 i
    rw [val] at this
    exact ⟨nonneg_of_mul_nonneg_right this.1 (hc ν), by rw [← this.2, mul_eq_zero, or_iff_right (hc ν).ne']⟩
  -- the generation of the cone
  have gn : ∀ y : ℝ × FV r × ℝ, y.2.2 = 0 → (∀ i, 0 ≤ y.1 + dt (m i) y.2.1) → ∃ a : V → ℝ, (∀ ν, 0 ≤ a ν) ∧ y = ∑ ν, a ν • U m ν := fun y h1 h2 => by
    obtain ⟨a, a0, e⟩ := gen (T y) (by rw [vec_dot, LinearEquiv.symm_apply_apply, hco_app, h1, neg_zero]) fun i => by
      show 0 ≤ vec T _ ⬝ᵥ _; rw [vec_dot, LinearEquiv.symm_apply_apply, pco_app, h1, mul_zero, add_zero]; exact h2 i
    refine ⟨a, a0, ?_⟩
    have := congrArg T.symm e
    rw [LinearEquiv.symm_apply_apply, map_sum] at this
    rw [this]; exact Finset.sum_congr rfl fun ν _ => by rw [map_smul]
  have sep : ∀ i i', i ≠ i' → ∃ ν, inc ν i ∧ ¬ inc ν i' := fun i i' ne => by
    obtain ⟨y, h1, h2, h3⟩ := St.fac i
    obtain ⟨a, a0, e⟩ := gen y h1 fun e => by by_cases q : e = i; exacts [q ▸ h2.ge, (h3 e q).le]
    have p1 := h3 i' (Ne.symm ne)
    rw [e, dotProduct_sum] at h2 p1
    simp only [dotProduct_smul, smul_eq_mul] at h2 p1
    obtain ⟨ν, -, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero p1.ne'
    refine ⟨ν, ((h ν).2.2 i).2.1 ?_, fun q => hν (by rw [((h ν).2.2 i').2.2 q, mul_zero])⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => mul_nonneg (a0 ν) ((h ν).2.2 i).1).1 h2 ν (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul hν)
  refine ⟨?_, ?_⟩
  · show StarPoly m (fun ν => (U m ν).1⁻¹ • (U m ν).2.1) inc
    rw [← hF]
    refine ⟨tab, fun c g h2 => ?_, fun ν => ?_, sep, fun i ν => ?_⟩
    · obtain ⟨a, a0, e⟩ := gn (c, g, 0) rfl h2
      refine ⟨fun ν => a ν * (U m ν).1, fun ν => mul_nonneg (a0 ν) (hc ν).le, ?_, ?_⟩
      · have := congrArg Prod.fst e; simpa [Prod.fst_sum] using this
      · have := congrArg (fun y : ℝ × FV r × ℝ => y.2.1) e
        simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst] at this
        rw [this]; exact Finset.sum_congr rfl fun ν _ => by rw [f1, smul_smul]
    · -- the sum of the m^i, i ∋ ν
      refine ⟨∑ i ∈ Finset.univ.filter (inc ν), m i, fun ν' ne => ?_⟩
      have e : ∀ f, dt (∑ i ∈ Finset.univ.filter (inc ν), m i) f = ∑ i ∈ Finset.univ.filter (inc ν), dt (m i) f := fun f => by
        rw [dt_comm, dt_lin, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← dt_lin, dt_comm]
      rw [e, e]
      obtain ⟨i, h1, h2⟩ : ∃ i, inc ν i ∧ ¬ inc ν' i := by by_contra q; push Not at q; exact ne (inj ν ν' q).symm
      have le : ∀ i ∈ Finset.univ.filter (inc ν), dt (m i) (F ν) ≤ dt (m i) (F ν') := fun i hi => by
        have := (tab i ν).2.2 (Finset.mem_filter.1 hi).2; linarith [(tab i ν').1]
      refine Finset.sum_lt_sum le ⟨i, by simpa using h1, ?_⟩
      have a := (tab i ν).2.2 h1
      have b := lt_of_le_of_ne (tab i ν').1 fun q => h2 ((tab i ν').2.1 q.symm)
      linarith
    · -- a second vertex on the facet i
      by_contra q; push Not at q
      obtain ⟨ν0, h0⟩ := ex i
      have e0 : ν0 = ν := by by_contra k; exact q ν0 k h0
      subst e0
      obtain ⟨a, ia, ha⟩ := deg ν0
      obtain ⟨k, hk⟩ : ∃ k, a k ≠ i := by
        by_contra k; push Not at k
        have := ia ((k ⟨0, by omega⟩).trans (k ⟨1, by omega⟩).symm)
        simp at this
      obtain ⟨ν', h1, h2⟩ := sep i (a k) (Ne.symm hk)
      have : ν' = ν0 := by by_contra k; exact q ν' k h1
      subst this
      exact h2 ((ha _).2 ⟨k, rfl⟩)
  · refine continuousAt_pi.2 fun ν => ?_
    exact ((continuous_fst.comp (cU ν)).continuousAt.inv₀ (hc ν).ne').smul (continuous_fst.comp (continuous_snd.comp (cU ν))).continuousAt

end coord

end PaperM
