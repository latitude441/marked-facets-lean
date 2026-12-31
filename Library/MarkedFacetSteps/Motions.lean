/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
motions. The nearest point p(y,x) of C(y) is continuous in (y,x) (parallelogram law), and dist(x,C(y))² has the derivative 2⟨x - p(y,x), ·⟩; so ρ_j(y,x) = dist(x,C_j(y))²/|x|² is continuously differentiable off 0, continuous in y, and constant on rays. For q put ρ_j^q(x) = ρ_j(y, L_j(y,q)⁻¹x); it is 0 exactly on L_j(y,q)C_j(y). For i ≠ j the sum ρ_i^q + ρ_j^q has no zero on the compact set S x [0,1] x S³, so it is at least 4w with one w > 0. Let χ be smooth, 1 for r ≤ w and 0 for r ≥ 2w. For t, u in [0,1] let Υ^{t,u}(x) = x + ∑_j χ(ρ_j^t(x)) (L_j(y,u)L_j(y,t)⁻¹ - 1)x. At a point with ρ_j^t(x) ≤ w all other terms are 0, so there Υ^{t,u} = L_j(y,u)L_j(y,t)⁻¹. For u = t the sum is 0; by compactness its derivative has norm ≤ 1/2 for |u - t| < δ; so it is 1/2-Lipschitz (segments; Compose the steps from i/N to (i+1)/N, N > 1/δ. By induction the product of the first i steps is L_j(y,i/N) where ρ_j(y,x) ≤ w.

Definitions. `CD`: Differentiable in x off 0; value and derivative are continuous in (a, x) off 0. `DistCont`: "continuous in y": for each x the distance from x is continuous in y. `pr`: a nearest point. `Cone`: a closed convex cone (with the point 0). `ang`: The square of the sine of the angle from the cone. `Iso`: The working form of a motion:. `cut`: The cut-off function: 1 for r ≤ w, 0 for r ≥ 2w. `IsMotion`: The maps of `st:move`: homogeneous homeomorphisms Υ_y of E, continuously differentiable off 0 with an invertible derivative, Υ_y and DΥ_y continuous in (y, x).

=== STATEMENTS
* CD.real : Composition with a function of one variable
* CD.smulLin : a function times a linear map of x
* CD.pre : a linear change of x
* CD.dist2 : The square of the distance to a closed convex set is continuously differentiable
* lip_of : a homogeneous map with derivative of norm at most K is K-Lipschitz
* der_ray : The derivative of a homogeneous map is constant on rays
* iso_near : NEAR THE IDENTITY
* step : ONE STEP: a map x + G(x) that is B_j on the thin neighbourhood of the j-th cone, the cones being the images of C_j under the inverses of N_j
* apart : The cones L_j C_j have one angular distance
* path : THE PATH
-/

/-! # Marked facet steps: motions

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Filter Topology Metric Set unitInterval

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PL.M6.Motion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {X Y S F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Functions that are continuously differentiable off 0, continuous in a parameter -/
/-- differentiable in x off 0; value and derivative are continuous in (a, x) off 0 -/
def CD (f : X → E → F) : Prop := ∃ D : X → E → (E →L[ℝ] F), (∀ a x, x ≠ 0 → HasFDerivAt (f a) (D a x) x) ∧
  ContinuousOn (fun z : X × E => D z.1 z.2) {z | z.2 ≠ 0} ∧ ContinuousOn (fun z : X × E => f z.1 z.2) {z | z.2 ≠ 0}

theorem CD.zero : CD fun (_ : X) (_ : E) => (0 : F) := ⟨fun _ _ => 0, fun _ _ _ => hasFDerivAt_const _ _, continuousOn_const, continuousOn_const⟩

theorem CD.add {f g : X → E → F} (hf : CD f) (hg : CD g) : CD fun a x => f a x + g a x := by
  obtain ⟨D, d1, d2, d3⟩ := hf; obtain ⟨D', e1, e2, e3⟩ := hg
  exact ⟨fun a x => D a x + D' a x, fun a x h => (d1 a x h).add (e1 a x h), d2.add e2, d3.add e3⟩

theorem CD.sum {ι : Type} (s : Finset ι) {f : ι → X → E → F} (h : ∀ i, CD (f i)) : CD fun a x => ∑ i ∈ s, f i a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem CD.mul {f g : X → E → ℝ} (hf : CD f) (hg : CD g) : CD fun a x => f a x * g a x := by
  obtain ⟨D, d1, d2, d3⟩ := hf; obtain ⟨D', e1, e2, e3⟩ := hg
  exact ⟨fun a x => f a x • D' a x + g a x • D a x, fun a x h => (d1 a x h).mul (e1 a x h), (d3.smul e2).add (e3.smul d2), d3.mul e3⟩

theorem CD.inv {f : X → E → ℝ} (hf : CD f) (h0 : ∀ a x, x ≠ 0 → f a x ≠ 0) : CD fun a x => (f a x)⁻¹ := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  have i : ContinuousOn (fun z : X × E => (f z.1 z.2)⁻¹) {z | z.2 ≠ 0} := d3.inv₀ fun z hz => h0 z.1 z.2 hz
  refine ⟨fun a x => (-(f a x ^ 2)⁻¹) • D a x, fun a x h => (hasDerivAt_inv (h0 a x h)).comp_hasFDerivAt x (d1 a x h), ?_, i⟩
  exact ((d3.pow 2).inv₀ fun z hz => pow_ne_zero 2 (h0 z.1 z.2 hz)).neg.smul d2

/-- composition with a function of one variable -/
theorem CD.real {f : X → E → ℝ} (hf : CD f) {ψ : ℝ → ℝ} (h : ContDiff ℝ 1 ψ) : CD fun a x => ψ (f a x) := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  exact ⟨fun a x => deriv ψ (f a x) • D a x, fun a x hx => ((h.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_hasFDerivAt x (d1 a x hx),
    ((h.continuous_deriv le_rfl).comp_continuousOn d3).smul d2, h.continuous.comp_continuousOn d3⟩

/-- a function times a linear map of x -/
theorem CD.smulLin {f : X → E → ℝ} (hf : CD f) {B : X → E →L[ℝ] F} (hB : Continuous B) : CD fun a x => f a x • B a x := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  have cB : Continuous fun z : X × E => B z.1 := hB.comp continuous_fst
  have cBx : Continuous fun z : X × E => B z.1 z.2 := cB.clm_apply continuous_snd
  refine ⟨fun a x => f a x • B a + (D a x).smulRight (B a x), fun a x h => (d1 a x h).smul (B a).hasFDerivAt, ?_, d3.smul cBx.continuousOn⟩
  refine (d3.smul cB.continuousOn).add ?_
  have : Continuous fun p : (E →L[ℝ] ℝ) × F => p.1.smulRight p.2 := (ContinuousLinearMap.smulRightL ℝ E F).continuous₂
  exact this.comp_continuousOn (d2.prodMk cBx.continuousOn)

/-- a linear change of x -/
theorem CD.pre {f : X → E → F} (hf : CD f) {g : Y → X} (hg : Continuous g) {N : Y → E →L[ℝ] E} (hN : Continuous N) (h0 : ∀ a x, x ≠ 0 → N a x ≠ 0) :
    CD fun a x => f (g a) (N a x) := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  have cN : Continuous fun z : Y × E => N z.1 := hN.comp continuous_fst
  have c : Continuous fun z : Y × E => (g z.1, N z.1 z.2) := (hg.comp continuous_fst).prodMk (cN.clm_apply continuous_snd)
  have m : MapsTo (fun z : Y × E => (g z.1, N z.1 z.2)) {z | z.2 ≠ 0} {z | z.2 ≠ 0} := fun z hz => h0 z.1 z.2 hz
  exact ⟨fun a x => (D (g a) (N a x)).comp (N a), fun a x h => (d1 (g a) _ (h0 a x h)).comp x (N a).hasFDerivAt,
    (d2.comp c.continuousOn m).clm_comp cN.continuousOn, d3.comp c.continuousOn m⟩

theorem CD.nsq : CD fun (_ : X) (x : E) => ‖x‖ ^ 2 := by
  refine ⟨fun _ x => 2 • (innerSL ℝ x), fun _ x _ => ?_, ?_, ?_⟩
  · exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  · exact (((innerSL ℝ).continuous.comp continuous_snd).const_smul 2).continuousOn
  · exact ((continuous_norm.comp continuous_snd).pow 2).continuousOn

/-! ### The square of the distance to a convex set -/
/-- "continuous in y": for each x the distance from x is continuous in y -/
def DistCont (C : X → Set E) : Prop := ∀ x : E, Continuous fun a => infDist x (C a)

theorem DistCont.joint {C : X → Set E} (h : DistCont C) : Continuous fun z : X × E => infDist z.2 (C z.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  have h1 : Tendsto (fun z : X × E => dist z.2 x + |infDist x (C z.1) - infDist x (C a)|) (𝓝 (a, x)) (𝓝 0) := by
    have : Continuous fun z : X × E => dist z.2 x + |infDist x (C z.1) - infDist x (C a)| := (continuous_snd.dist continuous_const).add (((h x).comp continuous_fst).sub continuous_const).abs
    simpa using this.tendsto (a, x)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) h1)
  rw [Real.dist_eq]
  have e1 := infDist_le_infDist_add_dist (s := C z.1) (x := z.2) (y := x)
  have e2 := infDist_le_infDist_add_dist (s := C z.1) (x := x) (y := z.2)
  rw [dist_comm] at e2
  have a1 := le_abs_self (infDist x (C z.1) - infDist x (C a))
  have a2 := neg_abs_le (infDist x (C z.1) - infDist x (C a))
  exact abs_le.2 ⟨by linarith, by linarith⟩

section dist

variable {C : X → Set E} (cl : ∀ a, IsClosed (C a)) (cv : ∀ a, Convex ℝ (C a)) (ne : ∀ a, (C a).Nonempty)

/-- a nearest point -/
noncomputable def pr (a : X) (x : E) : E := ((cl a).exists_infDist_eq_dist (ne a) x).choose

theorem pr_mem (a : X) (x : E) : pr cl ne a x ∈ C a := ((cl a).exists_infDist_eq_dist (ne a) x).choose_spec.1

theorem pr_dist (a : X) (x : E) : infDist x (C a) = ‖x - pr cl ne a x‖ := by rw [← dist_eq_norm]; exact ((cl a).exists_infDist_eq_dist (ne a) x).choose_spec.2

include cv in
theorem pr_near (a : X) (x q : E) (hq : q ∈ C a) : ‖pr cl ne a x - q‖ ^ 2 ≤ 2 * (‖x - q‖ ^ 2 - infDist x (C a) ^ 2) := by
  set p := pr cl ne a x with hp
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ C a := cv a (pr_mem cl ne a x) hq (by norm_num) (by norm_num) (by norm_num)
  have h1 := infDist_le_dist_of_mem hm (x := x)
  rw [dist_eq_norm] at h1
  have h2 := parallelogram_law_with_norm ℝ (x - p) (x - q)
  have e1 : (x - p) + (x - q) = (2 : ℝ) • (x - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)) := by module
  have e2 : (x - p) - (x - q) = -(p - q) := by abel
  rw [e1, e2, norm_smul, norm_neg, ← pr_dist cl ne a x] at h2
  have h0 : 0 ≤ infDist x (C a) := infDist_nonneg
  have h3 : infDist x (C a) ^ 2 ≤ ‖x - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖ ^ 2 := pow_le_pow_left₀ h0 h1 2
  norm_num at h2
  nlinarith

include cv in
theorem pr_cont (h : DistCont C) : Continuous fun z : X × E => pr cl ne z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  set p := pr cl ne a x with hp
  set d := infDist x (C a) with hd
  let e : X × E → ℝ := fun z => infDist p (C z.1)
  let B : X × E → ℝ := fun z => √(2 * ((‖z.2 - x‖ + d + e z) ^ 2 - infDist z.2 (C z.1) ^ 2)) + e z
  have ce : Continuous e := (h p).comp continuous_fst
  have cB : Continuous B := by
    refine (Real.continuous_sqrt.comp (continuous_const.mul ((((((continuous_snd.sub continuous_const).norm).add continuous_const).add ce).pow 2).sub (h.joint.pow 2)))).add ce
  have e0 : e (a, x) = 0 := infDist_zero_of_mem (pr_mem cl ne a x)
  have B0 : B (a, x) = 0 := by simp [B, e0, ← hd]
  have tB : Tendsto B (𝓝 (a, x)) (𝓝 0) := by rw [← B0]; exact cB.tendsto _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) tB)
  obtain ⟨a', x'⟩ := z
  set q := pr cl ne a' p with hq
  have e1 : ‖p - q‖ = e (a', x') := (pr_dist cl ne a' p).symm
  have h1 := pr_near cl cv ne a' x' q (pr_mem cl ne a' p)
  have h2 : ‖x' - q‖ ≤ ‖x' - x‖ + d + e (a', x') := by
    rw [← e1, hd, pr_dist cl ne a x]
    calc ‖x' - q‖ = ‖(x' - x) + (x - p) + (p - q)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have h3 : ‖pr cl ne a' x' - q‖ ≤ √(2 * ((‖x' - x‖ + d + e (a', x')) ^ 2 - infDist x' (C a') ^ 2)) := by
    refine Real.le_sqrt_of_sq_le (h1.trans ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  show dist (pr cl ne a' x') p ≤ _
  rw [dist_eq_norm]
  calc ‖pr cl ne a' x' - p‖ = ‖(pr cl ne a' x' - q) - (p - q)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by rw [e1]; exact add_le_add h3 le_rfl)

include cl cv ne in
/-- the square of the distance to a closed convex set is continuously differentiable -/
theorem CD.dist2 (h : DistCont C) : CD fun a x => infDist x (C a) ^ 2 := by
  have pc := pr_cont cl cv ne h
  refine ⟨fun a x => 2 • innerSL ℝ (x - pr cl ne a x), fun a x _ => ?_, ?_, (h.joint.pow 2).continuousOn⟩
  swap
  · exact (((innerSL ℝ).continuous.comp (continuous_snd.sub pc)).const_smul 2).continuousOn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c c0
  have t : Tendsto (fun v : E => ‖v‖ + 2 * ‖pr cl ne a (x + v) - pr cl ne a x‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun v : E => ‖v‖ + 2 * ‖pr cl ne a (x + v) - pr cl ne a x‖ :=
      continuous_norm.add (continuous_const.mul ((pc.comp (continuous_const.prodMk (continuous_const.add continuous_id))).sub continuous_const).norm)
    simpa using this.tendsto 0
  filter_upwards [t.eventually (gt_mem_nhds c0)] with v hv
  set p := pr cl ne a x
  set p' := pr cl ne a (x + v)
  have u1 : infDist (x + v) (C a) ^ 2 ≤ ‖x + v - p‖ ^ 2 := pow_le_pow_left₀ infDist_nonneg (by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (pr_mem cl ne a x)) 2
  have u2 : infDist x (C a) ^ 2 ≤ ‖x - p'‖ ^ 2 := pow_le_pow_left₀ infDist_nonneg (by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (pr_mem cl ne a _)) 2
  have v1 : infDist x (C a) ^ 2 = ‖x - p‖ ^ 2 := by rw [pr_dist cl ne a x]
  have v2 : infDist (x + v) (C a) ^ 2 = ‖x + v - p'‖ ^ 2 := by rw [pr_dist cl ne a (x + v)]
  have w1 : ‖x + v - p‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * inner ℝ (x - p) v + ‖v‖ ^ 2 := by
    rw [show x + v - p = (x - p) + v by abel, norm_add_sq_real]
  have w2 : ‖x + v - p'‖ ^ 2 = ‖x - p'‖ ^ 2 + 2 * inner ℝ (x - p') v + ‖v‖ ^ 2 := by
    rw [show x + v - p' = (x - p') + v by abel, norm_add_sq_real]
  have w3 : inner ℝ (x - p') v = inner ℝ (x - p) v - inner ℝ (p' - p) v := by rw [inner_sub_left, inner_sub_left, inner_sub_left]; ring
  have cs := real_inner_le_norm (p' - p) v
  have e : (2 • innerSL ℝ (x - p)) v = 2 * inner ℝ (x - p) v := by
    rw [two_smul, _root_.add_apply, innerSL_apply_apply]; ring
  rw [e, Real.norm_eq_abs]
  have n0 := norm_nonneg v
  have n1 := norm_nonneg (p' - p)
  have key : |infDist (x + v) (C a) ^ 2 - infDist x (C a) ^ 2 - 2 * inner ℝ (x - p) v| ≤ (‖v‖ + 2 * ‖p' - p‖) * ‖v‖ := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  exact key.trans (mul_le_mul_of_nonneg_right hv.le n0)

end dist

/-! ### Cones -/
/-- a closed convex cone (with the point 0) -/
structure Cone (C : Set E) : Prop where
  cl : IsClosed C
  cv : Convex ℝ C
  z : (0 : E) ∈ C
  sm : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C

theorem Cone.dist_smul {C : Set E} (h : Cone C) {t : ℝ} (t0 : 0 < t) (x : E) : infDist (t • x) C = t * infDist x C := by
  have half : ∀ {t : ℝ}, 0 < t → ∀ x, infDist (t • x) C ≤ t * infDist x C := fun {t} t0 x => by
    obtain ⟨p, hp, e⟩ := h.cl.exists_infDist_eq_dist ⟨0, h.z⟩ x
    refine (infDist_le_dist_of_mem (h.sm t t0.le p hp)).trans ?_
    rw [dist_smul₀, e, Real.norm_of_nonneg t0.le]
  refine le_antisymm (half t0 x) ?_
  have := half (inv_pos.2 t0) (t • x)
  rw [smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at this
  rwa [← div_eq_inv_mul, le_div_iff₀' t0] at this

/-- the square of the sine of the angle from the cone -/
noncomputable def ang (C : Set E) (x : E) : ℝ := infDist x C ^ 2 * (‖x‖ ^ 2)⁻¹

theorem ang_nn (C : Set E) (x : E) : 0 ≤ ang C x := by unfold ang; positivity

theorem ang_smul {C : Set E} (h : Cone C) {t : ℝ} (t0 : 0 < t) (x : E) : ang C (t • x) = ang C x := by
  unfold ang; rw [h.dist_smul t0, norm_smul, Real.norm_of_nonneg t0.le, mul_pow, mul_pow, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (pow_pos t0 2).ne', one_mul]

theorem ang_zero {C : Set E} (h : Cone C) {x : E} (hx : x ≠ 0) : ang C x = 0 ↔ x ∈ C := by
  have p : ((‖x‖ ^ 2)⁻¹ : ℝ) ≠ 0 := by have := norm_pos_iff.2 hx; positivity
  unfold ang
  rw [mul_eq_zero, or_iff_left p, pow_eq_zero_iff two_ne_zero, h.cl.mem_iff_infDist_zero ⟨0, h.z⟩]

theorem ang_CD {C : X → Set E} (h : ∀ a, Cone (C a)) (d : DistCont C) : CD fun a x => ang (C a) x :=
  (CD.dist2 (fun a => (h a).cl) (fun a => (h a).cv) (fun a => ⟨0, (h a).z⟩) d).mul (CD.nsq.inv fun _ x hx => by have := norm_pos_iff.2 hx; positivity)

/-! ### Homogeneous maps -/
/-- a homogeneous map with derivative of norm at most K is K-Lipschitz -/
theorem lip_of {G : E → E} {D : E → (E →L[ℝ] E)} {K : ℝ} (K0 : 0 ≤ K) (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t • G x) (d : ∀ x, x ≠ 0 → HasFDerivAt G (D x) x) (b : ∀ x, x ≠ 0 → ‖D x‖ ≤ K) (x x' : E) :
    ‖G x - G x'‖ ≤ K * ‖x - x'‖ := by
  have seg : ∀ x x', (0 : E) ∉ segment ℝ x' x → ‖G x - G x'‖ ≤ K * ‖x - x'‖ := fun x x' h =>
    (convex_segment x' x).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (d z fun q => h (q ▸ hz)).hasFDerivWithinAt) (fun z hz => b z fun q => h (q ▸ hz)) (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  have G0 : G 0 = 0 := by simpa using hom 0 0 le_rfl
  have one : ∀ x, ‖G x‖ ≤ K * ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with q | q
    · rw [q, G0]; simp
    · have h : (0 : E) ∉ segment ℝ ((1 / 2 : ℝ) • x) x := by
        rintro ⟨a, b, a0, b0, ab, h⟩
        rw [smul_smul, ← add_smul] at h
        rcases smul_eq_zero.1 h with r | r
        · nlinarith
        · exact q r
      have := seg _ _ h
      rw [hom _ _ (by norm_num)] at this
      have e : ∀ z : E, z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z := fun z => by module
      rw [e, e, norm_smul, norm_smul] at this
      norm_num at this ⊢; linarith
  by_cases h : (0 : E) ∈ segment ℝ x' x
  · have := dist_add_dist_of_mem_segment h
    rw [dist_zero_right, dist_zero_left, dist_eq_norm, norm_sub_rev] at this
    calc _ ≤ ‖G x‖ + ‖G x'‖ := norm_sub_le _ _
      _ ≤ K * ‖x‖ + K * ‖x'‖ := add_le_add (one x) (one x')
      _ = _ := by rw [← this]; ring
  · exact seg _ _ h

/-- the derivative of a homogeneous map is constant on rays -/
theorem der_ray {G : E → E} {D : E → (E →L[ℝ] E)} (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t • G x) (d : ∀ x, x ≠ 0 → HasFDerivAt G (D x) x) {s : ℝ} (s0 : 0 < s) {x : E} (hx : x ≠ 0) : D (s • x) = D x := by
  have u0 : s • x ≠ 0 := smul_ne_zero s0.ne' hx
  have h1 : HasFDerivAt (fun z => G (s • z)) ((D (s • x)).comp (s • ContinuousLinearMap.id ℝ E)) x := (d _ u0).comp x ((hasFDerivAt_id x).const_smul s)
  have h2 := h1.const_smul s⁻¹
  have h3 : (fun z => s⁻¹ • G (s • z)) = G := by funext z; rw [hom s z s0.le, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
  have h4 : HasFDerivAt G (s⁻¹ • (D (s • x)).comp (s • ContinuousLinearMap.id ℝ E)) x := by rw [← h3]; exact h2
  rw [(d x hx).unique h4]; ext z
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]

/-- the working form of a motion: -/
structure Iso (Ψ : S → E → E) : Prop where
  hom : ∀ y (t : ℝ) x, 0 ≤ t → Ψ y (t • x) = t • Ψ y x
  ct : Continuous fun z : S × E => Ψ z.1 z.2
  bij : ∀ y, Function.Bijective (Ψ y)
  df : ∃ D : S → E → (E →L[ℝ] E), (∀ y x, x ≠ 0 → HasFDerivAt (Ψ y) (D y x) x) ∧ ContinuousOn (fun z : S × E => D z.1 z.2) {z | z.2 ≠ 0}
  low : ∃ n : ℝ, 0 < n ∧ ∀ y x x', n * ‖x - x'‖ ≤ ‖Ψ y x - Ψ y x'‖

theorem Iso.zero {Ψ : S → E → E} (h : Iso Ψ) (y : S) : Ψ y 0 = 0 := by simpa using h.hom y 0 0 le_rfl

theorem iso_id : Iso fun (_ : S) (x : E) => x where
  hom _ _ _ _ := rfl
  ct := continuous_snd
  bij _ := Function.bijective_id
  df := ⟨fun _ _ => ContinuousLinearMap.id ℝ _, fun _ x _ => hasFDerivAt_id x, continuousOn_const⟩
  low := ⟨1, one_pos, fun _ _ _ => by rw [one_mul]⟩

theorem iso_comp {Ψ Θ : S → E → E} (h : Iso Ψ) (k : Iso Θ) : Iso fun y x => Θ y (Ψ y x) where
  hom y t x ht := by rw [h.hom y t x ht, k.hom y t _ ht]
  ct := k.ct.comp (continuous_fst.prodMk h.ct)
  bij y := (k.bij y).comp (h.bij y)
  df := by
    obtain ⟨D, d1, d2⟩ := h.df; obtain ⟨D', e1, e2⟩ := k.df
    have nz : ∀ y x, x ≠ 0 → Ψ y x ≠ 0 := fun y x hx q => hx ((h.bij y).1 (q.trans (h.zero y).symm))
    refine ⟨fun y x => (D' y (Ψ y x)).comp (D y x), fun y x hx => (e1 y _ (nz y x hx)).comp x (d1 y x hx), ?_⟩
    exact (e2.comp (f := fun z : S × E => (z.1, Ψ z.1 z.2)) (continuous_fst.prodMk h.ct).continuousOn fun z hz => nz z.1 z.2 hz).clm_comp d2
  low := by
    obtain ⟨n, n0, hn⟩ := h.low; obtain ⟨n', n0', hn'⟩ := k.low
    exact ⟨n' * n, mul_pos n0' n0, fun y x x' => by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hn y x x') n0'.le).trans (hn' y _ _)⟩

/-- NEAR THE IDENTITY -/
theorem iso_near {G : S → E → E} {D : S → E → (E →L[ℝ] E)} (hom : ∀ y (t : ℝ) x, 0 ≤ t → G y (t • x) = t • G y x) (d : ∀ y x, x ≠ 0 → HasFDerivAt (G y) (D y x) x)
    (dc : ContinuousOn (fun z : S × E => D z.1 z.2) {z | z.2 ≠ 0}) (ec : ContinuousOn (fun z : S × E => G z.1 z.2) {z | z.2 ≠ 0}) (b : ∀ y x, ‖x‖ = 1 → ‖D y x‖ ≤ 1 / 2) : Iso fun y x => x + G y x := by
  have b' : ∀ y x, x ≠ 0 → ‖D y x‖ ≤ 1 / 2 := fun y x hx => by
    have n0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [← der_ray (hom y) (d y) (inv_pos.2 n0) hx]
    exact b y _ (by rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 n0).le, inv_mul_cancel₀ n0.ne'])
  have L := fun y => lip_of (by norm_num) (hom y) (d y) (b' y)
  have E0 : ∀ y, G y 0 = 0 := fun y => by simpa using hom y 0 0 le_rfl
  have lo : ∀ y x x', 1 / 2 * ‖x - x'‖ ≤ ‖(x + G y x) - (x' + G y x')‖ := fun y x x' => by
    have h1 := L y x x'
    have h2 : ‖x - x'‖ ≤ ‖(x + G y x) - (x' + G y x')‖ + ‖G y x - G y x'‖ := by
      have := norm_sub_le ((x + G y x) - (x' + G y x')) (G y x - G y x')
      rwa [show (x + G y x) - (x' + G y x') - (G y x - G y x') = x - x' by abel] at this
    linarith
  refine ⟨fun y t x ht => by rw [hom y t x ht, smul_add], continuous_snd.add ?_, fun y => ⟨fun x x' h => ?_, fun z => ?_⟩, ⟨fun y x => ContinuousLinearMap.id ℝ _ + D y x, fun y x hx => (hasFDerivAt_id x).add (d y x hx), continuousOn_const.add dc⟩, ⟨1 / 2, by norm_num, lo⟩⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨y, x⟩
    rcases eq_or_ne x 0 with q | q
    · subst q
      show Filter.Tendsto _ _ (𝓝 (G y 0))
      rw [E0]
      have z : Filter.Tendsto (fun z : S × E => 1 / 2 * ‖z.2‖) (𝓝 (y, 0)) (𝓝 0) := by
        have : Continuous fun z : S × E => 1 / 2 * ‖z.2‖ := by fun_prop
        simpa using this.tendsto (y, 0)
      refine squeeze_zero_norm (fun z => ?_) z
      have := L z.1 z.2 0; rwa [E0, sub_zero, sub_zero] at this
    · exact ec.continuousAt ((isOpen_ne.preimage continuous_snd).mem_nhds q)
  · have := lo y x x'
    rw [show (x + G y x) - (x' + G y x') = 0 from sub_eq_zero.2 h, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have K : ContractingWith (1 / 2) fun x => z - G y x := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]; simpa using L y x x'⟩
    refine ⟨ContractingWith.fixedPoint _ K, ?_⟩
    have := K.fixedPoint_isFixedPt
    have h : z - G y (ContractingWith.fixedPoint _ K) = ContractingWith.fixedPoint _ K := this
    exact (eq_sub_iff_add_eq.1 h.symm)

/-! ### One step -/
/-- the cut-off function: 1 for r ≤ w, 0 for r ≥ 2w -/
noncomputable def cut (w r : ℝ) : ℝ := Real.smoothTransition (2 - r * w⁻¹)

theorem cut_cd (w : ℝ) : ContDiff ℝ 1 (cut w) := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))

theorem cut_one {w r : ℝ} (w0 : 0 < w) (h : r ≤ w) : cut w r = 1 := Real.smoothTransition.one_of_one_le (by
  have : r * w⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one w0).2 h
  linarith)

theorem cut_zero {w r : ℝ} (w0 : 0 < w) (h : 2 * w ≤ r) : cut w r = 0 := Real.smoothTransition.zero_of_nonpos (by
  have : 2 ≤ r * w⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ w0).2 h
  linarith)

variable {J : Type} [Fintype J]

/-- ONE STEP: a map x + G(x) that is B_j on the thin neighbourhood of the j-th cone, the cones being the images of C_j under the inverses of N_j -/
theorem step {C : J → X → Set E} (hC : ∀ j a, Cone (C j a)) (dC : ∀ j, DistCont (C j)) {N B : J → X → E →L[ℝ] E} (Nc : ∀ j, Continuous (N j)) (Bc : ∀ j, Continuous (B j))
    (N0 : ∀ j a x, x ≠ 0 → N j a x ≠ 0) {w : ℝ} (w0 : 0 < w) (dis : ∀ i j, i ≠ j → ∀ a x, x ≠ 0 → 4 * w ≤ ang (C i a) (N i a x) + ang (C j a) (N j a x)) :
    ∃ G : X → E → E, CD G ∧ (∀ a (t : ℝ) x, 0 ≤ t → G a (t • x) = t • G a x) ∧ (∀ a j x, x ≠ 0 → ang (C j a) (N j a x) ≤ w → x + G a x = B j a x) ∧ ∀ a, (∀ j, B j a = 1) → ∀ x, G a x = 0 := by
  classical
  let χ : J → X → E → ℝ := fun j a x => cut w (ang (C j a) (N j a x))
  refine ⟨fun a x => ∑ j, χ j a x • (B j a - 1) x, CD.sum _ fun j => ?_, fun a t x ht => ?_, fun a j x hx h => ?_, fun a h x => ?_⟩
  · exact ((((ang_CD (hC j) (dC j)).pre continuous_id (Nc j) (N0 j))).real (cut_cd w)).smulLin ((Bc j).sub continuous_const)
  · rcases ht.eq_or_lt with q | q
    · subst q; simp
    · simp only [χ]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, ang_smul (hC j a) q, smul_comm]
  · have x1 : χ j a x = 1 := cut_one w0 h
    have x0 : ∀ i, i ≠ j → χ i a x = 0 := fun i ij => cut_zero w0 (by have := dis i j ij a x hx; linarith)
    show x + ∑ i, χ i a x • (B i a - 1) x = _
    rw [Finset.sum_eq_single j (fun i _ ij => by rw [x0 i ij, zero_smul]) fun r => absurd (Finset.mem_univ j) r, x1, one_smul]
    simp
  · exact Finset.sum_eq_zero fun j _ => by simp [h j]

theorem inv_ct {L : X → E →L[ℝ] E} (h : Continuous L) (u : ∀ a, IsUnit (L a)) : Continuous fun a => Ring.inverse (L a) :=
  continuous_iff_continuousAt.2 fun a => by
    obtain ⟨v, hv⟩ := u a
    have := NormedRing.inverse_continuousAt v
    rw [hv] at this
    exact ContinuousAt.comp (g := Ring.inverse) this h.continuousAt

theorem inv_l {L : E →L[ℝ] E} (u : IsUnit L) (x : E) : Ring.inverse L (L x) = x := by
  have := congrArg (fun T : E →L[ℝ] E => T x) (Ring.inverse_mul_cancel L u); simpa using this

theorem inv_r {L : E →L[ℝ] E} (u : IsUnit L) (x : E) : L (Ring.inverse L x) = x := by
  have := congrArg (fun T : E →L[ℝ] E => T x) (Ring.mul_inverse_cancel L u); simpa using this

theorem unit_ne {L : E →L[ℝ] E} (u : IsUnit L) {x : E} (hx : x ≠ 0) : Ring.inverse L x ≠ 0 := fun q => hx (by rw [← inv_r u x, q, map_zero])

section

variable [CompactSpace S]

/-- the cones L_j C_j have one angular distance -/
theorem apart {C : J → S → Set E} (hC : ∀ j y, Cone (C j y)) (dC : ∀ j, DistCont (C j)) {L : J → S × I → E →L[ℝ] E} (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z))
    (dis : ∀ z : S × I, ∀ i j, i ≠ j → ∀ x, (∃ c ∈ C i z.1, x = L i z c) → (∃ c ∈ C j z.1, x = L j z c) → x = 0) :
    ∃ w : ℝ, 0 < w ∧ ∀ i j, i ≠ j → ∀ (z : S × I) x, x ≠ 0 → 4 * w ≤ ang (C i z.1) (Ring.inverse (L i z) x) + ang (C j z.1) (Ring.inverse (L j z) x) := by
  have one : ∀ p : J × J, ∃ w : ℝ, 0 < w ∧ (p.1 ≠ p.2 → ∀ (z : S × I) (x : sphere (0 : E) 1), w ≤ ang (C p.1 z.1) (Ring.inverse (L p.1 z) x.1) + ang (C p.2 z.1) (Ring.inverse (L p.2 z) x.1)) := by
    rintro ⟨i, j⟩
    by_cases ij : i = j
    · exact ⟨1, one_pos, fun h => absurd ij h⟩
    have nz : ∀ x : sphere (0 : E) 1, x.1 ≠ 0 := fun x q => by have := mem_sphere_zero_iff_norm.1 x.2; rw [q, norm_zero] at this; exact zero_ne_one this
    have ct : ∀ j, Continuous fun z : (S × I) × sphere (0 : E) 1 => ang (C j z.1.1) (Ring.inverse (L j z.1) z.2.1) := fun j => by
      obtain ⟨_, -, -, h⟩ := ang_CD (hC j) (dC j)
      have c := (inv_ct (Lc j) (Lu j)).comp (continuous_fst (X := S × I) (Y := sphere (0 : E) 1))
      exact h.comp_continuous (f := fun z : (S × I) × sphere (0 : E) 1 => (z.1.1, Ring.inverse (L j z.1) z.2.1)) ((continuous_fst.comp continuous_fst).prodMk (c.clm_apply (continuous_subtype_val.comp continuous_snd))) fun z => unit_ne (Lu j z.1) (nz z.2)
    obtain ⟨w, w0, h⟩ := isCompact_univ.exists_forall_le' ((ct i).add (ct j)).continuousOn (a := 0) fun z _ => by
      refine lt_of_le_of_ne (add_nonneg (ang_nn _ _) (ang_nn _ _)) fun q => nz z.2 ?_
      have q1 : ang (C i z.1.1) (Ring.inverse (L i z.1) z.2.1) = 0 := le_antisymm (by have := ang_nn (C j z.1.1) (Ring.inverse (L j z.1) z.2.1); simp only [Pi.add_apply] at q; linarith) (ang_nn _ _)
      have q2 : ang (C j z.1.1) (Ring.inverse (L j z.1) z.2.1) = 0 := by simp only [Pi.add_apply] at q; linarith
      exact dis z.1 i j ij _ ⟨_, (ang_zero (hC i _) (unit_ne (Lu i z.1) (nz z.2))).1 q1, (inv_r (Lu i z.1) _).symm⟩ ⟨_, (ang_zero (hC j _) (unit_ne (Lu j z.1) (nz z.2))).1 q2, (inv_r (Lu j z.1) _).symm⟩
    exact ⟨w, w0, fun _ z x => h (z, x) (mem_univ _)⟩
  choose w w0 h using one
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ w p := by
    by_cases e : Nonempty (J × J)
    · obtain ⟨p, hp⟩ := Finite.exists_min w
      exact ⟨w p, w0 p, hp⟩
    · exact ⟨1, one_pos, fun p => absurd ⟨p⟩ e⟩
  refine ⟨m / 4, by positivity, fun i j ij z x hx => ?_⟩
  have n0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have s1 : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.2 n0).le, inv_mul_cancel₀ n0.ne']
  have := (hm (i, j)).trans (h (i, j) ij z ⟨_, s1⟩)
  simp only [map_smul] at this
  rw [ang_smul (hC i _) (inv_pos.2 n0), ang_smul (hC j _) (inv_pos.2 n0)] at this
  linarith

/-- THE PATH -/
theorem path {C : J → S → Set E} (hC : ∀ j y, Cone (C j y)) (dC : ∀ j, DistCont (C j)) {L : J → S × I → E →L[ℝ] E} (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z)) (L0 : ∀ j y, L j (y, 0) = 1)
    (dis : ∀ z : S × I, ∀ i j, i ≠ j → ∀ x, (∃ c ∈ C i z.1, x = L i z c) → (∃ c ∈ C j z.1, x = L j z c) → x = 0) :
    ∃ w : ℝ, 0 < w ∧ ∃ Ψ : S → E → E, Iso Ψ ∧ ∀ y j x, x ≠ 0 → ang (C j y) x ≤ w → Ψ y x = L j (y, 1) x := by
  obtain ⟨w, w0, hw⟩ := apart hC dC Lc Lu dis
  refine ⟨w, w0, ?_⟩
  have ic := fun j => inv_ct (Lc j) (Lu j)
  -- a = (t, u, y): the step from t to u
  have c1 : Continuous fun a : I × I × S => (a.2.2, a.1) := by fun_prop
  have c2 : Continuous fun a : I × I × S => (a.2.2, a.2.1) := by fun_prop
  obtain ⟨G, ⟨D, d1, d2, d3⟩, hom, lin, van⟩ := step (X := I × I × S) (C := fun j a => C j a.2.2) (fun j a => hC j _) (fun j x => (dC j x).comp (continuous_snd.comp continuous_snd))
    (N := fun j a => Ring.inverse (L j (a.2.2, a.1))) (B := fun j a => L j (a.2.2, a.2.1) * Ring.inverse (L j (a.2.2, a.1)))
    (fun j => (ic j).comp c1) (fun j => ((Lc j).comp c2).mul ((ic j).comp c1)) (fun j a x hx => unit_ne (Lu j _) hx) w0 (fun i j ij a x hx => hw i j ij (a.2.2, a.1) x hx)
  -- the derivative is small for small steps
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ (t u : I) (y : S) (x : E), ‖x‖ = 1 → |(u : ℝ) - t| < δ → ‖D (t, u, y) x‖ ≤ 1 / 2 := by
    have nz : ∀ x : sphere (0 : E) 1, x.1 ≠ 0 := fun x q => by have := mem_sphere_zero_iff_norm.1 x.2; rw [q, norm_zero] at this; exact zero_ne_one this
    have dc : Continuous fun z : (I × I × S) × sphere (0 : E) 1 => ‖D z.1 z.2.1‖ := by
      have : Continuous fun z : (I × I × S) × sphere (0 : E) 1 => D z.1 z.2.1 := d2.comp_continuous (f := fun z : (I × I × S) × sphere (0 : E) 1 => (z.1, z.2.1)) (by fun_prop) fun z => nz z.2
      exact this.norm
    have K : IsCompact {z : (I × I × S) × sphere (0 : E) 1 | 1 / 2 ≤ ‖D z.1 z.2.1‖} := (isClosed_le continuous_const dc).isCompact
    have fc : ContinuousOn (fun z : (I × I × S) × sphere (0 : E) 1 => |(z.1.2.1 : ℝ) - z.1.1|) {z : (I × I × S) × sphere (0 : E) 1 | 1 / 2 ≤ ‖D z.1 z.2.1‖} := by
      refine Continuous.continuousOn ?_; fun_prop
    obtain ⟨δ, δ0, h⟩ := K.exists_forall_le' fc (a := 0) fun z hz => by
      refine abs_pos.2 fun q => ?_
      have e : z.1.2.1 = z.1.1 := Subtype.ext (sub_eq_zero.1 q)
      have E0 : G z.1 = fun _ => 0 := by
        funext x; exact van z.1 (fun j => by simp only [e]; exact Ring.mul_inverse_cancel _ (Lu j _)) x
      have h0 := d1 z.1 z.2.1 (nz z.2)
      rw [E0] at h0
      have := h0.unique (hasFDerivAt_const _ _)
      have hz' : 1 / 2 ≤ ‖D z.1 z.2.1‖ := hz
      rw [this, norm_zero] at hz'; norm_num at hz'
    refine ⟨δ, δ0, fun t u y x hx h' => ?_⟩
    by_contra q; push Not at q
    exact absurd (h ((t, u, y), ⟨x, mem_sphere_zero_iff_norm.2 hx⟩) q.le) (not_le.2 h')
  have st : ∀ t u : I, |(u : ℝ) - t| < δ → Iso fun y x => x + G (t, u, y) x := fun t u h => by
    have c : ContinuousOn (fun z : S × E => ((t, u, z.1), z.2)) {z | z.2 ≠ 0} := by refine Continuous.continuousOn ?_; fun_prop
    exact iso_near (fun y => hom (t, u, y)) (fun y => d1 (t, u, y)) (d2.comp (t := {z : (I × I × S) × E | z.2 ≠ 0}) c fun z hz => hz) (d3.comp (t := {z : (I × I × S) × E | z.2 ≠ 0}) c fun z hz => hz) fun y x hx => hδ t u y x hx h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
  have n1 : (0 : ℝ) < n + 1 := by positivity
  let q : ℕ → I := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (i / (n + 1))
  have qv : ∀ i : ℕ, i ≤ n + 1 → (q i : ℝ) = i / (n + 1) := fun i hi => by
    have : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one n1).2 this⟩)
  have main : ∀ i : ℕ, i ≤ n + 1 → ∃ Ψ : S → E → E, Iso Ψ ∧ ∀ y j x, x ≠ 0 → ang (C j y) x ≤ w → Ψ y x = L j (y, q i) x := by
    intro i
    induction i with
    | zero =>
      intro _
      have q0 : q 0 = 0 := Subtype.ext (by rw [qv 0 (Nat.zero_le _)]; simp)
      exact ⟨fun _ x => x, iso_id, fun y j x _ _ => by rw [q0, L0]; rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨Ψ, h1, h2⟩ := ih (by omega)
      refine ⟨_, iso_comp h1 (st (q i) (q (i + 1)) ?_), fun y j x hx ha => ?_⟩
      · rw [qv _ hi, qv i (by omega)]
        have : ((i + 1 : ℕ) : ℝ) / (n + 1) - i / (n + 1) = 1 / (n + 1) := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]; exact hn
      · have e : Ring.inverse (L j (y, q i)) (Ψ y x) = x := by rw [h2 y j x hx ha, inv_l (Lu j _)]
        have nz : Ψ y x ≠ 0 := fun q' => hx ((h1.bij y).1 (q'.trans (h1.zero y).symm))
        have := lin (q i, q (i + 1), y) j (Ψ y x) nz (by simp only [e]; exact ha)
        show Ψ y x + G (q i, q (i + 1), y) (Ψ y x) = _
        rw [this]
        show L j (y, q (i + 1)) (Ring.inverse (L j (y, q i)) (Ψ y x)) = _
        rw [e]
  obtain ⟨Ψ, h1, h2⟩ := main (n + 1) le_rfl
  have q1 : q (n + 1) = 1 := Subtype.ext (by rw [qv _ le_rfl]; push_cast; exact div_self n1.ne')
  exact ⟨Ψ, h1, fun y j x hx ha => by rw [h2 y j x hx ha, q1]⟩

end

/-! ### The statement -/
/-- the maps of `st:move`: homogeneous homeomorphisms Υ_y of E, continuously differentiable off 0 with an invertible derivative, Υ_y and DΥ_y continuous in (y, x) -/
structure IsMotion (Υ : S → E ≃ₜ E) : Prop where
  hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x
  ct : Continuous fun z : S × E => Υ z.1 z.2
  df : ∃ D : S → E → (E ≃L[ℝ] E), (∀ y x, x ≠ 0 → HasFDerivAt (Υ y) (D y x : E →L[ℝ] E) x) ∧ ContinuousOn (fun z : S × E => (D z.1 z.2 : E →L[ℝ] E)) {z | z.2 ≠ 0}

theorem der_low {G : E → E} {D : E →L[ℝ] E} {x : E} (d : HasFDerivAt G D x) {n : ℝ} (h : ∀ x x', n * ‖x - x'‖ ≤ ‖G x - G x'‖) (v : E) : n * ‖v‖ ≤ ‖D v‖ := by
  have t := (d.hasLineDerivAt v).tendsto_slope_zero
  have t' := t.norm.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun s hs => (ne_of_gt hs))
  refine ge_of_tendsto t' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have s0 : 0 < s := hs
  have := h (x + s • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0.le] at this
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, ← div_eq_inv_mul, le_div_iff₀ s0]
  linarith

theorem Iso.motion {Ψ : S → E → E} (h : Iso Ψ) : ∃ Υ : S → E ≃ₜ E, IsMotion Υ ∧ ∀ y x, Υ y x = Ψ y x := by
  classical
  obtain ⟨n, n0, hn⟩ := h.low
  obtain ⟨D, d1, d2⟩ := h.df
  have cy : ∀ y, Continuous (Ψ y) := fun y => h.ct.comp (continuous_const.prodMk continuous_id)
  have li : ∀ y, LipschitzWith (Real.toNNReal n⁻¹) (Equiv.ofBijective (Ψ y) (h.bij y)).symm := fun y => LipschitzWith.of_dist_le_mul fun a b => by
    have := hn y ((Equiv.ofBijective (Ψ y) (h.bij y)).symm a) ((Equiv.ofBijective (Ψ y) (h.bij y)).symm b)
    rw [Equiv.ofBijective_apply_symm_apply (Ψ y) (h.bij y), Equiv.ofBijective_apply_symm_apply (Ψ y) (h.bij y)] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.2 n0).le, ← div_eq_inv_mul, le_div_iff₀' n0]
    exact this
  let Υ : S → E ≃ₜ E := fun y => { toEquiv := Equiv.ofBijective (Ψ y) (h.bij y), continuous_toFun := cy y, continuous_invFun := (li y).continuous }
  have eq : ∀ y x, Υ y x = Ψ y x := fun _ _ => rfl
  have inj : ∀ y x, x ≠ 0 → Function.Injective (D y x) := fun y x hx => (injective_iff_map_eq_zero _).2 fun v hv => by
    have := der_low (d1 y x hx) (hn y) v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
  let D' : S → E → (E ≃L[ℝ] E) := fun y x => if hx : x ≠ 0 then (LinearEquiv.ofInjectiveEndo (D y x : E →ₗ[ℝ] E) (inj y x hx)).toContinuousLinearEquiv else ContinuousLinearEquiv.refl ℝ E
  have eD : ∀ y x, x ≠ 0 → (D' y x : E →L[ℝ] E) = D y x := fun y x hx => by
    ext v; simp only [D', hx, ne_eq, not_false_eq_true, dite_true]; rfl
  refine ⟨Υ, ⟨h.hom, h.ct, D', fun y x hx => ?_, d2.congr fun z hz => eD z.1 z.2 hz⟩, eq⟩
  rw [eD y x hx]; exact d1 y x hx

/--
SOURCE. Let C_1, ..., C_m be closed convex cones in R⁴ that contain no line and are continuous in y ∈ S (S is a compact set). Let
L_j(y,q) ∈ GL_4(R), 0 ≤ q ≤ 1, be continuous with L_j(y,0) = 1, such that for all (y,q) the cones L_j(y,q) C_j(y) meet pairwise in 0 only.
Then there are homogeneous homeomorphisms Υ_y of R⁴, continuously differentiable outside 0 with invertible derivative, with Υ_y and
DΥ_y continuous in (y,x), such that Υ_y = L_j(y,1) in a neighbourhood of C_j(y) minus 0.
HAND PROOF. The nearest point p(y,x) of C(y) is continuous in (y,x) (parallelogram law), and dist(x,C(y))² has the derivative
2⟨x - p(y,x), ·⟩; so ρ_j(y,x) = dist(x,C_j(y))²/|x|² is continuously differentiable off 0, continuous in y, and constant on rays. For q put
ρ_j^q(x) = ρ_j(y, L_j(y,q)⁻¹x); it is 0 exactly on L_j(y,q)C_j(y). For i ≠ j the sum ρ_i^q + ρ_j^q has no zero on the compact set
S x [0,1] x S³, so it is at least 4w with one w > 0. Let χ be smooth, 1 for r ≤ w and 0 for r ≥ 2w. For t, u in [0,1] let
Υ^{t,u}(x) = x + ∑_j χ(ρ_j^t(x)) (L_j(y,u)L_j(y,t)⁻¹ - 1)x. At a point with ρ_j^t(x) ≤ w all other terms are 0, so there Υ^{t,u} = L_j(y,u)L_j(y,t)⁻¹.
For u = t the sum is 0; by compactness its derivative has norm ≤ 1/2 for |u - t| < δ; so it is 1/2-Lipschitz (segments; Compose the steps from i/N to (i+1)/N, N > 1/δ. By induction the product
of the first i steps is L_j(y,i/N) where ρ_j(y,x) ≤ w.
FIDELITY. E is any finite-dimensional Euclidean space (paper: R⁴). J is the finite set of names 1, ..., m. S is any compact topological space
(paper: a compact semialgebraic set). `Cone` = closed, convex, contains 0, closed under factors t ≥ 0. "Continuous in y" is
`DistCont`: for each point x the distance from x to C_j(y) is continuous in y; this follows from continuity of C_j(y) ∩ {|x| ≤ 1} in the
Hausdorff distance (`distCont_of_hausdorff`). "Contain no line" (hypothesis `nl`) is kept, but the proof does not use it. L_j(y,q) is a continuous family of
invertible linear maps. "In a neighbourhood of C_j(y) minus 0" is stated in the stronger form of the end of the paper's proof: one w > 0 for all y and j,
on all x ≠ 0 with dist(x,C_j(y))² ≤ w|x|²; this set contains an open set that contains C_j(y) minus 0. -/
theorem motions [CompactSpace S] (C : J → S → Set E) (hC : ∀ j y, Cone (C j y)) (nl : ∀ j y, ∀ x ∈ C j y, -x ∈ C j y → x = 0) (dC : ∀ j, DistCont (C j))
    (L : J → S × I → E →L[ℝ] E) (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z)) (L0 : ∀ j y, L j (y, 0) = 1)
    (dis : ∀ (y : S) (q : I) i j, i ≠ j → (L i (y, q) '' C i y) ∩ (L j (y, q) '' C j y) = {0}) :
    ∃ Υ : S → E ≃ₜ E, IsMotion Υ ∧ ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j (y, 1) x := by
  obtain ⟨w, w0, Ψ, h1, h2⟩ := path hC dC Lc Lu L0 fun z i j ij x ⟨c, hc, e⟩ ⟨c', hc', e'⟩ => by
    have : x ∈ (L i (z.1, z.2) '' C i z.1) ∩ (L j (z.1, z.2) '' C j z.1) := ⟨⟨c, hc, e.symm⟩, ⟨c', hc', e'.symm⟩⟩
    rw [dis z.1 z.2 i j ij] at this; exact this
  obtain ⟨Υ, m, e⟩ := h1.motion
  refine ⟨Υ, m, w, w0, fun y j x hx h => ?_⟩
  rw [e]; refine h2 y j x hx ?_
  have : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  unfold ang; rw [← div_eq_mul_inv, div_le_iff₀ this]; exact h

end PL.M6.Motion
