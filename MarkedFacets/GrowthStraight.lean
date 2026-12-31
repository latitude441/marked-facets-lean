/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.NewFanTable
public import Library.MarkedFacetSteps.StraightFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, end of part (4) of the proof of (∗): the result is a straight family for F

PRINTED (part (4), "Growth"): "Let L_j(y,q) be the linear map that fixes c_j and multiplies the directions of the hyperplane of F_j by 1 + q(1/r' - 1). For r' ≤ λ ≤ 1 the cones over c_j + λD_j are contained in the cones over the F_j (take s ≥ r, so r' ≤ 1). These meet pairwise in 0 only … So the smaller cones do the same. Step 10.e gives Υ_y, linear near F'_j, with Υ_y(F'_j) = F_j. Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f. The result is a straight family for F."

HAND PROOF. Write ρ = r'. (a) The map L(y,q) x = (1 + qκ)x - qκ g(x)c, κ = 1/ρ - 1, fixes c and multiplies the vectors of the hyperplane g = 0 by 1 + qκ (`growMap_point`). It is continuous in (y,q), it is the identity for q = 0, and it is invertible (`growMap_unit`). It takes the vertex c + ρ N d of F'_j to c + λ N d with λ = (1 + qκ)ρ in [ρ, 1]. Since c is a mean of the vertices of F_j, this point is in the cone over F_j (`sub`). So the images of the cones over the F'_j meet pairwise in 0 only.
(b) The cones over the F'_j are closed convex cones without a line, and they are continuous in y (`cone_dist`): a nearest point of x has length ≤ 2|x|, so its coefficients have the sum g(point) ≤ 2G|x|, and the distance from x is the minimum of a continuous function of (y, w) over one compact set of lists w.
(c) Step 10.e (`motions`) gives Υ_y, equal to L(y,1) near the cone over F'_j; L(y,1) takes c + ρ N d to c + N d.
(d) Take an order of the names, `collar_secant` for the numbers ϱ₀ and for a number r of the subdivision, and the fans of `new_fan`. Leave out the names that are not rays (`fan_sub`). Each cone of these fans is one of the three kinds of `collar_secant` (`NewCone`): the simplices of the subdivision outside the collars and in an outer frustum are subdivisions for a part of the names (`edge_pull`). So the images under the secant map of Υ_y are complete fans with the same table and with the rays Υ_y(v_i(y)).
(e) The conditions of a straight family: the rays are continuous in y, because the positions and Υ are. The cone over K_j becomes the cone over F_j, with the vertices c + N d as rays. Each other cone of full dimension is simplicial: its generators before the map are independent, so there are at most 4, and the 4 or fewer images span the space, so they are independent.
(f) `fan_lists`: the space with the Euclidean norm and the space of the lists of 4 numbers have the same fans.

FIDELITY. `growth_straight` has the conclusion `Straight` for the vertices c_j(y) + N_j(y)(d_j a) of F_j: this is the definition of a straight family in the library (file `StraightFamily`), and the theorem `straight` there goes from it to an extension. S is compact. Hypotheses: `K` says that F_j is a polytope in the hyperplane g_j = 1 with triangles as 2-faces and with the inner point c_j. `cc`, `cg`, `cp`, `cϱ`, `cu`: the data are continuous in y. `dis`: the cones over the F_j meet pairwise in 0 only; the print has this from the proof of Step 8.a. The file `ConesApart` proves it, and `growth_straight_of_system` there does not have this hypothesis. `H`: for each y the fan with the generators u_y is a fan of part (3) for the polytopes F'_j = c_j + ρ(F_j - c_j), with one table 𝒦 and one list of names for all y (`CollarFan`, file `NewFans`); this is the end of part (3) and it is a hypothesis here. ρ = r' is a constant with 0 < ρ ≤ 1. There is at least one marked facet.
`growth` is the same for a space of dimension k + 1. The paper has k = 3, and for a non-empty S the hypotheses can hold only for k = 3, because the F_j have triangles as 2-faces. The space of the paper has dimension 4, and here it has its Euclidean norm; the conclusion does not depend on the norm. Clean: only the three standard axioms, no cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `growth_straight` WEAKER than part (4): it assumes that the cones over the F_j meet only in 0. The conclusion is the printed one. `growth_straight_of_system` (file `ConesApart`) has no such hypothesis.
* `growth` WEAKER for the same reason. It adds no dimension to `growth_straight`.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (cone)
open PL.M6.Motion (IsMotion DistCont Cone)

set_option linter.unusedSectionVars false

attribute [-instance] instDecidableEqSum LinearOrder.toDecidableEq instDecidableEqSigma

/-! ### The cone over a polytope that depends on y -/

section dist

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S] {V : Type} [Fintype V]

theorem cone_all {p : V → E} {x : E} : x ∈ cone p Set.univ ↔ ∃ w : V → ℝ, (∀ a, 0 ≤ w a) ∧ x = ∑ a, w a • p a :=
  ⟨fun ⟨w, w0, _, e⟩ => ⟨w, w0, e⟩, fun ⟨w, w0, e⟩ => ⟨w, w0, fun _ ha => absurd trivial ha, e⟩⟩

/-- the cone with finitely many generators is closed (`farkas`). A step. -/
theorem cone_closed (p : V → E) : IsClosed (cone p Set.univ) := by
  have : cone p Set.univ = ⋂ l : {l : E →ₗ[ℝ] ℝ // ∀ a, 0 ≤ l (p a)}, {x | 0 ≤ l.1 x} := by
    ext x; rw [Set.mem_iInter]
    constructor
    · intro hx l
      obtain ⟨w, w0, rfl⟩ := cone_all.1 hx
      show 0 ≤ l.1 _; rw [map_sum]
      exact Finset.sum_nonneg fun a _ => by rw [map_smul]; exact mul_nonneg (w0 a) (l.2 a)
    · intro hx; by_contra q
      obtain ⟨l, l0, lx⟩ := farkas univ p x fun ⟨a, a0, _, ax⟩ => q (cone_all.2 ⟨a, a0, ax⟩)
      exact absurd (hx ⟨l, fun a => l0 a (mem_univ a)⟩) (not_le.2 lx)
  rw [this]
  exact isClosed_iInter fun l => isClosed_le continuous_const l.1.continuous_of_finiteDimensional

theorem cone_cone (p : V → E) : Cone (cone p Set.univ) := by
  refine ⟨cone_closed p, fun x hx y hy a b ha hb _ => ?_, cone_all.2 ⟨fun _ => 0, fun _ => le_rfl, by simp⟩, fun t t0 x hx => ?_⟩
  · obtain ⟨w, w0, rfl⟩ := cone_all.1 hx
    obtain ⟨w', w0', rfl⟩ := cone_all.1 hy
    exact cone_all.2 ⟨fun i => a * w i + b * w' i, fun i => add_nonneg (mul_nonneg ha (w0 i)) (mul_nonneg hb (w0' i)), by simp only [add_smul, sum_add_distrib, mul_smul, smul_sum]⟩
  · obtain ⟨w, w0, rfl⟩ := cone_all.1 hx
    exact cone_all.2 ⟨fun i => t * w i, fun i => mul_nonneg t0 (w0 i), by simp only [mul_smul, smul_sum]⟩

/-- **The cone over a polytope with continuous vertices in the hyperplanes `g = 1` is continuous in y.** Hand proof: a nearest point of x has length at most 2|x|, so its coefficients have a sum at most 2 G |x|, where G bounds all g_y. So the distance is the minimum of a continuous function of (y, w) over one compact set of lists w. -/
theorem cone_dist {p : S → V → E} (cp : ∀ a, Continuous fun y => p y a) {g : S → E →L[ℝ] ℝ} (cg : Continuous g) (gp : ∀ y a, g y (p y a) = 1) : DistCont fun y => cone (p y) Set.univ := by
  intro x
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have hG : ∀ y, ‖g y‖ ≤ |G| := fun y => (hG y (Set.mem_univ y)).trans (le_abs_self G)
  let R := |G| * (2 * ‖x‖)
  have R0 : 0 ≤ R := by positivity
  let Q : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 R
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  let f : S → (V → ℝ) → ℝ := fun y w => dist x (∑ a, w a • p y a)
  have cf : Continuous ↿f := by
    show Continuous fun z : S × (V → ℝ) => dist x (∑ a, z.2 a • p z.1 a)
    exact continuous_const.dist (continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_snd).smul ((cp a).comp continuous_fst))
  have key : ∀ y, Metric.infDist x (cone (p y) Set.univ) = sInf (f y '' Q) := fun y => by
    have C := cone_cone (p y)
    have bd : BddBelow (f y '' Q) := ⟨0, by rintro _ ⟨w, -, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_csInf ⟨_, 0, fun a _ => ⟨le_rfl, R0⟩, rfl⟩ ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact Metric.infDist_le_dist_of_mem (cone_all.2 ⟨w, fun a => (hw a trivial).1, rfl⟩)
    · obtain ⟨q, hq, e⟩ := C.cl.exists_infDist_eq_dist ⟨0, C.z⟩ x
      have nq : ‖q‖ ≤ 2 * ‖x‖ := by
        have h1 := Metric.infDist_le_dist_of_mem (x := x) C.z
        rw [e, dist_zero_right, dist_eq_norm] at h1
        have h2 := norm_sub_norm_le q x
        rw [norm_sub_rev] at h2; linarith
      obtain ⟨w, w0, rfl⟩ := cone_all.1 hq
      have s : ∑ a, w a = g y (∑ a, w a • p y a) := by rw [map_sum]; exact sum_congr rfl fun a _ => by rw [map_smul, gp, smul_eq_mul, mul_one]
      have sR : ∑ a, w a ≤ R := by
        rw [s]
        calc _ ≤ ‖g y (∑ a, w a • p y a)‖ := le_abs_self _
          _ ≤ ‖g y‖ * ‖∑ a, w a • p y a‖ := (g y).le_opNorm _
          _ ≤ |G| * (2 * ‖x‖) := mul_le_mul (hG y) nq (norm_nonneg _) (abs_nonneg _)
      rw [e]
      exact csInf_le bd ⟨w, fun a _ => ⟨w0 a, (single_le_sum (fun a _ => w0 a) (mem_univ a)).trans sR⟩, rfl⟩
  show Continuous fun y => Metric.infDist x (cone (p y) Set.univ)
  simp only [key]
  exact hQ.continuous_sInf cf

end dist

/-! ### Names -/

/-- the cones of the new fan are the cones of part (4) in the form of `collar_secant`; here the names that are not rays are left out. A step. -/
theorem names_sub {A I : Type} {K : Set (Set A)} (ray : ∀ s ∈ K, ∀ i ∈ s, {i} ∈ K) {m : I → A} (mi : Function.Injective m) {t : Set {i // {i} ∈ K}} (ht : Subtype.val '' t ∈ K) {σ : Set I} (e : Subtype.val '' t = m '' σ) (ne : Nonempty {i // {i} ∈ K}) :
    ∃ n : I → {i // {i} ∈ K}, Set.InjOn n σ ∧ t = n '' σ ∧ ∀ i ∈ σ, (n i).1 = m i := by
  have hm : ∀ i ∈ σ, {m i} ∈ K := fun i hi => ray _ ht _ (e ▸ ⟨i, hi, rfl⟩)
  let n : I → {i // {i} ∈ K} := fun i => if h : {m i} ∈ K then ⟨m i, h⟩ else ne.some
  have hn : ∀ i ∈ σ, (n i).1 = m i := fun i hi => by simp only [n, dite_eq_left (hm i hi)]
  refine ⟨n, fun i hi k hk q => mi (by rw [← hn i hi, ← hn k hk, q]), Subtype.val_injective.image_injective ?_, hn⟩
  rw [e, Set.image_image]; exact Set.image_congr fun i hi => (hn i hi).symm

/-! ### Growth -/

section growth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]
  {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)]
  {T : ∀ j, Set (Finset (V j))} {c : J → S → E} {g : J → S → E →L[ℝ] ℝ} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {d : ∀ j, S → V j → F j} {N : ∀ j, S → F j →ₗ[ℝ] E}
  {h : ∀ j, S → Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ : J → S → ℝ} {W : Type} [Fintype W] {e o : ∀ j, V j → W} {𝒦 : Set (Set W)} {u : S → W → E}

/-- the linear map `L_j(y, q)`: it fixes `c` and multiplies the directions of the hyperplane by `1 + q κ` -/
noncomputable def growMap (c : E) (g : E →L[ℝ] ℝ) (κ q : ℝ) : E →L[ℝ] E := (1 + q * κ) • ContinuousLinearMap.id ℝ E - (q * κ) • g.smulRight c

theorem growMap_apply (c : E) (g : E →L[ℝ] ℝ) (κ q : ℝ) (x : E) : growMap c g κ q x = (1 + q * κ) • x - (q * κ) • g x • c := by simp [growMap]

theorem growMap_point {c : E} {g : E →L[ℝ] ℝ} (κ q : ℝ) {n : E} (gc : g c = 1) (gn : g n = 0) : growMap c g κ q (c + n) = c + (1 + q * κ) • n := by
  rw [growMap_apply, map_add, gc, gn, add_zero, one_smul, smul_add, add_smul, one_smul]; abel

theorem growMap_unit {c : E} {g : E →L[ℝ] ℝ} {κ q : ℝ} (gc : g c = 1) (pos : 0 < 1 + q * κ) : IsUnit (growMap c g κ q) := by
  have inj : Function.Injective (growMap c g κ q) := (injective_iff_map_eq_zero _).2 fun x hx => by
    rw [growMap_apply] at hx
    have g1 := congrArg g hx
    rw [map_sub, map_smul, map_smul, map_smul, gc, map_zero] at g1
    simp only [smul_eq_mul, mul_one] at g1
    have gx : g x = 0 := by linarith
    rw [gx, zero_smul, smul_zero, sub_zero] at hx
    exact (smul_eq_zero.1 hx).resolve_left pos.ne'
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨inj, ?_⟩
  exact (LinearMap.injective_iff_surjective (f := (growMap c g κ q).toLinearMap)).1 inj

/-- **Section 10, part (4) of the proof of (∗), for a space of dimension k + 1.** Source: "Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f. The result is a straight family for F."
The generators `v y i` are continuous in y; for each y they are the generators of a complete fan with the constant table `𝒦'`; the cone over F_j is one of its cones, with the vertices of F_j as generators; all other cones of full dimension are simplicial.
Hand proof: (a)-(e) of the first comment. Fidelity: the four conditions of a straight family. The hypothesis `H` is the end of part (3), for F'_j = c_j + ρ(F_j - c_j). -/
theorem growth [Nonempty J] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (dis : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (fun a => c i y + N i y (d i y a)) Set.univ → x ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ → x = 0)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    ∃ (A : Type) (_ : Fintype A) (v : S → A → E) (𝒦' : Set (Set A)) (e' : ∀ j, V j → A), (∀ i, Continuous fun y => v y i) ∧ ∀ y,
      PL.M6.Secant.IsFan (v y) 𝒦' ∧ (∀ j a, v y (e' j a) = c j y + N j y (d j y a)) ∧ (∀ j, Set.range (e' j) ∈ 𝒦') ∧
        ∀ s ∈ 𝒦', Submodule.span ℝ (v y '' s) = ⊤ → (∀ j, s ≠ Set.range (e' j)) → LinearIndependent ℝ fun i : s => v y i := by
  rcases isEmpty_or_nonempty S with em | ⟨⟨y0⟩⟩
  · exact ⟨W, inferInstance, u, 𝒦, e, cu, fun y => em.elim y⟩
  -- the orders of the names
  let on : LinearOrder (Names W V) := LinearOrder.lift' (Fintype.equivFin (Names W V)) (Fintype.equivFin _).injective
  let oW : LinearOrder W := LinearOrder.lift' (oldName V) oldName_inj
  have oi : ∀ j, Function.Injective (o j) := fun j a a' q => out_inj.1 ((H y0).two_inj j (a₁ := out a) (a₂ := out a') q)
  let oT : ∀ j, LinearOrder (Two (V j)) := fun j => LinearOrder.lift' (outerNames (W := W) o j) (outerNames_inj oi j)
  have mono : ∀ j (a b : Two (V j)), outerNames (W := W) o j a ≤ outerNames o j b ↔ a ≤ b := fun j a b => Iff.rfl
  have gc : ∀ j y, g j y (c j y) = 1 := fun j y => (H y).gc j
  have gN : ∀ j y z, g j y (N j y z) = 0 := fun j y z => (H y).gn j z
  -- the small polytopes
  let p : ∀ j, S → V j → E := fun j y a => c j y + N j y (ρ • d j y a)
  have cN : ∀ j a, Continuous fun y => N j y (d j y a) := fun j a => ((cp j a).sub (cc j)).congr fun y => by simp
  have cρ : ∀ j a, Continuous fun y => N j y (ρ • d j y a) := fun j a => by simp only [map_smul]; exact (cN j a).const_smul ρ
  have cp' : ∀ j a, Continuous fun y => p j y a := fun j a => (cc j).add (cρ j a)
  have gp : ∀ j y a, g j y (p j y a) = 1 := fun j y a => by show g j y (_ + _) = 1; rw [map_add, gc, gN, add_zero]
  let C : J → S → Set E := fun j y => cone (p j y) Set.univ
  let κ := ρ⁻¹ - 1
  have κ0 : 0 ≤ κ := sub_nonneg.2 ((one_le_inv₀ ρ0).2 ρ1)
  have nl : ∀ j y, ∀ x ∈ C j y, -x ∈ C j y → x = 0 := fun j y x hx hx' => by
    obtain ⟨w, w0, rfl⟩ := cone_all.1 hx
    obtain ⟨w', w0', e'⟩ := cone_all.1 hx'
    have q := congrArg (g j y) e'
    rw [map_neg, map_sum, map_sum] at q
    simp only [map_smul, gp, smul_eq_mul, mul_one] at q
    have : ∑ a, w a = 0 := le_antisymm (by linarith [sum_nonneg fun a (_ : a ∈ univ) => w0' a]) (sum_nonneg fun a _ => w0 a)
    rw [all_zero w0 this]; simp
  -- the grown cones are in the cones over the F_j
  have sub : ∀ j y (q : unitInterval), ∀ x ∈ C j y, growMap (c j y) (g j y) κ q x ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ := fun j y q x hx => by
    obtain ⟨w, w0, rfl⟩ := cone_all.1 hx
    have q0 := q.2.1; have q1 := q.2.2
    set l := (1 + (q : ℝ) * κ) * ρ with hl
    have l0 : 0 ≤ l := by positivity
    have l1 : l ≤ 1 := by
      have : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ ρ0.ne'
      have : (1 + 1 * κ) * ρ = 1 := by simp only [κ]; linarith
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 q1) κ0) ρ0.le]
    -- c is a mean of the vertices
    obtain ⟨m, m0, m1, em⟩ := (hull_iff _).1 (((K j y).hull 0).2 fun B _ => by simp)
    have pt : ∀ a, c j y + l • N j y (d j y a) ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ := fun a => by
      refine cone_all.2 ⟨fun b => (1 - l) * m b + l * if b = a then 1 else 0, fun b => add_nonneg (mul_nonneg (sub_nonneg.2 l1) (m0 b)) (mul_nonneg l0 (by split_ifs <;> norm_num)), ?_⟩
      rw [sum_chart]
      have h1 : ∑ b, ((1 - l) * m b + l * if b = a then (1 : ℝ) else 0) = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, m1]; simp
      have h2 : ∑ b, ((1 - l) * m b + l * if b = a then (1 : ℝ) else 0) • d j y b = l • d j y a := by
        simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]; rw [← em]; simp
      rw [h1, h2, one_smul, map_smul]
    rw [map_sum]
    have : ∀ a, growMap (c j y) (g j y) κ q (w a • p j y a) = w a • (c j y + l • N j y (d j y a)) := fun a => by
      rw [map_smul, show p j y a = c j y + N j y (ρ • d j y a) from rfl, growMap_point κ q (gc j y) (gN j y _), map_smul, smul_smul]
    simp only [this]
    choose w' w0' ew using fun a => cone_all.1 (pt a)
    refine cone_all.2 ⟨fun b => ∑ a, w a * w' a b, fun b => sum_nonneg fun a _ => mul_nonneg (w0 a) (w0' a b), ?_⟩
    simp only [sum_smul, mul_smul]; rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [ew a, smul_sum]
  -- Step 10.e
  obtain ⟨Υ, mot, w, w0, near⟩ := PL.M6.Motion.motions C (fun j y => cone_cone _) nl (fun j => cone_dist (cp' j) (cg j) (gp j)) (fun j z => growMap (c j z.1) (g j z.1) κ z.2)
    (fun j => by
      have q : Continuous fun z : S × unitInterval => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.add (q.mul continuous_const)).smul continuous_const).sub ((q.mul continuous_const).smul (((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp (((cg j).comp continuous_fst).prodMk ((cc j).comp continuous_fst))))))
    (fun j z => growMap_unit (gc j z.1) (by have := z.2.2.1; positivity)) (fun j y => by ext x; rw [growMap_apply]; simp)
    (fun y q i j ij => by
      refine Set.Subset.antisymm ?_ (by rintro _ rfl; exact ⟨⟨0, (cone_cone _).z, map_zero _⟩, 0, (cone_cone _).z, map_zero _⟩)
      rintro _ ⟨⟨x, hx, rfl⟩, x', hx', q'⟩
      exact dis y i j ij _ (sub i y q x hx) (q' ▸ sub j y q x' hx'))
  -- Step 10.f with the rule for the collars
  obtain ⟨s, hs, r0, sec⟩ := collar_secant (P := u) (𝒯 := Others e 𝒦) (T := T) (d := fun j y a => ρ • d j y a) hk (fun j y => (H y).body j) (fun j y => (H y).ni j) (fun j a => cp' j a) cc cg gp cϱ (fun j y => (H y).pos j)
    (C := C) (fun j y => by
      intro x hx
      obtain ⟨l, l0, -, e⟩ := (hull_iff _).1 hx
      exact cone_all.2 ⟨l, l0, e⟩) mot (L := fun j y => growMap (c j y) (g j y) κ 1) w0 (fun j y x hx hd => by have := near y j x hx hd; simpa using this)
    cu (H y0).old_div.down fun y τ hτ => cw_li (H y).old_div.down (H y).old_div.inj hτ
  have r1 : 0 < r0 + 1 := Nat.succ_pos _
  have NF := fun y => new_fan (H y) (fun j => (hs j).1) (fun j => (hs j).2 y) mono r1 oi
  set r := r0 + 1 with hr
  set K' := NewTable e o oi T 𝒦 r with hK'
  let v0 : S → NewNames W V r → E := fun y => newPos (u y) (fun j => c j y) (fun j => N j y) (fun j a => ρ • d j y a) s (fun j => ϱ j y) r
  let A : Type := {i : NewNames W V r // {i} ∈ K'}
  let : Fintype A := inferInstanceAs (Fintype {i : NewNames W V r // {i} ∈ K'})
  have cap : ∀ j a, {capNames W V r j a} ∈ K' := fun j a => (NF y0).1.ray _ (.inl ⟨j, rfl⟩) _ ⟨a, rfl⟩
  let e' : ∀ j, V j → A := fun j a => ⟨capNames W V r j a, cap j a⟩
  have neA : Nonempty A := by
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨B, hB⟩ := (K j y0).ne
    obtain ⟨a, -⟩ := card_pos.1 (by rw [(K j y0).three B hB]; norm_num : 0 < B.card)
    exact ⟨e' j a⟩
  let v : S → A → E := fun y i => v0 y i
  let K₁ : Set (Set A) := {t | Subtype.val '' t ∈ K'}
  have fan : ∀ y, PL.M6.Secant.IsFan (v y) K₁ := fun y => fan_sub (NF y).1
  have re : ∀ j, Subtype.val '' Set.range (e' j) = Set.range (capNames W V r j) := fun j => by rw [← Set.range_comp]; rfl
  have ray : ∀ i : A, {i} ∈ K₁ := fun i => by show Subtype.val '' {i} ∈ K'; rw [Set.image_singleton]; exact i.2
  have G := sec r (Nat.le_succ _) r1 A K₁ v fan ray fun t ht _ => by
    have rr := (NF y0).1.ray
    rcases id ht with ⟨j, q⟩ | ⟨σ, hσ, q⟩
    · exact .inl ⟨j, e' j, fun a b k => capNames_inj j (congrArg Subtype.val k), Subtype.val_injective.image_injective (by rw [re]; exact q), fun y a => rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hσ
      rcases i with _ | j
      · obtain ⟨τ, hτ, rfl⟩ := hi
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hτ.1
        rcases i with _ | j
        · -- a cone outside the collars
          obtain ⟨τ', h1, rfl⟩ := edge_pull (r := r) oldName_inj (fun a b => Iff.rfl) (𝒯 := Others e 𝒦) ⟨hi, hτ.2⟩
          let m : Lists W r → NewNames W V r := fun n => .inr (.inl (extL oldName_inj n))
          have mi : Function.Injective m := fun a b k => extL_inj _ (Sum.inl_injective (Sum.inr_injective k))
          obtain ⟨n, n1, n2, n3⟩ := names_sub rr mi ht (σ := (τ' : Set _)) (by rw [q, coe_image, coe_image, Set.image_image]) neA
          refine .inr (.inr ⟨τ', h1, n, n1, n2, fun y i hi => ?_⟩)
          show v0 y (n i).1 = _
          rw [n3 i hi]
          exact place_ext oldName_inj (fun w => rfl) i
        · -- a cone in the outer part of a collar
          obtain ⟨τ', h1, rfl⟩ := edge_pull (r := r) (outerNames_inj oi j) (mono j) (𝒯 := Stair (faces (T j))) ⟨hi, hτ.2⟩
          let m : Lists (Two (V j)) r → NewNames W V r := fun n => .inr (.inl (extL (outerNames_inj oi j) n))
          have mi : Function.Injective m := fun a b k => extL_inj _ (Sum.inl_injective (Sum.inr_injective k))
          obtain ⟨n, n1, n2, n3⟩ := names_sub rr mi ht (σ := (τ' : Set _)) (by rw [q, coe_image, coe_image, Set.image_image]) neA
          refine .inr (.inl ⟨j, τ'.image outerName, .inr ⟨τ', h1, rfl⟩, fun i => match i with | .inr (.inl k) => n k | _ => neA.some, ?_, ?_, fun y i hi => ?_⟩)
          · intro a ha b hb k
            obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
            obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
            exact congrArg _ (n1 (mem_coe.2 ha') (mem_coe.2 hb') k)
          · rw [n2, coe_image, Set.image_image]; rfl
          · obtain ⟨i, hi', rfl⟩ := mem_image.1 hi
            show v0 y (n i).1 = _
            rw [n3 i (mem_coe.2 hi')]
            have r0' : (r : ℝ) ≠ 0 := by exact_mod_cast r1.ne'
            have o1 : ∑ w, (i.at w : ℝ) / r = 1 := by rw [← sum_div, div_eq_one_iff_eq r0']; exact_mod_cast i.2
            show place _ (extL _ i) = c j y + N j y (place _ i)
            rw [place_ext _ (P := fun i => c j y + N j y (level (fun a => ρ • d j y a) 0 (s j) (ϱ j y) i)) (piecePos_outer (H y) j)]
            unfold place; rw [sum_chart, o1, one_smul]
      · -- a cone in the thin collar
        obtain ⟨τ, hτ, rfl⟩ := hi
        obtain ⟨n, n1, n2, n3⟩ := names_sub rr (thinNames_inj oi j) ht (σ := (τ : Set _)) (by rw [q, coe_image]) neA
        have low : ∀ (i : V j ⊕ Lists (Two (V j)) r ⊕ Finset (V j)), i ∈ τ.image thinName → ∃ k ∈ τ, thinName k = i := fun i hi => mem_image.1 hi
        let b : V j ⊕ Lists (Two (V j)) r ⊕ Finset (V j) → V j ⊕ Low (V j) r ⊕ Finset (V j) := Function.extend thinName id fun _ => .inr (.inr ∅)
        have hb : ∀ k, b (thinName k) = k := fun k => thinName_inj.extend_apply _ _ k
        refine .inr (.inl ⟨j, τ.image thinName, .inl ⟨τ, hτ, rfl⟩, fun i => n (b i), ?_, ?_, fun y i hi => ?_⟩)
        · intro a ha b' hb' k
          obtain ⟨a, h1, rfl⟩ := low a (mem_coe.1 ha)
          obtain ⟨b', h2, rfl⟩ := low b' (mem_coe.1 hb')
          simp only [hb] at k; rw [n1 (mem_coe.2 h1) (mem_coe.2 h2) k]
        · rw [n2, coe_image, Set.image_image]; simp only [hb]
        · obtain ⟨i, hi', rfl⟩ := low i hi
          show v y (n (b (thinName i))) = _
          rw [hb]; show v0 y (n i).1 = _
          rw [n3 i (mem_coe.2 hi')]
          refine (newPos_thin (H y) r1 j i).trans ?_
          rcases i with a | a | a <;> rfl
  -- the positions are continuous
  have cv0 : ∀ i, Continuous fun y => v0 y i := by
    have whole : ∀ j i, Continuous fun y => c j y + N j y (wholePos (fun a => ρ • d j y a) 0 (s j) (ϱ j y) r i) := fun j i => by
      simp only [wholePos_map]; exact (cc j).add (wholePos_continuous (cρ j) (cϱ j) (s j) r i)
    rintro (⟨j, a⟩ | n | ⟨j, B⟩)
    · exact cp' j a
    · refine continuous_finsetSum _ fun w _ => Continuous.const_smul ?_ _
      rcases w with w | ⟨j, a⟩
      · exact cu w
      · show Continuous fun y => c j y + N j y ((1 + s j) • ρ • d j y a)
        simp only [map_smul]; exact (cc j).add (((cN j a).const_smul ρ).const_smul _)
    · exact whole j (.inr (.inr B))
  refine ⟨A, inferInstance, fun y i => Υ y (v y i), K₁, e', fun i => mot.ct.comp (continuous_id.prodMk (cv0 i)), fun y => ?_⟩
  obtain ⟨-, -, -, F', -⟩ := G y
  refine ⟨F', fun j a => ?_, fun j => ?_, fun t ht sp hn => ?_⟩
  · show Υ y (p j y a) = _
    have m : p j y a ∈ C j y := gen_cone trivial
    have nz : p j y a ≠ 0 := fun q => by have := gp j y a; rw [q, map_zero] at this; exact zero_ne_one this
    rw [near y j _ nz (by rw [Metric.infDist_zero_of_mem m, zero_pow two_ne_zero]; positivity)]
    show growMap _ _ κ ((1 : unitInterval) : ℝ) (c j y + N j y (ρ • d j y a)) = _
    rw [growMap_point κ _ (gc j y) (gN j y _), map_smul, smul_smul]
    simp [κ, ρ0.ne']
  · show Subtype.val '' _ ∈ K'; rw [re]; exact .inl ⟨j, rfl⟩
  · -- the images of independent generators that span the space are independent
    have li : LinearIndependent ℝ fun i : t => v y i := by
      rcases id ht with ⟨j, q⟩ | ⟨σ, hσ, q⟩
      · exact absurd (Subtype.val_injective.image_injective (q.trans (re j).symm)) (hn j)
      · have im : ∀ i : t, i.1.1 ∈ σ := fun i => by
          have : i.1.1 ∈ Subtype.val '' t := ⟨i.1, i.2, rfl⟩
          rw [q] at this; exact this
        exact ((NF y).2 σ hσ).comp (fun i : t => (⟨i.1.1, im i⟩ : σ)) fun a b k => Subtype.ext (Subtype.ext (congrArg (fun i : σ => i.1) k))
    have rg : Set.range (fun i : t => Υ y (v y i)) = (fun i => Υ y (v y i)) '' t := by ext x; simp
    have h1 := li.fintype_card_le_finrank
    have h2 := finrank_range_le_card (R := ℝ) fun i : t => Υ y (v y i)
    rw [Set.finrank, rg, sp, finrank_top] at h2
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [rg, sp]) (le_antisymm h1 h2)

end growth

/-! ### The definition of a straight family -/

section straight

open PL.M6.Straight (Straight)

/-- A complete fan of the Euclidean space of dimension 4 is a complete fan of the space of the lists of 4 numbers. A step. -/
theorem fan_lists {A : Type} [Fintype A] {v : A → EuclideanSpace ℝ (Fin 4)} {K : Set (Set A)} (H : PL.M6.Secant.IsFan v K) : PL.M6.Straight.IsFan (fun i => WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ) (v i)) K := by
  let l := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  have li : Function.Injective l := l.injective
  have cm : ∀ s, PL.M6.Straight.cone (fun i => l (v i)) s = l '' cone v s := fun s => by
    ext x; constructor
    · rintro ⟨w, w0, w1, rfl⟩
      exact ⟨_, ⟨w, w0, w1, rfl⟩, by rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _⟩
    · rintro ⟨_, ⟨w, w0, w1, rfl⟩, rfl⟩
      exact ⟨w, w0, w1, by rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _⟩
  refine ⟨fun s hs x hx hx' => ?_, H.ray, fun i hi q => H.ne i hi (li (q.trans (map_zero l).symm)), fun s hs F => ?_, fun s hs s' hs' => ?_, fun x => ?_, fun s hs => ?_⟩
  · rw [cm] at hx hx'
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨x', hx', q⟩ := hx'
    rw [← map_neg] at q
    rw [H.pt s hs x hx (li q ▸ hx'), map_zero]
  · constructor
    · rintro ⟨φ, h1, rfl⟩
      obtain ⟨s', hs', sub, q⟩ := (H.faces s hs {x ∈ cone v s | (φ ∘ₗ l.toLinearMap) x = 0}).1 ⟨φ ∘ₗ l.toLinearMap, fun x hx => h1 _ (by rw [cm]; exact ⟨x, hx, rfl⟩), rfl⟩
      refine ⟨s', hs', sub, ?_⟩
      rw [cm s', ← q, cm]
      ext x; constructor
      · rintro ⟨⟨x, hx, rfl⟩, z⟩; exact ⟨x, ⟨hx, z⟩, rfl⟩
      · rintro ⟨x, ⟨hx, z⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, z⟩
    · rintro ⟨s', hs', sub, rfl⟩
      obtain ⟨φ, h1, h2⟩ := (H.faces s hs _).2 ⟨s', hs', sub, rfl⟩
      refine ⟨φ ∘ₗ l.symm.toLinearMap, fun x hx => ?_, ?_⟩
      · rw [cm] at hx; obtain ⟨x, hx, rfl⟩ := hx
        show 0 ≤ φ (l.symm (l x)); rw [l.symm_apply_apply]; exact h1 x hx
      · rw [cm, cm, h2]
        ext x; constructor
        · rintro ⟨x, ⟨hx, z⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by show φ (l.symm (l x)) = 0; rw [l.symm_apply_apply]; exact z⟩
        · rintro ⟨⟨x, hx, rfl⟩, z⟩
          have z : φ (l.symm (l x)) = 0 := z
          rw [l.symm_apply_apply] at z; exact ⟨x, ⟨hx, z⟩, rfl⟩
  · obtain ⟨a, b⟩ := H.inter s hs s' hs'
    exact ⟨a, by rw [cm, cm, cm, ← Set.image_inter li, b]⟩
  · obtain ⟨s, hs, hx⟩ := H.cover (l.symm x)
    exact ⟨s, hs, by rw [cm]; exact ⟨_, hx, l.apply_symm_apply x⟩⟩
  · obtain ⟨t, ht, sub, sp⟩ := H.top s hs
    refine ⟨t, ht, sub, ?_⟩
    have : (fun i => l (v i)) '' t = l.toLinearMap '' (v '' t) := by rw [Set.image_image]; rfl
    show Submodule.span ℝ ((fun i => l (v i)) '' t) = ⊤
    rw [this, Submodule.span_image, sp, Submodule.map_top]; exact LinearEquiv.range l

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)]
  {T : ∀ j, Set (Finset (V j))} {c : J → S → EuclideanSpace ℝ (Fin 4)} {g : J → S → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {d : ∀ j, S → V j → F j} {N : ∀ j, S → F j →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {h : ∀ j, S → Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ : J → S → ℝ} {W : Type} [Fintype W] {e o : ∀ j, V j → W} {𝒦 : Set (Set W)} {u : S → W → EuclideanSpace ℝ (Fin 4)}

/-- **Section 10, end of part (4) of the proof of (∗): "The result is a straight family for F."**
Hand proof: `growth` with k = 3 and `fan_lists`. Fidelity: `Straight` is the definition of a straight family that the step from a straight family to an extension uses; its vertices are the vertices c_j(y) + N_j(y)(d_j a) of the F_j. The hypotheses are those of `growth`. -/
theorem growth_straight [Nonempty J] {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (dis : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (fun a => c i y + N i y (d i y a)) Set.univ → x ∈ cone (fun a => c j y + N j y (d j y a)) Set.univ → x = 0)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    Straight fun y j a => (c j y + N j y (d j y a)).ofLp := by
  obtain ⟨A, fA, v, K', e', cv, G⟩ := growth (k := 3) (by simp) ρ0 ρ1 cc cg cp cϱ cu K dis H
  refine ⟨A, fA, fun y i => WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ) (v y i), K', e', fun i a => ?_, fun y => ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (cv i)
  · obtain ⟨g1, g2, g3, g4⟩ := G y
    refine ⟨fan_lists g1, fun j a => congrArg WithLp.ofLp (g2 j a), g3, fun s hs sp ne => ?_⟩
    let l := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
    have : (fun i => l (v y i)) '' s = l.toLinearMap '' (v y '' s) := by rw [Set.image_image]; rfl
    have sp : Submodule.span ℝ ((fun i => l (v y i)) '' s) = ⊤ := sp
    rw [this, Submodule.span_image, ← LinearEquiv.range l, ← Submodule.map_top] at sp
    exact (g4 s hs (Submodule.map_injective_of_injective l.injective sp) ne).map' l.toLinearMap (LinearEquiv.ker l)

end straight

end MarkedFacets.Remarks.Collar
