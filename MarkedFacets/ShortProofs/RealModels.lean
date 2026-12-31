/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Approximation
public import Library.FacetsJointCompact.ExtensionReal
public import Library.FacetsJointCompact.ClosedSet
public import Library.TwoPolygonsJointAll.Models
public import Library.MarkedFacetSteps.BasicSquare
public import Library.MarkedFacetsExact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. (a) If the pull-back of a regular family of systems to a model θ : S' → S is realized, the family is realized. (b) Let S be closed, and let
X_y be a continuous semialgebraic family of 4-polytopes over S with one lattice and with pairwise disjoint facets that form a regular family of
systems. Then this family of systems is realized. If S is compact, "semialgebraic" can be dropped.

(a) Compose the two projections: the model of S' on which the polytopes are regular, and θ. The result is a model of S with the same polytopes.

(b) Small motions. By the relative stellar subdivisions of Step 7.a each facet that is not marked is a tetrahedron or a pyramid over a marked polygon.
If the unmarked vertices move a little and the marked ones stay, the vertices of each such facet still span a hyperplane, and all other vertices stay
strictly on one side. So the lattice does not change. The bound for the motion is a small function on a closed S, and one number on a compact S.

(b) S compact. Approximate the unmarked coordinates by polynomials with rational coefficients (Stone and Weierstrass) within the bound. This gives a
family that is regular in y, with the marked facets of the given family. The slice as in Theorem A(ii) and the theorem on one lattice finish the
proof.

(b) S closed in R^n. Any finite tuple of continuous semialgebraic functions on S extends to R^n, and it is approximated within any small function by
Nash functions. By Artin and Mazur and the finiteness theorem the Nash functions are polynomials on a set that projects homeomorphically onto R^n and
that is given by equations and by clauses max_j p_j > 0. The formats are fixed and the conditions are first-order, so real algebraic coefficients are
enough, and these are adjoined as coordinates. A clause is replaced by one more coordinate t > 0 with 1 - t p_j > 0 for all j and Σ_j p_j/(1 - t p_j)
- 1/t = 0. If some p_j is positive, the left side increases strictly from minus infinity to plus infinity between 0 and the first positive pole, so
there is exactly one such t, and it is continuous. If no p_j is positive, the left side is negative for all t > 0, and there is none. So the
approximating functions are regular on one model of S. On this model approximate the unmarked coordinates, take the slice and use the theorem on one
lattice; then (a) goes back to S.

The last paragraph is the argument of the paper. The proof here takes the approximation on one model from the library, where it is proved without Nash
functions and without the theorem of Artin and Mazur.

=== STATEMENTS
* Mo.realModel : part (a), `RealModel`: for each number of systems, if the pull-back of a regular family to a model is realized on a model of the
  model, the family is realized. No difference.
* Mo.extRealK : part (b) for a compact non-empty basic set S and a continuous family of 4-polytopes with one lattice and at least two marked facets.
  No hypothesis is added. The number of marked facets is at least two in Lean.
* Mo.extRealC : part (b) for a closed non-empty basic set S and a continuous semialgebraic family with at least two marked facets. No hypothesis.
  Difference in the proof: the approximation on one model comes here from the library, where it is proved without Nash functions; all other parts are
  those of the text.
* lift_iff, lift_cont : the number t of a clause max_j p_j > 0 exists exactly if the clause holds, it is unique, and it is continuous. This is a step of
  the printed proof; the theorems above do not use it.
-/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacetsShort.RealModels.Mo

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp

/-! ## 1. (a) -/
/-- **Step 7.c (a)**; the hand proof and the fidelity statement are at the head of the file -/
theorem realModel : RealModel := by
  intro s s' _ _ E H E' H' θ hθ J _ V _ L g ⟨U, _, Q, e, s2, _, E2, H2, θ2, h2, k1, k2, k3, k4, k5, k6, k7, k8⟩
  refine ⟨U, inferInstance, fun y => Q (θ.symm y), e, s2, inferInstance, E2, H2, θ2.trans θ, PT4.Jm.isM_trans hθ h2, fun u k => by simpa using k1 u k, fun y => k2 _, fun y y' => k3 _ _, k4, k5, fun y => k6 _, fun y => k7 _, fun y0 => ?_⟩
  obtain ⟨Θ, ⟨Θ', b, t0⟩, t1, t2⟩ := k8 (θ.symm y0)
  refine ⟨Θ.trans θ, ⟨Θ', b, by rw [t0]; rfl⟩, fun w y => ?_, fun w => t2 w⟩
  rw [← t1]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]

/-! ## 2. (b) for a compact base -/
/-- **Step 7.c (b), S compact**; the hand proof and the fidelity statement are at the head of the file -/
theorem extRealK : ExtRealK := by
  intro s _ E H ne cS J _ J2 V _ L g l gr K X
  have : Nonempty (Basic E H) := ne.to_subtype
  have : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 cS
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := ext_move (cont_cls (Basic E H)) X
  obtain ⟨y0, -, m0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (Continuous.continuousOn (s := Set.univ) h2)
  choose p hp using fun i => poly_near cS (h1 i) (h3 y0)
  obtain ⟨l', X'⟩ := h4 _ id _ (expl_cls E H) (fun j v a => .reg (gr j v a)) (fun i y => ev y.1 (p i)) (fun i => .reg (Reg.poly _)) fun i y => (hp i y).le.trans (m0 (Set.mem_univ y))
  exact extReal s E H ne J J2 V L g l' K X'

/-! ## 3. The lift of a clause max_j p_j > 0 -/
section lift

variable {ι : Type} [Fintype ι]

/-- the function Σ p_j / (1 - t p_j) - 1 / t -/
noncomputable def Lf (p : ι → ℝ) (t : ℝ) : ℝ := ∑ j, p j / (1 - t * p j) - t⁻¹

/-- where it is used: t > 0 and all 1 - t p_j > 0 -/
def Dm' (p : ι → ℝ) (t : ℝ) : Prop := 0 < t ∧ ∀ j, 0 < 1 - t * p j

theorem dm_down {p : ι → ℝ} {t t' : ℝ} (h : Dm' p t') (t0 : 0 < t) (l : t ≤ t') : Dm' p t := ⟨t0, fun j => by
  rcases le_total 0 (p j) with q | q
  · have := h.2 j; nlinarith
  · nlinarith⟩

/-- the difference increases strictly -/
theorem lf_mono {p : ι → ℝ} {t t' : ℝ} (h : Dm' p t') (t0 : 0 < t) (l : t < t') : Lf p t < Lf p t' := by
  have h0 := dm_down h t0 l.le
  have a : ∑ j, p j / (1 - t * p j) ≤ ∑ j, p j / (1 - t' * p j) := Finset.sum_le_sum fun j _ => by
    rw [div_le_div_iff₀ (h0.2 j) (h.2 j)]; nlinarith [mul_self_nonneg (p j)]
  have b : t'⁻¹ < t⁻¹ := (inv_lt_inv₀ h.1 t0).2 l
  unfold Lf; linarith

theorem lf_uniq {p : ι → ℝ} {t t' : ℝ} (h : Dm' p t) (h' : Dm' p t') (e : Lf p t = 0) (e' : Lf p t' = 0) : t = t' := by
  rcases lt_trichotomy t t' with q | q | q
  · have := lf_mono h' h.1 q; linarith
  · exact q
  · have := lf_mono h h'.1 q; linarith

/-- it stays negative if no p_j is positive -/
theorem lf_none {p : ι → ℝ} {t : ℝ} (h : Dm' p t) (e : Lf p t = 0) : ∃ j, 0 < p j := by
  by_contra q
  push Not at q
  have a : ∑ j, p j / (1 - t * p j) ≤ 0 := Finset.sum_nonpos fun j _ => div_nonpos_of_nonpos_of_nonneg (q j) (h.2 j).le
  have b := inv_pos.2 h.1
  unfold Lf at e; linarith

/-- it is negative for small t and positive before the first positive pole -/
theorem lf_ex {p : ι → ℝ} (h : ∃ j, 0 < p j) : ∃ t, Dm' p t ∧ Lf p t = 0 := by
  classical
  obtain ⟨j0, -, hm⟩ := Finset.exists_max_image Finset.univ p ⟨h.choose, Finset.mem_univ _⟩
  have m0 : 0 < p j0 := lt_of_lt_of_le h.choose_spec (hm _ (Finset.mem_univ _))
  set m := p j0 with hm'
  set P := 1 + ∑ j, |p j| with hP
  have s0 : 0 ≤ ∑ j, |p j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have le1 : ∀ j, |p j| ≤ P := fun j => by have := Finset.single_le_sum (fun j _ => abs_nonneg (p j)) (Finset.mem_univ j); linarith
  -- a small t
  have t1 : 0 < (4 * P)⁻¹ := inv_pos.2 (by linarith)
  have q1 : ∀ j, 3 / 4 ≤ 1 - (4 * P)⁻¹ * p j := fun j => by
    have a : (4 * P)⁻¹ * p j ≤ (4 * P)⁻¹ * P := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le1 j)) t1.le
    have b : (4 * P)⁻¹ * P = 1 / 4 := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith : P ≠ 0)]; norm_num
    linarith
  have d1 : Dm' p (4 * P)⁻¹ := ⟨t1, fun j => by linarith [q1 j]⟩
  have n1 : Lf p (4 * P)⁻¹ < 0 := by
    have : ∑ j, p j / (1 - (4 * P)⁻¹ * p j) ≤ ∑ j, 2 * |p j| := Finset.sum_le_sum fun j _ => by
      rw [div_le_iff₀ (d1.2 j)]
      have a := q1 j
      have b := le_abs_self (p j)
      nlinarith [abs_nonneg (p j)]
    rw [← Finset.mul_sum] at this
    unfold Lf; rw [inv_inv]; linarith
  -- a t near the pole
  set η := m / (2 * (P + 2 * m)) with hη
  have w0 : 0 < P + 2 * m := by linarith
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 4 := by rw [hη, div_le_iff₀ (by positivity)]; linarith
  have t2 : 0 < (1 - η) / m := div_pos (by linarith) m0
  have e2 : (1 - η) / m * m = 1 - η := div_mul_cancel₀ _ m0.ne'
  have d2 : Dm' p ((1 - η) / m) := ⟨t2, fun j => by
    have := mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) t2.le
    rw [e2] at this; linarith⟩
  have n2 : 0 < Lf p ((1 - η) / m) := by
    have a : ∑ j, ((if j = j0 then m / η else 0) - |p j|) ≤ ∑ j, p j / (1 - (1 - η) / m * p j) := Finset.sum_le_sum fun j _ => by
      by_cases q : j = j0
      · rw [q, ite_eq_left rfl, ← hm', e2, sub_sub_cancel]; have := abs_nonneg m; linarith
      · rw [ite_eq_right q, zero_sub, le_div_iff₀ (d2.2 j)]
        have c := neg_abs_le (p j)
        rcases le_total 0 (p j) with k | k
        · have := mul_nonneg (abs_nonneg (p j)) (d2.2 j).le; linarith
        · rw [abs_of_nonpos k]; nlinarith [mul_nonneg_of_nonpos_of_nonpos k k]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j0, ite_eq_left (Finset.mem_univ _)] at a
    have b : m / η = 2 * (P + 2 * m) := by rw [hη]; field_simp
    have c : ((1 - η) / m)⁻¹ ≤ 2 * m := by
      rw [inv_div, div_le_iff₀ (by linarith)]; nlinarith
    unfold Lf; linarith
  have t12 : (4 * P)⁻¹ ≤ (1 - η) / m := by
    by_contra q
    have := lf_mono d1 t2 (not_le.1 q); linarith
  have co : ContinuousOn (Lf p) (Set.Icc (4 * P)⁻¹ ((1 - η) / m)) := by
    have dm : ∀ t ∈ Set.Icc (4 * P)⁻¹ ((1 - η) / m), Dm' p t := fun t ht => dm_down d2 (t1.trans_le ht.1) ht.2
    unfold Lf
    refine (continuousOn_finsetSum _ fun j _ => continuousOn_const.div (by fun_prop) fun t ht => ((dm t ht).2 j).ne').sub (continuousOn_id.inv₀ fun t ht => (dm t ht).1.ne')
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc t12 co ⟨n1.le, n2.le⟩
  exact ⟨t, dm_down d2 (t1.trans_le ht.1) ht.2, e⟩

/-- **THE LIFT**: a clause max_j p_j > 0 has exactly one t > 0 with all 1 - t p_j > 0 and Σ p_j / (1 - t p_j) - 1 / t = 0; without a positive p_j there is none -/
theorem lift_iff (p : ι → ℝ) : (∃ j, 0 < p j) ↔ ∃! t, Dm' p t ∧ Lf p t = 0 :=
  ⟨fun h => by obtain ⟨t, a, b⟩ := lf_ex h; exact ⟨t, ⟨a, b⟩, fun t' ⟨a', b'⟩ => lf_uniq a' a b' b⟩, fun ⟨t, ⟨a, b⟩, _⟩ => lf_none a b⟩

/-- the lift is continuous -/
theorem lift_cont {X : Type} [TopologicalSpace X] {p : X → ι → ℝ} (cp : ∀ j, Continuous fun x => p x j) {t : X → ℝ} (ht : ∀ x, Dm' (p x) (t x) ∧ Lf (p x) (t x) = 0) : Continuous t := by
  have cL : ∀ x0 r, Dm' (p x0) r → ContinuousAt (fun x => Lf (p x) r) x0 := fun x0 r hr => by
    unfold Lf
    exact (tendsto_finsetSum _ fun j _ => ((cp j).continuousAt.div (continuousAt_const.sub (continuousAt_const.mul (cp j).continuousAt)) (hr.2 j).ne')).sub continuousAt_const
  have dn : ∀ x0 r, Dm' (p x0) r → ∀ᶠ x in 𝓝 x0, Dm' (p x) r := fun x0 r hr => by
    have : ∀ j, ∀ᶠ x in 𝓝 x0, 0 < 1 - r * p x j := fun j => (continuousAt_const.sub (continuousAt_const.mul (cp j).continuousAt)).eventually_const_lt (hr.2 j)
    filter_upwards [eventually_all.2 this] with x hx using ⟨hr.1, hx⟩
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  obtain ⟨d0, e0⟩ := ht x0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases a0 : 0 < a
    · have da := dm_down d0 a0 ha.le
      have na : Lf (p x0) a < 0 := by have := lf_mono d0 a0 ha; linarith
      filter_upwards [(cL x0 a da).eventually_lt_const na, dn x0 a da] with x h1 h2
      by_contra q
      obtain ⟨dx, ex⟩ := ht x
      rcases (not_lt.1 q).lt_or_eq with k | k
      · have := lf_mono h2 dx.1 k; linarith
      · rw [k] at ex; linarith
    · exact Eventually.of_forall fun x => lt_of_le_of_lt (not_lt.1 a0) (ht x).1.1
  · -- a point r in (t x0, b) in the domain
    have op : ∀ᶠ r in 𝓝 (t x0), ∀ j, 0 < 1 - r * p x0 j := eventually_all.2 fun j => (Continuous.continuousAt (by fun_prop : Continuous fun r : ℝ => 1 - r * p x0 j)).eventually_const_lt (d0.2 j)
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 op
    obtain ⟨r, r1, r2⟩ := exists_between (lt_min hb (lt_add_of_pos_right (t x0) ε0))
    have dr : Dm' (p x0) r := ⟨d0.1.trans r1, hε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; have := r2.trans_le (min_le_right _ _); linarith)⟩
    have nr : 0 < Lf (p x0) r := by have := lf_mono dr d0.1 r1; linarith
    filter_upwards [(cL x0 r dr).eventually_const_lt nr, dn x0 r dr] with x h1 h2
    by_contra q
    obtain ⟨dx, ex⟩ := ht x
    have := lf_mono dx h2.1 ((r2.trans_le (min_le_left _ _)).trans_le (not_lt.1 q))
    linarith

/-- the equation without denominators -/
theorem lf_poly {p : ι → ℝ} {t : ℝ} (h : Dm' p t) : (open Classical in t * ∑ j, p j * ∏ i ∈ Finset.univ.erase j, (1 - t * p i) - ∏ i, (1 - t * p i) = 0) ↔ Lf p t = 0 := by
  classical
  have P0 : 0 < ∏ i, (1 - t * p i) := Finset.prod_pos fun i _ => h.2 i
  have e : t * ∑ j, p j * ∏ i ∈ Finset.univ.erase j, (1 - t * p i) - ∏ i, (1 - t * p i) = t * (∏ i, (1 - t * p i)) * Lf p t := by
    unfold Lf
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 - t * p i) (Finset.mem_univ j)]
      have := (h.2 j).ne'
      field_simp
    · rw [mul_right_comm, mul_inv_cancel₀ h.1.ne', one_mul]
  constructor
  · intro k
    have k : t * (∏ i, (1 - t * p i)) * Lf p t = 0 := by rw [← e]; convert k
    exact (mul_eq_zero.1 k).resolve_left (mul_pos h.1 P0).ne'
  · intro k
    have : t * ∑ j, p j * ∏ i ∈ Finset.univ.erase j, (1 - t * p i) - ∏ i, (1 - t * p i) = 0 := by rw [e, k, mul_zero]
    convert this

end lift

/-! ## 4. The model -/
/-- finitely many further coordinates: the graph of a continuous g, cut out by equations and strict inequalities, is a model -/
theorem ext_many {s r : Type} (E H : Finset (MvPolynomial s ℚ)) {g : Basic E H → r → ℝ} (cg : Continuous g) (A B : Set (MvPolynomial (s ⊕ r) ℚ)) (fA : A.Finite) (fB : B.Finite)
    (h : ∀ (y : Basic E H) (z : r → ℝ), ((∀ f ∈ A, ev (Sum.elim y.1 z) f = 0) ∧ ∀ f ∈ B, 0 < ev (Sum.elim y.1 z) f) ↔ z = g y) :
    ∃ (E' H' : Finset (MvPolynomial (s ⊕ r) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ ∀ y, y.1 = Sum.elim (θ y).1 (g (θ y)) := by
  classical
  have rn : ∀ (w : s ⊕ r → ℝ) f, ev w (MvPolynomial.rename Sum.inl f) = ev (fun i => w (.inl i)) f := fun w f => by simp only [ev]; exact MvPolynomial.aeval_rename _ _ _
  have mem : ∀ w, w ∈ Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset) ↔ (fun i => w (.inl i)) ∈ Basic E H ∧ (∀ f ∈ A, ev w f = 0) ∧ ∀ f ∈ B, 0 < ev w f := by
    intro w
    simp only [Basic, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and, Finset.forall_mem_image, rn, Set.Finite.mem_toFinset]
    tauto
  have eta : ∀ w : s ⊕ r → ℝ, Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)) = w := fun w => by funext o; cases o <;> rfl
  have val : ∀ w : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset), (fun i => w.1 (.inr i)) = g ⟨_, ((mem w.1).1 w.2).1⟩ := fun w => by
    refine (h ⟨_, ((mem w.1).1 w.2).1⟩ _).1 ?_
    rw [eta]; exact ((mem w.1).1 w.2).2
  have back : ∀ w : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset), Sum.elim (fun i => w.1 (.inl i)) (g ⟨_, ((mem w.1).1 w.2).1⟩) = w.1 := fun w => by rw [← val w, eta]
  let θ : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset) ≃ₜ Basic E H :=
    { toFun := fun w => ⟨_, ((mem w.1).1 w.2).1⟩
      invFun := fun y => ⟨Sum.elim y.1 (g y), (mem _).2 ⟨y.2, (h y _).2 rfl⟩⟩
      left_inv := fun w => Subtype.ext (back w)
      right_inv := fun y => Subtype.ext rfl
      continuous_toFun := continuous_induced_rng.2 (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun o => by
        cases o with
        | inr i => exact (continuous_apply i).comp cg
        | inl i => exact (continuous_apply i).comp continuous_subtype_val) _ }
  exact ⟨_, _, θ, fun i => Reg.coord (Sum.inl i), fun w => (back w).symm⟩

/-- the last part of the proof for a closed base: a family with regular unmarked coordinates on one model, close to the given one, is realized there by the theorem on one lattice, and (a) brings it down to S -/
theorem ext_down (A : ApxN) : ExtRealC := by
  intro s _ E H ne cl J _ J2 V _ L g l gr K X
  have : Nonempty (Basic E H) := ne.to_subtype
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := ext_move (cd_cls _) X
  obtain ⟨s', _, E', H', θ, hθ, p, p1, p2⟩ := A s E H cl I h δ h1 h2 h3
  obtain ⟨l', X'⟩ := h4 _ θ _ (expl_cls E' H') (fun j v a => .reg (PT4.Jm.pullM hθ (gr j v a))) p (fun i => .reg (p1 i)) p2
  exact realModel s s' E H E' H' θ hθ J V L g (extReal s' E' H' ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩ J J2 V L _ l' (fun y => K _) X')

/-- **Step 7.c (b), S closed, without a hypothesis**: the same proof, with the approximation on one model from the library, where it is proved without Nash functions -/
theorem extRealC : ExtRealC := ext_down PT4.Cx.apxN

end MarkedFacetsShort.RealModels.Mo
