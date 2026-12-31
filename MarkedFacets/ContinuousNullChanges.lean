/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortProofs.NullHomotopicSlabs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, start: Step 9.f for continuous maps

PRINTED (10, first page): "Over a compact set, small functions can be replaced by small constants. So the slabs of Section 9 exist for continuous bodies too, with 'continuous' for 'explicit' in Steps 9.a to 9.f. In Step 9.f no model is needed then: the w_i may be taken continuous on S."
Step 9.f is: "Let A : S → GL₃(ℝ) be explicit and homotopic to one constant. Then there is a model θ : S' → S such that (A∘θ)B ∼ B on S'."

HAND PROOF. Let H be a homotopy in GL₃(ℝ) from a constant K to A. On the compact set [0,1] × [0,1] × S the function (s, t, y) ↦ H(s,y)⁻¹H(t,y) is continuous and is 1 for s = t. So there is n such that H(k/n, y)⁻¹ H((k+1)/n, y) is, for all k < n and all y, in the open set of the matrices with positive leading minors. The maps w_k = H(k/n, ·) are continuous on S itself. Each quotient is a product of elementary matrices with continuous entries and a positive diagonal, and the rules for slabs (Steps 9.b to 9.e, for continuous functions) give a slab for it. The constant K is a rational matrix times a matrix near 1, so it also has a slab. The slabs are transported and joined.

LEAN. The class of functions is the set of all continuous functions on S. `continuous_small_steps` gives n and the continuous maps w_k on S. `null_homotopic_changes_continuous` says (y ↦ A(y)B) ∼ B over S, in the relation `Rel` of the library with continuous vertices, where B is the cube. There is no θ and no S'. S is any non-empty compact space, so the printed semialgebraic sets are included. The sentence on Steps 9.b to 9.e is the library theorem `rules_for_slabs`, used here for the class of the continuous functions.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `continuous_small_steps` SAME, for the last printed sentence. `null_homotopic_changes_continuous` STRONGER than Step 9.f for continuous maps: every non-empty compact space. The first printed sentence speaks of all Steps 9.a to 9.f; the continuous forms of the Steps 9.a to 9.d are not statements of this file.
-/

open Module Matrix unitInterval Filter Topology

namespace MarkedFacets.Remarks

open PaperM MarkedFacetsShort.NullHomotopicSlabs PT4.Jc PT4.Jl
open PT4.Jf (M3 NullG)

/-- The matrices with positive leading minors form an open set. -/
theorem lmin_open : IsOpen {N : M3 | LMin N} := by
  have c : ∀ i j, Continuous fun N : M3 => N i j := fun i j => (continuous_apply j).comp (continuous_apply i)
  exact (isOpen_lt continuous_const (c 0 0)).inter ((isOpen_lt continuous_const (((c 0 0).mul (c 1 1)).sub ((c 0 1).mul (c 1 0)))).inter (isOpen_lt continuous_const continuous_id.matrix_det))

theorem lmin_one : LMin (1 : M3) := by constructor <;> simp

/-- **Start of Section 10**, "the `w_i` may be taken continuous on `S`": over a compact space a homotopy in `GL₃(ℝ)` is cut into finitely many small steps, by continuous maps on the space itself. -/
theorem continuous_small_steps {S : Type} [TopologicalSpace S] [CompactSpace S] {H : I × S → M3} (hH : Continuous H) (h0 : ∀ x, (H x).det ≠ 0) {U : Set M3} (hU : IsOpen U) (h1 : (1 : M3) ∈ U) :
    ∃ (n : ℕ) (w : ℕ → S → M3), 0 < n ∧ (∀ k, Continuous (w k)) ∧ (∀ k y, (w k y).det ≠ 0) ∧ (∀ y, w 0 y = H (0, y)) ∧ (∀ y, w n y = H (1, y)) ∧ ∀ k y, (w k y)⁻¹ * w (k + 1) y ∈ U := by
  have ci : Continuous fun x => (H x)⁻¹ := by
    have : (fun x => (H x)⁻¹) = fun x => ((H x).det)⁻¹ • (H x).adjugate := funext fun x => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]; exact (hH.matrix_det.inv₀ h0).smul hH.matrix_adjugate
  let W : Set (I × I) := {p | ∀ y, (H (p.1, y))⁻¹ * H (p.2, y) ∈ U}
  have oW : IsOpen W := by
    have o : IsOpen {q : (I × I) × S | (H (q.1.1, q.2))⁻¹ * H (q.1.2, q.2) ∈ U} :=
      hU.preimage ((ci.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).matrix_mul (hH.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have e : W = (Prod.fst '' {q : (I × I) × S | (H (q.1.1, q.2))⁻¹ * H (q.1.2, q.2) ∈ U}ᶜ)ᶜ := by
      ext p; simp [W]
    rw [e, isOpen_compl_iff]
    exact isClosedMap_fst_of_compactSpace _ o.isClosed_compl
  have dW : Set.range (fun t : I => (t, t)) ⊆ W := by
    rintro _ ⟨t, rfl⟩ y
    show (H (t, y))⁻¹ * H (t, y) ∈ U
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h0 _))]; exact h1
  obtain ⟨δ, δ0, hδ⟩ := (isCompact_range (continuous_id.prodMk continuous_id : Continuous fun t : I => (t, t))).exists_thickening_subset_open oW dW
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
  let τ : ℕ → I := fun k => Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (n + 1 : ℕ))
  have near : ∀ k, dist (τ (k + 1)) (τ k) < δ := fun k => by
    refine lt_of_le_of_lt ?_ hn
    have lip : LipschitzWith 1 (Set.projIcc (0 : ℝ) 1 zero_le_one) := LipschitzWith.projIcc _
    have := lip.dist_le_mul (((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) ((k : ℝ) / (n + 1 : ℕ))
    refine this.trans (le_of_eq ?_)
    rw [Real.dist_eq, ← sub_div]; push_cast
    rw [show ((k : ℝ) + 1 - k) = 1 by ring, abs_of_pos (by positivity)]; simp
  refine ⟨n + 1, fun k y => H (τ k, y), n.succ_pos, fun k => hH.comp (continuous_const.prodMk continuous_id), fun k y => h0 _, fun y => ?_, fun y => ?_, fun k y => ?_⟩
  · show H (τ 0, y) = _
    have : τ 0 = 0 := by simp [τ]
    rw [this]
  · show H (τ (n + 1), y) = _
    have : τ (n + 1) = 1 := by
      show Set.projIcc (0 : ℝ) 1 zero_le_one (((n + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) = 1
      rw [div_self (by positivity)]; exact Set.projIcc_right _
    rw [this]
  · have : (τ k, τ (k + 1)) ∈ W := hδ (Metric.mem_thickening_iff.2 ⟨(τ k, τ k), ⟨τ k, rfl⟩, by
      rw [Prod.dist_eq, dist_self]; exact max_lt δ0 (near k)⟩)
    exact this y

/-- A constant invertible matrix, with real entries: a rational matrix near it, and a factor with positive leading minors. -/
theorem good_constant {S : Type} [TopologicalSpace S] [Nonempty S] {K : M3} (k0 : K.det ≠ 0) : Good {f : S → ℝ | Continuous f} fun _ => K := by
  have hF := cont_cls S
  have c : ContinuousAt (fun M : M3 => M⁻¹ * K) K := by
    have q : ContinuousAt (fun M : M3 => (M.det)⁻¹ • M.adjugate) K := (continuous_id.matrix_det.continuousAt.inv₀ k0).smul continuous_id.matrix_adjugate.continuousAt
    have q' : ContinuousAt (fun M : M3 => ((M.det)⁻¹ • M.adjugate) * K) K := (show Continuous fun N : M3 => N * K from continuous_id.matrix_mul continuous_const).continuousAt.comp q
    refine q'.congr (Eventually.of_forall fun M => ?_)
    show _ = M⁻¹ * K
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have o : ∀ᶠ M : M3 in 𝓝 K, LMin (M⁻¹ * K) ∧ M.det ≠ 0 := (c.eventually (lmin_open.mem_nhds (by
    show LMin (K⁻¹ * K); rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 k0)]; exact lmin_one))).and (continuous_id.matrix_det.continuousAt.eventually_ne k0)
  let rq : (Fin 3 → Fin 3 → ℚ) → M3 := fun M => Matrix.of fun i j => (M i j : ℝ)
  have dn : DenseRange rq := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨M, hM⟩ := dn.exists_mem_open isOpen_interior ⟨K, mem_interior_iff_mem_nhds.2 o⟩
  obtain ⟨hM, m0⟩ := interior_subset hM
  have g1 : Good {f : S → ℝ | Continuous f} fun _ => rq M := good_con hF (fun i j => isAlgebraic_algebraMap (A := ℝ) (M i j)) m0
  have g2 : Good {f : S → ℝ | Continuous f} fun _ => (rq M)⁻¹ * K := good_prod hF (eprod_lu hF (fun i j => continuous_const) fun _ => hM)
  have := g1.mul hF g2
  simpa only [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 m0)] using this

/-- **Step 9.f for continuous maps.** Over a compact space, a continuous map to `GL₃(ℝ)` that is homotopic to one constant gives a slab with continuous vertices from the image of the cube to the cube, on the space itself: no model is needed. -/
theorem null_homotopic_changes_continuous {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] {A : S → M3} (N : NullG {g : I × S → ℝ | Continuous g} A) :
    Rel {f : S → ℝ | Continuous f} (fun y v => A y *ᵥ cube v) fun _ => cube := by
  have hF := cont_cls S
  obtain ⟨K, H, h1, h2, h3, h4⟩ := N
  have cH : Continuous H := continuous_pi fun i => continuous_pi fun j => h1 i j
  obtain ⟨n, w, -, w1, w2, w3, w4, w5⟩ := continuous_small_steps cH h2 lmin_open lmin_one
  have k0 : K.det ≠ 0 := by rw [← h3 (Classical.arbitrary S)]; exact h2 _
  have ent : ∀ k i j, Continuous fun y => w k y i j := fun k i j => (continuous_apply j).comp ((continuous_apply i).comp (w1 k))
  have G : ∀ k, Good {f : S → ℝ | Continuous f} (w k) := fun k => by
    induction k with
    | zero =>
      have : w 0 = fun _ => K := funext fun y => (w3 y).trans (h3 y)
      rw [this]; exact good_constant k0
    | succ k ih =>
      have ci : Continuous fun y => (w k y)⁻¹ * w (k + 1) y := by
        have : (fun y => (w k y)⁻¹ * w (k + 1) y) = fun y => (((w k y).det)⁻¹ • (w k y).adjugate) * w (k + 1) y := funext fun y => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [this]; exact (((w1 k).matrix_det.inv₀ (w2 k)).smul (w1 k).matrix_adjugate).matrix_mul (w1 (k + 1))
      have g : Good {f : S → ℝ | Continuous f} fun y => (w k y)⁻¹ * w (k + 1) y := good_prod hF (eprod_lu hF (fun i j => (continuous_apply j).comp ((continuous_apply i).comp ci)) fun y => w5 k y)
      have q := ih.mul hF g
      simpa only [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (w2 k _))] using q
  have gA : Good {f : S → ℝ | Continuous f} A := by
    have := G n
    rwa [show w n = A from funext fun y => (w4 y).trans (h4 y)] at this
  exact (rules_for_slabs hF (body_const hF cube_poly cube_alg) (body_const hF cube_poly cube_alg) (cube_body hF gA.1 gA.2.1)).2.1 gA.2.2

end MarkedFacets.Remarks
