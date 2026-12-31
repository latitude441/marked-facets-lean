/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The start of Section 10: slabs with continuous bodies

PRINTED (start of Section 10): "Over a compact set, small functions can be replaced by small constants. So the slabs of Section 9 exist for continuous bodies too, with "continuous" for "explicit" in Steps 9.a to 9.f. In Step 9.f no model is needed then: the w_i may be taken continuous on S."

HAND PROOF. The proofs of Steps 9.a to 9.d use of the explicit functions only this: real algebraic constants are explicit, and sums, products, inverses of functions without a zero, and square roots of positive functions of explicit functions are explicit. The continuous functions on a topological space have the same properties (`PT4.Jl.cont_cls`). The numbers N, C, ε of these proofs are such functions of the data, for example N = 1 + Σ (B/A)², so no compactness is needed for Steps 9.a to 9.d. For Step 9.e let S be compact. Then H is uniformly continuous in the second variable, uniformly in y: there is n such that |H(y, i/n) - H(y, (i+1)/n)| ≤ δ for all y and i. Take w_i = H(·, i/n). Step 9.f for continuous maps is the theorem `null_homotopic_changes_continuous` of the file ContinuousNullChanges.

FIDELITY. The theorems are Steps 9.a, 9.b, 9.c, 9.d with the class F of all continuous functions on S. `Body F D` says then: each D(y) is a 3-polytope with the listed vertices, all D(y) have one face lattice, and the vertices are continuous in y (`continuous_body`); `Rel F D D'` is D ~ D' with continuous vertices of the slab. S is any non-empty topological space; the paper has S compact. In 9.d (a) the constant bodies have real algebraic vertices, as printed. `continuous_steps` is Step 9.e: H is any continuous map from [0,1] × S to ℝ^N, S compact, the norm is the euclidean one; "bounded values" follows from compactness.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `continuous_rules_for_slabs`, `continuous_cuts`, `continuous_to_tetrahedron`, `continuous_single_matrices` STRONGER: all of Steps 9.a, 9.b, 9.c and 9.d with continuous data, and S is any non-empty space. `continuous_body` SAME: the definition of a body with "continuous" for "explicit".
* `continuous_steps` STRONGER: all of Step 9.e with continuous maps on a compact space; the homotopy need not be semialgebraic.
-/

open Module Matrix unitInterval

namespace MarkedFacets.Remarks

open PaperM
open PT4.Dm (EV Pol)
open PT4.Jl
open PT4.Jf (M3)

variable {S : Type} [TopologicalSpace S] {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}

/-- The continuous functions on `S`. -/
abbrev Cont (S : Type) [TopologicalSpace S] : Set (S → ℝ) := {f | Continuous f}

omit [Fintype V] in
/-- What a continuous body is. -/
theorem continuous_body : Body (Cont S) D ↔ (∀ y, PU6.IsPolytope (D y)) ∧ (∀ y z, PU6.IsCombIso (D y) (D z) (Equiv.refl V)) ∧ ∀ v, Continuous fun y => D y v :=
  ⟨fun B => ⟨B.poly, B.lat, fun v => continuous_pi fun a => B.expl v a⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun v i => (continuous_apply i).comp (c v)⟩⟩

/-- **Step 9.a for continuous bodies.** -/
theorem continuous_rules_for_slabs [Nonempty S] (B : Body (Cont S) D) (BC : Body (Cont S) C) (B' : Body (Cont S) D') :
    (Rel (Cont S) D D' → ∀ (A : S → M3) (s : S → ℝ) (b b' : S → EV 3), Continuous A → (∀ y, (A y).det ≠ 0) → Continuous s → (∀ y, 0 < s y) → Continuous b → Continuous b' →
      Rel (Cont S) (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel (Cont S) D D' → Rel (Cont S) D' D) ∧
    (Rel (Cont S) D C → Rel (Cont S) C D' → Rel (Cont S) D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab (Cont S) D C X i j → IsSlab (Cont S) C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab (Cont S) D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) := by
  obtain ⟨h1, h2, h3, h4⟩ := MarkedFacets.rules_for_slabs (cont_cls S) B BC B'
  exact ⟨fun h A s b b' cA dA cs s0 cb cb' => h1 h A s b b' (fun i j => (continuous_apply j).comp ((continuous_apply i).comp cA)) dA cs s0 (fun a => (continuous_apply a).comp cb) fun a => (continuous_apply a).comp cb', h2, h3, h4⟩

/-- **Step 9.b for continuous bodies.** -/
theorem continuous_cuts [Nonempty S] (B : Body (Cont S) D) {c : S → ℝ} {a : S → EV 3} (cc : Continuous c) (ca : Continuous a) (h0 : ∀ y v, c y + a y ⬝ᵥ D y v ≠ 0)
    (Zs : Set V) (hZ : ∀ y v, c y + a y ⬝ᵥ D y v < 0 ↔ v ∈ Zs) (hn : Zs ≠ Set.univ) :
    ∃ (W : Type) (_ : Fintype W) (D1 : S → W → EV 3), Body (Cont S) D1 ∧ (∀ y, convexHull ℝ (Set.range (D1 y)) = convexHull ℝ (Set.range (D y)) ∩ {p | 0 ≤ c y + a y ⬝ᵥ p}) ∧ Rel (Cont S) D D1 :=
  MarkedFacets.cuts (cont_cls S) B cc (fun i => (continuous_apply i).comp ca) h0 Zs hZ hn

/-- **Step 9.c for continuous bodies.** -/
theorem continuous_to_tetrahedron [Nonempty S] (B : Body (Cont S) D) :
    ∃ (A : S → M3) (b : S → EV 3), Continuous A ∧ (∀ y, (A y).det ≠ 0) ∧ Continuous b ∧ Rel (Cont S) D fun y t => A y *ᵥ tet t + b y := by
  obtain ⟨A, b, h1, h2, h3, h4⟩ := MarkedFacets.to_tetrahedron (cont_cls S) B
  exact ⟨A, b, continuous_pi fun i => continuous_pi fun j => h1 i j, h2, continuous_pi fun i => h3 i, h4⟩

/-- **Step 9.d for continuous functions.** -/
theorem continuous_single_matrices [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel (Cont S) (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, Continuous a → (∀ y i, 0 < a y i) → Rel (Cont S) (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f : S → ℝ, Continuous f → Rel (Cont S) (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v := by
  obtain ⟨h1, h2, h3⟩ := MarkedFacets.single_matrices (cont_cls S)
  exact ⟨h1, fun a ca => h2 a fun i => (continuous_apply i).comp ca, fun i j n f cf => h3 i j n f cf⟩

/-- **Step 9.e for continuous maps over a compact space.** -/
theorem continuous_steps {S : Type} [TopologicalSpace S] [CompactSpace S] {n : ℕ} {H : I × S → EuclideanSpace ℝ (Fin n)} (hH : Continuous H) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (k : ℕ) (w : ℕ → S → EuclideanSpace ℝ (Fin n)), (∀ i, Continuous (w i)) ∧ (∀ y, w 0 y = H (0, y)) ∧ (∀ y, w k y = H (1, y)) ∧ (∀ i y, ‖w i y - w (i + 1) y‖ ≤ δ) ∧ ∀ i y, ∃ t : I, w i y = H (t, y) := by
  let W : Set (I × I) := {p | ∀ y, ‖H (p.1, y) - H (p.2, y)‖ < δ}
  have oW : IsOpen W := by
    have o : IsOpen {q : (I × I) × S | ‖H (q.1.1, q.2) - H (q.1.2, q.2)‖ < δ} := isOpen_lt
      (((hH.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub (hH.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm) continuous_const
    have e : W = (Prod.fst '' {q : (I × I) × S | ‖H (q.1.1, q.2) - H (q.1.2, q.2)‖ < δ}ᶜ)ᶜ := by
      ext p; simp [W]
    rw [e, isOpen_compl_iff]
    exact isClosedMap_fst_of_compactSpace _ o.isClosed_compl
  have dW : Set.range (fun t : I => (t, t)) ⊆ W := by
    rintro _ ⟨t, rfl⟩ y
    show ‖H (t, y) - H (t, y)‖ < δ
    rw [sub_self, norm_zero]; exact δ0
  obtain ⟨η, η0, hη⟩ := (isCompact_range (continuous_id.prodMk continuous_id : Continuous fun t : I => (t, t))).exists_thickening_subset_open oW dW
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt η0
  let τ : ℕ → I := fun k => Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (m + 1 : ℕ))
  have near : ∀ k, dist (τ (k + 1)) (τ k) < η := fun k => by
    refine lt_of_le_of_lt ?_ hm
    have lip : LipschitzWith 1 (Set.projIcc (0 : ℝ) 1 zero_le_one) := LipschitzWith.projIcc _
    have := lip.dist_le_mul (((k + 1 : ℕ) : ℝ) / (m + 1 : ℕ)) ((k : ℝ) / (m + 1 : ℕ))
    refine this.trans (le_of_eq ?_)
    rw [Real.dist_eq, ← sub_div]; push_cast
    rw [show ((k : ℝ) + 1 - k) = 1 by ring, abs_of_pos (by positivity)]; simp
  refine ⟨m + 1, fun k y => H (τ k, y), fun k => hH.comp (continuous_const.prodMk continuous_id), fun y => ?_, fun y => ?_, fun k y => ?_, fun k y => ⟨τ k, rfl⟩⟩
  · have : τ 0 = 0 := by simp [τ]
    show H (τ 0, y) = _; rw [this]
  · have : τ (m + 1) = 1 := by
      show Set.projIcc (0 : ℝ) 1 zero_le_one (((m + 1 : ℕ) : ℝ) / (m + 1 : ℕ)) = 1
      rw [div_self (by positivity)]; exact Set.projIcc_right _
    show H (τ (m + 1), y) = _; rw [this]
  · have : (τ k, τ (k + 1)) ∈ W := hη (Metric.mem_thickening_iff.2 ⟨(τ k, τ k), ⟨τ k, rfl⟩, by
      rw [Prod.dist_eq, dist_self]; exact max_lt η0 (near k)⟩)
    exact (this y).le

end MarkedFacets.Remarks
