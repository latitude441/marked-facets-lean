/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CrossRatioNumbers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example after Step 4.g, in a realization

PRINTED (after Step 4.g): "Conversely, let χ₄ = 7/10 be computed from the forms of the facets H₁, …, H_D, E¹_l, …, E⁴_l in a realization. Then η₄ = (7/5)/(2/5) = 7/2 and u₁ = 2η₄ - 7 = 0. The number χ₄ does not change if a form is multiplied by a positive number or if all forms are changed by one linear bijection. Moreover these facets are seen from both ends of l."

HAND PROOF. Let w be a realization of the type of the polytopes J_y, with a form M_F for each facet F. By Steps 4.i to 4.k there are one point y with w equivalent to J_y, and for each end v of l a linear bijection Ψ_v such that M_p ∘ Ψ_v is a positive multiple of the form p at y, for all names p at v. The names H₁, …, H_D, E^r_l are names at both ends of l, because the D facets H_s contain l and the cuts of l belong to l. So the cross ratio of the forms M is the cross ratio of the forms at y (`crossRatio_invariant`), and this is η/(2(η - 1)) with η = 3 + (u + 1)/2 by (4.9). It is 7/10 exactly for η = 7/2, that is, for u = 0.

FIDELITY. `realized_cross_ratio`: Q is the data of the construction of Section 4 (`Gluing`, which exists by `PLM3.gluing_exists`), wh and M are the vertex vectors and the facet forms of ANY realization with the table of J_y (hypothesis hM: M_F ≥ 0 at each vertex, and 0 exactly at the vertices on F). y is any point of S whose polytope J_y is equivalent to the realization; there is exactly one (`PLM3.every`), and this is also stated. No linear bijection is a hypothesis. The coordinate is any m, the printed one is the first. The bound -1 ≤ u is (2.3). `seen_from_both_ends` is the last printed sentence.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `seen_from_both_ends` SAME. `realized_cross_ratio` SAME within the printed setting: for each realization, χ = η/(2(η-1)); χ = 7/10 gives η = 7/2 and u = 0, and u = 0 gives χ = 7/10. It is conditional on `Gluing`, the facts of the printed construction.
-/

open Module Matrix PT4.Ari

namespace MarkedFacets.Remarks

open PLM3 PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp
open PT4.Du (Eqv)

variable {μ : Type} [Fintype μ]
variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}
variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}
variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}

omit [Fintype μ] [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
/-- "These facets are seen from both ends of `l`": the names of `H₁, …, H_D` and of the cuts `E^r_l` are names of the star at each end of `l`. -/
theorem seen_from_both_ends (C : Comb D G N L B) (l : L) (v : G) (hv : v = C.e0 l ∨ v = C.e1 l) :
    (∀ s, ∃ i, rrR (μ := μ) C v i = .inl (some (C.tri l s))) ∧ ∀ r : Fin 3 ⊕ μ, ∃ i, rrR C v i = .inr (l, r) := by
  obtain ⟨a, ha⟩ : ∃ a, C.ed v a = l := by
    rcases hv with rfl | rfl
    exacts [C.at0 l, C.at1 l]
  refine ⟨fun s => ⟨.inl (C.q v a s), ?_⟩, fun r => ⟨.inr (a, r), ?_⟩⟩
  · show Sum.inl (some (C.Hv v (C.q v a s))) = _
    rw [C.qt, ha]
  · show Sum.inr (C.ed v a, r) = _
    rw [ha]

variable [Nonempty G]

/-- **After Step 4.g, in a realization.** The cross ratio of the facet forms of a realization at an edge `l` is `η/(2(η - 1))` at the point `y` of its class; it is `7/10` exactly if the coordinate `u_m(y)` is `0`, and then `η = 7/2`. -/
theorem realized_cross_ratio (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (hu : ∀ y m, -1 ≤ wy y m) (wh : B ⊕ (Σ v, U v) → EV (D + 2))
    (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) :
    (∃! y, Eqv (XV fy xh y) wh) ∧ ∀ y, Eqv (XV fy xh y) wh → ∀ (l : L) (m : μ),
      let χ := crossRatio (fun s => M (.inl (.inl (some (C.tri l s))))) (M (.inl (.inr (l, .inl 0)))) (M (.inl (.inr (l, .inl 1)))) (M (.inl (.inr (l, .inl 2)))) (M (.inl (.inr (l, .inr m))))
      let η := eta (wy y) (.inr m)
      χ = η / (2 * (η - 1)) ∧ (χ = 7 / 10 → η = (7 / 5) / (2 / 5) ∧ η = 7 / 2 ∧ wy y m = 2 * η - 7 ∧ wy y m = 0) ∧ (wy y m = 0 → χ = 7 / 10) := by
  have un := PLM3.every Q hD wh M hM
  refine ⟨un, fun y hy l m => ?_⟩
  -- the bijection at the first end of l, at the point y
  choose yv Ψ h1 h2 using PLM3.ev1 Q hD wh M hM
  obtain ⟨y1, Ψ0, h3⟩ := PLM3.ev2 Q hD M yv Ψ h2
  have e : yv = fun _ => y1 := funext fun v => (h3 v).1
  subst e
  obtain rfl : y = y1 := un.unique hy (PLM3.ev3 Q hD wh M hM y1 Ψ0 Ψ (fun v => (h3 v).2) h1 h2).2
  obtain ⟨sH, sE⟩ := seen_from_both_ends (μ := μ) C l (C.e0 l) (.inl rfl)
  have kH : ∀ s, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (.inl (some (C.tri l s)))) ⬝ᵥ Ψ (C.e0 l) z = a * (Hy y (C.tri l s) ⬝ᵥ z) := fun s => by
    obtain ⟨i, hi⟩ := sH s
    have := h2 (C.e0 l) i
    rw [hi] at this; exact this
  have kE : ∀ r, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (.inr (l, r))) ⬝ᵥ Ψ (C.e0 l) z = a * (cut (T l) (ε y) κ (wy y) (fun i => Hy y (C.tri l i)) (sy y) (ty y l) r ⬝ᵥ z) := fun r => by
    obtain ⟨i, hi⟩ := sE r
    have := h2 (C.e0 l) i
    rw [hi] at this; exact this
  choose a a0 ha using kH
  choose b b0 hb using kE
  -- the forms at the edge
  have R := Q.R y
  obtain ⟨j, hj⟩ := C.at0 l
  obtain ⟨j', hj'⟩ := C.at1 l
  have F : EdgeForms (fun i => Hy y (C.tri l i)) (sy y) (ty y l) (uy y (C.e0 l)) (uy y (C.e1 l)) :=
    ⟨fun d hd => R.ind l d fun x => by
        have := congrArg (· ⬝ᵥ x) hd
        simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using this,
      fun i => (R.un _ _).2.2 ⟨C.q _ j i, by rw [C.qt, hj]⟩, fun i => (R.un _ _).2.2 ⟨C.q _ j' i, by rw [C.qt, hj']⟩, R.us _, R.us _, Q.t0 y l, Q.t1 y l⟩
  have inv := crossRatio_invariant (e := ![cut (T l) (ε y) κ (wy y) (fun i => Hy y (C.tri l i)) (sy y) (ty y l) (.inl 0), cut (T l) (ε y) κ (wy y) (fun i => Hy y (C.tri l i)) (sy y) (ty y l) (.inl 1),
      cut (T l) (ε y) κ (wy y) (fun i => Hy y (C.tri l i)) (sy y) (ty y l) (.inl 2), cut (T l) (ε y) κ (wy y) (fun i => Hy y (C.tri l i)) (sy y) (ty y l) (.inr m)])
    (e' := ![M (.inl (.inr (l, .inl 0))), M (.inl (.inr (l, .inl 1))), M (.inl (.inr (l, .inl 2))), M (.inl (.inr (l, .inr m)))])
    (H := fun i => Hy y (C.tri l i)) (H' := fun s => M (.inl (.inl (some (C.tri l s))))) (Ψ (C.e0 l)) (l := a) (c := ![b (.inl 0), b (.inl 1), b (.inl 2), b (.inr m)]) a0
    (fun i => by fin_cases i <;> exact b0 _) ha (fun i => by fin_cases i <;> exact hb _)
  obtain ⟨-, d0, h4, -, -⟩ := PLM3.frame_cross (a := T l) F (Q.P y).e0 Q.k0 m (hu y m)
  intro χ η
  have hχ : χ = η / (2 * (η - 1)) := inv.trans h4
  have h5 : η = 3 + (wy y m + 1) / 2 := rfl
  have d0 : 2 * (η - 1) ≠ 0 := d0
  refine ⟨hχ, fun h => ?_, fun h => ?_⟩
  · rw [hχ, div_eq_iff d0] at h
    have h6 : η = 7 / 2 := by linarith
    exact ⟨by rw [h6]; norm_num, h6, by rw [h5]; ring, by linarith⟩
  · have h6 : η = 7 / 2 := by rw [h5, h]; norm_num
    rw [hχ, h6]; norm_num

end MarkedFacets.Remarks
