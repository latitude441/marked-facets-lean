/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.RealizedCrossRatio
public import Library.MarkedFacetSteps.GluedFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example after Step 4.g: the printed construction has the data that the example uses

PRINTED (after Step 4.g): "Conversely, let χ₄ = 7/10 be computed from the forms of the facets H₁, …, H_D, E¹_l, …, E⁴_l in a realization. Then η₄ = (7/5)/(2/5) = 7/2 and u₁ = 2η₄ - 7 = 0. The number χ₄ does not change if a form is multiplied by a positive number or if all forms are changed by one linear bijection."

HAND PROOF. The theorem `realized_cross_ratio` proves this for all data that satisfy the list `Gluing` of properties. The construction of Section 4 has these properties (Library, `PLM3.whole`): the prisms and their tables (Step 4.a, 4.b), the vectors a^r of Step 4.d (`corner_many`), then rational vectors near them, κ, ω, ε(y) and the hosts of Section 3. The numbers can be chosen: let l be one half of the least entry of the a^r, β = 2/l, and ω an integer greater than (D+1)β + 1. J_y itself is a realization of its table. So the statement holds for J_y and for each other realization.

FIDELITY. S = `Basic E0 H0` is a closed non-empty basic set, F_y a regular family of D-polytopes with one face lattice, D = d - 1 ≥ 3, n_g(y) a regular family of facet forms, u = w : S → [-1,1]^μ regular and injective: these are the data that Section 4 starts from. The theorem says that there are data C, T, …, Z of the construction with `Gluing`, whose vertices (f, 0) are those of F_y, such that (i) J_y is a polytope whose forms and vertices satisfy the constant table (`JAt`, fields `pol` and `tab`), so J_y itself is a realization, and (ii) for EACH realization of the table there is exactly one y with J_y equivalent to it, and for this y the cross ratio χ at each edge l and for each coordinate u_m is η/(2(η-1)); χ = 7/10 gives η = (7/5)/(2/5) = 7/2 and u_m = 2η - 7 = 0; and u_m = 0 gives χ = 7/10. So the hypothesis `Gluing` of the example is not empty, and it is met by the printed construction.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `printed_cross_ratio` SAME. The data of the construction are given by an existence statement; that their prism forms are the forms W_τ of the paper is not stated.
-/

open Module Matrix PT4.Ari

namespace MarkedFacets.Remarks

open PLM3 PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PT4.Dm.Prm PT4.GConv PT4.Mk
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsCombIso)
open PT4.Du (Eqv)

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O] {μ : Type} [Fintype μ]

/-- **The example after Step 4.g for the printed construction**: 7/2 and 7/10 in each realization. -/
theorem printed_cross_ratio (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w) :
    ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O)
      (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (uy : Basic E0 H0 → Flags (F y0) → EV (D + 2)) (fy : Basic E0 H0 → O → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2))
      (ε : Basic E0 H0 → ℝ) (κ ω β lam : ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
      (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
      Gluing C T Hy phy sy uy fy ty ε κ ω β lam w xh sh Z ∧ (∀ y i, fy y i = Prm.em (1, F y i) 0) ∧
      (∀ y, JAt C T Hy phy sy fy ty ε κ ω w xh sh Z y) ∧
      ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) →
        (∃! y, Eqv (XV fy xh y) wh) ∧ ∀ y, Eqv (XV fy xh y) wh → ∀ (l : L) (m : μ),
          let χ := crossRatio (fun s => M (.inl (.inl (some (C.tri l s))))) (M (.inl (.inr (l, .inl 0)))) (M (.inl (.inr (l, .inl 1)))) (M (.inl (.inr (l, .inl 2)))) (M (.inl (.inr (l, .inr m))))
          let η := eta (w y) (.inr m)
          χ = η / (2 * (η - 1)) ∧ (χ = 7 / 10 → η = (7 / 5) / (2 / 5) ∧ η = 7 / 2 ∧ w y m = 2 * η - 7 ∧ w y m = 0) ∧ (w y m = 0 → χ = 7 / 10) := by
  obtain ⟨a, δ, d0, ok⟩ := corner_many D (by omega) μ
  have ok := ok (fun r s => (a r s : ℝ)) fun r s => by rw [sub_self, abs_zero]; exact d0
  haveI : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_min fun p : (Fin 3 ⊕ μ) × Fin D => (a p.1 p.2 : ℝ)
  have m0 : (0 : ℝ) < a p.1 p.2 := ok.pos p.1 p.2
  set l : ℝ := a p.1 p.2 / 2 with hl
  have l0 : 0 < l := by rw [hl]; linarith
  obtain ⟨ω, hω⟩ := exists_nat_gt (((D : ℝ) + 1) * (2 / l) + 1)
  obtain ⟨e, es, U0, Ur, PR, iG, iF, L, iL, nG, C, T', κ', lam, ε, U, S, iU, iS, xh, sh, Z, h1, h2, Q, h4, h5, h6, h7, h8⟩ :=
    whole hD cl F hF hc hr y0 n nr hn w wr w1 wi (a := fun r s => (a r s : ℝ)) ok (l := l) (β := 2 / l) (fun r i => by have := hp (r, i); dsimp only at this; rw [hl]; linarith) (by positivity)
      (by rw [mul_div_cancel₀ _ l0.ne']; norm_num) hω (ρ := 1) one_pos 0
  exact ⟨iG, iF, L, iL, nG, C, _, _, _, _, _, _, _, ε, _, _, _, lam, U, S, iU, iS, xh, sh, Z, Q, fun y i => rfl, h7, fun wh M hM => realized_cross_ratio Q (by omega) (fun y m => (abs_le.1 (w1 y m)).1) wh M hM⟩

end MarkedFacets.Remarks
