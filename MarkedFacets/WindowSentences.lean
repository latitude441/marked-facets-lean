/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.WindowConditions
public import Library.MarkedFacetSteps.WindowStarB
public import Library.MarkedFacetSteps.WindowStarC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`lambda_bijective`. Λ is linear. ev_{q_0} is 0 at each Λ(c, f, 0) and at w_0, and 1 at the function 1, so ev_{q_0} Λ(c, f, t) = t. If w is in ℱ_r and t = w(q_0), then w - Λ(0, 0, t) is 0 at q_0, so it is some Λ(c, f, 0) (`Lam0_sur`). So Λ is surjective, and both spaces have the dimension r + 5.
`pins_determine`. A function u of ℱ_r without the coordinate Z is, on X = x², a linear form of the vector (1, x, x², z, s). If it is 0 at d = r + 4 points with independent vectors, it is 0. So the coefficient β of Z in b is not 0, and w - (w_Z/β) b has no coordinate Z and is 0 at the pins, so it is 0.
`multiple_of_h`. h = -t is 0 at the vectors with t = 0 and -1 at (0, 0, 1). So p + k h has the values of p at (1, 0, 0) and at all (0, f, 0), and the value p(0, 0, 1) - k at (0, 0, 1).

=== FIDELITY
Printed (Appendix A.5): "let Λ: ℝ × ℝ^{r+3} × ℝ → ℱ_r be the linear bijection with Λ(c,f,0) = c w_0 + δ(f_1 x + (f_2/ϰ)(X-Z)/2 + (f_3/ϰ) z + Σ (f_{3+j}/ϰ)(s_j - 1/2)), Λ(0,0,1) = 1 - K_0 w_0. So ev_{q_0} ∘ Λ = t". Lean: `lambda_bijective`, for all ϰ, δ ≠ 0 and each K_0. A function of ℱ_r = `FF r` is given by its coefficients at
1, x, X, z, Z, s_j; `ev x X z Z s` is its value at a point; the formulas are stated as equalities of the values at all points, and w_0 = (X+Z-2)/2. ℝ^{r+3} is `FV r`, the first three coordinates and the r others. The equality with -h ∘ B_h is not here; `star_map` in StarCoordinates.lean has h ∘ B_h = -t.
Printed (Pins): "An element of ℱ_r that is 0 at the d pins of b is a multiple of b, because the pins are affinely independent points of the hyperplane b = 0." Lean: `pins_determine`, for any function b ≠ 0, not only for the elements of the list ℬ; the pins are points on X = x² with independent vectors (1, x_0, x_0², z_0, s_0) = `pvec`, as chosen in print, d = r + 4.
Printed (after (A.8)): "If we add a multiple of h to p_i, only s_i° changes." Lean: `multiple_of_h`; p = a(c + m·f + s t) with (m, s) = `par B p` and a = p(1,0,0) > 0 is proved there, and a and m stay the same. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `lambda_bijective`, `pins_determine` and `multiple_of_h` STRONGER than the sentences of Appendix A.5.

=== STATEMENTS
`evq_Lam` `lambda_bijective` `pins_determine` `multiple_of_h`
-/

open Module Matrix Topology PaperM
open PT4.Dim (FF)

namespace MarkedFacets.Marked

variable {r : ℕ}

/-! ### The map `Λ` -/

/-- **The map `Λ`**: `Λ(c, f, t) = Λ(c, f, 0) + t (1 - K₀ w₀)`. -/
noncomputable def Lam (ka δ K0 : ℝ) : ℝ × FV r × ℝ →ₗ[ℝ] FF r where
  toFun v := Lam0 ka δ v.1 v.2.1 + v.2.2 • (one1 - K0 • w0)
  map_add' v w := by
    have e : Lam0 ka δ (v.1 + w.1) (v.2.1 + w.2.1) = Lam0 ka δ v.1 v.2.1 + Lam0 ka δ w.1 w.2.1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> simp [Lam0, w0, add_div, Finset.sum_add_distrib] <;> ring
      · simp [Lam0, w0]; ring
    show Lam0 ka δ (v.1 + w.1) (v.2.1 + w.2.1) + (v.2.2 + w.2.2) • _ = _
    rw [e, add_smul]; abel
  map_smul' c v := by
    have e : Lam0 ka δ (c * v.1) (c • v.2.1) = c • Lam0 ka δ v.1 v.2.1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> simp [Lam0, w0, mul_div_assoc, ← Finset.mul_sum] <;> ring
      · simp [Lam0, w0]; ring
    show Lam0 ka δ (c * v.1) (c • v.2.1) + (c * v.2.2) • _ = _
    rw [e, mul_smul, ← smul_add]; rfl

theorem evq_Lam (ka δ K0 : ℝ) (v : ℝ × FV r × ℝ) : evq (Lam ka δ K0 v) = v.2.2 := by
  show evq (Lam0 ka δ v.1 v.2.1 + v.2.2 • (one1 - K0 • w0)) = _
  rw [map_add, evq_Lam0, map_smul, map_sub, map_smul, evq_one, evq_w0]; simp

/-- **`Λ` is a linear bijection** for `ϰ, δ ≠ 0` and each `K₀`; `Λ(c, f, 0)` and `Λ(0, 0, 1)` are the printed functions, and the evaluation of `Λ(c, f, t)` at `q₀` is `t`. The functions `x, X, z, Z, s_j` are given by their values at each point. -/
theorem lambda_bijective {ka δ : ℝ} (hk : ka ≠ 0) (hd : δ ≠ 0) (K0 : ℝ) :
    Function.Bijective (Lam (r := r) ka δ K0) ∧
      (∀ (c : ℝ) (f : FV r) (x X z Z : ℝ) (s : Fin r → ℝ), ev x X z Z s (Lam ka δ K0 (c, f, 0)) =
        c * ((X + Z - 2) / 2) + δ * (f.1 0 * x + f.1 1 / ka * ((X - Z) / 2) + f.1 2 / ka * z + ∑ j, f.2 j / ka * (s j - 1 / 2))) ∧
      (∀ (x X z Z : ℝ) (s : Fin r → ℝ), ev x X z Z s (Lam ka δ K0 (0, 0, 1)) = 1 - K0 * ((X + Z - 2) / 2)) ∧
      ∀ v : ℝ × FV r × ℝ, ev 0 1 0 1 (fun _ => 1 / 2) (Lam ka δ K0 v) = v.2.2 := by
  have a : ∀ (c : ℝ) (f : FV r), Lam ka δ K0 (c, f, 0) = Lam0 ka δ c f := fun c f => by
    show Lam0 ka δ c f + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]
  have z0 : Lam0 (r := r) ka δ 0 0 = 0 := by rw [← a]; exact map_zero (Lam ka δ K0)
  have sur : Function.Surjective (Lam (r := r) ka δ K0) := fun w => by
    have h : evq (w - evq w • (one1 - K0 • w0)) = 0 := by
      rw [map_sub, map_smul, map_sub, map_smul, evq_one, evq_w0]; simp
    obtain ⟨c, f, e⟩ := Lam0_sur hk hd h
    refine ⟨(c, f, evq w), ?_⟩
    show Lam0 ka δ c f + evq w • (one1 - K0 • w0) = w
    rw [← e]; abel
  have fr : finrank ℝ (ℝ × FV r × ℝ) = finrank ℝ (FF r) := by simp [FF]; ring
  refine ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr).2 sur, sur⟩, fun c f x X z Z s => by rw [a, ev_Lam0], fun x X z Z s => ?_, evq_Lam ka δ K0⟩
  have : Lam (r := r) ka δ K0 (0, 0, 1) = one1 - K0 • w0 := by
    show Lam0 ka δ 0 0 + (1 : ℝ) • _ = _; rw [z0, zero_add, one_smul]
  rw [this, map_sub, map_smul, ev_one, ev_w0]; rfl

/-! ### Pins -/

/-- **The pins of a function determine it up to a factor.** Let `b ≠ 0` be a function in `ℱ_r` and let `d = r + 4` points `(x, x², z, Z; s)` be given such that the vectors `(1, x, x², z, s)` are independent. If `b` and `w` are `0` at these points, then `w` is a multiple of `b`. -/
theorem pins_determine {ι : Type} [Fintype ι] (card : Fintype.card ι = r + 4) {y : ι → ℝ × ℝ × (Fin r → ℝ)} (Z : ι → ℝ) (li : LinearIndependent ℝ fun j => pvec (y j))
    {b w : FF r} (b0 : b ≠ 0) (hb : ∀ j, ev (y j).1 ((y j).1 ^ 2) (y j).2.1 (Z j) (y j).2.2 b = 0) (hw : ∀ j, ev (y j).1 ((y j).1 ^ 2) (y j).2.1 (Z j) (y j).2.2 w = 0) : ∃ c : ℝ, w = c • b := by
  -- a function without the coordinate Z that is 0 at the pins is 0
  have key : ∀ u : FF r, u.1 4 = 0 → (∀ j, ev (y j).1 ((y j).1 ^ 2) (y j).2.1 (Z j) (y j).2.2 u = 0) → u = 0 := fun u u4 hu => by
    let φ : ℝ × ℝ × ℝ × ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p => u.1 0 * p.1 + u.1 1 * p.2.1 + u.1 2 * p.2.2.1 + u.1 3 * p.2.2.2.1 + ∑ j, u.2 j * p.2.2.2.2 j
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c p => by
          have : ∑ j, u.2 j * (c * p.2.2.2.2 j) = c * ∑ j, u.2 j * p.2.2.2.2 j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]; ring }
    have sp : Submodule.span ℝ (Set.range fun j => pvec (y j)) = ⊤ := li.span_eq_top_of_card_eq_finrank' (by rw [card]; simp; ring)
    have φ0 : φ = 0 := LinearMap.ext_on_range sp fun j => by
      have := hu j
      rw [ev_app, u4] at this
      show u.1 0 * 1 + u.1 1 * (y j).1 + u.1 2 * (y j).1 ^ 2 + u.1 3 * (y j).2.1 + ∑ i, u.2 i * (y j).2.2 i = 0
      linarith
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · fin_cases k
      · simpa [φ] using LinearMap.congr_fun φ0 (1, 0, 0, 0, 0)
      · simpa [φ] using LinearMap.congr_fun φ0 (0, 1, 0, 0, 0)
      · simpa [φ] using LinearMap.congr_fun φ0 (0, 0, 1, 0, 0)
      · simpa [φ] using LinearMap.congr_fun φ0 (0, 0, 0, 1, 0)
      · exact u4
    · simpa [φ, Pi.single_apply] using LinearMap.congr_fun φ0 (0, 0, 0, 0, Pi.single k 1)
  have b4 : b.1 4 ≠ 0 := fun q => b0 (key b q hb)
  refine ⟨w.1 4 / b.1 4, sub_eq_zero.1 (key _ ?_ fun j => ?_)⟩
  · simp; field_simp; simp
  · rw [map_sub, map_smul, hb, hw]; simp

/-! ### Coordinates for stars -/

section star
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Type} [Fintype I]

/-- **A multiple of `h` changes only the numbers `s_i`.** In coordinates `(c, f, t)` with `h = -t` let `p` be a form with a positive value at `(1, 0, 0)`, so `p = a (c + m·f + s t)` with `(m, s) = par B p`. The form `p + k h` has the same `a` and the same `m`, and `s - k/a` in place of `s`. -/
theorem multiple_of_h {B : E ≃ₗ[ℝ] ℝ × FV r × ℝ} {h : E →L[ℝ] ℝ} (hB : ∀ v, h (B.symm v) = -v.2.2) (p : E →L[ℝ] ℝ) (hp : 0 < p (B.symm (1, 0, 0))) (k : ℝ) :
    (∀ v, p (B.symm v) = p (B.symm (1, 0, 0)) * (v.1 + dt (par B p).1 v.2.1 + (par B p).2 * v.2.2)) ∧
      (p + k • h) (B.symm (1, 0, 0)) = p (B.symm (1, 0, 0)) ∧ (par B (p + k • h)).1 = (par B p).1 ∧ (par B (p + k • h)).2 = (par B p).2 - k / p (B.symm (1, 0, 0)) := by
  have z : ∀ v, (p + k • h) (B.symm v) = p (B.symm v) - k * v.2.2 := fun v => by
    rw [_root_.add_apply, _root_.smul_apply, hB]; simp; ring
  refine ⟨fun v => ?_, by rw [z]; simp, ?_, ?_⟩
  · conv_lhs => rw [← qf_par B hp.ne']
    rw [qf_app]; congr 1; unfold dt; rw [Fin.sum_univ_three]; ring
  · simp only [par, z]; simp
  · simp only [par, z]; simp [sub_div]

end star

end MarkedFacets.Marked
