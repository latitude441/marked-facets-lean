/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Weights
public import Library.CutLemma.MeanLemma
public import MarkedFacets.TameFrameMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12.2, Step 12.e: an average of absolute values

PRINTED. "Let `δ > 0` be tame. For an unmarked ray `b` let `a_b = |λ_b|` if `b` is of fixed sign and `a_b = (λ_b² + δ²)^{1/2}` if not. Let `ε_b` be independent random signs with the mean `λ_b/a_b`, and `ε_b = 1` if `a_b = 0`. For `x = x_R + ∑_b x_b v_b` in a cell let `X(x) = λ(x_R) + ∑_b ε_b a_b x_b`, `M(x) = E|X(x)|`.
(i) `M` is a well-defined function on `V`, `|λ(x)| ≤ M(x) ≤ |λ(x)| + δ ∑_b x_b`, and `M = |λ|` on the marked cells and at the rays of fixed sign.
(ii) There is a refinement of `Σ` that has the `C_j` as cells, on which `M` is piecewise linear, with positive bends at all walls that do not lie in walls of `Σ`.
(iii) For each wall `W` of `Σ` there is a tame `μ_W ≥ 0`, which does not depend on `δ` and `λ`, such that at each piece of `W` and for each `y` there is `t ∈ [-1,1]` with `κ(M) ≥ t κ_W(λ) - μ_W δ`.
(iv) Let all rays of the smallest cone of `Σ` that contains `x` be of fixed sign, and `λ(x) ≠ 0`. On each cell of the refinement that contains `x` we have `M = λ` if `λ(x) > 0`, and `M = -λ` if `λ(x) < 0`."

HAND PROOF. The library theorem `PT4.Ca.absFan` has the refinement and the forms of `M` in coordinates at all rays. This module adds the printed form.
(a) Put `L_w = λ_w`, `a_w = |λ_w|` at the marked rays. For a sign list of positive probability `±a_w = λ_w` at each marked ray, so `X(x) = λ(x_R) + ∑ ε_b a_b x_b`. A mean does not change if the law of a sign that the quantity does not see is changed; this gives the convention `ε_b = 1` for `a_b = 0`, and names of rays outside the cell do not matter.
(b) A point of a cell has its coordinates at rays of each other cell that contains it. So all choices give one number. The bounds are the triangle inequality and `E|Y| ≤ (E Y²)^{1/2}`; the deviation at `b` is `0` for a ray of fixed sign and `δ` for the others. Marked rays are of fixed sign, so on a marked cell and at a ray of fixed sign the error is `0`.
(c) At a wall two linear forms that agree on the wall differ by a multiple `κ` of each form of the wall that is not `0`. At a new wall inside an old cell the value of the difference at one ray off the wall is positive, and so is the value of `ν`; so `κ > 0`.
(d) Let `u` be a fixed ray of `G'` off `W`, and let `d_b` be the dual forms of the unmarked rays of `G`, which are tame. The library gives `κ(M) n_W(u) ≥ t κ_W(λ) n_W(u) - δ ∑ |d_b(u)|`, the sum over rays not of fixed sign. Since `|d_b(u)| ≤ 1 + d_b(u)²`, the function `∑_b (1 + d_b(u)²)/n_W(u)` serves; for `μ_W` add the same function for the pair `(G', G)`. The fan alone gives it.
(e) (iv) is the last part of the library theorem.

FIDELITY. The main theorem is `average_of_absolute_values`; its conclusion is `AverageStep`, with the parts (i) to (iv) marked. All four printed parts are there. Differences:
* `S` is any non-empty semialgebraic set (the paper: closed too); `V = ℝⁿ` for every `n`. `averageStep_of_class` is the same for each class of functions with algebraic constants, sums, products, inverses and roots.
* The independent random signs are a finite sum over sign lists with product weights (`signE`, checked by `signE_model`). A sign is there for each name of a ray, also for marked rays; the coordinates `x_b` are `0` at the marked rays, so these signs do not occur in `X`.
* A wall `W` is an ordered pair of cells `(G, G')`, and `nW G G'` is a tame form that is positive on the side of `G'`. The theorem is for every choice of these forms. `exists_wallForm` says that they exist, `wallForm_neg` that `-n_W` serves for the other order, as in the paper. `μ` is the same for both orders.
* `μ` is chosen before `λ`, `δ` and also before the choice of the rays of fixed sign.
* A new wall that does not lie in a wall of `Σ` is a new wall between two new cells in one old cell; a piece of `W` is a new wall between new cells in `G` and in `G'`, `G ≠ G'`.
* `κ` is given by its defining equation, difference of the two forms `= κ • n`; the number is unique because the form is not `0`.
* The definition of a refinement is there in full: each new cell lies in a named old cell, and the smallest old cone that contains a new cone has one name for all `y` (`smallest_cone`); this cone is given as the intersection `D` of the old cells that contain the new cone.
* (iv) is for every old cone `D` with rays of fixed sign that contains `x`; the smallest cone is one of them. The conclusion is that the linear forms are equal, so `M = ±λ` on the whole new cell.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `average_of_absolute_values` SAME.
-/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace MarkedFacets.Average

/-! ## The random signs -/

section signs

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The mean of the random sign `ε_b`: it is `λ_b / a_b`, and it is `1` (so `ε_b = 1`) if `a_b = 0`. -/
noncomputable def signMean (lam a : W → ℝ) (b : W) : ℝ := if a b = 0 then 1 else lam b / a b

/-- The mean of `f` over independent random signs with the means `ρ b`: the sign list `e` has the probability `∏ (1 + e_b ρ_b)/2`. -/
noncomputable def signE (ρ : W → ℝ) (f : (W → Bool) → ℝ) : ℝ := ∑ e, (∏ b, (1 + sg (e b) * ρ b) / 2) * f e

/-- `E |c + ∑ ε_b a_b x_b|`, with the random signs of the paper. -/
noncomputable def meanAbs (lam a : W → ℝ) (c : ℝ) (x : W → ℝ) : ℝ := signE (signMean lam a) fun e => |c + ∑ b, sg (e b) * a b * x b|

/-- `signE` is the mean of the library. A step. -/
theorem signE_eq_Ex (ρ : W → ℝ) (f : (W → Bool) → ℝ) : signE ρ f = Ex ρ (fun _ => 1) f := by
  simp only [signE, Ex, pr, div_one]

/-- `signE` is the mean of the library. A step. -/
theorem signE_eq (lam a : W → ℝ) (f : (W → Bool) → ℝ) : signE (fun b => lam b / a b) f = Ex lam a f := rfl

/-- The model is right: if `|λ_b| ≤ a_b`, the probabilities are `≥ 0`, their sum is `1`, and the sign at `b` has the mean `λ_b / a_b`, or `1` if `a_b = 0`.
Hand proof: each factor `(1 ± ρ_b)/2` is `≥ 0` because `|ρ_b| ≤ 1`, and the two factors have the sum `1`. Fidelity: this is a check of the definition `signE`; independence is the product form. -/
theorem signE_model {lam a : W → ℝ} (h : ∀ b, |lam b| ≤ a b) :
    (∀ e : W → Bool, 0 ≤ ∏ b, (1 + sg (e b) * signMean lam a b) / 2) ∧ signE (signMean lam a) (fun _ => 1) = 1 ∧ ∀ b, signE (signMean lam a) (fun e => sg (e b)) = signMean lam a b := by
  have ad : Adm (signMean lam a) (fun _ => 1) := fun b => by
    unfold signMean
    by_cases q : a b = 0
    · rw [ite_eq_left q, abs_one]
    · rw [ite_eq_right q]; exact rho h b
  refine ⟨fun e => ?_, ?_, fun b => ?_⟩
  · have := pr_nn ad e; simpa only [pr, div_one] using this
  · rw [signE_eq_Ex, ex_const]
  · have := mean ad b; rw [signE_eq_Ex]; simpa only [mul_one] using this

/-- the mean of a quantity that does not see the sign at `b` does not depend on the mean of this sign -/
theorem signE_update (ρ : W → ℝ) (b : W) (r : ℝ) (f : (W → Bool) → ℝ) (h : ∀ e, f (fl b e) = f e) : signE (Function.update ρ b r) f = signE ρ f := by
  have key : ∀ ρ : W → ℝ, signE ρ f = ∑ e, 1 / 2 * (∏ b' ∈ univ.erase b, (1 + sg (e b') * ρ b') / 2) * f e := fun ρ => by
    let R : (W → Bool) → ℝ := fun e => ∏ b' ∈ univ.erase b, (1 + sg (e b') * ρ b') / 2
    have hR : ∀ e, R (fl b e) = R e := fun e => Finset.prod_congr rfl fun b' hb' => by rw [fl_ne (Finset.ne_of_mem_erase hb')]
    have z := sum_fl b fun e => sg (e b) * ρ b * R e * f e
    have z1 : ∀ e, sg (fl b e b) * ρ b * R (fl b e) * f (fl b e) = -(sg (e b) * ρ b * R e * f e) := fun e => by
      rw [fl_same, sg_not, hR, h]; ring
    simp only [z1, Finset.sum_neg_distrib] at z
    have z2 : ∑ e : W → Bool, sg (e b) * ρ b * R e * f e = 0 := by linarith
    have e1 : signE ρ f = ∑ e, (1 / 2 * R e * f e + 1 / 2 * (sg (e b) * ρ b * R e * f e)) := by
      unfold signE
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_prod_erase univ _ (mem_univ b)]
      show (1 + sg (e b) * ρ b) / 2 * R e * f e = _
      ring
    rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, z2, mul_zero, add_zero]
  rw [key, key]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  exact Finset.prod_congr rfl fun b' hb' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb')]

/-- The mean of `f` depends only on the laws of the signs that `f` sees. A step: change the signs one after the other. -/
theorem signE_congr {ρ ρ' : W → ℝ} {f : (W → Bool) → ℝ} (h : ∀ b, ρ b = ρ' b ∨ ∀ e, f (fl b e) = f e) : signE ρ f = signE ρ' f := by
  classical
  have H : ∀ s : Finset W, (∀ b ∈ s, ∀ e, f (fl b e) = f e) → signE (fun b => if b ∈ s then ρ' b else ρ b) f = signE ρ f := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s q ih =>
      intro hs
      rw [← ih fun b hb => hs b (mem_insert_of_mem hb), ← signE_update (fun b => if b ∈ s then ρ' b else ρ b) a (ρ' a) f (hs a (mem_insert_self _ _))]
      congr 1
      funext b
      by_cases r : b = a
      · subst r; simp
      · rw [Function.update_of_ne r]; simp [Finset.mem_insert, r]
  rw [← H (univ.filter fun b => ρ b ≠ ρ' b) fun b hb => (h b).resolve_left (Finset.mem_filter.1 hb).2]
  congr 1
  funext b
  by_cases r : ρ b = ρ' b <;> simp [r]

/-- `X` does not see the sign at `b` if `a_b x_b = 0`. A step. -/
theorem fl_free {a x : W → ℝ} {b : W} (h : a b * x b = 0) (c : ℝ) (e : W → Bool) : |c + ∑ b', sg (fl b e b') * a b' * x b'| = |c + ∑ b', sg (e b') * a b' * x b'| := by
  congr 2
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases q : b' = b
  · subst q; rw [mul_assoc, h, mul_assoc, h, mul_zero, mul_zero]
  · rw [fl_ne q]

end signs

/-! ## Walls, refinements and coordinates -/

section fan

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

/-- `ν` is a tame form of the wall between the cells `G` and `G'`: it is `0` on the wall and positive on the rest of `G'`. -/
structure IsWallForm (F : Set (S → ℝ)) (v : S → W → EV n) (G G' : Finset W) (ν : S → EV n) : Prop where
  tame : CV F ν
  zero : ∀ y, ∀ w ∈ G, w ∈ G' → ν y ⬝ᵥ v y w = 0
  pos : ∀ y, ∀ w ∈ G', w ∉ G → 0 < ν y ⬝ᵥ v y w

/-- `x = x_R + ∑ x_b v_b` in the cell `G`: `x_R` is in the cone over the marked rays of `G`, and `x_b ≥ 0` are coordinates at unmarked rays of `G`. -/
structure IsSplit {J : Type} (v : S → W → EV n) (c : J → Finset W) (y : S) (G : Finset W) (xR : EV n) (b : W → ℝ) (x : EV n) : Prop where
  marked : ∃ r : W → ℝ, (∀ w, 0 ≤ r w) ∧ (∀ w, r w ≠ 0 → w ∈ G ∧ ∃ j, w ∈ c j) ∧ xR = ∑ w, r w • v y w
  nonneg : ∀ w, 0 ≤ b w
  unmarked : ∀ w, b w ≠ 0 → w ∈ G ∧ ∀ j, w ∉ c j
  eq : x = xR + ∑ w, b w • v y w

/-- A wall between `A` and `A'` is a wall between `A'` and `A`. A step. -/
theorem wl_symm {v : W → EV n} {A A' : Finset W} (h : Wl v C A A') : Wl v C A' A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, h3.symm, ?_⟩
  rw [show {w | w ∈ A' ∧ w ∈ A} = {w | w ∈ A ∧ w ∈ A'} from Set.ext fun w => and_comm]; exact h4

/-- **Each wall has a tame form.** Printed (Section 12.2): "For each wall `W` between `G` and `G'` fix a tame form `n_W` that is `0` on `W` and positive on the rest of `G'`."
Hand proof: at one `y0` the separating form of `G'` and `G` is `≥ 0` on `G'` and `0` exactly at the common rays. A facet form `m_f` of `G'` is `0` where it is `0`; both are forms of one hyperplane, so `m_f` is `0` exactly at the common rays. The table of `G'` does not depend on `y`, so this holds for all `y`, and `m_f` is tame.
Fidelity: existence of the choice that the paper fixes; for every class `F` of functions. -/
theorem exists_wallForm [Nonempty S] (T : TFan F v C) {G G' : Finset W} (h : ∀ y, Wl (v y) C G G') : ∃ ν : S → EV n, IsWallForm F v G G' ν := by
  obtain ⟨y⟩ := ‹Nonempty S›
  obtain ⟨hA, hA', ne, rk⟩ := wl_symm (h y)
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell G' hA
  obtain ⟨q, q0, hq, -⟩ := T.fac' y hA hA' ne
  have P := H.pol y
  obtain ⟨f, -, hf⟩ := up2 (fun f w => P.nn f w) (fun f w => H.tab y f w) (pol_span P) P.comp q0 fun w => by rw [dotProduct_comm]; exact (hq w.1 w.2).1
  have on : ∀ g : EV n, (∀ w ∈ G', w ∈ G → g ⬝ᵥ v y w = 0) → ∀ z ∈ Submodule.span ℝ (v y '' {w | w ∈ G' ∧ w ∈ G}), g ⬝ᵥ z = 0 := fun g hg z hz =>
    (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hg w hw.1 hw.2) : _ ≤ LinearMap.ker (vd g)) hz
  have f0 : m y f ≠ 0 := fun k => by obtain ⟨w, hw⟩ := (H.pol y).nz f; rw [k, zero_dotProduct] at hw; exact lt_irrefl _ hw
  have Zf : ∀ w : {w // w ∈ G'}, Z f w ↔ w.1 ∈ G := fun w => by
    refine ⟨fun k => ?_, fun k => hf w (by rw [dotProduct_comm]; exact (hq w.1 w.2).2.2 k)⟩
    obtain ⟨t, ht⟩ := two_on' rk f0 (on (m y f) fun w hw hw' => (H.tab y f ⟨w, hw⟩).2 (hf ⟨w, hw⟩ (by rw [dotProduct_comm]; exact (hq w hw).2.2 hw'))) (on q fun w hw hw' => (hq w hw).2.2 hw')
    exact (hq w.1 w.2).2.1 (by rw [ht, smul_dotProduct, (H.tab y f w).2 k, smul_zero])
  exact ⟨fun y => m y f, H.lr f, fun y w hw hw' => (H.tab y f ⟨w, hw'⟩).2 ((Zf ⟨w, hw'⟩).2 hw), fun y w hw hw' =>
    lt_of_le_of_ne ((H.pol y).nn f ⟨w, hw⟩) fun k => hw' ((Zf ⟨w, hw⟩).1 ((H.tab y f ⟨w, hw⟩).1 k.symm))⟩

/-- a form that is 0 on the span of the wall is a multiple of the wall form -/
theorem bend_exists {U : Submodule ℝ (EV n)} (rk : finrank ℝ U + 1 = n) {ν g : EV n} {X : Type} {x : X → EV n} {I : Set X} (hU : U = Submodule.span ℝ (x '' I)) (ν0 : ν ≠ 0) (h1 : ∀ i ∈ I, ν ⬝ᵥ x i = 0) {X' : Type} {x' : X' → EV n} {I' : Set X'} (hU' : U = Submodule.span ℝ (x' '' I')) (h2 : ∀ i ∈ I', g ⬝ᵥ x' i = 0) : ∃ κ : ℝ, g = κ • ν := by
  refine two_on' rk ν0 (fun z hz => ?_) fun z hz => ?_
  · rw [hU] at hz; exact (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h1 i hi) : _ ≤ LinearMap.ker (vd ν)) hz
  · rw [hU'] at hz; exact (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h2 i hi) : _ ≤ LinearMap.ker (vd g)) hz

/-- one of two different cells has a ray that is not a ray of the other -/
theorem exists_off (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (ne : A ≠ A') : ∃ w ∈ A', w ∉ A := by
  obtain ⟨q, -, hq, w, hw, p⟩ := T.fac' y hA' hA ne.symm
  exact ⟨w, hw, fun k => p.ne' ((hq w hw).2.2 k)⟩

/-- **The other order of the two cells.** Printed (Section 12.2): "The bend `κ_W(f)` is defined by `f_{G'} - f_G = κ_W(f) n_W`. It does not depend on the order of `G` and `G'` if `-n_W` is used for the other order."
Hand proof: `G` and `G'` are on two sides of the wall, so `-ν ≥ 0` on `G`. The separating form of `G` and `G'` is a multiple of `ν`, and it is not `0` at the rays of `G` off the wall, so `-ν > 0` there. The equation for the other order is the first one times `-1`.
Fidelity: the first part says that `-n_W` is a wall form for the other order, the second that the same number `κ` is the bend. -/
theorem wallForm_neg (hF : FunCls F) (T : TFan F v C) {G G' : Finset W} (h : ∀ y, Wl (v y) C G G') {ν : S → EV n} (hν : IsWallForm F v G G' ν) :
    IsWallForm F v G' G (fun y => -ν y) ∧ ∀ (y : S) (f f' : EV n) (κ : ℝ), f' - f = κ • ν y ↔ f - f' = κ • -ν y := by
  refine ⟨⟨fun i => ?_, fun y w hw hw' => by rw [neg_dotProduct, hν.zero y w hw' hw, neg_zero], fun y w hw hw' => ?_⟩, fun y f f' κ => ?_⟩
  · have := CV.smul hF (hF.con (-1) isAlgebraic_one.neg) hν.tame i
    simpa only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_one_mul] using this
  · obtain ⟨hA', hA, ne, rk⟩ := wl_symm (h y)
    obtain ⟨u, hu, hu'⟩ := exists_off T y hA hA' ne.symm
    have ν0 : ν y ≠ 0 := fun k => by have := hν.pos y u hu hu'; rw [k, zero_dotProduct] at this; exact lt_irrefl _ this
    have le := T.opp y hA' hA rk ν0 (fun b hb => by
      by_cases k : b ∈ G
      · exact ⟨(hν.zero y b k hb).ge, fun _ => k, fun _ => hν.zero y b k hb⟩
      · have := hν.pos y b hb k; exact ⟨this.le, fun q => absurd q this.ne', fun q => absurd q k⟩) hw
    obtain ⟨q, -, hq, -⟩ := T.fac' y hA hA' ne.symm
    obtain ⟨t, ht⟩ := bend_exists (g := q) (h y).2.2.2 rfl ν0 (fun i hi => hν.zero y i hi.1 hi.2) rfl fun i hi => (hq i hi.1).2.2 hi.2
    rw [neg_dotProduct]
    refine neg_pos.2 (lt_of_le_of_ne le fun k => hw' ((hq w hw).2.1 ?_))
    rw [ht, smul_dotProduct, k, smul_zero]
  · rw [smul_neg, ← neg_sub f f', neg_eq_iff_eq_neg]

variable {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} {π : Finset W' → Finset W}

/-- the new cells in an old cell cover it -/
theorem cover (T : TFan F v C) (T' : TFan F v' C') (R : Rf v C v' C' π) (y : S) {G : Finset W} (hG : G ∈ C) {z : EV n} (hz : InS (v y) G z) : ∃ B ∈ C', π B = G ∧ InS (v' y) B z := by
  classical
  by_contra no
  push Not at no
  let i0 : EV n := ∑ w ∈ G, v y w
  have hi : InS (v y) G i0 := InS.sum _ fun w hw => InS.ray hw
  -- a point inside G is in no other old cell
  have only : ∀ e : ℝ, 0 < e → ∀ G' ∈ C, InS (v y) G' (z + e • i0) → G' = G := fun e e0 G' hG' h => by
    by_contra ne
    obtain ⟨q, -, hq, w, hw, p⟩ := T.fac' y hG hG' (Ne.symm ne)
    have h1 : 0 ≤ q ⬝ᵥ z := hz.dot fun w hw => (hq w hw).1
    have h2 : 0 < q ⬝ᵥ i0 := by
      show 0 < q ⬝ᵥ ∑ w ∈ G, v y w
      rw [dotProduct_sum]; exact Finset.sum_pos' (fun w hw => (hq w hw).1) ⟨w, hw, p⟩
    have h3 := (T.ftf y G hG G' hG' _ (hz.add (hi.smul e0.le)) h).dot (q := -q) fun w hw => by
      rw [neg_dotProduct, (hq w (Finset.mem_inter.1 hw).1).2.2 (Finset.mem_inter.1 hw).2, neg_zero]
    rw [neg_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at h3
    have := mul_pos e0 h2
    linarith
  -- a form that is negative at z, for each new cell in G
  have neg : ∀ B : {B // B ∈ C' ∧ π B = G}, ∃ m : EV n, (∀ w ∈ B.1, 0 ≤ m ⬝ᵥ v' y w) ∧ m ⬝ᵥ z < 0 := fun B => by
    obtain ⟨Φ, _, m, Z, H⟩ := T'.cell B.1 B.2.1
    by_contra k
    push Not at k
    exact no B.1 B.2.1 B.2.2 (InS.sub.2 ((H.pol y).comp z fun f => k (m y f) fun w hw => (H.pol y).nn f ⟨w, hw⟩))
  choose m m1 m2 using neg
  obtain ⟨t, t0, ht⟩ := fin_small (ι := {B // B ∈ C' ∧ π B = G}) (a := fun B => -(m B ⬝ᵥ z) / 2) (b := fun B => m B ⬝ᵥ i0) fun B => by have := m2 B; linarith
  obtain ⟨B, hB, h⟩ := T'.cov y (z + t • i0)
  have e := only t t0 _ (R B hB).1 (R.up hB h)
  have h1 := h.dot (m1 ⟨B, hB, e⟩)
  have h2 := ht ⟨B, hB, e⟩
  have h3 := m2 ⟨B, hB, e⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  linarith

/-- **The smallest old cone of a new cone has one name.** Printed (Section 12.2): "A refinement of a fan with one table is a fan with one table such that each new cone lies in an old cone, and the smallest old cone that contains it has the same name for all `y`."
Here `B` is the list of the rays of a new cone and `D`, an intersection of old cells, is the list of the rays of the smallest old cone.
Hand proof: the new cells in an old cell `G` cover `G`: a point of `G`, moved a little to the inside of `G`, is in no other old cell, and there are finitely many closed new cells. So a new ray `w` lies in `G` at `y` exactly if `w` is a ray of a new cell in `G`, and this does not see `y`. Then the old cells that contain the new cone are the same for all `y`, and by uniqueness of supports the cone over their common rays contains it.
Fidelity: the printed clause, for each refinement whose cells lie in named old cells. A cone of the old fan is given as an intersection of cells. -/
theorem smallest_cone (T : TFan F v C) (T' : TFan F v' C') (R : Rf v C v' C' π) (y0 : S) {A' : Finset W'} (hA' : A' ∈ C') {B : Finset W'} (hB : B ⊆ A') :
    ∃ (𝒯 : Finset (Finset W)) (D : Finset W), 𝒯 ⊆ C ∧ π A' ∈ 𝒯 ∧ (∀ w, w ∈ D ↔ ∀ G ∈ 𝒯, w ∈ G) ∧ ∀ y, (∀ w' ∈ B, InS (v y) D (v' y w')) ∧ ∀ G ∈ C, (∀ w' ∈ B, InS (v y) G (v' y w')) ↔ G ∈ 𝒯 := by
  classical
  have mv : ∀ y y', ∀ w' ∈ B, ∀ G ∈ C, InS (v y) G (v' y w') → InS (v y') G (v' y' w') := fun y y' w' hw G hG h => by
    obtain ⟨B1, h1, e, h2⟩ := cover T T' R y hG h
    have := (R B1 h1).2 y' w' (T'.mem_of y hA' h1 (hB hw) h2)
    rwa [e] at this
  let 𝒯 : Finset (Finset W) := C.filter fun G => ∀ w' ∈ B, InS (v y0) G (v' y0 w')
  have m𝒯 : ∀ {G}, G ∈ 𝒯 ↔ G ∈ C ∧ ∀ w' ∈ B, InS (v y0) G (v' y0 w') := fun {G} => Finset.mem_filter
  let D : Finset W := univ.filter fun w => ∀ G ∈ 𝒯, w ∈ G
  have mD : ∀ w, w ∈ D ↔ ∀ G ∈ 𝒯, w ∈ G := fun w => by simp [D]
  refine ⟨𝒯, D, Finset.filter_subset _ _, m𝒯.2 ⟨(R A' hA').1, fun w' hw => (R A' hA').2 y0 w' (hB hw)⟩, mD, fun y => ⟨fun w' hw => ?_, fun G hG => ⟨fun h => m𝒯.2 ⟨hG, fun w' hw => mv y y0 w' hw G hG (h w' hw)⟩, fun h w' hw => mv y0 y w' hw G hG ((m𝒯.1 h).2 w' hw)⟩⟩⟩
  obtain ⟨b, b0, bA, e⟩ := (R A' hA').2 y w' (hB hw)
  refine ⟨b, b0, fun w k => (mD w).2 fun G hG => ?_, e⟩
  exact T.supp y (R A' hA').1 (m𝒯.1 hG).1 b0 bA (e ▸ mv y0 y w' hw G (m𝒯.1 hG).1 ((m𝒯.1 hG).2 w' hw)) w k

end fan

/-! ## The step -/

section step

variable {S : Type} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

/-- The numbers `a_b`: `|λ_b|` at a ray of fixed sign, `(λ_b² + δ²)^{1/2}` at the other rays. The class `any` marks the rays that are not of fixed sign. -/
noncomputable def amp (τ : W → Cl) (lam : S → W → ℝ) (δ : S → ℝ) (y : S) (b : W) : ℝ := match τ b with
  | .any => Real.sqrt (lam y b ^ 2 + δ y ^ 2)
  | _ => |lam y b|

/-- **What Step 12.e says** for the fan `(v, C)` with the marked cells `c`, the tame functions `F` and the wall forms `nW`. The parts (i) to (iv) are marked. -/
def AverageStep (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (nW : Finset W → Finset W → S → EV n) : Prop :=
  -- one tame `μ_W ≥ 0` for each wall, chosen before `λ`, the rays of fixed sign and `δ`; it does not see the order of the two cells
  ∃ μ : Finset W → Finset W → S → ℝ, (∀ G G', μ G G' ∈ F ∧ (∀ y, 0 ≤ μ G G' y) ∧ μ G G' = μ G' G) ∧
  -- `p` gives the linear forms of `λ`, `lam` its values at the rays, `τ` the rays of fixed sign
  ∀ (p : S → Finset W → EV n) (lam : S → W → ℝ) (τ : W → Cl) (δ : S → ℝ), PLf F v C p → Vl v C p lam → Kl τ lam → Mc τ c → δ ∈ F → (∀ y, 0 < δ y) →
  ∃ Mf : S → EV n → ℝ,
    -- (i) `M` is well defined: each `x` has such coordinates, and each choice of a cell and of coordinates gives the same number
    (∀ y x, ∃ G ∈ C, ∃ xR b, IsSplit v c y G xR b x) ∧
    (∀ y, ∀ G ∈ C, ∀ xR b x, IsSplit v c y G xR b x →
      Mf y x = meanAbs (lam y) (amp τ lam δ y) (p y G ⬝ᵥ xR) b ∧ |p y G ⬝ᵥ x| ≤ Mf y x ∧ Mf y x ≤ |p y G ⬝ᵥ x| + δ y * ∑ w, b w) ∧
    (∀ y j x, InS (v y) (c j) x → Mf y x = |p y (c j) ⬝ᵥ x|) ∧
    (∀ y, ∀ G ∈ C, ∀ w ∈ G, τ w ≠ .any → Mf y (v y w) = |lam y w|) ∧
    -- (ii) the refinement
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (mM : S → Finset W' → EV n),
      TFan F v' C' ∧ Rf v C v' C' π ∧
      (∀ A' ∈ C', ∀ B ⊆ A', ∃ (𝒯 : Finset (Finset W)) (D : Finset W), 𝒯 ⊆ C ∧ π A' ∈ 𝒯 ∧ (∀ w, w ∈ D ↔ ∀ G ∈ 𝒯, w ∈ G) ∧
        ∀ y, (∀ w' ∈ B, InS (v y) D (v' y w')) ∧ ∀ G ∈ C, (∀ w' ∈ B, InS (v y) G (v' y w')) ↔ G ∈ 𝒯) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' mM ∧ (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → Mf y x = mM y A' ⬝ᵥ x) ∧
      -- (ii) a positive bend at each new wall inside an old cell, for each form `ν` of this wall
      (∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ ν : EV n, (∀ w ∈ A, w ∈ A' → ν ⬝ᵥ v' y w = 0) → (∀ w ∈ A', w ∉ A → 0 < ν ⬝ᵥ v' y w) →
        ∃ κ : ℝ, 0 < κ ∧ mM y A' - mM y A = κ • ν) ∧
      -- (iii) the bend `κM` of `M` at a piece of the old wall `W` between `π A` and `π A'`; `κl` is the bend of `λ` at `W`
      (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' → (∀ y', Wl (v y') C (π A) (π A')) ∧
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, ∃ κM κl : ℝ, mM y A' - mM y A = κM • nW (π A) (π A') y ∧ p y (π A') - p y (π A) = κl • nW (π A) (π A') y ∧
          t * κl - μ (π A) (π A') y * δ y ≤ κM) ∧
      -- (iv) `D` is the list of the rays of an old cone that contains `x`, for example of the smallest one
      ∀ y, ∀ A' ∈ C', ∀ D ⊆ π A', (∀ w ∈ D, τ w ≠ .any) → ∀ x, InS (v' y) A' x → InS (v y) D x →
        (0 < p y (π A') ⬝ᵥ x → mM y A' = p y (π A')) ∧ (p y (π A') ⬝ᵥ x < 0 → mM y A' = -p y (π A'))

variable {F : Set (S → ℝ)} {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {nW : Finset W → Finset W → S → EV n}

/-- The numbers `a_b` of the library are those of the paper at each ray of a cell. A step. -/
theorem az_amp {p : S → Finset W → EV n} {lam : S → W → ℝ} {τ : W → Cl} {δ : S → ℝ} (kl : Kl τ lam) {G : Finset W} (hG : G ∈ C) {w : W} (hw : w ∈ G) (y : S) : az C lam τ δ y w = amp τ lam δ y w := by
  unfold az amp
  rw [tz_eq hG hw, lz_eq hG hw]
  have := kl w
  cases q : τ w <;> rw [q] at this <;> dsimp only at this ⊢
  · rw [abs_of_pos (this y)]
  · rw [abs_of_neg (this y)]
  · rw [this y, abs_zero]

/-- **Step 12.e for a class of functions.** Printed: (i) to (iv) of Step 12.e, see the first comment.
Hand proof: (a) to (e) of the first comment.
Fidelity: the printed step with any class `F` of functions on any non-empty set `S` in place of the tame functions; `F` has the algebraic constants and is closed under sums, products, inverses of functions without zeros and roots of positive functions. Hypotheses: `T` a fan with one table, `K` the marked cells, pairwise without a common ray, `Q` the fan is relatively simplicial, `hn` the forms `n_W`. -/
theorem averageStep_of_class [Nonempty S] [Fintype J] (hF : FunCls F) (T : TFan F v C) (K : Mrk C c) (Q : CSi v C c)
    (hn : ∀ G G', (∀ y, Wl (v y) C G G') → IsWallForm F v G G' (nW G G')) : AverageStep F v C c nW := by
  classical
  obtain ⟨d, d1, d2⟩ := duals hF T Q
  -- the numbers μ
  let Pw : Finset W → Finset W → Prop := fun G G' => (∀ y, Wl (v y) C G G') ∧ ∃ w ∈ G', w ∉ G
  let s : Finset W → W → S → ℝ := fun G w y => ∑ u, (1 + (d G u y ⬝ᵥ v y w) * (d G u y ⬝ᵥ v y w))
  have s0 : ∀ G w y, 0 ≤ s G w y := fun G w y => Finset.sum_nonneg fun u _ => add_nonneg zero_le_one (mul_self_nonneg _)
  let μ1 : Finset W → Finset W → S → ℝ := fun G G' => if h : Pw G G' then fun y => s G h.2.choose y * (nW G G' y ⬝ᵥ v y h.2.choose)⁻¹ else fun _ => 0
  have μe : ∀ {G G'} (h : Pw G G'), μ1 G G' = fun y => s G h.2.choose y * (nW G G' y ⬝ᵥ v y h.2.choose)⁻¹ := fun h => dite_eq_left h
  have μp : ∀ {G G'} (h : Pw G G') y, 0 < nW G G' y ⬝ᵥ v y h.2.choose := fun {G G'} h y => (hn G G' h.1).pos y _ h.2.choose_spec.1 h.2.choose_spec.2
  have μ0 : ∀ G G' y, 0 ≤ μ1 G G' y := fun G G' y => by
    by_cases h : Pw G G'
    · rw [μe h]; exact mul_nonneg (s0 _ _ _) (inv_pos.2 (μp h y)).le
    · show 0 ≤ (if h : Pw G G' then _ else fun _ => (0 : ℝ)) y; rw [dite_eq_right h]
  have μF : ∀ G G', μ1 G G' ∈ F := fun G G' => by
    by_cases h : Pw G G'
    · obtain ⟨y0⟩ := ‹Nonempty S›
      have x1 := T.xF (h.1 y0).2.1 h.2.choose_spec.1
      rw [μe h]
      exact hF.mul _ (cls_sum hF univ _ fun u _ => hF.add _ (cls_one hF) _ (hF.mul _ ((d1 G u).dot hF x1) _ ((d1 G u).dot hF x1))) _ (hF.inv _ ((hn G G' h.1).tame.dot hF x1) fun y => (μp h y).ne')
    · show (if h : Pw G G' then _ else fun _ => (0 : ℝ)) ∈ F; rw [dite_eq_right h]; exact cls_zero hF
  refine ⟨fun G G' y => μ1 G G' y + μ1 G' G y, fun G G' => ⟨hF.add _ (μF _ _) _ (μF _ _), fun y => add_nonneg (μ0 _ _ _) (μ0 _ _ _), funext fun y => add_comm _ _⟩, ?_⟩
  intro p lam τ δ P V kl m δF δ0
  have D := dat_of hF T K Q P V kl m δF δ0
  obtain ⟨W1, _, _, v1, C1, π1, ι1, mM, T1, R1, K1, PM, M1, M2, M3, M4, M5⟩ := absFan S F hF n W J v C c p (lz C lam) (az C lam τ δ) (tz C τ) D.T D.K D.Q D.P D.V D.k D.m D.lF D.aF D.pat
  let Mf : S → EV n → ℝ := fun y x => mM y (T1.cov y x).choose ⬝ᵥ x
  have Mc1 : ∀ y, ∀ B ∈ C1, ∀ x, InS (v1 y) B x → Mf y x = mM y B ⬝ᵥ x := fun y B hB x hx => PM.agr T1 y (T1.cov y x).choose_spec.1 hB (T1.cov y x).choose_spec.2 hx
  -- `M` in the coordinates of any cell
  have core : ∀ y, ∀ G ∈ C, ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ G) →
      Mf y (∑ w, b w • v y w) = M (lz C lam y) (az C lam τ δ y) 0 b ∧ p y G ⬝ᵥ (∑ w, b w • v y w) = 0 + ∑ w, lz C lam y w * b w := fun y G hG b b0 bG => by
    obtain ⟨B, hB, hx⟩ := T1.cov y (∑ w, b w • v y w)
    refine ⟨by rw [Mc1 y B hB _ hx]; exact M1 y B hB _ b hx b0 (T.supp y hG (R1 B hB).1 b0 bG (R1.up hB hx)) rfl, ?_⟩
    rw [dotProduct_sum, zero_add]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases k : b w = 0
    · rw [k, zero_smul, dotProduct_zero, mul_zero]
    · rw [dotProduct_smul, smul_eq_mul, mul_comm]; congr 1; exact D.V y _ hG w (bG w k)
  have bds : ∀ y, ∀ G ∈ C, ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ G) →
      |p y G ⬝ᵥ (∑ w, b w • v y w)| ≤ Mf y (∑ w, b w • v y w) ∧ Mf y (∑ w, b w • v y w) ≤ |p y G ⬝ᵥ (∑ w, b w • v y w)| + ∑ w, b w * Real.sqrt (az C lam τ δ y w ^ 2 - lz C lam y w ^ 2) := fun y G hG b b0 bG => by
    obtain ⟨e1, e2⟩ := core y G hG b b0 bG
    rw [e1, e2]; exact ⟨M_ge (D.pat y).adm 0 b, M_le (D.pat y).adm 0 b0⟩
  have fix : ∀ y, ∀ G ∈ C, ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → (∀ w, b w ≠ 0 → w ∈ G ∧ τ w ≠ .any) → Mf y (∑ w, b w • v y w) = |p y G ⬝ᵥ (∑ w, b w • v y w)| := fun y G hG b b0 bG => by
    obtain ⟨h1, h2⟩ := bds y G hG b b0 fun w k => (bG w k).1
    refine le_antisymm (h2.trans (le_of_eq ?_)) h1
    refine (congrArg _ (Finset.sum_eq_zero fun w _ => ?_)).trans (add_zero _)
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · rw [az_sure y (by rw [tz_eq hG (bG w k).1]; exact (bG w k).2), mul_zero]
  have mkd : ∀ j, ∀ w ∈ c j, τ w ≠ .any := fun j w hw q => by
    rcases m j with r | r <;> rcases r w hw with r | r <;> rw [q] at r <;> exact absurd r (by simp)
  refine ⟨Mf, fun y x => ?_, fun y G hG xR b x h => ?_, fun y j x hx => ?_, fun y G hG w hw sr => ?_, W1, inferInstance, inferInstance, v1, C1, π1, ι1, mM, T1, R1, fun A' hA' B hB => smallest_cone T T1 R1 (Classical.arbitrary S) hA' hB, K1, PM, Mc1, fun y A A' hW e ν ν0 ν1 => ?_, fun y A A' hW ne => ?_, fun y A' hA' E hE sr x hx hxE => ?_⟩
  · -- coordinates exist
    obtain ⟨G, hG, b, b0, bG, rfl⟩ := T.cov y x
    refine ⟨G, hG, ∑ w, (if ∃ j, w ∈ c j then b w else 0) • v y w, fun w => if ∃ j, w ∈ c j then 0 else b w, ⟨⟨_, fun w => ?_, fun w k => ?_, rfl⟩, fun w => ?_, fun w k => ?_, ?_⟩⟩
    · split_ifs; exacts [b0 w, le_rfl]
    · by_cases q : ∃ j, w ∈ c j
      · rw [ite_eq_left q] at k; exact ⟨bG w k, q⟩
      · rw [ite_eq_right q] at k; exact absurd rfl k
    · split_ifs; exacts [le_rfl, b0 w]
    · by_cases q : ∃ j, w ∈ c j
      · exact absurd (ite_eq_left q) k
      · exact ⟨bG w (by rwa [ite_eq_right q] at k), fun j hj => q ⟨j, hj⟩⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases q : ∃ j, w ∈ c j
      · rw [ite_eq_left q, ite_eq_left q, zero_smul, add_zero]
      · rw [ite_eq_right q, ite_eq_right q, zero_smul, zero_add]
  · -- (i), the formula and the two bounds
    obtain ⟨⟨r, r0, rG, rfl⟩, b0, bG, rfl⟩ := h
    have ex : ∑ w, r w • v y w + ∑ w, b w • v y w = ∑ w, (r w + b w) • v y w := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => (add_smul _ _ _).symm
    have B0 : ∀ w, 0 ≤ r w + b w := fun w => add_nonneg (r0 w) (b0 w)
    have BG : ∀ w, r w + b w ≠ 0 → w ∈ G := fun w k => by
      by_cases q : r w = 0
      · exact (bG w fun q' => k (by rw [q, q', add_zero])).1
      · exact (rG w q).1
    have ra : ∀ w, r w ≠ 0 → tz C τ w ≠ .any := fun w k => by
      obtain ⟨h1, j, hj⟩ := rG w k; rw [tz_eq hG h1]; exact mkd j w hj
    rw [ex]
    obtain ⟨h1, h2⟩ := bds y G hG _ B0 BG
    refine ⟨?_, h1, h2.trans (add_le_add_right ?_ _)⟩
    · rw [(core y G hG _ B0 BG).1]
      have er : p y G ⬝ᵥ (∑ w, r w • v y w) = ∑ w, lz C lam y w * r w := by
        rw [(core y G hG r r0 fun w k => (rG w k).1).2, zero_add]
      -- the marked part has no random sign
      have s1 : M (lz C lam y) (az C lam τ δ y) 0 (fun w => r w + b w) = Ex (lz C lam y) (az C lam τ δ y) fun e => |p y G ⬝ᵥ (∑ w, r w • v y w) + ∑ w, sg (e w) * az C lam τ δ y w * b w| := by
        have E : ∀ e, 0 < pr (lz C lam y) (az C lam τ δ y) e → |PT4.Ca.X (az C lam τ δ y) e 0 (fun w => r w + b w)| = |p y G ⬝ᵥ (∑ w, r w • v y w) + ∑ w, sg (e w) * az C lam τ δ y w * b w| := fun e he => by
          have ok := ((D.pat y).ok e).1 he
          unfold PT4.Ca.X
          rw [er, zero_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add]; congr 1
          by_cases k : r w = 0
          · rw [k, mul_zero, mul_zero]
          · rw [← D.ck y w ok, D.cl y w e (ra w k)]
        exact le_antisymm (ex_mono (D.pat y).adm fun e he => (E e he).le) (ex_mono (D.pat y).adm fun e he => (E e he).ge)
      rw [s1, ← signE_eq]
      unfold meanAbs
      have aa : ∀ w, az C lam τ δ y w * b w = amp τ lam δ y w * b w := fun w => by
        by_cases k : b w = 0
        · rw [k, mul_zero, mul_zero]
        · rw [az_amp (p := p) kl hG (bG w k).1]
      have fe : (fun e : W → Bool => |p y G ⬝ᵥ (∑ w, r w • v y w) + ∑ w, sg (e w) * az C lam τ δ y w * b w|) = fun e => |p y G ⬝ᵥ (∑ w, r w • v y w) + ∑ w, sg (e w) * amp τ lam δ y w * b w| := funext fun e => by
        congr 2; exact Finset.sum_congr rfl fun w _ => by rw [mul_assoc, aa, mul_assoc]
      rw [fe]
      refine signE_congr fun w => ?_
      by_cases k : amp τ lam δ y w * b w = 0
      · exact .inr fun e => fl_free k _ e
      · have hw := (bG w (right_ne_zero_of_mul k)).1
        left
        unfold signMean
        rw [ite_eq_right (left_ne_zero_of_mul k), az_amp (p := p) kl hG hw, lz_eq hG hw]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases q : tz C τ w = .any
      · have : r w = 0 := by by_contra k; exact ra w k q
        rw [az_any δ0 y q, this, zero_add, mul_comm]
      · rw [az_sure y q, mul_zero]; exact mul_nonneg (δ0 y).le (b0 w)
  · obtain ⟨b, b0, bG, rfl⟩ := hx
    exact fix y _ (K.1 j) b b0 fun w k => ⟨bG w k, mkd j w (bG w k)⟩
  · have ss : ∑ u, (Pi.single w (1 : ℝ) : W → ℝ) u • v y u = v y w := by
      rw [Finset.sum_eq_single w (fun w' _ q => by rw [Pi.single_eq_of_ne q, zero_smul]) fun q => absurd (mem_univ w) q, Pi.single_eq_same, one_smul]
    have := fix y G hG (Pi.single w 1) (fun u => by by_cases q : u = w <;> [(subst q; simp); simp [q]]) fun u q => by
      have : u = w := by by_contra k; exact q (Pi.single_eq_of_ne k _)
      rw [this]; exact ⟨hw, sr⟩
    rw [ss, V y G hG w hw] at this; exact this
  · -- (ii), the bends inside an old cell
    obtain ⟨w, hw, hw'⟩ := exists_off T1 y hW.1 hW.2.1 hW.2.2.1
    have p1 := ν1 w hw hw'
    obtain ⟨κ, hκ⟩ := bend_exists (g := mM y A' - mM y A) hW.2.2.2 rfl (fun k => by rw [k, zero_dotProduct] at p1; exact lt_irrefl _ p1) (fun i hi => ν0 i hi.1 hi.2) rfl fun i hi => by
      rw [sub_dotProduct, PM.ag y A hW.1 A' hW.2.1 i hi.1 hi.2, sub_self]
    refine ⟨κ, ?_, hκ⟩
    have p2 := M3 y A A' hW e w hw hw'
    unfold Jp at p2
    rw [hκ, smul_dotProduct, smul_eq_mul] at p2
    exact pos_of_mul_pos_left p2 p1.le
  · -- (iii)
    obtain ⟨W0, sp⟩ := R1.wall T hW ne
    have Wa : ∀ y', Wl (v y') C (π1 A) (π1 A') := fun y' => W0.all T y'
    have h : Pw (π1 A) (π1 A') := ⟨Wa, exists_off T y W0.1 W0.2.1 ne⟩
    have p1 := μp h y
    obtain ⟨hw, hw'⟩ := h.2.choose_spec
    have wf := hn _ _ Wa
    have ν0 : nW (π1 A) (π1 A') y ≠ 0 := fun k => by rw [k, zero_dotProduct] at p1; exact lt_irrefl _ p1
    obtain ⟨κM, hM⟩ := bend_exists (g := mM y A' - mM y A) W0.2.2.2 rfl ν0 (fun i hi => wf.zero y i hi.1 hi.2) sp.symm fun i hi => by
      rw [sub_dotProduct, PM.ag y A hW.1 A' hW.2.1 i hi.1 hi.2, sub_self]
    obtain ⟨κl, hl⟩ := bend_exists (g := p y (π1 A') - p y (π1 A)) W0.2.2.2 rfl ν0 (fun i hi => wf.zero y i hi.1 hi.2) rfl fun i hi => by
      rw [sub_dotProduct, P.ag y _ W0.1 _ W0.2.1 i hi.1 hi.2, sub_self]
    obtain ⟨t, t1, ht⟩ := M4 y A A' hW ne
    refine ⟨Wa, t, abs_le.1 t1, κM, κl, hM, hl, ?_⟩
    obtain ⟨E, EA, eE⟩ := T.rep y W0.1 (v y h.2.choose)
    have u1 := ht _ hw hw' E EA eE
    have u2 : ∑ u, |E u| * Real.sqrt (az C lam τ δ y u ^ 2 - lz C lam y u ^ 2) ≤ δ y * s (π1 A) h.2.choose y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have r1 : 0 ≤ 1 + (d (π1 A) u y ⬝ᵥ v y h.2.choose) * (d (π1 A) u y ⬝ᵥ v y h.2.choose) := add_nonneg zero_le_one (mul_self_nonneg _)
      by_cases q : tz C τ u = .any
      · rw [az_any δ0 y q, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (δ0 y).le
        by_cases k : E u = 0
        · rw [k, abs_zero]; exact r1
        · have := dual_co (d2 _ W0.1 u (EA u k) (fun j => D.um q j) y) EA
          rw [← eE] at this; rw [this, ← abs_mul_abs_self]; nlinarith [sq_nonneg (|E u| - 1), abs_nonneg (E u)]
      · rw [az_sure y q, mul_zero]; exact mul_nonneg (δ0 y).le r1
    unfold Jp at u1
    rw [hM, hl, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at u1
    have u3 := μ0 (π1 A') (π1 A) y
    have u4 : μ1 (π1 A) (π1 A') y * (nW (π1 A) (π1 A') y ⬝ᵥ v y h.2.choose) = s (π1 A) h.2.choose y := by
      rw [μe h]; dsimp only; rw [mul_assoc, inv_mul_cancel₀ p1.ne', mul_one]
    show t * κl - (μ1 (π1 A) (π1 A') y + μ1 (π1 A') (π1 A) y) * δ y ≤ κM
    have u5 := mul_nonneg u3 (δ0 y).le
    have u6 : (t * κl - μ1 (π1 A) (π1 A') y * δ y) * (nW (π1 A) (π1 A') y ⬝ᵥ v y h.2.choose) ≤ κM * (nW (π1 A) (π1 A') y ⬝ᵥ v y h.2.choose) := by
      rw [← u4] at u2; linarith
    have u7 := le_of_mul_le_mul_right u6 p1
    linarith
  · -- (iv)
    obtain ⟨b, b0, bE, rfl⟩ := hxE
    exact M5 y A' hA' b b0 (fun w k => ⟨hE (bE w k), by rw [tz_eq (R1 A' hA').1 (hE (bE w k))]; exact sr w (bE w k)⟩) hx

open MarkedFacets.Challenge (IsSemialgebraic SemialgebraicFunctions)

/-- **Step 12.e, an average of absolute values.** Printed: "(i) `M` is a well-defined function on `V`, `|λ(x)| ≤ M(x) ≤ |λ(x)| + δ ∑_b x_b`, and `M = |λ|` on the marked cells and at the rays of fixed sign. (ii) There is a refinement of `Σ` that has the `C_j` as cells, on which `M` is piecewise linear, with positive bends at all walls that do not lie in walls of `Σ`. (iii) For each wall `W` of `Σ` there is a tame `μ_W ≥ 0`, which does not depend on `δ` and `λ`, such that at each piece of `W` and for each `y` there is `t ∈ [-1,1]` with `κ(M) ≥ t κ_W(λ) - μ_W δ`. (iv) Let all rays of the smallest cone of `Σ` that contains `x` be of fixed sign, and `λ(x) ≠ 0`. On each cell of the refinement that contains `x` we have `M = λ` if `λ(x) > 0`, and `M = -λ` if `λ(x) < 0`."
Hand proof: `averageStep_of_class` for the class of the tame functions (`semialgebraic_cls`).
Fidelity: all four parts, over any non-empty semialgebraic set `S`, closed or not; the differences in form are listed in the first comment. The conclusion is written out in `AverageStep`. -/
theorem average_of_absolute_values {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : IsSemialgebraic S) (ne : S.Nonempty) [Fintype J] {v : S → W → EV n} {nW : Finset W → Finset W → S → EV n}
    (T : TFan (SemialgebraicFunctions S) v C) (K : Mrk C c) (Q : CSi v C c)
    (hn : ∀ G G', (∀ y, Wl (v y) C G G') → IsWallForm (SemialgebraicFunctions S) v G G' (nW G G')) : AverageStep (SemialgebraicFunctions S) v C c nW :=
  have : Nonempty S := ne.to_subtype
  averageStep_of_class (MarkedFacets.Marked.EveryDimension.semialgebraic_cls hS) T K Q hn

end step

end MarkedFacets.Average
