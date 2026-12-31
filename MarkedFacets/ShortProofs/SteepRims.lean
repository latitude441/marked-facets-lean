/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SteepCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. The steep caps of a pin are Y_i = Ξ - 2c_i ξ + Δ_i(ζ), i = 0, …, r + 1, where ξ = K(x - x_0), Ξ = K²(X - 2x_0 x + x_0²), ζ = (z, Z, s), and
Δ_i is affine with Δ_i(ζ_0) = 0. At the cells Ξ = ξ², and Y_i = (ξ - c_i)² - β_i with a bracket β_i that depends on the place ζ only. (a) At the rim
cells of Y_i all other Y_l are positive. (b) An element of ℱ_r that is 0 at the rim cells of Y_i is a multiple of Y_i. (c) After a small change of the
start values the numbers ξ_(i,k), 1 ≤ k ≤ r + 3, are rational, and if they are fixed, c_i, Δ_i and ξ_(i,-) are regular functions of the height Z_0.
(d) The functions v, v', Y_0, …, Y_(r+1) are independent, for two independent functions v, v' of (x, X) that are 0 at pt(x_0). (e) There is H_0, given
by r and ρ only, such that where some element of ℬ or some Y_i is not positive, |x|, |z| < H_0 and X, Z < H_0².

(a) Over a rim place all the brackets are in (1/2, 2). So the zeros of Y_i are within √2 of c_i. The intervals of this radius about the c_i are
disjoint, and Y_l is positive outside its own interval.

(b) The rim places ζ_1, …, ζ_(r+3) are three points of a parabola at the level 0 and one point at each unit level. They are an affine basis of the
space of the ζ. Let a function be 0 on the rim of Y_i, and subtract the multiple of Y_i that removes the term with Ξ. Over the place ζ_1 there are two
rim cells with different ξ. So the term with ξ is 0 also. What is left is an affine function of ζ that is 0 at an affine basis, so it is 0.

(d) Take a linear relation. The gradients of the Δ_i in the coordinates (Z, z, s) are a basis, because the matrix is triangular in this order after
subtracting the first row. The functions v, v' have no terms in these coordinates. So the factors of all Y_i are 0, and v, v' are independent.

(c) Let L(f) be the value at ζ_0 of the affine function that interpolates f at the r + 3 places. Fix i and write t_k = ξ_(i,k). First arrange L(t) ≠
0. Suppose that L(t) = 0. As L(1) = 1 and all t_k are positive, there are two places p, q with weights a, b ≠ 0 and t_p ≠ t_q. Change only the values
of Δ_i at these two places, by h/a and -h/b. This keeps Δ_i(ζ_0) = 0. The derivative of L(t) at h = 0 is 1/(2(t_q - c_i)) - 1/(2(t_p - c_i)), which is
not 0. So L(t) ≠ 0 after a small change. Now replace t by near rational numbers. The conditions Δ_i(ζ_k) = 2c_i t_k - t_k² and Δ_i(ζ_0) = 0 give 2c_i
= L(t²)/L(t), then the Δ_i(ζ_k), and ξ_(i,-) = 2c_i - t_1. All of these are continuous in t and are regular in Z_0 near its start value, because the
places and z_0, s_0 are rational. The strict conditions still hold for a small change.

(e) Let (u, U) be (x, X) for an element of ℬ and (ξ, Ξ) for some Y_i. By the start values and the bounds of the pin coordinates, each of these
functions is at least (U + Z)/4 - C(1 + |u| + |z|) with a constant C that depends on r and ρ only. If it is not positive, then U + Z ≤ 4C(1 + |u| +
|z|), and with u² + z² ≤ U + Z this bounds u, z, U and Z. For Y_i use x = x_0 + ξ/K and X = x² + (Ξ - ξ²)/K² with K ≥ 1 to get the bounds for x and X.

=== STATEMENTS
* st_steep_abd : (a), (b) and (d). `RimRows` is the choice of ρ and of the rows, `PinNear` says that ε_2 is small. For all start values in a
  neighbourhood of p0, all x_0 and all K ≠ 0: Y_i is 0 at its rim cells; Y_l is positive there for l ≠ i; an element of the space that is 0 at the rim
  cells of Y_i is a multiple of Y_i; and v, v', Y_0, …, Y_(r+1) are independent for independent v, v' that depend on (1, x, X) only.
* st_steep_c : (c). For rational rows R, z_0, s_0 and any neighbourhood U of the start values there are rational numbers ξ_(i,k) whose start values
  are in U, such that for Z near Z_0 the numbers ξ_(i,k) are the roots of the reconstructed start values, ξ_(i,-) = 2c_i - ξ_(i,1), the reconstruction
  is unique, and c_i, the coefficients of Δ_i and ξ_(i,-) are regular functions of Z near Z_0.
* st_steep_e : (e). For each r and ρ ≥ 0 there are H_0 > 0 and ε > 0 with the bounds for all functions within ε of the function ℬ_0 and for all Y_i
  with K ≥ 1 and start values within 1/2; in addition K|x - x_0| < H_0 for the Y_i.
Together these are the statement of the paper. Differences: ρ is any real number; the claims (a), (b), (d) are stated for all start values near the
given ones, as the paper uses them after the change in (c); the condition that v, v' are 0 at pt(x_0) is not needed. No hypothesis is added.
-/

open Module Filter Topology PaperM
open PT4.Dim (F5 FF)

namespace MarkedFacetsShort.SteepRims

variable {r : ℕ}

/-- (a): the roots of `Y_i` over a rim place lie in the interval of radius `√2` about `c_i`; these intervals are disjoint, and outside of its interval `Y_l` is positive -/
theorem root_apart {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) {i l : Fin (r + 2)} (hil : l ≠ i) (k : RP r) {ξ : ℝ}
    (hξ : ξ ^ 2 - 2 * (p0 (r := r) ρ z0 i).1 * ξ + Dk R z0 Z0 s0 (p0 ρ z0 i) k = 0) : 0 < ξ ^ 2 - 2 * (p0 (r := r) ρ z0 l).1 * ξ + Dk R z0 Z0 s0 (p0 ρ z0 l) k := by
  have B1 := (bracket h hp i k).2
  have B2 := (bracket h hp l k).2
  have s2 : √(2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have near : |ξ - (p0 (r := r) ρ z0 i).1| < √2 := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [show (ξ - (p0 (r := r) ρ z0 i).1) ^ 2 = (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k by linear_combination hξ])
  have gap : 900 ≤ |(p0 (r := r) ρ z0 l).1 - (p0 (r := r) ρ z0 i).1| := by
    have e : (p0 (r := r) ρ z0 l).1 - (p0 (r := r) ρ z0 i).1 = ρ * (((l : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) := by simp only [p0]; push_cast; ring
    have n : (1 : ℝ) ≤ |((((l : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ)| := by
      have q : ((l : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ 0 := fun q => hil (Fin.ext (by omega))
      have := Int.one_le_abs q
      rw [← Int.cast_abs]; exact_mod_cast this
    rw [e, abs_mul, abs_of_pos h.big.2]
    nlinarith [h.big.1]
  have far : √2 < |ξ - (p0 (r := r) ρ z0 l).1| := by
    have := abs_sub_abs_le_abs_sub ((p0 (r := r) ρ z0 l).1 - (p0 (r := r) ρ z0 i).1) (ξ - (p0 (r := r) ρ z0 i).1)
    rw [show (p0 (r := r) ρ z0 l).1 - (p0 (r := r) ρ z0 i).1 - (ξ - (p0 (r := r) ρ z0 i).1) = -(ξ - (p0 (r := r) ρ z0 l).1) by ring, abs_neg] at this
    linarith
  have sq : 2 < (ξ - (p0 (r := r) ρ z0 l).1) ^ 2 := by
    rw [← sq_abs, ← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; exact pow_lt_pow_left₀ far (Real.sqrt_nonneg _) two_ne_zero
  linarith [show (ξ - (p0 (r := r) ρ z0 l).1) ^ 2 = ξ ^ 2 - 2 * (p0 (r := r) ρ z0 l).1 * ξ + (p0 (r := r) ρ z0 l).1 ^ 2 by ring]

/-- the rim places are an affine basis: an affine function of `(z, Z, s)` that is `0` at all of them is `0` -/
theorem interp {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2)) {a b c : ℝ} {g : Fin r → ℝ}
    (h : ∀ k, a + b * R k + c * R k ^ 2 + ∑ j, g j * lev k j = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ g = 0 := by
  have all : ∀ (z Z : ℝ) (s : Fin r → ℝ), a + b * z + c * Z + ∑ j, g j * s j = 0 := fun z Z s => by
    rw [← bary d01 d02 d12 a b c g z Z s]; exact Finset.sum_eq_zero fun k _ => by rw [h, mul_zero]
  have a0 : a = 0 := by simpa using all 0 0 0
  refine ⟨a0, by simpa [a0] using all 1 0 0, by simpa [a0] using all 0 1 0, funext fun j => ?_⟩
  simpa [a0, Pi.single_apply] using all 0 0 (Pi.single j 1)

/-- (b): subtract a multiple of `Y` to eliminate `X`; the two roots over the first rim place eliminate `x`; then interpolate -/
theorem rim_det {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2)) {K : ℝ} (hK : K ≠ 0) (x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r)
    (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) (e : FF r) (he : ∀ c, rcell R K x0 z0 Z0 s0 p c e = 0) : ∃ a : ℝ, e = a • Yc K x0 z0 Z0 s0 p := by
  have root : ∀ c, rcell R K x0 z0 Z0 s0 p c (Yc K x0 z0 Z0 s0 p) = 0 := by
    rintro (_ | k)
    · show rc R K x0 (.inl 0) (rm R z0 Z0 s0 p) _ = 0
      rw [rc_Yc hK]; unfold rm; linear_combination Real.sq_sqrt (hb (.inl 0)).le
    · show rc R K x0 k (rt R z0 Z0 s0 p k) _ = 0
      rw [rc_Yc hK]; unfold rt; linear_combination Real.sq_sqrt (hb k).le
  refine ⟨e.1 2 / K ^ 2, sub_eq_zero.1 ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = e - (e.1 2 / K ^ 2) • Yc K x0 z0 Z0 s0 p := ⟨_, rfl⟩
  have w2 : w.1 2 = 0 := by rw [hw]; show e.1 2 - e.1 2 / K ^ 2 * K ^ 2 = 0; rw [div_mul_cancel₀ _ (pow_ne_zero _ hK), sub_self]
  have wr : ∀ c, rcell R K x0 z0 Z0 s0 p c w = 0 := fun c => by rw [hw, map_sub, map_smul, root, he, smul_zero, sub_zero]
  have ex : ∀ k ξ, rc R K x0 k ξ w = w.1 0 + w.1 1 * (x0 + ξ / K) + w.1 3 * R k + w.1 4 * R k ^ 2 + ∑ j, w.2 j * lev k j := fun k ξ => by
    unfold rc; rw [ev_app, w2]; ring
  have w1 : w.1 1 = 0 := by
    have a : rc R K x0 (.inl 0) (rt R z0 Z0 s0 p (.inl 0)) w = 0 := wr (some (.inl 0))
    have b : rc R K x0 (.inl 0) (rm R z0 Z0 s0 p) w = 0 := wr none
    rw [ex] at a b
    have c : w.1 1 * (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 0)) / K) = 0 := by unfold rt at a; unfold rm at b; linear_combination a - b
    exact (mul_eq_zero.1 c).resolve_right (div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hb _)).ne') hK)
  obtain ⟨a0, a3, a4, g0⟩ := interp d01 d02 d12 (a := w.1 0) (b := w.1 3) (c := w.1 4) (g := w.2) fun k => by
    have : rc R K x0 k (rt R z0 Z0 s0 p k) w = 0 := wr (some k)
    rw [ex, w1] at this; linear_combination this
  rw [← hw]
  refine Prod.ext (funext fun k => ?_) g0
  fin_cases k; exacts [a0, w1, w2, a3, a4]

/-- (d), start values: the gradients `(z, Z, s)` of the `Δ_i` are triangular: `s_j` occurs only in number `j + 2`, and `(Z, z)` separates the numbers `0`, `1` -/
theorem grad_start {ρ z0 : ℝ} (hρ : ρ ≠ 0) : LinearIndependent ℝ fun i : Fin (r + 2) => (p0 (r := r) ρ z0 i).2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have gs : ∀ j : Fin r, g j.succ.succ = 0 := fun j => by
    have := congrFun (congrArg (fun q => q.2.2) hg) j
    simp only [p0, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single j.succ.succ (fun i _ ne => by rw [ite_eq_right fun q => ne (Fin.ext (by simpa using q)), mul_zero]) (fun q => absurd (Finset.mem_univ _) q), ite_eq_left (by simp)] at this
    linarith
  have gZ := congrArg (fun q => q.2.1) hg
  have gz := congrArg Prod.fst hg
  simp only [p0, Prod.fst_zero, Prod.snd_zero, Fin.sum_univ_succ, gs] at gZ gz
  simp at gZ gz
  have g1 : g 1 = 0 := (mul_eq_zero.1 (show g 1 * (3 * ρ) = 0 by linear_combination -gz - 2 * z0 * gZ)).resolve_right (mul_ne_zero (by norm_num) hρ)
  exact fun i => Fin.cases (by linarith) (fun i => Fin.cases g1 gs i) i

/-- (d): `v, v'` have no `(z, Z, s)` part, so independent gradients are enough -/
theorem grad_indep {P : Fin (r + 2) → SP r} (h : LinearIndependent ℝ fun i => (P i).2) (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) {v v' : FF r} (hv : v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.2 = 0) (hv' : v'.1 3 = 0 ∧ v'.1 4 = 0 ∧ v'.2 = 0)
    (hi : LinearIndependent ℝ ![v, v']) : LinearIndependent ℝ (Sum.elim ![v, v'] fun i => Yc K x0 z0 Z0 s0 (P i)) := by
  let π : FF r →ₗ[ℝ] ℝ × ℝ × (Fin r → ℝ) := (LinearMap.proj 3 ∘ₗ LinearMap.fst ℝ _ _).prod ((LinearMap.proj 4 ∘ₗ LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ _ _))
  have hπ : (π ∘ fun i => Yc K x0 z0 Z0 s0 (P i)) = fun i => (P i).2 := funext fun i => rfl
  have a : LinearIndependent ℝ (π ∘ fun i => Yc K x0 z0 Z0 s0 (P i)) := by rw [hπ]; exact h
  refine hi.sum_type (LinearIndependent.of_comp π a) ?_
  have ker : Submodule.span ℝ (Set.range ![v, v']) ≤ LinearMap.ker π := by
    rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2)
    · exact Prod.ext hv'.1 (Prod.ext hv'.2.1 hv'.2.2)
  rw [Submodule.disjoint_def]
  intro q q1 q2
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 q2
  have z : ∑ i, g i • (P i).2 = 0 := by
    have := LinearMap.mem_ker.1 (ker q1)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this
  have := Fintype.linearIndependent_iff.1 h g z
  exact Finset.sum_eq_zero fun i _ => by rw [this i, zero_smul]

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_steep_abd {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
      (∀ i c, rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P i)) = 0) ∧
      (∀ i l, l ≠ i → ∀ c, 0 < rcell R K x0 z0 Z0 s0 (P i) c (Yc K x0 z0 Z0 s0 (P l))) ∧
      (∀ i (e : FF r), (∀ c, rcell R K x0 z0 Z0 s0 (P i) c e = 0) → ∃ a : ℝ, e = a • Yc K x0 z0 Z0 s0 (P i)) ∧
      ∀ v v' : FF r, (v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.2 = 0) → (v'.1 3 = 0 ∧ v'.1 4 = 0 ∧ v'.2 = 0) → LinearIndependent ℝ ![v, v'] → LinearIndependent ℝ (Sum.elim ![v, v'] fun i => Yc K x0 z0 Z0 s0 (P i)) := by
  have cP : ∀ i, Continuous fun P : Fin (r + 2) → SP r => P i := fun i => continuous_apply i
  have E1 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ i k, 0 < (P i).1 ^ 2 - Dk R z0 Z0 s0 (P i) k := eventually_all.2 fun i => eventually_all.2 fun k => by
    have : Continuous fun P : Fin (r + 2) → SP r => (P i).1 ^ 2 - Dk R z0 Z0 s0 (P i) k := ((continuous_fst.comp (cP i)).pow 2).sub ((Dk_cont R z0 Z0 s0 k).comp (cP i))
    exact this.continuousAt.eventually (lt_mem_nhds (by linarith [(bracket h hp i k).1]))
  have sq : ∀ i k, rt R z0 Z0 s0 (p0 ρ z0 i) k ^ 2 - 2 * (p0 (r := r) ρ z0 i).1 * rt R z0 Z0 s0 (p0 ρ z0 i) k + Dk R z0 Z0 s0 (p0 ρ z0 i) k = 0 := fun i k => by
    unfold rt; have := Real.sq_sqrt (by linarith [(bracket h hp i k).1] : 0 ≤ (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k); linear_combination this
  have sqm : ∀ i, rm R z0 Z0 s0 (p0 ρ z0 i) ^ 2 - 2 * (p0 (r := r) ρ z0 i).1 * rm R z0 Z0 s0 (p0 ρ z0 i) + Dk R z0 Z0 s0 (p0 ρ z0 i) (.inl 0) = 0 := fun i => by
    unfold rm; have := Real.sq_sqrt (by linarith [(bracket h hp i (.inl 0)).1] : 0 ≤ (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) (.inl 0)); linear_combination this
  have E2 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ i l, l ≠ i → ∀ k, 0 < rt R z0 Z0 s0 (P i) k ^ 2 - 2 * (P l).1 * rt R z0 Z0 s0 (P i) k + Dk R z0 Z0 s0 (P l) k := eventually_all.2 fun i => eventually_all.2 fun l => by
    by_cases q : l = i
    · exact Eventually.of_forall fun _ k => absurd q k
    · refine (eventually_all.2 fun k => ?_ : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ k, _).mono fun _ h _ => h
      have c1 := (rt_cont R z0 Z0 s0 k).comp (cP i); have c2 := (Dk_cont R z0 Z0 s0 k).comp (cP l); have c3 := continuous_fst.comp (cP l)
      have : Continuous fun P : Fin (r + 2) → SP r => rt R z0 Z0 s0 (P i) k ^ 2 - 2 * (P l).1 * rt R z0 Z0 s0 (P i) k + Dk R z0 Z0 s0 (P l) k := ((c1.pow 2).sub ((continuous_const.mul c3).mul c1)).add c2
      exact this.continuousAt.eventually (lt_mem_nhds (root_apart h hp q k (sq i k)))
  have E3 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ i l, l ≠ i → 0 < rm R z0 Z0 s0 (P i) ^ 2 - 2 * (P l).1 * rm R z0 Z0 s0 (P i) + Dk R z0 Z0 s0 (P l) (.inl 0) := eventually_all.2 fun i => eventually_all.2 fun l => by
    by_cases q : l = i
    · exact Eventually.of_forall fun _ k => absurd q k
    · have c1 := (rm_cont R z0 Z0 s0).comp (cP i); have c2 := (Dk_cont R z0 Z0 s0 (.inl 0)).comp (cP l); have c3 := continuous_fst.comp (cP l)
      have : Continuous fun P : Fin (r + 2) → SP r => rm R z0 Z0 s0 (P i) ^ 2 - 2 * (P l).1 * rm R z0 Z0 s0 (P i) + Dk R z0 Z0 s0 (P l) (.inl 0) := ((c1.pow 2).sub ((continuous_const.mul c3).mul c1)).add c2
      exact (this.continuousAt.eventually (lt_mem_nhds (root_apart h hp q (.inl 0) (sqm i)))).mono fun _ h _ => h
  have E4 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), LinearIndependent ℝ fun i => (P i).2 := by
    have : Continuous fun P : Fin (r + 2) → SP r => fun i => (P i).2 := continuous_pi fun i => continuous_snd.comp (cP i)
    exact this.continuousAt.eventually ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).mem_nhds (grad_start h.big.2.ne'))
  filter_upwards [E1, E2, E3, E4] with P b1 b2 b3 b4 K x0 hK
  have g01 : R (.inl 0) ≠ R (.inl 1) := h.d01.ne'
  have g12 : R (.inl 1) ≠ R (.inl 2) := h.d12.ne'
  have g02 : R (.inl 0) ≠ R (.inl 2) := (h.d12.trans h.d01).ne'
  refine ⟨fun i c => ?_, fun i l hil c => ?_, fun i e he => rim_det g01 g02 g12 hK x0 z0 Z0 s0 (P i) (b1 i) e he, fun v v' hv hv' hi => grad_indep b4 K x0 z0 Z0 s0 hv hv' hi⟩
  · rcases c with _ | k
    · show rc R K x0 (.inl 0) (rm R z0 Z0 s0 (P i)) _ = 0
      rw [rc_Yc hK]; unfold rm; have := Real.sq_sqrt (b1 i (.inl 0)).le; linear_combination this
    · show rc R K x0 k (rt R z0 Z0 s0 (P i) k) _ = 0
      rw [rc_Yc hK]; unfold rt; have := Real.sq_sqrt (b1 i k).le; linear_combination this
  · rcases c with _ | k
    · show 0 < rc R K x0 (.inl 0) (rm R z0 Z0 s0 (P i)) _
      rw [rc_Yc hK]; exact b3 i l hil
    · show 0 < rc R K x0 k (rt R z0 Z0 s0 (P i) k) _
      rw [rc_Yc hK]; exact b2 i l hil k


/-- (c), the small change. If the interpolant `L(t) = Σ μ_k t_k` is `0`, then two of the numbers `t_p ≠ t_q` have weights `a, b ≠ 0`, because `t_k > 0` and `L(1) = 1`. Move the values of `Δ` at these two places by `h/a`, `-h/b`: then `Δ(ζ_0) = 0` stays, and
the derivative of `L(t)` is `1/(2(t_q - c)) - 1/(2(t_p - c)) ≠ 0` -/
theorem sum_ne' {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2)) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {p : SP r} (hc : 0 < p.1) (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) {U : Set (SP r)} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, (∀ k, 0 < q.1 ^ 2 - Dk R z0 Z0 s0 q k) ∧ ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 q k ≠ 0 := by
  classical
  by_cases L0 : ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 p k = 0
  swap
  · exact ⟨p, mem_of_mem_nhds hU, hb, L0⟩
  have one : ∑ k, mu R z0 Z0 s0 k = 1 := by simpa using bary d01 d02 d12 1 0 0 0 z0 Z0 s0
  have tpos : ∀ k, 0 < rt R z0 Z0 s0 p k := fun k => by unfold rt; have := Real.sqrt_nonneg (p.1 ^ 2 - Dk R z0 Z0 s0 p k); linarith
  obtain ⟨i, hi⟩ : ∃ i, mu R z0 Z0 s0 i ≠ 0 := by
    by_contra k; push Not at k; simp [k] at one
  obtain ⟨j, hj, ne⟩ : ∃ j, mu R z0 Z0 s0 j ≠ 0 ∧ rt R z0 Z0 s0 p j ≠ rt R z0 Z0 s0 p i := by
    by_contra k; push Not at k
    have : ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 p k = ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 p i := Finset.sum_congr rfl fun l _ => by
      by_cases q : mu R z0 Z0 s0 l = 0
      · rw [q, zero_mul, zero_mul]
      · rw [k l q]
    rw [← Finset.sum_mul, one, one_mul, L0] at this
    exact (tpos i).ne this
  have ij : i ≠ j := fun q => ne (by rw [q])
  obtain ⟨W, hW⟩ : ∃ W : RP r → ℝ, W = Pi.single i (1 / mu R z0 Z0 s0 i) - Pi.single j (1 / mu R z0 Z0 s0 j) := ⟨_, rfl⟩
  have pair : ∀ f : RP r → ℝ, ∑ k, mu R z0 Z0 s0 k * W k * f k = f i - f j := fun f => by
    have : ∀ k, mu R z0 Z0 s0 k * W k * f k = (if k = i then f i else 0) - if k = j then f j else 0 := fun k => by
      rw [hW]; simp only [Pi.sub_apply, Pi.single_apply]
      by_cases q : k = i
      · subst q; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ij, ite_eq_right ij]; field_simp; ring
      · by_cases q' : k = j
        · subst q'; rw [ite_eq_right q, ite_eq_right q, ite_eq_left rfl, ite_eq_left rfl]; field_simp; ring
        · simp [q, q']
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have W0 : ∑ k, mu R z0 Z0 s0 k * W k = 0 := by simpa using pair fun _ => 1
  obtain ⟨v, hv⟩ : ∃ v : ℝ → SP r, v = fun t => p + t • ((0 : ℝ), inv R W) := ⟨_, rfl⟩
  have cv : Continuous v := by rw [hv]; fun_prop
  have v0 : v 0 = p := by rw [hv]; simp
  have vD : ∀ t k, Dk R z0 Z0 s0 (v t) k = Dk R z0 Z0 s0 p k + t * W k := fun t k => by
    rw [← inv_Dk d01 d02 d12 W0 0 k, hv]
    unfold Dk Dl
    have : ∑ j, (p + t • ((0 : ℝ), inv R W)).2.2.2 j * (lev k j - s0 j) = ∑ j, p.2.2.2 j * (lev k j - s0 j) + t * ∑ j, (inv R W).2.2 j * (lev k j - s0 j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp; ring
    rw [this]; simp; ring
  have vc : ∀ t, (v t).1 = p.1 := fun t => by rw [hv]; simp
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ U ∧ ∀ k, 0 < (v t).1 ^ 2 - Dk R z0 Z0 s0 (v t) k := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ U := cv.continuousAt.eventually (by rw [v0]; exact hU)
    refine e1.and (eventually_all.2 fun k => ?_)
    have : Continuous fun t => (v t).1 ^ 2 - Dk R z0 Z0 s0 (v t) k := ((continuous_fst.comp cv).pow 2).sub ((Dk_cont R z0 Z0 s0 k).comp cv)
    exact this.continuousAt.eventually (lt_mem_nhds (by beta_reduce; rw [v0]; exact hb k))
  by_contra k
  push Not at k
  have Z : (fun t => ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 (v t) k) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := ev.mono fun t ht => k _ ht.1 ht.2
  have d : HasDerivAt (fun t => ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 (v t) k) (∑ k, mu R z0 Z0 s0 k * (-W k / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p k)))) 0 := by
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    have w : (fun t => rt R z0 Z0 s0 (v t) k) = fun t => p.1 + √(p.1 ^ 2 - (Dk R z0 Z0 s0 p k + t * W k)) := funext fun t => by unfold rt; rw [vD, vc]
    rw [w]
    have l : HasDerivAt (fun t : ℝ => p.1 ^ 2 - (Dk R z0 Z0 s0 p k + t * W k)) (-W k) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (W k)).const_add (Dk R z0 Z0 s0 p k)).const_sub (p.1 ^ 2)
    have := (l.sqrt (by simpa using (hb k).ne')).const_add p.1
    simpa using this
  have z := d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq Z)
  have e : ∑ k, mu R z0 Z0 s0 k * (-W k / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p k))) = 1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p j)) - 1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p i)) := by
    have := pair fun k => -(1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p k)))
    rw [show 1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p j)) - 1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p i)) = -(1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p i))) - -(1 / (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p j))) by ring, ← this]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, sub_eq_zero] at z
  have si := Real.sqrt_pos.2 (hb i); have sj := Real.sqrt_pos.2 (hb j)
  rw [one_div, one_div, inv_inj] at z
  exact ne (by unfold rt; linarith)

theorem c_pos {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 : ℝ} (i : Fin (r + 2)) : 0 < (p0 (r := r) ρ z0 i).1 := by
  have := h.big.2; simp only [p0]; positivity

/-- (c): approximate the roots `t` by rationals and reconstruct `c, Δ` continuously from them -/
theorem rational_roots {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2)) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {p : SP r} (hc : 0 < p.1) (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) {U : Set (SP r)} (hU : U ∈ 𝓝 p) :
    ∃ ξ : RP r → ℚ, ∑ k, mu R z0 Z0 s0 k * (ξ k : ℝ) ≠ 0 ∧ pX R z0 Z0 s0 (fun k => ξ k) ∈ U ∧ ∀ k, cX R z0 Z0 s0 (fun k => ξ k) < ξ k := by
  obtain ⟨U', hU', oU, pU⟩ := mem_nhds_iff.1 hU
  obtain ⟨q, qU, qb, qs⟩ := sum_ne' d01 d02 d12 hc hb (oU.mem_nhds pU)
  obtain ⟨ξ0, hξ0⟩ : ∃ ξ0, ξ0 = fun k => rt R z0 Z0 s0 q k := ⟨_, rfl⟩
  have qs' : ∑ k, mu R z0 Z0 s0 k * ξ0 k ≠ 0 := by rw [hξ0]; exact qs
  have e : q = pX R z0 Z0 s0 ξ0 := pX_uniq d01 d02 d12 qs' fun k => by
    rw [hξ0]; show rt R z0 Z0 s0 q k ^ 2 - _ * rt R z0 Z0 s0 q k + _ = 0; unfold rt; have := Real.sq_sqrt (qb k).le; linear_combination this
  have E1 : ∀ᶠ ξ in 𝓝 ξ0, pX R z0 Z0 s0 ξ ∈ U' := (pX_cont qs').eventually (by beta_reduce; rw [← e]; exact oU.mem_nhds qU)
  have E2 : ∀ᶠ ξ in 𝓝 ξ0, ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0 := by
    have : ContinuousAt (fun ξ : RP r → ℝ => ∑ k, mu R z0 Z0 s0 k * ξ k) ξ0 := (continuous_finsetSum _ fun k _ => by fun_prop : Continuous _).continuousAt
    exact this.eventually (isOpen_ne.mem_nhds qs')
  have E3 : ∀ᶠ ξ in 𝓝 ξ0, ∀ k, cX R z0 Z0 s0 ξ < ξ k := eventually_all.2 fun k => by
    have c : ContinuousAt (fun ξ : RP r → ℝ => ξ k - cX R z0 Z0 s0 ξ) ξ0 := ((continuous_apply k).continuousAt).sub (cX_cont qs')
    refine (c.eventually (lt_mem_nhds ?_)).mono fun _ h => sub_pos.1 h
    have : cX R z0 Z0 s0 ξ0 = q.1 := (congrArg Prod.fst e).symm
    beta_reduce
    rw [this, hξ0]; show 0 < rt R z0 Z0 s0 q k - _; unfold rt; have := Real.sqrt_pos.2 (qb k); linarith
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and E3))
  have rat : ∀ k, ∃ a : ℚ, |(a : ℝ) - ξ0 k| < ε := fun k => by
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show ξ0 k - ε < ξ0 k + ε by linarith)
    exact ⟨a, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose ξ hξ using rat
  obtain ⟨h1, h2, h3⟩ := hε (y := fun k => (ξ k : ℝ)) ((dist_pi_lt_iff ε0).2 fun k => hξ k)
  exact ⟨ξ, h2, hU' h1, h3⟩


/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_steep_c {ρ : ℝ} {R : RP r → ℚ} (h : RimRows ρ fun k => (R k : ℝ)) {z0 : ℚ} {Z0 : ℝ} {s0 : Fin r → ℚ} (hp : PinNear ρ z0 Z0 fun j => (s0 j : ℝ)) {U : Set (Fin (r + 2) → SP r)} (hU : U ∈ 𝓝 (p0 (r := r) ρ (z0 : ℝ))) :
    ∃ ξ : Fin (r + 2) → RP r → ℚ, (fun i => pX (fun k => (R k : ℝ)) z0 Z0 (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∈ U ∧ ∀ i,
      (∀ᶠ Z in 𝓝 Z0, (∀ k, rt (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) k = ξ i k) ∧
        rm (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) = 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0) ∧
        ∀ p : SP r, (∀ k, (ξ i k : ℝ) ^ 2 - 2 * p.1 * ξ i k + Dk (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) p k = 0) → p = pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1) ∧ RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.1) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.1) ∧ (∀ j, RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).2.2.2 j)) ∧
      RegH Z0 (fun Z => 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0)) := by
  have g01 : (R (.inl 0) : ℝ) ≠ R (.inl 1) := h.d01.ne'
  have g12 : (R (.inl 1) : ℝ) ≠ R (.inl 2) := h.d12.ne'
  have g02 : (R (.inl 0) : ℝ) ≠ R (.inl 2) := (h.d12.trans h.d01).ne'
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, sub⟩ := hU
  have := fun i => rational_roots (R := fun k => (R k : ℝ)) g01 g02 g12 (p := p0 ρ (z0 : ℝ) i) (c_pos h i) (fun k => by linarith [(bracket h hp i k).1]) (ht i)
  choose ξ h1 h2 h3 using this
  refine ⟨ξ, sub fun i _ => h2 i, fun i => ⟨?_, pX_reg R z0 s0 (ξ i) (h1 i)⟩⟩
  have cm : ∀ k, Continuous fun Z : ℝ => mu (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) k := fun k => by
    obtain ⟨a, b, hab⟩ := mu_aff R z0 s0 k
    simp only [hab]; fun_prop
  have c1 : Continuous fun Z : ℝ => ∑ k, mu (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) k * (ξ i k : ℝ) := continuous_finsetSum _ fun k _ => (cm k).mul continuous_const
  have c2 : Continuous fun Z : ℝ => ∑ k, mu (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) k * (ξ i k : ℝ) ^ 2 := continuous_finsetSum _ fun k _ => (cm k).mul continuous_const
  have c3 : ContinuousAt (fun Z : ℝ => cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ i k : ℝ)) Z0 := by
    unfold cX; exact ContinuousAt.div c2.continuousAt (continuous_const.mul c1).continuousAt (mul_ne_zero two_ne_zero (h1 i))
  filter_upwards [c1.continuousAt.eventually (isOpen_ne.mem_nhds (h1 i)), eventually_all.2 fun k => c3.eventually (gt_mem_nhds (h3 i k))] with Z a1 a2
  have rr := fun k => pX_rt g01 g02 g12 a1 (a2 k).le
  refine ⟨rr, ?_, fun p hp => pX_uniq g01 g02 g12 a1 hp⟩
  have := rr (.inl 0)
  unfold rt at this; unfold rm; linarith


/-- the bound `T ≤ 8C + 64C²` for `T = U + Z` from `u² + z² ≤ T` and `T/4 ≤ C (1 + |u| + |z|)` -/
theorem dom_bound {C u z T : ℝ} (h1 : u ^ 2 + z ^ 2 ≤ T) (h2 : T / 4 ≤ C * (1 + |u| + |z|)) : T ≤ 8 * C + 64 * C ^ 2 := by
  have a := sq_abs u; have b := sq_abs z
  nlinarith [sq_nonneg (|u| - 4 * C), sq_nonneg (|z| - 4 * C)]

set_option maxHeartbeats 1000000 in
/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_steep_e (r : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (H0 : ℕ) (ε : ℝ), 0 < H0 ∧ 0 < ε ∧ ∀ (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
      (∀ b : FF r, (∀ k, |b.1 k - (w0 (r := r)).1 k| ≤ ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| ≤ ε) → ev x X z Z s b ≤ 0 → |x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧
      ∀ (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ), 1 ≤ K → |x0| ≤ 2 → |z0| ≤ 1 → |Z0| ≤ 2 → (∀ j, |s0 j| ≤ 1) → ∀ (i : Fin (r + 2)) (p : SP r), ‖p - p0 ρ z0 i‖ ≤ 1 / 2 → ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0 →
        (|x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧ K * |x - x0| < H0 := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨C, hC⟩ : ∃ C, C = ρ * (r + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 3 + ρ * (r + 2) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * C + D + 3 + 2 * r := ⟨_, rfl⟩
  have E0 : 3 ≤ E := by rw [hE]; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * E + 64 * E ^ 2 := ⟨_, rfl⟩
  have M0 : 1 ≤ M := by rw [hM]; nlinarith
  obtain ⟨H, hH⟩ := exists_nat_gt ((2 + M) ^ 2 + M)
  have H1 : 2 + M < H := by nlinarith
  have H2 : (2 + M) ^ 2 + M < (H : ℝ) ^ 2 := by nlinarith
  have H3 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
  refine ⟨H, 1 / 4, by exact_mod_cast (by linarith : (0 : ℝ) < H), by norm_num, fun x X z Z s hx hz hs => ?_⟩
  have X0 : 0 ≤ X := (sq_nonneg x).trans hx
  have Zp : 0 ≤ Z := (sq_nonneg z).trans hz
  have ab : ∀ {u T : ℝ}, u ^ 2 ≤ T → T ≤ M → |u| ≤ M := fun {u T} h1 h2 => by have := sq_abs u; have := abs_nonneg u; nlinarith
  refine ⟨fun b h1 h2 h => ?_, fun K x0 z0 Z0 s0 hK a1 a2 a3 a4 i p hp h => ?_⟩
  · -- the elements of B
    have t : ∀ a c m : ℝ, |a| ≤ 1 / 4 → |c| ≤ m → -(1 / 4 * m) ≤ a * c := fun a c m ha hc => by
      have : |a * c| ≤ 1 / 4 * m := by rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) (by norm_num)
      exact (abs_le.1 this).1
    have S : -(1 / 4 * r) ≤ ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j := by
      have : ∑ _j : Fin r, -(1 / 4 * 1 : ℝ) ≤ ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j := Finset.sum_le_sum fun j _ => t _ _ 1 (h2 j) (abs_le.2 ⟨by linarith [(hs j).1], (hs j).2⟩)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have e : ev x X z Z s b = (X + Z - 2) / 2 + ((b.1 0 - (w0 (r := r)).1 0) * 1 + (b.1 1 - (w0 (r := r)).1 1) * x + (b.1 2 - (w0 (r := r)).1 2) * X + (b.1 3 - (w0 (r := r)).1 3) * z + (b.1 4 - (w0 (r := r)).1 4) * Z +
        ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j) := by
      rw [ev_app]; simp [w0]; ring
    rw [e] at h
    have k0 := t _ 1 1 (h1 0) (by simp)
    have k1 := t _ x _ (h1 1) le_rfl
    have k2 := t _ X X (h1 2) (abs_of_nonneg X0).le
    have k3 := t _ z _ (h1 3) le_rfl
    have k4 := t _ Z Z (h1 4) (abs_of_nonneg Zp).le
    have T : X + Z ≤ M := by
      rw [hM]
      refine dom_bound (add_le_add hx hz) ?_
      have := abs_nonneg x; have := abs_nonneg z
      have : (5 / 4 + r / 4) * (1 + |x| + |z|) ≤ E * (1 + |x| + |z|) := mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by positivity)
      have m1 := mul_nonneg r0 (abs_nonneg x); have m2 := mul_nonneg r0 (abs_nonneg z)
      have m3 : (5 / 4 + r / 4) * (1 + |x| + |z|) = 5 / 4 + r / 4 + 5 / 4 * |x| + 5 / 4 * |z| + r * |x| / 4 + r * |z| / 4 := by ring
      linarith
    have := ab hx (by linarith : X ≤ M); have := ab hz (by linarith : Z ≤ M)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- the steep caps
    have n1 : |p.1 - (p0 (r := r) ρ z0 i).1| ≤ 1 / 2 := (norm_fst_le (p - p0 ρ z0 i)).trans hp
    have n2' := (norm_snd_le (p - p0 ρ z0 i)).trans hp
    have n2 : |p.2.1 - (p0 (r := r) ρ z0 i).2.1| ≤ 1 / 2 := (norm_fst_le (p - p0 ρ z0 i).2).trans n2'
    have n3' := (norm_snd_le (p - p0 ρ z0 i).2).trans n2'
    have n3 : |p.2.2.1 - (p0 (r := r) ρ z0 i).2.2.1| ≤ 1 / 2 := (norm_fst_le (p - p0 ρ z0 i).2.2).trans n3'
    have n4 : ∀ j, |p.2.2.2 j - (p0 (r := r) ρ z0 i).2.2.2 j| ≤ 1 / 2 := fun j => ((norm_le_pi_norm (p - p0 ρ z0 i).2.2.2 j).trans (norm_snd_le (p - p0 ρ z0 i).2.2)).trans n3'
    have i0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have i1 : ((i : ℕ) : ℝ) ≤ r + 1 := by exact_mod_cast (by have := i.2; omega : (i : ℕ) ≤ r + 1)
    have q1 : |p.1| ≤ C := by
      have e : (p0 (r := r) ρ z0 i).1 = ρ * ((i : ℝ) + 1) := rfl
      rw [e] at n1
      have := abs_le.1 n1
      have k1 : 0 ≤ ρ * ((i : ℝ) + 1) := by positivity
      have k2 : ρ * ((i : ℝ) + 1) ≤ ρ * (r + 2) := mul_le_mul_of_nonneg_left (by linarith) hρ
      rw [hC]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have q2 : |p.2.1| ≤ D := by
      have e : (p0 (r := r) ρ z0 i).2.1 = -(2 * z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1)) := rfl
      rw [e] at n2
      have := abs_le.1 n2
      have z2 := abs_le.1 a2
      have k1 : 0 ≤ ρ * (((i : ℝ) + 1) ^ 2 - 1) := mul_nonneg hρ (by nlinarith)
      have k2 : ρ * (((i : ℝ) + 1) ^ 2 - 1) ≤ ρ * (r + 2) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hρ
      rw [hD]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have q4 : ∀ j, |p.2.2.2 j| ≤ 1 := fun j => by
      have := abs_le.1 (n4 j)
      have e : (p0 (r := r) ρ z0 i).2.2.2 j = if (i : ℕ) = j + 2 then 1 / 2 else 0 := rfl
      rw [e] at this
      split_ifs at this <;> exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [ev_Yc] at h
    obtain ⟨u, hu⟩ : ∃ u, u = K * (x - x0) := ⟨_, rfl⟩
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = K ^ 2 * (X - 2 * x0 * x + x0 ^ 2) := ⟨_, rfl⟩
    have K0 : 0 < K := by linarith
    have Xe : X = x ^ 2 + (Ξ - u ^ 2) / K ^ 2 := by rw [hu, hΞ]; field_simp; ring
    have Ξu : u ^ 2 ≤ Ξ := by rw [hu, hΞ, mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg K)
    rw [← hu, ← hΞ] at h
    have S : |∑ j, p.2.2.2 j * (s j - s0 j)| ≤ 2 * r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ j, |p.2.2.2 j * (s j - s0 j)| ≤ ∑ _j : Fin r, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        have := abs_le.1 (a4 j)
        calc _ ≤ 1 * (2 : ℝ) := mul_le_mul (q4 j) (abs_le.2 ⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩) (abs_nonneg _) zero_le_one
          _ = 2 := one_mul _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have S := (abs_le.1 S).1
    have c1 : -(D * (|z| + 1)) ≤ p.2.1 * (z - z0) := by
      have : |p.2.1 * (z - z0)| ≤ D * (|z| + 1) := by rw [abs_mul]; exact mul_le_mul q2 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) D0
      exact (abs_le.1 this).1
    have p3 := abs_le.1 n3
    have dZ : (p0 (r := r) ρ z0 i).2.2.1 = 1 := rfl
    rw [dZ] at p3
    have c2 : Z / 2 - 3 ≤ p.2.2.1 * (Z - Z0) := by
      have : |p.2.2.1 * Z0| ≤ 3 / 2 * 2 := by rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) a3 (abs_nonneg _) (by norm_num)
      have := (abs_le.1 this).2
      nlinarith
    have c3 : 2 * p.1 * u ≤ 2 * C * |u| := by
      have : |p.1 * u| ≤ C * |u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right q1 (abs_nonneg _)
      linarith [(abs_le.1 this).2]
    have Ξ0 : 0 ≤ Ξ := (sq_nonneg u).trans Ξu
    have T : Ξ + Z ≤ M := by
      rw [hM]
      refine dom_bound (add_le_add Ξu hz) ?_
      unfold Dl at h
      have u0 := abs_nonneg u; have z0' := abs_nonneg z
      rw [hE]
      have m1 := mul_nonneg C0 z0'; have m2 := mul_nonneg D0 u0; have m3 := mul_nonneg r0 u0; have m4 := mul_nonneg r0 z0'
      have m5 : (2 * C + D + 3 + 2 * r) * (1 + |u| + |z|) = 2 * C + D + 3 + 2 * r + 2 * (C * |u|) + D * |u| + 3 * |u| + 2 * (r * |u|) + 2 * (C * |z|) + D * |z| + 3 * |z| + 2 * (r * |z|) := by ring
      linarith
    have uM := ab Ξu (by linarith : Ξ ≤ M); have zM := ab hz (by linarith : Z ≤ M)
    have uK : K * |x - x0| = |u| := by rw [hu, abs_mul, abs_of_pos K0]
    have xM : |x| ≤ 2 + M := by
      have : 1 * |x - x0| ≤ K * |x - x0| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
      calc |x| = |x0 + (x - x0)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 + M := by linarith
    have XM : X ≤ (2 + M) ^ 2 + M := by
      have k1 : (Ξ - u ^ 2) / K ^ 2 ≤ Ξ := by
        rw [div_le_iff₀ (by positivity)]
        have : Ξ * 1 ≤ Ξ * K ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) Ξ0
        nlinarith [sq_nonneg u]
      have k2 : x ^ 2 ≤ (2 + M) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) xM 2
      linarith
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

end MarkedFacetsShort.SteepRims
