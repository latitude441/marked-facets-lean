/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowCapsB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_steep_abd. (a) By (eq:steep) Y_i is (ξ - ρ C)^2 minus a bracket between 1/2 and 2 at the rim places (`bracket`), so |ξ - ρ C| < 3/2 at a zero, and there Y_l = (ξ - ρ C - ρ (C' - C))^2 minus a bracket is positive, because ρ >= 900. (b) Subtract a multiple of Y_i to remove X. The two zeros in the rim place 1 remove x, and the rest is an affine function of (z, Z, s) that is 0 at the r+3 rim places, which are affinely independent. (d) Modulo functions of (x, X) only the linear parts of the Δ_i count; at the start values these are the rows (-2 z0 - ρ((i+1)^2-1), 1, b_i), which are independent. All conditions are open.

st_steep_c. For the barycentric coordinates μ_k of the pin with respect to the rim places the equations Δ(ζ_k) = 2 c ξ_k - ξ_k^2 and Δ(ζ_0) = 0 give c = Σ μ_k ξ_k^2/(2 Σ μ_k ξ_k), if Σ μ_k ξ_k is not 0. This sum is not 0 after a small change: move the values of Δ at the places 1 and 3 along the line on which Σ μ_k Δ(ζ_k) = 0 stays; μ_1 and μ_3 are positive, and the sum μ_1 √(u + μ_3 t) + μ_3 √(v - μ_1 t) takes each value for at most two t (three equal values would give A - A' = B - B' and μ_1 (A - A') = - μ_3 (B - B')). Then the map from the zeros to the parameters is continuous, so we may take rational zeros. The μ_k are affine in Z0.

st_steep_e. For B we get X + Z <= 2 up to small terms. If Y_i <= 0, then (ξ - c)^2 + Δ <= c^2, where Δ is about Z plus a linear function of z and bounded terms, and Z >= z^2; so z, Z, ξ are bounded, and then Ξ, x = x0 + ξ/K and X = 2 x0 x - x0^2 + Ξ/K^2.

Definitions. `RegH`: a REGULAR FUNCTION of the height at Z0: a quotient of polynomials with rational coefficients, with a denominator that is not 0 at Z0; the formula holds where the denominator is not 0.

=== STATEMENTS
* steep_e_B : (e) for the elements of B: a function near w_0 is <= 0 only near the origin
* steep_e_Y : (e) for the steep caps, with explicit bounds
* mu_aff : The barycentric coordinates of the pin are affine functions of its height with rational coefficients
* cX_reg : c is regular in the height
* pX_reg : c, Δ (its coefficients at z, Z, s_j) and ξ_- are regular in the height
* st_steep_abd : They hold at the start values and after each small change of them. IN WORDS. (a) At the rim cells of Y_i all other Y_l of this pin are positive. (b) An element of F_r that is 0 at the d rim cells of Y_i is a multiple of Y_i. (d) The functions v, v', Y_0, .., Y_(r+1) are independent, where v, v' are two independent functions of (x, X) (that are 0 at pt(x0); this is not needed). Note: `P i` is the parameter (c_i, Δ_i) of Y_i and `p0` is the start value; `rcell .. none`, `rcell .. (some k)` are the evaluations at the d = r+4 rim cells. The neighbourhood does not depend on x0 and K (in the paper K is chosen after the small change). `RimRows` is the choice of ρ and of the ϑ_k; only ϑ_1 > ϑ_2 > ϑ_3 and the bounds are used. `PinNear` is the statement that ε_2 is small.
* st_steep_c : IN WORDS. After a small change of the start values the numbers ξ_(i,k), 1 <= k <= r+3, are rational, and if we keep them fixed, then c_i, Δ_i and ξ_(i,-) are regular functions of the height Z0. Note: `pX R z0 Z s0 (ξ i)` is the parameter of Y_i for the height Z and the fixed numbers ξ_(i,k). For all heights Z near Z0 its larger zeros are the numbers ξ_(i,k) (`rt`), its smaller zero in the first rim place is 2 c - ξ_(i,1) (`rm`), and it is the only parameter with these zeros. Regular = a quotient of polynomials in the height with rational coefficients (`RegH`). The rows R_k and the numbers z0, s0 are rational as in the paper.
* st_steep_e : IN WORDS. There is a positive integer H_0, given by r and ρ only, such that for small ε_2 and all K >= 1: if some element of B or some Y_i is <= 0 at a point with X >= x^2, Z >= z^2 and s in [0,1]^r, then |x|, |z| < H_0 and X, Z < H_0^2 there. Note: `ε` is the bound of the paper's "small ε_2" for the coefficients of B; the elements of B enter only through st:start (coefficients near those of w_0). For the steep caps the pin is in a fixed bounded set that contains all pins of st:start (|x0| <= 2, |z0| <= 1, |Z0| <= 2, |s0_j| <= 1), and the parameter is within 1/2 of the start value, so the claim covers the start values and the small change of (c). The last clause is the bound of the proof that (W4) uses: K |x - x0| < H_0.
-/

/-! # Marked facet steps: steep caps

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section e

variable {r : ℕ}

/-- (e) for the elements of B: a function near w_0 is <= 0 only near the origin -/
theorem steep_e_B {b : FF r} {ε : ℝ} (hε : ε = 1 / (8 * ((r : ℝ) + 3))) (h1 : ∀ k, |b.1 k - (w0 (r := r)).1 k| ≤ ε) (h2 : ∀ j, |b.2 j - (w0 (r := r)).2 j| ≤ ε) {x X z Z : ℝ} {s : Fin r → ℝ} (hx : x ^ 2 ≤ X) (hz : z ^ 2 ≤ Z)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1) (h : ev x X z Z s b ≤ 0) : X + Z < 3 := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε * (r + 3) = 1 / 8 := by rw [hε]; field_simp
  have ε2 : ε ≤ 1 / 24 := by nlinarith
  have X0 : 0 ≤ X := (sq_nonneg x).trans hx
  have Z0 : 0 ≤ Z := (sq_nonneg z).trans hz
  have x1 : |x| ≤ 1 + X := by have := abs_nonneg x; have := sq_abs x; nlinarith [sq_nonneg (|x| - 1)]
  have z1 : |z| ≤ 1 + Z := by have := abs_nonneg z; have := sq_abs z; nlinarith [sq_nonneg (|z| - 1)]
  have t : ∀ a c M : ℝ, |a| ≤ ε → |c| ≤ M → -(ε * M) ≤ a * c := fun a c M ha hc => by
    have : |a * c| ≤ ε * M := by rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) ε0.le
    exact (abs_le.1 this).1
  have S : -(ε * r) ≤ ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j := by
    have : ∑ _j : Fin r, -(ε * 1) ≤ ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j := Finset.sum_le_sum fun j _ => t _ _ 1 (h2 j) (abs_le.2 ⟨by linarith [(hs j).1], (hs j).2⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have e : ev x X z Z s b = (X + Z - 2) / 2 + ((b.1 0 - (w0 (r := r)).1 0) * 1 + (b.1 1 - (w0 (r := r)).1 1) * x + (b.1 2 - (w0 (r := r)).1 2) * X + (b.1 3 - (w0 (r := r)).1 3) * z + (b.1 4 - (w0 (r := r)).1 4) * Z +
      ∑ j, (b.2 j - (w0 (r := r)).2 j) * s j) := by
    rw [ev_app]; simp [w0]; ring
  rw [e] at h
  have a0 := t _ 1 1 (h1 0) (by simp)
  have a1 := t _ x _ (h1 1) x1
  have a2 := t _ X X (h1 2) (abs_of_nonneg X0).le
  have a3 := t _ z _ (h1 3) z1
  have a4 := t _ Z Z (h1 4) (abs_of_nonneg Z0).le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- (e) for the steep caps, with explicit bounds -/
theorem steep_e_Y {C D M0 M1 : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (h0 : M0 = C ^ 2 + D ^ 2 + D + 3 + 2 * r) (h1 : M1 = 2 * C + M0 + 1) {K x0 z0 Z0 : ℝ} (hK : 1 ≤ K) (hx0 : |x0| ≤ 2) (hz0 : |z0| ≤ 1) (hZ0 : |Z0| ≤ 2) {s0 : Fin r → ℝ} (hs0 : ∀ j, |s0 j| ≤ 1)
    {p : SP r} (p1 : |p.1| ≤ C) (p2 : |p.2.1| ≤ D) (p3 : |p.2.2.1 - 1| ≤ 1 / 2) (p4 : ∀ j, |p.2.2.2 j| ≤ 1) {x X z Z : ℝ} {s : Fin r → ℝ} (hx : x ^ 2 ≤ X) (hz : z ^ 2 ≤ Z) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1)
    (h : ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0) : K * |x - x0| ≤ M1 ∧ |x| ≤ 2 + M1 ∧ X ≤ 4 * (2 + M1) + (2 * C * M1 + M0) ∧ Z ≤ 4 * M0 := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [ev_Yc] at h
  obtain ⟨u, hu⟩ : ∃ u, u = K * (x - x0) := ⟨_, rfl⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = K ^ 2 * (X - 2 * x0 * x + x0 ^ 2) := ⟨_, rfl⟩
  have Ξu : u ^ 2 ≤ Ξ := by
    rw [hu, hΞ, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg K)
  rw [← hu, ← hΞ] at h
  have Zp : 0 ≤ Z := (sq_nonneg z).trans hz
  have S : |∑ j, p.2.2.2 j * (s j - s0 j)| ≤ 2 * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ j, |p.2.2.2 j * (s j - s0 j)| ≤ ∑ _j : Fin r, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      have := abs_le.1 (hs0 j)
      have : |s j - s0 j| ≤ 2 := abs_le.2 ⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩
      calc _ ≤ 1 * (2 : ℝ) := mul_le_mul (p4 j) this (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have S := (abs_le.1 S).1
  have q1 : -(D * |z|) - D ≤ p.2.1 * (z - z0) := by
    have : |p.2.1 * (z - z0)| ≤ D * (|z| + 1) := by
      rw [abs_mul]; exact mul_le_mul p2 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hD
    linarith [(abs_le.1 this).1]
  have q2 : D * |z| ≤ Z / 4 + D ^ 2 := by have := sq_abs z; nlinarith [sq_nonneg (|z| / 2 - D)]
  have p3' := abs_le.1 p3
  have q3 : Z / 2 - 3 ≤ p.2.2.1 * (Z - Z0) := by
    have : |p.2.2.1 * Z0| ≤ 3 / 2 * 2 := by rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hZ0 (abs_nonneg _) (by norm_num)
    have := (abs_le.1 this).2
    nlinarith
  have low : Z / 4 - D ^ 2 - D - 3 - 2 * r ≤ Dl z0 Z0 s0 p z Z s := by unfold Dl; linarith
  have p1' : p.1 ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) p1 2
  have sq1 : 0 ≤ u ^ 2 - 2 * p.1 * u + p.1 ^ 2 := by have := sq_nonneg (u - p.1); linarith [show (u - p.1) ^ 2 = u ^ 2 - 2 * p.1 * u + p.1 ^ 2 by ring]
  have Dl1 : Dl z0 Z0 s0 p z Z s ≤ C ^ 2 := by linarith
  have Z4 : Z ≤ 4 * M0 := by rw [h0]; linarith
  have cu : 2 * p.1 * u ≤ 2 * C * |u| := by
    have : |p.1 * u| ≤ C * |u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right p1 (abs_nonneg _)
    linarith [(abs_le.1 this).2]
  have M0p : 0 ≤ M0 := by rw [h0]; positivity
  have Ξ1 : Ξ ≤ 2 * C * |u| + M0 := by rw [h0]; linarith [sq_nonneg C]
  have u1 : |u| ≤ M1 := by
    by_contra k
    push Not at k
    have a1 := sq_abs u
    have a2 : 1 ≤ |u| := by linarith
    have a3 : (2 * C + M0 + 1) * |u| ≤ |u| * |u| := mul_le_mul_of_nonneg_right (by rw [← h1]; exact k.le) (abs_nonneg u)
    have a4 : M0 * 1 ≤ M0 * |u| := mul_le_mul_of_nonneg_left a2 M0p
    have a5 : (2 * C + M0 + 1) * |u| = 2 * C * |u| + M0 * |u| + |u| := by ring
    have a6 : |u| ^ 2 = |u| * |u| := by ring
    linarith
  have uK : K * |x - x0| = |u| := by rw [hu, abs_mul, abs_of_nonneg (show 0 ≤ K by linarith)]
  have d : |x - x0| ≤ M1 := by
    have := abs_nonneg (x - x0)
    have : 1 * |x - x0| ≤ K * |x - x0| := mul_le_mul_of_nonneg_right hK this
    linarith
  have x1 : |x| ≤ 2 + M1 := by
    calc |x| = |x0 + (x - x0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 + M1 := by linarith
  refine ⟨by rw [uK]; exact u1, x1, ?_, Z4⟩
  have Ξ0 : 0 ≤ Ξ := (sq_nonneg u).trans Ξu
  have Ξ2 : X - 2 * x0 * x + x0 ^ 2 ≤ Ξ := by
    have K2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have : 0 ≤ X - 2 * x0 * x + x0 ^ 2 := by nlinarith [sq_nonneg (x - x0)]
    rw [hΞ]; exact le_mul_of_one_le_left this K2
  have x2 : 2 * x0 * x ≤ 4 * (2 + M1) := by
    have : |x0 * x| ≤ 2 * (2 + M1) := by rw [abs_mul]; exact mul_le_mul hx0 x1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 this).2]
  have : 2 * C * |u| ≤ 2 * C * M1 := mul_le_mul_of_nonneg_left u1 (by linarith)
  linarith [sq_nonneg x0]

end e

section reg

/-- a REGULAR FUNCTION of the height at Z0: a quotient of polynomials with rational coefficients, with a denominator that is not 0 at Z0; the formula holds where the denominator is not 0 -/
def RegH (Z0 : ℝ) (f : ℝ → ℝ) : Prop := ∃ N D : Polynomial ℚ, Polynomial.aeval Z0 D ≠ 0 ∧ ∀ Z : ℝ, Polynomial.aeval Z D ≠ 0 → f Z = Polynomial.aeval Z N / Polynomial.aeval Z D

theorem RegH.lin {Z0 : ℝ} {f : ℝ → ℝ} (h : RegH Z0 f) (a b : ℚ) : RegH Z0 fun Z => a * f Z + b := by
  obtain ⟨N, D, h0, h⟩ := h
  refine ⟨Polynomial.C a * N + Polynomial.C b * D, D, h0, fun Z hZ => ?_⟩
  simp only [map_add, map_mul, Polynomial.aeval_C]
  rw [h Z hZ]
  show (a : ℝ) * _ + (b : ℝ) = ((a : ℝ) * _ + (b : ℝ) * _) / _
  field_simp

variable {r : ℕ}

/-- the barycentric coordinates of the pin are affine functions of its height with rational coefficients -/
theorem mu_aff (R : RP r → ℚ) (z0 : ℚ) (s0 : Fin r → ℚ) (k : RP r) : ∃ a b : ℚ, ∀ Z : ℝ, mu (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) k = a + b * Z := by
  rcases k with m | j
  · refine ⟨(-(R (.inl (o1 m)) + R (.inl (o2 m))) * z0 + R (.inl (o1 m)) * R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))) -
      ∑ j, s0 j * ((R (.inr j) ^ 2 - (R (.inl (o1 m)) + R (.inl (o2 m))) * R (.inr j) + R (.inl (o1 m)) * R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m))))),
      1 / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))), fun Z => ?_⟩
    unfold mu ell den
    push_cast
    ring
  · exact ⟨s0 j, 0, fun Z => by show (s0 j : ℝ) = _; simp⟩

/-- c is regular in the height -/
theorem cX_reg (R : RP r → ℚ) (z0 : ℚ) (s0 : Fin r → ℚ) (ξ : RP r → ℚ) {Z0 : ℝ} (h : ∑ k, mu (fun k => (R k : ℝ)) z0 Z0 (fun j => (s0 j : ℝ)) k * (ξ k : ℝ) ≠ 0) :
    RegH Z0 fun Z => cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ) := by
  choose a b hab using mu_aff R z0 s0
  have p : ∀ (g : RP r → ℚ) (Z : ℝ), Polynomial.aeval Z (∑ k, (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) * Polynomial.C (g k)) = ∑ k, mu (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) k * (g k : ℝ) := fun g Z => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hab]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  refine ⟨∑ k, (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) * Polynomial.C (ξ k ^ 2), Polynomial.C 2 * ∑ k, (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) * Polynomial.C (ξ k), ?_, fun Z _ => ?_⟩
  · rw [map_mul, p, Polynomial.aeval_C]
    exact mul_ne_zero (by norm_num) h
  · rw [map_mul, p, p, Polynomial.aeval_C]
    unfold cX
    push_cast
    norm_num

/-- c, Δ (its coefficients at z, Z, s_j) and ξ_- are regular in the height -/
theorem pX_reg (R : RP r → ℚ) (z0 : ℚ) (s0 : Fin r → ℚ) (ξ : RP r → ℚ) {Z0 : ℝ} (h : ∑ k, mu (fun k => (R k : ℝ)) z0 Z0 (fun j => (s0 j : ℝ)) k * (ξ k : ℝ) ≠ 0) :
    RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ)).1) ∧ RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ)).2.1) ∧
      RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ)).2.2.1) ∧ (∀ j, RegH Z0 (fun Z => (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ)).2.2.2 j)) ∧
      RegH Z0 (fun Z => 2 * (pX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) fun k => (ξ k : ℝ)).1 - ξ (.inl 0)) := by
  have c := cX_reg R z0 s0 ξ h
  have co : ∀ (f : ℝ → ℝ) (a b : ℚ), (∀ Z, f Z = a * cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (fun k => (ξ k : ℝ)) + b) → RegH Z0 f := fun f a b hf => by
    have := c.lin a b
    rwa [show f = fun Z => a * cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (fun k => (ξ k : ℝ)) + b from funext hf]
  have dq : ∀ m : Fin 3, den (fun k => (R k : ℝ)) m = (((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m))) : ℚ) : ℝ) := fun m => by unfold den; push_cast; rfl
  refine ⟨c, ?_, ?_, fun j => ?_, ?_⟩
  · refine co _ (-∑ m : Fin 3, 2 * ξ (.inl m) * (R (.inl (o1 m)) + R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))))
      (∑ m : Fin 3, ξ (.inl m) ^ 2 * (R (.inl (o1 m)) + R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m))))) fun Z => ?_
    unfold pX inv
    simp only [dq]
    push_cast
    rw [neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← neg_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => by ring)
  · refine co _ (∑ m : Fin 3, 2 * ξ (.inl m) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m))))) (-∑ m : Fin 3, ξ (.inl m) ^ 2 / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m))))) fun Z => ?_
    unfold pX inv
    simp only [dq]
    push_cast
    rw [Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · have el : ∀ m : Fin 3, ell (fun k => (R k : ℝ)) m (R (.inr j)) ((R (.inr j) : ℝ) ^ 2) = (((R (.inr j) ^ 2 - (R (.inl (o1 m)) + R (.inl (o2 m))) * R (.inr j) + R (.inl (o1 m)) * R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))) : ℚ) : ℝ) := fun m => by
      unfold ell den; push_cast; rfl
    obtain ⟨q, hq⟩ : ∃ q : Fin 3 → ℚ, q = fun m => (R (.inr j) ^ 2 - (R (.inl (o1 m)) + R (.inl (o2 m))) * R (.inr j) + R (.inl (o1 m)) * R (.inl (o2 m))) / ((R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))) := ⟨_, rfl⟩
    have el : ∀ m : Fin 3, ell (fun k => (R k : ℝ)) m (R (.inr j)) ((R (.inr j) : ℝ) ^ 2) = (q m : ℝ) := fun m => by rw [el, hq]
    refine co _ (2 * ξ (.inr j) - ∑ m : Fin 3, 2 * ξ (.inl m) * q m) (-ξ (.inr j) ^ 2 + ∑ m : Fin 3, ξ (.inl m) ^ 2 * q m) fun Z => ?_
    show (2 * cX _ _ Z _ _ * (ξ (.inr j) : ℝ) - (ξ (.inr j) : ℝ) ^ 2) - ∑ m : Fin 3, (2 * cX _ _ Z _ _ * (ξ (.inl m) : ℝ) - (ξ (.inl m) : ℝ) ^ 2) * ell (fun k => (R k : ℝ)) m (R (.inr j)) ((R (.inr j) : ℝ) ^ 2) = _
    simp only [el]
    push_cast
    rw [sub_mul, Finset.sum_mul]
    have : ∑ m : Fin 3, (2 * cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (fun k => (ξ k : ℝ)) * (ξ (.inl m) : ℝ) - (ξ (.inl m) : ℝ) ^ 2) * (q m : ℝ) =
        ∑ m : Fin 3, 2 * (ξ (.inl m) : ℝ) * (q m : ℝ) * cX (fun k => (R k : ℝ)) z0 Z (fun j => (s0 j : ℝ)) (fun k => (ξ k : ℝ)) - ∑ m : Fin 3, (ξ (.inl m) : ℝ) ^ 2 * (q m : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this]; ring
  · refine co _ 2 (-ξ (.inl 0)) fun Z => ?_
    show 2 * cX _ _ Z _ _ - _ = _
    push_cast; ring

end reg

section all

variable {r : ℕ}

/-- they hold at the start values and after each small change of them.
IN WORDS. (a) At the rim cells of Y_i all other Y_l of this pin are positive. (b) An element of F_r that is 0 at the d rim cells of Y_i is a multiple of Y_i. (d) The functions v, v', Y_0, .., Y_(r+1) are independent, where v, v' are
two independent functions of (x, X) (that are 0 at pt(x0); this is not needed).
HAND PROOF. (a) By (eq:steep) Y_i is (ξ - ρ C)^2 minus a bracket between 1/2 and 2 at the rim places (`bracket`), so |ξ - ρ C| < 3/2 at a zero, and there Y_l = (ξ - ρ C - ρ (C' - C))^2 minus a bracket is positive, because
ρ >= 900. (b) Subtract a multiple of Y_i to remove X. The two zeros in the rim place 1 remove x, and the rest is an affine function of (z, Z, s) that is 0 at the r+3 rim places, which are affinely independent.
(d) Modulo functions of (x, X) only the linear parts of the Δ_i count; at the start values these are the rows (-2 z0 - ρ((i+1)^2-1), 1, b_i), which are independent. All conditions are open.
FIDELITY. `P i` is the parameter (c_i, Δ_i) of Y_i and `p0` is the start value; `rcell .. none`, `rcell .. (some k)` are the evaluations at the d = r+4 rim cells. The neighbourhood does not depend on x0 and K (in the paper K is chosen after
the small change). `RimRows` is the choice of ρ and of the ϑ_k; only ϑ_1 > ϑ_2 > ϑ_3 and the bounds are used. `PinNear` is the statement that ε_2 is small. -/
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
      exact this.continuousAt.eventually (lt_mem_nhds (steep_a h hp q k (sq i k)))
  have E3 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ i l, l ≠ i → 0 < rm R z0 Z0 s0 (P i) ^ 2 - 2 * (P l).1 * rm R z0 Z0 s0 (P i) + Dk R z0 Z0 s0 (P l) (.inl 0) := eventually_all.2 fun i => eventually_all.2 fun l => by
    by_cases q : l = i
    · exact Eventually.of_forall fun _ k => absurd q k
    · have c1 := (rm_cont R z0 Z0 s0).comp (cP i); have c2 := (Dk_cont R z0 Z0 s0 (.inl 0)).comp (cP l); have c3 := continuous_fst.comp (cP l)
      have : Continuous fun P : Fin (r + 2) → SP r => rm R z0 Z0 s0 (P i) ^ 2 - 2 * (P l).1 * rm R z0 Z0 s0 (P i) + Dk R z0 Z0 s0 (P l) (.inl 0) := ((c1.pow 2).sub ((continuous_const.mul c3).mul c1)).add c2
      exact (this.continuousAt.eventually (lt_mem_nhds (steep_a h hp q (.inl 0) (sqm i)))).mono fun _ h _ => h
  have E4 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), LinearIndependent ℝ fun i => (P i).2 := by
    have : Continuous fun P : Fin (r + 2) → SP r => fun i => (P i).2 := continuous_pi fun i => continuous_snd.comp (cP i)
    exact this.continuousAt.eventually ((isOpen_setOf_linearIndependent (𝕜 := ℝ)).mem_nhds (lin_indep h.big.2.ne'))
  filter_upwards [E1, E2, E3, E4] with P b1 b2 b3 b4 K x0 hK
  have g01 : R (.inl 0) ≠ R (.inl 1) := h.d01.ne'
  have g12 : R (.inl 1) ≠ R (.inl 2) := h.d12.ne'
  have g02 : R (.inl 0) ≠ R (.inl 2) := (h.d12.trans h.d01).ne'
  refine ⟨fun i c => ?_, fun i l hil c => ?_, fun i e he => steep_b g01 g02 g12 hK x0 z0 Z0 s0 (P i) (b1 i) e he, fun v v' hv hv' hi => steep_d b4 K x0 z0 Z0 s0 hv hv' hi⟩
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

/--
IN WORDS. After a small change of the start values the numbers ξ_(i,k), 1 <= k <= r+3, are rational, and if we keep them fixed, then c_i, Δ_i and ξ_(i,-) are regular functions of the height Z0.
HAND PROOF. For the barycentric coordinates μ_k of the pin with respect to the rim places the equations Δ(ζ_k) = 2 c ξ_k - ξ_k^2 and Δ(ζ_0) = 0 give c = Σ μ_k ξ_k^2/(2 Σ μ_k ξ_k), if Σ μ_k ξ_k is not 0. This sum is not 0 after a small
change: move the values of Δ at the places 1 and 3 along the line on which Σ μ_k Δ(ζ_k) = 0 stays; μ_1 and μ_3 are positive, and the sum μ_1 √(u + μ_3 t) + μ_3 √(v - μ_1 t) takes each value for at most two t (three equal values would give
A - A' = B - B' and μ_1 (A - A') = - μ_3 (B - B')). Then the map from the zeros to the parameters is continuous, so we may take rational zeros. The μ_k are affine in Z0.
FIDELITY. `pX R z0 Z s0 (ξ i)` is the parameter of Y_i for the height Z and the fixed numbers ξ_(i,k). For all heights Z near Z0 its larger zeros are the numbers ξ_(i,k) (`rt`), its smaller zero in the first rim place is 2 c - ξ_(i,1) (`rm`), and it
is the only parameter with these zeros. Regular = a quotient of polynomials in the height with rational coefficients (`RegH`). The rows R_k and the numbers z0, s0 are rational as in the paper. -/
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
  obtain ⟨m0, m2⟩ := mu_pos h hp
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, sub⟩ := hU
  have := fun i => steep_c (R := fun k => (R k : ℝ)) g01 g02 g12 m0 m2 (p := p0 ρ (z0 : ℝ) i) (fun k => by linarith [(bracket h hp i k).1]) (ht i)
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

/--
IN WORDS. There is a positive integer H_0, given by r and ρ only, such that for small ε_2 and all K >= 1: if some element of B or some Y_i is <= 0 at a point with X >= x^2, Z >= z^2 and s in [0,1]^r, then |x|, |z| < H_0 and X, Z < H_0^2 there.
HAND PROOF. For B we get X + Z <= 2 up to small terms. If Y_i <= 0, then (ξ - c)^2 + Δ <= c^2, where Δ is about Z plus a linear function of z and bounded terms, and Z >= z^2; so z, Z, ξ are bounded, and then Ξ, x = x0 + ξ/K and X = 2 x0 x - x0^2 + Ξ/K^2.
FIDELITY. `ε` is the bound of the paper's "small ε_2" for the coefficients of B; the elements of B enter only through st:start (coefficients near those of w_0). For the steep caps the pin is in a fixed bounded set that contains all pins of
st:start (|x0| <= 2, |z0| <= 1, |Z0| <= 2, |s0_j| <= 1), and the parameter is within 1/2 of the start value, so the claim covers the start values and the small change of (c). The last clause is the bound of the proof that (W4) uses: K |x - x0| < H_0. -/
theorem st_steep_e (r : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (H0 : ℕ) (ε : ℝ), 0 < H0 ∧ 0 < ε ∧ ∀ (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ j, 0 ≤ s j ∧ s j ≤ 1) →
      (∀ b : FF r, (∀ k, |b.1 k - (w0 (r := r)).1 k| ≤ ε) → (∀ j, |b.2 j - (w0 (r := r)).2 j| ≤ ε) → ev x X z Z s b ≤ 0 → |x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧
      ∀ (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ), 1 ≤ K → |x0| ≤ 2 → |z0| ≤ 1 → |Z0| ≤ 2 → (∀ j, |s0 j| ≤ 1) → ∀ (i : Fin (r + 2)) (p : SP r), ‖p - p0 ρ z0 i‖ ≤ 1 / 2 → ev x X z Z s (Yc K x0 z0 Z0 s0 p) ≤ 0 →
        (|x| < H0 ∧ |z| < H0 ∧ X < (H0 : ℝ) ^ 2 ∧ Z < (H0 : ℝ) ^ 2) ∧ K * |x - x0| < H0 := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨C, hC⟩ : ∃ C, C = ρ * (r + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 3 + ρ * (r + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨M0, h0⟩ : ∃ M0, M0 = C ^ 2 + D ^ 2 + D + 3 + 2 * r := ⟨_, rfl⟩
  obtain ⟨M1, h1⟩ : ∃ M1, M1 = 2 * C + M0 + 1 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have M00 : 0 ≤ M0 := by rw [h0]; positivity
  have M10 : 0 ≤ M1 := by rw [h1]; positivity
  have CM : 0 ≤ 2 * C * M1 := by positivity
  obtain ⟨H, hH⟩ := exists_nat_gt (4 * (2 + M1) + (2 * C * M1 + M0) + 4 * M0 + 2)
  have H1 : (2 : ℝ) < H := by linarith
  have H2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
  refine ⟨H, 1 / (8 * ((r : ℝ) + 3)), by exact_mod_cast (by linarith : (0 : ℝ) < H), by positivity, fun x X z Z s hx hz hs => ⟨fun b b1 b2 hb => ?_, fun K x0 z0 Z0 s0 hK a1 a2 a3 a4 i p hp hY => ?_⟩⟩
  · have := steep_e_B rfl b1 b2 hx hz hs hb
    have X0 : 0 ≤ X := (sq_nonneg x).trans hx
    have Z0 : 0 ≤ Z := (sq_nonneg z).trans hz
    refine ⟨abs_lt_of_sq_lt_sq (by nlinarith) (by linarith), abs_lt_of_sq_lt_sq (by nlinarith) (by linarith), by nlinarith, by nlinarith⟩
  · have n1 : |p.1 - (p0 (r := r) ρ z0 i).1| ≤ 1 / 2 := (norm_fst_le (p - p0 ρ z0 i)).trans hp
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
    obtain ⟨w0', w1, w2, w3⟩ := steep_e_Y C0 D0 h0 h1 hK a1 a2 a3 a4 q1 q2 n3 q4 hx hz hs hY
    refine ⟨⟨by linarith, abs_lt_of_sq_lt_sq (by linarith) (by linarith), by linarith, by linarith⟩, by linarith⟩

end all

end PaperM
