/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowPlace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_start. As in the paper. For w_ν: solve w_ν = 0 on X = x^2 for Z; the limit for δ -> 0 is 2 - x^2. Take a vector n with n_1 != 0 whose only minimum on the vertices f_ν' is at ν, and x with the sign of n_1 and x^2 - 1 = ϰ (n_2/n_1) x, z = ϰ x n_3/n_1, s_j - 1/2 = ϰ x n_(3+j)/n_1. There w_ν' - w_ν is δ (x/n_1) (f_ν' - f_ν).n up to a term o(δ), so it is positive for small δ. For g_i: go from q_0 along d_i to the point q* with X = x^2; there w_ν = 0 for ν in i, w_ν >= 0 for all ν, and 1 - w_0/t_i < 0 for large K_0, so g_i < 0 there, and g_i' > 0 for small γ, because the facet i' has a vertex outside of i. At the points of the w_ν all g_i are positive for small γ, because each facet has a vertex other than ν.

Definitions. `co1`: The coefficient number k at 1, x, X, z, Z. `co2`: The coefficient at s_j. `StartOK`: THE CLAIMS OF st:start for given numbers ϰ, δ, K_0, γ: here b runs over the list B of all w_ν and all g_i at the start values, m = (m_i), s = (s_i).

=== STATEMENTS
* vert0 : a vertex is the only minimum of a linear function with a first coordinate that is not 0
* point_w : THE POINT FOR w_ν: small ϰ, then small δ
* point_g : THE POINT FOR g_i: the ray from q_0 along d_i meets X = x^2 at the parameter δ u
* small_g : a small multiple of γ does not change a strict inequality
* start_all : THE STEP st:start with the order of the choices: small ϰ, then small δ, then large K_0, then small γ
* rat_small : a rational number in a set that holds for all small positive numbers
* st_start : IN WORDS. Let ε > 0. For suitable ϰ, δ, K_0, γ the following holds at the parameter λ^1 = (m_i, s_i) and the start values of G. All elements of the list B (all w_ν and all g_i) differ from w_0 by less than ε in each coefficient, and the segments [q_0, r_i] are in the ε-ball of q_0. At q_0 the w_ν are 0 and the g_i are positive. At r_i the w_ν with ν in i and g_i are 0 and all other elements of B are positive. For each b in B the open set O_b contains points with |x| within ε of 1, |z| < ε and |s_j - 1/2| < ε. Note: The polytope Φ of the star enters through `StarPoly` (its five fields are elementary facts on polytopes, stated there), and with m^i_1 != 0 as in the paper. The numbers ϰ, δ, K_0, γ are rational and positive. The ball is the ball of the maximum norm. `LL b` is L_b, and `zpos` says that the factor of b = β_b (Z - L_b) is positive. The set O_b is open since it is given by strict inequalities of continuous functions; the claim that it contains the points is the field `pin`. `start_all` gives more: the numbers can be chosen in the order ϰ, δ, K_0, γ, each from an open interval at 0 or at infinity.
-/

/-! # Marked facet steps: window start

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

variable {r : ℕ} {I V : Type} [Fintype V]

/-- the coefficient number k at 1, x, X, z, Z -/
noncomputable def co1 (k : Fin 5) : FF r →ₗ[ℝ] ℝ := (LinearMap.proj k).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))

/-- the coefficient at s_j -/
noncomputable def co2 (j : Fin r) : FF r →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (LinearMap.snd ℝ F5 (Fin r → ℝ))

/-- THE CLAIMS OF st:start for given numbers ϰ, δ, K_0, γ: here b runs over the list B of all w_ν and all g_i at the start values, m = (m_i), s = (s_i) -/
structure StartOK (ε ka δ K0 γ : ℝ) (inc : V → I → Prop) (m : I → FV r) (s : I → ℝ) (f : V → FV r) (b : V ⊕ I → FF r) : Prop where
  /-- each coefficient of b differs from that of w_0 by less than ε -/
  close : ∀ a, (∀ k, |(b a).1 k - (w0 (r := r)).1 k| < ε) ∧ ∀ j, |(b a).2 j - (w0 (r := r)).2 j| < ε
  /-- the coefficient at Z is positive, so b = b_Z (Z - L_b) on X = x^2 -/
  zpos : ∀ a, 0 < (b a).1 4
  /-- t_i = 1/(K_0+s_i) > 0 and the points of the segment [q_0, r_i] differ from q_0 by less than ε in each coordinate -/
  seg : ∀ i, 0 < K0 + s i ∧ ∀ τ, 0 ≤ τ → τ ≤ 1 / (K0 + s i) → |τ * ((m i).1 0 / δ)| < ε ∧ |τ * (1 + ka * (m i).1 1 / δ)| < ε ∧ |τ * (ka * (m i).1 2 / δ)| < ε ∧ |τ * (1 - ka * (m i).1 1 / δ)| < ε ∧
    ∀ j, |τ * (ka * (m i).2 j / δ)| < ε
  /-- at q_0 the w_ν are 0 and the g_i are positive -/
  atq : (∀ ν, evq (b (.inl ν)) = 0) ∧ ∀ i, 0 < evq (b (.inr i))
  /-- at r_i the w_ν with ν in i and g_i are 0 and all others are positive -/
  atr : ∀ i, (∀ ν, 0 ≤ evr ka δ K0 (m i, s i) (b (.inl ν)) ∧ (evr ka δ K0 (m i, s i) (b (.inl ν)) = 0 ↔ inc ν i)) ∧ evr ka δ K0 (m i, s i) (b (.inr i)) = 0 ∧
    ∀ i', i' ≠ i → 0 < evr ka δ K0 (m i, s i) (b (.inr i'))
  /-- the open set O_b contains a point with |x| near 1, z near 0 and s_j near 1/2 -/
  pin : ∀ a, ∃ (x z : ℝ) (t : Fin r → ℝ), |(|x|) - 1| < ε ∧ |z| < ε ∧ (∀ j, |t j - 1 / 2| < ε) ∧
    (∀ a', a' ≠ a → LL (b a') x z t < LL (b a) x z t) ∧ z ^ 2 + 1 / 2 < LL (b a) x z t ∧ ∀ j, 0 < t j ∧ t j < 1

/-! ### Preparations -/
theorem wv4 (ka δ : ℝ) (f : V → FV r) (ν : V) : (wv ka δ f ν).1 4 = 1 / 2 - δ * ((f ν).1 1 / ka / 2) := by
  unfold wv Lam0 w0; simp; ring

theorem LL_wv (ka δ : ℝ) (f : V → FV r) (ν : V) (x z : ℝ) (t : Fin r → ℝ) : LL (wv ka δ f ν) x z t =
    -(-1 + x ^ 2 / 2 + δ * (-(∑ j, (f ν).2 j / ka) / 2 + (f ν).1 0 * x + (f ν).1 1 / ka / 2 * x ^ 2 + (f ν).1 2 / ka * z + ∑ j, (f ν).2 j / ka * t j)) / (1 / 2 - δ * ((f ν).1 1 / ka / 2)) := by
  unfold LL
  rw [wv4]
  congr 2
  have e2 : ∑ j, (1 * 0 + δ * ((f ν).2 j / ka)) * t j = δ * ∑ j, (f ν).2 j / ka * t j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [wv, Lam0, w0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [e2]
  simp
  ring

theorem LL_lt {b : FF r} (h : 0 < b.1 4) {x z Z : ℝ} {t : Fin r → ℝ} : LL b x z t < Z ↔ 0 < ev x (x ^ 2) z Z t b := by
  rw [ev_LL h.ne', mul_pos_iff_of_pos_left h, sub_pos]

theorem LL_le {b : FF r} (h : 0 < b.1 4) {x z Z : ℝ} {t : Fin r → ℝ} : LL b x z t ≤ Z ↔ 0 ≤ ev x (x ^ 2) z Z t b := by
  rw [ev_LL h.ne', mul_nonneg_iff_of_pos_left h, sub_nonneg]

theorem lt_LL {b : FF r} (h : 0 < b.1 4) {x z Z : ℝ} {t : Fin r → ℝ} : Z < LL b x z t ↔ ev x (x ^ 2) z Z t b < 0 := by
  rw [ev_LL h.ne']
  constructor
  · intro k; exact mul_neg_of_pos_of_neg h (sub_neg.2 k)
  · intro k; by_contra q; exact absurd k (not_lt.2 (mul_nonneg h.le (sub_nonneg.2 (not_lt.1 q))))

/-- a vertex is the only minimum of a linear function with a first coordinate that is not 0 -/
theorem vert0 {m : I → FV r} {f : V → FV r} {inc : V → I → Prop} (P : StarPoly m f inc) (ν : V) : ∃ n : FV r, n.1 0 ≠ 0 ∧ ∀ ν', ν' ≠ ν → dt n (f ν) < dt n (f ν') := by
  obtain ⟨n, hn⟩ := P.vert ν
  have val : ∀ (t : ℝ) (g : FV r), dt (n.1 + Pi.single 0 t, n.2) g = dt n g + t * g.1 0 := fun t g => by unfold dt; simp; ring
  have e1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ν', ν' ≠ ν → dt n (f ν) + t * (f ν).1 0 < dt n (f ν') + t * (f ν').1 0 := eventually_all.2 fun ν' => by
    by_cases h : ν' = ν
    · exact Eventually.of_forall fun _ k => absurd h k
    · have c : ContinuousAt (fun t : ℝ => (dt n (f ν') + t * (f ν').1 0) - (dt n (f ν) + t * (f ν).1 0)) 0 := by fun_prop
      refine nhdsWithin_le_nhds ((c.eventually (lt_mem_nhds ?_)).mono fun _ h _ => sub_pos.1 h)
      have := hn ν' h; simp; linarith
  have e2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, n.1 0 + t ≠ 0 := by
    by_cases h : n.1 0 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h, zero_add]; exact ht
    · have c : ContinuousAt (fun t : ℝ => n.1 0 + t) 0 := by fun_prop
      exact nhdsWithin_le_nhds (c.eventually (isOpen_ne.mem_nhds (by simpa using h)))
  obtain ⟨t, h1, h2⟩ := (e1.and e2).exists
  refine ⟨(n.1 + Pi.single 0 t, n.2), by simpa using h2, fun ν' h => ?_⟩
  rw [val, val]; exact h1 ν' h

/-- THE POINT FOR w_ν: small ϰ, then small δ -/
theorem point_w {m : I → FV r} {f : V → FV r} {inc : V → I → Prop} (P : StarPoly m f inc) {ε : ℝ} (hε : 0 < ε) (ν : V) :
    ∀ᶠ ka : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (x z : ℝ) (t : Fin r → ℝ), |(|x|) - 1| < ε ∧ |z| < ε ∧ (∀ j, |t j - 1 / 2| < ε) ∧
      (∀ ν', ν' ≠ ν → LL (wv ka δ f ν') x z t < LL (wv ka δ f ν) x z t) ∧ z ^ 2 + 1 / 2 < LL (wv ka δ f ν) x z t ∧ ∀ j, 0 < t j ∧ t j < 1 := by
  obtain ⟨n, n0, hn⟩ := vert0 P ν
  obtain ⟨sg, sg1, sg2⟩ : ∃ sg : ℝ, |sg| = 1 ∧ 0 < sg * n.1 0 := by
    rcases lt_or_gt_of_ne n0 with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have sg3 : sg ^ 2 = 1 := by rw [← sq_abs, sg1, one_pow]
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun ka => (ka * (n.1 1 / n.1 0) + sg * √((ka * (n.1 1 / n.1 0)) ^ 2 + 4)) / 2 := ⟨_, rfl⟩
  have cX : Continuous X := by rw [hX]; fun_prop
  have X0 : X 0 = sg := by
    rw [hX]; show (0 * _ + sg * √((0 * _) ^ 2 + 4)) / 2 = sg
    rw [zero_mul, zero_pow (by norm_num), zero_add, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have Xq : ∀ ka, X ka ^ 2 - 1 = ka * (n.1 1 / n.1 0) * X ka := fun ka => by
    rw [hX]
    have := Real.sq_sqrt (show 0 ≤ (ka * (n.1 1 / n.1 0)) ^ 2 + 4 by positivity)
    linear_combination (this * sg ^ 2 + ((ka * (n.1 1 / n.1 0)) ^ 2 + 4) * sg3) / 4
  have a1 : ∀ᶠ ka : ℝ in 𝓝 0, |(|X ka|) - 1| < ε := by
    have c : Continuous fun ka => |(|X ka|) - 1| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_); show |(|X 0|) - 1| < ε; rw [X0, sg1]; simpa using hε
  have a2 : ∀ᶠ ka : ℝ in 𝓝 0, |ka * X ka * (n.1 2 / n.1 0)| < ε := by
    have c : Continuous fun ka => |ka * X ka * (n.1 2 / n.1 0)| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_); simpa using hε
  have a3 : ∀ᶠ ka : ℝ in 𝓝 0, ∀ j, |ka * X ka * (n.2 j / n.1 0)| < min ε (1 / 2) := eventually_all.2 fun j => by
    have c : Continuous fun ka => |ka * X ka * (n.2 j / n.1 0)| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_); simpa using hε
  have a4 : ∀ᶠ ka : ℝ in 𝓝 0, 0 < 2 - X ka ^ 2 - ((ka * X ka * (n.1 2 / n.1 0)) ^ 2 + 1 / 2) := by
    have c : Continuous fun ka => 2 - X ka ^ 2 - ((ka * X ka * (n.1 2 / n.1 0)) ^ 2 + 1 / 2) := by fun_prop
    refine c.continuousAt.eventually (lt_mem_nhds ?_); show 0 < 2 - X 0 ^ 2 - ((0 * X 0 * _) ^ 2 + 1 / 2); rw [X0, sg3]; norm_num
  have a5 : ∀ᶠ ka : ℝ in 𝓝 0, 0 < X ka * n.1 0 := by
    have c : Continuous fun ka => X ka * n.1 0 := by fun_prop
    refine c.continuousAt.eventually (lt_mem_nhds ?_); show 0 < X 0 * _; rw [X0]; exact sg2
  filter_upwards [nhdsWithin_le_nhds a1, nhdsWithin_le_nhds a2, nhdsWithin_le_nhds a3, nhdsWithin_le_nhds a4, nhdsWithin_le_nhds a5, self_mem_nhdsWithin] with ka b1 b2 b3 b4 b5 hka
  have hka : 0 < ka := hka
  obtain ⟨x, hx⟩ : ∃ x, x = X ka := ⟨_, rfl⟩
  have xq := Xq ka
  rw [← hx] at b1 b2 b3 b4 b5 xq
  obtain ⟨z, hz⟩ : ∃ z, z = ka * x * (n.1 2 / n.1 0) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin r → ℝ, t = fun j => 1 / 2 + ka * x * (n.2 j / n.1 0) := ⟨_, rfl⟩
  rw [← hz] at b2 b4
  have t1 : ∀ j, |t j - 1 / 2| < min ε (1 / 2) := fun j => by rw [ht]; simpa using b3 j
  have L0 : ∀ ν', LL (wv ka 0 f ν') x z t = 2 - x ^ 2 := fun ν' => by rw [LL_wv]; ring
  have cL : ∀ ν', ContinuousAt (fun δ => LL (wv ka δ f ν') x z t) 0 := fun ν' => by
    simp only [LL_wv]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have c1 : ∀ᶠ δ : ℝ in 𝓝 0, z ^ 2 + 1 / 2 < LL (wv ka δ f ν) x z t := (cL ν).eventually (lt_mem_nhds (by beta_reduce; rw [L0]; linarith))
  have c2 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ ν', 0 < (wv ka δ f ν').1 4 := eventually_all.2 fun ν' => by
    have : ContinuousAt (fun δ => (wv ka δ f ν').1 4) 0 := by simp only [wv4]; fun_prop
    exact this.eventually (lt_mem_nhds (by beta_reduce; rw [wv4]; norm_num))
  have c3 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ ν', ν' ≠ ν → 0 < ((f ν').1 0 - (f ν).1 0) * x + ((f ν').1 1 - (f ν).1 1) / ka * ((x ^ 2 - LL (wv ka δ f ν) x z t) / 2) + ((f ν').1 2 - (f ν).1 2) / ka * z +
      ∑ j, ((f ν').2 j - (f ν).2 j) / ka * (t j - 1 / 2) := eventually_all.2 fun ν' => by
    by_cases h : ν' = ν
    · exact Eventually.of_forall fun _ k => absurd h k
    · have c := cL ν
      have : ContinuousAt (fun δ => ((f ν').1 0 - (f ν).1 0) * x + ((f ν').1 1 - (f ν).1 1) / ka * ((x ^ 2 - LL (wv ka δ f ν) x z t) / 2) + ((f ν').1 2 - (f ν).1 2) / ka * z +
        ∑ j, ((f ν').2 j - (f ν).2 j) / ka * (t j - 1 / 2)) 0 := by
        refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add continuousAt_const (continuousAt_const.mul ((continuousAt_const.sub c).div_const _))) continuousAt_const) continuousAt_const
      refine (this.eventually (lt_mem_nhds ?_)).mono fun _ h _ => h
      beta_reduce
      rw [L0]
      have s1 : ∑ j, ((f ν').2 j - (f ν).2 j) / ka * (t j - 1 / 2) = x / n.1 0 * (∑ j, n.2 j * (f ν').2 j - ∑ j, n.2 j * (f ν).2 j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ht]; field_simp; ring
      have s2 : (x ^ 2 - (2 - x ^ 2)) / 2 = ka * (n.1 1 / n.1 0) * x := by rw [← xq]; ring
      have s3 : 0 < x / n.1 0 := by
        have : x / n.1 0 = x * n.1 0 / n.1 0 ^ 2 := by field_simp
        rw [this]; positivity
      have s4 := mul_pos s3 (sub_pos.2 (hn ν' h))
      rw [s1, s2, hz]
      unfold dt at s4
      refine lt_of_lt_of_eq s4 ?_
      field_simp
      ring
  filter_upwards [nhdsWithin_le_nhds c1, nhdsWithin_le_nhds c2, nhdsWithin_le_nhds c3, self_mem_nhdsWithin] with δ d1 d2 d3 hδ
  have hδ : 0 < δ := hδ
  refine ⟨x, z, t, b1, b2, fun j => (t1 j).trans_le (min_le_left _ _), fun ν' h => ?_, d1, fun j => ?_⟩
  · rw [LL_lt (d2 ν')]
    have e0 : ev x (x ^ 2) z (LL (wv ka δ f ν) x z t) t (wv ka δ f ν) = 0 := by rw [ev_LL (d2 ν).ne', sub_self, mul_zero]
    have e1 := mul_pos hδ (d3 ν' h)
    refine lt_of_lt_of_eq e1 ?_
    rw [← sub_zero (ev x (x ^ 2) z _ t (wv ka δ f ν')), ← e0]
    unfold wv at *
    rw [ev_Lam0, ev_Lam0]
    have : ∑ j, ((f ν').2 j - (f ν).2 j) / ka * (t j - 1 / 2) = ∑ j, (f ν').2 j / ka * (t j - 1 / 2) - ∑ j, (f ν).2 j / ka * (t j - 1 / 2) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  · have := abs_lt.1 ((t1 j).trans_le (min_le_right _ _))
    constructor <;> linarith [this.1, this.2]

/-- THE POINT FOR g_i: the ray from q_0 along d_i meets X = x^2 at the parameter δ u -/
theorem point_g (n : FV r) (n0 : n.1 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ka : ℝ in 𝓝 0, ∀ᶠ δ : ℝ in 𝓝 0, ∃ u : ℝ, 0 < u ∧ (u * n.1 0) ^ 2 = 1 + u * (δ + ka * n.1 1) ∧ |(|u * n.1 0|) - 1| < ε ∧ |u * (ka * n.1 2)| < ε ∧ (∀ j, |u * (ka * n.2 j)| < min ε (1 / 2)) ∧
      (u * (ka * n.1 2)) ^ 2 + 1 / 2 < 1 + u * (δ - ka * n.1 1) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ → ℝ, u = fun p => ((p.2 + p.1 * n.1 1) + √((p.2 + p.1 * n.1 1) ^ 2 + 4 * n.1 0 ^ 2)) / (2 * n.1 0 ^ 2) := ⟨_, rfl⟩
  have cu : Continuous u := by rw [hu]; fun_prop
  have n2 : 0 < n.1 0 ^ 2 := by positivity
  have u0 : u (0, 0) = 1 / |n.1 0| := by
    rw [hu]
    show ((0 + 0 * _) + √((0 + 0 * _) ^ 2 + 4 * n.1 0 ^ 2)) / _ = _
    rw [zero_mul, zero_add, zero_pow (by norm_num), zero_add, zero_add, show 4 * n.1 0 ^ 2 = (2 * |n.1 0|) ^ 2 by rw [mul_pow, sq_abs]; norm_num, Real.sqrt_sq (by positivity), ← sq_abs (n.1 0)]
    have : |n.1 0| ≠ 0 := abs_ne_zero.2 n0
    field_simp
  have uq : ∀ p : ℝ × ℝ, (u p * n.1 0) ^ 2 = 1 + u p * (p.2 + p.1 * n.1 1) := fun p => by
    obtain ⟨b, hb⟩ : ∃ b, b = p.2 + p.1 * n.1 1 := ⟨_, rfl⟩
    have := Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * n.1 0 ^ 2 by positivity)
    have e : u p = (b + √(b ^ 2 + 4 * n.1 0 ^ 2)) / (2 * n.1 0 ^ 2) := by rw [hu, hb]
    rw [e, ← hb]
    field_simp
    linear_combination this
  have ab : |n.1 0| ≠ 0 := abs_ne_zero.2 n0
  have a0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < u p := cu.continuousAt.eventually (lt_mem_nhds (by rw [u0]; positivity))
  have a1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), |(|u p * n.1 0|) - 1| < ε := by
    have c : Continuous fun p => |(|u p * n.1 0|) - 1| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_)
    show |(|u (0, 0) * n.1 0|) - 1| < ε
    rw [u0, abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel ab]; simpa using hε
  have a2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), |u p * (p.1 * n.1 2)| < ε := by
    have c : Continuous fun p : ℝ × ℝ => |u p * (p.1 * n.1 2)| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_); simpa using hε
  have a3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ j, |u p * (p.1 * n.2 j)| < min ε (1 / 2) := eventually_all.2 fun j => by
    have c : Continuous fun p : ℝ × ℝ => |u p * (p.1 * n.2 j)| := by fun_prop
    refine c.continuousAt.eventually (gt_mem_nhds ?_); simpa using hε
  have a4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < 1 + u p * (p.2 - p.1 * n.1 1) - ((u p * (p.1 * n.1 2)) ^ 2 + 1 / 2) := by
    have c : Continuous fun p : ℝ × ℝ => 1 + u p * (p.2 - p.1 * n.1 1) - ((u p * (p.1 * n.1 2)) ^ 2 + 1 / 2) := by fun_prop
    refine c.continuousAt.eventually (lt_mem_nhds ?_); norm_num
  have a : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∃ u : ℝ, 0 < u ∧ (u * n.1 0) ^ 2 = 1 + u * (p.2 + p.1 * n.1 1) ∧ |(|u * n.1 0|) - 1| < ε ∧ |u * (p.1 * n.1 2)| < ε ∧ (∀ j, |u * (p.1 * n.2 j)| < min ε (1 / 2)) ∧
      (u * (p.1 * n.1 2)) ^ 2 + 1 / 2 < 1 + u * (p.2 - p.1 * n.1 1) := by
    filter_upwards [a0, a1, a2, a3, a4] with p b0 b1 b2 b3 b4
    exact ⟨u p, b0, uq p, b1, b2, b3, by linarith⟩
  exact a.curry_nhds

theorem wv_co1 (ka δ : ℝ) (f : V → FV r) (ν : V) (k : Fin 5) : (wv ka δ f ν).1 k - (w0 (r := r)).1 k = δ * (![-(∑ j, (f ν).2 j / ka) / 2, (f ν).1 0, (f ν).1 1 / ka / 2, (f ν).1 2 / ka, -((f ν).1 1 / ka / 2)] : Fin 5 → ℝ) k := by
  simp only [wv, Lam0, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem wv_co2 (ka δ : ℝ) (f : V → FV r) (ν : V) (j : Fin r) : (wv ka δ f ν).2 j - (w0 (r := r)).2 j = δ * ((f ν).2 j / ka) := by
  simp only [wv, Lam0, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- a small multiple of γ does not change a strict inequality -/
theorem small_g (a b : ℝ) (h : 0 < a) : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < a + γ * b := by
  have c : ContinuousAt (fun γ : ℝ => a + γ * b) 0 := by fun_prop
  exact nhdsWithin_le_nhds (c.eventually (lt_mem_nhds (by simpa using h)))

theorem small_a (a b ε : ℝ) (h : |a| < ε) : ∀ᶠ γ : ℝ in 𝓝[>] 0, |a + γ * b| < ε := by
  have c : ContinuousAt (fun γ : ℝ => |a + γ * b|) 0 := by fun_prop
  exact nhdsWithin_le_nhds (c.eventually (gt_mem_nhds (by simpa using h)))

/-- THE STEP st:start with the order of the choices: small ϰ, then small δ, then large K_0, then small γ -/
theorem start_all [Finite I] {m : I → FV r} {s : I → ℝ} {f : V → FV r} {inc : V → I → Prop} (P : StarPoly m f inc) (hm : ∀ i, (m i).1 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ka : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ K0 : ℝ in atTop, ∀ᶠ γ : ℝ in 𝓝[>] 0,
      StartOK ε ka δ K0 γ inc m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ inc f fun i => (m i, s i))) := by
  filter_upwards [eventually_all.2 fun ν => point_w P hε ν, eventually_all.2 fun i => nhdsWithin_le_nhds (point_g (m i) (hm i) hε), self_mem_nhdsWithin] with ka A1 A2 hka
  have hka : 0 < ka := hka
  have A3 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ ν, 0 < (wv ka δ f ν).1 4 := eventually_all.2 fun ν => by
    have : ContinuousAt (fun δ => (wv ka δ f ν).1 4) 0 := by simp only [wv4]; fun_prop
    exact this.eventually (lt_mem_nhds (by beta_reduce; rw [wv4]; norm_num))
  have A4 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ ν, (∀ k, |(wv ka δ f ν).1 k - (w0 (r := r)).1 k| < ε) ∧ ∀ j, |(wv ka δ f ν).2 j - (w0 (r := r)).2 j| < ε := by
    refine eventually_all.2 fun ν => (eventually_all.2 fun k => ?_).and (eventually_all.2 fun j => ?_)
    · simp only [wv_co1]
      have c : ContinuousAt (fun δ : ℝ => |δ * (![-(∑ j, (f ν).2 j / ka) / 2, (f ν).1 0, (f ν).1 1 / ka / 2, (f ν).1 2 / ka, -((f ν).1 1 / ka / 2)] : Fin 5 → ℝ) k|) 0 := by fun_prop
      exact c.eventually (gt_mem_nhds (by simpa using hε))
    · simp only [wv_co2]
      have c : ContinuousAt (fun δ : ℝ => |δ * ((f ν).2 j / ka)|) 0 := by fun_prop
      exact c.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [eventually_all.2 A1, nhdsWithin_le_nhds (eventually_all.2 A2), nhdsWithin_le_nhds A3, nhdsWithin_le_nhds A4, self_mem_nhdsWithin] with δ B1 B2 B3 B4 hδ
  have hδ : 0 < δ := hδ
  choose u u0 uq u1 u2 u3 u4 using B2
  choose x z t x1 x2 x3 x4 x5 x6 using B1
  have T : ∀ i, Tendsto (fun K0 : ℝ => 1 / (K0 + s i)) atTop (𝓝 0) := fun i => by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have T2 : ∀ i (c : ℝ), ∀ᶠ K0 : ℝ in atTop, 1 / (K0 + s i) * |c| < ε := fun i c => by
    have := (T i).mul_const |c|
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hε)
  have C1 : ∀ᶠ K0 : ℝ in atTop, ∀ i, 0 < K0 + s i ∧ 1 / (K0 + s i) < δ * u i ∧ 1 / (K0 + s i) * |(m i).1 0 / δ| < ε ∧ 1 / (K0 + s i) * |1 + ka * (m i).1 1 / δ| < ε ∧ 1 / (K0 + s i) * |ka * (m i).1 2 / δ| < ε ∧
      1 / (K0 + s i) * |1 - ka * (m i).1 1 / δ| < ε ∧ ∀ j, 1 / (K0 + s i) * |ka * (m i).2 j / δ| < ε := eventually_all.2 fun i =>
    ((tendsto_atTop_add_const_right _ (s i) tendsto_id).eventually_gt_atTop 0).and (((T i).eventually (gt_mem_nhds (mul_pos hδ (u0 i)))).and
      ((T2 i _).and ((T2 i _).and ((T2 i _).and ((T2 i _).and (eventually_all.2 fun j => T2 i _))))))
  filter_upwards [C1] with K0 D
  have ks : ∀ i, 0 < K0 + s i := fun i => (D i).1
  have gs := fun γ : ℝ => gi_start (K0 := K0) (γ := γ) hka.ne' hδ.ne' P (s := s) (fun i => (ks i).ne')
  -- a functional at g_i
  have gv : ∀ (φ : FF r →ₗ[ℝ] ℝ) γ i, φ (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)) = φ (mean inc (wv ka δ f) i) + γ * (φ one1 - (K0 + s i) * φ w0) := fun φ γ i => by
    rw [gs, map_add, map_smul, map_sub, map_smul]; rfl
  have mem : ∀ i, ∃ ν, inc ν i := fun i => by
    by_contra k
    push Not at k
    obtain ⟨a, a0, a1, a2⟩ := P.gen 1 0 fun i => by unfold dt; simp
    have : Nonempty V := by
      by_contra q
      have := not_nonempty_iff.1 q
      rw [Finset.univ_eq_empty, Finset.sum_empty] at a1; exact one_ne_zero a1
    obtain ⟨ν⟩ := this
    obtain ⟨ν', -, h⟩ := P.two i ν
    exact k ν' h
  have rw' : ∀ i ν, evr ka δ K0 (m i, s i) (wv ka δ f ν) = 1 / (K0 + s i) * (1 + dt (m i) (f ν)) := fun i ν => by unfold evr wv; rw [ray_Lam0 hka.ne' hδ.ne']
  have E1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i, (∀ k, |co1 k (mean inc (wv ka δ f) i) - (w0 (r := r)).1 k + γ * (co1 (r := r) k one1 - (K0 + s i) * co1 (r := r) k w0)| < ε) ∧ ∀ j, |co2 j (mean inc (wv ka δ f) i) - (w0 (r := r)).2 j + γ * (co2 j one1 - (K0 + s i) * co2 j w0)| < ε :=
    eventually_all.2 fun i => (eventually_all.2 fun k => small_a _ _ _ (mean_near (φ := co1 k) (fun ν => (B4 ν).1 k) (mem i))).and (eventually_all.2 fun j => small_a _ _ _ (mean_near (φ := co2 j) (fun ν => (B4 ν).2 j) (mem i)))
  have E2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i, 0 < co1 4 (mean inc (wv ka δ f) i) + γ * (co1 (r := r) 4 one1 - (K0 + s i) * co1 (r := r) 4 w0) :=
    eventually_all.2 fun i => small_g _ _ (mean_pos (φ := co1 4) (fun ν _ => (B3 ν).le) (by obtain ⟨ν, h⟩ := mem i; exact ⟨ν, h, B3 ν⟩))
  have E3 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i i', i' ≠ i → 0 < evr ka δ K0 (m i, s i) (mean inc (wv ka δ f) i') + γ * (evr ka δ K0 (m i, s i) one1 - (K0 + s i') * evr ka δ K0 (m i, s i) w0) :=
    eventually_all.2 fun i => eventually_all.2 fun i' => by
      by_cases h : i' = i
      · exact Eventually.of_forall fun _ k => absurd h k
      · refine (small_g _ _ (mean_pos (φ := evr ka δ K0 (m i, s i)) (fun ν _ => ?_) ?_)).mono fun _ h _ => h
        · rw [rw']; exact mul_nonneg (one_div_pos.2 (ks i)).le (P.tab i ν).1
        · obtain ⟨ν, h1, h2⟩ := P.apart i' i h
          exact ⟨ν, h1, by rw [rw']; exact mul_pos (one_div_pos.2 (ks i)) (lt_of_le_of_ne (P.tab i ν).1 fun e => h2 ((P.tab i ν).2.1 e.symm))⟩
  -- the other g at the point of g_i
  have E4 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i i', i' ≠ i → 0 < ray ka δ (m i) (δ * u i) (mean inc (wv ka δ f) i') + γ * (ray ka δ (m i) (δ * u i) one1 - (K0 + s i') * ray ka δ (m i) (δ * u i) w0) :=
    eventually_all.2 fun i => eventually_all.2 fun i' => by
      by_cases h : i' = i
      · exact Eventually.of_forall fun _ k => absurd h k
      · refine (small_g _ _ (mean_pos (φ := ray ka δ (m i) (δ * u i)) (fun ν _ => ?_) ?_)).mono fun _ h _ => h
        · unfold wv; rw [ray_Lam0 hka.ne' hδ.ne']; exact mul_nonneg (mul_pos hδ (u0 i)).le (P.tab i ν).1
        · obtain ⟨ν, h1, h2⟩ := P.apart i' i h
          refine ⟨ν, h1, ?_⟩
          unfold wv; rw [ray_Lam0 hka.ne' hδ.ne']; exact mul_pos (mul_pos hδ (u0 i)) (lt_of_le_of_ne (P.tab i ν).1 fun e => h2 ((P.tab i ν).2.1 e.symm))
  -- the g at the points of the w
  have pw : ∀ ν ν', 0 ≤ ev (x ν) (x ν ^ 2) (z ν) (LL (wv ka δ f ν) (x ν) (z ν) (t ν)) (t ν) (wv ka δ f ν') := fun ν ν' => by
    rw [← LL_le (B3 ν')]
    by_cases h : ν' = ν
    · rw [h]
    · exact (x4 ν ν' h).le
  have E5 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ ν i, 0 < ev (x ν) (x ν ^ 2) (z ν) (LL (wv ka δ f ν) (x ν) (z ν) (t ν)) (t ν) (mean inc (wv ka δ f) i) +
      γ * (ev (x ν) (x ν ^ 2) (z ν) (LL (wv ka δ f ν) (x ν) (z ν) (t ν)) (t ν) one1 - (K0 + s i) * ev (x ν) (x ν ^ 2) (z ν) (LL (wv ka δ f ν) (x ν) (z ν) (t ν)) (t ν) w0) :=
    eventually_all.2 fun ν => eventually_all.2 fun i => small_g _ _ (mean_pos (fun ν' _ => pw ν ν') (by
      obtain ⟨ν', h1, h2⟩ := P.two i ν
      exact ⟨ν', h2, (LL_lt (B3 ν')).1 (x4 ν ν' h1)⟩))
  filter_upwards [E1, E2, E3, E4, E5, self_mem_nhdsWithin] with γ F1 F2 F3 F4 F5 hγ
  have hγ : 0 < γ := hγ
  have g4 : ∀ i, 0 < (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).1 4 := fun i => by have := gv (co1 4) γ i; exact lt_of_lt_of_eq (F2 i) this.symm
  have z4 : ∀ a, 0 < (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ inc f fun i => (m i, s i)) a).1 4 := by rintro (ν | i); exacts [B3 ν, g4 i]
  have mz : ∀ (φ : FF r →ₗ[ℝ] ℝ) i, (∀ ν, inc ν i → φ (wv ka δ f ν) = 0) → φ (mean inc (wv ka δ f) i) = 0 := fun φ i h => mean_zero h
  refine ⟨?_, z4, fun i => ⟨ks i, fun τ h0 h1 => ?_⟩, ⟨fun ν => evq_Lam0 _ _, fun i => ?_⟩, fun i => ⟨fun ν => ?_, ?_, fun i' h => ?_⟩, ?_⟩
  · rintro (ν | i)
    · exact B4 ν
    · refine ⟨fun k => ?_, fun j => ?_⟩
      · have := gv (co1 k) γ i
        have e : (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).1 k - (w0 (r := r)).1 k = co1 k (mean inc (wv ka δ f) i) - (w0 (r := r)).1 k + γ * (co1 (r := r) k one1 - (K0 + s i) * co1 (r := r) k w0) := by
          rw [show (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).1 k = _ from this]; ring
        show |(gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).1 k - _| < ε
        rw [e]; exact (F1 i).1 k
      · have := gv (co2 j) γ i
        have e : (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).2 j - (w0 (r := r)).2 j = co2 j (mean inc (wv ka δ f) i) - (w0 (r := r)).2 j + γ * (co2 j one1 - (K0 + s i) * co2 j w0) := by
          rw [show (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).2 j = _ from this]; ring
        show |(gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)).2 j - _| < ε
        rw [e]; exact (F1 i).2 j
  · have k : ∀ c : ℝ, 1 / (K0 + s i) * |c| < ε → |τ * c| < ε := fun c hc => by
      rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_lt hc
    obtain ⟨-, -, d1, d2, d3, d4, d5⟩ := D i
    exact ⟨k _ d1, k _ d2, k _ d3, k _ d4, fun j => k _ (d5 j)⟩
  · have := gv evq γ i
    show 0 < evq (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i))
    rw [this, mz _ _ fun ν _ => evq_Lam0 _ _, evq_one, evq_w0]; simpa using hγ
  · show 0 ≤ evr ka δ K0 (m i, s i) (wv ka δ f ν) ∧ (evr ka δ K0 (m i, s i) (wv ka δ f ν) = 0 ↔ _)
    rw [rw', mul_eq_zero, or_iff_right (one_div_pos.2 (ks i)).ne']
    exact ⟨mul_nonneg (one_div_pos.2 (ks i)).le (P.tab i ν).1, (P.tab i ν).2⟩
  · show evr ka δ K0 (m i, s i) (gi ka δ K0 (m i, s i) _) = 0
    unfold gi; rw [map_sub, map_smul]; unfold evr; rw [ray_one]; simp
  · show 0 < evr ka δ K0 (m i, s i) (gi ka δ K0 (m i', s i') _)
    rw [gv]; exact F3 i i' h
  · rintro (ν | i)
    · refine ⟨x ν, z ν, t ν, x1 ν, x2 ν, x3 ν, ?_, x5 ν, x6 ν⟩
      rintro (ν' | i) h
      · exact x4 ν ν' fun e => h (by rw [e])
      · refine (LL_lt (g4 i)).2 ?_
        show 0 < ev _ _ _ (LL (wv ka δ f ν) (x ν) (z ν) (t ν)) _ (gi ka δ K0 (m i, s i) _)
        rw [gv]; exact F5 ν i
    · -- the point where the ray meets X = x^2
      have hd : δ ≠ 0 := hδ.ne'
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u i * (δ - ka * (m i).1 1) := ⟨_, rfl⟩
      obtain ⟨tt, htt⟩ : ∃ tt : Fin r → ℝ, tt = fun j => 1 / 2 + u i * (ka * (m i).2 j) := ⟨_, rfl⟩
      have pt : ray ka δ (m i) (δ * u i) = ev (u i * (m i).1 0) ((u i * (m i).1 0) ^ 2) (u i * (ka * (m i).1 2)) Z tt := by
        unfold ray
        congr 1
        · field_simp
        · rw [uq i]; field_simp
        · field_simp
        · rw [hZ]; field_simp
        · rw [htt]; funext j; field_simp
      have neg : ev (u i * (m i).1 0) ((u i * (m i).1 0) ^ 2) (u i * (ka * (m i).1 2)) Z tt (gi ka δ K0 (m i, s i) (G0 ka δ K0 γ inc f (fun i => (m i, s i)) i)) < 0 := by
        rw [← pt, gv, mz _ _ fun ν hν => by unfold wv; rw [ray_Lam0 hka.ne' hd, (P.tab i ν).2.2 hν, mul_zero], ray_one, ray_w0, zero_add]
        refine mul_neg_of_pos_of_neg hγ ?_
        have := (D i).2.1
        rw [div_lt_iff₀ (ks i)] at this
        linarith
      have lt1 := (lt_LL (g4 i)).2 neg
      have t1 : ∀ j, |tt j - 1 / 2| < min ε (1 / 2) := fun j => by rw [htt]; simpa using u3 i j
      refine ⟨u i * (m i).1 0, u i * (ka * (m i).1 2), tt, u1 i, u2 i, fun j => (t1 j).trans_le (min_le_left _ _), ?_, ?_, fun j => ?_⟩
      · rintro (ν | i') h
        · refine lt_of_le_of_lt ((LL_le (B3 ν)).2 ?_) lt1
          rw [← pt]; unfold wv; rw [ray_Lam0 hka.ne' hd]; exact mul_nonneg (mul_pos hδ (u0 i)).le (P.tab i ν).1
        · refine lt_trans ((LL_lt (g4 i')).2 ?_) lt1
          rw [← pt, gv]; exact F4 i i' fun e => h (by rw [e])
      · exact lt_trans (by rw [hZ]; exact u4 i) lt1
      · have := abs_lt.1 ((t1 j).trans_le (min_le_right _ _))
        constructor <;> linarith [this.1, this.2]

/-- a rational number in a set that holds for all small positive numbers -/
theorem rat_small {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in 𝓝[>] 0, p x) : ∃ q : ℚ, 0 < q ∧ p q := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < u from hu)
  exact ⟨q, by exact_mod_cast h1, hs ⟨h1, h2⟩⟩

/--
IN WORDS. Let ε > 0. For suitable ϰ, δ, K_0, γ the following holds at the parameter λ^1 = (m_i, s_i) and the start values of G. All elements of the list B (all w_ν and all g_i) differ from w_0 by less than ε in each
coefficient, and the segments [q_0, r_i] are in the ε-ball of q_0. At q_0 the w_ν are 0 and the g_i are positive. At r_i the w_ν with ν in i and g_i are 0 and all other elements of B are positive. For each b in B the
open set O_b contains points with |x| within ε of 1, |z| < ε and |s_j - 1/2| < ε.
HAND PROOF. As in the paper. For w_ν: solve w_ν = 0 on X = x^2 for Z; the limit for δ -> 0 is 2 - x^2. Take a vector n with n_1 != 0 whose only minimum on the vertices f_ν' is at ν, and x with the sign of n_1 and
x^2 - 1 = ϰ (n_2/n_1) x, z = ϰ x n_3/n_1, s_j - 1/2 = ϰ x n_(3+j)/n_1. There w_ν' - w_ν is δ (x/n_1) (f_ν' - f_ν).n up to a term o(δ), so it is positive for small δ. For g_i: go from q_0 along d_i to the point q* with X = x^2;
there w_ν = 0 for ν in i, w_ν >= 0 for all ν, and 1 - w_0/t_i < 0 for large K_0, so g_i < 0 there, and g_i' > 0 for small γ, because the facet i' has a vertex outside of i.
At the points of the w_ν all g_i are positive for small γ, because each facet has a vertex other than ν.
FIDELITY. The polytope Φ of the star enters through `StarPoly` (its five fields are elementary facts on polytopes, stated there), and with m^i_1 != 0 as in the paper. The numbers ϰ, δ, K_0, γ are rational and positive.
The ball is the ball of the maximum norm. `LL b` is L_b, and `zpos` says that the factor of b = β_b (Z - L_b) is positive. The set O_b is open since it is given by strict inequalities of continuous functions; the claim that it
contains the points is the field `pin`. `start_all` gives more: the numbers can be chosen in the order ϰ, δ, K_0, γ, each from an open interval at 0 or at infinity. -/
theorem st_start [Finite I] {m : I → FV r} {s : I → ℝ} {f : V → FV r} {inc : V → I → Prop} (P : StarPoly m f inc) (hm : ∀ i, (m i).1 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ka δ K0 γ : ℚ, 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ StartOK ε ka δ K0 γ inc m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ inc f fun i => (m i, s i))) := by
  obtain ⟨ka, h1, h⟩ := rat_small (start_all (s := s) P hm hε)
  obtain ⟨δ, h2, h⟩ := rat_small h
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  obtain ⟨n, hn⟩ := exists_nat_ge (max K 1)
  obtain ⟨γ, h3, h⟩ := rat_small (hK (n : ℝ) ((le_max_left _ _).trans hn))
  refine ⟨ka, δ, (n : ℚ), γ, h1, h2, ?_, h3, by simpa using h⟩
  have : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have : 1 ≤ n := by exact_mod_cast this
  exact_mod_cast this

end PaperM
