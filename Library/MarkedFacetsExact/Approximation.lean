/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.SignedPolynomial
public import Library.MarkedFacetsExact.RootCover
public import Library.MarkedFacetsExact.SmallAndLarge
public import Library.FacetsJointCompact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S = Basic E H closed, f and d > 0 continuous semialgebraic.

loc1: let r > 0 be explicit with 2 r (|f| + 1) <= 1 and Q_y(z) = sum e_j r^j z^j / j!, so Q_y has the signs e_k at each z with |z| <= |f(y)| + 1 (`q0`). Let r1 > 0 be explicit, r1 < d and [f - r1, f + r1] in the sign set of P_y for y in C (`small`). Let t > 0 be explicit, very large on C and very small where f(y) is not in the sign set of P_y (`ury`). Then f(y) is in the sign set of t P_y + Q_y for EACH y in S, so the zero h of the barrier exists on S and is in Nh (`impl`). On C the barrier is < 0 at f - r1 and > 0 at f + r1 (`near`), so |h - f| < r1 < d. patch: h = (h1 + t h2)/(1 + t), t > 0 explicit, large where h1 is not good, small where h2 is not good. one: S is the union of finitely many sets F_i \ O_i^c, F_i closed (P_i(y, f(y)) = 0), O_i open (the signs) (`cover`). Induction on the number of the sets, for all closed C in the union: C without O_i is covered by the other sets, so h1 is good there; the part of C where h1 is not good is closed and in O_i; `loc1` gives h2 for its part in F_i; the part where h2 is not good is not in F_i, so it is covered by the other sets: h3. Patch h1, h2, h3. apxN: finitely many functions of Nh become regular on one model.

Notes on the statements. S may be empty. The distance is < d, not only <= d.

=== STATEMENTS
* loc1, patch, one, apxN : S = Basic E H closed, f and d > 0 continuous semialgebraic.
* extRealC : Lemma 5.4 for a closed S, without a hypothesis
-/

/-! # Marked facets exact: approximation

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Polynomial Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cx

open PT4.Fp PT4.Jc PT4.Jm

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem cd_pe {a : ℕ → Basic E H → ℝ} (ha : ∀ j, a j ∈ CD (Basic E H)) (d k : ℕ) {z : Basic E H → ℝ} (hz : z ∈ CD (Basic E H)) : (fun y => pe (fun j => a j y) d k (z y)) ∈ CD (Basic E H) := by
  choose a' a1 a2 using fun j => (ha j).2
  obtain ⟨zc, z', z1, z2⟩ := hz
  exact ⟨pe_cont (fun j => (ha j).1) d k zc, _, pe_df a1 d k z1, fun y => by simp only [a2, z2]⟩

export PT4.Jx (ex_pow)

theorem bq_expl {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {r : Basic E H → ℝ} (hr : Expl E H r) (j : ℕ) : Expl E H fun y => bq e (r y) j := by
  unfold bq
  exact ((Expl.reg (sgn_reg he j)).mul (ex_pow hr j)).mul (.inv (.reg (Reg.const _)) fun _ => by exact_mod_cast j.factorial_ne_zero)

/-- how large t must be -/
theorem big_of [Fintype s] (cl : IsClosed (Basic E H)) {f x : Basic E H → ℝ} (hx : x ∈ CD (Basic E H)) {d : ℕ} (d1 : 1 ≤ d) {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {a b : ℕ → Basic E H → ℝ} (ha : ∀ j, a j ∈ CD (Basic E H)) (hb : ∀ j, b j ∈ CD (Basic E H))
    {C : Set (Basic E H)} (cC : IsClosed C) (dC : DS C) (h0 : ∀ y ∈ C, pe (fun j => a j y) d 0 (f y) = 0 ∧ f y ∈ Tm (pl (fun j => a j y) d) e d) (xT : ∀ y ∈ C, x y ∈ Tm (pl (fun j => a j y) d) e d) (xf : ∀ y ∈ C, x y ≠ f y)
    (bx : ∀ y k, k ≤ d → 0 < e k * pe (fun j => b j y) d k (x y)) :
    ∃ r : Basic E H → ℝ, Expl E H r ∧ (∀ y, 0 < r y) ∧ ∀ y ∈ C, ∀ t, (r y)⁻¹ < t → |pe (fun j => b j y) d 0 (x y)| + |x y| + ∑ k ∈ Finset.Ico 1 d, |(pe (fun j => b j y) d k (x y))⁻¹| < t * |pe (fun j => a j y) d 0 (x y)| := by
  let M : Basic E H → ℝ := fun y => |pe (fun j => b j y) d 0 (x y)| + |x y| + ∑ k ∈ Finset.Ico 1 d, |(pe (fun j => b j y) d k (x y))⁻¹|
  have Mc : M ∈ CD (Basic E H) := cd_add (cd_add (cd_abs (cd_pe hb d 0 hx)) (cd_abs hx)) (cd_sum _ fun k hk => cd_abs (cd_inv (cd_pe hb d k hx) fun y q => by
    have := bx y k (Finset.mem_Ico.1 hk).2.le
    rw [q, mul_zero] at this; exact lt_irrefl _ this))
  have M0 : ∀ y, 0 ≤ M y := fun y => by positivity
  have M1 : ∀ y, 0 < ((1 : ℚ) : ℝ) + M y := fun y => by have := M0 y; push_cast; linarith
  have m0 : ∀ y ∈ C, 0 < |pe (fun j => a j y) d 0 (x y)| := fun y hy => by
    refine abs_pos.2 fun q => ?_
    have dg := pl_deg (fun j => a j y) d
    obtain ⟨c1, c2⟩ := h0 y hy
    rcases lt_or_gt_of_ne (xf y hy) with r | r
    · have := dv_mono (k := 0) he dg (xT y hy) c2 r d1
      rw [pl_dv, pl_dv, c1, q] at this; exact lt_irrefl _ this
    · have := dv_mono (k := 0) he dg c2 (xT y hy) r d1
      rw [pl_dv, pl_dv, c1, q] at this; exact lt_irrefl _ this
  obtain ⟨r, r1, r2, r3⟩ := small1 cl (g := fun y => |pe (fun j => a j y) d 0 (x y)| * (((1 : ℚ) : ℝ) + M y)⁻¹) (cd_mul (cd_abs (cd_pe ha d 0 hx)) (cd_inv (cd_add (cd_rat 1) Mc) fun y => (M1 y).ne')) cC dC (fun y hy => mul_pos (m0 y hy) (inv_pos.2 (M1 y)))
  refine ⟨r, r1, fun y => (r2 y).1, fun y hy t ht => ?_⟩
  have a1 := r3 y hy
  rw [← div_eq_mul_inv, le_div_iff₀ (M1 y)] at a1
  have a2 : 1 < t * r y := by rwa [inv_lt_iff_one_lt_mul₀ (r2 y).1] at ht
  have t0 : 0 < t := (inv_pos.2 (r2 y).1).trans ht
  have a3 := mul_le_mul_of_nonneg_left a1 t0.le
  have a4 : 1 * (((1 : ℚ) : ℝ) + M y) < t * r y * (((1 : ℚ) : ℝ) + M y) := mul_lt_mul_of_pos_right a2 (M1 y)
  show M y < _
  push_cast at a3 a4
  linarith

/-- **ONE PIECE** -/
theorem loc1 [Fintype s] (cl : IsClosed (Basic E H)) {f δ : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (hδ : δ ∈ CD (Basic E H)) (δ0 : ∀ y, 0 < δ y) {d : ℕ} (d1 : 1 ≤ d) {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {a : ℕ → Basic E H → ℝ} (ha : ∀ j, Expl E H (a j))
    {C : Set (Basic E H)} (cC : IsClosed C) (dC : DS C) (h0 : ∀ y ∈ C, pe (fun j => a j y) d 0 (f y) = 0 ∧ f y ∈ Tm (pl (fun j => a j y) d) e d) :
    ∃ h ∈ Nh E H, ∀ y ∈ C, |h y - f y| < δ y := by
  classical
  have ac : ∀ j, a j ∈ CD (Basic E H) := fun j => expl_cd (ha j)
  -- the polynomial Q
  have fp : ∀ y, 0 < (2 : ℚ) * (((1 : ℚ) : ℝ) + |f y|) := fun y => by have := abs_nonneg (f y); push_cast; positivity
  obtain ⟨r, r1, r2, r3⟩ := small1 cl (g := fun y => ((2 : ℚ) * (((1 : ℚ) : ℝ) + |f y|))⁻¹) (cd_inv (cd_mul (cd_rat 2) (cd_add (cd_rat 1) (cd_abs hf))) fun y => (fp y).ne') isClosed_univ DS.univ (fun y _ => inv_pos.2 (fp y))
  let b : ℕ → Basic E H → ℝ := fun j y => bq e (r y) j
  have be : ∀ j, Expl E H (b j) := bq_expl he r1
  have bc : ∀ j, b j ∈ CD (Basic E H) := fun j => expl_cd (be j)
  have bs : ∀ y x, |x| ≤ |f y| + 1 → ∀ k, k ≤ d → 0 < e k * pe (fun j => b j y) d k x := fun y x hx k kd => by
    refine q0 he (r2 y).1 ?_ kd
    have h1 := r3 y trivial
    rw [abs_mul, abs_of_pos (r2 y).1]
    have h2 : r y * ((2 : ℚ) * (((1 : ℚ) : ℝ) + |f y|)) ≤ 1 := by rwa [← le_div_iff₀ (fp y), one_div]
    push_cast at h2
    have h3 := mul_le_mul_of_nonneg_left hx (r2 y).1.le
    linarith
  -- the width r1
  obtain ⟨ρ, p1, p2, p3⟩ : ∃ ρ : Basic E H → ℝ, Expl E H ρ ∧ (∀ y, 0 < ρ y ∧ ρ y ≤ 1) ∧ ∀ y ∈ C, ρ y < δ y ∧ f y + ρ y ∈ Tm (pl (fun j => a j y) d) e d ∧ f y - ρ y ∈ Tm (pl (fun j => a j y) d) e d := by
    choose a' a1 a2 using fun j => (ac j).2
    obtain ⟨fc, f', f1, f2⟩ := id hf
    obtain ⟨δc, δ', e1, e2⟩ := id hδ
    have z : DF fun w : s ⊕ Unit → ℝ => w (.inr ()) := DF.crd _
    have F' := f1.sub' (j := s ⊕ Unit) Sum.inl
    have A' := fun j => (a1 j).sub' (j := s ⊕ Unit) Sum.inl
    have G1 : Dn fun w : s ⊕ Unit → ℝ => w (.inr ()) < δ' fun i => w (.inl i) := Dn.lt z (e1.sub' Sum.inl)
    have G2 : Dn fun w : s ⊕ Unit → ℝ => ∀ k : Fin (d + 1), 1 ≤ k.1 → ((0 : ℚ) : ℝ) < e k * pe (fun j => a' j fun i => w (.inl i)) d k ((f' fun i => w (.inl i)) + w (.inr ())) :=
      Dn.fin fun k => (Dn.triv _).imp (Dn.lt (DF.rat 0) ((sgn_df he _).mul (pe_df A' d k (F'.add z))))
    have G3 : Dn fun w : s ⊕ Unit → ℝ => ∀ k : Fin (d + 1), 1 ≤ k.1 → ((0 : ℚ) : ℝ) < e k * pe (fun j => a' j fun i => w (.inl i)) d k ((f' fun i => w (.inl i)) - w (.inr ())) :=
      Dn.fin fun k => (Dn.triv _).imp (Dn.lt (DF.rat 0) ((sgn_df he _).mul (pe_df A' d k (F'.sub z))))
    obtain ⟨ρ, p1, p2, p3⟩ := small cl (G1.and (G2.and G3)) cC dC (fun y0 hy0 => by
      have T0 := pl_tm.1 (h0 y0 hy0).2
      have cx : ∀ k (σ : ℝ), Continuous fun p : Basic E H × ℝ => e k * pe (fun j => a j p.1) d k (f p.1 + σ * p.2) := fun k σ =>
        continuous_const.mul (pe_cont (a := fun j (p : Basic E H × ℝ) => a j p.1) (fun j => (ac j).1.comp continuous_fst) d k ((fc.comp continuous_fst).add (continuous_const.mul continuous_snd)))
      have E1 : ∀ σ : ℝ, ∀ᶠ p in 𝓝 (y0, (0 : ℝ)), ∀ k ∈ Finset.Icc 1 d, 0 < e k * pe (fun j => a j p.1) d k (f p.1 + σ * p.2) := fun σ => by
        rw [Filter.eventually_all_finset]
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact (cx k σ).continuousAt.eventually_const_lt (by beta_reduce; rw [mul_zero, add_zero]; exact T0 k hk.1 hk.2)
      have E0 : ∀ᶠ p in 𝓝 (y0, (0 : ℝ)), p.2 < δ p.1 := continuous_snd.continuousAt.eventually_lt (δc.comp continuous_fst).continuousAt (δ0 y0)
      have E2 := E0.and ((E1 1).and (E1 (-1)))
      rw [nhds_prod_eq] at E2
      obtain ⟨pa, ha', pb, hb', hh⟩ := eventually_prod_iff.1 E2
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 hb'
      refine ⟨ε, ε0, ha'.mono fun y hy t t0 t1 => ?_⟩
      obtain ⟨c1, c2, c3⟩ := hh hy (hε (show dist t 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos t0]; exact t1))
      simp only [Sum.elim_inl, Sum.elim_inr, a2, e2, f2, Rat.cast_zero]
      refine ⟨c1, fun k k1 => ?_, fun k k1 => ?_⟩
      · have := c2 k (Finset.mem_Icc.2 ⟨k1, by omega⟩); rwa [one_mul] at this
      · have := c3 k (Finset.mem_Icc.2 ⟨k1, by omega⟩); rwa [neg_one_mul, ← sub_eq_add_neg] at this)
    refine ⟨ρ, p1, p2, fun y hy => ?_⟩
    have := p3 y hy (ρ y) (p2 y).1 le_rfl
    simp only [Sum.elim_inl, Sum.elim_inr, a2, e2, f2, Rat.cast_zero] at this
    exact ⟨this.1, pl_tm.2 fun k k1 kd => this.2.1 ⟨k, by omega⟩ k1, pl_tm.2 fun k k1 kd => this.2.2 ⟨k, by omega⟩ k1⟩
  have xp : (fun y => f y + ρ y) ∈ CD (Basic E H) := cd_add hf (expl_cd p1)
  have xm : (fun y => f y - ρ y) ∈ CD (Basic E H) := cd_sub hf (expl_cd p1)
  have np : ∀ y, |f y + ρ y| ≤ |f y| + 1 := fun y => (abs_add_le _ _).trans (by rw [abs_of_pos (p2 y).1]; linarith [(p2 y).2])
  have nm : ∀ y, |f y - ρ y| ≤ |f y| + 1 := fun y => (abs_sub _ _).trans (by rw [abs_of_pos (p2 y).1]; linarith [(p2 y).2])
  obtain ⟨u1, v1, v2, v3⟩ := big_of cl xp d1 he ac bc cC dC h0 (fun y hy => (p3 y hy).2.1) (fun y _ => by have := (p2 y).1; intro q; linarith) (fun y => bs y _ (np y))
  obtain ⟨u2, w1, w2, w3⟩ := big_of cl xm d1 he ac bc cC dC h0 (fun y hy => (p3 y hy).2.2) (fun y _ => by have := (p2 y).1; intro q; linarith) (fun y => bs y _ (nm y))
  -- the factor t
  obtain ⟨g, g1, g2⟩ := cd_mins (E := E) (H := H) (Finset.Icc 1 d) (f := fun k y => e k * pe (fun j => a j y) d k (f y)) fun k _ => cd_mul (expl_cd (.reg (sgn_reg he k))) (cd_pe ac d k hf)
  have ap : ∀ k y, 0 < ((1 : ℚ) : ℝ) + |pe (fun j => a j y) d k (f y)| := fun k y => by have := abs_nonneg (pe (fun j => a j y) d k (f y)); push_cast; linarith
  have bf : ∀ y k, k ≤ d → 0 < e k * pe (fun j => b j y) d k (f y) := fun y => bs y _ (by linarith)
  obtain ⟨u, c1, c2⟩ := cd_mins (E := E) (H := H) (Finset.Icc 1 d) (f := fun k y => (e k * pe (fun j => b j y) d k (f y)) * (((1 : ℚ) : ℝ) + |pe (fun j => a j y) d k (f y)|)⁻¹) fun k _ =>
    cd_mul (cd_mul (expl_cd (.reg (sgn_reg he k))) (cd_pe bc d k hf)) (cd_inv (cd_add (cd_rat 1) (cd_abs (cd_pe ac d k hf))) fun y => (ap k y).ne')
  have u0 : ∀ y, 0 < u y := fun y => (c2 y).2 fun k hk => mul_pos (bf y k (Finset.mem_Icc.1 hk).2) (inv_pos.2 (ap k y))
  obtain ⟨t, t1, t2, t3, t4⟩ := ury cl g1 c1 (v := fun y => (u1 y)⁻¹ + (u2 y)⁻¹) (cd_add (cd_inv (expl_cd v1) fun y => (v2 y).ne') (cd_inv (expl_cd w1) fun y => (w2 y).ne')) u0 cC dC (fun y hy => (g2 y).2 fun k hk => by
    rw [Finset.mem_Icc] at hk; exact pl_tm.1 (h0 y hy).2 k hk.1 hk.2)
  -- f(y) is in the sign set of t P + Q for each y
  have ne : ∀ y, f y ∈ Tm (pl (fun j => t y * a j y + b j y) d) e d := fun y => by
    have hb : f y ∈ Tm (pl (fun j => b j y) d) e d := pl_tm.2 fun k _ kd => bf y k kd
    by_cases q : 0 < g y
    · exact add_tm (t2 y) (pl_tm.2 fun k k1 kd => q.trans_le ((g2 y).1 k (Finset.mem_Icc.2 ⟨k1, kd⟩))) hb
    · rw [pl_tm]
      intro k k1 kd
      rw [pe_lin, mul_add]
      have h1 := (t3 y (not_lt.1 q)).trans_le ((c2 y).1 k (Finset.mem_Icc.2 ⟨k1, kd⟩))
      rw [← div_eq_mul_inv, lt_div_iff₀ (ap k y)] at h1
      have h2 : -(t y * |pe (fun j => a j y) d k (f y)|) ≤ e k * (t y * pe (fun j => a j y) d k (f y)) := by
        have := neg_abs_le (e k * (t y * pe (fun j => a j y) d k (f y)))
        rwa [abs_mul, sgn_abs he, one_mul, abs_mul, abs_of_pos (t2 y)] at this
      have h3 := t2 y
      push_cast at h1
      linarith
  obtain ⟨h, hN, hh⟩ := impl d1 he (a := fun j y => t y * a j y + b j y) (fun j => nh_expl ((t1.mul (ha j)).add (be j))) fun y => ⟨_, ne y⟩
  refine ⟨h, hN, fun y hy => ?_⟩
  obtain ⟨z1, z2⟩ := h0 y hy
  obtain ⟨q1, q2, q3⟩ := p3 y hy
  obtain ⟨k1, k2⟩ := hh y
  have r0 := (p2 y).1
  have tt := t4 y hy
  have i1 := inv_pos.2 (v2 y)
  have i2 := inv_pos.2 (w2 y)
  have b1 : f y + ρ y ∈ Tm (pl (fun j => b j y) d) e d := pl_tm.2 fun k _ kd => bs y _ (np y) k kd
  have b2 : f y - ρ y ∈ Tm (pl (fun j => b j y) d) e d := pl_tm.2 fun k _ kd => bs y _ (nm y) k kd
  have B1 := (near he (t2 y) d1 z2 z1 q2 b1 (v3 y hy _ (by linarith))).1 (by linarith)
  have B2 := (near he (t2 y) d1 z2 z1 q3 b2 (w3 y hy _ (by linarith))).2 (by linarith)
  have dg := pl_deg (fun j => t y * a j y + b j y) d
  have up : h y < f y + ρ y := by
    by_contra q
    rcases eq_or_lt_of_le (not_lt.1 q) with r | r
    · rw [r, k2] at B1; exact lt_irrefl _ B1
    · have := br_mono he dg d1 (add_tm (t2 y) q2 b1) k1 r
      rw [k2] at this; exact lt_asymm this B1
  have lo : f y - ρ y < h y := by
    by_contra q
    rcases eq_or_lt_of_le (not_lt.1 q) with r | r
    · rw [← r, k2] at B2; exact lt_irrefl _ B2
    · have := br_mono he dg d1 k1 (add_tm (t2 y) q3 b2) r
      rw [k2] at this; exact lt_asymm this B2
  rw [abs_lt]; constructor <;> linarith

/-- **PATCHING** -/
theorem patch [Fintype s] (cl : IsClosed (Basic E H)) {f δ : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (hδ : δ ∈ CD (Basic E H)) {C : Set (Basic E H)} (cC : IsClosed C) (dC : DS C) {h1 h2 : Basic E H → ℝ} (n1 : h1 ∈ Nh E H) (n2 : h2 ∈ Nh E H)
    (h : ∀ y ∈ C, |h1 y - f y| < δ y ∨ |h2 y - f y| < δ y) : ∃ h ∈ Nh E H, ∀ y ∈ C, |h y - f y| < δ y := by
  let A : Basic E H → ℝ := fun y => |h1 y - f y| - δ y
  let g : Basic E H → ℝ := fun y => δ y - |h2 y - f y|
  have Ac : A ∈ CD (Basic E H) := cd_sub (cd_abs (cd_sub n1.1 hf)) hδ
  have gc : g ∈ CD (Basic E H) := cd_sub hδ (cd_abs (cd_sub n2.1 hf))
  have z : (fun _ => ((0 : ℚ) : ℝ)) ∈ CD (Basic E H) := cd_rat 0
  have cB : IsClosed (C ∩ {y | ((0 : ℚ) : ℝ) ≤ A y}) := cC.inter (isClosed_le z.1 Ac.1)
  have dB : DS (C ∩ {y | ((0 : ℚ) : ℝ) ≤ A y}) := dC.inter (DS.le z Ac)
  have cA : IsClosed (C ∩ {y | g y ≤ ((0 : ℚ) : ℝ)}) := cC.inter (isClosed_le gc.1 z.1)
  have dA : DS (C ∩ {y | g y ≤ ((0 : ℚ) : ℝ)}) := dC.inter (DS.le gc z)
  have o1 : ∀ x : ℝ, 0 < ((1 : ℚ) : ℝ) + |x| := fun x => by have := abs_nonneg x; push_cast; linarith
  have gB : ∀ y ∈ C ∩ {y | ((0 : ℚ) : ℝ) ≤ A y}, 0 < g y := fun y hy => by
    have a1 : ((0 : ℚ) : ℝ) ≤ A y := hy.2
    rw [Rat.cast_zero] at a1
    rcases h y hy.1 with q | q
    · simp only [A] at a1; linarith
    · simp only [g]; linarith
  obtain ⟨u, u1, u2, u3⟩ := small1 cl (g := fun y => (((0 : ℚ) : ℝ) - A y) * (((1 : ℚ) : ℝ) + |g y|)⁻¹) (cd_mul (cd_sub z Ac) (cd_inv (cd_add (cd_rat 1) (cd_abs gc)) fun y => (o1 _).ne')) cA dA (fun y hy => by
    refine mul_pos ?_ (inv_pos.2 (o1 _))
    have a1 : g y ≤ ((0 : ℚ) : ℝ) := hy.2
    rw [Rat.cast_zero] at a1 ⊢
    rcases h y hy.1 with q | q
    · simp only [A]; linarith
    · simp only [g] at a1; linarith)
  obtain ⟨v, v1, v2, v3⟩ := small1 cl (g := fun y => g y * (((1 : ℚ) : ℝ) + |A y|)⁻¹) (cd_mul gc (cd_inv (cd_add (cd_rat 1) (cd_abs Ac)) fun y => (o1 _).ne')) cB dB (fun y hy => mul_pos (gB y hy) (inv_pos.2 (o1 _)))
  obtain ⟨t, t1, t2, t3, t4⟩ := ury cl gc (expl_cd u1) (v := fun y => (v y)⁻¹) (cd_inv (expl_cd v1) fun y => (v2 y).1.ne') (fun y => (u2 y).1) cB dB gB
  have tp : ∀ y, 0 < ((1 : ℚ) : ℝ) + t y := fun y => by have := t2 y; push_cast; linarith
  have nt : (fun y => ((1 : ℚ) : ℝ) + t y) ∈ Nh E H := nh_expl (.add (.reg (Reg.const 1)) t1)
  refine ⟨_, nh_mul (nh_add n1 (nh_mul (nh_expl t1) n2)) (nh_inv nt fun y => (tp y).ne'), fun y hy => ?_⟩
  -- A < t g is enough
  have key : A y < t y * g y → |(h1 y + t y * h2 y) * (((1 : ℚ) : ℝ) + t y)⁻¹ - f y| < δ y := fun k => by
    have e : (h1 y + t y * h2 y) * (((1 : ℚ) : ℝ) + t y)⁻¹ - f y = ((h1 y - f y) + t y * (h2 y - f y)) / (((1 : ℚ) : ℝ) + t y) := by
      have := (tp y).ne'
      field_simp; push_cast; ring
    rw [e, abs_div, abs_of_pos (tp y), div_lt_iff₀ (tp y)]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos (t2 y)]
    simp only [A, g] at k
    push_cast
    nlinarith
  refine key ?_
  by_cases q : g y ≤ 0
  · have b1 := t3 y q
    have b2 := u3 y ⟨hy, by show g y ≤ ((0 : ℚ) : ℝ); rwa [Rat.cast_zero]⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (o1 _), abs_of_nonpos q] at b2
    push_cast at b2
    have b3 := t2 y
    have b4 : t y * -g y ≤ u y * -g y := mul_le_mul_of_nonneg_right b1.le (by linarith)
    have b5 := (u2 y).1
    nlinarith
  · have q' := not_le.1 q
    by_cases w : 0 ≤ A y
    · have hB : y ∈ C ∩ {y | ((0 : ℚ) : ℝ) ≤ A y} := ⟨hy, by show ((0 : ℚ) : ℝ) ≤ A y; rwa [Rat.cast_zero]⟩
      have b1 := t4 y hB
      have b2 := v3 y hB
      rw [← div_eq_mul_inv, le_div_iff₀ (o1 _), abs_of_nonneg w] at b2
      push_cast at b2
      have b3 : 1 < t y * v y := by rwa [inv_lt_iff_one_lt_mul₀ (v2 y).1] at b1
      have b4 := mul_le_mul_of_nonneg_left b2 (t2 y).le
      have b5 : 1 * (1 + A y) < t y * v y * (1 + A y) := mul_lt_mul_of_pos_right b3 (by linarith)
      linarith
    · have := mul_pos (t2 y) q'; linarith [not_le.1 w]

/-- **ONE FUNCTION** -/
theorem one [Fintype s] (cl : IsClosed (Basic E H)) {f δ : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (hδ : δ ∈ CD (Basic E H)) (δ0 : ∀ y, 0 < δ y) : ∃ h ∈ Nh E H, ∀ y, |h y - f y| < δ y := by
  classical
  obtain ⟨ι, _, d, e, a, d1, he, ha, cov⟩ := cover hf
  let Z : ι → Basic E H → Prop := fun i y => pe (fun j => a i j y) (d i) 0 (f y) = 0 ∧ f y ∈ Tm (pl (fun j => a i j y) (d i)) (e i) (d i)
  have key : ∀ (T : Finset ι) (C : Set (Basic E H)), IsClosed C → DS C → (∀ y ∈ C, ∃ i ∈ T, Z i y) → ∃ h ∈ Nh E H, ∀ y ∈ C, |h y - f y| < δ y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun C _ _ hC => ⟨fun _ => 0, nh_expl (.con isAlgebraic_zero), fun y hy => by obtain ⟨i, hi, -⟩ := hC y hy; exact absurd hi (Finset.notMem_empty _)⟩
    | insert i T hi ih =>
      intro C cC dC hC
      have ac : ∀ j, a i j ∈ CD (Basic E H) := fun j => expl_cd (ha i j)
      have z : (fun _ => ((0 : ℚ) : ℝ)) ∈ CD (Basic E H) := cd_rat 0
      obtain ⟨g, g1, g2⟩ := cd_mins (E := E) (H := H) (Finset.Icc 1 (d i)) (f := fun k y => e i k * pe (fun j => a i j y) (d i) k (f y)) fun k _ => cd_mul (expl_cd (.reg (sgn_reg (he i) k))) (cd_pe ac (d i) k hf)
      have gT : ∀ y, 0 < g y ↔ f y ∈ Tm (pl (fun j => a i j y) (d i)) (e i) (d i) := fun y => by
        rw [pl_tm]
        exact ⟨fun q k k1 kd => q.trans_le ((g2 y).1 k (Finset.mem_Icc.2 ⟨k1, kd⟩)), fun q => (g2 y).2 fun k hk => q k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2⟩
      have bad : ∀ {h : Basic E H → ℝ}, h ∈ Nh E H → IsClosed {y | δ y ≤ |h y - f y|} ∧ DS {y | δ y ≤ |h y - f y|} := fun hN => by
        have := cd_abs (cd_sub hN.1 hf)
        exact ⟨isClosed_le hδ.1 this.1, DS.le hδ this⟩
      -- outside the open set
      obtain ⟨h1, N1, G1⟩ := ih (C ∩ {y | g y ≤ ((0 : ℚ) : ℝ)}) (cC.inter (isClosed_le g1.1 z.1)) (dC.inter (DS.le g1 z)) fun y hy => by
        obtain ⟨j, hj, k⟩ := hC y hy.1
        rcases Finset.mem_insert.1 hj with rfl | hj
        · have a1 : g y ≤ ((0 : ℚ) : ℝ) := hy.2
          rw [Rat.cast_zero] at a1
          exact absurd ((gT y).2 k.2) (not_lt.2 a1)
        · exact ⟨j, hj, k⟩
      have c2 := cC.inter (bad N1).1
      have e2 := dC.inter (bad N1).2
      have in2 : ∀ y ∈ C ∩ {y | δ y ≤ |h1 y - f y|}, 0 < g y := fun y hy => by
        by_contra q
        have := G1 y ⟨hy.1, by show g y ≤ ((0 : ℚ) : ℝ); rw [Rat.cast_zero]; exact not_lt.1 q⟩
        exact absurd this (not_lt.2 hy.2)
      -- the closed part in the zero set
      have pz := cd_pe ac (d i) 0 hf
      have cz : IsClosed {y : Basic E H | pe (fun j => a i j y) (d i) 0 (f y) = 0} := isClosed_eq pz.1 continuous_const
      have dz : DS {y : Basic E H | pe (fun j => a i j y) (d i) 0 (f y) = 0} := by
        obtain ⟨-, p', p1, p2⟩ := pz
        exact ⟨_, Dn.eq p1 (DF.rat 0), fun y => by rw [p2, Rat.cast_zero]; rfl⟩
      obtain ⟨h2, N2, G2⟩ := loc1 cl hf hδ δ0 (d1 i) (he i) (ha i) (c2.inter cz) (e2.inter dz) fun y hy => ⟨hy.2, (gT y).1 (in2 y hy.1)⟩
      obtain ⟨h3, N3, G3⟩ := ih ((C ∩ {y | δ y ≤ |h1 y - f y|}) ∩ {y | δ y ≤ |h2 y - f y|}) (c2.inter (bad N2).1) (e2.inter (bad N2).2) fun y hy => by
        obtain ⟨j, hj, k⟩ := hC y hy.1.1
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd (G2 y ⟨hy.1, k.1⟩) (not_lt.2 hy.2)
        · exact ⟨j, hj, k⟩
      obtain ⟨h4, N4, G4⟩ := patch cl hf hδ c2 e2 N2 N3 fun y hy => by
        by_cases q : |h2 y - f y| < δ y
        · exact .inl q
        · exact .inr (G3 y ⟨hy, not_lt.1 q⟩)
      exact patch cl hf hδ cC dC N1 N4 fun y hy => by
        by_cases q : |h1 y - f y| < δ y
        · exact .inl q
        · exact .inr (G4 y ⟨hy, not_lt.1 q⟩)
  obtain ⟨h, N, G⟩ := key Finset.univ Set.univ isClosed_univ DS.univ fun y _ => by obtain ⟨i, hi⟩ := cov y; exact ⟨i, Finset.mem_univ _, hi⟩
  exact ⟨h, N, fun y => G y trivial⟩

/-- **APPROXIMATION ON A MODEL**: the named input `ApxN` of PT4JpAp, proved -/
theorem apxN : PT4.Jp.ApxN := by
  intro s _ E H cl I _ f δ hf hδ δ0
  choose h N G using fun i => one cl (hf i) hδ δ0
  obtain ⟨s', i, E', H', θ, m, r⟩ := nh_fin N s E H (Homeomorph.refl _) isM_refl
  exact ⟨s', i, E', H', θ, m, fun j y => h j (θ y), r, fun j y => (G j (θ y)).le⟩

/-- Lemma 5.4 for a closed S, without a hypothesis -/
theorem extRealC : PT4.Jp.ExtRealC := PT4.Jp.extRealC_of apxN

end PT4.Cx
