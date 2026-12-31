/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.OuterFrusta
public import Library.MarkedFacetSteps.SecantMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the last sentence of "Collars": the linear part, and one ϑ for the small cones

PRINTED (Section 10, "Fine subdivisions"): "[…] its simplices have only finitely many shapes, up to scale and for all r together [Edelsbrunner and Grayson]. So for a compact family of simplices the condition in Step 10.f holds with one ϑ for all r." PRINTED ("Collars", last sentence): "In the use below Υ_y is linear on the cones over K and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one ϑ." PRINTED (the use, part (4)): "Step 10.e gives Υ_y, linear near F'_j, with Υ_y(F'_j)=F_j. Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f."

HAND PROOF. (a) Linear part (`thin_collar_linear`). By Step 10.e Υ_y is linear at all x ≠ 0 with dist(x, C(y))² ≤ w|x|², C(y) the cone over K_y, with one w > 0. A point x = c + (1+s)(k - c), k in K, has the distance at most s|k - c| ≤ 2sM from C(y). The hyperplane of K does not contain 0, so |x| ≥ 1/B with one B. So for s ≤ √w/(2MB) the condition holds. Υ_y is homogeneous, so it is linear on the cone.
(b) One ϑ (`small_cones`). Let P_w(y), w in W, be the old vertices, linearly independent on each simplex of the table. By compactness there is one C with |a_w| ≤ C|Σ a_w P_w(y)| for all lists a with support in a simplex (`coeff_bound`). Let σ be a simplex of the edgewise subdivision with k+1 vertices v_n, and x = Σ β_n v_n. The old coordinates of x are a_w = Σ β_n n_w/r. So Σ β = Σ a is at most |W|C|x|. The lists n of σ are a chain with differences 0 and 1 of the partial sums. For n in σ, not the least, there is a place w at which the lists from n on have the value N(w) and the smaller ones N(w) - 1. So the sum of β over the lists from n on is r(a_{≤w}) - (N(w) - 1)Σβ, at most 2r|W|C|x|. The difference of two such sums is β_n, so |β_n| ≤ 4r|W|C|x|. The diameter μ of the simplex is at most 2|W|M/r, so |β_n| ≤ 8|W|²MC|x|/μ. The number ϑ = 1/(8|W|²MC + |W|C + 1) does not depend on r, y or σ. The distance of the simplex from 0 is at least 1/(|W|C), because the coordinates of its points have the sum 1. For large r we have μ ≤ μ₀. This does not use the count of the shapes.

FIDELITY. `Small k a ϑ μ₀ v s` (Library, SecantMaps) is the condition of Step 10.f for a simplicial cone: k+1 independent generators, distance of their simplex from 0 at least 1/a, diameter μ ≤ μ₀, and each x is α_0 v_0 + Σ α_i (v_i - v_0) with |α_0| ≤ |x|/ϑ and |α_i| ≤ |x|/(ϑμ). The paper has k = 3. `small_cones`: a and ϑ are chosen before μ₀, and r₀ after it, as Step 10.f needs; W is any ordered finite set of names with one table 𝒯 for all y in the compact space S; so it is the statement for each compact family of simplicial cones, "all other new cones". `collar_use` is the last printed sentence for the collar: there is one constant ϱ₀, smaller than all ϱ(y), with Υ_y linear on the cones over K and over its thin collar (all points l·x, l ≥ 0, x in c+(1+ϱ₀)(K-c)), and one a and one ϑ such that for each μ₀ the cones over the simplices of the subdivided outer frusta satisfy `Small` for all r ≥ r₀. The hypothesis on Υ is the conclusion of Step 10.e (Library, `motions`): homogeneous, and equal to a linear map L(y) near the cone C(y), with one w. K is given as in the paper (A_j = (x_j | N_j), D_j = F_j - c_j): by its vertices d_a in the coordinates of its hyperplane, with the inner point 0 (`Body3 (d y) 0 T (h y)`; there the inner point is interior, so the coordinate space has the dimension of K), and by the injective map x ↦ c + N x into the space E of the fans; p_a = c + N d_a. The form g_y is the σ of the paper: the hyperplane g_y = 1 contains K. `collar_use_tetrahedron` shows that the hypotheses can be met in the 4-space. The lengths of the generators are bounded for the outer names; for the vertices of K and the means the bound is `collar_lengths` (file `CollarLengths`). `new_cones` (file `CollarSecant`) has the condition of Step 10.f for all new cones together. NOT STATED: that the cells outside the collar together with it are one fan; this is part of the proof of (∗), not of this passage.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `small_cones` STRONGER: one ϑ for a compact family, for each dimension and a whole complex of simplices. `coeff_bound` WEAKER: a step of it.
* `collar_use` with `small_cones` has the last sentence on the collars. `collar_use` alone is WEAKER: the new cones outside the collar are missing. `thin_collar_linear` WEAKER: only the linear part. `collar_use_tetrahedron` WEAKER: one example.
* The hypothesis on Υ says that it is linear within one angle of the cones. The paper gets this in the proof of Step 10.e; the statement of that step says only "in a neighbourhood".
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (Small)

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]

section small

variable {W : Type} [Fintype W] {P : S → W → E} {𝒯 : Set (Finset W)}

theorem bound_all (cP : ∀ w, Continuous fun y => P y w) : ∃ M : ℝ, 0 < M ∧ ∀ y w, ‖P y w‖ ≤ M := by
  have : ∀ w, ∃ M, ∀ y, ‖P y w‖ ≤ M := fun w => by
    obtain ⟨M, h⟩ := isCompact_univ.exists_bound_of_continuousOn (cP w).continuousOn
    exact ⟨M, fun y => h y (Set.mem_univ y)⟩
  choose M hM using this
  refine ⟨1 + ∑ w, |M w|, by have : 0 ≤ ∑ w, |M w| := Finset.sum_nonneg fun w _ => abs_nonneg _; linarith, fun y w => ?_⟩
  have := Finset.single_le_sum (f := fun w => |M w|) (fun w _ => abs_nonneg _) (mem_univ w)
  linarith [hM w y, le_abs_self (M w)]

/-- One constant bounds the coordinates in all simplices of a compact family. -/
theorem coeff_bound (cP : ∀ w, Continuous fun y => P y w) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, ∀ a : W → ℝ, supp a ∈ 𝒯 → ∀ w, |a w| ≤ C * ‖∑ w, a w • P y w‖ := by
  have one : ∀ τ : Finset W, ∃ ε : ℝ, 0 < ε ∧ (τ ∈ 𝒯 → ∀ y, ∀ a : W → ℝ, (∀ w, w ∉ τ → a w = 0) → ‖a‖ = 1 → ε ≤ ‖∑ w, a w • P y w‖) := fun τ => by
    by_cases hτ : τ ∈ 𝒯
    · have cl : IsClosed {a : W → ℝ | ∀ w, w ∉ τ → a w = 0} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq (continuous_apply w) continuous_const
      have cp : IsCompact ((Set.univ : Set S) ×ˢ ({a : W → ℝ | ∀ w, w ∉ τ → a w = 0} ∩ Metric.sphere 0 1)) := isCompact_univ.prod ((isCompact_sphere _ _).inter_left cl)
      have cf : Continuous fun z : S × (W → ℝ) => ‖∑ w, z.2 w • P z.1 w‖ :=
        (continuous_finsetSum _ fun w _ => ((continuous_apply w).comp continuous_snd).smul ((cP w).comp continuous_fst)).norm
      obtain ⟨ε, e0, he⟩ := cp.exists_forall_le' cf.continuousOn (a := 0) (by
        rintro ⟨y, a⟩ ⟨-, h1, h2⟩
        refine norm_pos_iff.2 fun k => ?_
        have h2 : ‖a‖ = 1 := by simpa using h2
        have z := Fintype.linearIndependent_iff.1 (li y τ hτ) (fun i => a i) (by
          rw [Finset.sum_coe_sort τ fun w => a w • P y w, Finset.sum_subset (subset_univ τ) fun w _ hw => by rw [show a w = 0 from h1 w hw, zero_smul]]; exact k)
        have : a = 0 := funext fun w => by
          by_cases hw : w ∈ τ
          exacts [z ⟨w, hw⟩, h1 w hw]
        rw [this, norm_zero] at h2; exact zero_ne_one h2)
      exact ⟨ε, e0, fun _ y a h1 h2 => he (y, a) ⟨Set.mem_univ y, h1, by simpa using h2⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hτ⟩
  choose ε e0 he using one
  have pos : ∀ τ, 0 ≤ (ε τ)⁻¹ := fun τ => (inv_pos.2 (e0 τ)).le
  refine ⟨∑ τ, (ε τ)⁻¹, Finset.sum_pos (fun τ _ => inv_pos.2 (e0 τ)) univ_nonempty, fun y a ha w => ?_⟩
  refine (norm_le_pi_norm a w).trans ?_
  by_cases z : a = 0
  · rw [z, norm_zero]; exact mul_nonneg (Finset.sum_nonneg fun τ _ => pos τ) (norm_nonneg _)
  have n0 := norm_pos_iff.2 z
  have := he _ ha y (‖a‖⁻¹ • a) (fun w hw => by
    have : a w = 0 := by by_contra k; exact hw (mem_supp.2 k)
    simp [this]) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  have e : ∑ w, (‖a‖⁻¹ • a) w • P y w = ‖a‖⁻¹ • ∑ w, a w • P y w := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [e, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ n0] at this
  calc ‖a‖ ≤ (ε (supp a))⁻¹ * ‖∑ w, a w • P y w‖ := by rwa [← div_eq_inv_mul, le_div_iff₀ (e0 _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun τ _ => pos τ) (mem_univ _)) (norm_nonneg _)

variable [LinearOrder W] {r : ℕ}

theorem mix_sum (r0 : 0 < r) (γ : Lists W r → ℝ) : ∑ w, mix γ w = ∑ n, γ n := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  unfold mix; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have : ∑ w, (n.at w : ℝ) = r := by exact_mod_cast n.2
  rw [this, div_self r0, mul_one]

theorem mix_supp {σ : Finset (Lists W r)} {γ : Lists W r → ℝ} (s : supp γ ⊆ σ) : supp (mix γ) ⊆ σ.biUnion Lists.car := fun w hw => by
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mem_supp (f := mix γ)).1 hw)
  refine mem_biUnion.2 ⟨n, s (mem_supp.2 (left_ne_zero_of_mul hn)), mem_filter.2 ⟨mem_univ _, fun k => hn ?_⟩⟩
  rw [k]; simp

theorem cum_le_r (n : Lists W r) (w : W) : cum n.at w ≤ r := by
  have : ∑ w, n.at w = r := n.2
  exact (Finset.sum_le_sum_of_subset (subset_univ _)).trans this.le

/-- the numbers of two neighbours differ by at most 2 -/
theorem at_diff {n n' : Lists W r} (h : Near (cum n.at) (cum n'.at)) (w : W) : |(n.at w : ℝ) - n'.at w| ≤ 2 := by
  have e := cum_eq n.at w; have e' := cum_eq n'.at w
  have k : (∃ v, cumlt n.at w = cum n.at v ∧ cumlt n'.at w = cum n'.at v) ∨ (cumlt n.at w = 0 ∧ cumlt n'.at w = 0) := by
    by_cases q : ∃ v, v < w
    · obtain ⟨u, hu⟩ := q
      obtain ⟨v, hv, mv⟩ := (univ.filter (· < w)).exists_max_image id ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩⟩
      have : univ.filter (· < w) = univ.filter (· ≤ v) := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun k => mv x (mem_filter.2 ⟨mem_univ x, k⟩), fun k => k.trans_lt (mem_filter.1 hv).2⟩
      exact .inl ⟨v, by unfold cumlt cum; rw [this], by unfold cumlt cum; rw [this]⟩
    · push Not at q
      have : univ.filter (· < w) = ∅ := filter_eq_empty_iff.2 fun v _ => not_lt.2 (q v)
      exact .inr ⟨by unfold cumlt; rw [this]; simp, by unfold cumlt; rw [this]; simp⟩
  have z : ((n.at w : ℤ) - n'.at w) ≤ 2 ∧ -2 ≤ ((n.at w : ℤ) - n'.at w) := by
    rcases k with ⟨v, a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
    · have := h w; have := h v; omega
    · have := h w; have := h v; omega
    · have := h w; omega
    · have := h w; omega
  rw [abs_le]
  constructor
  · exact_mod_cast z.2
  · exact_mod_cast z.1

/-- **The coefficients in a small simplex**: the bound is `r` times a constant. -/
theorem small_coeff (r0 : 0 < r) {σ : Finset (Lists W r)} (hσ : ∀ n ∈ σ, ∀ n' ∈ σ, Near (cum n.at) (cum n'.at)) {β : Lists W r → ℝ} (s : supp β ⊆ σ) {b : ℝ} (hb : ∀ w, |mix β w| ≤ b) :
    |∑ n, β n| ≤ Fintype.card W * b ∧ ∀ n, |β n| ≤ 4 * r * (Fintype.card W * b) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have part : ∀ A : Finset W, |∑ w ∈ A, mix β w| ≤ Fintype.card W * b := fun A => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) fun w _ _ => abs_nonneg _).trans ?_)
    refine (Finset.sum_le_sum fun w _ => hb w).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have tot : |∑ n, β n| ≤ Fintype.card W * b := by rw [← mix_sum r0]; exact part univ
  set Q := (Fintype.card W : ℝ) * b with hQ
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans tot
  have o : ∀ n, n ∉ σ → β n = 0 := fun n hn => by by_contra k; exact hn (s (mem_supp.2 k))
  -- the sum from n on
  have up : ∀ n ∈ σ, |∑ l ∈ σ.filter fun l => size (cum n.at) ≤ size (cum l.at), β l| ≤ 2 * r * Q := fun n hn => by
    by_cases l : ∃ i ∈ σ, size (cum i.at) < size (cum n.at)
    · obtain ⟨w, hw⟩ := separate (c := fun n : Lists W r => cum n.at) lists_inj hσ hn l
      obtain ⟨i, hi, hl⟩ := l
      have c1 : (1 : ℝ) ≤ (cum n.at w : ℕ) := by
        have : 1 ≤ cum n.at w := by rw [← (hw i hi).2 hl]; exact Nat.le_add_left _ _
        exact_mod_cast this
      have c2 : ((cum n.at w : ℕ) : ℝ) ≤ r := by exact_mod_cast cum_le_r n w
      have e : ∑ l ∈ σ.filter (fun l => size (cum n.at) ≤ size (cum l.at)), β l = r * cum (mix β) w - ((cum n.at w : ℕ) - 1) * ∑ n, β n := by
        rw [← mix_cum r0, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
        rw [← Finset.sum_subset (subset_univ σ) fun l _ hl => by rw [o l hl]; ring]
        refine Finset.sum_congr rfl fun l hl => ?_
        split_ifs with g
        · rw [show cum l.at w = cum n.at w from (hw l hl).1 g]; ring
        · have : ((cum l.at w : ℕ) : ℝ) + 1 = (cum n.at w : ℕ) := by exact_mod_cast (hw l hl).2 (not_le.1 g)
          rw [← this]; ring
      rw [e]
      have a1 : |(r : ℝ) * cum (mix β) w| ≤ r * Q := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]; exact mul_le_mul_of_nonneg_left (part _) (by linarith)
      have a2 : |(((cum n.at w : ℕ) : ℝ) - 1) * ∑ n, β n| ≤ r * Q := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((cum n.at w : ℕ) : ℝ) - 1)]
        exact mul_le_mul (by linarith) tot (abs_nonneg _) (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    · push Not at l
      rw [filter_true_of_mem fun i hi => l i hi, Finset.sum_subset (subset_univ σ) fun i _ hi => o i hi]
      nlinarith
  refine ⟨tot, fun n => ?_⟩
  by_cases hn : n ∈ σ
  · have same : ∀ l ∈ σ, size (cum l.at) = size (cum n.at) → l = n := fun l hl g => lists_inj (funext fun w =>
      le_antisymm (near_le (hσ l hl n hn) g.le w).1 (near_le (hσ n hn l hl) g.ge w).1)
    have e : ∑ l ∈ σ.filter (fun l => size (cum n.at) ≤ size (cum l.at)), β l = β n + ∑ l ∈ σ.filter (fun l => size (cum n.at) < size (cum l.at)), β l := by
      have : σ.filter (fun l => size (cum n.at) ≤ size (cum l.at)) = insert n (σ.filter fun l => size (cum n.at) < size (cum l.at)) := by
        ext l; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨a, b⟩
          rcases b.lt_or_eq with b | b
          exacts [.inr ⟨a, b⟩, .inl (same l a b.symm)]
        · rintro (rfl | ⟨a, b⟩)
          exacts [⟨hn, le_rfl⟩, ⟨a, b.le⟩]
      rw [this, Finset.sum_insert (by simp)]
    have two : |∑ l ∈ σ.filter (fun l => size (cum n.at) < size (cum l.at)), β l| ≤ 2 * r * Q := by
      rcases (σ.filter fun l => size (cum n.at) < size (cum l.at)).eq_empty_or_nonempty with z | z
      · rw [z, Finset.sum_empty, abs_zero]; nlinarith
      · obtain ⟨m, hm, mm⟩ := Finset.exists_min_image _ (fun l : Lists W r => size (cum l.at)) z
        have : σ.filter (fun l => size (cum n.at) < size (cum l.at)) = σ.filter fun l => size (cum m.at) ≤ size (cum l.at) := by
          ext l; simp only [mem_filter]
          exact ⟨fun k => ⟨k.1, mm l (mem_filter.2 k)⟩, fun k => ⟨k.1, (mem_filter.1 hm).2.trans_le k.2⟩⟩
        rw [this]; exact up m (mem_filter.1 hm).1
    have := up n hn
    rw [e] at this
    rw [abs_le] at this two ⊢
    constructor <;> linarith [this.1, this.2, two.1, two.2]
  · rw [o n hn, abs_zero]; positivity

/-- **"for a compact family of simplices the condition in Step 10.f holds with one ϑ for all r"**, and the cones are small for large `r`. -/
theorem small_cones {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
      (∀ n : Lists W r, n.car ∈ 𝒯 → 1 / a ≤ ‖place (P y) n‖ ∧ ‖place (P y) n‖ ≤ a) ∧
      ∀ σ ∈ Edge 𝒯 r, σ.card = k + 1 → Small k a ϑ μ0 (place (P y)) (σ : Set (Lists W r)) := by
  obtain ⟨C, C0, hC⟩ := coeff_bound cP li
  obtain ⟨M, M0, hM⟩ := bound_all cP
  set q : ℝ := ((Fintype.card W : ℕ) : ℝ) with hq
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have qC : 0 ≤ q * C := mul_nonneg q0 C0.le
  set Θ := 8 * q ^ 2 * M * C + q * C + 1 with hΘ
  have Θ0 : 0 < Θ := by positivity
  have a1 : 1 ≤ 1 + q * C + M := by linarith
  -- a point with coordinates of sum 1
  have pt : ∀ y (x : W → ℝ), (∀ w, 0 ≤ x w) → ∑ w, x w = 1 → supp x ∈ 𝒯 → 1 / (1 + q * C + M) ≤ ‖∑ w, x w • P y w‖ ∧ ‖∑ w, x w • P y w‖ ≤ 1 + q * C + M := fun y x x0 x1 xs => by
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ q * (C * ‖∑ w, x w • P y w‖) := by
        rw [← x1]
        refine (Finset.sum_le_sum fun w _ => (le_abs_self _).trans (hC y x xs w)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]; rfl
      nlinarith [norm_nonneg (∑ w, x w • P y w)]
    · refine (norm_sum_le _ _).trans ?_
      have : ∑ w, ‖x w • P y w‖ ≤ ∑ w, x w * M := Finset.sum_le_sum fun w _ => by
        rw [norm_smul, Real.norm_of_nonneg (x0 w)]; exact mul_le_mul_of_nonneg_left (hM y w) (x0 w)
      rw [← Finset.sum_mul, x1, one_mul] at this
      linarith
  refine ⟨1 + q * C + M, 1 / Θ, a1, by positivity, fun μ0 m0 => ⟨⌈2 * q * M / μ0⌉₊, fun r hr r0 y => ⟨fun n hn => ?_, fun σ hσ card => ?_⟩⟩⟩
  · have r0' : (0 : ℝ) < r := by exact_mod_cast r0
    refine pt y (fun w => (n.at w : ℝ) / r) (fun w => by positivity) ?_ ?_
    · rw [← Finset.sum_div, div_eq_one_iff_eq r0'.ne']; exact_mod_cast n.2
    · refine dn _ hn _ fun w hw => mem_filter.2 ⟨mem_univ w, fun k => (mem_supp (f := fun w => (n.at w : ℝ) / r)).1 hw (by rw [k]; simp)⟩
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  let e : Fin (k + 1) → Lists W r := fun i => ((σ.equivFinOfCardEq card).symm i).1
  have ei : Function.Injective e := Subtype.val_injective.comp (σ.equivFinOfCardEq card).symm.injective
  have er : Set.range e = σ := by
    ext n; constructor
    · rintro ⟨i, rfl⟩; exact ((σ.equivFinOfCardEq card).symm i).2
    · intro hn; exact ⟨σ.equivFinOfCardEq card ⟨n, hn⟩, by simp [e]⟩
  have es : ∀ i, e i ∈ σ := fun i => ((σ.equivFinOfCardEq card).symm i).2
  -- the coordinates of a combination
  have key : ∀ g : Fin (k + 1) → ℝ, |∑ i, g i| ≤ q * (C * ‖∑ i, g i • place (P y) (e i)‖) ∧ ∀ i, |g i| ≤ 4 * r * (q * (C * ‖∑ i, g i • place (P y) (e i)‖)) := fun g => by
    have s : supp (Function.extend e g 0) ⊆ σ := by
      rw [ext_supp ei]; intro n hn; obtain ⟨i, -, rfl⟩ := mem_image.1 hn; exact es i
    have x : ∑ i, g i • place (P y) (e i) = ∑ w, mix (Function.extend e g 0) w • P y w := by rw [← mix_place, ext_sum ei]
    obtain ⟨h1, h2⟩ := small_coeff r0 hσ.2 s (b := C * ‖∑ i, g i • place (P y) (e i)‖) fun w => by
      rw [x]; exact hC y _ (dn _ hσ.1 _ (mix_supp s)) w
    rw [ext_one ei] at h1
    exact ⟨h1, fun i => by have := h2 (e i); rwa [ei.extend_apply] at this⟩
  have ind : LinearIndependent ℝ fun i => place (P y) (e i) := Fintype.linearIndependent_iff.2 fun g hg i => by
    have := (key g).2 i
    rw [hg, norm_zero, mul_zero, mul_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have rg : (Set.range fun i => place (P y) (e i)) = place (P y) '' (σ : Set (Lists W r)) := by rw [← er, ← Set.range_comp]; rfl
  -- the diameter
  have dm : ∀ n ∈ σ, ∀ n' ∈ σ, dist (place (P y) n) (place (P y) n') ≤ 2 * q * M / r := fun n hn n' hn' => by
    rw [dist_eq_norm]; unfold place
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ w ∈ (univ : Finset W), ‖((n.at w : ℝ) / r) • P y w - ((n'.at w : ℝ) / r) • P y w‖ ≤ 2 / r * M := fun w _ => by
      rw [← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos r0']
      exact mul_le_mul (div_le_div_of_nonneg_right (at_diff (hσ.2 n hn n' hn') w) r0'.le) (hM y w) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; show q * _ = _; ring
  have dle : Metric.diam (convexHull ℝ (Set.range fun i => place (P y) (e i))) ≤ 2 * q * M / r := by
    rw [convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact dm _ (es i) _ (es j)
  refine ⟨e, ei, er, ind, fun x hx => ?_, dle.trans ?_, fun x => ?_⟩
  · rw [rg, hull_part] at hx
    obtain ⟨l, l0, l1, ls, rfl⟩ := hx
    have s : supp l ⊆ σ := fun n hn => ls n (mem_supp.1 hn)
    have H := mix_wt r0 (𝒯 := 𝒯) (γ := l) ⟨l0, l1, dn _ hσ.1 _ (biUnion_subset_biUnion_of_subset_left _ s), fun n hn n' hn' => hσ.2 n (s hn) n' (s hn')⟩ dn
    rw [mix_place]; exact (pt y _ H.nn H.one H.tab).1
  · rw [div_le_iff₀ r0', ← div_le_iff₀' m0]; exact (Nat.le_ceil _).trans (by exact_mod_cast hr)
  · let B := basisOfLinearIndependentOfCardEqFinrank ind (by rw [Fintype.card_fin, hk])
    have xe : ∑ i, B.repr x i • place (P y) (e i) = x := by
      have := B.sum_repr x; simpa [B] using this
    obtain ⟨h1, h2⟩ := key fun i => B.repr x i
    rw [xe] at h1 h2
    refine ⟨Fin.cons (∑ i, B.repr x i) fun i => B.repr x i.succ, ?_, ?_, fun i => ?_⟩
    · conv_lhs => rw [← xe]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => B.repr x i), add_smul]; abel
    · rw [Fin.cons_zero, div_div_eq_mul_div, div_one]
      refine h1.trans ?_
      have : 0 ≤ 8 * q ^ 2 * M * C * ‖x‖ := by positivity
      rw [hΘ]; nlinarith [norm_nonneg x]
    · rw [Fin.cons_succ]
      set μ := Metric.diam (convexHull ℝ (Set.range fun i => place (P y) (e i))) with hμ
      have μp : 0 < μ := by
        have : place (P y) (e i.succ) ≠ place (P y) (e 0) := fun k => Fin.succ_ne_zero i (ind.injective k)
        exact (dist_pos.2 this).trans_le (Metric.dist_le_diam_of_mem (isBounded_convexHull.2 (Set.finite_range _).isBounded) (subset_convexHull ℝ _ ⟨_, rfl⟩) (subset_convexHull ℝ _ ⟨_, rfl⟩))
      rw [le_div_iff₀ (by positivity)]
      have rμ : r * μ ≤ 2 * q * M := by rw [le_div_iff₀ r0'] at dle; linarith
      have x0 := norm_nonneg x
      have s1 : |B.repr x i.succ| * μ ≤ 8 * q ^ 2 * M * C * ‖x‖ := by
        calc _ ≤ 4 * r * (q * (C * ‖x‖)) * μ := mul_le_mul_of_nonneg_right (h2 _) μp.le
          _ = (r * μ) * (4 * (q * (C * ‖x‖))) := by ring
          _ ≤ (2 * q * M) * (4 * (q * (C * ‖x‖))) := mul_le_mul_of_nonneg_right rμ (by positivity)
          _ = _ := by ring
      rw [show |B.repr x i.succ| * (1 / Θ * μ) = |B.repr x i.succ| * μ / Θ by ring, div_le_iff₀ Θ0]
      refine s1.trans ?_
      have : 0 ≤ (q * C + 1) * ‖x‖ := by positivity
      rw [hΘ]; nlinarith

end small

/-! ### The collar -/

section use

variable {V : Type} [Fintype V] [LinearOrder V] {p : S → V → E} {c : S → E} {T : Set (Finset V)} {g : S → E →L[ℝ] ℝ}

/-- **`Υ_y` is linear on the cones over `K` and over its thin collar**, if `ϱ₀` is small. -/
theorem thin_collar_linear (cp : ∀ a, Continuous fun y => p y a) (cg : Continuous g) (gp : ∀ y a, g y (p y a) = 1)
    (cK : ∀ y, c y ∈ convexHull ℝ (Set.range (p y))) {C : S → Set E} (KC : ∀ y, convexHull ℝ (Set.range (p y)) ⊆ C y) {Υ : S → E → E} {L : S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ y x, x ≠ 0 → Metric.infDist x (C y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L y x) :
    ∃ ϱ1 : ℝ, 0 < ϱ1 ∧ ∀ s, 0 ≤ s → s ≤ ϱ1 → ∀ y, ∀ x ∈ (fun k => c y + (1 + s) • (k - c y)) '' convexHull ℝ (Set.range (p y)), ∀ l : ℝ, 0 ≤ l → Υ y (l • x) = L y (l • x) := by
  obtain ⟨M, M0, hM⟩ := bound_all cp
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have hB : ∀ y, ‖g y‖ ≤ 1 + |B| := fun y => by linarith [hB y (Set.mem_univ y), le_abs_self B]
  have B0 : 0 < 1 + |B| := by positivity
  have kM : ∀ y, ∀ k ∈ convexHull ℝ (Set.range (p y)), ‖k‖ ≤ M := fun y k hk => by
    have := convexHull_min (s := Set.range (p y)) (t := Metric.closedBall 0 M) (by rintro _ ⟨a, rfl⟩; simpa using hM y a) (convex_closedBall 0 M) hk
    simpa using this
  have kg : ∀ y, ∀ k ∈ convexHull ℝ (Set.range (p y)), g y k = 1 := fun y k hk => by
    obtain ⟨l, -, l1, rfl⟩ := (hull_iff k).1 hk
    rw [map_sum, ← l1]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, gp, smul_eq_mul, mul_one]
  have sw := Real.sqrt_pos.2 w0
  refine ⟨√w / (2 * M * (1 + |B|)), by positivity, fun s s0 s1 y => ?_⟩
  rintro _ ⟨k, hk, rfl⟩ l l0
  dsimp only
  set x := c y + (1 + s) • (k - c y) with hx
  have gx : g y x = 1 := by rw [hx, map_add, map_smul, map_sub, kg y k hk, kg y _ (cK y)]; simp
  have nx : 1 ≤ (1 + |B|) * ‖x‖ := by
    calc (1 : ℝ) = ‖g y x‖ := by rw [gx, norm_one]
      _ ≤ ‖g y‖ * ‖x‖ := (g y).le_opNorm x
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB y) (norm_nonneg x)
  have x0 : x ≠ 0 := fun k => by rw [k, norm_zero, mul_zero] at nx; linarith
  have d : Metric.infDist x (C y) ≤ s * (2 * M) := by
    refine (Metric.infDist_le_dist_of_mem (KC y hk)).trans ?_
    have : x - k = s • (k - c y) := by rw [hx]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg s0]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) s0
    linarith [kM y k hk, kM y _ (cK y)]
  have d2 : Metric.infDist x (C y) ≤ √w * ‖x‖ := by
    refine d.trans ?_
    rw [le_div_iff₀ (by positivity)] at s1
    have : s * (2 * M) * 1 ≤ s * (2 * M) * ((1 + |B|) * ‖x‖) := mul_le_mul_of_nonneg_left nx (by positivity)
    have t : s * (2 * M) * ((1 + |B|) * ‖x‖) = s * (2 * M * (1 + |B|)) * ‖x‖ := by ring
    have := mul_le_mul_of_nonneg_right s1 (norm_nonneg x)
    linarith
  have := near y x x0 (by
    have := pow_le_pow_left₀ Metric.infDist_nonneg d2 2
    rwa [mul_pow, Real.sq_sqrt w0.le] at this)
  rw [hom y l x l0, this, map_smul]

variable {F : Type} [AddCommGroup F] [Module ℝ F] {d : S → V → F} {N : S → F →ₗ[ℝ] E} {h : S → Finset V → F →ₗ[ℝ] ℝ}

/-- Affinely independent points of the coordinate space, put on a hyperplane `g = 1` that does not contain `0`, are linearly independent. -/
theorem lin_of_aff {I : Type} [Fintype I] {v : I → F} (a : AffineIndependent ℝ v) {n : F →ₗ[ℝ] E} (ni : Function.Injective n) {o : E} {g : E →L[ℝ] ℝ} (hg : ∀ i, g (o + n (v i)) = 1) : LinearIndependent ℝ fun i => o + n (v i) :=
  Fintype.linearIndependent_iff.2 fun w hw i => by
    have s : ∑ i, w i = 0 := by
      have := congrArg g hw
      rw [map_sum, map_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hg, smul_eq_mul, mul_one]
    have e : n (∑ i, w i • v i) = 0 := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, s, zero_smul, zero_add] at hw
      rw [map_sum, ← hw]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    exact affineIndependent_iff.1 a univ w s (ni (e.trans (map_zero n).symm)) i (mem_univ i)

/-- **Section 10, "Collars", the last sentence.** `K_y` is the polytope with the vertices `d y a` in the coordinates of its hyperplane, with the inner point `0`; the map `x ↦ c y + N y x` puts it on the hyperplane `g y = 1` of the space `E` of the fans. -/
theorem collar_use [LinearOrder (Two V)] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ y, Body3 (d y) 0 T (h y)) (ni : ∀ y, Function.Injective (N y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c)
    (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1) {ϱ : S → ℝ} (cϱ : Continuous ϱ) (ϱ0 : ∀ y, 0 < ϱ y)
    {C : S → Set E} (KC : ∀ y, convexHull ℝ (Set.range fun a => c y + N y (d y a)) ⊆ C y) {Υ : S → E → E} {L : S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ y x, x ≠ 0 → Metric.infDist x (C y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L y x) :
    ∃ s : ℝ, 0 < s ∧ (∀ y, s < ϱ y) ∧
      -- Υ_y is linear on the cones over K and over its thin collar
      (∀ y, ∀ x ∈ (fun k => c y + (1 + s) • (k - c y)) '' convexHull ℝ (Set.range fun a => c y + N y (d y a)), ∀ l : ℝ, 0 ≤ l → Υ y (l • x) = L y (l • x)) ∧
      -- the other new cones are small and satisfy the condition of Step 10.f with one ϑ
      ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
        (∀ n : Lists (Two V) r, n.car ∈ Stair (faces T) → 1 / a ≤ ‖place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y)) n‖ ∧ ‖place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y)) n‖ ≤ a) ∧
        ∀ σ ∈ Edge (Stair (faces T)) r, σ.card = k + 1 → Small k a ϑ μ0 (place (level (fun a => c y + N y (d y a)) (c y) s (ϱ y))) (σ : Set (Lists (Two V) r)) := by
  have cK : ∀ y, c y ∈ convexHull ℝ (Set.range fun a => c y + N y (d y a)) := fun y => by
    obtain ⟨l, l0, l1, e⟩ := (hull_iff _).1 (((K y).hull 0).2 fun B _ => by simp)
    refine (hull_iff _).2 ⟨l, l0, l1, ?_⟩
    have : N y (∑ a, l a • d y a) = 0 := by rw [← e, map_zero]
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, l1, one_smul]
    rw [map_sum] at this; simp only [map_smul] at this; rw [this, add_zero]
  obtain ⟨m, m0, hm⟩ := (isCompact_univ (X := S)).exists_forall_le' cϱ.continuousOn (a := 0) fun y _ => ϱ0 y
  obtain ⟨s1, s10, lin⟩ := thin_collar_linear (p := fun y a => c y + N y (d y a)) cp cg gp cK KC hom w0 near
  have gc : ∀ y, g y (c y) = 1 := fun y => by
    obtain ⟨l, -, l1, e⟩ := (hull_iff _).1 (cK y)
    rw [e, map_sum, ← l1]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, gp, smul_eq_mul, mul_one]
  have s0 : 0 < min (m / 2) s1 := lt_min (by linarith) s10
  have sϱ : ∀ y, min (m / 2) s1 < ϱ y := fun y => (min_le_left _ _).trans_lt ((by linarith : m / 2 < m).trans_le (hm y (Set.mem_univ y)))
  refine ⟨min (m / 2) s1, s0, sϱ, lin _ s0.le (min_le_right _ _), ?_⟩
  have D := fun y => frusta_division (K y) (by linarith : 0 < 1 + min (m / 2) s1) (sϱ y)
  -- the positions in E are the images of the positions in the coordinates
  have im : ∀ y (i : Two V), level (fun a => c y + N y (d y a)) (c y) (min (m / 2) s1) (ϱ y) i = c y + N y (level (d y) 0 (min (m / 2) s1) (ϱ y) i) := fun y i => by
    rcases i with a | a
    · show c y + _ • (c y + N y (d y a) - c y) = c y + N y (0 + _ • (d y a - 0)); rw [add_sub_cancel_left, sub_zero, zero_add, map_smul]
    · show c y + _ • (c y + N y (d y a) - c y) = c y + N y (0 + _ • (d y a - 0)); rw [add_sub_cancel_left, sub_zero, zero_add, map_smul]
  have g1 : ∀ y (i : Two V), g y (level (fun a => c y + N y (d y a)) (c y) (min (m / 2) s1) (ϱ y) i) = 1 := fun y i => by
    rcases i with a | a
    · show g y (c y + _ • (c y + N y (d y a) - c y)) = 1; rw [map_add, map_smul, map_sub, gp, gc]; simp
    · show g y (c y + _ • (c y + N y (d y a) - c y)) = 1; rw [map_add, map_smul, map_sub, gp, gc]; simp
  by_cases hS : Nonempty S
  · obtain ⟨y0⟩ := hS
    refine small_cones (P := fun y => level (fun a => c y + N y (d y a)) (c y) (min (m / 2) s1) (ϱ y)) hk ?_ (D y0).down fun y τ hτ => ?_
    · rintro (a | a)
      · exact cc.add (((cp a).sub cc).const_smul _)
      · exact cc.add ((continuous_const.add cϱ).smul ((cp a).sub cc))
    · have := lin_of_aff ((D y).complex.1 τ hτ) (ni y) (o := c y) (g := g y) fun i => by rw [← im]; exact g1 y i
      simp only [← im] at this; exact this
  · exact ⟨1, 1, le_rfl, one_pos, fun μ0 _ => ⟨0, fun r _ _ y => absurd ⟨y⟩ hS⟩⟩

/-- the coordinates of the hyperplane `x₀ = 1` of the 4-space -/
noncomputable def exN : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi (Fin.cases 0 fun i => LinearMap.proj i)

/-- The hypotheses of `collar_use` can be met: the tetrahedron on the hyperplane `x₀ = 1` of the 4-space, with `Υ` the identity, `ϱ = 1` and `S` one point. -/
theorem collar_use_tetrahedron [LinearOrder (Two (Fin 4))] : ∃ s a ϑ : ℝ, 0 < s ∧ s < 1 ∧ 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r →
    ∀ σ ∈ Edge (Stair (faces (Set.range fun j : Fin 4 => univ.erase j))) r, σ.card = 3 + 1 →
      Small 3 a ϑ μ0 (place (level (fun a => EuclideanSpace.single 0 1 + exN (tetV a)) (EuclideanSpace.single 0 1) s 1)) (σ : Set (Lists (Two (Fin 4)) r)) := by
  have v0 : ∀ x, exN x 0 = 0 := fun x => rfl
  have vs : ∀ x (i : Fin 3), exN x i.succ = x i := fun x i => rfl
  obtain ⟨s, s0, s1, -, a, ϑ, a1, t0, H⟩ := collar_use (S := Unit) (E := EuclideanSpace ℝ (Fin 4)) (k := 3) (T := Set.range fun j : Fin 4 => univ.erase j) (d := fun _ => tetV) (h := fun _ => tetH) (N := fun _ => exN) (c := fun _ => EuclideanSpace.single 0 1)
    (g := fun _ => EuclideanSpace.proj 0) (ϱ := fun _ => 1) (C := fun _ => Set.univ) (Υ := fun _ x => x) (L := fun _ => ContinuousLinearMap.id ℝ _) (w := 1)
    (by simp) (fun _ => tetrahedron_body) (fun _ x x' e => funext fun i => by rw [← vs x, ← vs x', e]) (fun a => continuous_const) continuous_const continuous_const
    (fun _ a => by show (EuclideanSpace.single 0 1 + exN (tetV a) : EuclideanSpace ℝ (Fin 4)) 0 = 1; rw [PiLp.add_apply, v0]; simp) continuous_const (fun _ => one_pos) (fun _ => Set.subset_univ _) (fun _ t x _ => rfl) one_pos (fun _ x _ _ => rfl)
  exact ⟨s, a, ϑ, s0, s1 (), a1, t0, fun μ0 m0 => (H μ0 m0).imp fun r0 h r hr r1 => (h r hr r1 ()).2⟩

end use

end MarkedFacets.Remarks.Collar
