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
The caption of Figure 17 (the window for d = 5, r = 1): words that `cap_disc`, `drawn_discs`, `rim_columns`, `drawn_columns` (WindowDrawn.lean) do not state.
(1) "only slightly": the disc of a steep cap has a positive radius, and the level changes the radius by at most 1/(4ρ).
(2) The rim cells are the zeros of the cap in the rim rows. (3) The ends of the two drawn curves of zeros, left and right.
Each theorem carries the printed words, a hand proof and a fidelity statement. No cited theorem.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `cap_disc_slightly`, `drawn_discs_slightly` and `rim_cells_are_zeros` STRONGER, `drawn_curve_ends` SAME; `cap_zeros_in_row` is a step.
-/

open Module Filter Topology PaperM
open PT4.Dim (F5 FF)

namespace MarkedFacets.Remarks

/-- Step: the sum b_i·u of the start values has at most one term, with the coefficient 1/2.

HAND PROOF. (b_i)_j is 1/2 if i = j + 2 and 0 otherwise, so the sum is 0 or u_j/2.
FIDELITY. A step; no printed passage. -/
theorem level_sum_le {r : ℕ} (ρ z0 : ℝ) (i : Fin (r + 2)) (u : Fin r → ℝ) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ j, |u j| ≤ M) :
    |∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * u j| ≤ M / 2 := by
  have b : ∀ j, (p0 (r := r) ρ z0 i).2.2.2 j = if (i : ℕ) = j + 2 then 1 / 2 else 0 := fun j => rfl
  by_cases q : ∃ j : Fin r, (i : ℕ) = j + 2
  · obtain ⟨j, hj⟩ := q
    rw [Finset.sum_eq_single j]
    · rw [b, ite_eq_left hj, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hu j]
    · intro j' _ ne
      rw [b, ite_eq_right fun q => ne (Fin.ext (by omega)), zero_mul]
    · intro k; exact absurd (Finset.mem_univ _) k
  · rw [Finset.sum_eq_zero, abs_zero]
    · linarith
    · intro j _
      rw [b, ite_eq_right fun k => q ⟨j, k⟩, zero_mul]

/-- Step: two radii √(A² + T), √(A² + T') with A ≥ ρ and T - T' ≤ 1/2 differ by at most 1/(4ρ).

HAND PROOF. With q' = √(A² + T') > A ≥ ρ, (q' + 1/(4ρ))² > q'² + 2ρ/(4ρ) = A² + T' + 1/2 ≥ A² + T.
FIDELITY. A step (one of the two directions); no printed passage. -/
theorem radius_close {ρ A T T' : ℝ} (hρ : 0 < ρ) (hA : ρ ≤ A) (h0 : 0 < T') (d : T - T' ≤ 1 / 2) : √(A ^ 2 + T) ≤ √(A ^ 2 + T') + 1 / (4 * ρ) := by
  have a : A < √(A ^ 2 + T') := (Real.lt_sqrt (by linarith)).2 (by linarith)
  have e : √(A ^ 2 + T') ^ 2 = A ^ 2 + T' := Real.sq_sqrt (by positivity)
  have δ : 0 < 1 / (4 * ρ) := by positivity
  have k : ρ * (1 / (4 * ρ)) = 1 / 4 := by field_simp
  have k' : ρ * (1 / (4 * ρ)) ≤ √(A ^ 2 + T') * (1 / (4 * ρ)) := by gcongr; linarith
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith

/-- **The disc of a steep cap depends only slightly on the level.**

PRINTED (caption of Figure 17): "(c) The steep caps of one pin $\pi$, with $\xi=K(x-x_0)$. Each is $\le0$ in one disc, which depends only slightly on the level."

HAND PROOF. Put C = i+1 and A = ρ(C²+1)/2. Completing the squares (4C² + (C²-1)² = (C²+1)²) gives Y_i = (ξ - ρC)² + (z - z₀ - ρ(C²-1)/2)² - (A² + T) with T = Z₀ - z₀² - b_i·(s - s₀).
Here Z₀ is within 1/16 of 1, z₀² ≤ 1/64, b_i has at most one coefficient that is not 0, it is 1/2, and |s_j - s₀_j| ≤ 9/16 for 0 ≤ s_j ≤ 1. So 1/2 < T < 3/2, the squared radius is positive and the radius q = √(A² + T) is larger than A.
As A ≥ ρ, (A + 3/(4ρ))² > A² + 3/2, so q < A + 3/(4ρ). Two levels change T by at most 1/2, so q changes by at most (1/2)/(2ρ) = 1/(4ρ). For i = 0, 1 one has b_i = 0, and q does not depend on the level.

FIDELITY. "One disc": the closed disc with the centre (ρC, z₀ + ρ(C²-1)/2), which is the same for all levels, and the radius q(s) > 0. "Depends only slightly on the level": |q(s) - q(s')| ≤ 1/(4ρ) for all levels s, s' in [0,1]^r (the sets J are the corners 1_J), while q > ρ; the print gives no number.
For every r and every i, at the start values. Hypotheses: ρ ≥ 100(r+3)² is the condition on ρ in the text (a field of `RimRows`), and `PinNear` says that the pin is near (0, 1; 1/2). The caption has d = 5, so r = 1. -/
theorem cap_disc_slightly {r : ℕ} {ρ z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hρ : 100 * ((r : ℝ) + 3) ^ 2 ≤ ρ) (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin (r + 2)) :
    ∃ q : (Fin r → ℝ) → ℝ,
      (∀ s, (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → 0 < q s ∧
        (∀ ξ z : ℝ, ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
          (ξ - ρ * ((i : ℝ) + 1)) ^ 2 + (z - (z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1) / 2)) ^ 2 ≤ q s ^ 2) ∧
        ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2 < q s ∧ q s < ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2 + 3 / (4 * ρ)) ∧
      (∀ s s', (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) → |q s - q s'| ≤ 1 / (4 * ρ)) ∧
      ((i : ℕ) < 2 → ∀ s s', q s = q s') := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have n9 : (9 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
  have ρ9 : 900 ≤ ρ := by linarith
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2 := ⟨_, rfl⟩
  have i0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have Aρ : ρ ≤ A := by
    have : 0 ≤ ρ * (((i : ℝ) + 1) ^ 2 - 1) := mul_nonneg ρ0.le (by nlinarith)
    rw [hA]; linarith
  let S : (Fin r → ℝ) → ℝ := fun s => ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (s j - s0 j)
  let T : (Fin r → ℝ) → ℝ := fun s => Z0 - z0 ^ 2 - S s
  have hT : ∀ s, T s = Z0 - z0 ^ 2 - S s := fun s => rfl
  have zz : z0 ^ 2 ≤ 1 / 64 := by
    have : |z0| ≤ 1 / 8 := hp.hz.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    rw [← sq_abs]; nlinarith [abs_nonneg z0]
  have Z1 := abs_le.1 hp.hZ
  have S1 : ∀ s, (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → |S s| ≤ 9 / 16 / 2 := fun s hs =>
    level_sum_le ρ z0 i (fun j => s j - s0 j) (by norm_num) fun j => by
      have a := abs_le.1 (hp.hs j); have b := hs j
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have T1 : ∀ s, (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → 1 / 2 < T s ∧ T s < 3 / 2 := fun s hs => by
    have a := abs_le.1 (S1 s hs)
    rw [hT]; constructor <;> linarith [a.1, a.2, Z1.1, Z1.2, sq_nonneg z0]
  have T2 : ∀ s s', (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) → |T s - T s'| ≤ 1 / 2 := fun s s' hs hs' => by
    have e : T s - T s' = ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (s' j - s j) := by
      have : ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (s' j - s j) = S s' - S s := by
        simp only [S]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hT, hT]; ring
    rw [e]
    exact level_sum_le ρ z0 i (fun j => s' j - s j) zero_le_one fun j => by
      have a := hs j; have b := hs' j
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨fun s => √(A ^ 2 + T s), fun s hs => ?_, fun s s' hs hs' => ?_, fun i2 s s' => ?_⟩
  · obtain ⟨t1, t2⟩ := T1 s hs
    have l : A < √(A ^ 2 + T s) := (Real.lt_sqrt (by linarith)).2 (by linarith)
    refine ⟨by linarith, fun ξ z => ?_, by rw [← hA]; exact l, ?_⟩
    · have e : ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) =
          (ξ - ρ * ((i : ℝ) + 1)) ^ 2 + (z - (z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1) / 2)) ^ 2 - (A ^ 2 + T s) := by
        rw [ev_Yc, hA, hT]
        unfold Dl
        simp only [p0, S]
        field_simp
        ring
      rw [e, Real.sq_sqrt (by positivity), sub_nonpos]
    · rw [← hA]
      have δ : 0 < 3 / (4 * ρ) := by positivity
      have k : ρ * (3 / (4 * ρ)) = 3 / 4 := by field_simp
      have k' : ρ * (3 / (4 * ρ)) ≤ A * (3 / (4 * ρ)) := by gcongr
      exact (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  · have t := (T1 s hs).1
    have t' := (T1 s' hs').1
    have d := abs_le.1 (T2 s s' hs hs')
    have c1 := radius_close (T := T s) (T' := T s') ρ0 Aρ (by linarith) d.2
    have c2 := radius_close (T := T s') (T' := T s) ρ0 Aρ (by linarith) (by linarith [d.1])
    show |√(A ^ 2 + T s) - √(A ^ 2 + T s')| ≤ _
    rw [abs_le]; constructor <;> linarith
  · have z : ∀ s, S s = 0 := fun s => Finset.sum_eq_zero fun j _ => by
      show (if (i : ℕ) = j + 2 then (1 : ℝ) / 2 else 0) * _ = 0
      rw [ite_eq_right (by omega), zero_mul]
    show √(A ^ 2 + T s) = √(A ^ 2 + T s')
    rw [hT, hT, z, z]

/-- **The three discs as drawn, at every level.**

PRINTED (caption of Figure 17): "(c) The steep caps of one pin $\pi$, with $\xi=K(x-x_0)$. Each is $\le0$ in one disc, which depends only slightly on the level."
The drawn data: the centres (1,0), (2,3/2), (3,4), the radii 1, 5/2, 5, and the lowest points at height -1.

HAND PROOF. Divide `cap_disc_slightly` by ρ: the centre is (C, (C²-1)/2) and the radius is between (C²+1)/2 and (C²+1)/2 + 3/(4ρ²), and C = 1, 2, 3 gives the data. As ρ ≥ 1600, 3/(4ρ²) < 10⁻⁶.

FIDELITY. The drawing has the units ρ and the origin (x₀, z₀), and its data have six decimals. The cap is ≤ 0 exactly in the disc with the drawn centre and a radius q(s) > 0 that is within 10⁻⁶ of the drawn radius for all levels s in [0,1], so also for J = ∅ and J = {1}; two levels change it by less than 10⁻⁶.
r = 1; the hypotheses are those of `cap_disc_slightly`. -/
theorem drawn_discs_slightly {ρ z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hρ : 1600 ≤ ρ) (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) :
    ∃ q : ℝ → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < q s ∧
        (∀ ξ z : ℝ, ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ => s) (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
          (ξ / ρ - ![1, 2, 3] i) ^ 2 + ((z - z0) / ρ - ![0, 3 / 2, 4] i) ^ 2 ≤ q s ^ 2) ∧
        |q s - ![1, 5 / 2, 5] i| < 1 / 1000000 ∧ |((![0, 3 / 2, 4] i : ℝ) - q s) - (-1)| < 1 / 1000000) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, |q s - q s'| < 1 / 1000000 := by
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨q, h1, h2, -⟩ := cap_disc_slightly (r := 1) (by push_cast; linarith) hp hK x0 i
  have e1 : (![1, 2, 3] i : ℝ) = (i : ℝ) + 1 := by fin_cases i <;> norm_num
  have e2 : (![0, 3 / 2, 4] i : ℝ) = (((i : ℝ) + 1) ^ 2 - 1) / 2 := by fin_cases i <;> norm_num
  have e3 : (![1, 5 / 2, 5] i : ℝ) = (((i : ℝ) + 1) ^ 2 + 1) / 2 := by fin_cases i <;> norm_num
  rw [e1, e2, e3]
  generalize (i : ℝ) + 1 = C at *
  have small : 3 / (4 * ρ) / ρ < 1 / 1000000 := by
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have small' : 1 / (4 * ρ) / ρ < 1 / 1000000 := by
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨fun s => q (fun _ => s) / ρ, fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h1 (fun _ => s) fun _ => hs
    have c' : (C ^ 2 + 1) / 2 < q (fun _ => s) / ρ := by rw [lt_div_iff₀ ρ0]; linarith
    have d' : q (fun _ => s) / ρ < (C ^ 2 + 1) / 2 + 3 / (4 * ρ) / ρ := by
      rw [div_lt_iff₀ ρ0, add_mul, div_mul_cancel₀ _ ρ0.ne']; linarith
    refine ⟨div_pos a ρ0, fun ξ z => ?_, ?_, ?_⟩
    · rw [b]
      have k : (ξ / ρ - C) ^ 2 + ((z - z0) / ρ - (C ^ 2 - 1) / 2) ^ 2 = ((ξ - ρ * C) ^ 2 + (z - (z0 + ρ * (C ^ 2 - 1) / 2)) ^ 2) / ρ ^ 2 := by
        field_simp
        ring
      rw [k, div_pow, div_le_div_iff_of_pos_right (by positivity)]
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · show |q (fun _ => s) / ρ - q (fun _ => s') / ρ| < _
    rw [← sub_div, abs_div, abs_of_pos ρ0]
    exact (div_le_div_of_nonneg_right (h2 _ _ (fun _ => hs) fun _ => hs') ρ0.le).trans_lt small'

/-- **The zeros of a steep cap in a row.** In the row z and at the level s let D = c² - Δ(z, z², s) > 0. The columns at which the cap is 0 are ξ = c - √D and ξ = c + √D, and no others.

PRINTED (caption of Figure 17): "The zeros of $Y_2$ near the rim rows, against $\xi$."
HAND PROOF. On X = x² the cap is ξ² - 2cξ + Δ = (ξ - (c - √D))(ξ - (c + √D)).
FIDELITY. For every cap `Yc` with parameters p (c = p.1), every row and level; a step for the next two theorems. -/
theorem cap_zeros_in_row {r : ℕ} {K : ℝ} (hK : K ≠ 0) (x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (z : ℝ) (s : Fin r → ℝ) (hD : 0 < p.1 ^ 2 - Dl z0 Z0 s0 p z (z ^ 2) s) :
    {ξ : ℝ | ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 p) = 0} =
      {p.1 - √(p.1 ^ 2 - Dl z0 Z0 s0 p z (z ^ 2) s), p.1 + √(p.1 ^ 2 - Dl z0 Z0 s0 p z (z ^ 2) s)} := by
  ext ξ
  have e : ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 p) = ξ ^ 2 - 2 * p.1 * ξ + Dl z0 Z0 s0 p z (z ^ 2) s := by
    rw [ev_Yc]; field_simp; ring
  have q := Real.sq_sqrt hD.le
  rw [Set.mem_ofPred_eq, e, Set.mem_insert_iff, Set.mem_singleton_iff, ← sub_eq_zero (b := p.1 - _), ← sub_eq_zero (b := p.1 + _), ← mul_eq_zero]
  have : (ξ - (p.1 - √(p.1 ^ 2 - Dl z0 Z0 s0 p z (z ^ 2) s))) * (ξ - (p.1 + √(p.1 ^ 2 - Dl z0 Z0 s0 p z (z ^ 2) s))) = ξ ^ 2 - 2 * p.1 * ξ + Dl z0 Z0 s0 p z (z ^ 2) s := by
    linear_combination -q
  rw [this]

/-- **The rim cells are the zeros of the cap in the rim rows.**

PRINTED (caption of Figure 17): "(d) The zeros of $Y_2$ near the rim rows, against $\xi$. The rim cells are both zeros in $R_1$ and the larger ones in $R_2,R_3$ for $J=\emptyset$, and the larger one in $R_4$ for $J=\{1\}$."

HAND PROOF. At a rim place the bracket D = c² - Δ is between 1/2 and 2 (`bracket`), so by `cap_zeros_in_row` the cap has exactly the two zeros c - √D < c + √D there. The definition of the rim cells names these numbers: `rm` is the smaller zero at the first place and `rt` the larger zero at each place.

FIDELITY. `Z z s` is the set of all columns ξ (the point has x = x₀ + ξ/K, X = x²) at which the cap Y_i is 0 in the row z at the level s; s = 0 is J = ∅ and s = 1 is J = {1}. The rows R_1, R_2, R_3, R_4 are R (inl 0), R (inl 1), R (inl 2), R (inr 0).
In each of the four places there are exactly two zeros, written with the smaller one first. The last clause: the five rim cells `rcell` are the evaluations at both zeros in R_1, at the larger zeros in R_2, R_3 (J = ∅) and at the larger zero in R_4 (J = {1}).
For the three caps i = 0, 1, 2 (the panel draws i = 2), all pins near the start and all K ≠ 0; r = 1. The order of the five columns is `rim_columns` (WindowDrawn.lean). -/
theorem rim_cells_are_zeros {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) :
    let cell := fun z s ξ : ℝ => ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ : Fin 1 => s)
    let Z := fun z s : ℝ => {ξ : ℝ | cell z s ξ (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) = 0}
    ∃ y1 ξ1 y2 ξ2 y3 ξ3 y4 ξ4 : ℝ,
      (Z (R (.inl 0)) 0 = {y1, ξ1} ∧ y1 < ξ1) ∧ (Z (R (.inl 1)) 0 = {y2, ξ2} ∧ y2 < ξ2) ∧ (Z (R (.inl 2)) 0 = {y3, ξ3} ∧ y3 < ξ3) ∧ (Z (R (.inr 0)) 1 = {y4, ξ4} ∧ y4 < ξ4) ∧
      (y1 = rm R z0 Z0 s0 (p0 ρ z0 i) ∧ ξ1 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 0) ∧ ξ2 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 1) ∧ ξ3 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inl 2) ∧ ξ4 = rt R z0 Z0 s0 (p0 ρ z0 i) (.inr 0)) ∧
      Set.range (rcell R K x0 z0 Z0 s0 (p0 ρ z0 i)) = {cell (R (.inl 0)) 0 y1, cell (R (.inl 0)) 0 ξ1, cell (R (.inl 1)) 0 ξ2, cell (R (.inl 2)) 0 ξ3, cell (R (.inr 0)) 1 ξ4} := by
  intro cell Z
  have l1 : (PaperM.lev (.inr 0 : RP 1)) = fun _ => (1 : ℝ) := by
    funext j; rw [Subsingleton.elim j 0]; simp [PaperM.lev]
  have D : ∀ k : RP 1, 0 < (p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k := fun k => by linarith [(bracket h hp i k).1]
  let lo : RP 1 → ℝ := fun k => (p0 (r := 1) ρ z0 i).1 - √((p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k)
  have lt : ∀ k, lo k < rt R z0 Z0 s0 (p0 ρ z0 i) k := fun k => by
    have := Real.sqrt_pos.2 (D k)
    show _ - _ < _ + _; linarith
  have zs : ∀ k : RP 1, {ξ : ℝ | ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) (R k) (R k ^ 2) (PaperM.lev k) (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) = 0} = {lo k, rt R z0 Z0 s0 (p0 ρ z0 i) k} :=
    fun k => cap_zeros_in_row hK x0 z0 Z0 s0 (p0 ρ z0 i) (R k) (PaperM.lev k) (D k)
  have z4 := zs (.inr 0)
  rw [l1] at z4
  have c4 : rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) (some (.inr 0)) = cell (R (.inr 0)) 1 (rt R z0 Z0 s0 (p0 ρ z0 i) (.inr 0)) := by
    show ev _ _ _ _ (PaperM.lev (.inr 0 : RP 1)) = _
    rw [l1]
  refine ⟨lo (.inl 0), _, lo (.inl 1), _, lo (.inl 2), _, lo (.inr 0), _, ⟨zs (.inl 0), lt _⟩, ⟨zs (.inl 1), lt _⟩, ⟨zs (.inl 2), lt _⟩, ⟨z4, lt _⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  ext φ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | (a | a), rfl⟩
    · exact Or.inl rfl
    · fin_cases a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [Subsingleton.elim a 0]; exact Or.inr (Or.inr (Or.inr (Or.inr c4)))
  · rintro (e | e | e | e | e)
    · exact ⟨none, e.symm⟩
    · exact ⟨some (.inl 0), e.symm⟩
    · exact ⟨some (.inl 1), e.symm⟩
    · exact ⟨some (.inl 2), e.symm⟩
    · exact ⟨some (.inr 0), c4.trans e.symm⟩

/-- **The ends of the drawn curves of zeros, left and right.**

PRINTED (caption of Figure 17): "(d) The zeros of $Y_2$ near the rim rows, against $\xi$."
The drawn data, as (ξ - 3ρ, height): J = ∅: clEl (-1.118034, 0), crEl (1.118034, 0), clEh (-1.153256, 5), crEh (1.153256, 5); J = {1}: clFl (-0.866025, 0), crFl (0.866025, 0), clFh (-0.911043, 5), crFh (0.911043, 5).

HAND PROOF. Take ρ = 1600, the pin z₀ = 0, Z₀ = 1, s₀ = 1/2 and the row z = -ρ + ε. For Y₂ (C = 3) D = 16000 ε - ε² + 1 - (s - 1/2)/2. By `cap_zeros_in_row` the zeros are 3ρ ∓ √D. At ε = 0: D = 5/4 for s = 0 and 3/4 for s = 1.
At ε = 5·10⁻⁶: D = 1.33 - ε² and 0.83 - ε². Each printed decimal a satisfies (a - 10⁻⁶)² < D < (a + 10⁻⁶)².

FIDELITY. Each clause says that the set of all columns ξ at which Y₂ is 0 in that row at that level is {l, r}, with l - 3ρ within 10⁻⁶ of the drawn left end and r - 3ρ within 10⁻⁶ of the drawn right end. The height n of the drawing is ε = n·10⁻⁶, as for the rim rows of `drawn_columns`, where R_1, ..., R_4 have the heights 4, 3, 2, 1.
The caption names no ρ, ϑ or pin; the values are the choice of `drawn_columns`. The panel is not to scale in the height, as printed. For every K ≠ 0 and x₀. -/
theorem drawn_curve_ends {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) :
    let Z := fun z s : ℝ => {ξ : ℝ | ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) (fun _ : Fin 1 => s) (Yc K x0 0 1 (fun _ => 1 / 2) (p0 1600 0 2)) = 0}
    (∃ l r : ℝ, Z (-1600) 0 = {l, r} ∧ |(l - 3 * 1600) - (-1.118034)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 1.118034| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600 + 5 / 1000000) 0 = {l, r} ∧ |(l - 3 * 1600) - (-1.153256)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 1.153256| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600) 1 = {l, r} ∧ |(l - 3 * 1600) - (-0.866025)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 0.866025| < 1 / 1000000) ∧
    (∃ l r : ℝ, Z (-1600 + 5 / 1000000) 1 = {l, r} ∧ |(l - 3 * 1600) - (-0.911043)| < 1 / 1000000 ∧ |(r - 3 * 1600) - 0.911043| < 1 / 1000000) := by
  intro Z
  have c : (p0 (r := 1) 1600 0 2).1 = 3 * 1600 := by simp only [p0]; norm_num
  have E : ∀ ε s : ℝ, (p0 (r := 1) 1600 0 2).1 ^ 2 - Dl (r := 1) 0 1 (fun _ => 1 / 2) (p0 1600 0 2) (-1600 + ε) ((-1600 + ε) ^ 2) (fun _ => s) = 16000 * ε - ε ^ 2 + 1 - (s - 1 / 2) / 2 := fun ε s => by
    unfold Dl
    simp only [p0, Fin.sum_univ_one]
    norm_num
    ring
  have key : ∀ ε s a : ℝ, 1 / 1000000 < a → (a - 1 / 1000000) ^ 2 < 16000 * ε - ε ^ 2 + 1 - (s - 1 / 2) / 2 → 16000 * ε - ε ^ 2 + 1 - (s - 1 / 2) / 2 < (a + 1 / 1000000) ^ 2 →
      ∃ l r : ℝ, Z (-1600 + ε) s = {l, r} ∧ |(l - 3 * 1600) - (-a)| < 1 / 1000000 ∧ |(r - 3 * 1600) - a| < 1 / 1000000 := fun ε s a ha h1 h2 => by
    have z := cap_zeros_in_row hK x0 0 1 (fun _ => 1 / 2) (p0 (r := 1) 1600 0 2) (-1600 + ε) (fun _ => s) (by rw [E]; exact (sq_nonneg _).trans_lt h1)
    rw [E, c] at z
    have l := (Real.lt_sqrt (by linarith)).2 h1
    have u := (Real.sqrt_lt' (by linarith)).2 h2
    refine ⟨_, _, z, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 0 0 1.118034 (by norm_num) (by norm_num) (by norm_num); rwa [add_zero] at this
  · exact key _ 0 1.153256 (by norm_num) (by norm_num) (by norm_num)
  · have := key 0 1 0.866025 (by norm_num) (by norm_num) (by norm_num); rwa [add_zero] at this
  · exact key _ 1 0.911043 (by norm_num) (by norm_num) (by norm_num)

end MarkedFacets.Remarks
