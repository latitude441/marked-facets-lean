/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowThinC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `zr`: Both zeros of the steep cap in the rim place 1 (`none` = the smaller one), and the larger zeros in the other places.

=== STATEMENTS
* side_nx : a side is positive at (x,X), if the columns have gaps ≤ g, the first and the last one are -h and h, and x² + g²/4 < X < h²
* grid_next : The next number i/n_* after a number v < H_0
* row_in : The sides of B_1 are positive at the points (z,Z) with z² + 1/(4 n_*²) < Z < H_0²
* col_in : The sides of A_K are positive at the points (x,X) with x² + 1/(4 n_*²) < X < H_0²
* Dk_ne : The brackets at different rim places are different
* zr_start : THE RIM NUMBERS OF ONE PIN at the start values are positive and pairwise different
* xi_ex : THE RATIONAL RIM NUMBERS: near the start values there are rational numbers ξ_{i,k} for which the parameters (c_i,Δ_i) are within 1/4 of the start values and the rim numbers are positive and pairwise different
-/

/-! # Marked facet steps: window near a

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section side

variable {κ : Type}

/-- a side is positive at (x,X), if the columns have gaps ≤ g, the first and the last one are -h and h, and x² + g²/4 < X < h² -/
theorem side_nx {ca cb x X g : ℝ} (h1 : 0 ≤ cb - ca) (h2 : cb - ca ≤ g) (h : x ^ 2 + g ^ 2 / 4 < X) : 0 < ca * cb * 1 - (ca + cb) * x + X := by
  have a : (cb - ca) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ h1 h2 2
  nlinarith [sq_nonneg (2 * x - ca - cb)]

end side

section grid

variable {r : ℕ} {B J : Type} [Finite J] {D : LD r B J}

theorem grid_max (h : D.Fix) : ∃ t : Gr D, D.row t = D.H0 := by
  refine ⟨⟨((D.n * D.H0 : ℕ) : ℤ), ⟨by omega, le_rfl⟩⟩, ?_⟩
  have := h.n0
  show (((D.n * D.H0 : ℕ) : ℤ) : ℝ) / D.n = D.H0
  push_cast; field_simp

theorem grid_min (h : D.Fix) : ∃ t : Gr D, D.row t = -D.H0 := by
  refine ⟨⟨-((D.n * D.H0 : ℕ) : ℤ), ⟨le_rfl, by omega⟩⟩, ?_⟩
  have := h.n0
  show ((-((D.n * D.H0 : ℕ) : ℤ) : ℤ) : ℝ) / D.n = -D.H0
  push_cast; field_simp

theorem grid_bd (h : D.Fix) (t : Gr D) : -(D.H0 : ℝ) ≤ D.row t ∧ D.row t ≤ D.H0 := by
  have := h.n0
  have a : -((D.n * D.H0 : ℕ) : ℝ) ≤ ((t : ℤ) : ℝ) := by exact_mod_cast t.2.1
  have b : ((t : ℤ) : ℝ) ≤ ((D.n * D.H0 : ℕ) : ℝ) := by exact_mod_cast t.2.2
  push_cast at a b
  show _ ≤ ((t : ℤ) : ℝ) / D.n ∧ ((t : ℤ) : ℝ) / D.n ≤ _
  rw [le_div_iff₀ this, div_le_iff₀ this]; constructor <;> linarith

/-- the next number i/n_* after a number v < H_0 -/
theorem grid_next (h : D.Fix) {v : ℝ} (h1 : -(D.H0 : ℝ) ≤ v) (h2 : v < D.H0) : ∃ t : Gr D, v < D.row t ∧ D.row t ≤ v + 1 / D.n := by
  have n0 := h.n0
  have a1 := Int.lt_floor_add_one (v * D.n)
  have a2 := Int.floor_le (v * D.n)
  have b1 : -((D.n * D.H0 : ℕ) : ℤ) ≤ ⌊v * D.n⌋ + 1 := by
    have : ((-((D.n * D.H0 : ℕ) : ℤ) : ℤ) : ℝ) < ((⌊v * D.n⌋ + 1 : ℤ) : ℝ) := by push_cast; nlinarith
    exact (by exact_mod_cast this : -((D.n * D.H0 : ℕ) : ℤ) < ⌊v * D.n⌋ + 1).le
  have b2 : ⌊v * D.n⌋ + 1 ≤ ((D.n * D.H0 : ℕ) : ℤ) := by
    have : ((⌊v * D.n⌋ : ℤ) : ℝ) < (((D.n * D.H0 : ℕ) : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨⟨⌊v * D.n⌋ + 1, b1, b2⟩, ?_, ?_⟩
  · show v < ((⌊v * D.n⌋ + 1 : ℤ) : ℝ) / D.n
    rw [lt_div_iff₀ n0]; push_cast; exact a1
  · show ((⌊v * D.n⌋ + 1 : ℤ) : ℝ) / D.n ≤ _
    rw [div_le_iff₀ n0, add_mul, one_div, inv_mul_cancel₀ n0.ne']; push_cast; linarith

/-- the sides of B_1 are positive at the points (z,Z) with z² + 1/(4 n_*²) < Z < H_0² -/
theorem row_in (h : D.Fix) {x X : ℝ} (h1 : x ^ 2 + (1 / (D.n : ℝ)) ^ 2 / 4 < X) (h2 : X < (D.H0 : ℝ) ^ 2) (a : Gr D) : 0 < sv3 (sdc D.row a) 1 x X := by
  obtain ⟨hi, ehi⟩ := grid_max h
  obtain ⟨lo, elo⟩ := grid_min h
  by_cases q : D.row a < D.H0
  · obtain ⟨m, hm⟩ := nx_ex D.row (a := a) (b := hi) (by rw [ehi]; exact q)
    rw [sv_nx hm]
    obtain ⟨t, t1, t2⟩ := grid_next h (grid_bd h a).1 q
    exact side_nx (sub_nonneg.2 hm.1.le) (by linarith [hm.2 t t1]) h1
  · have e : D.row a = D.H0 := le_antisymm (grid_bd h a).2 (not_lt.1 q)
    rw [sv_last (m := lo) (fun b => by rw [e]; exact (grid_bd h b).2) (fun b => by rw [elo]; exact (grid_bd h b).1), e, elo]
    nlinarith

/-- the sides of A_K are positive at the points (x,X) with x² + 1/(4 n_*²) < X < H_0² -/
theorem col_in (h : D.Fix) {Z : J → ℝ} (g : D.Rim Z) {x X : ℝ} (h1 : x ^ 2 + (1 / (D.n : ℝ)) ^ 2 / 4 < X) (h2 : X < (D.H0 : ℝ) ^ 2) (a : Cn D) : 0 < sv3 (sdc (D.col Z) a) 1 x X := by
  obtain ⟨hi, ehi⟩ := grid_max h
  obtain ⟨lo, elo⟩ := grid_min h
  have gr : ∀ t : Gr D, D.col Z (.inl t) = D.row t := fun _ => rfl
  have bd : ∀ b, -(D.H0 : ℝ) ≤ D.col Z b ∧ D.col Z b ≤ D.H0 := by
    rintro (t | ⟨j, i, k⟩)
    · exact grid_bd h t
    · have := h.ins j; have b := g.btw j i k; have c := abs_le.1 (le_refl |D.x0 j|)
      show _ ≤ D.x0 j + D.rn j i (Z j) k / D.K ∧ D.x0 j + D.rn j i (Z j) k / D.K ≤ _
      constructor <;> linarith [c.1, c.2, b.1, b.2]
  by_cases q : D.col Z a < D.H0
  · obtain ⟨m, hm⟩ := nx_ex (D.col Z) (a := a) (b := .inl hi) (by rw [gr, ehi]; exact q)
    rw [sv_nx hm]
    obtain ⟨t, t1, t2⟩ := grid_next h (bd a).1 q
    exact side_nx (sub_nonneg.2 hm.1.le) (by have := hm.2 (.inl t) t1; rw [gr] at this; linarith) h1
  · have e : D.col Z a = D.H0 := le_antisymm (bd a).2 (not_lt.1 q)
    rw [sv_last (m := .inl lo) (fun b => by rw [e]; exact (bd b).2) (fun b => by rw [gr, elo]; exact (bd b).1), e, gr, elo]
    nlinarith

end grid

section rim

variable {r : ℕ}

/-- both zeros of the steep cap in the rim place 1 (`none` = the smaller one), and the larger zeros in the other places -/
noncomputable def zr (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) : Option (RP r) → ℝ
  | some k => rt R z0 Z0 s0 p k
  | none => rm R z0 Z0 s0 p

theorem zr_cont (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (k) : Continuous fun p : SP r => zr R z0 Z0 s0 p k := by
  rcases k with _ | k
  · exact rm_cont R z0 Z0 s0
  · exact rt_cont R z0 Z0 s0 k

theorem b_lev (z0 ρ : ℝ) (i : Fin (r + 2)) (k : RP r) : ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * lev k j = 0 ∨ ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * lev k j = 1 / 2 := by
  rcases k with k | l
  · left; simp [lev]
  · rw [sum_lev]
    show (if (i : ℕ) = l + 2 then (1 : ℝ) / 2 else 0) = 0 ∨ (if (i : ℕ) = l + 2 then (1 : ℝ) / 2 else 0) = 1 / 2
    split_ifs
    · right; rfl
    · left; rfl

/-- the brackets at different rim places are different -/
theorem Dk_ne {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) (hR : Function.Injective R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) (i : Fin (r + 2)) {k l : RP r}
    (e : Dk R z0 Z0 s0 (p0 ρ z0 i) k = Dk R z0 Z0 s0 (p0 ρ z0 i) l) : k = l := by
  obtain ⟨b1, b0⟩ := h.big
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨C, hC⟩ : ∃ C, C = (i : ℝ) + 1 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
  have C2 : C ≤ r + 2 := by rw [hC]; have : ((i : ℕ) : ℝ) ≤ r + 1 := by exact_mod_cast (by have := i.2; omega : (i : ℕ) ≤ r + 1)
                            linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : ρ * ((r : ℝ) + 3) ^ 2 * d = 1 / 8 := by rw [hd]; field_simp
  have d2 : d ≤ 1 / 64800 := by
    rw [hd]; apply one_div_le_one_div_of_le (by norm_num)
    have : (9 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
    nlinarith
  have k1 := h.pos k; have k2 := h.lt k; have l1 := h.pos l; have l2 := h.lt l
  rw [← hd] at k2 l2
  have z1 := abs_le.1 (hd ▸ hp.hz)
  have sp : ∀ m : RP r, ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (lev m j - s0 j) = ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * lev m j - ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * s0 j := fun m => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have main : (R k - R l) * (R k + R l - 2 * z0 - ρ * (C ^ 2 - 1)) = ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * lev l j - ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * lev k j := by
    unfold Dk Dl at e
    rw [sp, sp] at e
    have a1 : (p0 (r := r) ρ z0 i).2.1 = -(2 * z0 + ρ * (C ^ 2 - 1)) := by rw [hC]; rfl
    have a2 : (p0 (r := r) ρ z0 i).2.2.1 = 1 := rfl
    rw [a1, a2] at e
    linear_combination e
  have c3 : C ^ 2 + 1 ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
  -- the factor: between -ρ(C²+1) - 1 and a negative number
  obtain ⟨f, hf⟩ : ∃ f, f = R k + R l - 2 * z0 - ρ * (C ^ 2 - 1) := ⟨_, rfl⟩
  have f1 : f < 0 := by rw [hf]; nlinarith
  have f2 : -(ρ * ((r : ℝ) + 3) ^ 2 + 1) ≤ f := by rw [hf]; nlinarith
  rw [← hf] at main
  have g : |(R k - R l) * f| < 1 / 2 := by
    rw [abs_mul, abs_of_neg f1]
    have a : |R k - R l| ≤ d := by rw [abs_le]; constructor <;> linarith
    calc |R k - R l| * -f ≤ d * (ρ * ((r : ℝ) + 3) ^ 2 + 1) := mul_le_mul a (by linarith) (by linarith) d0.le
      _ < 1 / 2 := by linarith
  have g' := abs_lt.1 g
  have z : (R k - R l) * f = 0 := by
    rw [main] at g' ⊢
    rcases b_lev z0 ρ i k with a | a <;> rcases b_lev z0 ρ i l with b | b <;> rw [a, b] at g' ⊢ <;> first | (norm_num; done) | (exfalso; norm_num at g'; done)
  exact hR (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right f1.ne))

/-- THE RIM NUMBERS OF ONE PIN at the start values are positive and pairwise different -/
theorem zr_start {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) (hR : Function.Injective R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    (∀ i k, 0 < zr R z0 Z0 s0 (p0 ρ z0 i) k) ∧ ∀ i k i' k', zr R z0 Z0 s0 (p0 ρ z0 i) k = zr R z0 Z0 s0 (p0 ρ z0 i') k' → i = i' ∧ k = k' := by
  obtain ⟨b1, b0⟩ := h.big
  have q : ∀ i k, 0 < √((p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k) ∧ √((p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k) < 2 := fun i k => by
    have := bracket h hp i k
    exact ⟨Real.sqrt_pos.2 (by linarith), by rw [Real.sqrt_lt' two_pos]; linarith⟩
  have c : ∀ i : Fin (r + 2), (p0 (r := r) ρ z0 i).1 = ρ * ((i : ℝ) + 1) := fun i => rfl
  have nr : ∀ i k, |zr R z0 Z0 s0 (p0 ρ z0 i) k - ρ * ((i : ℝ) + 1)| < 2 := fun i k => by
    rcases k with _ | k
    · have := q i (.inl 0)
      show |rm R z0 Z0 s0 _ - _| < 2
      unfold rm; rw [c, abs_lt] at *; constructor <;> linarith
    · have := q i k
      show |rt R z0 Z0 s0 _ k - _| < 2
      unfold rt; rw [c, abs_lt] at *; constructor <;> linarith
  refine ⟨fun i k => ?_, fun i k i' k' e => ?_⟩
  · have := (abs_lt.1 (nr i k)).1
    have i0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have ii : i = i' := by
      by_contra ne
      have a := abs_lt.1 (nr i k); have b := abs_lt.1 (nr i' k')
      rw [e] at a
      rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h) : (i : ℕ) ≠ i') with w | w
      · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast w
        nlinarith
      · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast w
        nlinarith
    subst ii
    refine ⟨rfl, ?_⟩
    rcases k with _ | k <;> rcases k' with _ | k'
    · rfl
    · exfalso
      have e : rm R z0 Z0 s0 (p0 ρ z0 i) = rt R z0 Z0 s0 (p0 ρ z0 i) k' := e
      unfold rm rt at e; linarith [(q i (.inl 0)).1, (q i k').1]
    · exfalso
      have e : rt R z0 Z0 s0 (p0 ρ z0 i) k = rm R z0 Z0 s0 (p0 ρ z0 i) := e
      unfold rm rt at e; linarith [(q i (.inl 0)).1, (q i k).1]
    · have e : rt R z0 Z0 s0 (p0 ρ z0 i) k = rt R z0 Z0 s0 (p0 ρ z0 i) k' := e
      unfold rt at e
      have e := add_left_cancel e
      rw [Real.sqrt_inj (by linarith [(bracket h hp i k).1]) (by linarith [(bracket h hp i k').1])] at e
      exact congrArg some (Dk_ne h hR hp i (by linarith))

/-- THE RATIONAL RIM NUMBERS: near the start values there are rational numbers ξ_{i,k} for which the parameters (c_i,Δ_i) are within 1/4 of the start values and the rim numbers are positive and pairwise different -/
theorem xi_ex {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) (hR : Function.Injective R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∃ ξ : Fin (r + 2) → RP r → ℚ, (∀ i, ∑ k, mu R z0 Z0 s0 k * (ξ i k : ℝ) ≠ 0) ∧ (∀ i, ‖pX R z0 Z0 s0 (fun k => (ξ i k : ℝ)) - p0 ρ z0 i‖ < 1 / 4) ∧
      (∀ i k, 0 < zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k) ∧ (∀ i k i' k', zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i' k : ℝ)) k' → i = i' ∧ k = k') ∧
      ∀ i, (∀ k, rt R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = ξ i k) ∧ rm R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) = 2 * (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0) := by
  have g01 := h.d01.ne'
  have g12 := h.d12.ne'
  have g02 := (h.d12.trans h.d01).ne'
  obtain ⟨m0, m2⟩ := mu_pos h hp
  obtain ⟨p1, p2⟩ := zr_start h hR hp
  have cP : ∀ i, Continuous fun P : Fin (r + 2) → SP r => P i := fun i => continuous_apply i
  have E : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), (∀ i, ‖P i - p0 ρ z0 i‖ < 1 / 4) ∧ (∀ i k, 0 < zr R z0 Z0 s0 (P i) k) ∧ ∀ i k i' k', zr R z0 Z0 s0 (P i) k = zr R z0 Z0 s0 (P i') k' → i = i' ∧ k = k' := by
    refine (eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => eventually_all.2 fun k => ?_).and (eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun i' => eventually_all.2 fun k' => ?_))
    · have : Continuous fun P : Fin (r + 2) → SP r => ‖P i - p0 ρ z0 i‖ := ((cP i).sub continuous_const).norm
      exact this.continuousAt.eventually (gt_mem_nhds (by simp))
    · exact ((zr_cont R z0 Z0 s0 k).comp (cP i)).continuousAt.eventually (lt_mem_nhds (p1 i k))
    · by_cases q : i = i' ∧ k = k'
      · exact Eventually.of_forall fun _ _ => q
      · have : Continuous fun P : Fin (r + 2) → SP r => zr R z0 Z0 s0 (P i) k - zr R z0 Z0 s0 (P i') k' := ((zr_cont R z0 Z0 s0 k).comp (cP i)).sub ((zr_cont R z0 Z0 s0 k').comp (cP i'))
        exact (this.continuousAt.eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 fun e => q (p2 i k i' k' e)))).mono fun _ hh e => absurd (sub_eq_zero.2 e) hh
  have E' := Filter.eventually_iff.1 E
  rw [nhds_pi, Filter.mem_pi'] at E'
  obtain ⟨S, t, ht, sub⟩ := E'
  have := fun i => steep_c (R := R) g01 g02 g12 m0 m2 (p := p0 ρ z0 i) (fun k => by linarith [(bracket h hp i k).1]) (ht i)
  choose ξ h1 h2 h3 using this
  obtain ⟨e1, e2, e3⟩ : (fun i => pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) ∈ {P : Fin (r + 2) → SP r | (∀ i, ‖P i - p0 ρ z0 i‖ < 1 / 4) ∧ (∀ i k, 0 < zr R z0 Z0 s0 (P i) k) ∧ ∀ i k i' k', zr R z0 Z0 s0 (P i) k = zr R z0 Z0 s0 (P i') k' → i = i' ∧ k = k'} := sub fun i _ => h2 i
  have r1 : ∀ i k, rt R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = ξ i k := fun i k => pX_rt g01 g02 g12 (h1 i) (h3 i k).le
  refine ⟨ξ, h1, e1, e2, e3, fun i => ⟨r1 i, ?_⟩⟩
  have := r1 i (.inl 0)
  unfold rt at this; unfold rm; linarith

end rim

end PaperM
