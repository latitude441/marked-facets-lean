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
Definitions. `SP`: The parameters (c, dz, dZ, ds) of a steep cap; there are r+3. `RP`: The names of the rim places. `Yc`: THE STEEP CAP Y with the parameter p at the pin (x0, z0, Z0; s0). `Dl`: Δ(z,Z,s). `lev`: The level of a rim place: ∅ for the first three, {j} for the place 3+j. `Dk`: Δ at the rim place k = (R_k, R_k^2; 1_J). `rc`: The evaluation at the cell with the column x0 + ξ/K in the rim place k. `rt`: The larger zero ξ_k of Y in the rim place k. `rm`: The smaller zero ξ_- of Y in the rim place 1. `rcell`: The names of the d = r+4 rim cells: `none` is the second zero in the rim place 1. `p0`: The start values: c_i = ρ (i+1) and Δ_i = (Z - Z0) - (2 z0 + ρ ((i+1)^2 - 1)) (z - z0) + b_i . `RimRows`: The numbers ρ and ϑ_k of the paper: R_k = -ρ + ϑ_k. `PinNear`: a pin as in st:start: z0 is near 0, Z0 near 1, s0 near 1/2.

=== STATEMENTS
* bracket : The bracket of (eq:steep) at the rim places is between 1/2 and 2
* steep_a : (a) at the start values: at each zero of Y_i in a rim place all other Y_l are positive
* quad3 : Three zeros at different numbers
* steep_b : (b): an element of F_r that is 0 at the d rim cells of Y is a multiple of Y; the two zeros in the rim place 1 are different
* lin_indep : (d) at the start values: the linear parts of the Δ_i are independent
* steep_d : (d): v, v', Y_0, .., Y_(r+1) are independent if the linear parts of the Δ_i are
-/

/-! # Marked facet steps: window caps a

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section defs

variable {r : ℕ}

/-- the parameters (c, dz, dZ, ds) of a steep cap; there are r+3 -/
abbrev SP (r : ℕ) := ℝ × ℝ × ℝ × (Fin r → ℝ)

/-- the names of the rim places -/
abbrev RP (r : ℕ) := Fin 3 ⊕ Fin r

/-- THE STEEP CAP Y with the parameter p at the pin (x0, z0, Z0; s0) -/
noncomputable def Yc (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) : FF r :=
  (![K ^ 2 * x0 ^ 2 + 2 * p.1 * K * x0 - p.2.1 * z0 - p.2.2.1 * Z0 - ∑ j, p.2.2.2 j * s0 j, -(2 * K ^ 2 * x0) - 2 * p.1 * K, K ^ 2, p.2.1, p.2.2.1], p.2.2.2)

/-- Δ(z,Z,s) -/
noncomputable def Dl (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (z Z : ℝ) (s : Fin r → ℝ) : ℝ := p.2.1 * (z - z0) + p.2.2.1 * (Z - Z0) + ∑ j, p.2.2.2 j * (s j - s0 j)

theorem ev_Yc (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (x X z Z : ℝ) (s : Fin r → ℝ) :
    ev x X z Z s (Yc K x0 z0 Z0 s0 p) = K ^ 2 * (X - 2 * x0 * x + x0 ^ 2) - 2 * p.1 * (K * (x - x0)) + Dl z0 Z0 s0 p z Z s := by
  have : ∑ j, p.2.2.2 j * (s j - s0 j) = ∑ j, p.2.2.2 j * s j - ∑ j, p.2.2.2 j * s0 j := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [ev_app]; unfold Yc Dl; rw [this]
  simp
  ring

/-- the level of a rim place: ∅ for the first three, {j} for the place 3+j -/
def lev : RP r → Fin r → ℝ
  | .inl _ => fun _ => 0
  | .inr j => Pi.single j 1

/-- Δ at the rim place k = (R_k, R_k^2; 1_J) -/
noncomputable def Dk (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (k : RP r) : ℝ := Dl z0 Z0 s0 p (R k) (R k ^ 2) (lev k)

/-- the evaluation at the cell with the column x0 + ξ/K in the rim place k -/
noncomputable def rc (R : RP r → ℝ) (K x0 : ℝ) (k : RP r) (ξ : ℝ) : FF r →ₗ[ℝ] ℝ := ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) (R k) (R k ^ 2) (lev k)

theorem rc_Yc {K : ℝ} (hK : K ≠ 0) (R : RP r → ℝ) (x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (k : RP r) (ξ : ℝ) : rc R K x0 k ξ (Yc K x0 z0 Z0 s0 p) = ξ ^ 2 - 2 * p.1 * ξ + Dk R z0 Z0 s0 p k := by
  unfold rc Dk; rw [ev_Yc]; field_simp; ring

/-- the larger zero ξ_k of Y in the rim place k -/
noncomputable def rt (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) (k : RP r) : ℝ := p.1 + √(p.1 ^ 2 - Dk R z0 Z0 s0 p k)

/-- the smaller zero ξ_- of Y in the rim place 1 -/
noncomputable def rm (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) : ℝ := p.1 - √(p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 0))

/-- the names of the d = r+4 rim cells: `none` is the second zero in the rim place 1 -/
noncomputable def rcell (R : RP r → ℝ) (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) : Option (RP r) → FF r →ₗ[ℝ] ℝ
  | none => rc R K x0 (.inl 0) (rm R z0 Z0 s0 p)
  | some k => rc R K x0 k (rt R z0 Z0 s0 p k)

/-- the start values: c_i = ρ (i+1) and Δ_i = (Z - Z0) - (2 z0 + ρ ((i+1)^2 - 1)) (z - z0) + b_i . -/
noncomputable def p0 (ρ z0 : ℝ) (i : Fin (r + 2)) : SP r := (ρ * ((i : ℝ) + 1), -(2 * z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1)), 1, fun j => if (i : ℕ) = j + 2 then 1 / 2 else 0)

/-- the numbers ρ and ϑ_k of the paper: R_k = -ρ + ϑ_k -/
structure RimRows (ρ : ℝ) (R : RP r → ℝ) : Prop where
  hρ : 100 * ((r : ℝ) + 3) ^ 2 ≤ ρ
  pos : ∀ k, 0 < R k + ρ
  lt : ∀ k, R k + ρ < 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2)
  d01 : R (.inl 1) < R (.inl 0)
  d12 : R (.inl 2) < R (.inl 1)

/-- a pin as in st:start: z0 is near 0, Z0 near 1, s0 near 1/2 -/
structure PinNear (ρ z0 Z0 : ℝ) (s0 : Fin r → ℝ) : Prop where
  hz : |z0| ≤ 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2)
  hZ : |Z0 - 1| ≤ 1 / 16
  hs : ∀ j, |s0 j - 1 / 2| ≤ 1 / 16

theorem RimRows.big {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) : 900 ≤ ρ ∧ 0 < ρ := by
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have : 100 * (3 : ℝ) ^ 2 ≤ 100 * ((r : ℝ) + 3) ^ 2 := by gcongr; linarith
  have := h.hρ
  constructor <;> linarith

/-- the bracket of (eq:steep) at the rim places is between 1/2 and 2 -/
theorem bracket {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) (i : Fin (r + 2)) (k : RP r) :
    1 / 2 < (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k ∧ (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k < 2 := by
  obtain ⟨b1, b0⟩ := h.big
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨C, hC⟩ : ∃ C, C = (i : ℝ) + 1 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
  have C2 : C ≤ r + 2 := by rw [hC]; have : ((i : ℕ) : ℝ) ≤ r + 1 := by exact_mod_cast (by have := i.2; omega : (i : ℕ) ≤ r + 1)
                            linarith
  obtain ⟨e, he⟩ : ∃ e, e = 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : ρ * ((r : ℝ) + 3) ^ 2 * e = 1 / 8 := by rw [he]; field_simp
  have e2 : e ≤ 1 / 64800 := by
    rw [he]; apply one_div_le_one_div_of_le (by norm_num)
    have : (9 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨ϵ, hϵ⟩ : ∃ ϵ, ϵ = R k + ρ - z0 := ⟨_, rfl⟩
  have k1 := h.pos k
  have k2 := h.lt k
  rw [← he] at k2
  have z1 := abs_le.1 (he ▸ hp.hz)
  have ϵ1 : |ϵ| ≤ 2 * e := by rw [abs_le]; constructor <;> linarith [z1.1, z1.2]
  have s : ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (lev k j - s0 j) ≤ 9 / 32 ∧ -(9 / 32) ≤ ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (lev k j - s0 j) := by
    have : |∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (lev k j - s0 j)| ≤ 9 / 32 := by
      by_cases q : ∃ j : Fin r, (i : ℕ) = j + 2
      · obtain ⟨j, hj⟩ := q
        rw [Finset.sum_eq_single j]
        · have := abs_le.1 (hp.hs j)
          have l : lev k j = 0 ∨ lev k j = 1 := by
            rcases k with k | k
            · exact Or.inl rfl
            · by_cases q : j = k
              · right; subst q; simp [lev]
              · left; simp [lev, q]
          show |(if (i : ℕ) = j + 2 then (1 : ℝ) / 2 else 0) * _| ≤ _
          rw [if_pos hj, abs_le]
          rcases l with l | l <;> rw [l] <;> constructor <;> linarith [this.1, this.2]
        · intro j' _ ne
          show (if (i : ℕ) = j' + 2 then (1 : ℝ) / 2 else 0) * _ = 0
          rw [if_neg fun q => ne (Fin.ext (by omega)), zero_mul]
        · intro k; exact absurd (Finset.mem_univ _) k
      · rw [Finset.sum_eq_zero, abs_zero]; · norm_num
        intro j _
        show (if (i : ℕ) = j + 2 then (1 : ℝ) / 2 else 0) * _ = 0
        rw [if_neg fun k => q ⟨j, k⟩, zero_mul]
    exact ⟨(abs_le.1 this).2, (abs_le.1 this).1⟩
  have main : (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k = ρ * (C ^ 2 + 1) * ϵ - ϵ ^ 2 + Z0 - z0 ^ 2 - ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (lev k j - s0 j) := by
    unfold Dk Dl
    have : R k = ϵ - ρ + z0 := by rw [hϵ]; ring
    rw [this]
    simp only [p0]
    rw [hC]; ring
  have m1 : |ρ * (C ^ 2 + 1) * ϵ| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have c3 : C ^ 2 + 1 ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
    calc ρ * (C ^ 2 + 1) * |ϵ| ≤ ρ * ((r : ℝ) + 3) ^ 2 * (2 * e) := by gcongr
      _ = 1 / 4 := by linarith
  -- ε > -e, and the term with C is at least -1/8
  have m1' := abs_le.1 m1
  have m2 : ϵ ^ 2 ≤ 1 / 1000 := by rw [← sq_abs]; nlinarith [abs_nonneg ϵ]
  have m3 : z0 ^ 2 ≤ 1 / 1000 := by rw [← sq_abs]; nlinarith [abs_nonneg z0, he ▸ hp.hz]
  have m4 : -(1 / 8) ≤ ρ * (C ^ 2 + 1) * ϵ := by
    have c3 : C ^ 2 + 1 ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
    have : -e ≤ ϵ := by linarith [z1.2]
    by_cases q : 0 ≤ ϵ
    · have : 0 ≤ ρ * (C ^ 2 + 1) * ϵ := by positivity
      linarith
    · have a1 : ρ * (C ^ 2 + 1) * (-ϵ) ≤ ρ * ((r : ℝ) + 3) ^ 2 * e := by
        have : -ϵ ≤ e := by linarith
        have : 0 ≤ -ϵ := by linarith
        gcongr
      linarith
  have Z1 := abs_le.1 hp.hZ
  rw [main]
  constructor <;> nlinarith [sq_nonneg ϵ, sq_nonneg z0, s.1, s.2, Z1.1, Z1.2, m1'.2]

/-! ### (a) -/
/-- (a) at the start values: at each zero of Y_i in a rim place all other Y_l are positive -/
theorem steep_a {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) {i l : Fin (r + 2)} (hil : l ≠ i) (k : RP r) {ξ : ℝ}
    (hξ : ξ ^ 2 - 2 * (p0 (r := r) ρ z0 i).1 * ξ + Dk R z0 Z0 s0 (p0 ρ z0 i) k = 0) : 0 < ξ ^ 2 - 2 * (p0 (r := r) ρ z0 l).1 * ξ + Dk R z0 Z0 s0 (p0 ρ z0 l) k := by
  obtain ⟨b1, b0⟩ := h.big
  have B1 := bracket h hp i k
  have B2 := bracket h hp l k
  obtain ⟨u, hu⟩ : ∃ u, u = ξ - ρ * ((i : ℝ) + 1) := ⟨_, rfl⟩
  have u1 : u ^ 2 < 2 := by
    have : u ^ 2 = (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k := by
      have e : (p0 (r := r) ρ z0 i).1 = ρ * ((i : ℝ) + 1) := rfl
      rw [hu, e]; rw [e] at hξ; linear_combination hξ
    rw [this]; exact B1.2
  obtain ⟨n, hn⟩ : ∃ n, n = (l : ℝ) - i := ⟨_, rfl⟩
  have n1 : 1 ≤ n ^ 2 := by
    have : (1 : ℤ) ≤ ((l : ℕ) - (i : ℕ) : ℤ) ^ 2 := by
      have : ((l : ℕ) - (i : ℕ) : ℤ) ≠ 0 := by
        intro k; exact hil (Fin.ext (by omega))
      have : 0 < ((l : ℕ) - (i : ℕ) : ℤ) ^ 2 := by positivity
      omega
    rw [hn]; exact_mod_cast this
  have e : ξ ^ 2 - 2 * (p0 (r := r) ρ z0 l).1 * ξ + Dk R z0 Z0 s0 (p0 ρ z0 l) k = (u - ρ * n) ^ 2 - ((p0 (r := r) ρ z0 l).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 l) k) := by
    have : (p0 (r := r) ρ z0 l).1 = ρ * ((l : ℝ) + 1) := rfl
    rw [this, hu, hn]; ring
  rw [e]
  have : (ρ * n) ^ 2 ≥ 810000 := by rw [mul_pow]; nlinarith
  have q : 2 * u * (ρ * n) ≤ 4 * u ^ 2 + (ρ * n) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * u - ρ * n / 2)]
  nlinarith

/-! ### (b) -/
/-- three zeros at different numbers -/
theorem quad3 {a b c x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : a + b * x + c * x ^ 2 = 0) (h2 : a + b * y + c * y ^ 2 = 0) (h3 : a + b * z + c * z ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : b + c * (x + y) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 : (x - y) * (b + c * (x + y)) = 0)).resolve_left (sub_ne_zero.2 hxy)
  have e2 : b + c * (x + z) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h3 : (x - z) * (b + c * (x + z)) = 0)).resolve_left (sub_ne_zero.2 hxz)
  have e3 : c = 0 := (mul_eq_zero.1 (by linear_combination e1 - e2 : (y - z) * c = 0)).resolve_left (sub_ne_zero.2 hyz)
  have e4 : b = 0 := by rw [e3] at e1; linarith
  exact ⟨by rw [e3, e4] at h1; linarith, e4, e3⟩

theorem sum_lev (g : Fin r → ℝ) (j : Fin r) : ∑ l, g l * lev (.inr j : RP r) l = g j := by
  show ∑ l, g l * (Pi.single j (1 : ℝ) : Fin r → ℝ) l = g j
  rw [Finset.sum_eq_single j (fun l _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]

/-- (b): an element of F_r that is 0 at the d rim cells of Y is a multiple of Y; the two zeros in the rim place 1 are different -/
theorem steep_b {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2)) {K : ℝ} (hK : K ≠ 0) (x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r)
    (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) (e : FF r) (he : ∀ c, rcell R K x0 z0 Z0 s0 p c e = 0) : ∃ a : ℝ, e = a • Yc K x0 z0 Z0 s0 p := by
  have root : ∀ k, rc R K x0 k (rt R z0 Z0 s0 p k) (Yc K x0 z0 Z0 s0 p) = 0 := fun k => by
    rw [rc_Yc hK]; unfold rt; have := Real.sq_sqrt (hb k).le; linear_combination this
  have rootm : rc R K x0 (.inl 0) (rm R z0 Z0 s0 p) (Yc K x0 z0 Z0 s0 p) = 0 := by
    rw [rc_Yc hK]; unfold rm; have := Real.sq_sqrt (hb (.inl 0)).le; linear_combination this
  have K2 : K ^ 2 ≠ 0 := pow_ne_zero _ hK
  refine ⟨e.1 2 / K ^ 2, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = e - (e.1 2 / K ^ 2) • Yc K x0 z0 Z0 s0 p := ⟨_, rfl⟩
  rw [← sub_eq_zero, ← hw]
  have w2 : w.1 2 = 0 := by rw [hw]; show e.1 2 - e.1 2 / K ^ 2 * K ^ 2 = 0; rw [div_mul_cancel₀ _ K2, sub_self]
  have z1 : ∀ k, rc R K x0 k (rt R z0 Z0 s0 p k) w = 0 := fun k => by rw [hw, map_sub, map_smul, root, smul_zero, sub_zero]; exact he (some k)
  have z2 : rc R K x0 (.inl 0) (rm R z0 Z0 s0 p) w = 0 := by rw [hw, map_sub, map_smul, rootm, smul_zero, sub_zero]; exact he none
  have ex : ∀ k ξ, rc R K x0 k ξ w = w.1 0 + w.1 1 * (x0 + ξ / K) + w.1 3 * R k + w.1 4 * R k ^ 2 + ∑ j, w.2 j * lev k j := fun k ξ => by
    unfold rc; rw [ev_app, w2]; ring
  have w1 : w.1 1 = 0 := by
    have a := z1 (.inl 0); have b := z2
    rw [ex] at a b
    have c : w.1 1 * (2 * √(p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 0)) / K) = 0 := by unfold rt at a; unfold rm at b; linear_combination a - b
    refine (mul_eq_zero.1 c).resolve_right (div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hb _)).ne') hK)
  have lin : ∀ k, w.1 0 + w.1 3 * R k + w.1 4 * R k ^ 2 + ∑ j, w.2 j * lev k j = 0 := fun k => by have := z1 k; rw [ex, w1] at this; linear_combination this
  have l0 : ∀ m : Fin 3, w.1 0 + w.1 3 * R (.inl m) + w.1 4 * R (.inl m) ^ 2 = 0 := fun m => by
    have := lin (.inl m)
    rw [Finset.sum_eq_zero fun j _ => by show w.2 j * 0 = 0; rw [mul_zero], add_zero] at this
    exact this
  obtain ⟨a0, a3, a4⟩ := quad3 d01 d02 d12 (l0 0) (l0 1) (l0 2)
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · fin_cases k; exacts [a0, w1, w2, a3, a4]
  · have := lin (.inr j)
    rw [sum_lev, a0, a3, a4] at this
    show w.2 j = 0
    linarith

/-! ### (d) -/
/-- (d) at the start values: the linear parts of the Δ_i are independent -/
theorem lin_indep {ρ z0 : ℝ} (hρ : ρ ≠ 0) : LinearIndependent ℝ fun i : Fin (r + 2) => (p0 (r := r) ρ z0 i).2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg (fun q => q.2.1) hg
  have h3 := fun j => congrFun (congrArg (fun q => q.2.2) hg) j
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] at h1 h2 h3
  have g2 : ∀ j : Fin r, g j.succ.succ = 0 := fun j => by
    have := h3 j
    rw [Finset.sum_eq_single j.succ.succ] at this
    · have : g j.succ.succ * (if ((j.succ.succ : Fin (r + 2)) : ℕ) = j + 2 then (1 : ℝ) / 2 else 0) = 0 := this
      rw [if_pos (by simp)] at this; linarith
    · intro i _ ne
      show g i * (if (i : ℕ) = j + 2 then (1 : ℝ) / 2 else 0) = 0
      rw [if_neg fun q => ne (Fin.ext (by simpa using q)), mul_zero]
    · intro k; exact absurd (Finset.mem_univ _) k
  have s2 : g 0 + g 1 = 0 := by
    have : ∑ i, g i * 1 = 0 := h2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by rw [g2, zero_mul]] at this
    simpa using this
  have s1 : g 0 * (2 * z0) + g 1 * (2 * z0 + 3 * ρ) = 0 := by
    have : ∑ i : Fin (r + 2), g i * -(2 * z0 + ρ * (((i : ℝ) + 1) ^ 2 - 1)) = 0 := h1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by rw [g2, zero_mul]] at this
    simp at this
    linarith
  have g1 : g 1 = 0 := by
    have : g 1 * (3 * ρ) = 0 := by linear_combination s1 - 2 * z0 * s2
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by norm_num) hρ)
  have g0 : g 0 = 0 := by linarith
  intro i
  refine Fin.cases g0 (fun i => ?_) i
  exact Fin.cases g1 g2 i

/-- (d): v, v', Y_0, .., Y_(r+1) are independent if the linear parts of the Δ_i are -/
theorem steep_d {P : Fin (r + 2) → SP r} (h : LinearIndependent ℝ fun i => (P i).2) (K x0 z0 Z0 : ℝ) (s0 : Fin r → ℝ) {v v' : FF r} (hv : v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.2 = 0) (hv' : v'.1 3 = 0 ∧ v'.1 4 = 0 ∧ v'.2 = 0)
    (hi : LinearIndependent ℝ ![v, v']) : LinearIndependent ℝ (Sum.elim ![v, v'] fun i => Yc K x0 z0 Z0 s0 (P i)) := by
  rw [Fintype.linearIndependent_iff] at h hi ⊢
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have g2 : ∀ i, g (.inr i) = 0 := by
    refine h (fun i => g (.inr i)) (Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_)))
    · have := congrFun (congrArg Prod.fst hg) 3
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.1, hv'.1, mul_zero, zero_add, Prod.fst_sum, Finset.sum_apply] at this
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
      exact this
    · have := congrFun (congrArg Prod.fst hg) 4
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.2.1, hv'.2.1, mul_zero, zero_add, Prod.fst_sum, Finset.sum_apply] at this
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact this
    · have := congrFun (congrArg Prod.snd hg) j
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.2.2, hv'.2.2, Pi.zero_apply, mul_zero, zero_add, Prod.snd_sum, Finset.sum_apply] at this
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact this
  have g1 := hi (fun m => g (.inl m)) (by
    rw [Finset.sum_eq_zero fun i _ => by rw [g2 i, zero_smul], add_zero] at hg
    simpa [Fin.sum_univ_two] using hg)
  rintro (m | i)
  · exact g1 m
  · exact g2 i

end defs

end PaperM
