/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowCapsA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `o1`: The two other indices. `den`: The denominator of the barycentric coordinate m. `ell`: ℓ_m(z, Z) = (Z - (R_l + R_l') z + R_l R_l') / den. `mu`: THE BARYCENTRIC COORDINATES μ_k of the point (z, Z; s) with respect to the r+3 rim places. `inv`: The parameters (dz, dZ, ds) of the affine function with the values D_k at the rim places. `cX`: c as a function of the fixed zeros ξ_k and of the pin: c = Σ μ_k ξ_k^2 / (2 Σ μ_k ξ_k). `pX`: THE PARAMETER OF THE STEEP CAP AS A FUNCTION OF THE HEIGHT Z0 for fixed zeros ξ_k: c as above, and Δ has the values 2 c ξ_k - ξ_k^2 at the rim places.

=== STATEMENTS
* lagr : Lagrange
* bary : An affine function of (z,Z,s) at a point is Σ μ_k times its values at the rim places
* mu_Dk : Σ μ_k(ζ0) Δ(ζ_k) = Δ(ζ0) = 0
* inv_Dk : If Σ μ_k(ζ0) D_k = 0, the function with the parameters `inv D` has the values D_k and is 0 at ζ0
* Dk_inj : Two parameters with the same c and the same values at the rim places are equal
* pX_rt : The fixed numbers are the larger zeros
* pX_uniq : The zeros determine the parameter
* mu_pos : The barycentric coordinates 1 and 3 of the pin are positive
* sum_ne : a small change of the parameter makes Σ μ_k ξ_k different from 0
* steep_c : (c), the small change: near each parameter with positive brackets there is a parameter whose zeros ξ_k are rational
-/

/-! # Marked facet steps: window caps b

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section bary

variable {r : ℕ}

/-- the two other indices -/
def o1 : Fin 3 → Fin 3 := ![1, 2, 0]

def o2 : Fin 3 → Fin 3 := ![2, 0, 1]

/-- the denominator of the barycentric coordinate m -/
def den (R : RP r → ℝ) (m : Fin 3) : ℝ := (R (.inl m) - R (.inl (o1 m))) * (R (.inl m) - R (.inl (o2 m)))

/-- ℓ_m(z, Z) = (Z - (R_l + R_l') z + R_l R_l') / den -/
noncomputable def ell (R : RP r → ℝ) (m : Fin 3) (z Z : ℝ) : ℝ := (Z - (R (.inl (o1 m)) + R (.inl (o2 m))) * z + R (.inl (o1 m)) * R (.inl (o2 m))) / den R m

/-- THE BARYCENTRIC COORDINATES μ_k of the point (z, Z; s) with respect to the r+3 rim places -/
noncomputable def mu (R : RP r → ℝ) (z Z : ℝ) (s : Fin r → ℝ) : RP r → ℝ
  | .inl m => ell R m z Z - ∑ j, s j * ell R m (R (.inr j)) (R (.inr j) ^ 2)
  | .inr j => s j

variable {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2))

include d01 d02 d12

theorem den_ne (m : Fin 3) : den R m ≠ 0 := by
  unfold den
  fin_cases m
  · exact mul_ne_zero (sub_ne_zero.2 d01) (sub_ne_zero.2 d02)
  · exact mul_ne_zero (sub_ne_zero.2 d12) (sub_ne_zero.2 d01.symm)
  · exact mul_ne_zero (sub_ne_zero.2 d02.symm) (sub_ne_zero.2 d12.symm)

/-- Lagrange -/
theorem lagr (a b c z Z : ℝ) : ∑ m : Fin 3, ell R m z Z * (a + b * R (.inl m) + c * R (.inl m) ^ 2) = a + b * z + c * Z := by
  have e0 : R (.inl 0) - R (.inl 1) ≠ 0 := sub_ne_zero.2 d01
  have e1 : R (.inl 0) - R (.inl 2) ≠ 0 := sub_ne_zero.2 d02
  have e2 : R (.inl 1) - R (.inl 2) ≠ 0 := sub_ne_zero.2 d12
  have e0' : R (.inl 1) - R (.inl 0) ≠ 0 := sub_ne_zero.2 d01.symm
  have e1' : R (.inl 2) - R (.inl 0) ≠ 0 := sub_ne_zero.2 d02.symm
  have e2' : R (.inl 2) - R (.inl 1) ≠ 0 := sub_ne_zero.2 d12.symm
  rw [Fin.sum_univ_three]
  unfold ell den
  show (Z - (R (.inl 1) + R (.inl 2)) * z + R (.inl 1) * R (.inl 2)) / ((R (.inl 0) - R (.inl 1)) * (R (.inl 0) - R (.inl 2))) * _ + (Z - (R (.inl 2) + R (.inl 0)) * z + R (.inl 2) * R (.inl 0)) / ((R (.inl 1) - R (.inl 2)) * (R (.inl 1) - R (.inl 0))) * _ +
    (Z - (R (.inl 0) + R (.inl 1)) * z + R (.inl 0) * R (.inl 1)) / ((R (.inl 2) - R (.inl 0)) * (R (.inl 2) - R (.inl 1))) * _ = _
  rw [show R (.inl 1) - R (.inl 0) = -(R (.inl 0) - R (.inl 1)) by ring, show R (.inl 2) - R (.inl 0) = -(R (.inl 0) - R (.inl 2)) by ring, show R (.inl 2) - R (.inl 1) = -(R (.inl 1) - R (.inl 2)) by ring]
  field_simp
  ring

/-- an affine function of (z,Z,s) at a point is Σ μ_k times its values at the rim places -/
theorem bary (a b c : ℝ) (g : Fin r → ℝ) (z Z : ℝ) (s : Fin r → ℝ) :
    ∑ k, mu R z Z s k * (a + b * R k + c * R k ^ 2 + ∑ j, g j * lev k j) = a + b * z + c * Z + ∑ j, g j * s j := by
  rw [Fintype.sum_sum_type]
  have h1 : ∀ m : Fin 3, ∑ j, g j * lev (.inl m : RP r) j = 0 := fun m => Finset.sum_eq_zero fun j _ => mul_zero _
  simp only [h1, sum_lev, add_zero]
  have L := lagr d01 d02 d12 a b c
  have e1 : ∑ m : Fin 3, mu R z Z s (.inl m) * (a + b * R (.inl m) + c * R (.inl m) ^ 2) = (a + b * z + c * Z) - ∑ j, s j * (a + b * R (.inr j) + c * R (.inr j) ^ 2) := by
    rw [← L z Z]
    have : ∑ j, s j * (a + b * R (.inr j) + c * R (.inr j) ^ 2) = ∑ m : Fin 3, (∑ j, s j * ell R m (R (.inr j)) (R (.inr j) ^ 2)) * (a + b * R (.inl m) + c * R (.inl m) ^ 2) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← L (R (.inr j)) (R (.inr j) ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by show (ell R m z Z - _) * _ = _; ring
  rw [e1]
  have e2 : ∑ j, mu R z Z s (.inr j) * (a + b * R (.inr j) + c * R (.inr j) ^ 2 + g j) = ∑ j, s j * (a + b * R (.inr j) + c * R (.inr j) ^ 2) + ∑ j, g j * s j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by show s j * _ = _; ring
  rw [e2]; ring

/-- Σ μ_k(ζ0) Δ(ζ_k) = Δ(ζ0) = 0 -/
theorem mu_Dk (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (p : SP r) : ∑ k, mu R z0 Z0 s0 k * Dk R z0 Z0 s0 p k = 0 := by
  have := bary d01 d02 d12 (-(p.2.1 * z0) - p.2.2.1 * Z0 - ∑ j, p.2.2.2 j * s0 j) p.2.1 p.2.2.1 p.2.2.2 z0 Z0 s0
  have e : ∀ k, Dk R z0 Z0 s0 p k = -(p.2.1 * z0) - p.2.2.1 * Z0 - ∑ j, p.2.2.2 j * s0 j + p.2.1 * R k + p.2.2.1 * R k ^ 2 + ∑ j, p.2.2.2 j * lev k j := fun k => by
    unfold Dk Dl
    have : ∑ j, p.2.2.2 j * (lev k j - s0 j) = ∑ j, p.2.2.2 j * lev k j - ∑ j, p.2.2.2 j * s0 j := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp only [e]
  rw [this]; ring

omit d01 d02 d12 in
/-- the parameters (dz, dZ, ds) of the affine function with the values D_k at the rim places -/
noncomputable def inv (R : RP r → ℝ) (D : RP r → ℝ) : ℝ × ℝ × (Fin r → ℝ) :=
  (-∑ m : Fin 3, D (.inl m) * (R (.inl (o1 m)) + R (.inl (o2 m))) / den R m, ∑ m : Fin 3, D (.inl m) / den R m, fun j => D (.inr j) - ∑ m : Fin 3, D (.inl m) * ell R m (R (.inr j)) (R (.inr j) ^ 2))

/-- if Σ μ_k(ζ0) D_k = 0, the function with the parameters `inv D` has the values D_k and is 0 at ζ0 -/
theorem inv_Dk {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {D : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * D k = 0) (c : ℝ) (k : RP r) : Dk R z0 Z0 s0 (c, inv R D) k = D k := by
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = ∑ m : Fin 3, D (.inl m) * (R (.inl (o1 m)) * R (.inl (o2 m))) / den R m := ⟨_, rfl⟩
  -- the affine function a0 + dz z + dZ Z + Σ ds s
  have two : ∀ z Z, a0 + (inv R D).1 * z + (inv R D).2.1 * Z = ∑ m : Fin 3, D (.inl m) * ell R m z Z := fun z Z => by
    show a0 + -(∑ m : Fin 3, D (.inl m) * (R (.inl (o1 m)) + R (.inl (o2 m))) / den R m) * z + (∑ m : Fin 3, D (.inl m) / den R m) * Z = _
    rw [ha0, neg_mul, Finset.sum_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by unfold ell; have := den_ne d01 d02 d12 m; field_simp; ring
  have at0 : a0 + (inv R D).1 * z0 + (inv R D).2.1 * Z0 + ∑ j, (inv R D).2.2 j * s0 j = 0 := by
    rw [two, ← h, Fintype.sum_sum_type]
    have e1 : ∑ m : Fin 3, mu R z0 Z0 s0 (.inl m) * D (.inl m) = ∑ m : Fin 3, D (.inl m) * ell R m z0 Z0 - ∑ j, s0 j * ∑ m : Fin 3, D (.inl m) * ell R m (R (.inr j)) (R (.inr j) ^ 2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      show (ell R m z0 Z0 - ∑ j, s0 j * ell R m (R (.inr j)) (R (.inr j) ^ 2)) * _ = _
      rw [sub_mul, Finset.sum_mul, mul_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, mu R z0 Z0 s0 (.inr j) * D (.inr j) = ∑ j, s0 j * D (.inr j) := rfl
    have e3 : ∑ j, (inv R D).2.2 j * s0 j = ∑ j, s0 j * D (.inr j) - ∑ j, s0 j * ∑ m : Fin 3, D (.inl m) * ell R m (R (.inr j)) (R (.inr j) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by show (D (.inr j) - _) * _ = _; ring
    rw [e1, e2, e3]; ring
  have val : Dk R z0 Z0 s0 (c, inv R D) k = a0 + (inv R D).1 * R k + (inv R D).2.1 * R k ^ 2 + ∑ j, (inv R D).2.2 j * lev k j := by
    unfold Dk Dl
    have : ∑ j, (inv R D).2.2 j * (lev k j - s0 j) = ∑ j, (inv R D).2.2 j * lev k j - ∑ j, (inv R D).2.2 j * s0 j := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    show (inv R D).1 * _ + (inv R D).2.1 * _ + ∑ j, (inv R D).2.2 j * (lev k j - s0 j) = _
    rw [this]; linear_combination -at0
  rw [val, two]
  have dl : ∀ m m' : Fin 3, ell R m (R (.inl m')) (R (.inl m') ^ 2) = if m = m' then 1 else 0 := fun m m' => by
    have dn := den_ne d01 d02 d12 m
    by_cases q : m = m'
    · subst q; rw [if_pos rfl]; unfold ell; rw [div_eq_one_iff_eq dn]; unfold den; ring
    · rw [if_neg q]; unfold ell; rw [div_eq_zero_iff]; left
      have : m' = o1 m ∨ m' = o2 m := by revert q; fin_cases m <;> fin_cases m' <;> simp [o1, o2]
      rcases this with e | e <;> rw [← e] <;> ring
  rcases k with m' | j
  · rw [Finset.sum_eq_single m' (fun m _ h => by rw [dl, if_neg h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), dl, if_pos rfl, mul_one, Finset.sum_eq_zero fun j _ => mul_zero _, add_zero]
  · rw [sum_lev]
    show _ + (D (.inr j) - _) = _
    ring

/-- two parameters with the same c and the same values at the rim places are equal -/
theorem Dk_inj {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {p q : SP r} (hc : p.1 = q.1) (h : ∀ k, Dk R z0 Z0 s0 p k = Dk R z0 Z0 s0 q k) : p = q := by
  have e : ∀ k, (-((p.2.1 - q.2.1) * z0) - (p.2.2.1 - q.2.2.1) * Z0 - ∑ j, (p.2.2.2 j - q.2.2.2 j) * s0 j) + (p.2.1 - q.2.1) * R k + (p.2.2.1 - q.2.2.1) * R k ^ 2 + ∑ j, (p.2.2.2 j - q.2.2.2 j) * lev k j = 0 := fun k => by
    have := h k
    unfold Dk Dl at this
    have e1 : ∀ a : SP r, ∑ j, a.2.2.2 j * (lev k j - s0 j) = ∑ j, a.2.2.2 j * lev k j - ∑ j, a.2.2.2 j * s0 j := fun a => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∀ g : Fin r → ℝ, ∑ j, (p.2.2.2 j - q.2.2.2 j) * g j = ∑ j, p.2.2.2 j * g j - ∑ j, q.2.2.2 j * g j := fun g => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e1] at this; rw [e2, e2]; linear_combination this
  have l0 : ∀ m : Fin 3, _ + (p.2.1 - q.2.1) * R (.inl m) + (p.2.2.1 - q.2.2.1) * R (.inl m) ^ 2 = 0 := fun m => by
    have := e (.inl m)
    rwa [Finset.sum_eq_zero (f := fun j => (p.2.2.2 j - q.2.2.2 j) * lev (.inl m : RP r) j) fun j _ => mul_zero _, add_zero] at this
  obtain ⟨a0, a3, a4⟩ := quad3 d01 d02 d12 (l0 0) (l0 1) (l0 2)
  refine Prod.ext hc (Prod.ext (sub_eq_zero.1 a3) (Prod.ext (sub_eq_zero.1 a4) (funext fun j => ?_)))
  have := e (.inr j)
  rw [sum_lev, a0, a3, a4] at this
  linarith

end bary

section cc

variable {r : ℕ}

/-- c as a function of the fixed zeros ξ_k and of the pin: c = Σ μ_k ξ_k^2 / (2 Σ μ_k ξ_k) -/
noncomputable def cX (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (ξ : RP r → ℝ) : ℝ := (∑ k, mu R z0 Z0 s0 k * ξ k ^ 2) / (2 * ∑ k, mu R z0 Z0 s0 k * ξ k)

/-- THE PARAMETER OF THE STEEP CAP AS A FUNCTION OF THE HEIGHT Z0 for fixed zeros ξ_k: c as above, and Δ has the values 2 c ξ_k - ξ_k^2 at the rim places -/
noncomputable def pX (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (ξ : RP r → ℝ) : SP r := (cX R z0 Z0 s0 ξ, inv R fun k => 2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2)

variable {R : RP r → ℝ} (d01 : R (.inl 0) ≠ R (.inl 1)) (d02 : R (.inl 0) ≠ R (.inl 2)) (d12 : R (.inl 1) ≠ R (.inl 2))

include d01 d02 d12

theorem pX_Dk {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0) (k : RP r) : Dk R z0 Z0 s0 (pX R z0 Z0 s0 ξ) k = 2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2 := by
  refine inv_Dk d01 d02 d12 (D := fun k => 2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2) ?_ _ k
  have : ∑ k, mu R z0 Z0 s0 k * (2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2) = 2 * cX R z0 Z0 s0 ξ * ∑ k, mu R z0 Z0 s0 k * ξ k - ∑ k, mu R z0 Z0 s0 k * ξ k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; unfold cX; field_simp; ring

/-- the fixed numbers are the larger zeros -/
theorem pX_rt {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0) {k : RP r} (hk : cX R z0 Z0 s0 ξ ≤ ξ k) : rt R z0 Z0 s0 (pX R z0 Z0 s0 ξ) k = ξ k := by
  unfold rt
  rw [pX_Dk d01 d02 d12 h]
  show cX R z0 Z0 s0 ξ + √(cX R z0 Z0 s0 ξ ^ 2 - _) = _
  rw [show cX R z0 Z0 s0 ξ ^ 2 - (2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2) = (ξ k - cX R z0 Z0 s0 ξ) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

/-- the zeros determine the parameter -/
theorem pX_uniq {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0) {p : SP r} (hp : ∀ k, ξ k ^ 2 - 2 * p.1 * ξ k + Dk R z0 Z0 s0 p k = 0) : p = pX R z0 Z0 s0 ξ := by
  have e : ∀ k, Dk R z0 Z0 s0 p k = 2 * p.1 * ξ k - ξ k ^ 2 := fun k => by linear_combination hp k
  have c : p.1 = cX R z0 Z0 s0 ξ := by
    have m := mu_Dk d01 d02 d12 z0 Z0 s0 p
    simp only [e] at m
    have : ∑ k, mu R z0 Z0 s0 k * (2 * p.1 * ξ k - ξ k ^ 2) = 2 * p.1 * ∑ k, mu R z0 Z0 s0 k * ξ k - ∑ k, mu R z0 Z0 s0 k * ξ k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this] at m
    unfold cX; rw [eq_div_iff (mul_ne_zero two_ne_zero h)]; linarith
  exact Dk_inj d01 d02 d12 c fun k => by rw [e, pX_Dk d01 d02 d12 h, c]

omit d01 d02 d12

theorem cX_cont {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0) : ContinuousAt (fun ξ => cX R z0 Z0 s0 ξ) ξ := by
  unfold cX
  have c1 : Continuous fun ξ : RP r → ℝ => ∑ k, mu R z0 Z0 s0 k * ξ k ^ 2 := continuous_finsetSum _ fun k _ => by fun_prop
  have c2 : Continuous fun ξ : RP r → ℝ => 2 * ∑ k, mu R z0 Z0 s0 k * ξ k := continuous_const.mul (continuous_finsetSum _ fun k _ => by fun_prop)
  exact ContinuousAt.div c1.continuousAt c2.continuousAt (mul_ne_zero two_ne_zero h)

theorem pX_cont {z0 Z0 : ℝ} {s0 : Fin r → ℝ} {ξ : RP r → ℝ} (h : ∑ k, mu R z0 Z0 s0 k * ξ k ≠ 0) : ContinuousAt (fun ξ => pX R z0 Z0 s0 ξ) ξ := by
  have c := cX_cont h
  have cD : ∀ k, ContinuousAt (fun ξ : RP r → ℝ => 2 * cX R z0 Z0 s0 ξ * ξ k - ξ k ^ 2) ξ := fun k => by
    have : ContinuousAt (fun ξ : RP r → ℝ => ξ k) ξ := (continuous_apply k).continuousAt
    exact ((continuousAt_const.mul c).mul this).sub (this.pow 2)
  unfold pX inv
  refine c.prodMk (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (continuousAt_pi.2 fun j => ?_)))
  · exact (tendsto_finsetSum _ fun m _ => (((cD (.inl m)).mul continuousAt_const).div_const _)).neg
  · exact tendsto_finsetSum _ fun m _ => (cD (.inl m)).div_const _
  · exact (cD (.inr j)).sub (tendsto_finsetSum _ fun m _ => (cD (.inl m)).mul continuousAt_const)

theorem Dk_cont (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (k : RP r) : Continuous fun p : SP r => Dk R z0 Z0 s0 p k := by unfold Dk Dl; fun_prop

theorem rt_cont (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) (k : RP r) : Continuous fun p : SP r => rt R z0 Z0 s0 p k := by
  unfold rt; have := Dk_cont R z0 Z0 s0 k; fun_prop

theorem rm_cont (R : RP r → ℝ) (z0 Z0 : ℝ) (s0 : Fin r → ℝ) : Continuous fun p : SP r => rm R z0 Z0 s0 p := by
  unfold rm; have := Dk_cont R z0 Z0 s0 (.inl 0); fun_prop

/-- the barycentric coordinates 1 and 3 of the pin are positive -/
theorem mu_pos {ρ : ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) : 0 < mu R z0 Z0 s0 (.inl 0) ∧ 0 < mu R z0 Z0 s0 (.inl 2) := by
  obtain ⟨b1, b0⟩ := h.big
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨e, he⟩ : ∃ e, e = 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : ρ * ((r : ℝ) + 3) ^ 2 * e = 1 / 8 := by rw [he]; field_simp
  have n9 : (9 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith
  have e2 : ρ * e ≤ 1 / 72 := by nlinarith [mul_pos b0 e0]
  have e3 : e ≤ 1 := by nlinarith
  have rn : (r : ℝ) * e ≤ 1 := by
    have : (r : ℝ) ≤ ρ * ((r : ℝ) + 3) ^ 2 := by nlinarith
    nlinarith
  have z1 := abs_le.1 (he ▸ hp.hz)
  have Z1 := abs_le.1 hp.hZ
  -- the numerator for two rows R a, R b
  have num : ∀ a b : RP r, 0 < (Z0 - (R a + R b) * z0 + R a * R b) - ∑ j, s0 j * ((R (.inr j) - R a) * (R (.inr j) - R b)) := fun a b => by
    have pa := h.pos a; have pb := h.pos b; have la := h.lt a; have lb := h.lt b
    rw [← he] at la lb
    have s : ∑ j, s0 j * ((R (.inr j) - R a) * (R (.inr j) - R b)) ≤ 2 := by
      have : ∑ j, s0 j * ((R (.inr j) - R a) * (R (.inr j) - R b)) ≤ ∑ _j : Fin r, 2 * e := by
        refine Finset.sum_le_sum fun j _ => ?_
        have pj := h.pos (.inr j); have lj := h.lt (.inr j)
        rw [← he] at lj
        have s1 := abs_le.1 (hp.hs j)
        have x1 : |(R (.inr j) - R a) * (R (.inr j) - R b)| ≤ e * e := by
          rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) e0.le
        have x2 := (abs_le.1 x1).2; have x3 := (abs_le.1 x1).1
        have x4 : |s0 j| ≤ 1 := abs_le.2 ⟨by linarith [s1.1], by linarith [s1.2]⟩
        have x5 : |s0 j * ((R (.inr j) - R a) * (R (.inr j) - R b))| ≤ 1 * (e * e) := by rw [abs_mul]; exact mul_le_mul x4 x1 (abs_nonneg _) zero_le_one
        have := (abs_le.1 x5).2
        nlinarith
      refine this.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
    have t1 : |(R a + R b) * z0| ≤ 1 := by
      rw [abs_mul]
      have y1 : |R a + R b| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
      have y2 : |z0| ≤ e := abs_le.2 z1
      calc |R a + R b| * |z0| ≤ 2 * ρ * e := mul_le_mul y1 y2 (abs_nonneg _) (by linarith)
        _ ≤ 1 := by linarith
    have t2 := (abs_le.1 t1).2
    have t3 : (ρ - 1) * (ρ - 1) ≤ R a * R b := by nlinarith
    nlinarith [Z1.1]
  have form : ∀ m : Fin 3, mu R z0 Z0 s0 (.inl m) = ((Z0 - (R (.inl (o1 m)) + R (.inl (o2 m))) * z0 + R (.inl (o1 m)) * R (.inl (o2 m))) - ∑ j, s0 j * ((R (.inr j) - R (.inl (o1 m))) * (R (.inr j) - R (.inl (o2 m))))) / den R m := fun m => by
    show ell R m z0 Z0 - ∑ j, s0 j * ell R m (R (.inr j)) (R (.inr j) ^ 2) = _
    rw [sub_div, Finset.sum_div]
    unfold ell
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · rw [form]; refine div_pos (num _ _) ?_
    show 0 < (R (.inl 0) - R (.inl 1)) * (R (.inl 0) - R (.inl 2))
    exact mul_pos (sub_pos.2 h.d01) (sub_pos.2 (h.d12.trans h.d01))
  · rw [form]; refine div_pos (num _ _) ?_
    show 0 < (R (.inl 2) - R (.inl 0)) * (R (.inl 2) - R (.inl 1))
    exact mul_pos_of_neg_of_neg (sub_neg.2 (h.d12.trans h.d01)) (sub_neg.2 h.d12)

include d01 d02 d12 in
/-- a small change of the parameter makes Σ μ_k ξ_k different from 0 -/
theorem sum_ne {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (m0 : 0 < mu R z0 Z0 s0 (.inl 0)) (m2 : 0 < mu R z0 Z0 s0 (.inl 2)) {p : SP r} (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) {U : Set (SP r)} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, (∀ k, 0 < q.1 ^ 2 - Dk R z0 Z0 s0 q k) ∧ ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 q k ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = mu R z0 Z0 s0 (.inl 0) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = mu R z0 Z0 s0 (.inl 2) := ⟨_, rfl⟩
  -- the direction: the values -b, 0, a at the first three rim places
  obtain ⟨W, hW⟩ : ∃ W : RP r → ℝ, W = Sum.elim ![-b, 0, a] fun _ => 0 := ⟨_, rfl⟩
  have W0 : ∑ k, mu R z0 Z0 s0 k * W k = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, hW]
    simp [← ha, ← hb']; ring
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
    have : Continuous fun t => (v t).1 ^ 2 - Dk R z0 Z0 s0 (v t) k := by have := (Dk_cont R z0 Z0 s0 k).comp cv; have c2 := continuous_fst.comp cv; exact (c2.pow 2).sub this
    exact this.continuousAt.eventually (lt_mem_nhds (by beta_reduce; rw [v0]; exact hb k))
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 ev
  have H : ∀ t, |t| < η → v t ∈ U ∧ ∀ k, 0 < (v t).1 ^ 2 - Dk R z0 Z0 s0 (v t) k := fun t ht => hη (by rwa [Real.dist_eq, sub_zero])
  by_contra k
  push Not at k
  have Z : ∀ t, |t| < η → ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 (v t) k = 0 := fun t ht => k _ (H t ht).1 (H t ht).2
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => √(p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 0) + t * b) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun t => √(p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 2) - t * a) := ⟨_, rfl⟩
  have q0 : ∀ t, |t| < η → A t ^ 2 = p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 0) + t * b := fun t ht => by
    have := (H t ht).2 (.inl 0); rw [vD, vc, hW] at this; rw [hA]; exact Real.sq_sqrt (by simp at this; linarith)
  have q2 : ∀ t, |t| < η → B t ^ 2 = p.1 ^ 2 - Dk R z0 Z0 s0 p (.inl 2) - t * a := fun t ht => by
    have := (H t ht).2 (.inl 2); rw [vD, vc, hW] at this; rw [hB]; exact Real.sq_sqrt (by simp at this; linarith)
  have l : ∀ t, |t| < η → a * A t + b * B t = a * A 0 + b * B 0 := fun t ht => by
    have rr : ∀ t, ∑ k, mu R z0 Z0 s0 k * rt R z0 Z0 s0 (v t) k = (a * (p.1 + A t) + mu R z0 Z0 s0 (.inl 1) * rt R z0 Z0 s0 p (.inl 1) + b * (p.1 + B t)) + ∑ j, mu R z0 Z0 s0 (.inr j) * rt R z0 Z0 s0 p (.inr j) := fun t => by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      have w : ∀ k, rt R z0 Z0 s0 (v t) k = p.1 + √(p.1 ^ 2 - (Dk R z0 Z0 s0 p k + t * W k)) := fun k => by unfold rt; rw [vD, vc]
      simp only [w]
      congr 1
      · rw [hA, hB, ha, hb', hW]
        simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        congr 1
        · congr 1
          · congr 3; rw [← hb']; ring
          · unfold rt; congr 3; ring
        · congr 3; rw [← ha]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold rt; rw [hW]; simp
    have z1 := Z t ht
    have z2 := Z 0 (by simpa using η0)
    rw [rr] at z1 z2
    linarith
  have ha0 : 0 < a := ha ▸ m0
  have hb0 : 0 < b := hb' ▸ m2
  -- three values of t
  have t1 : |η / 2| < η := by rw [abs_of_pos (by linarith)]; linarith
  have t2 : |η / 4| < η := by rw [abs_of_pos (by linarith)]; linarith
  have t0 : |(0 : ℝ)| < η := by simpa using η0
  have ne : ∀ s t, |s| < η → |t| < η → s ≠ t → A s ≠ A t := fun s t hs ht n e => n (by
    have := q0 s hs; rw [e, q0 t ht] at this
    have : (s - t) * b = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hb0.ne'))
  have key : ∀ s t, |s| < η → |t| < η → s ≠ t → A s + A t = B s + B t := fun s t hs ht n => by
    have x1 : a * (A s - A t) = -(b * (B s - B t)) := by linear_combination l s hs - l t ht
    have x2 : a * (A s ^ 2 - A t ^ 2) = -(b * (B s ^ 2 - B t ^ 2)) := by rw [q0 s hs, q0 t ht, q2 s hs, q2 t ht]; ring
    have x3 : a * (A s - A t) * ((A s + A t) - (B s + B t)) = 0 := by linear_combination x2 - (B s + B t) * x1
    exact sub_eq_zero.1 ((mul_eq_zero.1 x3).resolve_left (mul_ne_zero ha0.ne' (sub_ne_zero.2 (ne s t hs ht n))))
  have k1 := key (η / 2) 0 t1 t0 (by linarith)
  have k2 := key (η / 4) 0 t2 t0 (by linarith)
  have x1 : a * (A (η / 2) - A (η / 4)) = -(b * (B (η / 2) - B (η / 4))) := by linear_combination l _ t1 - l _ t2
  have x2 : (a + b) * (A (η / 2) - A (η / 4)) = 0 := by linear_combination x1 + b * (k1 - k2)
  exact ne _ _ t1 t2 (by linarith) (sub_eq_zero.1 ((mul_eq_zero.1 x2).resolve_left (by linarith)))

include d01 d02 d12 in
/-- (c), the small change: near each parameter with positive brackets there is a parameter whose zeros ξ_k are rational -/
theorem steep_c {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (m0 : 0 < mu R z0 Z0 s0 (.inl 0)) (m2 : 0 < mu R z0 Z0 s0 (.inl 2)) {p : SP r} (hb : ∀ k, 0 < p.1 ^ 2 - Dk R z0 Z0 s0 p k) {U : Set (SP r)} (hU : U ∈ 𝓝 p) :
    ∃ ξ : RP r → ℚ, ∑ k, mu R z0 Z0 s0 k * (ξ k : ℝ) ≠ 0 ∧ pX R z0 Z0 s0 (fun k => ξ k) ∈ U ∧ ∀ k, cX R z0 Z0 s0 (fun k => ξ k) < ξ k := by
  obtain ⟨U', hU', oU, pU⟩ := mem_nhds_iff.1 hU
  obtain ⟨q, qU, qb, qs⟩ := sum_ne d01 d02 d12 m0 m2 hb (oU.mem_nhds pU)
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

end cc

end PaperM
