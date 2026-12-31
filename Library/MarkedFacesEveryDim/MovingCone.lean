/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Small simplicial cones round a moving vector, every n >= 1, from `MoveN n`.
Sum over u: sum tt_u = n z. If c is 0 on all tt_u, then n (c.z) = 0, so c.d_u = 0 for all u (h > 0), so c = t z and t |z|^2 = 0: the tt_u are a basis, so a simplicial cone with one table. tt_u(h') = (1 - h'/h) z + (h'/h) tt_u(h) = sum_w ((1 - h'/h)/n + (h'/h) [w = u]) tt_w(h), all coefficients > 0: an inner point.

Notes on the statements. `MoveN n` is a hypothesis of each statement (B).

=== STATEMENTS
* `tt B h z y u` = z(y) + h(y) d_u(y).
* `tt_oneT`: one table.
* `z_tt`: on the positive side of the form z.
* `tt_ins`: a smaller h gives a cone inside.
* `tt_small`: finitely many forms that are > 0 at z are > 0 on the cone for h small enough.
* `dr`: the directions d_u of `MoveN` for z
-/

/-! # Marked faces every dim: moving cone

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Cb

section

variable {n : ℕ} [NeZero n] (B : MoveN n) {s : Type} [Fintype s]

open Classical in
/-- the directions d_u of `MoveN` for z -/
noncomputable def dr (z : Rn s → EV n) : Rn s → Fin n → EV n := if H : CV (Cu s) z ∧ ∀ y, z y ≠ 0 then (B s z H.1 H.2).choose else fun _ _ => 0

/-- the vectors of the cone -/
noncomputable def tt (h : Rn s → ℝ) (z : Rn s → EV n) (y : Rn s) (u : Fin n) : EV n := z y + h y • dr B z y u

variable {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0)

include hz z0

theorem dr_spec : (∀ u, CV (Cu s) fun y => dr B z y u) ∧ (∀ y u, z y ⬝ᵥ dr B z y u = 0) ∧ (∀ y, ∑ u, dr B z y u = 0) ∧ ∀ y (c : EV n), (∀ u, c ⬝ᵥ dr B z y u = 0) → ∃ t : ℝ, c = t • z y := by
  have : dr B z = (B s z hz z0).choose := dif_pos ⟨hz, z0⟩
  rw [this]; exact (B s z hz z0).choose_spec

omit [NeZero n] hz in
theorem zz_pos (y : Rn s) : 0 < z y ⬝ᵥ z y := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => z0 y (dotProduct_self_eq_zero.1 q.symm)

theorem z_tt (h : Rn s → ℝ) (y : Rn s) (u : Fin n) : 0 < z y ⬝ᵥ tt B h z y u := by
  rw [tt, dotProduct_add, dotProduct_smul, (dr_spec B hz z0).2.1, smul_zero, add_zero]; exact zz_pos z0 y

theorem tt_sum (h : Rn s → ℝ) (y : Rn s) : ∑ u, tt B h z y u = (n : ℝ) • z y := by
  simp only [tt, Finset.sum_add_distrib, ← Finset.smul_sum, (dr_spec B hz z0).2.2.1 y, smul_zero, add_zero, Finset.sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem tt_good {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y) : PT4.Jl.Good (Cu s) z (tt B h z) := by
  refine ⟨fun k => hz.add (cd_cls _) (CV.smul (cd_cls _) hh ((dr_spec B hz z0).1 k)), z_tt B hz z0 h, fun y c hc => ?_⟩
  have c0 : c ⬝ᵥ z y = 0 := by
    have : c ⬝ᵥ ∑ u, tt B h z y u = 0 := by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun u _ => hc u
    rw [tt_sum B hz z0, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))
  obtain ⟨t, rfl⟩ := (dr_spec B hz z0).2.2.2 y c fun u => by
    have := hc u
    rw [tt, dotProduct_add, c0, zero_add, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (h0 y).ne'
  rw [smul_dotProduct, smul_eq_mul] at c0
  rw [(mul_eq_zero.1 c0).resolve_right (zz_pos z0 y).ne', zero_smul]

theorem tt_oneT {h : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h y) : OneT (Cu s) (tt B h z) := ⟨Fin n, inferInstance, _, _, (tt_good B hz z0 hh h0).fam (cd_cls _)⟩

theorem tt_ins {h h' : Rn s → ℝ} (hh : h ∈ Cu s) (h0 : ∀ y, 0 < h' y) (h1 : ∀ y, h' y < h y) (y : Rn s) (u : Fin n) : Ins (tt B h z y) (tt B h' z y u) := by
  have hp : ∀ y, 0 < h y := fun y => (h0 y).trans (h1 y)
  have t0 : 0 < h' y / h y := div_pos (h0 y) (hp y)
  have t1 : h' y / h y < 1 := (div_lt_one (hp y)).2 (h1 y)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have : tt B h' z y u = ∑ w, ((1 - h' y / h y) * (n : ℝ)⁻¹ + if w = u then h' y / h y else 0) • tt B h z y w := by
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.smul_sum]
    rw [tt_sum B hz z0, smul_smul, mul_assoc, inv_mul_cancel₀ n0.ne', mul_one, tt, tt, smul_add, smul_smul, div_mul_cancel₀ _ (hp y).ne', sub_smul, one_smul]; abel
  rw [this]
  refine PT4.Cbf.ins_pos (pol_span (((tt_good B hz z0 hh hp).fam (cd_cls _)).pol y)) fun w => ?_
  have : 0 < (1 - h' y / h y) * (n : ℝ)⁻¹ := mul_pos (by linarith) (inv_pos.2 n0)
  split_ifs <;> linarith

theorem tt_small {ι : Type} [Fintype ι] {p : ι → Rn s → EV n} (hp : ∀ i, CV (Cu s) (p i)) (p0 : ∀ i y, 0 < p i y ⬝ᵥ z y) :
    ∃ e ∈ Cu s, (∀ y, 0 < e y) ∧ ∀ h : Rn s → ℝ, (∀ y, 0 < h y ∧ h y ≤ e y) → ∀ i y u, 0 < p i y ⬝ᵥ tt B h z y u := by
  have hF : FunCls (Cu s) := cd_cls _
  have half : ∀ f ∈ Cu s, (fun y => f y * (2 : ℝ)⁻¹) ∈ Cu s := fun f hf => hF.mul _ hf _ (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (2⁻¹ : ℚ))))
  obtain ⟨e, eF, e0, he⟩ := small_F hF (ι := ι × Fin n) (a := fun k y => (p k.1 y ⬝ᵥ z y) * 2⁻¹) (b := fun k y => p k.1 y ⬝ᵥ dr B z y k.2) (fun k => half _ ((hp k.1).dot hF hz)) (fun k => (hp k.1).dot hF ((dr_spec B hz z0).1 k.2)) fun k y => mul_pos (p0 _ _) (by norm_num)
  refine ⟨e, eF, e0, fun h hh i y u => ?_⟩
  have h1 := he (i, u) y
  have h2 := p0 i y
  have h3 : h y * |p i y ⬝ᵥ dr B z y u| ≤ e y * |p i y ⬝ᵥ dr B z y u| := mul_le_mul_of_nonneg_right (hh y).2 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (p i y ⬝ᵥ dr B z y u)) (hh y).1.le
  rw [tt, dotProduct_add, dotProduct_smul, smul_eq_mul]
  dsimp only at h1
  linarith

end

end PT4.Dg
