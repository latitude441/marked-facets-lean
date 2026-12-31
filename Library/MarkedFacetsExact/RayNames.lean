/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Cells at a ray of a one-table fan, and the names of the rays in a refinement.
`near`: let B be a cell that contains v_r + s d, s > 0 small. A cell without r has a smaller form at v_r, so for s below finitely many numbers its form is not the greatest one at v_r + s d; so r is in B. Divide by s. `sep`: else v_w is in all cells at r, and `rayof` gives w = r. `kst`: for each facet of A at r, with the neighbour cell D, the form p_D - p_A is a multiple c != 0 of the facet normal; it is 0 at z. So z is on all facet planes of A at r, that is, on the line of v_r. `tabc`: v'_(w') is in A; the new cells at w' cover a neighbourhood of v'_(w') (`near`), so one of them goes to an inner point of A, and its old cell is A. `rname`: at one point y0 let B be a new cell that contains v_r; a ray r' of B with a positive coefficient in v_r is on the line of v_r. By `tabc` r' is in all old cells at r for each y, so `rayof` gives v'_(r') = t v_r; t is a quotient of two values of forms, so it is in the class.

Notes on the statements. All statements are about each y in S and use one table. S must have a point in `rname` (else there is no name).

=== STATEMENTS
* `near`: N v_r + d is in a cell at the ray r, for each d and some N > 0.
* `sep`: for two rays w != r there is a cell with r and without w.
* `kst`: a vector on which all forms p_D, D at r, agree is a multiple of v_r.
* `rayof`: a vector in all cells at r is a multiple >= 0 of v_r.
* `tabc`: let Rf be a refinement with the constant map pi; if the new ray w' is in the old cell A at one y, then w' is a ray of a new cell B with pi(B) = A.
* `rname`: a ray r of the old fan is a ray r' of the refinement, with ONE name r' for all y, and v'_(r') = t v_r with t > 0 in the class.
* `Us`: the name r is a ray of the fan
-/

/-! # Marked facets exact: ray names

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}
  (T : TFan F v C) {p : S → Finset W → EV n} (P : PLf F v C p) (G : SC v C p)

/-- the name r is a ray of the fan -/
def Us (C : Finset (Finset W)) (r : W) : Prop := ∃ A ∈ C, r ∈ A

include T in
theorem ray_ne (y : S) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) : v y r ≠ 0 := fun q => by
  obtain ⟨l, hl⟩ := T.pos y hA
  have := hl r hr
  rw [q, dotProduct_zero] at this; exact lt_irrefl _ this

include T P G in
theorem lt_out (y : S) {A B : Finset W} (hA : A ∈ C) (hB : B ∈ C) {w : W} (hw : w ∈ B) (hw' : w ∉ A) : p y A ⬝ᵥ v y w < p y B ⬝ᵥ v y w := by
  have := globCvx S F n W v C p T P G y A hA B hB w hw hw'
  rw [Jp_eq] at this; linarith

include T P G in
/-- a vector at which the forms of all cells at the ray r agree is a multiple of r -/
theorem kst (y : S) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) {z : EV n} (h : ∀ D ∈ C, r ∈ D → p y D ⬝ᵥ z = p y A ⬝ᵥ z) : ∃ c : ℝ, z = c • v y r := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  have Q := H.pol y
  refine Q.kv ⟨r, hr⟩ z fun f hf => ?_
  obtain ⟨D, hW, hm⟩ := facet_wall T y hA Q f
  obtain ⟨c, hc⟩ := Q.kf f (p y D - p y A) fun w hw => by rw [sub_dotProduct, P.ag y D hW.2.1 A hA w.1 ((hm w.1 w.2).2.1 hw) w.2, sub_self]
  have e : (p y D - p y A) ⬝ᵥ z = 0 := by rw [sub_dotProduct, h D hW.2.1 ((hm r hr).2.1 hf), sub_self]
  rw [hc, smul_dotProduct, smul_eq_mul] at e
  refine (mul_eq_zero.1 e).resolve_left ?_
  rintro rfl
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ D, u ∉ A := by
    by_contra q; push Not at q
    exact hW.2.2.1 (T.sub_eq y hW.2.1 hA q).symm
  have := G y A D hW u hu hu'
  rw [Jp, hc, zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this

include T P G in
/-- some cell at r does not contain w -/
theorem sep (y : S) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) {w : W} (ne : w ≠ r) : ∃ D ∈ C, r ∈ D ∧ w ∉ D := by
  by_contra q; push Not at q
  have wA := q A hA hr
  obtain ⟨c, hc⟩ := kst T P G y hA hr fun D hD hr' => P.ag y D hD A hA w (q D hD hr') wA
  obtain ⟨l, hl⟩ := T.pos y hA
  have h1 := hl w wA
  rw [hc, dotProduct_smul, smul_eq_mul] at h1
  exact ne (T.inj y hA hA hr wA (pos_of_mul_pos_left h1 (hl r hr).le) hc)

include T P G in
/-- near the ray r the space is covered by the cells at r -/
theorem near (y : S) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) (d : EV n) : ∃ N : ℝ, 0 < N ∧ ∃ B ∈ C, r ∈ B ∧ InS (v y) B (N • v y r + d) := by
  obtain ⟨e, e0, he⟩ := small (ι := {B // B ∈ C ∧ r ∉ B}) (fun B => (p y A - p y B.1) ⬝ᵥ v y r) (fun B => (p y A - p y B.1) ⬝ᵥ d) fun B => by
    rw [sub_dotProduct]; have := lt_out T P G y B.2.1 hA hr B.2.2; linarith
  obtain ⟨B, hB, kB⟩ := T.cov y (v y r + e • d)
  have rB : r ∈ B := by
    by_contra q
    have h1 := (he ⟨B, hB, q⟩).1
    have h2 := le_max T P G y hB hA kB
    simp only [sub_dotProduct] at h1
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    linarith
  refine ⟨e⁻¹, inv_pos.2 e0, B, hB, rB, ?_⟩
  have := kB.smul (inv_pos.2 e0).le
  rwa [smul_add, smul_smul, inv_mul_cancel₀ e0.ne', one_smul] at this

include T P G in
theorem rayof (y : S) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) {z : EV n} (h : ∀ D ∈ C, r ∈ D → InS (v y) D z) : ∃ c : ℝ, 0 ≤ c ∧ z = c • v y r := by
  obtain ⟨c, hc⟩ := kst T P G y hA hr fun D hD hr' => P.agr T y hD hA (h D hD hr') (h A hA hr)
  obtain ⟨l, hl⟩ := T.pos y hA
  have h1 := (h A hA hr).dot fun w hw => (hl w hw).le
  rw [hc, dotProduct_smul, smul_eq_mul] at h1
  exact ⟨c, nonneg_of_mul_nonneg_left h1 (hl r hr), hc⟩

end

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}
  (T : TFan F v C) {p : S → Finset W → EV n} (P : PLf F v C p) (G : SC v C p)
  {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} (T' : TFan F v' C') {p' : S → Finset W' → EV n} (P' : PLf F v' C' p') (G' : SC v' C' p')
  {π : Finset W' → Finset W} (R : Rf v C v' C' π)

include T T' P' G' R in
/-- (R9) which old cells contain a new ray is read from the names -/
theorem tabc (y : S) {A : Finset W} (hA : A ∈ C) {w' : W'} (u : Us C' w') (h : InS (v y) A (v' y w')) : ∃ B ∈ C', π B = A ∧ w' ∈ B := by
  obtain ⟨B0, h0, hw⟩ := u
  obtain ⟨N, N0, B, hB, wB, kB⟩ := near T' P' G' y h0 hw (∑ w ∈ A, v y w)
  refine ⟨B, hB, ?_, wB⟩
  have k := R.up hB kB
  obtain ⟨b, b0, bA, e⟩ := h
  have e' : N • v' y w' + ∑ w ∈ A, v y w = ∑ w, (N * b w + if w ∈ A then 1 else 0) • v y w := by
    rw [e, Finset.smul_sum]
    simp only [add_smul, Finset.sum_add_distrib, smul_smul, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [e'] at k
  have s := T.supp y hA (R B hB).1 (fun w => add_nonneg (mul_nonneg N0.le (b0 w)) (by split_ifs <;> norm_num)) (fun w q => by
    by_contra r
    refine q ?_
    rw [not_imp_comm.1 (bA w) r, mul_zero, zero_add, ite_eq_right r]) k
  refine (T.sub_eq y hA (R B hB).1 fun w hw => s w ?_).symm
  have := mul_nonneg N0.le (b0 w)
  rw [ite_eq_left hw]; positivity

include T P G T' P' G' R in
/-- each ray of the old fan is a ray of the new fan, with one name for all y -/
theorem rname [Nonempty S] (hF : FunCls F) {A : Finset W} (hA : A ∈ C) {r : W} (hr : r ∈ A) : ∃ r' : W', Us C' r' ∧ ∃ t ∈ F, (∀ y, 0 < t y) ∧ ∀ y, v' y r' = t y • v y r := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨B, hB, kB⟩ := T'.cov y0 (v y0 r)
  have rπ : r ∈ π B := T.mem_of y0 hA (R B hB).1 hr (R.up hB kB)
  obtain ⟨b, b0, bB, e⟩ := kB
  obtain ⟨w', hw'⟩ : ∃ w', b w' ≠ 0 := by
    by_contra q; push Not at q
    exact ray_ne T y0 hA hr (by rw [e]; exact Finset.sum_eq_zero fun w _ => by rw [q w, zero_smul])
  have wB := bB w' hw'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, v' y0 w' = c • v y0 r := by
    obtain ⟨Φ, _, m, Z, H⟩ := T.cell _ (R B hB).1
    have Q := H.pol y0
    refine Q.kv ⟨r, rπ⟩ _ fun f hf => ?_
    have nn : ∀ u ∈ B, 0 ≤ m y0 f ⬝ᵥ v' y0 u := fun u hu => ((R B hB).2 y0 u hu).dot fun w hw => Q.nn f ⟨w, hw⟩
    have hf : m y0 f ⬝ᵥ v y0 r = 0 := hf
    rw [e, dotProduct_sum] at hf
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
      rw [dotProduct_smul, smul_eq_mul]
      by_cases k : b u = 0
      · rw [k, zero_mul]
      · exact mul_nonneg (b0 u) (nn u (bB u k))).1 hf w' (mem_univ _)
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hw'
  have c0 : 0 ≤ c := by
    obtain ⟨l, hl⟩ := T.pos y0 (R B hB).1
    have h1 := ((R B hB).2 y0 w' wB).dot fun w hw => (hl w hw).le
    rw [hc, dotProduct_smul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_left h1 (hl r rπ)
  have all : ∀ y, ∀ D ∈ C, r ∈ D → InS (v y) D (v' y w') := fun y D hD hr' => by
    obtain ⟨B', hB', e', wB'⟩ := tabc T T' P' G' R y0 hD ⟨B, hB, wB⟩ (by rw [hc]; exact (InS.ray hr').smul c0)
    rw [← e']; exact (R B' hB').2 y w' wB'
  refine ⟨w', ⟨B, hB, wB⟩, fun y => (v' y w' ⬝ᵥ v y r) * (v y r ⬝ᵥ v y r)⁻¹, ?_, ?_⟩
  · exact hF.mul _ (CV.dot hF (T'.xF hB wB) (T.xF hA hr)) _ (hF.inv _ (CV.dot hF (T.xF hA hr) (T.xF hA hr)) fun y q => ray_ne T y hA hr (dotProduct_self_eq_zero.1 q))
  · have key : ∀ y, 0 < (v' y w' ⬝ᵥ v y r) * (v y r ⬝ᵥ v y r)⁻¹ ∧ v' y w' = ((v' y w' ⬝ᵥ v y r) * (v y r ⬝ᵥ v y r)⁻¹) • v y r := fun y => by
      obtain ⟨s, s0, hs⟩ := rayof T P G y hA hr (all y)
      have n0 : v y r ⬝ᵥ v y r ≠ 0 := fun q => ray_ne T y hA hr (dotProduct_self_eq_zero.1 q)
      have e1 : (v' y w' ⬝ᵥ v y r) * (v y r ⬝ᵥ v y r)⁻¹ = s := by rw [hs, smul_dotProduct, smul_eq_mul, mul_assoc, mul_inv_cancel₀ n0, mul_one]
      rw [e1]
      refine ⟨lt_of_le_of_ne s0 ?_, hs⟩
      rintro rfl
      exact ray_ne T' y hB wB (by rw [hs, zero_smul])
    exact ⟨fun y => (key y).1, fun y => (key y).2⟩

end

end PT4.Cg
