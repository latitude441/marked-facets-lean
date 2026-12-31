/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.ImplicitFunction
public import Library.TwoPolygonsJointAll.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S = Basic E H closed. `DS B`: the subset B of S is semialgebraic.

Small explicit functions and explicit functions that are large on one closed set and small on another.
small: `smallFun` on the closed set B; r = 1/(C (1 + |y|^2)^N). ury: r0 <= g on B; k = 2 min(1, max(0, g/r0)) - 1 is 1 on B and -1 where g <= 0; let c be explicit with |c - k| < 1/4; w = c + sqrt(c^2 + n^2), n > 0 explicit: w > 1 on B and w < n^2 where g <= 0. p = L w with L >= v and n <= u/L, n <= 1.

Notes on the statements. No cited theorem; the two inputs are proved in this library.

=== STATEMENTS
* DS, small, small1, ury : Small explicit functions and explicit functions that are large on one closed set and small on another. S = Basic E H closed. `DS B`: the subset B of S is semialgebraic.
-/

/-! # Marked facets exact: small and large

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cx

open PT4.Fp PT4.Jc PT4.Jm

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-! ## Semialgebraic subsets of S -/
/-- a semialgebraic subset of S -/
def DS (B : Set (Basic E H)) : Prop := ∃ P : (s → ℝ) → Prop, Dn P ∧ ∀ y : Basic E H, y ∈ B ↔ P y.1

theorem DS.univ : DS (Set.univ : Set (Basic E H)) := ⟨fun _ => True, Dn.triv _, fun _ => by simp⟩

theorem DS.inter {A B : Set (Basic E H)} : DS A → DS B → DS (A ∩ B) := fun ⟨P, a, b⟩ ⟨Q, c, d⟩ => ⟨_, a.and c, fun y => and_congr (b y) (d y)⟩

theorem DS.le {f g : Basic E H → ℝ} : f ∈ CD (Basic E H) → g ∈ CD (Basic E H) → DS {y | f y ≤ g y} := fun ⟨_, _, a, b⟩ ⟨_, _, c, d⟩ => ⟨_, Dn.le a c, fun y => by rw [b, d]; rfl⟩

theorem cd_rat (q : ℚ) : (fun _ => (q : ℝ)) ∈ CD (Basic E H) := ⟨continuous_const, _, DF.rat q, fun _ => rfl⟩

theorem cd_add {f g : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (hg : g ∈ CD (Basic E H)) : (fun y => f y + g y) ∈ CD (Basic E H) := (cd_fc _).add _ hf _ hg

theorem cd_mul {f g : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (hg : g ∈ CD (Basic E H)) : (fun y => f y * g y) ∈ CD (Basic E H) := (cd_fc _).mul _ hf _ hg

theorem cd_sub {f g : Basic E H → ℝ} : f ∈ CD (Basic E H) → g ∈ CD (Basic E H) → (fun y => f y - g y) ∈ CD (Basic E H) := fun ⟨c, a, a1, a2⟩ ⟨d, b, b1, b2⟩ => ⟨c.sub d, _, a1.sub b1, fun x => by simp only [a2, b2]⟩

theorem cd_inv {f : Basic E H → ℝ} (hf : f ∈ CD (Basic E H)) (h : ∀ y, f y ≠ 0) : (fun y => (f y)⁻¹) ∈ CD (Basic E H) := (cd_fc _).inv _ hf h

theorem cd_abs {f : Basic E H → ℝ} : f ∈ CD (Basic E H) → (fun y => |f y|) ∈ CD (Basic E H) := fun ⟨c, a, a1, a2⟩ => ⟨c.abs, _, a1.abs, fun x => by simp only [a2]⟩

theorem cd_max {f g : Basic E H → ℝ} : f ∈ CD (Basic E H) → g ∈ CD (Basic E H) → (fun y => max (f y) (g y)) ∈ CD (Basic E H) := fun ⟨c, a, a1, a2⟩ ⟨d, b, b1, b2⟩ => ⟨c.max d, _, a1.max b1, fun x => by simp only [a2, b2]⟩

theorem cd_min {f g : Basic E H → ℝ} : f ∈ CD (Basic E H) → g ∈ CD (Basic E H) → (fun y => min (f y) (g y)) ∈ CD (Basic E H) := fun ⟨c, a, a1, a2⟩ ⟨d, b, b1, b2⟩ => ⟨c.min d, _, a1.min b1, fun x => by simp only [a2, b2]⟩

theorem cd_sum {ι : Type} (T : Finset ι) {f : ι → Basic E H → ℝ} (h : ∀ i ∈ T, f i ∈ CD (Basic E H)) : (fun y => ∑ i ∈ T, f i y) ∈ CD (Basic E H) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using cd_rat (E := E) (H := H) 0
  | insert i T hi ih => simp only [Finset.sum_insert hi]; exact cd_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cd_mins (T : Finset ℕ) {f : ℕ → Basic E H → ℝ} (h : ∀ i ∈ T, f i ∈ CD (Basic E H)) : ∃ g ∈ CD (Basic E H), ∀ y, (∀ i ∈ T, g y ≤ f i y) ∧ ((∀ i ∈ T, 0 < f i y) → 0 < g y) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨_, cd_rat 1, fun y => ⟨by simp, fun _ => by norm_num⟩⟩
  | insert i T hi ih =>
    obtain ⟨g, g1, g2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨_, cd_min (h i (Finset.mem_insert_self _ _)) g1, fun y => ⟨fun j hj => ?_, fun a => lt_min (a i (Finset.mem_insert_self _ _)) ((g2 y).2 fun j hj => a j (Finset.mem_insert_of_mem hj))⟩⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans ((g2 y).1 j hj)

/-! ## Small functions -/
theorem reg_pow {f : Basic E H → ℝ} (hf : Reg E H f) (n : ℕ) : Reg E H fun y => f y ^ n := by
  induction n with
  | zero => simpa using Reg.const (E := E) (H := H) 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem small [Fintype s] (cl : IsClosed (Basic E H)) {G : (s ⊕ Unit → ℝ) → Prop} (hG : Dn G) {B : Set (Basic E H)} (cB : IsClosed B) (dB : DS B)
    (loc : ∀ y0 ∈ B, ∃ e0 : ℝ, 0 < e0 ∧ ∀ᶠ y : Basic E H in 𝓝 y0, ∀ e : ℝ, 0 < e → e < e0 → G (Sum.elim y.1 fun _ => e)) :
    ∃ r : Basic E H → ℝ, Expl E H r ∧ (∀ y, 0 < r y ∧ r y ≤ 1) ∧ ∀ y ∈ B, ∀ e : ℝ, 0 < e → e ≤ r y → G (Sum.elim y.1 fun _ => e) := by
  obtain ⟨P, dP, hP⟩ := dB
  have cl' : IsClosed (Subtype.val '' B) := cl.isClosedEmbedding_subtypeVal.isClosedMap _ cB
  have sB : SAlg (Subtype.val '' B) := dn_to (((basic_dn E H).and dP).congr fun y => ⟨fun ⟨y', h, e⟩ => e ▸ ⟨y'.2, (hP y').1 h⟩, fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, (hP _).2 h2, rfl⟩⟩)
  obtain ⟨C, N, C0, N0, h⟩ := PT4.Jl.smallFun s _ cl' sB {z | G z} (dn_to hG) (by
    rintro _ ⟨y0, h0, rfl⟩
    obtain ⟨e0, e1, e2⟩ := loc y0 h0
    rw [nhds_subtype_eq_comap] at e2
    obtain ⟨U, U1, U2⟩ := mem_comap.1 e2
    refine ⟨U, U1, e0, e1, ?_⟩
    rintro _ ⟨hy, y, -, rfl⟩ e a b
    exact U2 (show y ∈ Subtype.val ⁻¹' U from hy) e a b)
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast C0
  have b1 : ∀ y : Basic E H, 1 ≤ 1 + ∑ i, y.1 i ^ 2 := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have b2 : ∀ y : Basic E H, 1 ≤ (C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N := fun y => one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ (b1 y))
  refine ⟨fun y => 1 / (C * (1 + ∑ i, y.1 i ^ 2) ^ N), .reg (Reg.div ?_ ?_ fun y => by have := b2 y; linarith), fun y => ⟨by have := b2 y; positivity, by rw [div_le_one (by have := b2 y; linarith)]; exact b2 y⟩, fun y hy e a b => h y.1 ⟨y, hy, rfl⟩ e a b⟩
  · simpa using Reg.const (E := E) (H := H) 1
  · have h1 : Reg E H fun y => 1 + ∑ i, y.1 i ^ 2 := by simpa using (Reg.const (E := E) (H := H) 1).add (Reg.sum Finset.univ fun i => reg_pow (Reg.coord i) 2)
    simpa using (Reg.const (E := E) (H := H) C).mul (reg_pow h1 N)

theorem small1 [Fintype s] (cl : IsClosed (Basic E H)) {g : Basic E H → ℝ} (hg : g ∈ CD (Basic E H)) {B : Set (Basic E H)} (cB : IsClosed B) (dB : DS B) (pos : ∀ y ∈ B, 0 < g y) :
    ∃ r : Basic E H → ℝ, Expl E H r ∧ (∀ y, 0 < r y ∧ r y ≤ 1) ∧ ∀ y ∈ B, r y ≤ g y := by
  obtain ⟨gc, g', g1, g2⟩ := hg
  obtain ⟨r, r1, r2, r3⟩ := small cl (G := fun z => z (.inr ()) ≤ g' fun i => z (.inl i)) (Dn.le (DF.crd _) (g1.sub' Sum.inl)) cB dB (fun y0 h0 => by
    have p := pos y0 h0
    refine ⟨g y0 / 2, by linarith, ?_⟩
    filter_upwards [gc.continuousAt.eventually_const_lt (show g y0 / 2 < g y0 by linarith)] with y hy e e0 e1
    show e ≤ g' y.1
    rw [g2]; linarith)
  exact ⟨r, r1, r2, fun y hy => by have := r3 y hy (r y) (r2 y).1 le_rfl; exact this.trans_eq (g2 y)⟩

/-- **LARGE ON B, SMALL WHERE g <= 0** -/
theorem ury [Fintype s] (cl : IsClosed (Basic E H)) {g u v : Basic E H → ℝ} (hg : g ∈ CD (Basic E H)) (hu : u ∈ CD (Basic E H)) (hv : v ∈ CD (Basic E H)) (u0 : ∀ y, 0 < u y) {B : Set (Basic E H)} (cB : IsClosed B) (dB : DS B) (pos : ∀ y ∈ B, 0 < g y) :
    ∃ p : Basic E H → ℝ, Expl E H p ∧ (∀ y, 0 < p y) ∧ (∀ y, g y ≤ 0 → p y < u y) ∧ ∀ y ∈ B, v y < p y := by
  obtain ⟨r, r1, r2, r3⟩ := small1 cl hg cB dB pos
  have rc : r ∈ CD (Basic E H) := expl_cd r1
  have r0 : ∀ y, r y ≠ 0 := fun y => (r2 y).1.ne'
  -- the function k
  let k : Basic E H → ℝ := fun y => (2 : ℚ) * min ((1 : ℚ) : ℝ) (max ((0 : ℚ) : ℝ) (g y * (r y)⁻¹)) + (-1 : ℚ)
  have kc : k ∈ CD (Basic E H) := cd_add (cd_mul (cd_rat 2) (cd_min (cd_rat 1) (cd_max (cd_rat 0) (cd_mul hg (cd_inv rc r0))))) (cd_rat (-1))
  have kB : ∀ y ∈ B, k y = 1 := fun y hy => by
    have : 1 ≤ g y * (r y)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ (r2 y).1, one_mul]; exact r3 y hy
    simp only [k, Rat.cast_one, Rat.cast_zero]
    rw [max_eq_right (by linarith), min_eq_left this]; norm_num
  have kA : ∀ y, g y ≤ 0 → k y = -1 := fun y hy => by
    have : g y * (r y)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy (inv_nonneg.2 (r2 y).1.le)
    simp only [k, Rat.cast_one, Rat.cast_zero]
    rw [max_eq_left this, min_eq_right zero_le_one]; norm_num
  have k1 : ∀ y, |k y| ≤ 1 := fun y => by
    simp only [k, Rat.cast_one, Rat.cast_zero]
    have h1 : 0 ≤ min 1 (max 0 (g y * (r y)⁻¹)) := le_min zero_le_one (le_max_left _ _)
    have h2 : min 1 (max 0 (g y * (r y)⁻¹)) ≤ 1 := min_le_left _ _
    rw [abs_le]; push_cast; constructor <;> linarith
  obtain ⟨kc1, k', k2, k3⟩ := id kc
  obtain ⟨c, c1, c2⟩ := PT4.Jx.approx s E H cl k kc1 k1 (grf_to (basic_dn E H) k2 k3) (1 / 4) (by norm_num)
  -- the size L
  have cu : IsClosed (Set.univ : Set (Basic E H)) := isClosed_univ
  obtain ⟨l, l1, l2, l3⟩ := small1 cl (g := fun y => (((1 : ℚ) : ℝ) + |v y|)⁻¹) (cd_inv (cd_add (cd_rat 1) (cd_abs hv)) fun y => by have := abs_nonneg (v y); push_cast; positivity) cu DS.univ (fun y _ => by have := abs_nonneg (v y); push_cast; positivity)
  obtain ⟨n, n1, n2, n3⟩ := small1 cl (g := fun y => u y * l y) (cd_mul hu (expl_cd l1)) cu DS.univ (fun y _ => mul_pos (u0 y) (l2 y).1)
  have q0 : ∀ y, 0 < c y * c y + n y * n y := fun y => by have := (n2 y).1; nlinarith [mul_self_nonneg (c y), mul_pos this this]
  have l0 : ∀ y, l y ≠ 0 := fun y => (l2 y).1.ne'
  let w : Basic E H → ℝ := fun y => c y + Real.sqrt (c y * c y + n y * n y)
  have sq : ∀ y, |c y| < Real.sqrt (c y * c y + n y * n y) := fun y => by
    refine Real.lt_sqrt_of_sq_lt ?_
    have := mul_pos (n2 y).1 (n2 y).1
    rw [sq_abs]; nlinarith
  have w0 : ∀ y, 0 < w y := fun y => by have := neg_abs_le (c y); have := sq y; simp only [w]; linarith
  refine ⟨fun y => (l y)⁻¹ * w y, .mul (.inv l1 l0) (.add c1 (.sqrt (.add (.mul c1 c1) (.mul n1 n1)) q0)), fun y => mul_pos (inv_pos.2 (l2 y).1) (w0 y), fun y hy => ?_, fun y hy => ?_⟩
  · have a1 := abs_lt.1 (c2 y)
    rw [kA y hy] at a1
    have a2 := sq y
    have a3 : |c y| = -c y := abs_of_neg (by linarith)
    have a4 := Real.mul_self_sqrt (q0 y).le
    set z := Real.sqrt (c y * c y + n y * n y)
    have a5 : w y * (z - c y) = n y * n y := by simp only [w]; linear_combination a4
    have a6 : 1 < z - c y := by linarith
    have a7 : w y < n y * n y := by nlinarith [w0 y]
    have a8 := n3 y trivial
    have a9 : n y * n y ≤ n y := mul_le_of_le_one_left (n2 y).1.le (n2 y).2
    rw [inv_mul_lt_iff₀ (l2 y).1]; linarith [mul_comm (u y) (l y)]
  · have a1 := abs_lt.1 (c2 y)
    rw [kB y hy] at a1
    have a2 := sq y
    have a3 := le_abs_self (c y)
    have a4 : 1 < w y := by simp only [w]; linarith
    have a5 := l3 y trivial
    have a6 : 0 < 1 + |v y| := by have := abs_nonneg (v y); linarith
    have a7 : 1 + |v y| ≤ (l y)⁻¹ := by
      simp only [Rat.cast_one] at a5
      rw [← inv_inv (1 + |v y|)]; exact inv_anti₀ (l2 y).1 a5
    have a8 := le_abs_self (v y)
    have a9 : (l y)⁻¹ < (l y)⁻¹ * w y := lt_mul_of_one_lt_right (inv_pos.2 (l2 y).1) a4
    linarith

end PT4.Cx
