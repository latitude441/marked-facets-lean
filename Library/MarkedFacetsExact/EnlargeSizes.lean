/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.RayNames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Three thresholds in the function class.
`ins_thr`: q = a sum of positive multiples of the facet normals tested against m' = m + th |m| Lam: |m'| <= R (m' . q) with R = 1 + sum (1 + |l_f|^2)/(l_f . q), and |m| <= 2 |m'|; so m . (q + gam w) >= |m|/(2R) - th |m| |Lam . (q + gam w)|, and th small wins. `pos_thr`: take x = N Lam - mu with N so large that x . z_i <= N - m0 for all i, where m0 > 0 is below all mu . z_i, i active; the two conditions on u give mu . u >= m0 - th (N |Lam| + 2 |x|) > 0.

Notes on the statements. |x| is the Euclidean length `len`. It is not used as a function of the class; only the bounds |x| <= 1 + x . x and |x . z| <= |x| |z| are used.

=== STATEMENTS
* `comb`: finitely many thresholds have a common one.
* `ins_thr`: let q(y) be an inner point of the cone over x(y) (a family with one table), Lam, w in the class, gam >= 0 in the class. There is th0 > 0 in the class such that for 0 <= th <= th0 and m != 0: if m + th |m| Lam >= 0 on the x_v and at w, then m . (q + gam w) > 0.
* `pos_thr`: let z_i be finitely many points with Lam . z_i = 1 (active) or < 1, mu > 0 at the active ones. There is th0 > 0 in the class such that for 0 <= th <= th0: if Lam . u >= 1 - th |Lam| and for each x some i has u . x <= z_i . x + 2 th |x|, then mu . u > 0.
* `len_sum`: the length of a sum with coefficients >= 0
-/

/-! # Marked facets exact: enlarge sizes

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

section

variable {n : ℕ}

theorem dot_nn (x : EV n) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem len_sq (x : EV n) : len x * len x = x ⬝ᵥ x := Real.mul_self_sqrt (dot_nn x)

theorem len_pos {x : EV n} (h : x ≠ 0) : 0 < len x := Real.sqrt_pos.2 (lt_of_le_of_ne (dot_nn x) fun q => h (dotProduct_self_eq_zero.1 q.symm))

theorem cs (x z : EV n) : |x ⬝ᵥ z| ≤ len x * len z := by
  have h1 : (x ⬝ᵥ z) ^ 2 ≤ (x ⬝ᵥ x) * (z ⬝ᵥ z) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) x z
    simpa only [dotProduct, ← pow_two] using this
  rw [len, len, ← Real.sqrt_mul (dot_nn x), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1

theorem len_le (x : EV n) : len x ≤ 1 + x ⬝ᵥ x := by
  have := len_sq x; nlinarith [sq_nonneg (len x - 1), len_nn x]

theorem len_neg (x : EV n) : len (-x) = len x := by rw [len, len, neg_dotProduct_neg]

/-- the length of a sum with coefficients >= 0 -/
theorem len_sum {ι : Type} [Fintype ι] {a : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (x : ι → EV n) : len (∑ i, a i • x i) ≤ ∑ i, a i * (1 + x i ⬝ᵥ x i) := by
  have s0 : 0 ≤ ∑ i, a i * (1 + x i ⬝ᵥ x i) := Finset.sum_nonneg fun i _ => mul_nonneg (a0 i) (by linarith [dot_nn (x i)])
  rcases (len_nn (∑ i, a i • x i)).eq_or_lt with h | h
  · rw [← h]; exact s0
  refine le_of_mul_le_mul_right ?_ h
  rw [len_sq, Finset.sum_mul, sum_dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dot_len _ _)) (a0 i)

end

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

theorem cls_abs1 (hF : FunCls F) {b : S → ℝ} (h : b ∈ F) : ∃ e ∈ F, (∀ y, 0 < e y) ∧ ∀ y, e y * |b y| ≤ 1 := by
  obtain ⟨e, h1, h2, h3⟩ := small_F hF (ι := Unit) (a := fun _ _ => 1) (b := fun _ => b) (fun _ => cls_one hF) (fun _ => h) fun _ _ => one_pos
  exact ⟨e, h1, h2, h3 ()⟩

/-- finitely many thresholds have a common one -/
theorem comb (hF : FunCls F) {ι : Type} [Fintype ι] {Θ : ι → S → ℝ → Prop} (h : ∀ i, ∃ θ₀ ∈ F, (∀ y, 0 < θ₀ y) ∧ ∀ y θ, 0 ≤ θ → θ ≤ θ₀ y → Θ i y θ) : ∃ θ₀ ∈ F, (∀ y, 0 < θ₀ y) ∧ ∀ i y θ, 0 ≤ θ → θ ≤ θ₀ y → Θ i y θ := by
  choose t t1 t2 t3 using h
  obtain ⟨e, e1, e2, e3⟩ := small_F hF (a := t) (b := fun _ _ => 1) t1 (fun _ => cls_one hF) t2
  exact ⟨e, e1, e2, fun i y θ h0 h1 => t3 i y θ h0 (h1.trans (by have := e3 i y; rwa [abs_one, mul_one] at this))⟩

/-- INNER POINTS STAY INNER POINTS: a threshold in the class. If m + theta |m| Lam is >= 0 on the cone over x and at w, then m > 0 at q + gam w -/
theorem ins_thr (hF : FunCls F) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV n} {l : S → Φ → EV n} {Z : Φ → V → Prop} (Q : Fam F x l Z) {Λ q w : S → EV n} {γ : S → ℝ} (ΛF : CV F Λ) (qF : CV F q) (wF : CV F w) (γF : γ ∈ F) (γ0 : ∀ y, 0 ≤ γ y) (h : ∀ y, Ins (x y) (q y)) :
    ∃ θ₀ ∈ F, (∀ y, 0 < θ₀ y) ∧ ∀ y θ m, 0 ≤ θ → θ ≤ θ₀ y → m ≠ 0 → (∀ v, 0 ≤ (m + (θ * len m) • Λ y) ⬝ᵥ x y v) → 0 ≤ (m + (θ * len m) • Λ y) ⬝ᵥ w y → 0 < m ⬝ᵥ (q y + γ y • w y) := by
  have lq : ∀ y f, 0 < l y f ⬝ᵥ q y := fun y f => h y (l y f) (fun k => by obtain ⟨v, hv⟩ := (Q.pol y).nz f; rw [k, zero_dotProduct] at hv; exact lt_irrefl _ hv) fun v => (Q.pol y).nn f v
  let R : S → ℝ := fun y => 1 + ∑ f, (1 + l y f ⬝ᵥ l y f) * (l y f ⬝ᵥ q y)⁻¹
  have t0 : ∀ y f, 0 ≤ (1 + l y f ⬝ᵥ l y f) * (l y f ⬝ᵥ q y)⁻¹ := fun y f => mul_nonneg (by linarith [dot_nn (l y f)]) (inv_pos.2 (lq y f)).le
  have R1 : ∀ y, 1 ≤ R y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun f _ => t0 y f)
  have Rf : ∀ y f, 1 + l y f ⬝ᵥ l y f ≤ R y * (l y f ⬝ᵥ q y) := fun y f => by
    have h1 : (1 + l y f ⬝ᵥ l y f) * (l y f ⬝ᵥ q y)⁻¹ ≤ R y := (Finset.single_le_sum (f := fun f => (1 + l y f ⬝ᵥ l y f) * (l y f ⬝ᵥ q y)⁻¹) (fun f _ => t0 y f) (mem_univ f)).trans (by show _ ≤ 1 + _; linarith)
    have := mul_le_mul_of_nonneg_right h1 (lq y f).le
    rwa [inv_mul_cancel_right₀ (lq y f).ne'] at this
  have RF : R ∈ F := hF.add _ (cls_one hF) _ (cls_sum hF _ _ fun f _ => hF.mul _ (hF.add _ (cls_one hF) _ (CV.dot hF (Q.lr f) (Q.lr f))) _ (hF.inv _ (CV.dot hF (Q.lr f) qF) fun y => (lq y f).ne'))
  have c2 : (fun _ : S => (2 : ℝ)) ∈ F := by simpa using cls_nat hF 2
  have c4 : (fun _ : S => (4 : ℝ)) ∈ F := by simpa using cls_nat hF 4
  let B : S → ℝ := fun y => Λ y ⬝ᵥ q y + γ y * (Λ y ⬝ᵥ w y)
  obtain ⟨e1, f1, p1, h1⟩ := cls_abs1 hF (hF.mul _ c2 _ (hF.add _ (cls_one hF) _ (CV.dot hF ΛF ΛF)))
  obtain ⟨e2, f2, p2, h2⟩ := cls_abs1 hF (hF.mul _ c4 _ (hF.mul _ RF _ (hF.add _ (CV.dot hF ΛF qF) _ (hF.mul _ γF _ (CV.dot hF ΛF wF)))))
  obtain ⟨d, dF, d0, hd⟩ := small_2 hF f1 f2 p1 p2
  refine ⟨d, dF, d0, fun y θ m θ0 θd m0 hx hw => ?_⟩
  have lm := len_pos m0
  set m' := m + (θ * len m) • Λ y with em
  obtain ⟨c, c0, hc⟩ := pol_dual (Q.pol y) hx
  -- m' is large at q
  have k1 : len m' ≤ R y * (m' ⬝ᵥ q y) := by
    rw [hc]; refine (len_sum c0 _).trans ?_
    rw [sum_dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun f _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (Rf y f) (c0 f)
    linarith
  -- m' is not much shorter than m
  have a1 : θ * (2 * (1 + Λ y ⬝ᵥ Λ y)) ≤ 1 := by
    have p : 0 ≤ 2 * (1 + Λ y ⬝ᵥ Λ y) := by linarith [dot_nn (Λ y)]
    have := h1 y
    rw [abs_of_nonneg p] at this
    exact (mul_le_mul_of_nonneg_right (θd.trans (hd y).1) p).trans this
  have k2 : len m ≤ 2 * len m' := by
    have e1 : m = m' - (θ * len m) • Λ y := by rw [em, add_sub_cancel_right]
    have e2 : len m * len m = m ⬝ᵥ m' - (θ * len m) * (m ⬝ᵥ Λ y) := by
      rw [len_sq]; exact (congrArg (m ⬝ᵥ ·) e1).trans (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul])
    have e3 := (le_abs_self _).trans (cs m m')
    have e4 := (neg_abs_le _).trans' (neg_le_neg (cs m (Λ y)))
    have e5 : θ * len (Λ y) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (len_le (Λ y)) θ0; linarith
    have e6 : θ * len m * -(m ⬝ᵥ Λ y) ≤ θ * len m * (len m * len (Λ y)) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg θ0 lm.le)
    have e7 : θ * len m * (len m * len (Λ y)) ≤ len m * len m * (1 / 2) := by
      have := mul_le_mul_of_nonneg_left e5 (mul_nonneg lm.le lm.le); linarith
    have e8 : len m * len m ≤ len m * (2 * len m') := by linarith
    exact le_of_mul_le_mul_left e8 lm
  -- the end
  have a2 : R y * (θ * |B y|) ≤ 1 / 4 := by
    have := h2 y
    have r0 := R1 y
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by linarith : 0 < R y)] at this
    have q := mul_le_mul_of_nonneg_right (θd.trans (hd y).2) (show 0 ≤ 4 * (R y * |B y|) from by positivity)
    have : e2 y * (4 * (R y * |B y|)) ≤ 1 := this
    linarith
  have r0 := R1 y
  have e1 : m ⬝ᵥ (q y + γ y • w y) = m' ⬝ᵥ q y + γ y * (m' ⬝ᵥ w y) - θ * len m * B y := by
    simp only [em, B, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have e2 := mul_nonneg (γ0 y) hw
  have e3 : θ * len m * B y ≤ len m * (θ * |B y|) := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (B y)) (mul_nonneg θ0 lm.le); linarith
  have e4 : len m * (R y * (θ * |B y|)) ≤ len m * (1 / 4) := mul_le_mul_of_nonneg_left a2 lm.le
  have e5 : 0 < R y * (m ⬝ᵥ (q y + γ y • w y)) := by
    rw [e1]
    have h5 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ R y)
    have h6 := mul_nonneg (by linarith : 0 ≤ R y) e2
    nlinarith
  exact pos_of_mul_pos_right e5 (by linarith)

/-- A POSITIVE FORM STAYS POSITIVE: a threshold in the class. The points z_i with Lam = 1 are active. If u is almost in the hull of the points z_i and almost in the plane Lam = 1, then mu > 0 at u -/
theorem pos_thr (hF : FunCls F) {I : Type} [Fintype I] {z : I → S → EV n} {act : I → Prop} {Λ μ : S → EV n} (zF : ∀ i, CV F (z i)) (ΛF : CV F Λ) (μF : CV F μ) (h1 : ∀ i, act i → ∀ y, Λ y ⬝ᵥ z i y = 1) (h2 : ∀ i, ¬ act i → ∀ y, Λ y ⬝ᵥ z i y < 1) (h3 : ∀ i, act i → ∀ y, 0 < μ y ⬝ᵥ z i y) :
    ∃ θ₀ ∈ F, (∀ y, 0 < θ₀ y) ∧ ∀ y θ u, 0 ≤ θ → θ ≤ θ₀ y → 1 - θ * len (Λ y) ≤ Λ y ⬝ᵥ u → (∀ x, ∃ i, u ⬝ᵥ x ≤ z i y ⬝ᵥ x + 2 * θ * len x) → 0 < μ y ⬝ᵥ u := by
  classical
  obtain ⟨m, mF, m0, hm⟩ := small_F' hF act (a := fun i y => μ y ⬝ᵥ z i y) (b := fun _ _ => 1) (fun i _ => CV.dot hF μF (zF i)) (fun _ _ => cls_one hF) h3
  obtain ⟨N, NF, N0, hN⟩ := big hF (ι := {i // ¬ act i}) (a := fun y i => μ y ⬝ᵥ z i.1 y - m y) (b := fun y i => 1 - Λ y ⬝ᵥ z i.1 y) (fun i => cls_sub hF (CV.dot hF μF (zF i.1)) mF) (fun i => cls_sub hF (cls_one hF) (CV.dot hF ΛF (zF i.1))) fun y i => by have := h2 i.1 i.2 y; linarith
  let X : S → EV n := fun y => N y • Λ y - μ y
  have XF : CV F X := CV.sub hF (CV.smul hF NF ΛF) μF
  have c2 : (fun _ : S => (2 : ℝ)) ∈ F := by simpa using cls_nat hF 2
  let b : S → ℝ := fun y => 2 * (N y * (1 + Λ y ⬝ᵥ Λ y) + 2 * (1 + X y ⬝ᵥ X y))
  have bF : b ∈ F := hF.mul _ c2 _ (hF.add _ (hF.mul _ NF _ (hF.add _ (cls_one hF) _ (CV.dot hF ΛF ΛF))) _ (hF.mul _ c2 _ (hF.add _ (cls_one hF) _ (CV.dot hF XF XF))))
  obtain ⟨d, dF, d0, hd⟩ := small_F hF (ι := Unit) (a := fun _ => m) (b := fun _ => b) (fun _ => mF) (fun _ => bF) fun _ => m0
  refine ⟨d, dF, d0, fun y θ u θ0 θd hu h => ?_⟩
  obtain ⟨i, hi⟩ := h (X y)
  have b0 : 0 ≤ b y := by
    have := dot_nn (Λ y); have := dot_nn (X y); have := N0 y; show 0 ≤ 2 * _; positivity
  have a1 : θ * b y ≤ m y := by
    have := hd () y; rw [abs_of_nonneg b0] at this
    exact (mul_le_mul_of_nonneg_right θd b0).trans this
  have a2 : z i y ⬝ᵥ X y ≤ N y - m y := by
    have e : z i y ⬝ᵥ X y = N y * (Λ y ⬝ᵥ z i y) - μ y ⬝ᵥ z i y := by simp only [X, dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [dotProduct_comm, dotProduct_comm (z i y)]
    rw [e]
    by_cases k : act i
    · have := hm i k y
      rw [abs_one, mul_one] at this
      rw [h1 i k y]; linarith
    · have := hN y ⟨i, k⟩
      dsimp only at this; linarith
  have a3 : u ⬝ᵥ X y = N y * (Λ y ⬝ᵥ u) - μ y ⬝ᵥ u := by simp only [X, dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [dotProduct_comm, dotProduct_comm u]
  have a4 := mul_le_mul_of_nonneg_left hu (N0 y).le
  have a5 := mul_le_mul_of_nonneg_left (len_le (Λ y)) (mul_nonneg θ0 (N0 y).le)
  have a6 := mul_le_mul_of_nonneg_left (len_le (X y)) θ0
  have a7 : θ * b y = 2 * (θ * N y * (1 + Λ y ⬝ᵥ Λ y) + 2 * (θ * (1 + X y ⬝ᵥ X y))) := by simp only [b]; ring
  have := m0 y
  nlinarith

end

end PT4.Cg
