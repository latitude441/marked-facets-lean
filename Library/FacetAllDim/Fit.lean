/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Win
public import Library.FacetAllDim.End
public import Library.FacetAllDim.LayDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
D12, first part, (6.1): the local picture on KK_r is put into the window of a base host.

Local coordinates (x,z), coordinates of the host b + N x, k + N z. `S5` is the substitution e(x,z) -> N^2 e((x' - b)/N, (z' - k)/N) on F5, and `SF` is N^2 times the substitution on FF. So the form of the cell (b + N x, k + N z) at S, composed with SF, is N^2 times the form of the cell (x,z) at S (`cell_SF`); the same for the forms of all points (`bp_SF`). CHOICE (`choose`). A cap with positive coefficients at X and Z is positive at all levels outside a square |x|, |z| <= R0. Take R in N larger than this, than all |x|, |z| of the finite lists, and with R^2 > X, Z. Then N = a common denominator of the rows times a large number, so that N^2 (X - x^2) > 1/4 for the points of the list. The size of the window is q = N R. HULLS (`hull`). Let |p| < q - 1 and p^2 + 1/4 < P < q^2. Let j be the integral part of p. The chord of the parabola over [j,j+1] is at p at most p^2 + 1/4, the chord over [-q,q] is at the height q^2. So (p,P) is a convex combination of the four points of the parabola over j, j+1, -q, q, with positive weights at j, -q, q. All these are columns of the host. So the form of an inner point is a convex combination of the forms of cells of the window; each side is >= 0 at them and is 0 at two columns only, each cap is positive at them.

5. The substitution x = (x' - b)/N, z = (z' - k)/N, N a multiple of all denominators of the rows and large. An inner point is a convex combination of points of the parabola over the columns j, j+1, -q, q of the window when N^2 (X - x^2) > 1/4; so all base vectors are positive there. Order of recovery without the form of q0: linking and steep caps from cells; pins from sides and steep caps; first caps from their pins.

(6.1) FROM KK TO POLYGONS. Apply (x,X,z,Z,s) -> (la x, la^2 X, la z, la^2 Z, s), la > 0 large. KK_r, fibre points and levels are kept, and all signs. Let Xi, Ze be the scaled columns and rows of all chosen cells and pins (x for type 1, z for type 2, both for fibre pins and rim cells). Take the host of Section 2 for Xi, Ze and a number H, and move everything by the bijection of (5.9) in both factors, 0 to k and 0 to b. The points of KK_r at which some element of C2 is <= 0 have bounded (x,X,z,Z), since al, be > 0 and s is bounded. So with H large, chosen after la and before k, b, N, M: (C1) holds; and each chosen point y has a pair ((x,X),(z,Z)) = (p,p') with p a convex combination of vertices (x,x^2) of A with |x-k| < H and p' one of vertices of B with |z-b| < H. [A contains each (x,X) with |x-k| < H that is more than 1/4 above the parabola and below a height that tends to infinity with k and N-k. The non-fibre coordinates (x,X), X > x^2, of the finitely many chosen points are more than 1/4 above it for la large.] A cap of C_T is a function of p plus a function of p', both affine. So by (B1) all caps of C_T are positive at all chosen points. So all chosen points are in Q(C), C = C_T + C2.

Notes on the statements. `Fit` is a list of the facts used later: the base B is good (`Base.Good`), distinct vectors, its forms are the forms of the cells (co t, ro c), (C1) for SF o L, the caps of B are > 0 at the cells of the window, the prescribed columns and rows are there, and each point of the list alpha is an inner point of the hulls.

=== STATEMENTS
* Fit, SHul, fit : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK.
-/

/-! # Facet all dim: fit

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module

namespace PT4.Dim

open Flo (Pt ev ev_apply)

open Lay (fib cellF cellF_apply ev_fib)

/-! ## The substitution -/
/-- e(x,z) ↦ N² e((x' - b)/N, (z' - k)/N) -/
noncomputable def S5 (N b k : ℝ) (hN : N ≠ 0) : F5 ≃ₗ[ℝ] F5 where
  toFun e := ![N ^ 2 * e 0 - N * b * e 1 + b ^ 2 * e 2 - N * k * e 3 + k ^ 2 * e 4, N * e 1 - 2 * b * e 2, e 2, N * e 3 - 2 * k * e 4, e 4]
  map_add' e f := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c e := by funext i; fin_cases i <;> simp <;> ring
  invFun e := ![(e 0 + b * e 1 + b ^ 2 * e 2 + k * e 3 + k ^ 2 * e 4) / N ^ 2, (e 1 + 2 * b * e 2) / N, e 2, (e 3 + 2 * k * e 4) / N, e 4]
  left_inv e := by funext i; fin_cases i <;> simp <;> field_simp <;> ring
  right_inv e := by funext i; fin_cases i <;> simp <;> field_simp <;> ring

theorem S5_apply (N b k : ℝ) (hN : N ≠ 0) (e : F5) :
    S5 N b k hN e = ![N ^ 2 * e 0 - N * b * e 1 + b ^ 2 * e 2 - N * k * e 3 + k ^ 2 * e 4, N * e 1 - 2 * b * e 2, e 2, N * e 3 - 2 * k * e 4, e 4] := rfl

noncomputable def SF {r : ℕ} (N b k : ℝ) (hN : N ≠ 0) : FF r ≃ₗ[ℝ] FF r := (S5 N b k hN).prodCongr (LinearEquiv.smulOfNeZero ℝ (Fin r → ℝ) (N ^ 2) (pow_ne_zero 2 hN))

theorem SF_apply {r : ℕ} (N b k : ℝ) (hN : N ≠ 0) (w : FF r) : SF N b k hN w = (S5 N b k hN w.1, N ^ 2 • w.2) := rfl

/-- the point y in the coordinates of the host -/
def bp {r : ℕ} (N b k : ℝ) (y : Pt r) : Pt r :=
  (![b + N * y.1 0, b ^ 2 + 2 * b * N * y.1 0 + N ^ 2 * y.1 1, k + N * y.1 2, k ^ 2 + 2 * k * N * y.1 2 + N ^ 2 * y.1 3], y.2)

theorem bp_SF {r : ℕ} {N b k : ℝ} (hN : N ≠ 0) (y : Pt r) (w : FF r) : ev (bp N b k y) (SF N b k hN w) = N ^ 2 * ev y w := by
  rw [ev_apply, ev_apply, SF_apply]
  have : ∑ j, y.2 j * (N ^ 2 • w.2) j = N ^ 2 * ∑ j, y.2 j * w.2 j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [bp, this, S5_apply]
  simp
  ring

theorem bp_fib {r : ℕ} (N b k x z : ℝ) (S : Finset (Fin r)) : bp N b k (fib x z S) = fib (b + N * x) (k + N * z) S := by
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> simp [bp, fib] <;> ring

theorem cell_SF {r : ℕ} {N b k : ℝ} (hN : N ≠ 0) (x z : ℝ) (S : Finset (Fin r)) (w : FF r) :
    TL (cellF (b + N * x) (k + N * z)) S (SF N b k hN w) = N ^ 2 * ev (fib x z S) w := by
  rw [← ev_fib, ← bp_fib, bp_SF]

/-! ## Hulls -/
/-- (p,P) is a convex combination of points of the parabola over the values co t - b, |co t - b| ≤ q -/
def Hul {n : ℕ} (co : ZMod n → ℝ) (b q p P : ℝ) : Prop :=
  ∃ (t : Fin 4 → ZMod n) (w : Fin 4 → ℝ), (∀ i, |co (t i) - b| ≤ q) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * co (t i) = p ∧ ∑ i, w i * co (t i) ^ 2 = P

/-- the same with positive weights at three different columns -/
def SHul {n : ℕ} (co : ZMod n → ℝ) (b q p P : ℝ) : Prop :=
  ∃ (t : Fin 4 → ZMod n) (w : Fin 4 → ℝ), (∀ i, |co (t i) - b| ≤ q) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * co (t i) = p ∧ ∑ i, w i * co (t i) ^ 2 = P ∧
    0 < w 0 ∧ 0 < w 2 ∧ 0 < w 3 ∧ t 0 ≠ t 2 ∧ t 0 ≠ t 3 ∧ t 2 ≠ t 3

theorem SHul.hul {n : ℕ} {co : ZMod n → ℝ} {b q p P : ℝ} (h : SHul co b q p P) : Hul co b q p P := by
  obtain ⟨t, w, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨t, w, h1, h2, h3, h4, h5⟩

theorem hul_cell {n : ℕ} {co : ZMod n → ℝ} {b q p : ℝ} {t : ZMod n} (h : co t = p) (hq : |co t - b| ≤ q) : Hul co b q p (p ^ 2) :=
  ⟨fun _ => t, ![1, 0, 0, 0], fun _ => hq, fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, h], by simp [Fin.sum_univ_four, h]⟩

theorem hull {n : ℕ} {co : ZMod n → ℝ} {b : ℝ} {q : ℕ} (hc : ∀ j : ℤ, |j| ≤ (q : ℤ) → ∃ t, co t = b + j) {p P : ℝ} (hp : |p| + 1 < q) (h1 : p ^ 2 + 1 / 4 < P)
    (h2 : P < (q : ℝ) ^ 2) : SHul co b q (b + p) (b ^ 2 + 2 * b * p + P) := by
  have hp' := abs_lt.1 (show |p| < q - 1 by linarith)
  set j : ℤ := ⌊p⌋ with hj
  have j1 : (j : ℝ) ≤ p := Int.floor_le p
  have j2 : p < j + 1 := Int.lt_floor_add_one p
  have j3 : -(q : ℤ) < j := by
    have : (-(q : ℤ) : ℝ) < j := by push_cast; linarith [hp'.1]
    exact_mod_cast this
  have j4 : j + 1 < (q : ℤ) := by
    have : ((j + 1 : ℤ) : ℝ) < ((q : ℤ) : ℝ) := by push_cast; linarith [hp'.2]
    exact_mod_cast this
  have q0 : (0 : ℝ) < q := by linarith [abs_nonneg p]
  obtain ⟨t0, e0⟩ := hc j (abs_le.2 ⟨by omega, by omega⟩)
  obtain ⟨t1, e1⟩ := hc (j + 1) (abs_le.2 ⟨by omega, by omega⟩)
  obtain ⟨t2, e2⟩ := hc (-(q : ℤ)) (by rw [abs_neg, abs_of_nonneg (by omega)])
  obtain ⟨t3, e3⟩ := hc (q : ℤ) (by rw [abs_of_nonneg (by omega)])
  push_cast at e1 e2 e3
  set c : ℝ := p ^ 2 + (p - j) * (j + 1 - p) with hcdef
  have c1 : c < P := by
    have : (p - j) * (j + 1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - j - 1 / 2)]
    linarith
  have qc : 0 < (q : ℝ) ^ 2 - c := by linarith
  set l : ℝ := ((q : ℝ) ^ 2 - P) / ((q : ℝ) ^ 2 - c) with hl
  have l0 : 0 < l := div_pos (by linarith) qc
  have l1 : 0 < 1 - l := by rw [sub_pos, hl, div_lt_one qc]; linarith
  have lc : l * ((q : ℝ) ^ 2 - c) = (q : ℝ) ^ 2 - P := div_mul_cancel₀ _ qc.ne'
  have a2 : 0 < (q - p) / (2 * q) := div_pos (by linarith [hp'.2]) (by linarith)
  have a3 : 0 < (q + p) / (2 * q) := div_pos (by linarith [hp'.1]) (by linarith)
  have b1 : (q - p) / (2 * q) + (q + p) / (2 * q) = 1 := by field_simp; ring
  have b2 : ((q + p) / (2 * q) - (q - p) / (2 * q)) * q = p := by field_simp; ring
  have ab : ∀ x : ℝ, |x| ≤ q → ∀ t, co t = b + x → |co t - b| ≤ q := fun x hx t e => by rw [e, add_sub_cancel_left]; exact hx
  refine ⟨![t0, t1, t2, t3], ![l * (j + 1 - p), l * (p - j), (1 - l) * ((q - p) / (2 * q)), (1 - l) * ((q + p) / (2 * q))], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have r3 : (-(q : ℝ)) < j := by exact_mod_cast j3
    have r4 : (j : ℝ) + 1 < q := by exact_mod_cast j4
    intro i
    fin_cases i
    · exact ab _ (abs_le.2 ⟨by linarith, by linarith⟩) _ e0
    · exact ab _ (abs_le.2 ⟨by linarith, by linarith⟩) _ e1
    · exact ab _ (by rw [abs_neg, abs_of_pos q0]) _ e2
    · exact ab _ (by rw [abs_of_pos q0]) _ e3
  · intro i
    fin_cases i
    · exact (mul_pos l0 (by linarith)).le
    · exact mul_nonneg l0.le (by linarith)
    · exact (mul_pos l1 a2).le
    · exact (mul_pos l1 a3).le
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    linear_combination (1 - l) * b1
  · simp only [Fin.sum_univ_four, Matrix.cons_val, e0, e1, e2, e3]
    linear_combination (1 - l) * b2 + (1 - l) * b * b1
  · simp only [Fin.sum_univ_four, Matrix.cons_val, e0, e1, e2, e3]
    linear_combination ((1 - l) * b ^ 2 + (1 - l) * q ^ 2) * b1 + 2 * b * (1 - l) * b2 - lc
  · exact mul_pos l0 (by linarith)
  · exact mul_pos l1 a2
  · exact mul_pos l1 a3
  · intro h
    have h : t0 = t2 := h
    rw [h, e2] at e0
    have : (-(q : ℝ)) = j := by linarith
    have : -(q : ℤ) = j := by exact_mod_cast this
    omega
  · intro h
    have h : t0 = t3 := h
    rw [h, e3] at e0
    have : (q : ℝ) = j := by linarith
    have : (q : ℤ) = j := by exact_mod_cast this
    omega
  · intro h
    have h : t2 = t3 := h
    rw [h, e3] at e2
    linarith

theorem avg_pos {w a : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (ha : ∀ i, 0 < a i) : 0 < ∑ i, w i * a i := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i).le) fun h => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (ha i).le).1 h.symm
  have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi => (mul_eq_zero.1 (h2 i hi)).resolve_right (ha i).ne'
  linarith

/-! ## The choice of R and N -/
theorem cap_far {r : ℕ} (w : FF r) (h2 : 0 < w.1 2) (h4 : 0 < w.1 4) :
    ∃ R0 : ℝ, ∀ x z : ℝ, (R0 < |x| ∨ R0 < |z|) → ∀ S : Finset (Fin r), 0 < ev (fib x z S) w := by
  set M : ℝ := |w.1 0| + ∑ j, |w.2 j| with hM
  set K : ℝ := M + w.1 1 ^ 2 / (4 * w.1 2) + w.1 3 ^ 2 / (4 * w.1 4) with hK
  have M0 : 0 ≤ M := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have k1 : 0 ≤ w.1 1 ^ 2 / (4 * w.1 2) := by positivity
  have k3 : 0 ≤ w.1 3 ^ 2 / (4 * w.1 4) := by positivity
  have low : ∀ (a e x : ℝ), 0 < a → -(e ^ 2 / (4 * a)) ≤ x * e + x ^ 2 * a := fun a e x ha => by
    have : x * e + x ^ 2 * a + e ^ 2 / (4 * a) = (2 * a * x + e) ^ 2 / (4 * a) := by field_simp; ring
    have h : 0 ≤ (2 * a * x + e) ^ 2 / (4 * a) := by positivity
    linarith
  have far : ∀ (a e x R0 : ℝ), 0 < a → 1 ≤ R0 → (|e| + K) / a ≤ R0 → R0 < |x| → K < x * e + x ^ 2 * a := fun a e x R0 ha h1 h hx => by
    have g1 : |e| + K < a * |x| := by
      have := (div_le_iff₀ ha).1 h
      nlinarith
    have g2 : -(|x| * |e|) ≤ x * e := by rw [← abs_mul]; exact neg_abs_le _
    have g3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have K0 : 0 ≤ K := by linarith
    nlinarith [mul_lt_mul_of_pos_left g1 (by linarith : (0 : ℝ) < |x|)]
  have val : ∀ x z S, ev (fib (r := r) x z S) w ≥ (x * w.1 1 + x ^ 2 * w.1 2) + (z * w.1 3 + z ^ 2 * w.1 4) - M := fun x z S => by
    rw [ev_fib, TL_apply, cellF_apply]
    have h1 : -∑ j, |w.2 j| ≤ ∑ j ∈ S, w.2 j := by
      calc -∑ j, |w.2 j| ≤ -∑ j ∈ S, |w.2 j| := neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
        _ ≤ -|∑ j ∈ S, w.2 j| := neg_le_neg (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ _ := neg_abs_le _
    have h2 := neg_abs_le (w.1 0)
    simp only [hM]
    linarith
  refine ⟨max 1 (max ((|w.1 1| + K) / w.1 2) ((|w.1 3| + K) / w.1 4)), fun x z h S => ?_⟩
  have v := val x z S
  rcases h with h | h
  · have := far (w.1 2) (w.1 1) x _ h2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) h
    have := low (w.1 4) (w.1 3) z h4
    linarith
  · have := far (w.1 4) (w.1 3) z _ h4 (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)) h
    have := low (w.1 2) (w.1 1) x h2
    linarith

theorem denom {δ : Type} [Finite δ] (ρ : δ → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ j : ℤ, (D : ℝ) * ρ i = j := by
  have := Fintype.ofFinite δ
  refine ⟨∏ i, (ρ i).den, Finset.prod_pos fun i _ => (ρ i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (ρ i).den) (Finset.mem_univ i)
  refine ⟨c * (ρ i).num, ?_⟩
  rw [hc]
  have h1 : ((ρ i).den : ℚ) * ρ i = (ρ i).num := by rw [mul_comm]; exact Rat.mul_den_eq_num (ρ i)
  have h2 : ((ρ i).den : ℝ) * (ρ i : ℝ) = (ρ i).num := by exact_mod_cast h1
  push_cast
  linear_combination (c : ℝ) * h2

theorem chooseRN {α γ δ Λ : Type} {r : ℕ} [Finite α] [Finite γ] [Finite δ] [Finite Λ] (a : α → ℝ × ℝ) (ha : ∀ i, (a i).1 ^ 2 < (a i).2) (c : γ → ℝ) (ρ : δ → ℚ)
    (L : Λ → FF r) (hL : ∀ i, 0 < (L i).1 2 ∧ 0 < (L i).1 4) :
    ∃ R N : ℕ, 1 ≤ N ∧ (∀ i, 1 / 4 < (N : ℝ) ^ 2 * ((a i).2 - (a i).1 ^ 2) ∧ |(a i).1| + 1 < R ∧ (a i).2 < (R : ℝ) ^ 2) ∧ (∀ i, |c i| ≤ R) ∧
      (∀ i, ∃ j : ℤ, (N : ℝ) * ρ i = j) ∧ ∀ i x z, ((R : ℝ) < |x| ∨ (R : ℝ) < |z|) → ∀ S, 0 < ev (fib x z S) (L i) := by
  have g : Filter.Tendsto (fun R : ℕ => (R : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  choose R0 hR0 using fun i => cap_far (L i) (hL i).1 (hL i).2
  have e1 : ∀ᶠ R : ℕ in Filter.atTop, ∀ i, |(a i).1| + 1 < R := Filter.eventually_all.2 fun i => g.eventually_gt_atTop _
  have e2 : ∀ᶠ R : ℕ in Filter.atTop, ∀ i, |(a i).2| + 1 < R := Filter.eventually_all.2 fun i => g.eventually_gt_atTop _
  have e3 : ∀ᶠ R : ℕ in Filter.atTop, ∀ i, |c i| < R := Filter.eventually_all.2 fun i => g.eventually_gt_atTop _
  have e4 : ∀ᶠ R : ℕ in Filter.atTop, ∀ i, R0 i < R := Filter.eventually_all.2 fun i => g.eventually_gt_atTop _
  obtain ⟨R, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  obtain ⟨D, D0, hD⟩ := denom ρ
  have e5 : ∀ᶠ M : ℕ in Filter.atTop, ∀ i, 1 / (4 * ((a i).2 - (a i).1 ^ 2)) < M := Filter.eventually_all.2 fun i => g.eventually_gt_atTop _
  obtain ⟨M, m1, m2⟩ := (e5.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨R, D * M, Nat.mul_pos D0 m2, fun i => ⟨?_, h1 i, ?_⟩, fun i => (h3 i).le, fun i => ?_, fun i x z h S => ?_⟩
  · have s := sub_pos.2 (ha i)
    have t := m1 i
    rw [div_lt_iff₀ (by linarith)] at t
    have M1 : (1 : ℝ) ≤ M := by exact_mod_cast m2
    have D1 : (1 : ℝ) ≤ D := by exact_mod_cast D0
    have DM : (M : ℝ) ≤ ((D * M : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [mul_le_mul D1 M1 zero_le_one (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right DM s.le]
  · have q1 := h2 i
    have q2 := le_abs_self (a i).2
    have q3 := abs_nonneg (a i).2
    nlinarith
  · obtain ⟨j, hj⟩ := hD i
    exact ⟨M * j, by push_cast; linear_combination (M : ℝ) * hj⟩
  · exact hR0 i x z (h.imp (h4 i).trans (h4 i).trans) S

/-! ## The fit -/
/-- the facts on the base host and the scale -/
structure Fit {n m r : ℕ} {κ Λ α γ δ : Type} (B : Base n m κ) (co : ZMod n → ℝ) (ro : ZMod m → ℝ) (N b k q : ℝ) (L : Λ → FF r) (a : α → ℝ × ℝ) (xc : γ → ℝ) (zc : δ → ℚ) : Prop where
  good : B.Good
  dist : B.Dist
  N0 : 0 < N
  A : ∀ t c, B.A t c = cellF (co t) (ro c)
  v0 : ∀ i, B.v i 3 = 0 ∧ B.v i 4 = 0
  u0 : ∀ i, B.u i 1 = 0 ∧ B.u i 2 = 0
  caps : ∀ t c, |co t - b| ≤ q → |ro c - k| ≤ q → ∀ i, 0 < B.A t c (B.cap i)
  far : ∀ t c, B.ok t c → ∀ S i, 0 < TL (B.A t c) S (SF N b k N0.ne' (L i))
  hx : ∀ i, SHul co b q (b + N * (a i).1) (b ^ 2 + 2 * b * N * (a i).1 + N ^ 2 * (a i).2)
  hz : ∀ i, SHul ro k q (k + N * (a i).1) (k ^ 2 + 2 * k * N * (a i).1 + N ^ 2 * (a i).2)
  col : ∀ i, ∃ t, co t = b + N * xc i ∧ |co t - b| ≤ q
  row : ∀ i, ∃ c, ro c = k + N * zc i ∧ |ro c - k| ≤ q

theorem fit {α γ δ Λ : Type} {r : ℕ} [Finite α] [Finite γ] [Finite δ] [Finite Λ] (a : α → ℝ × ℝ) (ha : ∀ i, (a i).1 ^ 2 < (a i).2) (xc : γ → ℝ) (hxc : ∀ i, IsAlgebraic ℚ (xc i))
    (zc : δ → ℚ) (L : Λ → FF r) (hL : ∀ i, 0 < (L i).1 2 ∧ 0 < (L i).1 4) :
    ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (B : Base n m κ) (co : ZMod n → ℝ) (ro : ZMod m → ℝ) (N b k q : ℝ), Fit B co ro N b k q L a xc zc := by
  classical
  have := Fintype.ofFinite γ
  obtain ⟨R, N, N1, h1, h2, h3, h4⟩ := chooseRN a ha (Sum.elim xc fun i => (zc i : ℝ)) zc L hL
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have N0 : (0 : ℝ) < N := by linarith
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  obtain ⟨n, m, κ, hκ, B, co, ro, b, k, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := win_base (Finset.univ.image fun i => (N : ℝ) * xc i)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (isAlgebraic_natCast N).mul (hxc i)) (N * R)
  have hA : ∀ t c, B.A t c = cellF (co t) (ro c) := fun t c => LinearMap.ext fun e => by rw [w2, cellF_apply]; ring
  have big : ∀ x : ℝ, |x| ≤ R → |(N : ℝ) * x| ≤ ((N * R : ℕ) : ℝ) := fun x hx => by
    rw [abs_mul, abs_of_pos N0]; push_cast; exact mul_le_mul_of_nonneg_left hx N0.le
  have hu : ∀ {l : ℕ} (f : ZMod l → ℝ) (o : ℝ), (∀ j : ℤ, |j| ≤ ((N * R : ℕ) : ℤ) → ∃ t, f t = o + j) → ∀ i,
      SHul f o ((N * R : ℕ) : ℝ) (o + N * (a i).1) (o ^ 2 + 2 * o * N * (a i).1 + N ^ 2 * (a i).2) := fun f o hf i => by
    obtain ⟨q1, q2, q3⟩ := h1 i
    have := hull hf (p := N * (a i).1) (P := N ^ 2 * (a i).2) (by
      rw [abs_mul, abs_of_pos N0]; push_cast; nlinarith) (by nlinarith) (by push_cast; rw [mul_pow]; exact mul_lt_mul_of_pos_left q3 (by positivity))
    rw [mul_assoc (2 * o) (N : ℝ)]
    exact this
  refine ⟨n, m, κ, hκ, B, co, ro, N, b, k, ((N * R : ℕ) : ℝ), w1, ⟨fun i j hij l h => hij (w9 i j l h), fun i j l h => ?_, fun i j l h => ?_⟩, N0, hA, w10, w11, w4, ?_, hu co b w6, hu ro k w7, ?_, ?_⟩
  · have := congrFun h 4
    rw [Pi.smul_apply, (w10 j).2, smul_zero] at this
    exact (w8 i).2.ne' this
  · have := congrFun h 2
    rw [Pi.smul_apply, (w11 j).2, smul_zero] at this
    exact (w8 i).1.ne' this
  · intro t c o S i
    have ex : co t = b + N * ((co t - b) / N) := by field_simp; ring
    have ez : ro c = k + N * ((ro c - k) / N) := by field_simp; ring
    rw [hA, ex, ez, cell_SF]
    refine mul_pos (by positivity) (h4 i _ _ ?_ S)
    have := w3 t c o
    push_cast at this
    rw [abs_div, abs_div, abs_of_pos N0, lt_div_iff₀ N0, lt_div_iff₀ N0, mul_comm (R : ℝ)]
    exact this
  · intro i
    have b1 := big (xc i) (h2 (.inl i))
    obtain ⟨t, ht⟩ := w5 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) b1
    exact ⟨t, ht, by rw [ht, add_sub_cancel_left]; exact b1⟩
  · intro i
    obtain ⟨j, hj⟩ := h3 i
    have b1 := big (zc i) (h2 (.inr i))
    obtain ⟨c, hc⟩ := w7 j (by rw [hj] at b1; exact_mod_cast b1)
    exact ⟨c, by rw [hc, hj], by rw [hc, add_sub_cancel_left, ← hj]; exact b1⟩

end PT4.Dim
