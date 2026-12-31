/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Fit
public import Library.FacetAllDim.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
D12, second part: the first caps (`First`, D5 to D7) and the layers (`Layers`, D8 to D11) give, in the window of a base host, all the data of the end (`EndData`).

Let LA be the first caps, L0 = LA + steep caps + linking caps, and take the fit for the inner points q0, q_R, the pins, and all cells that are used. C2 := SF o L0. All forms T(y) o SF are N^2 T(y), so all signs and zeros of the local picture hold in the host.
Base vectors: at a point of the hull all sides and caps of the base and all s_j, 1 - s_j are >= 0, at an inner point > 0 (`Fit.base_nn`, `Fit.base_pos`). So the cells that are valid for L0 are valid. Order of recovery (`Kn`): (1) a steep cap or a linking cap from its cells at corners. (2) a pin of type 1, with the column t: from the sides v(t-1), v(t) and its steep caps: a form H that kills the two sides kills all functions of (x,X) that are 0 at the column (`Fit.col_known`, from the four sides at a cell), so H is a multiple of T(y). The same for type 2 with the rows. (3) a first cap from its 4 + r pins. (C2): the linking cap (x-m)^2 + z^2 - 4 + 3 s_j becomes (x'-a)^2 + (z'-k)^2 - (2N)^2 + 3N^2 s_j, a = b + N m; a function that is 0 at the four points (a +- R, k), (a, k +- R) is a multiple of (x'-a)^2 + (z'-k)^2 - R^2 (`sq_known`), for R = 2N and for R = N. The two linking caps of j have different a, so 1, f, f' are independent. Different vectors: for two names a /= b of L0 there is a form that is 0 at L0 a and not 0 at L0 b: a pin of a first cap (one of two pins), or a cell of a steep or linking cap.

5. The substitution x = (x' - b)/N, z = (z' - k)/N, N a multiple of all denominators of the rows and large. An inner point is a convex combination of points of the parabola over the columns j, j+1, -q, q of the window when N^2 (X - x^2) > 1/4; so all base vectors are positive there. Order of recovery without the form of q0: linking and steep caps from cells; pins from sides and steep caps; first caps from their pins.

=== STATEMENTS
* put : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK.
* three_out : Three different indices: one of them is not i, i + 1
* cell : a prescribed cell is in the host, and it is valid when it is valid for the local caps
* col_known : a form that kills the two sides at the column t kills all functions of (x,X) that are 0 there
-/

/-! # Facet all dim: put

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module

namespace PT4.Dim

open PT4Fin (IsFacet)

open Flo (Pt ev ev_apply Inner Pin tag AlgPt First)

open Lay (fib cellF cellF_apply ev_fib RimKnown lnk allC Layers)

section

variable {n m r : ℕ} {κ Λ α γ : Type} {B : Base n m κ} {co : ZMod n → ℝ} {ro : ZMod m → ℝ} {N b k q : ℝ} {L : Λ → FF r} {a : α → ℝ × ℝ} {xc : γ → ℝ} {zc : γ → ℚ}

theorem ev_zero (y : Pt r) (e : F5) : ev y ((e, 0) : FF r) = e 0 + y.1 0 * e 1 + y.1 1 * e 2 + y.1 2 * e 3 + y.1 3 * e 4 := by
  rw [ev_apply]; simp

theorem ev_pp (y : Pt r) (j : Fin r) : ev y (pp j) = y.2 j := by
  rw [ev_apply]; simp [pp, Pi.single_apply]

theorem ev_qq (y : Pt r) (j : Fin r) : ev y (qq j) = 1 - y.2 j := by
  rw [ev_apply]; simp [qq, one, Pi.single_apply]; ring

theorem Fit.v_sum (H : Fit B co ro N b k q L a xc zc) (y : Pt r) {t : Fin 4 → ZMod n} {w : Fin 4 → ℝ} (h1 : ∑ i, w i = 1) (h2 : ∑ i, w i * co (t i) = y.1 0)
    (h3 : ∑ i, w i * co (t i) ^ 2 = y.1 1) (i : ZMod n) (c : ZMod m) : ev y ((B.v i, 0) : FF r) = ∑ j, w j * B.A (t j) c (B.v i) := by
  simp only [ev_zero, H.A, cellF_apply, (H.v0 i).1, (H.v0 i).2, ← h2, ← h3]
  simp only [Fin.sum_univ_four] at h1 ⊢
  linear_combination -(B.v i 0) * h1

theorem Fit.u_sum (H : Fit B co ro N b k q L a xc zc) (y : Pt r) {t : Fin 4 → ZMod m} {w : Fin 4 → ℝ} (h1 : ∑ i, w i = 1) (h2 : ∑ i, w i * ro (t i) = y.1 2)
    (h3 : ∑ i, w i * ro (t i) ^ 2 = y.1 3) (i : ZMod m) (c : ZMod n) : ev y ((B.u i, 0) : FF r) = ∑ j, w j * B.A c (t j) (B.u i) := by
  simp only [ev_zero, H.A, cellF_apply, (H.u0 i).1, (H.u0 i).2, ← h2, ← h3]
  simp only [Fin.sum_univ_four] at h1 ⊢
  linear_combination -(B.u i 0) * h1

/-- three different indices: one of them is not i, i + 1 -/
theorem three_out {l : ℕ} {t : Fin 4 → ZMod l} (h1 : t 0 ≠ t 2) (h2 : t 0 ≠ t 3) (h3 : t 2 ≠ t 3) {w : Fin 4 → ℝ} (w0 : 0 < w 0) (w2 : 0 < w 2) (w3 : 0 < w 3) (i : ZMod l) :
    ∃ j, 0 < w j ∧ ¬ (t j = i ∨ t j = i + 1) := by
  by_contra h
  push Not at h
  have a0 := h 0 w0
  have a2 := h 2 w2
  have a3 := h 3 w3
  rcases a0 with a0 | a0 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;>
    first
    | exact h1 (a0.trans a2.symm)
    | exact h2 (a0.trans a3.symm)
    | exact h3 (a2.trans a3.symm)

theorem Fit.cap_pos (H : Fit B co ro N b k q L a xc zc) (y : Pt r) (hx : Hul co b q (y.1 0) (y.1 1)) (hz : Hul ro k q (y.1 2) (y.1 3)) (i : κ) : 0 < ev y ((B.cap i, 0) : FF r) := by
  obtain ⟨t, w, a1, a2, a3, a4, a5⟩ := hx
  obtain ⟨t', w', b1, b2, b3, b4, b5⟩ := hz
  have : ev y ((B.cap i, 0) : FF r) = ∑ j, w j * ∑ l, w' l * B.A (t j) (t' l) (B.cap i) := by
    simp only [ev_zero, H.A, cellF_apply, ← a4, ← a5, ← b4, ← b5]
    simp only [Fin.sum_univ_four] at a3 b3 ⊢
    linear_combination (-(B.cap i 0) - (w' 0 * ro (t' 0) + w' 1 * ro (t' 1) + w' 2 * ro (t' 2) + w' 3 * ro (t' 3)) * B.cap i 3 -
      (w' 0 * ro (t' 0) ^ 2 + w' 1 * ro (t' 1) ^ 2 + w' 2 * ro (t' 2) ^ 2 + w' 3 * ro (t' 3) ^ 2) * B.cap i 4) * a3 +
      (-(w 0 + w 1 + w 2 + w 3) * B.cap i 0 - (w 0 * co (t 0) + w 1 * co (t 1) + w 2 * co (t 2) + w 3 * co (t 3)) * B.cap i 1 -
      (w 0 * co (t 0) ^ 2 + w 1 * co (t 1) ^ 2 + w 2 * co (t 2) ^ 2 + w 3 * co (t 3) ^ 2) * B.cap i 2) * b3
  rw [this]
  exact avg_pos a2 a3 fun j => avg_pos b2 b3 fun l => H.caps _ _ (a1 j) (b1 l) i

theorem Fit.base_nn (H : Fit B co ro N b k q L a xc zc) {L' : Λ → FF r} (y : Pt r) (hx : Hul co b q (y.1 0) (y.1 1)) (hz : Hul ro k q (y.1 2) (y.1 3)) (hs : ∀ j, 0 ≤ y.2 j ∧ y.2 j ≤ 1)
    (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) : 0 ≤ ev y (B.vec L' i) := by
  cases i with
  | v i =>
    obtain ⟨t, w, -, a2, a3, a4, a5⟩ := hx
    show 0 ≤ ev y ((B.v i, 0) : FF r)
    rw [H.v_sum y a3 a4 a5 i 0]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (a2 j) (H.good.av _ _ _).1
  | u i =>
    obtain ⟨t, w, -, a2, a3, a4, a5⟩ := hz
    show 0 ≤ ev y ((B.u i, 0) : FF r)
    rw [H.u_sum y a3 a4 a5 i 0]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (a2 j) (H.good.au _ _ _).1
  | cap i => exact (H.cap_pos y hx hz i).le
  | p j => show 0 ≤ ev y (pp j); rw [ev_pp]; exact (hs j).1
  | q j => show 0 ≤ ev y (qq j); rw [ev_qq]; linarith [(hs j).2]
  | l a => exact absurd rfl (hi a)

theorem Fit.base_pos (H : Fit B co ro N b k q L a xc zc) {L' : Λ → FF r} (y : Pt r) (hx : SHul co b q (y.1 0) (y.1 1)) (hz : SHul ro k q (y.1 2) (y.1 3)) (hs : ∀ j, 0 < y.2 j ∧ y.2 j < 1)
    (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) : 0 < ev y (B.vec L' i) := by
  cases i with
  | v i =>
    obtain ⟨t, w, -, a2, a3, a4, a5, c0, c2, c3, d1, d2, d3⟩ := hx
    show 0 < ev y ((B.v i, 0) : FF r)
    rw [H.v_sum y a3 a4 a5 i 0]
    obtain ⟨j, j1, j2⟩ := three_out d1 d2 d3 c0 c2 c3 i
    have := H.good.av (t j) 0 i
    exact Finset.sum_pos' (fun j _ => mul_nonneg (a2 j) (H.good.av _ _ _).1) ⟨j, Finset.mem_univ j, mul_pos j1 (lt_of_le_of_ne this.1 fun h => j2 (this.2.1 h.symm))⟩
  | u i =>
    obtain ⟨t, w, -, a2, a3, a4, a5, c0, c2, c3, d1, d2, d3⟩ := hz
    show 0 < ev y ((B.u i, 0) : FF r)
    rw [H.u_sum y a3 a4 a5 i 0]
    obtain ⟨j, j1, j2⟩ := three_out d1 d2 d3 c0 c2 c3 i
    have := H.good.au 0 (t j) i
    exact Finset.sum_pos' (fun j _ => mul_nonneg (a2 j) (H.good.au _ _ _).1) ⟨j, Finset.mem_univ j, mul_pos j1 (lt_of_le_of_ne this.1 fun h => j2 (this.2.1 h.symm))⟩
  | cap i => exact H.cap_pos y hx.hul hz.hul i
  | p j => show 0 < ev y (pp j); rw [ev_pp]; exact (hs j).1
  | q j => show 0 < ev y (qq j); rw [ev_qq]; linarith [(hs j).2]
  | l a => exact absurd rfl (hi a)

/-- the vectors C2 in the host -/
noncomputable def Fit.L' (H : Fit B co ro N b k q L a xc zc) : Λ → FF r := fun i => SF N b k H.N0.ne' (L i)

/-- a prescribed cell is in the host, and it is valid when it is valid for the local caps -/
theorem Fit.cell (H : Fit B co ro N b k q L a xc zc) (i : γ) : ∃ t c, B.A t c = cellF (b + N * xc i) (k + N * zc i) ∧
    ∀ S, (∀ l, 0 ≤ ev (fib (xc i) (zc i) S) (L l)) → B.valid H.L' t c S := by
  obtain ⟨t, t1, t2⟩ := H.col i
  obtain ⟨c, c1, c2⟩ := H.row i
  have e : B.A t c = cellF (b + N * xc i) (k + N * zc i) := by rw [H.A, t1, c1]
  refine ⟨t, c, e, fun S h l => ?_⟩
  rw [e, ← ev_fib]
  by_cases hl : ∀ a, l ≠ .l a
  · refine H.base_nn _ ?_ ?_ (fun j => ?_) l hl
    · exact hul_cell t1 t2
    · exact hul_cell c1 c2
    · simp only [fib]; split_ifs <;> norm_num
  · push Not at hl
    obtain ⟨a, rfl⟩ := hl
    show 0 ≤ ev _ (SF N b k H.N0.ne' (L a))
    rw [ev_fib, cell_SF]
    exact mul_nonneg (sq_nonneg _) (h a)

/-- a form that kills the two sides at the column t kills all functions of (x,X) that are 0 there -/
theorem Fit.col_known (H : Fit B co ro N b k q L a xc zc) (t : ZMod n) (G : Dual ℝ F5) (h1 : G (B.v (t - 1)) = 0) (h2 : G (B.v t) = 0) (e : F5) (e3 : e 3 = 0) (e4 : e 4 = 0)
    (h : e 0 + co t * e 1 + co t ^ 2 * e 2 = 0) : G e = 0 := by
  have key : ∀ w : F5, G w = w 0 * G (Pi.single 0 1) + w 1 * G (Pi.single 1 1) + w 2 * G (Pi.single 2 1) + w 3 * G (Pi.single 3 1) + w 4 * G (Pi.single 4 1) := by
    intro w
    have : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 + w 3 • Pi.single 3 1 + w 4 • Pi.single 4 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
  let G' : Dual ℝ F5 := G (Pi.single 0 1) • LinearMap.proj 0 + G (Pi.single 1 1) • LinearMap.proj 1 + G (Pi.single 2 1) • LinearMap.proj 2 +
    (G (Pi.single 0 1) * ro 0) • LinearMap.proj 3 + (G (Pi.single 0 1) * ro 0 ^ 2) • LinearMap.proj 4
  have hG' : ∀ w : F5, G' w = G (Pi.single 0 1) * w 0 + G (Pi.single 1 1) * w 1 + G (Pi.single 2 1) * w 2 + G (Pi.single 0 1) * ro 0 * w 3 + G (Pi.single 0 1) * ro 0 ^ 2 * w 4 :=
    fun w => by simp [G']
  have hu : ∀ i : ZMod m, (0 : ZMod m) = i ∨ (0 : ZMod m) = i + 1 → G' (B.u i) = 0 := fun i hi => by
    have := (H.good.au t 0 i).2.2 hi
    rw [H.A, cellF_apply, (H.u0 i).1, (H.u0 i).2] at this
    rw [hG', (H.u0 i).1, (H.u0 i).2]
    linear_combination G (Pi.single 0 1) * this
  have hv : ∀ i : ZMod n, G (B.v i) = 0 → G' (B.v i) = 0 := fun i hi => by
    rw [key, (H.v0 i).1, (H.v0 i).2] at hi
    rw [hG', (H.v0 i).1, (H.v0 i).2]
    linear_combination hi
  obtain ⟨l, hl⟩ := H.good.four t 0 G' (hv _ h1) (hv _ h2) (hu _ (.inr (by ring))) (hu _ (.inl rfl))
  have := congrArg (fun f : Dual ℝ F5 => f e) hl
  simp only [LinearMap.smul_apply, H.A, cellF_apply, hG', e3, e4, smul_eq_mul] at this
  rw [key, e3, e4]
  linear_combination this + l * h

theorem Fit.row_known (H : Fit B co ro N b k q L a xc zc) (t : ZMod m) (G : Dual ℝ F5) (h1 : G (B.u (t - 1)) = 0) (h2 : G (B.u t) = 0) (e : F5) (e3 : e 1 = 0) (e4 : e 2 = 0)
    (h : e 0 + ro t * e 3 + ro t ^ 2 * e 4 = 0) : G e = 0 := by
  have key : ∀ w : F5, G w = w 0 * G (Pi.single 0 1) + w 1 * G (Pi.single 1 1) + w 2 * G (Pi.single 2 1) + w 3 * G (Pi.single 3 1) + w 4 * G (Pi.single 4 1) := by
    intro w
    have : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 + w 3 • Pi.single 3 1 + w 4 • Pi.single 4 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
  let G' : Dual ℝ F5 := G (Pi.single 0 1) • LinearMap.proj 0 + G (Pi.single 3 1) • LinearMap.proj 3 + G (Pi.single 4 1) • LinearMap.proj 4 +
    (G (Pi.single 0 1) * co 0) • LinearMap.proj 1 + (G (Pi.single 0 1) * co 0 ^ 2) • LinearMap.proj 2
  have hG' : ∀ w : F5, G' w = G (Pi.single 0 1) * w 0 + G (Pi.single 3 1) * w 3 + G (Pi.single 4 1) * w 4 + G (Pi.single 0 1) * co 0 * w 1 + G (Pi.single 0 1) * co 0 ^ 2 * w 2 :=
    fun w => by simp [G']
  have hu : ∀ i : ZMod n, (0 : ZMod n) = i ∨ (0 : ZMod n) = i + 1 → G' (B.v i) = 0 := fun i hi => by
    have := (H.good.av 0 t i).2.2 hi
    rw [H.A, cellF_apply, (H.v0 i).1, (H.v0 i).2] at this
    rw [hG', (H.v0 i).1, (H.v0 i).2]
    linear_combination G (Pi.single 0 1) * this
  have hv : ∀ i : ZMod m, G (B.u i) = 0 → G' (B.u i) = 0 := fun i hi => by
    rw [key, (H.u0 i).1, (H.u0 i).2] at hi
    rw [hG', (H.u0 i).1, (H.u0 i).2]
    linear_combination hi
  obtain ⟨l, hl⟩ := H.good.four 0 t G' (hu _ (.inr (by ring))) (hu _ (.inl rfl)) (hv _ h1) (hv _ h2)
  have := congrArg (fun f : Dual ℝ F5 => f e) hl
  simp only [LinearMap.smul_apply, H.A, cellF_apply, hG', e3, e4, smul_eq_mul] at this
  rw [key, e3, e4]
  linear_combination this + l * h

end

/-! ## Linking caps -/
/-- the monic function (x-a)² + (z-b)² - R² -/
def cir (a b R : ℝ) : F5 := ![a ^ 2 + b ^ 2 - R ^ 2, -2 * a, 1, -2 * b, 1]

theorem sq_known {a b R : ℝ} (hR : R ≠ 0) (g : F5) (h : ∀ i, cellF (Lay.sq a b R i).1 (Lay.sq a b R i).2 g = 0) : ∃ l : ℝ, g = l • cir a b R := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Lay.sq, cellF_apply, Matrix.cons_val] at h0 h1 h2 h3
  have e1 : g 1 = -2 * a * g 2 := by
    have : R * (g 1 + 2 * a * g 2) = 0 := by linear_combination (h0 - h1) / 2
    linarith [(mul_eq_zero.1 this).resolve_left hR]
  have e3 : g 3 = -2 * b * g 4 := by
    have : R * (g 3 + 2 * b * g 4) = 0 := by linear_combination (h2 - h3) / 2
    linarith [(mul_eq_zero.1 this).resolve_left hR]
  have e4 : g 4 = g 2 := by
    have : R ^ 2 * (g 4 - g 2) = 0 := by linear_combination (h2 + h3 - h0 - h1) / 2
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hR)]
  have e0 : g 0 = (a ^ 2 + b ^ 2 - R ^ 2) * g 2 := by
    rw [e1, e3, e4] at h0
    linear_combination h0
  refine ⟨g 2, funext fun i => ?_⟩
  fin_cases i <;> simp [cir, e0, e1, e3, e4] <;> ring

theorem cir_li {a a' b R : ℝ} (h : a ≠ a') : LinearIndependent ℝ ![one, cir a b R, cir a' b R] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
  have h2 := congrFun hg 2
  have h1 := congrFun hg 1
  have h0 := congrFun hg 0
  simp [one, cir] at h0 h1 h2
  have g1 : g 1 = 0 := by
    have : (a - a') * g 1 = 0 := by linear_combination -h1 / 2 - a' * h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
  have g2 : g 2 = 0 := by linarith
  have g0 : g 0 = 0 := by rw [g1, g2] at h0; linarith
  intro i
  fin_cases i <;> assumption

theorem lnk_SF {r : ℕ} {N b k : ℝ} (hN : N ≠ 0) (m : ℝ) (j : Fin r) : SF N b k hN (lnk m j) = (cir (b + N * m) k (2 * N), (3 * N ^ 2) • Pi.single j 1) := by
  rw [SF_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [S5_apply, lnk, cir]
    fin_cases i <;> simp <;> ring
  · simp only [lnk, smul_smul]
    rw [mul_comm]

section

variable {r : ℕ} {I : Type} [Fintype I] {G : I → Fin (r + 4 - 1) → ℝ} {φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ))}
  {h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))} {g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))}

/-- the names of the first caps -/
abbrev Cn (G : I → Fin (r + 4 - 1) → ℝ) : Type := I ⊕ {R // IsFacet G R}

/-- the names of the pins -/
abbrev Pn (G : I → Fin (r + 4 - 1) → ℝ) : Type := Cn G × (Fin 4 ⊕ Fin r)

theorem put (W : IsFlower r G φ h g) (F : First r (fun i => φ (1, G i)) h fun R : {R // IsFacet G R} => g R.1)
    (hrat : ∀ c a, F.pins.ty c = false → ∃ q : ℚ, (F.pins.pin c a).1 2 = q) {Y : Pn G × Fin (r + 2) → FF r} {M : Fin r × Bool → ℤ}
    (HL : Layers (Sum.elim (fun i => F.J (φ (1, G i))) F.w') (fun p : Pn G => F.pins.ty p.1) (fun p => F.pins.pin p.1 p.2) (fun o : Option {R // IsFacet G R} => o.elim F.q0 F.q) Y M) :
    Nonempty (EndData r G φ h g) := by
  classical
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := HL
  set LA : Cn G → FF r := Sum.elim (fun i => F.J (φ (1, G i))) F.w' with hLA
  set L0 : Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool) → FF r := allC LA Y M with hL0
  let y : Pn G → Pt r := fun p => F.pins.pin p.1 p.2
  let ty : Pn G → Bool := fun p => F.pins.ty p.1
  have ypin : ∀ p, Pin (ty p) (y p) := fun p => F.pins.on p.1 p.2
  let gp : Option {R // IsFacet G R} → Pt r := fun o => o.elim F.q0 F.q
  have gin : ∀ o, Inner (gp o) := fun o => by cases o with
    | none => exact F.in0
    | some R => exact F.in1 R
  have zr' : ∀ p : Pn G, ∃ q : ℚ, ty p = false → (y p).1 2 = q := fun p => by
    by_cases hp : ty p = false
    · obtain ⟨q, hq⟩ := hrat p.1 p.2 hp
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun q => absurd q hp⟩
  choose zr hzr using zr'
  -- the signs of the pins on all caps
  have ynn : ∀ p l, 0 ≤ ev (y p) (L0 l) := by
    intro p l
    rcases l with c | ⟨p', i⟩ | s
    · by_cases hc : c = p.1
      · subst hc; exact (F.pins.zero p.1 p.2).ge
      · exact (F.pins.pos p.1 p.2 c hc).le
    · by_cases hc : p = p'
      · subst hc; exact (l3 p i).ge
      · exact (l4 p p' i hc).le
    · exact (l5 p s).le
  -- the cells of the steep caps and of the linking caps
  choose ν hν x z S hS det using l6
  have := hν
  choose hS1 hS2 hS3 hS4 using hS
  choose zz hzz using hS2
  let α : Type := (Option {R // IsFacet G R} × Bool) ⊕ Pn G
  let a : α → ℝ × ℝ := Sum.elim (fun o => if o.2 then ((gp o.1).1 0, (gp o.1).1 1) else ((gp o.1).1 2, (gp o.1).1 3)) fun p => if ty p then ((y p).1 2, (y p).1 3) else ((y p).1 0, (y p).1 1)
  have ha : ∀ i, (a i).1 ^ 2 < (a i).2 := by
    rintro (⟨o, _ | _⟩ | p)
    · exact (gin o).2.1
    · exact (gin o).1
    · by_cases hp : ty p = true
      · simp only [a, Sum.elim_inr, hp, ite_true]; exact ((ypin p).1 hp).2
      · simp only [a, Sum.elim_inr, if_neg hp]; exact ((ypin p).2.1 (by simpa using hp)).2
  let γ : Type := Pn G ⊕ (Σ k, ν k) ⊕ ((Fin r × Bool) × Bool × Fin 4)
  let lz : Bool → Fin 4 → ℚ := fun s => ![0, 0, if s then 1 else 2, -(if s then 1 else 2)]
  let xc : γ → ℝ := Sum.elim (fun p => (y p).1 0) (Sum.elim (fun k => x k.1 k.2) fun s => (Lay.sq (M s.1) 0 (if s.2.1 then 1 else 2) s.2.2).1)
  let zc : γ → ℚ := Sum.elim zr (Sum.elim (fun k => zz k.1 k.2) fun s => lz s.2.1 s.2.2)
  have hlz : ∀ (e : ℝ) (s : Bool) (i : Fin 4), ((lz s i : ℚ) : ℝ) = (Lay.sq e 0 (if s then 1 else 2) i).2 := fun e s i => by
    cases s <;> fin_cases i <;> simp [lz, Lay.sq]
  have hxc : ∀ i, IsAlgebraic ℚ (xc i) := by
    rintro (p | k | ⟨p, s, i⟩)
    · exact (F.pins.alg p.1 p.2).1 0
    · exact hS1 k.1 k.2
    · have : ∃ j : ℤ, (Lay.sq (M p) 0 (if s then 1 else 2) i).1 = j := by
        cases s <;> fin_cases i
        · exact ⟨M p + 2, by simp [Lay.sq]⟩
        · exact ⟨M p - 2, by simp [Lay.sq]⟩
        · exact ⟨M p, by simp [Lay.sq]⟩
        · exact ⟨M p, by simp [Lay.sq]⟩
        · exact ⟨M p + 1, by simp [Lay.sq]⟩
        · exact ⟨M p - 1, by simp [Lay.sq]⟩
        · exact ⟨M p, by simp [Lay.sq]⟩
        · exact ⟨M p, by simp [Lay.sq]⟩
      obtain ⟨j, hj⟩ := this
      show IsAlgebraic ℚ (Lay.sq (M p) 0 (if s then 1 else 2) i).1
      rw [hj]
      exact isAlgebraic_intCast j
  have hpos : ∀ l, 0 < (L0 l).1 2 ∧ 0 < (L0 l).1 4 := by
    rintro (c | k)
    · exact F.pos c
    · exact l1 k
  have : Finite {R // IsFacet G R} := Subtype.finite
  have : Finite α := inferInstanceAs (Finite ((Option {R // IsFacet G R} × Bool) ⊕ Pn G))
  have : Finite γ := inferInstanceAs (Finite (Pn G ⊕ (Σ k, ν k) ⊕ ((Fin r × Bool) × Bool × Fin 4)))
  obtain ⟨n, m, κ, hκ, B, co, ro, N, b, k, q, H⟩ := fit a ha xc hxc zc L0 hpos
  have N0 := H.N0
  have N2 : (0 : ℝ) < N ^ 2 := by positivity
  -- the recovery
  have kc : ∀ l, B.Kn H.L' (Set.range fun i : I => (.inl (.inl i) : Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool))) (.inl (.l (.inr l))) := by
    intro l
    refine Base.Kn.vec _ {T | ∃ t c S, B.valid H.L' t c S ∧ T = TL (B.A t c) S ∧ T (H.L' (.inr l)) = 0} ?_ ?_ ?_
    · rintro T ⟨t, c, S, hv, rfl, -⟩; exact .cell t c S hv
    · rintro T ⟨t, c, S, -, -, h0⟩; exact h0
    · intro e he
      obtain ⟨w, rfl⟩ := (SF N b k N0.ne').surjective e
      obtain ⟨s, hs⟩ := det l w fun p => by
        obtain ⟨t, c, e1, e2⟩ := H.cell (.inr (.inl ⟨l, p⟩))
        have e1 : B.A t c = cellF (b + N * x l p) (k + N * (zz l p : ℝ)) := e1
        have e2 : ∀ S', (∀ l', 0 ≤ ev (fib (x l p) (zz l p : ℝ) S') (L0 l')) → B.valid H.L' t c S' := e2
        rw [← hzz] at e1 e2
        have v := e2 (S l p) fun l' => by
          by_cases h' : l' = .inr l
          · rw [h']; exact (hS3 l p).ge
          · exact (hS4 l p l' h').le
        have t0 := he (TL (B.A t c) (S l p)) ⟨t, c, S l p, v, rfl, by
          show TL (B.A t c) (S l p) (SF N b k N0.ne' (L0 (.inr l))) = 0
          rw [e1, cell_SF, hS3 l p, mul_zero]⟩
        rw [e1, cell_SF] at t0
        exact (mul_eq_zero.1 t0).resolve_left N2.ne'
      exact ⟨s, by rw [hs, map_smul]; rfl⟩
  have hN : N ≠ 0 := N0.ne'
  have ypb : ∀ p l, 0 ≤ ev (bp N b k (y p)) (H.L' l) := fun p l => by
    show 0 ≤ ev _ (SF N b k hN (L0 l)); rw [bp_SF]; exact mul_nonneg N2.le (ynn p l)
  have one1 : ∀ y : Pt r, ev y ((one, 0) : FF r) = 1 := fun y => by rw [ev_zero]; simp [one]
  have kp : ∀ p, B.Kn H.L' (Set.range fun i : I => (.inl (.inl i) : Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool))) (.inr (ev (bp N b k (y p)))) := by
    intro p
    have tne : ev (bp N b k (y p)) ≠ 0 := fun h => by have := one1 (bp N b k (y p)); rw [h] at this; simp at this
    have hZ : ∃ i, ev (bp N b k (y p)) (B.vec H.L' i) = 0 ∧
        ∀ a ∈ Set.range fun i : I => (.inl (.inl i) : Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool)), i ≠ .l a := by
      refine ⟨.l (.inr (.inl (p, 0))), ?_, ?_⟩
      · show ev _ (SF N b k hN (Y (p, 0))) = 0
        rw [bp_SF, l3 p 0, mul_zero]
      · rintro _ ⟨i, rfl⟩ h
        injection h with h; exact absurd h (by simp)
    -- the steep caps at the pin
    have st : ∀ i, ev (bp N b k (y p)) (H.L' (.inr (.inl (p, i)))) = 0 := fun i => by
      show ev _ (SF N b k hN (Y (p, i))) = 0
      rw [bp_SF, l3 p i, mul_zero]
    -- the last step: the form is a multiple of T(y)
    have fin : ∀ T : Dual ℝ (FF r), (∀ e : F5, (if ty p then e 3 = 0 ∧ e 4 = 0 else e 1 = 0 ∧ e 2 = 0) → ev (y p) (e, 0) = 0 → T (S5 N b k hN e, 0) = 0) →
        (∀ i, T (H.L' (.inr (.inl (p, i)))) = 0) → ∃ l : ℝ, T = l • ev (bp N b k (y p)) := by
      intro T h1 h2
      obtain ⟨l, hl⟩ := l7 p (T ∘ₗ (SF N b k hN).toLinearMap) (fun e e1 e2 => by
        have := h1 e e1 e2
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, SF_apply, smul_zero]; exact this) h2
      refine ⟨l / N ^ 2, LinearMap.ext fun e => ?_⟩
      obtain ⟨w, rfl⟩ := (SF N b k hN).surjective e
      have := congrArg (fun f : Dual ℝ (FF r) => f w) hl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, smul_eq_mul] at this
      rw [this, LinearMap.smul_apply, bp_SF, smul_eq_mul]
      field_simp
      rfl
    have ys : ∀ j, 0 ≤ (bp N b k (y p)).2 j ∧ (bp N b k (y p)).2 j ≤ 1 := fun j => ⟨((ypin p).2.2 j).1.le, ((ypin p).2.2 j).2.le⟩
    by_cases hp : ty p = true
    · -- type 1
      obtain ⟨hX, -⟩ := (ypin p).1 hp
      obtain ⟨t, t1, t2⟩ := H.col (.inl p)
      have t1 : co t = b + N * (y p).1 0 := t1
      have hx : Hul co b q ((bp N b k (y p)).1 0) ((bp N b k (y p)).1 1) := by
        have := hul_cell t1 t2
        have e : (b + N * (y p).1 0) ^ 2 = (bp N b k (y p)).1 1 := by simp only [bp, Matrix.cons_val, hX]; ring
        rw [e] at this; exact this
      have hz : Hul ro k q ((bp N b k (y p)).1 2) ((bp N b k (y p)).1 3) := by
        have := (H.hz (.inr p)).hul
        simp only [a, Sum.elim_inr, hp, ite_true] at this; exact this
      have sd : ∀ i, t = i ∨ t = i + 1 → ev (bp N b k (y p)) ((B.v i, 0) : FF r) = 0 := fun i hi => by
        have := (H.good.av t 0 i).2.2 hi
        rw [H.A, cellF_apply, (H.v0 i).1, (H.v0 i).2] at this
        rw [ev_zero, (H.v0 i).1, (H.v0 i).2]
        simp only [bp, Matrix.cons_val, hX]
        rw [t1] at this
        linear_combination this
      refine Base.Kn.pin _ ({.v (t - 1), .v t} ∪ Set.range fun i => .l (.inr (.inl (p, i)))) ?_ tne hZ ?_ ?_ ?_
      · intro i
        by_cases hi : ∀ a, i ≠ .l a
        · exact H.base_nn _ hx hz ys i hi
        · push Not at hi; obtain ⟨l, rfl⟩ := hi; exact ypb p l
      · rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
        · exact .base _ (by simp)
        · exact .base _ (by simp)
        · exact kc _
      · rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
        · exact sd _ (.inr (by ring))
        · exact sd _ (.inl rfl)
        · exact st i
      · intro T hT
        refine fin T (fun e e1 e2 => ?_) fun i => hT (.l (.inr (.inl (p, i)))) (.inr ⟨i, rfl⟩)
        rw [if_pos hp] at e1
        have := H.col_known t (T ∘ₗ LinearMap.inl ℝ F5 (Fin r → ℝ)) (hT (.v (t - 1)) (.inl (.inl rfl))) (hT (.v t) (.inl (.inr rfl))) (S5 N b k hN e)
          (by simp [S5_apply, e1.1, e1.2]) (by simp [S5_apply, e1.2]) (by
            rw [ev_zero, e1.1, e1.2, hX] at e2
            simp only [S5_apply, Matrix.cons_val, e1.1, e1.2, t1]
            linear_combination N ^ 2 * e2)
        exact this
    · -- type 2
      have hp' : ty p = false := by simpa using hp
      obtain ⟨hX, -⟩ := (ypin p).2.1 hp'
      obtain ⟨t, t1, t2⟩ := H.row (.inl p)
      have t1 : ro t = k + N * (y p).1 2 := by rw [hzr p hp']; exact t1
      have hx : Hul ro k q ((bp N b k (y p)).1 2) ((bp N b k (y p)).1 3) := by
        have := hul_cell t1 t2
        have e : (k + N * (y p).1 2) ^ 2 = (bp N b k (y p)).1 3 := by simp only [bp, Matrix.cons_val, hX]; ring
        rw [e] at this; exact this
      have hz : Hul co b q ((bp N b k (y p)).1 0) ((bp N b k (y p)).1 1) := by
        have := (H.hx (.inr p)).hul
        simp only [a, Sum.elim_inr, hp', Bool.false_eq_true, ite_false] at this; exact this
      have sd : ∀ i, t = i ∨ t = i + 1 → ev (bp N b k (y p)) ((B.u i, 0) : FF r) = 0 := fun i hi => by
        have := (H.good.au 0 t i).2.2 hi
        rw [H.A, cellF_apply, (H.u0 i).1, (H.u0 i).2] at this
        rw [ev_zero, (H.u0 i).1, (H.u0 i).2]
        simp only [bp, Matrix.cons_val, hX]
        rw [t1] at this
        linear_combination this
      refine Base.Kn.pin _ ({.u (t - 1), .u t} ∪ Set.range fun i => .l (.inr (.inl (p, i)))) ?_ tne hZ ?_ ?_ ?_
      · intro i
        by_cases hi : ∀ a, i ≠ .l a
        · exact H.base_nn _ hz hx ys i hi
        · push Not at hi; obtain ⟨l, rfl⟩ := hi; exact ypb p l
      · rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
        · exact .base _ (by simp)
        · exact .base _ (by simp)
        · exact kc _
      · rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
        · exact sd _ (.inr (by ring))
        · exact sd _ (.inl rfl)
        · exact st i
      · intro T hT
        refine fin T (fun e e1 e2 => ?_) fun i => hT (.l (.inr (.inl (p, i)))) (.inr ⟨i, rfl⟩)
        rw [if_neg hp] at e1
        have := H.row_known t (T ∘ₗ LinearMap.inl ℝ F5 (Fin r → ℝ)) (hT (.u (t - 1)) (.inl (.inl rfl))) (hT (.u t) (.inl (.inr rfl))) (S5 N b k hN e)
          (by simp [S5_apply, e1.1, e1.2]) (by simp [S5_apply, e1.2]) (by
            rw [ev_zero, e1.1, e1.2, hX] at e2
            simp only [S5_apply, Matrix.cons_val, e1.1, e1.2, t1]
            linear_combination N ^ 2 * e2)
        exact this
  have ka : ∀ c, B.Kn H.L' (Set.range fun i : I => (.inl (.inl i) : Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool))) (.inl (.l (.inl c))) := by
    intro c
    refine Base.Kn.vec _ (Set.range fun s => ev (bp N b k (y (c, s)))) ?_ ?_ ?_
    · rintro _ ⟨s, rfl⟩; exact kp _
    · rintro _ ⟨s, rfl⟩
      show ev _ (SF N b k hN (LA c)) = 0
      rw [bp_SF]; exact mul_eq_zero_of_right _ (F.pins.zero c s)
    · intro e he
      obtain ⟨w, rfl⟩ := (SF N b k hN).surjective e
      obtain ⟨l, hl⟩ := F.pins.rank c w fun s => by
        have := he _ ⟨s, rfl⟩
        rw [bp_SF] at this
        exact (mul_eq_zero.1 this).resolve_left N2.ne'
      exact ⟨l, by rw [hl, map_smul]; rfl⟩
  -- different vectors
  have dl : ∀ l l', l ≠ l' → ∀ s : ℝ, L0 l' ≠ s • L0 l := by
    intro l l' hll s hs
    have key : ∀ T : Dual ℝ (FF r), T (L0 l) = 0 → 0 < T (L0 l') → False := fun T h0 h1 => by rw [hs, map_smul, h0, smul_zero] at h1; exact lt_irrefl _ h1
    rcases l with c | l
    · rcases l' with c' | ⟨⟨c', p'⟩, i⟩ | s'
      · exact key _ (F.pins.zero c (.inl 0)) (F.pins.pos c (.inl 0) c' fun h => hll (by rw [h]))
      · obtain ⟨p, hp⟩ : ∃ p : Fin 4 ⊕ Fin r, p ≠ p' := by
          by_cases h : p' = .inl 0
          · exact ⟨.inl 1, by rw [h]; simp⟩
          · exact ⟨.inl 0, fun q => h q.symm⟩
        exact key _ (F.pins.zero c p) (l4 (c, p) (c', p') i fun h => hp (congrArg Prod.snd h))
      · exact key _ (F.pins.zero c (.inl 0)) (l5 (c, .inl 0) s')
    · obtain ⟨p⟩ : Nonempty (ν l) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        obtain ⟨s, hs⟩ := det l (one, 0) fun p => (hne.false p).elim
        have a2 := congrFun (congrArg Prod.fst hs) 2
        have a0 := congrFun (congrArg Prod.fst hs) 0
        have a2 : (0 : ℝ) = s * (allC LA Y M (.inr l)).1 2 := a2
        have a0 : (1 : ℝ) = s * (allC LA Y M (.inr l)).1 0 := a0
        rw [(mul_eq_zero.1 a2.symm).resolve_right (l1 l).1.ne', zero_mul] at a0
        exact one_ne_zero a0
      exact key _ (hS3 l p) (hS4 l p l' fun h => hll h.symm)
  -- the points q0, q_R
  have pt : ∀ (o : Option {R // IsFacet G R}) (f : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (s : ℝ), 0 < s → (∀ e, ev (gp o) (F.J e) = s * f e) →
      (∀ i, (∀ l, i ≠ .l l) → 0 < f ((F.J.trans (SF N b k hN)).symm (B.vec H.L' i))) ∧
      ∀ l, 0 ≤ f ((F.J.trans (SF N b k hN)).symm (H.L' l)) ∧ (f ((F.J.trans (SF N b k hN)).symm (H.L' l)) = 0 ↔ ev (gp o) (L0 l) = 0) := by
    intro o f s s0 hf
    have e1 : ∀ v, ev (bp N b k (gp o)) v = N ^ 2 * (s * f ((F.J.trans (SF N b k hN)).symm v)) := fun v => by
      obtain ⟨w, rfl⟩ := (F.J.trans (SF N b k hN)).surjective v
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, bp_SF, hf]
    have nn : ∀ l, 0 ≤ ev (gp o) (L0 l) := by
      rintro (c | l)
      · cases o with
        | none =>
          rcases c with i | R
          · exact (((F.J0.choose_spec.2 _).trans (by rw [W.hφ, mul_zero])).ge : 0 ≤ ev F.q0 (F.J (φ (1, G i))))
          · exact ((F.w0 R).symm ▸ zero_le_one : 0 ≤ ev F.q0 (F.w' R))
        | some R =>
          rcases c with i | R'
          · obtain ⟨s', s1, s2⟩ := F.J1 R
            exact ((s2 _).symm ▸ mul_nonneg s1.le ((W.hg R.1 R.2).2 i).1 : 0 ≤ ev (F.q R) (F.J (φ (1, G i))))
          · by_cases hR : R' = R
            · rw [hR]; exact (F.w1 R).ge
            · exact (F.w2 R R' hR).le
      · exact (l2 o l).le
    refine ⟨fun i hi => ?_, fun l => ?_⟩
    · have := H.base_pos (L' := H.L') (bp N b k (gp o)) (H.hx (.inl (o, true))) (H.hz (.inl (o, false))) (gin o).2.2 i hi
      rw [e1] at this
      exact (mul_pos_iff_of_pos_left s0).1 ((mul_pos_iff_of_pos_left N2).1 this)
    · have := e1 (H.L' l)
      have e2 : ev (bp N b k (gp o)) (H.L' l) = N ^ 2 * ev (gp o) (L0 l) := bp_SF hN _ _
      rw [e2] at this
      have e3 := mul_left_cancel₀ N2.ne' this
      rw [e3]
      have n0 := nn l
      rw [e3] at n0
      exact ⟨(mul_nonneg_iff_of_pos_left s0).1 n0, by rw [mul_eq_zero, or_iff_right s0.ne']⟩
  obtain ⟨s0, s1, s2⟩ := F.J0
  have pt0 := pt none h s0 s1 s2
  have i0 : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := W.poly.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  obtain ⟨i0⟩ := i0
  refine ⟨{
    n := n, m := m, κ := κ, Λ := Cn G ⊕ (Pn G × Fin (r + 2)) ⊕ (Fin r × Bool), fκ := hκ, fΛ := inferInstance, B := B, L := H.L'
    good := H.good, dist := H.dist
    c1 := fun t c o S i => H.far t c o S i
    c2 := ?_
    distL := fun l l' hll s hs => dl l l' hll s ((SF N b k hN).injective (by rw [map_smul]; exact hs))
    J := F.J.trans (SF N b k hN)
    e := fun i => .inl (.inl i)
    e2 := fun R => if hR : IsFacet G R then .inl (.inr ⟨R, hR⟩) else .inl (.inl i0)
    k := fun _ => 1
    einj := fun i j hij => by simpa using hij
    hk := fun i => ⟨one_pos, by rw [one_smul]; rfl⟩
    p0 := pt0.1
    z0 := fun l => ⟨(pt0.2 l).1, (pt0.2 l).2.trans ?_⟩
    p2 := fun R hR => ?_
    e2n := fun R hR => ?_
    z2 := fun R hR l => ?_
    kn := fun l => ?_ }⟩
  · -- (C2)
    have big : ∀ (p : Fin r × Bool), B.Known H.L' p.1 (cir (b + N * M p) k (2 * N)) (3 * N ^ 2) := by
      intro p
      have hc : ∀ (s : Bool) (i : Fin 4), ∃ t c, B.A t c = cellF (Lay.sq (b + N * M p) k (if s then N else 2 * N) i).1 (Lay.sq (b + N * M p) k (if s then N else 2 * N) i).2 ∧
          ∀ S, (p.1 ∈ S ↔ s = true) → B.valid H.L' t c S := by
        intro s i
        obtain ⟨t, c, e1, e2⟩ := H.cell (.inr (.inr (p, s, i)))
        refine ⟨t, c, ?_, fun S hS => e2 S fun l => ?_⟩
        · rw [e1]
          show cellF (b + N * (Lay.sq (M p) 0 (if s then 1 else 2) i).1) (k + N * ((lz s i : ℚ) : ℝ)) = _
          rw [hlz (M p)]
          congr 1 <;> cases s <;> fin_cases i <;> simp [Lay.sq] <;> ring
        · show 0 ≤ ev (fib (Lay.sq (M p) 0 (if s then 1 else 2) i).1 ((lz s i : ℚ) : ℝ) S) (L0 l)
          rw [hlz (M p)]
          have q9 := l9 p S i
          have es : (if p.1 ∈ S then (1 : ℝ) else 2) = if s then 1 else 2 := by
            by_cases hs : s = true
            · rw [if_pos hs, if_pos (hS.2 hs)]
            · rw [if_neg hs, if_neg fun h => hs (hS.1 h)]
          rw [es] at q9
          by_cases hl : l = .inr (.inr p)
          · rw [hl]; exact q9.1.ge
          · exact (q9.2 l hl).le
      constructor
      · intro g' hg'
        refine sq_known (by positivity) g' fun i => ?_
        obtain ⟨t, c, e1, e2⟩ := hc false i
        simp only [Bool.false_eq_true, ite_false, iff_false] at e1 e2
        rw [← e1]
        refine hg' t c ?_ e2
        rw [e1, cellF_apply]
        fin_cases i <;> simp [Lay.sq, cir] <;> ring
      · intro g' hg'
        have e0 : cir (b + N * M p) k (2 * N) + (3 * N ^ 2) • one = cir (b + N * M p) k N := by
          funext i; fin_cases i <;> simp [cir, one] <;> ring
        rw [e0] at hg' ⊢
        refine sq_known hN g' fun i => ?_
        obtain ⟨t, c, e1, e2⟩ := hc true i
        simp only [ite_true, iff_true] at e1 e2
        rw [← e1]
        refine hg' t c ?_ e2
        rw [e1, cellF_apply]
        fin_cases i <;> simp [Lay.sq, cir] <;> ring
    intro j
    refine ⟨.inr (.inr (j, false)), .inr (.inr (j, true)), _, _, 3 * N ^ 2, 3 * N ^ 2, lnk_SF hN _ _, lnk_SF hN _ _, by positivity, by positivity, cir_li ?_, big (j, false), big (j, true)⟩
    intro h
    have : (M (j, false) : ℝ) = M (j, true) := by
      have : N * ((M (j, false) : ℝ) - M (j, true)) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 this).resolve_left hN]
    exact l8 j (by exact_mod_cast this)
  · -- the zeros of q0
    rcases l with (i | R) | l
    · refine iff_of_true ?_ ⟨i, rfl⟩
      show ev F.q0 (F.J (φ (1, G i))) = 0
      rw [s2, W.hφ, mul_zero]
    · refine iff_of_false ?_ (by simp)
      show ¬ ev F.q0 (F.w' R) = 0
      rw [F.w0]; exact one_ne_zero
    · exact iff_of_false (l2 none l).ne' (by simp)
  · obtain ⟨s, s1, s2⟩ := F.J1 ⟨R, hR⟩
    exact (pt (some ⟨R, hR⟩) (g R) s s1 s2).1
  · rw [dif_pos hR]; simp
  · obtain ⟨s, s1, s2⟩ := F.J1 ⟨R, hR⟩
    have q := (pt (some ⟨R, hR⟩) (g R) s s1 s2).2 l
    refine ⟨q.1, q.2.trans ?_⟩
    rw [dif_pos hR]
    rcases l with (i | R') | l
    · have : ev (F.q ⟨R, hR⟩) (F.J (φ (1, G i))) = 0 ↔ i ∈ R := by
        rw [s2, mul_eq_zero, or_iff_right s1.ne']; exact ((W.hg R hR).2 i).2
      refine Iff.trans this ?_
      simp
    · by_cases h' : R' = ⟨R, hR⟩
      · subst h'
        exact iff_of_true (F.w1 _) (.inl rfl)
      · refine iff_of_false (F.w2 ⟨R, hR⟩ R' h').ne' ?_
        simp [h']
    · exact iff_of_false (l2 (some ⟨R, hR⟩) l).ne' (by simp)
  · rcases l with c | l
    · exact ka c
    · exact kc l

end

end PT4.Dim
