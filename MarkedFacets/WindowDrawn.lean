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
The caption of Figure 17 (the window for d = 5, r = 1): the columns of the rim cells and the signs of the steep caps.
Each theorem carries the printed words, a hand proof and a fidelity statement. No cited theorem.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `rim_signs` STRONGER. `cap_disc`, `drawn_discs`, `rim_columns` and `drawn_columns` are WEAKER, each alone; the words that they leave out are in WindowWords.lean.
-/

open Module Filter Topology PaperM
open PT4.Dim (F5 FF)

namespace MarkedFacets.Remarks

/-- **The sign of a steep cap at a cell.**

PRINTED (caption of Figure 17): "(c) The steep caps of one pin $\pi$, with $\xi=K(x-x_0)$. Each is $\le0$ in one disc, which depends only slightly on the level."

HAND PROOF. At the column x = x₀ + ξ/K one has X = x² and K²(x - x₀)² = ξ²; in the row z one has Z = z². With C = i+1, w = z - z₀ and the start values,
Y_i = ξ² - 2ρCξ + z² - Z₀ - (2z₀ + ρ(C²-1)) w + b_i·(s - s₀). Complete the two squares and use 4C² + (C²-1)² = (C²+1)².

FIDELITY. An identity, so it gives the sign at every cell: Y_i ≤ 0 exactly in the disc with centre (ρC, z₀ + ρ(C²-1)/2) and squared radius
(ρ(C²+1)/2)² + Z₀ - z₀² - b_i·(s - s₀); the level s enters only the last term. For every r, every ρ and pin, at the start values (the caption: "at the start values"). -/
theorem cap_disc {r : ℕ} (ρ z0 Z0 : ℝ) (s0 : Fin r → ℝ) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin (r + 2)) (ξ z : ℝ) (s : Fin r → ℝ) :
    ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) =
      (ξ - ρ * ((i : ℝ) + 1)) ^ 2 + (z - z0 - ρ * (((i : ℝ) + 1) ^ 2 - 1) / 2) ^ 2 -
        ((ρ * (((i : ℝ) + 1) ^ 2 + 1) / 2) ^ 2 + Z0 - z0 ^ 2 - ∑ j, (p0 (r := r) ρ z0 i).2.2.2 j * (s j - s0 j)) := by
  rw [ev_Yc]
  unfold Dl
  simp only [p0]
  field_simp
  ring

/-- **The three discs as drawn.**

PRINTED (caption of Figure 17): "(c) The steep caps of one pin $\pi$, with $\xi=K(x-x_0)$. Each is $\le0$ in one disc, which depends only slightly on the level."
The drawn data: the centres (1,0), (2,3/2), (3,4), the radii 1, 5/2, 5, and the lowest points at height -1 (labels ρ, 2ρ, 3ρ and -ρ).

HAND PROOF. Divide the identity `cap_disc` by ρ²: the centre is (C, (C²-1)/2) and the radius (C²+1)/2, and C = 1, 2, 3 gives the data. The lowest point is (C²-1)/2 - (C²+1)/2 = -1.

FIDELITY. The drawing is in the units ρ and shows the disc without the term Z₀ - z₀² - b_i·(s - s₀), which is bounded and is divided by ρ² here ("depends only slightly on the level"). r = 1. -/
theorem drawn_discs (ρ z0 Z0 : ℝ) (s0 : Fin 1 → ℝ) (hρ : 0 < ρ) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ) (i : Fin 3) (ξ z : ℝ) (s : Fin 1 → ℝ) :
    (ev (x0 + ξ / K) ((x0 + ξ / K) ^ 2) z (z ^ 2) s (Yc K x0 z0 Z0 s0 (p0 ρ z0 i)) ≤ 0 ↔
      (ξ / ρ - ![1, 2, 3] i) ^ 2 + ((z - z0) / ρ - ![0, 3 / 2, 4] i) ^ 2 ≤
        (![1, 5 / 2, 5] i : ℝ) ^ 2 + (Z0 - z0 ^ 2 - ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (s j - s0 j)) / ρ ^ 2) ∧
    (![0, 3 / 2, 4] i : ℝ) - ![1, 5 / 2, 5] i = -1 := by
  have e1 : (![1, 2, 3] i : ℝ) = (i : ℝ) + 1 := by fin_cases i <;> norm_num
  have e2 : (![0, 3 / 2, 4] i : ℝ) = (((i : ℝ) + 1) ^ 2 - 1) / 2 := by fin_cases i <;> norm_num
  have e3 : (![1, 5 / 2, 5] i : ℝ) = (((i : ℝ) + 1) ^ 2 + 1) / 2 := by fin_cases i <;> norm_num
  refine ⟨?_, by rw [e2, e3]; ring⟩
  rw [cap_disc ρ z0 Z0 s0 hK, e1, e2, e3]
  generalize ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (s j - s0 j) = t
  generalize (i : ℝ) + 1 = C
  have h2 : (0 : ℝ) < ρ ^ 2 := by positivity
  rw [← sub_nonpos, ← sub_nonpos (a := (ξ / ρ - C) ^ 2 + _)]
  have key : (ξ / ρ - C) ^ 2 + ((z - z0) / ρ - (C ^ 2 - 1) / 2) ^ 2 - (((C ^ 2 + 1) / 2) ^ 2 + (Z0 - z0 ^ 2 - t) / ρ ^ 2) =
      ((ξ - ρ * C) ^ 2 + (z - z0 - ρ * (C ^ 2 - 1) / 2) ^ 2 - ((ρ * (C ^ 2 + 1) / 2) ^ 2 + Z0 - z0 ^ 2 - t)) / ρ ^ 2 := by
    field_simp
    ring
  rw [key, sub_zero, div_le_iff₀ h2, zero_mul]

/-- **The signs of the steep caps at the rim cells.**

PRINTED (caption of Figure 17): "White circles: cells with a level at which a cap is $0$." and "A circle stands for five rim cells".

HAND PROOF. A rim cell of Y_i is a zero of Y_i. There ξ is within √2 of ρ(i+1) and the bracket of another cap is below 2, so the other cap is positive (Step (a); `st_steep_abd` at the start values).

FIDELITY. The five cells of each cap are `rcell .. (p0 ρ z0 i) c`, c ∈ Option (RP 1). For all pins near (z₀ near 0, Z₀ near 1, s₀ near 1/2) and all K ≠ 0, at the start values; d = 5, r = 1. -/
theorem rim_signs {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) {K : ℝ} (hK : K ≠ 0) (x0 : ℝ)
    (i l : Fin 3) (c : Option (RP 1)) :
    (l = i → rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c (Yc K x0 z0 Z0 s0 (p0 ρ z0 l)) = 0) ∧
    (l ≠ i → 0 < rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c (Yc K x0 z0 Z0 s0 (p0 ρ z0 l))) := by
  have := (st_steep_abd h hp).self_of_nhds K x0 hK
  exact ⟨fun e => e ▸ this.1 i c, fun ne => this.2.1 i l ne c⟩

/-- The column numbers ξ of the five rim cells of a cap: `none` is the smaller zero in the first rim row. -/
noncomputable def rimXi (R : RP 1 → ℝ) (z0 Z0 : ℝ) (s0 : Fin 1 → ℝ) (p : SP 1) : Option (RP 1) → ℝ
  | none => rm R z0 Z0 s0 p
  | some k => rt R z0 Z0 s0 p k

/-- **The columns of the rim cells as drawn.**

PRINTED (caption of Figure 17): "(d) The zeros of $Y_2$ near the rim rows, against $\xi$. The rim cells are both zeros in $R_1$ and the larger ones in $R_2,R_3$ for $J=\emptyset$, and the larger one in $R_4$ for $J=\{1\}$."

HAND PROOF. In the row R_k and the level J the cap is (ξ - ρC)² - B with C = i+1 and B = ρ(C²+1)ε - ε² + Z₀ - z₀² - b_i·(1_J - s₀), ε = R_k + ρ - z₀, and 1/2 < B < 2 (`bracket`).
So the zeros are ρC ∓ √B. B increases with ε (the difference is (ε - ε')(ρ(C²+1) - ε - ε') > 0), so ρ₁ > ρ₂ > ρ₃ gives the order of the columns in R₁, R₂, R₃.
For R₄: ε₄ < ε₃ and b_i·e₁ ≥ 0 (it is 0 for i = 0, 1 and 1/2 for i = 2), so B₄ < B₃. All columns of the cap i are within √2 of ρC, so those of different caps are apart, as ρ ≥ 900.

FIDELITY. The column of a cell is x₀ + ξ/K, here with K > 0, and the cell is the evaluation `rc R K x0 k ξ` (the last clause says that `rcell` is that cell).
The hypothesis h4 is the printed ϑ₃ > ϑ₄ of the text; `RimRows` records only ϑ₁ > ϑ₂ > ϑ₃. r = 1. The statement is for all three caps, the panel (d) draws Y₂. -/
theorem rim_columns {ρ : ℝ} {R : RP 1 → ℝ} (h : RimRows ρ R) (h4 : R (.inr 0) < R (.inl 2)) {z0 Z0 : ℝ} {s0 : Fin 1 → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    let X := fun (i : Fin 3) (c : Option (RP 1)) => rimXi R z0 Z0 s0 (p0 ρ z0 i) c
    (∀ i, X i none < ρ * ((i : ℝ) + 1) ∧ ρ * ((i : ℝ) + 1) < X i (some (.inr 0)) ∧ X i (some (.inr 0)) < X i (some (.inl 2)) ∧
      X i (some (.inl 2)) < X i (some (.inl 1)) ∧ X i (some (.inl 1)) < X i (some (.inl 0))) ∧
    (∀ i l : Fin 3, i < l → ∀ c c', X i c < X l c') ∧
    (∀ K x0 : ℝ, 0 < K → Function.Injective (fun q : Fin 3 × Option (RP 1) => x0 + X q.1 q.2 / K) ∧
      ∀ (i : Fin 3) (c : Option (RP 1)), rcell R K x0 z0 Z0 s0 (p0 ρ z0 i) c = rc R K x0 (c.getD (.inl 0)) (X i c)) := by
  intro X
  obtain ⟨b1, b0⟩ := h.big
  have B := fun i k => bracket h hp i k
  have z1 := abs_le.1 hp.hz
  have e8 : 1 / (8 * ρ * (((1 : ℕ) : ℝ) + 3) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  -- the bracket increases with the rim row, and drops with the level
  have diff : ∀ (i : Fin 3) (k k' : RP 1), R k' < R k →
      0 ≤ ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (PaperM.lev k' j - PaperM.lev k j) →
      (p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k' < (p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k := by
    intro i k k' lt lv
    have C1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
    have key : ((p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k) - ((p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k')
        = (R k - R k') * (ρ * (((i : ℝ) + 1) ^ 2 - 1) + 2 * z0 - R k - R k') +
          ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (PaperM.lev k' j - PaperM.lev k j) := by
      unfold Dk Dl
      simp only [Fin.sum_univ_one, p0]
      ring
    have p1 := h.pos k
    have p2 := h.pos k'
    have l1 := h.lt k
    have l2 := h.lt k'
    have pos : 0 < ρ * (((i : ℝ) + 1) ^ 2 - 1) + 2 * z0 - R k - R k' := by
      have : 0 ≤ ρ * (((i : ℝ) + 1) ^ 2 - 1) := mul_nonneg b0.le (by nlinarith)
      linarith [z1.1]
    have := mul_pos (sub_pos.2 lt) pos
    linarith
  have lv0 : ∀ (i : Fin 3) (a b : Fin 3), ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (PaperM.lev (.inl a) j - PaperM.lev (.inl b : RP 1) j) = 0 := by
    intro i a b; simp [PaperM.lev]
  have lv4 : ∀ i : Fin 3, 0 ≤ ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (PaperM.lev (.inr 0) j - PaperM.lev (.inl 2 : RP 1) j) := by
    intro i
    simp only [Fin.sum_univ_one, p0, PaperM.lev, Pi.single_eq_same, sub_zero, mul_one]
    split <;> norm_num
  have sq : ∀ (i : Fin 3) (k : RP 1), 0 < √((p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k) ∧
      √((p0 (r := 1) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k) < 2 := fun i k => by
    refine ⟨Real.sqrt_pos.2 (by linarith [(B i k).1]), ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]; linarith [(B i k).2]
  have cen : ∀ i : Fin 3, (p0 (r := 1) ρ z0 i).1 = ρ * ((i : ℝ) + 1) := fun i => rfl
  have ord : ∀ i, X i none < ρ * ((i : ℝ) + 1) ∧ ρ * ((i : ℝ) + 1) < X i (some (.inr 0)) ∧ X i (some (.inr 0)) < X i (some (.inl 2)) ∧
      X i (some (.inl 2)) < X i (some (.inl 1)) ∧ X i (some (.inl 1)) < X i (some (.inl 0)) := by
    intro i
    have m : ∀ k k' : RP 1, R k' < R k → 0 ≤ ∑ j, (p0 (r := 1) ρ z0 i).2.2.2 j * (PaperM.lev k' j - PaperM.lev k j) →
        X i (some k') < X i (some k) := fun k k' lt lv => by
      show (p0 (r := 1) ρ z0 i).1 + _ < (p0 (r := 1) ρ z0 i).1 + _
      exact add_lt_add_right (Real.sqrt_lt_sqrt (by linarith [(B i k').1]) (diff i k k' lt lv)) _
    refine ⟨?_, ?_, m _ _ h4 (lv4 i), m _ _ h.d12 (lv0 i _ _).ge, m _ _ h.d01 (lv0 i _ _).ge⟩
    · show (p0 (r := 1) ρ z0 i).1 - _ < _
      rw [← cen]; linarith [(sq i (.inl 0)).1]
    · show _ < (p0 (r := 1) ρ z0 i).1 + _
      rw [← cen]; linarith [(sq i (.inr 0)).1]
  have near : ∀ (i : Fin 3) c, ρ * ((i : ℝ) + 1) - 2 < X i c ∧ X i c < ρ * ((i : ℝ) + 1) + 2 := by
    intro i c
    rcases c with _ | k
    · show _ < (p0 (r := 1) ρ z0 i).1 - _ ∧ (p0 (r := 1) ρ z0 i).1 - _ < _
      have := sq i (.inl 0); rw [← cen]; constructor <;> linarith [this.1, this.2]
    · show _ < (p0 (r := 1) ρ z0 i).1 + _ ∧ (p0 (r := 1) ρ z0 i).1 + _ < _
      have := sq i k; rw [← cen]; constructor <;> linarith [this.1, this.2]
  have apart : ∀ i l : Fin 3, i < l → ∀ c c', X i c < X l c' := by
    intro i l il c c'
    have : ((i : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast (Fin.lt_def.1 il)
    have := mul_le_mul_of_nonneg_left (show ((i : ℕ) : ℝ) + 1 + 1 ≤ ((l : ℕ) : ℝ) + 1 by linarith) b0.le
    linarith [(near i c).2, (near l c').1]
  refine ⟨ord, apart, fun K x0 hK => ⟨?_, fun i c => by cases c <;> rfl⟩⟩
  rintro ⟨i, c⟩ ⟨l, c'⟩ q
  have q' : X i c = X l c' := (div_left_inj' hK.ne').1 (add_left_cancel q)
  have il : i = l := by
    rcases lt_trichotomy i l with a | a | a
    · exact absurd q' (apart i l a c c').ne
    · exact a
    · exact absurd q'.symm (apart l i a c' c).ne
  subst il
  obtain ⟨o0, o4, o3, o2, o1⟩ := ord i
  have e : ∀ c : Option (RP 1), c = none ∨ c = some (.inr 0) ∨ c = some (.inl 2) ∨ c = some (.inl 1) ∨ c = some (.inl 0) := by
    rintro (_ | (k | k))
    · exact Or.inl rfl
    · fin_cases k <;> simp
    · simp [Subsingleton.elim k 0]
  have : c = c' := by
    rcases e c with a | a | a | a | a <;> rcases e c' with a' | a' | a' | a' | a' <;> subst a a' <;> first
      | rfl
      | (exfalso; linarith)
  rw [this]

/-- The rim rows of the drawing: ρ = 1600 and ϑ_k = (5 - k) / 10⁶. -/
noncomputable def drawnR : RP 1 → ℝ := Sum.elim ![-1600 + 4 / 1000000, -1600 + 3 / 1000000, -1600 + 2 / 1000000] fun _ => -1600 + 1 / 1000000

/-- A bound for a square root from two squares. Hand proof: if (a - ε)² < B < (a + ε)² with a > ε = 10⁻⁶, then a - ε < √B < a + ε, because the root is increasing. -/
theorem abs_sqrt_sub_lt {B a : ℝ} (ha : 1 / 1000000 < a) (h1 : (a - 1 / 1000000) ^ 2 < B) (h2 : B < (a + 1 / 1000000) ^ 2) :
    |√B - a| < 1 / 1000000 := by
  have l : a - 1 / 1000000 < √B := (Real.lt_sqrt (by linarith)).2 h1
  have u : √B < a + 1 / 1000000 := (Real.sqrt_lt' (by linarith)).2 h2
  rw [abs_lt]; constructor <;> linarith

/-- **The numbers of panel (d).**

PRINTED (caption of Figure 17): "(d) The zeros of $Y_2$ near the rim rows, against $\xi$. The rim cells are both zeros in $R_1$ and the larger ones in $R_2,R_3$ for $J=\emptyset$, and the larger one in $R_4$ for $J=\{1\}$."
The drawn data: the circles at ξ - 3ρ = ±1.146298 (R₁), 1.139298 (R₂), 1.132254 (R₃), 0.875214 (R₄); the two curves of zeros of Y₂ from ±1.118034 to ±1.153256 (J = ∅) and from ±0.866025 to ±0.911043 (J = {1}).

HAND PROOF. With ρ = 1600, ϑ_k = (5-k)/10⁶ and the pin z₀ = 0, Z₀ = 1, s₀ = 1/2 the bracket of Y₂ is 1 + 16000 ε - ε² + 1/4 for J = ∅ and 1/2 less for J = {1}. So the offsets are ±√B, and each
printed decimal a satisfies (a - 10⁻⁶)² < B < (a + 10⁻⁶)². The curves end at ε = 0 and ε = 5·10⁻⁶.

FIDELITY. The caption names no ρ, ϑ or pin; the values here are a choice that satisfies the conditions of the text (first two clauses) and gives the drawn numbers to within 10⁻⁶. The drawn heights of the rows are not to scale, as printed, and are not stated. -/
theorem drawn_columns :
    let s0 : Fin 1 → ℝ := fun _ => 1 / 2
    let p := p0 (r := 1) 1600 0 2
    let t := fun (R : RP 1 → ℝ) (k : RP 1) => rt R 0 1 s0 p k - 3 * 1600
    RimRows 1600 drawnR ∧ PinNear 1600 0 1 s0 ∧ drawnR (.inr 0) < drawnR (.inl 2) ∧
    |t drawnR (.inl 0) - 1.146298| < 1 / 1000000 ∧ |(rm drawnR 0 1 s0 p - 3 * 1600) - (-1.146298)| < 1 / 1000000 ∧
    |t drawnR (.inl 1) - 1.139298| < 1 / 1000000 ∧ |t drawnR (.inl 2) - 1.132254| < 1 / 1000000 ∧ |t drawnR (.inr 0) - 0.875214| < 1 / 1000000 ∧
    |t (fun _ => -1600) (.inl 0) - 1.118034| < 1 / 1000000 ∧ |t (fun _ => -1600 + 5 / 1000000) (.inl 0) - 1.153256| < 1 / 1000000 ∧
    |t (fun _ => -1600) (.inr 0) - 0.866025| < 1 / 1000000 ∧ |t (fun _ => -1600 + 5 / 1000000) (.inr 0) - 0.911043| < 1 / 1000000 := by
  intro s0 p t
  have c : p.1 = 3 * 1600 := by simp only [p, p0]; norm_num
  have T : ∀ (R : RP 1 → ℝ) k, t R k = √(p.1 ^ 2 - Dk R 0 1 s0 p k) := fun R k => by simp only [t, rt]; rw [c]; ring
  have M : rm drawnR 0 1 s0 p - 3 * 1600 = -√(p.1 ^ 2 - Dk drawnR 0 1 s0 p (.inl 0)) := by simp only [rm]; rw [c]; ring
  have E : ∀ (R : RP 1 → ℝ) (k : RP 1), p.1 ^ 2 - Dk R 0 1 s0 p k =
      16000 * (R k + 1600) - (R k + 1600) ^ 2 + 1 - (PaperM.lev k 0 - 1 / 2) / 2 := fun R k => by
    unfold Dk Dl
    simp only [p, p0, s0, Fin.sum_univ_one]
    norm_num
    ring
  have l0 : ∀ a : Fin 3, PaperM.lev (.inl a : RP 1) 0 = 0 := fun a => rfl
  have l1 : PaperM.lev (.inr 0 : RP 1) 0 = 1 := by simp [PaperM.lev]
  have d0 : drawnR (.inl 0) = -1600 + 4 / 1000000 := rfl
  have d1 : drawnR (.inl 1) = -1600 + 3 / 1000000 := rfl
  have d2 : drawnR (.inl 2) = -1600 + 2 / 1000000 := rfl
  have d3 : drawnR (.inr 0) = -1600 + 1 / 1000000 := rfl
  refine ⟨⟨by norm_num, ?_, ?_, by rw [d0, d1]; norm_num, by rw [d1, d2]; norm_num⟩, ⟨by norm_num, by norm_num, fun j => by norm_num [s0]⟩,
    by rw [d2, d3]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · fin_cases k <;> simp [drawnR]
    · simp [drawnR]
  · rintro (k | k)
    · fin_cases k <;> simp [drawnR] <;> norm_num
    · simp [drawnR]; norm_num
  · rw [T, E, d0, l0]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [M, E, d0, l0, neg_sub_neg, abs_sub_comm]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, d1, l0]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, d2, l0]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, d3, l1]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, l0]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, l0]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, l1]; apply abs_sqrt_sub_lt <;> norm_num
  · rw [T, E, l1]; apply abs_sqrt_sub_lt <;> norm_num

end MarkedFacets.Remarks
