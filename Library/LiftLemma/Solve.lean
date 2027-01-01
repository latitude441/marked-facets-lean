/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Exact

/-!
# From weights to a lifted drawing

=== HAND PROOF
The weights live in the convex set `Om` (1 on the three base edges; these do not matter). The harmonic extension `sol w v` of values `v` on the triangle is unique by the maximum principle, so it is a matrix inverse and continuous in
`w`. Let `u_0, u_1, u_2` extend the unit vectors, `X = u_1`, `Y = u_2`. The flux `N d e = sum_j w (t d) j (u_e j - u_e (t d))` is symmetric (Green). The stress `s = w` off the base and `s (t d) (t e) = w - N d e` on it is in equilibrium at all vertices. So the
affine functions `s i j * D i j` form a flow without sources, and `exact` integrates them to facet functions `l` with `l F0 = 0`; they are continuous, as sums along a path of facets. At a vertex all facet functions agree; this is the height.
-/

@[expose] public section

open Relation Finset Matrix

namespace LiftLemma

variable {I Φ : Type}

open Classical in
/-- All combinatorial facts about the boundary of a 3-polytope with a base triangle `t`, with base facet `F0` on the right of `t 0 → t 1 → t 2`. -/
structure Web.Sphere [Fintype I] (W : Web I Φ) (F0 : Φ) (t : Fin 3 → I) : Prop where
  sph : W.Spherical
  cyc : W.Cycles F0
  con : W.ThreeConnected
  ti : Function.Injective t
  adj : ∀ d e, d ≠ e → W.Adj (t d) (t e)
  only : ∀ i j, W.Adj i j → W.L j i = F0 → (i = t 0 ∧ j = t 1) ∨ (i = t 1 ∧ j = t 2) ∨ (i = t 2 ∧ j = t 0)
  base : ∀ d, W.L (t (d + 1)) (t d) = F0
  att : ∀ v, W.At v F0 ↔ ∃ d, v = t d
  cancel : ∀ (g : Φ → ℝ) i, ∑ j, (if W.Adj i j then g (W.L i j) - g (W.L j i) else 0) = 0

/-- The weights, normalized to 1 on the base edges. -/
def Om (W : Web I Φ) (t : Fin 3 → I) : Set (I → I → ℝ) := {w | W.Weight w ∧ ∀ d e, d ≠ e → w (t d) (t e) = 1}

theorem om_convex (W : Web I Φ) (t : Fin 3 → I) : Convex ℝ (Om W t) := fun w hw w' hw' a b a0 b0 ab => by
  refine ⟨⟨fun i j => ?_, fun i j h => ?_, fun i j h => ?_⟩, fun d e h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hw.1.symm i j, hw'.1.symm i j]
  · have p := hw.1.pos i j h; have p' := hw'.1.pos i j h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · rw [zero_add] at ab; rw [ab]; linarith
    · have := mul_pos a1 p; have := mul_nonneg b0 p'.le; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, hw.1.zero i j h, hw'.1.zero i j h, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, hw.2 d e h, hw'.2 d e h, smul_eq_mul, mul_one, ab]

variable [Fintype I] {W : Web I Φ} {F0 : Φ} {t : Fin 3 → I}

/-- The sum of the weighted differences at a vertex. -/
def lap (w : I → I → ℝ) (f : I → ℝ) (i : I) : ℝ := ∑ j, w i j * (f j - f i)

theorem green {w : I → I → ℝ} (hw : ∀ i j, w i j = w j i) (u v : I → ℝ) : ∑ i, v i * lap w u i = ∑ i, u i * lap w v i := by
  have e : ∀ u v : I → ℝ, ∑ i, v i * lap w u i = (∑ i, ∑ j, w i j * u j * v i) - ∑ i, ∑ j, w i j * u i * v i := fun u v => by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [lap, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, e, sum_comm]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hw j i]; ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem harm_zero (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) {f : I → ℝ} (h : Harm w t f) (z : ∀ d, f (t d) = 0) : f = 0 := by
  funext i
  refine le_antisymm ?_ ?_
  · by_contra n; push Not at n
    obtain ⟨d, hd, _⟩ := pos_reaches hw K.con h n
    exact hd.ne' (z d)
  · by_contra n; push Not at n
    obtain ⟨d, hd, _⟩ := pos_reaches hw K.con h.neg (i := i) (by simpa using n)
    have hd' : 0 < - f (t d) := hd
    rw [z d] at hd'; simp at hd'

theorem harm_unique (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) {f g : I → ℝ} (h : Harm w t f) (h' : Harm w t g) (z : ∀ d, f (t d) = g (t d)) : f = g := by
  have := harm_zero K hw (f := f - g) (fun i hi => by
    have a := h i hi; have b := h' i hi
    have e : ∀ j, w i j * ((f - g) j - (f - g) i) = w i j * (f j - f i) - w i j * (g j - g i) := fun j => by simp only [Pi.sub_apply]; ring
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, a, b, sub_zero]) fun d => by rw [Pi.sub_apply, z, sub_self]
  exact sub_eq_zero.1 this

open Classical in
/-- The matrix of the boundary problem. -/
noncomputable def mat (t : Fin 3 → I) (w : I → I → ℝ) : Matrix I I ℝ := fun i j => if ∃ d, i = t d then (if i = j then 1 else 0) else w i j - if i = j then ∑ k, w i k else 0

open Classical in
/-- Boundary values, zero elsewhere. -/
noncomputable def rhs (t : Fin 3 → I) (v : Fin 3 → ℝ) (i : I) : ℝ := if h : ∃ d, i = t d then v h.choose else 0

open Classical in
theorem mat_mul (w : I → I → ℝ) (f : I → ℝ) (i : I) : (mat t w *ᵥ f) i = if ∃ d, i = t d then f i else lap w f i := by
  by_cases h : ∃ d, i = t d
  · have e : ∀ j, mat t w i j = if i = j then 1 else 0 := fun j => if_pos h
    rw [if_pos h]; unfold Matrix.mulVec dotProduct
    simp [e]
  · have e : ∀ j, mat t w i j = w i j - if i = j then ∑ k, w i k else 0 := fun j => if_neg h
    rw [if_neg h]; unfold Matrix.mulVec dotProduct lap
    simp only [e, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring

open Classical in
theorem mat_det (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) : (mat t w).det ≠ 0 := by
  intro h
  obtain ⟨f, f0, hf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine f0 (harm_zero K hw (fun i hi => ?_) fun d => ?_)
  · have := congrFun hf i
    rw [mat_mul, if_neg (by push Not; exact hi)] at this
    exact this
  · have := congrFun hf (t d)
    rw [mat_mul, if_pos ⟨d, rfl⟩] at this
    exact this

open Classical in
/-- The harmonic extension. -/
noncomputable def sol (t : Fin 3 → I) (v : Fin 3 → ℝ) (w : I → I → ℝ) : I → ℝ := (mat t w)⁻¹ *ᵥ rhs t v

theorem sol_spec (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (v : Fin 3 → ℝ) : Harm w t (sol t v w) ∧ ∀ d, sol t v w (t d) = v d := by
  classical
  have e : mat t w *ᵥ sol t v w = rhs t v := by
    unfold sol
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (mat_det K hw)), Matrix.one_mulVec]
  refine ⟨fun i hi => ?_, fun d => ?_⟩
  · have := congrFun e i
    have n : ¬ ∃ d, i = t d := by push Not; exact hi
    rw [mat_mul, if_neg n, rhs, dif_neg n] at this
    exact this
  · have := congrFun e (t d)
    have n : ∃ d', t d = t d' := ⟨d, rfl⟩
    rw [mat_mul, if_pos n, rhs, dif_pos n] at this
    rw [this]; congr 1; exact (K.ti n.choose_spec).symm

theorem sol_cont (K : W.Sphere F0 t) (v : Fin 3 → ℝ) (i : I) : Continuous fun w : Om W t => sol t v w.1 i := by
  classical
  have cm : Continuous fun w : Om W t => mat t w.1 := continuous_matrix fun i j => by
    have c : ∀ i j, Continuous fun w : Om W t => w.1 i j := fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    unfold mat
    split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact (c i j).sub (continuous_finsetSum _ fun k _ => c i k)
    · exact (c i j).sub continuous_const
  have ci : Continuous fun w : Om W t => (mat t w.1)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (cm.matrix_det.inv₀ fun w => mat_det K w.2.1).smul cm.matrix_adjugate
  exact (continuous_apply i).comp (ci.matrix_mulVec continuous_const)

/-! ## The stress -/

/-- The unit vectors of `Fin 3 → ℝ`. -/
def unit3 (d : Fin 3) : Fin 3 → ℝ := Pi.single d 1

/-- The flux from `t d` for the extension of the unit vector `e`. -/
noncomputable def flux (t : Fin 3 → I) (w : I → I → ℝ) (d e : Fin 3) : ℝ := lap w (sol t (unit3 e) w) (t d)

theorem flux_eq (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (d e : Fin 3) : ∑ i, sol t (unit3 d) w i * lap w (sol t (unit3 e) w) i = flux t w d e := by
  obtain ⟨_, a⟩ := sol_spec K hw (unit3 d)
  obtain ⟨b, _⟩ := sol_spec K hw (unit3 e)
  rw [sum_eq_single (t d)]
  · rw [a d, flux]; simp [unit3]
  · intro i _ hi
    by_cases h : ∃ d', i = t d'
    · obtain ⟨d', rfl⟩ := h
      rw [a d', unit3, Pi.single_eq_of_ne (fun q => hi (by rw [q])), zero_mul]
    · push Not at h
      have := b i h
      rw [show lap w (sol t (unit3 e) w) i = 0 from this, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem flux_symm (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (d e : Fin 3) : flux t w d e = flux t w e d := by
  rw [← flux_eq K hw, green hw.symm, flux_eq K hw]

theorem flux_sum (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (d : Fin 3) : flux t w d 0 + flux t w d 1 + flux t w d 2 = 0 := by
  have s := fun e => sol_spec K hw (unit3 e)
  have one : sol t (unit3 0) w = fun i => 1 - sol t (unit3 1) w i - sol t (unit3 2) w i := by
    refine harm_unique K hw (s 0).1 (fun i hi => ?_) fun d => ?_
    · have a := (s 1).1 i hi; have b := (s 2).1 i hi
      have e : ∀ j, w i j * ((1 - sol t (unit3 1) w j - sol t (unit3 2) w j) - (1 - sol t (unit3 1) w i - sol t (unit3 2) w i)) =
        - (w i j * (sol t (unit3 1) w j - sol t (unit3 1) w i)) - w i j * (sol t (unit3 2) w j - sol t (unit3 2) w i) := fun j => by ring
      rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_neg_distrib, a, b]; ring
    · simp only [(s _).2]; fin_cases d <;> simp [unit3]
  unfold flux
  rw [one]; unfold lap
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_eq_zero fun j _ => by ring

open Classical in
/-- The completed stress. -/
noncomputable def str (t : Fin 3 → I) (w : I → I → ℝ) (i j : I) : ℝ := w i j - ∑ d, ∑ e, if i = t d ∧ j = t e ∧ d ≠ e then flux t w d e else 0

theorem str_symm (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (i j : I) : str t w i j = str t w j i := by
  classical
  unfold str
  rw [hw.symm i j, sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  rw [flux_symm K hw d e]
  exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩ rfl rfl

theorem str_off {w : I → I → ℝ} {i j : I} (h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d) : str t w i j = w i j := by
  classical
  unfold str
  rw [sum_eq_zero fun d _ => sum_eq_zero fun e _ => if_neg fun q => ?_, sub_zero]
  rcases h with h | h
  exacts [h d q.1, h e q.2.1]

theorem str_base (K : W.Sphere F0 t) {w : I → I → ℝ} (d e : Fin 3) (h : d ≠ e) : str t w (t d) (t e) = w (t d) (t e) - flux t w d e := by
  classical
  unfold str
  congr 1
  rw [sum_eq_single d, sum_eq_single e, if_pos ⟨rfl, rfl, h⟩]
  · exact fun e' _ q => if_neg fun r => q (K.ti r.2.1).symm
  · exact fun q => absurd (mem_univ _) q
  · exact fun d' _ q => sum_eq_zero fun e' _ => if_neg fun r => q (K.ti r.1).symm
  · exact fun q => absurd (mem_univ _) q

theorem str_lap (K : W.Sphere F0 t) {w : I → I → ℝ} (f : I → ℝ) (d : Fin 3) :
    ∑ j, str t w (t d) j * (f j - f (t d)) = lap w f (t d) - ∑ e, if d ≠ e then flux t w d e * (f (t e) - f (t d)) else 0 := by
  classical
  have e1 : ∀ j, str t w (t d) j = w (t d) j - ∑ e, if j = t e ∧ d ≠ e then flux t w d e else 0 := fun j => by
    unfold str
    congr 1
    rw [sum_eq_single d]
    · exact sum_congr rfl fun e _ => if_congr ⟨fun q => q.2, fun q => ⟨rfl, q⟩⟩ rfl rfl
    · exact fun d' _ q => sum_eq_zero fun e' _ => if_neg fun r => q (K.ti r.1).symm
    · exact fun q => absurd (mem_univ _) q
  simp only [e1, sub_mul, sum_sub_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (t e)]
  · by_cases h : d ≠ e
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
    · rw [if_neg fun q => h q.2, if_neg h, zero_mul]
  · intro j _ hj; rw [if_neg fun q => hj q.1, zero_mul]
  · exact fun q => absurd (mem_univ _) q

/-- Equilibrium at all vertices. -/
theorem balance (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : W.Weight w) (a : Fin 3) (ha : a ≠ 0) (i : I) :
    ∑ j, str t w i j * (sol t (unit3 a) w j - sol t (unit3 a) w i) = 0 := by
  obtain ⟨hh, hv⟩ := sol_spec K hw (unit3 a)
  by_cases h : ∃ d, i = t d
  · obtain ⟨d, rfl⟩ := h
    rw [str_lap K, show lap w (sol t (unit3 a) w) (t d) = flux t w d a from rfl]
    have fs := flux_sum K hw d
    simp only [hv, Fin.sum_univ_three]
    fin_cases d <;> fin_cases a <;> simp_all [unit3] <;> linarith
  · push Not at h
    have := hh i h
    rw [sum_congr rfl fun j _ => by rw [str_off (Or.inl h)]]
    exact this

/-! ## The facet functions -/

/-- The coefficients of `D i j`. -/
def Dc (X Y : I → ℝ) (i j : I) : Fin 3 → ℝ := ![-(X j - X i) * Y i + (Y j - Y i) * X i, -(Y j - Y i), X j - X i]

omit [Fintype I] in
theorem ev_Dc (X Y : I → ℝ) (i j : I) (x y : ℝ) : ev (Dc X Y i j) x y = D X Y i j x y := by
  unfold ev Dc D; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem exists_l (K : W.Sphere F0 t) {s : I → I → ℝ} {X Y : I → ℝ} (ss : ∀ i j, s i j = s j i) (s0 : ∀ i j, ¬ W.Adj i j → s i j = 0)
    (bx : ∀ i, ∑ j, s i j * (X j - X i) = 0) (bY : ∀ i, ∑ j, s i j * (Y j - Y i) = 0) :
    ∃ l : Φ → Fin 3 → ℝ, l F0 = 0 ∧ ∀ i j, W.Adj i j → l (W.L j i) = l (W.L i j) + s i j • Dc X Y i j := by
  have ex : ∀ c : Fin 3, ∃ g : Φ → ℝ, ∀ i j, W.Adj i j → g (W.L i j) - g (W.L j i) = - (s i j * Dc X Y i j c) := fun c => by
    refine K.sph.exact (fun i j => - (s i j * Dc X Y i j c)) (fun i j => ?_) (fun i j h => by rw [s0 i j h]; ring) fun i => ?_
    · rw [ss j i]; fin_cases c <;> simp [Dc] <;> ring
    · have b1 := bx i; have b2 := bY i
      rw [sum_neg_distrib, neg_eq_zero]
      fin_cases c
      · have e : ∀ j, s i j * Dc X Y i j 0 = X i * (s i j * (Y j - Y i)) - Y i * (s i j * (X j - X i)) := fun j => by simp [Dc]; ring
        show ∑ j, s i j * Dc X Y i j 0 = 0
        rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, ← mul_sum, ← mul_sum, b1, b2]; ring
      · have e : ∀ j, s i j * Dc X Y i j 1 = - (s i j * (Y j - Y i)) := fun j => by simp [Dc]; ring
        show ∑ j, s i j * Dc X Y i j 1 = 0
        rw [sum_congr rfl fun j _ => e j, sum_neg_distrib, b2, neg_zero]
      · have e : ∀ j, s i j * Dc X Y i j 2 = s i j * (X j - X i) := fun j => by simp [Dc]
        show ∑ j, s i j * Dc X Y i j 2 = 0
        rw [sum_congr rfl fun j _ => e j, b1]
  choose g hg using ex
  refine ⟨fun F c => g c F - g c F0, funext fun c => sub_self _, fun i j a => funext fun c => ?_⟩
  have := hg c i j a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- The jumps determine the facet functions. -/
theorem l_unique (K : W.Sphere F0 t) {l l' : Φ → Fin 3 → ℝ} (h0 : l F0 = l' F0) (h : ∀ i j, W.Adj i j → l (W.L j i) - l (W.L i j) = l' (W.L j i) - l' (W.L i j)) : l = l' := by
  funext F
  induction K.cyc.dual F with
  | refl => exact h0
  | tail _ st ih =>
    obtain ⟨i, j, a, e1, e2⟩ := st
    have := h i j a
    rw [e1, e2, ih] at this
    exact sub_left_injective this

end LiftLemma
