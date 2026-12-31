/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import Library.MarkedFacetSteps.FacetChange
public import Library.MarkedFacetSteps.SlabTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the middle of part (3) of the proof of (∗): the projection of the slab and the width of the collar

HAND PROOF. A point of the slab in the slice `α + β = 1` is `(1 - s) p₀ + s p₁ + z`; the projection along `p₁ - p₀` is `z`. The slab is the set where all facet forms are `≥ 0` (`mem_cn`). A facet form `φ` has at this point the value `φ(p₀) + L(z) + s(φ(p₁) - φ(p₀))`, `L` linear (`val_eq`). It is `s` and `1 - s` for the two ends, and by (10.1) it increases with `s` for the others.
(1) If a point over `z` is in the slab, then `0 ≤ s ≤ 1`, and the point with `s = 1` is in the slab too, so `z` is in the second end (`end_one`). So the slab projects onto the second end.
(2) Over `z` the values `s` form a closed set that contains with `s` each value in `[s, 1]`. With `t(z)` its infimum it is `[t(z), 1]`.
(3) If a form `φ` other than those of the ends is `0` at the point, then `φ < 0` for smaller `s`, so `s = t(z)`. If moreover `z` were an inner point of the first end `D`, then `φ` would be `≥ 0` on `p₀ + D` with the value `0` at the inner point `p₀ + z` (as `φ(p₀) + L(z) ≥ 0` and `s ≥ 0`), so `φ(p₀) = 0` and `L = 0`, and `φ` would be a multiple of the form of the first end. Conversely let `z` be in the second end and not inside `D`, `s = t(z)`, and suppose that all other forms are positive there. If `s > 0`, then a smaller `s` is allowed, a contradiction. If `s = 0`, then all forms are `≥ 0` at `p₀ + z'` for `z'` near `z`, so `z` is an inner point of `D`, a contradiction.
(4) The points of the slab at which all forms of a set `T` are `0` are the combinations of the vertices with this property. Divide by `α + β > 0`. So the projection of a facet is the hull of its projected vertices. A point in the projections of two facets has `s = t(z)` for both, so it comes from a common point.
(5) On the facet of `φ` we have `s = -(φ(p₀) + L(z))/(φ(p₁) - φ(p₀))`. Put this into another form `ψ`: an affine function of `z` that is `≥ 0` on the cell of `φ` and is `0` exactly at the vertices on `ψ`.
Width: `T_s` takes `(p₀ + p₂)/N + 2d` to `p₀/N + p₂/(sN) + 2d`. The sum of the outer coordinates is `(s+1)/(sN)`. After division by it the last part is `2sN/(s+1) d`. A mixture of the points `p₀ + d_a` and of these points with the weights `λ_a`, `μ_a` projects to `Σ(λ_a + (1+ϱ)μ_a)d_a`, and the sum of these weights runs through `[1, 1+ϱ]`.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `slab_projection` SAME, `collar_width` STRONGER.
-/

open Matrix Filter Topology Set
open PT4.Dm (EV Pol)
open PL.M6.Change (SlabGrow pt)

namespace MarkedFacets.Remarks.Projection

set_option linter.unusedSectionVars false

/-- the cone of the vectors `x` -/
def Cn {W : Type} [Fintype W] (x : W → EV 5) : Set (EV 5) := {u | ∃ c : W → ℝ, (∀ w, 0 ≤ c w) ∧ u = ∑ w, c w • x w}

/-- **The slab of part (3), with its data**: a slab `x` from `D` to `D'` over `S` in the coordinates `α p₀ + β p₁ + z`, with the vertices `x y w`, the facet forms `m y f`, one table `Z`, the two ends `f0`, `f1`, and (10.1): each other facet form increases in the direction `p₁ - p₀`. -/
structure GrowSlab {S V V' W Φ : Type} [TopologicalSpace S] [Fintype W] [Fintype Φ] (D : S → V → EV 3) (D' : S → V' → EV 3) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ) : Prop where
  pol : ∀ y, Pol (x y) (m y)
  tab : ∀ y f w, m y f ⬝ᵥ x y w = 0 ↔ Z f w
  xc : ∀ w a, Continuous fun y => x y w a
  mc : ∀ f a, Continuous fun y => m y f a
  v0 : ∀ y v, x y (e v) = pt 1 0 (D y v)
  v1 : ∀ y v, x y (e' v) = pt 0 1 (D' y v)
  m0 : ∀ y, m y f0 = pt 0 1 0
  m1 : ∀ y, m y f1 = pt 1 0 0
  z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v
  z1 : ∀ w, Z f1 w ↔ ∃ v, w = e' v
  i0 : Function.Injective e
  i1 : Function.Injective e'
  grow : ∀ y f, f ≠ f0 → f ≠ f1 → m y f ⬝ᵥ pt 1 0 0 < m y f ⬝ᵥ pt 0 1 0

/-- these are the slabs of Step 10.a (`SlabGrow`) -/
theorem slabGrow_iff {S V V' : Type} [TopologicalSpace S] {D : S → V → EV 3} {D' : S → V' → EV 3} : SlabGrow D D' ↔
    ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ), GrowSlab D D' x m Z e e' f0 f1 := by
  constructor
  · rintro ⟨W, Φ, a, b, x, m, Z, e, e', f0, f1, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨W, Φ, a, b, x, m, Z, e, e', f0, f1, F.pol, F.tab, F.xr, F.lr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨W, Φ, a, b, x, m, Z, e, e', f0, f1, H⟩
    exact ⟨W, Φ, a, b, x, m, Z, e, e', f0, f1, ⟨H.pol, H.tab, H.xc, H.mc⟩, H.v0, H.v1, H.m0, H.m1, H.z0, H.z1, H.i0, H.i1, H.grow⟩

/-- the point over `z` at the height `s` -/
def above (z : EV 3) (s : ℝ) : EV 5 := pt (1 - s) s z

/-- the `ℝ³`-part -/
def low (u : EV 5) : EV 3 := fun k => u k.succ.succ

/-- the value of a form at the point over `z` at the height `s` -/
def val (q : EV 5) (z : EV 3) (s : ℝ) : ℝ := q 0 + ∑ k, q k.succ.succ * z k + s * (q 1 - q 0)

theorem dot_pt (q : EV 5) (a b : ℝ) (z : EV 3) : q ⬝ᵥ pt a b z = q 0 * a + q 1 * b + ∑ k, q k.succ.succ * z k := by
  simp only [dotProduct, pt, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, Fin.sum_univ_zero]
  exact (add_assoc _ _ _).symm

theorem val_eq (q : EV 5) (z : EV 3) (s : ℝ) : q ⬝ᵥ above z s = val q z s := by rw [above, dot_pt, val]; ring

theorem gap_eq (q : EV 5) : q ⬝ᵥ pt 0 1 0 - q ⬝ᵥ pt 1 0 0 = q 1 - q 0 := by rw [dot_pt, dot_pt]; simp

theorem pt_ext {a b a' b' : ℝ} {z z' : EV 3} (h : pt a b z = pt a' b' z') : a = a' ∧ b = b' ∧ z = z' :=
  ⟨congrFun h 0, congrFun h 1, funext fun k => congrFun h k.succ.succ⟩

theorem ext5 {u v : EV 5} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : low u = low v) : u = v := by
  funext i
  exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => congrFun h2 k) j) i

theorem sum_at {W : Type} [Fintype W] (c : W → ℝ) (x : W → EV 5) (i : Fin 5) : (∑ w, c w • x w) i = ∑ w, c w * x w i := by simp [Finset.sum_apply]

theorem sum_low {W : Type} [Fintype W] (c : W → ℝ) (x : W → EV 5) : low (∑ w, c w • x w) = ∑ w, c w • low (x w) := by
  funext k; simp [low, Finset.sum_apply]

theorem sum_dot {W : Type} [Fintype W] (q : EV 5) (c : W → ℝ) (x : W → EV 5) : q ⬝ᵥ ∑ w, c w • x w = ∑ w, c w * (q ⬝ᵥ x w) := by
  rw [dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]

/-- the height of the slab over `z`: the least `s` with a point of the slab over `z` -/
noncomputable def height {W : Type} [Fintype W] (x : W → EV 5) (z : EV 3) : ℝ := sInf {s | above z s ∈ Cn x}

/-- the projection of a vertex (as a ray, scaled to `α + β = 1`) along `p₁ - p₀` -/
noncomputable def shadow (u : EV 5) : EV 3 := (u 0 + u 1)⁻¹ • low u

/-- a hull as a set of combinations -/
theorem mem_hull {A : Type} [Fintype A] {n : ℕ} (P : A → EV n) (T : Set A) {c : A → ℝ} (c0 : ∀ a, 0 ≤ c a) (c1 : ∑ a, c a = 1) (cT : ∀ a, c a ≠ 0 → a ∈ T) : ∑ a, c a • P a ∈ convexHull ℝ (P '' T) := by
  classical
  have e : ∀ {M : Type} [AddCommMonoid M] (g : A → M), (∀ a, c a = 0 → g a = 0) → ∑ a, g a = ∑ a ∈ Finset.univ.filter (c · ≠ 0), g a := fun g hg =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ h => hg a (by simpa using h)).symm
  rw [e _ fun a h => by rw [h, zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => c0 a) ?_ fun a ha => subset_convexHull ℝ _ ⟨a, cT a (by simpa using ha), rfl⟩
  rw [← e _ fun a h => h]; exact c1

theorem of_hull {A : Type} [Fintype A] {n : ℕ} (P : A → EV n) (T : Set A) {z : EV n} (h : z ∈ convexHull ℝ (P '' T)) : ∃ c : A → ℝ, (∀ a, 0 ≤ c a) ∧ ∑ a, c a = 1 ∧ (∀ a, c a ≠ 0 → a ∈ T) ∧ z = ∑ a, c a • P a := by
  classical
  refine convexHull_min (t := {z | ∃ c : A → ℝ, (∀ a, 0 ≤ c a) ∧ ∑ a, c a = 1 ∧ (∀ a, c a ≠ 0 → a ∈ T) ∧ z = ∑ a, c a • P a}) ?_ ?_ h
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨Pi.single a 1, fun b => ?_, by simp, fun b hb => ?_, by simp [Pi.single_apply, ite_smul]⟩
    · by_cases q : b = a <;> simp [q]
    · by_contra q; exact hb (by rw [Pi.single_apply, ite_eq_right]; rintro rfl; exact q ha)
  · rintro _ ⟨c, c0, c1, c2, rfl⟩ _ ⟨d, d0, d1, d2, rfl⟩ a b a0 b0 ab
    refine ⟨fun i => a * c i + b * d i, fun i => add_nonneg (mul_nonneg a0 (c0 i)) (mul_nonneg b0 (d0 i)), ?_, fun i hi => ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c1, d1]; linarith
    · by_contra q
      have h1 : c i = 0 := by by_contra k; exact q (c2 i k)
      have h2 : d i = 0 := by by_contra k; exact q (d2 i k)
      exact hi (by simp [h1, h2])
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]

section
variable {S V V' W Φ : Type} [TopologicalSpace S] [Fintype V] [Fintype V'] [Fintype W] [Fintype Φ] {D : S → V → EV 3} {D' : S → V' → EV 3} {x : S → W → EV 5} {m : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
variable (H : GrowSlab D D' x m Z e e' f0 f1) (y : S)
include H

/-- the slab is the set where all facet forms are `≥ 0` -/
theorem mem_cn (u : EV 5) : u ∈ Cn (x y) ↔ ∀ f, 0 ≤ m y f ⬝ᵥ u := by
  constructor
  · rintro ⟨c, c0, rfl⟩ f
    rw [sum_dot]; exact Finset.sum_nonneg fun w _ => mul_nonneg (c0 w) ((H.pol y).nn f w)
  · intro h; exact (H.pol y).comp u h

theorem val0 (z : EV 3) (s : ℝ) : val (m y f0) z s = s := by rw [← val_eq, H.m0, dotProduct_comm, above, dot_pt]; simp [pt]
theorem val1 (z : EV 3) (s : ℝ) : val (m y f1) z s = 1 - s := by rw [← val_eq, H.m1, dotProduct_comm, above, dot_pt]; simp [pt]

theorem gap {f : Φ} (h0 : f ≠ f0) (h1 : f ≠ f1) : 0 < m y f 1 - m y f 0 := by
  rw [← gap_eq]; exact sub_pos.2 (H.grow y f h0 h1)

/-- the condition for a point over `z` -/
theorem mem_over (z : EV 3) (s : ℝ) : above z s ∈ Cn (x y) ↔ 0 ≤ s ∧ s ≤ 1 ∧ ∀ f, f ≠ f0 → f ≠ f1 → 0 ≤ val (m y f) z s := by
  rw [mem_cn H]
  constructor
  · intro h
    have h' := fun f => (val_eq (m y f) z s) ▸ h f
    exact ⟨by have := h' f0; rwa [val0 H] at this, by have := h' f1; rw [val1 H] at this; linarith, fun f _ _ => h' f⟩
  · rintro ⟨h0, h1, h2⟩ f
    rw [val_eq]
    by_cases q0 : f = f0
    · rw [q0, val0 H]; exact h0
    by_cases q1 : f = f1
    · rw [q1, val1 H]; linarith
    exact h2 f q0 q1

theorem coord (w : W) : 0 ≤ x y w 0 ∧ 0 ≤ x y w 1 ∧ (x y w 1 = 0 ↔ Z f0 w) ∧ (x y w 0 = 0 ↔ Z f1 w) := by
  have a : m y f0 ⬝ᵥ x y w = x y w 1 := by rw [H.m0, dotProduct_comm, dot_pt]; simp
  have b : m y f1 ⬝ᵥ x y w = x y w 0 := by rw [H.m1, dotProduct_comm, dot_pt]; simp
  exact ⟨b ▸ (H.pol y).nn f1 w, a ▸ (H.pol y).nn f0 w, by rw [← a]; exact H.tab y f0 w, by rw [← b]; exact H.tab y f1 w⟩

theorem total (w : W) : 0 < x y w 0 + x y w 1 := by
  obtain ⟨a, b, c, d⟩ := coord H y w
  rcases (add_nonneg a b).eq_or_lt with h | h
  · obtain ⟨v, rfl⟩ := (H.z0 w).1 (c.1 (by linarith))
    have : x y (e v) 0 = 1 := by rw [H.v0]; rfl
    linarith
  · exact h

/-- the points of the slab on given facets are the combinations of the vertices on them -/
theorem combos (T : Set Φ) {z : EV 3} : (∃ s, above z s ∈ Cn (x y) ∧ ∀ f ∈ T, m y f ⬝ᵥ above z s = 0) ↔ z ∈ convexHull ℝ ((fun w => shadow (x y w)) '' {w | ∀ f ∈ T, Z f w}) := by
  constructor
  · rintro ⟨s, ⟨c, c0, hc⟩, hT⟩
    have key : ∀ w, c w ≠ 0 → ∀ f ∈ T, Z f w := fun w hw f hf => by
      have := hT f hf
      rw [hc, sum_dot] at this
      have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (c0 w) ((H.pol y).nn f w)).1 this w (Finset.mem_univ w)
      exact (H.tab y f w).1 ((mul_eq_zero.1 this).resolve_left hw)
    have e1 : ∑ w, c w * (x y w 0 + x y w 1) = 1 := by
      have a := congrFun hc 0
      have b := congrFun hc 1
      rw [sum_at] at a b
      have a' : above z s 0 = 1 - s := rfl
      have b' : above z s 1 = s := rfl
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← a, ← b, a', b']; ring
    have e2 : z = ∑ w, (c w * (x y w 0 + x y w 1)) • shadow (x y w) := by
      have : z = low (above z s) := rfl
      rw [this, hc, sum_low]
      exact Finset.sum_congr rfl fun w _ => by rw [shadow, smul_smul, mul_assoc, mul_inv_cancel₀ (total H y w).ne', mul_one]
    rw [e2]
    exact mem_hull _ _ (fun w => mul_nonneg (c0 w) (total H y w).le) e1 fun w hw => key w (left_ne_zero_of_mul hw)
  · intro h
    obtain ⟨c, c0, c1, c2, rfl⟩ := of_hull _ _ h
    let g : W → ℝ := fun w => c w * (x y w 0 + x y w 1)⁻¹
    have g0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg (c0 w) (inv_pos.2 (total H y w)).le
    have eq : above (∑ w, c w • shadow (x y w)) (∑ w, g w * x y w 1) = ∑ w, g w • x y w := by
      have t : ∑ w, g w * x y w 0 + ∑ w, g w * x y w 1 = 1 := by
        rw [← Finset.sum_add_distrib, ← c1]
        exact Finset.sum_congr rfl fun w _ => by rw [← mul_add]; simp only [g]; rw [mul_assoc, inv_mul_cancel₀ (total H y w).ne', mul_one]
      refine ext5 ?_ ?_ ?_
      · rw [sum_at]; show 1 - _ = _; linarith
      · rw [sum_at]; rfl
      · rw [sum_low]; show ∑ w, c w • shadow (x y w) = _
        exact Finset.sum_congr rfl fun w _ => by rw [shadow, smul_smul]
    refine ⟨_, by rw [eq]; exact ⟨g, g0, rfl⟩, fun f hf => ?_⟩
    rw [eq, sum_dot]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases q : c w = 0
    · simp [g, q]
    · rw [(H.tab y f w).2 (c2 w q f hf), mul_zero]

theorem shadow0 (v : V) : shadow (x y (e v)) = D y v := by rw [H.v0]; funext k; simp [shadow, low, pt]
theorem shadow1 (v : V') : shadow (x y (e' v)) = D' y v := by rw [H.v1]; funext k; simp [shadow, low, pt]

/-- the first end is `p₀ + D` -/
theorem end_zero (z : EV 3) : above z 0 ∈ Cn (x y) ↔ z ∈ convexHull ℝ (range (D y)) := by
  have i : (fun w => shadow (x y w)) '' {w | ∀ f ∈ ({f0} : Set Φ), Z f w} = range (D y) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := (H.z0 w).1 (hw f0 rfl)
      exact ⟨v, (shadow0 H y v).symm⟩
    · rintro ⟨v, rfl⟩; exact ⟨e v, fun f hf => by rw [hf]; exact (H.z0 _).2 ⟨v, rfl⟩, shadow0 H y v⟩
  rw [← i, ← combos H y {f0}]
  constructor
  · intro h; exact ⟨0, h, fun f hf => by rw [hf, val_eq, val0 H]⟩
  · rintro ⟨s, h, k⟩
    have := k f0 rfl
    rw [val_eq, val0 H] at this
    rwa [this] at h

/-- the second end is `p₁ + D'` -/
theorem end_one (z : EV 3) : above z 1 ∈ Cn (x y) ↔ z ∈ convexHull ℝ (range (D' y)) := by
  have i : (fun w => shadow (x y w)) '' {w | ∀ f ∈ ({f1} : Set Φ), Z f w} = range (D' y) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := (H.z1 w).1 (hw f1 rfl)
      exact ⟨v, (shadow1 H y v).symm⟩
    · rintro ⟨v, rfl⟩; exact ⟨e' v, fun f hf => by rw [hf]; exact (H.z1 _).2 ⟨v, rfl⟩, shadow1 H y v⟩
  rw [← i, ← combos H y {f1}]
  constructor
  · intro h; exact ⟨1, h, fun f hf => by rw [hf, val_eq, val1 H, sub_self]⟩
  · rintro ⟨s, h, k⟩
    have := k f1 rfl
    rw [val_eq, val1 H] at this
    rwa [show s = 1 by linarith] at h

/-- larger heights stay in the slab -/
theorem up_closed {z : EV 3} {s s' : ℝ} (h : above z s ∈ Cn (x y)) (l : s ≤ s') (l1 : s' ≤ 1) : above z s' ∈ Cn (x y) := by
  obtain ⟨a, -, c⟩ := (mem_over H y z s).1 h
  refine (mem_over H y z s').2 ⟨a.trans l, l1, fun f q0 q1 => (c f q0 q1).trans ?_⟩
  have := mul_le_mul_of_nonneg_right l (gap H y q0 q1).le
  unfold val; linarith

omit H in
theorem val_cont (q : EV 5) : Continuous fun p : EV 3 × ℝ => val q p.1 p.2 := by unfold val; fun_prop

/-- (2) of the hand proof -/
theorem interval {z : EV 3} (hz : z ∈ convexHull ℝ (range (D' y))) : {s | above z s ∈ Cn (x y)} = Icc (height (x y) z) 1 ∧ height (x y) z ∈ Icc (0 : ℝ) 1 ∧ above z (height (x y) z) ∈ Cn (x y) := by
  have one := (end_one H y z).2 hz
  have cl : IsClosed {s | above z s ∈ Cn (x y)} := by
    have : {s | above z s ∈ Cn (x y)} = ⋂ f, {s | 0 ≤ val (m y f) z s} := by
      ext s; simp only [mem_iInter]; exact (mem_cn H y _).trans (forall_congr' fun f => by rw [val_eq]; rfl)
    rw [this]
    exact isClosed_iInter fun f => isClosed_le continuous_const ((val_cont (m y f)).comp (continuous_const.prodMk continuous_id))
  have bd : BddBelow {s | above z s ∈ Cn (x y)} := ⟨0, fun s hs => ((mem_over H y z s).1 hs).1⟩
  have inn : above z (height (x y) z) ∈ Cn (x y) := cl.csInf_mem ⟨1, one⟩ bd
  refine ⟨Subset.antisymm (fun s hs => ⟨csInf_le bd hs, ((mem_over H y z s).1 hs).2.1⟩) fun s hs => up_closed H y inn hs.1 hs.2, ⟨((mem_over H y z _).1 inn).1, ((mem_over H y z _).1 inn).2.1⟩, inn⟩

/-- (3) of the hand proof -/
theorem graph (z : EV 3) (s : ℝ) : (above z s ∈ Cn (x y) ∧ ∃ f, f ≠ f0 ∧ f ≠ f1 ∧ m y f ⬝ᵥ above z s = 0) ↔
    (z ∈ convexHull ℝ (range (D' y)) ∧ z ∉ interior (convexHull ℝ (range (D y)))) ∧ s = height (x y) z := by
  constructor
  · rintro ⟨h, f, q0, q1, hf⟩
    rw [val_eq] at hf
    have g := gap H y q0 q1
    have hs := (mem_over H y z s).1 h
    have hz : z ∈ convexHull ℝ (range (D' y)) := (end_one H y z).1 (up_closed H y h hs.2.1 le_rfl)
    obtain ⟨i1, i2, i3⟩ := interval H y hz
    have st : s = height (x y) z := by
      have l : height (x y) z ≤ s := (i1 ▸ (show s ∈ {s | above z s ∈ Cn (x y)} from h) : s ∈ Icc _ _).1
      have p := ((mem_over H y z _).1 i3).2.2 f q0 q1
      unfold val at p hf
      by_contra n
      have : height (x y) z < s := lt_of_le_of_ne l (Ne.symm n)
      nlinarith [mul_lt_mul_of_pos_right this g]
    refine ⟨⟨hz, fun hi => ?_⟩, st⟩
    -- the form is `≥ 0` on `p₀ + D`
    have nn : ∀ z' ∈ convexHull ℝ (range (D y)), 0 ≤ val (m y f) z' 0 := fun z' hz' => ((mem_over H y z' 0).1 ((end_zero H y z').2 hz')).2.2 f q0 q1
    have at0 : val (m y f) z 0 = 0 := by
      have a := nn z (interior_subset hi)
      have b := mul_nonneg hs.1 g.le
      unfold val at a hf ⊢; linarith
    have L0 : ∀ k : Fin 3, m y f k.succ.succ = 0 := fun k => by
      have ev : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • (Pi.single k 1 : EV 3) ∈ convexHull ℝ (range (D y)) := by
        have c : Continuous fun t : ℝ => z + t • (Pi.single k 1 : EV 3) := by fun_prop
        have := c.continuousAt (x := 0) |>.eventually_mem (s := convexHull ℝ (range (D y))) (by simpa using mem_interior_iff_mem_nhds.1 hi)
        exact this
      have va : ∀ t : ℝ, val (m y f) (z + t • (Pi.single k 1 : EV 3)) 0 = t * m y f k.succ.succ := fun t => by
        have : ∑ j, m y f j.succ.succ * (z + t • (Pi.single k 1 : EV 3)) j = ∑ j, m y f j.succ.succ * z j + t * m y f k.succ.succ := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k (fun j _ h => by simp [h]) (by simp)]; simp [mul_comm]
        unfold val at at0 ⊢; rw [this]; linarith
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
      have p1 := nn _ (hε (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith))
      have p2 := nn _ (hε (y := -(ε / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith))
      rw [va] at p1 p2
      nlinarith
    have z00 : m y f 0 = 0 := by unfold val at at0; simp only [L0, zero_mul, Finset.sum_const_zero, add_zero] at at0; linarith
    refine q0 ((H.pol y).jf f0 f (m y f 1) (ext5 ?_ ?_ (funext fun k => ?_)))
    · rw [H.m0, z00]; simp [pt]
    · rw [H.m0]; simp [pt]
    · show m y f k.succ.succ = _; rw [L0 k, H.m0]; simp [low, pt]
  · rintro ⟨⟨hz, hi⟩, rfl⟩
    obtain ⟨i1, ⟨t0, t1⟩, i3⟩ := interval H y hz
    refine ⟨i3, ?_⟩
    by_contra n
    push Not at n
    have pos : ∀ f, f ≠ f0 → f ≠ f1 → 0 < val (m y f) z (height (x y) z) := fun f q0 q1 =>
      lt_of_le_of_ne (((mem_over H y z _).1 i3).2.2 f q0 q1) fun h => n f q0 q1 (by rw [val_eq]; exact h.symm)
    rcases t0.eq_or_lt with h | h
    · refine hi (mem_interior_iff_mem_nhds.2 ?_)
      have ev : ∀ᶠ z' in 𝓝 z, ∀ f, f ≠ f0 → f ≠ f1 → 0 < val (m y f) z' 0 := eventually_all.2 fun f => by
        by_cases q0 : f = f0
        · exact Eventually.of_forall fun _ h => (h q0).elim
        by_cases q1 : f = f1
        · exact Eventually.of_forall fun _ _ h => (h q1).elim
        have c : Continuous fun z' : EV 3 => val (m y f) z' 0 := (val_cont (m y f)).comp (continuous_id.prodMk continuous_const)
        have := pos f q0 q1
        rw [← h] at this
        exact (c.continuousAt.eventually (lt_mem_nhds this)).mono fun _ h _ _ => h
      filter_upwards [ev] with z' hz'
      exact (end_zero H y z').1 ((mem_over H y z' 0).2 ⟨le_rfl, zero_le_one, fun f q0 q1 => (hz' f q0 q1).le⟩)
    · have ev : ∀ᶠ s in 𝓝 (height (x y) z), 0 < s ∧ ∀ f, f ≠ f0 → f ≠ f1 → 0 < val (m y f) z s := (lt_mem_nhds h).and <| eventually_all.2 fun f => by
        by_cases q0 : f = f0
        · exact Eventually.of_forall fun _ h => (h q0).elim
        by_cases q1 : f = f1
        · exact Eventually.of_forall fun _ _ h => (h q1).elim
        have c : Continuous fun s : ℝ => val (m y f) z s := (val_cont (m y f)).comp (continuous_const.prodMk continuous_id)
        exact (c.continuousAt.eventually (lt_mem_nhds (pos f q0 q1))).mono fun _ h _ _ => h
      obtain ⟨s, ⟨s0, hs⟩, l⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Iio (height (x y) z) ∈ 𝓝[<] _)).exists
      have l : s < height (x y) z := l
      have : s ∈ {s | above z s ∈ Cn (x y)} := (mem_over H y z s).2 ⟨s0.le, l.le.trans t1, fun f q0 q1 => (hs f q0 q1).le⟩
      rw [i1] at this
      exact absurd this.1 (not_le.2 l)

/-- (5) of the hand proof -/
theorem face_form {f : Φ} (q0 : f ≠ f0) (q1 : f ≠ f1) (g : Φ) : ∃ (a : ℝ) (l : EV 3), ∀ w, Z f w → 0 ≤ a + l ⬝ᵥ shadow (x y w) ∧ (a + l ⬝ᵥ shadow (x y w) = 0 ↔ Z g w) := by
  have b := gap H y q0 q1
  let κ : ℝ := (m y g 1 - m y g 0) / (m y f 1 - m y f 0)
  refine ⟨m y g 0 - κ * m y f 0, fun k => m y g k.succ.succ - κ * m y f k.succ.succ, fun w hw => ?_⟩
  have t := total H y w
  let s : ℝ := (x y w 0 + x y w 1)⁻¹ * x y w 1
  have ov : above (shadow (x y w)) s = (x y w 0 + x y w 1)⁻¹ • x y w := by
    refine ext5 ?_ rfl rfl
    show 1 - (x y w 0 + x y w 1)⁻¹ * x y w 1 = (x y w 0 + x y w 1)⁻¹ * x y w 0
    field_simp; ring
  have vv : ∀ h, val (m y h) (shadow (x y w)) s = (x y w 0 + x y w 1)⁻¹ * (m y h ⬝ᵥ x y w) := fun h => by rw [← val_eq, ov, dotProduct_smul, smul_eq_mul]
  have vf : val (m y f) (shadow (x y w)) s = 0 := by rw [vv, (H.tab y f w).2 hw, mul_zero]
  have eq : m y g 0 - κ * m y f 0 + (fun k => m y g k.succ.succ - κ * m y f k.succ.succ) ⬝ᵥ shadow (x y w) = val (m y g) (shadow (x y w)) s := by
    have : (fun k : Fin 3 => m y g k.succ.succ - κ * m y f k.succ.succ) ⬝ᵥ shadow (x y w) = ∑ k, m y g k.succ.succ * shadow (x y w) k - κ * ∑ k, m y f k.succ.succ * shadow (x y w) k := by
      simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have k : κ * (m y f 1 - m y f 0) = m y g 1 - m y g 0 := div_mul_cancel₀ _ b.ne'
    rw [this]; unfold val at vf ⊢
    linear_combination (-κ) * vf + s * k
  rw [eq, vv]
  refine ⟨mul_nonneg (inv_pos.2 t).le ((H.pol y).nn g w), ?_⟩
  rw [mul_eq_zero, or_iff_right (inv_pos.2 t).ne']; exact H.tab y g w

theorem shadow_cont (w : W) : Continuous fun y => shadow (x y w) := by
  refine continuous_pi fun k => ?_
  exact (((H.xc w 0).add (H.xc w 1)).inv₀ fun y => (total H y w).ne').mul (H.xc w _)
end

/-- **Section 10, the middle of part (3) of the proof of (∗): the projection of the slab.**

PRINTED: "The projection of this slab divides the enlarged box, outside the first end of the slab, into cells. Indeed, all facet forms other than those of the ends increase in the direction p₁ - p₀. So over each point x of sN_jB ∖ int D_j the slab is an interval [t(x),1], and the other facets form the graph of the function t. Their projections divide sN_jB ∖ int D_j into cells with one table."

HAND PROOF: (1) to (5) of the first comment of the file.

FIDELITY. `H` is a slab over `S` from `D` to `D'` with (10.1), with its vertices, facet forms and table; `slabGrow_iff` says that these are the slabs `SlabGrow` of Step 10.a. In the print `D = D_j` and `D' = sN_jB`; here `D'` is any second end, and `hull (D' y)` is the enlarged box. `above z s` is the point `(1-s)p₀ + s p₁ + z`; `Cn (x y)` is the slab as a cone, as everywhere in the paper; `height` is the printed `t`. Clauses, for each `y`: the slab projects onto the second end; over each point of the second end it is `[t,1]`, with `0 ≤ t ≤ 1` (print: over the points outside `int D_j`; inside `D_j` it is `t = 0`, the third clause); the points of the slab on a facet other than the ends are exactly the points of the graph of `t` over `D' ∖ int D`; the projection of the facet `f` is the hull of the projections of its vertices; these cells cover `D' ∖ int D`; two cells meet in the hull of their common vertices; and this set is a face of each cell: an affine function is `≥ 0` at the vertices of the cell `f` and is `0` exactly at those on `g`. "One table": the table `Z` does not depend on `y`; the last clause says that the vertices of the cells are continuous in `y`. `interior` is the interior in `ℝ³`. Not needed and not assumed: that `S` is compact. -/
theorem slab_projection {S V V' W Φ : Type} [TopologicalSpace S] [Fintype V] [Fintype V'] [Fintype W] [Fintype Φ] {D : S → V → EV 3} {D' : S → V' → EV 3} {x : S → W → EV 5} {m : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
    (H : GrowSlab D D' x m Z e e' f0 f1) :
    (∀ y,
      (∀ z, (∃ s, above z s ∈ Cn (x y)) ↔ z ∈ convexHull ℝ (range (D' y))) ∧
      (∀ z ∈ convexHull ℝ (range (D' y)), {s | above z s ∈ Cn (x y)} = Icc (height (x y) z) 1 ∧ height (x y) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ convexHull ℝ (range (D' y)), height (x y) z = 0 ↔ z ∈ convexHull ℝ (range (D y))) ∧
      (∀ z s, (above z s ∈ Cn (x y) ∧ ∃ f, f ≠ f0 ∧ f ≠ f1 ∧ m y f ⬝ᵥ above z s = 0) ↔ z ∈ convexHull ℝ (range (D' y)) \ interior (convexHull ℝ (range (D y))) ∧ s = height (x y) z) ∧
      (∀ f, {z | ∃ s, above z s ∈ Cn (x y) ∧ m y f ⬝ᵥ above z s = 0} = convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w})) ∧
      (⋃ f ∈ {f | f ≠ f0 ∧ f ≠ f1}, convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w})) = convexHull ℝ (range (D' y)) \ interior (convexHull ℝ (range (D y))) ∧
      (∀ f g, f ≠ f0 → f ≠ f1 → g ≠ f0 → g ≠ f1 → convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w}) ∩ convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z g w}) = convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w ∧ Z g w})) ∧
      ∀ f g, f ≠ f0 → f ≠ f1 → ∃ (a : ℝ) (l : EV 3), ∀ w, Z f w → 0 ≤ a + l ⬝ᵥ shadow (x y w) ∧ (a + l ⬝ᵥ shadow (x y w) = 0 ↔ Z g w)) ∧
    ∀ w, Continuous fun y => shadow (x y w) := by
  refine ⟨fun y => ?_, shadow_cont H⟩
  have cell : ∀ f, {z | ∃ s, above z s ∈ Cn (x y) ∧ m y f ⬝ᵥ above z s = 0} = convexHull ℝ ((fun w => shadow (x y w)) '' {w | Z f w}) := fun f => by
    ext z
    have := combos H y {f} (z := z)
    simpa using this
  refine ⟨fun z => ⟨fun ⟨s, h⟩ => (end_one H y z).1 (up_closed H y h ((mem_over H y z s).1 h).2.1 le_rfl), fun h => ⟨1, (end_one H y z).2 h⟩⟩,
    fun z hz => ⟨(interval H y hz).1, (interval H y hz).2.1⟩, fun z hz => ?_, fun z s => graph H y z s, cell, ?_, fun f g q0 q1 q2 q3 => ?_, fun f g q0 q1 => face_form H y q0 q1 g⟩
  · obtain ⟨i1, i2, i3⟩ := interval H y hz
    refine ⟨fun h => (end_zero H y z).1 (h ▸ i3), fun h => ?_⟩
    have : (0 : ℝ) ∈ {s | above z s ∈ Cn (x y)} := (end_zero H y z).2 h
    rw [i1] at this
    exact le_antisymm this.1 i2.1
  · ext z
    simp only [mem_iUnion, ← cell]
    constructor
    · rintro ⟨f, ⟨q0, q1⟩, s, h, h'⟩; exact ((graph H y z s).1 ⟨h, f, q0, q1, h'⟩).1
    · intro h
      obtain ⟨a, f, q0, q1, b⟩ := (graph H y z _).2 ⟨h, rfl⟩
      exact ⟨f, ⟨q0, q1⟩, _, a, b⟩
  · rw [← cell, ← cell]
    ext z
    have c := combos H y {f, g} (z := z)
    simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at c
    rw [← c]
    constructor
    · rintro ⟨⟨s, h, h'⟩, s', k, k'⟩
      have a := ((graph H y z s).1 ⟨h, f, q0, q1, h'⟩).2
      have b := ((graph H y z s').1 ⟨k, g, q2, q3, k'⟩).2
      rw [b, ← a] at k'
      exact ⟨s, h, h', k'⟩
    · rintro ⟨s, h, h', k'⟩; exact ⟨⟨s, h, h'⟩, s, h, k'⟩

/-! ## The width of the collar -/

/-- the map of Step 9.a that multiplies the second end by `s`: `p₂` becomes `p₂/s` in terms of the new end point -/
noncomputable def stretch (s : ℝ) (u : EV 5) : EV 5 := pt (u 0) (u 1 / s) (low u)

/-- the vertex `(p₀ + p₂)/N + 2d` of the middle facet, in the coordinates `α p₀ + β p₂ + z` -/
noncomputable def middle (N : ℝ) (d : EV 3) : EV 5 := pt N⁻¹ N⁻¹ ((2 : ℝ) • d)

/-- the vertices of the frustum from `p₀ + D` to the middle facet, after the second end is multiplied by `s` -/
noncomputable def frust {V : Type} (N s : ℝ) (d : V → EV 3) : V ⊕ V → EV 5 := Sum.elim (fun a => pt 1 0 (d a)) fun a => stretch s (middle N (d a))

/-- **Section 10, the middle of part (3) of the proof of (∗): the width of the collar.**

PRINTED: "The frustum from D_j to 2D_j projects to a homothetic collar of D_j, with one frustum over each triangle of the boundary. In (4) we need one positive number below all widths of this collar, so we compute the width. Let N(y) ≥ 1 be the number in the proof of Step 9.a(c), so that the middle facet is (1/N)(p₀+p₂)+2D_j. If the second end is multiplied by s, then p₂ becomes (1/s)p₂ in terms of the new end point (Step 9.a(a)). On the slice where the two outer coordinates have the sum 1 the middle facet becomes (1+ϱ)D_j with 1+ϱ(y) = 2sN(y)/(s+1). Since N ≥ 1, we have ϱ > 0 for each s > 1, and by compactness ϱ has a positive lower bound on S."

HAND PROOF: the end of the first comment of the file. For the bound: `ϱ ≥ 2s/(s+1) - 1 = (s-1)/(s+1)`, because `N ≥ 1`.

FIDELITY. `d y a` are the vertices of `D_j`, `N y` the number of Step 9.a(c), `s > 1` the constant, `ϱ y = 2sN(y)/(s+1) - 1`. Clauses: (i) `stretch s` takes `α p₀ + β p₂ + z` to `α p₀ + (β/s) p₂ + z`, so the vertex `p₂ + d'` of the old second end becomes a positive multiple of `p₂ + s d'`; (ii) the vertex `(p₀+p₂)/N + 2d_a` of the middle facet becomes the positive multiple `(s+1)/(sN)` of the point of the slice over `(1+ϱ)d_a`; so the middle facet becomes `(1+ϱ)D_j` (iii); (iv) the frustum over a set `A` of vertices of `D_j`, for example a triangle of the boundary, projects onto the points `λq`, `q` in the hull of `A`, `1 ≤ λ ≤ 1+ϱ`: the homothetic collar over `A`; (v) `ϱ > 0`, with one positive constant below all `ϱ(y)`. Differences: the bound holds without compactness and continuity, so they are not assumed. That the middle facet of the glued slab is `(p₀+p₂)/N + 2D_j` is the choice `p₀ + p₂ = N p₁` in the proof of Step 9.a(c); it is the definition `middle` here. -/
theorem collar_width {S V : Type} [Fintype V] (d : S → V → EV 3) {N : S → ℝ} (N1 : ∀ y, 1 ≤ N y) {s : ℝ} (s1 : 1 < s) :
    ∃ ϱ : S → ℝ, (∀ y, 1 + ϱ y = 2 * s * N y / (s + 1)) ∧
      (∀ d' : EV 3, stretch s (pt 0 1 d') = s⁻¹ • pt 0 1 (s • d')) ∧
      (∀ y a, stretch s (middle (N y) (d y a)) = ((s + 1) / (s * N y)) • above ((1 + ϱ y) • d y a) (s + 1)⁻¹) ∧
      (∀ y, {z | ∃ t, above z t ∈ Cn fun a => stretch s (middle (N y) (d y a))} = (fun q => (1 + ϱ y) • q) '' convexHull ℝ (range (d y))) ∧
      (∀ y (A : Set V), {z | ∃ t, ∃ c : V ⊕ V → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ a, a ∉ A → c (.inl a) = 0 ∧ c (.inr a) = 0) ∧ above z t = ∑ i, c i • frust (N y) s (d y) i} =
        {z | ∃ q ∈ convexHull ℝ (d y '' A), ∃ l : ℝ, 1 ≤ l ∧ l ≤ 1 + ϱ y ∧ z = l • q}) ∧
      (∀ y, 0 < ϱ y) ∧ ∃ ϱ0 : ℝ, 0 < ϱ0 ∧ ∀ y, ϱ0 < ϱ y := by
  have s0 : 0 < s := by linarith
  have N0 : ∀ y, 0 < N y := fun y => lt_of_lt_of_le one_pos (N1 y)
  let ϱ : S → ℝ := fun y => 2 * s * N y / (s + 1) - 1
  have hϱ : ∀ y, 1 + ϱ y = 2 * s * N y / (s + 1) := fun y => by simp only [ϱ]; ring
  have low1 : ∀ y, (s - 1) / (s + 1) ≤ ϱ y := fun y => by
    have : (s - 1) / (s + 1) = 2 * s * 1 / (s + 1) - 1 := by field_simp; ring
    rw [this]; simp only [ϱ]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (N1 y) (by linarith : 0 ≤ 2 * s)) (by linarith : 0 ≤ s + 1)
    linarith
  have b0 : 0 < (s - 1) / (s + 1) := div_pos (by linarith) (by linarith)
  have mid : ∀ y a, stretch s (middle (N y) (d y a)) = ((s + 1) / (s * N y)) • above ((1 + ϱ y) • d y a) (s + 1)⁻¹ := fun y a => by
    have n0 := N0 y
    refine ext5 ?_ ?_ (funext fun k => ?_)
    · show (N y)⁻¹ = (s + 1) / (s * N y) * (1 - (s + 1)⁻¹); field_simp; ring
    · show (N y)⁻¹ / s = (s + 1) / (s * N y) * (s + 1)⁻¹; field_simp
    · show 2 * d y a k = (s + 1) / (s * N y) * ((1 + ϱ y) * d y a k); rw [hϱ]; field_simp
  have K0 : ∀ y, 0 < (s + 1) / (s * N y) := fun y => div_pos (by linarith) (mul_pos s0 (N0 y))
  refine ⟨ϱ, hϱ, fun d' => ?_, mid, fun y => ?_, fun y A => ?_, fun y => b0.trans_le (low1 y), (s - 1) / (s + 1) / 2, by linarith, fun y => by linarith [low1 y]⟩
  · refine ext5 ?_ ?_ (funext fun k => ?_)
    · show (0 : ℝ) = s⁻¹ * 0; simp
    · show 1 / s = s⁻¹ * 1; field_simp
    · show d' k = s⁻¹ * (s * d' k); field_simp
  · ext z; constructor
    · rintro ⟨t, c, c0, hc⟩
      have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      have e2 := congrArg low hc
      rw [sum_at] at e0 e1
      rw [sum_low] at e2
      let κ := (s + 1) / (s * N y)
      have a0 : ∀ a, stretch s (middle (N y) (d y a)) 0 = κ * (1 - (s + 1)⁻¹) := fun a => by rw [mid]; rfl
      have a1 : ∀ a, stretch s (middle (N y) (d y a)) 1 = κ * (s + 1)⁻¹ := fun a => by rw [mid]; rfl
      have a2 : ∀ a, low (stretch s (middle (N y) (d y a))) = κ • (1 + ϱ y) • d y a := fun a => by rw [mid]; rfl
      simp only [a0] at e0; simp only [a1] at e1; simp only [a2] at e2
      have o0 : above z t 0 = 1 - t := rfl
      have o1 : above z t 1 = t := rfl
      have o2 : low (above z t) = z := rfl
      rw [o0] at e0; rw [o1] at e1; rw [o2] at e2
      have tot : ∑ a, c a * κ = 1 := by
        rw [← Finset.sum_mul] at e0 e1 ⊢; linear_combination -e0 - e1
      refine ⟨∑ a, (c a * κ) • d y a, ?_, ?_⟩
      · have := mem_hull (d y) univ (c := fun a => c a * κ) (fun a => mul_nonneg (c0 a) (K0 y).le) tot fun a _ => mem_univ a
        rwa [image_univ] at this
      · show (1 + ϱ y) • _ = z
        rw [e2, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    · rintro ⟨q, hq, rfl⟩
      rw [← image_univ] at hq
      obtain ⟨c, c0, c1, -, rfl⟩ := of_hull _ _ hq
      have k0 := K0 y
      refine ⟨(s + 1)⁻¹, fun a => c a * ((s + 1) / (s * N y))⁻¹, fun a => mul_nonneg (c0 a) (inv_pos.2 k0).le, ?_⟩
      have : ∀ a, (c a * ((s + 1) / (s * N y))⁻¹) • stretch s (middle (N y) (d y a)) = c a • above ((1 + ϱ y) • d y a) (s + 1)⁻¹ := fun a => by
        rw [mid, smul_smul, mul_assoc, inv_mul_cancel₀ k0.ne', mul_one]
      simp only [this]
      refine ext5 ?_ ?_ ?_
      · rw [sum_at]; show 1 - (s + 1)⁻¹ = ∑ a, c a * (1 - (s + 1)⁻¹); rw [← Finset.sum_mul, c1, one_mul]
      · rw [sum_at]; show (s + 1)⁻¹ = ∑ a, c a * (s + 1)⁻¹; rw [← Finset.sum_mul, c1, one_mul]
      · rw [sum_low]; show (1 + ϱ y) • ∑ a, c a • d y a = ∑ a, c a • (1 + ϱ y) • d y a
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  · have ϱ0 : 0 < ϱ y := b0.trans_le (low1 y)
    ext z; constructor
    · rintro ⟨t, c, c0, cA, hc⟩
      have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      have e2 := congrArg low hc
      rw [sum_at] at e0 e1
      rw [sum_low] at e2
      let κ := (s + 1) / (s * N y)
      have fr : ∀ a, frust (N y) s (d y) (.inr a) = stretch s (middle (N y) (d y a)) := fun a => rfl
      have a0 : ∀ a, frust (N y) s (d y) (.inr a) 0 = κ * (1 - (s + 1)⁻¹) := fun a => by rw [fr, mid]; rfl
      have a1 : ∀ a, frust (N y) s (d y) (.inr a) 1 = κ * (s + 1)⁻¹ := fun a => by rw [fr, mid]; rfl
      have a2 : ∀ a, low (frust (N y) s (d y) (.inr a)) = κ • (1 + ϱ y) • d y a := fun a => by rw [fr, mid]; rfl
      have a3 : ∀ a, frust (N y) s (d y) (.inl a) 0 = 1 := fun a => rfl
      have a4 : ∀ a, frust (N y) s (d y) (.inl a) 1 = 0 := fun a => rfl
      have a5 : ∀ a, low (frust (N y) s (d y) (.inl a)) = d y a := fun a => rfl
      simp only [Fintype.sum_sum_type, a0, a3] at e0
      simp only [Fintype.sum_sum_type, a1, a4] at e1
      simp only [Fintype.sum_sum_type, a2, a5] at e2
      have o0 : above z t 0 = 1 - t := rfl
      have o1 : above z t 1 = t := rfl
      have o2 : low (above z t) = z := rfl
      rw [o0] at e0; rw [o1] at e1; rw [o2] at e2
      let ν1 := ∑ a, c (.inl a)
      let μ1 := ∑ a, c (.inr a) * κ
      have tot : ν1 + μ1 = 1 := by
        simp only [ν1, μ1]
        simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_add] at e0 e1
        simp only [← mul_assoc, ← Finset.sum_mul] at e0 e1 ⊢
        linear_combination -e0 - e1
      have μ0 : 0 ≤ μ1 := Finset.sum_nonneg fun a _ => mul_nonneg (c0 _) (K0 y).le
      have ν0 : 0 ≤ ν1 := Finset.sum_nonneg fun a _ => c0 _
      let L := ν1 + (1 + ϱ y) * μ1
      have L1 : 1 ≤ L := by simp only [L]; nlinarith [mul_nonneg ϱ0.le μ0]
      have L2 : L ≤ 1 + ϱ y := by simp only [L]; nlinarith [mul_nonneg ϱ0.le ν0]
      have Lp : 0 < L := by linarith
      let g : V → ℝ := fun a => L⁻¹ * (c (.inl a) + (1 + ϱ y) * (c (.inr a) * κ))
      refine ⟨∑ a, g a • d y a, mem_hull (d y) A (fun a => mul_nonneg (inv_pos.2 Lp).le (add_nonneg (c0 _) (mul_nonneg (by linarith) (mul_nonneg (c0 _) (K0 y).le)))) ?_ fun a ha => ?_, L, L1, L2, ?_⟩
      · simp only [g]; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; exact inv_mul_cancel₀ Lp.ne'
      · by_contra q; exact ha (by simp only [g]; rw [(cA a q).1, (cA a q).2]; ring)
      · rw [e2, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1
        simp only [g]; rw [mul_inv_cancel_left₀ Lp.ne']; ring
    · rintro ⟨q, hq, l, l1, l2, rfl⟩
      obtain ⟨c, c0, c1, cA, rfl⟩ := of_hull _ _ hq
      have k0 := K0 y
      let μ1 := (l - 1) / ϱ y
      have μ0 : 0 ≤ μ1 := div_nonneg (by linarith) ϱ0.le
      have μ2 : μ1 ≤ 1 := by rw [div_le_one ϱ0]; linarith
      have μe : μ1 * ϱ y = l - 1 := div_mul_cancel₀ _ ϱ0.ne'
      refine ⟨μ1 * (s + 1)⁻¹, Sum.elim (fun a => (1 - μ1) * c a) fun a => μ1 * c a * ((s + 1) / (s * N y))⁻¹, ?_, fun a ha => ?_, ?_⟩
      · rintro (a | a)
        · exact mul_nonneg (by linarith) (c0 a)
        · exact mul_nonneg (mul_nonneg μ0 (c0 a)) (inv_pos.2 k0).le
      · have : c a = 0 := by by_contra k; exact ha (cA a k)
        simp [this]
      have r : ∀ a, (μ1 * c a * ((s + 1) / (s * N y))⁻¹) • frust (N y) s (d y) (.inr a) = (μ1 * c a) • above ((1 + ϱ y) • d y a) (s + 1)⁻¹ := fun a => by
        show _ • stretch _ _ = _; rw [mid, smul_smul, mul_assoc, inv_mul_cancel₀ k0.ne', mul_one]
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, r]
      refine ext5 ?_ ?_ (funext fun k => ?_)
      · rw [Pi.add_apply, sum_at, sum_at]
        show 1 - μ1 * (s + 1)⁻¹ = ∑ a, (1 - μ1) * c a * 1 + ∑ a, μ1 * c a * (1 - (s + 1)⁻¹)
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, c1]; ring
      · rw [Pi.add_apply, sum_at, sum_at]
        show μ1 * (s + 1)⁻¹ = ∑ a, (1 - μ1) * c a * 0 + ∑ a, μ1 * c a * (s + 1)⁻¹
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, c1]; ring
      · show (l • ∑ a, c a • d y a) k = (∑ a, ((1 - μ1) * c a) • pt 1 0 (d y a) + ∑ a, (μ1 * c a) • above ((1 + ϱ y) • d y a) (s + 1)⁻¹) k.succ.succ
        rw [Pi.add_apply, sum_at, sum_at, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        show l * (c a * d y a k) = (1 - μ1) * c a * d y a k + μ1 * c a * ((1 + ϱ y) * d y a k)
        linear_combination (-(c a * d y a k)) * μe

end MarkedFacets.Remarks.Projection
