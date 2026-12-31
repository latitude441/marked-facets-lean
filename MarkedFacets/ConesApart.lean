/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.GrowthStraight

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, part (4) of the proof of (∗): the cones over the F_j meet pairwise in 0 only

PRINTED (part (4), "Growth"): "For r' ≤ λ ≤ 1 the cones over c_j + λD_j are contained in the cones over the F_j (take s ≥ r, so r' ≤ 1). These meet pairwise in 0 only: the proof of Step 8.a works for any point of conv F_i and any point of conv F_j in place of c_i and c_j. … The result is a straight family for F."

HAND PROOF. Let x = Σ w_a (F_i a - p) = Σ w'_b (F_j b - p) with all weights ≥ 0. Apply ℓ_i. Since ℓ_i = 0 on F_i, this gives -(Σ w) ℓ_i(p) = Σ w'_b ℓ_i(F_j b) - (Σ w') ℓ_i(p). The first sum on the right is ≥ 0 and ℓ_i(p) > 0, so Σ w ≤ Σ w'. With i and j exchanged, Σ w' ≤ Σ w. So the sums are equal and Σ w'_b ℓ_i(F_j b) = 0. All ℓ_i(F_j b) are > 0, so w' = 0 and x = 0. In the chart σ = 1 with the origin p put g_j = 1 - ℓ_j / ℓ_j(p): then g_j = 1 on F_j and g_i < 1 on F_j for i ≠ j. This gives the hypothesis `dis` of `growth_straight`.

FIDELITY. `system_cones_apart` is the printed sentence for the inequalities of a system, in any real vector space, for any point p with ℓ_i(p) > 0 for all i. The condition σ = 1 is not needed. `directions_apart` is Step 8.a for any two points of the convex hulls. `chart_cones_apart` is the sentence in the chart. `growth_straight_of_system` is the end of part (4): it has no hypothesis about the cones; it asks the inequality of the system (`sys`) and, for each y, the fan at the end of part (3) (`CollarFan`). `part_three` (file `PartThree`) gives such fans from a null-homotopy and from slabs, which are hypotheses there.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `system_cones_apart` and `chart_cones_apart` STRONGER than the printed sentence that the cones over the F_j meet pairwise in 0 only.
* `directions_apart` STRONGER than Step 8.a, and it is the printed form for any point of conv F_i and any point of conv F_j.
* `growth_straight_of_system` STRONGER than part (4), from the fans of part (3) to the straight family for F: S is any compact space, and one facet is permitted. That the fans of part (3) exist is its hypothesis.
* That the cones over c_j + λD_j lie in the cones over the F_j is a step in the proof of `growth` (file `GrowthStraight`), not a statement of its own.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open PL.M6.Secant (cone)

/-- a sum with weights `≥ 0` of positive numbers that is `≤ 0` has only the weights 0. A step. -/
theorem weights_zero {A : Type} [Fintype A] {w t : A → ℝ} (w0 : ∀ a, 0 ≤ w a) (t0 : ∀ a, 0 < t a) (h : ∑ a, w a * t a ≤ 0) (a : A) : w a = 0 := by
  have z := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (w0 a) (t0 a).le).1 (le_antisymm h (sum_nonneg fun a _ => mul_nonneg (w0 a) (t0 a).le)) a (mem_univ a)
  exact (mul_eq_zero.1 z).resolve_right (t0 a).ne'

section system

variable {E : Type} [AddCommGroup E] [Module ℝ E] {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {F : ∀ j, V j → E} {ℓ : J → E →ₗ[ℝ] ℝ} {σ : E →ₗ[ℝ] ℝ} {p : E}

/-- **The cones over the F_j meet pairwise in 0 only, in the space of the system.** Source (part (4) of the proof of (∗)): "the cones over the F_j … These meet pairwise in 0 only: the proof of Step 8.a works for any point of conv F_i and any point of conv F_j in place of c_i and c_j."
`F` is a system with the forms `ℓ` (equation (1.3)), the vectors are scaled to `σ = 1`, and `p` is any point with `σ(p) = 1` and `ℓ_i(p) > 0`; the cone over `F_j` is made of the vectors `Σ w_a (F_j a - p)`, `w ≥ 0`, as in the chart with the origin `p`.
Hand proof: let x = Σ w_a (F_i a - p) = Σ w'_b (F_j b - p). Then ℓ_i(x) = -(Σ w) ℓ_i(p), and ℓ_i(x) = Σ w'_b ℓ_i(F_j b) - (Σ w') ℓ_i(p). So (Σ w' - Σ w) ℓ_i(p) = Σ w'_b ℓ_i(F_j b) ≥ 0, and Σ w ≤ Σ w'. By symmetry the two sums are equal. So Σ w'_b ℓ_i(F_j b) = 0, where all ℓ_i(F_j b) > 0, and w' = 0, x = 0.
Fidelity: the printed sentence, for any number of facets, in any dimension. That the vectors are scaled to σ = 1 is not used. -/
theorem system_cones_apart (z : ∀ j a, ℓ j (F j a) = 0) (pos : ∀ i j, i ≠ j → ∀ a, 0 < ℓ i (F j a)) (pp : ∀ i, 0 < ℓ i p) {i j : J} (ij : i ≠ j) {w : V i → ℝ} {w' : V j → ℝ} (w0 : ∀ a, 0 ≤ w a) (w0' : ∀ b, 0 ≤ w' b)
    (h : ∑ a, w a • (F i a - p) = ∑ b, w' b • (F j b - p)) : ∑ a, w a • (F i a - p) = 0 := by
  have ev : ∀ (k n : J) (u : V n → ℝ), ℓ k (∑ a, u a • (F n a - p)) = ∑ a, u a * ℓ k (F n a) - (∑ a, u a) * ℓ k p := fun k n u => by
    rw [map_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [map_smul, map_sub, smul_eq_mul, mul_sub]
  have own : ∀ (n : J) (u : V n → ℝ), ∑ a, u a * ℓ n (F n a) = 0 := fun n u => sum_eq_zero fun a _ => by rw [z, mul_zero]
  have e1 := ev i i w; have e2 := ev i j w'; have e3 := ev j j w'; have e4 := ev j i w
  rw [own] at e1 e3
  rw [h] at e1 e4
  have n1 : 0 ≤ ∑ b, w' b * ℓ i (F j b) := sum_nonneg fun b _ => mul_nonneg (w0' b) (pos i j ij b).le
  have n2 : 0 ≤ ∑ a, w a * ℓ j (F i a) := sum_nonneg fun a _ => mul_nonneg (w0 a) (pos j i ij.symm a).le
  have s1 : ∑ a, w a ≤ ∑ b, w' b := le_of_mul_le_mul_right (by linarith) (pp i)
  have s2 : ∑ b, w' b ≤ ∑ a, w a := le_of_mul_le_mul_right (by linarith) (pp j)
  have s := le_antisymm s1 s2
  have : ∑ b, w' b * ℓ i (F j b) ≤ 0 := by rw [s] at e1; linarith
  rw [h]; exact sum_eq_zero fun b _ => by rw [weights_zero w0' (pos i j ij) this b, zero_smul]

/-- **Step 8.a for any two points of the bodies:** `x - p` is not a positive multiple of `x' - p` for `x` in the convex hull of `F_i` and `x'` in the convex hull of `F_j`.
Hand proof: with the weights of x and t times the weights of x' the theorem before this one gives x = p; but ℓ_i(x) = 0 < ℓ_i(p). -/
theorem directions_apart (z : ∀ j a, ℓ j (F j a) = 0) (pos : ∀ i j, i ≠ j → ∀ a, 0 < ℓ i (F j a)) (pp : ∀ i, 0 < ℓ i p) {i j : J} (ij : i ≠ j) {x x' : E} (hx : x ∈ convexHull ℝ (Set.range (F i))) (hx' : x' ∈ convexHull ℝ (Set.range (F j))) {t : ℝ} (t0 : 0 < t) :
    x - p ≠ t • (x' - p) := fun q => by
  obtain ⟨w, w0, w1, rfl⟩ := (hull_iff _).1 hx
  obtain ⟨w', w0', w1', rfl⟩ := (hull_iff _).1 hx'
  have e : ∀ (n : J) (u : V n → ℝ), ∑ a, u a = 1 → ∑ a, u a • F n a - p = ∑ a, u a • (F n a - p) := fun n u h => by simp only [smul_sub, sum_sub_distrib, ← sum_smul, h, one_smul]
  have e0 := e i w w1
  rw [e i w w1, e j w' w1', smul_sum] at q
  simp only [smul_smul] at q
  have := system_cones_apart z pos pp ij w0 (fun b => mul_nonneg t0.le (w0' b)) q
  rw [this] at e0
  have k := congrArg (ℓ i) e0
  rw [map_sub, map_sum, map_zero] at k
  simp only [map_smul, z, smul_zero, sum_const_zero] at k
  have := pp i; linarith

end system

section chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type} {V : J → Type} [∀ j, Fintype (V j)]

/-- **The same in the chart with the origin `p`.** There `F_j` is in the hyperplane `g_j = 1`, and the other bodies are on the side `g_j < 1`.
Hand proof: `system_cones_apart` with ℓ_j = 1 - g_j as an affine form, written as a linear form of ℝ × E, and p = (1, 0). -/
theorem chart_cones_apart {q : ∀ j, V j → E} {g : J → E →ₗ[ℝ] ℝ} (one : ∀ j a, g j (q j a) = 1) (lt : ∀ i j, i ≠ j → ∀ a, g i (q j a) < 1) {i j : J} (ij : i ≠ j) {x : E} (hx : x ∈ cone (q i) Set.univ) (hx' : x ∈ cone (q j) Set.univ) : x = 0 := by
  obtain ⟨w, w0, e⟩ := cone_all.1 hx
  obtain ⟨w', w0', e'⟩ := cone_all.1 hx'
  have k := system_cones_apart (E := ℝ × E) (F := fun j a => (1, q j a)) (ℓ := fun j => LinearMap.fst ℝ ℝ E - g j ∘ₗ LinearMap.snd ℝ ℝ E) (p := (1, 0)) (fun j a => by simp [one]) (fun i j h a => by simpa using lt i j h a) (fun i => by simp) ij w0 w0'
    (by simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero]
        ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum]; rw [← e, ← e'])
  have := congrArg Prod.snd k
  simp only [Prod.snd_sum, Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero, Prod.snd_zero] at this
  rw [e, this]

end chart

section growth

open PL.M6.Straight (Straight)

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)]
  {T : ∀ j, Set (Finset (V j))} {c : J → S → EuclideanSpace ℝ (Fin 4)} {g : J → S → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {d : ∀ j, S → V j → F j} {N : ∀ j, S → F j →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {h : ∀ j, S → Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ : J → S → ℝ} {W : Type} [Fintype W] {e o : ∀ j, V j → W} {𝒦 : Set (Set W)} {u : S → W → EuclideanSpace ℝ (Fin 4)}

/-- **Section 10, part (4) of the proof of (∗), for a system.** Source: "The result is a straight family for F."
The hypothesis `sys` is (1.3) in the chart with the origin p: the form `ℓ_i` is a positive multiple of `1 - g_i`, and `ℓ_i > 0` on `F_j`, `i ≠ j`. That the cones over the F_j meet only in 0 is now proved, not assumed.
Hand proof: `growth_straight` with `chart_cones_apart`. Fidelity: part (4) with the end of part (3) as input (`H`). -/
theorem growth_straight_of_system [Nonempty J] {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1)
    (cc : ∀ j, Continuous (c j)) (cg : ∀ j, Continuous (g j)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cϱ : ∀ j, Continuous (ϱ j)) (cu : ∀ w, Continuous fun y => u y w)
    (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y))
    (sys : ∀ y i j, i ≠ j → ∀ a, g i y (c j y + N j y (d j y a)) < 1)
    (H : ∀ y, CollarFan e o T 𝒦 (u y) (fun j => c j y) (fun j => (g j y).toLinearMap) (fun j => N j y) (fun j a => ρ • d j y a) (fun j B => ρ⁻¹ • h j y B) (fun j => ϱ j y)) :
    Straight fun y j a => (c j y + N j y (d j y a)).ofLp :=
  growth_straight ρ0 ρ1 cc cg cp cϱ cu K (fun y i j ij x hx hx' => chart_cones_apart (g := fun j => (g j y).toLinearMap) (q := fun j a => c j y + N j y (d j y a))
    (fun j a => by
      have h1 : g j y (c j y) = 1 := (H y).gc j
      have h2 : g j y (N j y (d j y a)) = 0 := (H y).gn j _
      show g j y (_ + _) = 1; rw [map_add, h1, h2, add_zero]) (fun i j ij a => sys y i j ij a) ij hx hx') H

end growth

end MarkedFacets.Remarks.Collar
