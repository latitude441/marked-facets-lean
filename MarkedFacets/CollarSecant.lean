/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CollarLengths

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the use of the rule for the collars: all new cones meet the condition of Step 10.f

PRINTED ("Collars", last sentence): "In the use below Υ_y is linear on the cones over K and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one ϑ." PRINTED (part (4) of the proof of (∗)): "Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f."
PRINTED (Step 10.f, the condition): "Let Δ_y, y ∈ S, be complete fans with one table and with continuous generators of length in [1/a,a]. Let Υ_y be linear on some of the cones of dimension 4, and let each other cone of dimension 4 be simplicial, with generators v_1, …, v_4 whose simplex has a distance of at least 1/a from 0 and a diameter μ ≤ μ₀. Suppose that each vector x is α_1 v_1 + Σ α_i (v_i - v_1) with |α_1| ≤ |x|/ϑ and |α_i| ≤ |x|/(ϑμ)."

HAND PROOF. One collar (`collar_cones`). The position of each name of the divided collar is a fixed combination of c, the vertices of K and their multiples by 1 + ϱ₀ and 1 + ϱ(y); so it is continuous in y. The lengths have one bound (`collar_lengths`). A cone over a simplex of the thin collar lies in the cone over c + (1+ϱ₀)(K-c), and there Υ_y is linear (`collar_use`); the cone over K lies in it too. The other simplices of the collar are simplices of the edgewise subdivision of the outer frusta. Their vertices are affinely independent on a hyperplane that does not contain 0, so they are linearly independent, and a cone of full dimension has k + 1 generators. For these `collar_use` has the condition with one a and one ϑ, for all large r.
All cones (`new_cones`). The cells outside the collars are divided into the edgewise subdivision of a compact family of simplicial cones (`small_cones`). There are finitely many collars. Take the sum of the numbers a, a ϑ below all the numbers ϑ, and the largest r₀. The use (`collar_secant`): these a and ϑ do not depend on μ₀; so take the μ₀ of Step 10.f for them, and then a large r.

FIDELITY. The paper has k = 3. J is the finite set of the marked cells; for each j the data are those of `collar_use` (file `SmallCones`): K_{j,y} has the vertices `d j y a` in the coordinates of its hyperplane, with the inner point 0, and x ↦ c + N x puts it on the hyperplane g = 1 of the space E of the fans. The old simplicial cones outside the collars have the continuous generators P_w(y) and one table 𝒯. `NewCone` lists the three kinds of cones of part (4). A is the set of the names of the generators of the fan; a common boundary of two pieces has one list of names there, and the functions n compare the names. The hypothesis on Υ near the cones is the conclusion of Step 10.e, with one angle w for all y.
That the cells together are one complete fan is a hypothesis of `collar_secant` (`IsFan`), as in Step 10.f ("Let Δ_y be complete fans"); it is a part of the proof of (∗), not of this passage. The Lean form of Step 10.f does not use the continuity of the generators; `new_cones` states it because the print has it. Clean: only the three standard axioms. No cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `new_cones` WEAKER than the last sentence of "Collars": it says "linear or small" for each cone and does not say which cones are the linear ones. `collar_use` (file `SmallCones`) says that Υ_y is linear on the cones over K and over its thin collar.
* `collar_cones` WEAKER: it is for one collar; the cones outside the collar are in `new_cones`, and on the thin collar it says only "linear or small" for each cell.
* `collar_secant` WEAKER than the end of part (4) of the proof of (∗): that the cells form complete fans with one table is a hypothesis, and the theorem does not say that the result is a straight family for F.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (Small cone IsFan)
open PL.M6.Motion (IsMotion)

set_option linter.unusedSectionVars false

/-! ### Small cones and new names -/

section names

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W A : Type} [Fintype W] [Fintype A]

/-- The condition of Step 10.f for a cone stays true for a larger a and a smaller ϑ. A step. -/
theorem small_mono {k : ℕ} {a a' ϑ ϑ' μ : ℝ} {v : W → E} {s : Set W} (a0 : 0 < a) (aa : a ≤ a') (t0 : 0 < ϑ') (tt : ϑ' ≤ ϑ) (H : Small k a ϑ μ v s) : Small k a' ϑ' μ v s := by
  obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := H
  refine ⟨e, e1, e2, e3, fun x hx => (one_div_le_one_div_of_le a0 aa).trans (e4 x hx), e5, fun x => ?_⟩
  obtain ⟨α, h1, h2, h3⟩ := e6 x
  refine ⟨α, h1, h2.trans (div_le_div_of_nonneg_left (norm_nonneg _) t0 tt), fun i => (h3 i).trans ?_⟩
  rcases (Metric.diam_nonneg (s := convexHull ℝ (Set.range fun i => v (e i)))).eq_or_lt with q | q
  · rw [← q]; simp
  · exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos t0 q) (mul_le_mul_of_nonneg_right tt q.le)

/-- The condition of Step 10.f for a cone does not depend on the names of the generators. A step. -/
theorem small_names {k : ℕ} {a ϑ μ : ℝ} {n : W → A} {u : W → E} {v : A → E} {σ : Set W} (inj : Set.InjOn n σ) (e : ∀ i ∈ σ, v (n i) = u i) (H : Small k a ϑ μ u σ) : Small k a ϑ μ v (n '' σ) := by
  obtain ⟨f, f1, f2, f3⟩ := H
  have fm : ∀ i, f i ∈ σ := fun i => f2 ▸ Set.mem_range_self i
  refine ⟨fun i => n (f i), fun i j q => f1 (inj (fm i) (fm j) q), by rw [← f2, ← Set.range_comp]; rfl, ?_⟩
  have q : ∀ i, v (n (f i)) = u (f i) := fun i => e _ (fm i)
  simp only [q]; exact f3

/-- A cone with new names of the generators is a cone with the old names. A step. -/
theorem cone_names {n : W → A} {u : W → E} {v : A → E} {σ : Finset W} (inj : Set.InjOn n σ) (e : ∀ i ∈ σ, v (n i) = u i) {x : E} (hx : x ∈ cone v (n '' (σ : Set W))) : x ∈ cone u (σ : Set W) := by
  obtain ⟨c, c0, c1, rfl⟩ := hx
  refine ⟨fun i => if i ∈ σ then c (n i) else 0, fun i => ?_, fun i hi => ite_eq_right (by simpa using hi), ?_⟩
  · dsimp only; split_ifs; exacts [c0 _, le_rfl]
  · rw [← Finset.sum_subset (subset_univ (σ.image n)) fun w _ hw => by rw [c1 w (by simpa using hw), zero_smul], Finset.sum_image inj]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [e i hi]

/-- Independent vectors that span the space are as many as its dimension. A step. -/
theorem card_of_span {u : W → E} {σ : Finset W} (li : LinearIndependent ℝ fun i : σ => u i) (sp : Submodule.span ℝ (u '' (σ : Set W)) = ⊤) : σ.card = Module.finrank ℝ E := by
  have h := finrank_span_eq_card li
  have r : (Set.range fun i : σ => u i) = u '' (σ : Set W) := by ext x; simp
  rw [r, sp, finrank_top, Fintype.card_coe] at h
  exact h.symm

/-- The new vertices of a simplex of the edgewise subdivision are linearly independent. Hand proof: the old coordinates of a combination that is 0 are 0, and `small_coeff` bounds the weights by them. A step. -/
theorem edge_li [LinearOrder W] {P : W → E} {𝒯 : Set (Finset W)} (li : ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P i) {r : ℕ} (r0 : 0 < r) {σ : Finset (Lists W r)} (hσ : σ ∈ Edge 𝒯 r) :
    LinearIndependent ℝ fun n : σ => place P n.1 := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ i
  let γ : Lists W r → ℝ := fun n => if q : n ∈ σ then β ⟨n, q⟩ else 0
  have s : supp γ ⊆ σ := fun n hn => by
    by_contra q; exact mem_supp.1 hn (dite_eq_right q)
  have z : ∑ n, γ n • place P n = 0 := by
    rw [← Finset.sum_subset (subset_univ σ) fun n _ hn => by rw [show γ n = 0 from dite_eq_right hn, zero_smul], ← Finset.sum_coe_sort σ, ← hβ]
    exact Finset.sum_congr rfl fun n _ => by rw [show γ n = β n from dite_eq_left n.2]
  rw [mix_place] at z
  have o : ∀ w, w ∉ σ.biUnion Lists.car → mix γ w = 0 := fun w hw => by
    by_contra q; exact hw (mix_supp s (mem_supp.2 q))
  have m : ∀ w, mix γ w = 0 := fun w => by
    by_cases hw : w ∈ σ.biUnion Lists.car
    · refine Fintype.linearIndependent_iff.1 (li _ hσ.1) (fun i => mix γ i) ?_ ⟨w, hw⟩
      rw [Finset.sum_coe_sort (σ.biUnion Lists.car) fun w => mix γ w • P w, Finset.sum_subset (subset_univ _) fun w _ hw => by rw [o w hw, zero_smul]]
      exact z
    · exact o w hw
  have b := (small_coeff r0 hσ.2 s (b := 0) fun w => by rw [m w, abs_zero]).2 i.1
  rw [mul_zero, mul_zero] at b
  have := abs_nonpos_iff.1 b
  rwa [show γ i.1 = β i from dite_eq_left i.2] at this

end names

/-! ### The positions of the names of the collar -/

section positions

variable {V : Type} [Fintype V] [LinearOrder V] [LinearOrder (Two V)] {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Linear maps and the positions on the two levels. A step. -/
theorem level_map (G : F →ₗ[ℝ] E) (d : V → F) (s t : ℝ) (i : Two V) : G (level d 0 s t i) = level (fun a => G (d a)) 0 s t i := by
  rcases i with a | a <;> simp [level]

/-- Linear maps and the vertices of the subdivision. A step. -/
theorem place_map (G : F →ₗ[ℝ] E) (d : V → F) (s t : ℝ) {r : ℕ} (n : Lists (Two V) r) : G (place (level d 0 s t) n) = place (level (fun a => G (d a)) 0 s t) n := by
  unfold place; rw [map_sum]; exact Finset.sum_congr rfl fun w _ => by rw [map_smul, level_map]

/-- Linear maps and the positions of all names of the collar. A step. -/
theorem wholePos_map (G : F →ₗ[ℝ] E) (d : V → F) (s t : ℝ) (r : ℕ) (i : V ⊕ Lists (Two V) r ⊕ Finset V) : G (wholePos d 0 s t r i) = wholePos (fun a => G (d a)) 0 s t r i := by
  rcases i with a | n | B
  · rfl
  · exact place_map G d s t n
  · show G (mid _ _ _ B) = mid _ _ _ B
    unfold mid; rw [map_smul, map_add, map_sum, map_sum]
    simp only [place_map]

/-- If all vertices are 0, all positions are 0. A step. -/
theorem wholePos_zero (s t : ℝ) (r : ℕ) (i : V ⊕ Lists (Two V) r ⊕ Finset V) : wholePos (fun _ : V => (0 : F)) 0 s t r i = 0 := by
  have := wholePos_map (0 : F →ₗ[ℝ] F) (fun _ : V => (0 : F)) s t r i
  simpa using this.symm

end positions

/-- The positions of all names of the collar are continuous if the vertices of K and ϱ are continuous. A step. -/
theorem wholePos_continuous {V : Type} [Fintype V] [LinearOrder V] [LinearOrder (Two V)] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type} [TopologicalSpace S] {q : S → V → E} (cq : ∀ a, Continuous fun y => q y a)
    {ϱ : S → ℝ} (cϱ : Continuous ϱ) (s : ℝ) (r : ℕ) (i : V ⊕ Lists (Two V) r ⊕ Finset V) : Continuous fun y => wholePos (q y) 0 s (ϱ y) r i := by
  have l : ∀ w : Two V, Continuous fun y => level (q y) 0 s (ϱ y) w := by
    rintro (a | a)
    · exact continuous_const.add (((cq a).sub continuous_const).const_smul _)
    · exact continuous_const.add ((continuous_const.add cϱ).smul ((cq a).sub continuous_const))
  have pl : ∀ n : Lists (Two V) r, Continuous fun y => place (level (q y) 0 s (ϱ y)) n := fun n => continuous_finsetSum _ fun w _ => (l w).const_smul _
  rcases i with a | n | B
  · exact cq a
  · exact pl n
  · exact ((continuous_finsetSum _ fun a _ => cq a).add (continuous_finsetSum _ fun a _ => pl _)).const_smul _

/-! ### One collar -/

section one

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S] {V : Type} [Fintype V] [LinearOrder V]
  {T : Set (Finset V)} {c : S → E} {g : S → E →L[ℝ] ℝ} {F : Type} [AddCommGroup F] [Module ℝ F] {d : S → V → F} {N : S → F →ₗ[ℝ] E} {h : S → Finset V → F →ₗ[ℝ] ℝ}

/-- **Section 10, "Collars", last sentence, for one collar.** Source: "In the use below Υ_y is linear on the cones over K and over its thin collar, and all other new cones are small and satisfy the condition of Step 10.f with one ϑ", with the words of Step 10.f "continuous generators of length in [1/a,a]".
Hand proof: the positions are fixed combinations of continuous vectors; `collar_lengths` has the lengths; `collar_use` has the linear part and the small cones; a cone of full dimension over a simplex has k + 1 generators, because they are linearly independent.
Fidelity: all cones of the divided collar and the cone over K, with one a and one ϑ, chosen before μ₀. The cones over the cells outside the collar are in `new_cones`. -/
theorem collar_cones [LinearOrder (Two V)] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ y, Body3 (d y) 0 T (h y)) (ni : ∀ y, Function.Injective (N y)) (cp : ∀ a, Continuous fun y => c y + N y (d y a)) (cc : Continuous c)
    (cg : Continuous g) (gp : ∀ y a, g y (c y + N y (d y a)) = 1) {ϱ : S → ℝ} (cϱ : Continuous ϱ) (ϱ0 : ∀ y, 0 < ϱ y)
    {C : S → Set E} (KC : ∀ y, convexHull ℝ (Set.range fun a => c y + N y (d y a)) ⊆ C y) {Υ : S → E → E} {L : S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ y x, x ≠ 0 → Metric.infDist x (C y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L y x) :
    ∃ s : ℝ, 0 < s ∧ (∀ y, s < ϱ y) ∧
      -- the generators are continuous
      (∀ r i, Continuous fun y => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) ∧
      ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r → ∀ y,
        -- their lengths are in [1/a, a]
        (∀ σ ∈ Whole (V := V) (faces T) r, ∀ i ∈ σ, 1 / a ≤ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ∧ ‖c y + N y (wholePos (d y) 0 s (ϱ y) r i)‖ ≤ a) ∧
        -- on the cone over K the map is linear
        (∀ x ∈ cone (fun a => c y + N y (d y a)) ((univ : Finset V) : Set V), Υ y x = L y x) ∧
        -- on each cone over a simplex of the collar it is linear, or the cone is small, if it has the full dimension
        ∀ σ ∈ Whole (V := V) (faces T) r, (∀ x ∈ cone (fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) (σ : Set _), Υ y x = L y x) ∨
          (Submodule.span ℝ ((fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) '' (σ : Set _)) = ⊤ → Small k a ϑ μ0 (fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) (σ : Set _)) := by
  obtain ⟨s, s0, sϱ, lin, a, ϑ, a1, t0, H⟩ := collar_use hk K ni cp cc cg gp cϱ ϱ0 KC hom w0 near
  obtain ⟨a', a1', H'⟩ := collar_lengths K cp cc cg gp cϱ s0 sϱ
  have cN : ∀ a, Continuous fun y => N y (d y a) := fun a => ((cp a).sub cc).congr fun y => by simp
  refine ⟨s, s0, sϱ, fun r i => ?_, max a a', ϑ, le_max_of_le_left a1, t0, fun μ0 m0 => ?_⟩
  · simp only [wholePos_map]; exact cc.add (wholePos_continuous cN cϱ s r i)
  obtain ⟨r0, h0⟩ := H μ0 m0
  have hs : 0 < 1 + s := by linarith
  refine ⟨r0, fun r hr r1 y => ?_⟩
  have u0 : Υ y 0 = 0 := by have := hom y 0 0 le_rfl; simpa using this
  have z0 : (0 : F) ∈ convexHull ℝ (Set.range (d y)) := ((K y).hull 0).2 fun B _ => by simp
  -- the map is linear on the cone over c + (1 + s)(K - c)
  have ray : ∀ z ∈ convexHull ℝ (Set.range (d y)), ∀ l : ℝ, 0 ≤ l → Υ y (l • (c y + N y ((1 + s) • z))) = L y (l • (c y + N y ((1 + s) • z))) := fun z hz l l0 => by
    refine lin y _ ⟨c y + N y z, ?_, ?_⟩ l l0
    · obtain ⟨m, m0, m1, rfl⟩ := (hull_iff _).1 hz
      refine (hull_iff _).2 ⟨m, m0, m1, ?_⟩
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, m1, one_smul, map_sum, map_smul]
    · show c y + (1 + s) • (c y + N y z - c y) = _; rw [add_sub_cancel_left, map_smul]
  have combine : ∀ {I : Type} [Fintype I] (q : I → F) (m : I → ℝ), (∀ i, 0 ≤ m i) → (∑ i, m i ≠ 0 → ∃ z ∈ convexHull ℝ (Set.range (d y)), ∑ i, (m i / ∑ i, m i) • q i = (1 + s) • z) →
      Υ y (∑ i, m i • (c y + N y (q i))) = L y (∑ i, m i • (c y + N y (q i))) := fun {I} _ q m m0 hz => by
    by_cases t : ∑ i, m i = 0
    · have : ∀ i, m i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => m0 i).1 t i (mem_univ i)
      simp only [this, zero_smul, Finset.sum_const_zero, u0, map_zero]
    · obtain ⟨z, hz, e⟩ := hz t
      have : ∑ i, m i • (c y + N y (q i)) = (∑ i, m i) • (c y + N y ((1 + s) • z)) := by
        rw [← e, map_sum, smul_add, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul, mul_div_cancel₀ _ t, smul_add]
      rw [this]; exact ray z hz _ (Finset.sum_nonneg fun i _ => m0 i)
  refine ⟨fun σ hσ i hi => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := H' r r1 y σ hσ i hi
    exact ⟨(one_div_le_one_div_of_le (by linarith) (le_max_right a a')).trans h1, h2.trans (le_max_right a a')⟩
  · rintro _ ⟨m, m0, -, rfl⟩
    refine combine (d y) m m0 fun t => ⟨(1 + s)⁻¹ • ∑ i, (m i / ∑ i, m i) • d y i, ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    refine (convex_convexHull ℝ _).smul_mem_of_zero_mem z0 ((hull_iff _).2 ⟨_, fun i => div_nonneg (m0 i) (Finset.sum_nonneg fun i _ => m0 i), by rw [← Finset.sum_div, div_self t], rfl⟩) ⟨(inv_pos.2 hs).le, inv_le_one_of_one_le₀ (by linarith)⟩
  · intro σ hσ
    rcases id hσ with hσ' | hσ'
    · left
      rintro _ ⟨m, m0, m1, rfl⟩
      refine combine (fun i => wholePos (d y) 0 s (ϱ y) r i) m m0 fun t => ?_
      have D := (thin_division (K y) s0 (outer_of_edge (K y) s0 (sϱ y) r1)).rename (P' := wholePos (d y) 0 s (ϱ y) r) (j := thinName) thinName_inj (by rintro (a | u | A) <;> rfl)
      have M := (D.fill _).2 ⟨fun i => m i / ∑ i, m i, ⟨fun i => div_nonneg (m0 i) (Finset.sum_nonneg fun i _ => m0 i), by rw [← Finset.sum_div, div_self t], D.down σ hσ' _ fun i hi => by
        by_contra q; exact mem_supp.1 hi (by rw [m1 i (by simpa using q), zero_div])⟩, rfl⟩
      obtain ⟨⟨z, hz, e⟩, -⟩ := (collar_shell (K y) hs _).2 M
      exact ⟨z, hz, by rw [← e]; simp⟩
    · right
      intro sp
      obtain ⟨τ, hτ, e⟩ := hσ'
      have cs : (σ : Set (V ⊕ Lists (Two V) r ⊕ Finset V)) = outerName '' (τ : Set (Lists (Two V) r)) := by rw [e]; ext; simp
      have cc : σ.card = τ.card := by rw [e]; convert card_image_of_injective τ outerName_inj
      have gc : g y (c y) = 1 := by
        obtain ⟨l, -, l1, e⟩ := (hull_iff _).1 z0
        have e := congrArg (fun x => g y (N y x)) e
        have gN : ∀ a, g y (N y (d y a)) = 1 - g y (c y) := fun a => by have := gp y a; rw [map_add] at this; linarith
        simp only [map_zero, map_sum, map_smul, gN, smul_eq_mul, ← Finset.sum_mul, l1, one_mul] at e
        linarith
      have g1 : ∀ i, g y (c y + N y (wholePos (d y) 0 s (ϱ y) r i)) = 1 := fun i => by
        have e := wholePos_map ((g y).toLinearMap ∘ₗ N y) (d y) s (ϱ y) r i
        have o : (fun a => ((g y).toLinearMap ∘ₗ N y) (d y a)) = fun _ => (0 : ℝ) := funext fun a => by
          have := gp y a; rw [map_add, gc] at this
          show g y (N y (d y a)) = 0; linarith
        rw [o, wholePos_zero] at e
        rw [map_add, gc, show g y (N y (wholePos (d y) 0 s (ϱ y) r i)) = 0 from e, add_zero]
      have li := lin_of_aff ((whole_collar_complex (K y) s0 (sϱ y) r1).1 _ hσ) (ni y) (o := c y) (g := g y) fun i => g1 i
      have cd := card_of_span (u := fun i => c y + N y (wholePos (d y) 0 s (ϱ y) r i)) li sp
      rw [cc, hk] at cd
      have sm := (h0 r hr r1 y).2 τ hτ cd
      rw [cs]
      refine small_mono (by linarith) (le_max_left a a') t0 le_rfl (small_names outerName_inj.injOn (fun n _ => ?_) sm)
      show c y + N y (place (level (d y) 0 s (ϱ y)) n) = _
      have one : ∑ w, (n.at w : ℝ) / r = 1 := by
        rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast r1.ne')]; exact_mod_cast n.2
      rw [place_map]; unfold place
      have : ∀ w : Two V, level (fun a => c y + N y (d y a)) (c y) s (ϱ y) w = c y + level (fun a => N y (d y a)) 0 s (ϱ y) w := by
        rintro (a | a) <;> simp [level]
      simp only [this, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, one, one_smul]

end one

/-! ### All collars and all other new cones -/

section all

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Type} [TopologicalSpace S] [CompactSpace S]
  {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)] [∀ j, LinearOrder (Two (V j))]
  {T : ∀ j, Set (Finset (V j))} {c : J → S → E} {g : J → S → E →L[ℝ] ℝ} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {d : ∀ j, S → V j → F j} {N : ∀ j, S → F j →ₗ[ℝ] E}
  {h : ∀ j, S → Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ : J → S → ℝ} {W : Type} [Fintype W] [LinearOrder W] {P : S → W → E} {𝒯 : Set (Finset W)}

/-- The cone of the fan with the names `t` is one of the cones of part (4): the cone over the undivided polytope `K_j`; or the cone over a simplex of the divided collar of `K_j`; or the cone over a simplex of the edgewise subdivision
of the other old simplices. The function `n` gives the names of the generators in the fan. -/
def NewCone (T : ∀ j, Set (Finset (V j))) (c : J → S → E) (d : ∀ j, S → V j → F j) (N : ∀ j, S → F j →ₗ[ℝ] E) (ϱ : J → S → ℝ) (P : S → W → E) (𝒯 : Set (Finset W)) (s : J → ℝ) (r : ℕ) {A : Type} (v : S → A → E) (t : Set A) : Prop :=
  (∃ j, ∃ n : V j → A, Function.Injective n ∧ t = Set.range n ∧ ∀ y a, v y (n a) = c j y + N j y (d j y a)) ∨
  (∃ j, ∃ σ ∈ Whole (V := V j) (faces (T j)) r, ∃ n : V j ⊕ Lists (Two (V j)) r ⊕ Finset (V j) → A, Set.InjOn n σ ∧ t = n '' σ ∧ ∀ y, ∀ i ∈ σ, v y (n i) = c j y + N j y (wholePos (d j y) 0 (s j) (ϱ j y) r i)) ∨
  ∃ σ ∈ Edge 𝒯 r, ∃ n : Lists W r → A, Set.InjOn n σ ∧ t = n '' σ ∧ ∀ y, ∀ i ∈ σ, v y (n i) = place (P y) i

/-- **Section 10, "Collars" and part (4) of the proof of (∗): all new cones meet the condition of Step 10.f, with one a and one ϑ.** Source: "all other new cones are small and satisfy the condition of Step 10.f with one ϑ".
There are constants ϱ₀ (here `s j`), smaller than all ϱ_j(y), and one a and one ϑ such that for each μ₀ and all large r each cone of the three kinds has continuous generators of length in [1/a,a], and if it has the full dimension, Υ_y is linear on it or it is a small simplicial cone with the numbers a, ϑ, μ₀.
Hand proof: `collar_cones` for the finitely many collars, `small_cones` for the other cells; the condition stays true for a larger a and a smaller ϑ.
Fidelity: the same condition, word by word, for all generators and all cones of part (4); `Small` has the distance from 0, the diameter and the two bounds of the coefficients. -/
theorem new_cones {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y)) (ni : ∀ j y, Function.Injective (N j y)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cc : ∀ j, Continuous (c j))
    (cg : ∀ j, Continuous (g j)) (gp : ∀ j y a, g j y (c j y + N j y (d j y a)) = 1) (cϱ : ∀ j, Continuous (ϱ j)) (ϱ0 : ∀ j y, 0 < ϱ j y)
    {C : J → S → Set E} (KC : ∀ j y, convexHull ℝ (Set.range fun a => c j y + N j y (d j y a)) ⊆ C j y) {Υ : S → E → E} {L : J → S → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → Υ y (t • x) = t • Υ y x) {w : ℝ} (w0 : 0 < w) (near : ∀ j y x, x ≠ 0 → Metric.infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j y x)
    (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ s : J → ℝ, (∀ j, 0 < s j ∧ ∀ y, s j < ϱ j y) ∧ ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r →
      ∀ (A : Type) [Fintype A] (v : S → A → E) (t : Set A), NewCone T c d N ϱ P 𝒯 s r v t →
        (∀ i ∈ t, Continuous fun y => v y i) ∧ ∀ y, (∀ i ∈ t, 1 / a ≤ ‖v y i‖ ∧ ‖v y i‖ ≤ a) ∧
          (Submodule.span ℝ (v y '' t) = ⊤ → (∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) t, Υ y x = M x) ∨ Small k a ϑ μ0 (v y) t) := by
  choose s s0 sϱ co a ϑ a1 t0 H using fun j => collar_cones hk (K j) (ni j) (cp j) (cc j) (cg j) (gp j) (cϱ j) (ϱ0 j) (KC j) hom w0 (near j)
  obtain ⟨a', ϑ', a1', t0', H'⟩ := small_cones hk cP dn li
  have an : ∀ j, 0 ≤ a j := fun j => by linarith [a1 j]
  have aj : ∀ j, a j ≤ a' + ∑ j, a j := fun j => by linarith [Finset.single_le_sum (fun j _ => an j) (mem_univ j)]
  have as : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => an j
  have tn : ∀ j, 0 ≤ (ϑ j)⁻¹ := fun j => (inv_pos.2 (t0 j)).le
  have ts : 0 ≤ ∑ j, (ϑ j)⁻¹ := Finset.sum_nonneg fun j _ => tn j
  have tp : 0 < ϑ'⁻¹ + ∑ j, (ϑ j)⁻¹ := add_pos_of_pos_of_nonneg (inv_pos.2 t0') ts
  have tj : ∀ j, (ϑ'⁻¹ + ∑ j, (ϑ j)⁻¹)⁻¹ ≤ ϑ j := fun j => inv_le_of_inv_le₀ (t0 j) (by linarith [Finset.single_le_sum (fun j _ => tn j) (mem_univ j), inv_pos.2 t0'])
  have tt : (ϑ'⁻¹ + ∑ j, (ϑ j)⁻¹)⁻¹ ≤ ϑ' := inv_le_of_inv_le₀ t0' (by linarith)
  refine ⟨s, fun j => ⟨s0 j, sϱ j⟩, a' + ∑ j, a j, (ϑ'⁻¹ + ∑ j, (ϑ j)⁻¹)⁻¹, by linarith, inv_pos.2 tp, fun μ0 m0 => ?_⟩
  choose r0 h0 using fun j => H j μ0 m0
  obtain ⟨r0', h0'⟩ := H' μ0 m0
  refine ⟨r0' + ∑ j, r0 j, fun r hr r1 A _ v t => ?_⟩
  have rj : ∀ j, r0 j ≤ r := fun j => by have := Finset.single_le_sum (fun j _ => Nat.zero_le (r0 j)) (mem_univ j); omega
  have wide : ∀ {b x : ℝ}, 1 ≤ b → b ≤ a' + ∑ j, a j → 1 / b ≤ x ∧ x ≤ b → 1 / (a' + ∑ j, a j) ≤ x ∧ x ≤ a' + ∑ j, a j := fun b1 b2 hx =>
    ⟨(one_div_le_one_div_of_le (by linarith) b2).trans hx.1, hx.2.trans b2⟩
  rintro (⟨j, n, inj, rfl, e⟩ | ⟨j, σ, hσ, n, inj, rfl, e⟩ | ⟨σ, hσ, n, inj, rfl, e⟩)
  · refine ⟨?_, fun y => ⟨?_, fun _ => .inl ⟨(L j y).toLinearMap, fun x hx => (h0 j r (rj j) r1 y).2.1 x ?_⟩⟩⟩
    · rintro _ ⟨i, rfl⟩; simp only [e]; exact cp j i
    · rintro _ ⟨i, rfl⟩
      rw [e]
      have m : ({i} : Finset (V j)).image Sum.inl ∈ Whole (V := V j) (faces (T j)) r :=
        ((whole_collar_rule (K j y) (s0 j) (sϱ j y) r1).2 {i}).2 (by obtain ⟨B, hB, iB⟩ := (K j y).vert i; exact ⟨B, hB, singleton_subset_iff.2 iB⟩)
      exact wide (a1 j) (aj j) ((h0 j r (rj j) r1 y).1 _ m (.inl i) (by simp))
    · exact cone_names (n := n) inj.injOn (fun i _ => e y i) (by rwa [coe_univ, Set.image_univ])
  · refine ⟨?_, fun y => ⟨?_, fun sp => ?_⟩⟩
    · rintro _ ⟨i, hi, rfl⟩; simp only [fun y => e y i hi]; exact co j r i
    · rintro _ ⟨i, hi, rfl⟩; rw [e y i hi]; exact wide (a1 j) (aj j) ((h0 j r (rj j) r1 y).1 σ hσ i hi)
    · rcases (h0 j r (rj j) r1 y).2.2 σ hσ with q | q
      · exact .inl ⟨(L j y).toLinearMap, fun x hx => q x (cone_names inj (e y) hx)⟩
      · refine .inr (small_mono (by linarith [a1 j]) (aj j) (inv_pos.2 tp) (tj j) (small_names inj (e y) (q ?_)))
        rw [← sp, Set.image_image]; exact congrArg _ (Set.image_congr fun i hi => (e y i hi).symm)
  · refine ⟨?_, fun y => ⟨?_, fun sp => .inr ?_⟩⟩
    · rintro _ ⟨i, hi, rfl⟩; simp only [fun y => e y i hi]; exact continuous_finsetSum _ fun w _ => (cP w).const_smul _
    · rintro _ ⟨i, hi, rfl⟩; rw [e y i hi]
      exact wide a1' (by linarith) ((h0' r (by omega) r1 y).1 i (dn _ hσ.1 _ (subset_biUnion_of_mem _ hi)))
    · have cd := card_of_span (u := place (P y)) (edge_li (li y) r1 hσ) (by rw [← sp, Set.image_image]; exact congrArg _ (Set.image_congr fun i hi => (e y i hi).symm))
      exact small_mono (by linarith) (by linarith) (inv_pos.2 tp) tt (small_names inj (e y) ((h0' r (by omega) r1 y).2 σ hσ (cd.trans hk)))

/-- **Part (4) of the proof of (∗):** "Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f."
For all large r: if the cones over the K_j, over the simplices of the divided collars and over the simplices of the edgewise subdivision of the other cells are the cones of full dimension of complete fans with one table 𝒦, then for each y the map that is linear on each cone and equal to Υ_y at the generators is a homeomorphism, and the images of the cones form a complete fan with the same table.
Hand proof: `new_cones` gives a and ϑ; Step 10.f (`secant`) gives μ₀ for them; `new_cones` for this μ₀ gives r₀.
Fidelity: the use of Step 10.f in the print. That the cells form one complete fan is the hypothesis `IsFan`. The names of the fan are the names of its rays. -/
theorem collar_secant [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E = k + 1) (K : ∀ j y, Body3 (d j y) 0 (T j) (h j y)) (ni : ∀ j y, Function.Injective (N j y)) (cp : ∀ j a, Continuous fun y => c j y + N j y (d j y a)) (cc : ∀ j, Continuous (c j))
    (cg : ∀ j, Continuous (g j)) (gp : ∀ j y a, g j y (c j y + N j y (d j y a)) = 1) (cϱ : ∀ j, Continuous (ϱ j)) (ϱ0 : ∀ j y, 0 < ϱ j y)
    {C : J → S → Set E} (KC : ∀ j y, convexHull ℝ (Set.range fun a => c j y + N j y (d j y a)) ⊆ C j y) {Υ : S → E ≃ₜ E} (hΥ : IsMotion Υ) {L : J → S → E →L[ℝ] E}
    {w : ℝ} (w0 : 0 < w) (near : ∀ j y x, x ≠ 0 → Metric.infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j y x)
    (cP : ∀ w, Continuous fun y => P y w) (dn : ∀ A ∈ 𝒯, ∀ B ⊆ A, B ∈ 𝒯) (li : ∀ y, ∀ τ ∈ 𝒯, LinearIndependent ℝ fun i : τ => P y i) :
    ∃ s : J → ℝ, (∀ j, 0 < s j ∧ ∀ y, s j < ϱ j y) ∧ ∃ r0 : ℕ, ∀ r, r0 ≤ r → 0 < r →
      ∀ (A : Type) [Fintype A] (𝒦 : Set (Set A)) (v : S → A → E), (∀ y, IsFan (v y) 𝒦) → (∀ i, {i} ∈ 𝒦) →
        (∀ t ∈ 𝒦, (∃ y, Submodule.span ℝ (v y '' t) = ⊤) → NewCone T c d N ϱ P 𝒯 s r v t) →
        ∀ y, ∃ G : E ≃ₜ E, (∀ t ∈ 𝒦, ∃ M : E →ₗ[ℝ] E, ∀ x ∈ cone (v y) t, G x = M x) ∧ (∀ i, G (v y i) = Υ y (v y i)) ∧
          IsFan (fun i => Υ y (v y i)) 𝒦 ∧ ∀ t ∈ 𝒦, G '' cone (v y) t = cone (fun i => Υ y (v y i)) t := by
  obtain ⟨s, hs, a, ϑ, a1, t0, H⟩ := new_cones hk K ni cp cc cg gp cϱ ϱ0 KC (Υ := fun y => Υ y) hΥ.hom w0 near cP dn li
  obtain ⟨μ0, m0, G⟩ := PL.M6.Secant.secant hk hΥ a1 t0
  obtain ⟨r0, h0⟩ := H μ0 m0
  refine ⟨s, hs, r0, fun r hr r1 A _ 𝒦 v fan ray new y => ?_⟩
  obtain ⟨G, g1, g2, g3, g4⟩ := G A 𝒦 v fan (fun y i => by
    obtain ⟨t, ht, it, sp⟩ := (fan y).top _ (ray i)
    exact ((h0 r hr r1 A v t (new t ht ⟨y, sp⟩)).2 y).1 i (it rfl)) (fun y t ht sp => ((h0 r hr r1 A v t (new t ht ⟨y, sp⟩)).2 y).2 sp) y
  exact ⟨G, g1, fun i => g2 i (ray i), g3, g4⟩

end all

end MarkedFacets.Remarks.Collar
