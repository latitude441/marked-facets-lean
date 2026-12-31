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
# The cones over the proper faces of a polytope, seen from an inner point

A step for part (3) of the proof of (∗) in Section 10. It is not a printed statement of its own.

HAND PROOF
(a) A pointed cone in V is given by its vertices X_i and its facet forms N_F, with the table of the zeros, and o is a point where all N_F are > 0. Let π be the projection along o. Each fibre z + ℝo has exactly one point where all N_F ≥ 0 and one is 0: take t as the maximum of -N_F(z)/N_F(o). So π maps the boundary bijectively onto the image, and the images of the cones over the proper faces cover it.
Two such cones: a common point of the images has one preimage on the boundary. All forms of both faces vanish there, so it is in the cone over the common vertices.
Faces: a set of vertices cut out by the facets T' is cut out in the image by the form L = Σ_{T'} N_F, corrected by a multiple of one N_{F0}, F0 a facet of the given cone, so that it vanishes at o. For the other direction let φ ≥ 0 on the cone over the face of T and let s' be the vertices of this face with φ = 0. If all facets through s' contain X_i, then a - εX_i, a = Σ_{s'} X, is in the cone for a small ε > 0, so it is a sum of vertices of the face of T, and 0 ≤ φ(a - εX_i) = -εφ(X_i). So X_i is in s'.
Full dimension: a form that vanishes on a facet F is a multiple of N_F, and it vanishes at o only if it is 0. So the image of a facet spans. If a face in F has a spanning image and is in the facet G also, then N_G corrected by N_F is a form of the image that vanishes on it, so it is 0 and G has all vertices of F.

FIDELITY. The word "complete fan" is `PL.M6.Secant.IsFan` (pointed cones, all faces, intersections, cover, each cone in one of full dimension). The conditions of `FaceData` are the double description of a pointed cone with each vertex and each facet listed once; the point o is in the interior.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `FaceData.fan` DIFFERENT: a standard fact that the paper uses and does not state. It stands for no printed statement.
-/

open Finset Filter Topology

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false

/-- **The double description of a cone with an inner point `o`.** The vectors `X i` are the vertices, the forms `N F` the facets, `Zf` is the table of the incidences. -/
structure FaceData {V I Ψ : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] (X : I → V) (N : Ψ → V →ₗ[ℝ] ℝ) (o : V) (Zf : Ψ → I → Prop) : Prop where
  nn : ∀ F i, 0 ≤ N F (X i)
  tab : ∀ F i, N F (X i) = 0 ↔ Zf F i
  comp : ∀ z, (∀ F, 0 ≤ N F z) → ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ z = ∑ i, b i • X i
  org : ∀ F, 0 < N F o
  ne : Nonempty Ψ
  inc : ∀ i, ∃ F, Zf F i
  sep : ∀ i i', (∀ F, Zf F i → Zf F i') → i' = i
  kf : ∀ F (q : V →ₗ[ℝ] ℝ), (∀ i, Zf F i → q (X i) = 0) → ∃ c : ℝ, q = c • N F

/-- the table of the proper faces: the common zeros of one or more facets -/
def FaceTable {I Ψ : Type} (Zf : Ψ → I → Prop) : Set (Set I) := {s | ∃ T : Set Ψ, T.Nonempty ∧ s = {i | ∀ F ∈ T, Zf F i}}

namespace FaceData

variable {V I Ψ : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] [Finite Ψ] {X : I → V} {N : Ψ → V →ₗ[ℝ] ℝ} {o : V} {Zf : Ψ → I → Prop}

variable (D : FaceData X N o Zf)

include D

theorem sum_nn {b : I → ℝ} (b0 : ∀ i, 0 ≤ b i) (F : Ψ) : 0 ≤ N F (∑ i, b i • X i) := by
  rw [map_sum]; exact sum_nonneg fun i _ => by rw [map_smul]; exact mul_nonneg (b0 i) (D.nn F i)

theorem supp {b : I → ℝ} (b0 : ∀ i, 0 ≤ b i) {F : Ψ} (h : N F (∑ i, b i • X i) = 0) {i : I} (hi : b i ≠ 0) : Zf F i := by
  rw [map_sum] at h; simp only [map_smul, smul_eq_mul] at h
  exact (D.tab F i).1 ((mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (b0 i) (D.nn F i)).1 h i (mem_univ i))).resolve_left hi)

theorem zero_of {b : I → ℝ} {F : Ψ} (h : ∀ i, b i ≠ 0 → Zf F i) : N F (∑ i, b i • X i) = 0 := by
  rw [map_sum]; refine sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases q : b i = 0
  · rw [q, zero_mul]
  · rw [(D.tab F i).2 (h i q), mul_zero]

theorem notall (i : I) : ∃ G, ¬ Zf G i := by
  by_contra q; push Not at q
  obtain ⟨F⟩ := D.ne
  obtain ⟨b, -, h⟩ := D.comp o fun F => (D.org F).le
  have := D.org F
  rw [h, D.zero_of fun i' _ => (D.sep i' i fun G _ => q G) ▸ q F] at this
  exact lt_irrefl _ this

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {π : V →ₗ[ℝ] E}

/-- two points on the boundary with the same image are equal -/
theorem uniq (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) {z z' : V} (h : ∀ F, 0 ≤ N F z) (h0 : ∃ F, N F z = 0) (h' : ∀ F, 0 ≤ N F z') (h0' : ∃ F, N F z' = 0) (e : π z = π z') : z = z' := by
  obtain ⟨t, ht⟩ := (kπ (z - z')).1 (by rw [map_sub, e, sub_self])
  have k : ∀ F, N F z - N F z' = t * N F o := fun F => by rw [← map_sub, ht, map_smul, smul_eq_mul]
  obtain ⟨F, hF⟩ := h0
  obtain ⟨F', hF'⟩ := h0'
  have t1 : t ≤ 0 := by by_contra q; push Not at q; have := mul_pos q (D.org F); linarith [k F, h' F]
  have t2 : 0 ≤ t := by by_contra q; push Not at q; have := mul_neg_of_neg_of_pos q (D.org F'); linarith [k F', h F']
  rw [le_antisymm t1 t2, zero_smul] at ht; exact sub_eq_zero.1 ht

omit D [Finite Ψ] in
theorem cone_pi {s : Set I} {x : E} : x ∈ cone (fun i => π (X i)) s ↔ ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≠ 0 → i ∈ s) ∧ x = π (∑ i, b i • X i) := by
  constructor
  · rintro ⟨b, b0, b1, rfl⟩
    exact ⟨b, b0, fun i hi => by by_contra q; exact hi (b1 i q), by rw [map_sum]; exact sum_congr rfl fun i _ => (map_smul _ _ _).symm⟩
  · rintro ⟨b, b0, b1, rfl⟩
    exact ⟨b, b0, fun i hi => by by_contra q; exact hi (b1 i q), by rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _⟩

omit [Fintype I] [Finite Ψ] D in
/-- a form that is 0 at `o` is a form of the image -/
theorem descend (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) (sπ : Function.Surjective π) {q : V →ₗ[ℝ] ℝ} (h : q o = 0) : ∃ φ : E →ₗ[ℝ] ℝ, ∀ z, φ (π z) = q z := by
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sπ)
  refine ⟨q ∘ₗ g, fun z => ?_⟩
  obtain ⟨t, ht⟩ := (kπ (g (π z) - z)).1 (by rw [map_sub, sub_eq_zero]; exact congrArg (fun f : E →ₗ[ℝ] E => f (π z)) hg)
  have := congrArg q ht
  rw [map_sub, map_smul, h, smul_zero, sub_eq_zero] at this; exact this

theorem span_top (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) (sπ : Function.Surjective π) (F : Ψ) : Submodule.span ℝ ((fun i => π (X i)) '' {i | Zf F i}) = ⊤ := by
  by_contra n
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
  obtain ⟨c, hc⟩ := D.kf F (f ∘ₗ π) fun i hi => hf (Submodule.subset_span ⟨i, hi, rfl⟩)
  have h1 := congrArg (fun q : V →ₗ[ℝ] ℝ => q o) hc
  have h2 : π o = 0 := (kπ o).2 ⟨1, (one_smul _ _).symm⟩
  simp only [LinearMap.comp_apply, h2, map_zero, LinearMap.smul_apply, smul_eq_mul] at h1
  have c0 : c = 0 := (mul_eq_zero.1 h1.symm).resolve_right (D.org F).ne'
  rw [c0, zero_smul] at hc
  refine f0 (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := sπ x
  exact congrArg (fun q : V →ₗ[ℝ] ℝ => q z) hc

/-- **The cones over the proper faces, seen from an inner point, are a complete fan.** Hand proof: (a) of the first comment. -/
theorem fan (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) (sπ : Function.Surjective π) : PL.M6.Secant.IsFan (fun i => π (X i)) (FaceTable Zf) := by
  have single : ∀ i, {i} ∈ FaceTable Zf := fun i => ⟨{F | Zf F i}, D.inc i, by
    ext i'; constructor
    · rintro rfl F hF; exact hF
    · intro h; exact D.sep i i' h⟩
  refine ⟨?_, fun s _ i _ => single i, fun i _ q => ?_, ?_, ?_, fun x => ?_, ?_⟩
  · rintro s ⟨T, ⟨F, hF⟩, rfl⟩ x hx hx'
    obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
    obtain ⟨b', b0', b1', e⟩ := cone_pi.1 hx'
    obtain ⟨t, ht⟩ := (kπ (∑ i, b i • X i + ∑ i, b' i • X i)).1 (by rw [map_add, ← e, add_neg_cancel])
    have t0 : t = 0 := by
      have := congrArg (N F) ht
      rw [map_add, D.zero_of fun i hi => b1 i hi F hF, D.zero_of fun i hi => b1' i hi F hF, add_zero, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (D.org F).ne'
    rw [t0, zero_smul] at ht
    have z : ∀ G, N G (∑ i, b i • X i) = 0 := fun G => by
      have := congrArg (N G) ht
      rw [map_add, map_zero] at this
      linarith [D.sum_nn b0 G, D.sum_nn b0' G]
    have : ∀ i, b i = 0 := fun i => by
      by_contra q
      obtain ⟨G, hG⟩ := D.notall i
      exact hG (D.supp b0 (z G) q)
    simp [this]
  · obtain ⟨t, ht⟩ := (kπ (X i)).1 q
    obtain ⟨F, hF⟩ := D.inc i
    have t0 : t = 0 := by
      have := (D.tab F i).2 hF
      rw [ht, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (D.org F).ne'
    obtain ⟨G, hG⟩ := D.notall i
    exact hG ((D.tab G i).1 (by rw [ht, t0, zero_smul, map_zero]))
  · rintro s ⟨T, ⟨F0, hF0⟩, rfl⟩ C
    constructor
    · rintro ⟨φ, h1, rfl⟩
      let s' : Set I := {i | (∀ F ∈ T, Zf F i) ∧ φ (π (X i)) = 0}
      have gen : ∀ i, (∀ F ∈ T, Zf F i) → 0 ≤ φ (π (X i)) := fun i hi => h1 _ (gen_cone hi)
      refine ⟨s', ⟨{F | ∀ i ∈ s', Zf F i}, ⟨F0, fun i hi => hi.1 F0 hF0⟩, Set.Subset.antisymm (fun i hi F hF => hF i hi) fun i hi => ?_⟩, fun i hi => hi.1, ?_⟩
      · have iT : ∀ F ∈ T, Zf F i := fun F hF => hi F fun i' hi' => hi'.1 F hF
        refine ⟨iT, le_antisymm ?_ (gen i iT)⟩
        by_contra q; push Not at q
        let a : V := ∑ i', if i' ∈ s' then X i' else 0
        have na : ∀ q : V →ₗ[ℝ] ℝ, q a = ∑ i', if i' ∈ s' then q (X i') else 0 := fun q => by
          rw [map_sum]; exact sum_congr rfl fun i' _ => by split_ifs <;> simp
        have ev : ∀ G, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ N G (a - ε • X i) := fun G => by
          by_cases hG : ∀ i' ∈ s', Zf G i'
          · refine Eventually.of_forall fun ε => ?_
            rw [map_sub, map_smul, (D.tab G i).2 (hi G hG), smul_zero, sub_zero, na]
            exact sum_nonneg fun i' _ => by split_ifs; exacts [D.nn G i', le_rfl]
          · push Not at hG
            obtain ⟨i', h1, h2⟩ := hG
            have p : 0 < N G a := by
              rw [na]
              refine sum_pos' (fun i' _ => by split_ifs; exacts [D.nn G i', le_rfl]) ⟨i', mem_univ _, ?_⟩
              rw [ite_eq_left h1]; exact lt_of_le_of_ne (D.nn G i') fun k => h2 ((D.tab G i').1 k.symm)
            have c : Continuous fun ε : ℝ => N G a - ε * N G (X i) := by fun_prop
            have := (c.tendsto 0).eventually (lt_mem_nhds (show 0 < N G a - 0 * N G (X i) by rw [zero_mul, sub_zero]; exact p))
            filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
            rw [map_sub, map_smul, smul_eq_mul]; exact hε.le
        obtain ⟨ε, h2, h3⟩ := ((eventually_all.2 ev).and self_mem_nhdsWithin).exists
        have h3 : 0 < ε := h3
        obtain ⟨b, b0, hb⟩ := D.comp _ h2
        have bs : ∀ i', b i' ≠ 0 → ∀ F ∈ T, Zf F i' := fun i' hi' F hF => D.supp b0 (by
          rw [← hb, map_sub, map_smul, (D.tab F i).2 (iT F hF), smul_zero, sub_zero, na]
          exact sum_eq_zero fun i' _ => by split_ifs with k; exacts [(D.tab F i').2 (k.1 F hF), rfl]) hi'
        have p1 : 0 ≤ (φ ∘ₗ π) (a - ε • X i) := by
          rw [hb, map_sum]
          refine sum_nonneg fun i' _ => ?_
          rw [map_smul, smul_eq_mul]
          by_cases k : b i' = 0
          · rw [k, zero_mul]
          · exact mul_nonneg (b0 i') (gen i' (bs i' k))
        rw [map_sub, na, map_smul, smul_eq_mul, sum_eq_zero fun i' _ => by split_ifs with k; exacts [k.2, rfl]] at p1
        have : 0 < ε * φ (π (X i)) := mul_pos h3 q
        have p1 : 0 ≤ 0 - ε * φ (π (X i)) := p1
        linarith
      · ext x; constructor
        · rintro ⟨hx, z⟩
          obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
          refine cone_pi.2 ⟨b, b0, fun i hi => ⟨b1 i hi, ?_⟩, rfl⟩
          rw [map_sum, map_sum] at z
          simp only [map_smul, smul_eq_mul] at z
          have nn : ∀ i ∈ univ, 0 ≤ b i * φ (π (X i)) := fun i _ => by
            by_cases k : b i = 0
            · rw [k, zero_mul]
            · exact mul_nonneg (b0 i) (gen i (b1 i k))
          exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg nn).1 z i (mem_univ i))).resolve_left hi
        · intro hx
          obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
          refine ⟨cone_pi.2 ⟨b, b0, fun i hi => (b1 i hi).1, rfl⟩, ?_⟩
          rw [map_sum, map_sum]
          refine sum_eq_zero fun i _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]
          by_cases k : b i = 0
          · rw [k, zero_mul]
          · rw [(b1 i k).2, mul_zero]
    · rintro ⟨s', ⟨T', -, rfl⟩, sub, rfl⟩
      have : Fintype Ψ := Fintype.ofFinite _
      let L : V →ₗ[ℝ] ℝ := ∑ F, if F ∈ T' then N F else 0
      have hL : ∀ z, L z = ∑ F, if F ∈ T' then N F z else 0 := fun z => by
        show (∑ F, if F ∈ T' then N F else 0) z = _
        rw [LinearMap.sum_apply]; exact sum_congr rfl fun F _ => by split_ifs <;> rfl
      obtain ⟨φ, hφ⟩ := descend (q := L - (L o / N F0 o) • N F0) kπ sπ (by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (D.org F0).ne', sub_self])
      have on : ∀ i, (∀ F ∈ T, Zf F i) → φ (π (X i)) = L (X i) := fun i hi => by
        rw [hφ, LinearMap.sub_apply, LinearMap.smul_apply, (D.tab F0 i).2 (hi F0 hF0), smul_zero, sub_zero]
      have Ln : ∀ i, 0 ≤ L (X i) := fun i => by rw [hL]; exact sum_nonneg fun F _ => by split_ifs; exacts [D.nn F i, le_rfl]
      have L0 : ∀ i, L (X i) = 0 ↔ ∀ F ∈ T', Zf F i := fun i => by
        rw [hL, sum_eq_zero_iff_of_nonneg fun F _ => by split_ifs; exacts [D.nn F i, le_rfl]]
        constructor
        · intro h F hF; have := h F (mem_univ F); rw [ite_eq_left hF] at this; exact (D.tab F i).1 this
        · intro h F _; split_ifs with k; exacts [(D.tab F i).2 (h F k), rfl]
      have val : ∀ b : I → ℝ, (∀ i, b i ≠ 0 → ∀ F ∈ T, Zf F i) → φ (π (∑ i, b i • X i)) = ∑ i, b i * L (X i) := fun b b1 => by
        rw [map_sum, map_sum]; refine sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]
        by_cases k : b i = 0
        · rw [k, zero_mul, zero_mul]
        · rw [on i (b1 i k)]
      refine ⟨φ, fun x hx => ?_, ?_⟩
      · obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
        rw [val b b1]; exact sum_nonneg fun i _ => mul_nonneg (b0 i) (Ln i)
      · ext x; constructor
        · intro hx
          obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
          have b1' : ∀ i, b i ≠ 0 → ∀ F ∈ T, Zf F i := fun i hi => sub (b1 i hi)
          refine ⟨cone_pi.2 ⟨b, b0, b1', rfl⟩, ?_⟩
          rw [val b b1']
          refine sum_eq_zero fun i _ => ?_
          by_cases k : b i = 0
          · rw [k, zero_mul]
          · rw [(L0 i).2 (b1 i k), mul_zero]
        · rintro ⟨hx, z⟩
          obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
          rw [val b b1] at z
          exact cone_pi.2 ⟨b, b0, fun i hi => (L0 i).1 ((mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (b0 i) (Ln i)).1 z i (mem_univ i))).resolve_left hi), rfl⟩
  · rintro s ⟨T, ⟨F, hF⟩, rfl⟩ s' ⟨T', ⟨F', hF'⟩, rfl⟩
    have e : ({i | ∀ F ∈ T, Zf F i} ∩ {i | ∀ F ∈ T', Zf F i} : Set I) = {i | ∀ F ∈ T ∪ T', Zf F i} := by
      ext i; constructor
      · rintro ⟨h, h'⟩ G (hG | hG); exacts [h G hG, h' G hG]
      · intro h; exact ⟨fun G hG => h G (.inl hG), fun G hG => h G (.inr hG)⟩
    refine ⟨⟨T ∪ T', ⟨F, .inl hF⟩, e⟩, Set.Subset.antisymm ?_ fun x hx => ?_⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
      obtain ⟨b', b0', b1', q⟩ := cone_pi.1 hx'
      have q := D.uniq kπ (D.sum_nn b0) ⟨F, D.zero_of fun i hi => b1 i hi F hF⟩ (D.sum_nn b0') ⟨F', D.zero_of fun i hi => b1' i hi F' hF'⟩ q
      exact cone_pi.2 ⟨b, b0, fun i hi => ⟨b1 i hi, fun G hG => D.supp b0 (by rw [q]; exact D.zero_of fun i hi => b1' i hi G hG) hi⟩, rfl⟩
    · obtain ⟨b, b0, b1, rfl⟩ := cone_pi.1 hx
      exact ⟨cone_pi.2 ⟨b, b0, fun i hi => (b1 i hi).1, rfl⟩, cone_pi.2 ⟨b, b0, fun i hi => (b1 i hi).2, rfl⟩⟩
  · obtain ⟨z, rfl⟩ := sπ x
    have := D.ne
    obtain ⟨F0, h⟩ := Finite.exists_max fun F => -(N F z) / N F o
    let t := -(N F0 z) / N F0 o
    have e : ∀ F, N F (z + t • o) = N F z + t * N F o := fun F => by rw [map_add, map_smul, smul_eq_mul]
    have e0 : N F0 (z + t • o) = 0 := by rw [e, div_mul_cancel₀ _ (D.org F0).ne']; ring
    obtain ⟨b, b0, hb⟩ := D.comp (z + t • o) fun F => by
      rw [e]; have := (div_le_iff₀ (D.org F)).1 (h F); linarith
    refine ⟨_, ⟨{F0}, ⟨F0, rfl⟩, rfl⟩, cone_pi.2 ⟨b, b0, fun i hi F hF => ?_, ?_⟩⟩
    · rw [Set.mem_singleton_iff.1 hF]; exact D.supp b0 (hb ▸ e0) hi
    · rw [← hb, map_add, (kπ (t • o)).2 ⟨t, rfl⟩, add_zero]
  · rintro s ⟨T, ⟨F, hF⟩, rfl⟩
    refine ⟨_, ⟨{F}, ⟨F, rfl⟩, rfl⟩, fun i hi G hG => by rw [Set.mem_singleton_iff.1 hG]; exact hi F hF, ?_⟩
    have := D.span_top kπ sπ F
    simpa using this

/-- a cone of full dimension is the cone over one facet -/
theorem full (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) (sπ : Function.Surjective π) {s : Set I} (hs : s ∈ FaceTable Zf) (sp : Submodule.span ℝ ((fun i => π (X i)) '' s) = ⊤) : ∃ F, s = {i | Zf F i} := by
  obtain ⟨T, ⟨F, hF⟩, rfl⟩ := hs
  refine ⟨F, Set.Subset.antisymm (fun i hi => hi F hF) fun i hi G hG => ?_⟩
  obtain ⟨φ, hφ⟩ := descend (q := N G - (N G o / N F o) • N F) kπ sπ (by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (D.org F).ne', sub_self])
  have z : φ = 0 := by
    have : Submodule.span ℝ ((fun i => π (X i)) '' {i | ∀ F ∈ T, Zf F i}) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      show φ (π (X i)) = 0
      rw [hφ, LinearMap.sub_apply, LinearMap.smul_apply, (D.tab _ _).2 (hi G hG), (D.tab _ _).2 (hi F hF), smul_zero, sub_zero]
    rw [sp, top_le_iff] at this; exact LinearMap.ker_eq_top.1 this
  have := hφ (X i)
  rw [z, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.smul_apply, (D.tab _ _).2 hi, smul_zero, sub_zero] at this
  exact (D.tab _ _).1 this.symm

/-- independent vertices of one facet have independent images -/
theorem indep (kπ : ∀ z, π z = 0 ↔ ∃ t : ℝ, z = t • o) {F : Ψ} (h : LinearIndependent ℝ fun i : {i | Zf F i} => X i) : LinearIndependent ℝ fun i : {i | Zf F i} => π (X i) := by
  have : Fintype {i | Zf F i} := Fintype.ofFinite _
  refine Fintype.linearIndependent_iff.2 fun b hb i => Fintype.linearIndependent_iff.1 h b ?_ i
  obtain ⟨t, ht⟩ := (kπ (∑ i : {i | Zf F i}, b i • X i)).1 (by rw [map_sum, ← hb]; exact sum_congr rfl fun i _ => map_smul _ _ _)
  have t0 : t = 0 := by
    have := congrArg (N F) ht
    rw [map_sum, map_smul, smul_eq_mul, sum_eq_zero fun i _ => by rw [map_smul, (D.tab F i).2 i.2, smul_zero]] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (D.org F).ne'
  rw [ht, t0, zero_smul]

end FaceData

end MarkedFacets.Remarks.Collar
