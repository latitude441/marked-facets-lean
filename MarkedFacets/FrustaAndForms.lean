/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.IntroSentences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let 0 be an inner point of D and η > 0, and let h be affine on ℝⁿ × ℝ, with h ≥ 0 on the vertices (v, 0) and ((1 + η)v, 1). Write h(x, 0) = b + ⟨a, x⟩ and h(x, 1) = b' + ⟨a, x⟩.
Then h((1+η)v, 1) = (1+η)(b'/(1+η) + ⟨a, v⟩). For a face that meets both ends, both functions of v are 0 at a vertex and not negative, so b = b'/(1+η) = -min⟨a, v⟩, and the face is F × {0, 1} for one face F of D
(`frustum_faces`). The other faces are the faces of the two ends.
So the lattice depends only on the faces of D. For a facet other than the ends b > 0, because 0 is an inner point (`inner_zero`), and b' = (1+η)b > b. This is the condition of growth: the value at (0, 1) is larger than
the value at (0, 0).

=== FIDELITY
Printed: "\emph{Frusta.} Let $D$ be a body with $0$ in its interior and $\eta>0$. The hull of $D\times\{0\}\cup(1+\eta)D\times\{1\}$ is a slab from $D$ to $(1+\eta)D$ with \eqref{eq:grow}, because a facet other than the
ends touches both ends in the faces with one and the same outer normal."
Lean: `frustum_slab`, for each dimension n and each finite list D of points that are the vertices of a polytope with 0 in its interior: the hull is a polytope; its two ends are facets; its face lattice depends only on
the faces of D (so in a family of bodies with one lattice the slab has one lattice); and for each facet other than the ends the form is larger at the point (0, 1) than at (0, 0), which is condition (10.1) (label eq:grow)
with p_0 = (0, 0), p_1 = (0, 1). The vertices are products of η and of the coordinates of D, so they are regular if η and D are regular; this last remark is not in the statement.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `frustum_slab` STRONGER: in every dimension n, not only three. The printed
reason (one and the same outer normal at both ends) is not stated.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## Section 10.1: frusta -/

/-- The vertices of the hull of `D × {0} ∪ (1 + η) D × {1}`. The coordinate `0` is the height. -/
def frustum {A : Type} {n : ℕ} (η : ℝ) (D : A → Fin n → ℝ) : Fin 2 × A → Fin (n + 1) → ℝ := fun v => (![vecCons 0 (D v.2), vecCons 1 ((1 + η) • D v.2)] : Fin 2 → Fin (n + 1) → ℝ) v.1

section frusta
variable {A : Type} {n : ℕ} {η : ℝ} {D : A → Fin n → ℝ}

theorem frustum_value (b : ℝ) (a : Fin (n + 1) → ℝ) (i : A) :
    b + ∑ k, a k * frustum η D (0, i) k = b + ∑ k, a k.succ * D i k ∧ b + ∑ k, a k * frustum η D (1, i) k = b + a 0 + (1 + η) * ∑ k, a k.succ * D i k := by
  constructor
  · simp [frustum, Fin.sum_univ_succ]
  · simp only [frustum, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_succ, Matrix.cons_val_succ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [mul_one, add_assoc]; congr 2; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The point `0` is an inner point: an affine function that is not negative at the vertices is not negative at `0`, and if it is `0` there, its linear part is `0` at the vertices. -/
theorem inner_zero [Finite A] (h0 : (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D))) {b : ℝ} {a : Fin n → ℝ} (h : ∀ i, 0 ≤ b + ∑ k, a k * D i k) : 0 ≤ b ∧ (b = 0 → a = 0) := by
  have H : ∀ x ∈ convexHull ℝ (Set.range D), 0 ≤ b + ∑ k, a k * x k := by
    have cv : Convex ℝ {x : Fin n → ℝ | 0 ≤ b + ∑ k, a k * x k} := by
      intro x hx y hy s t hs ht st
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      have : b + ∑ k, a k * (s * x k + t * y k) = s * (b + ∑ k, a k * x k) + t * (b + ∑ k, a k * y k) := by
        have e : ∑ k, a k * (s * x k + t * y k) = s * ∑ k, a k * x k + t * ∑ k, a k * y k := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e]; linear_combination -b * st
      rw [this]; positivity
    exact fun x hx => convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) cv hx
  refine ⟨by simpa using H 0 (interior_subset h0), fun b0 => ?_⟩
  -- a small multiple of `-a` is in the hull
  have ct : Filter.Tendsto (fun s : ℝ => s • (-a)) (nhds 0) (nhds 0) := by
    have : Continuous fun s : ℝ => s • (-a) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨s, hs, s0⟩ := ((ct.eventually (mem_interior_iff_mem_nhds.1 h0)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), _).exists
  have q := H _ hs
  have e : b + ∑ k, a k * (s • (-a)) k = -(s * ∑ k, a k * a k) := by
    rw [b0, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp; ring
  rw [e] at q
  have s0 : 0 < s := s0
  have nn : 0 ≤ ∑ k, a k * a k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have z : ∑ k, a k * a k = 0 := le_antisymm (by by_contra c; push Not at c; nlinarith [mul_pos s0 c]) nn
  funext k
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 z k (Finset.mem_univ k))

/-- The faces of the frustum: a face of `D` at the bottom, a face of `D` at the top, or the same face of `D` at both ends. -/
theorem frustum_faces [Finite A] (hη : 0 < η) (h0 : (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D))) (Z : Set (Fin 2 × A)) :
    IsFace (frustum η D) Z ↔ ∃ F, IsFace D F ∧ (Z = {v | v.1 = 0 ∧ v.2 ∈ F} ∨ Z = {v | v.1 = 1 ∧ v.2 ∈ F} ∨ Z = {v | v.2 ∈ F}) := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    have p0 : ∀ i, 0 ≤ b + ∑ k, a k.succ * D i k := fun i => (frustum_value b a i).1 ▸ h (0, i)
    have p1 : ∀ i, 0 ≤ b + a 0 + (1 + η) * ∑ k, a k.succ * D i k := fun i => (frustum_value b a i).2 ▸ h (1, i)
    have η1 : 0 < 1 + η := by linarith
    have F1 : IsFace D {i | b + a 0 + (1 + η) * ∑ k, a k.succ * D i k = 0} := by
      refine ⟨b + a 0, fun k => (1 + η) * a k.succ, fun i => ?_, ?_⟩
      · have := p1 i; rw [Finset.mul_sum] at this; simpa only [mul_assoc] using this
      · ext i; simp only [Set.mem_ofPred_eq, Finset.mul_sum, mul_assoc]
    by_cases e0 : ∃ i, b + ∑ k, a k.succ * D i k = 0
    · by_cases e1 : ∃ i, b + a 0 + (1 + η) * ∑ k, a k.succ * D i k = 0
      · obtain ⟨i, hi⟩ := e0; obtain ⟨j, hj⟩ := e1
        refine ⟨_, ⟨b, fun k => a k.succ, p0, rfl⟩, .inr (.inr ?_)⟩
        have a0 : a 0 = η * b := by
          have q1 := p0 j; have q2 := p1 i
          have : ∑ k, a k.succ * D i k = -b := by linarith
          rw [this] at q2
          have q3 := mul_nonneg η1.le q1
          nlinarith
        ext ⟨t, i⟩
        fin_cases t
        · show b + ∑ k, a k * frustum η D (0, i) k = 0 ↔ b + ∑ k, a k.succ * D i k = 0
          rw [(frustum_value b a i).1]
        · show b + ∑ k, a k * frustum η D (1, i) k = 0 ↔ b + ∑ k, a k.succ * D i k = 0
          rw [(frustum_value b a i).2, a0, show b + η * b + (1 + η) * ∑ k, a k.succ * D i k = (1 + η) * (b + ∑ k, a k.succ * D i k) by ring, mul_eq_zero]
          simp [η1.ne']
      · push Not at e1
        refine ⟨_, ⟨b, fun k => a k.succ, p0, rfl⟩, .inl ?_⟩
        ext ⟨t, i⟩
        fin_cases t
        · show b + ∑ k, a k * frustum η D (0, i) k = 0 ↔ (0 : Fin 2) = 0 ∧ b + ∑ k, a k.succ * D i k = 0
          rw [(frustum_value b a i).1]; simp
        · show b + ∑ k, a k * frustum η D (1, i) k = 0 ↔ (1 : Fin 2) = 0 ∧ _
          rw [(frustum_value b a i).2]; simp [e1 i]
    · push Not at e0
      refine ⟨_, F1, .inr (.inl ?_)⟩
      ext ⟨t, i⟩
      fin_cases t
      · show b + ∑ k, a k * frustum η D (0, i) k = 0 ↔ (0 : Fin 2) = 1 ∧ _
        rw [(frustum_value b a i).1]; simp [e0 i]
      · show b + ∑ k, a k * frustum η D (1, i) k = 0 ↔ (1 : Fin 2) = 1 ∧ b + a 0 + (1 + η) * ∑ k, a k.succ * D i k = 0
        rw [(frustum_value b a i).2]; simp
  · rintro ⟨F, ⟨b, a, h, rfl⟩, hZ⟩
    have η1 : 0 < 1 + η := by linarith
    have b0 := (inner_zero h0 h).1
    have V : ∀ s : ℝ, ∀ i, b + ∑ k, (vecCons s a : Fin (n + 1) → ℝ) k * frustum η D (0, i) k = b + ∑ k, a k * D i k ∧ b + ∑ k, (vecCons s a : Fin (n + 1) → ℝ) k * frustum η D (1, i) k = b + s + (1 + η) * ∑ k, a k * D i k := fun s i => by
      simpa using frustum_value (η := η) (D := D) b (vecCons s a) i
    have V' : ∀ s c : ℝ, ∀ i, b + c + ∑ k, (vecCons s a : Fin (n + 1) → ℝ) k * frustum η D (0, i) k = b + c + ∑ k, a k * D i k ∧ b + c + ∑ k, (vecCons s a : Fin (n + 1) → ℝ) k * frustum η D (1, i) k = b + c + s + (1 + η) * ∑ k, a k * D i k := fun s c i => by
      simpa using frustum_value (η := η) (D := D) (b + c) (vecCons s a) i
    have T : ∀ i, 0 ≤ (1 + η) * (b + ∑ k, a k * D i k) := fun i => mul_nonneg η1.le (h i)
    rcases hZ with rfl | rfl | rfl
    · refine ⟨b, vecCons (η * b + 1) a, ?_, ?_⟩
      · rintro ⟨t, i⟩; fin_cases t
        · exact (V _ i).1 ▸ h i
        · refine (V _ i).2 ▸ ?_; linarith [T i]
      · ext ⟨t, i⟩; fin_cases t
        · exact ((and_iff_right rfl).trans (Eq.congr_left (V _ i).1.symm))
        · refine ⟨fun q => absurd q.1 (by simp), fun q => ?_⟩
          have q := (V _ i).2.symm.trans q
          linarith [T i]
    · refine ⟨b + 1, vecCons (η * b - 1) a, ?_, ?_⟩
      · rintro ⟨t, i⟩; fin_cases t
        · refine (V' _ 1 i).1 ▸ ?_; linarith [h i]
        · refine (V' _ 1 i).2 ▸ ?_; linarith [T i]
      · ext ⟨t, i⟩; fin_cases t
        · refine ⟨fun q => absurd q.1 (by simp), fun q => ?_⟩
          have q := (V' _ 1 i).1.symm.trans q
          linarith [h i]
        · have e : b + 1 + ∑ k, (vecCons (η * b - 1) a : Fin (n + 1) → ℝ) k * frustum η D (1, i) k = (1 + η) * (b + ∑ k, a k * D i k) := (V' _ 1 i).2.trans (by ring)
          refine (and_iff_right rfl).trans ⟨fun q => e.trans (by rw [show b + ∑ k, a k * D i k = 0 from q, mul_zero]), fun q => (mul_eq_zero.1 (e.symm.trans q)).resolve_left η1.ne'⟩
    · refine ⟨b, vecCons (η * b) a, ?_, ?_⟩
      · rintro ⟨t, i⟩; fin_cases t
        · exact (V _ i).1 ▸ h i
        · refine (V _ i).2 ▸ ?_; linarith [T i]
      · ext ⟨t, i⟩; fin_cases t
        · exact Eq.congr_left (V _ i).1.symm
        · have e : b + ∑ k, (vecCons (η * b) a : Fin (n + 1) → ℝ) k * frustum η D (1, i) k = (1 + η) * (b + ∑ k, a k * D i k) := (V _ i).2.trans (by ring)
          exact ⟨fun q => e.trans (by rw [show b + ∑ k, a k * D i k = 0 from q, mul_zero]), fun q => (mul_eq_zero.1 (e.symm.trans q)).resolve_left η1.ne'⟩

/-- **Frusta.** Let `D` be an `n`-polytope with `0` in its interior and `η > 0`. The hull of `D × {0} ∪ (1 + η) D × {1}` is an `(n + 1)`-polytope with the listed points as vertices; the two ends are facets; its faces depend only on the faces of `D`; and each form
`x ↦ b + ⟨a, x⟩` of a facet other than the two ends is larger at `p₁ = (0, 1)` than at `p₀ = (0, 0)`. -/
theorem frustum_slab [Finite A] (hη : 0 < η) (hD : IsPolytope D) (h0 : (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D))) :
    IsPolytope (frustum η D) ∧ (∀ j, IsFacet (frustum η D) {v | v.1 = j}) ∧
      (∀ D' : A → Fin n → ℝ, (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range D')) → (∀ F, IsFace D F ↔ IsFace D' F) → ∀ Z, IsFace (frustum η D) Z ↔ IsFace (frustum η D') Z) ∧
      ∀ (b : ℝ) (a : Fin (n + 1) → ℝ), (∀ v, 0 ≤ b + ∑ k, a k * frustum η D v k) → IsFacet (frustum η D) {v | b + ∑ k, a k * frustum η D v k = 0} → (∀ j, {v | b + ∑ k, a k * frustum η D v k = 0} ≠ {v | v.1 = j}) →
        b + ∑ k, a k * (vecCons 0 0 : Fin (n + 1) → ℝ) k < b + ∑ k, a k * (vecCons 1 0 : Fin (n + 1) → ℝ) k := by
  have FF := frustum_faces hη h0
  have neA : Nonempty A := by
    by_contra c; rw [not_nonempty_iff] at c
    rw [Set.range_eq_empty, convexHull_empty, interior_empty] at h0; exact h0
  obtain ⟨o⟩ := neA
  have uD : IsFace D Set.univ := ⟨0, 0, fun _ => by simp, by ext; simp⟩
  have endF : ∀ j : Fin 2, IsFace (frustum η D) {v | v.1 = j} := fun j => (FF _).2 ⟨Set.univ, uD, by fin_cases j <;> simp⟩
  have η1 : (1 + η) ≠ 0 := by linarith
  refine ⟨⟨?_, PT4.Face.ci_of_faces fun ⟨j, i⟩ => (FF _).2 ⟨{i}, PT4.Face.point_face hD.2 i, ?_⟩⟩, fun j => ⟨endF j, fun q => ?_, ?_⟩, fun D' h0' e Z => ?_, ?_⟩
  · -- the span
    haveI := Fintype.ofFinite A
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (Set.range_nonempty_iff_nonempty.2 ⟨(0, o)⟩)]
    by_contra q
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    let a : Fin (n + 1) → ℝ := fun k => f (Pi.single k 1)
    have fa : ∀ x : Fin (n + 1) → ℝ, f x = ∑ k, a k * x k := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (Pi.single k (x k) : Fin (n + 1) → ℝ) = x k • Pi.single k 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    let c := f (frustum η D (0, o))
    have fc : ∀ v, -c + ∑ k, a k * frustum η D v k = 0 := fun v => by
      have := hf (vsub_mem_vectorSpan ℝ (Set.mem_range_self v) (Set.mem_range_self (0, o)))
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      rw [← fa, this]; exact neg_add_cancel c
    have b0 : ∀ i, -c + ∑ k, a k.succ * D i k = 0 := fun i => (frustum_value (-c) a i).1.symm.trans (fc (0, i))
    have n0 : ∀ i, 0 ≤ c + ∑ k, (-a k.succ) * D i k := fun i => by
      have := b0 i
      simp only [neg_mul, Finset.sum_neg_distrib]; linarith
    have r1 := inner_zero h0 fun i => (b0 i).ge
    have c0 : c = 0 := le_antisymm (by linarith [r1.1]) (inner_zero h0 n0).1
    have az : ∀ k : Fin n, a k.succ = 0 := fun k => congrFun (r1.2 (by rw [c0, neg_zero])) k
    have a0 : a 0 = 0 := by
      have := (frustum_value (η := η) (D := D) (-c) a o).2.symm.trans (fc (1, o))
      rw [c0] at this
      simpa only [az, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, neg_zero, zero_add] using this
    refine f0 (LinearMap.ext fun x => ?_)
    rw [fa, Fin.sum_univ_succ]; simp [a0, az]
  · fin_cases j
    · left; ext ⟨t, i'⟩; simp [Prod.ext_iff]
    · right; left; ext ⟨t, i'⟩; simp [Prod.ext_iff]
  · have : ((j + 1, o) : Fin 2 × A) ∈ {v : Fin 2 × A | v.1 = j} := q ▸ Set.mem_univ _
    exact two_ne j this
  · intro Z' hZ' sub
    obtain ⟨F, hF, e⟩ := (FF _).1 hZ'
    have mem : ∀ i, (j, i) ∈ Z' := fun i => sub rfl
    have FU : F = Set.univ := Set.eq_univ_of_forall fun i => by
      have := mem i
      rcases e with rfl | rfl | rfl
      exacts [this.2, this.2, this]
    subst FU
    rcases e with rfl | rfl | rfl
    · left; have := (mem o).1; ext v; simp at this ⊢; rw [this]
    · left; have := (mem o).1; ext v; simp at this ⊢; rw [this]
    · right; ext; simp
  · rw [FF, frustum_faces hη h0']; simp only [e]
  · intro b a h hf hn
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one, add_zero]
    have p0 : ∀ i, 0 ≤ b + ∑ k, a k.succ * D i k := fun i => (frustum_value b a i).1 ▸ h (0, i)
    have p1 : ∀ i, 0 ≤ b + a 0 + (1 + η) * ∑ k, a k.succ * D i k := fun i => (frustum_value b a i).2 ▸ h (1, i)
    -- the facet touches both ends
    have touch : ∀ j : Fin 2, ∃ i, b + ∑ k, a k * frustum η D (j, i) k = 0 := fun j => by
      by_contra q; push Not at q
      have sub : {v | b + ∑ k, a k * frustum η D v k = 0} ⊆ {v | v.1 = j + 1} := fun ⟨t, i⟩ hv => by
        rcases two_cases t j with rfl | r
        exacts [absurd hv (q i), r]
      rcases hf.2.2 _ (endF (j + 1)) sub with r | r
      · exact hn _ r.symm
      · have : ((j, o) : Fin 2 × A) ∈ {v : Fin 2 × A | v.1 = j + 1} := r ▸ Set.mem_univ _
        exact two_ne j (show j = j + 1 from this).symm
    obtain ⟨i, hi⟩ := touch 0; obtain ⟨j, hj⟩ := touch 1
    rw [(frustum_value b a i).1] at hi; rw [(frustum_value b a j).2] at hj
    obtain ⟨b0, bz⟩ := inner_zero h0 p0
    have q2 := p1 i; have q1 := p0 j
    have e : ∑ k, a k.succ * D i k = -b := by linarith
    rw [e] at q2
    rcases b0.eq_or_lt with b0 | b0
    · -- then the form is `0`
      have z := bz b0.symm
      have z' : ∀ k : Fin n, a k.succ = 0 := fun k => congrFun z k
      have a0 : a 0 = 0 := by rw [← b0] at hj; simpa only [z', zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add] using hj
      exact absurd (Set.eq_univ_of_forall fun v => by simp [Fin.sum_univ_succ, z', a0, ← b0]) hf.2.1
    · nlinarith [mul_pos hη b0]
end frusta

end MarkedFacets.Remarks
