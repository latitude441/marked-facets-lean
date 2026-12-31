/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SlabTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
rules_for_slabs. (a) The linear map x ↦ A x, p₀ ↦ p₀ + b, p₁ ↦ s⁻¹ (p₁ + b') is a bijection of E, it keeps the signs of α and β, and it takes p₀ + v to p₀ + A v + b and p₁ + v to s⁻¹ (p₁ + s A v + b'). (b) Exchange p₀ and p₁. (c) Let k be the sum of the vertices of K. A linear map takes the facet α = 0 of the first slab to the facet β = 0 of the second one, with the second slab on the other side of the common hyperplane; its free parameter N moves the end D' to the direction of k by the factor N. A facet form of one slab other than K is positive at the vector of k, because k is in the relative interior of K; so for a large explicit N it is positive at all vertices of the other slab outside K. Then the union of the two cones is given by all facet forms of both except those of K: a vector at which these are non-negative is in the first cone if the form of K is ≥ 0 there, and in the second one if it is ≤ 0. So the union is a cone with the rays and the facets of both, and only K is lost. One more linear map brings the two ends to p₀ + D and p₁ + D'.

Definitions. `IsUnion`: X₂ IS THE UNION of X and X', one after the other, joined along the facet with the names j of X and i' of X' (up to the linear bijections T, T' of E): the names of X₂ are those of X (by a) and those of X' (by a'), and only the names of the common facet are identified; the rays of X₂ are the rays of T X and of T' X'; the cone X₂ is the union of the cones T X and T' X'; their intersection is the cone over the common facet; the facets of X₂ are the facets of X and of X' except the common one.

=== STATEMENTS
* rules_for_slabs : **Step "rules for slabs" (st:slab).** Note: F is any class of real functions on S that contains the real algebraic constants and is closed under sums, products, inverses of functions without zero and roots of positive functions (`PT4.Jc.FunCls`); the explicit functions of the paper are such a class (`PT4.Jl.expl_cls`), and so are the continuous functions. S is any non-empty set. `Body`, `IsSlab`, `Rel` are the words body, slab, ~ of the paper. In (c) the slabs are given, and the statement says that ONE slab X₂ from D to D' is their union, up to one linear bijection of E for each of the two (T, T'), which do not change the names; `IsUnion` states: the names, the rays, the union and the intersection of the cones, and the list of the facets. In the paper Q sits at p₀, p₁ and Q' at p₁, p₂; the linear bijections are this change of place.
-/

/-! # Marked facet steps: slab rules

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PaperM

open PT4.Dm (EV Pol)

open PT4.Jc (FunCls)

open PT4.Jl

/-- X₂ IS THE UNION of X and X', one after the other, joined along the facet with the names j of X and i' of X' (up to the linear bijections T, T' of E):
the names of X₂ are those of X (by a) and those of X' (by a'), and only the names of the common facet are identified; the rays of X₂ are the rays of T X and of T' X'; the cone X₂ is the
union of the cones T X and T' X'; their intersection is the cone over the common facet; the facets of X₂ are the facets of X and of X' except the common one -/
structure IsUnion {W W' W2 K : Type} [Fintype W] [Fintype W'] [Fintype W2] [Fintype K] (X : W → EV 5) (X' : W' → EV 5) (X2 : W2 → EV 5) (j : K → W) (i' : K → W') (a : W → W2) (a' : W' → W2) (T T' : EV 5 ≃ₗ[ℝ] EV 5) : Prop where
  inj : Function.Injective a
  inj' : Function.Injective a'
  sur : ∀ u, u ∈ Set.range a ∨ u ∈ Set.range a'
  idn : ∀ w w', a w = a' w' ↔ ∃ k, w = j k ∧ w' = i' k
  ray : ∀ w, ∃ c : ℝ, 0 < c ∧ X2 (a w) = c • T (X w)
  ray' : ∀ w, ∃ c : ℝ, 0 < c ∧ X2 (a' w) = c • T' (X' w)
  uni : cn X2 = T '' cn X ∪ T' '' cn X'
  int : T '' cn X ∩ T' '' cn X' = T '' cn fun k => X (j k)
  fct : ∀ Z, IsFct X2 Z ↔ (∃ A, IsFct X A ∧ A ≠ Set.range j ∧ Z = a '' A) ∨ ∃ A, IsFct X' A ∧ A ≠ Set.range i' ∧ Z = a' '' A

variable {S : Type} {F : Set (S → ℝ)} {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}

theorem cn_sub {m : ℕ} {A B : Type} [Fintype A] [Fintype B] {x : A → EV m} {x' : B → EV m} (h : ∀ w, x w ∈ cn x') : cn x ⊆ cn x' := by
  have := cn_le (LinearEquiv.refl ℝ (EV m)) (x := x) (x' := x') h
  intro u hu; exact this ⟨u, hu, rfl⟩

theorem slab_union (hF : FunCls F) [Nonempty S] (B : Body F D) (BC : Body F C) (B' : Body F D') {W W' : Type} [Fintype W] [Fintype W'] {X : S → W → EV 5} {X' : S → W' → EV 5} {i : V → W} {j : K → W} {i' : K → W'} {j' : V' → W'}
    (Q : IsSlab F D C X i j) (Q' : IsSlab F C D' X' i' j') :
    ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
      IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) := by
  classical
  have y0 : S := Classical.arbitrary S
  have : Nonempty V := poly_ne (B.poly y0)
  obtain ⟨Φ, _, l, Z, f0, f1, R⟩ := Q.slabD hF B BC
  obtain ⟨Φ', _, l', Z', g0, g1, R'⟩ := Q'.slabD hF BC B'
  obtain ⟨x2, l2, T, T', R2, t1, t2, t3, t4, t5⟩ := trans_union hF (by norm_num) (h1_cv hF) R R'
  let a' : W' → W ⊕ {w // ¬ Z' g0 w} := fun w => if h : Z' g0 w then .inl (j ((R'.z0 w).1 h).choose) else .inr ⟨w, h⟩
  have a1 : ∀ k, a' (i' k) = .inl (j k) := fun k => by
    have h : Z' g0 (i' k) := (R'.z0 _).2 ⟨k, rfl⟩
    simp only [a', dite_eq_left h]
    rw [← Q'.inj ((R'.z0 _).1 h).choose_spec]
  have a2 : ∀ w (h : ¬ Z' g0 w), a' w = .inr ⟨w, h⟩ := fun w h => dite_eq_right h
  have xa : ∀ y w, x2 y (a' w) = T' y (nr (X' y w)) := fun y w => by
    by_cases h : Z' g0 w
    · obtain ⟨k, rfl⟩ := (R'.z0 w).1 h
      rw [a1, t1, t3]
    · rw [a2 w h, t2]
  let X2 : S → W ⊕ {w // ¬ Z' g0 w} → EV 5 := fun y w => JJ.symm (x2 y w)
  let U : S → EV 5 ≃ₗ[ℝ] EV 5 := fun y => (JJ.trans (T y)).trans JJ.symm
  let U' : S → EV 5 ≃ₗ[ℝ] EV 5 := fun y => (JJ.trans (T' y)).trans JJ.symm
  have ip : ∀ y w, 0 < (ht (X y w))⁻¹ := fun y w => inv_pos.2 (Q.ht_pos y w)
  have ip' : ∀ y w, 0 < (ht (X' y w))⁻¹ := fun y w => inv_pos.2 (Q'.ht_pos y w)
  -- the cones
  have c1 : ∀ y, cn (fun w => nr (X y w)) = JJ '' cn (X y) := fun y => cn_equiv JJ (ip y) fun w => rfl
  have c2 : ∀ y, cn (fun w => nr (X' y w)) = JJ '' cn (X' y) := fun y => cn_equiv JJ (ip' y) fun w => rfl
  have c3 : ∀ y, cn (X2 y) = JJ.symm '' cn (x2 y) := fun y => cn_equiv JJ.symm (c := fun _ => 1) (fun _ => one_pos) fun w => (one_smul _ _).symm
  have c4 : ∀ y, cn (fun k => nr (X y (j k))) = JJ '' cn (fun k => X y (j k)) := fun y => cn_equiv JJ (fun k => ip y (j k)) fun w => rfl
  have im : ∀ y A, U y '' A = JJ.symm '' (T y '' (JJ '' A)) := fun y A => by rw [Set.image_image, Set.image_image]; rfl
  have im' : ∀ y A, U' y '' A = JJ.symm '' (T' y '' (JJ '' A)) := fun y A => by rw [Set.image_image, Set.image_image]; rfl
  have k1 : ∀ y, cn (x2 y) = T y '' cn (fun w => nr (X y w)) ∪ T' y '' cn fun w => nr (X' y w) := fun y => by
    obtain ⟨ρ, ρ0, s1, s2⟩ := t4 y
    refine Set.Subset.antisymm (fun u hu => ?_) (Set.union_subset (cn_le _ fun w => ?_) (cn_le _ fun w => ?_))
    · have hu' := (cn_mem (R2.fam.pol y) u).1 hu
      obtain ⟨v, rfl⟩ := (T y).surjective u
      obtain ⟨v', hv'⟩ := (T' y).surjective (T y v)
      have h5 := t5 y v v' hv'.symm
      rcases le_total 0 (l y f1 ⬝ᵥ v) with h | h
      · refine .inl ⟨v, (cn_mem (R.fam.pol y) v).2 fun f => ?_, rfl⟩
        by_cases q : f = f1
        · rw [q]; exact h
        · have := hu' (.inl ⟨f, q⟩); rw [s1] at this; exact (mul_nonneg_iff_of_pos_left ρ0).1 this
      · refine .inr ⟨v', (cn_mem (R'.fam.pol y) v').2 fun f => ?_, hv'⟩
        by_cases q : f = g0
        · rw [q, h5]; linarith
        · have := hu' (.inr ⟨f, q⟩); rw [← hv', s2] at this; exact (mul_nonneg_iff_of_pos_left ρ0).1 this
    · rw [← t1]; exact cn_gen _ _
    · rw [← xa]; exact cn_gen _ _
  have k2 : ∀ y, T y '' cn (fun w => nr (X y w)) ∩ T' y '' cn (fun w => nr (X' y w)) = T y '' cn fun k => nr (X y (j k)) := fun y => by
    refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.image_mono (cn_sub fun k => cn_gen (fun w => nr (X y w)) (j k))) ?_)
    · rintro u ⟨⟨v, hv, rfl⟩, v', hv', e⟩
      have h5 := t5 y v v' e.symm
      have p1 := (cn_mem (R.fam.pol y) v).1 hv f1
      have p2 := (cn_mem (R'.fam.pol y) v').1 hv' g0
      have z : l y f1 ⬝ᵥ v = 0 := by linarith
      refine ⟨v, ?_, rfl⟩
      obtain ⟨c, c0, rfl⟩ := hv
      rw [dotProduct_sum] at z
      have nn : ∀ w ∈ Finset.univ, 0 ≤ l y f1 ⬝ᵥ c w • nr (X y w) := fun w _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 w) ((R.fam.pol y).nn _ _)
      have z' := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z
      refine Finset.sum_induction _ (· ∈ cn fun k => nr (X y (j k))) (fun _ _ => cn_add) (cn_zero _) fun w _ => ?_
      by_cases q : c w = 0
      · rw [q, zero_smul]; exact cn_zero _
      · have := z' w (Finset.mem_univ w)
        rw [dotProduct_smul, smul_eq_mul] at this
        obtain ⟨k, rfl⟩ := (R.z1 w).1 ((R.fam.tab y f1 w).1 ((mul_eq_zero.1 this).resolve_left q))
        exact cn_smul (c0 _) (cn_gen (fun k => nr (X y (j k))) k)
    · have a1 : cn (fun k => T y (nr (X y (j k)))) = T y '' cn fun k => nr (X y (j k)) := cn_equiv (T y) (c := fun _ => 1) (fun _ => one_pos) fun k => (one_smul _ _).symm
      have a2 : cn (fun k => T y (nr (X y (j k)))) = T' y '' cn fun k => nr (X' y (i' k)) := cn_equiv (T' y) (c := fun _ => 1) (fun _ => one_pos) fun k => by rw [one_smul]; exact t3 y k
      rw [← a1, a2]; exact Set.image_mono (cn_sub fun k => cn_gen (fun w => nr (X' y w)) (i' k))
  have inj' : Function.Injective a' := fun w w' h => by
    by_cases q : Z' g0 w <;> by_cases q' : Z' g0 w'
    · obtain ⟨k, rfl⟩ := (R'.z0 w).1 q
      obtain ⟨k', rfl⟩ := (R'.z0 w').1 q'
      rw [a1, a1] at h; rw [Q.inj' (Sum.inl.inj h)]
    · obtain ⟨k, rfl⟩ := (R'.z0 w).1 q
      rw [a1, a2 _ q'] at h; cases h
    · obtain ⟨k', rfl⟩ := (R'.z0 w').1 q'
      rw [a1, a2 _ q] at h; cases h
    · rw [a2 _ q, a2 _ q'] at h; exact congrArg Subtype.val (Sum.inr.inj h)
  refine ⟨W ⊕ {w // ¬ Z' g0 w}, inferInstance, X2, Sum.inl, a', U, U', ?_, fun y => ⟨Sum.inl_injective, inj', ?_, fun w w' => ?_, fun w => ⟨_, ip y w, ?_⟩, fun w => ⟨_, ip' y w, ?_⟩, ?_, ?_, fun A => ?_⟩⟩
  · have := slab_back hF R2
    have e : (fun v => (.inr ⟨j' v, R'.dj v⟩ : W ⊕ {w // ¬ Z' g0 w})) = fun v => a' (j' v) := funext fun v => (a2 _ (R'.dj v)).symm
    rwa [e] at this
  · rintro (w | ⟨w, hw⟩)
    · exact .inl ⟨w, rfl⟩
    · exact .inr ⟨w, a2 w hw⟩
  · constructor
    · intro h
      by_cases q : Z' g0 w'
      · obtain ⟨k, rfl⟩ := (R'.z0 w').1 q
        rw [a1] at h; exact ⟨k, Sum.inl.inj h, rfl⟩
      · rw [a2 _ q] at h; cases h
    · rintro ⟨k, rfl, rfl⟩; exact (a1 k).symm
  · show JJ.symm (x2 y (.inl w)) = _ • JJ.symm (T y (JJ (X y w)))
    rw [t1, nr, map_smul, map_smul]
  · show JJ.symm (x2 y (a' w)) = _ • JJ.symm (T' y (JJ (X' y w)))
    rw [xa, nr, map_smul, map_smul]
  · rw [c3, k1, c1, c2, im, im', Set.image_union]
  · rw [im, im', im, ← c1, ← c2, ← c4, ← k2, Set.image_inter JJ.symm.injective]
  · have e1 : IsFct (X2 y) A ↔ IsFct (x2 y) A := fct_equiv JJ.symm (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm) A
    have e2 : ∀ B, IsFct (X y) B ↔ IsFct (fun w => nr (X y w)) B := fun B => (fct_equiv JJ (ip y) (fun w => rfl) B).symm
    have e3 : ∀ B, IsFct (X' y) B ↔ IsFct (fun w => nr (X' y w)) B := fun B => (fct_equiv JJ (ip' y) (fun w => rfl) B).symm
    have r1 : Set.range j = {w | l y f1 ⬝ᵥ nr (X y w) = 0} := by ext w; exact rsy.trans ((R.z1 w).symm.trans (R.fam.tab y f1 w).symm)
    have r2 : Set.range i' = {w | l' y g0 ⬝ᵥ nr (X' y w) = 0} := by ext w; exact rsy.trans ((R'.z0 w).symm.trans (R'.fam.tab y g0 w).symm)
    have s1 : ∀ f : {f // f ≠ f1}, {w | l2 y (.inl f) ⬝ᵥ x2 y w = 0} = Sum.inl '' {w | l y f.1 ⬝ᵥ nr (X y w) = 0} := fun f => by
      ext w
      refine (R2.fam.tab y _ _).trans ?_
      rcases w with w | w
      · show Z f.1 w ↔ _
        rw [← R.fam.tab y]; simp
      · show False ↔ _; simp
    have s2 : ∀ f : {f // f ≠ g0}, {w | l2 y (.inr f) ⬝ᵥ x2 y w = 0} = a' '' {w | l' y f.1 ⬝ᵥ nr (X' y w) = 0} := fun f => by
      ext w
      refine (R2.fam.tab y _ _).trans ?_
      rcases w with w | w
      · show (∃ v, w = j v ∧ Z' f.1 (i' v)) ↔ _
        constructor
        · rintro ⟨v, rfl, h⟩; exact ⟨i' v, (R'.fam.tab y _ _).2 h, a1 v⟩
        · rintro ⟨w', h, e⟩
          by_cases q : Z' g0 w'
          · obtain ⟨k, rfl⟩ := (R'.z0 w').1 q
            rw [a1] at e; exact ⟨k, (Sum.inl.inj e).symm, (R'.fam.tab y _ _).1 h⟩
          · rw [a2 _ q] at e; cases e
      · show Z' f.1 w.1 ↔ _
        constructor
        · intro h; exact ⟨w.1, (R'.fam.tab y _ _).2 h, a2 _ w.2⟩
        · rintro ⟨w', h, e⟩
          by_cases q : Z' g0 w'
          · obtain ⟨k, rfl⟩ := (R'.z0 w').1 q
            rw [a1] at e; cases e
          · rw [a2 _ q] at e
            have := congrArg Subtype.val (Sum.inr.inj e)
            rw [← this]; exact (R'.fam.tab y _ _).1 h
    have n1 : ∀ f, {w | l y f ⬝ᵥ nr (X y w) = 0} ≠ Set.range j ↔ f ≠ f1 := fun f => by
      rw [r1]
      refine not_congr ⟨fun h => sub_eq (R.fam.pol y) fun w hw => ?_, fun h => by rw [h]⟩
      have : w ∈ {w | l y f1 ⬝ᵥ nr (X y w) = 0} := hw
      rw [← h] at this; exact this
    have n2 : ∀ f, {w | l' y f ⬝ᵥ nr (X' y w) = 0} ≠ Set.range i' ↔ f ≠ g0 := fun f => by
      rw [r2]
      refine not_congr ⟨fun h => sub_eq (R'.fam.pol y) fun w hw => ?_, fun h => by rw [h]⟩
      have : w ∈ {w | l' y g0 ⬝ᵥ nr (X' y w) = 0} := hw
      rw [← h] at this; exact this
    rw [e1, fct_tab (R2.fam.pol y)]
    simp only [e2, e3, fct_tab (R.fam.pol y), fct_tab (R'.fam.pol y)]
    constructor
    · rintro ⟨f | f, rfl⟩
      · exact .inl ⟨_, ⟨f.1, rfl⟩, (n1 _).2 f.2, s1 f⟩
      · exact .inr ⟨_, ⟨f.1, rfl⟩, (n2 _).2 f.2, s2 f⟩
    · rintro (⟨_, ⟨f, rfl⟩, h, rfl⟩ | ⟨_, ⟨f, rfl⟩, h, rfl⟩)
      · exact ⟨.inl ⟨f, (n1 _).1 h⟩, (s1 ⟨f, (n1 _).1 h⟩).symm⟩
      · exact ⟨.inr ⟨f, (n2 _).1 h⟩, (s2 ⟨f, (n2 _).1 h⟩).symm⟩

/-- **Step "rules for slabs" (st:slab).**
SOURCE: In words, for bodies D, K, D' over S:
(a) If D ~ D', then A D + b ~ s A D' + b' for all explicit A : S → GL₃(ℝ), s > 0 and b, b'.
(b) If D ~ D', then D' ~ D.
(c) If D ~ K and K ~ D', then D ~ D'. The union of the two slabs, one after the other, is a slab from D to D'. Its facets are the facets of the two
slabs except the common facet K.
HAND PROOF. (a) The linear map x ↦ A x, p₀ ↦ p₀ + b, p₁ ↦ s⁻¹ (p₁ + b') is a bijection of E, it keeps the signs of α and β, and it takes p₀ + v to p₀ + A v + b and p₁ + v to
s⁻¹ (p₁ + s A v + b'). (b) Exchange p₀ and p₁. (c) Let k be the sum of the vertices of K. A linear map takes the facet α = 0 of the first slab to the facet β = 0 of the
second one, with the second slab on the other side of the common hyperplane; its free parameter N moves the end D' to the direction of k by the
factor N. A facet form of one slab other than K is positive at the vector of k, because k is in the relative interior of K; so for a large explicit N it is
positive at all vertices of the other slab outside K. Then the union of the two cones is given by all facet forms of both except those of K: a vector at
which these are non-negative is in the first cone if the form of K is ≥ 0 there, and in the second one if it is ≤ 0. So the union is a cone with the
rays and the facets of both, and only K is lost. One more linear map brings the two ends to p₀ + D and p₁ + D'.
FIDELITY. F is any class of real functions on S that contains the real algebraic constants and is closed under sums, products, inverses of functions
without zero and roots of positive functions (`PT4.Jc.FunCls`); the explicit functions of the paper are such a class (`PT4.Jl.expl_cls`), and so are the continuous
functions. S is any non-empty set. `Body`, `IsSlab`, `Rel` are the words body, slab, ~ of the paper. In (c) the slabs are given, and the statement says
that ONE slab X₂ from D to D' is their union, up to one linear bijection of E for each of the two (T, T'), which do not change the names; `IsUnion` states: the names, the rays, the union and the
intersection of the cones, and the list of the facets. In the paper Q sits at p₀, p₁ and Q' at p₁, p₂; the linear bijections are this change of place. -/
theorem rules_for_slabs (hF : FunCls F) [Nonempty S] (B : Body F D) (BC : Body F C) (B' : Body F D') :
    (Rel F D D' → ∀ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (s : S → ℝ) (b b' : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) → (∀ y, (A y).det ≠ 0) → s ∈ F → (∀ y, 0 < s y) → CV F b → CV F b' →
      Rel F (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel F D D' → Rel F D' D) ∧
    (Rel F D C → Rel F C D' → Rel F D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab F D C X i j → IsSlab F C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) := by
  refine ⟨?_, ?_, ?_, fun W W' _ _ X X' i j i' j' Q Q' => slab_union hF B BC B' Q Q'⟩
  · rintro ⟨W, _, X, i, i', Q⟩ A s b b' Ar A0 sr s0 br br'
    exact ⟨W, inferInstance, _, i, i', Q.map hF Ar A0 sr s0 br br'⟩
  · rintro ⟨W, _, X, i, i', Q⟩; exact ⟨W, inferInstance, _, i', i, Q.swap⟩
  · rintro ⟨W, _, X, i, j, Q⟩ ⟨W', _, X', i', j', Q'⟩
    obtain ⟨W2, _, X2, a, a', T, T', R, -⟩ := slab_union hF B BC B' Q Q'
    exact ⟨W2, inferInstance, X2, _, _, R⟩

end PaperM
