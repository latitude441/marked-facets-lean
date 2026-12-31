/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallSimplices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
By induction on the stacking, for d ≥ 4. A stacked polytope is covered by simplices (the first simplex and one simplex F ∪ {v} for each stacking), each spanned by vertices. Claim: each two vertices x, y of one of these
simplices lie together on two facets of the polytope. For a simplex this holds since d ≥ 4 leaves two other vertices. When v is stacked on the facet F = {g_1, …, g_d}, the facet F is
replaced by the d facets F - g_i + v. Two vertices of F ∪ {v} lie on two of the new facets, as d ≥ 4. If an old pair used F, then both its vertices are in F, and two of the new facets replace it.

=== FIDELITY
Printed: the definition of a stacked polytope. Lean: `IsStacked`, on vertex sets: a d-simplex is stacked; if Q is stacked and v lies beyond one facet of Q and beneath every other facet, then Q ∪ {v} is stacked. `IsBeyondOnly` says
"beyond" and "beneath" with all supporting forms. `Tame` collects what the proof uses; `tame_stacked` proves it. Clean: only the three standard axioms. No cited theorem.
Fidelity. The theorems of this file are steps of the proof of the corollary on stacked polytopes; the definition `IsStacked` was read together with the theorem of `StackedPolytopes.lean`.

=== STATEMENTS
`L_add` `L_smul` `L_sum` `L_nonneg_hull` `two_more` `tame_simplex` `tame_stack` `tame_stacked`
-/

open MarkedFacets.Challenge

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- `v` lies beyond the facet `F` of the polytope with the vertex set `Q`, and beneath each other facet: each form with the zero set `F` that is `≥ 0` on `Q` is negative at `v`, and each form with
another facet as zero set that is `≥ 0` on `Q` is positive at `v`. -/
structure IsBeyondOnly (Q : Set (Fin d → ℝ)) (F : Set Q) (v : Fin d → ℝ) : Prop where
  beyond : ∀ (b : ℝ) (a : Fin d → ℝ), (∀ x : Q, 0 ≤ b + ∑ k, a k * x.1 k) → F = {x : Q | b + ∑ k, a k * x.1 k = 0} → b + ∑ k, a k * v k < 0
  beneath : ∀ G : Set Q, IsFacet (fun x : Q => x.1) G → G ≠ F → ∀ (b : ℝ) (a : Fin d → ℝ), (∀ x : Q, 0 ≤ b + ∑ k, a k * x.1 k) → G = {x : Q | b + ∑ k, a k * x.1 k = 0} → 0 < b + ∑ k, a k * v k

/-- **Stacked polytopes**, given by their vertex sets: a `d`-simplex is stacked; and if `Q` is stacked and `v` lies beyond one facet of `Q` and beneath all others, then `Q ∪ {v}` is stacked. -/
inductive IsStacked : Set (Fin d → ℝ) → Prop
  | simplex (x : Fin (d + 1) → Fin d → ℝ) : AffineIndependent ℝ x → IsStacked (Set.range x)
  | stack (Q : Set (Fin d → ℝ)) (F : Set Q) (v : Fin d → ℝ) : IsStacked Q → IsFacet (fun x : Q => x.1) F → IsBeyondOnly Q F v → IsStacked (insert v Q)

/-- the value of a form at a point -/
def L (f : ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ := lf f.1 f.2 x

theorem L_add (f g : ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) : L (f + g) x = L f x + L g x := by
  simp only [L, lf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem L_smul (r : ℝ) (f : ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) : L (r • f) x = r * L f x := by
  simp only [L, lf, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem L_sum {ι : Type} (s : Finset ι) (f : ι → ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) : L (∑ i ∈ s, f i) x = ∑ i ∈ s, L (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L, lf]
  | insert i s hi h => rw [Finset.sum_insert hi, Finset.sum_insert hi, L_add, h]

theorem L_nonneg_hull {Q : Set (Fin d → ℝ)} {f : ℝ × (Fin d → ℝ)} (h : ∀ x ∈ Q, 0 ≤ L f x) {x : Fin d → ℝ} (hx : x ∈ convexHull ℝ Q) : 0 ≤ L f x := by
  have : Convex ℝ {x : Fin d → ℝ | 0 ≤ L f x} := by
    intro x hx y hy s t hs ht st
    have := lf_comb (Finset.univ : Finset (Fin 2)) f.1 f.2 ![s, t] ![x, y] (by simpa [Fin.sum_univ_two] using st)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    show 0 ≤ lf f.1 f.2 (s • x + t • y)
    rw [this]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  exact convexHull_min (s := Q) (t := {x : Fin d → ℝ | 0 ≤ L f x}) (fun x hx => h x hx) this hx

/-- What the proof uses of a stacked polytope: the forms `𝓕` of its facets and a set `𝓣` of vertex sets of simplices that cover it, such that each two vertices of one simplex lie on two facets. -/
structure Tame (Q : Set (Fin d → ℝ)) (𝓕 : Set (ℝ × (Fin d → ℝ))) (𝓣 : Set (Set (Fin d → ℝ))) : Prop where
  nn : ∀ f ∈ 𝓕, ∀ x ∈ Q, 0 ≤ L f x
  pos : ∀ f ∈ 𝓕, ∃ x ∈ Q, 0 < L f x
  facet : ∀ f ∈ 𝓕, ∃ g : Fin d → Fin d → ℝ, Function.Injective g ∧ (∀ x, (x ∈ Q ∧ L f x = 0) ↔ ∃ i, g i = x) ∧ (∀ h, (∀ i, L h (g i) = 0) → ∃ r : ℝ, h = r • f) ∧
    ∀ i, ∃ f' ∈ 𝓕, (∀ j, j ≠ i → L f' (g j) = 0) ∧ 0 < L f' (g i)
  cover : ∀ x, (∀ f ∈ 𝓕, 0 ≤ L f x) → ∃ τ ∈ 𝓣, x ∈ convexHull ℝ τ
  sub : ∀ τ ∈ 𝓣, τ ⊆ Q
  pair : ∀ τ ∈ 𝓣, ∀ x ∈ τ, ∀ y ∈ τ, ∃ f1 ∈ 𝓕, ∃ f2 ∈ 𝓕, L f1 x = 0 ∧ L f1 y = 0 ∧ L f2 x = 0 ∧ L f2 y = 0 ∧ ∃ u ∈ Q, L f1 u = 0 ∧ 0 < L f2 u
  on : ∀ x ∈ Q, ∃ f ∈ 𝓕, L f x = 0

/-- two more indices -/
theorem two_more {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) : ∃ k l : Fin n, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  classical
  have h : 1 < ((Finset.univ : Finset (Fin n)) \ {i, j}).card := by
    have := Finset.le_card_sdiff ({i, j} : Finset (Fin n)) Finset.univ
    have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨k, hk, l, hl, kl⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  exact ⟨k, l, hk.1, hk.2, hl.1, hl.2, Ne.symm kl⟩

theorem tame_simplex (hd : 4 ≤ d) {x : Fin (d + 1) → Fin d → ℝ} (hx : AffineIndependent ℝ x) : ∃ 𝓕 𝓣, Tame (Set.range x) 𝓕 𝓣 := by
  classical
  have top : affineSpan ℝ (Set.range x) = ⊤ := hx.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  let B : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) := ⟨x, hx, top⟩
  -- a form that is zero at all vertices is zero
  have zero : ∀ h : ℝ × (Fin d → ℝ), (∀ i, L h (x i) = 0) → h = 0 := fun h hh => by
    have all : ∀ y, L h y = 0 := fun y => by
      have e : y = ∑ i, B.coord i y • x i := by
        have := B.linear_combination_coord_eq_self y
        exact this.symm
      rw [e]
      show lf h.1 h.2 _ = 0
      rw [lf_comb _ _ _ _ _ (B.sum_coord_apply_eq_one y)]
      exact Finset.sum_eq_zero fun i _ => by rw [show lf h.1 h.2 (x i) = 0 from hh i, mul_zero]
    have h1 : h.1 = 0 := by have := all 0; simpa [L, lf] using this
    refine Prod.ext h1 (funext fun k => ?_)
    have := all (Pi.single k 1)
    simpa [L, lf, h1, Pi.single_apply] using this
  -- the barycentric coordinates as forms
  have coord : ∀ i, ∃ f : ℝ × (Fin d → ℝ), ∀ y, L f y = B.coord i y := fun i => by
    refine ⟨(B.coord i 0, fun k => (B.coord i).linear (Pi.single k 1)), fun y => ?_⟩
    have e1 : B.coord i y = (B.coord i).linear y + B.coord i 0 := by
      have := (B.coord i).map_vadd 0 y; simpa using this
    rw [e1, LinearMap.pi_apply_eq_sum_univ (B.coord i).linear y]
    unfold L lf
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_eq_mul, mul_comm]; show y k * (B.coord i).linear _ = y k * (B.coord i).linear _; congr 2; funext l; simp [Pi.single_apply, eq_comm]
  choose β hβ using coord
  have bb : ∀ i j, L (β i) (x j) = if i = j then 1 else 0 := fun i j => by rw [hβ]; exact B.coord_apply i j
  have b1 : ∀ i, L (β i) (x i) = 1 := fun i => by rw [bb, ite_eq_left rfl]
  have b0 : ∀ i j, i ≠ j → L (β i) (x j) = 0 := fun i j h => by rw [bb, ite_eq_right h]
  refine ⟨Set.range β, {Set.range x}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [bb]; split_ifs <;> norm_num
  · rintro _ ⟨i, rfl⟩; exact ⟨x i, ⟨i, rfl⟩, by rw [b1]; norm_num⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j => x (i.succAbove j), hx.injective.comp Fin.succAbove_right_injective, fun y => ⟨?_, ?_⟩, fun h hh => ⟨L h (x i), ?_⟩, fun j => ⟨β (i.succAbove j), ⟨_, rfl⟩, fun k hk => ?_, ?_⟩⟩
    · rintro ⟨⟨j, rfl⟩, hj⟩
      have ij : j ≠ i := by rintro rfl; rw [b1] at hj; exact one_ne_zero hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ij
      exact ⟨k, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨_, rfl⟩, b0 _ _ (Fin.succAbove_ne i j).symm⟩
    · have := zero (h + (-L h (x i)) • β i) fun j => by
        rw [L_add, L_smul]
        by_cases ij : j = i
        · rw [ij, b1]; ring
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ij
          rw [hh k, b0 _ _ (Ne.symm ij)]; ring
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this; exact this
    · exact b0 _ _ fun q => hk (Fin.succAbove_right_injective q).symm
    · rw [b1]; norm_num
  · intro y hy
    refine ⟨_, rfl, ?_⟩
    have e : y = ∑ i, B.coord i y • x i := (B.linear_combination_coord_eq_self y).symm
    rw [e]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => by rw [← hβ]; exact hy _ ⟨i, rfl⟩) (B.sum_coord_apply_eq_one y) fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ rfl; exact subset_rfl
  · rintro _ rfl _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, l, ki, kj, li, lj, lk⟩ := two_more (by omega : 4 ≤ d + 1) i j
    exact ⟨β l, ⟨l, rfl⟩, β k, ⟨k, rfl⟩, b0 _ _ li, b0 _ _ lj, b0 _ _ ki, b0 _ _ kj, x k, ⟨k, rfl⟩, b0 _ _ lk, by rw [b1]; norm_num⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨k, l, ki, -⟩ := two_more (by omega : 4 ≤ d + 1) i i
    exact ⟨β k, ⟨k, rfl⟩, b0 _ _ ki⟩

theorem tame_stack (hd : 4 ≤ d) {Q : Set (Fin d → ℝ)} {𝓕 : Set (ℝ × (Fin d → ℝ))} {𝓣 : Set (Set (Fin d → ℝ))} (t : Tame Q 𝓕 𝓣) {F : Set Q} {v : Fin d → ℝ} (hF : IsFacet (fun x : Q => x.1) F)
    (hv : IsBeyondOnly Q F v) : ∃ 𝓕' 𝓣', Tame (insert v Q) 𝓕' 𝓣' := by
  classical
  -- each form of the list belongs to a facet
  have isf : ∀ f ∈ 𝓕, IsFacet (fun x : Q => x.1) {x : Q | L f x.1 = 0} := fun f hf => by
    obtain ⟨g, -, g1, g2, -⟩ := t.facet f hf
    refine facet_of_multiples (b := f.1) (a := f.2) (fun x => t.nn f hf x.1 x.2) rfl (fun u => ?_) fun b' a' h => ?_
    · obtain ⟨x, hx, px⟩ := t.pos f hf
      have : (⟨x, hx⟩ : Q) ∈ {x : Q | L f x.1 = 0} := by rw [u]; trivial
      exact px.ne' this
    · obtain ⟨r, hr⟩ := g2 (b', a') fun i => by
        obtain ⟨h1, h2⟩ := (g1 (g i)).2 ⟨i, rfl⟩
        exact h ⟨g i, h1⟩ h2
      exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩
  -- the facet `F` is in the list
  obtain ⟨f0, hf0, F0⟩ : ∃ f0 ∈ 𝓕, {x : Q | L f0 x.1 = 0} = F := by
    by_contra n
    push Not at n
    obtain ⟨τ, hτ, hx⟩ := t.cover v fun f hf => (hv.beneath _ (isf f hf) (n f hf) f.1 f.2 (fun x => t.nn f hf x.1 x.2) rfl).le
    obtain ⟨⟨b, a, h1, h2⟩, -⟩ := hF
    have := hv.beyond b a h1 h2
    have := L_nonneg_hull (Q := Q) (f := (b, a)) (fun x hx => h1 ⟨x, hx⟩) (convexHull_mono (t.sub τ hτ) hx)
    unfold L lf at this; simp only at this; linarith
  have v0 : L f0 v < 0 := hv.beyond f0.1 f0.2 (fun x => t.nn f0 hf0 x.1 x.2) F0.symm
  have vp : ∀ f ∈ 𝓕, {x : Q | L f x.1 = 0} ≠ F → 0 < L f v := fun f hf ne => hv.beneath _ (isf f hf) ne f.1 f.2 (fun x => t.nn f hf x.1 x.2) rfl
  have vQ : v ∉ Q := fun h => absurd (t.nn f0 hf0 v h) (not_le.2 v0)
  obtain ⟨g, gi, g1, g2, g3⟩ := t.facet f0 hf0
  have gQ : ∀ i, g i ∈ Q := fun i => ((g1 _).2 ⟨i, rfl⟩).1
  have g0 : ∀ i, L f0 (g i) = 0 := fun i => ((g1 _).2 ⟨i, rfl⟩).2
  have gv : ∀ i, g i ≠ v := fun i h => vQ (h ▸ gQ i)
  choose f' hf' f'0 f'1 using g3
  have f'v : ∀ i, 0 < L (f' i) v := fun i => vp _ (hf' i) fun e => by
    have : (⟨g i, gQ i⟩ : Q) ∈ {x : Q | L f0 x.1 = 0} := g0 i
    rw [F0, ← e] at this
    exact (f'1 i).ne' this
  let n : Fin d → ℝ × (Fin d → ℝ) := fun i => (-L f0 v) • f' i + (L (f' i) v) • f0
  have nL : ∀ i y, L (n i) y = -L f0 v * L (f' i) y + L (f' i) v * L f0 y := fun i y => by simp only [n, L_add, L_smul]
  have nv : ∀ i, L (n i) v = 0 := fun i => by rw [nL]; ring
  have nj : ∀ i j, j ≠ i → L (n i) (g j) = 0 := fun i j h => by rw [nL, f'0 i j h, g0]; ring
  have ni : ∀ i, 0 < L (n i) (g i) := fun i => by rw [nL, g0, mul_zero, add_zero]; exact mul_pos (neg_pos.2 v0) (f'1 i)
  have nQ : ∀ i, ∀ y ∈ Q, 0 ≤ L (n i) y := fun i y hy => by
    rw [nL]; exact add_nonneg (mul_nonneg (neg_pos.2 v0).le (t.nn _ (hf' i) y hy)) (mul_nonneg (f'v i).le (t.nn _ hf0 y hy))
  have no : ∀ i, ∀ y ∈ Q, L f0 y ≠ 0 → 0 < L (n i) y := fun i y hy h => by
    rw [nL]; exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_pos.2 v0).le (t.nn _ (hf' i) y hy)) (mul_pos (f'v i) (lt_of_le_of_ne (t.nn _ hf0 y hy) (Ne.symm h)))
  -- a form that is zero at `v` and at all `g i` is zero
  have zero : ∀ h : ℝ × (Fin d → ℝ), L h v = 0 → (∀ i, L h (g i) = 0) → h = 0 := fun h h1 h2 => by
    obtain ⟨r, rfl⟩ := g2 h h2
    rw [L_smul] at h1
    rw [(mul_eq_zero.1 h1).resolve_right v0.ne, zero_smul]
  -- two new forms for a pair of new vertices
  have np : ∀ x y, (x = v ∨ ∃ i, g i = x) → (y = v ∨ ∃ i, g i = y) → ∃ k l : Fin d, L (n l) x = 0 ∧ L (n l) y = 0 ∧ L (n k) x = 0 ∧ L (n k) y = 0 ∧ L (n l) (g k) = 0 ∧ 0 < L (n k) (g k) := fun x y hx hy => by
    obtain ⟨i, hi⟩ : ∃ i, x = v ∨ g i = x := hx.elim (fun h => ⟨⟨0, by omega⟩, Or.inl h⟩) fun ⟨i, h⟩ => ⟨i, Or.inr h⟩
    obtain ⟨j, hj⟩ : ∃ i, y = v ∨ g i = y := hy.elim (fun h => ⟨⟨0, by omega⟩, Or.inl h⟩) fun ⟨i, h⟩ => ⟨i, Or.inr h⟩
    obtain ⟨k, l, ki, kj, li, lj, lk⟩ := two_more hd i j
    have z : ∀ m (x : Fin d → ℝ) i, (x = v ∨ g i = x) → m ≠ i → L (n m) x = 0 := fun m x i h h' => by
      rcases h with rfl | rfl
      · exact nv m
      · exact nj m i h'.symm
    exact ⟨k, l, z _ _ _ hi li, z _ _ _ hj lj, z _ _ _ hi ki, z _ _ _ hj kj, nj _ _ lk.symm, ni k⟩
  have inF : ∀ f ∈ 𝓕, {x : Q | L f x.1 = 0} = F → ∀ x ∈ Q, L f x = 0 → ∃ i, g i = x := fun f hf e x hx h => by
    have : (⟨x, hx⟩ : Q) ∈ {x : Q | L f x.1 = 0} := h
    rw [e, ← F0] at this
    exact (g1 x).1 ⟨hx, this⟩
  let 𝓕' : Set (ℝ × (Fin d → ℝ)) := {f | f ∈ 𝓕 ∧ {x : Q | L f x.1 = 0} ≠ F} ∪ Set.range n
  refine ⟨𝓕', insert (insert v (Set.range g)) 𝓣, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f (⟨hf, ne⟩ | ⟨i, rfl⟩) x (rfl | hx)
    · exact (vp f hf ne).le
    · exact t.nn f hf x hx
    · exact (nv i).ge
    · exact nQ i x hx
  · rintro f (⟨hf, ne⟩ | ⟨i, rfl⟩)
    · obtain ⟨x, hx, h⟩ := t.pos f hf; exact ⟨x, Or.inr hx, h⟩
    · exact ⟨g i, Or.inr (gQ i), ni i⟩
  · rintro f (⟨hf, ne⟩ | ⟨i, rfl⟩)
    · obtain ⟨p, pi, p1, p2, p3⟩ := t.facet f hf
      refine ⟨p, pi, fun x => ⟨?_, fun h => ?_⟩, p2, fun i => ?_⟩
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (vp f hf ne).ne'
        · exact (p1 x).1 ⟨hx, h⟩
      · exact ⟨Or.inr ((p1 x).2 h).1, ((p1 x).2 h).2⟩
      · obtain ⟨f1, hf1, q1, q2⟩ := p3 i
        by_cases e : {x : Q | L f1 x.1 = 0} = F
        · -- the neighbour is the facet that is covered
          have pQ : ∀ j, p j ∈ Q := fun j => ((p1 _).2 ⟨j, rfl⟩).1
          obtain ⟨m, hm⟩ : ∃ m, ∀ j, j ≠ i → g m ≠ p j := by
            by_contra n
            push Not at n
            choose s s1 s2 using n
            have si : Function.Injective s := fun a b h => gi (by rw [s2, s2, h])
            obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1 si) i
            exact s1 m hm
          refine ⟨n m, Or.inr ⟨m, rfl⟩, fun j hj => ?_, no m _ (pQ i) fun h => ?_⟩
          · obtain ⟨k, hk⟩ := inF f1 hf1 e (p j) (pQ j) (q1 j hj)
            rw [← hk]
            exact nj m k fun q => hm j hj (by rw [← hk, q])
          · obtain ⟨k, hk⟩ := (g1 (p i)).1 ⟨pQ i, h⟩
            have : (⟨g k, gQ k⟩ : Q) ∈ {x : Q | L f0 x.1 = 0} := g0 k
            rw [F0, ← e] at this
            rw [← hk] at q2
            exact q2.ne' this
        · exact ⟨f1, Or.inl ⟨hf1, e⟩, q1, q2⟩
    · refine ⟨Function.update g i v, ?_, fun x => ⟨?_, ?_⟩, fun h hh => ⟨L h (g i) / L (n i) (g i), ?_⟩, fun j => ?_⟩
      · intro a b h
        by_cases ha : a = i <;> by_cases hb : b = i
        · rw [ha, hb]
        · rw [ha, Function.update_self, Function.update_of_ne hb] at h; exact absurd h.symm (gv b)
        · rw [hb, Function.update_self, Function.update_of_ne ha] at h; exact absurd h (gv a)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at h; exact gi h
      · rintro ⟨rfl | hx, h⟩
        · exact ⟨i, Function.update_self ..⟩
        · have : L f0 x = 0 := by by_contra q; exact (no i x hx q).ne' h
          obtain ⟨j, rfl⟩ := (g1 x).1 ⟨hx, this⟩
          exact ⟨j, Function.update_of_ne (by rintro rfl; exact (ni j).ne' h) ..⟩
      · rintro ⟨j, rfl⟩
        by_cases ji : j = i
        · rw [ji, Function.update_self]; exact ⟨Or.inl rfl, nv i⟩
        · rw [Function.update_of_ne ji]; exact ⟨Or.inr (gQ j), nj i j ji⟩
      · have h1 : L h v = 0 := by have := hh i; rwa [Function.update_self] at this
        have := zero (h + (-(L h (g i) / L (n i) (g i))) • n i) (by rw [L_add, L_smul, h1, nv]; ring) fun j => by
          rw [L_add, L_smul]
          by_cases ji : j = i
          · rw [ji, neg_mul, div_mul_cancel₀ _ (ni i).ne']; ring
          · have := hh j
            rw [Function.update_of_ne ji] at this
            rw [this, nj i j ji]; ring
        rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this; exact this
      · by_cases ji : j = i
        · subst ji
          refine ⟨f' j, Or.inl ⟨hf' j, fun e => ?_⟩, fun k hk => ?_, ?_⟩
          · have : (⟨g j, gQ j⟩ : Q) ∈ {x : Q | L f0 x.1 = 0} := g0 j
            rw [F0, ← e] at this
            exact (f'1 j).ne' this
          · rw [Function.update_of_ne hk]; exact f'0 j k hk
          · rw [Function.update_self]; exact f'v j
        · refine ⟨n j, Or.inr ⟨j, rfl⟩, fun k hk => ?_, ?_⟩
          · by_cases ki : k = i
            · rw [ki, Function.update_self]; exact nv j
            · rw [Function.update_of_ne ki]; exact nj j k hk
          · rw [Function.update_of_ne ji]; exact ni j
  · intro x hx
    rcases le_or_gt 0 (L f0 x) with h | h
    · obtain ⟨τ, h1, h2⟩ := t.cover x fun f hf => by
        by_cases e : {x : Q | L f x.1 = 0} = F
        · obtain ⟨r, rfl⟩ := g2 f fun i => by
            have : (⟨g i, gQ i⟩ : Q) ∈ {x : Q | L f0 x.1 = 0} := g0 i
            rw [F0, ← e] at this; exact this
          obtain ⟨y, hy, py⟩ := t.pos _ hf
          rw [L_smul] at py ⊢
          have r0 : 0 < r := by
            by_contra q
            exact absurd py (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 q) (t.nn f0 hf0 y hy)))
          exact mul_nonneg r0.le h
        · exact hx f (Or.inl ⟨hf, e⟩)
      exact ⟨τ, Or.inr h1, h2⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      -- each form is a combination of the form of `F` and the new forms
      have comb : ∀ h : ℝ × (Fin d → ℝ), h = (L h v / L f0 v) • f0 + ∑ i, (L h (g i) / L (n i) (g i)) • n i := fun h => by
        have := zero (h + (-1 : ℝ) • ((L h v / L f0 v) • f0 + ∑ i, (L h (g i) / L (n i) (g i)) • n i)) (by
            rw [L_add, L_smul, L_add, L_smul, L_sum, div_mul_cancel₀ _ v0.ne, Finset.sum_eq_zero fun i _ => by rw [L_smul, nv, mul_zero]]; ring) fun j => by
            rw [L_add, L_smul, L_add, L_smul, L_sum, g0, Finset.sum_eq_single j (fun i _ ij => by rw [L_smul, nj i j ij.symm, mul_zero]) fun q => absurd (Finset.mem_univ j) q, L_smul,
              div_mul_cancel₀ _ (ni j).ne']; ring
        rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this; exact this
      let μ : ℝ := L f0 x / L f0 v
      let lam : Fin d → ℝ := fun i => L (n i) x / L (n i) (g i)
      have val : ∀ h : ℝ × (Fin d → ℝ), L h x = μ * L h v + ∑ i, lam i * L h (g i) := fun h => by
        conv_lhs => rw [comb h]
        rw [L_add, L_smul, L_sum]
        simp only [L_smul, μ, lam]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      have s1 : μ + ∑ i, lam i = 1 := by
        have := val (1, 0); simpa [L, lf] using this.symm
      have e : x = μ • v + ∑ i, lam i • g i := by
        funext k
        have := val (0, Pi.single k 1)
        simpa [L, lf, Pi.single_apply, Finset.sum_apply] using this
      have μ0 : 0 ≤ μ := (div_pos_of_neg_of_neg h v0).le
      have l0 : ∀ i, 0 ≤ lam i := fun i => div_nonneg (hx _ (Or.inr ⟨i, rfl⟩)) (ni i).le
      have := (convex_convexHull ℝ (insert v (Set.range g))).sum_mem (t := (Finset.univ : Finset (Option (Fin d)))) (w := fun o => o.elim μ lam) (z := fun o => o.elim v g)
        (fun o _ => by cases o; exacts [μ0, l0 _]) (by rw [Fintype.sum_option]; exact s1) fun o _ => subset_convexHull ℝ _ (by cases o; exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩])
      rw [Fintype.sum_option] at this
      rw [e]; exact this
  · rintro τ (rfl | hτ)
    · exact Set.insert_subset_insert (by rintro _ ⟨i, rfl⟩; exact gQ i)
    · exact (t.sub τ hτ).trans (Set.subset_insert _ _)
  · have new : ∀ x y, (x = v ∨ ∃ i, g i = x) → (y = v ∨ ∃ i, g i = y) → ∃ f1 ∈ 𝓕', ∃ f2 ∈ 𝓕', L f1 x = 0 ∧ L f1 y = 0 ∧ L f2 x = 0 ∧ L f2 y = 0 ∧ ∃ u ∈ insert v Q, L f1 u = 0 ∧ 0 < L f2 u := fun x y hx hy => by
      obtain ⟨k, l, h1, h2, h3, h4, h5, h6⟩ := np x y hx hy
      exact ⟨n l, Or.inr ⟨l, rfl⟩, n k, Or.inr ⟨k, rfl⟩, h1, h2, h3, h4, g k, Or.inr (gQ k), h5, h6⟩
    rintro τ (rfl | hτ) x hx y hy
    · exact new x y (hx.imp id fun ⟨i, h⟩ => ⟨i, h⟩) (hy.imp id fun ⟨i, h⟩ => ⟨i, h⟩)
    · obtain ⟨f1, hf1, f2, hf2, h1, h2, h3, h4, u, hu, h5, h6⟩ := t.pair τ hτ x hx y hy
      have xQ := t.sub τ hτ hx
      have yQ := t.sub τ hτ hy
      by_cases e1 : {x : Q | L f1 x.1 = 0} = F
      · exact new x y (Or.inr (inF f1 hf1 e1 x xQ h1)) (Or.inr (inF f1 hf1 e1 y yQ h2))
      by_cases e2 : {x : Q | L f2 x.1 = 0} = F
      · exact new x y (Or.inr (inF f2 hf2 e2 x xQ h3)) (Or.inr (inF f2 hf2 e2 y yQ h4))
      exact ⟨f1, Or.inl ⟨hf1, e1⟩, f2, Or.inl ⟨hf2, e2⟩, h1, h2, h3, h4, u, Or.inr hu, h5, h6⟩
  · rintro x (rfl | hx)
    · exact ⟨n ⟨0, by omega⟩, Or.inr ⟨_, rfl⟩, nv _⟩
    · obtain ⟨f, hf, h⟩ := t.on x hx
      by_cases e : {x : Q | L f x.1 = 0} = F
      · obtain ⟨k, l, h1, -⟩ := np x x (Or.inr (inF f hf e x hx h)) (Or.inr (inF f hf e x hx h))
        exact ⟨n l, Or.inr ⟨l, rfl⟩, h1⟩
      · exact ⟨f, Or.inl ⟨hf, e⟩, h⟩

theorem tame_stacked (hd : 4 ≤ d) {Q : Set (Fin d → ℝ)} (h : IsStacked Q) : ∃ 𝓕 𝓣, Tame Q 𝓕 𝓣 := by
  induction h with
  | simplex x hx => exact tame_simplex hd hx
  | stack Q F v _ hF hv ih => obtain ⟨𝓕, 𝓣, t⟩ := ih; exact tame_stack hd t hF hv

end MarkedFacets.Marked
