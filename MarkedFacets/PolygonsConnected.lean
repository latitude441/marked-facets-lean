/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.AffineShapes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let D_n be the set of the lists of n points, the first two different, with det(w_i, w_j, w_k) > 0 for i < j < k. Induction on n. D_2 is the set of the pairs of different points, and the plane without a point is connected.
Step: the lists of D_(n+1) are the pairs of a list of D_n and a point p with det(w_i, w_j, p) > 0 for all i < j. For a fixed list these p form a convex set. It is not empty: take the middle of the segment from the first to the
last point and move it a little to the outer side. The set of all pairs is open over D_n. A set that is
open over a connected set and has connected non-empty fibres is connected (`fibres_connected`): two open parts have open images in the base, these meet, and over a common point the fibre is connected.

=== FIDELITY
Printed: "For $d=2$ the convex $n$-gons with vertices in a given cyclic order and orientation form a connected set"
Lean: `conv_connected`: for each n = m + 2 the set of the lists of n points of the plane in convex position, in the given cyclic order and with positive orientation, is connected. The order is given by the signs of the
determinants; that these lists are exactly such polygons is in ConnectedShapes.lean (`oriented_polytope`, `boundary_order`, `order_of_edges`).
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `conv_connected` SAME. The Lean word is preconnected; that the set is not
empty is not stated.
-/

open Module Filter Topology

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## 1. A connectedness lemma -/

/-- Let the part `T = {(x, p) ∈ O : x ∈ D}` of an open set `O` have connected fibres, not empty over `D`. If `D` is connected, `T` is connected. -/
theorem fibres_connected {X P : Type} [TopologicalSpace X] [TopologicalSpace P] {D : Set X} {O : Set (X × P)} (hD : IsPreconnected D) (hO : IsOpen O) (ne : ∀ x ∈ D, ∃ p, (x, p) ∈ O)
    (fc : ∀ x ∈ D, IsPreconnected {p | (x, p) ∈ O}) : IsPreconnected {z : X × P | z.1 ∈ D ∧ z ∈ O} := by
  rintro U U' oU oU' cov ⟨⟨x, p⟩, ⟨hx, hp⟩, hU⟩ ⟨⟨x', p'⟩, ⟨hx', hp'⟩, hU'⟩
  obtain ⟨y, hy, ⟨⟨y1, q⟩, ⟨a1, a2⟩, rfl⟩, ⟨⟨y2, q'⟩, ⟨b1, b2⟩, e⟩⟩ := hD _ _ (isOpenMap_fst _ (hO.inter oU)) (isOpenMap_fst _ (hO.inter oU')) (fun z hz => by
    obtain ⟨p, hp⟩ := ne z hz
    rcases cov ⟨hz, hp⟩ with h | h
    · exact .inl ⟨(z, p), ⟨hp, h⟩, rfl⟩
    · exact .inr ⟨(z, p), ⟨hp, h⟩, rfl⟩) ⟨x, hx, (x, p), ⟨hp, hU⟩, rfl⟩ ⟨x', hx', (x', p'), ⟨hp', hU'⟩, rfl⟩
  simp only at e hy; subst e
  have cp : Continuous fun p : P => (y2, p) := by fun_prop
  obtain ⟨s, s1, s2, s3⟩ := fc y2 hy _ _ (oU.preimage cp) (oU'.preimage cp) (fun s hs => cov ⟨hy, hs⟩) ⟨q, a1, a2⟩ ⟨q', b1, b2⟩
  exact ⟨(y2, s), ⟨hy, s1⟩, s2, s3⟩

/-! ## 2. Convex polygons with a given cyclic order and orientation -/

/-- The determinant of the vectors `(1, a), (1, b), (1, c)`. -/
def tri (a b c : Fin 2 → ℝ) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The lists of `n` points of the plane with the cyclic order and the orientation of the convex polygon `0, 1, …, n - 1`. -/
def Oriented {n : ℕ} (w : Fin n → Fin 2 → ℝ) : Prop := ∀ i j k : Fin n, i < j → j < k → 0 < br w i j k

theorem br_rot {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : br w i j k = br w j k i := by unfold br; ring
theorem br_swap {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : br w j i k = - br w i j k := by unfold br; ring

/-- `Oriented`, and the first two points are different. -/
def Conv (m : ℕ) : Set (Fin (m + 2) → Fin 2 → ℝ) := {w | w 0 ≠ w 1 ∧ Oriented w}

/-- A new last vertex exists. -/
theorem new_vertex {m : ℕ} {u : Fin (m + 2) → Fin 2 → ℝ} (h : u ∈ Conv m) : ∃ p, ∀ i j, i < j → 0 < tri (u i) (u j) p := by
  obtain ⟨n01, h⟩ := h
  let z := Fin.last (m + 1)
  have z0 : (0 : Fin (m + 2)) ≠ z := (Fin.last_pos).ne
  have nz : u 0 ≠ u z := fun q => by
    by_cases e : (1 : Fin (m + 2)) = z
    · exact n01 (e ▸ q)
    · have h1 : (1 : Fin (m + 2)) < z := lt_of_le_of_ne (Fin.le_last _) e
      have := h 0 1 z (by simp) h1
      unfold br at this; rw [← q] at this; simp at this
  have sq : 0 < (u z 0 - u 0 0) ^ 2 + (u z 1 - u 0 1) ^ 2 := by
    by_contra q
    refine nz (funext fun k => ?_)
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (u z 0 - u 0 0), sq_nonneg (u z 1 - u 0 1)]
  let p : ℝ → Fin 2 → ℝ := fun ε => ![(u 0 0 + u z 0) / 2 - ε * (u z 1 - u 0 1), (u 0 1 + u z 1) / 2 + ε * (u z 0 - u 0 0)]
  have val : ∀ i j ε, tri (u i) (u j) (p ε) = (br u i j 0 + br u i j z) / 2 + ε * ((u j 0 - u i 0) * (u z 0 - u 0 0) + (u j 1 - u i 1) * (u z 1 - u 0 1)) := fun i j ε => by simp [tri, br, p]; ring
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i < j → 0 < tri (u i) (u j) (p ε) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases ij : i < j
    · by_cases c : i = 0 ∧ j = z
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _
        rw [val, c.1, c.2]
        have e1 : br u 0 z 0 = 0 := by unfold br; ring
        have e2 : br u 0 z z = 0 := by unfold br; ring
        rw [e1, e2]; have := mul_pos hε sq; nlinarith
      · have p1 : 0 ≤ br u i j 0 := by
          by_cases i0 : i = 0
          · rw [i0]; exact (by unfold br; ring : br u 0 j 0 = 0).ge
          · rw [← br_rot]; exact (h 0 i j (Fin.pos_of_ne_zero i0) ij).le
        have p2 : 0 ≤ br u i j z := by
          by_cases jz : j = z
          · rw [jz]; exact (by unfold br; ring : br u i z z = 0).ge
          · exact (h i j z ij (lt_of_le_of_ne (Fin.le_last _) jz)).le
        have p3 : 0 < (br u i j 0 + br u i j z) / 2 := by
          by_cases i0 : i = 0
          · have jz : j ≠ z := fun e => c ⟨i0, e⟩
            linarith [h i j z ij (lt_of_le_of_ne (Fin.le_last _) jz)]
          · have := h 0 i j (Fin.pos_of_ne_zero i0) ij
            rw [br_rot] at this; linarith
        have ct : Continuous fun ε : ℝ => (br u i j 0 + br u i j z) / 2 + ε * ((u j 0 - u i 0) * (u z 0 - u 0 0) + (u j 1 - u i 1) * (u z 1 - u 0 1)) := by fun_prop
        have := (ct.continuousAt (x := 0)).eventually (lt_mem_nhds (a := 0) (by simpa using p3))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h _ => by rw [val]; exact h
    · exact Eventually.of_forall fun _ q => absurd q ij
  obtain ⟨ε, hε⟩ := ev.exists
  exact ⟨p ε, hε⟩

theorem tri_continuous : Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => tri x.1 x.2.1 x.2.2 := by unfold tri; fun_prop

theorem side_convex (a b : Fin 2 → ℝ) : Convex ℝ {p | 0 < tri a b p} := by
  intro p hp q hq s t s0 t0 st
  simp only [Set.mem_ofPred_eq] at *
  have : tri a b (s • p + t • q) = s * tri a b p + t * tri a b q := by
    simp only [tri, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain rfl : s = 1 - t := by linarith
    ring
  rw [this]
  rcases s0.eq_or_lt with e | e
  · have : t = 1 := by linarith
    rw [← e, this]; linarith
  · have := mul_pos e hp; have := mul_nonneg t0 hq.le; linarith

/-- **The convex polygons with vertices in a given cyclic order and orientation form a connected set.** -/
theorem conv_connected : ∀ m, IsPreconnected (Conv m) := by
  intro m
  induction m with
  | zero =>
    have := fibres_connected (X := Fin 2 → ℝ) (P := Fin 2 → ℝ) (D := Set.univ) (O := {z | z.1 ≠ z.2}) isPreconnected_univ (isOpen_ne_fun continuous_fst continuous_snd)
      (fun x _ => ⟨x + 1, fun q => by have := congrFun q 0; simp at this⟩) (fun x _ => by
        have := (isConnected_compl_singleton_of_one_lt_rank (E := Fin 2 → ℝ) (by simp) x).isPreconnected
        convert this using 1; ext p; simp [eq_comm])
    have im := this.image (fun z => (![z.1, z.2] : Fin 2 → Fin 2 → ℝ)) (Continuous.continuousOn (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    convert im using 1
    ext w; constructor
    · rintro ⟨h, -⟩
      exact ⟨(w 0, w 1), ⟨trivial, h⟩, by funext i; fin_cases i <;> rfl⟩
    · rintro ⟨z, ⟨-, h⟩, rfl⟩
      exact ⟨h, fun i j k ij jk => by exfalso; have := i.2; have := j.2; have := k.2; have : (i : ℕ) < j := ij; have : (j : ℕ) < k := jk; omega⟩
  | succ m ih =>
    have oO : IsOpen {z : (Fin (m + 2) → Fin 2 → ℝ) × (Fin 2 → ℝ) | ∀ i j, i < j → 0 < tri (z.1 i) (z.1 j) z.2} := by
      simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ?_
      unfold tri; fun_prop
    have := fibres_connected ih oO (fun u hu => new_vertex hu) (fun u _ => by
      have : {p | (u, p) ∈ {z : (Fin (m + 2) → Fin 2 → ℝ) × (Fin 2 → ℝ) | ∀ i j, i < j → 0 < tri (z.1 i) (z.1 j) z.2}} = ⋂ i, ⋂ j, ⋂ _ : i < j, {p | 0 < tri (u i) (u j) p} := by ext p; simp
      rw [this]
      exact (convex_iInter fun i => convex_iInter fun j => convex_iInter fun _ => side_convex _ _).isPreconnected)
    have im := this.image (fun z => (Fin.snoc z.1 z.2 : Fin (m + 3) → Fin 2 → ℝ)) (Continuous.continuousOn (continuous_pi fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst))
    convert im using 1
    ext w; constructor
    · rintro ⟨h, o⟩
      refine ⟨(Fin.init w, w (Fin.last _)), ⟨⟨h, fun i j k ij jk => o i.castSucc j.castSucc k.castSucc ij jk⟩, fun i j ij => o i.castSucc j.castSucc (Fin.last _) ij (Fin.castSucc_lt_last j)⟩, Fin.snoc_init_self w⟩
    · rintro ⟨⟨u, p⟩, ⟨⟨h, o⟩, q⟩, rfl⟩
      have c : ∀ i : Fin (m + 2), (Fin.snoc u p : Fin (m + 3) → Fin 2 → ℝ) i.castSucc = u i := fun i => Fin.snoc_castSucc (α := fun _ => Fin 2 → ℝ) _ _ _
      have l : (Fin.snoc u p : Fin (m + 3) → Fin 2 → ℝ) (Fin.last _) = p := Fin.snoc_last (α := fun _ => Fin 2 → ℝ) _ _
      refine ⟨?_, fun i j k ij jk => ?_⟩
      · intro q; exact h ((c 0).symm.trans (q.trans (c 1)))
      · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castSucc j' := ⟨j.castPred (ne_of_lt (jk.trans_le (Fin.le_last _))), by simp⟩
        obtain ⟨i', rfl⟩ : ∃ i', i = Fin.castSucc i' := ⟨i.castPred (ne_of_lt ((ij.trans jk).trans_le (Fin.le_last _))), by simp⟩
        show 0 < tri _ _ _
        rw [c, c]
        induction k using Fin.lastCases with
        | last => rw [l]; exact q i' j' ij
        | cast k => rw [c]; exact o i' j' k ij jk

end MarkedFacets.Remarks
