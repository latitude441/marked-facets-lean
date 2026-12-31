/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PolygonsConnected

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
d <= 1. A polytope of dimension 0 or 1 has the d + 1 vertices of `always_independent` only. So each class contains the realization P itself, and M(P) is one point.
d = 2. (1) From a vertex a order the other vertices by the sign of det(a, x, y); a form that is 0 at a and positive at the others gives transitivity. In this order all det(i, j, k), i < j < k, are positive (`boundary_order`). (2)
A list with these signs is a polygon (`oriented_polytope`: for each vertex the sum of the forms of the two edges), and the signs of the
determinants give the faces (`faces_of_signs`). So each list of the connected set of PolygonsConnected.lean is a realization of P. (3) In a realization w the consecutive pairs are edges, so all det(i, i + 1, k) have one sign s,
and det(i, j, k) has the sign s by the relation of Pluecker (`order_of_edges`). For s = -1 a reflection gives a realization of the same class with s = 1.
So M(P) is a continuous image of a connected set.
d = 3. By `always_independent` and `class_with_fixed` M(P) is a continuous image of the space of the realizations with four fixed points. By the cited theorem this is an open ball.

=== FIDELITY
Printed: "We show that $\M(P)$ is connected for $d\le3$. For $d=1$ it is one point. For $d=2$ the convex $n$-gons with vertices in a given cyclic order and orientation form a connected set, and a reflection exchanges the two
orientations. For $d=3$ take a vertex $a$ of $P$, two vertices $b,c$ that are joined to $a$ by edges of one $2$-face, and a vertex $b'$ outside this $2$-face. These four points are affinely independent in every realization. So
every realization is affinely equivalent to one in which they are four fixed points, and $\M(P)$ is a continuous image of the space of these realizations. This is the realization space with a fixed affine basis in
\cite[Definition~2]{RGZ95}. By the work of Steinitz \cite{SR34} it is an open ball; see \cite[Section~2, first consequence of Steinitz's Theorem]{RGZ95}. So $\M(P)$ is connected."
Lean: `shapes_connected`: for every d-polytope v, M(v) = `ShapeSpace v` of Challenge.lean, the realizations up to projective maps that keep the names, with the quotient topology. (1) d <= 1 (the paper: d = 1; for d = 0 see Section
6): one point. (2) d <= 2: connected, with no hypothesis. (3) d <= 3: connected, under the named hypothesis `SteinitzOpenBall`.
Cited hypothesis, never an axiom: `SteinitzOpenBall` says that for a 3-polytope and four vertices that are affinely independent in every realization the space of the realizations with these four vertices fixed is homeomorphic to
an open ball. Source: Richter-Gebert and Ziegler, Realization spaces of 4-polytopes are universal, Bull. Amer. Math. Soc. 32 (1995) 403-412,
Definition 2 and Section 2, first consequence of Steinitz's Theorem, as the paper cites it; Steinitz and Rademacher 1934. The source was read (arXiv math/9510217). It says: "The sequence of vertices B = (p1, ..., pd+1) is a basis
of P if these points are affinely independent in any realization of P" and "For every 3-polytope P the realization space R(P) is a smooth open ball", where R(P) is R(P, B) for a basis B.
Only the homeomorphism is used; smooth, and the dimension e - 6 of the ball, are left out, so the hypothesis asks for less.
Difference: the four vertices come from a complete flag, so c is a vertex of the 2-face that is not on the edge {a, b}; the paper takes the second neighbour of a.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `shapes_connected` SAME: one point for d <= 1 and connected for d = 2 without
hypothesis, and for d = 3 conditional on the cited hypothesis `SteinitzOpenBall`. `one_shape` SAME, `polygon_shapes_connected` SAME. `three_shapes_connected` SAME: the printed deduction from the cited claim.
The four printed vertices, with the two neighbours of a, are in FourVertices.lean.

Reader, against the printed text: `SteinitzOpenBall` SAME: a cited theorem as a named hypothesis, not a theorem of the folder.
-/

open Module Filter Topology

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-! ## 1. Signs of determinants and faces of polygons -/

theorem br_form' {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : (w i 0 * w j 1 - w i 1 * w j 0) + ∑ m, (![w i 1 - w j 1, w j 0 - w i 0] : Fin 2 → ℝ) m * w k m = br w i j k := by
  simp [br, Fin.sum_univ_two]; ring

theorem br_rel' {V : Type} (w : V → Fin 2 → ℝ) (b : ℝ) (a : Fin 2 → ℝ) (i j k l : V) :
    br w j k l * (b + ∑ m, a m * w i m) - br w i k l * (b + ∑ m, a m * w j m) + br w i j l * (b + ∑ m, a m * w k m) - br w i j k * (b + ∑ m, a m * w l m) = 0 := by
  simp [br, Fin.sum_univ_two]; ring

theorem br_ne {V : Type} [Finite V] {w : V → Fin 2 → ℝ} (h : IsPolytope w) {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : br w i j k ≠ 0 := fun q => by
  have := Fintype.ofFinite V
  have N := fun a b r => no_three h ij ik jk (a := a) (b := b) r
  unfold br at q
  obtain ⟨a0, b0⟩ := N (w k 0 - w i 0) (-(w j 0 - w i 0)) (fun x => by fin_cases x <;> simp <;> linarith)
  obtain ⟨a1, b1⟩ := N (w k 1 - w i 1) (-(w j 1 - w i 1)) (fun x => by fin_cases x <;> simp <;> linarith)
  exact one_ne_zero (N 1 0 fun x => by fin_cases x <;> simp <;> linarith).1

/-- An edge from the signs of the determinants. -/
theorem edge_of_signs {V : Type} {w : V → Fin 2 → ℝ} {i j : V} (h : ∀ k, k ≠ i → k ≠ j → 0 < br w i j k) : IsFace w {i, j} := by
  have z1 : br w i j i = 0 := by unfold br; ring
  have z2 : br w i j j = 0 := by unfold br; ring
  refine ⟨w i 0 * w j 1 - w i 1 * w j 0, ![w i 1 - w j 1, w j 0 - w i 0], fun k => ?_, Set.ext fun k => ?_⟩
  · rw [br_form']
    by_cases k1 : k = i
    · rw [k1, z1]
    · by_cases k2 : k = j
      · rw [k2, z2]
      · exact (h k k1 k2).le
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [br_form']
    constructor
    · rintro (rfl | rfl)
      exacts [z1, z2]
    · intro q; by_contra n; push Not at n
      exact (h k n.1 n.2).ne' q

/-- The signs of the determinants of the vertices give the faces of a polygon. -/
theorem faces_of_signs {V : Type} [Finite V] {P Q : V → Fin 2 → ℝ} (hP : IsPolytope P) (hQ : IsPolytope Q) (s : ∀ i j k, 0 < br P i j k → 0 < br Q i j k) {Z : Set V} (h : IsFace P Z) : IsFace Q Z := by
  obtain ⟨b, a, h0, hz⟩ := h
  have mz : ∀ i, i ∈ Z ↔ b + ∑ k, a k * P i k = 0 := fun i => by rw [hz]; rfl
  by_cases u : Z = Set.univ
  · exact ⟨0, 0, fun i => by simp, by rw [u]; ext; simp⟩
  obtain ⟨k0, hk0⟩ := (Set.ne_univ_iff_exists_notMem Z).1 u
  rcases Z.eq_empty_or_nonempty with e | ⟨i, hi⟩
  · exact ⟨1, 0, fun i => by simp, by rw [e]; ext; simp⟩
  by_cases one : Z = {i}
  · rw [one]; exact PT4.Face.point_face hQ.2 i
  obtain ⟨j, hj, ji⟩ : ∃ j ∈ Z, j ≠ i := by
    by_contra n; push Not at n
    exact one (Set.eq_singleton_iff_unique_mem.2 ⟨hi, n⟩)
  have two : ∀ k ∈ Z, k = i ∨ k = j := fun k hk => by
    by_contra n; push Not at n
    have r := br_rel' P b a i j k k0
    rw [(mz i).1 hi, (mz j).1 hj, (mz k).1 hk] at r
    have : br P i j k * (b + ∑ m, a m * P k0 m) = 0 := by linarith
    exact hk0 ((mz k0).2 ((mul_eq_zero.1 this).resolve_left (br_ne hP ji.symm n.1.symm n.2.symm)))
  have eZ : Z = {i, j} := Set.ext fun k => ⟨fun hk => two k hk, by rintro (rfl | rfl); exacts [hi, hj]⟩
  have pos : ∀ k, k ∉ Z → 0 < b + ∑ m, a m * P k m := fun k hk => lt_of_le_of_ne (h0 k) fun q => hk ((mz k).2 q.symm)
  have pr : ∀ k, k ∉ Z → br P i j k * (b + ∑ m, a m * P k0 m) = br P i j k0 * (b + ∑ m, a m * P k m) := fun k _ => by
    have r := br_rel' P b a i j k k0
    rw [(mz i).1 hi, (mz j).1 hj] at r; linarith
  have nk0 : k0 ≠ i ∧ k0 ≠ j := ⟨fun q => hk0 (q ▸ hi), fun q => hk0 (q ▸ hj)⟩
  have out : ∀ k, k ≠ i → k ≠ j → k ∉ Z := fun k k1 k2 hk => (two k hk).elim k1 k2
  rcases lt_or_gt_of_ne (br_ne hP ji.symm nk0.1.symm nk0.2.symm) with n | n
  · rw [eZ, Set.pair_comm]
    refine edge_of_signs fun k k2 k1 => s _ _ _ ?_
    rw [br_swap]
    have := pr k (out k k1 k2)
    have : br P i j k * (b + ∑ m, a m * P k0 m) < 0 := by rw [this]; exact mul_neg_of_neg_of_pos n (pos k (out k k1 k2))
    have := (neg_iff_pos_of_mul_neg this).2 (pos k0 hk0); linarith
  · rw [eZ]
    refine edge_of_signs fun k k1 k2 => s _ _ _ ?_
    have := pr k (out k k1 k2)
    have : 0 < br P i j k * (b + ∑ m, a m * P k0 m) := by rw [this]; exact mul_pos n (pos k (out k k1 k2))
    exact pos_of_mul_pos_left this (pos k0 hk0).le

/-! ## 2. The boundary order of a polygon -/

/-- The vertices of a polygon have a cyclic order along the boundary, with positive orientation. -/
theorem boundary_order {V : Type} [Fintype V] {v : V → Fin 2 → ℝ} {n : ℕ} (hn : Fintype.card V = n) (hv : IsPolytope v) (a : V) : ∃ e : Fin n ≃ V, Oriented (v ∘ e) := by
  subst hn
  classical
  let r : V → V → Prop := fun x y => y ≠ a ∧ (x = a ∨ 0 < br v a x y)
  have z1 : ∀ x, br v a x x = 0 := fun x => by unfold br; ring
  have z2 : ∀ x, br v a x a = 0 := fun x => by unfold br; ring
  have tr : ∀ x y z, x ≠ a → y ≠ a → z ≠ a → 0 < br v a x y → 0 < br v a y z → 0 < br v a x z := fun x y z xa ya za h1 h2 => by
    obtain ⟨b, f, f0, f1⟩ := vertex_form hv a
    have R := br_rel' v b f a x y z
    rw [f0] at R
    have := mul_pos h2 (f1 x xa); have := mul_pos h1 (f1 z za)
    have : 0 < br v a x z * (b + ∑ m, f m * v y m) := by linarith
    exact pos_of_mul_pos_left this (f1 y ya).le
  have sto : IsStrictTotalOrder V r :=
    { trichotomous := fun x y h1 h2 => by
        by_contra ne
        by_cases xa : x = a
        · exact h1 ⟨fun q => ne (xa.trans q.symm), .inl xa⟩
        · by_cases ya : y = a
          · exact h2 ⟨xa, .inl ya⟩
          · have h1' : ¬ 0 < br v a x y := fun q => h1 ⟨ya, .inr q⟩
            have h2' : ¬ 0 < br v a y x := fun q => h2 ⟨xa, .inr q⟩
            have e : br v a y x = - br v a x y := by unfold br; ring
            have := br_ne hv (Ne.symm xa) (Ne.symm ya) ne
            rcases lt_or_gt_of_ne this with q | q
            · exact h2' (by rw [e]; linarith)
            · exact h1' q
      irrefl := fun x ⟨h1, h2⟩ => h2.elim h1 fun q => by rw [z1] at q; exact lt_irrefl _ q
      trans := fun x y z ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨h3, by
        rcases h2 with h2 | h2
        · exact .inl h2
        · by_cases xa : x = a
          · exact .inl xa
          · exact .inr (tr x y z xa h1 h3 h2 (h4.resolve_left h1))⟩ }
  let _ : LinearOrder V := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨e.toEquiv, fun i j k ij jk => ?_⟩
  have h1 : r (e i) (e j) := e.lt_iff_lt.2 ij
  have h2 : r (e j) (e k) := e.lt_iff_lt.2 jk
  show 0 < br v (e i) (e j) (e k)
  obtain ⟨ja, h1⟩ := h1; obtain ⟨ka, h2⟩ := h2
  have h2 := h2.resolve_left ja
  rcases h1 with h1 | h1
  · rw [h1]; exact h2
  · have ia : e i ≠ a := fun q => by rw [q, show br v a a (e j) = 0 by unfold br; ring] at h1; exact lt_irrefl _ h1
    obtain ⟨b, f, f0, f1⟩ := vertex_form hv (e j)
    have R := br_rel' v b f a (e i) (e j) (e k)
    rw [f0] at R
    have n1 : e i ≠ e j := fun q => ij.ne (e.injective q)
    have n2 : e k ≠ e j := fun q => jk.ne' (e.injective q)
    have := mul_pos h2 (f1 _ n1); have := mul_pos h1 (f1 _ n2)
    have : 0 < br v (e i) (e j) (e k) * (b + ∑ m, f m * v a m) := by linarith
    exact pos_of_mul_pos_left this (f1 a (Ne.symm ja)).le

/-! ## 3. Lists with the cyclic order are polygons with the same faces -/

theorem lt01 {m : ℕ} : (0 : Fin (m + 3)) < 1 := by simp
theorem lt12 {m : ℕ} : (1 : Fin (m + 3)) < 2 := by
  have : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.lt_def, this]

theorem oriented_polytope {m : ℕ} {w : Fin (m + 3) → Fin 2 → ℝ} (h : Oriented w) : IsPolytope w := by
  -- `x` is a vertex if two determinants are `≥ 0` and not both `0` elsewhere
  have pt : ∀ (i p q : Fin (m + 3)), (∀ x, x ≠ i → 0 ≤ br w i p x ∧ 0 ≤ br w q i x ∧ (0 < br w i p x ∨ 0 < br w q i x)) → IsFace w {i} := fun i p q H => by
    have z1 : br w i p i = 0 := by unfold br; ring
    have z2 : br w q i i = 0 := by unfold br; ring
    obtain ⟨β, a, e⟩ : ∃ (β : ℝ) (a : Fin 2 → ℝ), ∀ x, β + ∑ m, a m * w x m = br w i p x + br w q i x :=
      ⟨w i 0 * w p 1 - w i 1 * w p 0 + (w q 0 * w i 1 - w q 1 * w i 0), ![w i 1 - w p 1 + (w q 1 - w i 1), w p 0 - w i 0 + (w i 0 - w q 0)], fun x => by
        simp [br, Fin.sum_univ_two]; ring⟩
    refine ⟨β, a, fun x => ?_, Set.ext fun x => ?_⟩
    · rw [e]; by_cases xi : x = i
      · rw [xi, z1, z2, add_zero]
      · obtain ⟨h1, h2, -⟩ := H x xi; linarith
    · simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [e]
      constructor
      · rintro rfl; rw [z1, z2, add_zero]
      · intro q; by_contra xi
        obtain ⟨h1, h2, h3 | h3⟩ := H x xi <;> linarith
  have zz : ∀ i j, br w i j j = 0 := fun i j => by unfold br; ring
  have zy : ∀ i j, br w i j i = 0 := fun i j => by unfold br; ring
  have L : ∀ x : Fin (m + 3), x ≤ Fin.last (m + 2) := Fin.le_last
  refine ⟨?_, PT4.Face.ci_of_faces fun i => ?_⟩
  · have D := h 0 1 2 lt01 lt12
    unfold br at D
    set D' := (w 1 0 - w 0 0) * (w 2 1 - w 0 1) - (w 1 1 - w 0 1) * (w 2 0 - w 0 0) with hD
    have cert : ∀ α β : ℝ, ∃ c : Fin (m + 3) → ℝ, ∑ i, c i = 0 ∧ ∀ k, ∑ i, c i * w i k = α * (w 1 k - w 0 k) + β * (w 2 k - w 0 k) := fun α β =>
      ⟨fun i => α * ((if i = 1 then 1 else 0) - (if i = 0 then 1 else 0)) + β * ((if i = 2 then 1 else 0) - (if i = 0 then 1 else 0)),
        by simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib], fun k => by
          simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩
    refine PT4.Face.aff_of_cert fun l => ?_
    fin_cases l
    · obtain ⟨c, c0, c1⟩ := cert ((w 2 1 - w 0 1) / D') (-(w 1 1 - w 0 1) / D')
      refine ⟨c, c0, fun k => ?_⟩
      rw [c1]
      fin_cases k <;> simp <;> field_simp <;> rw [hD] <;> ring
    · obtain ⟨c, c0, c1⟩ := cert (-(w 2 0 - w 0 0) / D') ((w 1 0 - w 0 0) / D')
      refine ⟨c, c0, fun k => ?_⟩
      rw [c1]
      fin_cases k <;> simp <;> field_simp <;> rw [hD] <;> ring
  · by_cases i0 : (i : ℕ) = 0
    · let p : Fin (m + 3) := ⟨1, by omega⟩
      let q : Fin (m + 3) := ⟨m + 2, by omega⟩
      refine pt i p q fun x xi => ?_
      have hx : (x : ℕ) ≠ 0 := fun e => xi (Fin.ext (e.trans i0.symm))
      have A : (x : ℕ) = 1 ∨ 1 < (x : ℕ) := by omega
      have B : (x : ℕ) = m + 2 ∨ (x : ℕ) < m + 2 := by have := x.2; omega
      have a1 : 1 < (x : ℕ) → 0 < br w i p x := fun c => h i p x (by show (i : ℕ) < 1; omega) c
      have a2 : (x : ℕ) = 1 → br w i p x = 0 := fun c => by rw [show x = p from Fin.ext c]; exact zz _ _
      have b1 : (x : ℕ) < m + 2 → 0 < br w q i x := fun c => by rw [br_rot]; exact h i x q (by show (i : ℕ) < x; omega) c
      have b2 : (x : ℕ) = m + 2 → br w q i x = 0 := fun c => by rw [show x = q from Fin.ext c]; exact zy _ _
      rcases A with A | A <;> rcases B with B | B
      · omega
      · exact ⟨(a2 A).ge, (b1 B).le, .inr (b1 B)⟩
      · exact ⟨(a1 A).le, (b2 B).ge, .inl (a1 A)⟩
      · exact ⟨(a1 A).le, (b1 B).le, .inl (a1 A)⟩
    · by_cases i1 : (i : ℕ) = m + 2
      · let p : Fin (m + 3) := ⟨0, by omega⟩
        let q : Fin (m + 3) := ⟨m + 1, by omega⟩
        refine pt i p q fun x xi => ?_
        have hx : (x : ℕ) ≠ m + 2 := fun e => xi (Fin.ext (e.trans i1.symm))
        have lx := x.2
        have A : (x : ℕ) = 0 ∨ 0 < (x : ℕ) := by omega
        have B : (x : ℕ) = m + 1 ∨ (x : ℕ) < m + 1 := by omega
        have a1 : 0 < (x : ℕ) → 0 < br w i p x := fun c => by rw [br_rot]; exact h p x i c (by show (x : ℕ) < i; omega)
        have a2 : (x : ℕ) = 0 → br w i p x = 0 := fun c => by rw [show x = p from Fin.ext c]; exact zz _ _
        have b1 : (x : ℕ) < m + 1 → 0 < br w q i x := fun c => by rw [br_rot, br_rot]; exact h x q i c (by show m + 1 < (i : ℕ); omega)
        have b2 : (x : ℕ) = m + 1 → br w q i x = 0 := fun c => by rw [show x = q from Fin.ext c]; exact zy _ _
        rcases A with A | A <;> rcases B with B | B
        · omega
        · exact ⟨(a2 A).ge, (b1 B).le, .inr (b1 B)⟩
        · exact ⟨(a1 A).le, (b2 B).ge, .inl (a1 A)⟩
        · exact ⟨(a1 A).le, (b1 B).le, .inl (a1 A)⟩
      · have li := i.2
        let p : Fin (m + 3) := ⟨i + 1, by omega⟩
        let q : Fin (m + 3) := ⟨i - 1, by omega⟩
        refine pt i p q fun x xi => ?_
        have hx : (x : ℕ) ≠ i := fun e => xi (Fin.ext e)
        have ip : i < p := by show (i : ℕ) < i + 1; omega
        have qi : q < i := by show (i : ℕ) - 1 < i; omega
        have a0 : (x : ℕ) < i → 0 < br w i p x := fun c => by rw [br_rot, br_rot]; exact h x i p c ip
        have a1 : (i : ℕ) + 1 < x → 0 < br w i p x := fun c => h i p x ip c
        have a2 : (x : ℕ) = i + 1 → br w i p x = 0 := fun c => by rw [show x = p from Fin.ext c]; exact zz _ _
        have b0 : (i : ℕ) < x → 0 < br w q i x := fun c => h q i x qi c
        have b1 : (x : ℕ) < i - 1 → 0 < br w q i x := fun c => by rw [br_rot, br_rot]; exact h x q i c qi
        have b2 : (x : ℕ) = i - 1 → br w q i x = 0 := fun c => by rw [show x = q from Fin.ext c]; exact zy _ _
        rcases lt_or_gt_of_ne hx with c | c
        · have : 0 ≤ br w q i x := by
            rcases (by omega : (x : ℕ) < i - 1 ∨ (x : ℕ) = i - 1) with c' | c'
            exacts [(b1 c').le, (b2 c').ge]
          exact ⟨(a0 c).le, this, .inl (a0 c)⟩
        · have : 0 ≤ br w i p x := by
            rcases (by omega : (i : ℕ) + 1 < x ∨ (x : ℕ) = i + 1) with c' | c'
            exacts [(a1 c').le, (a2 c').ge]
          exact ⟨this, (b0 c).le, .inr (b0 c)⟩

theorem oriented_signs {n : ℕ} {P Q : Fin n → Fin 2 → ℝ} (hP : Oriented P) (hQ : Oriented Q) (i j k : Fin n) (h : 0 < br P i j k) : 0 < br Q i j k := by
  have sw : ∀ (w : Fin n → Fin 2 → ℝ) i j k, br w i k j = - br w i j k := fun w i j k => by unfold br; ring
  have ne1 : i ≠ j := fun q => by rw [q, show br P j j k = 0 by unfold br; ring] at h; exact lt_irrefl _ h
  have ne2 : j ≠ k := fun q => by rw [q, show br P i k k = 0 by unfold br; ring] at h; exact lt_irrefl _ h
  have ne3 : i ≠ k := fun q => by rw [q, show br P k j k = 0 by unfold br; ring] at h; exact lt_irrefl _ h
  have even : ∀ {w : Fin n → Fin 2 → ℝ}, Oriented w → (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) → 0 < br w i j k := fun {w} o c => by
    rcases c with c | c | c
    · exact o _ _ _ c.1 c.2
    · rw [br_rot]; exact o _ _ _ c.1 c.2
    · rw [br_rot, br_rot]; exact o _ _ _ c.1 c.2
  have odd : ∀ {w : Fin n → Fin 2 → ℝ}, Oriented w → (i < k ∧ k < j) ∨ (k < j ∧ j < i) ∨ (j < i ∧ i < k) → br w i j k < 0 := fun {w} o c => by
    have : 0 < br w i k j := by
      rcases c with c | c | c
      · exact o _ _ _ c.1 c.2
      · rw [br_rot]; exact o _ _ _ c.1 c.2
      · rw [br_rot, br_rot]; exact o _ _ _ c.1 c.2
    rw [sw] at this; linarith
  by_cases c : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
  · exact even hQ c
  · exfalso
    have : (i < k ∧ k < j) ∨ (k < j ∧ j < i) ∨ (j < i ∧ i < k) := by
      simp only [Fin.lt_def] at c ⊢
      have := Fin.val_ne_of_ne ne1; have := Fin.val_ne_of_ne ne2; have := Fin.val_ne_of_ne ne3
      omega
    exact lt_asymm h (odd hP this)

/-! ## 4. A realization has the order of the polygon, up to a reflection -/

theorem order_of_edges {m : ℕ} {w : Fin (m + 3) → Fin 2 → ℝ} (h : IsPolytope w) (e : ∀ i j : Fin (m + 3), (j : ℕ) = i + 1 → IsFace w {i, j}) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j k : Fin (m + 3), i < j → j < k → 0 < s * br w i j k := by
  have side : ∀ i j k l : Fin (m + 3), (j : ℕ) = i + 1 → k ≠ i → k ≠ j → l ≠ i → l ≠ j → 0 < br w i j k → 0 < br w i j l := fun i j k l ij k1 k2 l1 l2 hk => by
    obtain ⟨b, a, h0, hz⟩ := e i j ij
    have mz : ∀ x, (x = i ∨ x = j) ↔ b + ∑ m, a m * w x m = 0 := fun x => by have := Set.ext_iff.1 hz x; simpa using this
    have ps : ∀ k, k ≠ i → k ≠ j → 0 < b + ∑ m, a m * w k m := fun k k1 k2 => lt_of_le_of_ne (h0 k) fun q => by
      rcases (mz k).2 q.symm with r | r
      exacts [k1 r, k2 r]
    have r := br_rel' w b a i j k l
    rw [(mz i).1 (.inl rfl), (mz j).1 (.inr rfl)] at r
    have : 0 < br w i j l * (b + ∑ m, a m * w k m) := by have := mul_pos hk (ps l l1 l2); linarith
    exact pos_of_mul_pos_left this (ps k k1 k2).le
  have side' : ∀ i j k l : Fin (m + 3), (j : ℕ) = i + 1 → k ≠ i → k ≠ j → l ≠ i → l ≠ j → br w i j k < 0 → br w i j l < 0 := fun i j k l ij k1 k2 l1 l2 hk => by
    have ne : i ≠ j := fun q => by rw [q] at ij; omega
    rcases lt_or_gt_of_ne (br_ne h ne l1.symm l2.symm) with c | c
    · exact c
    · exact absurd (side i j l k ij l1 l2 k1 k2 c) (not_lt.2 hk.le)
  have n0 : br w 0 1 2 ≠ 0 := br_ne h lt01.ne (lt01.trans lt12).ne lt12.ne
  -- the sign `s` is the same for all edges
  obtain ⟨s, hs, s0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * br w 0 1 2 := by
    rcases lt_or_gt_of_ne n0 with c | c
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have sd : ∀ i j k l : Fin (m + 3), (j : ℕ) = i + 1 → k ≠ i → k ≠ j → l ≠ i → l ≠ j → 0 < s * br w i j k → 0 < s * br w i j l := fun i j k l ij k1 k2 l1 l2 hk => by
    rcases hs with rfl | rfl
    · have := side i j k l ij k1 k2 l1 l2 (by linarith); linarith
    · have := side' i j k l ij k1 k2 l1 l2 (by linarith); linarith
  have E : ∀ n : ℕ, ∀ i j k : Fin (m + 3), (i : ℕ) = n → (j : ℕ) = i + 1 → k ≠ i → k ≠ j → 0 < s * br w i j k := fun n => by
    induction n with
    | zero =>
      intro i j k i0 ij k1 k2
      obtain rfl : i = 0 := Fin.ext i0
      obtain rfl : j = 1 := Fin.ext (by rw [ij]; simp)
      exact sd 0 1 2 k (by simp) (lt01.trans lt12).ne' lt12.ne' k1 k2 s0
    | succ n ih =>
      intro i j k hi ij k1 k2
      have lj := j.2
      let p : Fin (m + 3) := ⟨n, by omega⟩
      have := ih p i j rfl hi (fun q => by have := congrArg Fin.val q; simp [p] at this; omega) (fun q => by have := congrArg Fin.val q; omega)
      rw [br_rot] at this
      exact sd i j p k ij (fun q => by have := congrArg Fin.val q; simp [p] at this; omega) (fun q => by have := congrArg Fin.val q; simp [p] at this; omega) k1 k2 this
  refine ⟨s, hs, fun i j k ij jk => ?_⟩
  have lk := k.2
  have ij' : (i : ℕ) < j := ij
  have jk' : (j : ℕ) < k := jk
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let u : Fin (m + 3) := ⟨i + 1, by omega⟩
  have key : ∀ n : ℕ, ∀ j k : Fin (m + 3), i < j → (k : ℕ) = j + 1 + n → 0 < s * br w i j k := fun n => by
    induction n with
    | zero =>
      intro j k ij hk
      have ij' : (i : ℕ) < j := ij
      rw [br_rot]
      exact E j j k i rfl (by omega) ij.ne (fun q => by have := congrArg Fin.val q; omega)
    | succ n ih =>
      intro j k ij hk
      have ij' : (i : ℕ) < j := ij
      have lk := k.2
      let k' : Fin (m + 3) := ⟨j + 1 + n, by omega⟩
      have h1 := ih j k' ij rfl
      have h2 : 0 < s * br w i k' k := by rw [br_rot]; exact E k' k' k i rfl (by simp [k']; omega) (fun q => by have := congrArg Fin.val q; simp [k'] at this; omega) (fun q => by have := congrArg Fin.val q; omega)
      by_cases ju : j = u
      · rw [ju]; exact E i i u k rfl rfl (fun q => by have := congrArg Fin.val q; omega) (fun q => by have := congrArg Fin.val q; simp [u] at this; omega)
      · have hju : (j : ℕ) ≠ i + 1 := fun q => ju (Fin.ext q)
        have a1 := E i i u k' rfl rfl (fun q => by have := congrArg Fin.val q; simp [k'] at this; omega) (fun q => by have := congrArg Fin.val q; simp [u, k'] at this; omega)
        have a2 := E i i u j rfl rfl ij.ne' ju
        have a3 := E i i u k rfl rfl (fun q => by have := congrArg Fin.val q; omega) (fun q => by have := congrArg Fin.val q; simp [u] at this; omega)
        have P : (s * br w i u k') * (s * br w i j k) = (s * br w i u j) * (s * br w i k' k) + (s * br w i u k) * (s * br w i j k') := by unfold br; ring
        have : 0 < (s * br w i u k') * (s * br w i j k) := by rw [P]; positivity
        exact pos_of_mul_pos_right this a1.le
  exact key (k - (j + 1)) j k ij (by omega)

/-- The reflection of the plane. -/
noncomputable def mirror : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.ofInvolutive (LinearMap.pi ![-LinearMap.proj 0, LinearMap.proj 1] : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (fun x => by funext i; fin_cases i <;> simp)).toAffineEquiv

theorem mirror_apply (x : Fin 2 → ℝ) : mirror x 0 = - x 0 ∧ mirror x 1 = x 1 := ⟨rfl, rfl⟩

theorem mirror_br {V : Type} (w : V → Fin 2 → ℝ) (i j k : V) : br (fun x => mirror (w x)) i j k = - br w i j k := by
  unfold br; simp only [(mirror_apply _).1, (mirror_apply _).2]; ring

theorem card_ge_three {V : Type} [Fintype V] {v : V → Fin 2 → ℝ} (hv : IsPolytope v) : 3 ≤ Fintype.card V := by
  by_contra n
  have ne : Nonempty V := by
    by_contra e; rw [not_nonempty_iff] at e
    have := hv.1; rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact AffineSubspace.bot_ne_top ℝ _ _ this
  have h1 := finrank_vectorSpan_range_le ℝ v (n := Fintype.card V - 1) (by have := Fintype.card_pos (α := V); omega)
  rw [← direction_affineSpan, hv.1, AffineSubspace.direction_top, finrank_top] at h1
  simp at h1; omega

/-- **Section 5, `d = 2`: the shape space of a polygon is connected.** -/
theorem polygon_shapes_connected {V : Type} [Finite V] {v : V → Fin 2 → ℝ} (hv : IsPolytope v) : ConnectedSpace (ShapeSpace v) := by
  have := Fintype.ofFinite V
  have c3 := card_ge_three hv
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨e, he⟩ := boundary_order hm hv a
  have so : ∀ u ∈ Conv (m + 1), IsPolytope (u ∘ e.symm) ∧ IsCombIso v (u ∘ e.symm) (Equiv.refl V) := fun u hu => by
    have hu : Oriented u := hu.2
    have re : ∀ (w : Fin (m + 3) → Fin 2 → ℝ), IsPolytope w → IsPolytope (w ∘ e.symm) := fun w hw =>
      ⟨by rw [e.symm.surjective.range_comp]; exact hw.1, hw.2.comp_embedding e.symm.toEmbedding⟩
    have pu := re u (oriented_polytope hu)
    refine ⟨pu, fun Z => ?_⟩
    rw [Equiv.coe_refl, Set.image_id]
    have ev : ∀ i j k, br v i j k = br (v ∘ e) (e.symm i) (e.symm j) (e.symm k) := fun i j k => by simp [br]
    exact ⟨faces_of_signs hv pu fun i j k h => by rw [ev] at h; exact oriented_signs he hu _ _ _ h, faces_of_signs pu hv fun i j k h => by rw [ev]; exact oriented_signs hu he _ _ _ h⟩
  have cn : ConnectedSpace (Conv (m + 1)) := by
    refine isConnected_iff_connectedSpace.1 ⟨⟨v ∘ e, fun q => ?_, he⟩, conv_connected _⟩
    have := he 0 1 2 lt01 lt12
    unfold br at this; rw [← q] at this; simp at this
  let Φ : Conv (m + 1) → ShapeSpace v := fun u => classOf ⟨u.1 ∘ e.symm, so u.1 u.2⟩
  have c0 : Continuous fun u : Conv (m + 1) => u.1 ∘ e.symm := continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val
  have c1 : Continuous fun u : Conv (m + 1) => (⟨u.1 ∘ e.symm, so u.1 u.2⟩ : Realization v) := Continuous.subtype_mk c0 fun u => so u.1 u.2
  have Φc : Continuous Φ := continuous_quot_mk.comp c1
  refine Function.Surjective.connectedSpace (f := Φ) (fun c => ?_) Φc
  obtain ⟨w, rfl⟩ := Quot.exists_rep c
  -- the edges of `v` are edges of `w`
  have pw : IsPolytope (w.1 ∘ e) := ⟨by rw [e.surjective.range_comp]; exact w.2.1.1, w.2.1.2.comp_embedding e.toEmbedding⟩
  have pull : ∀ (x : V → Fin 2 → ℝ) (i j : Fin (m + 3)), IsFace x {e i, e j} ↔ IsFace (x ∘ e) {i, j} := fun x i j => by
    constructor
    · rintro ⟨b, f, h0, hz⟩
      exact ⟨b, f, fun k => h0 _, Set.ext fun k => by have := Set.ext_iff.1 hz (e k); simpa using this⟩
    · rintro ⟨b, f, h0, hz⟩
      exact ⟨b, f, fun k => by simpa using h0 (e.symm k), Set.ext fun k => by
        have := Set.ext_iff.1 hz (e.symm k)
        simpa [Equiv.symm_apply_eq] using this⟩
  have ed : ∀ i j : Fin (m + 3), (j : ℕ) = i + 1 → IsFace (w.1 ∘ e) {i, j} := fun i j ij => by
    have ev : IsFace (v ∘ e) {i, j} := edge_of_signs fun k k1 k2 => by
      have k1 : (k : ℕ) ≠ i := fun q => k1 (Fin.ext q)
      have k2 : (k : ℕ) ≠ j := fun q => k2 (Fin.ext q)
      have l : i < j := by show (i : ℕ) < j; omega
      rcases lt_or_gt_of_ne k1 with c | c
      · rw [br_rot, br_rot]; exact he k i j c l
      · exact he i j k l (by show (j : ℕ) < k; omega)
    have := (w.2.2 _).1 ((pull v i j).2 ev)
    rw [Equiv.coe_refl, Set.image_id] at this
    exact (pull w.1 i j).1 this
  obtain ⟨s, hs, hp⟩ := order_of_edges pw ed
  have mem : ∀ u : Fin (m + 3) → Fin 2 → ℝ, Oriented u → u ∈ Conv (m + 1) := fun u hu => ⟨fun q => by
    have := hu 0 1 2 lt01 lt12
    unfold br at this; rw [← q] at this; simp at this, hu⟩
  rcases hs with rfl | rfl
  · refine ⟨⟨w.1 ∘ e, mem _ fun i j k ij jk => by simpa using hp i j k ij jk⟩, ?_⟩
    exact congrArg classOf (Subtype.ext (by funext i; simp))
  · refine ⟨⟨(moved w mirror).1 ∘ e, mem _ fun i j k ij jk => ?_⟩, ?_⟩
    · have := hp i j k ij jk
      have r := mirror_br (w.1 ∘ e) i j k
      show 0 < br (fun x => mirror ((w.1 ∘ e) x)) i j k
      rw [r]; linarith
    · refine Eq.trans ?_ (moved_class w mirror)
      exact congrArg classOf (Subtype.ext (by funext i; simp))

/-! ## 5. The dimensions `0`, `1` and `3` -/

/-- For `d ≤ 1` the shape space is one point. -/
theorem one_shape {V : Type} [Finite V] {d : ℕ} (hd : d ≤ 1) {v : V → Fin d → ℝ} (hv : IsPolytope v) : Nonempty (ShapeSpace v) ∧ Subsingleton (ShapeSpace v) := by
  have := Fintype.ofFinite V
  let v0 : Realization v := ⟨v, hv, fun Z => by rw [Equiv.coe_refl, Set.image_id]⟩
  obtain ⟨b, hb⟩ := always_independent hv
  have all : ∀ x : V, ∃ i, b i = x := fun x => by
    by_contra n; push Not at n
    interval_cases d
    · have := (convexIndependent_iff_notMem_convexHull_sdiff.1 hv.2 x Set.univ)
      refine this (subset_convexHull ℝ _ ⟨b 0, ⟨trivial, n 0⟩, funext fun k => k.elim0⟩)
    · have b01 : b 0 ≠ b 1 := fun q => by
        have := (hb v0).injective (a₁ := 0) (a₂ := 1) (by simp only [Function.comp, q]); exact absurd this (by decide)
      have := no_three hv b01 (n 0) (n 1) (a := v x 0 - v (b 0) 0) (b := -(v (b 1) 0 - v (b 0) 0)) (fun k => by fin_cases k; simp; ring)
      have e1 : v (b 0) = v (b 1) := funext fun k => by fin_cases k; simp; linarith [this.2]
      exact b01 (hv.2.injective e1)
  refine ⟨⟨classOf v0⟩, ⟨fun c c' => ?_⟩⟩
  have one : ∀ c : ShapeSpace v, c = classOf v0 := fun c => by
    obtain ⟨w, h, rfl⟩ := class_with_fixed hv hb c
    exact congrArg classOf (Subtype.ext (funext fun x => by obtain ⟨i, rfl⟩ := all x; exact h i))
  rw [one c, one c']

/-- **The cited theorem (Steinitz), a hypothesis and not an axiom.** For a `3`-polytope `v` and four vertices `b` that are affinely independent in every realization, the space of the realizations in which these four vertices are fixed points is an open ball. This is the
realization space with a fixed affine basis of Richter-Gebert and Ziegler, Realization spaces of 4-polytopes are universal, Bull. Amer. Math. Soc. 32 (1995), Definition 2, and the first consequence of Steinitz's Theorem in Section 2 there; Steinitz and Rademacher, Vorlesungen über die Theorie der Polyeder, 1934. -/
def SteinitzOpenBall : Prop := ∀ (V : Type) [Finite V] (v : V → Fin 3 → ℝ), IsPolytope v → ∀ b : Fin 4 → V, (∀ w : Realization v, AffineIndependent ℝ (w.1 ∘ b)) →
  ∃ n : ℕ, Nonempty ({w : Realization v // ∀ i, w.1 (b i) = v (b i)} ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- **Section 5, `d = 3`**, from the cited theorem. -/
theorem three_shapes_connected (St : SteinitzOpenBall) {V : Type} [Finite V] {v : V → Fin 3 → ℝ} (hv : IsPolytope v) : ConnectedSpace (ShapeSpace v) := by
  obtain ⟨b, hb⟩ := always_independent hv
  obtain ⟨n, ⟨H⟩⟩ := St V v hv b hb
  have : ConnectedSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := isConnected_iff_connectedSpace.1 ((convex_ball _ _).isConnected ⟨0, by simp⟩)
  have : ConnectedSpace {w : Realization v // ∀ i, w.1 (b i) = v (b i)} := H.symm.surjective.connectedSpace H.symm.continuous
  refine Function.Surjective.connectedSpace (f := fun w : {w : Realization v // ∀ i, w.1 (b i) = v (b i)} => classOf w.1) (fun c => ?_) (continuous_quot_mk.comp continuous_subtype_val)
  obtain ⟨w, h, e⟩ := class_with_fixed hv hb c
  exact ⟨⟨w, h⟩, e⟩

/-- **Section 5: `M(P)` is connected for `d ≤ 3`.** For `d ≤ 2` nothing is assumed; for `d = 3` the cited theorem of Steinitz is a hypothesis. For `d ≤ 1` it is one point. -/
theorem shapes_connected {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    (d ≤ 1 → Nonempty (ShapeSpace v) ∧ Subsingleton (ShapeSpace v)) ∧ (d ≤ 2 → ConnectedSpace (ShapeSpace v)) ∧ (SteinitzOpenBall → d ≤ 3 → ConnectedSpace (ShapeSpace v)) := by
  have low : d ≤ 2 → ConnectedSpace (ShapeSpace v) := fun hd => by
    rcases (by omega : d ≤ 1 ∨ d = 2) with h | rfl
    · obtain ⟨h1, h2⟩ := one_shape h hv
      exact { toPreconnectedSpace := inferInstance, toNonempty := h1 }
    · exact polygon_shapes_connected hv
  refine ⟨fun hd => one_shape hd hv, low, fun St hd => ?_⟩
  rcases (by omega : d ≤ 2 ∨ d = 3) with h | rfl
  · exact low h
  · exact three_shapes_connected St hv

end MarkedFacets.Remarks
