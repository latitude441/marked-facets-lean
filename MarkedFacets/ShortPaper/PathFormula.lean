/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.AnotherForest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The path formula for the matrix of a spanning forest

=== SOURCE
The short paper on realization spaces. Section 4: "We now compute the entries of this matrix. For a ∉ g let a = a_0, g_0, a_1, g_1, …, a_k, g_k = g be the path in 𝒯 from a to g. There is exactly one, because ag
is an edge of the graph. The entry at ag of the normalized matrix m(w) is M_w(a, g) ∏_{i=1}^k M_w(a_i, g_{i-1}) / ∏_{i=0}^k M_w(a_i, g_i)." Proof of the theorem on rings, part "Another forest": "Let 𝒯' be another
spanning forest. By the formula in Section 4, which divides only by entries that are units, a matrix over (R, Ω) for 𝒯 becomes one for 𝒯', and conversely."

=== HAND PROOF
Let A be a commutative ring and M' (a, g) = r(a) M(a, g) s(g) with units r(a), s(g), and let M' be 1 at the edges of the spanning forest T.
(1) `walk_list`. The edges of T join a vertex and a facet, so the vertices and the facets alternate on each walk in T. A walk from a to g is a = a_0, g_0, a_1, g_1, …, a_k, g_k = g, and a_i g_i (0 ≤ i ≤ k) and
a_i g_{i-1} (1 ≤ i ≤ k) are edges of T. (Induction on the length, together with the same claim for the walks that start in a facet.)
(2) `walk_entry`. At the edges r(a_i) M(a_i, g_i) s(g_i) = 1 and r(a_i) M(a_i, g_{i-1}) s(g_{i-1}) = 1. Let P = ∏_{i=0}^k M(a_i, g_i), Q = ∏_{i=1}^k M(a_i, g_{i-1}) and R = ∏_{i=1}^k r(a_i) s(g_{i-1}). The product
of the equations of the second kind is R Q = 1. The product of those of the first kind is r(a_0) s(g_k) R P = 1, because each r(a_i) with i ≥ 1 and each s(g_i) with i < k is in R. So
r(a_0) s(g_k) P = r(a_0) s(g_k) P R Q = Q. The entries M(a_i, g_i) are units by the first equations, so M'(a, g) = M(a, g) r(a_0) s(g_k) = M(a, g) Q P⁻¹.
(3) `path_formula`. If a ∉ g, then ag is an edge of the graph, so a and g are in one component of T, and T has exactly one path from a to g, because T has no cycle. By (1) and (2) the formula holds for it.
(4) `forest_formula` is (3) for the matrix over (R, Ω) that arises from M for the other forest T', and `real_formula` is (3) over ℝ, where the inverse is the division.

=== FIDELITY
`real_formula` is the printed formula of Section 4. P is given by the list v of its vertices in ℝ^d (any finite set V of names, any d); `Fac v` are the facets; `graph v` joins a vertex a and a facet g with a ∉ g. M is
the matrix M_w, M' the normalized matrix: it arises from M by positive factors r(a), s(g) and is 1 on T. The theorem does not use that M is the matrix of a realization, so it holds for each real matrix M with such an M'.
`p.1.support` is the list of the vertices of the path p. It is written as a_0, g_0, a_1, g_1, …, a_k, g_k, so k and the a_j, g_j are those of the print; the first product is over the pairs (a_{j+1}, g_j), 0 ≤ j < k, which are
the printed pairs (a_i, g_{i-1}), 1 ≤ i ≤ k. `p` is the only path from a to g.
`forest_formula` is the use of the formula in the proof of the theorem on rings: (A, Ω) is a ring with points (`RealPointed`), M a matrix over (A, Ω) for T (`NR Ω v T M`), T' the other spanning forest, and M' the matrix for T'
that arises from M; it is the only one that arises from M by units of the rows and the columns (`Scaled`). The entries M(a_j, g_j) in the denominator are units, and `Ring.inverse` of their product is its inverse. There is no other
hypothesis and no cited theorem.
-/

open scoped Matrix
open PT4.LocSch PT4.GConv PT4.SlackRing PT4.PrintedJ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacets.ShortPaper

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {T T' : SimpleGraph (V ⊕ Fac v)}

/-- (1) on a walk of T the vertices and the facets alternate; first claim: a walk from a vertex to the facet Z, second claim: a walk from a facet to the facet Z -/
theorem walk_alt (hT : T ≤ graph v) (Z : Fac v) : ∀ (x y : V ⊕ Fac v) (p : T.Walk x y), y = .inr Z →
    (∀ i, x = .inl i → ∃ (k : ℕ) (a : Fin (k + 1) → V) (g : Fin (k + 1) → Fac v), a 0 = i ∧ g (Fin.last k) = Z ∧ (∀ j, T.Adj (.inl (a j)) (.inr (g j))) ∧
      (∀ j : Fin k, T.Adj (.inl (a j.succ)) (.inr (g j.castSucc))) ∧ p.support = (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j)]).flatten) ∧
    ∀ Y, x = .inr Y → ∃ (k : ℕ) (a : Fin k → V) (g : Fin (k + 1) → Fac v), g 0 = Y ∧ g (Fin.last k) = Z ∧ (∀ j, T.Adj (.inl (a j)) (.inr (g j.succ))) ∧
      (∀ j : Fin k, T.Adj (.inl (a j)) (.inr (g j.castSucc))) ∧ p.support = Sum.inr Y :: (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j.succ)]).flatten := by
  intro x y p
  induction p with
  | nil =>
    rintro rfl
    refine ⟨fun i h => by simp at h, fun Y h => ⟨0, Fin.elim0, fun _ => Z, Sum.inr_injective h, rfl, fun j => j.elim0, fun j => j.elim0, ?_⟩⟩
    rw [h]; simp
  | cons h p ih =>
    intro hy
    obtain ⟨h1, h2⟩ := ih hy
    refine ⟨fun i hx => ?_, fun Y hx => ?_⟩
    · subst hx
      obtain ⟨i', Y, e, rfl, -⟩ | ⟨i', Y, -, e, -⟩ := graph_cases (hT h)
      · obtain ⟨k, a, g, g0, gl, e1, e2, e3⟩ := h2 Y rfl
        refine ⟨k, Fin.cons i a, g, rfl, gl, fun j => ?_, fun j => ?_, ?_⟩
        · induction j using Fin.cases with
          | zero => rw [g0]; exact h
          | succ j => exact e1 j
        · exact e2 j
        · rw [SimpleGraph.Walk.support_cons, e3, List.ofFn_succ]
          simp [g0]
      · simp at e
    · subst hx
      obtain ⟨i', Y', e, -, -⟩ | ⟨i', Y', rfl, e, -⟩ := graph_cases (hT h)
      · simp at e
      · obtain ⟨k, a, g, a0, gl, e1, e2, e3⟩ := h1 i' rfl
        refine ⟨k + 1, a, Fin.cons Y g, rfl, by rw [← gl]; rfl, fun j => e1 j, fun j => ?_, ?_⟩
        · induction j using Fin.cases with
          | zero => rw [a0]; exact h.symm
          | succ j => exact e2 j
        · rw [SimpleGraph.Walk.support_cons, e3]
          simp

/-- (1) A WALK FROM a TO g IN THE FOREST is a = a_0, g_0, a_1, g_1, …, a_k, g_k = g -/
theorem walk_list (hT : T ≤ graph v) {i : V} {Z : Fac v} (p : T.Walk (.inl i) (.inr Z)) :
    ∃ (k : ℕ) (a : Fin (k + 1) → V) (g : Fin (k + 1) → Fac v), a 0 = i ∧ g (Fin.last k) = Z ∧ (∀ j, T.Adj (.inl (a j)) (.inr (g j))) ∧
      (∀ j : Fin k, T.Adj (.inl (a j.succ)) (.inr (g j.castSucc))) ∧ p.support = (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j)]).flatten :=
  (walk_alt hT Z _ _ p rfl).1 i rfl

/-- (2) THE ENTRY ALONG A WALK -/
theorem walk_entry {A : Type} [CommRing A] {M M' : V × Fac v → A} (h : Scaled M M') (h1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → M' (i, Z) = 1) {k : ℕ} (a : Fin (k + 1) → V)
    (g : Fin (k + 1) → Fac v) (e1 : ∀ j, T.Adj (.inl (a j)) (.inr (g j))) (e2 : ∀ j : Fin k, T.Adj (.inl (a j.succ)) (.inr (g j.castSucc))) :
    (∀ j, IsUnit (M (a j, g j))) ∧ M' (a 0, g (Fin.last k)) = M (a 0, g (Fin.last k)) * (∏ j : Fin k, M (a j.succ, g j.castSucc)) * Ring.inverse (∏ j, M (a j, g j)) := by
  obtain ⟨r, s, e⟩ := h
  have f1 : ∀ j, (r (a j) : A) * M (a j, g j) * s (g j) = 1 := fun j => by rw [← e, h1 _ _ (e1 j)]
  have f2 : ∀ j : Fin k, (r (a j.succ) : A) * M (a j.succ, g j.castSucc) * s (g j.castSucc) = 1 := fun j => by rw [← e, h1 _ _ (e2 j)]
  have hu : ∀ j, IsUnit (M (a j, g j)) := fun j => IsUnit.of_mul_eq_one ((r (a j) : A) * s (g j)) (by rw [← f1 j]; ring)
  refine ⟨hu, ?_⟩
  have hP : IsUnit (∏ j, M (a j, g j)) := IsUnit.prod_univ_iff.2 hu
  have p1 : (∏ j, (r (a j) : A)) * (∏ j, M (a j, g j)) * ∏ j, (s (g j) : A) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ => f1 j
  have p2 : (∏ j : Fin k, (r (a j.succ) : A)) * (∏ j : Fin k, M (a j.succ, g j.castSucc)) * ∏ j : Fin k, (s (g j.castSucc) : A) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ => f2 j
  rw [Fin.prod_univ_succ (fun j => (r (a j) : A)), Fin.prod_univ_castSucc (fun j => (s (g j) : A))] at p1
  have key : (r (a 0) : A) * s (g (Fin.last k)) * (∏ j, M (a j, g j)) = ∏ j : Fin k, M (a j.succ, g j.castSucc) := by
    linear_combination (∏ j : Fin k, M (a j.succ, g j.castSucc)) * p1 - (r (a 0) : A) * s (g (Fin.last k)) * (∏ j, M (a j, g j)) * p2
  rw [e, ← key, mul_assoc (M _), mul_assoc _ (∏ j, M (a j, g j)), Ring.mul_inverse_cancel _ hP]
  ring

/-- (3) **THE PATH FORMULA**, over each commutative ring. Let T be a spanning forest of the graph that joins each vertex to the facets on which it does not lie, and let M' arise from M by units of the rows and the
columns, with the entry 1 at the edges of T. For a ∉ g there is exactly one path a = a_0, g_0, a_1, g_1, …, a_k, g_k = g in T. The entries M(a_j, g_j) are units, and M'(a, g) is M(a, g) times the product of the
M(a_{j+1}, g_j), divided by the product of the M(a_j, g_j). -/
theorem path_formula {A : Type} [CommRing A] (hT : SpanForest T (graph v)) {M M' : V × Fac v → A} (h : Scaled M M') (h1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → M' (i, Z) = 1) (i : V) (Z : Fac v) (hi : i ∉ Z.1) :
    ∃ p : T.Path (.inl i) (.inr Z), (∀ q : T.Path (.inl i) (.inr Z), q = p) ∧
      ∃ (k : ℕ) (a : Fin (k + 1) → V) (g : Fin (k + 1) → Fac v), a 0 = i ∧ g (Fin.last k) = Z ∧ p.1.support = (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j)]).flatten ∧
        (∀ j, IsUnit (M (a j, g j))) ∧ M' (i, Z) = M (i, Z) * (∏ j : Fin k, M (a j.succ, g j.castSucc)) * Ring.inverse (∏ j, M (a j, g j)) := by
  classical
  have hr : T.Reachable (.inl i) (.inr Z) := by rw [hT.2.2]; exact ((graph_adj i Z).2 hi).reachable
  obtain ⟨w⟩ := hr
  refine ⟨w.toPath, fun q => (hT.2.1.subsingleton_path _ _).elim q _, ?_⟩
  obtain ⟨k, a, g, a0, gl, e1, e2, e3⟩ := walk_list hT.1 w.toPath.1
  obtain ⟨hu, hf⟩ := walk_entry h h1 a g e1 e2
  exact ⟨k, a, g, a0, gl, e3, hu, by rw [a0, gl] at hf; exact hf⟩

/-- (4) **THE MATRIX OF ANOTHER SPANNING FOREST BY THE PATH FORMULA.** Let M be a matrix over the ring with points (A, Ω) for the spanning forest T, and let T' be another spanning forest. There is exactly one matrix M' over
(A, Ω) for T' that arises from M by units of the rows and the columns. Its entry at (a, g), a ∉ g, is M(a, g) ∏ M(a_{j+1}, g_j) / ∏ M(a_j, g_j), where a = a_0, g_0, …, a_k, g_k = g is the only path in T' from a to g,
and the formula divides only by units. -/
theorem forest_formula [Finite V] {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)} (H : RealPointed A Ω) (hT' : SpanForest T' (graph v)) {M : V × Fac v → A} (hM : NR Ω v T M) :
    ∃ M' : V × Fac v → A, NR Ω v T' M' ∧ Scaled M M' ∧ (∀ N, NR Ω v T' N → Scaled M N → N = M') ∧ ∀ (i : V) (Z : Fac v), i ∉ Z.1 →
      ∃ p : T'.Path (.inl i) (.inr Z), (∀ q : T'.Path (.inl i) (.inr Z), q = p) ∧
        ∃ (k : ℕ) (a : Fin (k + 1) → V) (g : Fin (k + 1) → Fac v), a 0 = i ∧ g (Fin.last k) = Z ∧ p.1.support = (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j)]).flatten ∧
          (∀ j, IsUnit (M (a j, g j))) ∧ M' (i, Z) = M (i, Z) * (∏ j : Fin k, M (a j.succ, g j.castSucc)) * Ring.inverse (∏ j, M (a j, g j)) := by
  obtain ⟨M', ⟨h, s⟩, u⟩ := forest_matrix H hT' hM
  exact ⟨M', h, s, fun N hN hs => u N ⟨hN, hs⟩, path_formula hT' s h.one⟩

/-- (4) **THE PRINTED FORMULA FOR THE NORMALIZED MATRIX** over ℝ: the matrix M' arises from M by positive factors of the rows and the columns and has the entry 1 at the edges of the spanning forest T -/
theorem real_formula (hT : SpanForest T (graph v)) {M M' : V × Fac v → ℝ} {r : V → ℝ} {s : Fac v → ℝ} (hr : ∀ i, 0 < r i) (hs : ∀ Z, 0 < s Z) (h : ∀ i Z, M' (i, Z) = r i * s Z * M (i, Z))
    (h1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → M' (i, Z) = 1) (i : V) (Z : Fac v) (hi : i ∉ Z.1) :
    ∃ p : T.Path (.inl i) (.inr Z), (∀ q : T.Path (.inl i) (.inr Z), q = p) ∧
      ∃ (k : ℕ) (a : Fin (k + 1) → V) (g : Fin (k + 1) → Fac v), a 0 = i ∧ g (Fin.last k) = Z ∧ p.1.support = (List.ofFn fun j => [Sum.inl (a j), Sum.inr (g j)]).flatten ∧
        (∀ j, M (a j, g j) ≠ 0) ∧ M' (i, Z) = M (i, Z) * ((∏ j : Fin k, M (a j.succ, g j.castSucc)) / ∏ j, M (a j, g j)) := by
  obtain ⟨p, hp, k, a, g, a0, gl, e3, hu, hf⟩ := path_formula hT (M := M) (M' := M')
    ⟨fun i => Units.mk0 (r i) (hr i).ne', fun Z => Units.mk0 (s Z) (hs Z).ne', fun i Z => by rw [h]; simp only [Units.val_mk0]; ring⟩ h1 i Z hi
  exact ⟨p, hp, k, a, g, a0, gl, e3, fun j => (hu j).ne_zero, by rw [hf, Ring.inverse_eq_inv', div_eq_mul_inv, mul_assoc]⟩

end MarkedFacets.ShortPaper
