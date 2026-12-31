/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Towers
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Take the d-polytope P of Theorem A with M(P) = S. Rows: the vertices. Columns: the facets. Places: the pairs (vertex, facet) that are not incident. T: a spanning forest of the graph of these places. A matrix M that is 0 outside the places, positive at the places and of rank at most d + 1 is a
slack matrix of a realization w of P (`real_of`). A scaling of the rows and the columns by positive numbers gives 1 at the places of T (`nrm_mem`); the scaled matrix is a slack matrix of w too, and w has only one slack matrix with 1 on T (`slack_unique`). So each scaling class has exactly one
normalized matrix, and the class of w ↦ the normalized slack matrix of w is a homeomorphism from M(P) onto the set of the normalized matrices, regular in both directions (`classes`). The rank of a matrix of the pattern is at least d + 1 (`pat_dim`). Compose with M(P) = S; regular functions can be composed.

=== FIDELITY
Paper: Corollary 3.1. The printed text is in `CORRESPONDENCE.md`.
Lean: `matrix_universality`. Places are pairs (row, column) of two finite sets. `Normalized r E T` is the set of the printed matrices, as points of `ℝ^(m × k)`. `IsScaling M N`: N is M with positive factors of the rows and the columns. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `matrix_universality` SAME.

=== STATEMENTS
`regular_comp'` `Normalized` `IsScaling` `matrix_universality`

Reader, against the printed text: `matrix_universality` SAME: p and q are the numbers of the rows and columns.
-/

open Module
open MarkedFacets.Challenge

namespace MarkedFacets.Marked

section
open MvPolynomial
variable {X ν : Type} {co : X → ν → ℝ}

/-- A polynomial in regular functions is regular. -/
theorem regular_subst' {μ : Type} {G : X → μ → ℝ} (hG : ∀ k, IsRegular co fun x => G x k) (p : MvPolynomial μ ℚ) : IsRegular co fun x => aeval (G x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 1, fun x => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    refine ⟨a * b' + a' * b, b * b', fun x => ?_⟩
    obtain ⟨n, e⟩ := h x
    obtain ⟨n', e'⟩ := h' x
    refine ⟨by rw [map_mul]; exact mul_ne_zero n n', ?_⟩
    simp only [map_add, map_mul] at e e' ⊢
    rw [e, e']; field_simp
  | mul_X p i hp =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hG i
    refine ⟨a * a', b * b', fun x => ?_⟩
    obtain ⟨n, e⟩ := h x
    obtain ⟨n', e'⟩ := h' x
    refine ⟨by rw [map_mul]; exact mul_ne_zero n n', ?_⟩
    simp only [map_mul, aeval_X] at e e' ⊢
    rw [e, e']; field_simp

/-- Compositions of regular functions are regular. -/
theorem regular_comp' {Y μ : Type} {co' : Y → μ → ℝ} {F : X → Y} (hF : ∀ k, IsRegular co fun x => co' (F x) k) {u : Y → ℝ} (hu : IsRegular co' u) : IsRegular co fun x => u (F x) := by
  obtain ⟨p, q, h⟩ := hu
  obtain ⟨a, b, e⟩ := regular_subst' hF p
  obtain ⟨a', b', e'⟩ := regular_subst' hF q
  refine ⟨a * b', b * a', fun x => ?_⟩
  obtain ⟨n, e⟩ := e x
  obtain ⟨n', e'⟩ := e' x
  obtain ⟨n0, e0⟩ := h (F x)
  beta_reduce at e e' ⊢
  have m : aeval (co x) a' ≠ 0 := fun t => n0 (by rw [e', t, zero_div])
  refine ⟨by rw [map_mul]; exact mul_ne_zero n m, ?_⟩
  rw [e0, map_mul, map_mul]
  rw [e, e']; field_simp

end

/-- The matrices of rank `r` that are `0` outside the set `E` of places, positive on `E` and `1` on `T`. A place is a pair (row, column). -/
def Normalized {m k : Type} [Fintype k] (r : ℕ) (E T : Set (m × k)) : Set (m × k → ℝ) :=
  {M | (∀ p, p ∉ E → M p = 0) ∧ (∀ p ∈ E, 0 < M p) ∧ (Matrix.of fun i j => M (i, j)).rank = r ∧ ∀ p ∈ T, M p = 1}

/-- `N` is obtained from `M` by positive factors of the rows and the columns. -/
def IsScaling {m k : Type} (M N : m × k → ℝ) : Prop := ∃ (a : m → ℝ) (b : k → ℝ), (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ ∀ i j, N (i, j) = a i * M (i, j) * b j

open PT4.GConv in
/-- **Matrices.** Let `d ≥ 4` and let `S` be a non-empty basic set. There are a set `E` of places in a matrix and a subset `T` of `E` such that the matrices of rank `d + 1` that are `0` outside `E`, positive on `E` and `1` on `T`
form a set that is homeomorphic to `S`, by a map that is regular in both directions. Each matrix of rank at most `d + 1` that is `0` outside `E` and positive on `E` has exactly one scaling in this set. -/
theorem matrix_universality {d n : ℕ} (hd : 4 ≤ d) {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) :
    ∃ (m k : Type) (_ : Fintype m) (_ : Fintype k) (E T : Set (m × k)) (Θ : Normalized (d + 1) E T ≃ₜ S), T ⊆ E ∧ IsRegularMap Θ ∧ IsRegularMap Θ.symm ∧
      ∀ M : m × k → ℝ, (∀ p, p ∉ E → M p = 0) → (∀ p ∈ E, 0 < M p) → (Matrix.of fun i j => M (i, j)).rank ≤ d + 1 → ∃! N, N ∈ Normalized (d + 1) E T ∧ IsScaling M N := by
  classical
  obtain ⟨V, fV, P, hP, Θ, rΘ, W, W1, W2⟩ := first_stage hd hS ne
  have hP' : PU6.IsPolytope P := hP
  let fF : Fintype (Fac P) := inferInstance
  obtain ⟨F, hF⟩ := exists_forest (graph P)
  obtain ⟨z, hz⟩ := PT4.GConv.whole hP'
  obtain ⟨Φ, -, -, -, ⟨c1, c2⟩, r1, U, U1, U2⟩ := classes hP' hF hz
  let E : Set (V × Fac P) := {p | p.1 ∉ p.2.1}
  let T : Set (V × Fac P) := {p | F.Adj (.inl p.1) (.inr p.2)}
  have rk : ∀ M : V × Fac P → ℝ, (Matrix.of fun i Z => M (i, Z)).rank = finrank ℝ (R M) := fun M => by convert rank_R M
  have pos : ∀ M : V × Fac P → ℝ, (∀ p, p ∉ E → M p = 0) → (∀ p ∈ E, 0 < M p) → Pos P M := fun M h h' => ⟨fun i Z hi => h (i, Z) fun q => q hi, fun i Z hi => h' (i, Z) hi⟩
  have eq : NF P F = Normalized (d + 1) E T := by
    ext M
    constructor
    · intro h
      exact ⟨fun p hp => h.1.zero _ _ (not_not.1 hp), fun p hp => h.1.pos _ _ hp, by rw [rk]; exact pat_dim hP' h.1 (NF.dim h), fun p hp => h.2.2 _ _ hp⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨pos M h1 h2, ?_, fun i Z hi => h4 (i, Z) hi⟩
      have e := rk M
      rw [h3] at e
      rw [rank_R]; exact e.ge
  let Φ' : ShapeSpace P ≃ₜ NF P F := { toEquiv := Φ, continuous_toFun := c1, continuous_invFun := c2 }
  let Ψ : Normalized (d + 1) E T ≃ₜ S := (Homeomorph.setCongr eq.symm).trans (Φ'.symm.trans Θ)
  refine ⟨V, Fac P, fV, fF, E, T, Ψ, fun p hp => (graph_adj p.1 p.2).1 (hF.1 hp), fun j => ?_, fun p => ?_, fun M h1 h2 h3 => ?_⟩
  · -- forward: the matrix gives a realization, the realization gives the point
    let U' : Normalized (d + 1) E T → Realization P := fun M => U ⟨M.1, eq.symm.subset M.2⟩
    have hU : ∀ M, Ψ M = Θ (classOf (U' M)) := fun M => congrArg Θ (U1 ⟨M.1, eq.symm.subset M.2⟩).symm
    have reg : ∀ q : V × Fin d, IsRegular (Subtype.val : Normalized (d + 1) E T → V × Fac P → ℝ) fun M => (U' M).1 q.1 q.2 := fun q => by
      obtain ⟨a, b, h⟩ := U2 q.1 q.2
      exact ⟨a, b, fun M => h ⟨M.1, eq.symm.subset M.2⟩⟩
    have := regular_comp' (F := U') (co' := fun (w : Realization P) (q : V × Fin d) => w.1 q.1 q.2) reg (rΘ j)
    obtain ⟨a, b, h⟩ := this
    exact ⟨a, b, fun M => ⟨(h M).1, (congrArg (fun q : S => q.1 j) (hU M)).trans (h M).2⟩⟩
  · -- backward: the point gives a realization, the realization gives the matrix
    have hW : ∀ y, (Ψ.symm y).1 = (Φ (classOf (W y))).1 := fun y => by rw [W1]; rfl
    have := regular_comp' (F := W) (co := (Subtype.val : S → Fin n → ℝ)) (co' := fun (w : Realization P) (q : V × Fin d) => w.1 q.1 q.2) (fun q => W2 q.1 q.2) (r1 p)
    obtain ⟨a, b, h⟩ := this
    exact ⟨a, b, fun y => ⟨(h y).1, (congrFun (hW y) p).trans (h y).2⟩⟩
  · have hM := pos M h1 h2
    rw [rk] at h3
    obtain ⟨w1, w2, w3⟩ := real_of hP' hz hM h3
    let w : PT4.G.Real P := ⟨_, w1, w2⟩
    obtain ⟨q, hq⟩ := exists_expo hF.2.1
    have hN := nrm_mem hF.1 hq hM w3
    refine ⟨nrm q M, ⟨eq.subset hN, fun i => mon M (q (.inl i)), fun Z => mon M (-q (.inr Z)), fun i => mon_pos hM _, fun Z => mon_pos hM _, fun i Z => rfl⟩, ?_⟩
    rintro N ⟨hN', a, b, ha, hb, e⟩
    have hN'' : N ∈ NF P F := eq.symm.subset hN'
    obtain ⟨κ, α, hκ, s⟩ := w3
    refine slack_unique hF w hN''.1 hN.1 ⟨fun i => a i * κ i, fun Z => b Z • α Z, fun i => mul_pos (ha i) (hκ i), fun i Z => ?_⟩ (nrm_slack hM ⟨κ, α, hκ, s⟩ q) hN''.2.2 hN.2.2
    rw [e, s, LinearMap.smul_apply, smul_eq_mul]; ring

end MarkedFacets.Marked
