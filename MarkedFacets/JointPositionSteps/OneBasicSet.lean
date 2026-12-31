/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SemialgProj.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A semialgebraic set over ℚ is the image of one basic set under a regular map.

`union_proj`. Let B_0, ..., B_(m-1) be basic sets. Take one more coordinate t, and let L_i = t - i and q_i the product of the L_k with k ≠ i. At t = i the number q_i is not 0, and q_k = 0 for k ≠ i. The equations ∏ L_i = 0 and f q_i = 0, for the equations f = 0 of B_i, and the inequalities
g q_i² + L_i² > 0, for the inequalities g > 0 of B_i, define a basic set T. At a point of T the coordinate t is one of the numbers 0, ..., m - 1, say i; then the conditions for i say that the other coordinates are a point of B_i. The conditions for k ≠ i hold there, because q_k = 0 and L_k ≠ 0. So the
union of the B_i is the projection of T.

`sa_iff_reg`. The projection is a regular map. For the converse the image of a basic set under a regular map is semialgebraic by the projection theorem (`range_reg`).

=== STATEMENTS
`union_proj`, `SemiAlg.proj`: the projection with one more coordinate. `sa_iff_reg`: a set is not empty and semialgebraic over ℚ if and only if it is the image of a non-empty basic set under a regular map.

=== FIDELITY
All polynomials have rational coefficients. No published theorem is a hypothesis.
-/

open MvPolynomial

namespace PT4.Sa

open PT4.G (Basic Reg)

variable {ν μ : Type}

/-- finitely many basic sets, one more coordinate -/
theorem union_proj {m : ℕ} (B : Fin m → Set (ν → ℝ)) (hB : ∀ i, Basic (B i)) : ∃ T : Set (Option ν → ℝ), Basic T ∧ (⋃ i, B i) = (fun x i => x (some i)) '' T := by
  classical
  choose E P hEP using hB
  let t : MvPolynomial (Option ν) ℚ := X none
  let L : Fin m → MvPolynomial (Option ν) ℚ := fun i => t - C ((i : ℕ) : ℚ)
  let q : Fin m → MvPolynomial (Option ν) ℚ := fun i => ∏ k ∈ Finset.univ.erase i, L k
  let up : MvPolynomial ν ℚ → MvPolynomial (Option ν) ℚ := rename some
  have eL : ∀ (x : Option ν → ℝ) i, aeval x (L i) = x none - (i : ℕ) := fun x i => by simp [L, t]
  have eU : ∀ (x : Option ν → ℝ) f, aeval x (up f) = aeval (fun i => x (some i)) f := fun x f => by simp only [up, aeval_rename]; rfl
  have q0 : ∀ (x : Option ν → ℝ) (i k : Fin m), k ≠ i → x none = (k : ℕ) → aeval x (q i) = 0 := fun x i k hk h => by
    simp only [q, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by rw [eL, h, sub_self])
  have q1 : ∀ (x : Option ν → ℝ) (i : Fin m), x none = (i : ℕ) → aeval x (q i) ≠ 0 := fun x i h => by
    simp only [q, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    rw [eL, h, sub_ne_zero]
    exact fun h' => (Finset.mem_erase.1 hk).1 (Fin.ext (by exact_mod_cast h'.symm))
  refine ⟨_, ⟨insert (∏ i, L i) (Finset.univ.biUnion fun i => (E i).image fun f => up f * q i), Finset.univ.biUnion fun i => (P i).image fun g => up g * q i ^ 2 + L i ^ 2, rfl⟩, ?_⟩
  have key : ∀ (x : Option ν → ℝ) (i : Fin m), x none = (i : ℕ) →
      (((∀ f ∈ insert (∏ i, L i) (Finset.univ.biUnion fun i => (E i).image fun f => up f * q i), aeval x f = 0) ∧
        ∀ g ∈ Finset.univ.biUnion fun i => (P i).image fun g => up g * q i ^ 2 + L i ^ 2, 0 < aeval x g) ↔ (fun j => x (some j)) ∈ B i) := fun x i hx => by
    rw [hEP i]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · have := h1 (up f * q i) (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hf⟩))
        rw [map_mul, eU] at this
        exact (mul_eq_zero.1 this).resolve_right (q1 x i hx)
      · have := h2 (up g * q i ^ 2 + L i ^ 2) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨g, hg, rfl⟩⟩)
        rw [map_add, map_mul, map_pow, map_pow, eU, eL, hx, sub_self, zero_pow two_ne_zero, add_zero] at this
        exact pos_of_mul_pos_left this (sq_nonneg _)
    · rintro ⟨h1, h2⟩
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_insert.1 hf with rfl | hf
        · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eL, hx, sub_self])
        · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hf
          obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hk
          rw [map_mul]
          by_cases e : i = k
          · subst e; rw [eU, h1 f hf', zero_mul]
          · rw [q0 x k i e hx, mul_zero]
      · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hg
        obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hk
        rw [map_add, map_mul, map_pow, map_pow, eL]
        by_cases e : i = k
        · subst e
          rw [eU, hx, sub_self, zero_pow two_ne_zero, add_zero]
          exact mul_pos (h2 g hg') (sq_pos_of_ne_zero (q1 x i hx))
        · rw [q0 x k i e hx, hx, zero_pow two_ne_zero, mul_zero, zero_add]
          refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 fun h' => e (Fin.ext (by exact_mod_cast h')))))
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨fun o => o.elim ((i : ℕ) : ℝ) x, (key _ i rfl).2 hi, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h0 := hy.1 (∏ i, L i) (Finset.mem_insert_self _ _)
    rw [map_prod] at h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [eL, sub_eq_zero] at hi
    exact ⟨i, (key y i hi).1 hy⟩

/-- a semialgebraic set is the projection of one basic set with one more coordinate -/
theorem SemiAlg.proj {S : Set (ν → ℝ)} (h : SemiAlg S) : ∃ T : Set (Option ν → ℝ), Basic T ∧ S = (fun x i => x (some i)) '' T := by
  obtain ⟨F, hF, hB, rfl⟩ := h
  obtain ⟨m, f, -, rfl⟩ := hF.fin_param
  rw [Set.sUnion_range]
  exact union_proj f fun i => hB _ ⟨i, rfl⟩

/-- a coordinate is regular -/
theorem reg_coord {S : Set (μ → ℝ)} (i : μ) : Reg (Subtype.val : S → μ → ℝ) fun y => y.1 i := ⟨X i, 1, fun y => by simp⟩

/-- non-empty and semialgebraic over ℚ = image of a non-empty basic set under a regular map over ℚ -/
theorem sa_iff_reg [Finite ν] {S : Set (ν → ℝ)} : (S.Nonempty ∧ SemiAlg S) ↔
    ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)) (G : T → ν → ℝ), Basic T ∧ T.Nonempty ∧ (∀ i, Reg (Subtype.val : T → κ → ℝ) fun y => G y i) ∧ S = Set.range G := by
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨T, hT, rfl⟩ := h.proj
    refine ⟨Option ν, inferInstance, T, fun y i => y.1 (some i), hT, h0.of_image, fun i => reg_coord (some i), ?_⟩
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨κ, _, T, G, hT, ⟨y, hy⟩, hG, rfl⟩
    exact ⟨⟨_, ⟨y, hy⟩, rfl⟩, range_reg (Basic.sa hT) G hG⟩

end PT4.Sa
