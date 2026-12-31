/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallSimplices
public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A face of a (d + 1)-polytope P that is projectively equivalent to a d-polytope spans a hyperplane of the cone space, so it is a facet (`facet_of_shape`). Corollary 1.2 with no marked face gives a (d)-polytope P₀ with shape space S₀. Given P_i with the shape
space S_i, regularly in both directions, Corollary 1.2 in dimension d + i + 1 with one marked face of the type of P_i, the coordinate Θ_i and the map S_{i+1} → S_i gives P_{i+1}. Continue without end.

=== FIDELITY
Paper: Corollary 6.2. The printed text is in `CORRESPONDENCE.md`.
Lean: `tower`. `Stage d S` is a d-polytope with the shape space S, regular in both directions. `IsStep f A B` says that B has a marked facet of the type of A with restriction map f. A finite sequence is the case in which the later maps are identities. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `tower` SAME: infinite sequences; a finite sequence is continued by identity maps.

=== STATEMENTS
`fn_one` `fn_coef` `facet_of_shape` `first_stage` `next_stage` `tower`
-/

open Module
open MarkedFacets.Challenge

namespace MarkedFacets.Marked

/-- the linear functional of an affine form -/
def fn {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)

theorem fn_one {d : ℕ} (b : ℝ) (a x : Fin d → ℝ) : fn b a (1, x) = lf b a x := by simp [fn, lf]

theorem fn_coef {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : fn b a (1, 0) = b ∧ ∀ k, fn b a (0, Pi.single k 1) = a k := by
  refine ⟨by simp [fn], fun k => ?_⟩
  simp [fn, Pi.single_apply]

/-- A face of a `(d + 1)`-polytope with the shape of a `d`-polytope is a facet. -/
theorem facet_of_shape {d : ℕ} {I V : Type} {G : I → Fin d → ℝ} {P : V → Fin (d + 1) → ℝ} {e : I → V} (hG : IsPolytope G) (hP : IsPolytope P) (h : IsFaceWithShape G P e) : IsFacet P (Set.range e) := by
  obtain ⟨-, ⟨b, a, h0, hZ⟩, φ, c, inj, hφ⟩ := h
  -- a functional that vanishes on the face vanishes on the image of `φ`
  have van : ∀ b' a', (∀ i ∈ Set.range e, lf b' a' (P i) = 0) → LinearMap.range φ ≤ LinearMap.ker (fn b' a') := fun b' a' q => by
    rw [LinearMap.range_eq_map, ← PT4Fin.span_of_affine G hG.1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show fn b' a' (φ (1, G i)) = 0
    rw [(hφ i).2, map_smul, fn_one, q _ ⟨i, rfl⟩, smul_zero]
  have rk : finrank ℝ (LinearMap.range φ) = d + 1 := by
    rw [LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_self, finrank_fin_fun, add_comm]
  have tot : finrank ℝ (ℝ × (Fin (d + 1) → ℝ)) = d + 2 := by rw [finrank_prod, finrank_self, finrank_fin_fun]; omega
  have ne : Set.range e ≠ Set.univ := fun q => by
    have : (⊤ : Submodule ℝ (ℝ × (Fin (d + 1) → ℝ))) ≤ LinearMap.range φ := by
      rw [← PT4Fin.span_of_affine P hP.1, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨i, rfl⟩ := Set.eq_univ_iff_forall.1 q v
      refine ⟨(c i)⁻¹ • (1, G i), ?_⟩
      rw [map_smul, (hφ i).2, smul_smul, inv_mul_cancel₀ (hφ i).1.ne', one_smul]
    have := Submodule.finrank_mono this
    rw [finrank_top, rk, tot] at this; omega
  have hZ' : Set.range e = {i | lf b a (P i) = 0} := hZ
  obtain ⟨v, hv⟩ : ∃ v, lf b a (P v) ≠ 0 := by
    by_contra n; push Not at n
    exact ne (by rw [hZ']; ext i; simpa using n i)
  let z0 : ℝ × (Fin (d + 1) → ℝ) := (1, P v)
  have z1 : fn b a z0 ≠ 0 := by rw [fn_one]; exact hv
  have ker : LinearMap.range φ = LinearMap.ker (fn b a) := by
    refine Submodule.eq_of_le_of_finrank_le (van b a fun i hi => by rw [hZ'] at hi; exact hi) ?_
    have := LinearMap.finrank_range_add_finrank_ker (fn b a)
    rw [tot, LinearMap.range_eq_top.2 (LinearMap.surjective fun q => z1 (by rw [q]; rfl)), finrank_top, finrank_self] at this
    rw [rk]; omega
  refine facet_of_multiples h0 hZ' ne fun b' a' q => ?_
  have all : ∀ z, fn b' a' z = (fn b' a' z0 / fn b a z0) * fn b a z := fun z => by
    have : z - (fn b a z / fn b a z0) • z0 ∈ LinearMap.ker (fn b a) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ z1, sub_self]
    rw [← ker] at this
    have := van b' a' q this
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]; ring
  refine ⟨fn b' a' z0 / fn b a z0, ?_, funext fun k => ?_⟩
  · have := all (1, 0); rwa [(fn_coef b' a').1, (fn_coef b a).1] at this
  · have := all (0, Pi.single k 1); rwa [(fn_coef b' a').2, (fn_coef b a).2] at this

/-- One stage of a tower: a `d`-polytope with the shape space `S`, in coordinates that are regular in both directions. -/
structure Stage (d : ℕ) {n : ℕ} (S : Set (Fin n → ℝ)) where
  V : Type
  fin : Fintype V
  P : V → Fin d → ℝ
  poly : IsPolytope P
  Θ : ShapeSpace P ≃ₜ S
  bireg : IsBiregular Θ

/-- The polytope of `B` has a marked facet of the type of the polytope of `A`, and in the coordinates of the two stages the restriction map to this facet is `f`. -/
def IsStep {d d' n n' : ℕ} {S : Set (Fin n → ℝ)} {S' : Set (Fin n' → ℝ)} (f : S' → S) (A : Stage d S) (B : Stage d' S') : Prop :=
  ∃ (e : A.V → B.V) (ρ : ShapeSpace B.P → ShapeSpace A.P), IsFacet B.P (Set.range e) ∧ IsRestrictionMap A.P B.P e ρ ∧ ∀ c, A.Θ (ρ c) = f (B.Θ c)

/-- Each non-empty basic set is the shape space of a polytope of each dimension `d ≥ 4`. -/
theorem first_stage {d n : ℕ} (hd : 4 ≤ d) {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) : Nonempty (Stage d S) := by
  obtain ⟨V, fV, P, -, Θ, -, h1, -, h2, -⟩ := Solution.corollary_1_2 d hd n S hS ne 0 (fun _ => Empty) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  exact ⟨V, fV, P, h1, Θ, h2⟩

theorem next_stage {d n n' : ℕ} (hd : 4 ≤ d) {S : Set (Fin n → ℝ)} {S' : Set (Fin n' → ℝ)} (hS : IsBasic S') (ne : S'.Nonempty) {f : S' → S} (hf : IsRegularMap f) (A : Stage d S) :
    ∃ B : Stage (d + 1) S', IsStep f A B := by
  have := A.fin
  obtain ⟨V, fV, P, e, Θ, res, h1, -, h2, h3⟩ := Solution.corollary_1_2 (d + 1) (by omega) n' S' hS ne 1 (fun _ => A.V) (fun _ => d) (fun _ => A.P) (fun _ => by omega) (fun _ => A.poly) (fun _ => n) (fun _ => S)
    (fun _ => A.Θ) (fun _ => A.bireg) (fun _ => f) (fun _ => hf)
  refine ⟨⟨V, fV, P, h1, Θ, h2⟩, e 0, res 0, ?_, (h3 0).1, (h3 0).2⟩
  obtain ⟨G', hG'⟩ := ((h3 0).1 ⟨P, h1, fun Z => by simp⟩).1
  exact facet_of_shape G'.2.1 h1 hG'

/-- **Towers of polytopes.** Let `S₀ ← S₁ ← S₂ ← …` be a sequence of non-empty basic sets and regular maps. There are polytopes `P₀, P₁, P₂, …`, `P_i` of dimension `d + i`, `d ≥ 4`, such that `P_i` has the shape space
`S_i`, regularly in both directions, the polytope `P_{i+1}` has a marked facet of the type of `P_i`, and the restriction map to this facet is the given map `S_{i+1} → S_i`. -/
theorem tower {d : ℕ} (hd : 4 ≤ d) {n : ℕ → ℕ} (S : ∀ i, Set (Fin (n i) → ℝ)) (hS : ∀ i, IsBasic (S i)) (ne : ∀ i, (S i).Nonempty) (f : ∀ i, S (i + 1) → S i) (hf : ∀ i, IsRegularMap (f i)) :
    ∃ A : ∀ i, Stage (d + i) (S i), ∀ i, IsStep (f i) (A i) (A (i + 1)) := by
  choose st hst using fun i (A : Stage (d + i) (S i)) => next_stage (by omega : 4 ≤ d + i) (hS (i + 1)) (ne (i + 1)) (hf i) A
  exact ⟨fun i => Nat.rec (motive := fun i => Stage (d + i) (S i)) (first_stage hd (hS 0) (ne 0)).some st i, fun i => hst i _⟩

end MarkedFacets.Marked
