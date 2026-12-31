/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import MarkedFacets.NormalizedMatrix
public import Library.AllDims.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The set S of the real zeros of I is a basic set, because I has finitely many generators. By Corollary 1.2 without marked faces there are P and Θ, regular in both directions. The normalized slack matrix N(w) is regular in w and it is constant on classes, and each class over N has a realization that is regular in N (`PT4.GConv.classes`, Section 3). So y ↦ N is a bijection of S and the set
of the normalized slack matrices that is regular in both directions. A regular function of regular functions is regular. So the pull-back by this bijection and the pull-back by its inverse map regular functions to regular functions. They are inverse to each other, and they respect sums, products and rational constants.

=== FIDELITY
Printed in version 1 of the paper (Section 13; version 2 has Theorem J in its place, and its Question 13.4 is another one): "Let A_P be the ring of polynomials with rational coefficients in the entries of the slack matrix of a d-polytope P, normalized as in Section 3, modulo the minors of size d+2, where all elements without a zero on M(P) are inverted. Question 13.4. Let I be an ideal of ℚ[x_1,…,x_n] with a non-empty set S of real zeros. Is there a 4-polytope P for which A_P is isomorphic to
ℚ[x_1,…,x_n]/I with all elements without a zero on S inverted? If each ring is replaced by its ring of functions on the real points, Theorem A gives such a P."
Lean: `function_rings`, for each d ≥ 4. The ring of functions on the real points is `functionRing`: the functions p/q on the set, q without a zero on it. For the ideal the set is S = `realZeros I`; for A_P it is the set `NF P T` of the normalized slack matrices of the library (0 at the incidences, positive elsewhere, 1 on the spanning forest T, rank ≤ d+1). The isomorphism is one of
algebras over ℚ, it exists for each T, and it is the pull-back by Θ. `function_rings_basic` is the same for each non-empty basic set S. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `function_rings` STRONGER than the sentence after Question 13.4: for each d ≥ 4 and each spanning forest. `function_rings_basic` is a step.

=== STATEMENTS
`mem_functionRing` `regular_comp` `realZeros_basic` `function_rings_basic` `function_rings`
-/

open MvPolynomial
open MarkedFacets.Challenge MarkedFacets.Solution
open PT4.GConv
open PT4.G (Reg)

namespace MarkedFacets.Marked

/-- **The ring of functions on the real points of `S`**: the functions `p/q` on `S`, where `p` and `q` are polynomials with rational coefficients and `q` has no zero on `S`, with the operations of functions. -/
def functionRing {ν : Type} (S : Set (ν → ℝ)) : Subalgebra ℚ (S → ℝ) where
  carrier := {f | IsRegularOn S f}
  mul_mem' := by
    rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * p', q * q', fun x => ⟨?_, ?_⟩⟩
    · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
    · rw [map_mul, map_mul, Pi.mul_apply, (h x).2, (h' x).2, div_mul_div_comm]
  add_mem' := by
    rintro f g ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * q' + q * p', q * q', fun x => ⟨?_, ?_⟩⟩
    · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
    · rw [map_add, map_mul, map_mul, map_mul, Pi.add_apply, (h x).2, (h' x).2, div_add_div _ _ (h x).1 (h' x).1]
  algebraMap_mem' c := ⟨C c, 1, fun x => ⟨by simp, by simp⟩⟩

theorem mem_functionRing {ν : Type} {S : Set (ν → ℝ)} {f : S → ℝ} : f ∈ functionRing S ↔ ∃ p q : MvPolynomial ν ℚ, ∀ x : S, aeval x.1 q ≠ 0 ∧ f x = aeval x.1 p / aeval x.1 q := Iff.rfl

/-- a regular function of regular functions is regular -/
theorem regular_comp {X ν μ : Type} {co : X → ν → ℝ} {T : Set (μ → ℝ)} {φ : X → T} (hφ : ∀ k, IsRegular co fun x => (φ x).1 k) {f : T → ℝ} (hf : IsRegularOn T f) : IsRegular co fun x => f (φ x) :=
  PT4.G.Reg.comp' (co' := (Subtype.val : T → μ → ℝ)) (m := φ) hφ hf

/-- The pull-back by a map that is regular in both directions is an isomorphism of the rings of functions. -/
noncomputable def pullRing {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (e : S ≃ T) (h : IsRegularMap e) (h' : IsRegularMap e.symm) : functionRing T ≃ₐ[ℚ] functionRing S where
  toFun f := ⟨fun x => f.1 (e x), regular_comp h f.2⟩
  invFun f := ⟨fun x => f.1 (e.symm x), regular_comp h' f.2⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.1 (e.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.1 (e.symm_apply_apply x))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- the set of the real zeros of an ideal -/
def realZeros {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) : Set (Fin n → ℝ) := {x | ∀ p ∈ I, aeval x p = 0}

theorem realZeros_basic {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) : IsBasic (realZeros I) := by
  obtain ⟨E, hE⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance I
  refine ⟨E, ∅, Set.ext fun x => ⟨fun h => ⟨fun f hf => h f (hE ▸ Ideal.subset_span hf), by simp⟩, fun h p hp => ?_⟩⟩
  have : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ) := by
    rw [← hE]; exact Ideal.span_le.2 fun f hf => h.1 f hf
  exact this hp

/-- **The sentence after Question 13.4, for basic sets.** For each non-empty basic set `S` and each `d ≥ 4` there is a `d`-polytope `P` such that the ring of functions on `S` is isomorphic to the ring of functions of the normalized slack matrices of `P`, for each spanning forest `T`. The isomorphism is
the pull-back by the homeomorphism `Θ : M(P) → S`: the function `f` on `S` goes to the function `N ↦ f(Θ[w])`, where `N` is the normalized slack matrix of `w`. -/
theorem function_rings_basic {d n : ℕ} (hd : 4 ≤ d) {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S), IsPolytope P ∧ IsBiregular Θ ∧ (∃ T, SpanForest T (graph P)) ∧
      ∀ T, SpanForest T (graph P) → ∃ φ : functionRing S ≃ₐ[ℚ] functionRing (NF P T), ∀ (f : functionRing S) (w : Realization P) (N : NF P T), IsSlack w.1 N.1 → (φ f).1 N = f.1 (Θ (classOf w)) := by
  obtain ⟨V, fV, P, -, Θ, -, hP, -, hΘ, -⟩ := corollary_1_2 d hd n S hS ne 0 (fun _ => Fin 0) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) fun j => j.elim0
  refine ⟨V, fV, P, Θ, hP, hΘ, exists_forest _, fun T hT => ?_⟩
  obtain ⟨z, hz⟩ := PT4.GConv.whole hP
  obtain ⟨Λ, h1, -, -, -, h5⟩ := classes hP hT hz
  obtain ⟨W, W1, W2⟩ := h5.2
  obtain ⟨W', W1', W2'⟩ := hΘ.2
  let e : NF P T ≃ S := Λ.symm.trans Θ.toEquiv
  have e1 : ∀ N, e N = Θ (classOf (W N)) := fun N => congrArg Θ (W1 N).symm
  have e2 : ∀ y, e.symm y = Λ (classOf (W' y)) := fun y => congrArg Λ (W1' y).symm
  have he : IsRegularMap e := fun k => by
    rw [show (fun x => (e x).1 k) = fun N => (Θ (classOf (W N))).1 k from funext fun N => by rw [e1]]
    exact PT4.G.Reg.comp' (co' := fun (w : Realization P) (q : V × Fin d) => w.1 q.1 q.2) (m := W) (fun q => W2 q.1 q.2) (hΘ.1 k)
  have he' : IsRegularMap e.symm := fun k => by
    rw [show (fun x => (e.symm x).1 k) = fun N => (Λ (classOf (W' N))).1 k from funext fun N => by rw [e2]]
    exact PT4.G.Reg.comp' (co' := fun (w : Realization P) (q : V × Fin d) => w.1 q.1 q.2) (m := W') (fun q => W2' q.1 q.2) (h5.1 k)
  refine ⟨pullRing e he he', fun f w N h => ?_⟩
  show f.1 (Θ (Λ.symm N)) = _
  rw [← (h1 w N).2 h, Equiv.symm_apply_apply]; rfl

/-- **The sentence after Question 13.4.** Let `I` be an ideal of `ℚ[x_1, …, x_n]` with a non-empty set `S` of real zeros, and `d ≥ 4`. There is a `d`-polytope `P` such that the ring of functions on `S` is isomorphic to the ring of functions on the set of the normalized slack matrices of `P`. -/
theorem function_rings {d n : ℕ} (hd : 4 ≤ d) (I : Ideal (MvPolynomial (Fin n) ℚ)) (ne : (realZeros I).Nonempty) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ realZeros I), IsPolytope P ∧ IsBiregular Θ ∧ (∃ T, SpanForest T (graph P)) ∧
      ∀ T, SpanForest T (graph P) → ∃ φ : functionRing (realZeros I) ≃ₐ[ℚ] functionRing (NF P T),
        ∀ (f : functionRing (realZeros I)) (w : Realization P) (N : NF P T), IsSlack w.1 N.1 → (φ f).1 N = f.1 (Θ (classOf w)) :=
  function_rings_basic hd (realZeros_basic I) ne

end MarkedFacets.Marked
