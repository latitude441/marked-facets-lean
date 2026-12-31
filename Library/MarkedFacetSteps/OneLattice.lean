/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Family.WithMarkedFacets
public import Library.FaceShapes.Unglue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
one_lattice. Take P = Q_(y0) for one y0. That theorem says that e(G) is a FACE; it is a FACET: by (b) for w = P a linear bijection takes the vectors of e(G) to positive multiples of the vectors of G, so the two lists have one rank (`rk_joint`), the rank of the facet G is d, and a face of a d-polytope whose vectors have rank d is a facet. In that theorem the linear bijection goes from w to X_y; its inverse, with the inverse factors, is the one in (b).

=== STATEMENTS
* rk_joint : a linear bijection that takes the vectors of a list to positive multiples of the vectors of a second list keeps the rank
* one_lattice : d >= 4, S a non-empty basic set, X_y, y in S, d-polytopes with the same names and the same faces and with coordinates regular on S, F a set, possibly empty, of pairwise disjoint facets of the X_y, N a natural number. There are a d-polytope P with more than N vertices, an injective map e from the vertices of the facets in F to the vertices of P, and a homeomorphism Theta : M(P) -> S, regular in both directions, such that (a) for G in F the set e(G) is a facet of P and e takes the faces of G to faces of P; (b) for each realization w of P and y = Theta([w]) one linear bijection of R^(d+1) takes (X_(y,a), 1) to a positive multiple of (w_(e(a)), 1) for all vertices a of the facets in F together. Note: As printed. The vectors are (1, x) in R x R^d, not (x, 1) in R^(d+1). The faces of G are the faces of X_y inside G. The names of the vertices are a finite type A.
-/

/-! # Marked facet steps: one lattice

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module MvPolynomial

namespace PL4O

export PT4.G (Real)

open PT4.G PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom IsFacet)

/-- a linear bijection that takes the vectors of a list to positive multiples of the vectors of a second list keeps the rank -/
theorem rk_joint {V A : Type} {E : Type} [AddCommGroup E] [Module ℝ E] {x : V → E} {z : A → E} (T : E ≃ₗ[ℝ] E) {ι : Type} (e : ι → V) (a : ι → A) (c : ι → ℝ) (h : ∀ i, 0 < c i ∧ T (x (e i)) = c i • z (a i)) (Z : Set ι) :
    rk x (e '' Z) = rk z (a '' Z) := by
  have : (Submodule.span ℝ (x '' (e '' Z))).map (T : E →ₗ[ℝ] E) = Submodule.span ℝ (z '' (a '' Z)) := by
    rw [Submodule.map_span]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      show T (x (e i)) ∈ _
      rw [(h i).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have q : z (a i) = (c i)⁻¹ • T (x (e i)) := by rw [(h i).2, smul_smul, inv_mul_cancel₀ (h i).1.ne', one_smul]
      rw [q]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩)
  unfold rk
  rw [← this]
  exact (LinearEquiv.finrank_map_eq T _).symm

/-- In words: d >= 4, S a non-empty basic set, X_y, y in S, d-polytopes with the same names and the same faces and with coordinates regular on S, F a set, possibly empty, of pairwise disjoint facets of the X_y, N a natural number. There are a d-polytope P with more than N vertices, an injective map e from the vertices of the facets in F to the vertices of P, and a homeomorphism Theta : M(P) -> S, regular in both directions, such that (a) for G in F the set e(G) is a facet of P and e takes the faces of G to faces of P; (b) for each realization w of P and y = Theta([w]) one linear bijection of R^(d+1) takes (X_(y,a), 1) to a positive multiple of (w_(e(a)), 1) for all vertices a of the facets in F together.
HAND PROOF. Take P = Q_(y0) for one y0. That theorem says that e(G) is a FACE; it is a FACET: by (b) for w = P a linear bijection takes the vectors of e(G) to positive multiples of the vectors of G, so the two lists have one rank (`rk_joint`), the rank of the facet G is d, and a face of a d-polytope whose vectors have rank d is a facet. In that theorem the linear bijection goes from w to X_y; its inverse, with the inverse factors, is the one in (b).
FIDELITY. As printed. The vectors are (1, x) in R x R^d, not (x, 1) in R^(d+1). The faces of G are the faces of X_y inside G. The names of the vertices are a finite type A. -/
theorem one_lattice (d : ℕ) (hd : 4 ≤ d) (n : ℕ) (S : Set (Fin n → ℝ)) (hS : Basic S) (ne : S.Nonempty) (A : Type) [Finite A] (X : S → A → Fin d → ℝ)
    (Xr : ∀ a k, Reg (Subtype.val : S → Fin n → ℝ) fun y => X y a k) (hX : ∀ y, IsPolytope (X y)) (Xf : ∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z)
    (F : Set (Set A)) (hF : ∀ y, ∀ G ∈ F, IsFacet (X y) G) (dis : ∀ G ∈ F, ∀ G' ∈ F, G ≠ G' → Disjoint G G') (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : {a // ∃ G ∈ F, a ∈ G} → V) (Θ : Cls P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ Function.Injective e ∧ Biregular Θ.toEquiv ∧
      (∀ G ∈ F, IsFacet P (e '' {a | a.1 ∈ G}) ∧ ∀ y, ∀ Z ⊆ G, IsFace (X y) Z → IsFace P (e '' {a | a.1 ∈ Z})) ∧
      ∀ w : Real P, ∃ (T : Eh d ≃ₗ[ℝ] Eh d) (c : {a // ∃ G ∈ F, a ∈ G} → ℝ), ∀ a, 0 < c a ∧ T (hom (X (Θ (cl w))) a.1) = c a • hom w.1 (e a) := by
  have := Fintype.ofFinite A
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨E, H, rfl⟩ := hS
  obtain ⟨V, fV, Q, e, a1, a2, a3, -, -, a6, a7⟩ := PT4.Ef.facetsEveryDim D (by omega) (Fin n) E H ne A X Xr hX (fun y y' Z => by rw [Equiv.coe_refl, Set.image_id]; exact Xf y y' Z) F hF
    (fun G hG G' hG' a h h' => by by_contra q; exact Set.disjoint_left.1 (dis G hG G' hG' q) h h') N
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨Θ, b1, -, b3⟩ := a7 ⟨y0, hy0⟩
  refine ⟨V, fV, Q ⟨y0, hy0⟩, e, Θ, a3 _, a1, a2, b1, fun G hG => ⟨?_, fun y Z hZ h => a6 G hG Z hZ y h _⟩, fun w => ?_⟩
  · refine (PT4.Fd.facet_vf (a3 _) _).2 ⟨(isFace_vf _ _).1 (a6 G hG G subset_rfl ⟨y0, hy0⟩ (hF _ G hG).1 _), ?_⟩
    obtain ⟨T, c, h⟩ := b3 (base (a3 _))
    have q := rk_joint T e Subtype.val c h {a | a.1 ∈ G}
    have q1 : (Subtype.val '' {a : {a // ∃ G ∈ F, a ∈ G} | a.1 ∈ G}) = G := by
      ext a; constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro ha; exact ⟨⟨a, G, hG, ha⟩, ha, rfl⟩
    rw [q1] at q
    exact q.trans ((PT4.Fd.facet_vf (hX _) _).1 (hF _ G hG)).2
  · obtain ⟨T, c, h⟩ := b3 w
    refine ⟨T.symm, fun a => (c a)⁻¹, fun a => ⟨inv_pos.2 (h a).1, ?_⟩⟩
    rw [LinearEquiv.symm_apply_eq, map_smul, (h a).2, smul_smul, inv_mul_cancel₀ (h a).1.ne', one_smul]
    rfl

end PL4O
