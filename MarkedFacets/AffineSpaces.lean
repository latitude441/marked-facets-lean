/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SmallSimplices
public import Library.Universal.Imp
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let W(y) be a realization in the class y, with coordinates that are regular in y, and let c(y) be the centroid of its vertices. Let w be a realization in the class y. A projective map T with T(1, W(y)_a) = c_a (1, w_a), c_a > 0, has the first coordinate
T(1, p)₁ = K (1 + (p - c(y))·x) with K > 0 and one x in ℝ^d. Claim: x depends only on w, and continuously. By hypothesis d + 2 named vertices form a projective frame in each realization, so the ratios of the c_a at these vertices are ratios of
barycentric coordinates in the two frames, and d + 1 of the values fix the first coordinate of T up to a factor (`form_spec`). An affine map does not change the first coordinate, so x is a function of the affine class. If two realizations of one class have the same
x, the two maps T, T' have proportional first coordinates, and T' T⁻¹ is an affine map. The points x that occur are those with 1 + (W(y)_a - c(y))·x > 0 for each a. Let ρ_y(x) be the maximum of -(W(y)_a - c(y))·x over a. It is ≥ 0, because the vectors have the sum 0,
it is continuous in (y, x), and ρ_y(tx) = t ρ_y(x) for t ≥ 0. The condition is ρ_y(x) < 1. The map x ↦ x/(1 - ρ_y(x)) is a homeomorphism of this set onto ℝ^d with the inverse z ↦ z/(1 + ρ_y(z)), jointly with y. This gives the homeomorphism to S × ℝ^d.
For the second theorem apply Theorem D to the constant family with small simplices at the points 0, e_1, …, e_d, e_1 + … + e_d as marked facets. These d + 2 points form a projective frame, and projective maps keep frames.

=== FIDELITY
Paper: Corollary 7.1. The printed text is in `CORRESPONDENCE.md`.
Lean: `affine_universality`; `AffineSpace P` is the space of the realizations up to affine bijections of ℝ^d that keep the names, with the quotient topology; Ψ commutes with the maps to S. Θ is regular in both directions; Ψ is only a homeomorphism.
`affine_space_product` is the general statement for a polytope with a continuous choice of realizations and d + 2 named vertices that form a frame in every realization. Without a frame the statement is false: a simplex has one affine class. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `affine_universality` SAME. `affine_space_product` is a step of the proof and no printed statement.

=== STATEMENTS
`JJ_one` `bet_eq` `bet_spec` `NN_spec` `MM_NN` `bet_move` `frame_move` `form_spec` `hv_cont` `inv_cont` `MM_cont` `bet_cont` `form_cont` `sum_cen` `rho_nonneg` `rho_smul` `rho_lt` `cen_cont` `rho_cont` `shear_one` `image_iso` `image_ok` `lift1_one` `affine_same_class` `affine_of_height` `hv_split` `fst_cen` `xx_spec` `xx_unique` `xx_rho` `xx_cont` `affine_space_product` `fp_last` `fp_zero` `fp_succ` `fa_last` `fa_zero` `fa_succ` `fa_ne` `fa_pos` `frame_fp` `affine_universality`
-/

open Module Matrix Topology
open MarkedFacets.Challenge MarkedFacets.Solution

namespace MarkedFacets.Marked

variable {d : ℕ}

/-- The realizations of `v` up to affine bijections of `ℝ^d` that keep the names, with the quotient topology. -/
def AffineSpace {V : Type} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a)

instance {V : Type} (v : V → Fin d → ℝ) : TopologicalSpace (AffineSpace v) :=
  inferInstanceAs (TopologicalSpace (Quot fun w w' : Realization v => ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a)))

/-- The affine class of a realization. -/
def affineClassOf {V : Type} {v : V → Fin d → ℝ} (w : Realization v) : AffineSpace v := Quot.mk _ w

/-! ### Frames -/

/-- the vector `(1, x)` as a list -/
def hv (x : Fin d → ℝ) : Fin (d + 1) → ℝ := vecCons 1 x

def MM (u : Fin (d + 2) → Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i => hv (u i.castSucc)

/-- the coordinates of the last vector in the basis of the others -/
noncomputable def bet (u : Fin (d + 2) → Fin d → ℝ) : Fin (d + 1) → ℝ := hv (u (Fin.last _)) ᵥ* (MM u)⁻¹

/-- `d + 2` points, `d + 1` of them affinely independent, and the last one with all barycentric coordinates non-zero -/
def Frame (u : Fin (d + 2) → Fin d → ℝ) : Prop := IsUnit (MM u).det ∧ ∀ i, bet u i ≠ 0

/-- the list of a vector of `ℝ × ℝ^d` -/
noncomputable def JJ (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := Fin.consLinearEquiv ℝ fun _ : Fin (d + 1) => ℝ

theorem JJ_one (x : Fin d → ℝ) : JJ d (1, x) = hv x := rfl

theorem bet_eq {u : Fin (d + 2) → Fin d → ℝ} (h : IsUnit (MM u).det) {α : Fin (d + 1) → ℝ} (e : hv (u (Fin.last _)) = α ᵥ* MM u) : bet u = α := by
  rw [bet, e, vecMul_vecMul, mul_nonsing_inv _ h, vecMul_one]

theorem bet_spec {u : Fin (d + 2) → Fin d → ℝ} (h : IsUnit (MM u).det) : hv (u (Fin.last _)) = bet u ᵥ* MM u := by
  rw [bet, vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]

/-- the matrix of a linear map that acts on rows -/
noncomputable def NN (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (LinearMap.toMatrix' ((JJ d).toLinearMap ∘ₗ T ∘ₗ (JJ d).symm.toLinearMap))ᵀ

theorem NN_spec (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (x : Fin d → ℝ) : hv x ᵥ* NN T = JJ d (T (1, x)) := by
  rw [NN, vecMul_transpose, LinearMap.toMatrix'_mulVec, ← JJ_one]; simp

theorem MM_NN {u u' : Fin (d + 2) → Fin d → ℝ} {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : Fin (d + 2) → ℝ} (h : ∀ i, T (1, u i) = c i • ((1, u' i) : ℝ × (Fin d → ℝ))) :
    MM u * NN T = diagonal (fun i : Fin (d + 1) => c i.castSucc) * MM u' := by
  ext i j
  rw [diagonal_mul]
  have := congrFun (NN_spec T (u i.castSucc)) j
  rw [h, map_smul, JJ_one] at this
  exact this

theorem bet_move {u u' : Fin (d + 2) → Fin d → ℝ} {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : Fin (d + 2) → ℝ} (h : ∀ i, T (1, u i) = c i • ((1, u' i) : ℝ × (Fin d → ℝ)))
    (c0 : c (Fin.last _) ≠ 0) (hu : IsUnit (MM u).det) (hu' : IsUnit (MM u').det) (i : Fin (d + 1)) : bet u' i = (c (Fin.last _))⁻¹ * (bet u i * c i.castSucc) := by
  refine congrFun (bet_eq (α := fun i => (c (Fin.last _))⁻¹ * (bet u i * c i.castSucc)) hu' ?_) i
  have e := NN_spec T (u (Fin.last _))
  rw [h, map_smul, JJ_one, bet_spec hu, vecMul_vecMul, MM_NN h, ← vecMul_vecMul] at e
  have : hv (u' (Fin.last _)) = (c (Fin.last _))⁻¹ • c (Fin.last _) • hv (u' (Fin.last _)) := by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [this, ← e, ← smul_vecMul]
  congr 1; funext j; simp [vecMul_diagonal]

theorem frame_move {u u' : Fin (d + 2) → Fin d → ℝ} (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) {c : Fin (d + 2) → ℝ} (h : ∀ i, T (1, u i) = c i • ((1, u' i) : ℝ × (Fin d → ℝ)))
    (c0 : ∀ i, c i ≠ 0) (hu : Frame u) : Frame u' := by
  have n : IsUnit (NN (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))).det := by
    rw [NN, det_transpose, LinearMap.det_toMatrix']
    exact LinearEquiv.isUnit_det' ((JJ d).symm.trans (T.trans (JJ d)))
  have e := congrArg det (MM_NN (T := (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))) h)
  rw [det_mul, det_mul] at e
  have hu' : IsUnit (MM u').det := isUnit_of_mul_isUnit_right (e ▸ hu.1.mul n)
  refine ⟨hu', fun i => ?_⟩
  rw [bet_move (T := (T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))) h (c0 _) hu.1 hu' i]
  exact mul_ne_zero (inv_ne_zero (c0 _)) (mul_ne_zero (hu.2 i) (c0 _))

/-- the first coordinate of the projective map from the frame `u` to the frame `u'`, up to a positive factor -/
noncomputable def form (u u' : Fin (d + 2) → Fin d → ℝ) : Fin (d + 1) → ℝ := (MM u)⁻¹ *ᵥ fun i => bet u' i / bet u i

theorem form_spec {u u' : Fin (d + 2) → Fin d → ℝ} (hu : Frame u) (hu' : Frame u') {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : Fin (d + 2) → ℝ}
    (h : ∀ i, T (1, u i) = c i • ((1, u' i) : ℝ × (Fin d → ℝ))) (c0 : c (Fin.last _) ≠ 0) (p : Fin d → ℝ) : (T (1, p)).1 = c (Fin.last _) * (form u u' ⬝ᵥ hv p) := by
  let ψ : Fin (d + 1) → ℝ := fun j => NN T j 0
  have e1 : ∀ p, hv p ⬝ᵥ ψ = (T (1, p)).1 := fun p => congrFun (NN_spec T p) 0
  have e2 : MM u *ᵥ ψ = c (Fin.last _) • fun i => bet u' i / bet u i := by
    funext i
    show hv (u i.castSucc) ⬝ᵥ ψ = c (Fin.last _) * (bet u' i / bet u i)
    rw [e1, h, bet_move h c0 hu.1 hu'.1 i]
    have := hu.2 i
    simp only [Prod.smul_fst, smul_eq_mul, mul_one]; field_simp
  have e3 : ψ = c (Fin.last _) • form u u' := by
    rw [form, ← mulVec_smul, ← e2, mulVec_mulVec, nonsing_inv_mul _ hu.1, one_mulVec]
  rw [← e1, e3, dotProduct_smul, dotProduct_comm, smul_eq_mul]

theorem hv_cont {X : Type*} [TopologicalSpace X] {f : X → Fin d → ℝ} (h : Continuous f) : Continuous fun x => hv (f x) :=
  continuous_pi fun j => by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_const
    · exact (continuous_apply k).comp h

theorem inv_cont {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (h : Continuous f) (h0 : ∀ x, IsUnit (f x).det) : Continuous fun x => (f x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (h.matrix_det.inv₀ fun x => (h0 x).ne_zero).smul h.matrix_adjugate

theorem MM_cont {X : Type*} [TopologicalSpace X] {f : X → Fin (d + 2) → Fin d → ℝ} (h : Continuous f) : Continuous fun x => MM (f x) :=
  continuous_matrix fun i j => (continuous_apply j).comp (hv_cont ((continuous_apply _).comp h))

theorem bet_cont {X : Type*} [TopologicalSpace X] {f : X → Fin (d + 2) → Fin d → ℝ} (h : Continuous f) (h0 : ∀ x, Frame (f x)) : Continuous fun x => bet (f x) :=
  (hv_cont ((continuous_apply _).comp h)).matrix_vecMul (inv_cont (MM_cont h) fun x => (h0 x).1)

theorem form_cont {X : Type*} [TopologicalSpace X] {f g : X → Fin (d + 2) → Fin d → ℝ} (h : Continuous f) (h' : Continuous g) (h0 : ∀ x, Frame (f x)) (h0' : ∀ x, Frame (g x)) :
    Continuous fun x => form (f x) (g x) :=
  (inv_cont (MM_cont h) fun x => (h0 x).1).matrix_mulVec (continuous_pi fun i => ((continuous_apply i).comp (bet_cont h' h0')).div ((continuous_apply i).comp (bet_cont h h0)) fun x => (h0 x).2 i)

/-! ### The gauge -/

section gauge

variable {V : Type} [Fintype V] [Nonempty V]

/-- the centroid -/
noncomputable def cen (w : V → Fin d → ℝ) : Fin d → ℝ := (Fintype.card V : ℝ)⁻¹ • ∑ a, w a

/-- the largest value of `-(w a - centre) · z` -/
noncomputable def rho (w : V → Fin d → ℝ) (z : Fin d → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a => -((w a - cen w) ⬝ᵥ z)

theorem sum_cen (w : V → Fin d → ℝ) : ∑ a, (w a - cen w) = 0 := by
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, cen, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul, sub_self]

theorem rho_nonneg (w : V → Fin d → ℝ) (z : Fin d → ℝ) : 0 ≤ rho w z := by
  by_contra n
  push Not at n
  have h : ∀ a, 0 < (w a - cen w) ⬝ᵥ z := fun a => by
    have := (Finset.sup'_lt_iff _).1 n a (Finset.mem_univ a); linarith
  have := Finset.sum_pos (fun a _ => h a) (Finset.univ_nonempty (α := V))
  rw [← sum_dotProduct, sum_cen, zero_dotProduct] at this
  exact lt_irrefl _ this

theorem rho_smul (w : V → Fin d → ℝ) (z : Fin d → ℝ) {t : ℝ} (h : 0 ≤ t) : rho w (t • z) = t * rho w z := by
  unfold rho
  rw [Finset.apply_sup'_eq_sup'_comp _ (fun x : ℝ => t * x) fun x y => mul_max_of_nonneg _ _ h]
  refine Finset.sup'_congr _ rfl fun a _ => ?_
  simp only [Function.comp, dotProduct_smul, smul_eq_mul, mul_neg]

theorem rho_lt {w : V → Fin d → ℝ} {z : Fin d → ℝ} : rho w z < 1 ↔ ∀ a, 0 < 1 + (w a - cen w) ⬝ᵥ z := by
  unfold rho; rw [Finset.sup'_lt_iff]
  exact ⟨fun h a => by have := h a (Finset.mem_univ a); linarith, fun h a _ => by have := h a; linarith⟩

theorem cen_cont {X : Type*} [TopologicalSpace X] {f : X → V → Fin d → ℝ} (h : Continuous f) : Continuous fun x => cen (f x) :=
  continuous_pi fun k => by
    simp only [cen, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_apply k).comp ((continuous_apply a).comp h))

theorem rho_cont {X : Type*} [TopologicalSpace X] {f : X → V → Fin d → ℝ} {g : X → Fin d → ℝ} (h : Continuous f) (h' : Continuous g) : Continuous fun x => rho (f x) (g x) :=
  Continuous.finset_sup'_apply _ fun a _ => ((((continuous_apply a).comp h).sub (cen_cont h)).dotProduct h').neg

/-- the projective map with the form `1 + (p - c) · x` that takes `c` to `0` -/
def shear (c x : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) where
  toFun z := (z.1 + (z.2 - z.1 • c) ⬝ᵥ x, z.2 - z.1 • c)
  map_add' z z' := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    · funext k; simp; ring
  map_smul' t z := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, sub_dotProduct, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring
    · funext k; simp; ring
  invFun z := (z.1 - z.2 ⬝ᵥ x, z.2 + (z.1 - z.2 ⬝ᵥ x) • c)
  left_inv z := by simp
  right_inv z := by simp

theorem shear_one (c x p : Fin d → ℝ) : shear c x (1, p) = (1 + (p - c) ⬝ᵥ x, p - c) := by simp [shear]

end gauge

/-! ### The homeomorphism -/

section homeo

variable {V : Type} [Fintype V] [Nonempty V] {v : V → Fin d → ℝ}

theorem image_iso {u : V → Fin d → ℝ} {x : Fin d → ℝ} (h : rho u x < 1) : IsProjIso u (fun a => (1 + (u a - cen u) ⬝ᵥ x)⁻¹ • (u a - cen u)) (Equiv.refl V) :=
  ⟨shear (cen u) x, fun a => 1 + (u a - cen u) ⬝ᵥ x, fun a => ⟨rho_lt.1 h a, by
    have p := rho_lt.1 h a
    show shear (cen u) x (1, u a) = (1 + (u a - cen u) ⬝ᵥ x) • ((1, (1 + (u a - cen u) ⬝ᵥ x)⁻¹ • (u a - cen u)) : ℝ × (Fin d → ℝ))
    rw [shear_one, Prod.smul_mk, smul_smul, mul_inv_cancel₀ p.ne', one_smul, smul_eq_mul, mul_one]⟩⟩

theorem image_ok (w : Realization v) {x : Fin d → ℝ} (h : rho w.1 x < 1) :
    IsPolytope (fun a => (1 + (w.1 a - cen w.1) ⬝ᵥ x)⁻¹ • (w.1 a - cen w.1)) ∧ IsCombIso v (fun a => (1 + (w.1 a - cen w.1) ⬝ᵥ x)⁻¹ • (w.1 a - cen w.1)) (Equiv.refl V) := by
  have i := image_iso h
  refine ⟨PT4.GConv.proj_poly w.2.1 i, fun Z => ?_⟩
  have e : (Equiv.refl V) '' Z = Z := by simp
  have h1 := w.2.2 Z
  have h2 : IsFace w.1 Z ↔ IsFace (fun a => (1 + (w.1 a - cen w.1) ⬝ᵥ x)⁻¹ • (w.1 a - cen w.1)) ((Equiv.refl V) '' Z) :=
    PT4.G.proj_comb' (v := w.1) (w := fun a => (1 + (w.1 a - cen w.1) ⬝ᵥ x)⁻¹ • (w.1 a - cen w.1)) (σ := Equiv.refl V) i Z
  rw [e] at h1 h2 ⊢
  exact h1.trans h2

/-- the projective image of a realization with the form `1 + (p - centre) · x` -/
noncomputable def img (w : Realization v) (x : Fin d → ℝ) (h : rho w.1 x < 1) : Realization v := ⟨_, image_ok w h⟩

/-- An affine bijection as a linear bijection of `ℝ × ℝ^d`. -/
def lift1 (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) where
  toFun z := (z.1, A.linear z.2 + z.1 • A 0)
  map_add' z z' := by refine Prod.ext rfl ?_; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' t z := by refine Prod.ext rfl ?_; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
  invFun z := (z.1, A.linear.symm (z.2 - z.1 • A 0))
  left_inv z := by simp
  right_inv z := by simp

theorem lift1_one (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) (p : Fin d → ℝ) : lift1 A (1, p) = (1, A p) := by
  refine Prod.ext rfl ?_
  show A.linear p + (1 : ℝ) • A 0 = A p
  have := A.map_vadd 0 p
  simp only [vadd_eq_add, add_zero] at this
  rw [this, one_smul]

omit [Fintype V] [Nonempty V] in
theorem affine_same_class {w w' : Realization v} (h : ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a)) : classOf w = classOf w' := by
  obtain ⟨A, h⟩ := h
  exact classOf_eq.2 ⟨lift1 A, fun _ => 1, fun a => ⟨one_pos, by rw [lift1_one, one_smul]; exact congrArg _ (h a).symm⟩⟩

/-- a linear bijection of `ℝ × ℝ^d` that multiplies the first coordinate by a constant is affine on `{1} × ℝ^d` -/
theorem affine_of_height (G : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) {κ : ℝ} (k0 : κ ≠ 0) (h : ∀ p, (G (1, p)).1 = κ) : ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ p, G (1, p) = κ • ((1, A p) : ℝ × (Fin d → ℝ)) := by
  have z0 : ∀ q, (G (0, q)).1 = 0 := fun q => by
    have : ((0, q) : ℝ × (Fin d → ℝ)) = (1, q) - (1, 0) := by simp
    rw [this, map_sub, Prod.fst_sub, h, h, sub_self]
  let L0 : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := κ⁻¹ • (LinearMap.snd ℝ ℝ (Fin d → ℝ) ∘ₗ (G : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) ∘ₗ LinearMap.inr ℝ ℝ (Fin d → ℝ))
  have L0a : ∀ q, L0 q = κ⁻¹ • (G (0, q)).2 := fun q => rfl
  have inj : Function.Injective L0 := (injective_iff_map_eq_zero L0).2 fun q hq => by
    rw [L0a] at hq
    have h2 := (smul_eq_zero.1 hq).resolve_left (inv_ne_zero k0)
    have : G (0, q) = 0 := Prod.ext (z0 q) h2
    exact congrArg Prod.snd ((map_eq_zero_iff G G.injective).1 this)
  let L := LinearEquiv.ofInjectiveEndo L0 inj
  refine ⟨L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Fin d → ℝ) (κ⁻¹ • (G (1, 0)).2)), fun p => ?_⟩
  refine Prod.ext (by rw [h]; simp) ?_
  show (G (1, p)).2 = κ • (κ⁻¹ • (G (1, 0)).2 + κ⁻¹ • (G (0, p)).2)
  rw [← smul_add, smul_smul, mul_inv_cancel₀ k0, one_smul, ← Prod.snd_add, ← map_add]; simp

variable {S : Type*} [TopologicalSpace S]

/-- the point `x` of the form that belongs to a realization `w`, seen from the reference realization `u` of its class -/
noncomputable def xx (b : Fin (d + 2) → V) (u w : V → Fin d → ℝ) : Fin d → ℝ := fun k => form (u ∘ b) (w ∘ b) k.succ / (form (u ∘ b) (w ∘ b) ⬝ᵥ hv (cen u))

theorem hv_split (φ : Fin (d + 1) → ℝ) (p c : Fin d → ℝ) : φ ⬝ᵥ hv p = φ ⬝ᵥ hv c + (p - c) ⬝ᵥ fun k => φ k.succ := by
  simp only [dotProduct, hv, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [mul_comm]; ring

theorem fst_cen {u w : V → Fin d → ℝ} {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : V → ℝ} (h : ∀ a, 0 < c a ∧ T (1, u a) = c a • ((1, w a) : ℝ × (Fin d → ℝ))) : 0 < (T (1, cen u)).1 := by
  have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : ((1, cen u) : ℝ × (Fin d → ℝ)) = (Fintype.card V : ℝ)⁻¹ • ∑ a, ((1, u a) : ℝ × (Fin d → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, n.ne']
    · simp [Prod.snd_sum, cen]
  rw [e, map_smul, map_sum, Prod.smul_fst, Prod.fst_sum]
  refine mul_pos (inv_pos.2 n) (Finset.sum_pos (fun a _ => ?_) Finset.univ_nonempty)
  rw [(h a).2]; simpa using (h a).1

theorem xx_spec {b : Fin (d + 2) → V} {u w : V → Fin d → ℝ} (hu : Frame (u ∘ b)) (hw : Frame (w ∘ b)) {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : V → ℝ}
    (h : ∀ a, 0 < c a ∧ T (1, u a) = c a • ((1, w a) : ℝ × (Fin d → ℝ))) (p : Fin d → ℝ) : (T (1, p)).1 = (T (1, cen u)).1 * (1 + (p - cen u) ⬝ᵥ xx b u w) := by
  have c0 := (h (b (Fin.last _))).1.ne'
  have f := form_spec hu hw (T := T) (c := c ∘ b) (fun i => (h (b i)).2) c0
  have K := fst_cen h
  rw [f] at K ⊢
  have K0 : form (u ∘ b) (w ∘ b) ⬝ᵥ hv (cen u) ≠ 0 := right_ne_zero_of_mul K.ne'
  have e : (p - cen u) ⬝ᵥ xx b u w = ((p - cen u) ⬝ᵥ fun k => form (u ∘ b) (w ∘ b) k.succ) / (form (u ∘ b) (w ∘ b) ⬝ᵥ hv (cen u)) := by
    simp only [dotProduct, xx, Finset.sum_div, mul_div_assoc]
  rw [f, e, hv_split _ p (cen u)]
  field_simp

theorem xx_unique {b : Fin (d + 2) → V} {u w : V → Fin d → ℝ} (hu : Frame (u ∘ b)) (hw : Frame (w ∘ b)) {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : V → ℝ}
    (h : ∀ a, 0 < c a ∧ T (1, u a) = c a • ((1, w a) : ℝ × (Fin d → ℝ))) {x : Fin d → ℝ} (hx : ∀ p, (T (1, p)).1 = (T (1, cen u)).1 * (1 + (p - cen u) ⬝ᵥ x)) : xx b u w = x := by
  funext k
  have e1 := xx_spec hu hw h (cen u + Pi.single k 1)
  rw [hx] at e1
  have := mul_left_cancel₀ (fst_cen h).ne' e1
  simpa using this.symm

theorem xx_rho {b : Fin (d + 2) → V} {u w : V → Fin d → ℝ} (hu : Frame (u ∘ b)) (hw : Frame (w ∘ b)) {T : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))} {c : V → ℝ}
    (h : ∀ a, 0 < c a ∧ T (1, u a) = c a • ((1, w a) : ℝ × (Fin d → ℝ))) : rho u (xx b u w) < 1 := rho_lt.2 fun a => by
  have e := xx_spec hu hw h (u a)
  rw [(h a).2] at e
  simp only [Prod.smul_fst, smul_eq_mul, mul_one] at e
  exact (pos_iff_pos_of_mul_pos (e ▸ (h a).1)).1 (fst_cen h)

theorem xx_cont {X : Type*} [TopologicalSpace X] {b : Fin (d + 2) → V} {f g : X → V → Fin d → ℝ} (h : Continuous f) (h' : Continuous g) (h0 : ∀ x, Frame (f x ∘ b)) (h0' : ∀ x, Frame (g x ∘ b))
    (nz : ∀ x, form (f x ∘ b) (g x ∘ b) ⬝ᵥ hv (cen (f x)) ≠ 0) : Continuous fun x => xx b (f x) (g x) := by
  have r : ∀ {k : X → V → Fin d → ℝ}, Continuous k → Continuous fun x => k x ∘ b := fun hk => continuous_pi fun i => (continuous_apply (b i)).comp hk
  have F := form_cont (r h) (r h') h0 h0'
  exact continuous_pi fun k => ((continuous_apply _).comp F).div (F.dotProduct (hv_cont (cen_cont h))) nz

/-- **The affine realization space.** Let the shape space of `v` be `S`, with a continuous choice `W` of a realization in each class, and let `d + 2` named vertices form a projective frame in every realization. Then the affine
realization space of `v` is homeomorphic to `S × ℝ^d`, and the first coordinate of this homeomorphism is the class. -/
theorem affine_space_product (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (hW : ∀ y, classOf (W y) = Θ.symm y) (cW : Continuous fun y => (W y).1) (b : Fin (d + 2) → V)
    (fr : ∀ w : Realization v, Frame (w.1 ∘ b)) : ∃ Ψ : AffineSpace v ≃ₜ S × (Fin d → ℝ), ∀ w, (Ψ (affineClassOf w)).1 = Θ (classOf w) := by
  let u : Realization v → V → Fin d → ℝ := fun w => (W (Θ (classOf w))).1
  have cc : Continuous fun w : Realization v => Θ (classOf w) := Θ.continuous.comp continuous_quot_mk
  have cu : Continuous u := cW.comp cc
  have cw : Continuous fun w : Realization v => w.1 := continuous_subtype_val
  have T : ∀ w : Realization v, ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), ∀ a, 0 < k a ∧ g (1, u w a) = k a • ((1, w.1 a) : ℝ × (Fin d → ℝ)) := fun w =>
    classOf_eq.1 ((hW _).trans (Θ.symm_apply_apply _))
  have fu : ∀ w, Frame (u w ∘ b) := fun w => fr _
  let x : Realization v → Fin d → ℝ := fun w => xx b (u w) w.1
  have xr : ∀ w, rho (u w) (x w) < 1 := fun w => by
    obtain ⟨g, k, h⟩ := T w
    exact xx_rho (T := g.toLinearMap) (fu w) (fr w) h
  have cx : Continuous x := xx_cont cu cw fu fr fun w => by
    obtain ⟨g, k, h⟩ := T w
    have K := fst_cen (T := g.toLinearMap) h
    rw [form_spec (fu w) (fr w) (T := g.toLinearMap) (c := k ∘ b) (fun i => (h (b i)).2) (h _).1.ne'] at K
    exact right_ne_zero_of_mul K.ne'
  -- the map from the realizations
  let F : Realization v → S × (Fin d → ℝ) := fun w => (Θ (classOf w), (1 - rho (u w) (x w))⁻¹ • x w)
  have cF : Continuous F := cc.prodMk (((continuous_const.sub (rho_cont cu cx)).inv₀ fun w => (sub_pos.2 (xr w)).ne').smul cx)
  have inv : ∀ w w' : Realization v, (∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a)) → F w = F w' := fun w w' hA => by
    have e := affine_same_class hA
    have eu : u w' = u w := by show (W _).1 = (W _).1; rw [e]
    have ex : x w' = x w := by
      obtain ⟨A, hA⟩ := hA
      obtain ⟨g, k, h⟩ := T w
      show xx b (u w') w'.1 = x w
      rw [eu]
      have first : ∀ z, (lift1 A (g z)).1 = (g z).1 := fun _ => rfl
      exact xx_unique (T := (g.trans (lift1 A)).toLinearMap) (c := k) (fu w) (fr w') (fun a => ⟨(h a).1, by
        show lift1 A (g (1, u w a)) = _
        rw [(h a).2, map_smul, lift1_one, hA]⟩) fun p => xx_spec (T := g.toLinearMap) (fu w) (fr w) h p
    show (_, _) = (_, _)
    rw [eu, ex, e]
  -- the inverse
  have pos : ∀ (y : S) (z : Fin d → ℝ), 0 < 1 + rho (W y).1 z := fun y z => by linarith [rho_nonneg (W y).1 z]
  have small : ∀ (y : S) (z : Fin d → ℝ), rho (W y).1 ((1 + rho (W y).1 z)⁻¹ • z) < 1 := fun y z => by
    rw [rho_smul _ _ (inv_nonneg.2 (pos y z).le), inv_mul_lt_iff₀ (pos y z)]; linarith
  let G : S × (Fin d → ℝ) → Realization v := fun q => img (W q.1) _ (small q.1 q.2)
  have cG : Continuous G := by
    have c1 : Continuous fun q : S × (Fin d → ℝ) => (W q.1).1 := cW.comp continuous_fst
    have c2 : Continuous fun q : S × (Fin d → ℝ) => (1 + rho (W q.1).1 q.2)⁻¹ • q.2 := ((continuous_const.add (rho_cont c1 continuous_snd)).inv₀ fun q => (pos q.1 q.2).ne').smul continuous_snd
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have c3 : Continuous fun q : S × (Fin d → ℝ) => (W q.1).1 a - cen (W q.1).1 := ((continuous_apply a).comp c1).sub (cen_cont c1)
    exact ((continuous_const.add (c3.dotProduct c2)).inv₀ fun q => (rho_lt.1 (small q.1 q.2) a).ne').smul c3
  have clG : ∀ q, Θ (classOf (G q)) = q.1 := fun q => by
    have : classOf (W q.1) = classOf (G q) := classOf_eq.2 (image_iso (small q.1 q.2))
    rw [← this, hW, Θ.apply_symm_apply]
  have xG : ∀ q, x (G q) = (1 + rho (W q.1).1 q.2)⁻¹ • q.2 := fun q => by
    show xx b (W (Θ (classOf (G q)))).1 (G q).1 = _
    rw [clG]
    let t := (1 + rho (W q.1).1 q.2)⁻¹ • q.2
    have h := small q.1 q.2
    refine xx_unique (T := (shear (cen (W q.1).1) t).toLinearMap) (c := fun a => 1 + ((W q.1).1 a - cen (W q.1).1) ⬝ᵥ t) (fr _) (fr _) (fun a => ⟨rho_lt.1 h a, ?_⟩) fun p => ?_
    · have p := rho_lt.1 h a
      show shear _ t (1, (W q.1).1 a) = (1 + ((W q.1).1 a - cen (W q.1).1) ⬝ᵥ t) • ((1, (1 + ((W q.1).1 a - cen (W q.1).1) ⬝ᵥ t)⁻¹ • ((W q.1).1 a - cen (W q.1).1)) : ℝ × (Fin d → ℝ))
      rw [shear_one, Prod.smul_mk, smul_smul, mul_inv_cancel₀ p.ne', one_smul, smul_eq_mul, mul_one]
    · show (shear _ t (1, p)).1 = (shear _ t (1, cen (W q.1).1)).1 * _
      rw [shear_one, shear_one, sub_self, zero_dotProduct, add_zero, one_mul]
  have FG : ∀ q, F (G q) = q := fun q => by
    refine Prod.ext (clG q) ?_
    show (1 - rho (W (Θ (classOf (G q)))).1 (x (G q)))⁻¹ • x (G q) = q.2
    have p := pos q.1 q.2
    rw [clG, xG, rho_smul _ _ (inv_nonneg.2 p.le), smul_smul]
    have : (1 - (1 + rho (W q.1).1 q.2)⁻¹ * rho (W q.1).1 q.2)⁻¹ * (1 + rho (W q.1).1 q.2)⁻¹ = 1 := by
      have : 1 - (1 + rho (W q.1).1 q.2)⁻¹ * rho (W q.1).1 q.2 = (1 + rho (W q.1).1 q.2)⁻¹ := by field_simp; ring
      rw [this, inv_inv, mul_inv_cancel₀ p.ne']
    rw [this, one_smul]
  have inj : ∀ w w', F w = F w' → ∃ A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ a, w'.1 a = A (w.1 a) := fun w w' e => by
    have e1 : Θ (classOf w) = Θ (classOf w') := congrArg Prod.fst e
    have eu : u w' = u w := by show (W _).1 = (W _).1; rw [e1]
    have e2 : (1 - rho (u w) (x w))⁻¹ • x w = (1 - rho (u w) (x w'))⁻¹ • x w' := by
      have : (1 - rho (u w) (x w))⁻¹ • x w = (1 - rho (u w') (x w'))⁻¹ • x w' := congrArg Prod.snd e
      rwa [eu] at this
    have r' : rho (u w) (x w') < 1 := by have := xr w'; rwa [eu] at this
    have p := sub_pos.2 (xr w); have p' := sub_pos.2 r'
    have ex : x w = x w' := by
      have er := congrArg (rho (u w)) e2
      rw [rho_smul _ _ (inv_nonneg.2 p.le), rho_smul _ _ (inv_nonneg.2 p'.le)] at er
      have : rho (u w) (x w) = rho (u w) (x w') := by field_simp at er; linarith
      rw [this] at e2
      exact smul_right_injective _ (inv_ne_zero p'.ne') e2
    obtain ⟨g, k, h⟩ := T w
    obtain ⟨g', k', h'⟩ := T w'
    rw [eu] at h'
    have s := xx_spec (T := g.toLinearMap) (fu w) (fr w) h
    have s' := xx_spec (T := g'.toLinearMap) (fu w) (fr w') h'
    have K := fst_cen (T := g.toLinearMap) h
    have K' := fst_cen (T := g'.toLinearMap) h'
    have ex' : xx b (u w) w'.1 = xx b (u w) w.1 := by
      have : xx b (u w') w'.1 = xx b (u w) w.1 := ex.symm
      rwa [eu] at this
    rw [ex'] at s'
    let κ := (g' (1, cen (u w))).1 / (g (1, cen (u w))).1
    have k0 : κ ≠ 0 := (div_pos K' K).ne'
    -- the first coordinates of `g'` and `g` are proportional
    have pr : ∀ z, (g' z).1 = κ * (g z).1 := fun z => by
      have o : ∀ p, (g' (1, p)).1 = κ * (g (1, p)).1 := fun p => by
        have a1 : (g (1, p)).1 = (g (1, cen (u w))).1 * _ := s p
        have a2 : (g' (1, p)).1 = (g' (1, cen (u w))).1 * _ := s' p
        have K0 : (g (1, cen (u w))).1 ≠ 0 := K.ne'
        rw [a1, a2, ← mul_assoc, div_mul_cancel₀ _ K0]
      have : z = z.1 • ((1, 0) : ℝ × (Fin d → ℝ)) + ((1, z.2) - (1, 0)) := by refine Prod.ext ?_ ?_ <;> simp
      rw [this]
      simp only [map_add, map_sub, map_smul, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, o]; ring
    obtain ⟨A, hA⟩ := affine_of_height (g.symm.trans g') k0 fun p => by
      show (g' (g.symm (1, p))).1 = κ
      rw [pr, g.apply_symm_apply, mul_one]
    refine ⟨A, fun a => ?_⟩
    have q := hA (w.1 a)
    have q1 : g.symm (1, w.1 a) = (k a)⁻¹ • ((1, u w a) : ℝ × (Fin d → ℝ)) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, (h a).2, smul_smul, inv_mul_cancel₀ (h a).1.ne', one_smul]
    have q2 : (k a)⁻¹ • k' a • ((1, w'.1 a) : ℝ × (Fin d → ℝ)) = κ • ((1, A (w.1 a)) : ℝ × (Fin d → ℝ)) := by
      rw [← q, LinearEquiv.trans_apply, q1, map_smul, (h' a).2]
    have q3 : (k a)⁻¹ * k' a = κ := by simpa using congrArg Prod.fst q2
    rw [smul_smul, q3] at q2
    exact congrArg Prod.snd (smul_right_injective _ k0 q2)
  refine ⟨⟨⟨Quot.lift F inv, fun q => affineClassOf (G q), ?_, fun q => FG q⟩, continuous_quot_lift _ cF, continuous_quot_mk.comp cG⟩, fun w => rfl⟩
  rintro ⟨w⟩
  exact Quot.sound (inj _ _ (FG (F w)))

end homeo

/-! ### A polytope with a frame in two of its facets -/

/-- the points `0, e₁, …, e_d, e₁ + … + e_d` -/
def fp (d : ℕ) : Fin (d + 2) → Fin d → ℚ := Fin.lastCases (fun _ => 1) (Fin.cases 0 fun j => Pi.single j 1)

/-- strict supporting forms at these points -/
def fa (d : ℕ) : Fin (d + 2) → Fin d → ℚ := Fin.lastCases (fun _ => -1) (Fin.cases 1 fun j => fun k => if k = j then -1 else 1)

theorem fp_last (k : Fin d) : fp d (Fin.last _) k = 1 := by simp [fp]
theorem fp_zero (k : Fin d) : fp d (Fin.castSucc 0) k = 0 := by unfold fp; rw [Fin.lastCases_castSucc]; rfl
theorem fp_succ (j k : Fin d) : fp d (Fin.castSucc j.succ) k = if k = j then 1 else 0 := by unfold fp; rw [Fin.lastCases_castSucc, Fin.cases_succ, Pi.single_apply]
theorem fa_last (k : Fin d) : fa d (Fin.last _) k = -1 := by simp [fa]
theorem fa_zero (k : Fin d) : fa d (Fin.castSucc 0) k = 1 := by unfold fa; rw [Fin.lastCases_castSucc]; rfl
theorem fa_succ (j k : Fin d) : fa d (Fin.castSucc j.succ) k = if k = j then -1 else 1 := by unfold fa; rw [Fin.lastCases_castSucc, Fin.cases_succ]

theorem fa_ne (i : Fin (d + 2)) (k : Fin d) : (fa d i k : ℝ) ≠ 0 := by
  refine Fin.lastCases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · rw [fa_last]; simp
  · rw [fa_zero]; simp
  · rw [fa_succ]; split_ifs <;> simp

theorem fa_pos (hd : 4 ≤ d) (i j : Fin (d + 2)) (ij : j ≠ i) : 0 < ∑ k, (fa d i k : ℝ) * ((fp d j k : ℝ) - (fp d i k : ℝ)) := by
  have dr : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have s1 : ∀ m : Fin d, ∑ k, (if k = m then (-1 : ℝ) else 1) = d - 2 := fun m => by
    have : ∀ k : Fin d, (if k = m then (-1 : ℝ) else 1) = 1 - 2 * (if k = m then 1 else 0) := fun k => by split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp
  have q0 : ∀ i j, ∑ k, (fa d i k : ℝ) * ((fp d j k : ℝ) - (fp d i k : ℝ)) = ∑ k, (fa d i k : ℝ) * (fp d j k : ℝ) - ∑ k, (fa d i k : ℝ) * (fp d i k : ℝ) := fun i j => by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [q0]
  revert ij
  refine Fin.lastCases ?_ (fun i => Fin.cases ?_ (fun m => ?_) i) i <;> refine Fin.lastCases ?_ (fun j => Fin.cases ?_ (fun n => ?_) j) j <;> intro ij <;>
    simp only [fp_last, fp_zero, fp_succ, fa_last, fa_zero, fa_succ, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_neg, mul_one, mul_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, s1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, zero_sub]
  · exact absurd rfl ij
  · linarith
  · linarith
  · linarith
  · exact absurd rfl ij
  · norm_num
  · linarith
  · norm_num
  · have mn : n ≠ m := fun h => ij (by rw [h])
    rw [ite_eq_right mn]; norm_num

theorem frame_fp (hd : 4 ≤ d) : Frame fun i k => (fp d i k : ℝ) := by
  have m0 : ∀ j, MM (fun i k => (fp d i k : ℝ)) 0 j = if j = 0 then 1 else 0 := fun j => by
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · show ((fp d (Fin.castSucc 0) k : ℚ) : ℝ) = _
      rw [fp_zero]; simp
  have m1 : ∀ i k, MM (fun i k => (fp d i k : ℝ)) i.succ (Fin.succ k) = if k = i then 1 else 0 := fun i k => by
    show ((fp d (Fin.castSucc i.succ) k : ℚ) : ℝ) = _
    rw [fp_succ]; split_ifs <;> simp
  have m2 : ∀ i, MM (fun i k => (fp d i k : ℝ)) i 0 = 1 := fun i => rfl
  have det1 : (MM fun i k => (fp d i k : ℝ)).det = 1 := by
    rw [det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases (m2 0) (fun i => ?_) i
      rw [m1]; simp
    · intro i j h
      have h : i < j := h
      revert h
      refine Fin.cases (fun h => ?_) (fun k h => ?_) j
      · exact absurd h (Fin.not_lt_zero _)
      · revert h
        refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
        · rw [m0]; simp
        · rw [m1]; exact ite_eq_right (ne_of_gt (Fin.succ_lt_succ_iff.1 h))
  have u : IsUnit (MM fun i k => (fp d i k : ℝ)).det := by rw [det1]; exact isUnit_one
  refine ⟨u, ?_⟩
  have dr : (4 : ℝ) ≤ d := by exact_mod_cast hd
  rw [bet_eq (α := Fin.cases (1 - (d : ℝ)) fun _ => 1) u ?_]
  · refine Fin.cases ?_ (fun i => ?_)
    · show 1 - (d : ℝ) ≠ 0; linarith
    · exact one_ne_zero
  · funext j
    simp only [vecMul, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, one_mul]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [m2]; simp [hv]
    · simp only [m0, m1]
      show ((fp d (Fin.last _) k : ℚ) : ℝ) = _
      rw [fp_last]; simp

/-- **Affine realization spaces.** Let `d ≥ 4` and let `S` be a non-empty basic set. There is a `d`-polytope `P`, with as many vertices as we like, whose projective realization space is `S`, biregularly, and whose affine
realization space is homeomorphic to `S × ℝ^d` over `S`. -/
theorem affine_universality (hd : 4 ≤ d) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (Θ : ShapeSpace P ≃ₜ S) (Ψ : AffineSpace P ≃ₜ S × (Fin d → ℝ)), IsPolytope P ∧ N < Fintype.card V ∧ IsBiregular Θ ∧
      ∀ w : Realization P, (Ψ (affineClassOf w)).1 = Θ (classOf w) := by
  classical
  let k0 : Fin d := ⟨0, by omega⟩
  have nt : Nontrivial (Fin (d + 2)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨δ0, d0, hδ⟩ := simplices_small (p := fun i k => (fp d i k : ℝ)) (a := fun i k => (fa d i k : ℝ)) (fun _ => k0) fun i j => fa_pos hd i j
  obtain ⟨δ, δ1, δ2⟩ := exists_rat_btwn d0
  obtain ⟨hP, hF⟩ := simplices_of_pos (p := fun i k => (fp d i k : ℝ)) (a := fun i k => (fa d i k : ℝ)) (m := fun _ => k0) (fun i => fa_ne i k0) δ1 (hδ δ δ1 δ2)
  let X0 : Fin (d + 2) × Fin d → Fin d → ℝ := allSimplices (fun i k => (fp d i k : ℝ)) (fun i k => (fa d i k : ℝ)) (fun _ => k0) δ
  have rat : ∀ x k, ∃ s : ℚ, X0 x k = s := fun x k => by
    refine ⟨fp d x.1 k + δ * (fa d x.1 k0 * (if k = x.2 then 1 else 0) - fa d x.1 x.2 * (if k = k0 then 1 else 0)), ?_⟩
    show (fp d x.1 k : ℝ) + δ * (fa d x.1 k0 * (if k = x.2 then 1 else 0) - fa d x.1 x.2 * (if k = k0 then 1 else 0)) = _
    split_ifs <;> push_cast <;> ring
  let 𝓕 : Set (Set (Fin (d + 2) × Fin d)) := Set.range fun i => {x | x.1 = i}
  obtain ⟨V, fV, P, e, Θ, h1, h2, h3, h4, h5, h6⟩ := Solution.theorem_D d hd n S hS ne (Fin (d + 2) × Fin d) (fun _ => X0)
    (fun x k => by obtain ⟨s, hs⟩ := rat x k; exact ⟨MvPolynomial.C s, 1, fun y => ⟨by simp, by simp [hs]⟩⟩) (fun _ => hP) (fun _ _ _ => Iff.rfl) 𝓕 (fun _ => by rintro _ ⟨i, rfl⟩; exact hF i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne; exact Set.disjoint_left.2 fun x (hi : x.1 = i) (hj : x.1 = j) => ne (by rw [← hi, ← hj])) N
  have nV : Nonempty V := Fintype.card_pos_iff.1 (Nat.zero_le N |>.trans_lt h2)
  let b : Fin (d + 2) → V := fun i => e ⟨(i, k0), ⟨_, ⟨i, rfl⟩, rfl⟩⟩
  have fr : ∀ w : Realization P, Frame (w.1 ∘ b) := fun w => by
    obtain ⟨T, c, hT⟩ := h6 w
    refine frame_move T (c := fun i => c ⟨(i, k0), ⟨_, ⟨i, rfl⟩, rfl⟩⟩) (fun i => ?_) (fun i => (hT _).1.ne') (frame_fp hd)
    have := (hT ⟨(i, k0), ⟨_, ⟨i, rfl⟩, rfl⟩⟩).2
    simp only [X0, allSimplices, small_corner] at this
    exact this
  obtain ⟨W, hW, rW⟩ := h4.2
  have cW : Continuous fun y => (W y).1 := continuous_pi fun a => continuous_pi fun k => by
    obtain ⟨p, q, h⟩ := rW a k
    rw [show (fun y => (W y).1 a k) = fun y : S => MvPolynomial.aeval y.1 p / MvPolynomial.aeval y.1 q from funext fun y => (h y).2]
    have c : ∀ p : MvPolynomial (Fin n) ℚ, Continuous fun y : S => MvPolynomial.aeval y.1 p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul ((continuous_apply i).comp continuous_subtype_val)
    exact (c p).div (c q) fun y => (h y).1
  obtain ⟨Ψ, hΨ⟩ := affine_space_product Θ W hW cW b fr
  exact ⟨V, fV, P, Θ, Ψ, h1, h2, h4, hΨ⟩

end MarkedFacets.Marked
