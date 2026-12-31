/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CarrierDefs
public import Library.GlueBlocksToChambers.AffineCones

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
facet_forms. (1) The determinant is linear in its last row. So delta_c(x) = L_c(x) - L_c(w_a) with a linear function L_c whose coefficients are determinants in the coordinates of w; the same formulas in the ring Z[coordinates] give the integer polynomials, because a ring map commutes with determinants. (2) Let N be a form of the facet g. If v is in g, all rows of the matrix of delta_c(w_v) are killed by the linear part of N, which is not 0. So delta_c(w_v) = 0. A form that is 0 on the facet g is a multiple of N, so delta_c = t_c N, and n_g = (sum of t_c^2) N(w_k) N. (3) N(w_k) > 0. Some t_c is not 0: the vectors (1, w_v), v in g, span a space of dimension D, so D of them, with names a, b_1, ..., b_{D-1}, span it. If delta_c(w_k) = 0, there is z /= 0 with z.(w_{b_i} - w_a) = 0 and z.(w_k - w_a) = 0. The affine function z.(x - w_a) is 0 at all vertices of g, so it is a multiple of N, and it is 0 at w_k, so it is 0, a contradiction. (4) So n_g is a positive multiple of N. On a point of the polytope, a combination of the vertices with coefficients >= 0, N is non-negative, and it is 0 only if all coefficients of the vertices outside g are 0.

Definitions. `dl`: `δ_c(x) = det(w_{b_1} - w_a, …, w_{b_{D-1}} - w_a, x - w_a)` for the list `c = (a; b_1, …, b_{D-1})`, `D = n + 1`. `ng`: `n_g(x) = ∑_c δ_c(x) δ_c(w_k)`, where `c` runs over all lists `(a; b_1, …, b_{D-1})` of names in `g`. `lam`: The determinant as a linear function of its last row. `dv0`: The coefficients of `δ_c`: the constant term first.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Marked facet steps: facet forms

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PaperM

open PaperM.Car

open PT4.Dm (EV Pol)

open PT4.Dma.C1 (ve)

open PU6 (IsPolytope)

open PT4Fin (IsFacet)

section

variable {n : ℕ} {V : Type} {R : Type} [CommRing R]

/-- `δ_c(x) = det(w_{b_1} - w_a, …, w_{b_{D-1}} - w_a, x - w_a)` for the list `c = (a; b_1, …, b_{D-1})`, `D = n + 1` -/
def dl (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) (x : Fin (n + 1) → R) : R := Matrix.det (Matrix.of (Fin.snoc (fun m => w (b m) - w a) (x - w a) : Fin (n + 1) → Fin (n + 1) → R))

open Classical in
/-- `n_g(x) = ∑_c δ_c(x) δ_c(w_k)`, where `c` runs over all lists `(a; b_1, …, b_{D-1})` of names in `g` -/
noncomputable def ng [Fintype V] (w : V → Fin (n + 1) → R) (g : Set V) (k : V) (x : Fin (n + 1) → R) : R := ∑ c : g × (Fin n → g), dl w c.1 (fun m => c.2 m) x * dl w c.1 (fun m => c.2 m) (w k)

/-- the determinant as a linear function of its last row -/
noncomputable def lam (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) : (Fin (n + 1) → R) →ₗ[R] R :=
  (Matrix.detRowAlternating (n := Fin (n + 1)) (R := R)).toMultilinearMap.toLinearMap (Fin.snoc (fun m => w (b m) - w a) 0 : Fin (n + 1) → Fin (n + 1) → R) (Fin.last n)

theorem lam_app (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) (z : Fin (n + 1) → R) : lam w a b z = Matrix.det (Matrix.of (Fin.snoc (fun m => w (b m) - w a) z : Fin (n + 1) → Fin (n + 1) → R)) := by
  show Matrix.det (Function.update (Fin.snoc (fun m => w (b m) - w a) 0 : Fin (n + 1) → Fin (n + 1) → R) (Fin.last n) z) = _
  rw [Fin.update_snoc_last]; rfl

/-- the coefficients of `δ_c`: the constant term first -/
noncomputable def dv0 (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) : Fin (n + 2) → R := Fin.cons (-lam w a b (w a)) fun i => lam w a b (Pi.single i 1)

theorem dl_aff (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) (x : Fin (n + 1) → R) : dl w a b x = dv0 w a b 0 + ∑ i, dv0 w a b i.succ * x i := by
  have h : ∀ z, lam w a b z = ∑ i, lam w a b (Pi.single i 1) * z i := fun z => by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (z i) : Fin (n + 1) → R) = z i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  show Matrix.det _ = -lam w a b (w a) + ∑ i, lam w a b (Pi.single i 1) * x i
  rw [← lam_app, map_sub, ← h]; ring

theorem lam_map {R' : Type} [CommRing R'] (φ : R →+* R') (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) (z : Fin (n + 1) → R) : φ (lam w a b z) = lam (fun v i => φ (w v i)) a b fun i => φ (z i) := by
  rw [lam_app, lam_app, RingHom.map_det]
  congr 1
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply]

theorem dv0_map {R' : Type} [CommRing R'] (φ : R →+* R') (w : V → Fin (n + 1) → R) (a : V) (b : Fin n → V) (i : Fin (n + 2)) : φ (dv0 w a b i) = dv0 (fun v i => φ (w v i)) a b i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · show φ (-lam w a b (w a)) = -lam _ a b _; rw [map_neg, lam_map]
  · show φ (lam w a b (Pi.single i 1)) = lam _ a b _
    rw [lam_map]; congr 1; funext j
    simp only [Pi.single_apply]; split_ifs
    · exact map_one φ
    · exact map_zero φ

end

theorem dl_ve {n : ℕ} {V : Type} (w : V → Fin (n + 1) → ℝ) (a : V) (b : Fin n → V) (x : Fin (n + 1) → ℝ) : dl w a b x = (dv0 w a b : EV (n + 2)) ⬝ᵥ ve x := by
  rw [dl_aff, dotProduct, Fin.sum_univ_succ (n := n + 1)]
  show _ = dv0 w a b 0 * 1 + ∑ i : Fin (n + 1), dv0 w a b i.succ * x i
  rw [mul_one]

theorem mem_hull {D : ℕ} {V : Type} [Fintype V] {w : V → Fin D → ℝ} {x : Fin D → ℝ} (h : x ∈ convexHull ℝ (Set.range w)) : ∃ c : V → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = 1 ∧ x = ∑ v, c v • w v := by
  classical
  refine convexHull_min (t := {x | ∃ c : V → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = 1 ∧ x = ∑ v, c v • w v}) ?_ ?_ h
  · rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single v 1, fun i => ?_, by simp, ?_⟩
    · rw [Pi.single_apply]; split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_smul]
      · intro h; exact absurd (Finset.mem_univ v) h
  · rintro _ ⟨c, c0, c1, rfl⟩ _ ⟨d, d0, d1, rfl⟩ s t hs ht hst
    refine ⟨fun v => s * c v + t * d v, fun v => add_nonneg (mul_nonneg hs (c0 v)) (mul_nonneg ht (d0 v)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c1, d1, mul_one, mul_one, hst]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, smul_smul, add_smul]

/-- SOURCE. In plain words: let w be a realization of a D-polytope, D >= 1, let g be a facet and k a name that is not in g. For a list c = (a; b_1, ..., b_{D-1}) of names in g let delta_c(x) = det(w_{b_1} - w_a, ..., w_{b_{D-1}} - w_a, x - w_a), and let n_g(x) be the sum over all such lists c of delta_c(x) delta_c(w_k). Then n_g is a form of the facet g: it is affine in x, non-negative on the polytope w, and 0 on the facet g and nowhere else on w. Its coefficients are polynomials with integer coefficients in the coordinates of w.
HAND PROOF. (1) The determinant is linear in its last row. So delta_c(x) = L_c(x) - L_c(w_a) with a linear function L_c whose coefficients are determinants in the coordinates of w; the same formulas in the ring Z[coordinates] give the integer polynomials, because a ring map commutes with determinants. (2) Let N be a form of the facet g. If v is in g, all rows of the matrix of delta_c(w_v) are killed by the linear part of N, which is not 0. So delta_c(w_v) = 0. A form that is 0 on the facet g is a multiple of N, so delta_c = t_c N, and n_g = (sum of t_c^2) N(w_k) N. (3) N(w_k) > 0. Some t_c is not 0: the vectors (1, w_v), v in g, span a space of dimension D, so D of them, with names a, b_1, ..., b_{D-1}, span it. If delta_c(w_k) = 0, there is z /= 0 with z.(w_{b_i} - w_a) = 0 and z.(w_k - w_a) = 0. The affine function z.(x - w_a) is 0 at all vertices of g, so it is a multiple of N, and it is 0 at w_k, so it is 0, a contradiction. (4) So n_g is a positive multiple of N. On a point of the polytope, a combination of the vertices with coefficients >= 0, N is non-negative, and it is 0 only if all coefficients of the vertices outside g are 0.
FIDELITY. D = n + 1, so D >= 1. `dl` is delta_c (the vectors are the rows; the paper does not say rows or columns, and the determinant is the same). `ng` is the sum over all pairs of a name a in g and a function b from {1..D-1} to g, that is over all lists, with repetitions. `IsPolytope` and `IsFacet` are the definitions. "Affine with integer polynomial coefficients": there are polynomials p_0, p_1, ..., p_D over Z in the variables (name, coordinate), which depend only on g and k, such that n_g(x) = p_0(w) + sum p_i(w) x_i for every list w of points (also when w is not a polytope). "0 on the facet g and nowhere else on w" is stated for all points of the polytope: n_g(x) = 0 if and only if x is in the convex hull of the vertices in g; and also for the vertices. No cited theorem. Uniform in D. -/
theorem facet_forms {n : ℕ} {V : Type} [Fintype V] (g : Set V) (k : V) :
    (∃ p : Fin (n + 2) → MvPolynomial (V × Fin (n + 1)) ℤ, ∀ (w : V → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ),
      ng w g k x = MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p 0) + ∑ i, MvPolynomial.aeval (fun q : V × Fin (n + 1) => w q.1 q.2) (p i.succ) * x i) ∧
    ∀ w : V → Fin (n + 1) → ℝ, IsPolytope w → IsFacet w g → k ∉ g →
      (∀ x ∈ convexHull ℝ (Set.range w), 0 ≤ ng w g k x) ∧ (∀ x ∈ convexHull ℝ (Set.range w), ng w g k x = 0 ↔ x ∈ convexHull ℝ (w '' g)) ∧ ∀ v, ng w g k (w v) = 0 ↔ v ∈ g := by
  classical
  constructor
  · let X : V → Fin (n + 1) → MvPolynomial (V × Fin (n + 1)) ℤ := fun v i => MvPolynomial.X (v, i)
    refine ⟨fun i => ∑ c : g × (Fin n → g), dv0 X c.1 (fun m => c.2 m) i * dl X c.1 (fun m => c.2 m) (X k), fun w x => ?_⟩
    let φ : MvPolynomial (V × Fin (n + 1)) ℤ →+* ℝ := (MvPolynomial.aeval fun q : V × Fin (n + 1) => w q.1 q.2).toRingHom
    have hφ : (fun v i => φ (X v i)) = w := by funext v i; exact MvPolynomial.aeval_X _ _
    have h1 : ∀ (c : g × (Fin n → g)) i, φ (dv0 X c.1 (fun m => c.2 m) i) = dv0 w c.1 (fun m => c.2 m) i := fun c i => by rw [dv0_map, hφ]
    have h2 : ∀ c : g × (Fin n → g), φ (dl X c.1 (fun m => c.2 m) (X k)) = dl w c.1 (fun m => c.2 m) (w k) := fun c => by
      rw [dl_aff, dl_aff, map_add, map_sum, h1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, h1]; exact congrArg _ (congrFun (congrFun hφ k) i)
    have h3 : ∀ i, φ (∑ c : g × (Fin n → g), dv0 X c.1 (fun m => c.2 m) i * dl X c.1 (fun m => c.2 m) (X k)) = ∑ c : g × (Fin n → g), dv0 w c.1 (fun m => c.2 m) i * dl w c.1 (fun m => c.2 m) (w k) := fun i => by
      rw [map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_mul, h1, h2]
    show ng w g k x = φ _ + ∑ i : Fin (n + 1), φ _ * x i
    simp only [h3, ng, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dl_aff w c.1 _ x, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro w hw hg hk
    have : Fintype (PT4Fin.Fct w) := Fintype.ofFinite _
    obtain ⟨L, P0, t00⟩ := PT4.Mf.pol_fct w hw
    have hv : ∀ v, PT4.Mf.hm w v = ve (w v) := fun v => rfl
    have P : Pol (fun v => ve (w v)) L := P0
    have t0 : ∀ (f : PT4Fin.Fct w) v, L f ⬝ᵥ ve (w v) = 0 ↔ v ∈ f.1 := t00
    obtain ⟨f, hf⟩ := facet_zero (Z := fun f v => v ∈ f.1) P (fun f v => t0 f v) hg
    obtain ⟨N, hN⟩ : ∃ N, N = L f := ⟨_, rfl⟩
    have Nz : ∀ v, N ⬝ᵥ ve (w v) = 0 ↔ v ∈ g := fun v => by rw [hN]; exact (t0 f v).trans (hf v)
    have Nn : ∀ v, 0 ≤ N ⬝ᵥ ve (w v) := fun v => by rw [hN]; exact P.nn f v
    have Nk : 0 < N ⬝ᵥ ve (w k) := lt_of_le_of_ne (Nn k) fun h => hk ((Nz k).1 h.symm)
    have kf : ∀ q : EV (n + 2), (∀ v ∈ g, q ⬝ᵥ ve (w v) = 0) → ∃ c : ℝ, q = c • N := fun q hq => by
      rw [hN]; exact P.kf f q fun v hv => hq v ((hf v).1 ((t0 f v).1 hv))
    have ax : ∀ (z : Fin (n + 1) → ℝ) (r : ℝ) (x : Fin (n + 1) → ℝ), (Fin.cons r z : EV (n + 2)) ⬝ᵥ ve x = r + z ⬝ᵥ x := fun z r x => by
      rw [dotProduct, Fin.sum_univ_succ]; show r * 1 + ∑ i : Fin (n + 1), z i * x i = _; rw [mul_one]; rfl
    have row : ∀ (a : V) (b : Fin n → V) (x z : Fin (n + 1) → ℝ), Matrix.of (Fin.snoc (fun m => w (b m) - w a) (x - w a) : Fin (n + 1) → Fin (n + 1) → ℝ) *ᵥ z = 0 ↔ (∀ m, z ⬝ᵥ (w (b m) - w a) = 0) ∧ z ⬝ᵥ (x - w a) = 0 := fun a b x z => by
      let A : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.snoc (fun m => w (b m) - w a) (x - w a)
      have r1 : ∀ m : Fin n, (Matrix.of A *ᵥ z) m.castSucc = z ⬝ᵥ (w (b m) - w a) := fun m => by
        show A m.castSucc ⬝ᵥ z = _
        rw [show A m.castSucc = w (b m) - w a from Fin.snoc_castSucc (α := fun _ => Fin (n + 1) → ℝ) _ _ _, dotProduct_comm]
      have r2 : (Matrix.of A *ᵥ z) (Fin.last n) = z ⬝ᵥ (x - w a) := by
        show A (Fin.last n) ⬝ᵥ z = _
        rw [show A (Fin.last n) = x - w a from Fin.snoc_last (α := fun _ => Fin (n + 1) → ℝ) _ _, dotProduct_comm]
      constructor
      · intro h
        exact ⟨fun m => (r1 m).symm.trans (congrFun h _), r2.symm.trans (congrFun h _)⟩
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.lastCases ?_ (fun m => ?_) i
        · exact r2.trans h2
        · exact (r1 m).trans (h1 m)
    -- each delta_c is a multiple of N
    have mt : ∀ c : g × (Fin n → g), ∃ t : ℝ, (dv0 w c.1 (fun m => c.2 m) : EV (n + 2)) = t • N := fun c => kf _ fun v hv => by
      rw [← dl_ve]
      let z : Fin (n + 1) → ℝ := fun i => N i.succ
      have Nc : N = Fin.cons (N 0) z := (Fin.cons_self_tail N).symm
      have zd : ∀ v ∈ g, z ⬝ᵥ w v = -N 0 := fun v hv => by have := (Nz v).2 hv; rw [Nc, ax] at this; linarith
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, fun z0 => ?_, (row _ _ _ _).2 ⟨fun m => ?_, ?_⟩⟩
      · have h1 := zd v hv
        have h2 := Nk
        rw [Nc, ax, z0, zero_dotProduct] at h2
        rw [z0, zero_dotProduct] at h1; linarith
      · rw [dotProduct_sub, zd _ (c.2 m).2, zd _ c.1.2, sub_self]
      · rw [dotProduct_sub, zd _ hv, zd _ c.1.2, sub_self]
    choose t ht using mt
    have dt : ∀ c x, dl w c.1 (fun m => c.2 m) x = t c * N ⬝ᵥ ve x := fun c x => by rw [dl_ve, ht, smul_dotProduct, smul_eq_mul]
    -- one of them is not 0
    obtain ⟨c1, hc1⟩ : ∃ c, t c ≠ 0 := by
      let A : Set (EV (n + 2)) := {p | ∃ v ∈ g, p = ve (w v)}
      have N0 : N ≠ 0 := fun h => by rw [h, zero_dotProduct] at Nk; exact lt_irrefl _ Nk
      have rk : finrank ℝ (Submodule.span ℝ A) = n + 1 := rank_of_line N0 (by rintro _ ⟨v, hv, rfl⟩; rw [dotProduct_comm]; exact (Nz v).2 hv) fun z hz => kf z fun v hv => by rw [dotProduct_comm]; exact hz _ ⟨v, hv, rfl⟩
      obtain ⟨b0, b1, b2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ A
      let b : Fin (n + 1) → EV (n + 2) := b0 ∘ Fin.cast rk.symm
      have bs : Submodule.span ℝ (Set.range b) = Submodule.span ℝ A := by rw [← b2]; congr 1; exact (finCongr rk.symm).surjective.range_comp b0
      choose nm nm1 nm2 using fun i => b1 (Fin.cast rk.symm i)
      refine ⟨(⟨nm 0, nm1 0⟩, fun m => ⟨nm m.succ, nm1 m.succ⟩), fun h0 => ?_⟩
      have d0 := dt (⟨nm 0, nm1 0⟩, fun m => ⟨nm m.succ, nm1 m.succ⟩) (w k)
      rw [h0, zero_mul] at d0
      obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d0
      obtain ⟨h1, h2⟩ := (row _ _ _ _).1 hz
      let q : EV (n + 2) := Fin.cons (-(z ⬝ᵥ w (nm 0))) z
      have qx : ∀ x, q ⬝ᵥ ve x = z ⬝ᵥ (x - w (nm 0)) := fun x => by rw [ax, dotProduct_sub]; ring
      have qb : ∀ i, q ⬝ᵥ b i = 0 := fun i => by
        show q ⬝ᵥ b0 (Fin.cast rk.symm i) = 0
        rw [nm2, qx]
        refine Fin.cases ?_ (fun m => h1 m) i
        rw [sub_self, dotProduct_zero]
      have qs : ∀ p ∈ Submodule.span ℝ (Set.range b), q ⬝ᵥ p = 0 := fun p hp => by
        induction hp using Submodule.span_induction with
        | mem p hp => obtain ⟨i, rfl⟩ := hp; exact qb i
        | zero => exact dotProduct_zero _
        | add p r _ _ hp hr => rw [dotProduct_add, hp, hr, add_zero]
        | smul c p _ hp => rw [dotProduct_smul, hp, smul_zero]
      obtain ⟨c, hc⟩ := kf q fun v hv => qs _ (by rw [bs]; exact Submodule.subset_span ⟨v, hv, rfl⟩)
      have h3 : c * N ⬝ᵥ ve (w k) = 0 := by rw [← smul_eq_mul, ← smul_dotProduct, ← hc, qx]; exact h2
      have c0 := (mul_eq_zero.1 h3).resolve_right Nk.ne'
      rw [c0, zero_smul] at hc
      exact z0 (funext fun i => congrFun hc i.succ)
    -- n_g is a positive multiple of N
    let S : ℝ := (∑ c, t c * t c) * N ⬝ᵥ ve (w k)
    have S0 : 0 < S := mul_pos (Finset.sum_pos' (fun c _ => mul_self_nonneg _) ⟨c1, Finset.mem_univ _, mul_self_pos.2 hc1⟩) Nk
    have eN : ∀ x, ng w g k x = S * N ⬝ᵥ ve x := fun x => by
      show ∑ c : g × (Fin n → g), _ = _
      simp only [S, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [dt, dt]; ring
    have cv : ∀ c : V → ℝ, ∑ v, c v = 1 → N ⬝ᵥ ve (∑ v, c v • w v) = ∑ v, c v * N ⬝ᵥ ve (w v) := fun c hc => by
      have : ve (∑ v, c v • w v) = ∑ v, c v • ve (w v) := by
        funext i; rw [Finset.sum_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · show (1 : ℝ) = ∑ v, c v * 1; simp only [mul_one, hc]
        · show (∑ v, c v • w v) i = ∑ v, c v * w v i; rw [Finset.sum_apply]; rfl
      rw [this, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun v => ?_⟩
    · obtain ⟨c, c0, c1, rfl⟩ := mem_hull hx
      rw [eN, cv c c1]; exact mul_nonneg S0.le (Finset.sum_nonneg fun v _ => mul_nonneg (c0 v) (Nn v))
    · constructor
      · intro h
        obtain ⟨c, c0, c1, rfl⟩ := mem_hull hx
        rw [eN, cv c c1] at h
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (c0 v) (Nn v)).1 ((mul_eq_zero.1 h).resolve_left S0.ne')
        have cz : ∀ v, v ∉ g → c v = 0 := fun v hv => (mul_eq_zero.1 (h2 v (Finset.mem_univ v))).resolve_right fun q => hv ((Nz v).1 q)
        have e1 : ∑ v ∈ Finset.univ.filter (· ∈ g), c v = 1 := by
          rw [← c1]; exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => cz v fun q => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
        have e2 : ∑ v ∈ Finset.univ.filter (· ∈ g), c v • w v = ∑ v, c v • w v :=
          Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by rw [cz v fun q => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩), zero_smul]
        rw [← e2]
        exact (convex_convexHull ℝ _).sum_mem (fun v _ => c0 v) e1 fun v hv => subset_convexHull ℝ _ ⟨v, (Finset.mem_filter.1 hv).2, rfl⟩
      · intro h
        have : convexHull ℝ (w '' g) ⊆ {x | N ⬝ᵥ ve x = 0} := by
          refine convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact (Nz v).2 hv) ?_
          have e : {x : Fin (n + 1) → ℝ | N ⬝ᵥ ve x = 0} = {x | (dotProductBilin ℝ ℝ (fun i : Fin (n + 1) => N i.succ)) x = -N 0} := by
            ext x
            have : N ⬝ᵥ ve x = N 0 + (fun i : Fin (n + 1) => N i.succ) ⬝ᵥ x := by rw [← ax]; exact congrArg (· ⬝ᵥ ve x) (Fin.cons_self_tail N).symm
            show N ⬝ᵥ ve x = 0 ↔ (fun i : Fin (n + 1) => N i.succ) ⬝ᵥ x = -N 0
            rw [this]; constructor <;> intro h <;> linarith
          rw [e]; exact convex_hyperplane (LinearMap.isLinear _) _
        rw [eN, show N ⬝ᵥ ve x = 0 from this h, mul_zero]
    · rw [eN, ← Nz v]; exact ⟨fun h => (mul_eq_zero.1 h).resolve_left S0.ne', fun h => by rw [h, mul_zero]⟩

end PaperM
