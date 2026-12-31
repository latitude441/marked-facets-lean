/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FlagChange
public import Library.MarkedFacetsExact.StepProduct
public import Library.TwoFacetsEverySpace.NearMatrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A null-homotopic semialgebraic matrix of any size is a product of elementary matrices.
`CD S`, `CDT S`: the continuous functions on S, on [0,1] x S, that are semialgebraic with real algebraic coefficients. `Dn (y in S)`: S is such a set. `NullG (CDT S) M`: there are a constant matrix K and H: [0,1] x S -> invertible D x D matrices with entries in CDT S, H(0,y) = K, H(1,y) = M(y). `Ep F M`: M is a product of matrices 1 + f E_ij (i not j), positive diagonal matrices and permutation matrices, all with entries in F; the number of factors does not depend on y.
(1) `ep_pull`: the factorizations are over a basic set with regular functions. A factorization of the UNIVERSAL matrix over a basic set B of matrices gives one for every map S -> B with entries in F, because a regular function of functions in F is in F. (2) `ep_near`: B = {N: |N_ij - 1_ij| < 2^(-D-2)}; the elimination `gen_near` factors the universal matrix. `ep_tri`: the same with B = upper triangular matrices with positive diagonal (`gen_tri`). (3) `ep_ort`: a constant orthogonal matrix C. Take a rational R with |R - C| < 2^(-D-2) / D. By (4) C^T R is near 1, so R^T C is, so it is a product; R^T is invertible, and C = (R^T)^(-1) (R^T C); a rational invertible matrix is a product (`gen_con`; here D >= 2 is used, for the sign). (4) `ent_near`: for A orthogonal the entry (i,j) of A^T B - 1 = A^T (B - A) is at most the sum over l of |B_lj - A_lj|, because the entries of A are at most 1; no factor D appears. (5) `ep_null`: write M = q(M) r(M), Gram-Schmidt (`qf`, `rf`): r is upper triangular with positive diagonal: `ep_tri`. The path O(t,y) = q(H(t,y)) is orthogonal with entries at most 1. The `osc_steps` gives csa functions 0 = u_0, .., u_m = 1 on S so that the SUM of all |O(u_(i+1)(y),y) - O(u_i(y),y)| is below 2^(-D-2). By (4) and (2) each quotient O(u_i)^T O(u_(i+1)) is a product, and O(u_0) = q(K) is constant: (3). (6) `null_univ`: H(t,y) = M(t y).

Notes on the statements. S need not be closed, bounded or connected. The bound 2^(-D-2) is only a convenient one.
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `ep_null`: D >= 2, S semialgebraic, M null-homotopic: then `Ep (CD S) M`.
* `null_univ`: over S = R^k each M with invertible values and entries in CD is null-homotopic.
* `ep_pull`: A UNIVERSAL PRODUCT PULLS BACK: a product over a basic set gives a product over S along any map with coordinates in the class
* `ep_near`: near the identity
* `ep_tri`: upper triangular with positive diagonal
* `ep_ort`: a constant orthogonal matrix with entries in the class
* `ep_seq`: a chain of orthogonal matrices with small steps, from a constant one
-/

/-! # Marked faces every dim: matrix product

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.De

open PT4.Dm

open PT4.Jc (FunCls DF CD CDT cdt_cls Dn cu Jm osc_steps)

open PT4.Jf (cd_cls)

open PT4.Jl (cls_sum cls_sub cls_neg cls_zero cls_one cls_dot)

open PT4.Fp (Reg)

open PT4.Cif (Gen gen_near gen_con)

open PT4.Cnc (Ort ort_abs qf rf qf_ort qf_rf rf_tri rf_pos qf_c rf_c gen_tri)

open PT4.Dma.C1 (NullG)

attribute [local instance] Classical.propDecidable

variable {D : ℕ}

section cls

variable {S : Type} {F : Set (S → ℝ)}

theorem Ep.mul {M N : S → Matrix (Fin D) (Fin D) ℝ} (hM : Ep F M) (hN : Ep F N) : Ep F fun y => M y * N y := by
  induction hN with
  | one => simpa using hM
  | ele i j ij f fr _ ih => simpa only [Matrix.mul_assoc] using ih.ele i j ij f fr
  | dia t tr t0 _ ih => simpa only [Matrix.mul_assoc] using ih.dia t tr t0
  | prm sg _ ih =>
    convert ih.prm sg using 1
    funext y; ext i j; simp [Matrix.mul_apply]

theorem Ep.det {M : S → Matrix (Fin D) (Fin D) ℝ} (h : Ep F M) (y : S) : (M y).det ≠ 0 := by
  induction h with
  | one => simp
  | ele i j ij f _ _ ih => rw [det_mul, det_transvection_of_ne i j ij, mul_one]; exact ih
  | dia t _ t0 _ ih => rw [det_mul, det_diagonal]; exact mul_ne_zero ih (Finset.prod_ne_zero_iff.2 fun i _ => (t0 y i).ne')
  | prm sg _ ih =>
    rw [show (fun y => _) y = _ from rfl, det_permute']
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign sg) with q | q <;> rw [q] <;> norm_num) ih

theorem cls_ev (hF : FunCls F) {s : Type} {φ : S → s → ℝ} (hφ : ∀ i, (fun y => φ y i) ∈ F) (p : MvPolynomial s ℚ) : (fun y => ev (φ y) p) ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [ev, MvPolynomial.aeval_C]; exact hF.con _ (isAlgebraic_algebraMap a)
  | add p q hp hq => simp only [ev, map_add] at hp hq ⊢; exact hF.add _ hp _ hq
  | mul_X p i hp => simp only [ev, map_mul, MvPolynomial.aeval_X] at hp ⊢; exact hF.mul _ hp _ (hφ i)

theorem cls_reg (hF : FunCls F) {s : Type} {E H : Finset (MvPolynomial s ℚ)} {φ : S → Basic E H} (hφ : ∀ i, (fun y => (φ y).1 i) ∈ F) {f : Basic E H → ℝ} (hf : Reg E H f) : (fun y => f (φ y)) ∈ F := by
  obtain ⟨p, q, h⟩ := hf
  have : (fun y => f (φ y)) = fun y => ev (φ y).1 p * (ev (φ y).1 q)⁻¹ := funext fun y => by rw [(h (φ y)).2, div_eq_mul_inv]
  rw [this]; exact hF.mul _ (cls_ev hF hφ p) _ (hF.inv _ (cls_ev hF hφ q) fun y => (h (φ y)).1)

/-- A UNIVERSAL PRODUCT PULLS BACK: a product over a basic set gives a product over S along any map with coordinates in the class -/
theorem ep_pull (hF : FunCls F) {s : Type} {E H : Finset (MvPolynomial s ℚ)} {φ : S → Basic E H} (hφ : ∀ i, (fun y => (φ y).1 i) ∈ F) {M : Basic E H → Matrix (Fin D) (Fin D) ℝ} (h : Gen E H M) : Ep F fun y => M (φ y) := by
  induction h with
  | one => exact .one
  | ele k i ki f fr _ ih =>
    have := (Ep.one (F := F) (D := D)).ele k i ki _ (cls_reg hF hφ fr)
    simpa only [Matrix.one_mul] using this.mul ih
  | dia t tr t0 _ ih =>
    have := (Ep.one (F := F) (D := D)).dia (fun y => t (φ y)) (fun i => cls_reg hF hφ (tr i)) fun y => t0 _
    simpa only [Matrix.one_mul] using this.mul ih
  | @prm M sg _ ih =>
    have := ((Ep.one (F := F) (D := D)).prm sg.symm).mul ih
    convert this using 1
    funext y; ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Equiv.eq_symm_apply]

/-- near the identity -/
theorem ep_near (hF : FunCls F) {N : S → Matrix (Fin D) (Fin D) ℝ} (Nr : ∀ i j, (fun y => N y i j) ∈ F) (h : ∀ y i j, |N y i j - if i = j then 1 else 0| < (1 / 2 : ℝ) ^ (D + 2)) : Ep F N := by
  let X : Fin D × Fin D → MvPolynomial (Fin D × Fin D) ℚ := fun q => MvPolynomial.X q - MvPolynomial.C (if q.1 = q.2 then 1 else 0)
  let e : MvPolynomial (Fin D × Fin D) ℚ := MvPolynomial.C ((1 / 2 : ℚ) ^ (D + 2))
  let H : Finset (MvPolynomial (Fin D × Fin D) ℚ) := (Finset.univ.image fun q => e - X q) ∪ Finset.univ.image fun q => e + X q
  have vX : ∀ (z : Fin D × Fin D → ℝ) q, ev z (X q) = z q - if q.1 = q.2 then 1 else 0 := fun z q => by
    simp only [ev, X, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]; split_ifs <;> simp
  have ve : ∀ z : Fin D × Fin D → ℝ, ev z e = (1 / 2 : ℝ) ^ (D + 2) := fun z => by simp [ev, e]
  have vs : ∀ (z : Fin D × Fin D → ℝ) (a b : MvPolynomial (Fin D × Fin D) ℚ), ev z (a - b) = ev z a - ev z b := fun z a b => map_sub _ _ _
  have va : ∀ (z : Fin D × Fin D → ℝ) (a b : MvPolynomial (Fin D × Fin D) ℚ), ev z (a + b) = ev z a + ev z b := fun z a b => map_add _ _ _
  let φ : S → Basic ∅ H := fun y => ⟨fun q => N y q.1 q.2, fun f hf => absurd hf (Finset.notMem_empty f), fun f hf => by
    rcases Finset.mem_union.1 hf with hf | hf <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hf <;> have := abs_lt.1 (h y q.1 q.2)
    · rw [vs, ve, vX]; linarith [this.2]
    · rw [va, ve, vX]; linarith [this.1]⟩
  have G := gen_near (E := ∅) (H := H) D ∅ (by simp) (fun z => Matrix.of fun i j => z.1 (i, j)) (fun i j => ⟨MvPolynomial.X (i, j), 1, fun z => by simp [ev]⟩) (fun y i j q => by simp at q) fun z i j => by
    have h1 := z.2.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q => e - X q) (Finset.mem_univ (i, j))))
    have h2 := z.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun q => e + X q) (Finset.mem_univ (i, j))))
    rw [vs, ve, vX] at h1; rw [va, ve, vX] at h2
    show |z.1 (i, j) - _| ≤ _
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only at h1 h2 <;> linarith
  exact ep_pull hF (φ := φ) (fun q => Nr q.1 q.2) G

/-- upper triangular with positive diagonal -/
theorem ep_tri (hF : FunCls F) {N : S → Matrix (Fin D) (Fin D) ℝ} (Nr : ∀ i j, (fun y => N y i j) ∈ F) (ht : ∀ y, (N y).BlockTriangular id) (hd : ∀ y i, 0 < N y i i) : Ep F N := by
  let E : Finset (MvPolynomial (Fin D × Fin D) ℚ) := (Finset.univ.filter fun q : Fin D × Fin D => q.2 < q.1).image MvPolynomial.X
  let H : Finset (MvPolynomial (Fin D × Fin D) ℚ) := Finset.univ.image fun i : Fin D => MvPolynomial.X (i, i)
  have vX : ∀ (z : Fin D × Fin D → ℝ) q, ev z (MvPolynomial.X q) = z q := fun z q => by simp [ev]
  let φ : S → Basic E H := fun y => ⟨fun q => N y q.1 q.2, fun f hf => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
    rw [vX]; exact ht y (Finset.mem_filter.1 hq).2, fun f hf => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
    rw [vX]; exact hd y i⟩
  have G := gen_tri (E := E) (H := H) (M := fun z => Matrix.of fun i j => z.1 (i, j)) (fun i j => ⟨MvPolynomial.X (i, j), 1, fun z => by simp [ev]⟩) (fun z i j hij => by
    have := z.2.1 _ (Finset.mem_image_of_mem MvPolynomial.X (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩))
    rwa [vX] at this) fun z i => by
    have := z.2.2 _ (Finset.mem_image_of_mem (fun i : Fin D => MvPolynomial.X (i, i)) (Finset.mem_univ i))
    rwa [vX] at this
  exact ep_pull hF (φ := φ) (fun q => Nr q.1 q.2) G

theorem ep_rat (hF : FunCls F) (hD : 2 ≤ D) (K : Matrix (Fin D) (Fin D) ℚ) (h : K.det ≠ 0) : Ep F fun _ : S => K.map ((↑) : ℚ → ℝ) := by
  let φ : S → Basic (s := Empty) ∅ ∅ := fun _ => ⟨fun i => i.elim, fun f hf => absurd hf (Finset.notMem_empty f), fun f hf => absurd hf (Finset.notMem_empty f)⟩
  exact ep_pull hF (φ := φ) (fun i => i.elim) (gen_con hD K h)

theorem ent_near {A B : Matrix (Fin D) (Fin D) ℝ} (hA : (fun i j => A i j) ∈ Ort D) {c : ℝ} (h : ∀ j, ∑ l, |B l j - A l j| < c) (i j) : |(Aᵀ * B) i j - if i = j then 1 else 0| < c := by
  have e : (Aᵀ * B) i j - (if i = j then 1 else 0) = ∑ l, A l i * (B l j - A l j) := by
    have h1 : ∑ l, A l i * A l j = if i = j then 1 else 0 := by
      have := congrFun (congrFun (show Aᵀ * A = 1 from hA) i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
    rw [Matrix.mul_apply, ← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply]; ring
  rw [e]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)).trans_lt (h j)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ort_abs hA l i)

/-- a constant orthogonal matrix with entries in the class -/
theorem ep_ort (hF : FunCls F) (hD : 2 ≤ D) {C : Matrix (Fin D) (Fin D) ℝ} (hC : (fun i j => C i j) ∈ Ort D) (Cr : ∀ i j, (fun _ : S => C i j) ∈ F) : Ep F fun _ : S => C := by
  rcases isEmpty_or_nonempty S with em | ⟨⟨y0⟩⟩
  · convert Ep.one (F := F) (D := D) using 1
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have δ0 : (0 : ℝ) < (1 / 2) ^ (D + 2) / D := by positivity
  choose q hq using fun i j => exists_rat_near (C i j) δ0
  let R : Matrix (Fin D) (Fin D) ℚ := Matrix.of q
  let Rr : Matrix (Fin D) (Fin D) ℝ := R.map ((↑) : ℚ → ℝ)
  have h1 : ∀ i j, |(Cᵀ * Rr) i j - if i = j then 1 else 0| < (1 / 2 : ℝ) ^ (D + 2) := ent_near hC fun j => by
    have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    calc ∑ l, |Rr l j - C l j| < ∑ _l : Fin D, (1 / 2 : ℝ) ^ (D + 2) / D := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ => by rw [abs_sub_comm]; exact hq l j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ D0.ne']
  have P := ep_near hF (N := fun _ : S => Rrᵀ * C) (fun i j => by
    simp only [Matrix.mul_apply]
    exact cls_sum hF _ _ fun l _ => hF.mul _ (hF.con _ (isAlgebraic_algebraMap (A := ℝ) (q l i))) _ (Cr l j)) fun _ i j => by
    have := h1 j i
    rw [← Matrix.transpose_apply (Cᵀ * Rr), Matrix.transpose_mul, Matrix.transpose_transpose] at this
    simpa only [eq_comm] using this
  have dR : Rᵀ.det ≠ 0 := fun z => by
    have h2 := P.det y0
    rw [det_mul] at h2
    refine h2 (mul_eq_zero_of_left ?_ _)
    have := (Rat.castHom ℝ).map_det Rᵀ
    rw [z, map_zero] at this; exact this.symm
  have Q := (ep_rat (S := S) hF hD (Rᵀ)⁻¹ (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero dR)).mul P
  convert Q using 1
  funext _
  have e : (Rᵀ)⁻¹.map ((↑) : ℚ → ℝ) * Rrᵀ = 1 := by
    have := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul Rᵀ (isUnit_iff_ne_zero.2 dR))
    rw [map_mul, map_one] at this; exact this
  rw [← Matrix.mul_assoc, e, Matrix.one_mul]

/-- a chain of orthogonal matrices with small steps, from a constant one -/
theorem ep_seq (hF : FunCls F) (hD : 2 ≤ D) {m : ℕ} {Q : ℕ → S → Matrix (Fin D) (Fin D) ℝ} {C : Matrix (Fin D) (Fin D) ℝ} (r0 : ∀ k y, (fun i j => Q k y i j) ∈ Ort D) (r1 : ∀ k i j, (fun y => Q k y i j) ∈ F) (r2 : ∀ y, Q 0 y = C)
    (r4 : ∀ k < m, ∀ y j, ∑ l, |Q (k + 1) y l j - Q k y l j| < (1 / 2 : ℝ) ^ (D + 2)) : ∀ k ≤ m, Ep F (Q k) := fun k => by
  rcases isEmpty_or_nonempty S with em | ⟨⟨y0⟩⟩
  · intro _; convert Ep.one (F := F) (D := D) using 1
  induction k with
  | zero =>
    intro _
    have e : Q 0 = fun _ => C := funext r2
    rw [e]
    exact ep_ort hF hD (by have := r0 0 y0; rwa [r2] at this) fun i j => by have := r1 0 i j; simpa only [r2] using this
  | succ k ih =>
    intro hk
    have st := ep_near hF (N := fun y => (Q k y)ᵀ * Q (k + 1) y) (fun i j => by
      simp only [Matrix.mul_apply]
      exact cls_sum hF _ _ fun l _ => hF.mul _ (r1 k l i) _ (r1 (k + 1) l j)) fun y => ent_near (r0 k y) (r4 k (by omega) y)
    convert (ih (by omega)).mul st using 1
    funext y
    rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (show (Q k y)ᵀ * Q k y = 1 from r0 k y), Matrix.one_mul]

end cls

section sa

variable {k : Type} [Finite k] {S : Set (k → ℝ)}

/-- **NULL-HOMOTOPIC GIVES A PRODUCT**, for the continuous semialgebraic functions on any definable set S, every size D >= 2 -/
theorem ep_null (hD : 2 ≤ D) (hS : Dn fun y => y ∈ S) {M : S → Matrix (Fin D) (Fin D) ℝ} (N : NullG (CDT S) M) : Ep (CD S) M := by
  have hG := cdt_cls S
  have hF := cd_cls S
  obtain ⟨K, H, h1, h2, h3, h4⟩ := N
  have hM : ∀ i j, (fun y => M y i j) ∈ CD S := fun i j => by simpa only [h4] using PT4.Cbs.cdt_end (h1 i j)
  have h0 : ∀ y, (M y).det ≠ 0 := fun y => by rw [← h4]; exact h2 _
  let O : I × S → Matrix (Fin D) (Fin D) ℝ := fun x => qf (H x)
  have Oo : ∀ x, (fun i j => O x i j) ∈ Ort D := fun x => qf_ort (h2 x)
  have eR : ∀ i j, (fun x => O x i j) ∈ CDT S := qf_c hG h1 h2
  obtain ⟨ε, ε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < (1 / 2) ^ (D + 2) / 2 by positivity)
  have ε0' : (0 : ℚ) < ε := by exact_mod_cast ε0
  choose cR f' hf' ef using eR
  let cp : ℝ → ℝ := fun t => max 0 (min 1 t)
  let pj : ℝ → I := Set.projIcc 0 1 zero_le_one
  have pv : ∀ t, ((pj t : I) : ℝ) = cp t := fun t => Set.coe_projIcc 0 1 zero_le_one t
  let G : Fin D × Fin D → (k ⊕ Unit → ℝ) → ℝ := fun q z => max (-1) (min (f' q.1 q.2 (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) 1)
  have Gd : ∀ q, DF (G q) := fun q => by
    have h1 := (hf' q.1 q.2).comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ()))) (by
      rintro (i | i)
      · exact DF.crd _
      · have := (DF.rat (k := k ⊕ Unit) 0).max ((DF.rat 1).min (DF.crd (.inr ())))
        simp only [Rat.cast_zero, Rat.cast_one] at this
        exact this)
    have e' : (fun z : k ⊕ Unit → ℝ => f' q.1 q.2 (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) = fun z => f' q.1 q.2 fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ())) : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [← e'] at h1
    have := (DF.rat (k := k ⊕ Unit) (-1)).max (h1.min (DF.rat 1))
    simpa only [Rat.cast_neg, Rat.cast_one] using this
  have Gb : ∀ q z, |G q z| ≤ 1 := fun q z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have Gv : ∀ q (y : S) t, cu G S q y t = O (pj t, y) q.1 q.2 := fun q y t => by
    show max (-1) (min (f' q.1 q.2 (Sum.elim y.1 fun _ => cp t)) 1) = _
    have h := ef q.1 q.2 (pj t, y)
    simp only [pv] at h
    rw [h]
    have := abs_le.1 (ort_abs (Oo (pj t, y)) q.1 q.2)
    rw [min_eq_left this.2, max_eq_right this.1]
  have Gc : ∀ q, Continuous fun p : S × ℝ => cu G S q p.1 p.2 := fun q => by
    simp only [Gv]
    exact (cR q.1 q.2).comp ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  obtain ⟨m, u, uc, ud, u01, u0, um, uj⟩ := osc_steps hS Gd Gb Gc ε0'
  let Q : ℕ → S → Matrix (Fin D) (Fin D) ℝ := fun k y => O (pj (u k y), y)
  have Qv : ∀ k y i j, Q k y i j = cu G S (i, j) y (u k y) := fun k y i j => (Gv (i, j) y (u k y)).symm
  have p0 : pj 0 = 0 := Set.projIcc_left _
  have p1 : pj 1 = 1 := Set.projIcc_right _
  have Q0 : ∀ y, Q 0 y = qf K := fun y => by
    show qf (H (pj (u 0 y), y)) = _; rw [u0, p0, h3]
  have Qm : Q m = fun y => qf (M y) := funext fun y => by
    show qf (H (pj (u m y), y)) = _; rw [um, p1, h4]
  have Qe : ∀ k i j, (fun y => Q k y i j) ∈ CD S := fun n i j => by
    simp only [Qv]
    refine ⟨(Gc (i, j)).comp (continuous_id.prodMk (uc n)), ?_⟩
    obtain ⟨u', h1, h2⟩ := ud n
    refine ⟨_, (Gd (i, j)).comp (f := Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u') (by rintro (i | i); exacts [DF.crd _, h1]), fun y => ?_⟩
    refine Eq.trans ?_ (congrArg (fun t => G (i, j) (Sum.elim y.1 fun _ => t)) (h2 y))
    have q : (fun a => (Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u' : k ⊕ Unit → (k → ℝ) → ℝ) a y.1) = Sum.elim y.1 fun _ => u' y.1 := funext fun a => by rcases a with a | a <;> rfl
    exact congrArg (G (i, j)) q
  have A : Ep (CD S) (Q m) := ep_seq hF hD (Q := Q) (m := m) (fun k y => Oo _) Qe Q0 (fun n hn y j => by
    have h1 := uj n hn y
    have h2 : ∑ l, |Q (n + 1) y l j - Q n y l j| ≤ Jm (cu G S) y (u n y) (u (n + 1) y) := by
      simp only [Qv]
      unfold Jm
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun l _ => Finset.single_le_sum (f := fun j => |cu G S (l, j) y (u (n + 1) y) - cu G S (l, j) y (u n y)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith) m le_rfl
  rw [Qm] at A
  have B := ep_tri hF (N := fun y => rf (M y)) (rf_c hF hM h0) (fun y => rf_tri (h0 y)) fun y i => rf_pos (h0 y) i
  convert A.mul B using 1
  funext y; exact qf_rf (h0 y)

/-- over R^k every semialgebraic family of invertible matrices is null-homotopic -/
theorem null_univ {M : ↥(Set.univ : Set (k → ℝ)) → Matrix (Fin D) (Fin D) ℝ} (hM : ∀ i j, (fun y => M y i j) ∈ CD (Set.univ : Set (k → ℝ))) (h0 : ∀ y, (M y).det ≠ 0) : NullG (CDT (Set.univ : Set (k → ℝ))) M := by
  refine ⟨M ⟨0, trivial⟩, fun x => M ⟨fun i => x.1.1 * x.2.1 i, trivial⟩, fun i j => ?_, fun x => h0 _, fun y => ?_, fun y => ?_⟩
  · obtain ⟨c, a, a1, a2⟩ := hM i j
    refine ⟨c.comp (Continuous.subtype_mk (continuous_pi fun i => (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _), _, a1.comp (f := fun i z => z (.inr ()) * z (.inl i)) fun i => (DF.crd _).mul (DF.crd _), fun x => ?_⟩
    exact a2 ⟨fun i => x.1.1 * x.2.1 i, trivial⟩
  · show M _ = M _
    congr 1; exact Subtype.ext (funext fun i => by show ((0 : I) : ℝ) * _ = 0; simp)
  · show M _ = M _
    congr 1; exact Subtype.ext (funext fun i => by show ((1 : I) : ℝ) * _ = _; simp)

end sa

end PT4.De
