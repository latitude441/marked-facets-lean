/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.TruncFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `R0`: The matrix with the rows α_(φ i), i = 0, ..., D + 1. `R1`: The matrix with the rows α_∅ and W_(φ i), i = 1, ..., D + 1. `uu`: THE VERTEX u_φ, by Cramer's rule: α_∅ = 1 and W_(φ i) = 0. `Bd`: C is a common bound for the values that occur and for the inverses of the positive ones. `Ep`: Each number e (r + 1) is small compared with e r. In the paper e (r) is e_(r-1); e (D + 1) = 0.

=== STATEMENTS
* stp : One step down in the span of a flag
* ww_lt : The signs of α_ρ on the dual basis
* bnd : The bound for a solution of the equations of a flag
* not1 : The first member of a flag of X' is not in the marked part of a face
* uu_pos : THE SIGNS AT u_φ: the forms of the faces outside the flag are positive
* mk_sg : The signs at the marked vertices
* chn1 : The tight forms belong to a chain
-/

/-! # Marked facet steps: trunc vertices

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Trunc

open PT4.Dm

open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono zero_span)

open PT4.Mk (Cov inter_face eq_of_rk coatom dec)

open PT4.Au (Fl Adj)

open PT4.Fac (fcv)

section forms

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

theorem al_dot (τ : Set V) (z : EV (D + 2)) : al T l τ ⬝ᵥ z = ∑ f, (open Classical in if τ ⊆ Zf T f then l f ⬝ᵥ z else 0) := by
  classical
  unfold al
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]

theorem al_nn {z : EV (D + 2)} (h : ∀ f, 0 ≤ l f ⬝ᵥ z) (τ : Set V) : 0 ≤ al T l τ ⬝ᵥ z := by
  classical
  rw [al_dot]; exact Finset.sum_nonneg fun f _ => by split_ifs; exacts [h f, le_rfl]

theorem al_anti {z : EV (D + 2)} (h : ∀ f, 0 ≤ l f ⬝ᵥ z) {τ τ' : Set V} (k : τ' ⊆ τ) : al T l τ ⬝ᵥ z ≤ al T l τ' ⬝ᵥ z := by
  classical
  rw [al_dot, al_dot]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases q : τ ⊆ Zf T f
  · rw [if_pos q, if_pos (k.trans q)]
  · rw [if_neg q]; split_ifs; exacts [h f, le_rfl]

theorem al_ge {z : EV (D + 2)} (h : ∀ f, 0 ≤ l f ⬝ᵥ z) {τ : Set V} {f : Φ} (k : τ ⊆ Zf T f) : l f ⬝ᵥ z ≤ al T l τ ⬝ᵥ z := by
  classical
  rw [al_dot]
  have := Finset.single_le_sum (f := fun f => if τ ⊆ Zf T f then l f ⬝ᵥ z else 0) (fun f _ => by split_ifs; exacts [h f, le_rfl]) (Finset.mem_univ f)
  rwa [if_pos k] at this

theorem al_in (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {τ : Set V} {v : V} (h : v ∈ τ) : al T l τ ⬝ᵥ x v = 0 := by
  classical
  rw [al_dot]; exact Finset.sum_eq_zero fun f _ => by split_ifs with q; exacts [(tb f v).2 (q h), rfl]

theorem al_pos (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {τ : Set V} (hτ : Fa T τ) {v : V} (h : v ∉ τ) : 0 < al T l τ ⬝ᵥ x v := by
  obtain ⟨f, f1, f2⟩ := in_fac tb hτ h
  exact lt_of_lt_of_le (lt_of_le_of_ne (P.nn f v) fun q => f2 ((tb f v).1 q.symm)) (al_ge (fun f => P.nn f v) f1)

theorem al_fac (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (f : Φ) : al T l (Zf T f) = l f := by
  classical
  unfold al
  rw [Finset.sum_eq_single f (fun g _ hg => if_neg fun q => hg (fac_le P tb q)) (fun h => (h (Finset.mem_univ _)).elim), if_pos subset_rfl]

theorem sig0 (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {z : EV (D + 2)} (h : ∀ f, 0 ≤ l f ⬝ᵥ z) (h0 : al T l ∅ ⬝ᵥ z = 0) : z = 0 := by
  obtain ⟨c, c0, hc⟩ := P.comp z h
  have : ∀ v, 0 < al T l ∅ ⬝ᵥ x v := fun v => al_pos P tb ((fa_vf P tb _).2 (v0 P)) (Set.notMem_empty v)
  rw [hc, sdt] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (c0 v) (this v).le).1 h0
  rw [hc]
  exact Finset.sum_eq_zero fun v hv => by rw [(mul_eq_zero.1 (h1 v hv)).resolve_right (this v).ne', zero_smul]

/-! ### The basis that is dual to the forms of a flag -/
/-- the matrix with the rows α_(φ i), i = 0, ..., D + 1 -/
noncomputable def R0 (T : Φ → V → Prop) (l : Φ → EV (D + 2)) (φ : ℕ → Set V) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := of fun i => al T l (φ i.1)

/-- the matrix with the rows α_∅ and W_(φ i), i = 1, ..., D + 1 -/
noncomputable def R1 (T : Φ → V → Prop) (Mk : Set Φ) (l : Φ → EV (D + 2)) (e : ℕ → ℝ) (φ : ℕ → Set V) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  of fun i => al T l (φ i.1) - (if i.1 = 0 then 0 else e i.1) • al T l (φ i.1 ∩ mA T Mk)

noncomputable def ww (T : Φ → V → Prop) (l : Φ → EV (D + 2)) (φ : ℕ → Set V) (j : Fin (D + 2)) : EV (D + 2) := PT4.Pa.iv (R0 T l φ) *ᵥ Pi.single j 1

/-- THE VERTEX u_φ, by Cramer's rule: α_∅ = 1 and W_(φ i) = 0 -/
noncomputable def uu (T : Φ → V → Prop) (Mk : Set Φ) (l : Φ → EV (D + 2)) (e : ℕ → ℝ) (φ : ℕ → Set V) : EV (D + 2) := PT4.Pa.iv (R1 T Mk l e φ) *ᵥ Pi.single 0 1

theorem mul_iv {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (h : A.det ≠ 0) : A * PT4.Pa.iv A = 1 := by
  rw [PT4.Pa.iv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {φ : ℕ → Set V} (F : Fl x (D + 2) φ)

include P tb F

/-- one step down in the span of a flag -/
theorem stp {k : ℕ} (hk : k < D + 2) {z : EV (D + 2)} (hz : z ∈ Submodule.span ℝ (x '' φ (k + 1))) {v : V} (hv : v ∈ φ (k + 1)) (hv' : v ∉ φ k) : ∃ s : ℝ, ∃ u ∈ Submodule.span ℝ (x '' φ k), z = s • x v + u := by
  have c := F.1 k hk
  exact dec c.2.1.1 c.2.2.ge (ψ := vd (al T l (φ k))) (fun i hi => al_in tb hi) hv (al_pos P tb ((fa_vf P tb _).2 c.1) hv').ne' z hz

omit F in
theorem spz {τ : Set V} {z : EV (D + 2)} (hz : z ∈ Submodule.span ℝ (x '' τ)) {ρ : Set V} (h : τ ⊆ ρ) : al T l ρ ⬝ᵥ z = 0 :=
  zero_span (f := vd (al T l ρ)) (fun i hi => al_in tb (h hi)) z hz

theorem low {z : EV (D + 2)} : ∀ m k : ℕ, k + m = D + 2 → (∀ i, k ≤ i → i < D + 2 → al T l (φ i) ⬝ᵥ z = 0) → z ∈ Submodule.span ℝ (x '' φ k) := by
  intro m
  induction m with
  | zero =>
    intro k hk _
    rw [F.2 k (by omega), Set.image_univ, PT4.Ca.pol_span P]; trivial
  | succ m ih =>
    intro k hk h
    have h1 := ih (k + 1) (by omega) fun i a b => h i (by omega) b
    have c := F.1 k (by omega)
    obtain ⟨v, hv, hv'⟩ := Set.exists_of_ssubset c.2.1
    obtain ⟨s, u, hu, e⟩ := stp P tb F (show k < D + 2 by omega) h1 hv hv'
    have h2 := h k le_rfl (by omega)
    rw [e, dotProduct_add, dotProduct_smul, spz P tb hu subset_rfl, add_zero, smul_eq_mul] at h2
    rw [e, (mul_eq_zero.1 h2).resolve_right (al_pos P tb ((fa_vf P tb _).2 c.1) hv').ne', zero_smul, zero_add]; exact hu

theorem inj0 {z : EV (D + 2)} (h : ∀ i, i < D + 2 → al T l (φ i) ⬝ᵥ z = 0) : z = 0 := by
  have := low P tb F (D + 2) 0 (by omega) fun i _ => h i
  rw [F.zero (v0 P) (ru P), Set.image_empty, Submodule.span_empty] at this
  exact (Submodule.mem_bot ℝ).1 this

theorem det0 : (R0 T l φ).det ≠ 0 := fun q => by
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 q
  exact z0 (inj0 P tb F fun i hi => congrFun hz ⟨i, hi⟩)

theorem ww_al (i j : Fin (D + 2)) : al T l (φ i.1) ⬝ᵥ ww T l φ j = if i = j then 1 else 0 := by
  have : R0 T l φ *ᵥ ww T l φ j = Pi.single j 1 := by unfold ww; rw [mulVec_mulVec, mul_iv (det0 P tb F), one_mulVec]
  have := congrFun this i
  rw [Pi.single_apply] at this
  exact this

theorem expand (z : EV (D + 2)) : z = ∑ j : Fin (D + 2), (al T l (φ j.1) ⬝ᵥ z) • ww T l φ j := by
  rw [← sub_eq_zero]
  refine inj0 P tb F fun i hi => ?_
  rw [dotProduct_sub, sdt, Finset.sum_eq_single (⟨i, hi⟩ : Fin (D + 2)) (fun j _ hj => by rw [ww_al P tb F ⟨i, hi⟩ j, if_neg (Ne.symm hj), mul_zero]) (fun h => (h (Finset.mem_univ _)).elim), ww_al P tb F ⟨i, hi⟩, if_pos rfl, mul_one, sub_self]

theorem ww_sp (j : Fin (D + 2)) : ww T l φ j ∈ Submodule.span ℝ (x '' φ (j.1 + 1)) :=
  low P tb F (D + 2 - (j.1 + 1)) _ (by omega) fun i h1 h2 => by rw [ww_al P tb F ⟨i, h2⟩ j, if_neg (fun q => by rw [← q] at h1; simp at h1)]

/-- the signs of α_ρ on the dual basis -/
theorem ww_lt {ρ : Set V} {k : ℕ} (h : φ k ⊆ ρ) (j : Fin (D + 2)) (hj : j.1 < k) : al T l ρ ⬝ᵥ ww T l φ j = 0 := spz P tb (ww_sp P tb F j) ((fl_mono F hj).trans h)

theorem ww_pos {ρ : Set V} (hρ : Fa T ρ) {k : ℕ} (hk : k < D + 2) (h : φ k ⊆ ρ) (h' : ¬ φ (k + 1) ⊆ ρ) : 0 < al T l ρ ⬝ᵥ ww T l φ ⟨k, hk⟩ := by
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.1 h'
  have nv : v ∉ φ k := fun q => hv' (h q)
  obtain ⟨s, u, hu, e⟩ := stp P tb F hk (ww_sp P tb F ⟨k, hk⟩) hv nv
  have a := ww_al P tb F ⟨k, hk⟩ ⟨k, hk⟩
  rw [if_pos rfl, e, dotProduct_add, dotProduct_smul, spz P tb hu subset_rfl, add_zero, smul_eq_mul] at a
  have b := al_pos P tb ((fa_vf P tb _).2 (F.vf k)) nv
  have s0 : 0 < s := pos_of_mul_pos_left (by rw [a]; exact one_pos) b.le
  rw [e, dotProduct_add, dotProduct_smul, spz P tb hu h, add_zero, smul_eq_mul]
  exact mul_pos s0 (al_pos P tb hρ hv')

end forms

/-! ### The constant and the small numbers -/
/-- C is a common bound for the values that occur and for the inverses of the positive ones -/
structure Bd {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} (x : V → EV (D + 2)) (l : Φ → EV (D + 2)) (T : Φ → V → Prop) (Mk : Set Φ) (C : ℝ) : Prop where
  c1 : 1 ≤ C
  b1 : ∀ ρ v, al T l ρ ⬝ᵥ x v ≤ C
  b2 : ∀ ρ v, Fa T ρ → v ∉ ρ → 1 ≤ C * (al T l ρ ⬝ᵥ x v)
  b3 : ∀ (φ : Flg T Mk D) ρ j, |al T l ρ ⬝ᵥ ww T l φ.1 j| ≤ C
  b4 : ∀ (φ : Flg T Mk D) ρ, Fa T ρ → ∀ k (hk : k < D + 2), φ.1 k ⊆ ρ → ¬ φ.1 (k + 1) ⊆ ρ → 1 ≤ C * (al T l ρ ⬝ᵥ ww T l φ.1 ⟨k, hk⟩)

/-- each number e (r + 1) is small compared with e r. In the paper e (r) is e_(r-1); e (D + 1) = 0 -/
structure Ep (D : ℕ) (K : ℝ) (e : ℕ → ℝ) : Prop where
  z : e 0 = 1
  t : e (D + 1) = 0
  p : ∀ r, r ≤ D → 0 < e r
  s : ∀ r, r ≤ D → K * e (r + 1) ≤ e r

theorem Ep.nn {D : ℕ} {K : ℝ} {e : ℕ → ℝ} (E : Ep D K e) {r : ℕ} (h : r ≤ D + 1) : 0 ≤ e r := by
  by_cases q : r = D + 1
  · rw [q, E.t]
  · exact (E.p r (by omega)).le

theorem Ep.anti {D : ℕ} {K : ℝ} {e : ℕ → ℝ} (E : Ep D K e) (K1 : 1 ≤ K) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ D + 1) : e j ≤ e i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ((le_mul_of_one_le_left (E.nn hj) K1).trans (E.s j (by omega))).trans (ih (by omega))

section signs

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {C : ℝ} {e : ℕ → ℝ}

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (B : Bd x l T Mk C) (E : Ep D (16 * (D + 2) * C ^ 4) e)

theorem kk (B : Bd x l T Mk C) : (1 : ℝ) ≤ C ^ 3 ∧ C ^ 3 ≤ C ^ 4 ∧ C ^ 2 ≤ C ^ 4 ∧ C ≤ C ^ 4 ∧ 1 ≤ 16 * ((D : ℝ) + 2) * C ^ 4 := by
  have c := B.c1
  have h4 : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ c
  refine ⟨one_le_pow₀ c, pow_le_pow_right₀ c (by norm_num), pow_le_pow_right₀ c (by norm_num), le_self_pow₀ c (by norm_num), ?_⟩
  have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

include P tb B E

/-- the bound for a solution of the equations of a flag -/
theorem bnd (φ : Flg T Mk D) {z : EV (D + 2)} (h : ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ z = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ z)) :
    (∀ ρ, |al T l ρ ⬝ᵥ z| ≤ C * (2 * |al T l (φ.1 0) ⬝ᵥ z|)) ∧ ∀ i, 1 ≤ i → i ≤ D + 1 → |al T l (φ.1 i) ⬝ᵥ z| ≤ e i * (C * (2 * |al T l (φ.1 0) ⬝ᵥ z|)) := by
  have F := flg_fl P tb φ
  obtain ⟨k1, k2, k3, k4, k5⟩ := kk B
  have c := B.c1
  set S := ∑ j : Fin (D + 2), |al T l (φ.1 j.1) ⬝ᵥ z| with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a : ∀ ρ, |al T l ρ ⬝ᵥ z| ≤ C * S := fun ρ => by
    conv_lhs => rw [expand P tb F z, sdt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (B.b3 φ ρ j) (abs_nonneg _)
  have b : ∀ i, 1 ≤ i → i ≤ D + 1 → |al T l (φ.1 i) ⬝ᵥ z| ≤ e i * (C * S) := fun i h1 h2 => by
    rw [h i h1 h2, abs_mul, abs_of_nonneg (E.nn h2)]; exact mul_le_mul_of_nonneg_left (a _) (E.nn h2)
  have e1 : 0 ≤ e 1 := E.nn (by omega)
  have s1 : 16 * ((D : ℝ) + 2) * C ^ 4 * e 1 ≤ 1 := by have := E.s 0 (by omega); rwa [E.z] at this
  have c1 : S ≤ |al T l (φ.1 0) ⬝ᵥ z| + ((D : ℝ) + 2) * (e 1 * (C * S)) := by
    have : ∀ j : Fin (D + 2), |al T l (φ.1 j.1) ⬝ᵥ z| ≤ (if j = 0 then |al T l (φ.1 0) ⬝ᵥ z| else 0) + e 1 * (C * S) := fun j => by
      have n0 : 0 ≤ e 1 * (C * S) := by positivity
      by_cases q : j = 0
      · rw [if_pos q, q]; exact le_add_of_nonneg_right n0
      · have : j.1 ≠ 0 := fun k => q (Fin.ext k)
        rw [if_neg q, zero_add]
        exact (b j.1 (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right (E.anti k5 (by omega) (by omega)) (by positivity))
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (D + 2)), if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have c2 : S ≤ 2 * |al T l (φ.1 0) ⬝ᵥ z| := by
    have d0 : (0 : ℝ) ≤ (D : ℝ) + 2 := by positivity
    have h1 : ((D : ℝ) + 2) * (e 1 * C) ≤ 1 / 16 := by
      have : ((D : ℝ) + 2) * (e 1 * C) ≤ ((D : ℝ) + 2) * (e 1 * C ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k4 e1) d0
      nlinarith
    have h2 : ((D : ℝ) + 2) * (e 1 * (C * S)) ≤ 1 / 16 * S := by
      have := mul_le_mul_of_nonneg_right h1 S0; nlinarith
    linarith [abs_nonneg (al T l (φ.1 0) ⬝ᵥ z)]
  have c3 : C * S ≤ C * (2 * |al T l (φ.1 0) ⬝ᵥ z|) := mul_le_mul_of_nonneg_left c2 (by linarith)
  exact ⟨fun ρ => (a ρ).trans c3, fun i h1 h2 => (b i h1 h2).trans (mul_le_mul_of_nonneg_left c3 (E.nn h2))⟩

theorem r1_iff {φ : ℕ → Set V} {z : EV (D + 2)} (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D + 1) : (R1 T Mk l e φ *ᵥ z) ⟨i, by omega⟩ = al T l (φ i) ⬝ᵥ z - e i * (al T l (φ i ∩ mA T Mk) ⬝ᵥ z) := by
  show (al T l (φ i) - (if i = 0 then 0 else e i) • al T l (φ i ∩ mA T Mk)) ⬝ᵥ z = _
  rw [if_neg (by omega), sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem r1_0 {φ : ℕ → Set V} {z : EV (D + 2)} : (R1 T Mk l e φ *ᵥ z) 0 = al T l (φ 0) ⬝ᵥ z := by
  show (al T l (φ 0) - (if (0 : ℕ) = 0 then 0 else e 0) • al T l (φ 0 ∩ mA T Mk)) ⬝ᵥ z = _
  rw [if_pos rfl, zero_smul, sub_zero]

theorem r1_inj (φ : Flg T Mk D) {z : EV (D + 2)} (h0 : al T l (φ.1 0) ⬝ᵥ z = 0) (h : ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ z = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ z)) : z = 0 := by
  have := (bnd P tb B E φ h).1
  refine inj0 P tb (flg_fl P tb φ) fun i _ => abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
  have := this (φ.1 i)
  rwa [h0, abs_zero, mul_zero, mul_zero] at this

theorem det1 (φ : Flg T Mk D) : (R1 T Mk l e φ.1).det ≠ 0 := fun q => by
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 q
  refine z0 (r1_inj P tb B E φ ?_ fun i h1 h2 => ?_)
  · rw [← r1_0 P tb B E, hz]; rfl
  · rw [← sub_eq_zero, ← r1_iff P tb B E i h1 h2, hz]; rfl

theorem uu_eq (φ : Flg T Mk D) : al T l (φ.1 0) ⬝ᵥ uu T Mk l e φ.1 = 1 ∧ ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ uu T Mk l e φ.1 = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) := by
  have : R1 T Mk l e φ.1 *ᵥ uu T Mk l e φ.1 = Pi.single 0 1 := by unfold uu; rw [mulVec_mulVec, mul_iv (det1 P tb B E φ), one_mulVec]
  refine ⟨by rw [← r1_0 P tb B E, this, Pi.single_eq_same], fun i h1 h2 => ?_⟩
  rw [← sub_eq_zero, ← r1_iff P tb B E i h1 h2, this, Pi.single_eq_of_ne]
  exact fun q => by have := congrArg Fin.val q; simp at this; omega

/-- the first member of a flag of X' is not in the marked part of a face -/
theorem not1 (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (φ : Flg T Mk D) {τ : Set V} (h : Fa T τ) (n : τ ≠ Set.univ) : ¬ φ.1 1 ⊆ τ ∩ mA T Mk := fun q => by
  have := (φ.2.2.1 0 (by omega)).2
  rw [φ.2.1] at this
  rcases one τ h n with k | ⟨f, hf, k⟩
  · rw [k] at q; exact this.2 q
  · exact φ.2.2.2.2 ⟨f, hf, q.trans k⟩

omit P tb B E in
theorem inA_face {τ : Set V} (hτ : Fa T τ) (h : τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (h0 : Fa T ∅) : Fa T (τ ∩ mA T Mk) := by
  rcases h with k | ⟨f, hf, k⟩
  · rw [k]; exact h0
  · have : τ ∩ mA T Mk = τ ∩ Zf T f := Set.Subset.antisymm (fun v hv => ⟨hv.1, k hv⟩) fun v hv => ⟨hv.1, f, hf, hv.2⟩
    rw [this]
    obtain ⟨s, rfl⟩ := hτ
    refine ⟨insert f s, ?_⟩
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Zf, Set.forall_mem_insert]
    exact and_comm

theorem lob (φ : Flg T Mk D) {ρ : Set V} (hρ : Fa T ρ) {k : ℕ} (hk : k ≤ D) (h : φ.1 k ⊆ ρ) (h' : ¬ φ.1 (k + 1) ⊆ ρ) {a : ℝ} (a0 : 0 ≤ a) (ha : a ≤ al T l (φ.1 k) ⬝ᵥ uu T Mk l e φ.1) :
    a - ((D : ℝ) + 2) * (2 * C ^ 3 * e (k + 1)) ≤ C * (al T l ρ ⬝ᵥ uu T Mk l e φ.1) := by
  have F := flg_fl P tb φ
  obtain ⟨k1, k2, k3, k4, k5⟩ := kk B
  have c := B.c1
  obtain ⟨u0, u1⟩ := uu_eq P tb B E φ
  obtain ⟨-, bi⟩ := bnd P tb B E φ u1
  rw [u0, abs_one, mul_one] at bi
  set z := uu T Mk l e φ.1 with hz
  have e1 : 0 ≤ e (k + 1) := E.nn (by omega)
  have key : ∀ j : Fin (D + 2), (if j = ⟨k, by omega⟩ then a else 0) - 2 * C ^ 3 * e (k + 1) ≤ C * ((al T l (φ.1 j.1) ⬝ᵥ z) * (al T l ρ ⬝ᵥ ww T l φ.1 j)) := fun j => by
    have n0 : 0 ≤ 2 * C ^ 3 * e (k + 1) := by positivity
    rcases lt_trichotomy j.1 k with q | q | q
    · rw [ww_lt P tb F h j q, if_neg (fun t => by rw [t] at q; simp at q)]; simp; exact n0
    · have : j = ⟨k, by omega⟩ := Fin.ext q
      rw [if_pos this, this]
      have p := B.b4 φ ρ hρ k (by omega) h h'
      have : a ≤ (al T l (φ.1 k) ⬝ᵥ z) * (C * (al T l ρ ⬝ᵥ ww T l φ.1 ⟨k, by omega⟩)) := ha.trans (le_mul_of_one_le_right (a0.trans ha) p)
      calc a - 2 * C ^ 3 * e (k + 1) ≤ a := by linarith
        _ ≤ _ := this
        _ = _ := by ring
    · rw [if_neg (fun t => by rw [t] at q; simp at q), zero_sub]
      have p1 := bi j.1 (by omega) (by omega)
      have p2 := B.b3 φ ρ j
      have p3 : e j.1 ≤ e (k + 1) := E.anti k5 (by omega) (by omega)
      have p4 : |(al T l (φ.1 j.1) ⬝ᵥ z) * (al T l ρ ⬝ᵥ ww T l φ.1 j)| ≤ e (k + 1) * (C * 2) * C := by
        rw [abs_mul]
        exact mul_le_mul (p1.trans (mul_le_mul_of_nonneg_right p3 (by positivity))) p2 (abs_nonneg _) (by positivity)
      have p5 := (abs_le.1 p4).1
      have := mul_le_mul_of_nonneg_left p5 (show 0 ≤ C by linarith)
      calc _ = C * -(e (k + 1) * (C * 2) * C) := by ring
        _ ≤ _ := this
  have : C * (al T l ρ ⬝ᵥ z) = ∑ j : Fin (D + 2), C * ((al T l (φ.1 j.1) ⬝ᵥ z) * (al T l ρ ⬝ᵥ ww T l φ.1 j)) := by
    conv_lhs => rw [expand P tb F z, sdt]
    rw [Finset.mul_sum]
  rw [this]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => key j)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (⟨k, by omega⟩ : Fin (D + 2)), if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- THE SIGNS AT u_φ: the forms of the faces outside the flag are positive -/
theorem uu_pos (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (φ : Flg T Mk D) {ρ : Set V} (hρ : Fa T ρ) (ne : ρ ≠ ∅) (nu : ρ ≠ Set.univ) (no : ∀ i, 1 ≤ i → i ≤ D + 1 → φ.1 i ≠ ρ) :
    0 < al T l ρ ⬝ᵥ uu T Mk l e φ.1 ∧ 0 < al T l ρ ⬝ᵥ uu T Mk l e φ.1 - e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) := by
  classical
  have F := flg_fl P tb φ
  obtain ⟨k1, k2, k3, k4, k5⟩ := kk B
  have c := B.c1
  obtain ⟨u0, u1⟩ := uu_eq P tb B E φ
  obtain ⟨bi, -⟩ := bnd P tb B E φ u1
  rw [u0, abs_one, mul_one] at bi
  have fe : Fa T ∅ := (fa_vf P tb _).2 (v0 P)
  have vρ := (fa_vf P tb _).1 hρ
  have d0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  -- the last member of the flag in ρ
  have ex : ∃ k, ¬ φ.1 (k + 1) ⊆ ρ := ⟨D + 1, by rw [φ.2.2.2.1 (D + 1 + 1) (by omega)]; exact fun q => nu (Set.univ_subset_iff.1 q)⟩
  set k := Nat.find ex with hk
  have h' : ¬ φ.1 (k + 1) ⊆ ρ := Nat.find_spec ex
  have h : φ.1 k ⊆ ρ := by
    by_cases q : k = 0
    · rw [q, φ.2.1]; exact Set.empty_subset _
    · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hm]; exact not_not.1 (Nat.find_min ex (show m < k by omega))
  have st : φ.1 k ≠ ρ := fun q => by
    by_cases q0 : k = 0
    · rw [q0, φ.2.1] at q; exact ne q.symm
    · by_cases q1 : k ≤ D + 1
      · exact no k (by omega) q1 q
      · rw [φ.2.2.2.1 k (by omega)] at q; exact nu q.symm
  have rl := face_rk_lt (F.vf k) (lt_of_le_of_ne h st)
  have ru' := face_rk_lt vρ (lt_of_le_of_ne (Set.subset_univ _) nu)
  rw [ru P] at ru'
  have kD : k ≤ D := by
    by_contra q
    by_cases q1 : k ≤ D + 2
    · rw [F.rk_eq (ru P) q1] at rl; omega
    · rw [φ.2.2.2.1 k (by omega), ru P] at rl; omega
  rw [F.rk_eq (ru P) (show k ≤ D + 2 by omega)] at rl
  have ek := E.p k kD
  have e1 : 0 ≤ e (k + 1) := E.nn (by omega)
  have sk := E.s k kD
  -- the value of α at the member k of the flag
  have tk : e k ≤ 2 * C * (al T l (φ.1 k) ⬝ᵥ uu T Mk l e φ.1) := by
    by_cases q : k = 0
    · rw [q, u0, E.z]; linarith
    · have fk : Fa T (φ.1 k) := (φ.2.2.1 k (by omega)).1
      have nk : φ.1 k ≠ Set.univ := fun t => by have := (φ.2.2.1 k (by omega)).2; rw [t] at this; exact this.2 (Set.subset_univ _)
      have := lob P tb B E φ (inA_face fk (one _ fk nk) fe) (k := 0) (by omega) (by rw [φ.2.1]; exact Set.empty_subset _) (not1 P tb B E one φ fk nk) (a := 1) zero_le_one (by rw [u0])
      have s0 := E.s 0 (by omega)
      rw [E.z] at s0
      have e01 : 0 ≤ e (0 + 1) := E.nn (by omega)
      have : 1 ≤ 2 * C * (al T l (φ.1 k ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) := by
        have : ((D : ℝ) + 2) * (2 * C ^ 3 * e (0 + 1)) ≤ 1 / 8 := by
          have : ((D : ℝ) + 2) * (2 * C ^ 3 * e (0 + 1)) ≤ ((D : ℝ) + 2) * (2 * C ^ 4 * e (0 + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) e01) (by linarith)
          nlinarith
        linarith
      rw [u1 k (by omega) (by omega)]
      calc e k ≤ e k * (2 * C * (al T l (φ.1 k ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1)) := le_mul_of_one_le_right ek.le this
        _ = _ := by ring
  have c0 : 0 < C := by linarith
  have l1 := lob P tb B E φ hρ kD h h' (a := e k / (2 * C)) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have l2 : e k - 4 * ((D : ℝ) + 2) * C ^ 4 * e (k + 1) ≤ 2 * C ^ 2 * (al T l ρ ⬝ᵥ uu T Mk l e φ.1) := by
    have := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 2 * C by positivity)
    have q : 2 * C * (e k / (2 * C) - ((D : ℝ) + 2) * (2 * C ^ 3 * e (k + 1))) = e k - 4 * ((D : ℝ) + 2) * C ^ 4 * e (k + 1) := by field_simp; ring
    rw [q] at this; linarith
  have l3 : 3 / 4 * e k ≤ 2 * C ^ 2 * (al T l ρ ⬝ᵥ uu T Mk l e φ.1) := by linarith
  have c2 : 0 < 2 * C ^ 2 := by positivity
  refine ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) l3) c2.le, pos_of_mul_pos_right (a := 2 * C ^ 2) (lt_of_lt_of_le (show 0 < e k / 2 by linarith) ?_) c2.le⟩
  have m1 := (abs_le.1 (bi (ρ ∩ mA T Mk))).2
  have er : e (rk x ρ) ≤ e (k + 1) := E.anti k5 (by omega) (by omega)
  have er0 : 0 ≤ e (rk x ρ) := E.nn (by omega)
  have m2 : e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) ≤ e (k + 1) * (C * 2) := (mul_le_mul_of_nonneg_left m1 er0).trans (mul_le_mul_of_nonneg_right er (by positivity))
  have m3 : 2 * C ^ 2 * (e (k + 1) * (C * 2)) ≤ e k / 4 := by
    have : C ^ 3 * e (k + 1) ≤ C ^ 4 * e (k + 1) := mul_le_mul_of_nonneg_right k2 e1
    have q : 0 ≤ (D : ℝ) * (C ^ 4 * e (k + 1)) := by positivity
    have q' : 0 ≤ C ^ 4 * e (k + 1) := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left m2 c2.le
  rw [mul_sub]; linarith

/-- THE SIGNS AT THE MARKED VERTICES -/
theorem mk_sg {ρ : Set V} (hρ : Fa T ρ) (ne : ρ.Nonempty) (nu : ρ ≠ Set.univ) {a : V} (ha : a ∈ mA T Mk) : 0 ≤ (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ x a ∧ ((al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ x a = 0 ↔ a ∈ ρ) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := kk B
  have c := B.c1
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases q : a ∈ ρ
  · rw [al_in tb q, al_in tb (τ := ρ ∩ mA T Mk) ⟨q, ha⟩]; simp [q]
  · have vρ := (fa_vf P tb _).1 hρ
    have r1 := face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) ne.ne_empty.symm)
    have r2 := face_rk_lt vρ (lt_of_le_of_ne (Set.subset_univ _) nu)
    rw [ru P] at r2
    have s0 := E.s 0 (by omega)
    rw [E.z] at s0
    have e01 : 0 ≤ e (0 + 1) := E.nn (by omega)
    have er : e (rk x ρ) ≤ e (0 + 1) := E.anti k5 (by omega) (by omega)
    have er0 : 0 ≤ e (rk x ρ) := E.nn (by omega)
    have h1 := B.b2 ρ a hρ q
    have h2 := B.b1 (ρ ∩ mA T Mk) a
    have h3 := al_nn (T := T) (fun f => P.nn f a) (ρ ∩ mA T Mk)
    have h4 : e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ x a) ≤ e (0 + 1) * C := mul_le_mul er h2 h3 e01
    have d0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    have h5 : C * (e (0 + 1) * C) ≤ 1 / 2 := by
      have : C ^ 2 * e (0 + 1) ≤ C ^ 4 * e (0 + 1) := mul_le_mul_of_nonneg_right k3 e01
      have q : 0 ≤ (D : ℝ) * (C ^ 4 * e (0 + 1)) := by positivity
      have q' : 0 ≤ C ^ 4 * e (0 + 1) := by positivity
      nlinarith
    have : 0 < al T l ρ ⬝ᵥ x a - e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ x a) := by
      refine pos_of_mul_pos_right (a := C) ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C by linarith)
      rw [mul_sub]; linarith
    exact ⟨this.le, iff_of_false this.ne' q⟩

/-- THE TIGHT FORMS BELONG TO A CHAIN -/
theorem chn1 (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) {z : EV (D + 2)} (z0 : z ≠ 0) (hz : ∀ f, 0 ≤ l f ⬝ᵥ z) (hm : ∀ f ∈ Mk, 0 < l f ⬝ᵥ z)
    (hW : ∀ ρ, Fa T ρ → ρ.Nonempty → ρ ≠ Set.univ → ¬ InA T Mk ρ → 0 ≤ (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ z) {ρ ρ' : Set V} (h : Fa T ρ) (h' : Fa T ρ') (n : ρ ≠ Set.univ) (n' : ρ' ≠ Set.univ)
    (t : (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ z = 0) (t' : (al T l ρ' - e (rk x ρ') • al T l (ρ' ∩ mA T Mk)) ⬝ᵥ z = 0) : ρ ⊆ ρ' ∨ ρ' ⊆ ρ := by
  by_contra q
  push Not at q
  obtain ⟨k1, k2, k3, k4, k5⟩ := kk B
  have c := B.c1
  have v := (fa_vf P tb _).1 h
  have v' := (fa_vf P tb _).1 h'
  have vi := inter_face v v'
  have hi := (fa_vf P tb _).2 vi
  have ni : ρ ∩ ρ' ≠ Set.univ := fun k => n (Set.univ_subset_iff.1 (k ▸ Set.inter_subset_left))
  have r1 := face_rk_lt vi (lt_of_le_of_ne Set.inter_subset_left fun k => q.1 (k ▸ Set.inter_subset_right))
  have r2 := face_rk_lt vi (lt_of_le_of_ne Set.inter_subset_right fun k => q.2 (k ▸ Set.inter_subset_left))
  have r3 := face_rk_lt v (lt_of_le_of_ne (Set.subset_univ _) n)
  have r3' := face_rk_lt v' (lt_of_le_of_ne (Set.subset_univ _) n')
  rw [ru P] at r3 r3'
  set m := rk x (ρ ∩ ρ') with hm'
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] at t t'
  set Q := al T l (ρ ∩ ρ' ∩ mA T Mk) ⬝ᵥ z with hQ
  have Q0 : 0 ≤ Q := al_nn hz _
  have e1 : 0 ≤ e (m + 1) := E.nn (by omega)
  have a1 : al T l ρ ⬝ᵥ z ≤ e (m + 1) * Q := by
    rw [t]; exact mul_le_mul (E.anti k5 (by omega) (by omega)) (al_anti hz fun v hv => ⟨hv.1.1, hv.2⟩) (al_nn hz _) e1
  have a2 : al T l ρ' ⬝ᵥ z ≤ e (m + 1) * Q := by
    rw [t']; exact mul_le_mul (E.anti k5 (by omega) (by omega)) (al_anti hz fun v hv => ⟨hv.1.2, hv.2⟩) (al_nn hz _) e1
  have a3 : al T l (ρ ∩ ρ') ⬝ᵥ z ≤ C ^ 2 * (al T l ρ ⬝ᵥ z + al T l ρ' ⬝ᵥ z) := by
    obtain ⟨b, b0, hb⟩ := P.comp z hz
    rw [hb, sdt, sdt, sdt, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have n1 := al_nn (T := T) (fun f => P.nn f w) ρ
    have n2 := al_nn (T := T) (fun f => P.nn f w) ρ'
    rw [← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (b0 w)
    have bb := B.b1 (ρ ∩ ρ') w
    have c0 : 0 ≤ C := by linarith
    by_cases w1 : w ∈ ρ
    · by_cases w2 : w ∈ ρ'
      · rw [al_in tb (τ := ρ ∩ ρ') ⟨w1, w2⟩]; positivity
      · have := B.b2 ρ' w h' w2
        have := mul_le_mul_of_nonneg_left this c0
        nlinarith [mul_nonneg (mul_nonneg c0 c0) n1]
    · have := B.b2 ρ w h w1
      have := mul_le_mul_of_nonneg_left this c0
      nlinarith [mul_nonneg (mul_nonneg c0 c0) n2]
  have a4 : e m * Q ≤ al T l (ρ ∩ ρ') ⬝ᵥ z := by
    by_cases q0 : ρ ∩ ρ' = ∅
    · have : e m ≤ 1 := by rw [← E.z]; exact E.anti k5 (by omega) (by omega)
      rw [hQ, q0, Set.empty_inter]
      exact mul_le_of_le_one_left (al_nn hz _) this
    by_cases q1 : InA T Mk (ρ ∩ ρ')
    · obtain ⟨f, hf, k⟩ := q1
      have : ρ ∩ ρ' ∩ mA T Mk = ρ ∩ ρ' := Set.inter_eq_left.2 fun v hv => ⟨f, hf, k hv⟩
      have : e m ≤ 1 := by rw [← E.z]; exact E.anti k5 (by omega) (by omega)
      rw [hQ, ‹ρ ∩ ρ' ∩ mA T Mk = ρ ∩ ρ'›]
      exact mul_le_of_le_one_left (al_nn hz _) this
    · have := hW _ hi (Set.nonempty_iff_ne_empty.2 q0) ni q1
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
      linarith
  have em := E.p m (by omega)
  have sm := E.s m (by omega)
  have d0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have a5 : 2 * C ^ 2 * e (m + 1) ≤ e m / 2 := by
    have : C ^ 2 * e (m + 1) ≤ C ^ 4 * e (m + 1) := mul_le_mul_of_nonneg_right k3 e1
    have q : 0 ≤ (D : ℝ) * (C ^ 4 * e (m + 1)) := by positivity
    have q' : 0 ≤ C ^ 4 * e (m + 1) := by positivity
    nlinarith
  have a6 : e m * Q ≤ e m / 2 * Q := by
    have h1 : C ^ 2 * (al T l ρ ⬝ᵥ z + al T l ρ' ⬝ᵥ z) ≤ C ^ 2 * (e (m + 1) * Q + e (m + 1) * Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right a5 Q0
    calc e m * Q ≤ _ := a4.trans (a3.trans h1)
      _ = 2 * C ^ 2 * e (m + 1) * Q := by ring
      _ ≤ _ := h2
  have Qz : Q = 0 := by
    by_contra k
    have : 0 < Q := lt_of_le_of_ne Q0 (Ne.symm k)
    nlinarith [mul_pos em this]
  rcases one _ hi ni with k | ⟨f, hf, k⟩
  · rw [hQ, k] at Qz; exact z0 (sig0 P tb hz Qz)
  · have := al_ge (T := T) hz k
    rw [← hQ, Qz] at this
    exact absurd (hm f hf) (not_lt.2 this)

end signs

end PL.M6.Trunc
