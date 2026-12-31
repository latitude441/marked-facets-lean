/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FrameExtension
public import Library.MarkedFacesEveryDim.FreeSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Theorem G (8.2) for every D >= 2.
(G1) `ext_framesD`: matrices B_j over R^s inside W_m with B_j = A_j on S. (G2) The small simplex t_j(e) has the centre A_j e_0 and the edges e A_j e_k from its vertex 0. The forms <b_j0, .> / |b_j0| satisfy (P) at the first columns (Cauchy-Schwarz; the directions are different), so also at the t_j(e) for e > 0 small; over S we ask also lam_i < 1 on t_j(e) for i not j; the size over S is extended by `Tie`. (G3) Theorem R (`rFreeN`), then restrict to S: the small simplices are good. (G4) `slab_shrink`: a simplex T in the hyperplane h = 1 and c + t (T_k - T_0), t > 0, are joined by a slab: add (1/t - 1) T_0 to T_k, normalize, translate. With the flag simplex of the body q_j this joins t_j and q_j. (G5) For each index j0, one after the other, enlarge the cell j0 over the points w_v = q_v + d (q_v - c), c the mean, d > 0 small: all lam_i, i not j0, stay < 1. The q_v are inner points of the new cell: q_v = w_v / (1 + d) + (d / (1 + d)) c, and each vector of the class is a combination of the w_v with coefficients in the class. At the end q_j is inside the cell j, and the slabs of (G4) and of the enlargements are joined; the leaf lemma puts q_j in the place of the cell j.

Notes on the statements. `ThmGN D` for D >= 2, from `MoveN (D+1)` (small cones), `FlagSlab D` (the flag simplex), `SlabRnN (D+1)` (slabs over R^s, proved for D + 1 >= 3). The set is a nonempty closed basic set; the null-homotopy is a field of `JFD`. No realization is assumed.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `tv`: the small simplex round the first column of A: the vertices are clD A 0 + e d_u, with t_u - t_0 = e (column u) and the mean clD A 0
* `slab_shrink`: a simplex T in the hyperplane h = 1 and the simplex with the vertices c + t (T_k - T_0), 0 < t: joined by a slab
* `thmGN`: **THEOREM G** for every D >= 2, from the small cones, the flag simplex and the slabs over R^s
-/

/-! # Marked faces every dim: good system

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca unitInterval

open PT4.Ari

open PT4.Mx (CrnX)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb

section tools

variable {S : Type} {F : Set (S → ℝ)} {D : ℕ}

def clD (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (u : Fin (D + 1)) : EV (D + 1) := fun i => A i u

noncomputable def dv (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (u : Fin (D + 1)) : EV (D + 1) := (if u = 0 then 0 else clD A u) - (((D + 1 : ℕ) : ℝ)⁻¹) • ∑ k : Fin D, clD A k.succ

/-- the small simplex round the first column of A: the vertices are clD A 0 + e d_u, with t_u - t_0 = e (column u) and the mean clD A 0 -/
noncomputable def tv (e : ℝ) (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (u : Fin (D + 1)) : EV (D + 1) := clD A 0 + e • dv A u

theorem tv_dot (e : ℝ) (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (u : Fin (D + 1)) (p : EV (D + 1)) : p ⬝ᵥ tv e A u = p ⬝ᵥ clD A 0 + e * (p ⬝ᵥ dv A u) := by rw [tv, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem tv_dif (e : ℝ) (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) {u : Fin (D + 1)} (hu : u ≠ 0) : tv e A u - tv e A 0 = e • clD A u := by
  unfold tv dv; rw [ite_eq_right hu, ite_eq_left rfl, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, sub_zero]

theorem tv_sum (e : ℝ) (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : ∑ u, tv e A u = ((D + 1 : ℕ) : ℝ) • clD A 0 := by
  have h : ((D + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero D)
  have k : ∑ u, dv A u = 0 := by
    simp only [dv]
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ h, one_smul, Fin.sum_univ_succ, ite_eq_left rfl, zero_add, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => ite_eq_right (Fin.succ_ne_zero k)
  simp only [tv]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, k, smul_zero, add_zero, Finset.sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem tv_sp {e : ℝ} (e0 : e ≠ 0) {A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : A.det ≠ 0) (z : EV (D + 1)) (h : ∀ u, z ⬝ᵥ tv e A u = 0) : z = 0 := by
  have h0 : z ⬝ᵥ clD A 0 = 0 := by
    have : z ⬝ᵥ ∑ u, tv e A u = 0 := by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun u _ => h u
    rw [tv_sum, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero D))
  have h1 : ∀ u, u ≠ 0 → z ⬝ᵥ clD A u = 0 := fun u hu => by
    have : z ⬝ᵥ (tv e A u - tv e A 0) = 0 := by rw [dotProduct_sub, h, h, sub_zero]
    rw [tv_dif _ _ hu, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left e0
  by_contra z0
  refine hA (Matrix.exists_vecMul_eq_zero_iff.1 ⟨z, z0, funext fun u => ?_⟩)
  by_cases r : u = 0
  · subst r; exact h0
  · exact h1 u r

theorem dv_cv (hF : FunCls F) {A : S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ a b, (fun y => A y a b) ∈ F) (u : Fin (D + 1)) : CV F fun y => dv (A y) u := by
  have c : ∀ u, CV F fun y => clD (A y) u := fun u a => hA a u
  refine CV.sub hF ?_ (CV.smul hF (hF.con _ (alg_nat (D + 1))) (CV.sum hF fun k => c k.succ))
  by_cases r : u = 0
  · simp only [ite_eq_left r]; exact CV.zero hF
  · simp only [ite_eq_right r]; exact c u

theorem tv_cv (hF : FunCls F) {e : S → ℝ} (he : e ∈ F) {A : S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ a b, (fun y => A y a b) ∈ F) (u : Fin (D + 1)) : CV F fun y => tv (e y) (A y) u :=
  CV.add hF (fun a => hA a 0) (CV.smul hF he (dv_cv hF hA u))

theorem tv_good (hF : FunCls F) {e : S → ℝ} {A : S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {h : S → EV (D + 1)} (he : e ∈ F) (hA : ∀ a b, (fun y => A y a b) ∈ F) (e0 : ∀ y, 0 < e y) (A0 : ∀ y, (A y).det ≠ 0) (pos : ∀ y u, 0 < h y ⬝ᵥ tv (e y) (A y) u) :
    PT4.Jl.Good F h fun y u => tv (e y) (A y) u := ⟨tv_cv hF he hA, pos, fun y z hz => tv_sp (e0 y).ne' (A0 y) z hz⟩

/-- a simplex T in the hyperplane h = 1 and the simplex with the vertices c + t (T_k - T_0), 0 < t: joined by a slab -/
theorem slab_shrink (hF : FunCls F) (hD : 1 ≤ D) {h : S → EV (D + 1)} (hh : CV F h) {T : S → Fin (D + 1) → EV (D + 1)} (G : PT4.Jl.Good F h T) (h1 : ∀ y k, h y ⬝ᵥ T y k = 1) {t : S → ℝ} (ht : t ∈ F) (t0 : ∀ y, 0 < t y) {c : S → EV (D + 1)} (cF : CV F c) (c1 : ∀ y, h y ⬝ᵥ c y = 1) :
    Slab F h T fun y k => c y + t y • (T y k - T y 0) := by
  have tI : (fun y => (t y)⁻¹) ∈ F := hF.inv _ ht fun y => (t0 y).ne'
  have s1 := PT4.Jl.slab_add hF (by omega) hh G 0 (f := fun y _ => (t y)⁻¹ - 1) (fun _ => cls_sub hF tI (cls_one hF)) fun y k => by
    show 0 < h y ⬝ᵥ (if k = 0 then T y 0 else T y k + ((t y)⁻¹ - 1) • T y 0)
    split_ifs
    · rw [h1]; exact one_pos
    · rw [dotProduct_add, dotProduct_smul, h1, h1, smul_eq_mul, mul_one]; have := inv_pos.2 (t0 y); linarith
  have s2 := Slab.rel hF s1 (Equiv.refl _) (k := fun y u => if u = 0 then 1 else t y) (D'' := fun y k => T y 0 + t y • (T y k - T y 0)) (fun u => by
      by_cases r : u = 0
      · simp only [ite_eq_left r]; exact cls_one hF
      · simp only [ite_eq_right r]; exact ht) (fun y u => by split_ifs; exacts [one_pos, t0 y]) fun y u => by
    show _ = (if u = 0 then (1 : ℝ) else t y) • (if u = 0 then T y 0 else T y u + ((t y)⁻¹ - 1) • T y 0)
    split_ifs with r
    · rw [r, sub_self, smul_zero, add_zero, one_smul]
    · have := (t0 y).ne'
      funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  have s3 := PT4.Jl.Slab.trl hF hh s2 (d := fun y => c y - T y 0) (cF.sub hF (G.cl 0)) fun y => by rw [dotProduct_sub, c1, h1, sub_self]
  refine (iff_of_eq (congrArg (Slab F h T) (funext fun y => funext fun k => ?_))).1 s3
  have : h y ⬝ᵥ (T y 0 + t y • (T y k - T y 0)) = 1 := by rw [dotProduct_add, dotProduct_smul, dotProduct_sub, h1, h1, sub_self, smul_zero, add_zero]
  rw [this, one_smul]; abel

def LC (F : Set (S → ℝ)) {R : Type} [Fintype R] (w : S → R → EV (D + 1)) (g : S → EV (D + 1)) : Prop := ∃ κ : R → S → ℝ, (∀ r, κ r ∈ F) ∧ ∀ y, g y = ∑ r, κ r y • w y r

variable {R : Type} [Fintype R] {w : S → R → EV (D + 1)}

theorem LC.sum (hF : FunCls F) {ι : Type} [Fintype ι] {g : ι → S → EV (D + 1)} (h : ∀ i, LC F w (g i)) : LC F w fun y => ∑ i, g i y := by
  choose κ k1 k2 using h
  refine ⟨fun r y => ∑ i, κ i r y, fun r => cls_sum hF _ _ fun i _ => k1 i r, fun y => ?_⟩
  simp only [k2, Finset.sum_smul]; exact Finset.sum_comm

theorem LC.add (hF : FunCls F) {g g' : S → EV (D + 1)} (h : LC F w g) (h' : LC F w g') : LC F w fun y => g y + g' y := by
  obtain ⟨κ, k1, k2⟩ := h; obtain ⟨κ', k1', k2'⟩ := h'
  exact ⟨fun r y => κ r y + κ' r y, fun r => hF.add _ (k1 r) _ (k1' r), fun y => by show g y + g' y = _; rw [k2, k2', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => (add_smul _ _ _).symm⟩

theorem LC.smul (hF : FunCls F) {t : S → ℝ} (ht : t ∈ F) {g : S → EV (D + 1)} (h : LC F w g) : LC F w fun y => t y • g y := by
  obtain ⟨κ, k1, k2⟩ := h
  exact ⟨fun r y => t y * κ r y, fun r => hF.mul _ ht _ (k1 r), fun y => by show t y • g y = _; rw [k2, Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _⟩

theorem LC.sub (hF : FunCls F) {g g' : S → EV (D + 1)} (h : LC F w g) (h' : LC F w g') : LC F w fun y => g y - g' y := by
  have := h.add hF (h'.smul hF (cls_neg hF (cls_one hF)))
  refine (iff_of_eq (congrArg (LC F w) (funext fun y => ?_))).1 this
  show g y + (-1 : ℝ) • g' y = _; rw [neg_one_smul, sub_eq_add_neg]

theorem LC.zero (hF : FunCls F) : LC F w fun _ => 0 := ⟨fun _ _ => 0, fun _ => cls_zero hF, fun y => by simp⟩

theorem LC.of (hF : FunCls F) (r : R) : LC F w fun y => w y r := by
  classical
  refine ⟨fun r' _ => if r' = r then 1 else 0, fun r' => ?_, fun y => by simp⟩
  by_cases q : r' = r
  · simp only [ite_eq_left q]; exact cls_one hF
  · simp only [ite_eq_right q]; exact cls_zero hF

theorem pos_comb (hF : FunCls F) {U : Type} [Fintype U] {x : S → U → EV (D + 1)} (hx : ∀ u, LC F w fun y => x y u) {p : S → EV (D + 1)} {γ0 : R → S → ℝ} (g1 : ∀ r, γ0 r ∈ F) (g2 : ∀ r y, 0 < γ0 r y) (hp : ∀ y, p y = ∑ r, γ0 r y • w y r) :
    ∃ (β : S → U → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧ (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ ∀ y, p y = ∑ u, β y u • x y u + ∑ r, γ y r • w y r := by
  obtain ⟨κ, k1, k2⟩ := LC.sum hF hx
  obtain ⟨e, e1, e2, e3⟩ := eps_ex hF g1 k1 g2
  refine ⟨fun y _ => e y, fun y r => γ0 r y - e y * κ r y, fun _ => e1, fun r => cls_sub hF (g1 r) (hF.mul _ e1 _ (k1 r)), fun y _ => e2 y, fun y r => sub_pos.2 (e3 r y (e y) (e2 y) le_rfl), fun y => ?_⟩
  have k2 : ∑ u, x y u = ∑ r, κ r y • w y r := k2 y
  rw [← Finset.smul_sum, k2, Finset.smul_sum, ← Finset.sum_add_distrib, hp]
  exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, ← add_smul, add_sub_cancel]

theorem grow_all [Nonempty S] (hD : 1 ≤ D) (hE : EnlargeN (D + 1)) (hL : LeafN (D + 1)) (FS : FlagSlab D) (hF : FunCls F) {J : Type} [Fintype J] {V Φ : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (Φ j)] {q : S → ∀ j, V j → EV (D + 1)} {m : S → ∀ j, Φ j → EV (D + 1)} {Z : ∀ j, Φ j → V j → Prop} {lam : J → S → EV (D + 1)} {A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}
    (fam : ∀ j, Fam F (fun y => q y j) (fun y => m y j) (Z j)) (lc : ∀ j, CV F (lam j)) (one : ∀ y j v, lam j y ⬝ᵥ q y j v = 1) (lt : ∀ y i j, i ≠ j → ∀ v, lam i y ⬝ᵥ q y j v < 1)
    (cor : ∀ j, ∃ v : Fin (D + 1) → V j, CrnX (Fcs (Z j)) v ∧ ∀ y i (k : Fin D), A j y i k.succ = q y j (v k.succ) i - q y j (v 0) i)
    (mean : ∀ y j, (fun i => A j y i 0) = (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, q y j v)
    (Ar : ∀ j a b, (fun y => A j y a b) ∈ F) (Ad : ∀ j y, (A j y).det ≠ 0) {e : S → ℝ} (he : e ∈ F) (e0 : ∀ y, 0 < e y)
    (sm : ∀ y i j, i ≠ j → ∀ u, lam i y ⬝ᵥ tv (e y) (A j y) u < 1) (G : Gd F fun y j u => tv (e y) (A j y) u) : Gd F q := by
  classical
  have N0 : ∀ j, (Fintype.card (V j) : ℝ) ≠ 0 := fun j => by
    obtain ⟨v, _⟩ := cor j; exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨v 0⟩).ne'
  have mean' : ∀ y j, ∑ v, q y j v = (Fintype.card (V j) : ℝ) • clD (A j y) 0 := fun y j => by
    rw [show clD (A j y) 0 = _ from mean y j, smul_smul, mul_inv_cancel₀ (N0 j), one_smul]
  have cor' : ∀ j, ∃ v : Fin (D + 1) → V j, CrnX (Fcs (Z j)) v ∧ ∀ y (k : Fin D), clD (A j y) k.succ = q y j (v k.succ) - q y j (v 0) := fun j => by
    obtain ⟨v, h, k⟩ := cor j; exact ⟨v, h, fun y u => funext fun i => k y i u⟩
  have lc0 : ∀ y j, lam j y ⬝ᵥ clD (A j y) 0 = 1 := fun y j => by
    have : lam j y ⬝ᵥ ∑ v, q y j v = Fintype.card (V j) := by rw [dotProduct_sum]; simp [one]
    rw [mean', dotProduct_smul, smul_eq_mul] at this
    exact mul_left_cancel₀ (N0 j) (by rw [this, mul_one])
  have ldv : ∀ y j u, lam j y ⬝ᵥ dv (A j y) u = 0 := fun y j u => by
    obtain ⟨v, _, k⟩ := cor' j
    have z : ∀ u : Fin D, lam j y ⬝ᵥ clD (A j y) u.succ = 0 := fun u => by rw [k y, dotProduct_sub, one, one, sub_self]
    unfold dv
    rw [dotProduct_sub, dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun u _ => z u, smul_zero, sub_zero]
    rcases Fin.eq_zero_or_eq_succ u with r | ⟨w, r⟩
    · rw [ite_eq_left r, dotProduct_zero]
    · rw [ite_eq_right (r ▸ Fin.succ_ne_zero w), r]; exact z w
  have t1 : ∀ y j u, lam j y ⬝ᵥ tv (e y) (A j y) u = 1 := fun y j u => by rw [tv_dot, lc0, ldv, mul_zero, add_zero]
  have tg : ∀ j, PT4.Jl.Good F (lam j) fun y u => tv (e y) (A j y) u := fun j => tv_good hF he (Ar j) e0 (Ad j) fun y u => by rw [t1]; exact one_pos
  have hn : 2 ≤ D + 1 := by omega
  have s0 : ∀ j, Slab F (lam j) (fun y u => tv (e y) (A j y) u) fun y u => tv (e y) (A j y) u := fun j => PT4.Jl.slab_self hF hn (lc j) (tg j)
  have s1 : ∀ j, Slab F (lam j) (fun y u => tv (e y) (A j y) u) fun y => q y j := fun j => by
    obtain ⟨v, cv, k⟩ := cor' j
    obtain ⟨g1, g2⟩ := FS S F hF (V j) (Φ j) _ _ (Z j) (lam j) v (fam j) (lc j) (fun y w => by rw [one]; exact one_pos) cv
    have g3 := slab_shrink hF hD (lc j) g1 (fun y k => one y j _) he e0 (c := fun y => tv (e y) (A j y) 0) ((tg j).cl 0) fun y => t1 y j 0
    have e1 : (fun y k => tv (e y) (A j y) 0 + e y • (q y j (v k) - q y j (v 0))) = fun y u => tv (e y) (A j y) u := funext fun y => funext fun u => by
      rcases Fin.eq_zero_or_eq_succ u with r | ⟨w, r⟩
      · rw [r, sub_self, smul_zero, add_zero]
      · rw [r, ← k y w, ← tv_dif _ _ (Fin.succ_ne_zero w)]; abel
    rw [e1] at g3
    exact Slab.symm hF (lc j) (Slab.trans hF hn (lc j) g2 g3)
  have key : ∀ T : Finset J, ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV (D + 1)), Gd F q' ∧ (∀ j, Slab F (lam j) (fun y u => tv (e y) (A j y) u) fun y => q' y j) ∧ (∀ y, Pp (q' y) fun j => lam j y) ∧ (∀ j u, CV F fun y => q' y j u) ∧ ∀ j ∈ T, ∀ v y, Ins (q' y j) (q y j v) := fun T => by
    refine Finset.induction_on T ?_ fun j0 T hj ih => ?_
    · exact ⟨fun _ => Fin (D + 1), fun _ => inferInstance, fun y j u => tv (e y) (A j y) u, G, s0, fun y j u => ⟨by rw [t1]; exact one_pos, fun i h => by rw [t1]; exact sm y i j h u⟩, fun j u => (tg j).cl u, fun j h => absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨U', i1, q', G', sl, P, cv', hT⟩ := ih
      have qF : ∀ j v, CV F fun y => q y j v := fun j v => (fam j).xr v
      have cF : CV F fun y => clD (A j0 y) 0 := fun a => Ar j0 a 0
      obtain ⟨δ, dF, d0, hd⟩ := eps_ex hF (ι := J × V j0) (α := fun p y => if p.1 = j0 then 1 else 1 - lam p.1 y ⬝ᵥ q y j0 p.2) (β := fun p y => lam p.1 y ⬝ᵥ (q y j0 p.2 - clD (A j0 y) 0))
        (fun p => by
          by_cases r : p.1 = j0
          · simp only [ite_eq_left r]; exact cls_one hF
          · simp only [ite_eq_right r]; exact cls_sub hF (cls_one hF) (CV.dot hF (lc _) (qF _ _)))
        (fun p => CV.dot hF (lc _) (CV.sub hF (qF _ _) cF)) (fun p y => by
          by_cases r : p.1 = j0
          · simp only [ite_eq_left r]; exact one_pos
          · simp only [ite_eq_right r]; exact sub_pos.2 (lt y _ _ r _))
      let w : S → V j0 → EV (D + 1) := fun y r => q y j0 r + δ y • (q y j0 r - clD (A j0 y) 0)
      have wF : ∀ r, CV F fun y => w y r := fun r => CV.add hF (qF _ _) (CV.smul hF dF (CV.sub hF (qF _ _) cF))
      have wd : ∀ i y r, lam i y ⬝ᵥ w y r = lam i y ⬝ᵥ q y j0 r + δ y * (lam i y ⬝ᵥ (q y j0 r - clD (A j0 y) 0)) := fun i y r => by
        show lam i y ⬝ᵥ (_ + _) = _; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hw1 : ∀ y r, lam j0 y ⬝ᵥ w y r = 1 := fun y r => by rw [wd, dotProduct_sub, one, lc0, sub_self, mul_zero, add_zero]
      have hw2 : ∀ y r i, i ≠ j0 → lam i y ⬝ᵥ w y r < 1 := fun y r i h => by
        have := hd (i, r) y (δ y) (d0 y) le_rfl
        simp only [ite_eq_right h] at this
        rw [wd]; linarith
      have d1 : ∀ y, 0 < 1 + δ y := fun y => add_pos one_pos (d0 y)
      have dI : (fun y => (1 + δ y)⁻¹) ∈ F := hF.inv _ (hF.add _ (cls_one hF) _ dF) fun y => (d1 y).ne'
      have wsum : ∀ y, ∑ r, w y r = (Fintype.card (V j0) : ℝ) • clD (A j0 y) 0 := fun y => by
        show ∑ r, (_ + _) = _
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, mean', Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, sub_self, smul_zero, add_zero]
      have cw : ∀ y, clD (A j0 y) 0 = ∑ r, (Fintype.card (V j0) : ℝ)⁻¹ • w y r := fun y => by
        rw [← Finset.smul_sum, wsum, smul_smul, inv_mul_cancel₀ (N0 j0), one_smul]
      have qw : ∀ y v, q y j0 v = (1 + δ y)⁻¹ • w y v + (δ y * (1 + δ y)⁻¹) • clD (A j0 y) 0 := fun y v => by
        have h := (d1 y).ne'
        funext i
        show q y j0 v i = (1 + δ y)⁻¹ * (q y j0 v i + δ y * (q y j0 v i - clD (A j0 y) 0 i)) + δ y * (1 + δ y)⁻¹ * clD (A j0 y) 0 i
        field_simp; ring
      have L0 : LC F w fun y => clD (A j0 y) 0 := ⟨fun _ _ => _, fun _ => hF.con _ (alg_nat _), cw⟩
      have Lq : ∀ v, LC F w fun y => q y j0 v := fun v => by
        have := ((LC.of hF v).smul hF dI).add hF (L0.smul hF (hF.mul _ dF _ dI))
        exact (iff_of_eq (congrArg (LC F w) (funext fun y => (qw y v).symm))).1 this
      have Lt : ∀ u, LC F w fun y => tv (e y) (A j0 y) u := fun u => by
        obtain ⟨v, _, k⟩ := cor' j0
        have l1 : ∀ i : Fin D, LC F w fun y => clD (A j0 y) i.succ := fun i => by simp only [fun y => k y i]; exact (Lq _).sub hF (Lq _)
        refine L0.add hF (LC.smul hF he (LC.sub hF ?_ (LC.smul hF (hF.con _ (alg_nat (D + 1))) (LC.sum hF l1))))
        rcases Fin.eq_zero_or_eq_succ u with r | ⟨i, r⟩
        · simp only [ite_eq_left r]; exact LC.zero hF
        · simp only [r]; exact l1 i
      have Lall : ∀ g : S → EV (D + 1), CV F g → LC F w g := fun g hg => by
        have := LC.sum hF (g := fun i y => (PT4.Jl.dl (fun y u => tv (e y) (A j0 y) u) y i ⬝ᵥ g y) • tv (e y) (A j0 y) i) fun i => (Lt i).smul hF (CV.dot hF (((tg j0).fam hF).lr i) hg)
        exact (iff_of_eq (congrArg (LC F w) (funext fun y => ((tg j0).exp' y (g y)).symm))).1 this
      obtain ⟨U'', i2, q'', G'', sl'', hμ, hp, hq⟩ := hE S F hF J U' q' lam j0 (V j0) w (J ⊕ J × J) (fun a y => Sum.elim (fun j => lam j y) (fun p => lam p.1 y - lam p.2 y) a) (Σ j, V j) (fun b y => q y b.1 b.2) G' lc P wF
        (fun y r => ⟨by rw [hw1]; exact one_pos, fun i h => by rw [hw1]; exact hw2 y r i h⟩) (fun a => by rcases a with j | ⟨i, j⟩; exacts [lc j, CV.sub hF (lc i) (lc j)]) fun b => qF b.1 b.2
      have in0 : ∀ v y, Ins (q'' y j0) (q y j0 v) := fun v => hq ⟨j0, v⟩ (pos_comb hF (fun u => Lall _ (cv' j0 u))
        (γ0 := fun r y => (if r = v then (1 + δ y)⁻¹ else 0) + δ y * (1 + δ y)⁻¹ * (Fintype.card (V j0) : ℝ)⁻¹)
        (fun r => hF.add _ (by by_cases h : r = v; · simp only [ite_eq_left h]; exact dI
                               · simp only [ite_eq_right h]; exact cls_zero hF) _ (hF.mul _ (hF.mul _ dF _ dI) _ (hF.con _ (alg_nat _))))
        (fun r y => add_pos_of_nonneg_of_pos (by split_ifs; exacts [(inv_pos.2 (d1 y)).le, le_rfl]) (mul_pos (mul_pos (d0 y) (inv_pos.2 (d1 y))) (inv_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg _) (N0 j0).symm))))
        fun y => by
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, if_true]
          rw [qw y v]; congr 1
          conv_lhs => rw [cw y, Finset.smul_sum]
          exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _)
      refine ⟨U'', i2, q'', G'', fun j => Slab.trans hF hn (lc j) (sl j) (sl'' j), fun y j u => ⟨hμ (.inl j) j (fun y u => (P y j u).1) (fun h y r => by rw [h]; show 0 < lam j0 y ⬝ᵥ w y r; rw [hw1]; exact one_pos) y u, fun i h => ?_⟩, fun j u a => ?_, fun j hj' v => ?_⟩
      · have := hμ (.inr (j, i)) j (fun y u => by show 0 < (lam j y - lam i y) ⬝ᵥ _; rw [sub_dotProduct]; exact sub_pos.2 ((P y j u).2 i h)) (fun h' y r => by
          show 0 < (lam j y - lam i y) ⬝ᵥ w y r
          rw [sub_dotProduct, h', hw1]; exact sub_pos.2 (hw2 y r i (h' ▸ h))) y u
        have this : 0 < (lam j y - lam i y) ⬝ᵥ q'' y j u := this
        rw [sub_dotProduct] at this; exact sub_pos.1 this
      · obtain ⟨_, _, _, _, x, _, _, _, e', _, _, Q⟩ := sl'' j
        have := Q.fam.xr (e' u) a.succ
        simp only [Q.x1] at this; exact this
      · by_cases r : j = j0
        · subst r; exact in0 v
        · exact hp ⟨j, v⟩ j r (hT j ((Finset.mem_insert.1 hj').resolve_left r) v)
  obtain ⟨U', i1, q', G', sl, P, -, hT⟩ := key univ
  exact hL S F hF J U' V q' q G' fun j => .inr ⟨⟨lam j, lc j, fun y v => (P y j v).1, Slab.trans hF hn (lc j) (Slab.symm hF (lc j) (sl j)) (s1 j)⟩, fun y v => hT j (mem_univ j) v y⟩

end tools

theorem gd_res {D : ℕ} {s : Type} {S : Set (s → ℝ)} {J : Type} {U : J → Type} [∀ j, Fintype (U j)] {q : Rn s → ∀ j, U j → EV (D + 1)} (G : Gd (Cu s) q) : Gd (CD S) fun (y : S) j => q ⟨y.1, trivial⟩ j := by
  obtain ⟨W, i1, i2, v, C, g, c, T, P, Q, K, L⟩ := G
  refine ⟨W, i1, i2, fun y => v ⟨y.1, trivial⟩, C, fun y => g ⟨y.1, trivial⟩, c, ⟨fun A hA => ?_, fun y => T.cov _, fun y => T.fac _, fun y => T.ftf _⟩, ⟨fun A hA a => cu_res (P.cv A hA a), fun y => P.ag _⟩, fun y => Q _, K, fun j => ?_⟩
  · obtain ⟨Φ, i, m, Z, H⟩ := T.cell A hA
    exact ⟨Φ, i, fun y => m ⟨y.1, trivial⟩, Z, ⟨fun y => H.pol _, fun y => H.tab _, fun w a => cu_res (H.xr w a), fun f a => cu_res (H.lr f a)⟩⟩
  · obtain ⟨e, e1, e2, e3⟩ := L j
    exact ⟨e, e1, e2, fun y u => e3 _ u⟩

theorem start_free {D : ℕ} (hR : RFreeN (D + 1)) {s : Type} [Fintype s] {J : Type} [Fintype J] {B : J → Rn s → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (b1 : ∀ j a b, (fun y => B j y a b) ∈ Cu s) (b2 : ∀ j y, (B j y).det ≠ 0) (b3 : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i y a 0) ≠ t • fun a => B j y a 0) :
    ∃ e1 ∈ Cu s, (∀ y, 0 < e1 y) ∧ ∀ e ∈ Cu s, (∀ y, 0 < e y) → (∀ y, e y ≤ e1 y) → Gd (Cu s) fun y (j : J) (u : Fin (D + 1)) => tv (e y) (B j y) u := by
  classical
  have hF : FunCls (Cu s) := cd_cls _
  have c0 : ∀ j y, clD (B j y) 0 ≠ 0 := fun j y q => b2 j y (Matrix.det_eq_zero_of_column_eq_zero 0 fun a => congrFun q a)
  have cF : ∀ j, CV (Cu s) fun y => clD (B j y) 0 := fun j a => b1 j a 0
  let N : J → Rn s → ℝ := fun j y => √(clD (B j y) 0 ⬝ᵥ clD (B j y) 0)
  have N0 : ∀ j y, 0 < N j y := fun j y => Real.sqrt_pos.2 (dd_pos (c0 j y))
  have NF : ∀ j, N j ∈ Cu s := fun j => hF.sqrt _ (CV.dot hF (cF j) (cF j)) fun y => dd_pos (c0 j y)
  let lam : J → Rn s → EV (D + 1) := fun j y => (N j y)⁻¹ • clD (B j y) 0
  have lF : ∀ j, CV (Cu s) (lam j) := fun j => CV.smul hF (hF.inv _ (NF j) fun y => (N0 j y).ne') (cF j)
  have l1 : ∀ j y, lam j y ⬝ᵥ clD (B j y) 0 = N j y := fun j y => by
    show ((N j y)⁻¹ • _) ⬝ᵥ _ = _
    rw [smul_dotProduct, smul_eq_mul, ← Real.mul_self_sqrt (dd_pos (c0 j y)).le]
    exact inv_mul_cancel_left₀ (N0 j y).ne' _
  have l2 : ∀ i j y, i ≠ j → lam i y ⬝ᵥ clD (B j y) 0 < N j y := fun i j y h => by
    have := cs_lt (c0 i y) (c0 j y) (b3 y i j h)
    show ((N i y)⁻¹ • _) ⬝ᵥ _ < _
    rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ (N0 i y)]; exact this
  have dF : ∀ j u, CV (Cu s) fun y => dv (B j y) u := fun j => dv_cv hF (b1 j)
  obtain ⟨e1, h1, h2, h3⟩ := eps_ex hF (ι := (J × Fin (D + 1)) ⊕ (J × J × Fin (D + 1))) (α := fun p y => Sum.elim (fun p => N p.1 y) (fun p => if p.1 = p.2.1 then 1 else N p.2.1 y - lam p.1 y ⬝ᵥ clD (B p.2.1 y) 0) p)
    (β := fun p y => Sum.elim (fun p => -(lam p.1 y ⬝ᵥ dv (B p.1 y) p.2)) (fun p => lam p.1 y ⬝ᵥ dv (B p.2.1 y) p.2.2 - lam p.2.1 y ⬝ᵥ dv (B p.2.1 y) p.2.2) p)
    (fun p => by
      rcases p with p | p
      · exact NF p.1
      · by_cases r : p.1 = p.2.1
        · simp only [Sum.elim_inr, ite_eq_left r]; exact cls_one hF
        · simp only [Sum.elim_inr, ite_eq_right r]; exact cls_sub hF (NF _) (CV.dot hF (lF _) (cF _)))
    (fun p => by
      rcases p with p | p
      · exact cls_neg hF (CV.dot hF (lF _) (dF _ _))
      · exact cls_sub hF (CV.dot hF (lF _) (dF _ _)) (CV.dot hF (lF _) (dF _ _)))
    (fun p y => by
      rcases p with p | p
      · exact N0 _ _
      · by_cases r : p.1 = p.2.1
        · simp only [Sum.elim_inr, ite_eq_left r]; exact one_pos
        · simp only [Sum.elim_inr, ite_eq_right r]; exact sub_pos.2 (l2 _ _ _ r))
  refine ⟨e1, h1, h2, fun e he e0 le => ?_⟩
  have p1 : ∀ y j u, 0 < lam j y ⬝ᵥ tv (e y) (B j y) u := fun y j u => by
    have := h3 (.inl (j, u)) y (e y) (e0 y) (le y)
    simp only [Sum.elim_inl] at this
    rw [tv_dot, l1]; linarith
  refine hR s J (fun _ => Fin (D + 1)) (fun y j u => tv (e y) (B j y) u) lam (fun j => ⟨Fin (D + 1), inferInstance, _, _, (tv_good hF he (b1 j) e0 (b2 j) fun y u => p1 y j u).fam hF⟩) lF fun y j u => ⟨p1 y j u, fun i h => ?_⟩
  have := h3 (.inr (i, j, u)) y (e y) (e0 y) (le y)
  simp only [Sum.elim_inr, ite_eq_right h] at this
  show lam i y ⬝ᵥ tv _ _ _ < lam j y ⬝ᵥ tv _ _ _
  rw [tv_dot, tv_dot, l1]; linarith

theorem thmG_ofN {D : ℕ} (hD : 1 ≤ D) (hT : Tie) (hR : RFreeN (D + 1)) (hE : EnlargeN (D + 1)) (hL : LeafN (D + 1)) (FS : FlagSlab D) : ThmGN D := by
  classical
  intro s _ E H ne cl J _ j0 V Φ _ _ q m Z lam A J2 Q
  obtain ⟨K, Ho, n1, n2, n3, n4, n5, n6⟩ := Q.null
  have : Nonempty (Basic E H) := ne.to_subtype
  have hF : FunCls (CD (Basic E H)) := cd_cls _
  obtain ⟨B, b1, b2, b3, b4⟩ := ext_framesD hT ne cl (basic_dn E H) n1 n2 n4 n5
  have b5 : ∀ j (y : Basic E H), B j ⟨y.1, trivial⟩ = A j y := fun j y => (b4 j y).trans (n6 j y)
  have Ar : ∀ j a b, (fun y => A j y a b) ∈ CD (Basic E H) := fun j a b => by
    have := cu_res (S := Basic E H) (b1 j a b); simp only [b5] at this; exact this
  have Ad : ∀ j y, (A j y).det ≠ 0 := fun j y => by rw [← b5]; exact b2 j _
  obtain ⟨e1, f1, f2, f3⟩ := start_free hR b1 b2 b3
  have cl1 : ∀ i j y, i ≠ j → lam i y ⬝ᵥ clD (A j y) 0 < 1 := fun i j y h => by
    obtain ⟨v0, _⟩ := Q.cor j
    have a := v0 0
    have N : (0 : ℝ) < Fintype.card (V j) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
    rw [show clD (A j y) 0 = _ from Q.mean y j, dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ N, mul_one, dotProduct_sum]
    calc ∑ v, lam i y ⬝ᵥ q y j v < ∑ _v : V j, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨a, mem_univ a⟩ fun v _ => Q.lt y i j h v
      _ = _ := by simp
  obtain ⟨e2, g1, g2, g3⟩ := eps_ex hF (ι := J × J × Fin (D + 1)) (α := fun p y => if p.1 = p.2.1 then 1 else 1 - lam p.1 y ⬝ᵥ clD (A p.2.1 y) 0) (β := fun p y => lam p.1 y ⬝ᵥ dv (A p.2.1 y) p.2.2)
    (fun p => by
      by_cases r : p.1 = p.2.1
      · simp only [ite_eq_left r]; exact cls_one hF
      · simp only [ite_eq_right r]; exact cls_sub hF (cls_one hF) (CV.dot hF (Q.lc _) fun a => Ar _ a 0))
    (fun p => CV.dot hF (Q.lc _) (dv_cv hF (Ar _) _)) (fun p y => by
      by_cases r : p.1 = p.2.1
      · simp only [ite_eq_left r]; exact one_pos
      · simp only [ite_eq_right r]; exact sub_pos.2 (cl1 _ _ _ r))
  obtain ⟨e, k1, k2, k3, k4⟩ := pick_e hT cl (basic_dn E H) f1 f2 g1 g2
  have G := gd_res (S := Basic E H) (f3 e k1 k2 k3)
  simp only [b5] at G
  refine grow_all hD hE hL FS hF Q.fam Q.lc Q.one Q.lt Q.cor Q.mean Ar Ad (e := fun y => e ⟨y.1, trivial⟩) (cu_res k1) (fun y => k2 _) (fun y i j h u => ?_) G
  have := g3 (i, j, u) y (e ⟨y.1, trivial⟩) (k2 _) (k4 y)
  simp only [ite_eq_right h] at this
  rw [tv_dot]; linarith

/-- **THEOREM G** for every D >= 2, from the small cones, the flag simplex and the slabs over R^s -/
theorem thmGN {D : ℕ} (hD : 2 ≤ D) (B : MoveN (D + 1)) (FS : FlagSlab D) (SL : SlabRnN (D + 1)) : ThmGN D :=
  thmG_ofN (by omega) PT4.Cbs.tie (rFreeN (by omega) B SL) (enlargeN (by omega)) (leafN (by omega)) FS

end PT4.Dg
