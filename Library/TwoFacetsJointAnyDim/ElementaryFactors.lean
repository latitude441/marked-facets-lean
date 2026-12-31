/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.NullHomotopic
public import Library.TwoPolygonsJointAll.CompactSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Factors in GL_d(r), every D >= 2.
`gen_near`: elimination at one place p after the other: N = C (d N') R with C = 1 + sum (N_ip / N_pp) e_ip, d = diag(.., N_pp, ..), R = 1 + sum (N_pj / N_pp) e_pj, N'_ij = N_ij - N_ip N_pj / N_pp. If all entries of N - 1 are at most e <= 1/8, then those of N' - 1 are at most 2 e; so (1/2)^(n+2) serves for n places.
 `gen_con`: Gauss over Q (Mathlib, `Matrix.Pivot`); the diagonal matrix with one entry -1 is an exchange of two rows followed by three elementary steps.
 `gen_null`: the pairs (A, B) with det A not 0 and A^-1 B - 1 small are an open set; it contains the compact set of the pairs (H, H), so it contains a neighbourhood of radius e. Cut [0, 1] in equal steps on which H moves less than e/2 (uniform continuity) and take rational polynomials P_k nearer than e/2 to H at the step k (`near_poly`), a rational matrix P_0 near the constant, and N itself at the end. Then N = P_0 (P_0^-1 P_1) .. (P_m^-1 N).

Notes on the statements. Regular functions over Q on S itself; no model of S, no square roots; no cited theorem (Stone-Weierstrass is in Mathlib).

=== STATEMENTS
* `Gen E H N`: N is a finite product of matrices 1 + phi e_ki (k not i, phi regular over Q), positive diagonal matrices with regular entries, and permutations of the rows.
* `gen_near`: a regular family of matrices near 1 is such a product.
* `gen_con`: a constant matrix over Q with determinant not 0 is one (D >= 2).
* `colM`: 1 + sum c_i e_ip
* `rowM`: 1 + sum c_j e_pj
* `gen_neg`: one sign
-/

/-! # Two facets joint any dim: elementary factors

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Cif

export PT4.Pa (iv)

end PT4.Cif

open Module Matrix unitInterval PT4.Ari

namespace PT4.Cif

open PT4.Dma.C1 PT4.Dm PT4.Fp

open PT4.Pa (iv iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ}

/-- finite products of elementary matrices, positive diagonal matrices and permutations of rows, all regular -/
inductive Gen (E H : Finset (MvPolynomial s ℚ)) : (Basic E H → Matrix (Fin D) (Fin D) ℝ) → Prop
  | one : Gen E H fun _ => 1
  | ele {M} (k i : Fin D) (ki : k ≠ i) (f : Basic E H → ℝ) (fr : Reg E H f) : Gen E H M → Gen E H fun y => transvection k i (f y) * M y
  | dia {M} (t : Basic E H → Fin D → ℝ) (tr : ∀ i, Reg E H fun y => t y i) (t0 : ∀ y i, 0 < t y i) : Gen E H M → Gen E H fun y => diagonal (t y) * M y
  | prm {M} (sg : Equiv.Perm (Fin D)) : Gen E H M → Gen E H fun y => (M y).submatrix sg id

theorem Gen.mul {M N : Basic E H → Matrix (Fin D) (Fin D) ℝ} (hM : Gen E H M) (hN : Gen E H N) : Gen E H fun y => M y * N y := by
  induction hM with
  | one => simpa using hN
  | ele k i ki f fr _ ih => simpa only [Matrix.mul_assoc] using ih.ele k i ki f fr
  | dia t tr t0 _ ih => simpa only [Matrix.mul_assoc] using ih.dia t tr t0
  | prm sg _ ih => exact ih.prm sg

/-! ## One column and one row -/
/-- 1 + sum c_i e_ip -/
def colM (c : Fin D → ℝ) (p : Fin D) : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => (if i = j then 1 else 0) + if j = p then c i else 0

/-- 1 + sum c_j e_pj -/
def rowM (c : Fin D → ℝ) (p : Fin D) : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => (if i = j then 1 else 0) + if i = p then c j else 0

theorem colM_mul (c : Fin D → ℝ) (p : Fin D) (M : Matrix (Fin D) (Fin D) ℝ) (i k) : (colM c p * M) i k = M i k + c i * M p k := by
  simp [Matrix.mul_apply, colM, add_mul, Finset.sum_add_distrib, ite_mul]

theorem mul_rowM (c : Fin D → ℝ) (p : Fin D) (M : Matrix (Fin D) (Fin D) ℝ) (i k) : (M * rowM c p) i k = M i k + M i p * c k := by
  simp [Matrix.mul_apply, rowM, mul_add, Finset.sum_add_distrib, mul_ite]

theorem tv_app (k i : Fin D) (c : ℝ) (M : Matrix (Fin D) (Fin D) ℝ) (a b) : (transvection k i c * M) a b = M a b + if a = k then c * M i b else 0 := by
  by_cases h : a = k
  · subst h; rw [transvection_mul_apply_same, ite_eq_left rfl]
  · rw [transvection_mul_apply_of_ne _ _ _ _ h, ite_eq_right h, add_zero]

theorem gen_colM {c : Basic E H → Fin D → ℝ} (cr : ∀ i, Reg E H fun y => c y i) (p : Fin D) (c0 : ∀ y, c y p = 0) : Gen E H fun y => colM (c y) p := by
  classical
  have key : ∀ T : Finset (Fin D), Gen E H fun y => colM (fun i => if i ∈ T then c y i else 0) p := fun T => by
    induction T using Finset.induction_on with
    | empty => convert Gen.one (E := E) (H := H) (D := D) using 1; funext y; ext i j; simp [colM, Matrix.one_apply]
    | insert a T ha ih =>
      by_cases ap : a = p
      · convert ih using 1; funext y; congr 1; funext i
        by_cases q : i = a
        · subst q; subst ap; simp [ha, c0]
        · simp [q]
      · convert ih.ele a p ap _ (cr a) using 1
        funext y; ext i j
        rw [tv_app]
        by_cases q : i = a
        · subst q; simp only [colM, Matrix.of_apply, Finset.mem_insert_self, if_true, ite_eq_right ha, c0, ite_self, add_zero]
          by_cases j1 : j = p
          · subst j1; simp
          · simp [j1, Ne.symm j1]
        · simp [colM, q]
  simpa using key Finset.univ

theorem gen_rowM {c : Basic E H → Fin D → ℝ} (cr : ∀ i, Reg E H fun y => c y i) (p : Fin D) (c0 : ∀ y, c y p = 0) : Gen E H fun y => rowM (c y) p := by
  classical
  have key : ∀ T : Finset (Fin D), Gen E H fun y => rowM (fun i => if i ∈ T then c y i else 0) p := fun T => by
    induction T using Finset.induction_on with
    | empty => convert Gen.one (E := E) (H := H) (D := D) using 1; funext y; ext i j; simp [rowM, Matrix.one_apply]
    | insert a T ha ih =>
      by_cases ap : a = p
      · convert ih using 1; funext y; congr 1; funext i
        by_cases q : i = a
        · subst q; subst ap; simp [ha, c0]
        · simp [q]
      · convert ih.ele p a (Ne.symm ap) _ (cr a) using 1
        funext y; ext i j
        rw [tv_app]
        by_cases q : i = p
        · subst q; simp only [rowM, Matrix.of_apply, if_true, ite_eq_right ap, add_zero]
          by_cases j1 : j = a
          · subst j1; simp [ha]
          · simp [j1, Ne.symm j1]
        · simp [rowM, q]
  simpa using key Finset.univ

/-! ## Matrices near 1 -/
theorem gen_near : ∀ (n : ℕ) (T : Finset (Fin D)), (Tᶜ).card = n → ∀ N : Basic E H → Matrix (Fin D) (Fin D) ℝ, (∀ i j, Reg E H fun y => N y i j) →
    (∀ y i j, i ∈ T ∨ j ∈ T → N y i j = if i = j then 1 else 0) → (∀ y i j, |N y i j - if i = j then 1 else 0| ≤ (1 / 2 : ℝ) ^ (n + 2)) → Gen E H N := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT N _ h1 _
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hT
    convert Gen.one (E := E) (H := H) (D := D) using 1
    funext y; ext i j; rw [h1 y i j (.inl (by rw [hT]; exact Finset.mem_univ _)), Matrix.one_apply]
  | succ n ih =>
    intro T hT N Nr h1 h2
    obtain ⟨p, hp⟩ : (Tᶜ).Nonempty := Finset.card_pos.1 (by omega)
    have pT : p ∉ T := Finset.mem_compl.1 hp
    set e : ℝ := (1 / 2 : ℝ) ^ (n + 1 + 2) with he
    have e0 : 0 < e := by positivity
    have e1 : e ≤ 1 / 8 := by
      rw [he, pow_add]
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [show n + 1 + 2 = n + 3 from rfl, pow_add] at *
      nlinarith
    have e2 : (1 / 2 : ℝ) ^ (n + 2) = 2 * e := by rw [he, show n + 1 + 2 = (n + 2) + 1 from rfl, pow_succ]; ring
    have a1 : ∀ y, 7 / 8 ≤ N y p p := fun y => by
      have := h2 y p p; rw [ite_eq_left rfl] at this; have := (abs_le.1 this).1; linarith
    have a0 : ∀ y, N y p p ≠ 0 := fun y => by have := a1 y; intro q; rw [q] at this; norm_num at this
    let N' : Basic E H → Matrix (Fin D) (Fin D) ℝ := fun y => Matrix.of fun i j => if i = p ∨ j = p then (if i = j then 1 else 0) else N y i j - N y i p * N y p j / N y p p
    have b1 : ∀ y i j, i ∈ insert p T ∨ j ∈ insert p T → N' y i j = if i = j then 1 else 0 := fun y i j h => by
      by_cases q : i = p ∨ j = p
      · exact ite_eq_left q
      · show (if _ then _ else _) = _
        rw [ite_eq_right q]; push Not at q
        rcases h with h | h
        · have h := (Finset.mem_insert.1 h).resolve_left q.1
          rw [h1 y i p (.inl h), ite_eq_right q.1, zero_mul, zero_div, sub_zero, h1 y i j (.inl h)]
        · have h := (Finset.mem_insert.1 h).resolve_left q.2
          rw [h1 y p j (.inr h), ite_eq_right (Ne.symm q.2), mul_zero, zero_div, sub_zero, h1 y i j (.inr h)]
    have b2 : ∀ y i j, |N' y i j - if i = j then 1 else 0| ≤ (1 / 2 : ℝ) ^ (n + 2) := fun y i j => by
      rw [e2]
      by_cases q : i = p ∨ j = p
      · rw [show N' y i j = _ from ite_eq_left q, sub_self, abs_zero]; linarith
      · rw [show N' y i j = _ from ite_eq_right q]; push Not at q
        have c1 := h2 y i j
        have c2 := h2 y i p; rw [ite_eq_right q.1, sub_zero] at c2
        have c3 := h2 y p j; rw [ite_eq_right (Ne.symm q.2), sub_zero] at c3
        have c4 : |N y i p * N y p j / N y p p| ≤ e := by
          rw [abs_div, abs_mul, abs_of_pos (by linarith [a1 y] : 0 < N y p p), div_le_iff₀ (by linarith [a1 y])]
          have := mul_le_mul c2 c3 (abs_nonneg _) e0.le
          nlinarith [a1 y]
        calc |N y i j - N y i p * N y p j / N y p p - if i = j then 1 else 0| = |(N y i j - if i = j then 1 else 0) - N y i p * N y p j / N y p p| := by congr 1; ring
          _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have r1 : ∀ i j, Reg E H fun y => N' y i j := fun i j => by
      by_cases q : i = p ∨ j = p
      · have : (fun y => N' y i j) = fun _ => if i = j then 1 else 0 := by funext y; exact ite_eq_left q
        rw [this]; split_ifs; exacts [Reg.one, Reg.zero]
      · have : (fun y => N' y i j) = fun y => N y i j - N y i p * N y p j / N y p p := by funext y; exact ite_eq_right q
        rw [this]; exact (Nr i j).sub (((Nr i p).mul (Nr p j)).div (Nr p p) a0)
    have G' := ih (insert p T) (by rw [Finset.compl_insert, Finset.card_erase_of_mem hp, hT]; rfl) N' r1 b1 b2
    have gc := gen_colM (E := E) (H := H) (c := fun y i => if i = p then 0 else N y i p / N y p p) (fun i => by
      by_cases q : i = p
      · simp only [ite_eq_left q]; exact Reg.zero
      · simp only [ite_eq_right q]; exact (Nr i p).div (Nr p p) a0) p fun y => ite_eq_left rfl
    have gr := gen_rowM (E := E) (H := H) (c := fun y j => if j = p then 0 else N y p j / N y p p) (fun i => by
      by_cases q : i = p
      · simp only [ite_eq_left q]; exact Reg.zero
      · simp only [ite_eq_right q]; exact (Nr p i).div (Nr p p) a0) p fun y => ite_eq_left rfl
    have gd := (G'.mul gr).dia (fun y i => if i = p then N y p p else 1) (fun i => by
      by_cases q : i = p
      · simp only [ite_eq_left q]; exact Nr p p
      · simp only [ite_eq_right q]; exact Reg.one) fun y i => by split_ifs; exacts [by linarith [a1 y], one_pos]
    convert gc.mul gd using 1
    funext y; ext i j
    have n1 : ∀ a, N' y p a = if p = a then 1 else 0 := fun a => ite_eq_left (.inl rfl)
    have n2 : ∀ a, N' y a p = if a = p then 1 else 0 := fun a => ite_eq_left (.inr rfl)
    have h0 := a0 y
    rw [colM_mul, Matrix.diagonal_mul, Matrix.diagonal_mul, mul_rowM, mul_rowM, n1, n2, n2]
    by_cases hi : i = p
    · subst hi
      by_cases hj : j = i
      · subst hj; simp [n1]
      · simp [n1, hj, Ne.symm hj]; field_simp
    · by_cases hj : j = p
      · subst hj; simp [hi, n2]; field_simp
      · have : N' y i j = N y i j - N y i p * N y p j / N y p p := ite_eq_right (by push Not; exact ⟨hi, hj⟩)
        simp [hi, hj, Ne.symm hj, this]; field_simp; ring

/-! ## Constant matrices -/
/-- one sign -/
theorem gen_neg (hD : 2 ≤ D) (j : Fin D) : Gen E H fun _ => diagonal fun k => if k = j then (-1 : ℝ) else 1 := by
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
  obtain ⟨i, ij⟩ := exists_ne j
  have o : Reg E H fun _ => (1 : ℝ) := Reg.one
  have g := (((Gen.one (E := E) (H := H) (D := D)).prm (Equiv.swap i j)).ele i j ij _ o).ele j i ij.symm _ o.neg |>.ele i j ij _ o
  convert g using 1
  funext y; ext a b
  simp only [tv_app, Matrix.submatrix_apply, id, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases ha : a = i
  · subst ha; simp [ij, ij.symm]
  · by_cases hb : a = j
    · subst hb; simp [ij, ij.symm]; split_ifs <;> simp
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne]

theorem gen_diag (hD : 2 ≤ D) (d : Fin D → ℚ) (h : ∀ i, d i ≠ 0) : Gen E H fun _ => diagonal fun k => (d k : ℝ) := by
  classical
  have h' : ∀ i, (d i : ℝ) ≠ 0 := fun i => by exact_mod_cast h i
  have key : ∀ T : Finset (Fin D), Gen E H fun _ => diagonal fun k => if k ∈ T ∧ d k < 0 then (-1 : ℝ) else 1 := fun T => by
    induction T using Finset.induction_on with
    | empty => convert Gen.one (E := E) (H := H) (D := D) using 1; funext y; simp
    | insert a T ha ih =>
      by_cases q : d a < 0
      · convert (gen_neg hD a).mul ih using 1
        funext y; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k
        by_cases k1 : k = a
        · subst k1; simp [q, ha]
        · simp [k1]
      · convert ih using 1
        funext y; congr 1; funext k
        by_cases k1 : k = a
        · subst k1; simp [q]
        · simp [k1]
  convert (key Finset.univ).dia (fun _ k => ((|d k| : ℚ) : ℝ)) (fun i => Reg.const _) (fun _ i => by exact_mod_cast abs_pos.2 (h i)) using 1
  funext y; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k
  by_cases q : d k < 0
  · simp [q, abs_of_neg]
  · simp [q, abs_of_nonneg (not_lt.1 q)]

theorem gen_con (hD : 2 ≤ D) (K : Matrix (Fin D) (Fin D) ℚ) (h : K.det ≠ 0) : Gen E H fun _ => K.map ((↑) : ℚ → ℝ) := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  obtain ⟨L, L', d, hd⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec K
  have lst : ∀ L : List (Matrix.TransvectionStruct (Fin D) ℚ), Gen E H fun _ => φ.mapMatrix (L.map Matrix.TransvectionStruct.toMatrix).prod := fun L => by
    induction L with
    | nil => simpa using Gen.one (E := E) (H := H) (D := D)
    | cons t L ih =>
      have e : φ.mapMatrix t.toMatrix = transvection t.i t.j ((t.c : ℚ) : ℝ) := by
        ext i j; simp [φ, Matrix.TransvectionStruct.toMatrix, transvection, Matrix.one_apply, Matrix.single_apply, apply_ite ((↑) : ℚ → ℝ)]
      simp only [List.map_cons, List.prod_cons, map_mul, e]
      exact ih.ele t.i t.j t.hij _ (Reg.const _)
  have dn : ∀ i, d i ≠ 0 := fun i q => h (by rw [hd, Matrix.det_mul, Matrix.det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) q]; simp)
  have e : φ.mapMatrix (diagonal d) = diagonal fun i => ((d i : ℚ) : ℝ) := by ext i j; simp [φ, Matrix.diagonal_apply, apply_ite ((↑) : ℚ → ℝ)]
  have := ((lst L).mul (gen_diag hD d dn)).mul (lst L')
  rw [← e] at this
  simp only [← map_mul] at this
  rw [← hd] at this
  exact this

end PT4.Cif
