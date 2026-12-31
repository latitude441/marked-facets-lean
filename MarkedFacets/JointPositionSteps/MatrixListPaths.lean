/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointPositionSteps.SegmentPaths
public import Library.MarkedFacesEveryDim.CompletedMatrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The space of the matrix lists, with paths of bounded length.

Step 1 (`rc_fix`): two members with the same first columns differ, matrix by matrix, by a right factor (1, x ; 0, Y) with det Y > 0; x and Y are moved to 0 and 1 by segments, Y with the one number of `gl_poly`; the first columns do not move. Step 2: let b_j, b'_j be the first columns of the two members. Choose c_1, c_2, .. one after the other, outside finitely many subspaces, each the span of at most three vectors (b_i, b'_i, and the triples c_j, b_j, b_i and c_j, b'_j, b'_i); these are proper, since D + 1 >= 4 (`gen_c`). Then b_j, c_j are independent, and for 0 <= t <= 1 and i /= j the vectors (1-t) b_i + t c_i and (1-t) b_j + t c_j are not positive multiples of each other; the same holds with b'. Complete b_j to a matrix whose second column is a multiple of c_j - b_j and whose determinant has the sign s_j; if the first column goes to c_j on the segment, the determinant does not change (`move_one`, `move_all`). So both members go to members with the first columns c_j, and Step 1 is used three times: 3 N + 2 segments.

=== STATEMENTS
`Wd s`: all lists (C_j), j in J, of real (D+1) x (D+1) matrices with s_j det C_j > 0 for all j and with first columns that are pairwise not positive multiples. `poly_W`, D >= 3, J finite: there is ONE number N such that for every list s of numbers that are not 0, any two members of Wd s are joined by N segments inside Wd s.

=== FIDELITY
Every matrix is completed to a square matrix and every sign is fixed; the completed matrices are used only inside the proof. The bound N is not computed. No published theorem is a hypothesis.
-/

open Matrix Module

set_option linter.unusedSectionVars false

namespace PT4.Jp

theorem Rc.pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {X : ∀ i, Set (E i)} : ∀ {n : ℕ} {x y : ∀ i, E i}, (∀ i, Rc (X i) n (x i) (y i)) → Rc {f : ∀ i, E i | ∀ i, f i ∈ X i} n x y
  | 0, _, _, h => funext h
  | n + 1, x, y, h => by
    choose z h1 h2 using h
    exact ⟨z, Rc.pi h1, fun t t0 t1 i => h2 i t t0 t1⟩

section
variable {D : ℕ} {J : Type}

/-- the lists of (D+1) x (D+1) matrices with the signs s of the determinants and with first columns that are pairwise not positive multiples -/
def Wd (s : J → ℝ) : Set (J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) :=
  {C | (∀ j, 0 < s j * (C j).det) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => C i a 0) ≠ t • fun a => C j a 0}

/-- first column e_0, first row (1, x), the rest Z -/
def em (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons 1 x) fun i => Fin.cons 0 (Z i))

theorem em_00 (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) : em x Z 0 0 = 1 := rfl
theorem em_0s (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) (k : Fin D) : em x Z 0 k.succ = x k := rfl
theorem em_s0 (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) : em x Z i.succ 0 = 0 := rfl
theorem em_ss (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) (i k : Fin D) : em x Z i.succ k.succ = Z i k := rfl

theorem em_det (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) : (em x Z).det = Z.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [em_s0, em_00, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rfl

theorem em_lin (x x' : Fin D → ℝ) (Z Z' : Matrix (Fin D) (Fin D) ℝ) (t : ℝ) : em ((1 - t) • x + t • x') ((1 - t) • Z + t • Z') = (1 - t) • em x Z + t • em x' Z' := by
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
  · simp [em_00]
  · simp [em_0s]
  · simp [em_s0]
  · simp [em_ss]

theorem em_one : em (0 : Fin D → ℝ) 1 = 1 := by
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
  · simp [em_00]
  · simp [em_0s, (Fin.succ_ne_zero k).symm]
  · simp [em_s0, Fin.succ_ne_zero]
  · simp [em_ss, Matrix.one_apply]

theorem mul_em_col (C : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (x : Fin D → ℝ) (Z : Matrix (Fin D) (Fin D) ℝ) (a) : (C * em x Z) a 0 = C a 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [em_00, em_s0]

theorem mem_em {s : J → ℝ} {C : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hC : C ∈ Wd s) (x : J → Fin D → ℝ) {Z : J → Matrix (Fin D) (Fin D) ℝ} (hZ : ∀ j, 0 < (Z j).det) : (fun j => C j * em (x j) (Z j)) ∈ Wd s := by
  refine ⟨fun j => ?_, fun i j ij t t0 q => hC.2 i j ij t t0 ?_⟩
  · rw [det_mul, em_det, ← mul_assoc]; exact mul_pos (hC.1 j) (hZ j)
  · simpa only [mul_em_col] using q

theorem rc_fix (hD : 0 < D) : ∃ N, ∀ (s : J → ℝ) (C C' : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), C ∈ Wd s → C' ∈ Wd s → (∀ j a, C j a 0 = C' j a 0) → Rc (Wd s) N C C' := by
  obtain ⟨N, hN⟩ := gl_poly hD
  refine ⟨N + 1, fun s C C' hC hC' h => ?_⟩
  have d0 : ∀ j, (C j).det ≠ 0 := fun j q => by have := hC.1 j; rw [q, mul_zero] at this; exact lt_irrefl _ this
  let Y : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun j => (C j)⁻¹ * C' j
  have hY : ∀ j, C j * Y j = C' j := fun j => by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (d0 j)), Matrix.one_mul]
  have Y0 : ∀ j a, Y j a 0 = (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) a 0 := fun j a => by
    have : Y j a 0 = ((C j)⁻¹ * C j) a 0 := by show ((C j)⁻¹ * C' j) a 0 = _; rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [h j k]
    rw [this, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (d0 j))]
  let x : J → Fin D → ℝ := fun j k => Y j 0 k.succ
  let Z : J → Matrix (Fin D) (Fin D) ℝ := fun j => Matrix.of fun i k => Y j i.succ k.succ
  have eY : ∀ j, Y j = em (x j) (Z j) := fun j => by
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
    · rw [Y0]; rfl
    · rfl
    · rw [Y0, em_s0, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    · rfl
  have dZ : ∀ j, 0 < (Z j).det := fun j => by
    have e : (C' j).det = (C j).det * (Z j).det := by rw [← hY, det_mul, eY, em_det]
    have h1 := hC'.1 j
    rw [e, ← mul_assoc] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (hC.1 j)
  have h1 : Rc {f : J → Matrix (Fin D) (Fin D) ℝ | ∀ j, f j ∈ Xp D} N (fun _ => 1) Z := Rc.pi fun j => hN _ (dZ j)
  have h2 := h1.map (X' := Wd s) (f := fun Z' j => C j * em 0 (Z' j)) (fun a b t => funext fun j => by
    have := em_lin (0 : Fin D → ℝ) 0 (a j) (b j) t
    rw [smul_zero, smul_zero, add_zero] at this
    show C j * em 0 ((1 - t) • a j + t • b j) = (1 - t) • (C j * em 0 (a j)) + t • (C j * em 0 (b j))
    rw [this, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]) fun f hf => mem_em hC (fun _ => 0) (Z := f) hf
  have e1 : (fun j => C j * em (0 : Fin D → ℝ) 1) = C := funext fun j => by rw [em_one, Matrix.mul_one]
  rw [show (fun j => C j * em (0 : Fin D → ℝ) ((fun _ => 1 : J → Matrix (Fin D) (Fin D) ℝ) j)) = C from e1] at h2
  have h3 : Sg (Wd s) (fun j => C j * em 0 (Z j)) C' := fun t t0 t1 => by
    have : (1 - t) • (fun j => C j * em 0 (Z j)) + t • C' = fun j => C j * em (t • x j) (Z j) := funext fun j => by
      have := em_lin 0 (x j) (Z j) (Z j) t
      rw [smul_zero, zero_add, ← add_smul, sub_add_cancel, one_smul] at this
      show (1 - t) • (C j * em 0 (Z j)) + t • C' j = _
      rw [this, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← eY, hY]
    rw [this]; exact mem_em hC _ dZ
  exact ⟨_, h2, h3⟩

/-! ## the first columns move -/

theorem move_one (hD : 0 < D) {b c : Fin (D + 1) → ℝ} (li : LinearIndependent ℝ ![b, c]) {s : ℝ} (s0 : s ≠ 0) :
    ∃ M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ a, M a 0 = b a) ∧ 0 < s * M.det ∧ 0 < s * (M.updateCol 0 c).det := by
  have li' : LinearIndependent ℝ ![b, c - b] := by
    rw [LinearIndependent.pair_iff] at li ⊢
    intro p q h
    have := li (p - q) q (by rw [← h]; simp only [sub_smul, smul_sub]; abel)
    exact ⟨by linarith [this.1, this.2], this.2⟩
  obtain ⟨w, w1, w2, -⟩ := PT4.Dx.ext_un (N := D + 1) (D - 1) 2 (by omega) (by omega) _ li'
  let M0 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := (Matrix.of w)ᵀ
  have d0 : M0.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 w1))
  let i1 : Fin (D + 1) := ⟨1, by omega⟩
  have c0 : ∀ a, M0 a 0 = b a := fun a => congrFun (w2 0) a
  have c1 : ∀ a, M0 a i1 = c a - b a := fun a => congrFun (w2 1) a
  have i10 : (0 : Fin (D + 1)) ≠ i1 := fun h => by simpa [i1] using congrArg Fin.val h
  let κ := s * M0.det
  have κ0 : κ ≠ 0 := mul_ne_zero s0 d0
  let M := M0.updateCol i1 (κ • fun a => M0 a i1)
  have dM : M.det = κ * M0.det := by rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  have m0 : ∀ a, M a 0 = b a := fun a => by rw [← c0]; exact Matrix.updateCol_ne i10
  have m1 : ∀ a, M a i1 = κ * (c a - b a) := fun a => by rw [← c1]; exact Matrix.updateCol_self
  have p : 0 < s * M.det := by
    rw [dM]; have : s * (κ * M0.det) = κ * κ := by simp only [κ]; ring
    rw [this]; exact mul_self_pos.2 κ0
  refine ⟨M, m0, p, ?_⟩
  have e : c = fun k => M k 0 + κ⁻¹ • M k i1 := funext fun k => by rw [m0, m1, smul_eq_mul, inv_mul_cancel_left₀ κ0]; ring
  rw [e, Matrix.det_updateCol_add_smul_self _ i10]; exact p

/-- the two segments meet in positive multiples -/
def Bad (b c : J → Fin (D + 1) → ℝ) (i j : J) : Prop := ∃ t u : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < u ∧ (1 - t) • b i + t • c i = u • ((1 - t) • b j + t • c j)

theorem move_all (hD : 0 < D) {b c : J → Fin (D + 1) → ℝ} (li : ∀ j, LinearIndependent ℝ ![b j, c j]) (nb : ∀ i j, i ≠ j → ¬ Bad b c i j) {s : J → ℝ} (s0 : ∀ j, s j ≠ 0) :
    ∃ M M' : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j a, M j a 0 = b j a) ∧ (∀ j a, M' j a 0 = c j a) ∧ Sg (Wd s) M M' := by
  choose M m1 m2 m3 using fun j => move_one hD (li j) (s0 j)
  refine ⟨M, fun j => (M j).updateCol 0 (c j), m1, fun j a => Matrix.updateCol_self, fun t t0 t1 => ?_⟩
  have e : ∀ j, (1 - t) • M j + t • (M j).updateCol 0 (c j) = (M j).updateCol 0 ((1 - t) • b j + t • c j) := fun j => by
    ext a k
    by_cases q : k = 0
    · subst q; simp [m1]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.updateCol_ne q, smul_eq_mul]; ring
  have ee : (1 - t) • M + t • (fun j => (M j).updateCol 0 (c j)) = fun j => (M j).updateCol 0 ((1 - t) • b j + t • c j) := funext e
  rw [ee]
  refine ⟨fun j => ?_, fun i j ij u u0 q => nb i j ij ⟨t, u, t0, t1, u0, ?_⟩⟩
  · have eb : (M j).updateCol 0 (b j) = M j := by
      have : b j = fun a => M j a 0 := funext fun a => (m1 j a).symm
      rw [this, Matrix.updateCol_eq_self]
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul, eb]
    rcases t0.eq_or_lt with r | r
    · subst r; simpa using m2 j
    · have := mul_pos r (m3 j); have := mul_nonneg (sub_nonneg.2 t1) (m2 j).le; nlinarith
  · simpa only [Matrix.updateCol_self] using q

def sp (x y z : Fin (D + 1) → ℝ) : Submodule ℝ (Fin (D + 1) → ℝ) := Submodule.span ℝ (Set.range ![x, y, z])

theorem mem_sp {x y z w : Fin (D + 1) → ℝ} (p q r : ℝ) (h : w = p • x + q • y + r • z) : w ∈ sp x y z :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![p, q, r], by rw [h, Fin.sum_univ_three]; rfl⟩

theorem sp_top (hD : 3 ≤ D) (x y z : Fin (D + 1) → ℝ) : sp x y z ≠ ⊤ := fun h => by
  have h1 : finrank ℝ (sp x y z) ≤ 3 := (finrank_range_le_card ![x, y, z]).trans (by simp)
  rw [h, finrank_top, finrank_fin_fun] at h1; omega

theorem gen_c (hD : 3 ≤ D) [Finite J] (b b' : J → Fin (D + 1) → ℝ) (h : ∀ i j, i ≠ j → ∀ u : ℝ, 0 < u → b i ≠ u • b j) (h' : ∀ i j, i ≠ j → ∀ u : ℝ, 0 < u → b' i ≠ u • b' j) :
    ∃ c : J → Fin (D + 1) → ℝ, (∀ j, (∀ r : ℝ, r • b j ≠ c j) ∧ ∀ r : ℝ, r • b' j ≠ c j) ∧ ∀ i j, i ≠ j → ¬ Bad b c i j ∧ ¬ Bad b' c i j := by
  classical
  have := Fintype.ofFinite J
  suffices key : ∀ S : Finset J, ∃ c : J → Fin (D + 1) → ℝ, (∀ j ∈ S, (∀ r : ℝ, r • b j ≠ c j) ∧ ∀ r : ℝ, r • b' j ≠ c j) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Bad b c i j ∧ ¬ Bad b' c i j by
    obtain ⟨c, c1, c2⟩ := key Finset.univ
    exact ⟨c, fun j => c1 j (Finset.mem_univ j), fun i j => c2 i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun j hj => absurd hj (Finset.notMem_empty j), fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S ha ih =>
    obtain ⟨c, c1, c2⟩ := ih
    let F : Finset (Subspace ℝ (Fin (D + 1) → ℝ)) := {sp (b a) (b a) (b a), sp (b' a) (b' a) (b' a)} ∪ (S.image (fun j => sp (c j) (b j) (b a)) ∪ S.image fun j => sp (c j) (b' j) (b' a))
    have nF : ⊤ ∉ F := fun h => by
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h
      rcases h with (h | h) | ⟨j, -, h⟩ | ⟨j, -, h⟩
      · exact sp_top hD _ _ _ h.symm
      · exact sp_top hD _ _ _ h.symm
      · exact sp_top hD _ _ _ h
      · exact sp_top hD _ _ _ h
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem nF)
    have hw : ∀ p ∈ F, w ∉ p := fun p hp q => hw (Set.mem_iUnion₂.2 ⟨p, hp, q⟩)
    have w1 : w ∉ sp (b a) (b a) (b a) := hw _ (by simp [F])
    have w2 : w ∉ sp (b' a) (b' a) (b' a) := hw _ (by simp [F])
    have w3 : ∀ j ∈ S, w ∉ sp (c j) (b j) (b a) := fun j hj => hw _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)))
    have w4 : ∀ j ∈ S, w ∉ sp (c j) (b' j) (b' a) := fun j hj => hw _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
    have ne : ∀ {j}, j ∈ S → j ≠ a := fun hj q => ha (q ▸ hj)
    have cS : ∀ {j}, j ∈ S → Function.update c a w j = c j := fun hj => Function.update_of_ne (ne hj) _ _
    have ca : Function.update c a w a = w := Function.update_self _ _ _
    -- the two cases with the new name
    have k1 : ∀ {β : J → Fin (D + 1) → ℝ}, (∀ i j, i ≠ j → ∀ u : ℝ, 0 < u → β i ≠ u • β j) → ∀ {j}, j ∈ S → w ∉ sp (c j) (β j) (β a) → ¬ Bad β (Function.update c a w) a j := by
      rintro β hβ j hj n ⟨t, u, t0, t1, u0, e⟩
      rw [ca, cS hj] at e
      rcases t0.eq_or_lt with r | r
      · subst r; exact hβ a j (ne hj).symm u u0 (by simpa using e)
      · refine n (mem_sp u (t⁻¹ * (u * (1 - t))) (-(t⁻¹ * (1 - t))) ?_)
        have e2 : t • w = u • ((1 - t) • β j + t • c j) - (1 - t) • β a := by rw [← e]; abel
        have e3 : w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ r.ne', one_smul]
        rw [e3, e2]
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    have k2 : ∀ {β : J → Fin (D + 1) → ℝ}, (∀ i j, i ≠ j → ∀ u : ℝ, 0 < u → β i ≠ u • β j) → ∀ {j}, j ∈ S → w ∉ sp (c j) (β j) (β a) → ¬ Bad β (Function.update c a w) j a := by
      rintro β hβ j hj n ⟨t, u, t0, t1, u0, e⟩
      refine k1 hβ hj n ⟨t, u⁻¹, t0, t1, inv_pos.2 u0, ?_⟩
      rw [e, smul_smul, inv_mul_cancel₀ u0.ne', one_smul]
    refine ⟨Function.update c a w, fun j hj => ?_, fun i hi j hj ij => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [ca]
        exact ⟨fun r q => w1 (mem_sp r 0 0 (by rw [← q]; simp)), fun r q => w2 (mem_sp r 0 0 (by rw [← q]; simp))⟩
      · rw [cS hj]; exact c1 j hj
    · rcases Finset.mem_insert.1 hi with hi | hi <;> rcases Finset.mem_insert.1 hj with hj | hj
      · exact absurd (hi.trans hj.symm) ij
      · rw [hi]; exact ⟨k1 h hj (w3 j hj), k1 h' hj (w4 j hj)⟩
      · rw [hj]; exact ⟨k2 h hi (w3 i hi), k2 h' hi (w4 i hi)⟩
      · have := c2 i hi j hj ij
        unfold Bad at this ⊢; rw [cS hi, cS hj]; exact this

/-- LEMMA P: one number of segments joins any two members, for all sign lists -/
theorem poly_W (hD : 3 ≤ D) [Finite J] : ∃ N, ∀ (s : J → ℝ), (∀ j, s j ≠ 0) → ∀ K ∈ Wd (D := D) s, ∀ C ∈ Wd (D := D) s, Rc (Wd s) N K C := by
  obtain ⟨N, hN⟩ := rc_fix (D := D) (J := J) (by omega)
  refine ⟨N + 1 + N + 1 + N, fun s s0 K hK C hC => ?_⟩
  have nz : ∀ {C : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}, C ∈ Wd s → ∀ j, (fun a => C j a 0) ≠ 0 := fun {C} hC j q => by
    have := hC.1 j
    rw [Matrix.det_eq_zero_of_column_eq_zero 0 fun a => congrFun q a, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨c, c1, c2⟩ := gen_c hD (fun j a => K j a 0) (fun j a => C j a 0) hK.2 hC.2
  obtain ⟨M, M', m1, m2, m3⟩ := move_all (by omega) (b := fun j a => K j a 0) (c := c) (fun j => (LinearIndependent.pair_iff' (nz hK j)).2 (c1 j).1) (fun i j ij => (c2 i j ij).1) s0
  obtain ⟨P, P', p1, p2, p3⟩ := move_all (by omega) (b := fun j a => C j a 0) (c := c) (fun j => (LinearIndependent.pair_iff' (nz hC j)).2 (c1 j).2) (fun i j ij => (c2 i j ij).2) s0
  have r1 := hN s K M hK m3.left fun j a => (m1 j a).symm
  have r2 := hN s M' P' m3.right p3.right fun j a => by rw [m2, p2]
  have r3 := hN s P C p3.left hC p1
  exact (((r1.trans (Rc.one m3)).trans r2).trans (Rc.one p3.symm)).trans r3
end

end PT4.Jp
