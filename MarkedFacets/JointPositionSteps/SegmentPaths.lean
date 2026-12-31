/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsEverySpace.NearMatrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Paths of a bounded number of segments in GL_n with positive determinant.

(1) For ONE matrix M with det M not 0: M is a product of matrices 1 + c E_ab (a /= b) and a diagonal matrix with entries that are not 0. The segment from 1 to 1 + c E_ab has determinant 1. A diagonal entry goes on a segment to its sign; two signs -1 are removed, and one sign -1 is moved to the first place, by segments through the matrix that exchanges two rows. So segments with determinant not 0 join diag(e, 1, .., 1), e = 1 or -1, to M; the determinant keeps its sign on them, so e = 1 if det M > 0 (`pp_all`, `rc_pos`). (2) ONE number for the compact set of the orthogonal matrices with determinant >= 0: near each of its points one more segment is enough, since { det > 0 } is open; finitely many neighbourhoods cover (`rc_unif`). (3) M = Q R with Q orthogonal and R upper triangular with positive diagonal (`Library/TwoFacetsEverySpace/NearMatrices.lean`). Then det Q > 0, and the segment from Q to M is Q((1-t) + t R), of positive determinant. So one more segment gives M.

=== STATEMENTS
`Sg X x y`: the segment from x to y lies in X. `Rc X n x y`: y is reached from x by n segments in X. `gl_poly`: for n >= 1 there is ONE number N such that each real n x n matrix M with det M > 0 is reached from 1 by N segments inside { det > 0 }.

=== FIDELITY
The number of segments is bounded; no value of the bound is given. No published theorem is a hypothesis.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace PT4.Cnc
/-- the orthogonal matrices are a compact set -/
theorem ort_cpt {D : ℕ} : IsCompact (Ort D) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c : Continuous fun q : Fin D → Fin D → ℝ => (Matrix.of q : Matrix (Fin D) (Fin D) ℝ) := continuous_id
    exact isClosed_eq (c.matrix_transpose.matrix_mul c) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin D → Fin D → ℝ)) (r := 1)).subset fun q hq => ?_
    rw [Metric.mem_closedBall]
    refine (dist_pi_le_iff zero_le_one).2 fun i => (dist_pi_le_iff zero_le_one).2 fun j => ?_
    rw [Real.dist_eq]; simpa using ort_abs hq i j
end PT4.Cnc

namespace PT4.Jp

section chain
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {X : Set E} {X' : Set E'} {x y z : E} {n m : ℕ}

/-- the segment from x to y lies in X -/
def Sg (X : Set E) (x y : E) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ X

/-- y is reached from x by n segments in X -/
def Rc (X : Set E) : ℕ → E → E → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, Rc X n x z ∧ Sg X z y

theorem Sg.refl (h : x ∈ X) : Sg X x x := fun t _ _ => by rw [← add_smul, sub_add_cancel, one_smul]; exact h
theorem Sg.symm (h : Sg X x y) : Sg X y x := fun t t0 t1 => by
  have := h (1 - t) (by linarith) (by linarith)
  rwa [sub_sub_cancel, add_comm] at this
theorem Sg.left (h : Sg X x y) : x ∈ X := by simpa using h 0 le_rfl zero_le_one
theorem Sg.right (h : Sg X x y) : y ∈ X := by simpa using h 1 zero_le_one le_rfl

theorem Rc.one (h : Sg X x y) : Rc X 1 x y := ⟨x, rfl, h⟩

theorem Rc.trans (h : Rc X n x y) : ∀ {m : ℕ} {z : E}, Rc X m y z → Rc X (n + m) x z
  | 0, _, h' => by have h' : y = _ := h'; subst h'; exact h
  | m + 1, _, ⟨w, h1, h2⟩ => ⟨w, Rc.trans h h1, h2⟩

theorem Rc.symm : ∀ {n : ℕ} {x y : E}, Rc X n x y → Rc X n y x
  | 0, _, _, h => Eq.symm h
  | n + 1, x, y, ⟨z, h1, h2⟩ => by
    have := (Rc.one h2.symm).trans (Rc.symm h1)
    rwa [add_comm] at this

theorem Rc.succ (h : Rc X n x y) (hy : y ∈ X) : Rc X (n + 1) x y := ⟨y, h, Sg.refl hy⟩
theorem Rc.mono (h : Rc X n x y) (hy : y ∈ X) (nm : n ≤ m) : Rc X m x y := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ hy

theorem Sg.map {f : E → E'} (hf : ∀ x y (t : ℝ), f ((1 - t) • x + t • y) = (1 - t) • f x + t • f y) (hX : ∀ x ∈ X, f x ∈ X') (h : Sg X x y) : Sg X' (f x) (f y) := fun t t0 t1 => by
  rw [← hf]; exact hX _ (h t t0 t1)
theorem Rc.map {f : E → E'} (hf : ∀ x y (t : ℝ), f ((1 - t) • x + t • y) = (1 - t) • f x + t • f y) (hX : ∀ x ∈ X, f x ∈ X') : ∀ {n : ℕ} {x y : E}, Rc X n x y → Rc X' n (f x) (f y)
  | 0, _, _, h => congrArg f h
  | _ + 1, _, _, ⟨z, h1, h2⟩ => ⟨f z, Rc.map hf hX h1, h2.map hf hX⟩

theorem Rc.nodes : ∀ {n : ℕ} {x y : E}, Rc X n x y → ∃ p : ℕ → E, p 0 = x ∧ p n = y ∧ ∀ i < n, Sg X (p i) (p (i + 1))
  | 0, x, y, h => ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, x, y, ⟨z, h1, h2⟩ => by
    obtain ⟨p, p0, p1, p2⟩ := Rc.nodes h1
    refine ⟨fun i => if i ≤ n then p i else y, by simp [p0], by simp, fun i hi => ?_⟩
    have hi' : i ≤ n := by omega
    rcases hi'.lt_or_eq with q | q
    · have a : i + 1 ≤ n := q
      simp only [hi', a, ite_true]; exact p2 i q
    · subst q; simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, p1]; exact h2

end chain

/-- a compact set in an open set: one number of segments is enough -/
theorem rc_unif {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X K : Set E} (oX : IsOpen X) (cK : IsCompact K) (KX : K ⊆ X) {x : E} (h : ∀ y ∈ K, ∃ n, Rc X n x y) : ∃ n, ∀ y ∈ K, Rc X n x y := by
  let U : ℕ → Set E := fun n => interior {y | y ∈ X ∧ Rc X n x y}
  have mo : Monotone U := monotone_nat_of_le_succ fun n => interior_mono fun y hy => ⟨hy.1, hy.2.succ hy.1⟩
  obtain ⟨n, hn⟩ := cK.elim_directed_cover U (fun _ => isOpen_interior) (fun y hy => by
    obtain ⟨n, hn⟩ := h y hy
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 oX y (KX hy)
    refine Set.mem_iUnion.2 ⟨n + 1, mem_interior.2 ⟨Metric.ball y ε, fun y' hy' => ⟨hε hy', y, hn, fun t t0 t1 => hε ?_⟩, Metric.isOpen_ball, Metric.mem_ball_self ε0⟩⟩
    exact convex_ball y ε (Metric.mem_ball_self ε0) hy' (by linarith) t0 (by ring)) mo.directed_le
  exact ⟨n, fun y hy => (interior_subset (hn hy)).2⟩

section gl
variable {n : ℕ}

def X0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {M | M.det ≠ 0}
def Xp (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {M | 0 < M.det}

theorem Sg.pos {x y : Matrix (Fin n) (Fin n) ℝ} (h : Sg (X0 n) x y) (hx : 0 < x.det) : Sg (Xp n) x y := fun t t0 t1 => by
  by_contra q
  have q : ((1 - t) • x + t • y).det ≤ 0 := not_lt.1 q
  have c : Continuous fun s : ℝ => ((1 - s) • x + s • y).det := by fun_prop
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' t0 c.continuousOn (show (0 : ℝ) ∈ _ from ⟨q, by simpa using hx.le⟩)
  exact h s hs.1 (hs.2.trans t1) e

theorem Rc.pos : ∀ {m : ℕ} {x y : Matrix (Fin n) (Fin n) ℝ}, Rc (X0 n) m x y → 0 < x.det → Rc (Xp n) m x y ∧ 0 < y.det
  | 0, _, _, h, hx => by have h : _ = _ := h; subst h; exact ⟨rfl, hx⟩
  | _ + 1, _, _, ⟨z, h1, h2⟩, hx => by
    obtain ⟨a, b⟩ := Rc.pos h1 hx
    exact ⟨⟨z, a, h2.pos b⟩, (h2.pos b).right⟩

theorem lin_l (A : Matrix (Fin n) (Fin n) ℝ) : ∀ x y (t : ℝ), A * ((1 - t) • x + t • y) = (1 - t) • (A * x) + t • (A * y) := fun x y t => by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
theorem lin_r (A : Matrix (Fin n) (Fin n) ℝ) : ∀ x y (t : ℝ), ((1 - t) • x + t • y) * A = (1 - t) • (x * A) + t • (y * A) := fun x y t => by rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

theorem sg_dia {d d' : Fin n → ℝ} (h : ∀ i, 0 < d i * d' i) : Sg (X0 n) (diagonal d) (diagonal d') := fun t t0 t1 => by
  have e : (1 - t) • diagonal d + t • diagonal d' = diagonal fun i => (1 - t) * d i + t * d' i := by
    ext i j; by_cases q : i = j
    · subst q; simp
    · simp [q]
  show Matrix.det _ ≠ 0
  rw [e, det_diagonal]
  refine Finset.prod_ne_zero_iff.2 fun i _ q => ?_
  have a : 0 < d i * d i := mul_self_pos.2 (left_ne_zero_of_mul (h i).ne')
  have b : (1 - t) * (d i * d i) + t * (d i * d' i) = 0 := by linear_combination d i * q
  rcases t0.eq_or_lt with r | r
  · subst r; simp at b; exact a.ne' (by simpa using b)
  · nlinarith [h i, mul_pos r (h i), mul_nonneg (sub_nonneg.2 t1) a.le]

/-- the exchange of two rows -/
def Wm (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.swap a b) id

theorem sg_blk {a b : Fin n} (ab : a ≠ b) : Sg (X0 n) (diagonal (Function.update 1 a (-1))) (Wm a b) := fun t t0 t1 => by
  show Matrix.det _ ≠ 0
  intro q
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have ent : ∀ k, (1 - t) * ((Function.update 1 a (-1) : Fin n → ℝ) k * v k) + t * v (Equiv.swap a b k) = 0 := fun k => by
    have := congrFun hv k
    rw [add_mulVec, smul_mulVec, smul_mulVec] at this
    have w : (Wm a b *ᵥ v) k = v (Equiv.swap a b k) := by
      show (1 : Matrix (Fin n) (Fin n) ℝ) (Equiv.swap a b k) ⬝ᵥ v = _
      have := congrFun (one_mulVec v) (Equiv.swap a b k); exact this
    simpa [mulVec_diagonal, w] using this
  have ea := ent a
  have eb := ent b
  rw [Function.update_self, Equiv.swap_apply_left] at ea
  rw [Function.update_of_ne ab.symm, Equiv.swap_apply_right, Pi.one_apply] at eb
  have p : 0 < (1 - t) ^ 2 + t ^ 2 := by
    rcases t0.eq_or_lt with r | r
    · subst r; norm_num
    · positivity
  have va : v a = 0 := by
    have : ((1 - t) ^ 2 + t ^ 2) * v a = 0 := by linear_combination t * eb - (1 - t) * ea
    exact (mul_eq_zero.1 this).resolve_left p.ne'
  have vb : v b = 0 := by
    have : ((1 - t) ^ 2 + t ^ 2) * v b = 0 := by linear_combination t * ea + (1 - t) * eb
    exact (mul_eq_zero.1 this).resolve_left p.ne'
  refine v0 (funext fun k => ?_)
  by_cases ka : k = a
  · rw [ka, va]; rfl
  by_cases kb : k = b
  · rw [kb, vb]; rfl
  have := ent k
  rw [Function.update_of_ne ka, Equiv.swap_apply_of_ne_of_ne ka kb, Pi.one_apply] at this
  show v k = 0
  linarith

theorem wm_comm (a b : Fin n) : Wm a b = Wm b a := by unfold Wm; rw [Equiv.swap_comm]

def Rf (i0 : Fin n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ := diagonal (Function.update 1 i0 ε)

theorem rf_mul (i0 : Fin n) (a b : ℝ) : Rf i0 a * Rf i0 b = Rf i0 (a * b) := by
  unfold Rf; rw [diagonal_mul_diagonal]; congr 1; funext i
  by_cases h : i = i0
  · subst h; simp
  · simp [h]

def Pp (i0 : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ N, Rc (X0 n) N (Rf i0 ε) M

theorem Pp.mul {i0 : Fin n} {A B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) (h : Pp i0 A) (h' : Pp i0 B) : Pp i0 (A * B) := by
  obtain ⟨a, a1, N, h⟩ := h
  obtain ⟨b, b1, N', h'⟩ := h'
  have ra : (Rf i0 a).det ≠ 0 := by
    unfold Rf; rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases q : i = i0
    · subst q; rw [Function.update_self]; rcases a1 with r | r <;> rw [r] <;> norm_num
    · rw [Function.update_of_ne q]; exact one_ne_zero
  refine ⟨a * b, by rcases a1 with r | r <;> rcases b1 with r' | r' <;> rw [r, r'] <;> norm_num, N' + N, ?_⟩
  rw [← rf_mul]
  have h1 : Rc (X0 n) N' (Rf i0 a * Rf i0 b) (Rf i0 a * B) := h'.map (lin_l _) fun x hx => by
    show Matrix.det _ ≠ 0; rw [det_mul]; exact mul_ne_zero ra hx
  have h2 : Rc (X0 n) N (Rf i0 a * B) (A * B) := h.map (f := fun x => x * B) (lin_r B) fun x hx => by show Matrix.det (x * B) ≠ 0; rw [det_mul]; exact mul_ne_zero hx hB
  exact h1.trans h2

theorem pp_one (i0 a : Fin n) {c : ℝ} (hc : c ≠ 0) : Pp i0 (diagonal (Function.update 1 a c)) := by
  rcases lt_or_gt_of_ne hc with q | q
  · have s2 : Sg (X0 n) (diagonal (Function.update 1 a (-1))) (diagonal (Function.update 1 a c)) := sg_dia fun i => by
      by_cases h : i = a
      · subst h; simp; exact q
      · simp [h]
    refine ⟨-1, .inr rfl, ?_⟩
    by_cases h : a = i0
    · subst h; exact ⟨1, Rc.one s2⟩
    · exact ⟨1 + 1 + 1, ((Rc.one (sg_blk (Ne.symm h))).trans (Rc.one (by rw [wm_comm]; exact (sg_blk h).symm))).trans (Rc.one s2)⟩
  · refine ⟨1, .inl rfl, 1, Rc.one (sg_dia fun i => ?_)⟩
    have e : (Function.update 1 i0 1 : Fin n → ℝ) = 1 := Function.update_eq_self i0 _
    rw [e, Pi.one_apply, one_mul]
    by_cases h : i = a
    · subst h; simp; exact q
    · simp [h]

theorem pp_all (i0 : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) : Pp i0 M := by
  have id1 : Pp i0 (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have := pp_one i0 i0 one_ne_zero
    rwa [show (Function.update 1 i0 1 : Fin n → ℝ) = 1 from Function.update_eq_self i0 _, show diagonal (1 : Fin n → ℝ) = 1 from diagonal_one] at this
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (Pp i0) M hM (fun D hD => ?_) (fun t => ?_) fun A B _ hB a b => a.mul hB b
  · have hD : ∀ i, D i ≠ 0 := fun i => by rw [det_diagonal] at hD; exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
    have key : ∀ s : Finset (Fin n), Pp i0 (diagonal fun i => if i ∈ s then D i else 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using id1
      | insert a s ha ih =>
        have := ih.mul (B := diagonal (Function.update 1 a (D a))) (by
          rw [det_diagonal]; refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
          by_cases h : i = a
          · subst h; simp [hD]
          · simp [h]) (pp_one i0 a (hD a))
        convert this using 1
        rw [diagonal_mul_diagonal]; congr 1; funext i
        by_cases h : i = a
        · subst h; simp [ha]
        · simp [h]
    simpa using key Finset.univ
  · refine ⟨1, .inl rfl, 1, Rc.one fun s _ _ => ?_⟩
    have e : Rf i0 1 = 1 := by unfold Rf; rw [show (Function.update 1 i0 1 : Fin n → ℝ) = 1 from Function.update_eq_self i0 _]; exact diagonal_one
    rw [e]
    show Matrix.det _ ≠ 0
    have : (1 - s) • (1 : Matrix (Fin n) (Fin n) ℝ) + s • t.toMatrix = transvection t.i t.j (s * t.c) := by
      ext i j
      simp only [TransvectionStruct.toMatrix, transvection, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      split_ifs <;> ring
    rw [this, det_transvection_of_ne _ _ t.hij]; exact one_ne_zero

theorem rc_pos (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : 0 < M.det) : ∃ N, Rc (Xp n) N 1 M := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨ε, h, N, hN⟩ := pp_all i0 M hM.ne'
  have dt : ∀ ε, (Rf i0 ε).det = ε := fun ε => by unfold Rf; rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  have e1 : ε = 1 := by
    refine h.resolve_right fun q => ?_
    have := (hN.symm.pos hM).2
    rw [dt, q] at this; linarith
  subst e1
  have e : Rf i0 1 = 1 := by unfold Rf; rw [show (Function.update 1 i0 1 : Fin n → ℝ) = 1 from Function.update_eq_self i0 _]; exact diagonal_one
  rw [e] at hN
  exact ⟨N, (hN.pos (by rw [det_one]; exact one_pos)).1⟩

open PT4.Cnc in
/-- one number of segments joins 1 to each matrix with positive determinant, inside these matrices -/
theorem gl_poly (hn : 0 < n) : ∃ N, ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < M.det → Rc (Xp n) N 1 M := by
  let Y : Set (Fin n → Fin n → ℝ) := {q | 0 < (Matrix.of q : Matrix (Fin n) (Fin n) ℝ).det}
  have cd : Continuous fun q : Fin n → Fin n → ℝ => (Matrix.of q : Matrix (Fin n) (Fin n) ℝ).det := by
    have c : Continuous fun q : Fin n → Fin n → ℝ => (Matrix.of q : Matrix (Fin n) (Fin n) ℝ) := continuous_id
    exact c.matrix_det
  have oY : IsOpen Y := isOpen_lt continuous_const cd
  have cK : IsCompact (Ort n ∩ {q | 0 ≤ (Matrix.of q : Matrix (Fin n) (Fin n) ℝ).det}) := ort_cpt.inter_right (isClosed_le continuous_const cd)
  have d0 : ∀ q ∈ Ort n, (Matrix.of q : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := fun q hq z => by
    have := congrArg Matrix.det (show (Matrix.of q : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.of q = 1 from hq)
    rw [Matrix.det_mul, z, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  obtain ⟨N, hN⟩ := rc_unif (x := fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j) oY cK (fun q hq => lt_of_le_of_ne hq.2 (d0 q hq.1).symm) fun q hq => rc_pos hn (M := Matrix.of q) (lt_of_le_of_ne hq.2 (d0 q hq.1).symm)
  refine ⟨N + 1, fun M hM => ⟨qf M, ?_, ?_⟩⟩
  · have dq : 0 < (qf M).det := by
      have h1 := congrArg Matrix.det (qf_rf hM.ne')
      rw [det_mul, det_of_isUpperTriangular (rf_tri hM.ne')] at h1
      have h2 : 0 < ∏ i, rf M i i := Finset.prod_pos fun i _ => rf_pos hM.ne' i
      rw [h1] at hM
      exact (pos_iff_pos_of_mul_pos hM).2 h2
    exact hN _ ⟨qf_ort hM.ne', dq.le⟩
  · intro t t0 t1
    have h1 := congrArg Matrix.det (qf_rf hM.ne')
    have e : (1 - t) • qf M + t • M = qf M * ((1 - t) • 1 + t • rf M) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← qf_rf hM.ne']
    have p : 0 < ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • rf M).det := by
      rw [det_of_isUpperTriangular]
      · refine Finset.prod_pos fun i _ => ?_
        have := rf_pos hM.ne' i
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rcases t0.eq_or_lt with r | r
        · subst r; norm_num
        · have := mul_pos r this; linarith
      · intro i j hij
        have := rf_tri hM.ne' hij
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
        simp [this, hne]
    show 0 < Matrix.det ((1 - t) • qf M + t • M)
    rw [e, det_mul]
    refine mul_pos ?_ p
    rw [det_mul, det_of_isUpperTriangular (rf_tri hM.ne')] at h1
    have h2 : 0 < ∏ i, rf M i i := Finset.prod_pos fun i _ => rf_pos hM.ne' i
    rw [h1] at hM
    exact (pos_iff_pos_of_mul_pos hM).2 h2
end gl

end PT4.Jp
