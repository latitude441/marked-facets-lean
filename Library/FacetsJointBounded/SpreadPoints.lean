/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`sp y j` = the sum over k in T of e(y_j - y_k), e(u) = u/|u|, e(0) = 0.

Points that push each other apart, the reflection frame, gram-schmidt.
sp_mono: (e(a) - e(b)).(a - b) = |a| + |b| - e(a).b - e(b).a >= 0 by Cauchy-Schwarz; the summand k = i has a = 0 and the value |b| = |y_i - y_j|. sp_far: Cauchy-Schwarz again. gs: the usual induction.

Notes on the statements. All statements are for all y, w; no topology, no cited theorem.

=== STATEMENTS
* sp, sp_mono, sp_far, sp_bd, sp_ne, Hh, Hh_sq, st, st_inj, st_ne, gs : Points that push each other apart, the reflection frame, gram-schmidt. `sp y j` = the sum over k in T of e(y_j - y_k), e(u) = u/|u|, e(0) = 0.
* gs_det : The segment from w to its Gram-Schmidt basis consists of bases
-/

/-! # Facets joint bounded: spread points

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Matrix

namespace PT4.JrT

variable {n : Type} [Fintype n]

/-- the length -/
noncomputable def nn (u : n → ℝ) : ℝ := √(u ⬝ᵥ u)

noncomputable def uv (u : n → ℝ) : n → ℝ := (nn u)⁻¹ • u

theorem dd_nn (u : n → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem nn_nn (u : n → ℝ) : 0 ≤ nn u := Real.sqrt_nonneg _

theorem nn_sq (u : n → ℝ) : nn u * nn u = u ⬝ᵥ u := Real.mul_self_sqrt (dd_nn u)

theorem dd_pos {u : n → ℝ} (h : u ≠ 0) : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dd_nn u) fun q => h (dotProduct_self_eq_zero.1 q.symm)

theorem nn_pos {u : n → ℝ} (h : u ≠ 0) : 0 < nn u := Real.sqrt_pos.2 (dd_pos h)

theorem nn_zero : nn (0 : n → ℝ) = 0 := by simp [nn]

theorem uv_zero : uv (0 : n → ℝ) = 0 := by simp [uv]

theorem cs (a b : n → ℝ) : a ⬝ᵥ b ≤ nn a * nn b := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  simpa only [nn, dotProduct, pow_two] using this

theorem uv_dot_self (a : n → ℝ) : uv a ⬝ᵥ a = nn a := by
  by_cases h : a = 0
  · rw [h, uv_zero, nn_zero, zero_dotProduct]
  · rw [uv, smul_dotProduct, smul_eq_mul, ← nn_sq, ← mul_assoc, inv_mul_cancel₀ (nn_pos h).ne', one_mul]

theorem uv_dot_le (a b : n → ℝ) : uv a ⬝ᵥ b ≤ nn b := by
  by_cases h : a = 0
  · rw [h, uv_zero, zero_dotProduct]; exact nn_nn b
  · rw [uv, smul_dotProduct, smul_eq_mul]
    calc (nn a)⁻¹ * (a ⬝ᵥ b) ≤ (nn a)⁻¹ * (nn a * nn b) := mul_le_mul_of_nonneg_left (cs a b) (inv_nonneg.2 (nn_nn a))
      _ = nn b := by rw [← mul_assoc, inv_mul_cancel₀ (nn_pos h).ne', one_mul]

theorem uv_unit {a : n → ℝ} (h : a ≠ 0) : uv a ⬝ᵥ uv a = 1 := by
  rw [show uv a ⬝ᵥ uv a = uv a ⬝ᵥ ((nn a)⁻¹ • a) from rfl, dotProduct_smul, uv_dot_self, smul_eq_mul, inv_mul_cancel₀ (nn_pos h).ne']

theorem uv_mono (a b : n → ℝ) : 0 ≤ (uv a - uv b) ⬝ᵥ (a - b) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, uv_dot_self, uv_dot_self]
  linarith [uv_dot_le a b, uv_dot_le b a]

theorem uv_abs (a : n → ℝ) (i : n) : |uv a i| ≤ 1 := by
  by_cases h : a = 0
  · rw [h, uv_zero]; simp
  · refine abs_le_of_sq_le_sq ?_ zero_le_one |>.trans le_rfl
    have := Finset.single_le_sum (f := fun i => uv a i * uv a i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have e := uv_unit h
    unfold dotProduct at e
    rw [e] at this
    simpa [pow_two] using this

section

variable {J : Type} (T : Finset J)

noncomputable def sp (y : J → n → ℝ) (j : J) : n → ℝ := ∑ k ∈ T, uv (y j - y k)

theorem sp_mono (y : J → n → ℝ) {i : J} (hi : i ∈ T) (j : J) : nn (y i - y j) ≤ (sp T y i - sp T y j) ⬝ᵥ (y i - y j) := by
  have e : (sp T y i - sp T y j) ⬝ᵥ (y i - y j) = ∑ k ∈ T, (uv (y i - y k) - uv (y j - y k)) ⬝ᵥ ((y i - y k) - (y j - y k)) := by
    simp only [sub_sub_sub_cancel_right]
    rw [sp, sp, ← Finset.sum_sub_distrib, sum_dotProduct]
  rw [e]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => uv_mono _ _) hi)
  have h : y i - y j = -(y j - y i) := (neg_sub _ _).symm
  rw [sub_self, uv_zero, zero_sub, zero_sub, neg_dotProduct_neg, uv_dot_self, h]
  unfold nn; rw [neg_dotProduct_neg]

theorem sp_far (y : J → n → ℝ) {i : J} (hi : i ∈ T) {j : J} (h : y i ≠ y j) : 1 ≤ (sp T y i - sp T y j) ⬝ᵥ (sp T y i - sp T y j) := by
  have p := nn_pos (sub_ne_zero.2 h)
  have h1 := (sp_mono T y hi j).trans (cs _ _)
  have h2 : 1 ≤ nn (sp T y i - sp T y j) := by
    by_contra q; push Not at q
    nlinarith
  rw [← nn_sq]; nlinarith

theorem sp_bd (y : J → n → ℝ) (j : J) (a : n) : |sp T y j a| ≤ T.card := by
  rw [sp, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => uv_abs _ a).trans (by simp))

/-- the points on the way -/
noncomputable def mv (q : ℝ) (y : J → n → ℝ) (j : J) : n → ℝ := (1 - q) • y j + q • sp T y j

theorem sp_ne {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (y : J → n → ℝ) {i : J} (hi : i ∈ T) {j : J} (h : y i ≠ y j) : mv T q y i ≠ mv T q y j := fun e => by
  have d := sub_ne_zero.2 h
  have h1 := sp_mono T y hi j
  have h2 : (mv T q y i - mv T q y j) ⬝ᵥ (y i - y j) = (1 - q) * ((y i - y j) ⬝ᵥ (y i - y j)) + q * ((sp T y i - sp T y j) ⬝ᵥ (y i - y j)) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, ← smul_dotProduct, ← add_dotProduct]
    congr 1; unfold mv; module
  rw [e, sub_self, zero_dotProduct] at h2
  have p1 := dd_pos d
  have p2 := nn_pos d
  rcases eq_or_lt_of_le q0 with r | r
  · rw [← r] at h2; linarith
  · have := mul_nonneg (sub_nonneg.2 q1) p1.le
    have := mul_pos r (p2.trans_le h1)
    linarith

end

/-! ## The reflection frame over the sphere without e0 -/
/-- the vector (1, -y) -/
def vv (y : Fin 3 → ℝ) : Fin 4 → ℝ := vecCons 1 (-y)

theorem vv_dot (y : Fin 3 → ℝ) : vv y ⬝ᵥ vv y = 1 + y ⬝ᵥ y := by simp [vv]

theorem r_pos (y : Fin 3 → ℝ) : 0 < 1 + y ⬝ᵥ y := by linarith [dd_nn y]

/-- the reflection in (1, -y) -/
noncomputable def Hh (y : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := 1 - (2 * (1 + y ⬝ᵥ y)⁻¹) • vecMulVec (vv y) (vv y)

theorem Hh_sq (y : Fin 3 → ℝ) : Hh y * Hh y = 1 := by
  have h : vecMulVec (vv y) (vv y) * vecMulVec (vv y) (vv y) = (1 + y ⬝ᵥ y) • vecMulVec (vv y) (vv y) := by
    rw [vecMulVec_mul_vecMulVec, vv_dot]
    ext a b; simp [vecMulVec_apply]; ring
  unfold Hh
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, h, smul_smul]
  have : 2 * (1 + y ⬝ᵥ y)⁻¹ * (2 * (1 + y ⬝ᵥ y)⁻¹) * (1 + y ⬝ᵥ y) = 2 * (1 + y ⬝ᵥ y)⁻¹ + 2 * (1 + y ⬝ᵥ y)⁻¹ := by
    field_simp [(r_pos y).ne']; ring
  rw [this, add_smul]; abel

theorem Hh_tr (y : Fin 3 → ℝ) : (Hh y)ᵀ = Hh y := by
  unfold Hh; rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem Hh_det (y : Fin 3 → ℝ) : (Hh y).det ≠ 0 := fun h => by
  have := congrArg det (Hh_sq y)
  rw [det_mul, h, det_one, zero_mul] at this
  exact zero_ne_one this

/-- the first column of the reflection -/
noncomputable def st (y : Fin 3 → ℝ) : Fin 4 → ℝ := vecCons (1 - 2 * (1 + y ⬝ᵥ y)⁻¹) ((2 * (1 + y ⬝ᵥ y)⁻¹) • y)

theorem Hh_col (y : Fin 3 → ℝ) (a : Fin 4) : Hh y a 0 = st y a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [Hh, st, vv]
  · simp [Hh, st, vv]

theorem st_unit (y : Fin 3 → ℝ) : st y ⬝ᵥ st y = 1 := by
  have := congrFun (congrFun (Hh_sq y) 0) 0
  rw [Matrix.mul_apply, one_apply_eq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by rw [← Hh_col, ← congrFun (congrFun (Hh_tr y) 0) a, transpose_apply]

theorem st_inj {y y' : Fin 3 → ℝ} (h : st y = st y') : y = y' := by
  have h0 := congrFun h 0
  simp only [st, cons_val_zero, sub_right_inj] at h0
  funext i
  have hi := congrFun h i.succ
  simp only [st, cons_val_succ, Pi.smul_apply, smul_eq_mul] at hi
  rw [← h0] at hi
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (inv_ne_zero (r_pos y).ne')) hi

theorem st_ne (y : Fin 3 → ℝ) : st y 0 ≠ 1 := by
  simp only [st, cons_val_zero]
  have := inv_pos.2 (r_pos y)
  intro h; linarith

/-- the chart: a ray other than e0 gives a point of R^3 -/
noncomputable def ch (b : Fin 4 → ℝ) : Fin 3 → ℝ := (nn b - b 0)⁻¹ • Fin.tail b

theorem ch_pos {b : Fin 4 → ℝ} (h : ∀ t : ℝ, 0 < t → b ≠ t • Pi.single 0 1) (b0 : b ≠ 0) : 0 < nn b - b 0 := by
  have e : b ⬝ᵥ b = b 0 * b 0 + Fin.tail b ⬝ᵥ Fin.tail b := by simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
  have p := nn_pos b0
  have s := nn_sq b
  have t := dd_nn (Fin.tail b)
  by_contra q; push Not at q
  have q1 : Fin.tail b ⬝ᵥ Fin.tail b = 0 := by nlinarith
  have q2 := dotProduct_self_eq_zero.1 q1
  have q3 : nn b = b 0 := by
    rw [q1, add_zero, ← s] at e
    nlinarith
  refine h (nn b) p (funext fun a => ?_)
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [q3]
  · have := congrFun q2 i
    simpa [Fin.tail] using this

theorem st_ch {b : Fin 4 → ℝ} (h : 0 < nn b - b 0) (b0 : b ≠ 0) : nn b • st (ch b) = b := by
  have e : b ⬝ᵥ b = b 0 * b 0 + Fin.tail b ⬝ᵥ Fin.tail b := by simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
  have p := nn_pos b0
  have s := nn_sq b
  have r : 2 * (1 + ch b ⬝ᵥ ch b)⁻¹ = (nn b - b 0) * (nn b)⁻¹ := by
    have : 1 + ch b ⬝ᵥ ch b = 2 * nn b * (nn b - b 0)⁻¹ := by
      rw [ch, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, show Fin.tail b ⬝ᵥ Fin.tail b = nn b * nn b - b 0 * b 0 by rw [s, e]; ring]
      field_simp [h.ne']; ring
    rw [this]; field_simp [h.ne', p.ne']
  funext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [st, Pi.smul_apply, cons_val_zero, smul_eq_mul, r]; field_simp [p.ne']; ring
  · simp only [st, Pi.smul_apply, cons_val_succ, smul_eq_mul]
    rw [r]; simp only [ch, Pi.smul_apply, smul_eq_mul, Fin.tail]; field_simp [h.ne', p.ne']

/-! ## Gram-Schmidt -/
/-- the step k: take the parts along the earlier vectors away, then divide by the length -/
noncomputable def rs (k : Fin 4) (v : Fin 4 → (Fin 4 → ℝ)) : (Fin 4 → ℝ) := v k - ∑ i ∈ Finset.univ.filter (· < k), (v k ⬝ᵥ v i) • v i

noncomputable def stp (k : Fin 4) (v : Fin 4 → (Fin 4 → ℝ)) : Fin 4 → (Fin 4 → ℝ) := Function.update v k (uv (rs k v))

noncomputable def gsn (w : Fin 4 → (Fin 4 → ℝ)) : ℕ → Fin 4 → (Fin 4 → ℝ)
  | 0 => w
  | m + 1 => if h : m < 4 then stp ⟨m, h⟩ (gsn w m) else gsn w m

noncomputable def gs (w : Fin 4 → (Fin 4 → ℝ)) : Fin 4 → (Fin 4 → ℝ) := gsn w 4

/-- what is true after m steps -/
structure Inv (w v : Fin 4 → (Fin 4 → ℝ)) (m : ℕ) : Prop where
  on : ∀ i j : Fin 4, i.1 < m → j.1 < m → v i ⬝ᵥ v j = if i = j then 1 else 0
  lo : ∀ i j : Fin 4, i.1 < m → j < i → v i ⬝ᵥ w j = 0
  dg : ∀ i : Fin 4, i.1 < m → 0 < v i ⬝ᵥ w i
  sm : ∀ i : Fin 4, i.1 < m → v i ∈ Submodule.span ℝ (w '' {j | j ≤ i})
  wp : ∀ i : Fin 4, i.1 < m → w i ∈ Submodule.span ℝ (v '' {j | j ≤ i})
  re : ∀ i : Fin 4, m ≤ i.1 → v i = w i

theorem rs_ne {w v : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) (k : Fin 4) (I : Inv w v k.1) : rs k v ≠ 0 := fun h => by
  rw [rs, sub_eq_zero, I.re k le_rfl] at h
  refine li.notMem_span_image (s := {j | j < k}) (x := k) (lt_irrefl k) ?_
  rw [h]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have ik := (Finset.mem_filter.1 hi).2
  exact Submodule.span_mono (Set.image_mono fun j hj => lt_of_le_of_lt hj ik) (I.sm i ik)

theorem inv_step {w v : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) (k : Fin 4) (I : Inv w v k.1) : Inv w (stp k v) (k.1 + 1) := by
  have ne := rs_ne li k I
  have vk := I.re k le_rfl
  have c0 : 0 < (nn (rs k v))⁻¹ := inv_pos.2 (nn_pos ne)
  have vn : ∀ i, i ≠ k → stp k v i = v i := fun i h => Function.update_of_ne h _ _
  have vs : stp k v k = uv (rs k v) := Function.update_self _ _ _
  have o1 : ∀ i : Fin 4, i < k → rs k v ⬝ᵥ v i = 0 := fun i ik => by
    rw [rs, sub_dotProduct, sum_dotProduct, Finset.sum_eq_single i, smul_dotProduct, I.on i i ik ik, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
    · intro j hj ji
      rw [smul_dotProduct, I.on j i (Finset.mem_filter.1 hj).2 ik, ite_eq_right ji, smul_zero]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, ik⟩) h
  have lt : ∀ {i : Fin 4}, i.1 < k.1 + 1 → i ≠ k → i < k := fun h h' => lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 h)) h'
  have o2 : ∀ j : Fin 4, j < k → rs k v ⬝ᵥ w j = 0 := fun j jk => by
    refine Submodule.span_induction (p := fun x _ => rs k v ⬝ᵥ x = 0) ?_ (dotProduct_zero _) (fun x y _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero]) (fun c x _ h => by rw [dotProduct_smul, h, smul_zero]) (I.wp j jk)
    rintro _ ⟨i, ij, rfl⟩; exact o1 i (lt_of_le_of_lt ij jk)
  have o3 : rs k v ⬝ᵥ w k = rs k v ⬝ᵥ rs k v := by
    have : w k = rs k v + ∑ i ∈ Finset.univ.filter (· < k), (v k ⬝ᵥ v i) • v i := by rw [rs, sub_add_cancel, vk]
    conv_lhs => rw [this]
    rw [dotProduct_add, dotProduct_sum, Finset.sum_eq_zero fun i hi => by rw [dotProduct_smul, o1 i (Finset.mem_filter.1 hi).2, smul_zero], add_zero]
  refine ⟨fun i j hi hj => ?_, fun i j hi ji => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases ik : i = k
    · by_cases jk : j = k
      · rw [ik, jk, vs, uv_unit ne, ite_eq_left rfl]
      · rw [ik, vs, vn j jk, uv, smul_dotProduct, o1 j (lt hj jk), smul_zero, ite_eq_right fun h => jk h.symm]
    · by_cases jk : j = k
      · rw [jk, vs, vn i ik, uv, dotProduct_smul, dotProduct_comm, o1 i (lt hi ik), smul_zero, ite_eq_right ik]
      · rw [vn i ik, vn j jk]; exact I.on i j (lt hi ik) (lt hj jk)
  · by_cases ik : i = k
    · rw [ik, vs, uv, smul_dotProduct, o2 j (ik ▸ ji), smul_zero]
    · rw [vn i ik]; exact I.lo i j (lt hi ik) ji
  · by_cases ik : i = k
    · rw [ik, vs, uv, smul_dotProduct, o3, smul_eq_mul]; exact mul_pos c0 (dd_pos ne)
    · rw [vn i ik]; exact I.dg i (lt hi ik)
  · by_cases ik : i = k
    · rw [ik, vs, uv, rs, vk]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨k, by simp, rfl⟩) (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_))
      have jk := (Finset.mem_filter.1 hj).2
      exact Submodule.span_mono (Set.image_mono fun a ha => le_trans ha jk.le) (I.sm j jk)
    · rw [vn i ik]; exact I.sm i (lt hi ik)
  · by_cases ik : i = k
    · have : w k = nn (rs k v) • stp k v k + ∑ i ∈ Finset.univ.filter (· < k), (v k ⬝ᵥ v i) • v i := by
        rw [vs, uv, smul_smul, mul_inv_cancel₀ (nn_pos ne).ne', one_smul, rs, sub_add_cancel, vk]
      rw [ik, this]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by simp, rfl⟩)) (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
      have jk := (Finset.mem_filter.1 hj).2
      exact Submodule.subset_span ⟨j, jk.le, vn j jk.ne⟩
    · have : stp k v '' {j | j ≤ i} = v '' {j | j ≤ i} := Set.image_congr fun j hj => vn j (lt_of_le_of_lt hj (lt hi ik)).ne
      rw [this]; exact I.wp i (lt hi ik)
  · rw [vn i fun h => by rw [h] at hi; omega]; exact I.re i (by omega)

theorem gsn_inv {w : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) : ∀ m : ℕ, m ≤ 4 → Inv w (gsn w m) m
  | 0, _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | m + 1, h => by
    have h' : m < 4 := h
    have := inv_step li ⟨m, h'⟩ (gsn_inv li m h'.le)
    simpa only [gsn, h', dite_true] using this

theorem gs_inv {w : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) : Inv w (gs w) 4 := gsn_inv li 4 le_rfl

/-- the first vector of Gram-Schmidt -/
theorem gs_zero {w : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) : gs w 0 = (nn (w 0))⁻¹ • w 0 := by
  have I := gs_inv li
  have m := I.sm 0 (by decide)
  have e : {j : Fin 4 | j ≤ 0} = {0} := by ext j; simp
  rw [e, Set.image_singleton, Submodule.mem_span_singleton] at m
  obtain ⟨c, hc⟩ := m
  have d := I.dg 0 (by decide)
  have o := I.on 0 0 (by decide) (by decide)
  rw [ite_eq_left rfl, ← hc, smul_dotProduct, dotProduct_smul, ← nn_sq, smul_eq_mul, smul_eq_mul] at o
  rw [← hc, smul_dotProduct, ← nn_sq, smul_eq_mul] at d
  have p := nn_pos (li.ne_zero 0)
  have c0 : 0 < c := by by_contra q; push Not at q; nlinarith [mul_pos p p]
  have : c * nn (w 0) = 1 := by
    have h1 : (c * nn (w 0) - 1) * (c * nn (w 0) + 1) = 0 := by linear_combination o
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · have := mul_pos c0 p; linarith
  rw [← hc, eq_inv_of_mul_eq_one_left this]

/-- the segment from w to its Gram-Schmidt basis consists of bases -/
theorem gs_det {w : Fin 4 → (Fin 4 → ℝ)} (li : LinearIndependent ℝ w) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : (of fun i j => ((1 - q) • w i + q • gs w i) j : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0 := fun h => by
  have I := gs_inv li
  let E : Matrix (Fin 4) (Fin 4) ℝ := of fun i j => gs w i j
  have t : ((of fun i j => ((1 - q) • w i + q • gs w i) j : Matrix (Fin 4) (Fin 4) ℝ) * Eᵀ).BlockTriangular OrderDual.toDual := fun i j ij => by
    have ij' : i < j := ij
    show ((1 - q) • w i + q • gs w i) ⬝ᵥ gs w j = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (w i), I.lo j i j.2 ij', I.on i j i.2 j.2, ite_eq_right ij'.ne, smul_zero, smul_zero, add_zero]
  have d := det_of_isLowerTriangular _ t
  rw [det_mul, h, zero_mul] at d
  refine (Finset.prod_pos fun i _ => ?_).ne d
  show 0 < ((1 - q) • w i + q • gs w i) ⬝ᵥ gs w i
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (w i), I.on i i i.2 i.2, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one]
  have g := I.dg i i.2
  rcases eq_or_lt_of_le q0 with r | r
  · rw [← r]; simpa using g
  · have := mul_nonneg (sub_nonneg.2 q1) g.le; linarith

end PT4.JrT
