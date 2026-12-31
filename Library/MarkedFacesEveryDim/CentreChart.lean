/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The chart of R^(d+2) by the centre p and the frame of the marked facet j0, every D.
at one point. s = sum of the forms l_j; N_j(u) = g_j(u) / s(g_j(u)); p = `pD`, the mean of the means; r_0, .., r_D = `mXD` for the facet j0; B = the matrix with the rows p, r_0, .., r_D. `dq` j u = the last D + 1 coordinates of N_j(u) in the rows of B; `fq` j = -(l_j(p))^(-1) (l_j(r_i))_i.
(1) s(g_j(u)) > 0 because m >= 2; s(N) = 1, s(p) = 1, s(r_i) = 0; l_j(p) > 0.
(2) The vectors of a vertex flag v_0, .., v_D are independent: the faces phi_i of the corner have forms q_i >= 0 with q_i(v_i) > 0 and q_i(v_k) = 0 for k < i; in a relation take the largest index with a coefficient not 0.
(3) det B is not 0: in c_0 p + sum c_(i+1) r_i = 0 apply s: c_0 = 0; apply l_j0, which is 0 on N_j0 and < 0 on r_0: c_1 = 0; the rest is a relation of the N_j0(v_k), so 0 by (2).
(4) The first coordinate of z is s(z). So N_j(u) = (1, dq j u) B, and q(N_j(u)) = (Bq)_0 + tail(Bq) . dq j u for each form q. For q = l_i: l_i(N_j(u)) = l_i(p) (1 - fq_i . dq j u): so fq_j . dq j u = 1 and fq_i . dq j u < 1 for i not j.
(5) The faces of the points dq j are those of g_j: a form of R^(D+1) gives one of R^(D+2) by B^(-1) (0, z), and a form q gives (Bq)_0 fq_j + tail(Bq).
(6) The dq j u span R^(D+1): if z is 0 on them, q = B^(-1) (0, z) is 0 on p and on N_j(v_k); these D + 2 vectors are independent by (2) and l_j(p) > 0; so q = 0 and z = 0.

Notes on the statements. The hypotheses are `PosMD`, m >= 2, the face lists and one vertex flag for each marked facet.

=== STATEMENTS
* `sq_ker`: independent rows of a square matrix: only 0 is orthogonal to all of them
* `flag_li`: (2) the vectors of a vertex flag are independent
* `nn`: N_j(u)
* `bb`: the matrix B
* `bb_det`: (3)
* `co0`: the coordinates of z
* `nn_up`: (4)
* `frm_up`: a form z of R^(D+1) as a form of R^(D+2) that is 0 at p
* `dq_fc`: (5)
* `dq_sp`: (6)
* `col_dq`: the columns of the frame matrix A_j in the chart
* `lf_bb`: the form of the facet j in the chart
-/

/-! # Marked faces every dim: centre chart

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Mx (CrnX)

open PT4.Dw (sgD ctD pD mXD PosMD)

/-! ## Linear algebra -/
theorem vm_sum {n : ℕ} {ι : Type} [Fintype ι] (c : ι → ℝ) (M : Matrix ι (Fin n) ℝ) : c ᵥ* M = ∑ i, c i • M i := by
  funext a; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- independent rows of a square matrix: only 0 is orthogonal to all of them -/
theorem sq_ker {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : ∀ c : Fin n → ℝ, ∑ i, c i • M i = 0 → c = 0) : M.det ≠ 0 := fun d => by
  obtain ⟨c, c0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  exact c0 (h c (by rw [← vm_sum]; exact hc))

theorem ker_z {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (d : M.det ≠ 0) {w : EV n} (h : ∀ i, w ⬝ᵥ M i = 0) : w = 0 := by
  by_contra w0
  exact d (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, w0, funext fun i => (dotProduct_comm _ _).trans (h i)⟩)

/-- (2) the vectors of a vertex flag are independent -/
theorem flag_li {m : ℕ} {V : Type} {L : Set (Set V)} {x : V → EV m} (hL : ∀ Z ∈ L, PT4.Dma.C1.Fc x Z) {d : ℕ} {v : Fin (d + 1) → V} (C : CrnX L v) {c : Fin (d + 1) → ℝ} (h : ∑ i, c i • x (v i) = 0) : c = 0 := by
  classical
  obtain ⟨φ, h1, h2, h3⟩ := C
  by_contra q
  have ne : (univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra e; rw [Finset.not_nonempty_iff_eq_empty] at e
    refine q (funext fun i => ?_)
    by_contra r; exact Finset.notMem_empty i (e ▸ Finset.mem_filter.2 ⟨mem_univ i, r⟩)
  obtain ⟨i, hi, mx⟩ := Finset.exists_max_image _ id ne
  have ci := (Finset.mem_filter.1 hi).2
  obtain ⟨f, f1, f2⟩ := hL _ (h1 i)
  have e := congrArg (fun z => f ⬝ᵥ z) h
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at e
  rw [Finset.sum_eq_single i (fun k _ hk => ?_) fun k => absurd (mem_univ i) k] at e
  · exact ci ((mul_eq_zero.1 e).resolve_right (f2 _ (h2 i)).ne')
  · rcases lt_or_gt_of_ne hk with r | r
    · rw [f1 _ (h3 k i r).2, mul_zero]
    · have : c k = 0 := by
        by_contra ck; exact absurd (mx k (Finset.mem_filter.2 ⟨mem_univ k, ck⟩)) (not_le.2 r)
      rw [this, zero_mul]

section pt

variable {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {l : J → EV (D + 2)} {g : ∀ j, V j → EV (D + 2)}

/-- N_j(u) -/
noncomputable def nn (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (j : J) (u : V j) : EV (D + 2) := PT4.Dma.C1.nr (sgD l) (g j) u

/-- the matrix B -/
noncomputable def bb (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j) (j0 : J) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  Matrix.of (Fin.cons (pD l g) (mXD (dm := fun _ => D) l g v j0) : Fin (D + 1 + 1) → EV (D + 2))

noncomputable def dq (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j) (j0 j : J) (u : V j) : EV (D + 1) := Fin.tail (nn l g j u ᵥ* (bb l g v j0)⁻¹ : Fin (D + 1 + 1) → ℝ)

noncomputable def fq (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (v : ∀ j, Fin (D + 1) → V j) (j0 j : J) : EV (D + 1) := -(l j ⬝ᵥ pD l g)⁻¹ • fun i => l j ⬝ᵥ mXD (dm := fun _ => D) l g v j0 i

variable (P : PosMD g l) (J2 : 2 ≤ Fintype.card J)

include P J2

theorem sg_pos (j : J) (u : V j) : 0 < sgD l ⬝ᵥ g j u := by
  obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le one_lt_two J2) j
  unfold sgD; rw [sum_dotProduct]
  refine Finset.sum_pos' (fun k _ => ?_) ⟨i, mem_univ i, P.p i j hi u⟩
  by_cases r : k = j
  · subst r; rw [P.z]
  · exact (P.p k j r u).le

theorem dot_nn (q : EV (D + 2)) (j : J) (u : V j) : q ⬝ᵥ nn l g j u = (sgD l ⬝ᵥ g j u)⁻¹ * (q ⬝ᵥ g j u) := by
  show q ⬝ᵥ ((sgD l ⬝ᵥ g j u)⁻¹ • g j u) = _; rw [dotProduct_smul, smul_eq_mul]

theorem sg_nn (j : J) (u : V j) : sgD l ⬝ᵥ nn l g j u = 1 := by rw [dot_nn P J2]; exact inv_mul_cancel₀ (sg_pos P J2 j u).ne'

theorem l_nn_z (j : J) (u : V j) : l j ⬝ᵥ nn l g j u = 0 := by rw [dot_nn P J2, P.z, mul_zero]

theorem l_nn_p {i j : J} (h : i ≠ j) (u : V j) : 0 < l i ⬝ᵥ nn l g j u := by rw [dot_nn P J2]; exact mul_pos (inv_pos.2 (sg_pos P J2 j u)) (P.p i j h u)

variable [nV : ∀ j, Nonempty (V j)]

include nV

omit P J2 in
theorem dot_ct (q : EV (D + 2)) (j : J) : q ⬝ᵥ ctD l g j = (Fintype.card (V j) : ℝ)⁻¹ * ∑ u, q ⬝ᵥ nn l g j u := by
  unfold ctD; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]; rfl

omit P J2 in
theorem cV (j : J) : (0 : ℝ) < Fintype.card (V j) := Nat.cast_pos.2 Fintype.card_pos

theorem sg_ct (j : J) : sgD l ⬝ᵥ ctD l g j = 1 := by
  rw [dot_ct, Finset.sum_congr rfl fun u _ => sg_nn P J2 j u, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (cV j).ne'

theorem l_ct_z (j : J) : l j ⬝ᵥ ctD l g j = 0 := by rw [dot_ct, Finset.sum_eq_zero fun u _ => l_nn_z P J2 j u, mul_zero]

theorem l_ct_p {i j : J} (h : i ≠ j) : 0 < l i ⬝ᵥ ctD l g j := by
  rw [dot_ct]; exact mul_pos (inv_pos.2 (cV j)) (Finset.sum_pos (fun u _ => l_nn_p P J2 h u) univ_nonempty)

omit nV in
theorem cJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 (by omega)

theorem sg_p : sgD l ⬝ᵥ pD l g = 1 := by
  unfold pD; rw [dotProduct_smul, dotProduct_sum, Finset.sum_congr rfl fun j _ => sg_ct P J2 j, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (cJ P J2).ne'

theorem a_pos (j : J) : 0 < l j ⬝ᵥ pD l g := by
  obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le one_lt_two J2) j
  unfold pD; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 (cJ P J2)) (Finset.sum_pos' (fun k _ => ?_) ⟨i, mem_univ i, l_ct_p P J2 hi.symm⟩)
  by_cases r : j = k
  · subst r; rw [l_ct_z P J2]
  · exact (l_ct_p P J2 r).le

omit P J2 nV in
theorem m0 (v : ∀ j, Fin (D + 1) → V j) (j : J) : mXD (dm := fun _ => D) l g v j 0 = ctD l g j - pD l g := rfl

omit P J2 nV in
theorem ms (v : ∀ j, Fin (D + 1) → V j) (j : J) (k : Fin D) : mXD (dm := fun _ => D) l g v j k.succ = nn l g j (v j k.succ) - nn l g j (v j 0) := rfl

theorem sg_m (v : ∀ j, Fin (D + 1) → V j) (j : J) (n : Fin (D + 1)) : sgD l ⬝ᵥ mXD (dm := fun _ => D) l g v j n = 0 := by
  rcases Fin.eq_zero_or_eq_succ n with r | ⟨k, r⟩
  · rw [r, m0, dotProduct_sub, sg_ct P J2, sg_p P J2, sub_self]
  · rw [r, ms, dotProduct_sub, sg_nn P J2, sg_nn P J2, sub_self]

variable {L : ∀ j, Set (Set (V j))} (hL : ∀ j, ∀ Z ∈ L j, PT4.Dma.C1.Fc (g j) Z) {v : ∀ j, Fin (D + 1) → V j} (C : ∀ j, CrnX (L j) (v j)) (j0 : J)

include hL C

/-- (3) -/
theorem bb_det : (bb l g v j0).det ≠ 0 := by
  refine sq_ker fun c hc => ?_
  rw [Fin.sum_univ_succ] at hc
  have hc : c 0 • pD l g + ∑ i : Fin (D + 1), c i.succ • mXD (dm := fun _ => D) l g v j0 i = 0 := hc
  have c0 : c 0 = 0 := by
    have := congrArg (fun z => sgD l ⬝ᵥ z) hc
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, sg_p P J2, sg_m P J2, mul_zero, Finset.sum_const_zero, add_zero, dotProduct_zero, smul_eq_mul, mul_one] at this
    exact this
  rw [c0, zero_smul, zero_add, Fin.sum_univ_succ] at hc
  have lz : ∀ k : Fin D, l j0 ⬝ᵥ mXD (dm := fun _ => D) l g v j0 k.succ = 0 := fun k => by rw [ms, dotProduct_sub, l_nn_z P J2, l_nn_z P J2, sub_self]
  have c1 : c (Fin.succ 0) = 0 := by
    have := congrArg (fun z => l j0 ⬝ᵥ z) hc
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, lz, m0, dotProduct_sub, l_ct_z P J2, zero_sub, mul_zero, Finset.sum_const_zero, add_zero, dotProduct_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (neg_ne_zero.2 (a_pos P J2 j0).ne')
  rw [c1, zero_smul, zero_add] at hc
  let e : Fin (D + 1) → ℝ := Fin.cons (-∑ k : Fin D, c k.succ.succ) fun k => c k.succ.succ
  have h2 : ∑ i, (e i * (sgD l ⬝ᵥ g j0 (v j0 i))⁻¹) • g j0 (v j0 i) = 0 := by
    have : ∑ i, e i • nn l g j0 (v j0 i) = 0 := by
      rw [Fin.sum_univ_succ, ← hc]
      show (-∑ k : Fin D, c k.succ.succ) • nn l g j0 (v j0 0) + ∑ k : Fin D, c k.succ.succ • nn l g j0 (v j0 k.succ) = _
      simp only [ms, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, neg_smul]; abel
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
  have h3 := flag_li (hL j0) (C j0) h2
  funext i
  rcases Fin.eq_zero_or_eq_succ i with r | ⟨k, r⟩
  · rw [r]; exact c0
  · rcases Fin.eq_zero_or_eq_succ k with r' | ⟨k', r'⟩
    · rw [r, r']; exact c1
    · have := congrFun h3 k'.succ
      have : c k'.succ.succ * (sgD l ⬝ᵥ g j0 (v j0 k'.succ))⁻¹ = 0 := this
      rw [r, r']; exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (sg_pos P J2 _ _).ne')

theorem inv1 : (bb l g v j0)⁻¹ * bb l g v j0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (bb_det P J2 hL C j0))

theorem inv2 : bb l g v j0 * (bb l g v j0)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (bb_det P J2 hL C j0))

omit hL C in
theorem bb_mul (q : EV (D + 2)) : bb l g v j0 *ᵥ q = up (q ⬝ᵥ pD l g) fun i => q ⬝ᵥ mXD (dm := fun _ => D) l g v j0 i := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact dotProduct_comm _ _
  · exact dotProduct_comm _ _

/-- the coordinates of z -/
theorem co0 (z : EV (D + 2)) : (z ᵥ* (bb l g v j0)⁻¹) 0 = sgD l ⬝ᵥ z := by
  have h : z = (z ᵥ* (bb l g v j0)⁻¹) ᵥ* bb l g v j0 := by rw [Matrix.vecMul_vecMul, inv1 P J2 hL C, Matrix.vecMul_one]
  conv_rhs => rw [h]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, bb_mul P J2, sg_p P J2]
  have : (fun i => sgD l ⬝ᵥ mXD (dm := fun _ => D) l g v j0 i) = 0 := funext fun i => sg_m P J2 v j0 i
  rw [this]
  conv_rhs => rw [← Fin.cons_self_tail (z ᵥ* (bb l g v j0)⁻¹)]
  show _ = up _ _ ⬝ᵥ up _ _
  rw [up_dot, mul_one, dotProduct_zero, add_zero]

/-- (4) -/
theorem nn_up (j : J) (u : V j) : up 1 (dq l g v j0 j u) ᵥ* bb l g v j0 = nn l g j u := by
  have : up 1 (dq l g v j0 j u) = nn l g j u ᵥ* (bb l g v j0)⁻¹ := by
    rw [← sg_nn P J2 j u, ← co0 P J2 hL C j0]; exact Fin.cons_self_tail _
  rw [this, Matrix.vecMul_vecMul, inv1 P J2 hL C, Matrix.vecMul_one]

theorem pair (q : EV (D + 2)) (j : J) (u : V j) : q ⬝ᵥ nn l g j u = q ⬝ᵥ pD l g + (fun i => q ⬝ᵥ mXD (dm := fun _ => D) l g v j0 i) ⬝ᵥ dq l g v j0 j u := by
  rw [← nn_up P J2 hL C j0 j u, dotProduct_comm, ← Matrix.dotProduct_mulVec, bb_mul P J2, up_dot, one_mul]
  congr 1; exact dotProduct_comm _ _

theorem l_dq (i j : J) (u : V j) : l i ⬝ᵥ nn l g j u = l i ⬝ᵥ pD l g * (1 - fq l g v j0 i ⬝ᵥ dq l g v j0 j u) := by
  rw [pair P J2 hL C j0]; unfold fq
  rw [smul_dotProduct, smul_eq_mul]
  have := (a_pos P J2 i).ne'
  field_simp; ring

theorem fq_one (j : J) (u : V j) : fq l g v j0 j ⬝ᵥ dq l g v j0 j u = 1 := by
  have := l_dq P J2 hL C j0 j j u
  rw [l_nn_z P J2] at this
  linarith [(mul_eq_zero.1 this.symm).resolve_left (a_pos P J2 j).ne']

theorem fq_lt {i j : J} (h : i ≠ j) (u : V j) : fq l g v j0 i ⬝ᵥ dq l g v j0 j u < 1 := by
  have h1 := l_dq P J2 hL C j0 i j u
  have h2 := l_nn_p P J2 h u
  rw [h1] at h2
  linarith [(mul_pos_iff_of_pos_left (a_pos P J2 i)).1 h2]

/-- a form z of R^(D+1) as a form of R^(D+2) that is 0 at p -/
theorem frm_up (z : EV (D + 1)) : ∃ q : EV (D + 2), q ⬝ᵥ pD l g = 0 ∧ bb l g v j0 *ᵥ q = up 0 z ∧ ∀ j u, q ⬝ᵥ nn l g j u = z ⬝ᵥ dq l g v j0 j u := by
  have h : bb l g v j0 *ᵥ ((bb l g v j0)⁻¹ *ᵥ up 0 z) = up 0 z := by rw [Matrix.mulVec_mulVec, inv2 P J2 hL C, Matrix.one_mulVec]
  have h' := h
  rw [bb_mul P J2] at h'
  obtain ⟨a, b⟩ := up_inj h'
  exact ⟨_, a, h, fun j u => by rw [pair P J2 hL C j0, a, b, zero_add]⟩

/-- (5) -/
theorem dq_fc (j : J) (Z : Set (V j)) : PT4.Jl.Fc (dq l g v j0 j) Z ↔ PT4.Dma.C1.Fc (g j) Z := by
  have s := sg_pos P J2 j
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨q', -, -, e⟩ := frm_up P J2 hL C j0 q
    have e : ∀ u, q' ⬝ᵥ g j u = (sgD l ⬝ᵥ g j u) * (q ⬝ᵥ dq l g v j0 j u) := fun u => by
      rw [← e, dot_nn P J2, mul_inv_cancel_left₀ (s u).ne']
    exact ⟨q', fun u hu => by rw [e, h1 u hu, mul_zero], fun u hu => by rw [e]; exact mul_pos (s u) (h2 u hu)⟩
  · rintro ⟨q, h1, h2⟩
    have e : ∀ u, ((q ⬝ᵥ pD l g) • fq l g v j0 j + fun i => q ⬝ᵥ mXD (dm := fun _ => D) l g v j0 i) ⬝ᵥ dq l g v j0 j u = (sgD l ⬝ᵥ g j u)⁻¹ * (q ⬝ᵥ g j u) := fun u => by
      rw [add_dotProduct, smul_dotProduct, fq_one P J2 hL C, smul_eq_mul, mul_one, ← pair P J2 hL C, dot_nn P J2]
    exact ⟨_, fun u hu => by rw [e, h1 u hu, mul_zero], fun u hu => by rw [e]; exact mul_pos (inv_pos.2 (s u)) (h2 u hu)⟩

/-- (6) -/
theorem dq_sp (j : J) (z : EV (D + 1)) (h : ∀ u, z ⬝ᵥ dq l g v j0 j u = 0) : z = 0 := by
  obtain ⟨q, a, b, e⟩ := frm_up P J2 hL C j0 z
  let M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := Matrix.of (Fin.cons (pD l g) fun k => g j (v j k) : Fin (D + 1 + 1) → EV (D + 2))
  have dM : M.det ≠ 0 := sq_ker fun c hc => by
    rw [Fin.sum_univ_succ] at hc
    have hc : c 0 • pD l g + ∑ k : Fin (D + 1), c k.succ • g j (v j k) = 0 := hc
    have c0 : c 0 = 0 := by
      have := congrArg (fun z => l j ⬝ᵥ z) hc
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, P.z, mul_zero, Finset.sum_const_zero, add_zero, dotProduct_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (a_pos P J2 j).ne'
    rw [c0, zero_smul, zero_add] at hc
    have := flag_li (hL j) (C j) hc
    funext i
    rcases Fin.eq_zero_or_eq_succ i with r | ⟨k, r⟩
    · rw [r]; exact c0
    · rw [r]; exact congrFun this k
  have q0 : q = 0 := ker_z dM fun i => by
    rcases Fin.eq_zero_or_eq_succ i with r | ⟨k, r⟩
    · rw [r]; exact a
    · rw [r]; show q ⬝ᵥ g j (v j k) = 0
      have := e j (v j k)
      rw [h, dot_nn P J2] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (sg_pos P J2 _ _).ne')
  rw [q0, Matrix.mulVec_zero] at b
  funext i; exact (congrFun b i.succ).symm

theorem dq_hpoly (vt' : ∀ j (u : V j), PT4.Dma.C1.Fc (g j) {u}) (pt : ∀ j, PT4.Dma.C1.Fc (g j) ∅) (j : J) : PU6.HPoly (dq l g v j0 j) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · by_contra t
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    have z0 : dv φ = 0 := dq_sp P J2 hL C j0 j _ fun u => by rw [dv_dot]; exact hφ (Submodule.subset_span ⟨u, rfl⟩)
    refine φ0 (LinearMap.ext fun w => ?_)
    rw [← dv_dot, z0, zero_dotProduct]; rfl
  · obtain ⟨q, -, h⟩ := (dq_fc P J2 hL C j0 j ∅).2 (pt j)
    exact ⟨vd q, fun u => h u (Set.notMem_empty u)⟩
  · obtain ⟨q, h1, h2⟩ := (dq_fc P J2 hL C j0 j {i}).2 (vt' j i)
    exact ⟨vd q, h1 i rfl, fun k hk => h2 k hk⟩

/-- the columns of the frame matrix A_j in the chart -/
theorem col_dq {A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {j : J} (h : ∀ n, mXD (dm := fun _ => D) l g v j n = ∑ i, A i n • mXD (dm := fun _ => D) l g v j0 i) :
    (∀ k : Fin D, ∀ i, A i k.succ = dq l g v j0 j (v j k.succ) i - dq l g v j0 j (v j 0) i) ∧ (fun i => A i 0) = (Fintype.card (V j) : ℝ)⁻¹ • ∑ u, dq l g v j0 j u := by
  have t : ∀ n, Fin.tail (mXD (dm := fun _ => D) l g v j n ᵥ* (bb l g v j0)⁻¹ : Fin (D + 1 + 1) → ℝ) = fun i => A i n := fun n => by
    have e : mXD (dm := fun _ => D) l g v j n = up 0 (fun i => A i n) ᵥ* bb l g v j0 := by
      rw [vm_sum, h n]
      refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      show _ = (0 : ℝ) • pD l g + ∑ i, A i n • mXD (dm := fun _ => D) l g v j0 i
      rw [zero_smul, zero_add]
    rw [e, Matrix.vecMul_vecMul, inv2 P J2 hL C, Matrix.vecMul_one]; exact Fin.tail_cons _ _
  constructor
  · intro k i
    rw [← congrFun (t k.succ) i, ms, Matrix.sub_vecMul]; rfl
  · rw [← t 0, m0, Matrix.sub_vecMul]
    have p0 : ∀ i : Fin (D + 1), (pD l g ᵥ* (bb l g v j0)⁻¹) i.succ = 0 := fun i => by
      have e : pD l g = up 1 (0 : EV (D + 1)) ᵥ* bb l g v j0 := by
        rw [vm_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero]
        · exact (one_smul ℝ _).symm
        · exact zero_smul ℝ _
      conv_lhs => rw [e]
      rw [Matrix.vecMul_vecMul, inv2 P J2 hL C, Matrix.vecMul_one]; rfl
    funext i
    show (ctD l g j ᵥ* (bb l g v j0)⁻¹) i.succ - (pD l g ᵥ* (bb l g v j0)⁻¹) i.succ = _
    rw [p0, sub_zero]; unfold ctD
    rw [Matrix.smul_vecMul, Matrix.sum_vecMul]
    simp only [Pi.smul_apply, Finset.sum_apply]; rfl

/-- the form of the facet j in the chart -/
theorem lf_bb (j : J) : (bb l g v j0)⁻¹ *ᵥ ((l j ⬝ᵥ pD l g) • up 1 (-fq l g v j0 j)) = l j := by
  have : (l j ⬝ᵥ pD l g) • up 1 (-fq l g v j0 j) = bb l g v j0 *ᵥ l j := by
    rw [bb_mul P J2, up_smul, mul_one]; congr 1
    have := (a_pos P J2 j).ne'
    unfold fq; funext i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_mul, neg_neg]
    rw [mul_inv_cancel_left₀ this]
  rw [this, Matrix.mulVec_mulVec, inv1 P J2 hL C, Matrix.one_mulVec]

end pt

end PT4.Dg
