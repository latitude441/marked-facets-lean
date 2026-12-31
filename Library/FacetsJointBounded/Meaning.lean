/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
What "bounded" contains and what it does not contain.
fac_of: a linear form q on the changed vectors is the form q P on the old ones, up to positive factors; P is invertible. bnd_co: P = 1, factors 1, K = the image of S. seg_no: put a = l_2(F_1, vertex 0), b = l_2(F_1, vertex 2), c = l_0(F_1, vertex 0), d = l_0(F_1, vertex 2). The number a d/(b c) does not change with the choice of the forms, linear maps and positive factors. On a compact set of systems it is continuous and positive, so at least some e > 0. In the family it is (2 x^2 - 1 - x/5)/(2 x^2 - 1 + x/5), and this goes to 0 at the left end of the interval.

Notes on the statements. No cited theorem, no hypothesis but those of the statements.

=== STATEMENTS
* fac_of, sys_of, bnd_co, seg_no : What "bounded" contains and what it does not contain.
-/

/-! # Facets joint bounded: meaning

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.JrT

export PT4.Jl (Fc)

end PT4.JrT

open Module Matrix PT4.Ari MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JrT

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.JqBd PT4.Js PT4.JqE unitInterval

theorem fac_lin {V : Type} {L : Set (Set V)} {g : V → EV 5} {P R : Matrix (Fin 5) (Fin 5) ℝ} (rp : R * P = 1) {k : V → ℝ} (k0 : ∀ v, 0 < k v) (K : Fac3 L fun v => k v • (P *ᵥ g v)) : Fac3 L g := by
  have pr : P * R = 1 := mul_eq_one_comm.1 rp
  have e1 : ∀ (q : EV 5) v, (q ᵥ* P) ⬝ᵥ g v = (k v)⁻¹ * (q ⬝ᵥ (k v • (P *ᵥ g v))) := fun q v => by
    rw [← dotProduct_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (k0 v).ne', one_mul]
  have e2 : ∀ (q : EV 5) v, (q ᵥ* R) ⬝ᵥ (k v • (P *ᵥ g v)) = k v * (q ⬝ᵥ g v) := fun q v => by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_vecMul, rp, vecMul_one]
  have fc : ∀ Z, Fc g Z ↔ Fc (fun v => k v • (P *ᵥ g v)) Z := fun Z => by
    constructor
    · rintro ⟨q, h1, h2⟩
      exact ⟨q ᵥ* R, fun v hv => by rw [e2, h1 v hv, mul_zero], fun v hv => by rw [e2]; exact mul_pos (k0 v) (h2 v hv)⟩
    · rintro ⟨q, h1, h2⟩
      exact ⟨q ᵥ* P, fun v hv => by rw [e1, h1 v hv, mul_zero], fun v hv => by rw [e1]; exact mul_pos (inv_pos.2 (k0 v)) (h2 v hv)⟩
  refine ⟨?_, (fc _).2 K.pt, fun v => (fc _).2 (K.vt v), fun Z => (fc Z).trans (K.ls Z)⟩
  have inj : Function.Injective P.mulVecLin := fun x y h => by
    have := congrArg (R *ᵥ ·) (show P *ᵥ x = P *ᵥ y from h)
    simpa only [mulVec_mulVec, rp, one_mulVec] using this
  have s : Submodule.span ℝ (Set.range fun v => k v • (P *ᵥ g v)) = (Submodule.span ℝ (Set.range g)).map P.mulVecLin := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g v, ⟨v, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      have := Submodule.smul_mem (Submodule.span ℝ (Set.range fun v => k v • (P *ᵥ g v))) (k v)⁻¹ (Submodule.subset_span ⟨v, rfl⟩)
      simp only [smul_smul, inv_mul_cancel₀ (k0 v).ne', one_smul] at this
      exact this
  have r := K.rk
  rw [s] at r
  exact (Submodule.equivMapOfInjective _ inj _).finrank_eq.trans r

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

theorem fac_of (D : BndG L g) (y : Basic E H) (j : J) : Fac3 (L j) (g y j) := by
  obtain ⟨P, R, k, K, -, -, rp, -, k0, -, sK, mK⟩ := D
  exact fac_lin (rp y) (k0 y j) ((sK _ (mK y)).2 j)

theorem sys_of (J2 : 2 ≤ Fintype.card J) (D : BndG L g) (y : Basic E H) : IsSysM (g y) := (sysM_iff J2 (fac_of D y)).2 (sys_G J2 D y)

/-- **OVER A COMPACT S EACH FAMILY OF MEMBERS THAT OCCUR IS BOUNDED** -/
theorem bnd_co [Finite s] (co : IsCompact (Basic E H)) (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) : BndG L g := by
  have : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 co
  have c1 : ∀ i n, Expl E H fun _ => (1 : Matrix (Fin 5) (Fin 5) ℝ) i n := fun i n => .con (by rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  refine ⟨fun _ => 1, fun _ => 1, fun _ _ _ => 1, Set.range g, c1, c1, fun _ => one_mul _, fun _ _ => .con isAlgebraic_one, fun _ _ _ => one_pos, isCompact_range ?_, ?_, fun y => ⟨y, ?_⟩⟩
  · exact continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => (PT4.Jc.expl_cd (.reg (gr j v a))).1
  · rintro _ ⟨y, rfl⟩; exact ⟨sys y, fac y⟩
  · funext j v; rw [one_mulVec, one_smul]

end

/-! ## A family that is not bounded -/
/-- the interval 10 x^2 - x - 5 > 0, 0 < x < 2 -/
noncomputable abbrev Hse : Finset (MvPolynomial (Fin 1) ℚ) := {10 * X 0 ^ 2 - X 0 - 5, X 0, 2 - X 0}

def x3 (y : Fin 1 → ℝ) : Fin 3 → ℝ := ![y 0, 0, 0]

theorem mem_se {y : Fin 1 → ℝ} : y ∈ Basic ∅ Hse ↔ 0 < 10 * y 0 ^ 2 - y 0 - 5 ∧ 0 < y 0 ∧ y 0 < 2 := by
  simp [Basic, Hse, ev]

def l4 (x : ℝ) : Fin 3 → EV 5 := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![2 * x ^ 2 - 1, -2 * x, 0, 0, 1]]

theorem l4_pos {y : Fin 1 → ℝ} (h : y ∈ Basic ∅ Hse) : PosM (g3 (x3 y)) (l4 (y 0)) := by
  obtain ⟨h1, h2, h3⟩ := mem_se.1 h
  constructor
  · intro j v
    fin_cases j <;> fin_cases v <;> simp [g3, l4, x3, uq, q4, dotProduct, Fin.sum_univ_five] <;> ring
  · intro i j ij v
    fin_cases i <;> fin_cases j <;> try exact absurd rfl ij
    all_goals fin_cases v <;> simp [g3, l4, x3, uq, q4, dotProduct, Fin.sum_univ_five] <;> nlinarith

theorem se_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : Reg ∅ Hse fun y => g3 (x3 y.1) j v a := by
  let p : MvPolynomial (Fin 1) ℚ := (![fun v => ![1, .C (q4q v 0 / 10), .C (q4q v 1 / 10), .C (q4q v 2 / 10), .C 4], fun v => ![1, .C (q4q v 0 / 10), .C (q4q v 1 / 10), .C (q4q v 2 / 10), 0],
    fun v => ![1, .X 0 + .C (q4q v 0 / 10), .C (q4q v 1 / 10), .C (q4q v 2 / 10), 1 + .X 0 * .C (q4q v 0) * .C (1 / 5)]] : Fin 3 → Fin 4 → Fin 5 → MvPolynomial (Fin 1) ℚ) j v a
  refine ⟨p, 1, fun y => ⟨by simp [ev], ?_⟩⟩
  fin_cases j <;> fin_cases a <;> simp [p, g3, x3, ev, uq, q4q_c]
  all_goals ring

theorem se_sys (y : Basic ∅ Hse) : IsSysM (g3 (x3 y.1)) := sysM_of (g3_fac _) (l4_pos y.2) (i0 := 0) (i1 := 1) (by decide)

theorem se_ne : (Basic (∅ : Finset (MvPolynomial (Fin 1) ℚ)) Hse).Nonempty := ⟨![1], mem_se.2 (by norm_num)⟩

/-- **NOT BOUNDED** -/
theorem seg_no : ¬ BndG L3 fun y : Basic ∅ Hse => g3 (x3 y.1) := fun D => by
  obtain ⟨l, P, R, k, K0, -, lp, -, -, rp, -, k0, cK, sK, mK⟩ := bndK_of_G se_ne (by simp) (fun j v a => .reg (se_reg j v a)) (fun y j => g3_fac _ j) D
  let N : ((∀ _ : Fin 3, Fin 4 → EV 5) × (Fin 3 → EV 5)) → Fin 3 → Fin 4 → ℝ := fun z i v => z.2 i ⬝ᵥ z.1 1 v
  have Nc : ∀ i v, Continuous fun z => N z i v := fun i v => continuous_finsetSum _ fun a _ => by
    have c1 : Continuous fun z : (∀ _ : Fin 3, Fin 4 → EV 5) × (Fin 3 → EV 5) => z.2 i a := by fun_prop
    have c2 : Continuous fun z : (∀ _ : Fin 3, Fin 4 → EV 5) × (Fin 3 → EV 5) => z.1 1 v a := by fun_prop
    exact c1.mul c2
  have Np : ∀ z ∈ K0, ∀ v, 0 < N z 0 v ∧ 0 < N z 2 v := fun z hz v => ⟨(sK z hz).1.p 0 1 (by decide) v, (sK z hz).1.p 2 1 (by decide) v⟩
  obtain ⟨z0, hz0, m⟩ := cK.exists_isMinOn ⟨_, mK ⟨_, se_ne.some_mem⟩⟩ (f := fun z => (N z 2 0 * N z 0 2) / (N z 2 2 * N z 0 0)) (ContinuousOn.div ((Nc 2 0).mul (Nc 0 2)).continuousOn ((Nc 2 2).mul (Nc 0 0)).continuousOn fun z hz => (mul_pos (Np z hz 2).2 (Np z hz 0).1).ne')
  set ε := (N z0 2 0 * N z0 0 2) / (N z0 2 2 * N z0 0 0) with hε
  have ε0 : 0 < ε := div_pos (mul_pos (Np _ hz0 0).2 (Np _ hz0 2).1) (mul_pos (Np _ hz0 2).2 (Np _ hz0 0).1)
  -- the inequality for the family
  have key : ∀ y : Basic ∅ Hse, ε * (2 * y.1 0 ^ 2 - 1 + y.1 0 / 5) ≤ 2 * y.1 0 ^ 2 - 1 - y.1 0 / 5 := fun y => by
    have h := m (mK y)
    have hp := Np _ (mK y)
    have e : ∀ i v, N (fun j v => k y j v • (P y *ᵥ g3 (x3 y.1) j v), fun j => l j y ᵥ* R y) i v = k y 1 v * (l i y ⬝ᵥ g3 (x3 y.1) 1 v) := fun i v => by
      show (l i y ᵥ* R y) ⬝ᵥ (k y 1 v • (P y *ᵥ g3 (x3 y.1) 1 v)) = _
      rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_vecMul, rp, vecMul_one]
    have t : ∀ i, ∃ c : ℝ, 0 < c ∧ l i y = c • l4 (y.1 0) i := fun i => by
      have u := can_uniq (J := Fin 3) (V := fun _ => Fin 4) (L := L3) (by simp) (fun j => g3_fac (x3 y.1) j) (lp y) (l4_pos y.2) i
      have a1 := sv_pos (J := Fin 3) (V := fun _ => Fin 4) (L := L3) (by simp) (fun j => g3_fac (x3 y.1) j) (lp y) i
      have a2 := sv_pos (J := Fin 3) (V := fun _ => Fin 4) (L := L3) (by simp) (fun j => g3_fac (x3 y.1) j) (l4_pos y.2) i
      refine ⟨_, mul_pos a1 (inv_pos.2 a2), ?_⟩
      rw [mul_smul, ← u, smul_smul, mul_inv_cancel₀ a1.ne', one_smul]
    obtain ⟨c0, p0, q0⟩ := t 0
    obtain ⟨c2, p2, q2⟩ := t 2
    have w1 : l4 (y.1 0) 0 ⬝ᵥ g3 (x3 y.1) 1 0 = 4 := by simp [g3, l4, dotProduct, Fin.sum_univ_five]
    have w2 : l4 (y.1 0) 0 ⬝ᵥ g3 (x3 y.1) 1 2 = 4 := by simp [g3, l4, dotProduct, Fin.sum_univ_five]
    have w3 : l4 (y.1 0) 2 ⬝ᵥ g3 (x3 y.1) 1 0 = 2 * y.1 0 ^ 2 - 1 - y.1 0 / 5 := by simp [g3, l4, q4, dotProduct, Fin.sum_univ_five]; ring
    have w4 : l4 (y.1 0) 2 ⬝ᵥ g3 (x3 y.1) 1 2 = 2 * y.1 0 ^ 2 - 1 + y.1 0 / 5 := by simp [g3, l4, q4, dotProduct, Fin.sum_univ_five]; ring
    have h' : ε ≤ _ := h
    rw [le_div_iff₀ (mul_pos (hp 2).2 (hp 0).1)] at h'
    simp only [e, q0, q2, smul_dotProduct, smul_eq_mul, w1, w2, w3, w4] at h'
    have q : 0 < k y 1 0 * k y 1 2 * c0 * c2 * 4 := by have := k0 y 1 0; have := k0 y 1 2; positivity
    refine le_of_mul_le_mul_left ?_ q
    linarith
  -- the left end of the interval
  let r : ℝ := (1 + √201) / 20
  have s1 : √201 * √201 = 201 := Real.mul_self_sqrt (by norm_num)
  have s2 : 14 < √201 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s3 : √201 < 15 := by nlinarith
  have r1 : 10 * r ^ 2 - r - 5 = 0 := by show 10 * ((1 + √201) / 20) ^ 2 - (1 + √201) / 20 - 5 = 0; linear_combination s1 / 40
  have r2 : 3 / 4 ≤ r := by show 3 / 4 ≤ (1 + √201) / 20; linarith
  have r3 : r ≤ 4 / 5 := by show (1 + √201) / 20 ≤ 4 / 5; linarith
  let d : ℝ := min ε 1 / 40
  have d0 : 0 < d := div_pos (lt_min ε0 one_pos) (by norm_num)
  have d1 : 40 * d ≤ ε := by show 40 * (min ε 1 / 40) ≤ ε; linarith [min_le_left ε 1]
  have d2 : 40 * d ≤ 1 := by show 40 * (min ε 1 / 40) ≤ 1; linarith [min_le_right ε 1]
  have h := key ⟨![r + d], mem_se.2 ⟨by simp only [cons_val_zero]; nlinarith, by simp only [cons_val_zero]; linarith, by simp only [cons_val_zero]; linarith⟩⟩
  simp only [cons_val_zero] at h
  have b1 : 3 / 10 ≤ 2 * (r + d) ^ 2 - 1 + (r + d) / 5 := by nlinarith
  have b2 : 2 * (r + d) ^ 2 - 1 - (r + d) / 5 ≤ 4 * d := by nlinarith
  have b3 := mul_le_mul_of_nonneg_left b1 ε0.le
  linarith

end PT4.JrT
