/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Contraction
public import Library.FacetsJointCompact.Circle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used here.

Two tests for bounded families.
S1 has the contraction (t x, sqrt(1 - t^2 x^2)). A realized family over S2 has a null-homotopic frame map (`onlyIfM`); restrict it to the sphere x4 = 0; this is false by `not_null`.

Notes on the statements. No hypothesis in `bad_no`; ExtC in `arc_real`. No cited theorem.

=== STATEMENTS
* arc_real, K3_c, K3_s, cyl_no : The proposition IfBad (every regular bounded family of 3-polytopes over a non-empty basic set is realized, with no condition on frames) is FALSE; the theorem bad_no is its negation.
* bnd3 : a family g3 (u y), u explicit, is bounded
* null_back : The continuous condition goes back along a continuous map
-/

/-! # Facets joint bounded: examples

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.Js PT4.JqE unitInterval

abbrev L3 : Fin 3 → Set (Set (Fin 4)) := fun _ => Set.univ

theorem sp_co : IsCompact {u : Fin 3 → ℝ | u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1} := by
  have c : ∀ i : Fin 3, Continuous fun u : Fin 3 → ℝ => u i * u i := fun i => (continuous_apply i).mul (continuous_apply i)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (((c 0).add (c 1)).add (c 2)) continuous_const) ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun u hu => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := hu
  have h0 := mul_self_nonneg (u 0); have h1 := mul_self_nonneg (u 1); have h2 := mul_self_nonneg (u 2)
  refine abs_le_of_sq_le_sq (by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith) zero_le_one

/-- the compact set of the systems g3 u -/
noncomputable def K3 : Set ((∀ _ : Fin 3, Fin 4 → EV 5) × (Fin 3 → EV 5)) := (fun u => (g3 u, l3 u)) '' {u : Fin 3 → ℝ | u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1}

theorem K3_c : IsCompact K3 := by
  refine sp_co.image (Continuous.prodMk ?_ ?_)
  · have c : ∀ i : Fin 3, Continuous fun u : Fin 3 → ℝ => u i := fun i => continuous_apply i
    refine continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => ?_
    have e : ∀ i r, Continuous fun u : Fin 3 → ℝ => u i + r := fun i r => (c i).add continuous_const
    have q : Continuous fun u : Fin 3 → ℝ => 1 + uq u v / 5 := continuous_const.add ((((c 0).mul continuous_const).add ((c 1).mul continuous_const) |>.add ((c 2).mul continuous_const)).div_const _)
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · fin_cases a
      exacts [continuous_const, e 0 _, e 1 _, e 2 _, q]
  · refine continuous_pi fun j => continuous_pi fun i => ?_
    have c' : ∀ i, Continuous fun u : Fin 3 → ℝ => -2 * u i := fun i => continuous_const.mul (continuous_apply i)
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · fin_cases i
      exacts [continuous_const, c' 0, c' 1, c' 2, continuous_const]

theorem K3_s : ∀ x ∈ K3, PosM x.1 x.2 ∧ ∀ j, Fac3 (L3 j) (x.1 j) := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨l3_pos hu, g3_fac u⟩

/-- a family g3 (u y), u explicit, is bounded -/
theorem bnd3 {s : Type} {E H : Finset (MvPolynomial s ℚ)} {u : Basic E H → Fin 3 → ℝ} (ur : ∀ i, Expl E H fun y => u y i) (u1 : ∀ y, u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2 = 1) : BndK L3 fun y => g3 (u y) := by
  have hF := PT4.Jl.expl_cls E H
  have o : ∀ i n, Expl E H fun _ => (1 : Matrix (Fin 5) (Fin 5) ℝ) i n := fun i n => .con (by rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  have q : ∀ r : ℚ, Expl E H fun _ => (r : ℝ) := fun r => .con (isAlgebraic_algebraMap (A := ℝ) r)
  refine ⟨fun j y => l3 (u y) j, fun _ => 1, fun _ => 1, fun _ _ _ => 1, K3, fun j i => ?_, fun y => l3_pos (u1 y), o, o, fun _ => one_mul _, fun _ _ => .con isAlgebraic_one, fun _ _ _ => one_pos, K3_c, K3_s, fun y => ⟨u y, u1 y, ?_⟩⟩
  · have m : ∀ i, Expl E H fun y => -2 * u y i := fun i => by have := Expl.mul (q (-2)) (ur i); simpa using this
    fin_cases j <;> fin_cases i <;> first | exact m _ | (simp only [l3]; first | simpa using q 0 | simpa using q 1 | simpa using q 4 | simpa using q (-1))
  · refine Prod.ext ?_ ?_
    · funext j v; show _ = (1 : ℝ) • ((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ _); rw [one_mulVec, one_smul]
    · funext j; show _ = _ ᵥ* (1 : Matrix (Fin 5) (Fin 5) ℝ); rw [vecMul_one]

/-! ## Test 1: the open half circle -/
noncomputable abbrev Ha : Finset (MvPolynomial (Fin 2) ℚ) := {X 1}

theorem mem_arc {y : Fin 2 → ℝ} : y ∈ Basic Eci Ha ↔ y 0 * y 0 + y 1 * y 1 = 1 ∧ 0 < y 1 := by
  constructor
  · intro h
    have h2 := h.2 (X 1) (Finset.mem_singleton_self _)
    exact ⟨mem_ci ⟨h.1, fun f hf => absurd hf (Finset.notMem_empty f)⟩, by simpa [ev] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(ci_mem h1).1, fun f hf => by rw [Finset.mem_singleton.1 hf]; simpa [ev] using h2⟩

theorem arc_ne : (Basic Eci Ha).Nonempty := ⟨![0, 1], mem_arc.2 (by simp)⟩

/-- S1 is not compact -/
theorem arc_nc : ¬ IsCompact (Basic Eci Ha) := fun h => by
  obtain ⟨y, hy, m⟩ := h.exists_isMinOn arc_ne (f := fun y => y 1) (continuous_apply 1).continuousOn
  obtain ⟨h1, h2⟩ := mem_arc.1 hy
  have q : y 1 ≤ 1 := by nlinarith [mul_self_nonneg (y 0)]
  have r : (0 : ℝ) ≤ 1 - y 1 / 2 * (y 1 / 2) := by nlinarith
  have z : (![Real.sqrt (1 - y 1 / 2 * (y 1 / 2)), y 1 / 2] : Fin 2 → ℝ) ∈ Basic Eci Ha := mem_arc.2 ⟨by
    show Real.sqrt (1 - y 1 / 2 * (y 1 / 2)) * Real.sqrt (1 - y 1 / 2 * (y 1 / 2)) + y 1 / 2 * (y 1 / 2) = 1
    rw [Real.mul_self_sqrt r]; ring, half_pos h2⟩
  have t : y 1 ≤ y 1 / 2 := m z
  linarith

theorem arc_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : Reg Eci Ha fun y => g3 (eqt y.1) j v a := by
  have l : ∀ (p q r : ℚ) {f : Basic Eci Ha → ℝ}, (∀ y, f y = p + q * y.1 0 + r * y.1 1) → Reg Eci Ha f := fun p q r f h => ⟨C p + C q * X 0 + C r * X 1, 1, fun y => ⟨by simp [PT4.Ari.ev], by simp [PT4.Ari.ev, h]⟩⟩
  fin_cases j
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l 4 0 0 fun y => by simp [g3]
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l 0 0 0 fun y => by simp [g3]
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 1 0 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 1 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l 1 (q4q v 0 / 5) (q4q v 1 / 5) fun y => by simp [g3, eqt, q4q_c, uq]; try ring

theorem arc_bnd : BndK L3 fun y : Basic Eci Ha => g3 (eqt y.1) := by
  have x : ∀ i, Expl Eci Ha fun y => y.1 i := fun i => .reg ⟨X i, 1, fun y => ⟨by simp [ev], by simp [ev]⟩⟩
  refine bnd3 (fun i => ?_) fun y => eqt_1 (mem_arc.1 y.2).1
  fin_cases i
  exacts [x 0, x 1, .con isAlgebraic_zero]

/-- the contraction to (0, 1) -/
noncomputable def ac (x : I × Basic Eci Ha) : Basic Eci Ha := ⟨![x.1.1 * x.2.1 0, Real.sqrt (1 - x.1.1 * x.2.1 0 * (x.1.1 * x.2.1 0))], by
  obtain ⟨h1, h2⟩ := mem_arc.1 x.2.2
  have h3 : x.2.1 0 * x.2.1 0 < 1 := by nlinarith
  have h4 : x.1.1 * x.1.1 ≤ 1 := by nlinarith [x.1.2.1, x.1.2.2]
  have h5 : x.1.1 * x.2.1 0 * (x.1.1 * x.2.1 0) < 1 := by nlinarith [mul_self_nonneg (x.2.1 0), mul_self_nonneg x.1.1, mul_le_mul_of_nonneg_right h4 (mul_self_nonneg (x.2.1 0))]
  exact mem_arc.2 ⟨by simp [Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - x.1.1 * x.2.1 0 * (x.1.1 * x.2.1 0) by linarith)], by simpa using h5⟩⟩

theorem arc_real (hE : ExtC) : RealizedM Eci Ha L3 fun y : Basic Eci Ha => g3 (eqt y.1) := by
  have t : (fun x : I × Basic Eci Ha => (x.1 : ℝ)) ∈ CDT (Basic Eci Ha) := ⟨continuous_subtype_val.comp continuous_fst, _, DF.crd (.inr ()), fun _ => rfl⟩
  have x : (fun x : I × Basic Eci Ha => x.2.1 0) ∈ CDT (Basic Eci Ha) := ⟨(continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd), _, DF.crd (.inl 0), fun _ => rfl⟩
  have hG := cdt_cls (Basic Eci Ha)
  have tx := hG.mul _ t _ x
  refine contr_real hE (by simp) arc_reg (fun y j => g3_fac _ j) arc_bnd (c0 := ac) (fun i => ?_) (y0 := ⟨![0, 1], mem_arc.2 (by simp)⟩) (fun y => Subtype.ext (by simp [ac])) fun y => Subtype.ext ?_
  · fin_cases i
    · exact tx
    · refine hG.sqrt _ (cls_sub hG (hG.con 1 isAlgebraic_one) (hG.mul _ tx _ tx)) fun z => ?_
      have := (mem_arc.1 (ac z).2).2
      exact Real.sqrt_pos.1 (by simpa [ac] using this)
  · obtain ⟨h1, h2⟩ := mem_arc.1 y.2
    have : 1 - y.1 0 * y.1 0 = y.1 1 * y.1 1 := by linarith
    funext i; fin_cases i
    · simp [ac]
    · simp [ac, this, Real.sqrt_mul_self h2.le]

/-! ## Test 2: a sphere times a line -/
noncomputable abbrev Ecy : Finset (MvPolynomial (Fin 4) ℚ) := {X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1}

theorem mem_cy {y : Fin 4 → ℝ} : y ∈ Basic Ecy ∅ ↔ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
  constructor
  · intro h
    have := h.1 _ (Finset.mem_singleton_self _)
    simp [ev] at this; linarith
  · intro h
    refine ⟨fun f hf => ?_, fun f hf => absurd hf (Finset.notMem_empty f)⟩
    rw [Finset.mem_singleton.1 hf]; simp [ev]; linarith

def u4 (y : Fin 4 → ℝ) : Fin 3 → ℝ := ![y 0, y 1, y 2]

theorem cy_nc : ¬ IsCompact (Basic Ecy ∅) := fun h => by
  obtain ⟨C, hC⟩ := h.isBounded.exists_norm_le
  have := hC ![1, 0, 0, C + 1] (mem_cy.2 (by simp))
  have h2 := (norm_le_pi_norm (![1, 0, 0, C + 1] : Fin 4 → ℝ) 3).trans this
  have h3 : ‖(![1, 0, 0, C + 1] : Fin 4 → ℝ) 3‖ = |C + 1| := rfl
  rw [h3] at h2
  have := le_abs_self (C + 1); linarith

theorem cy_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : Reg Ecy ∅ fun y => g3 (u4 y.1) j v a := by
  let p : MvPolynomial (Fin 4) ℚ := (![fun v => ![1, .C (q4q v 0 / 10), .C (q4q v 1 / 10), .C (q4q v 2 / 10), .C 4], fun v => ![1, .C (q4q v 0 / 10), .C (q4q v 1 / 10), .C (q4q v 2 / 10), 0],
    fun v => ![1, .X 0 + .C (q4q v 0 / 10), .X 1 + .C (q4q v 1 / 10), .X 2 + .C (q4q v 2 / 10), 1 + (.X 0 * .C (q4q v 0) + .X 1 * .C (q4q v 1) + .X 2 * .C (q4q v 2)) * .C (1 / 5)]] : Fin 3 → Fin 4 → Fin 5 → MvPolynomial (Fin 4) ℚ) j v a
  refine ⟨p, 1, fun y => ⟨by simp [ev], ?_⟩⟩
  fin_cases j <;> fin_cases a <;> simp [p, g3, u4, ev, uq, MvPolynomial.aeval_C, q4q_c] <;> ring

theorem cy_bnd : BndK L3 fun y : Basic Ecy ∅ => g3 (u4 y.1) := by
  have x : ∀ i, Expl Ecy ∅ fun y => y.1 i := fun i => .reg ⟨X i, 1, fun y => ⟨by simp [ev], by simp [ev]⟩⟩
  refine bnd3 (fun i => ?_) fun y => mem_cy.1 y.2
  fin_cases i
  exacts [x 0, x 1, x 2]

/-- the continuous condition goes back along a continuous map -/
theorem null_back {S S' J : Type} [TopologicalSpace S] [TopologicalSpace S'] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {j0 : J} {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} {φ : S' → S} (hφ : Continuous φ) (h : NullFrMN j0 L g) : NullFrMN j0 L fun y => g (φ y) := by
  obtain ⟨l, a, b, c, d, B, B', A, h1, h2, h3, h4, K, Ho, k1, k2, k3, k4, k5, k6⟩ := h
  exact ⟨fun j y => l j (φ y), a, b, c, d, B, B', fun j y => A j (φ y), fun j i => Continuous.comp (h1 j i) hφ, fun y => h2 _, h3, fun y => h4 _, K, fun j x => Ho j (x.1, φ x.2), fun j a b => Continuous.comp (k1 j a b) (continuous_fst.prodMk (hφ.comp continuous_snd)), fun j x => k2 _ _, fun x => k3 _,
    fun x => k4 _, fun j y => k5 _ _, fun j y => k6 _ _⟩

theorem cyl_no : ¬ RealizedM Ecy ∅ L3 fun y : Basic Ecy ∅ => g3 (u4 y.1) := fun R => by
  have sy : ∀ y : Basic Ecy ∅, IsSysM (g3 (u4 y.1)) := fun y => sysM_of (g3_fac _) (l3_pos (mem_cy.1 y.2)) (i0 := 0) (i1 := 1) (by decide)
  have N := nullFrMG_N (PT4.Jk.onlyIfM (Fin 4) Ecy ∅ ⟨![1, 0, 0, 0], mem_cy.2 (by simp)⟩ (Fin 3) 0 (fun _ => Fin 4) L3 (fun y => g3 (u4 y.1)) (by simp) cy_reg (fun y j => g3_fac _ j) sy R)
  let φ : Basic Esp ∅ → Basic Ecy ∅ := fun u => ⟨![u.1 0, u.1 1, u.1 2, 0], mem_cy.2 (by simpa using mem_sp.1 u.2)⟩
  have hφ : Continuous φ := Continuous.subtype_mk (continuous_pi fun i => by
    have c : ∀ i, Continuous fun x : Basic Esp ∅ => x.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    fin_cases i
    exacts [c 0, c 1, c 2, continuous_const]) _
  have := null_back hφ N
  have e : (fun u : Basic Esp ∅ => g3 (u4 (φ u).1)) = fun u : Basic Esp ∅ => g3 u.1 := funext fun u => congrArg g3 (by funext i; fin_cases i <;> rfl)
  exact not_null (e ▸ this)

end PT4.JqBd
