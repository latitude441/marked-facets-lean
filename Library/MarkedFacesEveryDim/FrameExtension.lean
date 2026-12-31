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
The extension of a null-homotopic frame family to R^s, every size D + 1.
Extend each entry of the homotopy H from the closed set S x [0,1] to R^k x R (`Tie`): H1. Put H2(y,t) = H1(y,t) - H1(y,0) + K; it is H on S x [0,1] and K at t = 0 for all y. "Not in W_m" is given by finitely many continuous definable functions that are 0: the determinants, and for i not j the number |u|^2 |v|^2 - (uv)^2 + |uv| - uv of the first columns u, v. Let B be the set of the y with such a zero for some t in [0,1]: closed, because [0,1] is compact, and definable, and disjoint from S. Put c = d(y,B) / (d(y,B) + d(y,S)) (c = 1 if B is empty) and A(y) = H2(y, c(y)). For y in B, c = 0 and A = K; for y not in B no zero occurs. On S, c = 1 and A = H(1, y).

Notes on the statements. The hypotheses are those of `NullWD` without H_j0 = 1, for a closed definable set S that is not empty. `Tie` is the theorem `PT4.Cbs.tie`.

=== STATEMENTS
* `ext_framesD`
-/

/-! # Marked faces every dim: frame extension

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Mf unitInterval

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb

theorem ext_framesD {D : ℕ} (hT : Tie) {k : Type} [Fintype k] {S : Set (k → ℝ)} (ne : S.Nonempty) (cl : IsClosed S) (dS : Dn fun y => y ∈ S) {J : Type} [Fintype J] {K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {H : J → I × S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}
    (hH : ∀ j a b, (fun x => H j x a b) ∈ CDT S) (h1 : ∀ j x, (H j x).det ≠ 0) (h2 : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) (h0 : ∀ j y, H j (0, y) = K j) :
    ∃ A : J → Rn k → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j a b, (fun y => A j y a b) ∈ Cu k) ∧ (∀ j y, (A j y).det ≠ 0) ∧ (∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => A i y a 0) ≠ t • fun a => A j y a 0) ∧ ∀ j (y : S), A j ⟨y.1, trivial⟩ = H j (1, y) := by
  classical
  let T : Set (k ⊕ Unit → ℝ) := {z | (fun i => z (.inl i)) ∈ S ∧ z (.inr ()) ∈ Set.Icc (0 : ℝ) 1}
  have cl1 : Continuous fun z : k ⊕ Unit → ℝ => fun i => z (.inl i) := continuous_pi fun i => continuous_apply _
  have clT : IsClosed T := (cl.preimage cl1).inter (isClosed_Icc.preimage (continuous_apply _))
  have dT : Dn fun z => z ∈ T := (dS.sub Sum.inl).and (((Dn.le (DF.rat 0) (DF.crd (Sum.inr ()))).and (Dn.le (DF.crd (Sum.inr ())) (DF.rat 1))).congr fun z => by simp [Set.mem_Icc])
  let π : T → I × S := fun z => (⟨z.1 (.inr ()), z.2.2⟩, ⟨fun i => z.1 (.inl i), z.2.1⟩)
  have cπ : Continuous π := ((continuous_apply _).comp continuous_subtype_val).subtype_mk _ |>.prodMk ((cl1.comp continuous_subtype_val).subtype_mk _)
  have hf : ∀ j a b, (fun z => H j (π z) a b) ∈ CD T := fun j a b => by
    obtain ⟨c, f', d, e⟩ := hH j a b
    refine ⟨c.comp cπ, f', d, fun z => ?_⟩
    rw [← e (π z)]; congr 1; funext i; rcases i with i | ⟨⟩ <;> rfl
  choose f f1 f2 using fun j a b => hT (k ⊕ Unit) T clT dT _ (hf j a b)
  let F : J → Fin (D + 1) → Fin (D + 1) → (k ⊕ Unit → ℝ) → ℝ := fun j a b z => f j a b ⟨z, trivial⟩
  have hF : ∀ j a b, Cdf (F j a b) := fun j a b => Cdf.of (f1 j a b)
  have Fv : ∀ j (y : S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) a b, F j a b (Sum.elim y.1 fun _ => t) = H j (⟨t, ht⟩, y) a b := fun j y t ht a b => f2 j a b ⟨Sum.elim y.1 fun _ => t, y.2, ht⟩
  obtain ⟨y0, hy0⟩ := id ne
  have zI : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have oI : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hK : ∀ j a b, Cdf fun _ : k ⊕ Unit → ℝ => K j a b := fun j a b => by
    refine ⟨continuous_const, ?_⟩
    have p1 : Dn fun z : (((k ⊕ Unit) ⊕ Unit) ⊕ k) → ℝ => (fun i => z (.inr i)) ∈ S := dS.sub Sum.inr
    have p2 : DF fun z : (((k ⊕ Unit) ⊕ Unit) ⊕ k) → ℝ => F j a b fun i => (Sum.elim (fun i z => z (.inr i)) fun _ _ => 0 : k ⊕ Unit → ((((k ⊕ Unit) ⊕ Unit) ⊕ k) → ℝ) → ℝ) i z :=
      (hF j a b).2.comp fun i => by rcases i with i | i; exacts [DF.crd _, by simpa using DF.rat 0]
    refine ((p1.and (Dn.eq (DF.crd (Sum.inl (Sum.inr ()))) p2)).ex).congr fun z => ?_
    have v : ∀ y : S, (F j a b fun i => (Sum.elim (fun i z => z (.inr i)) fun _ _ => 0 : k ⊕ Unit → ((((k ⊕ Unit) ⊕ Unit) ⊕ k) → ℝ) → ℝ) i (Sum.elim z y.1)) = K j a b := fun y => by
      rw [← h0 j y]; refine Eq.trans (congrArg (F j a b) (funext fun i => ?_)) (Fv j y 0 zI a b)
      rcases i with i | i <;> rfl
    exact ⟨fun h => ⟨y0, hy0, h.trans (v ⟨y0, hy0⟩).symm⟩, fun ⟨y, hy, h⟩ => h.trans (v ⟨y, hy⟩)⟩
  let M : J → (k ⊕ Unit → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun j z => Matrix.of fun a b => F j a b z - F j a b (Sum.elim (fun i => z (.inl i)) fun _ => 0) + K j a b
  have hM : ∀ j a b, Cdf fun z => M j z a b := fun j a b => by
    refine ((hF j a b).sub ?_).add (hK j a b)
    have := (hF j a b).comp (f := (Sum.elim (fun i z => z (.inl i)) fun _ _ => 0 : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ)) fun i => by
      rcases i with i | i; exacts [Cdf.crd _, Cdf.con isAlgebraic_zero]
    refine (iff_of_eq (congrArg Cdf (funext fun z => congrArg (F j a b) (funext fun i => ?_)))).1 this
    rcases i with i | i <;> rfl
  have M0 : ∀ j y, M j (Sum.elim y fun _ => 0) = K j := fun j y => by
    ext a b; show F j a b _ - F j a b (Sum.elim (fun i => y i) fun _ => 0) + K j a b = _
    rw [sub_self, zero_add]
  have MS : ∀ j (y : S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), M j (Sum.elim y.1 fun _ => t) = H j (⟨t, ht⟩, y) := fun j y t ht => by
    ext a b; show F j a b _ - F j a b (Sum.elim (fun i => y.1 i) fun _ => 0) + K j a b = _
    have : F j a b (Sum.elim (fun i => y.1 i) fun _ => 0) = K j a b := by rw [← h0 j y]; exact Fv j y 0 zI a b
    rw [this, sub_add_cancel]; exact Fv j y t ht a b
  let ν : J ⊕ (J × J) → (J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) → ℝ := fun q N => Sum.elim (fun j => (N j).det) (fun p => if p.1 = p.2 then 1 else bd2 (fun a => N p.1 a 0) fun a => N p.2 a 0) q
  have hν : ∀ q, Cdf fun z => ν q fun j => M j z := fun q => by
    rcases q with j | ⟨i, j⟩
    · exact Cdf.det (hM j)
    · by_cases r : i = j
      · refine (iff_of_eq (congrArg Cdf (funext fun z => ?_))).1 (Cdf.con (k := k ⊕ Unit) isAlgebraic_one)
        exact (if_pos r).symm
      · have c : ∀ i a, Cdf fun z => (fun a => M i z a 0) a := fun i a => hM i a 0
        have uv := Cdf.dot (c i) (c j)
        refine (iff_of_eq (congrArg Cdf (funext fun z => ?_))).1 ((((Cdf.dot (c i) (c i)).mul (Cdf.dot (c j) (c j))).sub (uv.mul uv)).add (uv.abs.sub uv))
        exact (if_neg r).symm
  have νS : ∀ x : I × S, ∀ q, ν q (fun j => H j x) ≠ 0 := fun x q => by
    rcases q with j | ⟨i, j⟩
    · exact h1 j x
    · by_cases r : i = j
      · show (if i = j then (1 : ℝ) else _) ≠ 0
        rw [if_pos r]; exact one_ne_zero
      · show (if i = j then (1 : ℝ) else _) ≠ 0
        rw [if_neg r]
        have nz : ∀ i, (fun a => H i x a 0) ≠ 0 := fun i e => h1 i x (Matrix.det_eq_zero_of_column_eq_zero 0 fun a => congrFun e a)
        exact bd2_ne (nz i) (nz j) (h2 x i j r)
  let B : Set (k → ℝ) := Prod.fst '' {p : (k → ℝ) × I | ∃ q, ν q (fun j => M j (Sum.elim p.1 fun _ => p.2.1)) = 0}
  have cE : Continuous fun p : (k → ℝ) × I => (Sum.elim p.1 fun _ => p.2.1 : k ⊕ Unit → ℝ) := continuous_pi fun i => by
    rcases i with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  have clB : IsClosed B := by
    refine isClosedMap_fst_of_compactSpace _ ?_
    have : {p : (k → ℝ) × I | ∃ q, ν q (fun j => M j (Sum.elim p.1 fun _ => p.2.1)) = 0} = ⋃ q, {p | ν q (fun j => M j (Sum.elim p.1 fun _ => p.2.1)) = 0} := by ext p; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun q => isClosed_eq ((hν q).1.comp cE) continuous_const
  have dB : Dn fun y => y ∈ B := by
    have p1 : Dn fun z : k ⊕ Unit → ℝ => (0 ≤ z (.inr ()) ∧ z (.inr ()) ≤ 1) ∧ ¬ ∀ q, ν q (fun j => M j z) ≠ 0 :=
      (((Dn.le (DF.rat 0) (DF.crd (Sum.inr ()))).and (Dn.le (DF.crd (Sum.inr ())) (DF.rat 1))).congr fun z => by simp).and (Dn.fin fun q => ((Dn.eq (hν q).2 (DF.rat 0)).congr fun z => by simp).not).not
    refine p1.ex.congr fun y => ?_
    constructor
    · rintro ⟨⟨y', t⟩, ⟨q, hq⟩, rfl⟩
      exact ⟨fun _ => t.1, t.2, fun h => h q hq⟩
    · rintro ⟨t, ht, h⟩
      push Not at h; obtain ⟨q, hq⟩ := h
      exact ⟨(y, ⟨t (), ht⟩), ⟨q, hq⟩, rfl⟩
  have SB : ∀ y ∈ S, y ∉ B := by
    rintro y hy ⟨⟨y', t⟩, ⟨q, hq⟩, rfl⟩
    refine νS (t, ⟨y', hy⟩) q ?_
    rw [← hq]; exact congrArg (ν q) (funext fun j => (MS j ⟨y', hy⟩ t.1 t.2).symm)
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ : ∃ χ : (k → ℝ) → ℝ, Cdf χ ∧ (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ∈ S, χ y = 1) ∧ ∀ y ∈ B, χ y = 0 := by
    rcases B.eq_empty_or_nonempty with e | nB
    · exact ⟨fun _ => 1, Cdf.con isAlgebraic_one, fun _ => oI, fun _ _ => rfl, fun y hy => absurd hy (by rw [e]; exact Set.notMem_empty y)⟩
    · have b0 : ∀ y, 0 ≤ Metric.infDist y B := fun y => Metric.infDist_nonneg
      have s0 : ∀ y, 0 ≤ Metric.infDist y S := fun y => Metric.infDist_nonneg
      have p0 : ∀ y, 0 < Metric.infDist y B + Metric.infDist y S := fun y => by
        by_cases h : y ∈ B
        · exact add_pos_of_nonneg_of_pos (b0 y) ((cl.notMem_iff_infDist_pos ne).1 fun h' => SB y h' h)
        · exact add_pos_of_pos_of_nonneg ((clB.notMem_iff_infDist_pos nB).1 h) (s0 y)
      have cb : Cdf fun y => Metric.infDist y B := ⟨Metric.continuous_infDist_pt B, PT4.Cbs.df_inf clB nB dB⟩
      have cs : Cdf fun y => Metric.infDist y S := ⟨Metric.continuous_infDist_pt S, PT4.Cbs.df_inf cl ne dS⟩
      refine ⟨fun y => Metric.infDist y B * (Metric.infDist y B + Metric.infDist y S)⁻¹, cb.mul ⟨(cb.add cs).1.inv₀ fun y => (p0 y).ne', (cb.add cs).2.inv⟩, fun y => ⟨mul_nonneg (b0 y) (inv_nonneg.2 (p0 y).le), ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
      · show Metric.infDist y B * (Metric.infDist y B + Metric.infDist y S)⁻¹ ≤ 1
        rw [← div_eq_mul_inv, div_le_one (p0 y)]; linarith [s0 y]
      · have := p0 y
        rw [Metric.infDist_zero_of_mem hy, add_zero] at this
        show _ * (_ + Metric.infDist y S)⁻¹ = 1
        rw [Metric.infDist_zero_of_mem hy, add_zero, mul_inv_cancel₀ this.ne']
      · show Metric.infDist y B * _ = 0
        rw [Metric.infDist_zero_of_mem hy, zero_mul]
  have good : ∀ y q, ν q (fun j => M j (Sum.elim y fun _ => χ y)) ≠ 0 := fun y q h => by
    by_cases hy : y ∈ B
    · refine νS (0, ⟨y0, hy0⟩) q ?_
      rw [χ4 y hy] at h; rw [← h]
      exact congrArg (ν q) (funext fun j => (h0 j _).trans (M0 j y).symm)
    · exact hy ⟨(y, ⟨χ y, χ2 y⟩), ⟨q, h⟩, rfl⟩
  refine ⟨fun j y => M j (Sum.elim y.1 fun _ => χ y.1), fun j a b => ?_, fun j y => good y.1 (.inl j), fun y i j ij t t0 e => ?_, fun j y => ?_⟩
  · have := (hM j a b).comp (f := (Sum.elim (fun i y => y i) fun _ => χ : k ⊕ Unit → (k → ℝ) → ℝ)) fun i => by
      rcases i with i | i; exacts [Cdf.crd _, χ1]
    refine Cdf.cu (f := fun y => M j (Sum.elim y fun _ => χ y) a b) ((iff_of_eq (congrArg Cdf (funext fun y => ?_))).1 this)
    refine congrArg (fun z => M j z a b) (funext fun i => ?_)
    rcases i with i | i <;> rfl
  · refine good y.1 (.inr (i, j)) ?_
    show (if i = j then (1 : ℝ) else _) = 0
    rw [if_neg ij]; exact bd2_z t0 e
  · show M j (Sum.elim y.1 fun _ => χ y.1) = _
    rw [χ3 y.1 y.2]; exact MS j y 1 oI

end PT4.Dg
