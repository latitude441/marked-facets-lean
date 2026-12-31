/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Imp
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.SmallFunctions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
fields_and_topology_automatic. θ is one quotient of two polynomials in each coordinate, so it is continuous; it is constant on the classes, so Θ is continuous for the quotient topology. Θ⁻¹ is y ↦ W(y) followed by the projection to M(P), so it is continuous. If w is in the class and has coordinates in L, then θ(w) has coordinates in L, because the polynomials have rational coefficients. If y has coordinates in L, so has W(y), which is in the class Θ⁻¹(y).

closed_model_and_bounded_coordinates. S₁ is given by the equations g_a = 0, z_b h_b - 1 = 0 and the inequalities z_b > 0, so it is basic. On z_b h_b = 1 the number z_b is not 0, so z_b > 0 can be replaced by z_b ≥ 0, and S₁ is closed. If (y, z) ∈ S₁, then h_b(y) = 1/z_b > 0, so y ∈ S and z_b = 1/h_b(y). So the map is a bijection with the inverse (y, z) ↦ y. Its coordinates are y_i and 1/h_b(y), quotients of rational polynomials with denominators without zero on S; those of the inverse are coordinates. Finally |y_i| ≤ 1 + y_i² ≤ 1 + |y|² and 1 ≤ 1 + |y|², and u_i / u_{n+1} = y_i.

small_functions. Let W be the set of the pairs (r, w) for which some y ∈ S with |y|² ≤ r and some 0 < ε ≤ w have (y, ε) ∉ Γ. By the theorem of Tarski and Seidenberg W is given by finitely many polynomials c(r, w) with real algebraic coefficients. For each c the sign of c(r, w) is constant for r ≥ R and 0 < w ≤ (C(1 + r)^N)⁻¹: write c = w^k(c₀(r) + w c₁(r, w)) with c₀ ≠ 0; for large r the number |c₀(r)| is at least a positive constant, and |c₁| ≤ C₁(1 + r)^N for 0 ≤ w ≤ 1. So for each r ≥ R either all such w are bad or none. For fixed r the set of the y ∈ S with |y|² ≤ r is compact, so the hypothesis gives one ε > 0 below which no pair is bad. So none of these w is bad for r ≥ R. For |y|² ≤ R take one constant by compactness, and enlarge C.

finitely_many_small_steps. Divide H by a rational bound B. For ε > 0 let the jump of an interval [a, b] ⊂ [0,1] at y be the sum over the coordinates of |H(y, b) - H(y, a)|. The number of disjoint intervals with a jump larger than ε is bounded by one number K for all y: otherwise a definable set of pairs (y, t) changes along arbitrarily many disjoint intervals, but it is given by finitely many polynomials, whose degree in t is bounded. Let W(y, u) be the maximum, over the chains of K + 1 intervals in [0, u], of the sum of the positive parts of (jump - ε). It is continuous and semialgebraic in (y, u), does not decrease in u, and grows from u to u' by at least (jump of [u, u']) - ε. It is bounded by one constant. So the function u + W(y, u) is continuous and strictly increasing in u, and the points u_i(y) at which it takes the i-th of m equidistant values are continuous and semialgebraic, with a jump at most 2ε between u_i and u_{i+1}. Put w_i(y) = H(y, u_i(y)). The Euclidean norm is at most the sum of the absolute values.

Definitions. `sysSet`: The set {g_a = 0, h_b > 0}. `modelSet`: The set S₁ = {(y, z) : g_a(y) = 0, z_b h_b(y) = 1, z_b > 0}. `toModel`: The map y ↦ (y, 1/h_b(y)) from S to S₁. `nrm1`: The number 1 + |y|². `uCoord`: The bounded coordinates u(y) = (y, 1)/(1 + |y|²). `graphST`: The graph of the coordinate i of a map H : S × [0,1] → ℝᴺ.

=== STATEMENTS
* fields_and_topology_automatic : **Step "fields and topology are automatic" (st:auto).** Note: `Cls v` is M(P) with the quotient topology, for P given by one realization v; `Real v` is the set of all realizations; `cl` is the projection; `Over c L` says that some realization in the class c has all coordinates in L. `PT4.G.Reg co f` says: f is one quotient of two rational polynomials in the coordinates co, with a denominator without zero. S is any set of points (the paper: a basic set), so the hypothesis is weaker.
* closed_model_and_bounded_coordinates : **Step "closed model and bounded coordinates" (st:model).** Note: The index sets of the g_a and h_b are any finite types. `PT4.G.Basic` is the basic set of the paper. "Biregular" is: each coordinate of the map, and of its inverse, is regular (`PT4.G.Reg`). The last three parts are proved for every set S of points of ℝⁿ, not only for closed basic sets. The last part also says that u is regular on S. The variables of S are named by a finite type s in (1)-(4), and by Fin n in (5)-(8).
* small_functions : **Step "small functions" (st:small).** Note: `PT4.Jc.SAlg` says: a finite union of sets given by finitely many polynomial equations and strict inequalities with real algebraic coefficients. The paper says "semialgebraic over ℚ" for sets given by a formula with rational constants, and states that these are the same sets; so the class of sets here is the class of the paper. The hypotheses S ≠ ∅ and Γ ⊂ S × (0, 1] are kept; they are not used.
* finitely_many_small_steps : **Step "finitely many small steps" (st:steps).** Note: S is any semialgebraic set (`SAlg`: real algebraic coefficients, as in the paper from the section on the joint position on). A map to ℝᴺ is semialgebraic if the graph of each coordinate is (`graphST`, `Grf`); this is the same as a semialgebraic graph of the whole map. The norm is the Euclidean norm, written as a square root. "Bounded values" is one bound for all coordinates. The proof is not the proof of the paper (no decomposition into monotone pieces is cited).
-/

/-! # Marked facet steps: analysis steps

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open MvPolynomial Filter Topology

set_option linter.unusedSectionVars false

namespace PaperM

/-! ## st:auto -/
/-- **Step "fields and topology are automatic" (st:auto).**
SOURCE: In words: let Θ : M(P) → S be a bijection that is regular in both
directions: a map θ on the realizations, regular in the coordinates, induces Θ, and there are realizations W(y) in the class Θ⁻¹(y) with
coordinates regular on S. Then Θ is a homeomorphism, and a class is over a subfield L of ℝ if and only if all coordinates of its image are in L.
HAND PROOF. θ is one quotient of two polynomials in each coordinate, so it is continuous; it is constant on the classes, so Θ is continuous for
the quotient topology. Θ⁻¹ is y ↦ W(y) followed by the projection to M(P), so it is continuous. If w is in the class and has coordinates in L, then
θ(w) has coordinates in L, because the polynomials have rational coefficients. If y has coordinates in L, so has W(y), which is in the class Θ⁻¹(y).
FIDELITY. `Cls v` is M(P) with the quotient topology, for P given by one realization v; `Real v` is the set of all realizations; `cl` is the
projection; `Over c L` says that some realization in the class c has all coordinates in L. `PT4.G.Reg co f` says: f is one quotient of two
rational polynomials in the coordinates co, with a denominator without zero. S is any set of points (the paper: a basic set), so the hypothesis is weaker. -/
theorem fields_and_topology_automatic {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : PT4.G.Cls v ≃ S)
    (θ : PT4.G.Real v → S) (hθ : ∀ w, Θ (PT4.G.cl w) = θ w) (θr : ∀ n, PT4.G.Reg (PT4.G.coord (v := v)) fun w => (θ w).1 n)
    (W : S → PT4.G.Real v) (hW : ∀ y, PT4.G.cl (W y) = Θ.symm y) (Wr : ∀ x i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 x i) :
    (Continuous Θ ∧ Continuous Θ.symm) ∧ ∀ (c : PT4.G.Cls v) (L : Subfield ℝ), PT4.G.Over c L ↔ ∀ n, (Θ c).1 n ∈ L := by
  have B : PT4.G.Biregular Θ := ⟨fun n => by simpa only [hθ] using θr n, W, hW, Wr⟩
  exact ⟨B.homeo, B.fields⟩

section model

variable {s α β : Type}

/-- the set {g_a = 0, h_b > 0} -/
def sysSet (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) : Set (s → ℝ) := {y | (∀ a, aeval y (g a) = 0) ∧ ∀ b, 0 < aeval y (h b)}

/-- the set S₁ = {(y, z) : g_a(y) = 0, z_b h_b(y) = 1, z_b > 0} -/
def modelSet (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) : Set (s ⊕ β → ℝ) :=
  {x | (∀ a, aeval (fun i => x (.inl i)) (g a) = 0) ∧ (∀ b, x (.inr b) * aeval (fun i => x (.inl i)) (h b) = 1) ∧ ∀ b, 0 < x (.inr b)}

/-- the map y ↦ (y, 1/h_b(y)) from S to S₁ -/
noncomputable def toModel (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) : sysSet g h ≃ modelSet g h where
  toFun y := ⟨Sum.elim y.1 fun b => 1 / aeval y.1 (h b), y.2.1, fun b => one_div_mul_cancel (y.2.2 b).ne', fun b => one_div_pos.2 (y.2.2 b)⟩
  invFun x := ⟨fun i => x.1 (.inl i), x.2.1, fun b => by
    have h1 := x.2.2.1 b; have h2 := x.2.2.2 b
    by_contra k; push Not at k
    nlinarith [mul_nonneg h2.le (neg_nonneg.2 k)]⟩
  left_inv y := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    rcases i with i | b
    · rfl
    · have h1 := x.2.2.1 b
      show 1 / aeval (fun i => x.1 (.inl i)) (h b) = x.1 (.inr b)
      have h0 : aeval (fun i => x.1 (.inl i)) (h b) ≠ 0 := fun k => by rw [k, mul_zero] at h1; exact zero_ne_one h1
      rw [div_eq_iff h0, h1]

theorem aeval_inl (x : s ⊕ β → ℝ) (p : MvPolynomial s ℚ) : aeval x (rename Sum.inl p : MvPolynomial (s ⊕ β) ℚ) = aeval (fun i => x (.inl i)) p := by
  rw [aeval_rename]; rfl

theorem reg_coord {Y ν : Type} (co : Y → ν → ℝ) (n : ν) : PT4.G.Reg co fun x => co x n := ⟨X n, 1, fun x => by simp⟩

/-- the number 1 + |y|² -/
noncomputable def nrm1 {n : ℕ} (y : Fin n → ℝ) : ℝ := 1 + ∑ i, y i ^ 2

theorem nrm1_pos {n : ℕ} (y : Fin n → ℝ) : 0 < nrm1 y := by
  have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold nrm1; linarith

/-- the bounded coordinates u(y) = (y, 1)/(1 + |y|²) -/
noncomputable def uCoord {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ := fun k => (Fin.snoc y 1 : Fin (n + 1) → ℝ) k / nrm1 y

/-- **Step "closed model and bounded coordinates" (st:model).**
SOURCE: In words: let S = {g_a = 0, h_b > 0} ⊂ ℝⁿ. The set
S₁ = {(y, z) : g_a(y) = 0, z_b h_b(y) = 1, z_b > 0} is basic and closed. The map y ↦ (y, 1/h_b(y)) is a biregular bijection S → S₁. For a closed
basic set S let u(y) = (y, 1)/(1 + |y|²). Then u(y) ∈ [-1, 1]ⁿ⁺¹, its last coordinate is positive, and y is a regular function of u(y): it is the
quotient of the first n coordinates by the last one.
HAND PROOF. S₁ is given by the equations g_a = 0, z_b h_b - 1 = 0 and the inequalities z_b > 0, so it is basic. On z_b h_b = 1 the number z_b is not
0, so z_b > 0 can be replaced by z_b ≥ 0, and S₁ is closed. If (y, z) ∈ S₁, then h_b(y) = 1/z_b > 0, so y ∈ S and z_b = 1/h_b(y). So the map is a
bijection with the inverse (y, z) ↦ y. Its coordinates are y_i and 1/h_b(y), quotients of rational polynomials with denominators without zero on S;
those of the inverse are coordinates. Finally |y_i| ≤ 1 + y_i² ≤ 1 + |y|² and 1 ≤ 1 + |y|², and u_i / u_{n+1} = y_i.
FIDELITY. The index sets of the g_a and h_b are any finite types. `PT4.G.Basic` is the basic set of the paper. "Biregular" is: each coordinate of the
map, and of its inverse, is regular (`PT4.G.Reg`). The last three parts are proved for every set S of points of ℝⁿ, not only for closed basic sets. The
last part also says that u is regular on S. The variables of S are named by a finite type s in (1)-(4), and by Fin n in (5)-(8). -/
theorem closed_model_and_bounded_coordinates [Finite s] [Finite α] [Finite β] (g : α → MvPolynomial s ℚ) (h : β → MvPolynomial s ℚ) :
    PT4.G.Basic (modelSet g h) ∧ IsClosed (modelSet g h) ∧
    (∀ (y : sysSet g h), (∀ i, (toModel g h y).1 (.inl i) = y.1 i) ∧ ∀ b, (toModel g h y).1 (.inr b) = 1 / aeval y.1 (h b)) ∧
    ((∀ n, PT4.G.Reg (Subtype.val : sysSet g h → s → ℝ) fun y => (toModel g h y).1 n) ∧
      ∀ i, PT4.G.Reg (Subtype.val : modelSet g h → s ⊕ β → ℝ) fun x => ((toModel g h).symm x).1 i) ∧
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)), (∀ y ∈ S, ∀ k, uCoord y k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ y ∈ S, 0 < uCoord y (Fin.last n)) ∧
      (∀ y ∈ S, ∀ i : Fin n, y i = uCoord y i.castSucc / uCoord y (Fin.last n)) ∧
      (∀ i : Fin n, PT4.G.Reg (fun y : S => uCoord y.1) fun y => y.1 i) ∧ ∀ k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => uCoord y.1 k := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have ul : ∀ {n : ℕ} (y : Fin n → ℝ), uCoord y (Fin.last n) = 1 / nrm1 y := fun y => by simp [uCoord]
  have uc : ∀ {n : ℕ} (y : Fin n → ℝ) (i : Fin n), uCoord y i.castSucc = y i / nrm1 y := fun y i => by simp [uCoord]
  have quo : ∀ {n : ℕ} (y : Fin n → ℝ) (i : Fin n), y i = uCoord y i.castSucc / uCoord y (Fin.last n) := fun y i => by
    rw [ul, uc]; field_simp [(nrm1_pos y).ne']
  refine ⟨⟨Finset.univ.image (fun a => rename Sum.inl (g a)) ∪ Finset.univ.image (fun b => X (.inr b) * rename Sum.inl (h b) - 1),
      Finset.univ.image fun b => X (.inr b), ?_⟩, ?_, fun y => ⟨fun i => rfl, fun b => rfl⟩, ⟨fun n => ?_, fun i => reg_coord _ (Sum.inl i)⟩, fun n S => ⟨fun y _ k => ?_, fun y _ => ?_, fun y _ i => quo y i, fun i => ?_, fun k => ?_⟩⟩
  · ext x
    simp only [modelSet, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff, aeval_inl, map_sub, map_mul, aeval_X, map_one, sub_eq_zero, and_assoc]
  · have cx : Continuous fun x : s ⊕ β → ℝ => fun i => x (.inl i) := continuous_pi fun i => continuous_apply _
    have cp : ∀ p : MvPolynomial s ℚ, Continuous fun x : s ⊕ β → ℝ => (aeval (fun i => x (.inl i)) p : ℝ) := fun p => by
      have : (fun x : s ⊕ β → ℝ => (aeval (fun i => x (.inl i)) p : ℝ)) = fun x => MvPolynomial.eval (fun i => x (.inl i)) (map (algebraMap ℚ ℝ) p) := funext fun x => by
        rw [MvPolynomial.eval_map]; rfl
      rw [this]; exact (MvPolynomial.continuous_eval _).comp cx
    have e : modelSet g h = (⋂ a, {x | aeval (fun i => x (.inl i)) (g a) = 0}) ∩ ((⋂ b, {x | x (.inr b) * aeval (fun i => x (.inl i)) (h b) = 1}) ∩ ⋂ b, {x : s ⊕ β → ℝ | 0 ≤ x (.inr b)}) := by
      ext x
      simp only [modelSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine and_congr_right fun _ => and_congr_right fun h1 => forall_congr' fun b => ⟨le_of_lt, fun h2 => lt_of_le_of_ne h2 fun k => ?_⟩
      have := h1 b
      rw [← k, zero_mul] at this; exact zero_ne_one this
    rw [e]
    exact (isClosed_iInter fun a => isClosed_eq (cp _) continuous_const).inter ((isClosed_iInter fun b => isClosed_eq ((continuous_apply _).mul (cp _)) continuous_const).inter (isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply _)))
  · rcases n with i | b
    · exact reg_coord _ i
    · exact ⟨1, h b, fun y => ⟨(y.2.2 b).ne', by rw [map_one]; rfl⟩⟩
  · have h0 := nrm1_pos y
    rw [Set.mem_Icc, ← abs_le]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [ul, abs_of_pos (one_div_pos.2 h0), div_le_one h0]
      have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      unfold nrm1; linarith
    · rw [uc, abs_div, abs_of_pos h0, div_le_one h0]
      have : y i ^ 2 ≤ ∑ i, y i ^ 2 := Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      unfold nrm1
      nlinarith [abs_nonneg (y i), sq_abs (y i), sq_nonneg (|y i| - 1)]
  · rw [ul]; exact one_div_pos.2 (nrm1_pos y)
  · refine ⟨X i.castSucc, X (Fin.last n), fun y => ⟨?_, ?_⟩⟩
    · rw [aeval_X]; show uCoord y.1 (Fin.last n) ≠ 0; rw [ul]; exact (one_div_pos.2 (nrm1_pos y.1)).ne'
    · rw [aeval_X, aeval_X]; exact quo y.1 i
  · have hq : ∀ y : Fin n → ℝ, aeval y (1 + ∑ i, X i ^ 2 : MvPolynomial (Fin n) ℚ) = nrm1 y := fun y => by simp [nrm1]
    refine Fin.lastCases ⟨1, 1 + ∑ i, X i ^ 2, fun y => ⟨by rw [hq]; exact (nrm1_pos _).ne', by rw [hq, map_one]; exact ul y.1⟩⟩ (fun i => ⟨X i, 1 + ∑ i, X i ^ 2, fun y => ⟨by rw [hq]; exact (nrm1_pos _).ne', by rw [hq, aeval_X]; exact uc y.1 i⟩⟩) k

end model

/-! ## st:small -/
/-- **Step "small functions" (st:small).**
SOURCE: In words: let S ⊂ ℝⁿ be closed, non-empty and semialgebraic, and let
Γ ⊂ S × (0, 1] be semialgebraic. Suppose that each y* ∈ S has a neighbourhood O and a number ε* > 0 such that (y, ε) ∈ Γ for all y ∈ O ∩ S and
0 < ε < ε*. Then there are positive integers C, N such that (y, ε) ∈ Γ for all y ∈ S and all 0 < ε ≤ (C (1 + |y|²)^N)⁻¹.
HAND PROOF. Let W be the set of the pairs (r, w) for which some y ∈ S with |y|² ≤ r and some 0 < ε ≤ w have (y, ε) ∉ Γ. By the theorem of Tarski and
Seidenberg W is given by finitely many polynomials c(r, w) with real algebraic coefficients. For each c the sign of c(r, w) is constant for
r ≥ R and 0 < w ≤ (C(1 + r)^N)⁻¹: write c = w^k(c₀(r) + w c₁(r, w)) with c₀ ≠ 0; for large r the number |c₀(r)| is at least a positive constant, and
|c₁| ≤ C₁(1 + r)^N for 0 ≤ w ≤ 1. So for each r ≥ R either all such w are bad or none. For fixed r the set of the y ∈ S with |y|² ≤ r is compact, so
the hypothesis gives one ε > 0 below which no pair is bad. So none of these w is bad for r ≥ R. For |y|² ≤ R take one constant by compactness, and
enlarge C.
FIDELITY. `PT4.Jc.SAlg` says: a finite union of sets given by finitely many polynomial equations and
strict inequalities with real algebraic coefficients. The paper says "semialgebraic over ℚ" for sets given by a formula with rational constants, and
states that these are the same sets; so the class of sets here is the class of the paper. The hypotheses S ≠ ∅ and Γ ⊂ S × (0, 1] are kept; they are
not used. -/
theorem small_functions {k : Type} [Fintype k] {S : Set (k → ℝ)} (hS : IsClosed S) (_hne : S.Nonempty) (sS : PT4.Jc.SAlg S)
    {Γ : Set (k ⊕ Unit → ℝ)} (sΓ : PT4.Jc.SAlg Γ) (_hΓ : ∀ (y : k → ℝ) (ε : ℝ), (Sum.elim y fun _ => ε) ∈ Γ → y ∈ S ∧ 0 < ε ∧ ε ≤ 1)
    (H : ∀ y0 ∈ S, ∃ O ∈ 𝓝 y0, ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ y ∈ O ∩ S, ∀ ε : ℝ, 0 < ε → ε < ε0 → (Sum.elim y fun _ => ε) ∈ Γ) :
    ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ((C : ℝ) * (1 + ∑ i, y i ^ 2) ^ N)⁻¹ → (Sum.elim y fun _ => ε) ∈ Γ := by
  obtain ⟨C, N, h1, h2, h3⟩ := PT4.Jl.smallFun k S hS sS Γ sΓ H
  exact ⟨C, N, h1, h2, fun y hy ε e0 e1 => h3 y hy ε e0 (by rwa [one_div])⟩

section steps

open PT4.Jc

variable {k : Type}

/-- the graph of the coordinate i of a map H : S × [0,1] → ℝᴺ -/
def graphST {S : Set (k → ℝ)} {N : ℕ} (H : S × unitInterval → Fin N → ℝ) (i : Fin N) : Set ((k ⊕ Unit) ⊕ Unit → ℝ) :=
  {z | ∃ (y : S) (t : unitInterval), z = Sum.elim (Sum.elim y.1 fun _ => (t : ℝ)) fun _ => H (y, t) i}

/-- **Step "finitely many small steps" (st:steps).**
SOURCE: In words: let H : S × [0,1] → ℝᴺ be a continuous semialgebraic map with
bounded values, and let δ > 0. There are a number n and continuous semialgebraic maps w_0, …, w_n : S → ℝᴺ with w_0 = H(·, 0), w_n = H(·, 1)
|w_i - w_{i+1}| ≤ δ, and w_i(y) ∈ H({y} × [0,1]) for all y.
HAND PROOF. Divide H by a rational bound B. For ε > 0 let the jump of an interval [a, b] ⊂ [0,1] at y be the sum over the coordinates of
|H(y, b) - H(y, a)|. The number of disjoint intervals with a jump larger than ε is bounded by one number K for all y: otherwise a definable set of
pairs (y, t) changes along arbitrarily many disjoint intervals, but it is given by finitely many polynomials, whose degree in t is bounded. Let
W(y, u) be the maximum, over the chains of K + 1 intervals in [0, u], of the sum of the positive parts of (jump - ε). It is continuous and
semialgebraic in (y, u), does not decrease in u, and grows from u to u' by at least (jump of [u, u']) - ε. It is bounded by one constant. So the
function u + W(y, u) is continuous and strictly increasing in u, and the points u_i(y) at which it takes the i-th of m equidistant values are
continuous and semialgebraic, with a jump at most 2ε between u_i and u_{i+1}. Put w_i(y) = H(y, u_i(y)). The Euclidean norm is at most the sum of
the absolute values.
FIDELITY. S is any semialgebraic set (`SAlg`: real algebraic coefficients, as in the paper from the section on the joint position on). A map to
ℝᴺ is semialgebraic if the graph of each coordinate is (`graphST`, `Grf`); this is the same as a semialgebraic graph of the whole map. The norm is the
Euclidean norm, written as a square root. "Bounded values" is one bound for all coordinates. The proof is not the proof of the paper (no
decomposition into monotone pieces is cited). -/
theorem finitely_many_small_steps [Finite k] {S : Set (k → ℝ)} (sS : SAlg S) {N : ℕ} (H : S × unitInterval → Fin N → ℝ) (Hc : Continuous H)
    (Hs : ∀ i, SAlg (graphST H i)) (Hb : ∃ B : ℝ, ∀ x i, |H x i| ≤ B) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (n : ℕ) (w : ℕ → S → Fin N → ℝ), (∀ i ≤ n, Continuous (w i) ∧ ∀ j, SAlg (Grf fun y => w i y j)) ∧
      (∀ y, w 0 y = H (y, 0)) ∧ (∀ y, w n y = H (y, 1)) ∧
      (∀ i < n, ∀ y, Real.sqrt (∑ j, (w i y j - w (i + 1) y j) ^ 2) ≤ δ) ∧ ∀ i ≤ n, ∀ y, ∃ t : unitInterval, w i y = H (y, t) := by
  classical
  obtain ⟨B0, hB0⟩ := Hb
  obtain ⟨B, hB⟩ := exists_rat_gt (max B0 1)
  have B1 : (1 : ℝ) < B := lt_of_le_of_lt (le_max_right _ _) hB
  have Bp : (0 : ℝ) < B := one_pos.trans B1
  have hB' : ∀ x i, |H x i| ≤ B := fun x i => (hB0 x i).trans ((le_max_left _ _).trans hB.le)
  have hS := dn_of sS
  -- the coordinates as functions of a real number t
  let pj : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have pje : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((pj t : unitInterval) : ℝ) = t := fun t ht => by simp only [pj]; rw [Set.projIcc_of_mem _ ht]
  let f : Fin N → ℝ → S → ℝ := fun i t y => H (y, pj t) i
  have fg : ∀ i, SAlg (GrfT (f i)) := fun i => by
    have : GrfT (f i) = graphST H i := by
      ext z; constructor
      · rintro ⟨y, t, ht, e⟩
        exact ⟨y, pj t, by rw [e, pje t ht]⟩
      · rintro ⟨y, t, e⟩
        refine ⟨y, t, t.2, ?_⟩
        rw [e]; congr 2; funext _
        show H (y, t) i = H (y, pj t) i
        rw [show pj t = t from Set.projIcc_val _ t]
    rw [this]; exact Hs i
  choose f' hf' ef using fun i => grfT_df (fg i)
  let cp : ℝ → ℝ := fun t => max 0 (min t 1)
  have cp01 : ∀ t, cp t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have cpe : ∀ t ∈ Set.Icc (0 : ℝ) 1, cp t = t := fun t ht => by simp only [cp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let G : Fin N → (k ⊕ Unit → ℝ) → ℝ := fun q z => max (-1) (min (((B⁻¹ : ℚ) : ℝ) * f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) 1)
  have Gd : ∀ q, DF (G q) := fun q => by
    have h1 := (hf' q).comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ()))) (by
      rintro (i | i)
      · exact DF.crd _
      · have := (DF.rat (k := k ⊕ Unit) 0).max ((DF.crd (.inr ())).min (DF.rat 1))
        simp only [Rat.cast_zero, Rat.cast_one] at this
        exact this)
    have e' : (fun z : k ⊕ Unit → ℝ => f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) = fun z => f' q fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ())) : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [← e'] at h1
    have := (DF.rat (k := k ⊕ Unit) (-1)).max (((DF.rat (B⁻¹)).mul h1).min (DF.rat 1))
    simpa only [Rat.cast_neg, Rat.cast_one] using this
  have Gb : ∀ q z, |G q z| ≤ 1 := fun q z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have Gv : ∀ q (y : S) t, cu G S q y t = (B : ℝ)⁻¹ * H (y, pj (cp t)) q := fun q y t => by
    show max (-1) (min (((B⁻¹ : ℚ) : ℝ) * f' q (Sum.elim y.1 fun _ => cp t)) 1) = _
    rw [ef q _ (cp01 t) y, Rat.cast_inv]
    have h1 : |(B : ℝ)⁻¹ * H (y, pj (cp t)) q| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 Bp), inv_mul_le_iff₀ Bp, mul_one]; exact hB' _ _
    have := abs_le.1 h1
    rw [min_eq_left this.2, max_eq_right this.1]
  have cpc : Continuous cp := continuous_const.max (continuous_id.min continuous_const)
  have pjc : Continuous pj := continuous_projIcc
  have Gc : ∀ q, Continuous fun p : S × ℝ => cu G S q p.1 p.2 := fun q => by
    simp only [Gv]
    exact continuous_const.mul ((continuous_apply q).comp (Hc.comp (continuous_fst.prodMk (pjc.comp (cpc.comp continuous_snd)))))
  obtain ⟨ε, ε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < δ / (2 * B) by positivity)
  have ε0' : (0 : ℚ) < ε := by exact_mod_cast ε0
  obtain ⟨m, u, uc, ud, u01, u0, um, uj⟩ := osc_steps hS Gd Gb Gc ε0'
  have wv : ∀ i y j, H (y, pj (u i y)) j = B * cu G S j y (u i y) := fun i y j => by
    rw [Gv, cpe _ (u01 i y), mul_inv_cancel_left₀ Bp.ne']
  have p0 : pj 0 = 0 := Set.projIcc_left _
  have p1 : pj 1 = 1 := Set.projIcc_right _
  refine ⟨m, fun i y => H (y, pj (u i y)), fun i _ => ⟨Hc.comp (continuous_id.prodMk (pjc.comp (uc i))), fun j => ?_⟩, fun y => by simp only [u0, p0], fun y => by simp only [um, p1], fun i hi y => ?_, fun i _ y => ⟨_, rfl⟩⟩
  · obtain ⟨u', h1, h2⟩ := ud i
    have := (DF.rat (k := k) B).mul ((Gd j).comp (f := Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u') (by rintro (i | i); exacts [DF.crd _, h1]))
    refine grf_to hS this fun y => ?_
    show _ = H (y, pj (u i y)) j
    rw [wv, ← h2]
    have q : (fun a => (Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u' : k ⊕ Unit → (k → ℝ) → ℝ) a y.1) = Sum.elim y.1 fun _ => u' y.1 := funext fun a => by rcases a with a | a <;> rfl
    rw [q]; rfl
  · have h1 := uj i hi y
    have h2 : ∑ j, |H (y, pj (u i y)) j - H (y, pj (u (i + 1) y)) j| ≤ δ := by
      have e : ∀ j, |H (y, pj (u i y)) j - H (y, pj (u (i + 1) y)) j| = B * |cu G S j y (u (i + 1) y) - cu G S j y (u i y)| := fun j => by
        rw [wv, wv, ← mul_sub, abs_mul, abs_of_pos Bp, abs_sub_comm]
      simp only [e]; rw [← Finset.mul_sum]
      have h3 : ∑ j, |cu G S j y (u (i + 1) y) - cu G S j y (u i y)| ≤ 2 * ε := h1
      have h4 : (ε : ℝ) * (2 * B) < δ := (lt_div_iff₀ (by positivity)).1 hε
      nlinarith
    refine le_trans ?_ h2
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have h5 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |H (y, pj (u i y)) j - H (y, pj (u (i + 1) y)) j|) fun _ _ => abs_nonneg _
    simpa only [sq_abs] using h5

end steps

end PaperM
