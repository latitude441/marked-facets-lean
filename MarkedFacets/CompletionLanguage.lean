/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 1.8: completion conditions and first-order formulas

PRINTED (1.8): "Completion conditions. Dobbins ends by asking which conditions can be the completion condition of a face of a polytope, and for a formal language that states exactly these. Corollary 1.4 answers this for one face: the sets of shapes that a face takes are exactly the non-empty semialgebraic ones. So such a language consists of the first-order formulas over the ordered field ℝ, with rational constants, in the coordinates of the face, that do not change under projective maps and hold for at least one realization."

HAND PROOF. Terms are polynomials over ℚ, so the atomic formulas give sets of solutions of one polynomial equation or strict inequality. Semialgebraic sets are closed under complement and intersection, and by Tarski and Seidenberg (proved in the library) under projection. So each formula gives a semialgebraic set. Conversely, a semialgebraic set with real algebraic coefficients is a projection of a basic set over ℚ, which a formula with quantifiers describes. Now let X be a set of shapes of G. If X is a completion condition, Corollary 1.4 says that X is not empty and that the realizations with shape in X form a semialgebraic set. This set is given by a formula, which is constant on classes because it depends on the shape only. Conversely, let a formula be constant on classes and hold somewhere. The realizations at which it holds are the intersection of a semialgebraic set with the semialgebraic set of all realizations, and their shapes are X. So Corollary 1.4 applies.

LEAN. `FieldTerm` and `FieldFormula` define the language: the variables, the rational constants, +, ·, =, <, not, and, there is. The other connectives and "for all" are abbreviations. `Holds` is the truth over ℝ. `semialgebraic_iff_formula` says that the semialgebraic sets of the statement file are exactly the sets of these formulas. `completion_conditions` is the last printed sentence, for a face of dimension r < d in a d-polytope, d ≥ 4, the range of Corollary 1.4. "Do not change under projective maps" is `IsProjectivelyInvariant`: one truth value on all realizations of G in one class. Only realizations count; at other points the formula may have any truth value. The sentence on the question of Dobbins is history and is not stated.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `semialgebraic_iff_formula` STRONGER: also for infinitely many variables. `completion_conditions` SAME.
-/

open MvPolynomial MarkedFacets.Challenge

namespace MarkedFacets.Remarks

/-- The terms of the language of ordered fields with rational constants, with the variables `k`. -/
inductive FieldTerm (k : Type) : Type
  | var (i : k) : FieldTerm k
  | const (q : ℚ) : FieldTerm k
  | add (s t : FieldTerm k) : FieldTerm k
  | mul (s t : FieldTerm k) : FieldTerm k

/-- The first-order formulas of the language of ordered fields with rational constants, with the free variables `k`. The quantifier `ex` binds the variable `none` of `Option k`. -/
inductive FieldFormula : Type → Type 1
  | eq {k : Type} (s t : FieldTerm k) : FieldFormula k
  | lt {k : Type} (s t : FieldTerm k) : FieldFormula k
  | not {k : Type} (φ : FieldFormula k) : FieldFormula k
  | and {k : Type} (φ ψ : FieldFormula k) : FieldFormula k
  | ex {k : Type} (φ : FieldFormula (Option k)) : FieldFormula k

/-- The value of a term at a point of `ℝ^k`. -/
def FieldTerm.value {k : Type} (y : k → ℝ) : FieldTerm k → ℝ
  | .var i => y i
  | .const q => q
  | .add s t => s.value y + t.value y
  | .mul s t => s.value y * t.value y

/-- The formula holds at a point of `ℝ^k`: the quantifiers run over the real numbers. -/
def FieldFormula.Holds : {k : Type} → FieldFormula k → (k → ℝ) → Prop
  | _, .eq s t, y => s.value y = t.value y
  | _, .lt s t, y => s.value y < t.value y
  | _, .not φ, y => ¬ φ.Holds y
  | _, .and φ ψ, y => φ.Holds y ∧ ψ.Holds y
  | _, .ex φ, y => ∃ t : ℝ, φ.Holds fun o => o.elim t y

/-- Terms are polynomials with rational coefficients. -/
noncomputable def FieldTerm.poly {k : Type} : FieldTerm k → MvPolynomial k ℚ
  | .var i => X i
  | .const q => C q
  | .add s t => s.poly + t.poly
  | .mul s t => s.poly * t.poly

theorem FieldTerm.poly_value {k : Type} (y : k → ℝ) (s : FieldTerm k) : aeval y s.poly = s.value y := by
  induction s with
  | var i => simp [poly, value]
  | const q => simp [poly, value]
  | add s t hs ht => simp [poly, value, hs, ht]
  | mul s t hs ht => simp [poly, value, hs, ht]

theorem exists_term {k : Type} (p : MvPolynomial k ℚ) : ∃ s : FieldTerm k, ∀ y : k → ℝ, s.value y = aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.const a, fun y => by simp [FieldTerm.value]⟩
  | add p q hp hq => obtain ⟨s, hs⟩ := hp; obtain ⟨t, ht⟩ := hq; exact ⟨.add s t, fun y => by simp [FieldTerm.value, hs, ht]⟩
  | mul_X p i hp => obtain ⟨s, hs⟩ := hp; exact ⟨.mul s (.var i), fun y => by simp [FieldTerm.value, hs]⟩

/-- One direction of the theorem of Tarski and Seidenberg: the points at which a formula holds form a semialgebraic set. -/
theorem formula_semialgebraic {k : Type} (φ : FieldFormula k) : PT4.Sa.SemiAlg {y : k → ℝ | φ.Holds y} := by
  induction φ with
  | eq s t =>
    convert PT4.Sa.sa_zero (s.poly - t.poly) using 1
    ext y; simp [FieldFormula.Holds, FieldTerm.poly_value, sub_eq_zero]
  | lt s t =>
    convert PT4.Sa.sa_pos (t.poly - s.poly) using 1
    ext y; simp [FieldFormula.Holds, FieldTerm.poly_value]
  | not φ h => exact h.compl
  | and φ ψ h h' => exact h.inter h'
  | ex φ h => exact PT4.Sa.exists_opt h

theorem formula_all {k : Type} {R : MvPolynomial k ℚ → (k → ℝ) → Prop} (h : ∀ p, ∃ φ : FieldFormula k, ∀ y, φ.Holds y ↔ R p y) (E : Finset (MvPolynomial k ℚ)) :
    ∃ φ : FieldFormula k, ∀ y, φ.Holds y ↔ ∀ p ∈ E, R p y := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨.eq (.const 0) (.const 0), fun y => by simp [FieldFormula.Holds]⟩
  | insert p E _ ih =>
    obtain ⟨φ, hφ⟩ := h p; obtain ⟨ψ, hψ⟩ := ih
    exact ⟨.and φ ψ, fun y => by simp only [FieldFormula.Holds, hφ, hψ, Finset.forall_mem_insert]⟩

/-- **Semialgebraic sets are the sets of the first-order formulas.** A set of points is semialgebraic, with real algebraic coefficients, if and only if it is the set of the points at which one first-order formula over the ordered field `ℝ` with rational constants holds. -/
theorem semialgebraic_iff_formula {k : Type} (G : Set (k → ℝ)) : IsSemialgebraic G ↔ ∃ φ : FieldFormula k, ∀ y, φ.Holds y ↔ y ∈ G := by
  refine (PL4S.semiAlgA_iff G).trans ⟨?_, ?_⟩
  · rintro ⟨F, hF, hB, rfl⟩
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨.lt (.const 0) (.const 0), fun y => by simp [FieldFormula.Holds]⟩
    | @insert B F _ _ ih =>
      obtain ⟨φ, hφ⟩ := ih fun B' h => hB B' (.inr h)
      obtain ⟨E, P, rfl⟩ := hB B (.inl rfl)
      obtain ⟨α, hα⟩ := formula_all (k := k) (R := fun p y => aeval y p = 0) (fun p => by
        obtain ⟨s, hs⟩ := exists_term p; exact ⟨.eq s (.const 0), fun y => by simp [FieldFormula.Holds, FieldTerm.value, hs]⟩) E
      obtain ⟨β, hβ⟩ := formula_all (k := k) (R := fun p y => 0 < aeval y p) (fun p => by
        obtain ⟨s, hs⟩ := exists_term p; exact ⟨.lt (.const 0) s, fun y => by simp [FieldFormula.Holds, FieldTerm.value, hs]⟩) P
      refine ⟨.not (.and (.not (.and α β)) (.not φ)), fun y => ?_⟩
      simp only [FieldFormula.Holds, hα, hβ, hφ, Set.sUnion_insert, Set.mem_union]
      simp only [Set.mem_ofPred_eq]
      tauto
  · rintro ⟨φ, hφ⟩
    have : G = {y | φ.Holds y} := Set.ext fun y => (hφ y).symm
    rw [this]; exact formula_semialgebraic φ

/-- The coordinates of a list of points, as one point. -/
def coordsOf {I : Type} {r : ℕ} (w : I → Fin r → ℝ) : I × Fin r → ℝ := fun p => w p.1 p.2

/-- The formula does not change under projective maps: it has one truth value on all realizations in one class. -/
def IsProjectivelyInvariant {I : Type} {r : ℕ} (G : I → Fin r → ℝ) (φ : FieldFormula (I × Fin r)) : Prop :=
  ∀ w w' : Realization G, IsProjIso w.1 w'.1 (Equiv.refl I) → (φ.Holds (coordsOf w.1) ↔ φ.Holds (coordsOf w'.1))

/-- The set `X` of shapes of `G` is the completion condition of a marked face: some `d`-polytope has a marked face of the type of `G` whose shapes, in all realizations, are exactly those in `X`. -/
def IsCompletionCondition {I : Type} {r : ℕ} (d : ℕ) (G : I → Fin r → ℝ) (X : Set (ShapeSpace G)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V), IsPolytope P ∧ (∀ w : Realization P, ∃ G' : Realization G, IsFaceWithShape G'.1 w.1 e) ∧
    {c | ∃ w : Realization P, ∃ G' : Realization G, classOf G' = c ∧ IsFaceWithShape G'.1 w.1 e} = X

/-- The realizations of a polytope form a semialgebraic set. -/
theorem realizations_semialgebraic {I : Type} [Finite I] {r : ℕ} {G : I → Fin r → ℝ} (hG : IsPolytope G) : PT4.Sa.SemiAlg {z : (Σ _ : Fin 1, I × Fin r) → ℝ | ∃ w : Realization G, ∀ i a, w.1 i a = z ⟨0, i, a⟩} := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨T, hT⟩ := PT4.GConv.exists_forest (PT4.GConv.graph G)
  obtain ⟨z0, hz⟩ := PT4.GConv.whole hG
  obtain ⟨Θ, -, -, -, -, -, W, hW, rW⟩ := PT4.GConv.classes hG hT hz
  have s1 := PT4.Sa.range_reg (ν := Σ _ : Fin 1, I × Fin r) (PT4.Sa.Basic.sa (PT4.GConv.NF_basic G T)) (fun y p => (W y).1 p.2.1 p.2.2) fun p => rW p.2.1 p.2.2
  convert PT4.Sa.sat_sa (J := Fin 1) (I := fun _ => I) (j := fun _ => r) s1 using 1
  ext z
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨_, ⟨Θ (PT4.G.cl w), rfl⟩, fun k => ?_⟩
    have e : PT4.G.cl (W (Θ (PT4.G.cl w))) = PT4.G.cl w := by rw [hW, Equiv.symm_apply_apply]
    have p : IsProjIso (W (Θ (PT4.G.cl w))).1 w.1 (Equiv.refl I) := Quotient.exact e
    have : (PT4.Sa.pts fun p => z ⟨k, p⟩) = w.1 := by
      rw [Subsingleton.elim k 0]; funext i a; exact (hw i a).symm
    show IsProjIso (W (Θ (PT4.G.cl w))).1 (PT4.Sa.pts fun p => z ⟨k, p⟩) (Equiv.refl I)
    rw [this]; exact p
  · rintro ⟨_, ⟨y, rfl⟩, h⟩
    have h : IsProjIso (W y).1 (PT4.Sa.pts fun p => z ⟨0, p⟩) (Equiv.refl I) := h 0
    have c := PT4.G.proj_comb h
    refine ⟨⟨_, PT4.GConv.proj_poly (W y).2.1 h, fun Z => ?_⟩, fun i a => rfl⟩
    exact ((W y).2.2 Z).trans ((c _).trans (by rw [show (Equiv.refl I) '' ((Equiv.refl I) '' Z) = (Equiv.refl I) '' Z by simp]; exact Iff.rfl))

/-- **1.8, completion conditions.** Let `d ≥ 4` and let `G` be a polytope of dimension less than `d`. A set `X` of shapes of `G` is the completion condition of a marked face of a `d`-polytope if and only if it is the set of the shapes at which one first-order formula
over the ordered field `ℝ`, with rational constants, in the coordinates of the face, holds, where the formula does not change under projective maps and holds for at least one realization. -/
theorem completion_conditions {d : ℕ} (hd : 4 ≤ d) {I : Type} [Finite I] {r : ℕ} (hr : r < d) {G : I → Fin r → ℝ} (hG : IsPolytope G) (X : Set (ShapeSpace G)) :
    IsCompletionCondition d G X ↔ ∃ φ : FieldFormula (I × Fin r), IsProjectivelyInvariant G φ ∧ (∃ w : Realization G, φ.Holds (coordsOf w.1)) ∧ X = {c | ∃ w : Realization G, classOf w = c ∧ φ.Holds (coordsOf w.1)} := by
  have key := Solution.corollary_1_4 d hd 1 (fun _ => I) (fun _ => r) (fun _ => G) (fun _ => hr) (fun _ => hG) {c | c 0 ∈ X}
  have a : IsCompletionCondition d G X ↔ (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ _ : Fin 1, I → V), IsPolytope P ∧ PairwiseDisjoint e ∧
        (∀ (w : Realization P) (_ : Fin 1), ∃ G' : Realization G, IsFaceWithShape G'.1 w.1 (e 0)) ∧
        {c : Fin 1 → ShapeSpace G | ∃ w : Realization P, ∀ j, ∃ G' : Realization G, classOf G' = c j ∧ IsFaceWithShape G'.1 w.1 (e j)} = {c | c 0 ∈ X}) := by
    constructor
    · rintro ⟨V, f, P, e, h1, h2, h3⟩
      refine ⟨V, f, P, fun _ => e, h1, fun i j h => absurd (Subsingleton.elim i j) h, fun w _ => h2 w, ?_⟩
      ext c
      rw [← h3]
      exact ⟨fun ⟨w, h⟩ => ⟨w, h 0⟩, fun ⟨w, h⟩ => ⟨w, fun j => by rw [Subsingleton.elim j 0]; exact h⟩⟩
    · rintro ⟨V, f, P, e, h1, -, h2, h3⟩
      refine ⟨V, f, P, e 0, h1, fun w => h2 w 0, ?_⟩
      ext c
      have := Set.ext_iff.1 h3 fun _ => c
      exact ⟨fun ⟨w, h⟩ => this.1 ⟨w, fun j => by rw [Subsingleton.elim j 0]; exact h⟩, fun h => (this.2 h).imp fun w q => q 0⟩
  have cong : ∀ {w w' : Realization G}, classOf w = classOf w' ↔ IsProjIso w.1 w'.1 (Equiv.refl I) := Solution.classOf_eq
  refine (a.trans ?_).trans ((show _ ↔ _ from key).trans ?_)
  · constructor
    · rintro ⟨V, f, P, e, h1, h2, h3, h4⟩; exact ⟨V, f, P, e, h1, h2, fun w j => by rw [Subsingleton.elim j 0]; exact h3 w 0, h4⟩
    · rintro ⟨V, f, P, e, h1, h2, h3, h4⟩; exact ⟨V, f, P, e, h1, h2, fun w _ => h3 w 0, h4⟩
  constructor
  · rintro ⟨⟨c, hc⟩, hs⟩
    -- pull the set back to the coordinates of one list
    have s2 : IsSemialgebraic {z : I × Fin r → ℝ | ∃ w : Realization G, classOf w ∈ X ∧ ∀ i a, w.1 i a = z (i, a)} := by
      refine (PL4S.semiAlgA_iff _).2 ?_
      convert ((PL4S.semiAlgA_iff _).1 hs).preimX (fun p : (Σ _ : Fin 1, I × Fin r) => p.2) using 1
      ext z
      exact ⟨fun ⟨w, h1, h2⟩ => ⟨fun _ => w, h1, fun _ => h2⟩, fun ⟨w, h1, h2⟩ => ⟨w 0, h1, fun i a => h2 0 i a⟩⟩
    obtain ⟨φ, hφ⟩ := (semialgebraic_iff_formula _).1 s2
    have H : ∀ w : Realization G, φ.Holds (coordsOf w.1) ↔ classOf w ∈ X := fun w => by
      rw [hφ]
      refine ⟨fun ⟨w', h1, h2⟩ => ?_, fun h => ⟨w, h, fun i a => rfl⟩⟩
      have : w' = w := Subtype.ext (funext fun i => funext fun a => h2 i a)
      rwa [← this]
    obtain ⟨w0, h0⟩ : ∃ w : Realization G, classOf w = c 0 := Quot.exists_rep (c 0)
    refine ⟨φ, fun w w' h => by rw [H, H, cong.2 h], ⟨w0, (H w0).2 (h0 ▸ hc)⟩, ?_⟩
    ext x
    refine ⟨fun hx => ?_, fun ⟨w, h, h'⟩ => h ▸ (H w).1 h'⟩
    obtain ⟨w, hw⟩ : ∃ w : Realization G, classOf w = x := Quot.exists_rep x
    exact ⟨w, hw, (H w).2 (hw ▸ hx)⟩
  · rintro ⟨φ, inv, ⟨w0, h0⟩, rfl⟩
    refine ⟨⟨fun _ => classOf w0, w0, rfl, h0⟩, (PL4S.semiAlgA_iff _).2 ?_⟩
    have s := (realizations_semialgebraic hG).inter ((formula_semialgebraic φ).preimX fun p : I × Fin r => (⟨0, p⟩ : Σ _ : Fin 1, I × Fin r))
    convert s using 1
    ext z
    constructor
    · rintro ⟨w, ⟨w', h1, h2⟩, h3⟩
      refine ⟨⟨w 0, h3 0⟩, ?_⟩
      have : (fun p : I × Fin r => z ⟨0, p⟩) = coordsOf (w 0).1 := funext fun p => (h3 0 p.1 p.2).symm
      show φ.Holds fun p : I × Fin r => z ⟨0, p⟩
      rw [this]; exact (inv w' (w 0) (cong.1 h1)).1 h2
    · rintro ⟨⟨w, h1⟩, h2⟩
      have : (fun p : I × Fin r => z ⟨0, p⟩) = coordsOf w.1 := funext fun p => (h1 p.1 p.2).symm
      have h2 : φ.Holds fun p : I × Fin r => z ⟨0, p⟩ := h2
      refine ⟨fun _ => w, ⟨w, rfl, by rwa [this] at h2⟩, fun j i a => by rw [Subsingleton.elim j 0]; exact h1 i a⟩

end MarkedFacets.Remarks
