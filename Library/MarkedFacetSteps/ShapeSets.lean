/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFaces.ShapeSets
public import Library.SemialgProj.Main
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
semiAlgA_iff. Let p be a polynomial with real algebraic coefficients c_1, .., c_n. Let q be the polynomial over Q with a new variable z_i for each coefficient. Then p(y) > 0 if and only if there is z with z_i = c_i for all i and q(y, z) > 0; each condition z_i = c_i is given by the minimal polynomial of c_i and two rational inequalities (`sa_pt`). The same holds for p(y) = 0, for finite intersections and for finite unions. The converse is clear, since rational numbers are algebraic.

corollary_sets. `semiAlgA_iff` changes the coefficients.

Definitions. `SemiAlgA`: Semialgebraic with real algebraic coefficients: a finite union of sets, each given by finitely many equations p = 0 and strict inequalities p > 0, p a polynomial with real algebraic coefficients. `up`: The polynomial over ℚ with one new variable for each coefficient of p. `cof`: The coefficients of p. `Lists`: The points of ℝ^n, n = the number of all coordinates, that are the lists of realizations with classes in X.

=== STATEMENTS
* one_poly : a set given by the sign of one polynomial with real algebraic coefficients is semialgebraic over ℚ
* semiAlgA_iff : A set that is semialgebraic with real algebraic coefficients is semialgebraic over Q, and conversely.
* corollary_sets : d >= 4, G_1, .., G_m polytopes of dimensions less than d, X a set of lists of classes. There is a d-polytope P with pairwise disjoint marked faces of the types of the G_j whose shapes, in all realizations of P, are together exactly the lists in X, if and only if X is not empty and the set of all lists of realizations with classes in X is semialgebraic, with real algebraic coefficients. Note: As printed. A list of realizations is one point of the space of all coordinates (j, i, a). `Apart e` : the marked lists are pairwise disjoint. `FaceAs G' w e` : e lists the vertices of a face of w that is projectively equivalent to G', vertex by vertex.
-/

/-! # Marked facet steps: shape sets

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open MvPolynomial Module

namespace PL4S

export PT4.G (Real)

open PT4.G PT4.Sa

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## Real algebraic coefficients -/
/-- semialgebraic with real algebraic coefficients: a finite union of sets, each given by finitely many equations p = 0 and strict inequalities p > 0, p a polynomial with real algebraic coefficients -/
def SemiAlgA {k : Type} (G : Set (k → ℝ)) : Prop := ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial k (algebraicClosure ℚ ℝ))), G = {y | ∃ i, (∀ p ∈ P i, aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < aeval y p}

/-- the polynomial over ℚ with one new variable for each coefficient of p -/
noncomputable def up {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) : MvPolynomial (k ⊕ p.support) ℚ := ∑ s : p.support, X (.inr s) * rename Sum.inl (monomial s.1 1)

/-- the coefficients of p -/
noncomputable def cof {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) : p.support → ℝ := fun s => (p.coeff s.1 : ℝ)

theorem up_ev {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) (y : k → ℝ) : aeval (Sum.elim y (cof p)) (up p) = (aeval y p : ℝ) := by
  have e : (aeval y p : ℝ) = ∑ s ∈ p.support, (p.coeff s : ℝ) * s.prod fun i n => y i ^ n := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aeval_monomial]; rfl
  rw [e, up, map_sum, ← Finset.sum_coe_sort p.support fun s => (p.coeff s : ℝ) * s.prod fun i n => y i ^ n]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, aeval_X, aeval_rename, aeval_monomial]
  simp [cof]

theorem sa_pt {ν : Type} (n : ν) {a : ℝ} (h : IsAlgebraic ℚ a) : SemiAlg {y : ν → ℝ | y n = a} := by
  obtain ⟨m, lo, hi, h1, h2, h3, h4⟩ := PT4.G.isolate h
  have e : ∀ (y : ν → ℝ) (f : Polynomial ℚ), MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X n : MvPolynomial ν ℚ) f) = Polynomial.aeval (y n) f := fun y f => by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  have := ((sa_zero (Polynomial.aeval (MvPolynomial.X n : MvPolynomial ν ℚ) m)).inter (sa_pos (MvPolynomial.X n - MvPolynomial.C lo))).inter (sa_pos (MvPolynomial.C hi - MvPolynomial.X n))
  convert this using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, e, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_pos]
  constructor
  · intro q; rw [q]; exact ⟨⟨h3, h1⟩, h2⟩
  · rintro ⟨⟨q1, q2⟩, q3⟩; exact h4 _ q2 q3 q1

/-- a set given by the sign of one polynomial with real algebraic coefficients is semialgebraic over ℚ -/
theorem one_poly {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) {R : ℝ → Prop} (h : ∀ q : MvPolynomial (k ⊕ p.support) ℚ, SemiAlg {z : k ⊕ p.support → ℝ | R (aeval z q)}) : SemiAlg {y : k → ℝ | R (aeval y p)} := by
  have h1 : SemiAlg ({z : k ⊕ p.support → ℝ | R (aeval z (up p))} ∩ ⋂ s : p.support, {z | z (.inr s) = cof p s}) :=
    (h _).inter (SemiAlg.iInter fun s => sa_pt _ (mem_algebraicClosure_iff.1 (p.coeff s.1).2))
  convert exists_sum _ h1 using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Sum.elim_inr]
  constructor
  · intro q; exact ⟨cof p, by rwa [up_ev], fun _ => rfl⟩
  · rintro ⟨z, q1, q2⟩
    obtain rfl : z = cof p := funext q2
    rwa [up_ev] at q1

theorem poly0 {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) : SemiAlg {y : k → ℝ | aeval y p = (0 : ℝ)} :=
  one_poly (R := fun t => t = 0) p fun q => sa_zero q

theorem polyP {k : Type} (p : MvPolynomial k (algebraicClosure ℚ ℝ)) : SemiAlg {y : k → ℝ | (0 : ℝ) < aeval y p} :=
  one_poly (R := fun t => 0 < t) p fun q => sa_pos q

theorem sa_iUnion {k κ : Type} [Finite κ] {S : κ → Set (k → ℝ)} (h : ∀ i, SemiAlg (S i)) : SemiAlg (⋃ i, S i) := by
  have := (SemiAlg.iInter fun i => (h i).compl).compl
  rwa [← Set.compl_iUnion, compl_compl] at this

theorem sa_ex {k κ : Type} [Finite κ] {S : κ → Set (k → ℝ)} (h : ∀ i, SemiAlg (S i)) : SemiAlg {y | ∃ i, y ∈ S i} := by
  have := sa_iUnion h
  convert this using 1
  ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]

theorem sa_all {k α : Type} (A : Finset α) {f : α → Set (k → ℝ)} (h : ∀ a, SemiAlg (f a)) : SemiAlg {y | ∀ a ∈ A, y ∈ f a} := by
  have := SemiAlg.iInter fun a : A => h a.1
  convert this using 1
  ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]

/-- A set that is semialgebraic with real algebraic coefficients is semialgebraic over Q, and conversely.
HAND PROOF. Let p be a polynomial with real algebraic coefficients c_1, .., c_n. Let q be the polynomial over Q with a new variable z_i for each coefficient. Then p(y) > 0 if and only if there is z with z_i = c_i for all i and q(y, z) > 0; each condition z_i = c_i is given by the minimal polynomial of c_i and two rational inequalities (`sa_pt`). The same holds for p(y) = 0, for finite intersections and for finite unions. The converse is clear, since rational numbers are algebraic.
SOURCE. -/
theorem semiAlgA_iff {k : Type} (G : Set (k → ℝ)) : SemiAlgA G ↔ SemiAlg G := by
  classical
  constructor
  · rintro ⟨m, P, Q, rfl⟩
    exact sa_ex fun i => SemiAlg.inter (sa_all (P i) (f := fun p => {y : k → ℝ | aeval y p = (0 : ℝ)}) fun p => poly0 p) (sa_all (Q i) (f := fun p => {y : k → ℝ | (0 : ℝ) < aeval y p}) fun p => polyP p)
  · rintro ⟨F, hF, hB, rfl⟩
    have := hF.fintype
    choose E P hEP using fun B : F => hB B.1 B.2
    let ε := Fintype.equivFin F
    let φ : MvPolynomial k ℚ → MvPolynomial k (algebraicClosure ℚ ℝ) := map (algebraMap ℚ _)
    have e : ∀ y q, (aeval y (φ q) : ℝ) = aeval y q := fun y q => aeval_map_algebraMap _ _ _
    refine ⟨Fintype.card F, fun i => (E (ε.symm i)).image φ, fun i => (P (ε.symm i)).image φ, ?_⟩
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Finset.forall_mem_image, e]
    constructor
    · rintro ⟨B, hB', hy⟩
      refine ⟨ε ⟨B, hB'⟩, ?_⟩
      rw [ε.symm_apply_apply]
      have := hEP ⟨B, hB'⟩
      dsimp only at this
      rw [this] at hy; exact hy
    · rintro ⟨i, hy⟩
      refine ⟨(ε.symm i).1, (ε.symm i).2, ?_⟩
      rw [hEP (ε.symm i)]; exact hy

/-! ## Corollary 1.4 -/
/-- the points of ℝ^n, n = the number of all coordinates, that are the lists of realizations with classes in X -/
def Lists {J : Type} {I : J → Type} {r : J → ℕ} {G : ∀ j, I j → Fin (r j) → ℝ} (X : Set (∀ j, Cls (G j))) : Set ((Σ j, I j × Fin (r j)) → ℝ) :=
  {z | ∃ w : ∀ j, Real (G j), (fun j => cl (w j)) ∈ X ∧ ∀ j i a, (w j).1 i a = z ⟨j, i, a⟩}

/-- In words: d >= 4, G_1, .., G_m polytopes of dimensions less than d, X a set of lists of classes. There is a d-polytope P with pairwise disjoint marked faces of the types of the G_j whose shapes, in all realizations of P, are together exactly the lists in X, if and only if X is not empty and the set of all lists of realizations with classes in X is semialgebraic, with real algebraic coefficients.
HAND PROOF. `semiAlgA_iff` changes the coefficients.
FIDELITY. As printed. A list of realizations is one point of the space of all coordinates (j, i, a). `Apart e` : the marked lists are pairwise disjoint. `FaceAs G' w e` : e lists the vertices of a face of w that is projectively equivalent to G', vertex by vertex. -/
theorem corollary_sets (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (hr : ∀ j, r j < d) (G : ∀ j, I j → Fin (r j) → ℝ) (hG : ∀ j, IsPolytope (G j)) (X : Set (∀ j, Cls (G j))) :
    (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ Apart e ∧ (∀ (w : Real P) j, ∃ G' : Real (G j), FaceAs G'.1 w.1 (e j)) ∧
      {c | ∃ w : Real P, ∀ j, ∃ G' : Real (G j), cl G' = c j ∧ FaceAs G'.1 w.1 (e j)} = X) ↔ X.Nonempty ∧ SemiAlgA (Lists X) := by
  have e : Lists X = PT4.Sa.FullL X := by
    ext z
    constructor
    · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, fun j => funext fun i => funext fun a => h2 j i a⟩
    · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, fun j i a => by rw [h2 j]; rfl⟩
  rw [semiAlgA_iff, e]
  exact (PT4.Cor.shape_sets d hd (Fin m) I r hr G hG X).1

end PL4S
