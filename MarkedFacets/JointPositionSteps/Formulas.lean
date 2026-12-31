/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SemialgProj.Main
public import MarkedFacets.JointPositionSteps.MatrixListPaths

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Sets that are given by formulas over the rational numbers are semialgebraic over ℚ.

The closure under quantifiers is the projection theorem of `Library/SemialgProj/Main.lean`. The segment condition says: for all t with 0 <= t <= 1 the determinants have the sign s_j and for all i /= j and all u > 0 the first columns are not equal up to the factor u. These are polynomial conditions with real variables t, u, so the quantifiers can be removed.

=== STATEMENTS
`Dq P`: the set { y | P y } is semialgebraic over Q. Closed under not, and, or, implication, finite 'for all', 'there is a real number' and 'there is a finite list of real numbers'. `Pol f`: f is a polynomial over Q in the coordinates. `dq_sg`: 'the segment from A(y) to B(y) lies in Wd s' is such a condition, for rational s and polynomial entries.

=== FIDELITY
"Semialgebraic over ℚ" is `PT4.Sa.SemiAlg`. No published theorem is a hypothesis.
-/

open Matrix MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.Jp
open PT4.Sa

variable {k j : Type}

/-- the property P defines a semialgebraic set over ℚ -/
def Dq (P : (k → ℝ) → Prop) : Prop := SemiAlg {y | P y}

theorem Dq.congr {P Q : (k → ℝ) → Prop} (h : Dq P) (e : ∀ y, Q y ↔ P y) : Dq Q := by
  have : {y | Q y} = {y | P y} := Set.ext e
  unfold Dq; rw [this]; exact h
theorem Dq.not {P : (k → ℝ) → Prop} (h : Dq P) : Dq fun y => ¬ P y := SemiAlg.compl h
theorem Dq.and {P Q : (k → ℝ) → Prop} (h : Dq P) (h' : Dq Q) : Dq fun y => P y ∧ Q y := SemiAlg.inter h h'
theorem Dq.or {P Q : (k → ℝ) → Prop} (h : Dq P) (h' : Dq Q) : Dq fun y => P y ∨ Q y := SemiAlg.union h h'
theorem Dq.imp {P Q : (k → ℝ) → Prop} (h : Dq P) (h' : Dq Q) : Dq fun y => P y → Q y := (h.not.or h').congr fun y => by tauto
theorem Dq.fin {ι : Type} [Finite ι] {P : ι → (k → ℝ) → Prop} (h : ∀ i, Dq (P i)) : Dq fun y => ∀ i, P i y := by
  have := SemiAlg.iInter h
  refine Dq.congr (P := fun y => y ∈ ⋂ i, {y | P i y}) this fun y => by simp
theorem Dq.triv (p : Prop) : Dq fun _ : k → ℝ => p := by
  by_cases h : p
  · exact Dq.congr (P := fun _ => True) (by simpa [Dq] using sa_univ) fun y => by simp [h]
  · exact Dq.congr (P := fun _ => False) (by simpa [Dq] using sa_empty) fun y => by simp [h]
theorem Dq.ex1 {P : (k → ℝ) → ℝ → Prop} (h : Dq fun z : Option k → ℝ => P (fun i => z (some i)) (z none)) : Dq fun y => ∃ t, P y t := exists_opt h
theorem Dq.all1 {P : (k → ℝ) → ℝ → Prop} (h : Dq fun z : Option k → ℝ => P (fun i => z (some i)) (z none)) : Dq fun y => ∀ t, P y t :=
  (Dq.ex1 (P := fun y t => ¬ P y t) h.not).not.congr fun y => by push Not; rfl
theorem Dq.ex {κ : Type} [Finite κ] {P : (k → ℝ) → (κ → ℝ) → Prop} (h : Dq fun z : k ⊕ κ → ℝ => P (fun i => z (.inl i)) fun i => z (.inr i)) : Dq fun y => ∃ t, P y t := exists_sum κ h

/-- a polynomial function over ℚ -/
def Pol (f : (k → ℝ) → ℝ) : Prop := ∃ p : MvPolynomial k ℚ, ∀ y, f y = aeval y p

theorem Pol.crd (i : k) : Pol fun y : k → ℝ => y i := ⟨X i, fun y => by simp⟩
theorem Pol.con (q : ℚ) : Pol fun _ : k → ℝ => (q : ℝ) := ⟨C q, fun y => by simp⟩
theorem Pol.add {f g : (k → ℝ) → ℝ} : Pol f → Pol g → Pol fun y => f y + g y := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, fun y => by beta_reduce; rw [map_add, hp, hq]⟩
theorem Pol.sub {f g : (k → ℝ) → ℝ} : Pol f → Pol g → Pol fun y => f y - g y := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p - q, fun y => by beta_reduce; rw [map_sub, hp, hq]⟩
theorem Pol.mul {f g : (k → ℝ) → ℝ} : Pol f → Pol g → Pol fun y => f y * g y := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, fun y => by beta_reduce; rw [map_mul, hp, hq]⟩
theorem Pol.sum {ι : Type} (s : Finset ι) {f : ι → (k → ℝ) → ℝ} (h : ∀ i, Pol (f i)) : Pol fun y => ∑ i ∈ s, f i y := by
  choose p hp using h; exact ⟨∑ i ∈ s, p i, fun y => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hp i y⟩
theorem Pol.prod {ι : Type} (s : Finset ι) {f : ι → (k → ℝ) → ℝ} (h : ∀ i, Pol (f i)) : Pol fun y => ∏ i ∈ s, f i y := by
  choose p hp using h; exact ⟨∏ i ∈ s, p i, fun y => by rw [map_prod]; exact Finset.prod_congr rfl fun i _ => hp i y⟩
theorem Pol.zero : Pol fun _ : k → ℝ => (0 : ℝ) := by simpa using Pol.con (k := k) 0
theorem Pol.one : Pol fun _ : k → ℝ => (1 : ℝ) := by simpa using Pol.con (k := k) 1
theorem Pol.sub' {f : (k → ℝ) → ℝ} (e : k → j) : Pol f → Pol fun z : j → ℝ => f fun i => z (e i) := fun ⟨p, hp⟩ => ⟨rename e p, fun z => by beta_reduce; rw [hp, aeval_rename]; rfl⟩
theorem Pol.det {n : ℕ} {M : (k → ℝ) → Matrix (Fin n) (Fin n) ℝ} (h : ∀ a b, Pol fun y => M y a b) : Pol fun y => (M y).det := by
  have : (fun y => (M y).det) = fun y => ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℚ) : ℝ) * ∏ i, M y (σ i) i := by
    funext y; rw [det_apply']; simp
  rw [this]
  exact Pol.sum _ fun σ => (Pol.con _).mul (Pol.prod _ fun i => h _ _)

theorem Dq.eq {f g : (k → ℝ) → ℝ} (hf : Pol f) (hg : Pol g) : Dq fun y => f y = g y := by
  obtain ⟨p, hp⟩ := hf.sub hg
  exact Dq.congr (P := fun y => aeval y p = 0) (sa_zero p) fun y => by rw [← hp, sub_eq_zero]
theorem Dq.lt {f g : (k → ℝ) → ℝ} (hf : Pol f) (hg : Pol g) : Dq fun y => f y < g y := by
  obtain ⟨p, hp⟩ := hg.sub hf
  exact Dq.congr (P := fun y => 0 < aeval y p) (sa_pos p) fun y => by rw [← hp, sub_pos]
theorem Dq.le {f g : (k → ℝ) → ℝ} (hf : Pol f) (hg : Pol g) : Dq fun y => f y ≤ g y := (Dq.lt hg hf).not.congr fun _ => not_lt.symm

/-- substitution of polynomials -/
theorem Dq.comp {S : Set (j → ℝ)} (h : SemiAlg S) {f : j → (k → ℝ) → ℝ} (hf : ∀ i, Pol (f i)) : Dq fun y => (fun i => f i y) ∈ S := by
  choose p hp using hf
  refine Dq.congr (P := fun y => (fun i => aeval y (p i)) ∈ S) (h.preim p) fun y => ?_
  rw [show (fun i => f i y) = fun i => aeval y (p i) from funext fun i => hp i y]

/-- "the segment from A to B lies in the space of the matrix lists" is a formula over ℚ -/
theorem dq_sg {D : ℕ} {J : Type} [Finite J] {s : J → ℚ} {A B : (k → ℝ) → J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ j a b, Pol fun y => A y j a b) (hB : ∀ j a b, Pol fun y => B y j a b) :
    Dq fun y => Sg (Wd fun j => (s j : ℝ)) (A y) (B y) := by
  have ent : ∀ i a b, Pol fun z : Option k → ℝ => ((1 - z none) • A (fun i => z (some i)) + z none • B (fun i => z (some i))) i a b := fun i a b =>
    ((Pol.one.sub (Pol.crd none)).mul ((hA i a b).sub' some)).add ((Pol.crd none).mul ((hB i a b).sub' some))
  unfold Sg
  refine Dq.all1 ((Dq.le Pol.zero (Pol.crd _)).imp ((Dq.le (Pol.crd _) Pol.one).imp ?_))
  refine (Dq.fin fun i => Dq.lt Pol.zero ((Pol.con (s i)).mul (Pol.det (ent i)))).and ?_
  refine Dq.fin fun i => Dq.fin fun l => (Dq.triv (i ≠ l)).imp ?_
  refine Dq.all1 (P := fun z u => 0 < u → (fun a => ((1 - z none) • A (fun i => z (some i)) + z none • B (fun i => z (some i))) i a 0) ≠ u • fun a => ((1 - z none) • A (fun i => z (some i)) + z none • B (fun i => z (some i))) l a 0) ((Dq.lt Pol.zero (Pol.crd _)).imp ?_)
  refine (Dq.fin fun a => Dq.eq ((ent i a 0).sub' some) ((Pol.crd none).mul ((ent l a 0).sub' some))).not.congr fun y => not_congr ?_
  exact funext_iff

end PT4.Jp
