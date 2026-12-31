/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.AllChoices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
directions. Let c_i - p = t (c_j - p) with t > 0. The form l_i gives -l_i(p) = t l_i(c_j) - t l_i(p), so (t - 1) l_i(p) = t l_i(c_j) > 0 and t > 1. The form l_j gives l_j(c_i) - l_j(p) = -t l_j(p), so (1 - t) l_j(p) = l_j(c_i) > 0 and t < 1. This is a contradiction. (The paper says the same with segments: one of the points is between p and the other one.)

choices_continuous. For each choice the four vectors M_j are independent and in ker sigma, because l_j is 0 on the last three and -l_j(p) < 0 on the first; so the matrices A_j exist and are unique, and Cramer's rule with the Gram matrix of M_{j0} shows that they are continuous (semialgebraic). They are in W_m by the proof of st:dir. Now let two choices be given. The forms l_j are unique up to positive factors, and the conditions on c_j, p do not depend on these factors; so let the l_j be the same. Move c_j and p along segments to the means of the scaled vertices (the conditions are convex for a fixed sigma); then move sigma along a segment to the other form and take the means at each time; then move the points along segments to those of the second choice. On this way the matrices stay in W_m. Last, change the corners: a chain of flags of the face list in which neighbours differ in one face). The new matrices are (1 + N_{j0})^{-1} A_j (1 + N_j), with 1 + N the block matrix. If H_j is a homotopy in W_m from a constant to A_j and R_j one from a constant to N_j, then (1 + R_{j0})^{-1} H_j (1 + R_j) is a homotopy in W_m from a constant to the new matrices: the factor on the right does not change the first column, and the factor on the left is one linear bijection for all j. For the last claim: the vectors M_j of the transported system are the images of the vectors M_j under the bijection.

choices_semialgebraic. That of `choices_continuous`: all moves are segments, sums, products and quotients of the given functions, so they are semialgebraic.

Definitions. `Chs`: The conditions of the paper on the choices at one point: forms l_j, a form sigma, points c_j and p. `mG`: The four vectors M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j), all vertices scaled to sigma = 1. Equation (eq:Mj). `cs`: The mean of the vertices of F_j on sigma = 1, for any form sigma. `ps`: The mean of these points. `Dat`: The choices for a family over S: the forms l_j, the form sigma, the points c_j and p, all depending on y, and one corner (a; b, c', d) for each facet, the same for all y. `Dat.M`: The list M_j(y) of the four vectors. `IsCh`: D is an admitted choice for the family g, and its functions of y are in the class F (F: the continuous functions, or the continuous semialgebraic functions). `IsOm`: A is the joint frame map of the family for the choice D: M_j(y) = M_{j0}(y) A_j(y). `up`: The 4 x 4 matrix 1 + P with the blocks 1 and P. `cm`: The 5 x 4 matrix with the given columns. `Trans`: The transported choice: T_y is applied to the points, the forms are composed with the inverse of T_y. `stdD`: The choice of the definition: sigma is the sum of the forms l_j, c_j the mean of the scaled vertices of F_j, p the mean of the c_j.

=== STATEMENTS
* dir_gen : The fact behind st:dir: it uses only the signs of the two forms
* directions : STEP st:dir. "Let p be any point with sigma(p) = 1 and l_i(p) > 0 for all i. Note: `ctr l g j` is c_j, `sgm l` is sigma. The lists are not empty, because each F_j spans a hyperplane. The condition sigma(p) = 1 is not used. No difference to the paper.
* Chs.seg : Convex combinations of the points c and p, for fixed forms
* Chs.forms : The conditions do not depend on the choice of the forms l_j: these are unique up to positive factors
* mG_ker : "The four vectors M_j are a basis of ker sigma": they are in ker sigma ...
* mG_li : ... and independent
* om_uniq : The joint frame map is unique
* om_W : The joint frame map is in W_m: 1 at j0, invertible, and the first columns have different directions
* om_ex : The joint frame map exists, with entries in the class
* null_move : a homotopy in W_m from A to A' can be put behind a homotopy from a constant to A
* null_fam : a family of choices over [0,1] x S that joins the choices D0 and D1
* move_pts : MOVE 1: other points c_j and p, for the same forms
* isCh_std : The mean points for a form sigma are an admitted choice
* move_sig : MOVE 2: another form sigma, with the mean points
* move_cor : MOVE 3: other corners. The new matrices are (1 + N_{j0})^{-1} A_j (1 + N_j), and N_j is joined to a constant
* choices_cls : ALL CHOICES, in a class of functions: if the joint frame map for one choice is joined to one constant, so is the joint frame map for each other choice
* trans_M : The vectors M_j of the transported system and choice are the images of the vectors M_j
* trans_om : So the joint frame map is the same
* trans_std : The forms l transported, with the choice of the paper (sigma = sum of the l_j, the means): it is the transported choice
* choices_continuous : STEP st:choices, continuous functions. "Whether Omega is homotopic to one constant does not depend on the choice of the forms l_j and of the corners. In the definition of M_j we may also take for sigma any continuous form that is positive on all F_i, and any continuous c_j and p with sigma(c_j) = sigma(p) = 1, l_j(c_j) = 0, l_i(c_j) > 0 for i ≠ j, and l_i(p) > 0 for all i. The same holds for semialgebraic homotopies if all choices are semialgebraic. Note: S is any topological space; the vectors and all choices are continuous in y; F_1, ..., F_m are 3-polytopes with fixed face lists; m >= 2. `IsOm D g j0 A` says that A is the joint frame map for the choice D, with the reference facet j0 (any facet; the paper: 1). (1): the choice of the definition is one of these choices, and each choice has exactly one joint frame map, it is continuous, and it has values in W_m. (2): for any two choices, one map is homotopic to one constant in W_m if and only if the other one is. (3): the map is the same for the transported system, for every choice, and the transport of the choice of the definition is the choice of the definition for the transported forms. DIFFERENCE. The order of the moves in the proof: the paper moves sigma first; for points c_j that are not in the cone over F_j the second form sigma can be negative at c_j, so here the points move first. The statement is that of the paper.
* choices_semialgebraic : STEP st:choices, semialgebraic functions: "The same holds for semialgebraic homotopies if all choices are semialgebraic." Note: S is a semialgebraic set (real algebraic coefficients); the vectors, the choices and the homotopies are continuous with semialgebraic graphs (`CsF S`, `CsG S`).
-/

/-! # Marked facet steps: joint choices

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace PL.M5

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Ari

open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)

section pt

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-! ## 1. Directions are different -/
/-- the fact behind st:dir: it uses only the signs of the two forms -/
theorem dir_gen {li lj ci cj p : EV 5} (h1 : li ⬝ᵥ ci = 0) (h2 : lj ⬝ᵥ cj = 0) (h3 : 0 < li ⬝ᵥ cj) (h4 : 0 < lj ⬝ᵥ ci) (h5 : 0 < li ⬝ᵥ p) (h6 : 0 < lj ⬝ᵥ p) {t : ℝ} (t0 : 0 < t) : ci - p ≠ t • (cj - p) := fun h => by
  have a1 := congrArg (li ⬝ᵥ ·) h
  have a2 := congrArg (lj ⬝ᵥ ·) h
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2] at a1 a2
  have t1 : 1 < t := by
    by_contra q; push Not at q
    have := mul_pos t0 h3; nlinarith
  nlinarith

/-- STEP st:dir. "Let p be any point with sigma(p) = 1 and l_i(p) > 0 for all i.
HAND PROOF. Let c_i - p = t (c_j - p) with t > 0. The form l_i gives -l_i(p) = t l_i(c_j) - t l_i(p), so (t - 1) l_i(p) = t l_i(c_j) > 0 and t > 1. The form l_j gives l_j(c_i) - l_j(p) = -t l_j(p), so (1 - t) l_j(p) = l_j(c_i) > 0 and t < 1.
This is a contradiction. (The paper says the same with segments: one of the points is between p and the other one.)
FIDELITY. `ctr l g j` is c_j, `sgm l` is sigma. The lists are not empty, because each F_j spans a hyperplane. The condition sigma(p) = 1 is not used. No difference to the paper. -/
theorem directions (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) {p : EV 5} (_ : sgm l ⬝ᵥ p = 1) (hp : ∀ i, 0 < l i ⬝ᵥ p) {i j : J} (ij : i ≠ j) {t : ℝ} (t0 : 0 < t) :
    ctr l g i - p ≠ t • (ctr l g j - p) := by
  have w := fun j => Classical.choice (fac_ne' (K j))
  exact dir_gen (PT4.JqE.ct_z P i) (PT4.JqE.ct_z P j) (PT4.JqE.ct_p J2 P ij (w j)) (PT4.JqE.ct_p J2 P ij.symm (w i)) (hp i) (hp j) t0

/-! ## 2. The choices at one point -/
/-- the conditions of the paper on the choices at one point: forms l_j, a form sigma, points c_j and p -/
structure Chs (g : ∀ j, V j → EV 5) (l : J → EV 5) (ρ : EV 5) (c : J → EV 5) (p : EV 5) : Prop where
  pos : PosM g l
  sg : ∀ j v, 0 < ρ ⬝ᵥ g j v
  c1 : ∀ j, ρ ⬝ᵥ c j = 1
  p1 : ρ ⬝ᵥ p = 1
  cz : ∀ j, l j ⬝ᵥ c j = 0
  cp : ∀ i j, i ≠ j → 0 < l i ⬝ᵥ c j
  pp : ∀ i, 0 < l i ⬝ᵥ p

/-- the four vectors M_j = (c_j - p, b_j - a_j, c'_j - a_j, d_j - a_j), all vertices scaled to sigma = 1. Equation (eq:Mj). -/
noncomputable def mG (ρ : EV 5) (c : J → EV 5) (p : EV 5) (g : ∀ j, V j → EV 5) (a b c' d : ∀ j, V j) (j : J) : Fin 4 → EV 5 := vecCons (c j - p) (frm ρ (g j) (a j) (b j) (c' j) (d j))

/-- the mean of the vertices of F_j on sigma = 1, for any form sigma -/
noncomputable def cs (ρ : EV 5) (g : ∀ j, V j → EV 5) (j : J) : EV 5 := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, nr ρ (g j) v

/-- the mean of these points -/
noncomputable def ps (ρ : EV 5) (g : ∀ j, V j → EV 5) : EV 5 := (Fintype.card J : ℝ)⁻¹ • ∑ j, cs ρ g j

theorem std_ch (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} {l : J → EV 5} {ρ : EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) (s : ∀ j v, 0 < ρ ⬝ᵥ g j v) : Chs g l ρ (cs ρ g) (ps ρ g) := by
  classical
  have ne := fun j => fac_ne' (K j)
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have k0 : ∀ j, (Fintype.card (V j) : ℝ) ≠ 0 := fun j => by have := ne j; exact_mod_cast Fintype.card_ne_zero
  have kJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  have c1 : ∀ j, ρ ⬝ᵥ cs ρ g j = 1 := fun j => by
    unfold cs; rw [dotProduct_smul, dotProduct_sum, Finset.sum_congr rfl fun v _ => nr_one (s j) v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ (k0 j)]
  have cz : ∀ j, l j ⬝ᵥ cs ρ g j = 0 := fun j => by
    unfold cs; rw [dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun v _ => by unfold nr; rw [dotProduct_smul, P.z, smul_zero], smul_zero]
  have cp : ∀ i j, i ≠ j → 0 < l i ⬝ᵥ cs ρ g j := fun i j h => by
    have := ne j
    unfold cs; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    refine mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) (Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty)
    unfold nr; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (s j v)) (P.p i j h v)
  refine ⟨P, s, c1, ?_, cz, cp, fun i => ?_⟩
  · unfold ps; rw [dotProduct_smul, dotProduct_sum, Finset.sum_congr rfl fun j _ => c1 j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ kJ]
  · obtain ⟨j, hj⟩ := exists_ne i
    unfold ps; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    refine mul_pos (inv_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card J))) (Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, cp i j hj.symm⟩)
    by_cases h : i = k
    · subst h; exact (cz i).ge
    · exact (cp i k h).le

/-- convex combinations of the points c and p, for fixed forms -/
theorem Chs.seg {g : ∀ j, V j → EV 5} {l : J → EV 5} {ρ p p' : EV 5} {c c' : J → EV 5} (h : Chs g l ρ c p) (h' : Chs g l ρ c' p') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Chs g l ρ (fun j => (1 - t) • c j + t • c' j) ((1 - t) • p + t • p') := by
  have cv : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - t) * x + t * y := fun {x y} hx hy => by
    rcases t0.eq_or_lt with rfl | h
    · simpa using hx
    · have := mul_pos h hy; have := mul_nonneg (sub_nonneg.2 t1) hx.le; linarith
  refine ⟨h.pos, h.sg, fun j => ?_, ?_, fun j => ?_, fun i j ij => ?_, fun i => ?_⟩ <;> simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  · rw [h.c1, h'.c1]; ring
  · rw [h.p1, h'.p1]; ring
  · rw [h.cz, h'.cz]; ring
  · exact cv (h.cp i j ij) (h'.cp i j ij)
  · exact cv (h.pp i) (h'.pp i)

/-- the conditions do not depend on the choice of the forms l_j: these are unique up to positive factors -/
theorem Chs.forms (J2 : 2 ≤ Fintype.card J) {g : ∀ j, V j → EV 5} (K : ∀ j, Fac3 (L j) (g j)) {l l' : J → EV 5} {ρ p : EV 5} {c : J → EV 5} (P : PosM g l) (h : Chs g l' ρ c p) : Chs g l ρ c p := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have key : ∀ j, ∃ β : ℝ, 0 < β ∧ ∀ z, l' j ⬝ᵥ z = β * (l j ⬝ᵥ z) := fun j => by
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨v1⟩ := fac_ne' (K i)
    obtain ⟨β, hb⟩ := PT4.Jk.dot_mult (K j) (⟨P.p i j hi, P.z j, P.z i, P.p j i hi.symm⟩ : Pos2 (g j) (g i) (l i) (l j)) v1 (n := l' j) (h.pos.z j)
    have a := h.pos.p j i hi.symm v1
    rw [hb] at a
    exact ⟨β, (pos_iff_pos_of_mul_pos a).2 (P.p j i hi.symm v1), hb⟩
  choose β b0 hb using key
  refine ⟨P, h.sg, h.c1, h.p1, fun j => ?_, fun i j ij => ?_, fun i => ?_⟩
  · have := h.cz j; rw [hb] at this; exact (mul_eq_zero.1 this).resolve_left (b0 j).ne'
  · have := h.cp i j ij; rw [hb] at this; exact (pos_iff_pos_of_mul_pos this).1 (b0 i)
  · have := h.pp i; rw [hb] at this; exact (pos_iff_pos_of_mul_pos this).1 (b0 i)

/-- "The four vectors M_j are a basis of ker sigma": they are in ker sigma ... -/
theorem mG_ker {g : ∀ j, V j → EV 5} {l : J → EV 5} {ρ p : EV 5} {c : J → EV 5} (h : Chs g l ρ c p) (a b c' d : ∀ j, V j) (j : J) (n : Fin 4) : ρ ⬝ᵥ mG ρ c p g a b c' d j n = 0 := by
  refine Fin.cases ?_ (fun n => ?_) n
  · show ρ ⬝ᵥ (c j - p) = 0; rw [dotProduct_sub, h.c1, h.p1, sub_self]
  · show ρ ⬝ᵥ frm ρ (g j) _ _ _ _ n = 0
    fin_cases n <;> simp [PT4.Jl.frm, dotProduct_sub, nr_one (h.sg j)]

/-- ... and independent -/
theorem mG_li {g : ∀ j, V j → EV 5} (K : ∀ j, Fac3 (L j) (g j)) {l : J → EV 5} {ρ p : EV 5} {c : J → EV 5} (h : Chs g l ρ c p) {a b c' d : ∀ j, V j} {j : J} {B B' : Ft (L j)}
    (C : Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') : LinearIndependent ℝ (mG ρ c p g a b c' d j) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz
  rw [Fin.sum_univ_succ] at hz
  have f0 : ∀ n : Fin 3, l j ⬝ᵥ mG ρ c p g a b c' d j n.succ = 0 := fun n => by
    show l j ⬝ᵥ frm ρ (g j) _ _ _ _ n = 0
    fin_cases n <;> simp [PT4.Jl.frm, dotProduct_sub, nr, h.pos.z]
  have z0 : z 0 = 0 := by
    have := congrArg (l j ⬝ᵥ ·) hz
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, f0, mul_zero, Finset.sum_const_zero, add_zero, dotProduct_zero, smul_eq_mul] at this
    rw [show mG ρ c p g a b c' d j 0 = c j - p from rfl, dotProduct_sub, h.cz, zero_sub] at this
    exact (mul_eq_zero.1 this).resolve_right (neg_ne_zero.2 (h.pp j).ne')
  rw [z0, zero_smul, zero_add] at hz
  exact Fin.cases z0 (Fintype.linearIndependent_iff.1 (PT4.Jl.frm_li (K j) (h.sg j) C) (fun n => z n.succ) hz)

end pt

/-! ## 3. Families of choices -/
/-- the choices for a family over S: the forms l_j, the form sigma, the points c_j and p, all depending on y, and one corner (a; b, c', d) for each facet, the same for all y -/
structure Dat (S J : Type) (V : J → Type) where
  l : J → S → EV 5
  ρ : S → EV 5
  c : J → S → EV 5
  p : S → EV 5
  a : ∀ j, V j
  b : ∀ j, V j
  c' : ∀ j, V j
  d : ∀ j, V j

section fam

variable {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- the list M_j(y) of the four vectors -/
noncomputable def Dat.M (D : Dat S J V) (g : S → ∀ j, V j → EV 5) (y : S) (j : J) : Fin 4 → EV 5 := mG (D.ρ y) (fun j => D.c j y) (D.p y) (g y) D.a D.b D.c' D.d j

/-- D is an admitted choice for the family g, and its functions of y are in the class F (F: the continuous functions, or the continuous semialgebraic functions) -/
structure IsCh (F : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) (D : Dat S J V) : Prop where
  lF : ∀ j i, (fun y => D.l j y i) ∈ F
  sF : ∀ i, (fun y => D.ρ y i) ∈ F
  cF : ∀ j i, (fun y => D.c j y i) ∈ F
  pF : ∀ i, (fun y => D.p y i) ∈ F
  ch : ∀ y, Chs (g y) (fun j => D.l j y) (D.ρ y) (fun j => D.c j y) (D.p y)
  cor : ∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (D.a j) (D.b j) (D.c' j) (D.d j) B B'

/-- A is the joint frame map of the family for the choice D: M_j(y) = M_{j0}(y) A_j(y) -/
def IsOm (D : Dat S J V) (g : S → ∀ j, V j → EV 5) (j0 : J) (A : J → S → M4) : Prop := ∀ y j n, D.M g y j n = ∑ i, A j y i n • D.M g y j0 i

variable {g : S → ∀ j, V j → EV 5} {D : Dat S J V} {j0 : J} {A A' : J → S → M4} {F : Set (S → ℝ)}

/-- the joint frame map is unique -/
theorem om_uniq (K : ∀ y j, Fac3 (L j) (g y j)) (h : IsCh F L g D) (e : IsOm D g j0 A) (e' : IsOm D g j0 A') : A = A' := by
  funext j y; ext i n
  obtain ⟨B, B', C⟩ := h.cor j0
  have := Fintype.linearIndependent_iff.1 (mG_li (K y) (h.ch y) C) (fun i => A j y i n - A' j y i n) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((e y j n).symm.trans (e' y j n))) i
  exact sub_eq_zero.1 this

/-- the joint frame map is in W_m: 1 at j0, invertible, and the first columns have different directions -/
theorem om_W (K : ∀ y j, Fac3 (L j) (g y j)) (h : IsCh F L g D) (e : IsOm D g j0 A) (y : S) :
    A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0 := by
  classical
  refine ⟨?_, fun j q => ?_, fun i j ij t t0 q => ?_⟩
  · ext i n
    obtain ⟨B, B', C⟩ := h.cor j0
    have := Fintype.linearIndependent_iff.1 (mG_li (K y) (h.ch y) C) (fun i => A j0 y i n - (1 : M4) i n) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      refine sub_eq_zero.2 ((e y j0 n).symm.trans ?_)
      rw [Finset.sum_eq_single n (fun i _ q => by rw [one_apply_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ _) q), one_apply_eq, one_smul]; rfl) i
    exact sub_eq_zero.1 this
  · obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    obtain ⟨B, B', C⟩ := h.cor j
    refine v0 (funext (Fintype.linearIndependent_iff.1 (mG_li (K y) (h.ch y) C) v ?_))
    rw [Finset.sum_congr rfl fun n _ => by rw [show mG _ _ _ _ _ _ _ _ j n = _ from e y j n, Finset.smul_sum], Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hv i
    simp only [smul_smul]
    rw [← Finset.sum_smul, show ∑ n, v n * A j y i n = 0 from (Finset.sum_congr rfl fun n _ => mul_comm _ _).trans this, zero_smul]
  · have H := h.ch y
    refine dir_gen (H.cz i) (H.cz j) (H.cp i j ij) (H.cp j i ij.symm) (H.pp i) (H.pp j) t0 ?_
    have h1 := e y i 0; have h2 := e y j 0
    rw [show D.c i y - D.p y = _ from h1, show D.c j y - D.p y = _ from h2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [show A i y k 0 = t * A j y k 0 from congrFun q k, mul_smul]

theorem inv_F (hF : FunCls F) {U : S → M4} (h : ∀ i j, (fun x => U x i j) ∈ F) (h0 : ∀ x, (U x).det ≠ 0) (i j : Fin 4) : (fun x => (U x)⁻¹ i j) ∈ F := by
  refine mem_congr (hF.mul _ (hF.inv _ (cls_det hF h) h0) _ (cls_adj hF h i j)) fun x => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

theorem nr_F (hF : FunCls F) {ρ : S → EV 5} (hs : ∀ i, (fun y => ρ y i) ∈ F) {j : J} (hg : ∀ v i, (fun y => g y j v i) ∈ F) (s : ∀ y v, 0 < ρ y ⬝ᵥ g y j v) (v : V j) (i : Fin 5) : (fun y => nr (ρ y) (g y j) v i) ∈ F :=
  hF.mul _ (hF.inv _ (cls_dot hF hs (hg v)) fun y => (s y v).ne') _ (hg v i)

/-- the joint frame map exists, with entries in the class -/
theorem om_ex (hF : FunCls F) (gr : ∀ j v i, (fun y => g y j v i) ∈ F) (K : ∀ y j, Fac3 (L j) (g y j)) (h : IsCh F L g D) (j0 : J) : ∃ A : J → S → M4, IsOm D g j0 A ∧ ∀ j i n, (fun y => A j y i n) ∈ F := by
  have n1 : ∀ j v i, (fun y => nr (D.ρ y) (g y j) v i) ∈ F := fun j v i => nr_F hF h.sF (gr j) (fun y v => (h.ch y).sg j v) v i
  have Mc : ∀ j n i, (fun y => D.M g y j n i) ∈ F := fun j n i => by
    refine Fin.cases (cls_sub hF (h.cF j i) (h.pF i)) (fun n => ?_) n
    show (fun y => frm (D.ρ y) (g y j) _ _ _ _ n i) ∈ F
    fin_cases n
    exacts [cls_sub hF (n1 j _ i) (n1 j _ i), cls_sub hF (n1 j _ i) (n1 j _ i), cls_sub hF (n1 j _ i) (n1 j _ i)]
  obtain ⟨B, B', C⟩ := h.cor j0
  have li := fun y => mG_li (K y) (h.ch y) C
  have s0 : ∀ y, D.ρ y ≠ 0 := fun y q => by
    have := (h.ch y).p1; rw [q, zero_dotProduct] at this; exact zero_ne_one this
  refine ⟨fun j y => PT4.JqE.cf (D.M g y j0) (D.M g y j), fun y j n => PT4.JqE.cf_rel (li y) (PT4.JqE.sp_ker (li y) (s0 y) (mG_ker (h.ch y) _ _ _ _ j0) (mG_ker (h.ch y) _ _ _ _ j n)), fun j i n => ?_⟩
  have G1 := inv_F hF (U := fun y => (of fun i k => D.M g y j0 i ⬝ᵥ D.M g y j0 k : M4)) (fun i k => cls_dot hF (Mc j0 i) (Mc j0 k)) fun y => PT4.JqE.gram_det (li y)
  refine mem_congr (cls_sum hF Finset.univ (fun k y => (of fun i k => D.M g y j0 i ⬝ᵥ D.M g y j0 k : M4)⁻¹ i k * (D.M g y j0 k ⬝ᵥ D.M g y j n)) fun k _ => hF.mul _ (G1 i k) _ (cls_dot hF (Mc j0 k) (Mc j n))) fun y => ?_
  exact (Matrix.mul_apply).symm

end fam

section moves

variable {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {G : Set (I × S → ℝ)} {g : S → ∀ j, V j → EV 5} {j0 : J} {A A' : J → S → M4}

/-- a homotopy in W_m from A to A' can be put behind a homotopy from a constant to A -/
theorem null_move (hG : KCls G) {H : J → I × S → M4} (h1 : ∀ j a b, (fun x => H j x a b) ∈ G) (h2 : ∀ j x, (H j x).det ≠ 0) (h3 : ∀ x, H j0 x = 1)
    (h4 : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) (h5 : ∀ j y, H j (0, y) = A j y) (h6 : ∀ j y, H j (1, y) = A' j y) (N : NullW j0 G A) : NullW j0 G A' := by
  obtain ⟨K, R, a1, a2, a3, a4, a5, a6⟩ := N
  let T : J → I × S → M4 := fun j z => R j (ph0 z.1, z.2) + H j (ph1 z.1, z.2) - R j (1, z.2)
  have key : ∀ z : I × S, (∀ i, T i z = R i (ph0 z.1, z.2)) ∨ ∀ i, T i z = H i (ph1 z.1, z.2) := fun z => by
    rcases ph_or z.1 with h | h
    · left; intro i; show R i _ + H i _ - R i _ = _; rw [h, h5, a6, add_sub_cancel_right]
    · right; intro i; show R i _ + H i _ - R i _ = _; rw [h, add_sub_cancel_left]
  refine ⟨K, T, fun j a b => cls_sub hG.cls (hG.cls.add _ (hG.r0 _ (a1 j a b)) _ (hG.r1 _ (h1 j a b))) (hG.toHCls.a1 (a1 j a b)), fun j z => ?_, fun z => ?_, fun z i j ij t t0 => ?_, fun j y => ?_, fun j y => ?_⟩
  · rcases key z with h | h <;> rw [h]; exacts [a2 _ _, h2 _ _]
  · rcases key z with h | h <;> rw [h]; exacts [a3 _, h3 _]
  · rcases key z with h | h <;> rw [h, h]; exacts [a4 _ i j ij t t0, h4 _ i j ij t t0]
  · show R j (ph0 0, y) + H j (ph1 0, y) - R j (1, y) = _; rw [ph0_0, ph1_0, h5, a6, a5, add_sub_cancel_right]
  · show R j (ph0 1, y) + H j (ph1 1, y) - R j (1, y) = _; rw [ph0_1, ph1_1, h6, add_sub_cancel_left]

set_option maxHeartbeats 1000000 in
/-- a family of choices over [0,1] x S that joins the choices D0 and D1 -/
theorem null_fam (hG : KCls G) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {E : Dat (I × S) J V} (h : IsCh G L (fun z => g z.2) E) {D0 D1 : Dat S J V} {F0 F1 : Set (S → ℝ)} (c0 : IsCh F0 L g D0) (c1 : IsCh F1 L g D1)
    (e0 : ∀ y, E.M (fun z => g z.2) (0, y) = D0.M g y) (e1 : ∀ y, E.M (fun z => g z.2) (1, y) = D1.M g y) (a : IsOm D0 g j0 A) (a' : IsOm D1 g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  have gG : ∀ j v i, (fun z : I × S => g z.2 j v i) ∈ G := gr
  have KG : ∀ (z : I × S) j, Fac3 (L j) (g z.2 j) := fun z => K z.2
  obtain ⟨H, h1, h2⟩ := om_ex hG.cls (g := fun z : I × S => g z.2) gG KG h j0
  have w := om_W (g := fun z : I × S => g z.2) KG h h1
  have p0 : IsOm D0 g j0 fun j y => H j (0, y) := fun y j n => by
    have := h1 (0, y) j n
    rw [e0] at this; exact this
  have p1 : IsOm D1 g j0 fun j y => H j (1, y) := fun y j n => by
    have := h1 (1, y) j n
    rw [e1] at this; exact this
  have q0 := om_uniq K c0 p0 a
  have q1 := om_uniq K c1 p1 a'
  exact null_move hG h2 (fun j x => (w x).2.1 j) (fun x => (w x).1) (fun x => (w x).2.2) (fun j y => congrFun (congrFun q0 j) y) (fun j y => congrFun (congrFun q1 j) y) N

/-- MOVE 1: other points c_j and p, for the same forms -/
theorem move_pts (hG : KCls G) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D : Dat S J V} {c2 : J → S → EV 5} {p2 : S → EV 5} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g { D with c := c2, p := p2 })
    (a : IsOm D g j0 A) (a' : IsOm { D with c := c2, p := p2 } g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  have sg : ∀ {u v : S → ℝ}, u ∈ bc G → v ∈ bc G → (fun z : I × S => (1 - (z.1 : ℝ)) * u z.2 + z.1 * v z.2) ∈ G := fun hu hv =>
    hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (cls_one hG.cls) hG.tm) _ hu) _ (hG.cls.mul _ hG.tm _ hv)
  refine null_fam hG gr K (E := ⟨fun j z => D.l j z.2, fun z => D.ρ z.2, fun j z => (1 - (z.1 : ℝ)) • D.c j z.2 + (z.1 : ℝ) • c2 j z.2, fun z => (1 - (z.1 : ℝ)) • D.p z.2 + (z.1 : ℝ) • p2 z.2, D.a, D.b, D.c', D.d⟩)
    ⟨h.lF, h.sF, fun j i => sg (h.cF j i) (h'.cF j i), fun i => sg (h.pF i) (h'.pF i), fun z => (h.ch z.2).seg (h'.ch z.2) z.1.2.1 z.1.2.2, h.cor⟩ h h' (fun y => ?_) (fun y => ?_) a a' N
  · funext j; simp only [Dat.M, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · funext j; simp only [Dat.M, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]

theorem cs_F {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {ρ : X → EV 5} {g : X → ∀ j, V j → EV 5} (hs : ∀ i, (fun y => ρ y i) ∈ F) (gr : ∀ j v i, (fun y => g y j v i) ∈ F) (s : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v) :
    (∀ j i, (fun y => cs (ρ y) (g y) j i) ∈ F) ∧ ∀ i, (fun y => ps (ρ y) (g y) i) ∈ F := by
  have k : ∀ n : ℕ, (fun _ : X => (n : ℝ)⁻¹) ∈ F := fun n => hF.con _ (IsAlgebraic.inv (isAlgebraic_natCast n))
  have c : ∀ j i, (fun y => cs (ρ y) (g y) j i) ∈ F := fun j i => by
    refine mem_congr (hF.mul _ (k (Fintype.card (V j))) _ (cls_sum hF Finset.univ (fun v y => nr (ρ y) (g y j) v i) fun v _ => nr_F hF hs (gr j) (fun y => s y j) v i)) fun y => ?_
    unfold cs; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine ⟨c, fun i => mem_congr (hF.mul _ (k (Fintype.card J)) _ (cls_sum hF Finset.univ (fun j y => cs (ρ y) (g y) j i) fun j _ => c j i)) fun y => ?_⟩
  unfold ps; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- the mean points for a form sigma are an admitted choice -/
theorem isCh_std {F : Set (S → ℝ)} (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v i, (fun y => g y j v i) ∈ F) (K : ∀ y j, Fac3 (L j) (g y j)) {l : J → S → EV 5} {ρ : S → EV 5} (lF : ∀ j i, (fun y => l j y i) ∈ F) (sF : ∀ i, (fun y => ρ y i) ∈ F)
    (P : ∀ y, PosM (g y) fun j => l j y) (s : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v) {a b c' d : ∀ j, V j} (C : ∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') :
    IsCh F L g ⟨l, ρ, fun j y => cs (ρ y) (g y) j, fun y => ps (ρ y) (g y), a, b, c', d⟩ :=
  ⟨lF, sF, (cs_F hF sF gr s).1, (cs_F hF sF gr s).2, fun y => std_ch J2 (K y) (P y) (s y), C⟩

/-- MOVE 2: another form sigma, with the mean points -/
theorem move_sig (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {l : J → S → EV 5} {ρ ρ' : S → EV 5} (lF : ∀ j i, (fun y => l j y i) ∈ bc G) (sF : ∀ i, (fun y => ρ y i) ∈ bc G) (sF' : ∀ i, (fun y => ρ' y i) ∈ bc G)
    (P : ∀ y, PosM (g y) fun j => l j y) (s : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v) (s' : ∀ y j v, 0 < ρ' y ⬝ᵥ g y j v) {a b c' d : ∀ j, V j} (C : ∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B')
    (o : IsOm ⟨l, ρ, fun j y => cs (ρ y) (g y) j, fun y => ps (ρ y) (g y), a, b, c', d⟩ g j0 A) (o' : IsOm ⟨l, ρ', fun j y => cs (ρ' y) (g y) j, fun y => ps (ρ' y) (g y), a, b, c', d⟩ g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  let τ : I × S → EV 5 := fun z => (1 - (z.1 : ℝ)) • ρ z.2 + (z.1 : ℝ) • ρ' z.2
  have τF : ∀ i, (fun z => τ z i) ∈ G := fun i =>
    hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (cls_one hG.cls) hG.tm) _ (sF i)) _ (hG.cls.mul _ hG.tm _ (sF' i))
  have τ0 : ∀ z j v, 0 < τ z ⬝ᵥ g z.2 j v := fun z j v => by
    show 0 < ((1 - (z.1 : ℝ)) • ρ z.2 + (z.1 : ℝ) • ρ' z.2) ⬝ᵥ g z.2 j v
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := s z.2 j v; have h2 := s' z.2 j v
    rcases z.1.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using h1
    · have := mul_pos h h2; have := mul_nonneg (sub_nonneg.2 z.1.2.2) h1.le; linarith
  refine null_fam hG gr K (E := ⟨fun j z => l j z.2, τ, fun j z => cs (τ z) (g z.2) j, fun z => ps (τ z) (g z.2), a, b, c', d⟩) (isCh_std hG.cls J2 (g := fun z : I × S => g z.2) (fun j v i => gr j v i) (fun z => K z.2) lF τF (fun z => P z.2) τ0 C)
    (isCh_std hG.bc J2 gr K lF sF P s C) (isCh_std hG.bc J2 gr K lF sF' P s' C) (fun y => ?_) (fun y => ?_) o o' N
  · have e : τ (0, y) = ρ y := by simp [τ]
    funext j; simp only [Dat.M, e]
  · have e : τ (1, y) = ρ' y := by simp [τ]
    funext j; simp only [Dat.M, e]

/-- the 4 x 4 matrix 1 + P with the blocks 1 and P -/
def up (P : M3) : M4 := !![1, 0, 0, 0; 0, P 0 0, P 0 1, P 0 2; 0, P 1 0, P 1 1, P 1 2; 0, P 2 0, P 2 1, P 2 2]

theorem up_det (P : M3) : (up P).det = P.det := by
  simp [up, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem up_col (P : M3) (M : M4) (k : Fin 4) : (M * up P) k 0 = M k 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, up]

theorem up_F {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {P : X → M3} (h : ∀ i j, (fun x => P x i j) ∈ F) (i j : Fin 4) : (fun x => up (P x) i j) ∈ F := by
  have o := cls_one hF; have z := cls_zero hF
  fin_cases i <;> fin_cases j
  exacts [o, z, z, z, z, h 0 0, h 0 1, h 0 2, z, h 1 0, h 1 1, h 1 2, z, h 2 0, h 2 1, h 2 2]

/-- the 5 x 4 matrix with the given columns -/
def cm (w : Fin 4 → EV 5) : Matrix (Fin 5) (Fin 4) ℝ := (Matrix.of w)ᵀ

theorem cm_rel {w w' : Fin 4 → EV 5} {B : M4} : (∀ n, w' n = ∑ i, B i n • w i) ↔ cm w' = cm w * B := by
  constructor
  · intro h; ext a n
    show w' n a = _
    rw [h, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro h n; funext a
    have := congrFun (congrFun h a) n
    rw [Matrix.mul_apply] at this
    rw [Finset.sum_apply]
    exact this.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- MOVE 3: other corners. The new matrices are (1 + N_{j0})^{-1} A_j (1 + N_j), and N_j is joined to a constant -/
theorem move_cor (hG : KCls G) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D : Dat S J V} {a2 b2 c2 d2 : ∀ j, V j} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g { D with a := a2, b := b2, c' := c2, d := d2 })
    (o : IsOm D g j0 A) (o' : IsOm { D with a := a2, b := b2, c' := c2, d := d2 } g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  rcases isEmpty_or_nonempty S with hS | hS
  · rwa [show A' = A from funext fun j => funext fun y => hS.elim y]
  have hc : HC (bc G) G := ⟨hG.bc, hG.cls, fun _ q => q, hG.tm⟩
  have sm : ∀ j, ∃ s : ℝ, ∃ (P : S → M3) (R : I × S → M3), (∀ i k, (fun x => R x i k) ∈ G) ∧ (∀ x, (R x).det ≠ 0) ∧ (∀ y, R (0, y) = Js s) ∧ (∀ y, R (1, y) = P y) ∧
      ∀ y k, frm (D.ρ y) (g y j) (a2 j) (b2 j) (c2 j) (d2 j) k = ∑ i, P y i k • frm (D.ρ y) (g y j) (D.a j) (D.b j) (D.c' j) (D.d j) i := fun j => by
    obtain ⟨B1, B2, C⟩ := h.cor j
    obtain ⟨B3, B4, C'⟩ := h'.cor j
    obtain ⟨s, -, P, ⟨R, r1, r2, r3, r4⟩, e⟩ := cor_sim hc (g := fun y => g y j) (l := D.ρ) (fun v i => gr j v i) h.sF (fun y => K y j) (fun y v => (h.ch y).sg j v) C C'
    exact ⟨s, P, R, r1, r2, r3, r4, e⟩
  choose s P R r1 r2 r3 r4 e using sm
  obtain ⟨Kc, H, a1, a2', a3, a4, a5, a6⟩ := N
  have u0 : ∀ j x, (up (R j x)).det ≠ 0 := fun j x => by rw [up_det]; exact r2 j x
  have uu : ∀ j x, up (R j x) * (up (R j x))⁻¹ = 1 := fun j x => mul_nonsing_inv _ (u0 j x).isUnit
  have rel : ∀ j y, cm (Dat.M { D with a := a2, b := b2, c' := c2, d := d2 } g y j) = cm (D.M g y j) * up (P j y) := fun j y => cm_rel.1 fun n => by
    refine Fin.cases ?_ (fun k => ?_) n
    · rw [Fin.sum_univ_four]; simp [up]; rfl
    · refine (e j y k).trans ?_
      rw [Fin.sum_univ_succ (n := 3)]
      have : up (P j y) 0 k.succ = 0 := by fin_cases k <;> rfl
      rw [this, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : up (P j y) i.succ k.succ = P j y i k := by fin_cases i <;> fin_cases k <;> rfl
      rw [this]; rfl
  have eA : A' = fun j y => (up (P j0 y))⁻¹ * A j y * up (P j y) := by
    refine om_uniq K h' o' fun y j => cm_rel.2 ?_
    have r := cm_rel.1 (o y j)
    rw [rel, rel, r]
    have := uu j0 (1, y)
    rw [r4] at this
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (up (P j0 y)), this, Matrix.one_mul]
  refine ⟨fun j => (up (Js (s j0)))⁻¹ * Kc j * up (Js (s j)), fun j x => (up (R j0 x))⁻¹ * H j x * up (R j x), fun j a b => ?_, fun j x => ?_, fun x => ?_, fun x i j ij t t0 q => ?_, fun j y => ?_, fun j y => ?_⟩
  · have I1 := inv_F hG.cls (U := fun x => up (R j0 x)) (up_F hG.cls (r1 j0)) (u0 j0)
    have m1 : ∀ a b, (fun x => ((up (R j0 x))⁻¹ * H j x) a b) ∈ G := fun a b => mem_congr (cls_sum hG.cls Finset.univ (fun k x => (up (R j0 x))⁻¹ a k * H j x k b) fun k _ => hG.cls.mul _ (I1 a k) _ (a1 j k b)) fun x => (Matrix.mul_apply).symm
    exact mem_congr (cls_sum hG.cls Finset.univ (fun k x => ((up (R j0 x))⁻¹ * H j x) a k * up (R j x) k b) fun k _ => hG.cls.mul _ (m1 a k) _ (up_F hG.cls (r1 j) k b)) fun x => (Matrix.mul_apply).symm
  · rw [Matrix.det_mul, Matrix.det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (u0 j0 x)) (a2' j x)) (u0 j x)
  · show (up (R j0 x))⁻¹ * H j0 x * up (R j0 x) = 1
    rw [a3, Matrix.mul_one]; exact nonsing_inv_mul _ (u0 j0 x).isUnit
  · refine a4 x i j ij t t0 ?_
    have q1 : (up (R j0 x))⁻¹ *ᵥ (fun a => H i x a 0) = (up (R j0 x))⁻¹ *ᵥ (t • fun a => H j x a 0) := by
      rw [mulVec_smul]
      funext k
      have := congrFun q k
      change ((up (R j0 x))⁻¹ * H i x * up (R i x)) k 0 = t * ((up (R j0 x))⁻¹ * H j x * up (R j x)) k 0 at this
      rw [up_col, up_col] at this
      exact this
    have := congrArg (up (R j0 x) *ᵥ ·) q1
    simpa only [mulVec_mulVec, uu, one_mulVec] using this
  · simp only [r3, a5]
  · rw [eA]; simp only [r4, a6]

/-- ALL CHOICES, in a class of functions: if the joint frame map for one choice is joined to one constant, so is the joint frame map for each other choice -/
theorem choices_cls (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D D' : Dat S J V} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g D') (o : IsOm D g j0 A) (o' : IsOm D' g j0 A')
    (N : NullW j0 G A) : NullW j0 G A' := by
  obtain ⟨l, ρ, c, p, a, b, c', d⟩ := D
  obtain ⟨l2, ρ2, c2, p2, a2, b2, c2', d2⟩ := D'
  have P : ∀ y, PosM (g y) fun j => l j y := fun y => (h.ch y).pos
  have s1 : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v := fun y => (h.ch y).sg
  have s2 : ∀ y j v, 0 < ρ2 y ⬝ᵥ g y j v := fun y => (h'.ch y).sg
  -- the choice D' with the forms l of D: the same vectors
  have h2 : IsCh (bc G) L g ⟨l, ρ2, c2, p2, a2, b2, c2', d2⟩ := ⟨h.lF, h'.sF, h'.cF, h'.pF, fun y => (h'.ch y).forms J2 (K y) (P y), h'.cor⟩
  have h3 : IsCh (bc G) L g ⟨l, ρ2, c2, p2, a, b, c', d⟩ := ⟨h.lF, h'.sF, h'.cF, h'.pF, h2.ch, h.cor⟩
  have t1 := isCh_std hG.bc J2 gr K h.lF h.sF P s1 h.cor
  have t2 := isCh_std hG.bc J2 gr K h.lF h'.sF P s2 h.cor
  obtain ⟨A1, o1, -⟩ := om_ex hG.bc gr K t1 j0
  obtain ⟨A2, o2, -⟩ := om_ex hG.bc gr K t2 j0
  obtain ⟨A3, o3, -⟩ := om_ex hG.bc gr K h3 j0
  have n1 := move_pts hG gr K h t1 o o1 N
  have n2 := move_sig hG J2 gr K h.lF h.sF h'.sF P s1 s2 h.cor o1 o2 n1
  have n3 := move_pts hG gr K t2 h3 o2 o3 n2
  exact move_cor hG gr K h3 h2 o3 o' n3

end moves

section transport

variable {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- the transported choice: T_y is applied to the points, the forms are composed with the inverse of T_y -/
structure Trans (T : S → EV 5 ≃ₗ[ℝ] EV 5) (D D' : Dat S J V) : Prop where
  l : ∀ y j z, D'.l j y ⬝ᵥ T y z = D.l j y ⬝ᵥ z
  s : ∀ y z, D'.ρ y ⬝ᵥ T y z = D.ρ y ⬝ᵥ z
  c : ∀ y j, D'.c j y = T y (D.c j y)
  p : ∀ y, D'.p y = T y (D.p y)
  a : D'.a = D.a
  b : D'.b = D.b
  c' : D'.c' = D.c'
  d : D'.d = D.d

theorem trans_nr {W : Type} {T : EV 5 ≃ₗ[ℝ] EV 5} {ρ ρ' : EV 5} (hs : ∀ z, ρ' ⬝ᵥ T z = ρ ⬝ᵥ z) {g g' : W → EV 5} {k : W → ℝ} (e : ∀ v, 0 < k v ∧ g' v = k v • T (g v)) (v : W) : nr ρ' g' v = T (nr ρ g v) := by
  unfold nr
  rw [(e v).2, dotProduct_smul, hs, map_smul, smul_smul, smul_eq_mul, mul_inv, mul_comm (k v)⁻¹, mul_assoc, inv_mul_cancel₀ (e v).1.ne', mul_one]

/-- the vectors M_j of the transported system and choice are the images of the vectors M_j -/
theorem trans_M {T : S → EV 5 ≃ₗ[ℝ] EV 5} {D D' : Dat S J V} (t : Trans T D D') {g g' : S → ∀ j, V j → EV 5} {k : S → ∀ j, V j → ℝ} (e : ∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) (y : S) (j : J) (n : Fin 4) : D'.M g' y j n = T y (D.M g y j n) := by
  have nn := fun v => trans_nr (t.s y) (e y j) v
  refine Fin.cases ?_ (fun n => ?_) n
  · show D'.c j y - D'.p y = T y (D.c j y - D.p y); rw [t.c, t.p, map_sub]
  · show frm (D'.ρ y) (g' y j) _ _ _ _ n = T y (frm (D.ρ y) (g y j) _ _ _ _ n)
    rw [t.a, t.b, t.c', t.d]
    fin_cases n <;> simp [PT4.Jl.frm, nn, map_sub]

/-- so the joint frame map is the same -/
theorem trans_om {T : S → EV 5 ≃ₗ[ℝ] EV 5} {D D' : Dat S J V} (t : Trans T D D') {g g' : S → ∀ j, V j → EV 5} {k : S → ∀ j, V j → ℝ} (e : ∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) (j0 : J) (A : J → S → M4) : IsOm D' g' j0 A ↔ IsOm D g j0 A := by
  refine forall_congr' fun y => forall_congr' fun j => forall_congr' fun n => ?_
  have h : ∑ i, A j y i n • D'.M g' y j0 i = T y (∑ i, A j y i n • D.M g y j0 i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [trans_M t e, map_smul]
  rw [trans_M t e, h]; exact (T y).injective.eq_iff

/-- the forms l transported, with the choice of the paper (sigma = sum of the l_j, the means): it is the transported choice -/
theorem trans_std {T : EV 5 ≃ₗ[ℝ] EV 5} {l l' : J → EV 5} (hl : ∀ j z, l' j ⬝ᵥ T z = l j ⬝ᵥ z) {g g' : ∀ j, V j → EV 5} {k : ∀ j, V j → ℝ} (e : ∀ j v, 0 < k j v ∧ g' j v = k j v • T (g j v)) :
    (∀ z, sgm l' ⬝ᵥ T z = sgm l ⬝ᵥ z) ∧ (∀ j, ctr l' g' j = T (ctr l g j)) ∧ pM l' g' = T (pM l g) := by
  have h1 : ∀ z, sgm l' ⬝ᵥ T z = sgm l ⬝ᵥ z := fun z => by unfold sgm; rw [sum_dotProduct, sum_dotProduct]; exact Finset.sum_congr rfl fun j _ => hl j z
  have h2 : ∀ j, ctr l' g' j = T (ctr l g j) := fun j => by
    unfold ctr; rw [map_smul, map_sum]; congr 1; exact Finset.sum_congr rfl fun v _ => trans_nr h1 (e j) v
  exact ⟨h1, h2, by unfold pM; rw [map_smul, map_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => h2 j⟩

end transport

section final

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- the choice of the definition: sigma is the sum of the forms l_j, c_j the mean of the scaled vertices of F_j, p the mean of the c_j -/
noncomputable def stdD {S : Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) (a b c' d : ∀ j, V j) : Dat S J V :=
  ⟨l, fun y => sgm fun j => l j y, fun j y => ctr (fun j => l j y) (g y) j, fun y => pM (fun j => l j y) (g y), a, b, c', d⟩

theorem isCh_stdD {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) {g : S → ∀ j, V j → EV 5} (gr : ∀ j v i, (fun y => g y j v i) ∈ F) (K : ∀ y j, Fac3 (L j) (g y j)) {l : J → S → EV 5} (lF : ∀ j i, (fun y => l j y i) ∈ F)
    (P : ∀ y, PosM (g y) fun j => l j y) {a b c' d : ∀ j, V j} (C : ∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') : IsCh F L g (stdD l g a b c' d) :=
  isCh_std hF J2 gr K lF (fun i => mem_congr (cls_sum hF Finset.univ (fun j y => l j y i) fun j _ => lF j i) fun y => (Finset.sum_apply _ _ _).symm) P (fun y => PT4.JqE.sg_pos J2 (P y)) C

/-- STEP st:choices, continuous functions. "Whether Omega is homotopic to one constant does not depend on the choice of the forms l_j and of the corners. In the definition of M_j we may also take for sigma any continuous form that is positive
on all F_i, and any continuous c_j and p with sigma(c_j) = sigma(p) = 1, l_j(c_j) = 0, l_i(c_j) > 0 for i ≠ j, and l_i(p) > 0 for all i. The same holds for semialgebraic homotopies if all choices are semialgebraic.
HAND PROOF. For each choice the four vectors M_j are independent and in ker sigma, because l_j is 0 on the last three and -l_j(p) < 0 on the first; so the matrices A_j exist and are unique, and Cramer's rule with the Gram matrix of M_{j0} shows that they
are continuous (semialgebraic). They are in W_m by the proof of st:dir. Now let two choices be given. The forms l_j are unique up to positive factors, and the conditions on c_j, p do not depend on these factors; so let the l_j be the same. Move c_j and p
along segments to the means of the scaled vertices (the conditions are convex for a fixed sigma); then move sigma along a segment to the other form and take the means at each time; then move the points along segments to those of the second choice. On this way the
matrices stay in W_m. Last, change the corners: a chain of flags of the
face list in which neighbours differ in one face). The new matrices are (1 + N_{j0})^{-1} A_j (1 + N_j), with 1 + N the block matrix. If H_j is a homotopy in W_m from a constant to A_j and R_j one from a constant to N_j, then
(1 + R_{j0})^{-1} H_j (1 + R_j) is a homotopy in W_m from a constant to the new matrices: the factor on the right does not change the first column, and the factor on the left is one linear bijection for all j.
For the last claim: the vectors M_j of the transported system are the images of the vectors M_j under the bijection.
FIDELITY. S is any topological space; the vectors and all choices are continuous in y; F_1, ..., F_m are 3-polytopes with fixed face lists; m >= 2. `Dat` is a choice, `IsCh` its conditions, word for word those of the paper; `IsOm D g j0 A` says that A is the joint
frame map for the choice D, with the reference facet j0 (any facet; the paper: 1). (1): the choice of the definition is one of these choices, and each choice has exactly one joint frame map, it is continuous, and it has values in W_m.
(2): for any two choices, one map is homotopic to one constant in W_m if and only if the other one is. (3): the map is the same for the transported system, for every choice, and the transport of the choice of the definition is the choice of the definition for the
transported forms. DIFFERENCE. The order of the moves in the proof: the paper moves sigma first; for points c_j that are not in the cone over F_j the second form sigma can be negative at c_j, so here the points move first. The statement is that of the paper. -/
theorem choices_continuous {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, Continuous fun y => l j y i) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') →
        IsCh {f : S → ℝ | Continuous f} L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh {f : S → ℝ | Continuous f} L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, Continuous fun y => A j y i n) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    (∀ D D' A A', IsCh {f : S → ℝ | Continuous f} L g D → IsCh {f : S → ℝ | Continuous f} L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 {f : I × S → ℝ | Continuous f} A ↔ NullW j0 {f : I × S → ℝ | Continuous f} A')) ∧
    ∀ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (k : S → ∀ j, V j → ℝ) (g' : S → ∀ j, V j → EV 5), (∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) →
      (∀ D D', Trans T D D' → ∀ A, IsOm D' g' j0 A ↔ IsOm D g j0 A) ∧
      ∀ (l l' : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) → Trans T (stdD l g a b c' d) (stdD l' g' a b c' d) := by
  have hG := PT4.JqE.ct_kcls S
  have e : bc {f : I × S → ℝ | Continuous f} = {f : S → ℝ | Continuous f} := Set.ext fun f => ⟨fun h => (show Continuous fun z : I × S => f z.2 from h).comp (Continuous.prodMk_right (0 : I)), fun h => Continuous.comp h continuous_snd⟩
  have hF := PT4.Jl.cont_cls S
  refine ⟨⟨fun l a b c' d l1 P C => isCh_stdD hF J2 gc K l1 P C, fun D h => ?_⟩, fun D D' A A' h h' o o' => ?_, fun T _ g' q => ⟨fun D D' t A => trans_om t q j0 A, fun l l' a b c' d hl => ?_⟩⟩
  · obtain ⟨A, o, c⟩ := om_ex hF gc K h j0
    exact ⟨A, ⟨o, c, fun y => om_W K h o y⟩, fun A' h' => om_uniq K h h'.1 o⟩
  · rw [← e] at h h'
    have gr : ∀ j v i, (fun y => g y j v i) ∈ bc {f : I × S → ℝ | Continuous f} := fun j v i => by rw [e]; exact gc j v i
    exact ⟨choices_cls hG J2 gr K h h' o o', choices_cls hG J2 gr K h' h o' o⟩
  · have t := fun y => trans_std (hl y) (q y)
    exact ⟨hl, fun y => (t y).1, fun y => (t y).2.1, fun y => (t y).2.2, rfl, rfl, rfl, rfl⟩

/-- STEP st:choices, semialgebraic functions: "The same holds for semialgebraic homotopies if all choices are semialgebraic."
HAND PROOF. That of `choices_continuous`: all moves are segments, sums, products and quotients of the given functions, so they are semialgebraic.
FIDELITY. S is a semialgebraic set (real algebraic coefficients); the vectors, the choices and the homotopies are continuous with semialgebraic graphs (`CsF S`, `CsG S`). -/
theorem choices_semialgebraic {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : SAlg S) (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, (fun y => g y j v i) ∈ CsF S) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, (fun y => l j y i) ∈ CsF S) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') → IsCh (CsF S) L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh (CsF S) L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, (fun y => A j y i n) ∈ CsF S) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    ∀ D D' A A', IsCh (CsF S) L g D → IsCh (CsF S) L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 (CsG S) A ↔ NullW j0 (CsG S) A') := by
  rw [csF_eq (dn_of hS), csG_eq (dn_of hS)] at *
  have hG := PT4.Jk.cdt_kcls S
  have e : bc (CDT S) = CD S := Set.ext fun f => ⟨fun ⟨c, f', h1, h2⟩ => ⟨c.comp (Continuous.prodMk_right (0 : I)), fun z => f' (Sum.elim z fun _ => 0), by
      have q : (fun z : k → ℝ => f' (Sum.elim z fun _ => 0)) = fun z => f' fun i => (Sum.elim (fun i z => z i) (fun _ _ => (0 : ℝ)) : k ⊕ Unit → (k → ℝ) → ℝ) i z := funext fun z => congrArg f' (funext (by rintro (i | i) <;> rfl))
      rw [q]; exact h1.comp (by rintro (i | i); exacts [DF.crd _, DF.con isAlgebraic_zero]), fun y => h2 (0, y)⟩, fun h => (hc_cd S).pull f h⟩
  have hF := (hc_cd S).hF
  refine ⟨⟨fun l a b c' d l1 P C => isCh_stdD hF J2 gc K l1 P C, fun D h => ?_⟩, fun D D' A A' h h' o o' => ?_⟩
  · obtain ⟨A, o, c⟩ := om_ex hF gc K h j0
    exact ⟨A, ⟨o, c, fun y => om_W K h o y⟩, fun A' h' => om_uniq K h h'.1 o⟩
  · rw [← e] at h h'
    have gr : ∀ j v i, (fun y => g y j v i) ∈ bc (CDT S) := fun j v i => by rw [e]; exact gc j v i
    exact ⟨choices_cls hG J2 gr K h h' o o', choices_cls hG J2 gr K h' h o' o⟩

end final

end PL.M5
