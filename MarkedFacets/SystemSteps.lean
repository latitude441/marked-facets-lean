/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Main
public import Library.MarkedFacesEveryDim.SameFormsStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Steps 12.l, 12.o and 12.p, with no published theorem as a hypothesis

Dictionary (both sides use the printed notions of the subsection "Fans with one table"):
* `V = R^d` is `EV n = Fin n -> R`; a linear form is a vector, its value is `⬝ᵥ`.
* "tame" = continuous, semialgebraic, real algebraic coefficients: `CD S`, `CV (CD S)`; over `S = R^n` it is `Cu s`, `R^n = s -> R` with `s` finite.
* a body cone given by its tame vectors `q_j u`, one on each extreme ray, with one face table: `OneT`.
* "compatible" (cells, with exactly their rays and pairwise without a common ray, of a fan with one table that has a strictly convex function): `Gd`.
* "the forms separate the C_j": `Pp`, the two inequalities at the generators; `pp_iff_on_cones` gives the printed form on `C_j \ {0}`.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `step_12l`, `step_12o` and `step_12p` SAME.
-/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca unitInterval
open PT4.Ari
open PT4.Mx (CrnX)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacets.SystemSteps

open PT4.Cb PT4.Dg

/-- PRINTED (before Step 12.a): "Tame linear forms lambda_1..lambda_k on V separate the C_j if lambda_j > 0 and lambda_j > lambda_i (i != j)
on C_j \ {0}, 1 <= j <= k."
HAND PROOF. Forward: x = sum b_u q_u with b >= 0 and x != 0 has some b_u > 0, so (lambda_j - lambda_i) x is a sum of terms >= 0 with one > 0;
the same for lambda_j x. Backward: each generator q_u != 0 is a point of C_j \ {0}.
FIDELITY. `Pp` is the condition at the generators. It equals the print on the cone C_j = the nonnegative combinations of the generators, if no
generator is 0 (in the print each generator is on an extreme ray, so it is not 0). -/
theorem pp_iff_on_cones {n : ℕ} {J : Type} {U : J → Type} [∀ j, Fintype (U j)] (q : ∀ j, U j → EV n) (lam : J → EV n) (nz : ∀ j u, q j u ≠ 0) :
    PT4.Cb.Pp q lam ↔ ∀ j (b : U j → ℝ), (∀ u, 0 ≤ b u) → ∑ u, b u • q j u ≠ 0 →
      0 < lam j ⬝ᵥ (∑ u, b u • q j u) ∧ ∀ i, i ≠ j → lam i ⬝ᵥ (∑ u, b u • q j u) < lam j ⬝ᵥ (∑ u, b u • q j u) := by
  classical
  constructor
  · intro P j b b0 x0
    have : ∃ u, 0 < b u := by
      by_contra h
      push Not at h
      exact x0 (Finset.sum_eq_zero fun u _ => by rw [le_antisymm (h u) (b0 u), zero_smul])
    obtain ⟨u0, hu⟩ := this
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine ⟨Finset.sum_pos' (fun u _ => mul_nonneg (b0 u) (P j u).1.le) ⟨u0, mem_univ _, mul_pos hu (P j u0).1⟩, fun i hi => ?_⟩
    exact Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left ((P j u).2 i hi).le (b0 u)) ⟨u0, mem_univ _, mul_lt_mul_of_pos_left ((P j u0).2 i hi) hu⟩
  · intro H j u
    have e : ∑ w, (if w = u then (1 : ℝ) else 0) • q j w = q j u := by
      simp [ite_smul]
    have h := H j (fun w => if w = u then 1 else 0) (fun w => by split_ifs <;> norm_num) (by rw [e]; exact nz j u)
    rwa [e] at h

/-- PRINTED (Step 12.l, the same forms): "Let C_1,...,C_k be compatible over R^n, let C*_1,...,C*_k be body cones, and let the same forms
lambda_1,...,lambda_k separate the C_j and separate the C*_j. Then C*_1,...,C*_k are compatible."
HAND PROOF. The printed one: enlarge the cells one after the other (Step 12.j, `enlargeN`) until they contain the C*_j; a slab exists over R^n
(Step 12.h, `PT4.De.slabRnN`); then Step 12.k (`leafFN`) puts C*_j in the place of the enlarged cell. This is `PT4.Dg.step` with its three inputs proved.
FIDELITY. Differences from the print: the dimension of V is any n >= 3 (the print of this section has d >= 4, so all printed cases are covered);
R^n of the base is R^s for a finite type s; the k cones are indexed by a finite type J; "separate" is `Pp` (see `pp_iff_on_cones`). -/
theorem step_12l {s : Type} [Fintype s] {n : ℕ} (hn : 3 ≤ n) [NeZero n] {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (U' j)]
    {q : Rn s → ∀ j, U j → EV n} {q' : Rn s → ∀ j, U' j → EV n} {lam : J → Rn s → EV n}
    (compat : Gd (Cu s) q) (body : ∀ j, OneT (Cu s) fun y => q' y j) (tame : ∀ j, CV (Cu s) (lam j))
    (sep : ∀ y, PT4.Cb.Pp (q y) fun j => lam j y) (sep' : ∀ y, PT4.Cb.Pp (q' y) fun j => lam j y) : Gd (Cu s) q' :=
  step (enlargeN (by omega)) (leafFN (by omega)) (PT4.De.slabRnN hn) compat body tame sep sep'

/-- PRINTED (Step 12.o, every system over R^n): "Let C_1,...,C_k be body cones over R^n that are separated by some forms lambda_1,...,lambda_k.
Then they are compatible."
HAND PROOF. Induction on k (the printed one): the sum z of the generators of C_k is in no other cone, so by Step 12.n a small cone about z joins
the system (small cones: `moveN`; slabs: `PT4.De.slabRnN`), and Step 12.l replaces it by C_k. This is `PT4.Dg.rFreeN` with its two inputs proved.
FIDELITY. Differences from the print: any dimension n >= 3 (print: d >= 4); base R^s, s a finite type; index type J finite; "separated" is `Pp`
(see `pp_iff_on_cones`). -/
theorem step_12o {s : Type} [Fintype s] {n : ℕ} (hn : 3 ≤ n) {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n)
    (body : ∀ j, OneT (Cu s) fun y => q y j) (tame : ∀ j, CV (Cu s) (lam j)) (sep : ∀ y, PT4.Cb.Pp (q y) fun j => lam j y) : Gd (Cu s) q :=
  rFreeN hn (PT4.De.moveN n) (PT4.De.slabRnN hn) s J U q lam body tame sep

/-- PRINTED (Step 12.p, the given facets): "If Omega = (A_1,...,A_m) is null, then C_1,...,C_m are compatible over S." Here S in R^n is closed,
semialgebraic and not empty; C_j is the cone over the places q_j(v) of the vertices of F_j; lambda_j has the value 1 at all q_j(v) and
lambda_i(q_j(v)) < 1 for i != j; the first column of A_j is the mean of the q_j(v); the other columns are the frame of C_j at its vertex flag
in the slice lambda_j = 1; "null" = a tame homotopy in W_m joins Omega to one constant.
HAND PROOF. The printed one: extend the homotopy from S to R^n; small simplicial cones D_j about the first columns are compatible over R^n by
Step 12.o; enlarge them over S (Step 12.j); slabs from frames and Steps 12.i, 12.k put the C_j in their places. The text below is the proof of
`PT4.Dg.thmG_ofN` with the closed basic set replaced by any closed semialgebraic set (it uses only that S is closed, semialgebraic, not empty),
with the inputs proved.
FIDELITY. `JFD (PT4.Jc.CD S) (PT4.Jc.CDT S) j0 q m Z lam A` is the list of the printed data: body cones with one table (`fam`), tame forms (`lc`), the values
1 and < 1 (`one`, `lt`), vertex flag and frame (`cor`: columns v_k - v_0), mean (`mean`), Omega null (`null`: `NullWD`, with A_{j0} = 1 along the
homotopy, the printed condition B_1 = 1). "semialgebraic" is `PT4.Jc.Dn` (real algebraic coefficients, as the tame maps of the print).
Differences from the print: d = D + 1 >= 3 (print: d >= 4); m >= 2 is the hypothesis `2 <= card J` (the print has m >= 2). -/
theorem step_12p {D : ℕ} (hD : 2 ≤ D) {s : Type} [Fintype s] (S : Set (s → ℝ)) (ne : S.Nonempty) (cl : IsClosed S) (dS : PT4.Jc.Dn fun y => y ∈ S)
    {J : Type} [Fintype J] (j0 : J) (V Φ : J → Type) [∀ j, Fintype (V j)] [∀ j, Fintype (Φ j)]
    (q : S → ∀ j, V j → EV (D + 1)) (m : S → ∀ j, Φ j → EV (D + 1)) (Z : ∀ j, Φ j → V j → Prop) (lam : J → S → EV (D + 1))
    (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (J2 : 2 ≤ Fintype.card J) (Q : JFD (PT4.Jc.CD S) (PT4.Jc.CDT S) j0 q m Z lam A) :
    Gd (PT4.Jc.CD S) q := by
  classical
  have hD1 : 1 ≤ D := by omega
  have hT : Tie := PT4.Cbs.tie
  have hR : RFreeN (D + 1) := rFreeN (by omega) (PT4.De.moveN (D + 1)) (PT4.De.slabRnN (by omega))
  have hE : EnlargeN (D + 1) := enlargeN (by omega)
  have hL : LeafN (D + 1) := leafN (by omega)
  have FS : FlagSlab D := PT4.De.flagSlab hD1
  obtain ⟨K, Ho, n1, n2, n3, n4, n5, n6⟩ := Q.null
  have : Nonempty S := ne.to_subtype
  have hF : FunCls (PT4.Jc.CD S) := cd_cls _
  obtain ⟨B, b1, b2, b3, b4⟩ := ext_framesD hT ne cl dS n1 n2 n4 n5
  have b5 : ∀ j (y : S), B j ⟨y.1, trivial⟩ = A j y := fun j y => (b4 j y).trans (n6 j y)
  have Ar : ∀ j a b, (fun y => A j y a b) ∈ PT4.Jc.CD S := fun j a b => by
    have := cu_res (S := S) (b1 j a b); simp only [b5] at this; exact this
  have Ad : ∀ j y, (A j y).det ≠ 0 := fun j y => by rw [← b5]; exact b2 j _
  obtain ⟨e1, f1, f2, f3⟩ := start_free hR b1 b2 b3
  have cl1 : ∀ i j y, i ≠ j → lam i y ⬝ᵥ clD (A j y) 0 < 1 := fun i j y h => by
    obtain ⟨v0, _⟩ := Q.cor j
    have a := v0 0
    have N : (0 : ℝ) < Fintype.card (V j) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
    rw [show clD (A j y) 0 = _ from Q.mean y j, dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ N, mul_one, dotProduct_sum]
    calc ∑ v, lam i y ⬝ᵥ q y j v < ∑ _v : V j, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨a, mem_univ a⟩ fun v _ => Q.lt y i j h v
      _ = _ := by simp
  obtain ⟨e2, g1, g2, g3⟩ := eps_ex hF (ι := J × J × Fin (D + 1)) (α := fun p y => if p.1 = p.2.1 then 1 else 1 - lam p.1 y ⬝ᵥ clD (A p.2.1 y) 0) (β := fun p y => lam p.1 y ⬝ᵥ dv (A p.2.1 y) p.2.2)
    (fun p => by
      by_cases r : p.1 = p.2.1
      · simp only [ite_eq_left r]; exact cls_one hF
      · simp only [ite_eq_right r]; exact cls_sub hF (cls_one hF) (CV.dot hF (Q.lc _) fun a => Ar _ a 0))
    (fun p => CV.dot hF (Q.lc _) (dv_cv hF (Ar _) _)) (fun p y => by
      by_cases r : p.1 = p.2.1
      · simp only [ite_eq_left r]; exact one_pos
      · simp only [ite_eq_right r]; exact sub_pos.2 (cl1 _ _ _ r))
  obtain ⟨e, k1, k2, k3, k4⟩ := pick_e hT cl dS f1 f2 g1 g2
  have G := gd_res (S := S) (f3 e k1 k2 k3)
  simp only [b5] at G
  refine grow_all hD1 hE hL FS hF Q.fam Q.lc Q.one Q.lt Q.cor Q.mean Ar Ad (e := fun y => e ⟨y.1, trivial⟩) (cu_res k1) (fun y => k2 _) (fun y i j h u => ?_) G
  have := g3 (i, j, u) y (e ⟨y.1, trivial⟩) (k2 _) (k4 y)
  simp only [ite_eq_right h] at this
  rw [tv_dot]; linarith

/-- Step 12.p for a closed basic set, in the words of `PT4.Dg.ThmGN`.
PRINTED: the same sentence, with S a closed basic set (the sets of Theorem H).
HAND PROOF. `thmGN` with `moveN`, `flagSlab`, `PT4.De.slabRnN`. FIDELITY. A special case of `step_12p`. -/
theorem step_12p_basic {D : ℕ} (hD : 2 ≤ D) : ThmGN D :=
  thmGN hD (PT4.De.moveN (D + 1)) (PT4.De.flagSlab (by omega)) (PT4.De.slabRnN (by omega))

end MarkedFacets.SystemSteps
