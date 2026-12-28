/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.FacetsJointCompact.AllChoices
import Library.TwoPolygonsJointAll.CompactSteps

/-!
# Hand proof and fidelity statement

=== HAND PROOF
sa_homotopy. Let R be the deformation of S to the compact part S0 (cited theorem), and r = R_1. The map f o R_t joins f to f o r. The homotopy H of the hypothesis is continuous on the compact set [0,1] x S0, so its values have a distance delta > 0 from the complement of W. By the theorem of Stone and Weierstrass there is a polynomial map P with rational coefficients with |P - H| < delta on [0,1] x S0, in the maximum norm. Join f o r to P(0, r) by segments, go along P(t, r), and join P(1, r) by segments to a rational point near the constant H_1. All segments are in cubes of radius delta around values of H, so in W. All maps are compositions of semialgebraic maps. Put the four homotopies one after the other.

sa_homotopy_compact. That of `sa_homotopy` with S0 = S and R_t the identity.

Definitions. `Defo`: S0 is a compact part of S, and R is a continuous semialgebraic deformation of S into S0 inside S (it is not asked that the points of S0 stay fixed). `BCR937`: THE CITED THEOREM (Bochnak, Coste, Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3), in the form that the paper uses: for a closed semialgebraic set S there are a compact semialgebraic set S0 in S and a semialgebraic retraction by deformation of S to S0. The hypothesis is WEAKER than the citation: the points of S0 need not stay fixed. The book has any real closed field as the base; the coefficients here are the real algebraic numbers. The coefficients come from the book over the field of the real algebraic numbers, and Proposition 5.2.3 of the same book (p. 99) carries the result to the real numbers. `Jn`: f and g are joined by a homotopy in W with components in the class G.

=== STATEMENTS
* Jn.seg : segments
* cdt_comp : a definable function of functions of the class
* core : The step for a set with a deformation to a compact part
* sa_homotopy : STEP st:sahom. "Let S be a closed semialgebraic set, W an open semialgebraic subset of some R^k, and f: S -> W a continuous semialgebraic map that is homotopic to one constant. Note: S is a closed semialgebraic set in R^n and W an open semialgebraic set in R^k, both with real algebraic coefficients. The given homotopy is continuous only; the new one has components in `CsG S`, so it is continuous with semialgebraic graph. The new constant can be another one, as in the paper. The hypothesis that W is semialgebraic is not used. ONE CITED THEOREM is a hypothesis: `BCR937` (Bochnak, Coste, Roy, Corollary 9.3.7), the same citation as in the paper.
* sa_homotopy_compact : STEP st:sahom for a COMPACT set S, with no cited theorem. Note: A special case of the step: S is compact. No hypothesis from the literature.
-/

/-! # Marked facet steps: sa homotopy

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open unitInterval

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace PL.M5

open PT4.Dm PT4.Jc PT4.Jl PT4.Jf

open PT4.Jk (HCls KCls bc ph0 ph1 ph0_0 ph0_1 ph1_0 ph1_1 ph_or)

/-- S0 is a compact part of S, and R is a continuous semialgebraic deformation of S into S0 inside S (it is not asked that the points of S0 stay fixed) -/
structure Defo {n : ℕ} (S S0 : Set (Fin n → ℝ)) (R : I × S → Fin n → ℝ) : Prop where
  sub : S0 ⊆ S
  cpt : IsCompact S0
  sa : ∀ i, (fun z => R z i) ∈ CsG S
  mem : ∀ z, R z ∈ S
  zero : ∀ y : S, R (0, y) = y
  one : ∀ y : S, R (1, y) ∈ S0

/-- THE CITED THEOREM (Bochnak, Coste, Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3), in the form that the paper uses: for a closed semialgebraic set S there are a compact semialgebraic set S0 in S and a semialgebraic retraction by deformation of S to S0.
The hypothesis is WEAKER than the citation: the points of S0 need not stay fixed. The book has any real closed field as the base; the coefficients here are the real algebraic numbers. The coefficients come from the book over the field of the real algebraic numbers, and Proposition 5.2.3 of the same book (p. 99) carries the result to the real numbers. -/
def BCR937 : Prop := ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsClosed S → SAlg S → ∃ S0 R, SAlg S0 ∧ Defo S S0 R

variable {S : Type} {k : ℕ} {G : Set (I × S → ℝ)} {W : Set (Fin k → ℝ)}

/-- f and g are joined by a homotopy in W with components in the class G -/
def Jn (G : Set (I × S → ℝ)) (W : Set (Fin k → ℝ)) (f g : S → Fin k → ℝ) : Prop :=
  ∃ H : I × S → Fin k → ℝ, (∀ i, (fun z => H z i) ∈ G) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = g y

theorem Jn.trans (hG : KCls G) {f g h : S → Fin k → ℝ} (a : Jn G W f g) (b : Jn G W g h) : Jn G W f h := by
  obtain ⟨H, a1, a2, a3, a4⟩ := a
  obtain ⟨H', b1, b2, b3, b4⟩ := b
  let T : I × S → Fin k → ℝ := fun z => H (ph0 z.1, z.2) + H' (ph1 z.1, z.2) - H (1, z.2)
  have key : ∀ z, T z = H (ph0 z.1, z.2) ∨ T z = H' (ph1 z.1, z.2) := fun z => by
    rcases ph_or z.1 with h | h
    · left; show H _ + H' _ - H _ = _; rw [h, b3, a4, add_sub_cancel_right]
    · right; show H _ + H' _ - H _ = _; rw [h, add_sub_cancel_left]
  refine ⟨T, fun i => cls_sub hG.cls (hG.cls.add _ (hG.r0 _ (a1 i)) _ (hG.r1 _ (b1 i))) (hG.toHCls.a1 (a1 i)), fun z => ?_, fun y => ?_, fun y => ?_⟩
  · rcases key z with h | h <;> rw [h]; exacts [a2 _, b2 _]
  · show H (ph0 0, y) + H' (ph1 0, y) - H (1, y) = _; rw [ph0_0, ph1_0, b3, a4, a3, add_sub_cancel_right]
  · show H (ph0 1, y) + H' (ph1 1, y) - H (1, y) = _; rw [ph0_1, ph1_1, b4, add_sub_cancel_left]

/-- segments -/
theorem Jn.seg (hG : KCls G) {f g : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ bc G) (hg : ∀ i, (fun y => g y i) ∈ bc G) (h : ∀ y (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • f y + t • g y ∈ W) : Jn G W f g :=
  ⟨fun z => (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2, fun i => hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (cls_one hG.cls) hG.tm) _ (hf i)) _ (hG.cls.mul _ hG.tm _ (hg i)), fun z => h z.2 z.1 z.1.2.1 z.1.2.2, fun y => by simp, fun y => by simp⟩

/-- a definable function of functions of the class -/
theorem cdt_comp {n : ℕ} {S : Set (Fin n → ℝ)} {m : Type} [Finite m] {g : (m → ℝ) → ℝ} (hg : DF g) {u : m → I × S → ℝ} (hu : ∀ j, u j ∈ CDT S) (c : Continuous fun z => g fun j => u j z) : (fun z => g fun j => u j z) ∈ CDT S := by
  choose _ u' h1 h2 using hu
  exact ⟨c, fun w => g fun j => u' j w, hg.comp h1, fun z => congrArg g (funext fun j => h2 j z)⟩

theorem aeval_cont {m : Type} (p : MvPolynomial m ℚ) : Continuous fun x : m → ℝ => MvPolynomial.aeval x p := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem box_seg {x a b δ : ℝ} (ha : |a - x| < δ) (hb : |b - x| < δ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : |(1 - t) * a + t * b - x| < δ := by
  rw [abs_lt] at *
  constructor <;> rcases t0.eq_or_lt with rfl | h <;> nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 ha.1.le), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 ha.2.le)]

/-- the step for a set with a deformation to a compact part -/
theorem core {n : ℕ} {S S0 : Set (Fin n → ℝ)} (hS : SAlg S) {R : I × S → Fin n → ℝ} (D : Defo S S0 R) (oW : IsOpen W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    {H : I × S → Fin k → ℝ} (Hc : Continuous H) (HW : ∀ z, H z ∈ W) (H0 : ∀ y, H (0, y) = f y) {c : Fin k → ℝ} (H1 : ∀ y, H (1, y) = c) : ∃ c', Jn (CsG S) W f fun _ => c' := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨y0⟩⟩
  · refine ⟨c, H, fun i => ?_, HW, H0, H1⟩
    rw [csG_eq (dn_of hS)]
    exact ⟨(continuous_apply i).comp Hc, _, DF.con isAlgebraic_zero, fun z => e.elim z.2⟩
  have hR := D.sa
  rw [csG_eq (dn_of hS)] at *
  simp only [csF_eq (dn_of hS)] at hf
  have hG : KCls (CDT S) := PT4.Jk.cdt_kcls S
  have Rc : Continuous R := continuous_pi fun i => (hR i).1
  -- the retraction
  let r : S → S0 := fun y => ⟨R (1, y), D.one y⟩
  have rG : ∀ i, (fun z : I × S => (r z.2).1 i) ∈ CDT S := fun i => hG.toHCls.a1 (hR i)
  have rc : Continuous r := (Rc.comp (Continuous.prodMk_right (1 : I))).subtype_mk _
  let j : S0 → S := fun y => ⟨y.1, D.sub y.2⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  have fc : Continuous f := continuous_pi fun i => (hf i).1
  have : CompactSpace S0 := isCompact_iff_compactSpace.1 D.cpt
  -- the room around the homotopy
  let H' : I × S0 → Fin k → ℝ := fun z => H (z.1, j z.2)
  have Hc' : Continuous H' := Hc.comp (continuous_fst.prodMk (jc.comp continuous_snd))
  obtain ⟨δ, δ0, hδ⟩ := (isCompact_range Hc').exists_thickening_subset_open oW (by rintro _ ⟨z, rfl⟩; exact HW _)
  have near : ∀ (z : I × S0) (w : Fin k → ℝ), (∀ i, |w i - H' z i| < δ) → w ∈ W := fun z w h => hδ (Metric.mem_thickening_iff.2 ⟨_, ⟨z, rfl⟩, (dist_pi_lt_iff δ0).2 fun i => by rw [Real.dist_eq]; exact h i⟩)
  -- the polynomials
  let C : Set (Fin n ⊕ Unit → ℝ) := (fun p : I × S0 => (Sum.elim p.2.1 fun _ => (p.1 : ℝ) : Fin n ⊕ Unit → ℝ)) '' Set.univ
  have Cc : IsCompact C := isCompact_univ.image (continuous_pi fun a => by
    rcases a with a | a
    · exact (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_subtype_val.comp continuous_fst)
  have C1 : ∀ w : C, (fun a => w.1 (.inl a)) ∈ S0 := by rintro ⟨_, p, -, rfl⟩; exact p.2.2
  have C2 : ∀ w : C, w.1 (.inr ()) ∈ Set.Icc (0 : ℝ) 1 := by rintro ⟨_, p, -, rfl⟩; exact p.1.2
  have k1 : Continuous fun w : C => (⟨w.1 (.inr ()), C2 w⟩ : I) := by
    have : Continuous fun w : C => w.1 (.inr ()) := (continuous_apply _).comp continuous_subtype_val
    exact this.subtype_mk _
  have k2 : Continuous fun w : C => (⟨fun a => w.1 (.inl a), C1 w⟩ : S0) := by
    have : Continuous fun w : C => fun a : Fin n => w.1 (.inl a) := continuous_pi fun a => (continuous_apply (Sum.inl a)).comp continuous_subtype_val
    exact this.subtype_mk _
  have ap : ∀ i, ∃ p : MvPolynomial (Fin n ⊕ Unit) ℚ, ∀ z : I × S0, |MvPolynomial.aeval (Sum.elim z.2.1 fun _ => (z.1 : ℝ) : Fin n ⊕ Unit → ℝ) p - H' z i| < δ := fun i => by
    obtain ⟨p, hp⟩ := PT4.Jg.near_poly Cc (f := fun w : C => H' (⟨w.1 (.inr ()), C2 w⟩, ⟨fun a => w.1 (.inl a), C1 w⟩) i)
      ((continuous_apply i).comp (Hc'.comp (k1.prodMk k2))) δ0
    exact ⟨p, fun z => hp ⟨_, z, trivial, rfl⟩⟩
  choose p hp using ap
  let P : I × S → Fin k → ℝ := fun z i => MvPolynomial.aeval (Sum.elim (r z.2).1 fun _ => (z.1 : ℝ) : Fin n ⊕ Unit → ℝ) (p i)
  have PG : ∀ i, (fun z => P z i) ∈ CDT S := fun i => by
    have u : ∀ a : Fin n ⊕ Unit, (fun z : I × S => (Sum.elim (r z.2).1 fun _ => (z.1 : ℝ) : Fin n ⊕ Unit → ℝ) a) ∈ CDT S := by
      rintro (a | a); exacts [rG a, hG.tm]
    exact cdt_comp (DF.poly (p i)) (u := fun a z => (Sum.elim (r z.2).1 fun _ => (z.1 : ℝ) : Fin n ⊕ Unit → ℝ) a) u ((aeval_cont (p i)).comp (continuous_pi fun a => (u a).1))
  -- the constant
  choose q hq using fun i => exists_rat_near (c i) δ0
  have fr : ∀ i, (fun z : I × S => f (j (r z.2)) i) ∈ CDT S := fun i => by
    obtain ⟨-, f', h1, h2⟩ := hf i
    have e : (fun z : I × S => f (j (r z.2)) i) = fun z => f' fun a => (r z.2).1 a := funext fun z => (h2 (j (r z.2))).symm
    have c' : Continuous fun z : I × S => f (j (r z.2)) i := (continuous_apply i).comp (fc.comp (jc.comp (rc.comp continuous_snd)))
    rw [e] at c' ⊢
    exact cdt_comp h1 (u := fun a z => (r z.2).1 a) rG c'
  have s1 : Jn (CDT S) W f fun y => f (j (r y)) := by
    refine ⟨fun z => f ⟨R z, D.mem z⟩, fun i => ?_, fun z => fW _, fun y => congrArg f (Subtype.ext (D.zero y)), fun y => rfl⟩
    obtain ⟨-, f', h1, h2⟩ := hf i
    have e : (fun z : I × S => f ⟨R z, D.mem z⟩ i) = fun z => f' fun a => R z a := funext fun z => (h2 ⟨R z, D.mem z⟩).symm
    have c' : Continuous fun z : I × S => f ⟨R z, D.mem z⟩ i := (continuous_apply i).comp (fc.comp (Rc.subtype_mk _))
    rw [e] at c' ⊢
    exact cdt_comp h1 (u := fun a z => R z a) hR c'
  have s2 : Jn (CDT S) W (fun y => f (j (r y))) fun y => P (0, y) := Jn.seg hG fr (fun i => hG.a0 _ (PG i)) fun y t t0 t1 => near (0, r y) _ fun i => by
    have e : H' (0, r y) i = f (j (r y)) i := congrFun (H0 _) i
    exact box_seg (by rw [e, sub_self, abs_zero]; exact δ0) (hp i (0, r y)) t0 t1
  have s3 : Jn (CDT S) W (fun y => P (0, y)) fun y => P (1, y) := ⟨P, PG, fun z => near (z.1, r z.2) _ fun i => hp i (z.1, r z.2), fun _ => rfl, fun _ => rfl⟩
  have s4 : Jn (CDT S) W (fun y => P (1, y)) fun _ i => (q i : ℝ) := Jn.seg hG (fun i => hG.toHCls.a1 (PG i)) (fun i => hG.cls.con _ (isAlgebraic_algebraMap (q i))) fun y t t0 t1 => near (1, r y) _ fun i => by
    have e : H' (1, r y) i = c i := congrFun (H1 _) i
    exact box_seg (hp i (1, r y)) (by rw [e, abs_sub_comm]; exact hq i) t0 t1
  exact ⟨_, ((s1.trans hG s2).trans hG s3).trans hG s4⟩

/-- STEP st:sahom. "Let S be a closed semialgebraic set, W an open semialgebraic subset of some R^k, and f: S -> W a continuous semialgebraic map that is homotopic to one constant.
HAND PROOF. Let R be the deformation of S to the compact part S0 (cited theorem), and r = R_1. The map f o R_t joins f to f o r. The homotopy H of the hypothesis is continuous on the compact set [0,1] x S0, so its values have a distance delta > 0 from the complement of W. By the theorem of
Stone and Weierstrass there is a polynomial map P with rational coefficients with |P - H| < delta on [0,1] x S0, in the maximum norm. Join f o r to P(0, r) by segments, go along P(t, r), and join P(1, r) by segments to a rational point near the constant H_1. All segments are in cubes of
radius delta around values of H, so in W. All maps are compositions of semialgebraic maps. Put the four homotopies one after the other.
FIDELITY. S is a closed semialgebraic set in R^n and W an open semialgebraic set in R^k, both with real algebraic coefficients. The given homotopy is continuous only; the new one has components in `CsG S`, so it is continuous with semialgebraic graph. The new constant can be another one, as in the paper.
The hypothesis that W is semialgebraic is not used. ONE CITED THEOREM is a hypothesis: `BCR937` (Bochnak, Coste, Roy, Corollary 9.3.7 with Proposition 5.2.3). -/
theorem sa_homotopy (B : BCR937) {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsClosed S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) (_ : SAlg W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c := by
  obtain ⟨H, c, a1, a2, a3, a4⟩ := h
  obtain ⟨S0, R, -, D⟩ := B n S cS hS
  obtain ⟨c', H', b⟩ := core hS D oW hf fW a1 a2 a3 a4
  exact ⟨H', c', b⟩

/-- STEP st:sahom for a COMPACT set S, with no cited theorem.
HAND PROOF. That of `sa_homotopy` with S0 = S and R_t the identity.
FIDELITY. A special case of the step: S is compact. No hypothesis from the literature. -/
theorem sa_homotopy_compact {n k : ℕ} {S : Set (Fin n → ℝ)} (cS : IsCompact S) (hS : SAlg S) {W : Set (Fin k → ℝ)} (oW : IsOpen W) {f : S → Fin k → ℝ} (hf : ∀ i, (fun y => f y i) ∈ CsF S) (fW : ∀ y, f y ∈ W)
    (h : ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), Continuous H ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c) :
    ∃ (H : I × S → Fin k → ℝ) (c : Fin k → ℝ), (∀ i, (fun z => H z i) ∈ CsG S) ∧ (∀ z, H z ∈ W) ∧ (∀ y, H (0, y) = f y) ∧ ∀ y, H (1, y) = c := by
  obtain ⟨H, c, a1, a2, a3, a4⟩ := h
  have D : Defo S S fun z => z.2.1 := ⟨subset_rfl, cS, fun i => by
    rw [csG_eq (dn_of hS)]
    exact ⟨(continuous_apply i).comp (continuous_subtype_val.comp continuous_snd), fun w => w (.inl i), DF.crd _, fun _ => rfl⟩, fun z => z.2.2, fun _ => rfl, fun y => y.2⟩
  obtain ⟨c', H', b⟩ := core hS D oW hf fW a1 a2 a3 a4
  exact ⟨H', c', b⟩

end PL.M5
