/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Reverse
public import Library.PrintedRing.RingMaps
public import Library.SlackRing.AllIdeals

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# (R2): the solutions over a ring with points are the matrices over it

=== SOURCE
Section A.10, (R2): "There is a bijection x ↦ m(x) from the set of the solutions over (R, Ω) to the set of the matrices over (R, Ω). It is given by formulas that are compatible with maps of rings with points."

=== HAND PROOF
Let x be a solution over (A, Ω). The forms of the facets at the vectors of the sides and caps give a table M_x with the zeros and signs of the polytope (`facetR`); the factors of rows and columns by units make the entries on the forest 1 (`norm_ex`). The result m(x) is the only normalized matrix that arises from M_x by units (`norm_uniq`).
Injective: x_i is a quotient of integer polynomials in four entries of m(x) (`read_off`), by the formula τ = z/(3(z - 2)) of the paper.
Surjective: `reverse` gives for each matrix M a solution z such that M arises from M_z by units, so M = m(z).
Compatible with maps: a homomorphism takes the vectors for x to the vectors for its image (`xR_map`), so it takes m(x) to a normalized matrix that arises from the table of the image, and `norm_uniq` applies.

=== STATEMENTS
**`r2`** : the bijection for all rings with points, with its compatibility. **`r2_rel`** : m(x) arises from the table of forms at the vectors of x by units of the rows. `pnt_sol`, `pnt_nr`: the solutions and the matrices over (A, Ω) are the lists for the rings B_E and A_P.
FIDELITY. A solution over (A, Ω) is `SolR Ω E z`: the sum equations, the square equations (eq. (square) of the paper in the form 2(14 + χ) = 3((2 + ς)² + (-2 + ϱ)²), with ς + ϱ = 2/3), and values in (0, 1) at each point. A matrix over (A, Ω) is `NR Ω v T M`: 0 at the incidences, 1 on the forest T, all minors of size 6 equal to 0, positive at each point off the incidences. A minor is given by two maps from six numbers, so a map with a repeated value gives the equation 0 = 0. E is a system of steps with the facts `E.Ok` and `E.Nr` of Section A.2, and v0 is a real solution; the polytope is `PS N h hn h0`.
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.GConv

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing

section families

variable {I K J : Type} (E : ES I K J)

/-- the solutions of the system E over all rings with points -/
def Sols : Fam I := fun _ _ _ Ω z => SolR Ω E z

/-- the normalized matrices of v over all rings with points -/
def Mats {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Fam (V × Fac v) := fun _ _ _ Ω M => NR Ω v T M

variable {E}

theorem step_zeroQ {A : Type} [CommRing A] [Algebra ℚ A] (z : I → A) : (∀ f ∈ stepEqs E, aeval z f = 0) ↔ (∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)) ∧
    ∀ r, 2 * (14 + z (E.w r)) = 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2) := by
  have e1 : ∀ k, aeval z (X (E.a k) + X (E.b k) - (X (E.c k) + C (E.g k : ℚ)) : MvPolynomial I ℚ) = z (E.a k) + z (E.b k) - (z (E.c k) + (E.g k : A)) := fun k => by simp
  have e2 : ∀ r, aeval z (C 2 * (C 14 + X (E.w r)) - C 3 * ((C 2 + X (E.u r)) ^ 2 + (C (-2) + X (E.m r)) ^ 2) : MvPolynomial I ℚ) = 2 * (14 + z (E.w r)) - 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2) := fun r => by
    simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_ofNat, map_neg]
  constructor
  · intro h
    exact ⟨fun k => sub_eq_zero.1 ((e1 k).symm.trans (h _ (Or.inl ⟨k, rfl⟩))), fun r => sub_eq_zero.1 ((e2 r).symm.trans (h _ (Or.inr ⟨r, rfl⟩)))⟩
  · rintro ⟨h1, h2⟩ f (⟨k, rfl⟩ | ⟨r, rfl⟩)
    · rw [e1, h1, sub_self]
    · rw [e2, h2, sub_self]

/-- the solutions over (A, Ω) are the lists for the ring B_E -/
theorem pnt_sol (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (z : I → A) : Pnt (SE E) A Ω z ↔ Sols E A Ω z := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := (step_zeroQ z).1 h.zero
    refine ⟨a, b, fun p hp i => ?_⟩
    obtain ⟨x, hx, e⟩ := h.pts p hp
    rw [← e]; exact hx i
  · intro h
    refine ⟨(step_zeroQ z).2 ⟨h.ln, h.sq⟩, fun p hp => ?_⟩
    obtain ⟨x, hx, e⟩ := sl_se (h.sl hp)
    exact ⟨x, hx, fun i => congrFun e i⟩

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)}

/-- the value of a normalized matrix at a point is a real normalized matrix -/
theorem NR.nf {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)} {M : V × Fac v → A} (h : NR Ω v T M) {p : A →+* ℝ} (hp : p ∈ Ω) : (fun q => p (M q)) ∈ NF v T :=
  ⟨h.posM hp, (rank_le_iff _ _).2 fun a c => (h.map (Ω' := {RingHom.id ℝ}) p fun _ e => by rw [Set.mem_singleton_iff.1 e]; exact hp).minor a c, fun i Z ht => by show p (M (i, Z)) = 1; rw [h.one i Z ht, map_one]⟩

/-- the matrices over (A, Ω) are the lists for the ring A_P -/
theorem pnt_nr (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (M : V × Fac v → A) : Pnt (W := slackEqs v T) (MP v T) A Ω M ↔ Mats v T A Ω M := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := (slackEqs_iff M).1 h.zero
    refine ⟨a, b, c, fun p hp i Z hi => ?_⟩
    obtain ⟨x, hx, e⟩ := h.pts p hp
    rw [← e]; exact hx i Z hi
  · intro h
    refine ⟨(slackEqs_iff M).2 ⟨h.zero, h.one, h.minor⟩, fun p hp => ?_⟩
    have := h.nf hp
    rw [nf_cd] at this
    exact this

end families

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] {E : ES I K J}

section one

variable {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

/-- the matrix m(x) of a solution exists -/
theorem mR_ex (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0))) (H : RealPointed A Ω)
    {z : I → A} (S : SolR Ω E z) : ∃ M, NR Ω (PS N h hn h0) T M ∧ Rel (xR E N z) M := norm_ex H hT fun Z => facetR h hn H S N h0 Z.2

/-- THE MATRIX m(x) OF A SOLUTION x -/
noncomputable def mR (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0))) (H : RealPointed A Ω)
    {z : I → A} (S : SolR Ω E z) : Vz E N × Fac (PS N h hn h0) → A := Classical.choose (mR_ex h hn N h0 hT H S)

variable {h : E.Ok} {hn : ∀ v, E.Sl v → E.Nr v} {N : ℕ} {v0 : I → ℝ} {h0 : E.Sl v0} {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} {hT : SpanForest T (graph (PS N h hn h0))}

theorem mR_nr {H : RealPointed A Ω} {z : I → A} (S : SolR Ω E z) : NR Ω (PS N h hn h0) T (mR h hn N h0 hT H S) := (Classical.choose_spec (mR_ex h hn N h0 hT H S)).1

theorem mR_rel {H : RealPointed A Ω} {z : I → A} (S : SolR Ω E z) : Rel (xR E N z) (mR h hn N h0 hT H S) := (Classical.choose_spec (mR_ex h hn N h0 hT H S)).2

/-- m(x) is the only normalized matrix that arises from the table of x by units -/
theorem mR_uniq {H : RealPointed A Ω} {z : I → A} (S : SolR Ω E z) {M : Vz E N × Fac (PS N h hn h0) → A} (hM : NR Ω (PS N h hn h0) T M) (r : Rel (xR E N z) M) : mR h hn N h0 hT H S = M :=
  norm_uniq (polyS h hn N h0) H hT (mR_nr S) hM (mR_rel S) r

/-- a solution is determined by its matrix -/
theorem mR_inj {H : RealPointed A Ω} {z z' : I → A} (S : SolR Ω E z) (S' : SolR Ω E z') (e : mR h hn N h0 hT H S = mR h hn N h0 hT H S') : z = z' := by
  funext i
  obtain ⟨i0, i1, Z, Z3, k⟩ := read_off h hn N h0 i
  obtain ⟨a, u⟩ := k A Ω z T _ H S (mR_nr (hT := hT) (H := H) S) (mR_rel S)
  obtain ⟨a', -⟩ := k A Ω z' T _ H S' (mR_nr (hT := hT) (H := H) S') (mR_rel S')
  rw [← e] at a'
  have := u.mul_right_cancel (a.trans a'.symm)
  exact add_left_cancel this

/-- m(x) is compatible with the maps of rings with points -/
theorem mR_map {H : RealPointed A Ω} {B : Type} [CommRing B] [Algebra ℚ B] {Ω' : Set (B →+* ℝ)} {H' : RealPointed B Ω'} (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) {z : I → A} (S : SolR Ω E z) (S' : SolR Ω' E fun i => g (z i)) :
    mR h hn N h0 hT H' S' = fun q => g (mR h hn N h0 hT H S q) := by
  refine mR_uniq (H := H') S' (NR.map (mR_nr S) g hg) ?_
  have r : Rel (fun i j => g (xR E N z i j)) fun q => g (mR h hn N h0 hT H S q) := (mR_rel S).map g
  have e : (fun i j => g (xR E N z i j)) = xR E N fun i => g (z i) := funext fun i => funext fun j => xR_map h H S H' g hg N i j
  rw [e] at r; exact r

/-- each normalized matrix is m(x) for a solution x -/
theorem mR_surj (H : RealPointed A Ω) {M : Vz E N × Fac (PS N h hn h0) → A} (hM : NR Ω (PS N h hn h0) T M) : ∃ (z : I → A) (S : SolR Ω E z), mR h hn N h0 hT H S = M := by
  obtain ⟨z, S, r⟩ := reverse h hn H N h0 hT hM
  exact ⟨z, S, mR_uniq S hM r⟩

end one

/-- **(R2)** THE BIJECTION x ↦ m(x), for all rings with points, compatible with their maps -/
noncomputable def r2 (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0))) :
    NatBij (Sols E) (Mats (PS N h hn h0) T) where
  toFun A _ _ Ω H := Equiv.ofBijective (fun z => ⟨mR h hn N h0 hT H z.2, mR_nr (h := h) (hn := hn) (h0 := h0) (hT := hT) (H := H) z.2⟩) ⟨fun z z' e => Subtype.ext (mR_inj (h := h) (hn := hn) (h0 := h0) (hT := hT) (H := H) z.2 z'.2 (congrArg Subtype.val e)), fun M => by
    obtain ⟨z, S, e⟩ := mR_surj (h := h) (hn := hn) (h0 := h0) (hT := hT) H M.2
    exact ⟨⟨z, S⟩, Subtype.ext e⟩⟩
  nat A _ _ Ω H B _ _ Ω' H' g hg z hz := mR_map (h := h) (hn := hn) (h0 := h0) (hT := hT) (H := H) (H' := H') g hg z.2 hz

/-- the matrix m(x) of (R2) arises from the table of the forms at the vectors of x by units of the rows -/
theorem r2_rel (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) {T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))} (hT : SpanForest T (graph (PS N h hn h0)))
    (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (z : {z : I → A // Sols E A Ω z}) : Rel (xR E N z.1) ((r2 h hn N h0 hT).toFun A Ω H z).1 := mR_rel (h := h) (hn := hn) (h0 := h0) (hT := hT) (H := H) z.2

end

end PT4.PrintedJ
