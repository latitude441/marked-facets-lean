/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.NormalFan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma 5.2 in one step: A fan, A refinement and a common ray give a slab.
The slab is written down. Vertices: (0, p_A) and (v_r . p'_A', p'_A'). Forms: the two ends (1, 0) and (-1, v_r), and for each new ray w next to r the form (b/k - a, a v_r - v'_w), where a, b are the values of the two convex functions at v'_w, taken in a new cell with r and w. Its value is a - p_A . v'_w at the first vertices and b - p'_A' . v'_w at the second ones. Both are >= 0 by global convexity. The form of w is 0 at (0, p_A) exactly if v'_w is in A, and by `tabc` this is read from the names; it is 0 at (.., p'_A') exactly if w is in A'. Condition of a family of polytopes: a vector (z0, z) that is >= 0 at all the vertices is a sum >= 0 of these forms (Farkas; the test is done in one new cell at r that contains N v_r - z, which exists by `near`). Forms with the same or fewer zeros are left out by names (`reps`); the two ends stay.

Notes on the statements. The slab is made directly; there are no corners and no moves. `Slab` is the relation that the statement `Enlarge` uses.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `slab_rf`: let (v, C, p) be a one-table fan with a strictly convex p, (v', C', p') a refinement of it with a constant map pi and a strictly convex p', and r a ray of both with p_A . v_r = 1 for A at r and p'_A' . v_r = k > 0 for A' at r. Then the polytopes conv(p_A: A at r) and conv(p'_A': A' at r) are the two ends of a slab. This is each class F, each dimension n, and each k in F.
* `eq_cone`: a cell whose form is greatest at x contains x
* `Lk`: the rays next to r
* `lc`: a cell with the rays r' and w
* `Zs`: the table of the slab
* `xs'`: the vertices of the slab
* `fs'`: the forms of the slab; k is the value of p' at r
-/

/-! # Marked facets exact: enlarge slab

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Cg

export PT4.Jq (InC)

end PT4.Cg

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca PT4.Cb

set_option linter.unusedSectionVars false

namespace PT4.Cg

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}
  (T : TFan F v C) {p : S → Finset W → EV n} (P : PLf F v C p) (G : SC v C p)

include T P G in
/-- a cell whose form is greatest at x contains x -/
theorem eq_cone (y : S) {A B : Finset W} (hA : A ∈ C) (hB : B ∈ C) {x : EV n} (h : InS (v y) B x) : p y A ⬝ᵥ x = p y B ⬝ᵥ x ↔ InS (v y) A x := by
  refine ⟨fun e => ?_, fun k => P.agr T y hA hB k h⟩
  by_contra q
  obtain ⟨D, hD, hl⟩ := exit T P G y hA q
  exact absurd (le_max T P G y hB hD h) (not_le.2 (e ▸ hl))

variable {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} (T' : TFan F v' C') {p' : S → Finset W' → EV n} (P' : PLf F v' C' p') (G' : SC v' C' p')
  {π : Finset W' → Finset W} (R : Rf v C v' C' π)

/-- the rays next to r -/
def Lk (C' : Finset (Finset W')) (r' : W') : Type := {w : W' // w ≠ r' ∧ ∃ A ∈ C', r' ∈ A ∧ w ∈ A}

noncomputable instance (r' : W') : Fintype (Lk C' r') := by classical exact Subtype.fintype _

/-- a cell with the rays r' and w -/
noncomputable def lc {r' : W'} (w : Lk C' r') : Finset W' := w.2.2.choose

theorem lcs {r' : W'} (w : Lk C' r') : lc w ∈ C' ∧ r' ∈ lc w ∧ w.1 ∈ lc w := w.2.2.choose_spec

/-- the table of the slab -/
def Zs (C : Finset (Finset W)) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (r : W) (r' : W') : Bool ⊕ Lk C' r' → {A // A ∈ C ∧ r ∈ A} ⊕ {A // A ∈ C' ∧ r' ∈ A} → Prop
  | .inl true, .inl _ => True
  | .inl true, .inr _ => False
  | .inl false, .inl _ => False
  | .inl false, .inr _ => True
  | .inr w, .inl A => ∃ B ∈ C', π B = A.1 ∧ w.1 ∈ B
  | .inr w, .inr A => w.1 ∈ A.1

/-- the vertices of the slab -/
def xs' (v : S → W → EV n) (p : S → Finset W → EV n) (p' : S → Finset W' → EV n) (C : Finset (Finset W)) (C' : Finset (Finset W')) (r : W) (r' : W') (y : S) : {A // A ∈ C ∧ r ∈ A} ⊕ {A // A ∈ C' ∧ r' ∈ A} → EV (n + 1)
  | .inl A => up 0 (p y A.1)
  | .inr A => up (v y r ⬝ᵥ p' y A.1) (p' y A.1)

/-- the forms of the slab; k is the value of p' at r -/
noncomputable def fs' (v : S → W → EV n) (v' : S → W' → EV n) (p : S → Finset W → EV n) (p' : S → Finset W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (r : W) (r' : W') (k : S → ℝ) (y : S) : Bool ⊕ Lk C' r' → EV (n + 1)
  | .inl true => up 1 0
  | .inl false => up (-1) (v y r)
  | .inr w => up ((p' y (lc w) ⬝ᵥ v' y w.1) * (k y)⁻¹ - p y (π (lc w)) ⬝ᵥ v' y w.1) ((p y (π (lc w)) ⬝ᵥ v' y w.1) • v y r - v' y w.1)

include T P G T' P' G' R in
/-- LEMMA 5.2 IN ONE STEP: a fan and a refinement, both with strictly convex functions (the support functions of two polytopes), and a common ray r: the two facets with the normal r are the ends of a slab -/
theorem slab_rf [Nonempty S] (hF : FunCls F) {A0 : Finset W} (hA0 : A0 ∈ C) {r : W} (hr : r ∈ A0) {r' : W'} (ur : Us C' r') {t : S → ℝ} (t0 : ∀ y, 0 < t y) (e : ∀ y, v' y r' = t y • v y r)
    (o1 : ∀ y, ∀ A ∈ C, r ∈ A → p y A ⬝ᵥ v y r = 1) {k : S → ℝ} (kF : k ∈ F) (k0 : ∀ y, 0 < k y) (o2 : ∀ y, ∀ A ∈ C', r' ∈ A → p' y A ⬝ᵥ v y r = k y) :
    Slab F (fun y => v y r) (fun y (A : {A // A ∈ C ∧ r ∈ A}) => p y A.1) fun y (A : {A // A ∈ C' ∧ r' ∈ A}) => p' y A.1 := by
  classical
  obtain ⟨B0, hB0, hr0⟩ := ur
  have usw : ∀ w : Lk C' r', Us C' w.1 := fun w => ⟨_, (lcs w).1, (lcs w).2.2⟩
  -- r is in the old cell of each new cell at r'
  have rπ : ∀ A ∈ C', r' ∈ A → r ∈ π A := fun A hA h => by
    obtain ⟨y0⟩ := ‹Nonempty S›
    refine T.mem_of y0 hA0 (R A hA).1 hr ?_
    have := ((R A hA).2 y0 r' h).smul (inv_pos.2 (t0 y0)).le
    rwa [e, smul_smul, inv_mul_cancel₀ (t0 y0).ne', one_smul] at this
  have inc : ∀ y (w : Lk C' r'), InS (v y) (π (lc w)) (v' y w.1) := fun y w => (R _ (lcs w).1).2 y _ (lcs w).2.2
  -- the values of the forms at the vertices
  have a1 : ∀ y (w : Lk C' r') (A : {A // A ∈ C ∧ r ∈ A}), fs' v v' p p' C' π r r' k y (.inr w) ⬝ᵥ xs' v p p' C C' r r' y (.inl A) = p y (π (lc w)) ⬝ᵥ v' y w.1 - p y A.1 ⬝ᵥ v' y w.1 := fun y w A => by
    simp only [fs', xs']
    rw [up_dot, mul_zero, zero_add, sub_dotProduct, smul_dotProduct, dotProduct_comm (v y r), o1 y A.1 A.2.1 A.2.2, smul_eq_mul, mul_one, dotProduct_comm (v' y w.1)]
  have a2 : ∀ y (w : Lk C' r') (A : {A // A ∈ C' ∧ r' ∈ A}), fs' v v' p p' C' π r r' k y (.inr w) ⬝ᵥ xs' v p p' C C' r r' y (.inr A) = p' y (lc w) ⬝ᵥ v' y w.1 - p' y A.1 ⬝ᵥ v' y w.1 := fun y w A => by
    simp only [fs', xs']
    have := (k0 y).ne'
    rw [up_dot, sub_dotProduct, smul_dotProduct, dotProduct_comm (v y r), o2 y A.1 A.2.1 A.2.2, smul_eq_mul, dotProduct_comm (v' y w.1)]
    field_simp; ring
  have b1 : ∀ y A, fs' v v' p p' C' π r r' k y (.inl true) ⬝ᵥ xs' v p p' C C' r r' y (.inl A) = 0 := fun y A => by simp only [fs', xs']; rw [up_dot, zero_dotProduct, mul_zero, zero_add]
  have b2 : ∀ y A, fs' v v' p p' C' π r r' k y (.inl true) ⬝ᵥ xs' v p p' C C' r r' y (.inr A) = k y := fun y A => by simp only [fs', xs']; rw [up_dot, zero_dotProduct, one_mul, add_zero, dotProduct_comm, o2 y A.1 A.2.1 A.2.2]
  have b3 : ∀ y A, fs' v v' p p' C' π r r' k y (.inl false) ⬝ᵥ xs' v p p' C C' r r' y (.inl A) = 1 := fun y A => by simp only [fs', xs']; rw [up_dot, mul_zero, zero_add, dotProduct_comm, o1 y A.1 A.2.1 A.2.2]
  have b4 : ∀ y A, fs' v v' p p' C' π r r' k y (.inl false) ⬝ᵥ xs' v p p' C C' r r' y (.inr A) = 0 := fun y A => by simp only [fs', xs']; rw [up_dot]; ring
  have nn : ∀ y f i, 0 ≤ fs' v v' p p' C' π r r' k y f ⬝ᵥ xs' v p p' C C' r r' y i := by
    rintro y ((_ | _) | w) (A | A)
    · rw [b3]; exact zero_le_one
    · rw [b4]
    · rw [b1]
    · rw [b2]; exact (k0 y).le
    · rw [a1, sub_nonneg]; exact le_max T P G y (R _ (lcs w).1).1 A.2.1 (inc y w)
    · rw [a2, sub_nonneg]; exact le_max T' P' G' y (lcs w).1 A.2.1 (InS.ray (lcs w).2.2)
  have tb : ∀ y f i, fs' v v' p p' C' π r r' k y f ⬝ᵥ xs' v p p' C C' r r' y i = 0 ↔ Zs C C' π r r' f i := by
    rintro y ((_ | _) | w) (A | A)
    · rw [b3]; simp [Zs]
    · rw [b4]; simp [Zs]
    · rw [b1]; simp [Zs]
    · rw [b2]; simp [Zs, (k0 y).ne']
    · rw [a1, sub_eq_zero, eq_comm, eq_cone T P G y A.2.1 (R _ (lcs w).1).1 (inc y w)]
      exact ⟨fun h => tabc T T' P' G' R y A.2.1 (usw w) h, fun ⟨B, hB, e', wB⟩ => e' ▸ (R B hB).2 y _ wB⟩
    · rw [a2, sub_eq_zero, eq_comm, eq_cone T' P' G' y A.2.1 (lcs w).1 (InS.ray (lcs w).2.2)]
      exact ⟨fun h => T'.mem_of y (lcs w).1 A.2.1 (lcs w).2.2 h, fun h => InS.ray h⟩
  -- each form is not 0 at some vertex
  have fz : ∀ f, ∃ i, ¬ Zs C C' π r r' f i := by
    rintro ((_ | _) | w)
    · exact ⟨.inl ⟨A0, hA0, hr⟩, id⟩
    · exact ⟨.inr ⟨B0, hB0, hr0⟩, id⟩
    · obtain ⟨y0⟩ := ‹Nonempty S›
      obtain ⟨D, hD, h1, h2⟩ := sep T' P' G' y0 (lcs w).1 (lcs w).2.1 w.2.1
      exact ⟨.inr ⟨D, hD, h1⟩, h2⟩
  -- the zeros tell the vertex
  have inj : ∀ i i', (∀ f, Zs C C' π r r' f i → Zs C C' π r r' f i') → i = i' := by
    obtain ⟨y0⟩ := ‹Nonempty S›
    rintro (A | A) (A' | A') h
    · refine congrArg _ (Subtype.ext ?_)
      by_contra ne
      obtain ⟨q, q0, hq, -⟩ := T.fac' y0 A.2.1 A'.2.1 ne
      obtain ⟨B, hB, e', rB⟩ := tabc T T' P' G' R y0 A.2.1 (w' := r') ⟨B0, hB0, hr0⟩ (by rw [e]; exact (InS.ray A.2.2).smul (t0 y0).le)
      refine q0 (T'.ext y0 hB fun w hw => ?_)
      rw [zero_dotProduct]
      have k1 : InS (v y0) A.1 (v' y0 w) := e' ▸ (R B hB).2 y0 w hw
      have k2 : InS (v y0) A'.1 (v' y0 w) := by
        by_cases wr : w = r'
        · rw [wr, e]; exact (InS.ray A'.2.2).smul (t0 y0).le
        · obtain ⟨B', hB', e'', wB'⟩ := h (.inr ⟨w, wr, B, hB, rB, hw⟩) ⟨B, hB, e', hw⟩
          exact e'' ▸ (R B' hB').2 y0 w wB'
      obtain ⟨b, -, bA, eb⟩ := T.ftf y0 _ A.2.1 _ A'.2.1 _ k1 k2
      rw [eb, dotProduct_sum]; refine Finset.sum_eq_zero fun u _ => ?_
      by_cases k : b u = 0
      · rw [k, zero_smul, dotProduct_zero]
      · have := Finset.mem_inter.1 (bA u k)
        rw [dotProduct_smul, (hq u this.1).2.2 this.2, smul_zero]
    · exact (h (.inl true) trivial).elim
    · exact (h (.inl false) trivial).elim
    · refine congrArg _ (Subtype.ext (T'.sub_eq y0 A.2.1 A'.2.1 fun w hw => ?_))
      by_cases wr : w = r'
      · rw [wr]; exact A'.2.2
      · exact h (.inr ⟨w, wr, A.1, A.2.1, A.2.2, hw⟩) hw
  have pos : ∀ y, ∃ l : EV (n + 1), ∀ f, 0 < l ⬝ᵥ fs' v v' p p' C' π r r' k y f := fun y => ⟨∑ i, xs' v p p' C C' r r' y i, fun f => by
    obtain ⟨i, hi⟩ := fz f
    rw [dotProduct_comm, dotProduct_sum]
    exact Finset.sum_pos' (fun i _ => nn y f i) ⟨i, mem_univ _, lt_of_le_of_ne (nn y f i) fun q => hi ((tb y f i).1 q.symm)⟩⟩
  -- a form that is >= 0 at the vertices is a sum of the forms of the slab
  have co : ∀ y z, (∀ i, 0 ≤ xs' v p p' C C' r r' y i ⬝ᵥ z) → InC (fs' v v' p p' C' π r r' k y) z := fun y z hz => by
    obtain ⟨l, hl⟩ := pos y
    refine PT4.Du.farkas _ l hl z fun (g : EV (n + 1)) hg => ?_
    obtain ⟨N, N0, A, hA, rA, kA⟩ := near T' P' G' y hB0 hr0 (-Fin.tail z)
    have z1 := hz (.inl ⟨π A, (R A hA).1, rπ A hA rA⟩)
    have z2 := hz (.inr ⟨A, hA, rA⟩)
    have g1 := hg (.inl true)
    have g2 := hg (.inl false)
    simp only [xs'] at z1 z2
    simp only [fs'] at g1 g2
    rw [← up_eta z, up_dot] at z1 z2
    rw [← up_eta g, up_dot] at g1 g2
    rw [← up_eta g, ← up_eta z, up_dot]

    rw [dotProduct_comm (v y r), o2 y A hA rA] at z2
    rw [mul_one, dotProduct_zero, add_zero] at g1
    have kp := k0 y
    have ki : (k y)⁻¹ * k y = 1 := inv_mul_cancel₀ kp.ne'
    -- the form that is >= 0 on the cell A
    have key := kA.dot (q := (g 0 * (k y)⁻¹) • p' y A + (Fin.tail g ⬝ᵥ v y r - g 0) • p y (π A) - Fin.tail g) fun w hw => by
      rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      by_cases wr : w = r'
      · rw [wr, e, dotProduct_smul, dotProduct_smul, dotProduct_smul, o2 y A hA rA, o1 y _ (R A hA).1 (rπ A hA rA), smul_eq_mul, smul_eq_mul, smul_eq_mul]
        refine le_of_eq ?_
        linear_combination (- g 0 * t y) * ki
      · have := hg (.inr ⟨w, wr, A, hA, rA, hw⟩)
        simp only [fs'] at this
        rw [← up_eta g, up_dot] at this
        have l := lcs (C' := C') (r' := r') ⟨w, wr, A, hA, rA, hw⟩
        rw [P'.ag y _ l.1 A hA w l.2.2 hw, P.agr T y (R _ l.1).1 (R A hA).1 ((R _ l.1).2 y w l.2.2) ((R A hA).2 y w hw), dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
        linarith
    rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_neg, dotProduct_neg, dotProduct_neg,
      e, dotProduct_smul, dotProduct_smul, dotProduct_smul, o2 y A hA rA, o1 y _ (R A hA).1 (rπ A hA rA)] at key
    simp only [smul_eq_mul, mul_one] at key
    have h1 : 0 ≤ (g 0 * (k y)⁻¹) * (k y * z 0 + p' y A ⬝ᵥ Fin.tail z) := mul_nonneg (mul_nonneg g1 (inv_pos.2 kp).le) z2
    have h2 : 0 ≤ (Fin.tail g ⬝ᵥ v y r - g 0) * (0 * z 0 + p y (π A) ⬝ᵥ Fin.tail z) := mul_nonneg (by linarith) z1
    have h3 : (g 0 * (k y)⁻¹) * (k y * z 0) = g 0 * z 0 := by linear_combination (g 0 * z 0) * ki
    have h4 : g 0 * (k y)⁻¹ * (N * (t y * k y)) = g 0 * (N * t y) := by linear_combination (g 0 * N * t y) * ki
    nlinarith
  obtain ⟨Q, Q1, Q2, Q3⟩ := reps (Zs C C' π r r')
  have pol : ∀ y, Pol (xs' v p p' C C' r r' y) fun f : Q => fs' v v' p p' C' π r r' k y f.1 := fun y => by
    have := PT4.Jl.Pol.sw (cone_pol (x := fs' v v' p p' C' π r r' k y) (m := xs' v p p' C C' r r' y) (Z := fun i f => Zs C C' π r r' f i) (fun i f => by rw [dotProduct_comm]; exact nn y f i) (fun i f => by rw [dotProduct_comm]; exact tb y f i) (pos y)
      (span_top fun z hz => by
        have z0 := hz (.inl true)
        have z1 := hz (.inl false)
        simp only [fs'] at z0 z1
        rw [← up_eta z, up_dot] at z0 z1
        simp only [up_zero, up_tail, mul_one, dotProduct_zero, add_zero] at z0 z1
        rw [z0, zero_mul, zero_add] at z1
        have : Fin.tail z = 0 := T'.ext y hB0 fun w hw => by
          rw [zero_dotProduct]
          by_cases wr : w = r'
          · rw [wr, e, dotProduct_smul, z1, smul_zero]
          · have := hz (.inr ⟨w, wr, B0, hB0, hr0, hw⟩)
            simp only [fs'] at this
            rw [← up_eta z, up_dot] at this
            rw [z0, zero_mul, zero_add, dotProduct_sub, dotProduct_smul, z1, smul_zero, zero_sub, neg_eq_zero] at this
            exact this
        rw [← up_eta z, z0, this]
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [PT4.Jl.up])
      (fun i => by rcases i with A | A; exacts [⟨.inl false, id⟩, ⟨.inl true, id⟩]) (co y) (A := Q) (B := univ) Q1 Q2 Q3
      (fun i _ i' h f hf => by rw [inj i i' h]; exact hf) (fun i _ => ⟨i, mem_univ _, fun _ => Iff.rfl⟩) fun i _ i' _ h => inj i i' fun f => (h f).1)
    exact pol_reix this (Equiv.subtypeUnivEquiv fun i => mem_univ i).symm (Equiv.refl _)
  -- the two ends are facets
  have m0 : (.inl true : Bool ⊕ Lk C' r') ∈ Q := by
    obtain ⟨f, hf, h⟩ := Q2 (.inl true) (by
      rintro ((_ | _) | w) h i hi
      · exact (h (.inl ⟨A0, hA0, hr⟩) trivial).elim
      · exact hi
      · obtain ⟨y0⟩ := ‹Nonempty S›
        exfalso
        obtain ⟨c, c0, hc⟩ := rayof T P G y0 hA0 hr (z := v' y0 w.1) fun D hD hr' => by
          obtain ⟨B, hB, e', wB⟩ := h (.inl ⟨D, hD, hr'⟩) trivial
          have e' : π B = D := e'
          exact e' ▸ (R B hB).2 y0 _ wB
        have c1 : c ≠ 0 := by rintro rfl; exact ray_ne T' y0 (lcs w).1 (lcs w).2.2 (by rw [hc, zero_smul])
        refine w.2.1 (T'.inj y0 (lcs w).1 (lcs w).1 (lcs w).2.1 (lcs w).2.2 (t := c * (t y0)⁻¹) (mul_pos (lt_of_le_of_ne c0 c1.symm) (inv_pos.2 (t0 y0))) ?_)
        rw [hc, e, smul_smul, inv_mul_cancel_right₀ (t0 y0).ne'])
    rcases f with (_ | _) | w
    · exact ((h (.inl ⟨A0, hA0, hr⟩)).2 trivial).elim
    · exact hf
    · exact ((h (.inr ⟨lc w, (lcs w).1, (lcs w).2.1⟩)).1 (lcs w).2.2).elim
  have m1 : (.inl false : Bool ⊕ Lk C' r') ∈ Q := by
    obtain ⟨f, hf, h⟩ := Q2 (.inl false) (by
      rintro ((_ | _) | w) h i hi
      · exact hi
      · exact (h (.inr ⟨B0, hB0, hr0⟩) trivial).elim
      · obtain ⟨y0⟩ := ‹Nonempty S›
        exfalso
        obtain ⟨D, hD, h1, h2⟩ := sep T' P' G' y0 (lcs w).1 (lcs w).2.1 w.2.1
        exact h2 (h (.inr ⟨D, hD, h1⟩) trivial))
    rcases f with (_ | _) | w
    · exact hf
    · exact ((h (.inl ⟨A0, hA0, hr⟩)).1 trivial).elim
    · exact ((h (.inl ⟨π (lc w), (R _ (lcs w).1).1, rπ _ (lcs w).1 (lcs w).2.1⟩)).1 ⟨_, (lcs w).1, rfl, (lcs w).2.2⟩).elim
  refine ⟨_, Q, inferInstance, inferInstance, xs' v p p' C C' r r', fun y f => fs' v v' p p' C' π r r' k y f.1, fun f i => Zs C C' π r r' f.1 i, Sum.inl, Sum.inr, ⟨_, m0⟩, ⟨_, m1⟩,
    ⟨pol, fun y f i => tb y f.1 i, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun _ => id, Sum.inl_injective, Sum.inr_injective⟩
  · rintro (A | A)
    · exact CV.up (cls_zero hF) (P.cv _ A.2.1)
    · exact CV.up (CV.dot hF (T.xF hA0 hr) (P'.cv _ A.2.1)) (P'.cv _ A.2.1)
  · rintro ⟨(_ | _) | w, _⟩
    · exact CV.up (by simpa using cls_nat hF (-1)) (T.xF hA0 hr)
    · exact CV.up (cls_one hF) (CV.zero hF)
    · have c1 : (fun y => p y (π (lc w)) ⬝ᵥ v' y w.1) ∈ F := CV.dot hF (P.cv _ (R _ (lcs w).1).1) (T'.xF (lcs w).1 (lcs w).2.2)
      have c2 : (fun y => p' y (lc w) ⬝ᵥ v' y w.1) ∈ F := CV.dot hF (P'.cv _ (lcs w).1) (T'.xF (lcs w).1 (lcs w).2.2)
      exact CV.up (cls_sub hF (hF.mul _ c2 _ (hF.inv _ kF fun y => (k0 y).ne')) c1) (CV.sub hF (CV.smul hF c1 (T.xF hA0 hr)) (T'.xF (lcs w).1 (lcs w).2.2))
  · rintro (A | A)
    · exact ⟨fun _ => ⟨A, rfl⟩, fun _ => trivial⟩
    · exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
  · rintro (A | A)
    · exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
    · exact ⟨fun _ => ⟨A, rfl⟩, fun _ => trivial⟩
  · intro h; have := congrArg Subtype.val h; simp at this

end

end PT4.Cg
