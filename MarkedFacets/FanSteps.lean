/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Subdivision

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Steps 12.d and 12.f: relatively simplicial refinements and the maximum with one table

`step_derived` is Step 12.d and `step_maximum` is Step 12.f, obtained from `PT4.Ca.derived` and
`PT4.Ca.cutLemma`. The rest of the file is the dictionary between the printed notions and the
library notions.

DICTIONARY.
* "fan with one table" = `PT4.Ca.TFan F v C`: rays `v y w`, one list `C` of cells (sets of ray
  names) for all `y`; each cell is a family of pointed full cones with ONE incidence table of rays
  and facets, rays AND FACET FORMS in the class `F`; the cells cover the space and meet in common
  faces. DIFFERENCE: the print defines a body cone by the rays and the list of faces only and then
  shows that each facet has a tame form (a determinant). That sentence is not proved here; the
  library notion asks for the forms.
* "tame" = belonging to a class `F` with `PT4.Jc.FunCls F`; `S` is any type (more general than a
  closed semialgebraic set).
* "piecewise linear function" = `PLf F v C p`; `p y G` is the form on the cell `G`.
* "marked cells, pairwise without a common ray" = `Mrk C c`.
* "relatively simplicial" = `RelSimp` below (printed form).
* "`n_W`" = `Normal`; "bend" `κ` = the scalar with `p G' - p G = κ • n_W` (`bend_exists`).
* "strictly convex" = `SC` (positive difference of the forms at the rays off the wall);
  `bend_pos` turns it into positive bends.
* "refinement" = `Refinement` below (printed form, with the clause on the smallest old cone).
* "piece of an old wall `W = G ∩ G'`" = a wall `A, A'` of the new fan whose common rays lie in the
  cone over `G ∩ G'`; `piece` shows that then `A, A'` lie in `G, G'` (one in each).

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `step_derived` SAME, `step_maximum` SAME.
-/

open Finset Matrix Module PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacets.FanSteps

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  {v : S → W → EV n} {C : Finset (Finset W)}
  {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')}
  {π : Finset W' → Finset W}

/-- `n_W` for the wall from `G` to `G'`: a form that is 0 on the wall and positive on the rest of
`G'`. -/
def Normal (u : W → EV n) (G G' : Finset W) (m : EV n) : Prop :=
  (∀ w ∈ G, w ∈ G' → m ⬝ᵥ u w = 0) ∧ ∀ w ∈ G', w ∉ G → 0 < m ⬝ᵥ u w

/-- The printed "relatively simplicial": the marked rays of each cell `G` are the rays `R` of a
face of ONE marked cell, or `R = ∅`; the unmarked generators of `G` are independent modulo the
span of `R`. -/
def RelSimp {J : Type} (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) : Prop :=
  ∀ G ∈ C, ∃ R : Finset W, R ⊆ G ∧ (∀ w ∈ G, w ∈ R ↔ ∃ j, w ∈ c j) ∧
    (R = ∅ ∨ ∃ j, R ⊆ c j ∧ ∀ y, ∃ q : EV n, ∀ w ∈ c j, 0 ≤ q ⬝ᵥ v y w ∧ (q ⬝ᵥ v y w = 0 ↔ w ∈ R)) ∧
    ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → w ∈ G ∧ w ∉ R) →
      ∑ w, b w • v y w ∈ Submodule.span ℝ (v y '' (R : Set W)) → ∀ w, b w = 0

/-- The printed "refinement": a fan with one table, each new cell in an old cell, and for each new
cone (rays `t` of a new cell) one name `Z`, the same for all `y`, of the smallest old cone that
contains it: `Z` is a face of an old cell, contains the new cone, and lies in every face of every
old cell that contains the new cone. -/
def Refinement (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (v' : S → W' → EV n)
    (C' : Finset (Finset W')) (π : Finset W' → Finset W) : Prop :=
  TFan F v' C' ∧ Rf v C v' C' π ∧
    ∀ B ∈ C', ∀ t ⊆ B, ∃ Z : Finset W, ∀ y,
      (∃ G ∈ C, Z ⊆ G ∧ ∃ q : EV n, ∀ u ∈ G, 0 ≤ q ⬝ᵥ v y u ∧ (q ⬝ᵥ v y u = 0 ↔ u ∈ Z)) ∧
      (∀ w ∈ t, InS (v y) Z (v' y w)) ∧
      ∀ G ∈ C, ∀ Q ⊆ G, (∃ q : EV n, ∀ u ∈ G, 0 ≤ q ⬝ᵥ v y u ∧ (q ⬝ᵥ v y u = 0 ↔ u ∈ Q)) →
        (∀ w ∈ t, InS (v y) Q (v' y w)) → Z ⊆ Q

/-- PRINT: "(helper, not a printed statement) a cone over some rays of a cell lies in the cone over more rays."

PROOF. The same coefficients serve.

FIDELITY. Library notion `InS`. -/
theorem InS.mono' {u : W → EV n} {A B : Finset W} (h : A ⊆ B) {x : EV n} (hx : InS u A x) : InS u B x := by
  obtain ⟨b, b0, bA, e⟩ := hx
  exact ⟨b, b0, fun w k => h (bA w k), e⟩

/-- PRINT: "(helper) the cells are the cones of dimension d."

PROOF. If `A ⊂ A'`, the form of `fac'` is positive at a ray of `A` outside `A'`.

FIDELITY. So no cell lies in another. -/
theorem not_nested (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (h : A ⊆ A') : A = A' := by
  by_contra ne
  obtain ⟨q, -, hq, w, hw, p⟩ := T.fac' y hA hA' ne
  exact p.ne' ((hq w hw).2.2 (h hw))

/-- PRINT: "(helper, not a printed statement) a form with a positive value is not 0."

PROOF. The zero form is 0 everywhere.

FIDELITY. Linear algebra. -/
theorem ne_zero_of_pos {q x : EV n} (h : 0 < q ⬝ᵥ x) : q ≠ 0 := fun r => by
  rw [r, zero_dotProduct] at h; exact lt_irrefl _ h

/-- PRINT: "(helper, not a printed statement) the cells are closed and finite in number."

PROOF. Infinitely many of the points `x + d/(k+1)` lie in one cell; pass to the limit in its facet inequalities.

FIDELITY. Holds for every property `P` of cells. -/
theorem limit_cell (T : TFan F v C) (y : S) (x d : EV n) (P : Finset W → Prop)
    (h : ∀ t : ℝ, 0 < t → ∃ A ∈ C, P A ∧ InS (v y) A (x + t • d)) : ∃ A ∈ C, P A ∧ InS (v y) A x := by
  have h' : ∀ k : ℕ, ∃ A : {A // A ∈ C}, P A.1 ∧ InS (v y) A.1 (x + (1 / ((k : ℝ) + 1)) • d) := fun k => by
    obtain ⟨A, hA, p, i⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨⟨A, hA⟩, p, i⟩
  choose f hf using h'
  obtain ⟨A, hA⟩ := Finite.exists_infinite_fiber f
  have inf : (f ⁻¹' {A}).Infinite := Set.infinite_coe_iff.1 hA
  obtain ⟨k0, hk0⟩ := inf.nonempty
  refine ⟨A.1, A.2, hk0 ▸ (hf k0).1, ?_⟩
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A.1 A.2
  refine InS.sub.2 ((H.pol y).comp _ fun g => ?_)
  by_contra neg
  push Not at neg
  obtain ⟨N, hN⟩ := exists_nat_gt ((|m y g ⬝ᵥ d|) / (-(m y g ⬝ᵥ x)))
  obtain ⟨k, hk, hNk⟩ := inf.exists_gt N
  have i := (hf k).2
  rw [show f k = A from hk] at i
  have nn : 0 ≤ m y g ⬝ᵥ (x + (1 / ((k : ℝ) + 1)) • d) :=
    i.dot fun w hw => (H.pol y).nn g ⟨w, hw⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at nn
  have k1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have Nk : (N : ℝ) < (k : ℝ) + 1 := by
    have : (N : ℝ) < k := by exact_mod_cast hNk
    linarith
  have lt := hN.trans Nk
  rw [div_lt_iff₀ (by linarith)] at lt
  have le := le_abs_self (m y g ⬝ᵥ d)
  have : 1 / ((k : ℝ) + 1) * (m y g ⬝ᵥ d) < -(m y g ⬝ᵥ x) := by
    rw [one_div_mul_eq_div, div_lt_iff₀ k1]; nlinarith
  linarith

/-- PRINT: "(helper for the word) a refinement: each new cone lies in an old cone."

PROOF. Add a small multiple of the sum of the rays of `G` to `p`: all coefficients on `G` are positive, so a new cell with this point lies in `G`; then `limit_cell`.

FIDELITY. The new cells with `π B = G` cover `G`. -/
theorem cover_old (R : Rf v C v' C' π) (T : TFan F v C) (T' : TFan F v' C') (y : S) {G : Finset W}
    (hG : G ∈ C) {p : EV n} (hp : InS (v y) G p) : ∃ B ∈ C', π B = G ∧ InS (v' y) B p := by
  refine limit_cell T' y p (∑ u ∈ G, v y u) (fun B => π B = G) fun t t0 => ?_
  obtain ⟨B, hB, i⟩ := T'.cov y (p + t • ∑ u ∈ G, v y u)
  refine ⟨B, hB, ?_, i⟩
  obtain ⟨b, b0, bG, e⟩ := hp
  let b' : W → ℝ := fun w => b w + if w ∈ G then t else 0
  have e' : p + t • ∑ u ∈ G, v y u = ∑ w, b' w • v y w := by
    simp only [b', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum, ← e]
  have b'0 : ∀ w, 0 ≤ b' w := fun w => add_nonneg (b0 w) (by split_ifs <;> linarith)
  have b'G : ∀ w, b' w ≠ 0 → w ∈ G := fun w k => by
    by_contra r
    apply k
    have : b w = 0 := by_contra fun q => r (bG w q)
    simp [b', this, r]
  have inB := R.up hB i
  rw [e'] at inB
  have sub := T.supp y hG (R B hB).1 b'0 b'G inB
  refine (not_nested T y hG (R B hB).1 fun w hw => sub w ?_).symm
  have : 0 < b' w := by
    simp only [b', if_pos hw]; linarith [b0 w]
  exact this.ne'

/-- PRINT: "(helper for) the smallest old cone that contains it has the same name for all y."

PROOF. By `cover_old` and because a ray in a cone of a cell is a ray of it.

FIDELITY. The right side does not depend on `y`. -/
theorem ray_cells (R : Rf v C v' C' π) (T : TFan F v C) (T' : TFan F v' C') (y : S) {B : Finset W'}
    (hB : B ∈ C') {w : W'} (hw : w ∈ B) {G : Finset W} (hG : G ∈ C) :
    InS (v y) G (v' y w) ↔ ∃ B' ∈ C', π B' = G ∧ w ∈ B' := by
  constructor
  · intro h
    obtain ⟨B', hB', e, i⟩ := cover_old R T T' y hG h
    exact ⟨B', hB', e, T'.mem_of y hB hB' hw i⟩
  · rintro ⟨B', hB', rfl, hw'⟩
    exact (R B' hB').2 y w hw'

/-- PRINT: "A refinement of a fan with one table is a fan with one table such that each new cone lies in an old cone, and the smallest old cone that contains it has the same name for all y."

PROOF. `Z` is the set of rays in all old cells that contain the new cone; this set of cells is the same for all `y` (`ray_cells`). `Z` is a face (sum of the face forms) and contains the cone (`supp`). If a face `Q` of `G` contains the cone, `x` the sum of its rays and `u ∈ Z`: points `x + s(x-u)` with `s>0` lie in a cell with `x`, hence with `u`, so in `G`, so the form of `Q` is 0 at `u`.

FIDELITY. Conclusion is the printed definition (`Refinement`); hypotheses are the library facts `Rf` and the two fans. -/
theorem refinement (T : TFan F v C) (T' : TFan F v' C') (R : Rf v C v' C' π) :
    Refinement F v C v' C' π := by
  classical
  refine ⟨T', R, fun B hB t ht => ?_⟩
  let P : Finset W → Prop := fun H => ∀ w ∈ t, ∃ B' ∈ C', π B' = H ∧ w ∈ B'
  have hP : ∀ y, ∀ H ∈ C, (P H ↔ ∀ w ∈ t, InS (v y) H (v' y w)) := fun y H hH =>
    forall_congr' fun w => forall_congr' fun hw => (ray_cells R T T' y hB (ht hw) hH).symm
  let Z : Finset W := (π B).filter fun u => ∀ H ∈ C, P H → u ∈ H
  refine ⟨Z, fun y => ?_⟩
  have hG0 : π B ∈ C := (R B hB).1
  have P0 : P (π B) := (hP y _ hG0).2 fun w hw => (R B hB).2 y w (ht hw)
  have inZ : ∀ w ∈ t, InS (v y) Z (v' y w) := fun w hw => by
    obtain ⟨b, b0, bA, e⟩ := (R B hB).2 y w (ht hw)
    refine ⟨b, b0, fun u k => Finset.mem_filter.2 ⟨bA u k, fun H hH pH => ?_⟩, e⟩
    have := (hP y H hH).1 pH w hw
    rw [e] at this
    exact T.supp y hG0 hH b0 bA this u k
  refine ⟨?_, inZ, ?_⟩
  · refine ⟨π B, hG0, Finset.filter_subset _ _, ?_⟩
    have q' : ∀ H : Finset W, ∃ q : EV n, H ∈ C → ∀ u ∈ π B, 0 ≤ q ⬝ᵥ v y u ∧ (q ⬝ᵥ v y u = 0 ↔ u ∈ H) := fun H => by
      by_cases h : H ∈ C
      · obtain ⟨q, hq⟩ := T.fac y _ hG0 H h
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun k => absurd k h⟩
    choose q hq using q'
    refine ⟨∑ H ∈ C.filter P, q H, fun u hu => ?_⟩
    have nn : ∀ H ∈ C.filter P, 0 ≤ q H ⬝ᵥ v y u := fun H hH =>
      (hq H (Finset.mem_filter.1 hH).1 u hu).1
    rw [sum_dotProduct]
    refine ⟨Finset.sum_nonneg nn, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg nn]
    constructor
    · intro h
      refine Finset.mem_filter.2 ⟨hu, fun H hH pH => ?_⟩
      exact (hq H hH u hu).2.1 (h H (Finset.mem_filter.2 ⟨hH, pH⟩))
    · intro h H hH
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hH
      exact (hq H h1 u hu).2.2 ((Finset.mem_filter.1 h).2 H h1 h2)
  · rintro G hG Q hQG ⟨q, hq⟩ inQ u hu
    have PG : P G := (hP y G hG).2 fun w hw => InS.mono' hQG (inQ w hw)
    have uG : u ∈ G := (Finset.mem_filter.1 hu).2 G hG PG
    let x : EV n := ∑ w ∈ t, v' y w
    have xQ : InS (v y) Q x := InS.sum _ inQ
    have contains : ∀ H ∈ C, InS (v y) H x → P H := fun H hH hx => by
      refine (hP y H hH).2 fun w hw => ?_
      have rep : ∀ z : W', ∃ b : W → ℝ, z ∈ t → (∀ a, 0 ≤ b a) ∧ (∀ a, b a ≠ 0 → a ∈ π B) ∧ v' y z = ∑ a, b a • v y a := fun z => by
        by_cases k : z ∈ t
        · obtain ⟨b, h⟩ := (R B hB).2 y z (ht k)
          exact ⟨b, fun _ => h⟩
        · exact ⟨0, fun r => absurd r k⟩
      choose b hb using rep
      let s : W → ℝ := fun a => ∑ z ∈ t, b z a
      have es : x = ∑ a, s a • v y a := by
        simp only [x, s, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z hz => (hb z hz).2.2
      have s0 : ∀ a, 0 ≤ s a := fun a => Finset.sum_nonneg fun z hz => (hb z hz).1 a
      have sA : ∀ a, s a ≠ 0 → a ∈ π B := fun a k => by
        obtain ⟨z, hz, kz⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
        exact (hb z hz).2.1 a kz
      rw [es] at hx
      have sub := T.supp y hG0 hH s0 sA hx
      refine ⟨b w, (hb w hw).1, fun a k => sub a ?_, (hb w hw).2.2⟩
      have p : 0 < b w a := lt_of_le_of_ne ((hb w hw).1 a) k.symm
      exact (lt_of_lt_of_le p (Finset.single_le_sum (f := fun z => b z a) (fun z hz => (hb z hz).1 a) hw)).ne'
    obtain ⟨H, hH, ⟨t0, t0p, hmem⟩, hx⟩ :
        ∃ H ∈ C, (∃ s : ℝ, 0 < s ∧ InS (v y) H (x + s • (x - v y u))) ∧ InS (v y) H x := by
      by_contra none
      -- cells that do not have the property do not meet the points near x
      have key := limit_cell T y x (x - v y u)
        (fun A => ∃ s : ℝ, 0 < s ∧ InS (v y) A (x + s • (x - v y u))) (fun s s0 => by
          obtain ⟨A, hA, i⟩ := T.cov y (x + s • (x - v y u))
          exact ⟨A, hA, ⟨s, s0, i⟩, i⟩)
      obtain ⟨A, hA, p, i⟩ := key
      exact none ⟨A, hA, p, i⟩
    have PH : P H := contains H hH hx
    have uH : u ∈ H := (Finset.mem_filter.1 hu).2 H hH PH
    obtain ⟨p, hp⟩ := T.fac y H hH G hG
    have xG : InS (v y) G x := InS.mono' hQG xQ
    have px : p ⬝ᵥ x = 0 := by
      obtain ⟨b, -, bA, e⟩ := T.ftf y H hH G hG x hx xG
      rw [e, dotProduct_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases k : b a = 0
      · rw [k, zero_smul, dotProduct_zero]
      · obtain ⟨a1, a2⟩ := Finset.mem_inter.1 (bA a k)
        rw [dotProduct_smul, (hp a a1).2.2 a2, smul_zero]
    have pu : p ⬝ᵥ v y u = 0 := (hp u uH).2.2 uG
    have zG : InS (v y) G (x + t0 • (x - v y u)) := by
      obtain ⟨b, b0, bA, e⟩ := hmem
      have z : p ⬝ᵥ (x + t0 • (x - v y u)) = 0 := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, px, pu, sub_self, smul_zero, add_zero]
      rw [e, dotProduct_sum] at z
      have nn : ∀ a ∈ (Finset.univ : Finset W), 0 ≤ p ⬝ᵥ (b a • v y a) := fun a _ => by
        rw [dotProduct_smul, smul_eq_mul]
        by_cases k : b a = 0
        · rw [k, zero_mul]
        · exact mul_nonneg (b0 a) (hp a (bA a k)).1
      have zz := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z
      refine ⟨b, b0, fun a k => ?_, e⟩
      have := zz a (Finset.mem_univ a)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (hp a (bA a k)).2.1 ((mul_eq_zero.1 this).resolve_left k)
    have qx : q ⬝ᵥ x = 0 := by
      obtain ⟨b, -, bA, e⟩ := xQ
      rw [e, dotProduct_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases k : b a = 0
      · rw [k, zero_smul, dotProduct_zero]
      · rw [dotProduct_smul, (hq a (hQG (bA a k))).2.2 (bA a k), smul_zero]
    have qz : 0 ≤ q ⬝ᵥ (x + t0 • (x - v y u)) := zG.dot fun a ha => (hq a ha).1
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, qx, zero_add, zero_sub, smul_eq_mul] at qz
    have qu := (hq u uG).1
    have : q ⬝ᵥ v y u = 0 := by nlinarith
    exact (hq u uG).2.1 this

/-! ## Walls and bends -/

/-- PRINT: "For each wall W between G and G' fix a tame form n_W that is 0 on W and positive on the rest of G'."

PROOF. The form of the face `G ∩ G'` of `G'`.

FIDELITY. Existence for each `y`; that the form is tame in `y` is not stated. -/
theorem normal_exists (T : TFan F v C) (y : S) {G G' : Finset W} (h : Wl (v y) C G G') :
    ∃ m : EV n, Normal (v y) G G' m := by
  obtain ⟨q, hq⟩ := T.fac y G' h.2.1 G h.1
  exact ⟨q, fun w hw hw' => (hq w hw').2.2 hw, fun w hw k =>
    lt_of_le_of_ne (hq w hw).1 fun r => k ((hq w hw).2.1 r.symm)⟩

/-- PRINT: "(helper) a wall is a common facet of two cells."

PROOF. Otherwise one cell lies in the other (`not_nested`).

FIDELITY. Each side has a ray off the wall. -/
theorem off_wall (T : TFan F v C) (y : S) {G G' : Finset W} (h : Wl (v y) C G G') : ∃ w ∈ G', w ∉ G := by
  by_contra r
  push Not at r
  exact h.2.2.1 (not_nested T y h.2.1 h.1 r).symm

/-- PRINT: "(helper, not a printed statement) a form that is 0 on the common rays is 0 on their span."

PROOF. Linearity.

FIDELITY. Linear algebra. -/
theorem vanish_span {u : W → EV n} {G G' : Finset W} {q : EV n} (h : ∀ w ∈ G, w ∈ G' → q ⬝ᵥ u w = 0) :
    ∀ z ∈ Submodule.span ℝ (u '' {w | w ∈ G ∧ w ∈ G'}), q ⬝ᵥ z = 0 := fun z hz =>
  (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact h w hw.1 hw.2) : _ ≤ LinearMap.ker (vd q)) hz

/-- PRINT: "The bend κ_W(f) is defined by f_{G'} - f_G = κ_W(f) n_W."

PROOF. Both sides vanish on the hyperplane spanned by the wall.

FIDELITY. For each `y`, existence and uniqueness of `κ`. -/
theorem bend_exists (T : TFan F v C) {p : S → Finset W → EV n} (P : PLf F v C p) (y : S)
    {G G' : Finset W} (h : Wl (v y) C G G') {m : EV n} (hm : Normal (v y) G G' m) :
    ∃! κ : ℝ, p y G' - p y G = κ • m := by
  obtain ⟨w, hw, k⟩ := off_wall T y h
  have m0 : m ≠ 0 := ne_zero_of_pos (hm.2 w hw k)
  obtain ⟨t, ht⟩ := two_on' h.2.2.2 m0 (vanish_span hm.1)
    (vanish_span (q := p y G' - p y G) fun a ha ha' => by
      rw [sub_dotProduct, P.ag y G h.1 G' h.2.1 a ha ha', sub_self])
  exact ⟨t, ht, fun s hs => smul_left_injective ℝ m0 (hs.symm.trans ht)⟩

/-- PRINT: "(helper) f_{G'} - f_G = κ n_W, evaluated at a point."

PROOF. Evaluate.

FIDELITY. `Jp` is the library difference of forms. -/
theorem jp_bend {p : Finset W → EV n} {G G' : Finset W} {m : EV n} {κ : ℝ} (e : p G' - p G = κ • m) (x : EV n) :
    Jp p G G' x = κ * (m ⬝ᵥ x) := by
  unfold Jp; rw [e, smul_dotProduct, smul_eq_mul]

/-- PRINT: "We say that f is strictly convex on the fan if all bends are positive."

PROOF. `SC` gives a positive difference at a ray off the wall, where `n_W > 0`.

FIDELITY. One direction, from the library `SC` to the printed bends. -/
theorem bend_pos (T : TFan F v C) {p : S → Finset W → EV n} (G0 : SC v C p) (y : S)
    {G G' : Finset W} (h : Wl (v y) C G G') {m : EV n} (hm : Normal (v y) G G' m) {κ : ℝ}
    (e : p y G' - p y G = κ • m) : 0 < κ := by
  obtain ⟨w, hw, k⟩ := off_wall T y h
  have := G0 y G G' h w hw k
  rw [jp_bend e] at this
  exact pos_of_mul_pos_left this (hm.2 w hw k).le

/-- PRINT: "(helper) A wall is a common facet of two cells."

PROOF. The wall forms of the three pairs are multiples of one form; the signs on the third cell force this form to be 0 there.

FIDELITY. No third cell contains a piece of a wall. -/
theorem two_cells (T : TFan F v C) (y : S) {G G' H : Finset W} (h : Wl (v y) C G G') (hH : H ∈ C)
    {ι : Type} {I : Set ι} {x : ι → EV n} (rk : finrank ℝ (Submodule.span ℝ (x '' I)) + 1 = n)
    (i1 : ∀ i ∈ I, InS (v y) G (x i)) (i2 : ∀ i ∈ I, InS (v y) G' (x i)) (i3 : ∀ i ∈ I, InS (v y) H (x i)) :
    H = G ∨ H = G' := by
  by_contra r
  push Not at r
  have w1 := wall_up T y h.1 h.2.1 h.2.2.1 rk i1 i2
  have w2 := wall_up T y hH h.1 r.1 rk i3 i1
  have w3 := wall_up T y hH h.2.1 r.2 rk i3 i2
  have rk' : finrank ℝ (Submodule.span ℝ (v y '' {w | w ∈ G ∧ w ∈ G'})) + 1 = n := h.2.2.2
  have z1 : ∀ {A B : Finset W} (q : EV n), (∀ a ∈ A, a ∈ B → q ⬝ᵥ v y a = 0) →
      Submodule.span ℝ (x '' I) = Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ B}) →
      ∀ z ∈ Submodule.span ℝ (x '' I), q ⬝ᵥ z = 0 := fun q hq e z hz => by
    rw [e] at hz; exact vanish_span hq z hz
  obtain ⟨q1, q10, hq1, a, ha, pa⟩ := T.fac' y h.1 h.2.1 h.2.2.1
  have opp1 : ∀ u ∈ G', q1 ⬝ᵥ v y u ≤ 0 := fun u hu => T.opp y h.1 h.2.1 rk' q10 hq1 hu
  obtain ⟨q2, q20, hq2, -⟩ := T.fac' y hH h.1 r.1
  obtain ⟨q3, q30, hq3, -⟩ := T.fac' y hH h.2.1 r.2
  have k1 := z1 q1 (fun u hu hu' => (hq1 u hu).2.2 hu') w1.2
  obtain ⟨c, hc⟩ := two_on' rk q10 k1 (z1 q2 (fun u hu hu' => (hq2 u hu).2.2 hu') w2.2)
  obtain ⟨d, hd⟩ := two_on' rk q10 k1 (z1 q3 (fun u hu hu' => (hq3 u hu).2.2 hu') w3.2)
  have c0 : c ≠ 0 := fun e => q20 (by rw [hc, e, zero_smul])
  have d0 : d ≠ 0 := fun e => q30 (by rw [hd, e, zero_smul])
  have cneg : c < 0 := by
    have := T.opp y hH h.1 w2.1.2.2.2 q20 hq2 ha
    rw [hc, smul_dotProduct, smul_eq_mul] at this
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left this pa) c0
  obtain ⟨b, hb, pb⟩ : ∃ b ∈ G', q1 ⬝ᵥ v y b < 0 := by
    by_contra s
    push Not at s
    exact q10 (T.ext y h.2.1 fun u hu => by
      rw [zero_dotProduct]; exact le_antisymm (opp1 u hu) (s u hu))
  have dpos : 0 < d := by
    have := T.opp y hH h.2.1 w3.1.2.2.2 q30 hq3 hb
    rw [hd, smul_dotProduct, smul_eq_mul] at this
    refine lt_of_le_of_ne ?_ d0.symm
    by_contra s; push Not at s
    exact absurd this (not_le.2 (mul_pos_of_neg_of_neg s pb))
  refine q10 (T.ext y hH fun u hu => ?_)
  rw [zero_dotProduct]
  have a2 := (hq2 u hu).1
  have a3 := (hq3 u hu).1
  rw [hc, smul_dotProduct, smul_eq_mul] at a2
  rw [hd, smul_dotProduct, smul_eq_mul] at a3
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- PRINT: "A piece of an old wall W is a new wall in W."

PROOF. By `two_cells` both new cells lie in `G` or `G'`; if both lay in the same one, the two sides of the new wall would be on one side of the old wall.

FIDELITY. A new wall whose common rays lie in the cone over `G ∩ G'` has one cell in `G` and the other in `G'`; in particular `π A ≠ π A'`. -/
theorem piece (T : TFan F v C) (T' : TFan F v' C') (R : Rf v C v' C' π) (y : S) {G G' : Finset W}
    (h : Wl (v y) C G G') {A A' : Finset W'} (h' : Wl (v' y) C' A A')
    (on : ∀ w ∈ A, w ∈ A' → InS (v y) (G ∩ G') (v' y w)) :
    (π A = G ∧ π A' = G') ∨ (π A = G' ∧ π A' = G) := by
  have i1 : ∀ w ∈ {w | w ∈ A ∧ w ∈ A'}, InS (v y) G (v' y w) := fun w hw =>
    InS.mono' Finset.inter_subset_left (on w hw.1 hw.2)
  have i2 : ∀ w ∈ {w | w ∈ A ∧ w ∈ A'}, InS (v y) G' (v' y w) := fun w hw =>
    InS.mono' Finset.inter_subset_right (on w hw.1 hw.2)
  have hA : π A = G ∨ π A = G' :=
    two_cells T y h (R A h'.1).1 h'.2.2.2 i1 i2 fun w hw => (R A h'.1).2 y w hw.1
  have hA' : π A' = G ∨ π A' = G' :=
    two_cells T y h (R A' h'.2.1).1 h'.2.2.2 i1 i2 fun w hw => (R A' h'.2.1).2 y w hw.2
  have ne : π A ≠ π A' := by
    intro e
    obtain ⟨K, hK, ne, iK⟩ : ∃ K ∈ C, π A ≠ K ∧ ∀ w ∈ {w | w ∈ A ∧ w ∈ A'}, InS (v y) K (v' y w) := by
      by_cases k : π A = G
      · exact ⟨G', h.2.1, k ▸ h.2.2.1, i2⟩
      · exact ⟨G, h.1, k, i1⟩
    have hH := (R A h'.1).1
    have w1 := wall_up T y hH hK ne h'.2.2.2 (fun w hw => (R A h'.1).2 y w hw.1) iK
    obtain ⟨q, q0, hq, -⟩ := T.fac' y hH hK ne
    obtain ⟨p, p0, hp, a, ha, pa⟩ := T'.fac' y h'.1 h'.2.1 h'.2.2.1
    have qs : ∀ z ∈ Submodule.span ℝ (v' y '' {w | w ∈ A ∧ w ∈ A'}), q ⬝ᵥ z = 0 := fun z hz => by
      rw [w1.2] at hz
      exact vanish_span (fun u hu hu' => (hq u hu).2.2 hu') z hz
    obtain ⟨c, hc⟩ := two_on' h'.2.2.2 p0 (vanish_span fun u hu hu' => (hp u hu).2.2 hu') qs
    have c0 : c ≠ 0 := fun e => q0 (by rw [hc, e, zero_smul])
    have qnn : ∀ B : Finset W', B ∈ C' → π B = π A → ∀ u ∈ B, 0 ≤ q ⬝ᵥ v' y u := fun B hB eB u hu =>
      (eB ▸ (R B hB).2 y u hu).dot fun x hx => (hq x hx).1
    have cpos : 0 < c := by
      have := qnn A h'.1 rfl a ha
      rw [hc, smul_dotProduct, smul_eq_mul] at this
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left this pa) c0.symm
    refine p0 (T'.ext y h'.2.1 fun u hu => ?_)
    rw [zero_dotProduct]
    have le := T'.opp y h'.1 h'.2.1 h'.2.2.2 p0 hp hu
    have ge := qnn A' h'.2.1 e.symm u hu
    rw [hc, smul_dotProduct, smul_eq_mul] at ge
    exact le_antisymm le (by nlinarith)
  rcases hA with a | a <;> rcases hA' with b | b
  · exact absurd (a.trans b.symm) ne
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩
  · exact absurd (a.trans b.symm) ne

/-- PRINT: "A piece of an old wall W is a new wall in W, and there we use the old form n_W."

PROOF. `Rf.wall` of the library; the old `n_W` is 0 on the span, and positive at the new rays off the wall because a strictly convex `g` bends there (`Rf.pos`).

FIDELITY. Uses a strictly convex `g` on the old fan, which both steps have. -/
theorem old_wall (T : TFan F v C) (T' : TFan F v' C') (R : Rf v C v' C' π) {g : S → Finset W → EV n}
    (P : PLf F v C g) (G0 : SC v C g) (y : S) {A A' : Finset W'} (h : Wl (v' y) C' A A') (ne : π A ≠ π A') :
    Wl (v y) C (π A) (π A') ∧ (∀ w ∈ A, w ∈ A' → InS (v y) (π A ∩ π A') (v' y w)) ∧
      ∀ m, Normal (v y) (π A) (π A') m → Normal (v' y) A A' m := by
  have w := (R.wall T h ne).1
  refine ⟨w, fun a ha ha' => T.ftf y _ w.1 _ w.2.1 _ ((R A h.1).2 y a ha) ((R A' h.2.1).2 y a ha'), fun m hm => ⟨?_, ?_⟩⟩
  · intro a ha ha'
    have : v' y a ∈ Submodule.span ℝ (v y '' {w | w ∈ π A ∧ w ∈ π A'}) := by
      rw [← (R.wall T h ne).2]; exact Submodule.subset_span ⟨a, ⟨ha, ha'⟩, rfl⟩
    exact vanish_span hm.1 _ this
  · intro a ha k
    obtain ⟨κ, e, -⟩ := bend_exists T P y w hm
    have κ0 := bend_pos T G0 y w hm e
    have p := R.pos T T' P G0 h ne ha k
    rw [jp_bend e] at p
    exact pos_of_mul_pos_right p κ0.le

/-- PRINT: "The fan is relatively simplicial if the marked rays of each cell G are the rays of a face R_G of one marked cell, or R_G=0, and the unmarked generators of G are independent modulo the span of R_G."

PROOF. `R` is the set of marked rays of `G`; by `CSi` they belong to one marked cell, and `R` is a face of it by `fac`; independence is `CSi` applied to the difference of the two combinations.

FIDELITY. Conclusion is the printed definition (`RelSimp`). -/
theorem relSimp {J : Type} {c : J → Finset W} (T : TFan F v C) (M : ∀ j, c j ∈ C) (Q : CSi v C c) :
    RelSimp v C c := by
  classical
  intro G hG
  let R : Finset W := G.filter fun w => ∃ j, w ∈ c j
  refine ⟨R, Finset.filter_subset _ _, fun w hw => by simp [R, hw], ?_, fun y b hb mem w => ?_⟩
  · rcases R.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · exact Or.inl e
    · obtain ⟨aG, j, aj⟩ := Finset.mem_filter.1 ha
      have RG : ∀ w, w ∈ R ↔ w ∈ G ∧ w ∈ c j := fun w => by
        constructor
        · intro hw
          obtain ⟨wG, i, wi⟩ := Finset.mem_filter.1 hw
          have : i = j := (Q G hG).1 i j w wG wi a aG aj
          exact ⟨wG, this ▸ wi⟩
        · rintro ⟨wG, wj⟩
          exact Finset.mem_filter.2 ⟨wG, j, wj⟩
      refine Or.inr ⟨j, fun w hw => ((RG w).1 hw).2, fun y => ?_⟩
      obtain ⟨q, hq⟩ := T.fac y _ (M j) G hG
      refine ⟨q, fun w hw => ⟨(hq w hw).1, ?_⟩⟩
      rw [(hq w hw).2, RG]
      exact ⟨fun k => ⟨k, hw⟩, fun k => k.1⟩
  · by_cases k : b w = 0
    · exact k
    have um : ∀ j, w ∉ c j := fun j wj => (hb w k).2 (Finset.mem_filter.2 ⟨(hb w k).1, j, wj⟩)
    have rep : ∀ z ∈ Submodule.span ℝ (v y '' (R : Set W)), ∃ d : W → ℝ, (∀ a, d a ≠ 0 → a ∈ R) ∧ z = ∑ a, d a • v y a := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        refine ⟨Pi.single a 1, fun x hx => ?_, ?_⟩
        · by_cases e : x = a
          · exact e ▸ ha
          · exact absurd (Pi.single_eq_of_ne e 1) hx
        · rw [Finset.sum_eq_single a]
          · rw [Pi.single_eq_same, one_smul]
          · intro x _ e; rw [Pi.single_eq_of_ne e, zero_smul]
          · simp
      · exact ⟨0, fun a h => absurd rfl h, by simp⟩
      · rintro _ _ _ _ ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
        refine ⟨d + d', fun a h => ?_, by simp [add_smul, Finset.sum_add_distrib]⟩
        by_contra r
        have z1 : d a = 0 := by_contra fun s => r (hd a s)
        have z2 : d' a = 0 := by_contra fun s => r (hd' a s)
        exact h (by simp [z1, z2])
      · rintro t _ _ ⟨d, hd, rfl⟩
        refine ⟨t • d, fun a h => hd a fun s => h (by simp [s]), by simp [mul_smul, Finset.smul_sum]⟩
    obtain ⟨d, hd, e⟩ := rep _ mem
    have dw : d w = 0 := by_contra fun s => (hb w k).2 (hd w s)
    have sup : ∀ a, b a - d a ≠ 0 → a ∈ G := fun a h => by
      by_contra r
      have z1 : b a = 0 := by_contra fun s => r (hb a s).1
      have z2 : d a = 0 := by_contra fun s => r (Finset.mem_filter.1 (hd a s)).1
      exact h (by rw [z1, z2, sub_self])
    have zero : ∑ a, (b a - d a) • v y a = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [e, sub_self]
    have := (Q G hG).2 y (fun a => b a - d a) sup zero w um
    simpa [dw] using this

end

/-! ## The two steps -/

/-- STEP 12.d, "making a fan relatively simplicial".

PRINT: "Let g be strictly convex on a fan with one table and with marked cells, and let ε>0 be
tame. There are a refinement that is relatively simplicial and has the marked cells as cells, and a
strictly convex function g' on it with g'=g on the marked cells, |g'(x)-g(x)| ≤ ε|x|, and
κ(g') ≥ (1-ε)κ_W(g) at each piece of an old wall W."

PROOF. `derived` (stellar subdivisions at the sums of the generators) gives the new fan, `g'` and
the estimates, with bends written as differences of the two forms at the rays. The smallest old
cone of a new cone has one name, because the old cells that contain a new ray are the old cells of
the new cells with this ray (the new cells inside an old cell cover it). On a piece of an old wall
the two new cells lie in the two old cells (`piece`) and the old `n_W` serves for the new wall
(`old_wall`), so the inequality of differences is an inequality of bends.

FIDELITY. The fan notions are those of the dictionary at the top; the one difference is that the
hypothesis "fan with one table" is `TFan`, which includes tame facet forms. "piece of an old wall"
is a new wall with `π A ≠ π A'`; `piece` shows that each new wall in an old wall `W` is of this
kind, with `π A, π A'` the two cells of `W`. The bends exist and are unique (`bend_exists`,
`normal_exists`). `ε` is `e`, `|x|` is `len x`. -/
theorem step_derived (S : Type) (F : Set (S → ℝ)) (hF : FunCls F) (n : ℕ) (W : Type) [Fintype W]
    [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W))
    (c : J → Finset W) (g : S → Finset W → EV n) (e : S → ℝ) (T : TFan F v C) (M : Mrk C c)
    (P : PLf F v C g) (G0 : SC v C g) (eF : e ∈ F) (e0 : ∀ y, 0 < e y) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (π : Finset W' → Finset W) (ι : W → W') (g' : S → Finset W' → EV n),
      Refinement F v C v' C' π ∧ RelSimp v' C' (fun j => (c j).image ι) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' g' ∧ SC v' C' g' ∧
      (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      ∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' →
        Wl (v y) C (π A) (π A') ∧ ∀ m, Normal (v y) (π A) (π A') m → Normal (v' y) A A' m ∧
          ∀ κ κ' : ℝ, g y (π A') - g y (π A) = κ • m → g' y A' - g' y A = κ' • m → (1 - e y) * κ ≤ κ' := by
  obtain ⟨W', f1, f2, v', C', π, ι, g', T', R, K, Q, P', G', m1, m2, m3⟩ :=
    derived S F hF n W J v C c g e T M P G0 eF e0
  refine ⟨W', f1, f2, v', C', π, ι, g', refinement T T' R, relSimp T' K.2.1.1 Q, K, P', G', m1, m2,
    fun y A A' h ne => ?_⟩
  obtain ⟨w, -, nm⟩ := old_wall T T' R P G0 y h ne
  refine ⟨w, fun m hm => ⟨nm m hm, fun κ κ' k k' => ?_⟩⟩
  obtain ⟨a, ha, na⟩ := off_wall T' y h
  have := m3 y A A' h ne a ha
  rw [jp_bend k, jp_bend k', ← mul_assoc] at this
  exact le_of_mul_le_mul_right this ((nm m hm).2 a ha na)

/-- STEP 12.f, "the maximum with one table".

PRINT: "Let Σ, f, l, λ and the rays of fixed sign be as above, let g be strictly convex on Σ, and
let ε>0 be tame. There are a refinement Σ' of Σ that is relatively simplicial with the same marked
cells, a strictly convex function g' on Σ' and a piecewise linear function h on Σ' with: (a)
max(f,l) ≤ h ≤ max(f,l)+ε|x|, with h=max(f,l) on the marked cells and at the rays of fixed sign.
Also g'=g on the marked cells and |g'-g| ≤ ε|x|. (b) Let all rays of the smallest cone of Σ that
contains x be of fixed sign. On each cell of Σ' that contains x we have h=l if λ(x)>0, and h=f if
λ(x)<0. (c) At each piece of a wall W of Σ we have κ(g') ≥ ½κ_W(g), and there is t∈[-1,1] with
κ(h) ≥ (1-t)/2 κ_W(f) + (1+t)/2 κ_W(l) - ε κ_W(g). At all other walls of Σ' we have κ(h) ≥ 0."

"As above": Σ is relatively simplicial with marked cells; λ=l-f; on each marked cell there is one
sign such that at each generator λ is 0 for all y or has this sign for all y; the rays of fixed
sign are all marked rays and some chosen unmarked rays (`X`) at which λ is 0 for all y, positive
for all y, or negative for all y.

PROOF. `cutLemma` with the class of each ray of fixed sign (zero, positive, negative) read from λ.
On a marked cell λ has one sign, so max(f,l) is linear there and the equality at the generators
gives it on the cell. At a ray of fixed sign the equality holds in the new cells inside an old cell
with this ray, hence in each new cell with it. For (b), the rays of a representation of x lie in
the old cell of each new cell that contains x. (c) as in Step 12.d; the other new walls are inside
old cells, with their own `n_W`.

FIDELITY. Dictionary as at the top; the hypothesis "fan with one table" is `TFan` (with tame facet
forms). Of "Σ relatively simplicial" only `CSi v C c` is assumed, which the printed property gives.
λ at the rays is `lam`, fixed by `Vl` as the value of l-f. In (b) "all rays of the smallest cone of
Σ that contains x are of fixed sign" is used in the weaker form: x is a nonnegative combination of
rays of fixed sign of one cell of Σ. The number t may depend on y and on the piece, as printed. -/
theorem step_maximum (S : Type) (F : Set (S → ℝ)) (hF : FunCls F) (n : ℕ) (W : Type) [Fintype W]
    [DecidableEq W] (J : Type) [Fintype J] (v : S → W → EV n) (C : Finset (Finset W))
    (c : J → Finset W) (f l g : S → Finset W → EV n) (lam : S → W → ℝ) (X : Finset W) (e : S → ℝ)
    (T : TFan F v C) (M : Mrk C c) (Q : CSi v C c) (Pf : PLf F v C f) (Pl : PLf F v C l)
    (Pg : PLf F v C g) (G0 : SC v C g) (hlam : Vl v C (fun y A => l y A - f y A) lam)
    (hmark : ∀ j, (∀ w ∈ c j, (∀ y, lam y w = 0) ∨ ∀ y, 0 < lam y w) ∨
      ∀ w ∈ c j, (∀ y, lam y w = 0) ∨ ∀ y, lam y w < 0)
    (hX : ∀ w ∈ X, (∀ y, lam y w = 0) ∨ (∀ y, 0 < lam y w) ∨ ∀ y, lam y w < 0)
    (eF : e ∈ F) (e0 : ∀ y, 0 < e y) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (π : Finset W' → Finset W) (ι : W → W') (g' h : S → Finset W' → EV n),
      Refinement F v C v' C' π ∧ RelSimp v' C' (fun j => (c j).image ι) ∧
      Kp v c v' C' π ι ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ PLf F v' C' h ∧
      -- g'
      (∀ y j, g' y ((c j).image ι) = g y (c j)) ∧
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x → |g' y A' ⬝ᵥ x - g y (π A') ⬝ᵥ x| ≤ e y * len x) ∧
      -- (a)
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x →
        max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) ≤ h y A' ⬝ᵥ x ∧
          h y A' ⬝ᵥ x ≤ max (f y (π A') ⬝ᵥ x) (l y (π A') ⬝ᵥ x) + e y * len x) ∧
      (∀ y j x, InS (v y) (c j) x → h y ((c j).image ι) ⬝ᵥ x = max (f y (c j) ⬝ᵥ x) (l y (c j) ⬝ᵥ x)) ∧
      (∀ y w, (w ∈ X ∨ ∃ j, w ∈ c j) → ∀ G ∈ C, w ∈ G → ∀ B ∈ C', InS (v' y) B (v y w) →
        h y B ⬝ᵥ v y w = max (f y G ⬝ᵥ v y w) (l y G ⬝ᵥ v y w)) ∧
      -- (b)
      (∀ y, ∀ A' ∈ C', ∀ x, InS (v' y) A' x →
        (∃ G ∈ C, ∃ b : W → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ w, b w ≠ 0 → w ∈ G ∧ (w ∈ X ∨ ∃ j, w ∈ c j)) ∧
          x = ∑ w, b w • v y w) →
        (0 < l y (π A') ⬝ᵥ x - f y (π A') ⬝ᵥ x → h y A' = l y (π A')) ∧
          (l y (π A') ⬝ᵥ x - f y (π A') ⬝ᵥ x < 0 → h y A' = f y (π A'))) ∧
      -- (c), pieces of old walls
      (∀ y A A', Wl (v' y) C' A A' → π A ≠ π A' →
        Wl (v y) C (π A) (π A') ∧ ∀ m, Normal (v y) (π A) (π A') m → Normal (v' y) A A' m ∧
          ∀ kf kl kg kg' kh : ℝ, f y (π A') - f y (π A) = kf • m → l y (π A') - l y (π A) = kl • m →
            g y (π A') - g y (π A) = kg • m → g' y A' - g' y A = kg' • m → h y A' - h y A = kh • m →
            kg / 2 ≤ kg' ∧ ∃ t : ℝ, |t| ≤ 1 ∧ (1 - t) / 2 * kf + (1 + t) / 2 * kl - e y * kg ≤ kh) ∧
      -- (c), all other walls
      ∀ y A A', Wl (v' y) C' A A' → π A = π A' → ∀ m, Normal (v' y) A A' m →
        ∀ kh : ℝ, h y A' - h y A = kh • m → 0 ≤ kh := by
  classical
  let fx : W → Prop := fun w => w ∈ X ∨ ∃ j, w ∈ c j
  have three : ∀ w, fx w → (∀ y, lam y w = 0) ∨ (∀ y, 0 < lam y w) ∨ ∀ y, lam y w < 0 := by
    rintro w (h | ⟨j, h⟩)
    · exact hX w h
    · rcases hmark j with k | k
      · rcases k w h with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · rcases k w h with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inr a)
  let τ : W → Cl := fun w => if fx w then
    (if ∀ y, lam y w = 0 then .zero else if ∀ y, 0 < lam y w then .pos else .neg) else .any
  have τfx : ∀ w, τ w ≠ .any ↔ fx w := fun w => by
    simp only [τ]; split_ifs with a b d <;> simp [a]
  have Kτ : Kl τ lam := fun w => by
    by_cases a : fx w
    · by_cases b : ∀ y, lam y w = 0
      · have : τ w = .zero := by simp only [τ, if_pos a, if_pos b]
        rw [this]; exact b
      · by_cases d : ∀ y, 0 < lam y w
        · have : τ w = .pos := by simp only [τ, if_pos a, if_neg b, if_pos d]
          rw [this]; exact d
        · have : τ w = .neg := by simp only [τ, if_pos a, if_neg b, if_neg d]
          rw [this]; exact ((three w a).resolve_left b).resolve_left d
    · have : τ w = .any := by simp only [τ, if_neg a]
      rw [this]; trivial
  have Mτ : Mc τ c := fun j => by
    rcases hmark j with k | k
    · refine Or.inl fun w hw => ?_
      have a : fx w := Or.inr ⟨j, hw⟩
      by_cases b : ∀ y, lam y w = 0
      · exact Or.inl (by simp only [τ, if_pos a, if_pos b])
      · exact Or.inr (by simp only [τ, if_pos a, if_neg b, if_pos ((k w hw).resolve_left b)])
    · refine Or.inr fun w hw => ?_
      have a : fx w := Or.inr ⟨j, hw⟩
      by_cases b : ∀ y, lam y w = 0
      · exact Or.inl (by simp only [τ, if_pos a, if_pos b])
      · have d : ¬ ∀ y, 0 < lam y w := fun d => by
          obtain ⟨y, -⟩ := not_forall.1 b
          exact lt_asymm (d y) ((k w hw).resolve_left b y)
        exact Or.inr (by simp only [τ, if_pos a, if_neg b, if_neg d])
  obtain ⟨W', f1, f2, v', C', π, ι, g', h, T', R, K, Q', P', G', Ph, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    cutLemma S F hF n W J v C c f l g lam τ e T M Q Pf Pl Pg G0 hlam Kτ Mτ eF e0
  refine ⟨W', f1, f2, v', C', π, ι, g', h, refinement T T' R, relSimp T' K.2.1.1 Q', K, P', G', Ph,
    a1, a2, a4, ?_, ?_, ?_, ?_, ?_⟩
  · -- h on the marked cells
    rintro y j x ⟨b, b0, bA, ex⟩
    have val : ∀ w ∈ c j, (l y (c j) - f y (c j)) ⬝ᵥ v y w = lam y w := fun w hw =>
      hlam y _ (M.1 j) w hw
    have lin : ∀ p : S → Finset W → EV n, (∀ w ∈ c j, h y ((c j).image ι) ⬝ᵥ v y w = p y (c j) ⬝ᵥ v y w) →
        h y ((c j).image ι) ⬝ᵥ x = p y (c j) ⬝ᵥ x := fun p hp => by
      rw [ex, dotProduct_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases k : b w = 0
      · rw [k, zero_smul, dotProduct_zero, dotProduct_zero]
      · rw [dotProduct_smul, dotProduct_smul, hp w (bA w k)]
    have inc : InS (v y) (c j) x := ⟨b, b0, bA, ex⟩
    rcases hmark j with k | k
    · have nn : ∀ w ∈ c j, 0 ≤ (l y (c j) - f y (c j)) ⬝ᵥ v y w := fun w hw => by
        rw [val w hw]; rcases k w hw with z | z
        · rw [z y]
        · exact (z y).le
      have le : f y (c j) ⬝ᵥ x ≤ l y (c j) ⬝ᵥ x := by
        have := inc.dot nn; rw [sub_dotProduct] at this; linarith
      rw [max_eq_right le]
      refine lin l fun w hw => ?_
      have := nn w hw; rw [sub_dotProduct] at this
      rw [a5 y j w hw, max_eq_right (by linarith)]
    · have nn : ∀ w ∈ c j, 0 ≤ (f y (c j) - l y (c j)) ⬝ᵥ v y w := fun w hw => by
        have z := val w hw
        rw [sub_dotProduct] at z ⊢
        rcases k w hw with u | u
        · rw [u y] at z; linarith
        · linarith [u y]
      have le : l y (c j) ⬝ᵥ x ≤ f y (c j) ⬝ᵥ x := by
        have := inc.dot nn; rw [sub_dotProduct] at this; linarith
      rw [max_eq_left le]
      refine lin f fun w hw => ?_
      have := nn w hw; rw [sub_dotProduct] at this
      rw [a5 y j w hw, max_eq_left (by linarith)]
  · -- h at the rays of fixed sign
    intro y w hw G hG wG B hB i
    obtain ⟨B0, hB0, eB, i0⟩ := cover_old R T T' y hG (InS.ray wG)
    have := a6 y B0 hB0 w (eB.symm ▸ wG) ((τfx w).2 hw) i0
    rw [eB] at this
    rw [Ph.agr T' y hB hB0 i i0, this]
  · -- (b)
    rintro y A' hA' x hx ⟨G, hG, b, b0, bG, ex⟩
    have inA : InS (v y) (π A') x := R.up hA' hx
    have sup : ∀ w, b w ≠ 0 → w ∈ π A' := by
      rw [ex] at inA
      exact T.supp y hG (R A' hA').1 b0 (fun w k => (bG w k).1) inA
    have := a7 y A' hA' b b0 (fun w k => ⟨sup w k, (τfx w).2 (bG w k).2⟩) (ex ▸ hx)
    rw [← ex] at this
    exact ⟨fun p => this.1 (by linarith), fun p => this.2 (by linarith)⟩
  · -- (c) pieces
    intro y A A' hw ne
    obtain ⟨w, -, nm⟩ := old_wall T T' R Pg G0 y hw ne
    refine ⟨w, fun m hm => ⟨nm m hm, fun kf kl kg kg' kh ef el eg eg' eh => ?_⟩⟩
    obtain ⟨a, ha, na⟩ := off_wall T' y hw
    have pos := (nm m hm).2 a ha na
    have h1 := a3 y A A' hw ne a ha
    rw [jp_bend eg, jp_bend eg'] at h1
    obtain ⟨t, t1, ht⟩ := a8 y A A' hw ne
    have h2 := ht a ha
    rw [jp_bend ef, jp_bend el, jp_bend eg, jp_bend eh] at h2
    refine ⟨le_of_mul_le_mul_right ?_ pos, t, t1, le_of_mul_le_mul_right ?_ pos⟩
    · linarith
    · linarith
  · -- (c) other walls
    intro y A A' hw eq m hm kh eh
    obtain ⟨a, ha, na⟩ := off_wall T' y hw
    have h1 := a9 y A A' hw eq a ha
    rw [jp_bend eh] at h1
    exact nonneg_of_mul_nonneg_left h1 (hm.2 a ha na)

end MarkedFacets.FanSteps
