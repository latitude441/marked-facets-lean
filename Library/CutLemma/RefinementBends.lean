/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.MeanLemma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Refinements, walls and small functions.
e = 1/(1 + sum (1 + b_i^2)/a_i). A bend is a linear form on the new side that is 0 on the wall, and a new ray is a sum of old rays of the old cell with coefficients >= 0.

Notes on the statements. The choice of the small number is explicit.

=== STATEMENTS
* `small_F`: finitely many conditions e abs(b_i) <= a_i with a_i > 0 have one solution e > 0 in F.
* `Rf.wall`: a wall of the refined fan between two old cells lies in an old wall and spans it.
* `Rf.cmp`: bends there are compared at the old rays.
* `Rf.pos`: a strictly convex function of the old fan has a positive bend there.
* `Wl.all`: walls do not depend on y.
* `small_F'`: the same with conditions on a part of the index set
* `small_2`: one small function below two
* `PLf.agr`: the forms of a function agree at a point of two cells
* `wall_up`: points of two different cells that span a hyperplane: the cells are at a wall, and the points span the wall
* `Rf.flat`: a function of the new fan has no bend along the old wall
* `Rf.res`: the restriction of a function to the refined fan
-/

/-! # Cut lemma: refinement bends

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {n : ℕ}

theorem len_nn (x : EV n) : 0 ≤ len x := Real.sqrt_nonneg _

theorem dot_len (x z : EV n) : |x ⬝ᵥ z| ≤ (1 + x ⬝ᵥ x) * len z := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (x ⬝ᵥ z) ^ 2 ≤ (x ⬝ᵥ x) * (z ⬝ᵥ z) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) x z
    simpa only [dotProduct, ← pow_two] using this
  have h2 : |x ⬝ᵥ z| ≤ Real.sqrt (x ⬝ᵥ x) * len z := by
    rw [len, ← Real.sqrt_mul h0, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (len_nn z))
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

end

section

variable {S : Type} {F : Set (S → ℝ)}

/-- finitely many conditions e |b_i| <= a_i with a_i > 0 -/
theorem small_F (hF : FunCls F) {ι : Type} [Fintype ι] {a b : ι → S → ℝ} (ha : ∀ i, a i ∈ F) (hb : ∀ i, b i ∈ F) (a0 : ∀ i y, 0 < a i y) : ∃ e ∈ F, (∀ y, 0 < e y) ∧ ∀ i y, e y * |b i y| ≤ a i y := by
  let q : S → ℝ := fun y => 1 + ∑ i, (1 + b i y * b i y) * (a i y)⁻¹
  have t0 : ∀ i y, 0 ≤ (1 + b i y * b i y) * (a i y)⁻¹ := fun i y => mul_nonneg (by nlinarith [mul_self_nonneg (b i y)]) (inv_pos.2 (a0 i y)).le
  have qF : q ∈ F := hF.add _ (cls_one hF) _ (cls_sum hF univ _ fun i _ => hF.mul _ (hF.add _ (cls_one hF) _ (hF.mul _ (hb i) _ (hb i))) _ (hF.inv _ (ha i) fun y => (a0 i y).ne'))
  have q0 : ∀ y, 0 < q y := fun y => add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => t0 i y)
  refine ⟨fun y => (q y)⁻¹, hF.inv _ qF fun y => (q0 y).ne', fun y => inv_pos.2 (q0 y), fun i y => ?_⟩
  have h1 : (1 + b i y * b i y) * (a i y)⁻¹ ≤ q y := by
    have := Finset.single_le_sum (f := fun i => (1 + b i y * b i y) * (a i y)⁻¹) (fun i _ => t0 i y) (mem_univ i)
    show _ ≤ 1 + _; linarith
  have h2 : 1 + b i y * b i y ≤ q y * a i y := by
    have := mul_le_mul_of_nonneg_right h1 (a0 i y).le
    rwa [mul_assoc, inv_mul_cancel₀ (a0 i y).ne', mul_one] at this
  have h3 : |b i y| ≤ 1 + b i y * b i y := by rw [← abs_mul_abs_self]; nlinarith [sq_nonneg (|b i y| - 1), abs_nonneg (b i y)]
  rw [inv_mul_le_iff₀ (q0 y)]; linarith

end

section

variable {S : Type} {F : Set (S → ℝ)}

/-- the same with conditions on a part of the index set -/
theorem small_F' (hF : FunCls F) {ι : Type} [Fintype ι] (P : ι → Prop) {a b : ι → S → ℝ} (ha : ∀ i, P i → a i ∈ F) (hb : ∀ i, P i → b i ∈ F) (a0 : ∀ i, P i → ∀ y, 0 < a i y) : ∃ e ∈ F, (∀ y, 0 < e y) ∧ ∀ i, P i → ∀ y, e y * |b i y| ≤ a i y := by
  classical
  obtain ⟨e, h1, h2, h3⟩ := small_F hF (a := fun i y => if P i then a i y else 1) (b := fun i y => if P i then b i y else 0)
    (fun i => by by_cases h : P i <;> simp only [h, if_true, if_false]; exacts [ha i h, cls_one hF]) (fun i => by by_cases h : P i <;> simp only [h, if_true, if_false]; exacts [hb i h, cls_zero hF])
    fun i y => by by_cases h : P i <;> simp only [h, if_true, if_false]; exacts [a0 i h y, one_pos]
  exact ⟨e, h1, h2, fun i h y => by have := h3 i y; simpa only [h, if_true] using this⟩

/-- one small function below two -/
theorem small_2 (hF : FunCls F) {e e' : S → ℝ} (h : e ∈ F) (h' : e' ∈ F) (e0 : ∀ y, 0 < e y) (e0' : ∀ y, 0 < e' y) : ∃ d ∈ F, (∀ y, 0 < d y) ∧ ∀ y, d y ≤ e y ∧ d y ≤ e' y := by
  have s : ∀ y, 0 < e y + e' y := fun y => add_pos (e0 y) (e0' y)
  refine ⟨fun y => e y * e' y * (e y + e' y)⁻¹, hF.mul _ (hF.mul _ h _ h') _ (hF.inv _ (hF.add _ h _ h') fun y => (s y).ne'), fun y => mul_pos (mul_pos (e0 y) (e0' y)) (inv_pos.2 (s y)), fun y => ?_⟩
  have := e0 y; have := e0' y
  constructor <;> dsimp only <;> rw [← div_eq_mul_inv, div_le_iff₀ (s y)] <;> nlinarith

end

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

theorem PLf.add (hF : FunCls F) {p q : S → Finset W → EV n} (P : PLf F v C p) (Q : PLf F v C q) : PLf F v C fun y A => p y A + q y A :=
  ⟨fun A hA => CV.add hF (P.cv A hA) (Q.cv A hA), fun y A hA A' hA' w h h' => by rw [add_dotProduct, add_dotProduct, P.ag y A hA A' hA' w h h', Q.ag y A hA A' hA' w h h']⟩

theorem PLf.sub (hF : FunCls F) {p q : S → Finset W → EV n} (P : PLf F v C p) (Q : PLf F v C q) : PLf F v C fun y A => p y A - q y A :=
  ⟨fun A hA => CV.sub hF (P.cv A hA) (Q.cv A hA), fun y A hA A' hA' w h h' => by rw [sub_dotProduct, sub_dotProduct, P.ag y A hA A' hA' w h h', Q.ag y A hA A' hA' w h h']⟩

theorem PLf.smul (hF : FunCls F) {p : S → Finset W → EV n} {t : S → ℝ} (ht : t ∈ F) (P : PLf F v C p) : PLf F v C fun y A => t y • p y A :=
  ⟨fun A hA => CV.smul hF ht (P.cv A hA), fun y A hA A' hA' w h h' => by rw [smul_dotProduct, smul_dotProduct, P.ag y A hA A' hA' w h h']⟩

/-- the forms of a function agree at a point of two cells -/
theorem PLf.agr {p : S → Finset W → EV n} (P : PLf F v C p) (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {z : EV n} (h : InS (v y) A z) (h' : InS (v y) A' z) : p y A ⬝ᵥ z = p y A' ⬝ᵥ z := by
  obtain ⟨b, -, b1, rfl⟩ := T.ftf y A hA A' hA' z h h'
  rw [dotProduct_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  by_cases k : b w = 0
  · rw [k, zero_smul, dotProduct_zero, dotProduct_zero]
  · rw [dotProduct_smul, dotProduct_smul, P.ag y A hA A' hA' w (Finset.mem_inter.1 (b1 w k)).1 (Finset.mem_inter.1 (b1 w k)).2]

/-- points of two different cells that span a hyperplane: the cells are at a wall, and the points span the wall -/
theorem wall_up (T : TFan F v C) (y : S) {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) (ne : A ≠ A') {ι : Type} {I : Set ι} {x : ι → EV n} (rk : finrank ℝ (Submodule.span ℝ (x '' I)) + 1 = n) (i1 : ∀ i ∈ I, InS (v y) A (x i)) (i2 : ∀ i ∈ I, InS (v y) A' (x i)) :
    Wl (v y) C A A' ∧ Submodule.span ℝ (x '' I) = Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}) := by
  obtain ⟨q, q0, hq, -⟩ := T.fac' y hA hA' ne
  have le1 : Submodule.span ℝ (x '' I) ≤ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}) := Submodule.span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨b, -, bA, e⟩ := T.ftf y A hA A' hA' _ (i1 i hi) (i2 i hi)
    rw [e]; refine Submodule.sum_mem _ fun w _ => ?_
    by_cases k : b w = 0
    · rw [k, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, Finset.mem_inter.1 (bA w k), rfl⟩))
  have le2 : Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}) ≤ LinearMap.ker (vd q) := Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact (hq w hw.1).2.2 hw.2)
  have lt : finrank ℝ (LinearMap.ker (vd q)) < n := by
    have := Submodule.finrank_lt (s := LinearMap.ker (vd q)) fun r => q0 (dotProduct_self_eq_zero.1 (show vd q q = 0 from LinearMap.mem_ker.1 (r ▸ Submodule.mem_top)))
    rwa [finrank_fin_fun] at this
  have h1 := Submodule.finrank_mono le1; have h2 := Submodule.finrank_mono le2
  exact ⟨⟨hA, hA', ne, by omega⟩, Submodule.eq_of_le_of_finrank_le le1 (by omega)⟩

section ref

variable {W' : Type} [Fintype W'] [DecidableEq W'] {v' : S → W' → EV n} {C' : Finset (Finset W')} {π : Finset W' → Finset W}

theorem Rf.up (R : Rf v C v' C' π) {y : S} {B : Finset W'} (hB : B ∈ C') {z : EV n} (h : InS (v' y) B z) : InS (v y) (π B) z := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  refine InS.sum _ fun w _ => ?_
  by_cases k : b w = 0
  · rw [k, zero_smul]; exact InS.zero _
  · exact ((R B hB).2 y w (bA w k)).smul (b0 w)

/-- a wall of the new fan between two old cells is a piece of an old wall -/
theorem Rf.wall (R : Rf v C v' C' π) (T : TFan F v C) {y : S} {B B' : Finset W'} (h : Wl (v' y) C' B B') (ne : π B ≠ π B') : Wl (v y) C (π B) (π B') ∧ Submodule.span ℝ (v' y '' {w | w ∈ B ∧ w ∈ B'}) = Submodule.span ℝ (v y '' {w | w ∈ π B ∧ w ∈ π B'}) :=
  wall_up T y (R B h.1).1 (R B' h.2.1).1 ne h.2.2.2 (fun w hw => (R B h.1).2 y w hw.1) fun w hw => (R B' h.2.1).2 y w hw.2

/-- a function of the new fan has no bend along the old wall -/
theorem Rf.flat (R : Rf v C v' C' π) (T : TFan F v C) {p : S → Finset W' → EV n} (P : PLf F v' C' p) {y : S} {B B' : Finset W'} (h : Wl (v' y) C' B B') (ne : π B ≠ π B') {w : W} (hw : w ∈ π B) (hw' : w ∈ π B') : Jp (p y) B B' (v y w) = 0 := by
  have h1 : v y w ∈ Submodule.span ℝ (v' y '' {w | w ∈ B ∧ w ∈ B'}) := by rw [(R.wall T h ne).2]; exact Submodule.subset_span ⟨w, ⟨hw, hw'⟩, rfl⟩
  have : Submodule.span ℝ (v' y '' {w | w ∈ B ∧ w ∈ B'}) ≤ LinearMap.ker (vd (p y B' - p y B)) := Submodule.span_le.2 (by
    rintro _ ⟨w, hw, rfl⟩
    show (p y B' - p y B) ⬝ᵥ v' y w = 0
    rw [sub_dotProduct, P.ag y B h.1 B' h.2.1 w hw.1 hw.2, sub_self])
  exact this h1

/-- the restriction of a function to the refined fan -/
theorem Rf.res (R : Rf v C v' C' π) (T : TFan F v C) {p : S → Finset W → EV n} (P : PLf F v C p) : PLf F v' C' fun y B => p y (π B) :=
  ⟨fun B hB => P.cv _ (R B hB).1, fun y B hB B' hB' w hw hw' => P.agr T y (R B hB).1 (R B' hB').1 ((R B hB).2 y w hw) ((R B' hB').2 y w hw')⟩

/-- two forms on the old cell on the new side: it is enough to compare them at the old rays off the wall -/
theorem Rf.cmp (R : Rf v C v' C' π) {y : S} {B' : Finset W'} (hB' : B' ∈ C') {A : Finset W} {q q' : EV n} (h1 : ∀ w ∈ π B', w ∈ A → q ⬝ᵥ v y w = 0 ∧ q' ⬝ᵥ v y w = 0) (h2 : ∀ w ∈ π B', w ∉ A → q ⬝ᵥ v y w ≤ q' ⬝ᵥ v y w) {z : EV n} (hz : InS (v' y) B' z) : q ⬝ᵥ z ≤ q' ⬝ᵥ z := by
  have := (R.up hB' hz).dot (q := q' - q) fun w hw => by
    rw [sub_dotProduct]
    by_cases k : w ∈ A
    · rw [(h1 w hw k).1, (h1 w hw k).2, sub_self]
    · exact sub_nonneg.2 (h2 w hw k)
  rw [sub_dotProduct] at this; linarith

/-- a strictly convex function of the old fan has a positive bend at the new rays off the old wall -/
theorem Rf.pos (R : Rf v C v' C' π) (T : TFan F v C) (T' : TFan F v' C') {g : S → Finset W → EV n} (P : PLf F v C g) (G : SC v C g) {y : S} {B B' : Finset W'} (h : Wl (v' y) C' B B') (ne : π B ≠ π B') {w : W'} (hw : w ∈ B') (hw' : w ∉ B) : 0 < Jp (g y) (π B) (π B') (v' y w) := by
  obtain ⟨h1, h2⟩ := R.wall T h ne
  have g0 : ∀ u ∈ π B', 0 ≤ (g y (π B') - g y (π B)) ⬝ᵥ v y u := fun u hu => by
    by_cases k : u ∈ π B
    · rw [sub_dotProduct, P.ag y _ h1.1 _ h1.2.1 u k hu, sub_self]
    · exact (G y _ _ h1 u hu k).le
  refine lt_of_le_of_ne (((R B' h.2.1).2 y w hw).dot g0) fun z => ?_
  -- the form of the bend is a multiple of the wall form of the new fan
  obtain ⟨q, q0, hq, -⟩ := T'.fac' y h.2.1 h.1 h.2.2.1.symm
  obtain ⟨q1, q10, hq1, u, hu, pu⟩ := T.fac' y h1.2.1 h1.1 h1.2.2.1.symm
  have gn : g y (π B') - g y (π B) ≠ 0 := fun r => by
    have := G y _ _ h1 u hu fun k => pu.ne' ((hq1 u hu).2.2 k)
    unfold Jp at this; rw [r, zero_dotProduct] at this; exact lt_irrefl _ this
  have on : ∀ f : EV n, (∀ w ∈ B, w ∈ B' → f ⬝ᵥ v' y w = 0) → ∀ z ∈ Submodule.span ℝ (v' y '' {w | w ∈ B ∧ w ∈ B'}), f ⬝ᵥ z = 0 := fun f hf z hz =>
    (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hf w hw.1 hw.2) : _ ≤ LinearMap.ker (vd f)) hz
  obtain ⟨t, ht⟩ := two_on' h.2.2.2 gn (on _ fun w k k' => by rw [sub_dotProduct, (R.res T P).ag y B h.1 B' h.2.1 w k k', sub_self]) (on q fun w k k' => (hq w k').2.2 k)
  exact hw' ((hq w hw).2.1 (by rw [ht, smul_dotProduct]; exact mul_eq_zero_of_right _ z.symm))

theorem Rf.trans {W'' : Type} [Fintype W''] [DecidableEq W''] {v'' : S → W'' → EV n} {C'' : Finset (Finset W'')} {π' : Finset W'' → Finset W'} (R : Rf v C v' C' π) (R' : Rf v' C' v'' C'' π') : Rf v C v'' C'' (π ∘ π') :=
  fun A hA => ⟨(R _ (R' A hA).1).1, fun y w hw => R.up (R' A hA).1 ((R' A hA).2 y w hw)⟩

theorem Kp.trans {J : Type} {c : J → Finset W} {W'' : Type} [Fintype W''] [DecidableEq W''] {v'' : S → W'' → EV n} {C'' : Finset (Finset W'')} {π' : Finset W'' → Finset W'} {ι : W → W'} {ι' : W' → W''} (K : Kp v c v' C' π ι) (K' : Kp v' (fun j => (c j).image ι) v'' C'' π' ι') : Kp v c v'' C'' (π ∘ π') (ι' ∘ ι) := by
  have e : (fun j => (c j).image (ι' ∘ ι)) = fun j => ((c j).image ι).image ι' := funext fun j => Finset.image_image.symm
  refine ⟨fun j y w hw => (K'.1 j y _ (Finset.mem_image_of_mem _ hw)).trans (K.1 j y w hw), by rw [e]; exact K'.2.1, fun j => ?_⟩
  show π (π' ((c j).image (ι' ∘ ι))) = c j
  rw [congrFun e j, K'.2.2 j]; exact K.2.2 j

end ref

/-- the wall relation does not depend on the parameter -/
theorem Wl.all (T : TFan F v C) {y : S} {A A' : Finset W} (h : Wl (v y) C A A') (y' : S) : Wl (v y') C A A' := by
  obtain ⟨hA, hA', ne, rk⟩ := h
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  obtain ⟨q, q0, hq, -⟩ := T.fac' y hA hA' ne
  have P := H.pol y
  obtain ⟨f, -, hf⟩ := up2 (fun f w => P.nn f w) (fun f w => H.tab y f w) (pol_span P) P.comp q0 fun w => by rw [dotProduct_comm]; exact (hq w.1 w.2).1
  have on : ∀ g : EV n, (∀ w ∈ A, w ∈ A' → g ⬝ᵥ v y w = 0) → ∀ z ∈ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'}), g ⬝ᵥ z = 0 := fun g hg z hz =>
    (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hg w hw.1 hw.2) : _ ≤ LinearMap.ker (vd g)) hz
  have f0 : ∀ y, m y f ≠ 0 := fun y k => by obtain ⟨w, hw⟩ := (H.pol y).nz f; rw [k, zero_dotProduct] at hw; exact lt_irrefl _ hw
  have Zf : ∀ w : {w // w ∈ A}, Z f w ↔ w.1 ∈ A' := fun w => by
    refine ⟨fun k => ?_, fun k => hf w (by rw [dotProduct_comm]; exact (hq w.1 w.2).2.2 k)⟩
    obtain ⟨t, ht⟩ := two_on' rk (f0 y) (on (m y f) fun w hw hw' => (H.tab y f ⟨w, hw⟩).2 (hf ⟨w, hw⟩ (by rw [dotProduct_comm]; exact (hq w hw).2.2 hw'))) (on q fun w hw hw' => (hq w hw).2.2 hw')
    exact (hq w.1 w.2).2.1 (by rw [ht, smul_dotProduct, (H.tab y f w).2 k, smul_zero])
  refine ⟨hA, hA', ne, ?_⟩
  -- the span of a facet has dimension n - 1
  let U := Submodule.span ℝ (v y' '' {w | w ∈ A ∧ w ∈ A'})
  have le : U ≤ LinearMap.ker (vd (m y' f)) := Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact (H.tab y' f ⟨w, hw.1⟩).2 ((Zf ⟨w, hw.1⟩).2 hw.2))
  have eq : U = LinearMap.ker (vd (m y' f)) := by
    refine le_antisymm le fun z hz => ?_
    by_contra k
    obtain ⟨φ, φ1, φ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem k inferInstance
    obtain ⟨u, hu⟩ : ∃ u : EV n, ∀ z, u ⬝ᵥ z = φ z := rep φ
    obtain ⟨t, ht⟩ := (H.pol y').kf f u fun w hw => by
      rw [hu]
      have : φ (v y' w.1) ∈ U.map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨w.1, ⟨w.2, (Zf w).1 ((H.tab y' f w).1 hw)⟩, rfl⟩)
      rwa [φ2, Submodule.mem_bot] at this
    refine φ1 ?_
    rw [← hu, ht, smul_dotProduct, show m y' f ⬝ᵥ z = 0 from hz, smul_zero]
  show finrank ℝ U + 1 = n
  rw [eq]
  have s : LinearMap.range (vd (m y' f)) = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective fun r => f0 y' (dotProduct_self_eq_zero.1 (show vd (m y' f) (m y' f) = 0 by rw [r]; rfl)))
  have := LinearMap.finrank_range_add_finrank_ker (vd (m y' f))
  rw [s, finrank_top, finrank_self, finrank_fin_fun] at this
  omega

end

end PT4.Ca
