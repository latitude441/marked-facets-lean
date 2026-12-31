/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.OneTableFan
public import Library.FacetsJointCompact.Gauge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Chambers with constant algebraic data.
Add one hyperplane at a time: the new generators are positive combinations of an old generator on each side, so they stay algebraic. For the cover move a point a little in a direction where no form is 0.

Notes on the statements. This is the ONE fixed arrangement of (M3); the class `any` has both signs, the sure classes one sign, the class zero no coordinate.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `kh_gens`: the constant cone Kh of the coordinates r >= 0 on A with the signs Theta of the forms sum (+-) r_b has finitely many algebraic generators.
* `kh_cov`: the full-dimensional chambers cover.
* `Gn`: the finite set R generates the vector a
* `gen_step`: one more inequality
* `gens_alg`: the cone x >= 0, f x >= 0 (f in fs) with algebraic forms has finitely many algebraic generators
* `yh`: THE FIXED FORMS
* `Wt`: the chamber has inner points: c is inside the cell and off each form that is not 0 on the cell
* `gen_vec`: a vector inside the cell A that is off each form that is not 0 on A
-/

/-! # Cut lemma: chambers

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Jq

set_option linter.unusedSectionVars false

namespace PT4.Ca

section

variable {W : Type} [Fintype W]

/-- the finite set R generates the vector a -/
def Gn (R : Finset (W → ℝ)) (a : W → ℝ) : Prop := ∃ b : (W → ℝ) → ℝ, (∀ r, 0 ≤ b r) ∧ a = ∑ r ∈ R, b r • r

theorem Gn.zero (R : Finset (W → ℝ)) : Gn R 0 := ⟨0, fun _ => le_rfl, by simp⟩

theorem Gn.add {R : Finset (W → ℝ)} {x y : W → ℝ} : Gn R x → Gn R y → Gn R (x + y) := fun ⟨b, b0, hb⟩ ⟨c, c0, hc⟩ =>
  ⟨b + c, fun r => add_nonneg (b0 r) (c0 r), by rw [hb, hc, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => (add_smul _ _ _).symm⟩

theorem Gn.smul {R : Finset (W → ℝ)} {x : W → ℝ} {t : ℝ} (t0 : 0 ≤ t) : Gn R x → Gn R (t • x) := fun ⟨b, b0, hb⟩ =>
  ⟨fun r => t * b r, fun r => mul_nonneg t0 (b0 r), by rw [hb, Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _⟩

theorem Gn.mem {R : Finset (W → ℝ)} {r : W → ℝ} (h : r ∈ R) : Gn R r := by
  classical
  exact ⟨fun x => if x = r then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, by rw [Finset.sum_eq_single r (fun x _ q => by simp [q]) fun q => absurd h q]; simp⟩

theorem Gn.sum {R : Finset (W → ℝ)} {ι : Type} (I : Finset ι) {g : ι → W → ℝ} (hg : ∀ i ∈ I, Gn R (g i)) : Gn R (∑ i ∈ I, g i) :=
  Finset.sum_induction g (Gn R) (fun _ _ => Gn.add) (Gn.zero R) hg

theorem Gn.mono {R R' : Finset (W → ℝ)} (h : ∀ r ∈ R, Gn R' r) {a : W → ℝ} : Gn R a → Gn R' a := fun ⟨b, b0, hb⟩ => by
  rw [hb]; exact Gn.sum _ fun r hr => (h r hr).smul (b0 r)

/-- one more inequality -/
theorem gen_step [DecidableEq (W → ℝ)] (R : Finset (W → ℝ)) (f a : W → ℝ) (ha : Gn R a) (hf : 0 ≤ f ⬝ᵥ a) :
    Gn ((R.filter fun r => 0 ≤ f ⬝ᵥ r) ∪ ((R.filter fun r => 0 ≤ f ⬝ᵥ r) ×ˢ (R.filter fun r => f ⬝ᵥ r < 0)).image fun u : (W → ℝ) × (W → ℝ) => (f ⬝ᵥ u.1) • u.2 - (f ⬝ᵥ u.2) • u.1) a := by
  set Z := R.filter fun r => 0 ≤ f ⬝ᵥ r
  set N := R.filter fun r => f ⬝ᵥ r < 0
  set s : (W → ℝ) × (W → ℝ) → W → ℝ := fun u => (f ⬝ᵥ u.1) • u.2 - (f ⬝ᵥ u.2) • u.1
  obtain ⟨b, b0, hb⟩ := ha
  have hZ : ∀ r ∈ Z, 0 ≤ f ⬝ᵥ r := fun r h => (Finset.mem_filter.1 h).2
  have hN : ∀ r ∈ N, f ⬝ᵥ r < 0 := fun r h => (Finset.mem_filter.1 h).2
  have sp : a = ∑ r ∈ Z, b r • r + ∑ r ∈ N, b r • r := by
    rw [hb, ← Finset.sum_filter_add_sum_filter_not R fun r => 0 ≤ f ⬝ᵥ r]; simp only [not_le]; rfl
  set u := ∑ r ∈ Z, b r • r
  set v := ∑ r ∈ N, b r • r
  have fu : f ⬝ᵥ u = ∑ r ∈ Z, b r * (f ⬝ᵥ r) := by rw [dotProduct_sum]; exact Finset.sum_congr rfl fun r _ => by rw [dotProduct_smul, smul_eq_mul]
  have fv : f ⬝ᵥ v = ∑ r ∈ N, b r * (f ⬝ᵥ r) := by rw [dotProduct_sum]; exact Finset.sum_congr rfl fun r _ => by rw [dotProduct_smul, smul_eq_mul]
  have p0 : 0 ≤ f ⬝ᵥ u := by rw [fu]; exact Finset.sum_nonneg fun r hr => mul_nonneg (b0 r) (hZ r hr)
  have q0 : f ⬝ᵥ v ≤ 0 := by rw [fv]; exact Finset.sum_nonpos fun r hr => mul_nonpos_of_nonneg_of_nonpos (b0 r) (hN r hr).le
  have pq : 0 ≤ f ⬝ᵥ u + f ⬝ᵥ v := by rw [← dotProduct_add, ← sp]; exact hf
  have gu : Gn (Z ∪ (Z ×ˢ N).image s) u := Gn.sum _ fun r hr => (Gn.mem (Finset.mem_union_left _ hr)).smul (b0 r)
  rcases p0.eq_or_lt with p1 | p1
  · have v0 : v = 0 := Finset.sum_eq_zero fun r hr => by
      have h0 : ∑ r ∈ N, -(b r * (f ⬝ᵥ r)) = 0 := by rw [Finset.sum_neg_distrib, ← fv]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r hr => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (b0 r) (hN r hr).le)).1 h0 r hr
      rw [(mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_right (hN r hr).ne, zero_smul]
    rw [sp, v0, add_zero]; exact gu
  · have key : a = ((f ⬝ᵥ u + f ⬝ᵥ v) / (f ⬝ᵥ u)) • u + (1 / (f ⬝ᵥ u)) • ∑ w ∈ Z ×ˢ N, (b w.1 * b w.2) • s w := by
      have e : ∑ w ∈ Z ×ˢ N, (b w.1 * b w.2) • s w = (f ⬝ᵥ u) • v - (f ⬝ᵥ v) • u := by
        have : ∀ w : (W → ℝ) × (W → ℝ), (b w.1 * b w.2) • s w = (b w.1 * (f ⬝ᵥ w.1)) • (b w.2 • w.2) - (b w.2 * (f ⬝ᵥ w.2)) • (b w.1 • w.1) := fun w => by
          simp only [s, smul_sub, smul_smul]; congr 2 <;> ring
        simp only [this, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_product, fu, Finset.sum_smul_sum]
        · rw [Finset.sum_product_right, fv, Finset.sum_smul_sum]
      rw [e, sp]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
    rw [key]
    exact (gu.smul (div_nonneg pq p0)).add (Gn.smul (by positivity) (Gn.sum _ fun w hw => (Gn.mem (Finset.mem_union_right _ (Finset.mem_image_of_mem s hw))).smul (mul_nonneg (b0 _) (b0 _))))

/-- THE CONE x >= 0, f x >= 0 (f in fs) WITH ALGEBRAIC FORMS HAS FINITELY MANY ALGEBRAIC GENERATORS -/
theorem gens_alg (fs : Finset (W → ℝ)) (al : ∀ f ∈ fs, ∀ i, IsAlgebraic ℚ (f i)) : ∃ R : Finset (W → ℝ), (∀ r ∈ R, (∀ i, 0 ≤ r i) ∧ (∀ i, IsAlgebraic ℚ (r i)) ∧ ∀ f ∈ fs, 0 ≤ f ⬝ᵥ r) ∧
    ∀ a : W → ℝ, (∀ i, 0 ≤ a i) → (∀ f ∈ fs, 0 ≤ f ⬝ᵥ a) → Gn R a := by
  classical
  induction fs using Finset.induction_on with
  | empty =>
    refine ⟨Finset.univ.image fun i => Pi.single i 1, fun r hr => ?_, fun a ha _ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      refine ⟨fun k => ?_, fun k => ?_, by simp⟩ <;> by_cases q : k = i
      · subst q; simp
      · simp [q]
      · subst q; simpa using isAlgebraic_one
      · simpa [q] using isAlgebraic_zero
    · have : a = ∑ i, a i • (Pi.single i 1 : W → ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]; exact Gn.sum _ fun i _ => (Gn.mem (Finset.mem_image_of_mem _ (mem_univ i))).smul (ha i)
  | insert f fs _ ih =>
    obtain ⟨R, h1, h2⟩ := ih fun g hg => al g (Finset.mem_insert_of_mem hg)
    refine ⟨_, fun r hr => ?_, fun a ha hf => gen_step R f a (h2 a ha fun g hg => hf g (Finset.mem_insert_of_mem hg)) (hf f (Finset.mem_insert_self _ _))⟩
    rcases Finset.mem_union.1 hr with h | h
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 h
      exact ⟨(h1 r a).1, (h1 r a).2.1, fun g hg => by rcases Finset.mem_insert.1 hg with rfl | q; exacts [b, (h1 r a).2.2 g q]⟩
    · obtain ⟨⟨u, v⟩, m, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨m1, m2⟩ := Finset.mem_product.1 m
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 m1; obtain ⟨v1, v2⟩ := Finset.mem_filter.1 m2
      simp only at u1 u2 v1 v2
      have ad : ∀ r ∈ R, IsAlgebraic ℚ (f ⬝ᵥ r) := fun r hr => by
        have : ∀ I : Finset W, IsAlgebraic ℚ (∑ i ∈ I, f i * r i) := fun I => Finset.sum_induction _ (IsAlgebraic ℚ) (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun i _ => (al f (Finset.mem_insert_self _ _) i).mul ((h1 r hr).2.1 i)
        exact this univ
      refine ⟨fun i => ?_, fun i => ?_, fun g hg => ?_⟩
      · show 0 ≤ (f ⬝ᵥ u) * v i - (f ⬝ᵥ v) * u i
        nlinarith [mul_nonneg u2 ((h1 v v1).1 i), mul_nonneg (neg_pos.2 v2).le ((h1 u u1).1 i)]
      · exact ((ad u u1).mul ((h1 v v1).2.1 i)).sub ((ad v v1).mul ((h1 u u1).2.1 i))
      · show 0 ≤ g ⬝ᵥ ((f ⬝ᵥ u) • v - (f ⬝ᵥ v) • u)
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        rcases Finset.mem_insert.1 hg with rfl | q
        · linarith [mul_comm (g ⬝ᵥ u) (g ⬝ᵥ v)]
        · nlinarith [mul_nonneg u2 ((h1 v v1).2.2 g q), mul_nonneg (neg_pos.2 v2).le ((h1 u u1).2.2 g q)]

end

section

variable {W : Type} [Fintype W]

/-- the coefficient of a ray of the class t in the form of the sign list e, in the coordinates scaled by a -/
def co (t : Cl) (s : Bool) : ℝ := match t with
  | .pos => 1
  | .neg => -1
  | .zero => 0
  | .any => sg s

theorem co_alg (t : Cl) (s : Bool) : IsAlgebraic ℚ (co t s) := by
  cases t
  · exact isAlgebraic_one
  · exact (isAlgebraic_one (R := ℚ) (A := ℝ)).neg
  · exact isAlgebraic_zero
  · cases s
    · show IsAlgebraic ℚ (if (false = true) then (1 : ℝ) else -1); simpa using (isAlgebraic_one (R := ℚ) (A := ℝ)).neg
    · show IsAlgebraic ℚ (if (true = true) then (1 : ℝ) else -1); simpa using isAlgebraic_one (R := ℚ) (A := ℝ)

/-- THE FIXED FORMS -/
def yh (τ : W → Cl) (e : W → Bool) : W → ℝ := fun w => co (τ w) (e w)

/-- the constant chamber: the cell A, one side `Θ e` for each form -/
def Kh (τ : W → Cl) (A : Finset W) (Θ : (W → Bool) → Bool) (c : W → ℝ) : Prop := (∀ w, 0 ≤ c w) ∧ (∀ w, c w ≠ 0 → w ∈ A) ∧ ∀ e, 0 ≤ sg (Θ e) * (yh τ e ⬝ᵥ c)

/-- the chamber has inner points: c is inside the cell and off each form that is not 0 on the cell -/
def Wt (τ : W → Cl) (A : Finset W) (Θ : (W → Bool) → Bool) (c : W → ℝ) : Prop := (∀ w, 0 ≤ c w) ∧ (∀ w, c w ≠ 0 ↔ w ∈ A) ∧ ∀ e, (∀ w ∈ A, co (τ w) (e w) = 0) ∨ 0 < sg (Θ e) * (yh τ e ⬝ᵥ c)

theorem Wt.kh {τ : W → Cl} {A : Finset W} {Θ : (W → Bool) → Bool} {c : W → ℝ} (h : Wt τ A Θ c) : Kh τ A Θ c :=
  ⟨h.1, fun w q => (h.2.1 w).1 q, fun e => (h.2.2 e).elim (fun q => by
    have : yh τ e ⬝ᵥ c = 0 := Finset.sum_eq_zero fun w _ => by
      by_cases k : c w = 0
      · rw [k, mul_zero]
      · show co (τ w) (e w) * c w = 0; rw [q w ((h.2.1 w).1 k), zero_mul]
    rw [this, mul_zero]) le_of_lt⟩

/-- finitely many algebraic generators of a constant chamber -/
theorem kh_gens [DecidableEq W] (τ : W → Cl) (A : Finset W) (Θ : (W → Bool) → Bool) : ∃ R : Finset (W → ℝ), (∀ r ∈ R, r ≠ 0 ∧ (∀ i, IsAlgebraic ℚ (r i)) ∧ Kh τ A Θ r) ∧ ∀ c, Kh τ A Θ c → Gn R c := by
  classical
  obtain ⟨R, h1, h2⟩ := gens_alg ((univ.image fun e => sg (Θ e) • yh τ e) ∪ (univ.filter fun w => w ∉ A).image fun w => -(Pi.single w 1 : W → ℝ)) fun f hf i => by
    rcases Finset.mem_union.1 hf with h | h
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
      exact (show IsAlgebraic ℚ (sg (Θ e)) from co_alg .any _).mul (co_alg _ _)
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      by_cases q : i = w
      · subst q; simpa using (isAlgebraic_one (R := ℚ) (A := ℝ)).neg
      · simpa [q] using isAlgebraic_zero
  have sw : ∀ (w : W) (c : W → ℝ), -(Pi.single w 1 : W → ℝ) ⬝ᵥ c = -c w := fun w c => by rw [neg_dotProduct, single_dotProduct, one_mul]
  refine ⟨R.filter fun r => r ≠ 0, fun r hr => ?_, fun c hc => ?_⟩
  · obtain ⟨hr, r0⟩ := Finset.mem_filter.1 hr
    obtain ⟨a1, a2, a3⟩ := h1 r hr
    refine ⟨r0, a2, a1, fun w q => ?_, fun e => ?_⟩
    · by_contra k
      have := a3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ w, k⟩)))
      rw [sw] at this; exact q (le_antisymm (by linarith) (a1 w))
    · have := a3 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ e)))
      rwa [smul_dotProduct, smul_eq_mul] at this
  · refine (h2 c hc.1 fun f hf => ?_).mono fun r hr => ?_
    · rcases Finset.mem_union.1 hf with h | h
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h; rw [smul_dotProduct, smul_eq_mul]; exact hc.2.2 e
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
        rw [sw, not_imp_comm.1 (hc.2.1 w) (Finset.mem_filter.1 hw).2, neg_zero]
    · by_cases q : r = 0
      · rw [q]; exact Gn.zero _
      · exact Gn.mem (Finset.mem_filter.2 ⟨hr, q⟩)

/-- a vector inside the cell A that is off each form that is not 0 on A -/
theorem gen_vec [DecidableEq W] (τ : W → Cl) (A : Finset W) : ∃ d : W → ℝ, (∀ w, 0 ≤ d w) ∧ (∀ w, d w ≠ 0 ↔ w ∈ A) ∧ ∀ e, (∀ w ∈ A, co (τ w) (e w) = 0) ∨ yh τ e ⬝ᵥ d ≠ 0 := by
  classical
  let i := Fintype.equivFin W
  let P : (W → Bool) → Polynomial ℝ := fun e => ∑ w ∈ A, Polynomial.C (co (τ w) (e w)) * Polynomial.X ^ (i w).1
  have cf : ∀ e, ∀ w ∈ A, (P e).coeff (i w).1 = co (τ w) (e w) := fun e w hw => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single w (fun w' _ q => by rw [ite_eq_right fun h => q (i.injective (Fin.ext h)).symm, mul_zero]) fun q => absurd hw q]; simp
  have fin : (⋃ e : {e // P e ≠ 0}, {t : ℝ | (P e.1).IsRoot t}).Finite := Set.finite_iUnion fun e => Polynomial.finite_setOf_isRoot e.2
  obtain ⟨t, t0, ht⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff fin).nonempty
  refine ⟨fun w => if w ∈ A then t ^ (i w).1 else 0, fun w => ?_, fun w => ?_, fun e => ?_⟩
  · dsimp only; split_ifs; exacts [pow_nonneg (le_of_lt t0) _, le_rfl]
  · by_cases q : w ∈ A
    · simp only [q, if_true, iff_true]; exact pow_ne_zero _ (ne_of_gt t0)
    · simp [q]
  · by_cases q : P e = 0
    · exact Or.inl fun w hw => by rw [← cf e w hw, q, Polynomial.coeff_zero]
    · refine Or.inr fun h => ht (Set.mem_iUnion.2 ⟨⟨e, q⟩, ?_⟩)
      show (P e).eval t = 0
      rw [← h]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, dotProduct, yh, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- each vector c of a cell is in a chamber with inner points -/
theorem kh_cov [DecidableEq W] (τ : W → Cl) (A : Finset W) {c : W → ℝ} (c0 : ∀ w, 0 ≤ c w) (cA : ∀ w, c w ≠ 0 → w ∈ A) : ∃ Θ, Kh τ A Θ c ∧ ∃ d, Wt τ A Θ d := by
  classical
  obtain ⟨d, d0, dA, hd⟩ := gen_vec τ A
  let Θ : (W → Bool) → Bool := fun e => if yh τ e ⬝ᵥ c = 0 then decide (0 < yh τ e ⬝ᵥ d) else decide (0 < yh τ e ⬝ᵥ c)
  have sd : ∀ t : ℝ, t ≠ 0 → 0 < sg (decide (0 < t)) * t := fun t h => by
    rcases lt_or_gt_of_ne h with q | q
    · simp only [sg, not_lt.2 q.le, decide_false]; norm_num; exact q
    · simp [sg, q]
  have h1 : ∀ e, 0 ≤ sg (Θ e) * (yh τ e ⬝ᵥ c) := fun e => by
    by_cases q : yh τ e ⬝ᵥ c = 0
    · rw [q, mul_zero]
    · simp only [Θ, q, if_false]; exact (sd _ q).le
  refine ⟨Θ, ⟨c0, cA, h1⟩, ?_⟩
  -- a small step from c to d
  obtain ⟨t, t0, ht⟩ := fin_small (ι := {e : W → Bool // yh τ e ⬝ᵥ c ≠ 0}) (a := fun e => sg (Θ e.1) * (yh τ e.1 ⬝ᵥ c)) (b := fun e => -(sg (Θ e.1) * (yh τ e.1 ⬝ᵥ d))) fun e => lt_of_le_of_ne (h1 e.1) (by
    have := sd _ e.2; simp only [Θ, e.2, if_false]; exact this.ne)
  refine ⟨c + t • d, fun w => add_nonneg (c0 w) (mul_nonneg t0.le (d0 w)), fun w => ⟨fun q => ?_, fun q => ?_⟩, fun e => ?_⟩
  · by_contra k
    exact q (by show c w + t * d w = 0; rw [not_imp_comm.1 (cA w) k, not_imp_comm.1 (dA w).1 k, mul_zero, add_zero])
  · exact (add_pos_of_nonneg_of_pos (c0 w) (mul_pos t0 (lt_of_le_of_ne (d0 w) ((dA w).2 q).symm))).ne'
  · rcases hd e with q | q
    · exact Or.inl q
    · refine Or.inr ?_
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases k : yh τ e ⬝ᵥ c = 0
      · rw [k, zero_add]; simp only [Θ, k, if_true]
        have := mul_pos t0 (sd _ q); linarith
      · have := ht ⟨e, k⟩; dsimp only at this; linarith

end

end PT4.Ca
