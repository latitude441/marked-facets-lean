/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CutLemma.Definitions
public import Library.CutLemma.ConstantTables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

From cones with constant tables to a one-table fan.
A generator is extreme exactly if no other generator has all its zeros; this is read from the constant pattern. Maximal zero sets give the facets (`cone_pol`). An extreme generator of one cone that is a generator of a second cone is extreme there: take off a small multiple of a generator w' with more zeros; the separating form keeps the difference in the first cone.

Notes on the statements. The face list is read from constant data.

=== STATEMENTS
* `tfan_of`: finitely many cones, each with a finite list of generators in the class F and a finite list of forms with constant zero patterns that describe it; the cones cover the space, and each two lie on two sides of a form that is 0 exactly on the common generators. Then the extreme generators give a one-table fan.
* `InS.face`: the part of a cone where a form q >= 0 is 0
-/

/-! # Cut lemma: one table fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

namespace PT4.Ca

export PT4.Jq (InC)

end PT4.Ca

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

namespace PT4.Ca

section

variable {n : ℕ} {W : Type} [Fintype W] {v : W → EV n}

theorem InS.mono {A A' : Finset W} (h : A ⊆ A') {x : EV n} : InS v A x → InS v A' x := fun ⟨b, b0, bA, e⟩ => ⟨b, b0, fun w q => h (bA w q), e⟩

theorem InS.dot {A : Finset W} {x q : EV n} (h : InS v A x) (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v w) : 0 ≤ q ⬝ᵥ x := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  rw [dotProduct_sum]; refine Finset.sum_nonneg fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases k : b w = 0
  · rw [k, zero_mul]
  · exact mul_nonneg (b0 w) (hq w (bA w k))

theorem InS.zero (A : Finset W) : InS v A 0 := ⟨fun _ => 0, fun _ => le_rfl, fun _ h => absurd rfl h, by simp⟩

theorem InS.add {A : Finset W} {x x' : EV n} : InS v A x → InS v A x' → InS v A (x + x') := fun ⟨b, b0, bA, e⟩ ⟨b', b0', bA', e'⟩ =>
  ⟨fun w => b w + b' w, fun w => add_nonneg (b0 w) (b0' w), fun w q => by by_contra k; exact q (by show b w + b' w = 0; rw [not_imp_comm.1 (bA w) k, not_imp_comm.1 (bA' w) k, add_zero]), by simp only [add_smul, Finset.sum_add_distrib, e, e']⟩

theorem InS.smul {A : Finset W} {x : EV n} {t : ℝ} (t0 : 0 ≤ t) : InS v A x → InS v A (t • x) := fun ⟨b, b0, bA, e⟩ =>
  ⟨fun w => t * b w, fun w => mul_nonneg t0 (b0 w), fun w q => bA w (right_ne_zero_of_mul q), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => smul_smul _ _ _⟩

theorem InS.ray [DecidableEq W] {A : Finset W} {w : W} (h : w ∈ A) : InS v A (v w) :=
  ⟨fun w' => if w' = w then 1 else 0, fun w' => by show (0 : ℝ) ≤ if w' = w then 1 else 0; split_ifs <;> norm_num, fun w' q => by by_contra k; exact q (ite_eq_right fun r : w' = w => k (r ▸ h)), by simp⟩

theorem InS.sum {A : Finset W} {ι : Type} (I : Finset ι) {x : ι → EV n} (h : ∀ i ∈ I, InS v A (x i)) : InS v A (∑ i ∈ I, x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using InS.zero A
  | insert i I q ih => rw [Finset.sum_insert q]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- the part of a cone where a form q >= 0 is 0 -/
theorem InS.face {A A' : Finset W} {x q : EV n} (h : InS v A x) (hq : ∀ w ∈ A, 0 ≤ q ⬝ᵥ v w) (h0 : ∀ w ∈ A, q ⬝ᵥ v w = 0 → w ∈ A') (hx : q ⬝ᵥ x = 0) : InS v A' x := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  refine ⟨b, b0, fun w k => h0 w (bA w k) ?_, rfl⟩
  rw [dotProduct_sum] at hx
  have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 w) (hq w (bA w k))).1 hx w (mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left k

theorem InS.sub [DecidableEq W] {A : Finset W} {x : EV n} : InS v A x ↔ InC (fun w : {w // w ∈ A} => v w.1) x := by
  constructor
  · rintro ⟨b, b0, bA, rfl⟩
    refine ⟨fun w => b w.1, fun w => b0 _, ?_⟩
    rw [Finset.sum_coe_sort A fun w => b w • v w]
    exact (Finset.sum_subset (Finset.subset_univ A) fun w _ q => by rw [not_imp_comm.1 (bA w) q, zero_smul]).symm
  · rintro ⟨b, b0, rfl⟩
    exact InS.sum _ fun w _ => (InS.ray w.2).smul (b0 w)

end

/-- FROM CONES WITH CONSTANT TABLES TO A ONE-TABLE FAN. Each cone k has a finite list `c k` of vectors that generate it and a list of forms that describe it, with constant signs; the cones cover the space and meet in faces; no two names give the same ray. Then the extreme rays give a one-table fan. -/
theorem tfan_of {S : Type} {F : Set (S → ℝ)} {n : ℕ} {N : Type} [Fintype N] [DecidableEq N] {K : Type} [Fintype K] {x : S → N → EV n} (c : K → Finset N) (hx : ∀ k, ∀ w ∈ c k, CV F fun y => x y w)
    {Φ : K → Type} [∀ k, Fintype (Φ k)] {m : ∀ k, S → Φ k → EV n} {Z : ∀ k, Φ k → N → Prop} (mF : ∀ k f, CV F fun y => m k y f)
    (nn : ∀ y k f, ∀ w ∈ c k, 0 ≤ m k y f ⬝ᵥ x y w) (tb : ∀ y k f, ∀ w ∈ c k, m k y f ⬝ᵥ x y w = 0 ↔ Z k f w) (pos : ∀ y k, ∃ l : EV n, ∀ w ∈ c k, 0 < l ⬝ᵥ x y w)
    (sp : ∀ y k, Submodule.span ℝ (Set.range fun w : {w // w ∈ c k} => x y w.1) = ⊤) (nz : ∀ k f, ∃ w ∈ c k, ¬ Z k f w) (co : ∀ y k z, (∀ f, 0 ≤ m k y f ⬝ᵥ z) → InS (x y) (c k) z)
    (cov : ∀ y z, ∃ k, InS (x y) (c k) z)
    (fc : ∀ y k k', ∃ q : EV n, (∀ w ∈ c k, 0 ≤ q ⬝ᵥ x y w ∧ (q ⬝ᵥ x y w = 0 ↔ w ∈ c k')) ∧ ∀ z, InS (x y) (c k) z → InS (x y) (c k') z → q ⬝ᵥ z = 0)
    (dp : ∀ k, ∀ w ∈ c k, ∀ w' ∈ c k, (∀ y, ∃ t : ℝ, 0 < t ∧ x y w' = t • x y w) → w = w') :
    ∃ s : K → Finset N, (∀ k, s k ⊆ c k) ∧ (∀ k, ∀ w ∈ c k, w ∈ s k ↔ ∀ w' ∈ c k, (∀ f, Z k f w → Z k f w') → w' = w) ∧ TFan F x (univ.image s) ∧
      (∀ y k z, InS (x y) (s k) z ↔ InS (x y) (c k) z) ∧ ∀ k k', ∀ w ∈ s k, w ∈ c k' → w ∈ s k' := by
  classical
  let s : K → Finset N := fun k => (c k).filter fun w => ∀ w' ∈ c k, (∀ f, Z k f w → Z k f w') → w' = w
  have ms : ∀ {k w}, w ∈ s k ↔ w ∈ c k ∧ ∀ w' ∈ c k, (∀ f, Z k f w → Z k f w') → w' = w := fun {k w} => Finset.mem_filter
  -- the data on the subtypes
  have nn' : ∀ y k f (w : {w // w ∈ c k}), 0 ≤ m k y f ⬝ᵥ x y w.1 := fun y k f w => nn y k f _ w.2
  have tb' : ∀ y k f (w : {w // w ∈ c k}), m k y f ⬝ᵥ x y w.1 = 0 ↔ Z k f w.1 := fun y k f w => tb y k f _ w.2
  have pos' : ∀ y k, ∃ l : EV n, ∀ w : {w // w ∈ c k}, 0 < l ⬝ᵥ x y w.1 := fun y k => by obtain ⟨l, h⟩ := pos y k; exact ⟨l, fun w => h _ w.2⟩
  have co' : ∀ y k z, (∀ f, 0 ≤ m k y f ⬝ᵥ z) → InC (fun w : {w // w ∈ c k} => x y w.1) z := fun y k z h => InS.sub.1 (co y k z h)
  -- a maximal vector is alone with its zeros
  have mx : ∀ {k} {w : {w // w ∈ c k}}, Mx (fun w f => Z k f w.1) w → w.1 ∈ s k := fun {k w} M => ms.2 ⟨w.2, fun w' hw' h => Eq.symm (dp k w.1 w.2 w' hw' fun y => by
    obtain ⟨t, ht⟩ := kv0 (nn' y k) (tb' y k) (pos' y k) (co' y k) M (u := x y w') fun f q => (tb y k f w' hw').2 (h f q)
    obtain ⟨l, hl⟩ := pos y k
    refine ⟨t, ?_, ht⟩
    have := hl w' hw'
    rw [ht, dotProduct_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_left this (hl w w.2).le)⟩
  have mx' : ∀ {k w} (h : w ∈ s k), Mx (fun (w : {w // w ∈ c k}) f => Z k f w.1) ⟨w, (ms.1 h).1⟩ := fun {k w} h w' q f hf => by
    have r := (ms.1 h).2 w'.1 w'.2 q
    have hf : Z k f w'.1 := hf
    show Z k f w; rwa [r] at hf
  -- the polytope
  have key : ∀ k, ∃ B : Finset (Φ k), ∀ y, Pol (fun w : {w // w ∈ s k} => x y w.1) fun f : B => m k y f.1 := fun k => by
    obtain ⟨B, B1, B2, B3⟩ := reps fun f (w : {w // w ∈ c k}) => Z k f w.1
    refine ⟨B, fun y => ?_⟩
    let A : Finset {w // w ∈ c k} := univ.filter fun w => w.1 ∈ s k
    have mA : ∀ {w : {w // w ∈ c k}}, w ∈ A ↔ w.1 ∈ s k := by simp [A]
    have P := cone_pol (nn' y k) (tb' y k) (pos' y k) (sp y k) (fun f => by obtain ⟨w, h1, h2⟩ := nz k f; exact ⟨⟨w, h1⟩, h2⟩) (co' y k) (A := A) (B := B) (fun w h => mx' (mA.1 h)) (fun w M => ⟨w, mA.2 (mx M), fun f => Iff.rfl⟩)
      (fun w h w' h' q => Subtype.ext ((ms.1 (mA.1 h')).2 w.1 w.2 fun f r => (q f).2 r)) B1 B2 B3
    let e : {w // w ∈ s k} ≃ A := ⟨fun w => ⟨⟨w.1, (ms.1 w.2).1⟩, mA.2 w.2⟩, fun w => ⟨w.1.1, mA.1 w.2⟩, fun w => rfl, fun w => rfl⟩
    exact pol_reix P e (Equiv.refl _)
  have same : ∀ y k z, InS (x y) (s k) z ↔ InS (x y) (c k) z := fun y k z => by
    refine ⟨InS.mono (Finset.filter_subset _ _), fun h => ?_⟩
    obtain ⟨B, hB⟩ := key k
    obtain ⟨b, b0, hb⟩ := (hB y).comp z fun f => h.dot (nn y k f.1)
    exact InS.sub.2 ⟨b, b0, hb⟩
  have tr : ∀ k k', ∀ w ∈ s k, w ∈ c k' → w ∈ s k' := fun k k' w h h' => ms.2 ⟨h', fun w' hw' q => Eq.symm (dp k' w h' w' hw' fun y => by
    obtain ⟨q1, q2, q3⟩ := fc y k' k
    -- a small multiple of w' can be taken off w in the cone k'
    obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ f, 0 ≤ m k' y f ⬝ᵥ x y w - e * (m k' y f ⬝ᵥ x y w') := by
      by_cases r : ∃ f, 0 < m k' y f ⬝ᵥ x y w'
      · obtain ⟨s, s0, h, -⟩ := step (fun f => nn y k' f w h') (fun f r => lt_of_le_of_ne (nn y k' f w h') fun z => r.ne' ((tb y k' f w' hw').2 (q f ((tb y k' f w h').1 z.symm)))) r
        exact ⟨s, s0, h⟩
      · push Not at r; exact ⟨1, one_pos, fun f => by have := r f; have := nn y k' f w h'; linarith⟩
    have p1 : InS (x y) (c k') (x y w - e • x y w') := co y k' _ fun f => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; exact he f
    have p2 := p1.dot fun w hw => (q2 w hw).1
    have p3 := (q2 w h').2.2 (ms.1 h).1
    have p4 := (q2 w' hw').1
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, p3] at p2
    have p5 : q1 ⬝ᵥ x y w' = 0 := by nlinarith
    have wk := (q2 w' hw').2.1 p5
    have p6 : InS (x y) (c k) (x y w - e • x y w') := p1.face (fun w hw => (q2 w hw).1) (fun w hw z => (q2 w hw).2.1 z) (by rw [dotProduct_sub, dotProduct_smul, p3, p5, smul_zero, sub_zero])
    have p7 : w' = w := (ms.1 h).2 w' wk fun f hf => (tb y k f w' wk).1 (by
      have a := (tb y k f w (ms.1 h).1).2 hf
      have b := p6.dot fun w hw => nn y k f w hw
      have d := nn y k f w' wk
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, a] at b
      nlinarith)
    exact ⟨1, one_pos, by rw [p7, one_smul]⟩)⟩
  refine ⟨s, fun k => Finset.filter_subset _ _, fun k w h => ⟨fun q => (ms.1 q).2, fun q => ms.2 ⟨h, q⟩⟩, ⟨fun A hA => ?_, fun y z => ?_, fun y A hA A' hA' => ?_, fun y A hA A' hA' z h h' => ?_⟩, same, tr⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B, hB⟩ := key k
    exact ⟨B, inferInstance, fun y f => m k y f.1, fun f w => Z k f.1 w.1, hB, fun y f w => tb y k f.1 w.1 (ms.1 w.2).1, fun w => hx k w.1 (ms.1 w.2).1, fun f => mF _ _⟩
  · obtain ⟨k, hk⟩ := cov y z
    exact ⟨s k, Finset.mem_image_of_mem _ (mem_univ _), (same y k z).2 hk⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hA'
    obtain ⟨q, q1, -⟩ := fc y k k'
    exact ⟨q, fun w hw => ⟨(q1 w (ms.1 hw).1).1, (q1 w (ms.1 hw).1).2.trans ⟨tr k k' w hw, fun h => (ms.1 h).1⟩⟩⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hA'
    obtain ⟨q, q1, q2⟩ := fc y k k'
    exact h.face (fun w hw => (q1 w (ms.1 hw).1).1) (fun w hw r => Finset.mem_inter.2 ⟨hw, tr k k' w hw ((q1 w (ms.1 hw).1).2.1 r)⟩) (q2 z ((same y k z).1 h) ((same y k' z).1 h'))

end PT4.Ca
