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
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The remark after Lemma 3.2, and a witness for the hypotheses.
bend(h + k g') >= (1-t)/2 bend f + (1+t)/2 bend l + (k/2 - e) bend g > 0 at old walls, and >= k bend(g') > 0 at new walls. For the witness: forms +-e_i, g = the sum of abs(x_i).

Notes on the statements. `glue` allows k that depends on y. The witness uses the class of all functions on R; it shows only that the hypotheses do not contradict each other.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `wv`: the rays: e_i and -e_i
* `wA`: the cell of the signs σ
* `wp`: the PL function with the values val at the rays
-/

/-! # Cut lemma: convex sum

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ca

section

variable {n : ℕ}

/-- the rays: e_i and -e_i -/
def wv (w : Fin n × Bool) : EV n := Pi.single w.1 (sg w.2)

/-- the cell of the signs σ -/
def wA (σ : Fin n → Bool) : Finset (Fin n × Bool) := univ.filter fun w => w.2 = σ w.1

def wC : Finset (Finset (Fin n × Bool)) := univ.image wA

theorem mA {σ : Fin n → Bool} {w : Fin n × Bool} : w ∈ wA σ ↔ w.2 = σ w.1 := by simp [wA]

theorem dv (q : EV n) (w : Fin n × Bool) : q ⬝ᵥ wv w = q w.1 * sg w.2 := by simp [wv]

theorem sgsg (b : Bool) : sg b * sg b = 1 := sg_sq b

theorem wIn {σ : Fin n → Bool} {x : EV n} (h : ∀ i, 0 ≤ sg (σ i) * x i) {A : Finset (Fin n × Bool)} (hA : ∀ i, x i ≠ 0 → (i, σ i) ∈ A) : InS wv A x := by
  have e : x = ∑ i, (sg (σ i) * x i) • wv (i, σ i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [wv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; rw [mul_comm (sg _) (x j), mul_assoc, sgsg, mul_one]
    · intro i _ q; simp only [wv, Pi.smul_apply]; rw [Pi.single_eq_of_ne q.symm, smul_zero]
    · exact fun q => absurd (mem_univ j) q
  rw [e]
  refine InS.sum _ fun i _ => ?_
  by_cases k : x i = 0
  · rw [k, mul_zero, zero_smul]; exact InS.zero _
  · exact (InS.ray (hA i k)).smul (h i)

theorem wOut {σ : Fin n → Bool} {x : EV n} (h : InS wv (wA σ) x) (i : Fin n) : 0 ≤ sg (σ i) * x i := by
  have := h.dot (q := Pi.single i (sg (σ i))) fun w hw => by
    rw [dv]
    by_cases q : w.1 = i
    · subst q; rw [Pi.single_eq_same, mA.1 hw, sgsg]; norm_num
    · rw [Pi.single_eq_of_ne q, zero_mul]
  simpa using this

export PT4.Jl (univ_cls)

theorem wT (S : Type) : TFan (Set.univ : Set (S → ℝ)) (fun _ : S => wv (n := n)) wC := by
  refine ⟨fun A hA => ?_, fun y x => ?_, fun y A hA A' hA' => ?_, fun y A hA A' hA' x h h' => ?_⟩
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hA
    have val : ∀ (f : Fin n) (w : {w // w ∈ wA σ}), (Pi.single f (sg (σ f)) : EV n) ⬝ᵥ wv w.1 = if w.1.1 = f then 1 else 0 := fun f w => by
      rw [dv, mA.1 w.2]; split_ifs with q
      · subst q; rw [Pi.single_eq_same, sgsg]
      · rw [Pi.single_eq_of_ne q, zero_mul]
    have co : ∀ (f : Fin n) (y : EV n), (Pi.single f (sg (σ f)) : EV n) ⬝ᵥ y = sg (σ f) * y f := fun f y => by simp
    have s0 : ∀ b : Bool, sg b ≠ 0 := fun b h => by have := sgsg b; rw [h, zero_mul] at this; exact zero_ne_one this
    refine ⟨Fin n, inferInstance, fun _ f => Pi.single f (sg (σ f)), fun f w => w.1.1 ≠ f, fun y => ⟨fun f w => ?_, ⟨fun i => sg (σ i), fun w => ?_⟩, fun f => ⟨⟨(f, σ f), mA.2 rfl⟩, ?_⟩, fun w u hu => ?_, fun f u hu => ?_, fun w w' t e => ?_, fun f g t e => ?_, fun u hu => ?_⟩, fun y f w => ?_, fun w a => trivial, fun f a => trivial⟩
    · rw [val]; split_ifs <;> norm_num
    · rw [dv, mA.1 w.2, sgsg]; norm_num
    · rw [val, if_pos rfl]; norm_num
    · refine ⟨sg (σ w.1.1) * u w.1.1, funext fun j => ?_⟩
      have hw := mA.1 w.2
      by_cases q : j = w.1.1
      · subst q; simp only [wv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hw]; rw [mul_comm (sg _) (u _), mul_assoc, sgsg, mul_one]
      · have := hu j (by rw [val, if_neg (Ne.symm q)])
        rw [co] at this
        simp only [wv, Pi.smul_apply]; rw [Pi.single_eq_of_ne q, smul_zero]; exact (mul_eq_zero.1 this).resolve_left (s0 _)
    · refine ⟨sg (σ f) * u f, funext fun j => ?_⟩
      by_cases q : j = f
      · subst q; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; rw [mul_comm (sg _) (u _), mul_assoc, sgsg, mul_one]
      · have := hu ⟨(j, σ j), mA.2 rfl⟩ (by rw [val, if_neg q])
        rw [dv] at this
        simp only [Pi.smul_apply]; rw [Pi.single_eq_of_ne q, smul_zero]; exact (mul_eq_zero.1 this).resolve_right (s0 _)
    · have h1 : w'.1.1 = w.1.1 := by
        by_contra q
        have := congrFun e w'.1.1
        simp only [wv, Pi.smul_apply, Pi.single_eq_same] at this
        rw [Pi.single_eq_of_ne q, smul_zero] at this; exact s0 _ this
      exact Subtype.ext (Prod.ext h1 (by rw [mA.1 w'.2, mA.1 w.2, h1]))
    · by_contra q
      have := congrFun e g
      simp only [Pi.smul_apply, Pi.single_eq_same] at this
      rw [Pi.single_eq_of_ne q, smul_zero] at this; exact s0 _ this
    · exact InS.sub.1 (wIn (fun i => by have := hu i; rwa [co] at this) fun i _ => mA.2 rfl)
    · rw [val]; split_ifs with q
      · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd q h⟩
      · exact ⟨fun _ => q, fun _ => rfl⟩
  · refine ⟨wA fun i => decide (0 ≤ x i), Finset.mem_image_of_mem _ (mem_univ _), wIn (σ := fun i => decide (0 ≤ x i)) (fun i => ?_) fun i _ => mA.2 rfl⟩
    by_cases q : 0 ≤ x i
    · simp only [q, decide_true, sg]; simpa using q
    · simp only [q, decide_false, sg]; simp; linarith [not_le.1 q]
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨σ', -, rfl⟩ := Finset.mem_image.1 hA'
    refine ⟨fun i => if σ i = σ' i then 0 else sg (σ i), fun w hw => ?_⟩
    have hw := mA.1 hw
    rw [dv, mA, hw]
    by_cases q : σ w.1 = σ' w.1
    · simp only [q, if_true, zero_mul]; exact ⟨le_rfl, by simp⟩
    · simp only [q, if_false]; rw [sgsg]; exact ⟨zero_le_one, fun h => absurd h one_ne_zero, fun h => h.elim⟩
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨σ', -, rfl⟩ := Finset.mem_image.1 hA'
    refine wIn (σ := σ) (wOut h) fun i hi => Finset.mem_inter.2 ⟨mA.2 rfl, mA.2 ?_⟩
    have a := wOut h i; have b := wOut h' i
    show σ i = σ' i
    cases p : σ i <;> cases p' : σ' i <;> rw [p] at a <;> rw [p'] at b <;> simp [sg] at a b ⊢
    · exact hi (le_antisymm a b)
    · exact hi (le_antisymm b a)

/-- the PL function with the values val at the rays -/
def wp (val : Fin n × Bool → ℝ) (A : Finset (Fin n × Bool)) : EV n := fun i => if (i, true) ∈ A then val (i, true) else -val (i, false)

theorem wpv (val : Fin n × Bool → ℝ) {A : Finset (Fin n × Bool)} (hA : A ∈ wC) {w : Fin n × Bool} (hw : w ∈ A) : wp val A ⬝ᵥ wv w = val w := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hA
  have hw := mA.1 hw
  obtain ⟨i, b⟩ := w
  dsimp only at hw
  rw [dv]; simp only [wp, mA]
  cases b <;> simp [← hw, sg]

theorem wpP {S : Type} (val : S → Fin n × Bool → ℝ) : PLf (Set.univ : Set (S → ℝ)) (fun _ : S => wv (n := n)) wC fun y => wp (val y) :=
  ⟨fun _ _ _ => trivial, fun y A hA A' hA' w hw hw' => by rw [wpv _ hA hw, wpv _ hA' hw']⟩

end

end PT4.Ca
