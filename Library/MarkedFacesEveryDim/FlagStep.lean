/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.TwoForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Points and frames of flags, the step between two neighbour flags, linear algebra.
Triangular systems of linear forms: a form with zero set the face f(k) is 0 at a_i for i < k and positive at a_i for i >= k. When the face of rank i + 1 changes, m = n'/n'(a_{i+1}) - n/n(a_{i+1}) (n, n' the forms of the old and of the new face) is 0 at a_0, .., a_{i-1} and at a_{i+1}, positive at the old a_i and negative at the new one; so (1 - t)(a_i - a_0) - t (a'_i - a_0) is never in the span of the vectors before it, in the order 1, .., i - 1, i + 1, i, i + 2, .., D + 1. For i = 0 the order stays 1, .., D + 1.

Notes on the statements. The statement is about one point y of the parameter space, and takes the forms as hypotheses.

=== STATEMENTS
* `st a s k` is the frame at the point (1 - s) a_0 + s a_2: the vector to a_{D+1}, the mean of all vertices, and the vectors k_i (a_{i+1} - a_0).
* `step_alg`: the segment between the frames of two neighbour flags is linearly independent at all times, after one change of sign.
* `flp`: one change of sign
-/

/-! # Marked faces every dim: flag step

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm

section alg

variable {D : ℕ}

/-- the frame at the point (1 - s) a_0 + s a_2 -/
def st (a : ℕ → EV (D + 2)) (s : ℝ) (κ : Fin D → ℝ) : Fin (D + 1) → EV (D + 2) := Fin.cons ((1 - s) • a 0 + s • a 2 - a (D + 1)) fun k => κ k • (a (k.1 + 1) - a 0)

/-- one change of sign -/
def flp (i : ℕ) (κ : Fin D → ℝ) (k : Fin D) : ℝ := if k.1 + 1 = max 1 i then -κ k else κ k

theorem st_head (a a' : ℕ → EV (D + 2)) (s t : ℝ) (κ κ' : Fin D → ℝ) (n : EV (D + 2)) : n ⬝ᵥ ((1 - t) • st a s κ 0 + t • st a' s κ' 0) =
    (1 - t) * ((1 - s) * (n ⬝ᵥ a 0) + s * (n ⬝ᵥ a 2) - n ⬝ᵥ a (D + 1)) + t * ((1 - s) * (n ⬝ᵥ a' 0) + s * (n ⬝ᵥ a' 2) - n ⬝ᵥ a' (D + 1)) := by
  simp only [st, Fin.cons_zero, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem st_succ (a a' : ℕ → EV (D + 2)) (s t : ℝ) (κ κ' : Fin D → ℝ) (n : EV (D + 2)) (k : Fin D) : n ⬝ᵥ ((1 - t) • st a s κ k.succ + t • st a' s κ' k.succ) =
    (1 - t) * (κ k * (n ⬝ᵥ a (k.1 + 1) - n ⬝ᵥ a 0)) + t * (κ' k * (n ⬝ᵥ a' (k.1 + 1) - n ⬝ᵥ a' 0)) := by
  simp only [st, Fin.cons_succ, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- **THE FRAMES BETWEEN TWO NEIGHBOUR FLAGS ARE LINEARLY INDEPENDENT** -/
theorem step_alg (hD : 3 ≤ D) {a a' : ℕ → EV (D + 2)} {i : ℕ} (hi : i ≤ D) (aa : ∀ c, c ≠ i → a' c = a c) {m : EV (D + 2)} (m0 : ∀ c < i, m ⬝ᵥ a c = 0) (m1 : m ⬝ᵥ a (i + 1) = 0) (m2 : 0 < m ⬝ᵥ a i) (m3 : m ⬝ᵥ a' i < 0)
    {N : ℕ → EV (D + 2)} (hN : ∀ k ≤ D + 1, k ≠ i + 1 → (∀ c < k, N k ⬝ᵥ a c = 0 ∧ N k ⬝ᵥ a' c = 0) ∧ ∀ c, k ≤ c → c ≤ D + 1 → 0 < N k ⬝ᵥ a c) {κ : Fin D → ℝ} (hκ : ∀ k, κ k ≠ 0) (s : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    LinearIndependent ℝ fun n => (1 - t) • st a s κ n + t • st a' s (flp i κ) n := by
  have mm : (1 - t) * (m ⬝ᵥ a i) - t * (m ⬝ᵥ a' i) ≠ 0 := by
    rcases t0.eq_or_lt with h | h
    · rw [← h]; intro q; linarith
    · have := mul_nonneg (by linarith : 0 ≤ 1 - t) m2.le
      have := mul_pos h (neg_pos.2 m3); intro q; linarith
  have hz : ∀ (n : EV (D + 2)) (k : Fin D), n ⬝ᵥ a 0 = 0 → n ⬝ᵥ a' 0 = 0 → n ⬝ᵥ a (k.1 + 1) = 0 → n ⬝ᵥ a' (k.1 + 1) = 0 → n ⬝ᵥ ((1 - t) • st a s κ k.succ + t • st a' s (flp i κ) k.succ) = 0 := fun n k h1 h2 h3 h4 => by
    rw [st_succ, h1, h2, h3, h4]; ring
  have hh : ∀ n : EV (D + 2), n ⬝ᵥ a 0 = 0 → n ⬝ᵥ a' 0 = 0 → n ⬝ᵥ a 2 = 0 → n ⬝ᵥ a' 2 = 0 → 0 < n ⬝ᵥ a (D + 1) → n ⬝ᵥ ((1 - t) • st a s κ 0 + t • st a' s (flp i κ) 0) ≠ 0 := fun n h1 h2 h3 h4 h5 => by
    rw [st_head, h1, h2, h3, h4, aa (D + 1) (by omega)]
    have e : (1 - t) * ((1 - s) * 0 + s * 0 - n ⬝ᵥ a (D + 1)) + t * ((1 - s) * 0 + s * 0 - n ⬝ᵥ a (D + 1)) = -(n ⬝ᵥ a (D + 1)) := by ring
    rw [e]; exact (neg_neg_of_pos h5).ne
  have hp : ∀ (n : EV (D + 2)) (k : Fin D), n ⬝ᵥ a 0 = 0 → n ⬝ᵥ a' 0 = 0 → k.1 + 1 ≠ max 1 i → k.1 + 1 ≠ i → 0 < n ⬝ᵥ a (k.1 + 1) → n ⬝ᵥ ((1 - t) • st a s κ k.succ + t • st a' s (flp i κ) k.succ) ≠ 0 := fun n k h1 h2 h3 h3' h4 => by
    rw [st_succ, h1, h2, aa _ h3', flp, if_neg h3]
    have e : (1 - t) * (κ k * (n ⬝ᵥ a (k.1 + 1) - 0)) + t * (κ k * (n ⬝ᵥ a (k.1 + 1) - 0)) = κ k * (n ⬝ᵥ a (k.1 + 1)) := by ring
    rw [e]; exact mul_ne_zero (hκ k) h4.ne'
  rcases Nat.eq_zero_or_pos i with rfl | ip
  · refine tri_li _ (Fin.cons (N (D + 1)) fun k => if k.1 = 0 then m else N (k.1 + 1)) (Fin.cons (D + 1) fun k => k.1) ?_ (fun p q => ?_) fun q => ?_
    · intro p q; refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · intro; rfl
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := p.2; omega
      · simp only [Fin.cons_succ]; intro h; rw [Fin.ext h]
    · refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · intro h; exact absurd h (lt_irrefl _)
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
      · intro _
        obtain ⟨h, -⟩ := hN (D + 1) le_rfl (by omega)
        have := p.2
        exact hz _ _ (h 0 (by omega)).1 (h 0 (by omega)).2 (h _ (by omega)).1 (h _ (by omega)).2
      · simp only [Fin.cons_succ]; intro pq
        have := q.2
        obtain ⟨h, -⟩ := hN (q.1 + 1) (by omega) (by omega)
        rw [if_neg (by omega)]
        exact hz _ _ (h 0 (by omega)).1 (h 0 (by omega)).2 (h _ (by omega)).1 (h _ (by omega)).2
    · refine Fin.cases ?_ (fun q => ?_) q
      · obtain ⟨h, h'⟩ := hN (D + 1) le_rfl (by omega)
        exact hh _ (h 0 (by omega)).1 (h 0 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h' _ le_rfl le_rfl)
      · simp only [Fin.cons_succ]
        have q2 := q.2
        by_cases q0 : q.1 = 0
        · rw [if_pos q0, st_succ, aa (q.1 + 1) (by omega), flp, if_pos (by omega), show q.1 + 1 = 0 + 1 by omega, m1]
          have e : (1 - t) * (κ q * (0 - m ⬝ᵥ a 0)) + t * (-κ q * (0 - m ⬝ᵥ a' 0)) = -κ q * ((1 - t) * (m ⬝ᵥ a 0) - t * (m ⬝ᵥ a' 0)) := by ring
          rw [e]; exact mul_ne_zero (neg_ne_zero.2 (hκ q)) mm
        · obtain ⟨h, h'⟩ := hN (q.1 + 1) (by omega) (by omega)
          rw [if_neg q0]
          exact hp _ _ (h 0 (by omega)).1 (h 0 (by omega)).2 (by omega) (by omega) (h' _ le_rfl (by omega))
  · let lv : Fin (D + 1) → ℕ := Fin.cons (D + 1) fun k => k.1 + 1
    have lv0 : lv 0 = D + 1 := rfl
    have lvs : ∀ k : Fin D, lv k.succ = k.1 + 1 := fun _ => rfl
    have lvi : Function.Injective lv := by
      intro p q; refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · intro; rfl
      · rw [lv0, lvs]; intro h; have := q.2; omega
      · rw [lv0, lvs]; intro h; have := p.2; omega
      · rw [lvs, lvs]; intro h; rw [Fin.ext (by omega : p.1 = q.1)]
    let o : ℕ → ℕ := fun l => if l = i then i + 1 else if l = i + 1 then i else l
    let F : ℕ → EV (D + 2) := fun l => if l = i then m else if l = i + 1 then N i else N l
    have F1 : F i = m := if_pos rfl
    have F2 : F (i + 1) = N i := (if_neg (by omega)).trans (if_pos rfl)
    have F3 : ∀ l, l ≠ i → l ≠ i + 1 → F l = N l := fun l h h' => (if_neg h).trans (if_neg h')
    have m0' : ∀ c < i, m ⬝ᵥ a' c = 0 := fun c hc => by rw [aa c (by omega)]; exact m0 c hc
    have m1' : m ⬝ᵥ a' (i + 1) = 0 := by rw [aa (i + 1) (by omega)]; exact m1
    refine tri_li _ (fun n => F (lv n)) (fun n => o (lv n)) (fun p q h => lvi ?_) (fun p q => ?_) fun q => ?_
    · simp only [o] at h; split_ifs at h <;> omega
    · have lq : lv q ≤ D + 1 ∧ 1 ≤ lv q := by
        refine Fin.cases ?_ (fun q => ?_) q
        · rw [lv0]; omega
        · have := q.2; rw [lvs]; omega
      generalize lv q = c at lq
      refine Fin.cases ?_ (fun p => ?_) p
      · intro h
        have h' : o (D + 1) < o c := h
        have e : c = i ∧ i + 1 = D + 1 := by simp only [o] at h'; split_ifs at h' <;> omega
        rw [e.1, F1, st_head, ← e.2, m0 0 ip, m0' 0 ip, m0 2 (by omega), m0' 2 (by omega), m1, m1']; ring
      · intro h
        have h' : o (p.1 + 1) < o c := h
        have p2 := p.2
        by_cases q1 : c = i
        · rw [q1, F1]
          have : p.1 + 1 < i ∨ p.1 + 1 = i + 1 := by simp only [o] at h'; split_ifs at h' <;> omega
          rcases this with g | g
          · exact hz _ _ (m0 0 ip) (m0' 0 ip) (m0 _ g) (m0' _ g)
          · exact hz _ _ (m0 0 ip) (m0' 0 ip) (by rw [g]; exact m1) (by rw [g]; exact m1')
        · by_cases q2 : c = i + 1
          · have : p.1 + 1 < i := by simp only [o] at h'; split_ifs at h' <;> omega
            rw [q2, F2]
            obtain ⟨g, -⟩ := hN i (by omega) (by omega)
            exact hz _ _ (g 0 ip).1 (g 0 ip).2 (g _ this).1 (g _ this).2
          · have : p.1 + 1 < c := by simp only [o] at h'; split_ifs at h' <;> omega
            rw [F3 c q1 q2]
            obtain ⟨g, -⟩ := hN c lq.1 q2
            exact hz _ _ (g 0 (by omega)).1 (g 0 (by omega)).2 (g _ this).1 (g _ this).2
    · refine Fin.cases ?_ (fun q => ?_) q
      · show F (D + 1) ⬝ᵥ _ ≠ 0
        by_cases q2 : D = i
        · rw [show F (D + 1) = N i from (congrArg F (by omega : D + 1 = i + 1)).trans F2]
          obtain ⟨g, g'⟩ := hN i (by omega) (by omega)
          exact hh _ (g 0 (by omega)).1 (g 0 (by omega)).2 (g 2 (by omega)).1 (g 2 (by omega)).2 (g' _ (by omega) le_rfl)
        · rw [F3 (D + 1) (by omega) (by omega)]
          obtain ⟨g, g'⟩ := hN (D + 1) le_rfl (by omega)
          exact hh _ (g 0 (by omega)).1 (g 0 (by omega)).2 (g 2 (by omega)).1 (g 2 (by omega)).2 (g' _ le_rfl le_rfl)
      · have q2 := q.2
        show F (q.1 + 1) ⬝ᵥ _ ≠ 0
        by_cases q1 : q.1 + 1 = i
        · rw [show F (q.1 + 1) = m by rw [q1]; exact F1, st_succ, flp, if_pos (by omega), m0 0 ip, m0' 0 ip, q1]
          have e : (1 - t) * (κ q * (m ⬝ᵥ a i - 0)) + t * (-κ q * (m ⬝ᵥ a' i - 0)) = κ q * ((1 - t) * (m ⬝ᵥ a i) - t * (m ⬝ᵥ a' i)) := by ring
          rw [e]; exact mul_ne_zero (hκ q) mm
        · by_cases q3 : q.1 + 1 = i + 1
          · rw [show F (q.1 + 1) = N i by rw [q3]; exact F2]
            obtain ⟨g, g'⟩ := hN i (by omega) (by omega)
            exact hp _ _ (g 0 ip).1 (g 0 ip).2 (by omega) q1 (g' _ (by omega) (by omega))
          · rw [F3 _ q1 q3]
            obtain ⟨g, g'⟩ := hN (q.1 + 1) (by omega) q3
            exact hp _ _ (g 0 (by omega)).1 (g 0 (by omega)).2 (by omega) q1 (g' _ le_rfl (by omega))

end alg

end PT4.Dw
