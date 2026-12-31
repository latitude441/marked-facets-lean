/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FlagStep
public import Library.TwoFacetsJointAnyDim.FlagsGrow

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Means of faces, neighbour flags, points that do not meet.
A form with zero set a face Z that is >= 0 on all vertices is 0 at avg W iff W lies in Z. If X = (1 - s) E + s P is the point pt x r fa, the form of fa(3) is 0 at X, so the faces of rank 3 that carry X lie in fa(3), and are equal to it by the rank; then P is the mean over fa(3), the form of fa(1) gives r >= s and the form of f(2) (of f(1) when the edge changes) gives s >= r.

Notes on the statements. One point y of the parameter space; no compactness.

=== STATEMENTS
* `avg x Z`: the mean of the vectors of Z;
* `mf x f i`: the mean over f(i + 1) for a flag f;
* `pt x s f = (1 - s) mf 0 + s mf 2`.
* `adj_li`: the frames between two neighbour flags are linearly independent.
* `adj_bd`: the point between them stays in one proper face.
* `adj_off`: it does not meet the point pt x r fa of any flag fa with another height r. All for D >= 3, 0 < s, r < 1.
* `Fm`: n is >= 0 on all vectors with zero set Z
* `pt_off`: **POINTS AT DIFFERENT HEIGHTS DO NOT MEET**
-/

/-! # Marked faces every dim: neighbour flags

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm

open PT4.GConv (Vf rk)

open PT4.Au (Fl Adj)

section avg

variable {D : ℕ} {U : Type} [Fintype U] {x : U → EV (D + 2)}

open Classical in
/-- the mean of the vectors of Z -/
noncomputable def avg (x : U → EV (D + 2)) (Z : Set U) : EV (D + 2) := ((Z.ncard : ℝ))⁻¹ • ∑ u, if u ∈ Z then x u else 0

open Classical in
theorem avg_dot (n : EV (D + 2)) (Z : Set U) : n ⬝ᵥ avg x Z = ((Z.ncard : ℝ))⁻¹ * ∑ u, if u ∈ Z then n ⬝ᵥ x u else 0 := by
  unfold avg; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]; congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem avg_nn {n : EV (D + 2)} (h : ∀ u, 0 ≤ n ⬝ᵥ x u) (Z : Set U) : 0 ≤ n ⬝ᵥ avg x Z := by
  classical
  rw [avg_dot]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
  split_ifs; exacts [h u, le_rfl]

theorem avg_z {n : EV (D + 2)} {Z : Set U} (h : ∀ u ∈ Z, n ⬝ᵥ x u = 0) : n ⬝ᵥ avg x Z = 0 := by
  classical
  rw [avg_dot, Finset.sum_eq_zero fun u _ => ?_, mul_zero]
  split_ifs with q; exacts [h u q, rfl]

theorem avg_pos {n : EV (D + 2)} (h : ∀ u, 0 ≤ n ⬝ᵥ x u) {Z : Set U} {u : U} (hu : u ∈ Z) (h1 : 0 < n ⬝ᵥ x u) : 0 < n ⬝ᵥ avg x Z := by
  classical
  rw [avg_dot]
  have : 0 < Z.ncard := (Set.ncard_pos (Set.toFinite Z)).2 ⟨u, hu⟩
  refine mul_pos (inv_pos.2 (by exact_mod_cast this)) (Finset.sum_pos' (fun u _ => ?_) ⟨u, Finset.mem_univ _, by rw [if_pos hu]; exact h1⟩)
  split_ifs; exacts [h u, le_rfl]

theorem avg_one {n : EV (D + 2)} (h : ∀ u, n ⬝ᵥ x u = 1) {Z : Set U} (hZ : Z.Nonempty) : n ⬝ᵥ avg x Z = 1 := by
  classical
  have : 0 < Z.ncard := (Set.ncard_pos (Set.toFinite Z)).2 hZ
  rw [avg_dot]; simp only [h]
  rw [Finset.sum_boole, show (Finset.univ.filter fun u => u ∈ Z).card = Z.ncard by rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp]
  exact inv_mul_cancel₀ (by exact_mod_cast this.ne')

/-- n is >= 0 on all vectors with zero set Z -/
structure Fm (x : U → EV (D + 2)) (Z : Set U) (n : EV (D + 2)) : Prop where
  nn : ∀ u, 0 ≤ n ⬝ᵥ x u
  z : ∀ u, n ⬝ᵥ x u = 0 ↔ u ∈ Z

theorem fm_ex {Z : Set U} (h : Vf x Z) : ∃ n, Fm x Z n := by
  obtain ⟨n, a, b⟩ := PT4.Coo.vf_dot' h
  refine ⟨n, fun u => ?_, fun u => ⟨fun q => ?_, a u⟩⟩
  · by_cases q : u ∈ Z
    exacts [(a u q).ge, (b u q).le]
  · by_contra q'; exact (b u q').ne' q

theorem Fm.av0 {Z W : Set U} {n : EV (D + 2)} (h : Fm x Z n) (s : W ⊆ Z) : n ⬝ᵥ avg x W = 0 := avg_z fun u hu => (h.z u).2 (s hu)

theorem Fm.avp {Z W : Set U} {n : EV (D + 2)} (h : Fm x Z n) (s : ¬ W ⊆ Z) : 0 < n ⬝ᵥ avg x W := by
  obtain ⟨u, a, b⟩ := Set.not_subset.1 s
  exact avg_pos h.nn a (lt_of_le_of_ne (h.nn u) fun q => b ((h.z u).1 q.symm))

theorem Fm.sub {Z W : Set U} {n : EV (D + 2)} (h : Fm x Z n) (s : n ⬝ᵥ avg x W = 0) : W ⊆ Z := by
  by_contra q; exact (h.avp q).ne' s

variable {f f' : ℕ → Set U}

theorem fl_mono (F : Fl x (D + 2) f) {i j : ℕ} (h : i ≤ j) : f i ⊆ f j := PT4.Coo.flag_mono (S := Unit) (x := fun _ => x) (y := ()) F h

theorem fl_not (h5 : rk x Set.univ = D + 2) (F : Fl x (D + 2) f) {i j : ℕ} (h : i < j) (hj : j ≤ D + 2) : ¬ f j ⊆ f i := fun q => by
  have e : f i = f j := Set.Subset.antisymm (fl_mono F h.le) q
  have a := F.rk_eq h5 (i := i) (by omega)
  have b := F.rk_eq h5 hj
  rw [e] at a; omega

/-- the means along a flag -/
noncomputable def mf (x : U → EV (D + 2)) (f : ℕ → Set U) (i : ℕ) : EV (D + 2) := avg x (f (i + 1))

/-- the point at the height s -/
noncomputable def pt (x : U → EV (D + 2)) (s : ℝ) (f : ℕ → Set U) : EV (D + 2) := (1 - s) • mf x f 0 + s • mf x f 2

theorem mf_top (F : Fl x (D + 2) f) : mf x f (D + 1) = avg x Set.univ := by unfold mf; rw [F.2 _ le_rfl]

theorem pt_dot (n : EV (D + 2)) (s : ℝ) (f : ℕ → Set U) : n ⬝ᵥ pt x s f = (1 - s) * (n ⬝ᵥ mf x f 0) + s * (n ⬝ᵥ mf x f 2) := by
  unfold pt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

variable {j : ℕ}

/-- **THE FRAMES BETWEEN TWO NEIGHBOUR FLAGS** -/
theorem adj_li (hD : 3 ≤ D) (h0 : Vf x ∅) (h5 : rk x Set.univ = D + 2) (A : Adj x (D + 2) j f f') {κ : Fin D → ℝ} (hκ : ∀ k, κ k ≠ 0) (s : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    LinearIndependent ℝ fun n => (1 - t) • st (mf x f) s κ n + t • st (mf x f') s (flp (j - 1) κ) n := by
  obtain ⟨j0, jn⟩ := A.pos h0 h5
  obtain ⟨F, F', ag, ne⟩ := A
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  choose N hN using fun k => fm_ex (F.vf k)
  obtain ⟨n', hn'⟩ := fm_ex (F'.vf (i + 1))
  have ns : ¬ f (i + 1) ⊆ f' (i + 1) := fun q => ne (PT4.Mk.eq_of_rk (F.vf _) q (by rw [F.rk_eq h5 (by omega), F'.rk_eq h5 (by omega)])).symm
  have ns' : ¬ f' (i + 1) ⊆ f (i + 1) := fun q => ne (PT4.Mk.eq_of_rk (F'.vf _) q (by rw [F.rk_eq h5 (by omega), F'.rk_eq h5 (by omega)]))
  have p1 : 0 < N (i + 1) ⬝ᵥ mf x f (i + 1) := (hN _).avp (fl_not h5 F (by omega) (by omega))
  have p2 : 0 < n' ⬝ᵥ mf x f (i + 1) := hn'.avp (by rw [← ag (i + 1 + 1) (by omega)]; exact fl_not h5 F' (by omega) (by omega))
  let m : EV (D + 2) := (n' ⬝ᵥ mf x f (i + 1))⁻¹ • n' - (N (i + 1) ⬝ᵥ mf x f (i + 1))⁻¹ • N (i + 1)
  have md : ∀ z, m ⬝ᵥ z = (n' ⬝ᵥ mf x f (i + 1))⁻¹ * (n' ⬝ᵥ z) - (N (i + 1) ⬝ᵥ mf x f (i + 1))⁻¹ * (N (i + 1) ⬝ᵥ z) := fun z => by
    simp only [m, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  refine step_alg hD (a := mf x f) (a' := mf x f') (i := i) (by omega) (fun c hc => ?_) (m := m) (fun c hc => ?_) ?_ ?_ ?_ (N := N) (fun k hk hk' => ⟨fun c hc => ⟨?_, ?_⟩, fun c hc hc' => ?_⟩) hκ s t0 t1
  · unfold mf; rw [ag (c + 1) (by omega)]
  · rw [md, show n' ⬝ᵥ mf x f c = 0 from hn'.av0 (by rw [← ag (c + 1) (by omega)]; exact fl_mono F' (by omega)), show N (i + 1) ⬝ᵥ mf x f c = 0 from (hN _).av0 (fl_mono F (by omega))]; ring
  · rw [md, inv_mul_cancel₀ p1.ne', inv_mul_cancel₀ p2.ne', sub_self]
  · rw [md, show N (i + 1) ⬝ᵥ mf x f i = 0 from (hN _).av0 subset_rfl, mul_zero, sub_zero]
    exact mul_pos (inv_pos.2 p2) (hn'.avp ns)
  · rw [md, show n' ⬝ᵥ mf x f' i = 0 from hn'.av0 subset_rfl, mul_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos (inv_pos.2 p1) ((hN _).avp ns'))
  · exact (hN _).av0 (fl_mono F (by omega))
  · exact (hN _).av0 (by rw [← ag k hk']; exact fl_mono F' (by omega))
  · exact (hN _).avp (fl_not h5 F (by omega) (by omega))

/-- the point between two neighbour flags stays in one proper face -/
theorem adj_bd (hD : 3 ≤ D) (h5 : rk x Set.univ = D + 2) (A : Adj x (D + 2) j f f') : ∃ n : EV (D + 2), (∀ u, 0 ≤ n ⬝ᵥ x u) ∧ (∀ s, n ⬝ᵥ pt x s f = 0) ∧ (∀ s, n ⬝ᵥ pt x s f' = 0) ∧ 0 < n ⬝ᵥ avg x Set.univ := by
  obtain ⟨F, F', ag, -⟩ := A
  obtain ⟨k, k1, k2, k3⟩ : ∃ k, 3 ≤ k ∧ k ≤ D + 1 ∧ k ≠ j := by
    by_cases q : j = D + 1
    exacts [⟨D, hD, by omega, by omega⟩, ⟨D + 1, by omega, le_rfl, Ne.symm q⟩]
  obtain ⟨n, hn⟩ := fm_ex (F.vf k)
  refine ⟨n, hn.nn, fun s => ?_, fun s => ?_, hn.avp ?_⟩
  · rw [pt_dot, show n ⬝ᵥ mf x f 0 = 0 from hn.av0 (fl_mono F (by omega)), show n ⬝ᵥ mf x f 2 = 0 from hn.av0 (fl_mono F (by omega))]; ring
  · have e := ag k k3
    rw [pt_dot, show n ⬝ᵥ mf x f' 0 = 0 from hn.av0 (by rw [← e]; exact fl_mono F' (by omega)), show n ⬝ᵥ mf x f' 2 = 0 from hn.av0 (by rw [← e]; exact fl_mono F' (by omega))]; ring
  · rw [← F.2 (D + 2) le_rfl]; exact fl_not h5 F (by omega) le_rfl

/-- **POINTS AT DIFFERENT HEIGHTS DO NOT MEET** -/
theorem pt_off (hD : 3 ≤ D) (h5 : rk x Set.univ = D + 2) (F : Fl x (D + 2) f) (F' : Fl x (D + 2) f') (hk : ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ f' k = f k) {fa : ℕ → Set U} (Fa : Fl x (D + 2) fa) {s r : ℝ} (s0 : 0 < s) (s1 : s < 1) (r1 : r < 1) (sr : s ≠ r) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) • pt x s f + t • pt x s f' ≠ pt x r fa := by
  intro q
  have qd : ∀ n : EV (D + 2), (1 - t) * ((1 - s) * (n ⬝ᵥ mf x f 0) + s * (n ⬝ᵥ mf x f 2)) + t * ((1 - s) * (n ⬝ᵥ mf x f' 0) + s * (n ⬝ᵥ mf x f' 2)) = (1 - r) * (n ⬝ᵥ mf x fa 0) + r * (n ⬝ᵥ mf x fa 2) := fun n => by
    have := congrArg (n ⬝ᵥ ·) q
    simp only [dotProduct_add, dotProduct_smul, pt_dot, smul_eq_mul] at this; exact this
  obtain ⟨n3, h3⟩ := fm_ex (Fa.vf 3)
  have g3 := qd n3
  rw [show n3 ⬝ᵥ mf x fa 0 = 0 from h3.av0 (fl_mono Fa (by omega)), show n3 ⬝ᵥ mf x fa 2 = 0 from h3.av0 subset_rfl] at g3
  have a1 : 0 ≤ n3 ⬝ᵥ mf x f 0 := avg_nn h3.nn _
  have a2 : 0 ≤ n3 ⬝ᵥ mf x f 2 := avg_nn h3.nn _
  have a3 : 0 ≤ n3 ⬝ᵥ mf x f' 0 := avg_nn h3.nn _
  have a4 : 0 ≤ n3 ⬝ᵥ mf x f' 2 := avg_nn h3.nn _
  have b1 := mul_nonneg (by linarith : 0 ≤ 1 - t) (mul_nonneg (by linarith : 0 ≤ 1 - s) a1)
  have b2 := mul_nonneg (by linarith : 0 ≤ 1 - t) (mul_nonneg s0.le a2)
  have b3 := mul_nonneg t0 (mul_nonneg (by linarith : 0 ≤ 1 - s) a3)
  have b4 := mul_nonneg t0 (mul_nonneg s0.le a4)
  have e1 : (1 - t) • mf x f 2 = (1 - t) • mf x fa 2 := by
    rcases t1.eq_or_lt with h | h
    · rw [h]; simp
    · have : (1 - t) * (s * (n3 ⬝ᵥ mf x f 2)) = 0 := by linarith
      have : n3 ⬝ᵥ mf x f 2 = 0 := by
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact (mul_eq_zero.1 h').resolve_left s0.ne'
      have : f 3 = fa 3 := PT4.Mk.eq_of_rk (F.vf _) (h3.sub this) (by rw [F.rk_eq h5 (by omega), Fa.rk_eq h5 (by omega)])
      unfold mf; rw [this]
  have e2 : t • mf x f' 2 = t • mf x fa 2 := by
    rcases t0.eq_or_lt with h | h
    · rw [← h]; simp
    · have : t * (s * (n3 ⬝ᵥ mf x f' 2)) = 0 := by linarith
      have : n3 ⬝ᵥ mf x f' 2 = 0 := by
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact (mul_eq_zero.1 h').resolve_left s0.ne'
      have : f' 3 = fa 3 := PT4.Mk.eq_of_rk (F'.vf _) (h3.sub this) (by rw [F'.rk_eq h5 (by omega), Fa.rk_eq h5 (by omega)])
      unfold mf; rw [this]
  have qe : ∀ n : EV (D + 2), (1 - s) * ((1 - t) * (n ⬝ᵥ mf x f 0) + t * (n ⬝ᵥ mf x f' 0)) + s * (n ⬝ᵥ mf x fa 2) = (1 - r) * (n ⬝ᵥ mf x fa 0) + r * (n ⬝ᵥ mf x fa 2) := fun n => by
    have h1 := congrArg (n ⬝ᵥ ·) e1
    have h2 := congrArg (n ⬝ᵥ ·) e2
    simp only [dotProduct_smul, smul_eq_mul] at h1 h2
    rw [← qd n]; linear_combination (-s) * h1 + (-s) * h2
  -- the form of the vertex fa(1): s <= r
  obtain ⟨n1, h1⟩ := fm_ex (Fa.vf 1)
  have g1 := qe n1
  rw [show n1 ⬝ᵥ mf x fa 0 = 0 from h1.av0 subset_rfl] at g1
  have p1 : 0 < n1 ⬝ᵥ mf x fa 2 := h1.avp (fl_not h5 Fa (by omega) (by omega))
  have c1 := mul_nonneg (by linarith : 0 ≤ 1 - s) (add_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - t) (avg_nn h1.nn (f 1))) (mul_nonneg t0 (avg_nn h1.nn (f' 1))))
  have sr1 : s ≤ r := by
    by_contra h; push Not at h
    have := mul_pos (sub_pos.2 h) p1
    change 0 ≤ (1 - s) * ((1 - t) * (n1 ⬝ᵥ mf x f 0) + t * (n1 ⬝ᵥ mf x f' 0)) at c1
    linarith
  -- a form that is 0 at both vertices and positive at the mean of the 2-face: r <= s
  obtain ⟨k, k1, k2, ek⟩ := hk
  obtain ⟨n2, h2⟩ := fm_ex (F.vf k)
  have g2 := qe n2
  rw [show n2 ⬝ᵥ mf x f 0 = 0 from h2.av0 (fl_mono F (by omega)), show n2 ⬝ᵥ mf x f' 0 = 0 from h2.av0 (by rw [← ek]; exact fl_mono F' (by omega))] at g2
  have p2 : 0 < n2 ⬝ᵥ mf x f 2 := h2.avp (fl_not h5 F (by omega) (by omega))
  have p3 : 0 < n2 ⬝ᵥ mf x f' 2 := h2.avp (by rw [← ek]; exact fl_not h5 F' (by omega) (by omega))
  have p4 : 0 < n2 ⬝ᵥ mf x fa 2 := by
    have h1' := congrArg (n2 ⬝ᵥ ·) e1
    have h2' := congrArg (n2 ⬝ᵥ ·) e2
    simp only [dotProduct_smul, smul_eq_mul] at h1' h2'
    have : n2 ⬝ᵥ mf x fa 2 = (1 - t) * (n2 ⬝ᵥ mf x f 2) + t * (n2 ⬝ᵥ mf x f' 2) := by linear_combination -h1' - h2'
    rw [this]
    rcases t0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos h p3; have := mul_nonneg (by linarith : 0 ≤ 1 - t) p2.le; linarith
  have c2 := mul_nonneg (by linarith : 0 ≤ 1 - r) (avg_nn h2.nn (fa 1))
  refine sr (le_antisymm sr1 ?_)
  by_contra h; push Not at h
  have := mul_pos (sub_pos.2 h) p4
  change 0 ≤ (1 - r) * (n2 ⬝ᵥ mf x fa 0) at c2
  linarith

/-- a token between two neighbour flags does not meet a token at rest -/
theorem adj_off (hD : 3 ≤ D) (h5 : rk x Set.univ = D + 2) (A : Adj x (D + 2) j f f') {fa : ℕ → Set U} (Fa : Fl x (D + 2) fa) {s r : ℝ} (s0 : 0 < s) (s1 : s < 1) (r1 : r < 1) (sr : s ≠ r) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) • pt x s f + t • pt x s f' ≠ pt x r fa := by
  refine pt_off hD h5 A.1 A.2.1 ?_ Fa s0 s1 r1 sr t0 t1
  by_cases h : j = 2
  exacts [⟨1, le_rfl, by omega, A.2.2.1 1 (by omega)⟩, ⟨2, by omega, le_rfl, A.2.2.1 2 (Ne.symm h)⟩]

end avg

end PT4.Dw
