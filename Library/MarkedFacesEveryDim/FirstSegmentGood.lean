/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.NeighbourFlags
public import Library.MarkedFacesEveryDim.FirstSegment

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Full flags, and the first segment.
`fst_gf`: X_j(t) = (1 - t) c_j + t pt(s_j), seen from (1 - t) p + t (mean of all vertices). If X_i(t) = X_j(t), the forms l_i, l_j give t > 0 and that neither face contains its 2-face; so both faces lie in their 2-faces, the forms of these are 0 at the common point, the 2-faces are equal by the rank, and l_i gives s_i > s_j, l_j gives s_j > s_i. The tail is triangular: the form of f(k) is 0 at the k-th vectors before and positive at the next, for the vertices and for the means.

Notes on the statements. One point y of the parameter space. The forms l_j are any forms that are >= 0 on all vertices with zero set the face j.

=== STATEMENTS
* `chn`, `fl_tr`, `adj_tr`: full flags depend on the face lattice only.
* `flag_extD`: a corner of a face of dimension d <= D is the lower part of a full flag.
* `gf_of`: different points of the boundary, seen from an inner point, are never on one ray.
* `st_li`: the frame of a flag is linearly independent.
* `fst_gf`: the segment from the partial frames of the marked faces to the first vectors of the frames of full flags at heights s_j in (0,1) is good.
-/

/-! # Marked faces every dim: first segment good

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk face_rk_lt vf_univ cover)

open PT4.Au (Fl Adj)

open PT4.Mx (CrnX)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_sub mem_congr cls_one cls_zero)

open PT4.Jk (KCls bc)

section lat

variable {D : ℕ} {U : Type} [Fintype U] {x x' : U → EV (D + 2)}

theorem adj_tr {j : ℕ} {f f' : ℕ → Set U} (h5 : rk x' Set.univ = D + 2) (hC : ∀ Z, Vf x Z ↔ Vf x' Z) (A : Adj x (D + 2) j f f') : Adj x' (D + 2) j f f' :=
  ⟨fl_tr h5 hC A.1, fl_tr h5 hC A.2.1, A.2.2⟩

/-- a corner of a face of rank d + 1 is the lower part of a full flag -/
theorem flag_extD (h5 : rk x Set.univ = D + 2) {F : Set U} (hF : Vf x F) {d : ℕ} (hd : d ≤ D) (hr : rk x F = d + 1) {φ : Fin (d + 1) → Set U} {v : Fin (d + 1) → U} (hφ : ∀ i, Vf x (φ i)) (sF : ∀ i, φ i ⊆ F) (vF : ∀ i, v i ∈ F) (vn : ∀ i, v i ∉ φ i) (mo : ∀ i k, i < k → φ i ⊆ φ k ∧ v i ∈ φ k) :
    ∃ f : ℕ → Set U, Fl x (D + 2) f ∧ f (d + 1) = F ∧ ∀ i : Fin (d + 1), v i ∈ f (i.1 + 1) ∧ v i ∉ f i.1 := by
  classical
  have up : ∀ (m r : ℕ) (Z : Set U), r + m = D + 2 → Vf x Z → rk x Z = r → ∃ f : ℕ → Set U, f r = Z ∧ (∀ i, r ≤ i → i < D + 2 → Vf x (f i) ∧ f i ⊂ f (i + 1)) ∧ ∀ i, D + 2 ≤ i → f i = Set.univ := by
    intro m
    induction m with
    | zero =>
      intro r Z h hZ hr
      refine ⟨fun _ => Set.univ, ?_, fun i a b => by omega, fun _ _ => rfl⟩
      by_contra q
      have := face_rk_lt hZ (lt_of_le_of_ne (Set.subset_univ _) (Ne.symm q)); omega
    | succ m ih =>
      intro r Z h hZ hr
      have ne : Z ≠ Set.univ := by rintro rfl; omega
      obtain ⟨Z', a, b, -, c⟩ := cover hZ _ Set.univ rfl (vf_univ x) (lt_of_le_of_ne (Set.subset_univ _) ne)
      obtain ⟨f, f1, f2, f3⟩ := ih (r + 1) Z' (by omega) a (by omega)
      refine ⟨fun i => if i = r then Z else f i, by simp, fun i i1 i2 => ?_, fun i hi => ?_⟩
      · by_cases q : i = r
        · subst q
          simp only [ite_true, Nat.succ_ne_self, ite_false]
          rw [f1]; exact ⟨hZ, b⟩
        · have q' : i + 1 ≠ r := by omega
          simp only [q, q', ite_false]; exact f2 i (by omega) i2
      · have q : i ≠ r := by omega
        simp only [q, ite_false]; exact f3 i hi
  obtain ⟨u, u1, u2, u3⟩ := up (D + 1 - d) (d + 1) F (by omega) hF hr
  let f : ℕ → Set U := fun i => if h : i < d + 1 then φ ⟨i, h⟩ else u i
  have fl : ∀ i (h : i < d + 1), f i = φ ⟨i, h⟩ := fun i h => dif_pos h
  have fu : ∀ i, d + 1 ≤ i → f i = u i := fun i h => dif_neg (by omega)
  have hs : ∀ i < D + 2, Vf x (f i) ∧ f i ⊂ f (i + 1) := fun i hi => by
    rcases lt_trichotomy i d with h | h | h
    · rw [fl i (by omega), fl (i + 1) (by omega)]
      have := mo ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      exact ⟨hφ _, (Set.ssubset_iff_of_subset this.1).2 ⟨_, this.2, vn _⟩⟩
    · rw [fl i (by omega), fu (i + 1) (by omega), show i + 1 = d + 1 by omega, u1]
      exact ⟨hφ _, (Set.ssubset_iff_of_subset (sF _)).2 ⟨_, vF _, vn _⟩⟩
    · rw [fu i (by omega), fu (i + 1) (by omega)]; exact u2 i (by omega) hi
  refine ⟨f, chn h5 hs fun i hi => by rw [fu i (by omega)]; exact u3 i hi, by rw [fu _ le_rfl, u1], fun i => ⟨?_, by rw [fl i.1 i.2]; exact vn i⟩⟩
  by_cases h : i.1 = d
  · rw [fu _ (by omega), show i.1 + 1 = d + 1 by omega, u1]; exact vF _
  · rw [fl _ (by have := i.2; omega : i.1 + 1 < d + 1)]; exact (mo i ⟨i.1 + 1, by have := i.2; omega⟩ (Fin.lt_def.2 (Nat.lt_succ_self _))).2

end lat

section pt1

variable {D : ℕ} {U J : Type} [Fintype U] {x : U → EV (D + 2)}

/-- points of the boundary, seen from an inner point -/
theorem gf_of {dm : J → ℕ} {sg q : EV (D + 2)} {M : ∀ j, Fin (dm j + 1) → EV (D + 2)} (h0 : ∀ j n, sg ⬝ᵥ M j n = 0) (li : ∀ j, LinearIndependent ℝ (M j)) (X : J → EV (D + 2)) (hX : ∀ j, M j 0 = X j - q) (bd : ∀ j, ∃ n : EV (D + 2), n ⬝ᵥ X j = 0 ∧ 0 < n ⬝ᵥ q ∧ ∀ i, 0 ≤ n ⬝ᵥ X i) (ne : ∀ i j, i ≠ j → X i ≠ X j) : Gf sg M := by
  refine ⟨h0, li, fun i j ij t t0 h => ne i j ij ?_⟩
  rw [hX, hX] at h
  obtain ⟨n, n1, n2, n3⟩ := bd i
  obtain ⟨n', n1', n2', n3'⟩ := bd j
  have a := congrArg (n ⬝ᵥ ·) h
  have b := congrArg (n' ⬝ᵥ ·) h
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, n1, n1'] at a b
  have t1 : t = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra q; push Not at q
      have := mul_pos (sub_pos.2 q) n2'; have := n3' i; nlinarith
    · by_contra q; push Not at q
      have := mul_pos (sub_pos.2 q) n2; have := mul_nonneg t0.le (n3 j); nlinarith
  rw [t1, one_smul] at h
  exact sub_left_injective h

theorem st_li {f : ℕ → Set U} (hD : 3 ≤ D) (h5 : rk x Set.univ = D + 2) (F : Fl x (D + 2) f) {κ : Fin D → ℝ} (hκ : ∀ k, κ k ≠ 0) (s : ℝ) : LinearIndependent ℝ (st (mf x f) s κ) := by
  choose N hN using fun k => fm_ex (F.vf k)
  have z : ∀ k c, c < k → N k ⬝ᵥ mf x f c = 0 := fun k c h => (hN k).av0 (fl_mono F h)
  have p : ∀ k ≤ D + 1, 0 < N k ⬝ᵥ mf x f k := fun k h => (hN k).avp (fl_not h5 F (by omega) (by omega))
  have e0 : ∀ n : EV (D + 2), n ⬝ᵥ st (mf x f) s κ 0 = (1 - s) * (n ⬝ᵥ mf x f 0) + s * (n ⬝ᵥ mf x f 2) - n ⬝ᵥ mf x f (D + 1) := fun n => by
    simp only [st, Fin.cons_zero, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have e1 : ∀ (n : EV (D + 2)) (k : Fin D), n ⬝ᵥ st (mf x f) s κ k.succ = κ k * (n ⬝ᵥ mf x f (k.1 + 1) - n ⬝ᵥ mf x f 0) := fun n k => by
    simp only [st, Fin.cons_succ, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine tri_li _ (Fin.cons (N (D + 1)) fun k => N (k.1 + 1)) (Fin.cons (D + 1) fun k => k.1) ?_ (fun p q => ?_) fun q => ?_
  · intro p q; refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro; rfl
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := p.2; omega
    · simp only [Fin.cons_succ]; intro h; rw [Fin.ext h]
  · refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro h; exact absurd h (lt_irrefl _)
    · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
    · intro _; have := p.2
      rw [Fin.cons_zero, e1, z _ _ (by omega), z _ _ (by omega), sub_zero, mul_zero]
    · simp only [Fin.cons_succ]; intro h; have := q.2
      rw [e1, z _ _ (by omega), z _ _ (by omega), sub_zero, mul_zero]
  · refine Fin.cases ?_ (fun q => ?_) q
    · rw [Fin.cons_zero, e0, z _ _ (by omega), z _ _ (by omega)]; have := p (D + 1) le_rfl
      intro h; linarith
    · have := q.2
      rw [Fin.cons_succ, e1, z _ 0 (by omega), sub_zero]; exact mul_ne_zero (hκ q) (p _ (by omega)).ne'

/-- **THE FIRST SEGMENT** at one point: from the partial frames of the marked faces to the frames of flags -/
theorem fst_gf {dm : J → ℕ} {Fc : J → Set U} (h5 : rk x Set.univ = D + 2) (hD : 3 ≤ D) (dmD : ∀ j, dm j ≤ D) {l : J → EV (D + 2)} (hl : ∀ j, Fm x (Fc j) (l j)) (dis : ∀ i j, i ≠ j → Disjoint (Fc i) (Fc j)) {sg p : EV (D + 2)} (hsg : ∀ u, sg ⬝ᵥ x u = 1) (sp : sg ⬝ᵥ p = 1)
    (pn : ∀ n : EV (D + 2), (∀ u, 0 ≤ n ⬝ᵥ x u) → 0 ≤ n ⬝ᵥ p) (lp : ∀ j, 0 < l j ⬝ᵥ p) {f : J → ℕ → Set U} (F : ∀ j, Fl x (D + 2) (f j)) (fF : ∀ j, f j (dm j + 1) = Fc j) {w : ∀ j, Fin (dm j + 1) → U} (hw : ∀ j i, w j i ∈ f j (i.1 + 1) ∧ w j i ∉ f j i.1)
    {s : J → ℝ} (s0 : ∀ j, 0 < s j) (s1 : ∀ j, s j < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Gf sg fun j n => (1 - t) • (Fin.cons (avg x (Fc j) - p) fun i : Fin (dm j) => x (w j i.succ) - x (w j 0) : Fin (dm j + 1) → EV (D + 2)) n + t • st (mf x (f j)) (s j) (fun _ => 1) (Fin.castLE (by have := dmD j; omega) n) := by
  let M : ∀ j, Fin (dm j + 1) → EV (D + 2) := fun j n => (1 - t) • (Fin.cons (avg x (Fc j) - p) fun i : Fin (dm j) => x (w j i.succ) - x (w j 0) : Fin (dm j + 1) → EV (D + 2)) n + t • st (mf x (f j)) (s j) (fun _ => 1) (Fin.castLE (by have := dmD j; omega) n)
  let X : J → EV (D + 2) := fun j => (1 - t) • avg x (Fc j) + t • pt x (s j) (f j)
  let q : EV (D + 2) := (1 - t) • p + t • avg x Set.univ
  have wF : ∀ j i, w j i ∈ Fc j := fun j i => by rw [← fF]; exact fl_mono (F j) (by have := i.2; omega) (hw j i).1
  have M0 : ∀ j, M j 0 = X j - q := fun j => by
    show (1 - t) • (avg x (Fc j) - p) + t • ((1 - s j) • mf x (f j) 0 + s j • mf x (f j) 2 - mf x (f j) (D + 1)) = (1 - t) • avg x (Fc j) + t • ((1 - s j) • mf x (f j) 0 + s j • mf x (f j) 2) - ((1 - t) • p + t • avg x Set.univ)
    rw [mf_top (F j), smul_sub, smul_sub]; abel
  have M1 : ∀ j (i : Fin (dm j)), M j i.succ = (1 - t) • (x (w j i.succ) - x (w j 0)) + t • (mf x (f j) (i.1 + 1) - mf x (f j) 0) := fun j i => by
    show _ + t • ((1 : ℝ) • (mf x (f j) (i.1 + 1) - mf x (f j) 0)) = _; rw [one_smul]; rfl
  have Xd : ∀ (n : EV (D + 2)) j, n ⬝ᵥ X j = (1 - t) * (n ⬝ᵥ avg x (Fc j)) + t * ((1 - s j) * (n ⬝ᵥ mf x (f j) 0) + s j * (n ⬝ᵥ mf x (f j) 2)) := fun n j => by
    simp only [X, dotProduct_add, dotProduct_smul, smul_eq_mul, pt_dot]
  have qd : ∀ n : EV (D + 2), n ⬝ᵥ q = (1 - t) * (n ⬝ᵥ p) + t * (n ⬝ᵥ avg x Set.univ) := fun n => by
    simp only [q, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have t1' : 0 ≤ 1 - t := by linarith
  have ss : ∀ j, 0 ≤ 1 - s j := fun j => by have := s1 j; linarith
  have ne0 : ∀ j i, (f j (i + 1)).Nonempty := fun j i => ⟨w j 0, fl_mono (F j) (by simp) (hw j 0).1⟩
  have a1 : ∀ j i, sg ⬝ᵥ mf x (f j) i = 1 := fun j i => avg_one hsg (ne0 j i)
  have a2 : ∀ j, sg ⬝ᵥ avg x (Fc j) = 1 := fun j => avg_one hsg ⟨_, wF j 0⟩
  -- one form for the head
  have hf : ∀ j, ∃ n : EV (D + 2), (∀ u, 0 ≤ n ⬝ᵥ x u) ∧ n ⬝ᵥ avg x (Fc j) = 0 ∧ (∀ i, n ⬝ᵥ x (w j i) = 0) ∧ (∀ i ≤ D, t * (n ⬝ᵥ mf x (f j) i) = 0) ∧ 0 < n ⬝ᵥ q := fun j => by
    rcases t0.eq_or_lt with h | h
    · refine ⟨l j, (hl j).nn, (hl j).av0 subset_rfl, fun i => ((hl j).z _).2 (wF j i), fun i _ => by rw [← h, zero_mul], ?_⟩
      rw [qd, ← h]; have := lp j; linarith
    · obtain ⟨n, hn⟩ := fm_ex ((F j).vf (D + 1))
      have sb : Fc j ⊆ f j (D + 1) := by rw [← fF]; exact fl_mono (F j) (by have := dmD j; omega)
      refine ⟨n, hn.nn, hn.av0 sb, fun i => (hn.z _).2 (sb (wF j i)), fun i hi => ?_, ?_⟩
      · rw [show n ⬝ᵥ mf x (f j) i = 0 from hn.av0 (fl_mono (F j) (by omega)), mul_zero]
      · have := mul_pos h (show 0 < n ⬝ᵥ avg x Set.univ from hn.avp (by rw [← (F j).2 (D + 2) le_rfl]; exact fl_not h5 (F j) (by omega) le_rfl))
        have := mul_nonneg t1' (pn n hn.nn); rw [qd]; linarith
  choose n n1 n2 n3 n4 n5 using hf
  have nX : ∀ j, n j ⬝ᵥ X j = 0 := fun j => by
    have h1 := n4 j 0 (by omega); have h2 := n4 j 2 (by omega)
    rw [Xd, n2]; linear_combination (1 - s j) * h1 + s j * h2
  have PT4.Noc.Xt : ∀ (n : EV (D + 2)), (∀ u, 0 ≤ n ⬝ᵥ x u) → ∀ i, 0 ≤ n ⬝ᵥ X i := fun n hn i => by
    rw [Xd]
    exact add_nonneg (mul_nonneg t1' (avg_nn hn _)) (mul_nonneg t0 (add_nonneg (mul_nonneg (ss i) (avg_nn hn _)) (mul_nonneg (s0 i).le (avg_nn hn _))))
  show Gf sg M
  refine gf_of (q := q) (fun j => ?_) (fun j => ?_) X M0 (fun j => ⟨n j, nX j, n5 j, PT4.Noc.Xt _ (n1 j)⟩) fun i j ij hij => ?_
  · refine Fin.cases ?_ fun i => ?_
    · rw [M0, dotProduct_sub, Xd, qd, a1, a1, a2, sp, avg_one hsg ⟨w j 0, trivial⟩]; ring
    · rw [M1]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsg, a1]; ring
  · choose N hN using fun k => fm_ex ((F j).vf k)
    refine tri_li _ (Fin.cons (n j) fun k => N (k.1 + 1)) (Fin.cons (D + 1) fun k => k.1) ?_ (fun p q => ?_) fun q => ?_
    · have := dmD j
      intro p q; refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · intro; rfl
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := p.2; omega
      · simp only [Fin.cons_succ]; intro h; rw [Fin.ext h]
    · have := dmD j
      refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · intro h; exact absurd h (lt_irrefl _)
      · simp only [Fin.cons_zero, Fin.cons_succ]; intro h; have := q.2; omega
      · intro _; have := p.2
        have h1 := n4 j (p.1 + 1) (by omega); have h2 := n4 j 0 (by omega)
        rw [Fin.cons_zero, M1]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, n3]
        linear_combination h1 - h2
      · simp only [Fin.cons_succ]; intro h; have := q.2
        have z1 : N (q.1 + 1) ⬝ᵥ x (w j p.succ) = 0 := ((hN _).z _).2 (fl_mono (F j) (by simp only [Fin.val_succ]; omega) (hw j p.succ).1)
        have z2 : N (q.1 + 1) ⬝ᵥ x (w j 0) = 0 := ((hN _).z _).2 (fl_mono (F j) (by simp) (hw j 0).1)
        have z3 : N (q.1 + 1) ⬝ᵥ mf x (f j) (p.1 + 1) = 0 := (hN _).av0 (fl_mono (F j) (by omega))
        have z4 : N (q.1 + 1) ⬝ᵥ mf x (f j) 0 = 0 := (hN _).av0 (fl_mono (F j) (by omega))
        rw [M1]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, z1, z2, z3, z4]; ring
    · refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, M0, dotProduct_sub, nX, zero_sub]; exact (neg_neg_of_pos (n5 j)).ne
      · have := q.2; have := dmD j
        have z1 : 0 < N (q.1 + 1) ⬝ᵥ x (w j q.succ) := lt_of_le_of_ne ((hN _).nn _) fun h => (hw j q.succ).2 (((hN _).z _).1 h.symm)
        have z2 : N (q.1 + 1) ⬝ᵥ x (w j 0) = 0 := ((hN _).z _).2 (fl_mono (F j) (by simp) (hw j 0).1)
        have z3 : 0 < N (q.1 + 1) ⬝ᵥ mf x (f j) (q.1 + 1) := (hN _).avp (fl_not h5 (F j) (by omega) (by omega))
        have z4 : N (q.1 + 1) ⬝ᵥ mf x (f j) 0 = 0 := (hN _).av0 (fl_mono (F j) (by omega))
        rw [Fin.cons_succ, M1]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, z2, z4, sub_zero]
        rcases t0.eq_or_lt with h | h
        · rw [← h]; intro q; linarith
        · have := mul_pos h z3; have := mul_nonneg t1' z1.le; intro q; linarith
  · -- the points do not meet
    have key : ∀ i j, i ≠ j → X i = X j → 0 < t * (s i * (l i ⬝ᵥ mf x (f i) 2)) - t * (s j * (l i ⬝ᵥ mf x (f j) 2)) := fun i j ij hij => by
      have e := congrArg (l i ⬝ᵥ ·) hij
      simp only [Xd] at e
      have dj : ∀ {Z : Set U}, Z ⊆ Fc j → Z.Nonempty → ¬ Z ⊆ Fc i := fun hZ ⟨u, hu⟩ h => Set.disjoint_left.1 (dis i j ij) (h hu) (hZ hu)
      have f1 : ∀ j, f j 1 ⊆ Fc j := fun j => by rw [← fF]; exact fl_mono (F j) (by omega)
      rw [(hl i).av0 subset_rfl, show l i ⬝ᵥ mf x (f i) 0 = 0 from (hl i).av0 (f1 i)] at e
      have g1 : 0 < l i ⬝ᵥ avg x (Fc j) := (hl i).avp (dj subset_rfl ⟨_, wF j 0⟩)
      have g2 : 0 < l i ⬝ᵥ mf x (f j) 0 := (hl i).avp (dj (f1 j) (ne0 j 0))
      have g3 : 0 < (1 - t) * (l i ⬝ᵥ avg x (Fc j)) + t * ((1 - s j) * (l i ⬝ᵥ mf x (f j) 0)) := by
        have h2 := mul_pos (by have := s1 j; linarith : 0 < 1 - s j) g2
        rcases t0.eq_or_lt with h | h
        · rw [← h]; linarith
        · have := mul_pos h h2; have := mul_nonneg t1' g1.le; linarith
      linarith
    have k1 := key i j ij hij
    have k2 := key j i ij.symm hij.symm
    have tp : 0 < t := by
      rcases t0.eq_or_lt with h | h
      · rw [← h] at k1; simp at k1
      · exact h
    have np : ∀ i j, 0 ≤ l i ⬝ᵥ mf x (f j) 2 := fun i j => avg_nn (hl i).nn _
    have sub : ∀ i j, 0 < t * (s i * (l i ⬝ᵥ mf x (f i) 2)) - t * (s j * (l i ⬝ᵥ mf x (f j) 2)) → Fc i ⊆ f i 3 := fun i j k => by
      have h : l i ⬝ᵥ mf x (f i) 2 ≠ 0 := fun h => by
        rw [h] at k; have := mul_nonneg t0 (mul_nonneg (s0 j).le (np i j)); linarith
      rw [← fF]
      refine fl_mono (F i) ?_
      by_contra q
      exact h ((hl i).av0 (by rw [← fF]; exact fl_mono (F i) (by omega)))
    have sj := sub j i k2
    obtain ⟨m, hm⟩ := fm_ex ((F j).vf 3)
    have e := congrArg (m ⬝ᵥ ·) hij
    simp only [Xd] at e
    rw [hm.av0 sj, show m ⬝ᵥ mf x (f j) 0 = 0 from hm.av0 (fl_mono (F j) (by omega)), show m ⬝ᵥ mf x (f j) 2 = 0 from hm.av0 subset_rfl] at e
    have b1 := mul_nonneg t1' (avg_nn hm.nn (Fc i))
    have b2 := mul_nonneg t0 (mul_nonneg (ss i) (avg_nn hm.nn (f i 1)))
    have b3 := mul_nonneg t0 (mul_nonneg (s0 i).le (avg_nn hm.nn (f i 3)))
    change 0 ≤ t * ((1 - s i) * (m ⬝ᵥ mf x (f i) 0)) at b2
    change 0 ≤ t * (s i * (m ⬝ᵥ mf x (f i) 2)) at b3
    have : t * (s i * (m ⬝ᵥ mf x (f i) 2)) = 0 := by linarith
    have : m ⬝ᵥ mf x (f i) 2 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left tp.ne')).resolve_left (s0 i).ne'
    have e3 : f i 3 = f j 3 := PT4.Mk.eq_of_rk ((F i).vf _) (hm.sub this) (by rw [(F i).rk_eq h5 (by omega), (F j).rk_eq h5 (by omega)])
    have e4 : mf x (f i) 2 = mf x (f j) 2 := by unfold mf; rw [e3]
    rw [e4] at k1 k2
    have h1 : s j < s i := by
      by_contra h; push Not at h
      have := mul_nonneg t0 (mul_nonneg (sub_nonneg.2 h) (np i j)); linarith
    have h2 : s i < s j := by
      by_contra h; push Not at h
      have := mul_nonneg t0 (mul_nonneg (sub_nonneg.2 h) (np j j)); linarith
    exact lt_asymm h1 h2

end pt1

end PT4.Dw
