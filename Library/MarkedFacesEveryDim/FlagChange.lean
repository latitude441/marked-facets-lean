/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FlagSimplex
public import Library.TwoFacetsJointAnyDim.NullHomotopic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
One column moves, every vertex flag, and frames of every size.
S is any set, F a class of functions S -> R that is closed under +, *, 1/f for f without zero, and holds the constant algebraic numbers (`FunCls F`). A BODY is `Fam F x l Z`: for each y in S the vectors x y w (w in W) are the vertex rays and the forms l y f (f in Phi) the facets of one pointed full-dimensional polyhedral cone in R^n, each ray and each facet listed once, all entries in F, and l y f is 0 at x y w exactly if Z f w; the table Z does not depend on y. `Slab F h D D'`: there is a body in R^(n+1) = R x R^n with one facet {first coordinate 0} that carries the vectors D, a disjoint facet {first coordinate = h} that carries the vectors D', and entries in F. `Good F h T`: T_1, .., T_n are a basis of R^n, positive for h, with entries in F. `On Z T w`: w is on all facets of the set T; so T stands for a FACE. `Mov F h T U`: U comes from the simplex T by steps that are known to give slabs (scale the vectors, a shear along ker h, renumber, add multiples of one vector to the others, always positive for h).
`mov_col`: scale U_k by a_k. Put p_j = a_j^2 + 1 and q_j = p_j - a_j; both are positive. Add p_j U_j for each j not k, one after the other; h stays positive. Then subtract q_j U_j one after the other. The value of h is at each moment at least its value at the end, because what is still to be subtracted is positive; and the end value h(sum a_j U_j) is positive.
 `flag_slab`: take s_i from `flag_ex` and write x_(v_k) = sum_j a_kj x_(s_j). Let phi_j be the sum of the forms of T j: it is 0 on the face T j and positive on all other vertices. If a_kj is not 0 for some j > k, take the largest such j: phi_j is 0 at v_k and at s_i for i < j, so 0 = a_kj phi_j(s_j), false. So a_kj = 0 for j > k. Then phi_k(v_k) = a_kk phi_k(s_k), so a_kk > 0. Replace s_(n-1), s_(n-2), .., s_0 in this order by v_(n-1), .., v_0; each step is one `mov_col`, because the vectors with smaller number are not yet changed.
 `slab_fr`: with p = T_0 / h(T_0) and the frame b the simplex T is, after scaling, p, p + b_1, .., p + b_D. An elementary matrix replaces p + b_j by (p + b_j) + f (p + b_i) - f p: `mov_col`, h = 1. A positive diagonal matrix: scale, then add and subtract multiples of p. A permutation renumbers. At the end the shear v -> v + h(v) (p' - p) and a scaling give T'.

Notes on the statements. All coefficients are in F. The matrix M acts on the right: b'_j = sum_i M_ij b_i (`bmD`).

=== STATEMENTS
* `mov_col`: one vector U_k of a simplex may be replaced by any combination sum a_j U_j with a_k > 0 that is positive for h.
* `flag_slab` (n >= 2, S not empty): T as in `Library/MarkedFacesEveryDim/FlagSimplex.lean`, and v_0, .., v_(n-1) ANY vertices with v_i on the face T (i+1), not on T i. Then (x_(v_i)) is `Good` and the body is slab-equivalent to the simplex of the x_(v_i).
* `slab_fr` (D >= 1, vectors in R^(D+1)): the FRAME `cfD h T` of a simplex T_0, .., T_D is the list T_i / h(T_i) - T_0 / h(T_0), i = 1 .. D. If the frame of T' is the frame of T times a matrix M(y) with `Ep F M`, a product of matrices 1 + f E_ij, positive diagonal matrices and permutations with entries in F, then T and T' are slab-equivalent.
* `bmD`: the frame β times the matrix M
* `frD`: the simplex p, p + β_1, .., p + β_D
-/

/-! # Marked faces every dim: flag change

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.De

open PT4.Dm PT4.Jc

open PT4.Jl hiding nr

open PT4.NocE (On)

open PT4.Fac (sumT)

open PT4.Dma.C1 (nr)

attribute [local instance] Classical.propDecidable

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

section col

variable (hF : FunCls F) {h : S → EV n} {T U : S → Fin n → EV n}

include hF

theorem mov_st {w : S → EV n} {k r : Fin n} (kr : k ≠ r) (U0 : ∀ y i, i ≠ k → 0 < h y ⬝ᵥ U y i) {d : S → ℝ} (dr : d ∈ F) (hp : ∀ y, 0 < h y ⬝ᵥ (w y + d y • U y r))
    (m : Mov F h T fun y i => if i = k then w y else U y i) : Mov F h T fun y i => if i = k then w y + d y • U y r else U y i := by
  have key : tadd (fun y i => if i = k then w y else U y i) r (fun y i => if i = k then d y else 0) = fun y i => if i = k then w y + d y • U y r else U y i := by
    funext y i
    by_cases q : i = r
    · subst q; simp [tadd, kr.symm]
    · by_cases q' : i = k
      · subst q'; simp [tadd, kr.symm, q]
      · simp [tadd, q, q']
  rw [← key]
  refine Mov.add r _ (fun i => ?_) (fun y i => ?_) m
  · by_cases q : i = k
    · simpa [q] using dr
    · simpa [q] using cls_zero hF
  · rw [key]; simp only; split_ifs with q
    · exact hp y
    · exact U0 y i q

theorem mov_sum {w : S → EV n} {k : Fin n} (U0 : ∀ y i, i ≠ k → 0 < h y ⬝ᵥ U y i) {d : S → Fin n → ℝ} (dr : ∀ j, (fun y => d y j) ∈ F)
    (m : Mov F h T fun y i => if i = k then w y else U y i) (s : Finset (Fin n)) : k ∉ s → (∀ y, ∀ s' ⊆ s, 0 < h y ⬝ᵥ (w y + ∑ j ∈ s', d y j • U y j)) →
    Mov F h T fun y i => if i = k then w y + ∑ j ∈ s, d y j • U y j else U y i := by
  induction s using Finset.induction_on with
  | empty => intro _ _; simpa using m
  | insert a s ha ih =>
    intro hk hp
    have e : ∀ y, w y + ∑ j ∈ insert a s, d y j • U y j = w y + ∑ j ∈ s, d y j • U y j + d y a • U y a := fun y => by rw [Finset.sum_insert ha]; abel
    have := mov_st hF (r := a) (d := fun y => d y a) (fun q => hk (q ▸ Finset.mem_insert_self _ _)) U0 (dr a) (w := fun y => w y + ∑ j ∈ s, d y j • U y j) (fun y => by
      rw [← e]; exact hp y _ subset_rfl) (ih (fun q => hk (Finset.mem_insert_of_mem q)) fun y s' hs => hp y s' (hs.trans (Finset.subset_insert _ _)))
    simpa only [e] using this

/-- ONE COLUMN: the vector U_k is replaced by a combination of all U_j with a positive coefficient at U_k; only the new vector must be positive for h -/
theorem mov_col (m : Mov F h T U) (U0 : ∀ y i, 0 < h y ⬝ᵥ U y i) (k : Fin n) {a : S → Fin n → ℝ} (ar : ∀ j, (fun y => a y j) ∈ F) (ak : ∀ y, 0 < a y k) (hp : ∀ y, 0 < h y ⬝ᵥ ∑ j, a y j • U y j) :
    Mov F h T fun y i => if i = k then ∑ j, a y j • U y j else U y i := by
  let p : S → Fin n → ℝ := fun y j => a y j * a y j + 1
  have pr : ∀ j, (fun y => p y j) ∈ F := fun j => hF.add _ (hF.mul _ (ar j) _ (ar j)) _ (cls_one hF)
  have p0 : ∀ y j, 0 < p y j := fun y j => by have := mul_self_nonneg (a y j); show 0 < _ + 1; linarith
  have q0 : ∀ y j, 0 < p y j - a y j := fun y j => by show 0 < a y j * a y j + 1 - a y j; nlinarith [sq_nonneg (a y j - 1 / 2)]
  have m1 : Mov F h T fun y i => if i = k then a y k • U y k else U y i := by
    convert Mov.scale (fun y i => if i = k then a y k else 1) (fun i => by
      by_cases q : i = k
      · simpa [q] using ar k
      · simpa [q] using cls_one hF) (fun y i => by split_ifs; exacts [ak y, one_pos]) m using 1
    funext y i; split_ifs with q
    · rw [q]
    · rw [one_smul]
  have m2 := mov_sum hF (fun y i _ => U0 y i) (d := p) pr m1 (Finset.univ.erase k) (Finset.notMem_erase _ _) fun y s' _ => by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sum]
    refine add_pos_of_pos_of_nonneg (mul_pos (ak y) (U0 y k)) (Finset.sum_nonneg fun j _ => ?_)
    rw [dotProduct_smul]; exact (mul_pos (p0 y j) (U0 y j)).le
  have e : ∀ y, a y k • U y k + ∑ j ∈ Finset.univ.erase k, p y j • U y j + ∑ j ∈ Finset.univ.erase k, (-(p y j - a y j)) • U y j = ∑ j, a y j • U y j := fun y => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← add_smul]; congr 1; ring
  have m3 := mov_sum hF (fun y i _ => U0 y i) (d := fun y j => -(p y j - a y j)) (fun j => cls_neg hF (cls_sub hF (pr j) (ar j))) m2 (Finset.univ.erase k) (Finset.notMem_erase _ _) fun y s' hs => by
    have h1 : 0 < h y ⬝ᵥ (a y k • U y k + ∑ j ∈ Finset.univ.erase k, p y j • U y j + (∑ j ∈ Finset.univ.erase k \ s', (-(p y j - a y j)) • U y j + ∑ j ∈ s', (-(p y j - a y j)) • U y j)) := by
      rw [Finset.sum_sdiff hs, e]; exact hp y
    have h2 : h y ⬝ᵥ ∑ j ∈ Finset.univ.erase k \ s', (-(p y j - a y j)) • U y j ≤ 0 := by
      rw [dotProduct_sum]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul, neg_mul]; exact neg_nonpos.2 (mul_pos (q0 y j) (U0 y j)).le
    simp only [dotProduct_add] at h1 ⊢; linarith
  simpa only [e] using m3

end col

/-- EVERY VERTEX FLAG: a body with a flag of faces is slab-equivalent to the simplex of ANY choice of vertices v_i in face i+1, not in face i; and these vectors are a basis -/
theorem flag_slab (hF : FunCls F) [Nonempty S] (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop}
    (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) {T : ℕ → Set Φ} (an : ∀ j, T (j + 1) ⊆ T j) {v : Fin n → W} (hv : ∀ i : Fin n, On Z (T (i.1 + 1)) (v i) ∧ ¬ On Z (T i.1) (v i)) :
    PT4.Jl.Good F h (fun y i => x y (v i)) ∧ Slab F h x fun y i => x y (v i) := by
  have anti : Antitone T := antitone_nat_of_succ_le an
  have up : ∀ {i j w}, i ≤ j → On Z (T i) w → On Z (T j) w := fun hij H f hf => H f (anti hij hf)
  obtain ⟨σ, hσ, G, s⟩ := flag_ex hF hn hh P h0 an fun j hj => ⟨_, hv ⟨j, hj⟩⟩
  let a : S → Fin n → Fin n → ℝ := fun y k j => PT4.Jl.dl (fun y i => x y (σ i)) y j ⬝ᵥ x y (v k)
  have ae : ∀ y k, x y (v k) = ∑ j, a y k j • x y (σ j) := fun y k => G.exp' y _
  have ar : ∀ k j, (fun y => a y k j) ∈ F := fun k j => CV.dot hF ((G.fam hF).lr j) (P.xr _)
  have a0 : ∀ y k j, k < j → a y k j = 0 := fun y k => by
    by_contra q; push Not at q
    obtain ⟨j1, hj1, hj2⟩ := q
    obtain ⟨j, hj, jm⟩ := (Finset.univ.filter fun j => k < j ∧ a y k j ≠ 0).exists_max_image id ⟨j1, by simpa using ⟨hj1, hj2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj jm
    obtain ⟨φ, hφ⟩ := sumT (P.pol y) (P.tab y) (T j.1)
    have e := congrArg (φ ⬝ᵥ ·) (ae y k)
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
    rw [(hφ _).2.2 (up (by have := Fin.lt_def.1 hj.1; omega) (hv k).1), Finset.sum_eq_single j (fun i _ hi => ?_) fun z => absurd (Finset.mem_univ _) z] at e
    · exact (mul_ne_zero hj.2 fun z => (hσ j).2 ((hφ _).2.1 z)) e.symm
    · rcases lt_or_gt_of_ne hi with r | r
      · rw [(hφ _).2.2 (up (by have := Fin.lt_def.1 r; omega) (hσ i).1), mul_zero]
      · by_cases z : a y k i = 0
        · rw [z, zero_mul]
        · exact absurd (jm i ⟨hj.1.trans r, z⟩) (not_le.2 r)
  have ap : ∀ y k, 0 < a y k k := fun y k => by
    obtain ⟨φ, hφ⟩ := sumT (P.pol y) (P.tab y) (T k.1)
    have e := congrArg (φ ⬝ᵥ ·) (ae y k)
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) fun z => absurd (Finset.mem_univ _) z] at e
    · have h1 : 0 < φ ⬝ᵥ x y (v k) := lt_of_le_of_ne (hφ _).1 fun z => (hv k).2 ((hφ _).2.1 z.symm)
      rw [e] at h1
      exact (pos_iff_pos_of_mul_pos h1).2 (lt_of_le_of_ne (hφ _).1 fun z => (hσ k).2 ((hφ _).2.1 z.symm))
    · rcases lt_or_gt_of_ne hi with r | r
      · rw [(hφ _).2.2 (up (by have := Fin.lt_def.1 r; omega) (hσ i).1), mul_zero]
      · rw [a0 y k i r, zero_mul]
  have key : ∀ m ≤ n, Mov F h (fun y i => x y (σ i)) fun y i => if n - m ≤ i.1 then x y (v i) else x y (σ i) := by
    intro m
    induction m with
    | zero =>
      intro _
      convert Mov.refl (F := F) (h := h) (T := fun y i => x y (σ i)) using 1
      funext y i; exact ite_eq_right (by have := i.2; omega)
    | succ m ih =>
      intro hm
      let k : Fin n := ⟨n - (m + 1), by omega⟩
      have es : ∀ y, ∑ j, a y k j • (if n - m ≤ j.1 then x y (v j) else x y (σ j)) = x y (v k) := fun y => by
        rw [ae y k]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases q : n - m ≤ j.1
        · rw [a0 y k j (Fin.lt_def.2 (by show n - (m + 1) < _; omega)), zero_smul, zero_smul]
        · rw [ite_eq_right q]
      have := mov_col hF (ih (by omega)) (fun y i => by split_ifs; exacts [h0 y _, h0 y _]) k (ar k) (fun y => ap y k) fun y => by rw [es]; exact h0 y _
      convert this using 1
      funext y i
      by_cases q : i = k
      · rw [ite_eq_left q, es, q]; exact ite_eq_left le_rfl
      · have : i.1 ≠ n - (m + 1) := fun z => q (Fin.ext z)
        rw [ite_eq_right q]
        by_cases r : n - m ≤ i.1
        · rw [ite_eq_left r, ite_eq_left (by omega)]
        · rw [ite_eq_right r, ite_eq_right (by omega)]
  have m := key n le_rfl
  have e : (fun y (i : Fin n) => if n - n ≤ i.1 then x y (v i) else x y (σ i)) = fun y i => x y (v i) := by
    funext y i; exact ite_eq_left (by omega)
  rw [e] at m
  obtain ⟨g, t⟩ := slab_mov hF hn hh G m
  exact ⟨g, s.trans hF hn hh t⟩

section fr

variable {D : ℕ}

/-- the products of elementary matrices, positive diagonal matrices and permutations, with entries in the class F -/
inductive Ep (F : Set (S → ℝ)) : (S → Matrix (Fin D) (Fin D) ℝ) → Prop
  | one : Ep F fun _ => 1
  | ele {M} (i j : Fin D) (ij : i ≠ j) (f : S → ℝ) (fr : f ∈ F) : Ep F M → Ep F fun y => M y * transvection i j (f y)
  | dia {M} (t : S → Fin D → ℝ) (tr : ∀ i, (fun y => t y i) ∈ F) (t0 : ∀ y i, 0 < t y i) : Ep F M → Ep F fun y => M y * diagonal (t y)
  | prm {M} (sg : Equiv.Perm (Fin D)) : Ep F M → Ep F fun y => (M y).submatrix id sg

/-- the frame β times the matrix M -/
def bmD (β : S → Fin D → EV n) (M : S → Matrix (Fin D) (Fin D) ℝ) : S → Fin D → EV n := fun y j => ∑ i, M y i j • β y i

/-- the simplex p, p + β_1, .., p + β_D -/
def frD (p : S → EV n) (β : S → Fin D → EV n) : S → Fin (D + 1) → EV n := fun y => Fin.cons (p y) fun i => p y + β y i

theorem bmD_mul (β : S → Fin D → EV n) (M K : S → Matrix (Fin D) (Fin D) ℝ) : bmD (bmD β M) K = bmD β fun y => M y * K y := by
  funext y j
  simp only [bmD, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem bmD_one (β : S → Fin D → EV n) : bmD β (fun _ => 1) = β := by
  funext y j; simp [bmD, Matrix.one_apply, ite_smul]

theorem bmD_tv (β : S → Fin D → EV n) {i j : Fin D} (ij : i ≠ j) (f : S → ℝ) (y a) : bmD β (fun y => transvection i j (f y)) y a = β y a + if a = j then f y • β y i else 0 := by
  simp only [bmD, transvection, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  · simp [Matrix.one_apply, ite_smul]
  · by_cases q : a = j
    · subst q; simp [Matrix.single_apply, ite_smul]
    · simp [Matrix.single_apply, q, Ne.symm q]

theorem bmD_di (β : S → Fin D → EV n) (t : S → Fin D → ℝ) (y a) : bmD β (fun y => diagonal (t y)) y a = t y a • β y a := by
  simp [bmD, Matrix.diagonal_apply, ite_smul]

variable (hF : FunCls F) {h : S → EV (D + 1)} {T : S → Fin (D + 1) → EV (D + 1)} {p : S → EV (D + 1)} (hp : ∀ y, h y ⬝ᵥ p y = 1)

include hF hp

theorem hfrD {β : S → Fin D → EV (D + 1)} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (y k) : h y ⬝ᵥ frD p β y k = 1 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact hp y
  · show h y ⬝ᵥ (p y + β y i) = 1; rw [dotProduct_add, hp, hb, add_zero]

theorem hbmD {β : S → Fin D → EV (D + 1)} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (M : S → Matrix (Fin D) (Fin D) ℝ) (y i) : h y ⬝ᵥ bmD β M y i = 0 := by
  unfold bmD; rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, hb, smul_zero]

theorem movD_ele {β : S → Fin D → EV (D + 1)} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (frD p β)) {i j : Fin D} (ij : i ≠ j) {f : S → ℝ} (hf : f ∈ F) : Mov F h T (frD p (bmD β fun y => transvection i j (f y))) := by
  have ne : i.succ ≠ j.succ := fun q => ij (Fin.succ_injective _ q)
  let a : S → Fin (D + 1) → ℝ := fun y => Fin.cons (-f y) fun l => if l = j then 1 else if l = i then f y else 0
  have es : ∀ y, ∑ l, a y l • frD p β y l = p y + (β y j + f y • β y i) := fun y => by
    rw [Fin.sum_univ_succ]
    have : ∀ l : Fin D, a y l.succ • frD p β y l.succ = (if l = j then p y + β y l else 0) + if l = i then f y • (p y + β y l) else 0 := fun l => by
      show (if l = j then (1 : ℝ) else if l = i then f y else 0) • (p y + β y l) = _
      by_cases q : l = j
      · have : l ≠ i := fun r => ij (r.symm.trans q)
        rw [ite_eq_left q, ite_eq_left q, ite_eq_right this, one_smul, add_zero]
      · rw [ite_eq_right q, ite_eq_right q, zero_add]; split_ifs; exacts [rfl, zero_smul _ _]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    show (-f y) • p y + _ = _
    module
  have := mov_col hF m (fun y k => by rw [hfrD hF hp hb]; exact one_pos) j.succ (a := a) (fun l => by
      refine Fin.cases (cls_neg hF hf) (fun l => ?_) l
      show (fun y => if l = j then (1 : ℝ) else if l = i then f y else 0) ∈ F
      by_cases q : l = j
      · simpa [q] using cls_one hF
      · by_cases r : l = i
        · simpa [q, r, ij] using hf
        · simpa [q, r] using cls_zero hF) (fun y => by show 0 < (if j = j then (1 : ℝ) else _); rw [ite_eq_left rfl]; exact one_pos) fun y => by
    rw [es, dotProduct_add, dotProduct_add, dotProduct_smul, hp, hb, hb, smul_zero, add_zero, add_zero]; exact one_pos
  convert this using 1
  funext y l
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [ite_eq_right (Fin.succ_ne_zero j).symm]; rfl
  · show p y + bmD β _ y l = _
    rw [bmD_tv β ij]
    by_cases q : l = j
    · subst q; rw [ite_eq_left rfl, ite_eq_left rfl, es]
    · rw [ite_eq_right q, ite_eq_right fun r => q (Fin.succ_injective _ r), add_zero]; rfl

theorem movD_dia {β : S → Fin D → EV (D + 1)} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (frD p β)) {t : S → Fin D → ℝ} (tr : ∀ i, (fun y => t y i) ∈ F) (t0 : ∀ y i, 0 < t y i) : Mov F h T (frD p (bmD β fun y => diagonal (t y))) := by
  let k : S → Fin (D + 1) → ℝ := fun y => Fin.cons 1 (t y)
  have kr : ∀ i, (fun y => k y i) ∈ F := fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [cls_one hF, tr j]
  have k0 : ∀ y i, 0 < k y i := fun y i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [one_pos, t0 y j]
  have m1 := Mov.scale k kr k0 m
  have k1 : ∀ y, k y 0 = 1 := fun y => rfl
  have m2 := Mov.add 0 (fun _ _ => 1) (fun _ => cls_one hF) (fun y a => by
    have := k0 y a
    simp only [tadd]; split_ifs
    all_goals simp only [dotProduct_add, dotProduct_smul, hfrD hF hp hb, smul_eq_mul, mul_one, one_mul, k1]
    all_goals linarith) m1
  have m3 := Mov.add 0 (fun y a => -k y a) (fun a => cls_neg hF (kr a)) (fun y a => by
    have := k0 y a
    simp only [tadd]; split_ifs
    all_goals simp only [dotProduct_add, dotProduct_smul, hfrD hF hp hb, smul_eq_mul, mul_one, one_mul, k1]
    all_goals linarith) m2
  convert m3 using 1
  funext y a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [tadd, frD, k]
  · show p y + bmD β _ y a = _
    rw [bmD_di]
    simp only [tadd, ite_eq_right (Fin.succ_ne_zero a), ite_true, frD, k, Fin.cons_zero, Fin.cons_succ]
    module

theorem movD_prm {β : S → Fin D → EV (D + 1)} (m : Mov F h T (frD p β)) (σ : Equiv.Perm (Fin D)) : Mov F h T (frD p fun y i => β y (σ i)) := by
  have := Mov.perm (Equiv.Perm.decomposeFin.symm (0, σ)) m
  convert this using 1
  funext y a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [frD]
  · simp [frD]

theorem movD_prod {β : S → Fin D → EV (D + 1)} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (frD p β)) {M : S → Matrix (Fin D) (Fin D) ℝ} (e : Ep F M) : Mov F h T (frD p (bmD β M)) := by
  induction e with
  | one => rw [bmD_one]; exact m
  | dia t tr t0 _ ih => rw [← bmD_mul]; exact movD_dia hF hp (hbmD hF hp hb _) ih tr t0
  | ele i j ij f hf _ ih => rw [← bmD_mul]; exact movD_ele hF hp (hbmD hF hp hb _) ih ij hf
  | prm sg _ ih => exact movD_prm hF hp ih sg

omit hp

/-- the frame of a simplex T: its vectors on h = 1, minus the first one -/
noncomputable def cfD (h : S → EV (D + 1)) (T : S → Fin (D + 1) → EV (D + 1)) : S → Fin D → EV (D + 1) := fun y i => nr (h y) (T y) i.succ - nr (h y) (T y) 0

/-- two simplices whose frames differ by a product of elementary matrices are slab-equivalent -/
theorem slab_fr (hD : 1 ≤ D) (hh : CV F h) (G : PT4.Jl.Good F h T) {T' : S → Fin (D + 1) → EV (D + 1)} (G' : PT4.Jl.Good F h T') {M : S → Matrix (Fin D) (Fin D) ℝ} (hM : Ep F M) (e : cfD h T' = bmD (cfD h T) M) : Slab F h T T' := by
  refine (slab_mov hF (by omega) hh G ?_).2
  have n1 : ∀ {T : S → Fin (D + 1) → EV (D + 1)}, PT4.Jl.Good F h T → ∀ y i, h y ⬝ᵥ nr (h y) (T y) i = 1 := fun {T} G y i => by
    unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (G.pos y i).ne']
  have r1 : ∀ {T : S → Fin (D + 1) → EV (D + 1)}, PT4.Jl.Good F h T → ∀ i, (fun y => h y ⬝ᵥ T y i) ∈ F := fun {T} G i => CV.dot hF hh (G.cl i)
  have pr : ∀ {T : S → Fin (D + 1) → EV (D + 1)}, PT4.Jl.Good F h T → CV F fun y => nr (h y) (T y) 0 := fun {T} G => CV.smul hF (hF.inv _ (r1 G 0) fun y => (G.pos y 0).ne') (G.cl 0)
  have hb : ∀ {T : S → Fin (D + 1) → EV (D + 1)}, PT4.Jl.Good F h T → ∀ y i, h y ⬝ᵥ cfD h T y i = 0 := fun {T} G y i => by
    unfold cfD; rw [dotProduct_sub, n1 G, n1 G, sub_self]
  have m0 : Mov F h T (frD (fun y => nr (h y) (T y) 0) (cfD h T)) := by
    convert Mov.scale (fun y i => (h y ⬝ᵥ T y i)⁻¹) (fun i => hF.inv _ (r1 G i) fun y => (G.pos y i).ne') (fun y i => inv_pos.2 (G.pos y i)) (Mov.refl (F := F) (h := h) (T := T)) using 1
    funext y i
    refine Fin.cases rfl (fun i => ?_) i
    show nr (h y) (T y) 0 + (nr (h y) (T y) i.succ - nr (h y) (T y) 0) = nr (h y) (T y) i.succ; abel
  have m1 := movD_prod hF (n1 G · 0) (hb G) m0 hM
  rw [← e] at m1
  have m2 := Mov.tra (fun y => nr (h y) (T' y) 0 - nr (h y) (T y) 0) (CV.sub hF (pr G') (pr G)) (fun y => by rw [dotProduct_sub, n1 G, n1 G', sub_self]) m1
  have m3 := Mov.scale (fun y i => h y ⬝ᵥ T' y i) (r1 G') G'.pos m2
  convert m3 using 1
  funext y i
  have a1 : frD (fun y => nr (h y) (T y) 0) (cfD h T') y i + (nr (h y) (T' y) 0 - nr (h y) (T y) 0) = nr (h y) (T' y) i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · show nr (h y) (T y) 0 + (nr (h y) (T' y) 0 - nr (h y) (T y) 0) = _; abel
    · show nr (h y) (T y) 0 + (nr (h y) (T' y) i.succ - nr (h y) (T' y) 0) + (nr (h y) (T' y) 0 - nr (h y) (T y) 0) = _; abel
  rw [hfrD hF (n1 G · 0) (hb G'), one_smul, a1]
  unfold nr; rw [smul_smul, mul_inv_cancel₀ (G'.pos y i).ne', one_smul]

end fr

end PT4.De
