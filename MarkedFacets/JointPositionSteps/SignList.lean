/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointPositionSteps.RelativeOrientation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
One sign list for all members of Z.

The frames are independent and lie in sigma = 0, so they have independent coordinate columns; complete them to a basis. If c_i - p = t (c_j - p) with t > 0, then the values of l_i and l_j give t > 1 and t < 1. Signs: take s from one member. For another member and two facets, `ori_eq` and the clause say that s_i det B_i and s_j det B_j have the same sign; if they are negative, change the sign of the first basis vector; for a face that is not a facet, the last column of the completed matrix is free, so its sign can be chosen.

=== STATEMENTS
`pos_facts`: a possible family has the face lists FacA and forms in position. `cols`: the frames in a basis r of sigma = 0 are the first columns of square matrices with determinant not 0, and the first columns are pairwise not positive multiples; also dm_j <= D. `OneOri`: the clause on the orientation for ONE choice of a flag in each marked facet. `signs`: if Z is not empty, its members have face lists and forms in position and satisfy that clause, then there is ONE rational sign list s such that each member with each choice of forms has a basis r and matrices in Wd s.

=== FIDELITY
No published theorem is a hypothesis.
-/

open Matrix Module

set_option linter.unusedSectionVars false

namespace PT4.Jp
open PT4.Dm PT4.Dw PT4.Coo
open PT4.Mx (CrnX)
open PT4.Noc (FacA)
open PT4.Dma.C1 (nr ve)
open PT4Fin (Eh hom)

section
variable {D : ℕ} {J : Type} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ}

/-- the facts on one possible member: the lists are face lists, and there are the positive forms -/
theorem pos_facts {g : ∀ j, V j → EV (D + 2)} (h : Possible L dm g) : (∀ j, FacA (dm j) (L j) (g j)) ∧ ∃ l, PosMD g l := by
  obtain ⟨U, fU, P, e, ⟨q2, M, q5⟩, T, k, hT⟩ := h
  refine ⟨fun j => facA_of q2 (M.inj j) (M.fac j) (M.rk j) (q5 j) T fun a => hT j a, ?_⟩
  choose n n1 n2 using fun j => PT4.Coo.vf_dot' ((vf_ve P _).2 (M.fac j))
  let l : J → EV (D + 2) := fun j => (dotProductEquiv ℝ (Fin (D + 2))).symm ((dotProductBilin ℝ ℝ (n j)).comp (Jd.symm.trans T).symm.toLinearMap)
  have hl : ∀ j z, l j ⬝ᵥ z = n j ⬝ᵥ (Jd.symm.trans T).symm z := fun j z => congrArg (fun φ : Dual ℝ (EV (D + 2)) => φ z) ((dotProductEquiv ℝ (Fin (D + 2))).apply_symm_apply ((dotProductBilin ℝ ℝ (n j)).comp (Jd.symm.trans T).symm.toLinearMap))
  have hv : ∀ i j a, k j a * (l i ⬝ᵥ g j a) = n i ⬝ᵥ ve (P (e j a)) := fun i j a => by
    rw [← smul_eq_mul, ← dotProduct_smul, ← (hT j a).2, hl]
    show n i ⬝ᵥ Jd (T.symm (T (hom P (e j a)))) = _
    rw [LinearEquiv.symm_apply_apply, jd_ve]
  refine ⟨l, fun j a => ?_, fun i j ij a => ?_⟩
  · have := hv j j a; rw [n1 j _ ⟨a, rfl⟩] at this; exact (mul_eq_zero.1 this).resolve_left (hT j a).1.ne'
  · have h := n2 i (e j a) fun ⟨b, q⟩ => M.dis i j ij b a q
    rw [← hv] at h; exact (pos_iff_pos_of_mul_pos h).1 (hT j a).1

variable {g : ∀ j, V j → EV (D + 2)} {l : J → EV (D + 2)}

/-- scale all vectors to the value 1 of sigma -/
theorem scale_one (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) : ∃ g', SameJD g g' ∧ PosMD g' l ∧ ∀ j u, sgD l ⬝ᵥ g' j u = 1 := by
  refine ⟨fun j => nr (sgD l) (g j), ⟨LinearEquiv.refl ℝ _, fun j v => sgD l ⬝ᵥ g j v, fun j v => ⟨sg_pos J2 P j v, ?_⟩⟩, ⟨fun j v => nr_l0 P j v, fun i j ij v => ?_⟩, fun j v => nr_sg J2 P j v⟩
  · show g j v = (sgD l ⬝ᵥ g j v) • ((sgD l ⬝ᵥ g j v)⁻¹ • g j v)
    rw [smul_smul, mul_inv_cancel₀ (sg_pos J2 P j v).ne', one_smul]
  · rw [nr_dot]; exact mul_pos (inv_pos.2 (sg_pos J2 P j v)) (P.p i j ij v)

theorem sg_ne (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (j : J) (v : V j) : sgD l ≠ 0 := fun h => by
  have := sg_pos J2 P j v; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this

/-- a basis of sigma = 0 -/
theorem ker_basis {σ : EV (D + 2)} (h : σ ≠ 0) : ∃ r : Fin (D + 1) → EV (D + 2), LinearIndependent ℝ r ∧ ∀ k, σ ⬝ᵥ r k = 0 := by
  let φ : Dual ℝ (EV (D + 2)) := dotProductBilin ℝ ℝ σ
  have φ0 : φ ≠ 0 := fun q => h (dotProduct_self_eq_zero.1 (congrArg (fun ψ : Dual ℝ (EV (D + 2)) => ψ σ) q))
  have hr : finrank ℝ (LinearMap.ker φ) = D + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective φ0)]; simp
    rw [h2] at h1; simp only [finrank_fin_fun] at h1; omega
  let b := finBasisOfFinrankEq ℝ (LinearMap.ker φ) hr
  exact ⟨fun k => (b k : EV (D + 2)), b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun k => (b k).2⟩

theorem cons_li {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) {σ : EV (D + 2)} (r0 : ∀ k, σ ⬝ᵥ r k = 0) {X : EV (D + 2)} (hX : σ ⬝ᵥ X ≠ 0) : LinearIndependent ℝ (Fin.cons X r : Fin (D + 2) → EV (D + 2)) := by
  refine linearIndependent_finCons.2 ⟨hr, fun q => ?_⟩
  have key : Submodule.span ℝ (Set.range r) ≤ LinearMap.ker (dotProductBilin ℝ ℝ σ) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact r0 k
  exact hX (key q)

/-- coordinates in a basis of sigma = 0 -/
theorem ker_coord {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) {σ : EV (D + 2)} (s0 : σ ≠ 0) (r0 : ∀ k, σ ⬝ᵥ r k = 0) {z : EV (D + 2)} (hz : σ ⬝ᵥ z = 0) : ∃ a : Fin (D + 1) → ℝ, z = ∑ k, a k • r k := by
  have ss : σ ⬝ᵥ σ ≠ 0 := fun q => s0 (dotProduct_self_eq_zero.1 q)
  obtain ⟨a0, a, h⟩ : ∃ (a0 : ℝ) (a : Fin (D + 1) → ℝ), z = a0 • σ + ∑ k, a k • r k := by
    have h := exp_li (cons_li hr r0 ss) z
    rw [Fin.sum_univ_succ] at h
    exact ⟨_, fun k => (z ᵥ* (Matrix.of (Fin.cons σ r : Fin (D + 2) → EV (D + 2)))⁻¹) k.succ, h⟩
  have h1 : σ ⬝ᵥ z = a0 * (σ ⬝ᵥ σ) := by
    rw [h, dotProduct_add, dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun k _ => by rw [dotProduct_smul, r0, smul_zero], add_zero, smul_eq_mul]
  rw [hz] at h1
  rw [(mul_eq_zero.1 h1.symm).resolve_right ss, zero_smul, zero_add] at h
  exact ⟨a, h⟩

/-- the completed matrices of one member, without a rule for the signs -/
theorem cols (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (K : ∀ j, FacA (dm j) (L j) (g j)) {v : ∀ j, Fin (dm j + 1) → V j} (C : ∀ j, CrnX (L j) (v j)) {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) (r0 : ∀ k, sgD l ⬝ᵥ r k = 0) :
    ∃ (hd : ∀ j, dm j + 1 ≤ D + 1) (B : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), (∀ j, (B j).det ≠ 0) ∧ (∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => B i a 0) ≠ t • fun a => B j a 0) ∧
      ∀ j n, fra l g j (v j) n = ∑ k, B j k (Fin.castLE (hd j) n) • r k := by
  classical
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let j1 : J := Classical.arbitrary J
  have s0 := sg_ne J2 P j1 (v j1 0)
  choose A hA using fun j n => ker_coord hr s0 r0 (mXD_sg J2 P v j n)
  have li : ∀ j, LinearIndependent ℝ (A j) := fun j => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.1 (mXD_li J2 P (K j) (C j)) c ?_
    simp only [hA, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [smul_smul, ← Finset.sum_smul]
    rw [this, zero_smul]
  have hd : ∀ j, dm j + 1 ≤ D + 1 := fun j => by
    have := (li j).fintype_card_le_finrank
    simpa using this
  choose w hw1 hw2 _ using fun j => PT4.Dx.ext_un (N := D + 1) (D - dm j) (dm j + 1) (by have := hd j; omega) (hd j) _ (li j)
  refine ⟨hd, fun j => Matrix.of fun a n => w j n a, fun j => ?_, fun i j ij t t0 q => ?_, fun j n => ?_⟩
  · have := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 (hw1 j))
    rw [← det_transpose]
    exact isUnit_iff_ne_zero.1 this
  · have e : ∀ j, w j 0 = A j 0 := fun j => hw2 j 0
    have q1 : A i 0 = t • A j 0 := by rw [← e, ← e]; exact q
    have q2 : mXD l g v i 0 = t • mXD l g v j 0 := by
      rw [hA, hA, q1, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    have q3 : ctD l g i - pD l g = t • (ctD l g j - pD l g) := q2
    have a1 := congrArg (fun z => l j ⬝ᵥ z) q3
    have a2 := congrArg (fun z => l i ⬝ᵥ z) q3
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, ct_l0 P] at a1 a2
    have b1 := ct_lp J2 P ne ij.symm
    have b2 := ct_lp J2 P ne ij
    have c1 := p_lp J2 P ne i
    have c2 := p_lp J2 P ne j
    have t1 : t < 1 := by nlinarith
    nlinarith [mul_pos t0 b2]
  · rw [← fra_eq v, hA]
    exact Finset.sum_congr rfl fun k _ => by
      show _ = w j (Fin.castLE (hd j) n) k • r k
      rw [hw2]

/-- the orientation, read from the completed matrices of two marked facets -/
theorem ori_cols (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) {i j : J} (ij : i ≠ j) {a b : ℕ} (ha : a = D) (hb : b = D) (w : Fin (a + 1) → V i) (w' : Fin (b + 1) → V j) {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) (r0 : ∀ k, sgD l ⬝ᵥ r k = 0)
    (ea : a + 1 ≤ D + 1) (eb : b + 1 ≤ D + 1) {A B : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ n, fra l g i w n = ∑ k, A k (Fin.castLE ea n) • r k) (hB : ∀ n, fra l g j w' n = ∑ k, B k (Fin.castLE eb n) • r k) :
    ∃ c : ℝ, 0 < c ∧ ori g i j (fun n => w (Fin.cast (by rw [ha]) n)) (fun n => w' (Fin.cast (by rw [hb]) n)) = c * (A.det * B.det) := by
  subst ha hb
  exact ori_eq J2 P ne ij w w' hr r0 hA hB

theorem crn_cast {W : Type} {L : Set (Set W)} {a : ℕ} (ha : a = D) {w : Fin (a + 1) → W} (C : CrnX L w) : CrnX L fun n : Fin (D + 1) => w (Fin.cast (by rw [ha]) n) := by
  subst ha; exact C

theorem crn_cast' {W : Type} {L : Set (Set W)} {a : ℕ} (ha : a = D) {w : Fin (D + 1) → W} (C : CrnX L w) : CrnX L fun n : Fin (a + 1) => w (Fin.cast (by rw [ha]) n) := by
  subst ha; exact C

/-- ONE choice of a flag in each marked facet, with one sign for all members of Z -/
def OneOri (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (Z : Set (∀ j, V j → EV (D + 2))) : Prop :=
  ∃ v : ∀ j, Fin (D + 1) → V j, (∀ j, dm j = D → CrnX (L j) (v j)) ∧ ∀ i j, i ≠ j → dm i = D → dm j = D → ∀ g ∈ Z, ∀ h ∈ Z, (0 < ori g i j (v i) (v j) ↔ 0 < ori h i j (v i) (v j))

theorem same_one {Z : Set (∀ j, V j → EV (D + 2))} (ne : Z.Nonempty) (K : ∀ g ∈ Z, ∀ j, FacA (dm j) (L j) (g j)) (O : SameOri L dm Z) : OneOri L dm Z := by
  classical
  obtain ⟨g0, z0⟩ := ne
  have ex : ∀ j, ∃ v : Fin (D + 1) → V j, dm j = D → CrnX (L j) v := fun j => by
    obtain ⟨w, hw⟩ := crn_exD (K g0 z0 j)
    by_cases h : dm j = D
    · exact ⟨_, fun _ => crn_cast h hw⟩
    · exact ⟨fun _ => w 0, fun q => absurd q h⟩
  choose v hv using ex
  exact ⟨v, hv, fun i j ij hi hj g hg h hh => O i j ij hi hj _ _ (hv i hi) (hv j hj) g hg h hh⟩

/-- the signs: one sign list s for all members of Z -/
theorem signs (hD : 1 ≤ D) (J2 : 2 ≤ Fintype.card J) {Z : Set (∀ j, V j → EV (D + 2))} (ne : Z.Nonempty) (K : ∀ g ∈ Z, ∀ j, FacA (dm j) (L j) (g j)) (hl : ∀ g ∈ Z, ∃ l, PosMD g l) {v : ∀ j, Fin (dm j + 1) → V j} (C : ∀ j, CrnX (L j) (v j))
    (O : ∀ i j, i ≠ j → ∀ (hi : dm i = D) (hj : dm j = D), ∀ g ∈ Z, ∀ h ∈ Z, (0 < ori g i j (fun n => v i (Fin.cast (by rw [hi]) n)) (fun n => v j (Fin.cast (by rw [hj]) n)) ↔ 0 < ori h i j (fun n => v i (Fin.cast (by rw [hi]) n)) (fun n => v j (Fin.cast (by rw [hj]) n)))) :
    ∃ s : J → ℚ, (∀ j, s j ≠ 0) ∧ ∃ hd : ∀ j, dm j + 1 ≤ D + 1, ∀ g ∈ Z, ∀ l, PosMD g l → ∃ (r : Fin (D + 1) → EV (D + 2)) (B : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ), LinearIndependent ℝ r ∧ (∀ k, sgD l ⬝ᵥ r k = 0) ∧ B ∈ Wd (fun j => (s j : ℝ)) ∧
      ∀ j n, fra l g j (v j) n = ∑ k, B j k (Fin.castLE (hd j) n) • r k := by
  classical
  have neV : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let j1 : J := Classical.arbitrary J
  obtain ⟨g0, z0⟩ := ne
  obtain ⟨l0, P0⟩ := hl g0 z0
  obtain ⟨r0, r01, r02⟩ := ker_basis (sg_ne J2 P0 j1 (v j1 0))
  obtain ⟨hd, B0, b01, b02, b03⟩ := cols J2 P0 (K g0 z0) C r01 r02
  let s : J → ℚ := fun j => if 0 < (B0 j).det then 1 else -1
  have hs : ∀ j, 0 < (s j : ℝ) * (B0 j).det := fun j => by
    by_cases h : 0 < (B0 j).det
    · simp only [s, h, ite_true]; simpa using h
    · have : (B0 j).det < 0 := lt_of_le_of_ne (not_lt.1 h) (b01 j)
      simp only [s, h, ite_false]; simpa using this
  have hs0 : ∀ j, s j ≠ 0 := fun j => by simp only [s]; split_ifs <;> norm_num
  refine ⟨s, hs0, hd, fun g hg l P => ?_⟩
  obtain ⟨r, r1, r2⟩ := ker_basis (sg_ne J2 P j1 (v j1 0))
  obtain ⟨hd', B, b1, b2, b3⟩ := cols J2 P (K g hg) C r1 r2
  have key : ∀ i j, i ≠ j → dm i = D → dm j = D → 0 < ((s i : ℝ) * (B i).det) * ((s j : ℝ) * (B j).det) := fun i j ij hi hj => by
    obtain ⟨c, c0, hc⟩ := ori_cols J2 P neV ij hi hj (v i) (v j) r1 r2 (hd i) (hd j) (b3 i) (b3 j)
    obtain ⟨c', c0', hc'⟩ := ori_cols J2 P0 neV ij hi hj (v i) (v j) r01 r02 (hd i) (hd j) (b03 i) (b03 j)
    have := O i j ij hi hj g hg g0 z0
    rw [hc, hc', mul_pos_iff_of_pos_left c0, mul_pos_iff_of_pos_left c0'] at this
    have h1 := mul_pos (hs i) (hs j)
    have h2 : (s i : ℝ) * (s j : ℝ) = 1 ∨ (s i : ℝ) * (s j : ℝ) = -1 := by
      simp only [s]; split_ifs <;> norm_num
    have h3 := mul_ne_zero (b1 i) (b1 j)
    have e1 : ((s i : ℝ) * (B i).det) * ((s j : ℝ) * (B j).det) = ((s i : ℝ) * (s j : ℝ)) * ((B i).det * (B j).det) := by ring
    have e2 : ((s i : ℝ) * (B0 i).det) * ((s j : ℝ) * (B0 j).det) = ((s i : ℝ) * (s j : ℝ)) * ((B0 i).det * (B0 j).det) := by ring
    rw [e1]; rw [e2] at h1
    rcases h2 with h2 | h2
    · rw [h2, one_mul] at h1 ⊢; exact this.2 h1
    · rw [h2] at h1 ⊢
      have : ¬ 0 < (B i).det * (B j).det := fun q => by have := this.1 q; linarith
      have := lt_of_le_of_ne (not_lt.1 this) h3
      linarith
  -- one common factor for the facets
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ j, dm j = D → 0 < (s j : ℝ) * (ε * (B j).det) := by
    by_cases h : ∃ j, dm j = D
    · obtain ⟨j0, h0⟩ := h
      refine ⟨(s j0 : ℝ) * (B j0).det, mul_ne_zero (by exact_mod_cast hs0 j0) (b1 j0), fun j hj => ?_⟩
      have q : (s j : ℝ) * ((s j0 : ℝ) * (B j0).det * (B j).det) = ((s j0 : ℝ) * (B j0).det) * ((s j : ℝ) * (B j).det) := by ring
      rw [q]
      by_cases h : j0 = j
      · subst h; exact mul_self_pos.2 (mul_ne_zero (by exact_mod_cast hs0 j0) (b1 j0))
      · exact key j0 j h h0 hj
    · exact ⟨1, one_ne_zero, fun j hj => absurd ⟨j, hj⟩ h⟩
  -- the factors of the last columns
  let δ : J → ℝ := fun j => if dm j = D then 1 else (s j : ℝ) * (ε * (B j).det)
  have hδ : ∀ j, 0 < (s j : ℝ) * (ε * (B j).det * δ j) := fun j => by
    by_cases h : dm j = D
    · simp only [δ, h, ite_true, mul_one]; exact he j h
    · simp only [δ, h, ite_false]
      have : (s j : ℝ) * (ε * (B j).det) ≠ 0 := mul_ne_zero (by exact_mod_cast hs0 j) (mul_ne_zero e0 (b1 j))
      calc 0 < (s j * (ε * (B j).det)) * (s j * (ε * (B j).det)) := mul_self_pos.2 this
        _ = _ := by ring
  let d : Fin (D + 1) → ℝ := fun k => if k = 0 then ε else 1
  have d0 : ∀ k, d k ≠ 0 := fun k => by simp only [d]; split_ifs; exacts [e0, one_ne_zero]
  let f : J → Fin (D + 1) → ℝ := fun j n => if n = Fin.last D then δ j else 1
  have pd : ∏ k, d k = ε := by simp [d]
  have pf : ∀ j, ∏ k, f j k = δ j := fun j => by simp [f]
  have f1 : ∀ j n, f j (Fin.castLE (hd j) n) = 1 := fun j n => by
    by_cases h : Fin.castLE (hd j) n = Fin.last D
    · have h1 : (n : ℕ) = D := congrArg Fin.val h
      have h2 := n.2
      have h3 := hd j
      have : dm j = D := by omega
      simp only [f, h, ite_true, δ, this]
    · simp only [f, h, ite_false]
  refine ⟨fun k => (d k)⁻¹ • r k, fun j => Matrix.diagonal d * B j * Matrix.diagonal (f j), ?_, fun k => by rw [dotProduct_smul, r2, smul_zero], ⟨fun j => ?_, fun i j ij t t0 q => ?_⟩, fun j n => ?_⟩
  · exact (r1.units_smul fun k => Units.mk0 (d k)⁻¹ (inv_ne_zero (d0 k)))
  · rw [det_mul, det_mul, det_diagonal, det_diagonal, pd, pf]; exact hδ j
  · refine b2 i j ij t t0 (funext fun a => ?_)
    have h0 : (0 : Fin (D + 1)) ≠ Fin.last D := fun h => by have := congrArg Fin.val h; simp at this; omega
    have := congrFun q a
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, f, h0, ite_false, mul_one, Pi.smul_apply, smul_eq_mul] at this
    show B i a 0 = t * B j a 0
    refine mul_left_cancel₀ (d0 a) (this.trans ?_); ring
  · rw [b3]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = (Matrix.diagonal d * B j * Matrix.diagonal (f j)) k (Fin.castLE (hd j) n) • ((d k)⁻¹ • r k)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, f1, mul_one, smul_smul]
    congr 1; have := d0 k; field_simp
end

end PT4.Jp
