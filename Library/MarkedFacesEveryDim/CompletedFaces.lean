/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.CompletedMatrices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The definitions for marked faces of any dimensions, and the lemmas for the steps (2) to (5) of the proof below. The proof ends in `CompletedFrames.lean` (`new_bodies`).

(1) By `liftN` the homotopy H_j of the partial frames is the first part of a homotopy M_j of invertible matrices, constant at t = 0. The first columns do not change, so the list stays good. Let b_1 be the frames M_j(1) in the basis r.
(2) The first vector of b_1 is c_j - p, with l_j(c_j - p) = -l_j(p) < 0. Take multiples of it from the other vectors so that these are in l_j = 0: vectors a_(j,n), n = 1, .., D. The segment is a shear, so all its lists are good. The vectors of the partial frame are not changed.
(3) Put p_(j,n) = c_j + delta a_(j,n), n > a_j, with delta > 0 so small that l_i(p_(j,n)) > 0 for i /= j: delta = 1/(1 + sum q^2), q the numbers l_i(a_(j,n))/l_i(c_j). Then sigma(p) = 1, l_j(p) = 0. The new frame has the first vector c'_j - p' (new means) and the vectors a_(j,n), n <= a_j, and delta a_(j,n) + (c_j - v_0), n > a_j.
(4) The segment from the frame of (2) to that of (3): first vectors c^t_j - p^t with c^t_j = (1-t) c_j + t c'_j and p^t their mean. All c^t have sigma = 1, l_j(c^t_j) = 0, l_i(c^t_j) > 0. Such lists are good (`gf_ctr`): l_j is < 0 on the first vector and 0 on the others; and c_i - p = s (c_j - p) with s > 0 is not possible: l_j gives l_j(c_i) = (1-s) l_j(p), so s < 1, and l_i gives s l_i(c_j) = (s-1) l_i(p), so s > 1. The other vectors are ((1-t) + t delta) a_(j,n) + t (c_j - v_0) for n > a_j. c_j - v_0 is a combination of the a_(j,i), i <= a_j, because c_j is in the span of the vertices v_0, .., v_(a_j) of the flag and sigma = 1. So the change is triangular with positive diagonal and they stay independent.
(5) By `nat_of` and `nfr_iff` this is the condition of the theorem on marked facets (`TheoremA` of `Definitions.lean`).

Notes on the statements. The dimensions of the marked faces are the numbers dm j, and D + 1 is the dimension of the polytopes. The definitions `FacA`, `CrnX` and `PosMD` are those of the other files of this folder.

=== STATEMENTS
* `NMixD`: the condition for the lists g: there are forms and vertex flags such that the frames are joined to one constant list
* `NMixAD`: the same for one choice of the forms and all flags
* `CndD`: a regular family over a model with the same joint classes and this condition
* `TheoremB`: the theorem on marked faces of any dimensions, as a proposition
* `OnlyIfB`: its half "only if"
* `gf_ctr`: lists of this kind are good
* `fac_joinN`: a face list and the new vectors form a facet list
* `body_ind`: the vectors of a corner of the longer list are independent
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PT4.Mx

/-- the face list of the longer list -/
def Lx {V X : Type} (L : Set (Set V)) : Set (Set (V ⊕ X)) := {Z | Sum.inl ⁻¹' Z ∈ L}

end PT4.Mx

namespace PT4.Noc
open PT4.Ari PT4.Dm PT4.Dma.C1

/-- the names of the added vertices -/
abbrev Xt (D a : ℕ) : Type := {k : Fin (D + 1) // a < k.1}

/-- the longer corner -/
def cx {D a : ℕ} {V : Type} (u : Fin (a + 1) → V) (k : Fin (D + 1)) : V ⊕ Xt D a := if h : k.1 < a + 1 then .inl (u ⟨k.1, h⟩) else .inr ⟨k, by omega⟩

theorem univ_mem {D a : ℕ} {V : Type} {L : Set (Set V)} {g : V → EV (D + 2)} (K : FacA a L g) : Set.univ ∈ L := (K.ls _).1 ⟨0, fun _ _ => zero_dotProduct _, fun _ h => (h trivial).elim⟩

end PT4.Noc

namespace PT4.Dw
open Module Matrix PT4.Ari
open PT4.Dm PT4.Fp PT4.Jf unitInterval
open PT4.Jc (IsModel)
open PT4.Mx (CrnX)
open PT4.Dma.C1 (nr)
open PT4.Noc (FacA)
open PT4Fin (Eh hom)

variable {D : ℕ} {J : Type} {V : J → Type}

section
variable [Fintype J] [∀ j, Fintype (V j)]

/-- (N): there are forms and corners -/
def NMixD {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : S → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (l : J → S → EV (D + 2)) (v : ∀ j, Fin (dm j + 1) → V j), (∀ j i, (fun y => l j y i) ∈ F) ∧ (∀ y, PosMD (g y) fun j => l j y) ∧ (∀ j, CrnX (L j) (v j)) ∧ NAtD F G g l v

/-- (N) for one choice of forms and all corners -/
def NMixAD {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : S → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ l : J → S → EV (D + 2), (∀ j i, (fun y => l j y i) ∈ F) ∧ (∀ y, PosMD (g y) fun j => l j y) ∧ (∃ v : ∀ j, Fin (dm j + 1) → V j, ∀ j, CrnX (L j) (v j)) ∧
    ∀ v : ∀ j, Fin (dm j + 1) → V j, (∀ j, CrnX (L j) (v j)) → NAtD F G g l v

theorem NMixAD.one {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {L : ∀ j, Set (Set (V j))} {dm : J → ℕ} {g : S → ∀ j, V j → EV (D + 2)} (h : NMixAD F G L dm g) : NMixD F G L dm g := by
  obtain ⟨l, a, b, ⟨v, c⟩, d⟩ := h
  exact ⟨l, v, a, b, c, d v c⟩

/-- THE CONDITION OF THEOREM B: a regular family over a model of S with the same joint classes, lists of the dimensions dm j with the face lists L_j, and (N) -/
def CndD {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : Basic E H → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (g' : Basic E' H' → ∀ j, V j → EV (D + 2)), IsModel E H E' H' θ ∧ (∀ j v a, Reg E' H' fun y => g' y j v a) ∧
    (∀ y, SameJD (g' y) (g (θ y))) ∧ (∀ y j, FacA (dm j) (L j) (g' y j)) ∧ NMixD (CsF (Basic E' H')) (CsG (Basic E' H')) L dm g'
end

/-- **THEOREM B, dimension d = D + 1**: m >= 2 marked faces of any dimensions, any family g -/
def TheoremB (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (RealizedXD E H L dm g ↔ CndD E H L dm g)

/-- the half "only if" -/
def OnlyIfB (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  RealizedXD E H L dm g → CndD E H L dm g

end PT4.Dw

namespace PT4.Dw
open PT4.Ari PT4.Dm

theorem Jnd.good1 {S J : Type} {m : ℕ} {dm : J → ℕ} {G : Set (I × S → ℝ)} {sg : S → EV m} {a b : S → ∀ j, Fin (dm j + 1) → EV m} (h : Jnd G sg a b) (y : S) : Gf (sg y) (b y) := by
  obtain ⟨H, -, h2, -, h4⟩ := h; rw [← h4]; exact h2 (1, y)

end PT4.Dw

namespace PT4.Dx
open PT4.Dm PT4.Dma.C1 PT4.Dw
open PT4.Noc (FacA)
open PT4.Mx (CrnX)
open PT4.Jc (FunCls CD CDT cdt_cls)
open PT4.Jf (cd_cls)
open PT4.Jl (CV cls_dot cls_sub cls_one cls_zero mem_congr)
open PT4.Jk (KCls bc)

/-! ## Linear algebra -/

/-- a triangular change -/
theorem triN {N m : ℕ} {a a' : Fin N → EV m} (h : LinearIndependent ℝ a) (w : ∀ n, ∃ c : ℝ, c ≠ 0 ∧ ∃ u ∈ Submodule.span ℝ (a '' {i | i < n}), a' n = c • a n + u) : LinearIndependent ℝ a' := by
  rw [linearIndependent_iff_card_le_finrank_span, ← finrank_span_eq_card h]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    obtain ⟨c, c0, u, hu, q⟩ := w n
    have hu' : u ∈ Submodule.span ℝ (Set.range a') := by
      refine Submodule.span_le.2 ?_ hu
      rintro _ ⟨i, hi, rfl⟩; exact ih i hi
    have : a n = c⁻¹ • (a' n - u) := by rw [q, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨n, rfl⟩) hu')

/-- multiples of the first vector -/
theorem li_shear {N m : ℕ} {u : EV m} {w : Fin N → EV m} (h : LinearIndependent ℝ (Fin.cons u w : Fin (N + 1) → EV m)) (c : Fin N → ℝ) : LinearIndependent ℝ (Fin.cons u fun n => w n + c n • u : Fin (N + 1) → EV m) := by
  refine triN h fun n => ⟨1, one_ne_zero, ?_⟩
  refine Fin.cases ⟨0, Submodule.zero_mem _, by simp⟩ (fun n => ⟨c n • u, Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Fin.succ_pos n, rfl⟩), ?_⟩) n
  simp only [Fin.cons_succ, one_smul]

/-- a vector off a hyperplane and independent vectors in it -/
theorem li_off {N m : ℕ} {l u : EV m} {w : Fin N → EV m} (h : LinearIndependent ℝ w) (hu : l ⬝ᵥ u ≠ 0) (hw : ∀ n, l ⬝ᵥ w n = 0) : LinearIndependent ℝ (Fin.cons u w : Fin (N + 1) → EV m) := by
  refine linearIndependent_finCons.2 ⟨h, fun q => hu ?_⟩
  have : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (vd l) := by rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact hw n
  exact this q

/-- points on sigma = 1 with independent differences -/
theorem li_pts {N m : ℕ} {ς : EV m} {A : Fin (N + 1) → EV m} (s : ∀ n, ς ⬝ᵥ A n = 1) (h : LinearIndependent ℝ fun n : Fin N => A n.succ - A 0) : LinearIndependent ℝ A := by
  have h1 := li_off (l := ς) (u := A 0) h (by rw [s]; exact one_ne_zero) fun n => by rw [dotProduct_sub, s, s, sub_self]
  have h2 := li_shear h1 fun _ => 1
  convert h2 using 1
  funext n; refine Fin.cases rfl (fun n => ?_) n
  simp only [Fin.cons_succ, one_smul, sub_add_cancel]

theorem li_scal {N m : ℕ} {A : Fin N → EV m} {k : Fin N → ℝ} (k0 : ∀ n, k n ≠ 0) (h : LinearIndependent ℝ fun n => k n • A n) : LinearIndependent ℝ A := by
  refine triN h fun n => ⟨(k n)⁻¹, inv_ne_zero (k0 n), 0, Submodule.zero_mem _, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ (k0 n), one_smul, add_zero]

/-- a point of the span with sigma = 1, minus the first point -/
theorem pt_in {N m : ℕ} {ς C : EV m} {A : Fin (N + 1) → EV m} (s : ∀ n, ς ⬝ᵥ A n = 1) (h : C ∈ Submodule.span ℝ (Set.range A)) (sC : ς ⬝ᵥ C = 1) : C - A 0 ∈ Submodule.span ℝ (Set.range fun n : Fin N => A n.succ - A 0) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  rw [dotProduct_sum] at sC
  simp only [dotProduct_smul, s, smul_eq_mul, mul_one] at sC
  have : ∑ i, c i • A i - A 0 = ∑ n : Fin N, c n.succ • (A n.succ - A 0) := by
    have e : A 0 = (∑ i, c i) • A 0 := by rw [sC, one_smul]
    conv_lhs => rhs; rw [e]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, sub_self, zero_add]
    simp only [smul_sub]
  rw [this]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-! ## Good lists -/
section good
variable {D : ℕ} {J : Type} [Fintype J]

/-- the mean -/
noncomputable def mnC (C : J → EV (D + 2)) : EV (D + 2) := (Fintype.card J : ℝ)⁻¹ • ∑ j, C j

/-- centres of the lists -/
structure Ctr (ς : EV (D + 2)) (l C : J → EV (D + 2)) : Prop where
  s : ∀ j, ς ⬝ᵥ C j = 1
  z : ∀ j, l j ⬝ᵥ C j = 0
  p : ∀ i j, i ≠ j → 0 < l i ⬝ᵥ C j

theorem mnC_dot (n : EV (D + 2)) (C : J → EV (D + 2)) : n ⬝ᵥ mnC C = (Fintype.card J : ℝ)⁻¹ * ∑ j, n ⬝ᵥ C j := by
  unfold mnC; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]

variable {ς : EV (D + 2)} {l C C' : J → EV (D + 2)}

theorem Ctr.mp (H : Ctr ς l C) (J2 : 2 ≤ Fintype.card J) (j : J) : 0 < l j ⬝ᵥ mnC C := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  rw [mnC_dot]
  refine mul_pos (inv_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card J))) (Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, H.p j i hi.symm⟩)
  by_cases h : j = k
  · subst h; exact (H.z j).ge
  · exact (H.p j k h).le
theorem Ctr.ms (H : Ctr ς l C) (J2 : 2 ≤ Fintype.card J) : ς ⬝ᵥ mnC C = 1 := by
  rw [mnC_dot, Finset.sum_congr rfl fun j _ => H.s j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by exact_mod_cast (by omega : Fintype.card J ≠ 0))]

theorem Ctr.cvx (H : Ctr ς l C) (H' : Ctr ς l C') {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Ctr ς l fun j => (1 - t) • C j + t • C' j := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j ij => ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, H.s, H'.s, smul_eq_mul, smul_eq_mul]; ring
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, H.z, H'.z, smul_zero, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have a := H.p i j ij; have b := H'.p i j ij
    rcases t0.eq_or_lt with e | e
    · rw [← e]; simpa using a
    · have := mul_nonneg (by linarith : 0 ≤ 1 - t) a.le; have := mul_pos e b; linarith

/-- **LISTS WITH CENTRES ARE GOOD** -/
theorem gf_ctr (H : Ctr ς l C) (J2 : 2 ≤ Fintype.card J) {a : J → Fin D → EV (D + 2)} (al : ∀ j n, l j ⬝ᵥ a j n = 0) (as : ∀ j n, ς ⬝ᵥ a j n = 0) (li : ∀ j, LinearIndependent ℝ (a j)) :
    Gf (dm := fun _ : J => D) ς fun j => Fin.cons (C j - mnC C) (a j) := by
  refine ⟨fun j n => ?_, fun j => ?_, fun i j ij t t0 q => ?_⟩
  · refine Fin.cases ?_ (fun n => ?_) n
    · show ς ⬝ᵥ (C j - mnC C) = 0; rw [dotProduct_sub, H.s, H.ms J2, sub_self]
    · exact as j n
  · refine li_off (l := l j) (li j) ?_ (al j)
    rw [dotProduct_sub, H.z, zero_sub]; exact (neg_neg_of_pos (H.mp J2 j)).ne
  · have q : C i - mnC C = t • (C j - mnC C) := q
    have a1 := congrArg (l i ⬝ᵥ ·) q
    have a2 := congrArg (l j ⬝ᵥ ·) q
    simp only [dotProduct_sub, dotProduct_smul, H.z, smul_eq_mul, zero_sub] at a1 a2
    have p1 := H.p i j ij; have p2 := H.p j i ij.symm; have m1 := H.mp J2 i; have m2 := H.mp J2 j
    rcases le_total 1 t with h | h
    · nlinarith
    · nlinarith [mul_pos t0 p1]
end good

/-! ## The bodies -/


section fc
variable {D : ℕ} {V : Type} [Fintype V] {d : ℕ} {L : Set (Set V)} {g : V → EV (D + 2)}

theorem wxn_l {v : Fin (d + 1) → V} {n : Fin (D + 1)} (h : n.1 < d + 1) : PT4.Noc.cx v n = .inl (v ⟨n.1, h⟩) := dite_eq_left h
theorem wxn_r (v : Fin (d + 1) → V) (n : PT4.Noc.Xt D d) : PT4.Noc.cx v n.1 = .inr n := dite_eq_right (by have := n.2; omega)

theorem crnx_wxn {v : Fin (d + 1) → V} (hu : Set.univ ∈ L) (C : CrnX L v) : CrnX (PT4.Mx.Lx (X := PT4.Noc.Xt D d) L) (PT4.Noc.cx v) := by
  obtain ⟨φ, c1, c2, c3⟩ := C
  refine ⟨fun n => if h : n.1 < d + 1 then Sum.inl '' φ ⟨n.1, h⟩ else {u | ∀ k : PT4.Noc.Xt D d, u = .inr k → k.1 < n}, fun n => ?_, fun n => ?_, fun i k ik => ?_⟩
  · show Sum.inl ⁻¹' (dite _ _ _) ∈ L
    split_ifs with h
    · rw [Set.preimage_image_eq _ Sum.inl_injective]; exact c1 _
    · convert hu using 1; ext u; simp
  · beta_reduce
    by_cases h : n.1 < d + 1
    · rw [wxn_l h, dite_eq_left h]; rintro ⟨u, hu, e⟩; exact c2 _ (Sum.inl_injective e ▸ hu)
    · rw [dite_eq_right h, wxn_r v ⟨n, by omega⟩]; intro q; exact lt_irrefl _ (q _ rfl)
  · have ik' : i.1 < k.1 := ik
    by_cases h : k.1 < d + 1
    · have h' : i.1 < d + 1 := lt_trans ik' h
      obtain ⟨a, b⟩ := c3 ⟨i.1, h'⟩ ⟨k.1, h⟩ ik
      simp only [dite_eq_left h, dite_eq_left h', wxn_l h']
      exact ⟨Set.image_mono a, ⟨_, b, rfl⟩⟩
    · simp only [dite_eq_right h]
      constructor
      · split_ifs with h'
        · rintro _ ⟨u, -, rfl⟩ t e; cases e
        · exact fun u hu t e => (hu t e).trans ik
      · by_cases h' : i.1 < d + 1
        · rw [wxn_l h']; intro t e; cases e
        · rw [wxn_r v ⟨i, by omega⟩]; intro t e; rw [← Sum.inr_injective e]; exact ik

/-- the vectors at a corner are independent -/
theorem crn_liA (K : FacA d L g) {v : Fin (d + 1) → V} (C : CrnX L v) : LinearIndependent ℝ fun i => g (v i) := by
  obtain ⟨φ, c1, c2, c3⟩ := C
  choose n n0 n1 using fun i => (K.ls (φ i)).2 (c1 i)
  exact tri_li _ n Fin.val Fin.val_injective (fun i k h => n0 k _ (c3 i k h).2) fun k => (n1 k _ (c2 k)).ne'

/-- a corner spans the list -/
theorem crn_spA (K : FacA d L g) {v : Fin (d + 1) → V} (C : CrnX L v) : Submodule.span ℝ (Set.range fun i => g (v i)) = Submodule.span ℝ (Set.range g) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, rfl⟩)) ?_
  rw [finrank_span_eq_card (crn_liA K C), K.rk, Fintype.card_fin]

/-- values on independent vectors -/
theorem form_liN {N m : ℕ} {b : Fin N → EV m} (li : LinearIndependent ℝ b) (t : Fin N → ℝ) : ∃ q : EV m, ∀ n, q ⬝ᵥ b n = t n := by
  let B := Basis.span li
  obtain ⟨χ, hχ⟩ := LinearMap.exists_extend (B.constr ℝ t)
  refine ⟨dv χ, fun i => ?_⟩
  have h1 : ((B i : Submodule.span ℝ (Set.range b)) : EV m) = b i := congrArg Subtype.val (Basis.span_apply li i)
  have := LinearMap.congr_fun hχ (B i)
  rw [Basis.constr_basis] at this
  rw [dv_dot, ← h1]; exact this

/-- **THE BODY IS A FACET LIST** -/
theorem fac_joinN (K : FacA d L g) (hd : d ≤ D) {x : PT4.Noc.Xt D d → EV (D + 2)} {v : Fin (d + 1) → V} (C : CrnX L v) (li : LinearIndependent ℝ fun n => Sum.elim g x (PT4.Noc.cx v n)) : FacA D (PT4.Mx.Lx L) (Sum.elim g x) := by
  classical
  have sp := crn_spA K C
  have w' : ∀ i : Fin (d + 1), PT4.Noc.cx (D := D) v ⟨i.1, by omega⟩ = .inl (v i) := fun i => dite_eq_left i.2
  have key : ∀ Z : Set (V ⊕ PT4.Noc.Xt D d), PT4.Dma.C1.Fc (Sum.elim g x) Z ↔ Z ∈ PT4.Mx.Lx L := fun Z => by
    show _ ↔ Sum.inl ⁻¹' Z ∈ L
    rw [← K.ls]
    constructor
    · rintro ⟨q, q1, q2⟩; exact ⟨q, fun v hv => q1 _ hv, fun v hv => q2 (.inl v) hv⟩
    · rintro ⟨q0, q1, q2⟩
      obtain ⟨q, hq⟩ := form_liN li fun n => if h : n.1 < d + 1 then q0 ⬝ᵥ g (v ⟨n.1, h⟩) else if (PT4.Noc.cx v n) ∈ Z then 0 else 1
      have e1 : ∀ u, q ⬝ᵥ g u = q0 ⬝ᵥ g u := fun u => by
        have hu : g u ∈ Submodule.span ℝ (Set.range fun i => g (v i)) := by rw [sp]; exact Submodule.subset_span ⟨u, rfl⟩
        have : Submodule.span ℝ (Set.range fun i => g (v i)) ≤ LinearMap.ker (vd (q - q0)) := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          have h := hq ⟨i.1, by omega⟩
          rw [dite_eq_left (show i.1 < d + 1 from i.2), w' i] at h
          show (q - q0) ⬝ᵥ g (v i) = 0
          rw [sub_dotProduct, sub_eq_zero]; exact h
        have h := this hu
        rw [LinearMap.mem_ker, vd_apply, sub_dotProduct, sub_eq_zero] at h; exact h
      have e2 : ∀ n : PT4.Noc.Xt D d, q ⬝ᵥ x n = if (Sum.inr n : V ⊕ PT4.Noc.Xt D d) ∈ Z then 0 else 1 := fun n => by
        have h := hq n.1
        rw [dite_eq_right (by have := n.2; omega), wxn_r] at h; exact h
      refine ⟨q, ?_, ?_⟩
      · rintro (u | n) h
        · show q ⬝ᵥ g u = 0; rw [e1]; exact q1 u h
        · show q ⬝ᵥ x n = 0; rw [e2, ite_eq_left h]
      · rintro (u | n) h
        · show 0 < q ⬝ᵥ g u; rw [e1]; exact q2 u h
        · show 0 < q ⬝ᵥ x n; rw [e2, ite_eq_right h]; exact one_pos
  refine ⟨?_, (key _).2 ?_, fun u => (key _).2 ?_, key⟩
  · have : Submodule.span ℝ (Set.range (Sum.elim g x)) = Submodule.span ℝ (Set.range fun n => Sum.elim g x (PT4.Noc.cx v n)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩))
      rintro _ ⟨u | n, rfl⟩
      · have hu : g u ∈ Submodule.span ℝ (Set.range fun i => g (v i)) := by rw [sp]; exact Submodule.subset_span ⟨u, rfl⟩
        refine Submodule.span_mono ?_ hu
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i.1, by omega⟩, by beta_reduce; rw [w' i]; rfl⟩
      · exact Submodule.subset_span ⟨n.1, by beta_reduce; rw [wxn_r]⟩
    rw [this, finrank_span_eq_card li, Fintype.card_fin]
  · show Sum.inl ⁻¹' ∅ ∈ L; rw [Set.preimage_empty]; exact (K.ls _).1 K.pt
  · show Sum.inl ⁻¹' {u} ∈ L
    rcases u with u | n
    · have : (Sum.inl ⁻¹' {(Sum.inl u : V ⊕ PT4.Noc.Xt D d)} : Set V) = {u} := by ext w; simp
      rw [this]; exact (K.ls _).1 (K.vt u)
    · have : (Sum.inl ⁻¹' {(Sum.inr n : V ⊕ PT4.Noc.Xt D d)} : Set V) = ∅ := by ext w; simp
      rw [this]; exact (K.ls _).1 K.pt

/-- the new vertices are independent modulo the old list -/
theorem body_ind (hu : Set.univ ∈ L) {x : PT4.Noc.Xt D d → EV (D + 2)} (K : FacA D (PT4.Mx.Lx L) (Sum.elim g x)) {b : V ⊕ PT4.Noc.Xt D d → ℝ} (h : ∑ u, b u • Sum.elim g x u = 0) (n : PT4.Noc.Xt D d) : b (.inr n) = 0 := by
  classical
  obtain ⟨q, q1, q2⟩ := (K.ls {.inr n}ᶜ).2 (by show Sum.inl ⁻¹' _ ∈ L; convert hu using 1; ext u; simp)
  have := congrArg (q ⬝ᵥ ·) h
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single (.inr n) (fun u _ hu => by rw [q1 u hu, mul_zero]) fun h => (h (Finset.mem_univ _)).elim] at this
  exact (mul_eq_zero.1 this).resolve_right (q2 _ fun h => h rfl).ne'
end fc

end PT4.Dx
