/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.CompletedFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Faces are completed to facet lists, and the joint frames of the longer lists are joined to one constant list.

(1) By `liftN` the homotopy H_j of the partial frames is the first part of a homotopy M_j of invertible matrices, constant at t = 0. The first columns do not change, so the list stays good. Let b_1 be the frames M_j(1) in the basis r.
(2) The first vector of b_1 is c_j - p, with l_j(c_j - p) = -l_j(p) < 0. Take multiples of it from the other vectors so that these are in l_j = 0: vectors a_(j,n), n = 1, .., D. The segment is a shear, so all its lists are good. The vectors of the partial frame are not changed.
(3) Put p_(j,n) = c_j + delta a_(j,n), n > a_j, with delta > 0 so small that l_i(p_(j,n)) > 0 for i /= j: delta = 1/(1 + sum q^2), q the numbers l_i(a_(j,n))/l_i(c_j). Then sigma(p) = 1, l_j(p) = 0. The new frame has the first vector c'_j - p' (new means) and the vectors a_(j,n), n <= a_j, and delta a_(j,n) + (c_j - v_0), n > a_j.
(4) The segment from the frame of (2) to that of (3): first vectors c^t_j - p^t with c^t_j = (1-t) c_j + t c'_j and p^t their mean. All c^t have sigma = 1, l_j(c^t_j) = 0, l_i(c^t_j) > 0. Such lists are good (`gf_ctr`): l_j is < 0 on the first vector and 0 on the others; and c_i - p = s (c_j - p) with s > 0 is not possible: l_j gives l_j(c_i) = (1-s) l_j(p), so s < 1, and l_i gives s l_i(c_j) = (s-1) l_i(p), so s > 1. The other vectors are ((1-t) + t delta) a_(j,n) + t (c_j - v_0) for n > a_j. c_j - v_0 is a combination of the a_(j,i), i <= a_j, because c_j is in the span of the vertices v_0, .., v_(a_j) of the flag and sigma = 1. So the change is triangular with positive diagonal and they stay independent.
(5) By `nat_of` and `nfr_iff` this is the condition of the theorem on marked facets (`TheoremA` of `Definitions.lean`).

Notes on the statements. The new vectors are continuous semialgebraic functions, not regular ones. This is enough for the construction of the cones in `Main.lean`.

=== STATEMENTS
* `gf_co`: good lists in a basis of the kernel
* `seg_ctr`: the segment of step (4)
* `ctr_ct`, `ctD_cls`: the means of the faces
* `new_bodies`: the new vectors
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PT4.Dx
open PT4.Dm PT4.Dma.C1 PT4.Dw
open PT4.Noc (FacA)
open PT4.Mx (CrnX)
open PT4.Jc (FunCls CD CDT cdt_cls Dn)
open PT4.Jf (cd_cls)
open PT4.Jl (CV cls_dot cls_sub cls_one cls_zero mem_congr)
open PT4.Jk (KCls bc)

section
variable {S : Type} {G : Set (I × S → ℝ)} {D : ℕ} {J : Type} [Fintype J]

/-- frames with coordinates in a basis of sigma = 0 -/
theorem gf_co {dm : J → ℕ} {ς : EV (D + 2)} {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) (r0 : ∀ k, ς ⬝ᵥ r k = 0) {B : ∀ j, Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ} (h : InXD B) : Gf ς fun j n => ∑ k, B j k n • r k := by
  let T := Fintype.linearCombination ℝ r
  have kT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 hr c (by rwa [Fintype.linearCombination_apply] at hc))
  have e : ∀ j n, ∑ k, B j k n • r k = T fun k => B j k n := fun j n => by simp [T, Fintype.linearCombination_apply]
  refine ⟨fun j n => ?_, fun j => ?_, fun i j ij t t0 q => ?_⟩
  · rw [dotProduct_sum]; exact Finset.sum_eq_zero fun k _ => by rw [dotProduct_smul, r0, smul_zero]
  · simp only [e]; exact (h.1 j).map' T kT
  · beta_reduce at q; rw [e, e, ← map_smul] at q
    exact h.2 i j ij t t0 (LinearMap.ker_eq_bot.1 kT q)

/-- **THE SEGMENT OF TWO LISTS WITH CENTRES** -/
theorem seg_ctr (hG : KCls G) (J2 : 2 ≤ Fintype.card J) {ς : S → EV (D + 2)} {l C C' : S → J → EV (D + 2)} {a a' : S → J → Fin D → EV (D + 2)} (Cc : ∀ j, CV (bc G) fun y => C y j) (Cc' : ∀ j, CV (bc G) fun y => C' y j)
    (ac : ∀ j n, CV (bc G) fun y => a y j n) (ac' : ∀ j n, CV (bc G) fun y => a' y j n) (H : ∀ y, Ctr (ς y) (l y) (C y)) (H' : ∀ y, Ctr (ς y) (l y) (C' y))
    (al : ∀ y j n, l y j ⬝ᵥ a y j n = 0) (al' : ∀ y j n, l y j ⬝ᵥ a' y j n = 0) (as : ∀ y j n, ς y ⬝ᵥ a y j n = 0) (as' : ∀ y j n, ς y ⬝ᵥ a' y j n = 0)
    (li : ∀ y j (t : ℝ), 0 ≤ t → t ≤ 1 → LinearIndependent ℝ fun n => (1 - t) • a y j n + t • a' y j n) :
    Jnd (dm := fun _ : J => D) G ς (fun y j => Fin.cons (C y j - mnC (C y)) (a y j)) fun y j => Fin.cons (C' y j - mnC (C' y)) (a' y j) := by
  have hF := hG.toHCls.bc
  have mc : ∀ {C : S → J → EV (D + 2)}, (∀ j, CV (bc G) fun y => C y j) → CV (bc G) fun y => mnC (C y) := fun h =>
    CV.smul hF (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (((Fintype.card J : ℕ) : ℚ)⁻¹)))) (CV.sum hF h)
  have cc : ∀ {C : S → J → EV (D + 2)} {a : S → J → Fin D → EV (D + 2)}, (∀ j, CV (bc G) fun y => C y j) → (∀ j n, CV (bc G) fun y => a y j n) → ∀ j (n : Fin (D + 1)), CV (bc G) fun y => (Fin.cons (C y j - mnC (C y)) (a y j) : Fin (D + 1) → EV (D + 2)) n := fun h h' j n => by
    refine Fin.cases ?_ (fun n => ?_) n
    · exact (h j).sub hF (mc h)
    · exact h' j n
  refine Jnd.seg hG (cc Cc ac) (cc Cc' ac') fun y t t0 t1 => ?_
  have := gf_ctr ((H y).cvx (H' y) t0 t1) J2 (a := fun j n => (1 - t) • a y j n + t • a' y j n) (fun j n => by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, al, al', smul_zero, smul_zero, add_zero])
    (fun j n => by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, as, as', smul_zero, smul_zero, add_zero]) fun j => li y j t t0 t1
  convert this using 1
  funext j n
  refine Fin.cases ?_ (fun n => rfl) n
  show (1 - t) • (C y j - mnC (C y)) + t • (C' y j - mnC (C' y)) = ((1 - t) • C y j + t • C' y j) - mnC fun j => (1 - t) • C y j + t • C' y j
  have : mnC (fun j => (1 - t) • C y j + t • C' y j) = (1 - t) • mnC (C y) + t • mnC (C' y) := by
    unfold mnC; rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]; module
  rw [this]; module
end

section
variable {k : Type} [Finite k] {S : Set (k → ℝ)} {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ}

theorem ctr_ct {g : ∀ j, V j → EV (D + 2)} {l : J → EV (D + 2)} (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) (ne : ∀ j, Nonempty (V j)) : Ctr (sgD l) l (ctD l g) :=
  ⟨ct_sg J2 P ne, ct_l0 P, fun _ _ ij => ct_lp J2 P ne ij⟩

theorem ctD_cls {S J : Type} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {F : Set (S → ℝ)} (hF : FunCls F) {g : S → ∀ j, V j → EV (D + 2)} {l : J → S → EV (D + 2)} (J2 : 2 ≤ Fintype.card J) (cg : ∀ j v, CV F fun y => g y j v) (cl : ∀ j, CV F (l j)) (P : ∀ y, PosMD (g y) fun j => l j y) (j : J) :
    CV F fun y => ctD (fun j => l j y) (g y) j :=
  cv_smul hF (mem_congr (PT4.Ch.cq hF ((Fintype.card (V j) : ℚ)⁻¹)) fun _ => by push_cast; rfl) (CV.sum hF fun v => cv_smul hF (hF.inv _ (CV.dot hF (CV.sum hF cl : CV F fun y => sgD fun j => l j y) (cg j v)) fun y => (sg_pos J2 (P y) j v).ne') (cg j v))

set_option maxHeartbeats 4000000 in
/-- **THE BODIES** -/
theorem new_bodies [Nonempty S] (hS : Dn fun y => y ∈ S) (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV (D + 2)} (gc : ∀ j v, CV (CD S) fun y => g y j v) (K : ∀ y j, FacA (dm j) (L j) (g y j)) (N : NMixD (CD S) (CDT S) L dm g) :
    ∃ p : S → ∀ j, PT4.Noc.Xt D (dm j) → EV (D + 2), (∀ j n, CV (CD S) fun y => p y j n) ∧ (∀ y j, FacA D (PT4.Mx.Lx (L j)) (Sum.elim (g y j) (p y j))) ∧
      NFrMD j0 (CD S) (CDT S) (fun j => PT4.Mx.Lx (X := PT4.Noc.Xt D (dm j)) (L j)) fun y j => Sum.elim (g y j) (p y j) := by
  classical
  have hF := cd_cls S
  have hG := cdt_cls S
  have hK := PT4.Jk.cdt_kcls S
  have bcG : bc (CDT S) = CD S := PT4.Jk.bc_cdt
  obtain ⟨y1⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨y1⟩
  obtain ⟨l, v, lc, P, Cr, r, A, rc, ri, rs, hA, K0, H, n1, n2, n3, n4⟩ := N
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have hd : ∀ j, dm j + 1 ≤ D + 1 := fun j => by
    have := (n2 (0, y1)).1 j |>.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_fin_fun] at this
  let ς : S → EV (D + 2) := fun y => sgD fun j => l j y
  have sc : CV (CD S) ς := CV.sum hF lc
  -- (1) the completed frames
  choose M M0 Mc Md Me M1 using fun j => liftN hS (hd j) (n1 j) (fun z => (n2 z).1 j) (n3 j) y1
  let b0 : S → ∀ _ : J, Fin (D + 1) → EV (D + 2) := fun y j n => ∑ k, M0 j k n • r y k
  let b1 : S → ∀ _ : J, Fin (D + 1) → EV (D + 2) := fun y j n => ∑ k, M j (1, y) k n • r y k
  have MX : ∀ z, InXD (dm := fun _ : J => D) fun j => M j z := fun z => ⟨fun j => Matrix.linearIndependent_cols_of_det_ne_zero (Md j z), fun i j ij t t0 q => (n2 z).2 i j ij t t0 (by
    have e : ∀ j, (fun a => M j z a 0) = fun a => H j z a 0 := fun j => funext fun a => Me j z a 0
    rw [← e, ← e]; exact q)⟩
  have h01 : Jnd (dm := fun _ : J => D) (CDT S) ς b0 b1 := by
    refine ⟨fun z j n => ∑ k, M j z k n • r z.2 k, fun j n => ?_, fun z => gf_co (dm := fun _ : J => D) (ri z.2) (rs z.2) (MX z), fun y => ?_, fun y => rfl⟩
    · exact CV.sum hG fun k => CV.smul hG (Mc j k n) fun i => PT4.Jc.cdt_snd (rc k i)
    · funext j n; simp only [M1]; rfl
  have b1o : ∀ y j (i : Fin (dm j + 1)), b1 y j (Fin.castLE (hd j) i) = mXD (fun j => l j y) (g y) v j i := fun y j i => by
    rw [hA]; exact Finset.sum_congr rfl fun k _ => by rw [Me, n4]
  have b1c : ∀ j n, CV (CD S) fun y => b1 y j n := fun j n i => by
    obtain ⟨Q, q1, -, -, q4⟩ := h01
    rw [← bcG]
    show (fun z : I × S => b1 z.2 j n i) ∈ CDT S
    refine mem_congr (hK.toHCls.a1 (q1 j n i)) fun z => ?_
    show Q (1, z.2) j n i = b1 z.2 j n i; rw [q4]
  have G1 : ∀ y, Gf (dm := fun _ : J => D) (ς y) (b1 y) := h01.good1
  -- (2) the vectors in l_j = 0
  let C : S → J → EV (D + 2) := fun y => ctD (fun j => l j y) (g y)
  have HC : ∀ y, Ctr (ς y) (fun j => l j y) (C y) := fun y => ctr_ct J2 (P y) ne
  have Cc : ∀ j, CV (CD S) fun y => C y j := ctD_cls hF J2 gc lc P
  have b10 : ∀ y j, b1 y j 0 = C y j - mnC (C y) := fun y j => b1o y j 0
  have ln : ∀ y j, l j y ⬝ᵥ b1 y j 0 ≠ 0 := fun y j => by
    rw [b10, dotProduct_sub, (HC y).z, zero_sub]; exact (neg_neg_of_pos ((HC y).mp J2 j)).ne
  let c : S → J → Fin D → ℝ := fun y j n => l j y ⬝ᵥ b1 y j n.succ * (l j y ⬝ᵥ b1 y j 0)⁻¹
  have cc : ∀ j n, (fun y => c y j n) ∈ CD S := fun j n => hF.mul _ ((show CV (CD S) (l j) from lc j).dot hF (b1c j _)) _ (hF.inv _ ((show CV (CD S) (l j) from lc j).dot hF (b1c j _)) fun y => ln y j)
  let a : S → J → Fin D → EV (D + 2) := fun y j n => b1 y j n.succ + (-c y j n) • b1 y j 0
  have ac : ∀ j n, CV (CD S) fun y => a y j n := fun j n => (b1c j _).add hF (CV.smul hF (PT4.Jl.cls_neg hF (cc j n)) (b1c j 0))
  have al : ∀ y j n, l j y ⬝ᵥ a y j n = 0 := fun y j n => by
    show l j y ⬝ᵥ (_ + _ • _) = 0
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; simp only [c]
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ (ln y j), mul_one, add_neg_cancel]
  have as : ∀ y j n, ς y ⬝ᵥ a y j n = 0 := fun y j n => by
    show ς y ⬝ᵥ (_ + _ • _) = 0
    rw [dotProduct_add, dotProduct_smul, (G1 y).1 j n.succ, (G1 y).1 j 0, smul_zero, add_zero]
  have sh : ∀ y j (x : Fin D → ℝ), LinearIndependent ℝ (Fin.cons (b1 y j 0) fun n => b1 y j n.succ + x n • b1 y j 0 : Fin (D + 1) → EV (D + 2)) := fun y j x => li_shear (by
    have := (G1 y).2.1 j
    rwa [← Fin.cons_self_tail (b1 y j)] at this) x
  have ai : ∀ y j, LinearIndependent ℝ (a y j) := fun y j => (sh y j fun n => -c y j n).comp Fin.succ (Fin.succ_injective _)
  have aK : ∀ y j (n : Fin D) (hn : n.1 < dm j), a y j n = nr (ς y) (g y j) (v j (Fin.succ ⟨n.1, hn⟩)) - nr (ς y) (g y j) (v j 0) := fun y j n hn => by
    have e : b1 y j n.succ = nr (ς y) (g y j) (v j (Fin.succ ⟨n.1, hn⟩)) - nr (ς y) (g y j) (v j 0) := b1o y j (Fin.succ ⟨n.1, hn⟩)
    have e0 : c y j n = 0 := by
      simp only [c]; rw [e, dotProduct_sub, nr_l0 (P y), nr_l0 (P y), sub_zero, zero_mul]
    show _ + _ • _ = _; rw [e0, neg_zero, zero_smul, add_zero, e]
  have h12 : Jnd (dm := fun _ : J => D) (CDT S) ς b1 fun y j => Fin.cons (C y j - mnC (C y)) (a y j) := by
    refine Jnd.seg hK (fun j n => by rw [bcG]; exact b1c j n) (fun j n => ?_) fun y t t0 t1 => ?_
    · rw [bcG]
      refine Fin.cases ?_ (fun n => ?_) n
      · exact fun i => mem_congr (b1c j 0 i) fun y => congrFun (b10 y j) i
      · exact ac j n
    · have e : (fun j n => (1 - t) • b1 y j n + t • (Fin.cons (C y j - mnC (C y)) (a y j) : Fin (D + 1) → EV (D + 2)) n) = fun j => (Fin.cons (b1 y j 0) fun n => b1 y j n.succ + (-(t * c y j n)) • b1 y j 0 : Fin (D + 1) → EV (D + 2)) := by
        funext j n
        refine Fin.cases ?_ (fun n => ?_) n
        · show (1 - t) • b1 y j 0 + t • (C y j - mnC (C y)) = b1 y j 0; rw [← b10]; module
        · show (1 - t) • b1 y j n.succ + t • (b1 y j n.succ + (-c y j n) • b1 y j 0) = b1 y j n.succ + _ • b1 y j 0; module
      rw [e]
      refine ⟨fun j n => ?_, fun j => sh y j _, (G1 y).2.2⟩
      refine Fin.cases ((G1 y).1 j 0) (fun n => ?_) n
      show ς y ⬝ᵥ (_ + _ • _) = 0
      rw [dotProduct_add, dotProduct_smul, (G1 y).1 j n.succ, (G1 y).1 j 0, smul_zero, add_zero]
  -- (3) the new vertices
  let q : S → J × J × Fin D → ℝ := fun y i => if i.1 = i.2.1 then 0 else l i.1 y ⬝ᵥ a y i.2.1 i.2.2 * (l i.1 y ⬝ᵥ C y i.2.1)⁻¹
  have qc : ∀ i, (fun y => q y i) ∈ CD S := fun i => by
    by_cases h : i.1 = i.2.1
    · simp only [q, ite_eq_left h]; exact cls_zero hF
    · simp only [q, ite_eq_right h]
      exact hF.mul _ ((show CV (CD S) (l i.1) from lc i.1).dot hF (ac _ _)) _ (hF.inv _ ((show CV (CD S) (l i.1) from lc i.1).dot hF (Cc _)) fun y => ((HC y).p _ _ h).ne')
  let T : S → ℝ := fun y => ∑ i, q y i * q y i
  have T0 : ∀ y, 0 ≤ T y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let δ : S → ℝ := fun y => (1 + T y)⁻¹
  have δ0 : ∀ y, 0 < δ y := fun y => inv_pos.2 (by have := T0 y; linarith)
  have δc : δ ∈ CD S := hF.inv _ (hF.add _ (cls_one hF) _ (PT4.Mf.cls_sum hF Finset.univ (fun i y => q y i * q y i) fun i => hF.mul _ (qc i) _ (qc i))) fun y => by have := T0 y; exact (by linarith : 0 < 1 + T y).ne'
  have hδ : ∀ y i j n, i ≠ j → 0 < l i y ⬝ᵥ C y j + δ y * l i y ⬝ᵥ a y j n := fun y i j n ij => by
    have cp := (HC y).p i j ij
    have e : q y (i, j, n) = l i y ⬝ᵥ a y j n * (l i y ⬝ᵥ C y j)⁻¹ := ite_eq_right ij
    have q1 : q y (i, j, n) * q y (i, j, n) ≤ T y := Finset.single_le_sum (f := fun i => q y i * q y i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ (i, j, n))
    have q2 : 0 < 1 + T y + q y (i, j, n) := by nlinarith [mul_self_nonneg (q y (i, j, n) + 1 / 2)]
    have q3 : δ y * (1 + T y) = 1 := inv_mul_cancel₀ (by have := T0 y; exact (by linarith : 0 < 1 + T y).ne')
    have q4 := mul_pos cp (mul_pos (δ0 y) q2)
    have q5 : l i y ⬝ᵥ C y j * q y (i, j, n) = l i y ⬝ᵥ a y j n := by rw [e]; field_simp
    have : l i y ⬝ᵥ C y j * (δ y * (1 + T y + q y (i, j, n))) = l i y ⬝ᵥ C y j + δ y * l i y ⬝ᵥ a y j n := by
      rw [← q5]; linear_combination (l i y ⬝ᵥ C y j) * q3
    rwa [this] at q4
  let pr : ∀ {d : ℕ}, PT4.Noc.Xt D d → Fin D := fun n => ⟨n.1.1 - 1, by have := n.1.2; have := n.2; omega⟩
  have prs : ∀ {d : ℕ} (n : PT4.Noc.Xt D d), n.1 = (pr n).succ := fun n => Fin.ext (by have := n.2; show n.1.1 = n.1.1 - 1 + 1; omega)
  let p : S → ∀ j, PT4.Noc.Xt D (dm j) → EV (D + 2) := fun y j n => C y j + δ y • a y j (pr n)
  have pc : ∀ j n, CV (CD S) fun y => p y j n := fun j n => (Cc j).add hF (CV.smul hF δc (ac _ _))
  have ps : ∀ y j n, ς y ⬝ᵥ p y j n = 1 := fun y j n => by simp only [p]; rw [dotProduct_add, dotProduct_smul, as, (HC y).s, smul_zero, add_zero]
  let gg : S → ∀ j, V j ⊕ PT4.Noc.Xt D (dm j) → EV (D + 2) := fun y j => Sum.elim (g y j) (p y j)
  have ggc : ∀ j u, CV (CD S) fun y => gg y j u := fun j u => by rcases u with u | n; exacts [gc j u, pc j n]
  have PH : ∀ y, PosMD (gg y) fun j => l j y := fun y => by
    refine ⟨fun j u => ?_, fun i j ij u => ?_⟩
    · rcases u with u | n
      · exact (P y).z j u
      · show l j y ⬝ᵥ (C y j + δ y • a y j _) = 0
        rw [dotProduct_add, dotProduct_smul, al, (HC y).z, smul_zero, add_zero]
    · rcases u with u | n
      · exact (P y).p i j ij u
      · show 0 < l i y ⬝ᵥ (C y j + δ y • a y j _)
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact hδ y i j _ ij
  have ne' : ∀ j, Nonempty (V j ⊕ PT4.Noc.Xt D (dm j)) := fun j => ⟨.inl (v j 0)⟩
  let C' : S → J → EV (D + 2) := fun y => ctD (fun j => l j y) (gg y)
  have HC' : ∀ y, Ctr (ς y) (fun j => l j y) (C' y) := fun y => ctr_ct J2 (PH y) ne'
  let a' : S → J → Fin D → EV (D + 2) := fun y j n => nr (ς y) (gg y j) (PT4.Noc.cx (v j) n.succ) - nr (ς y) (gg y j) (PT4.Noc.cx (v j) 0)
  have w0 : ∀ j, PT4.Noc.cx (D := D) (v j) 0 = .inl (v j 0) := fun j => dite_eq_left (Nat.succ_pos _)
  have F1 : ∀ y j n, n.1 < dm j → a' y j n = a y j n := fun y j n hn => by
    rw [aK y j n hn]
    have wk : PT4.Noc.cx (D := D) (v j) n.succ = .inl (v j (Fin.succ ⟨n.1, hn⟩)) := dite_eq_left (show n.succ.1 < dm j + 1 from Nat.succ_lt_succ hn)
    simp only [a']; rw [wk, w0]; rfl
  have F2 : ∀ y j n, ¬ n.1 < dm j → a' y j n = δ y • a y j n + (C y j - nr (ς y) (g y j) (v j 0)) := fun y j n hn => by
    have hk' : dm j < n.succ.1 := by show dm j < n.1 + 1; omega
    have wk : PT4.Noc.cx (v j) n.succ = .inr ⟨n.succ, hk'⟩ := wxn_r (v j) ⟨n.succ, hk'⟩
    have e : nr (ς y) (gg y j) (.inr ⟨n.succ, hk'⟩) = C y j + δ y • a y j n := by
      show (ς y ⬝ᵥ p y j _)⁻¹ • p y j _ = _
      rw [ps, inv_one, one_smul]; rfl
    simp only [a']; rw [wk, w0, e]
    show _ + _ - nr _ (g y j) (v j 0) = _; abel
  have al' : ∀ y j n, l j y ⬝ᵥ a' y j n = 0 := fun y j n => by simp only [a']; rw [dotProduct_sub, nr_l0 (PH y), nr_l0 (PH y), sub_zero]
  have as' : ∀ y j n, ς y ⬝ᵥ a' y j n = 0 := fun y j n => by simp only [a']; rw [dotProduct_sub, nr_sg J2 (PH y), nr_sg J2 (PH y), sub_self]
  have fc := fun j n => mXD_cls (dm := fun _ => D) hF J2 ggc lc PH (fun j => PT4.Noc.cx (v j)) j n
  have ac' : ∀ j n, CV (CD S) fun y => a' y j n := fun j n => fc j n.succ
  have CI : ∀ y j (n : Fin D), ¬ n.1 < dm j → C y j - nr (ς y) (g y j) (v j 0) ∈ Submodule.span ℝ (a y j '' {i | i < n}) := fun y j n hn => by
    have sA : ∀ i : Fin (dm j + 1), ς y ⬝ᵥ nr (ς y) (g y j) (v j i) = 1 := fun i => nr_sg J2 (P y) j _
    have h1 : C y j ∈ Submodule.span ℝ (Set.range fun i => nr (ς y) (g y j) (v j i)) := by
      have : C y j ∈ Submodule.span ℝ (Set.range (g y j)) := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))
      rw [← crn_spA (K y j) (Cr j)] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      have gA : g y j (v j i) = (ς y ⬝ᵥ g y j (v j i)) • nr (ς y) (g y j) (v j i) := by
        unfold nr; rw [smul_smul, mul_inv_cancel₀ (sg_pos J2 (P y) j _).ne', one_smul]
      show g y j (v j i) ∈ _
      rw [gA]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine Submodule.span_le.2 ?_ (pt_in sA h1 ((HC y).s j))
    rintro _ ⟨i, rfl⟩
    have hi : i.1 < D := by have := hd j; have := i.2; omega
    exact Submodule.subset_span ⟨⟨i.1, hi⟩, (by show i.1 < n.1; have := i.2; omega), aK y j ⟨i.1, hi⟩ i.2⟩
  have Li : ∀ y j (t : ℝ), 0 ≤ t → t ≤ 1 → LinearIndependent ℝ fun n => (1 - t) • a y j n + t • a' y j n := fun y j t t0 t1 => triN (ai y j) fun n => by
    by_cases hn : n.1 < dm j
    · exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by rw [F1 y j n hn]; module⟩
    · refine ⟨1 - t + t * δ y, ?_, _, Submodule.smul_mem _ t (CI y j n hn), by rw [F2 y j n hn]; module⟩
      rcases t0.eq_or_lt with e | e
      · rw [← e]; norm_num
      · have := mul_pos e (δ0 y); exact (by linarith : 0 < 1 - t + t * δ y).ne'
  have Lh : ∀ y j, LinearIndependent ℝ fun n => gg y j (PT4.Noc.cx (v j) n) := fun y j => by
    have h1 : LinearIndependent ℝ (a' y j) := by simpa using Li y j 1 zero_le_one le_rfl
    exact li_scal (k := fun n => (ς y ⬝ᵥ gg y j (PT4.Noc.cx (v j) n))⁻¹) (fun n => inv_ne_zero (sg_pos J2 (PH y) j _).ne') (li_pts (A := fun n => nr (ς y) (gg y j) (PT4.Noc.cx (v j) n)) (fun n => nr_sg J2 (PH y) j _) h1)
  have KK : ∀ y j, FacA D (PT4.Mx.Lx (L j)) (gg y j) := fun y j => fac_joinN (K y j) (by have := hd j; omega) (Cr j) (Lh y j)
  have CC : ∀ j, CrnX (PT4.Mx.Lx (X := PT4.Noc.Xt D (dm j)) (L j)) (PT4.Noc.cx (v j)) := fun j => crnx_wxn (PT4.Noc.univ_mem (K y1 j)) (Cr j)
  -- (4), (5) the segment and the condition
  have C'c : ∀ j, CV (CD S) fun y => C' y j := ctD_cls hF J2 ggc lc PH
  have h23 := seg_ctr hK J2 (ς := ς) (l := fun y j => l j y) (C := C) (C' := C') (a := a) (a' := a') (fun j => by rw [bcG]; exact Cc j) (fun j => by rw [bcG]; exact C'c j) (fun j n => by rw [bcG]; exact ac j n) (fun j n => by rw [bcG]; exact ac' j n) HC HC' al al' as as' Li
  have N' : NAtD (dm := fun _ => D) (bc (CDT S)) (CDT S) gg l fun j => PT4.Noc.cx (v j) :=
    nat_of (dm := fun _ => D) hK (r := r) (ρ := fun y => C y j0) (fun k => by rw [bcG]; exact rc k) ri rs (by rw [bcG]; exact Cc j0) (fun y => (HC y).s j0) (((h01.trans hK h12).trans hK h23).symm hK) M0 fun y j n => rfl
  rw [bcG] at N'
  exact ⟨p, pc, KK, l, fun j => PT4.Noc.cx (v j), lc, PH, CC, (nfr_iff hF hG J2 j0 ggc lc PH KK CC).2 N'⟩
end

end PT4.Dx
