/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ModelNeeded

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Faces with independent spans are realized. Let F be a regular family of systems of m ≥ 2 faces on S whose spans are independent for each y.

Blocks. Choose a vertex flag of each face, the same names for all y (`PT4.Dw.crn_exD`). Its a_j + 1 vectors are a basis of the span of F_j, so the vectors of F_j have coordinates in it, and these are regular on S (`coords`, by the Gram matrix of the basis). The vectors
of all flags together are independent (`sigma_li`), so Σ (a_j + 1) ≤ d + 1, and there are pairwise disjoint blocks of a_j + 1 coordinates of ℝ^(d+1). Write the coordinates of F_j into the block j. This is the list F'_j. For each y a linear bijection takes the unit vectors of the
blocks to the vectors of the flags (`ext_equiv`), and so F'_y to F_y. So F' has the same face lists (`facA_tr`) and the same joint classes.

Forms (`pos_form`). Each vertex u of a face list is the last vertex of some vertex flag (`last_corner`): take a largest face Z that does not contain u. If the rank of Z were less than a_j, a form of Z could be tilted, with its value at u unchanged, until it is 0 at one
more vertex (`larger_face`), against the choice of Z. So Z has rank a_j; take a flag of Z and u after it. The last coefficient in the basis of this flag is a form that is ≥ 0 on the list, 0 on Z and 1 at u, and its values at the vectors of the list are regular. The sum over all u is
positive on the list. Let φ_j be this form in the coordinates of the block j, and ℓ_i = Σ_(j ≠ i) φ_j. These are regular forms in position for F'.

The basis (`R0`). Scale to σ = Σ ℓ_i = 1. Fix one index j0. Let R consist of the vectors c_j - p for j ≠ j0, the vectors v_l - v_0 of all flags, and the unit vectors outside the blocks. Their number is (m - 1) + Σ a_j + (d + 1) - Σ (a_j + 1) = d, and σ = 0 on them. They are independent
(`R0_li`): in a linear relation the coefficients of the unit vectors outside the blocks are 0. Let t_j be the coefficient of c_j - p, t_(j0) = 0, and T their sum. The part of the relation in the block j is (t_j - T/m) c_j plus a combination of the v_l - v_0 of the face j.
Its value under σ is t_j - T/m. So t_j = T/m for all j, and j = j0 gives T = 0. Then all coefficients are 0. Since c_(j0) - p = - Σ_(j ≠ j0) (c_j - p), the frames M_j have constant coordinates in R, with the entries 0, 1, -1 (`frame_K0`), and these constant matrices are in W(a) (`K0_in`).
So F' is contractible, with a constant homotopy, and `joint_faces_every_dimension` with S' = S and θ = id gives the claim.

=== FIDELITY
Printed (Corollary 1.6): "Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ faces of $d$-polytopes on $S$. If for each $y\in S$ the linear spans of $F_{1,y},\dots,F_{m,y}$ are independent, then $F$ is realized."
Lean: `independent_faces`. The words are those of `MarkedFacets/JointFaces.lean`. "Independent" is `iSupIndep`: each span meets the sum of the others only in 0. The dimensions a_j are not restricted; they follow. The case of dependent spans with Σ (a_j + 1) ≤ d + 1 is not claimed.
No cited theorem and no further hypothesis. Axioms: propext, Classical.choice, Quot.sound.
The paper sums the forms over all vertex flags, and this file over one flag for each vertex, which ends at this vertex. The rest of the proof is the printed one.
Without the hypothesis on the spans the statement is false: over the circle a tetrahedron can turn once around. This reason is by hand, not in Lean.
Reader. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and DIFFERENT are the result. `independent_faces` SAME.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Ind
open PT4.Dm PT4.Dma.C1 PT4.Noc
open PT4.Fp (Reg)
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Mx (CrnX)
open PT4.Dw (crn_li)

variable {D : ℕ}

/-! ### A vertex flag that ends at a given vertex -/

/-- If the list has rank at least two more than a face `Z` that does not contain `u`, a larger face does not contain `u`. -/
lemma larger_face {V : Type} [Fintype V] {g : V → EV (D + 2)} {Z : Set V} (hZ : Fc g Z) {u w : V} (hu : u ∉ Z) (hw : g w ∉ Submodule.span ℝ (g '' Z) ⊔ Submodule.span ℝ {g u}) :
    ∃ Z', Fc g Z' ∧ u ∉ Z' ∧ Z ⊂ Z' := by
  classical
  obtain ⟨q, q0, q1⟩ := hZ
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have f0 : ∀ x ∈ Submodule.span ℝ (g '' Z) ⊔ Submodule.span ℝ {g u}, f x = 0 := fun x hx => by
    have : f x ∈ (Submodule.span ℝ (g '' Z) ⊔ Submodule.span ℝ {g u}).map f := ⟨x, hx, rfl⟩
    rw [f2] at this; exact this
  obtain ⟨r, r0, ru, rw'⟩ : ∃ r : EV (D + 2), (∀ v ∈ Z, r ⬝ᵥ g v = 0) ∧ r ⬝ᵥ g u = 0 ∧ 0 < r ⬝ᵥ g w := by
    have a : ∀ v ∈ Z, f (g v) = 0 := fun v hv => f0 _ (Submodule.mem_sup_left (Submodule.subset_span ⟨v, hv, rfl⟩))
    have b : f (g u) = 0 := f0 _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
    rcases lt_or_gt_of_ne f1 with h | h
    · refine ⟨-PT4.Dm.dv f, fun v hv => ?_, ?_, ?_⟩
      · rw [neg_dotProduct, PT4.Dm.dv_dot, a v hv, neg_zero]
      · rw [neg_dotProduct, PT4.Dm.dv_dot, b, neg_zero]
      · rw [neg_dotProduct, PT4.Dm.dv_dot]; linarith
    · exact ⟨PT4.Dm.dv f, fun v hv => by rw [PT4.Dm.dv_dot, a v hv], by rw [PT4.Dm.dv_dot, b], by rw [PT4.Dm.dv_dot]; exact h⟩
  let A : Finset V := Finset.univ.filter fun v => 0 < r ⬝ᵥ g v
  have wA : w ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, rw'⟩
  obtain ⟨m, mA, hm⟩ := A.exists_min_image (fun v => (q ⬝ᵥ g v) / (r ⬝ᵥ g v)) ⟨w, wA⟩
  have rm : 0 < r ⬝ᵥ g m := (Finset.mem_filter.1 mA).2
  have mZ : m ∉ Z := fun h => by rw [r0 m h] at rm; exact lt_irrefl _ rm
  let t := (q ⬝ᵥ g m) / (r ⬝ᵥ g m)
  have t0 : 0 < t := div_pos (q1 m mZ) rm
  have qnn : ∀ v, 0 ≤ q ⬝ᵥ g v := fun v => by
    by_cases h : v ∈ Z
    · exact (q0 v h).ge
    · exact (q1 v h).le
  have ev : ∀ v, (q - t • r) ⬝ᵥ g v = q ⬝ᵥ g v - t * (r ⬝ᵥ g v) := fun v => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have nn : ∀ v, 0 ≤ (q - t • r) ⬝ᵥ g v := fun v => by
    rw [ev]
    by_cases h : 0 < r ⬝ᵥ g v
    · have := hm v (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have := (le_div_iff₀ h).1 this
      linarith
    · have := mul_nonneg t0.le (sub_nonneg.2 (not_lt.1 h))
      have := qnn v
      nlinarith
  refine ⟨{v | (q - t • r) ⬝ᵥ g v = 0}, ⟨q - t • r, fun v hv => hv, fun v hv => lt_of_le_of_ne (nn v) (Ne.symm hv)⟩, fun h => ?_, fun v hv => ?_, fun h => ?_⟩
  · have h : (q - t • r) ⬝ᵥ g u = 0 := h
    rw [ev, ru, mul_zero, sub_zero] at h
    exact (q1 u hu).ne' h
  · show (q - t • r) ⬝ᵥ g v = 0
    rw [ev, q0 v hv, r0 v hv, mul_zero, sub_zero]
  · refine mZ (h ?_)
    show (q - t • r) ⬝ᵥ g m = 0
    rw [ev]; show _ - _ / _ * _ = 0; rw [div_mul_cancel₀ _ rm.ne', sub_self]

/-- Each vertex of a face list is the last vertex of a vertex flag. -/
lemma last_corner {a : ℕ} {V : Type} [Fintype V] {L : Set (Set V)} {g : V → EV (D + 2)} (K : FacA a L g) (u : V) : ∃ v : Fin (a + 1) → V, CrnX L v ∧ v (Fin.last a) = u := by
  classical
  obtain ⟨Z, ⟨h1, h2⟩, h3⟩ := Set.exists_max_image {Z : Set V | Fc g Z ∧ u ∉ Z} (fun Z => Z.ncard) (Set.toFinite _) ⟨∅, K.pt, Set.notMem_empty _⟩
  have sp : ∀ w, g w ∈ Submodule.span ℝ (g '' Z) ⊔ Submodule.span ℝ {g u} := fun w => by
    by_contra q
    obtain ⟨Z', a1, a2, a3⟩ := larger_face h1 h2 q
    exact absurd (h3 Z' ⟨a1, a2⟩) (not_le.2 (Set.ncard_lt_ncard a3 (Set.toFinite _)))
  have vf : ∀ {Z}, Fc g Z → Vf g Z := fun ⟨n, p, q⟩ => PT4.Coo.vf_of_dot p q
  have ru : rk g Set.univ = a + 1 := by unfold rk; rw [Set.image_univ]; exact K.rk
  have r1 : rk g Z < a + 1 := ru ▸ face_rk_lt (vf h1) (Set.ssubset_univ_iff.2 fun q => h2 (q ▸ trivial))
  have r2 : a + 1 ≤ rk g Z + 1 := by
    rw [← ru]; unfold rk
    have le : Submodule.span ℝ (g '' Set.univ) ≤ Submodule.span ℝ (g '' Z) ⊔ Submodule.span ℝ {g u} := Submodule.span_le.2 (by rintro _ ⟨w, -, rfl⟩; exact sp w)
    refine (Submodule.finrank_mono le).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _))
    exact (finrank_span_le_card ({g u} : Set (EV (D + 2)))).trans (by simp)
  have rZ : rk g Z = a := by omega
  obtain ⟨c, ca, c2⟩ := PT4.Au.chain (vf K.pt) a Z (vf h1) rZ
  have ss : ∀ i < a, c i ⊂ c (i + 1) := fun i hi => (c2 i hi).2.1
  have mono : ∀ k ≤ a, ∀ i ≤ k, c i ⊆ c k := by
    intro k
    induction k with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact (ih (by omega) i (by omega)).trans (ss k (by omega)).1
      · rw [show i = k + 1 by omega]
  choose p p1 p2 using fun (i : ℕ) (hi : i < a) => Set.exists_of_ssubset (ss i hi)
  have cL : ∀ i ≤ a, c i ∈ L := fun i hi => (K.ls _).1 (by
    rcases hi.eq_or_lt with h | h
    · rw [h, ca]; exact h1
    · exact PT4.Coo.vf_dot' (c2 i h).1)
  refine ⟨fun i => if h : i.1 < a then p i.1 h else u, ⟨fun i => c i, fun i => cL i (by omega), fun i => ?_, fun i k h => ⟨mono k (by omega) i (le_of_lt h), ?_⟩⟩, dite_eq_right (by simp)⟩
  · by_cases h : i.1 < a
    · simp only [dite_eq_left h]; exact p2 i.1 h
    · simp only [dite_eq_right h]; rw [show i.1 = a by omega, ca]; exact h2
  · have hi : i.1 < a := by have : i.1 < k.1 := h; omega
    simp only [dite_eq_left hi]
    exact mono k (by omega) (i.1 + 1) h (p1 i.1 hi)

/-! ### Regular coordinates and a positive form with regular values -/

section reg
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {a : ℕ} {V : Type} [Fintype V] {L : Set (Set V)} {g : Basic E H → V → EV (D + 2)}

/-- The coordinates in the basis of a vertex flag. -/
lemma coords (K : ∀ y, FacA a L (g y)) (gr : ∀ v i, Reg E H fun y => g y v i) {b : Fin (a + 1) → V} (hb : CrnX L b) :
    ∃ c : Basic E H → V → Fin (a + 1) → ℝ, (∀ y v, g y v = ∑ n, c y v n • g y (b n)) ∧ ∀ v n, Reg E H fun y => c y v n := by
  have ex : ∀ y v, ∃ c : Fin (a + 1) → ℝ, ∑ n, c n • g y (b n) = g y v := fun y v => by
    have : g y v ∈ Submodule.span ℝ (Set.range fun n => g y (b n)) := by
      rw [PT4.Dx.crn_spA (K y) hb]; exact Submodule.subset_span ⟨v, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  choose c hc using ex
  exact ⟨c, fun y v => (hc y v).symm, fun v n => PT4.Fac.reg_solve (W := fun y n => g y (b n)) (b := fun y => g y v) (c := fun y => c y v) (fun j k => gr (b j) k) (gr v) (fun y => crn_li (K y) hb) (fun y => (hc y v).symm) n⟩

/-- There are forms that are positive on the list and have regular values on it. -/
lemma pos_form (K : ∀ y, FacA a L (g y)) (gr : ∀ v i, Reg E H fun y => g y v i) :
    ∃ Q : Basic E H → EV (D + 2), (∀ y v, 0 < Q y ⬝ᵥ g y v) ∧ ∀ v, Reg E H fun y => Q y ⬝ᵥ g y v := by
  classical
  rcases isEmpty_or_nonempty (Basic E H) with ne | ⟨⟨y0⟩⟩
  · exact ⟨fun _ => 0, fun y => (ne.false y).elim, fun v => by
      have : (fun y : Basic E H => (0 : EV (D + 2)) ⬝ᵥ g y v) = fun _ => 0 := funext fun y => (ne.false y).elim
      rw [this]; exact PT4.Fa.Reg.zero⟩
  choose v hv hu using last_corner (K y0)
  choose c c1 c2 using fun u => coords K gr (hv u)
  choose q hq using fun (u : V) (y : Basic E H) => PT4.Dx.form_liN (crn_li (K y) (hv u)) fun n => if n = Fin.last a then (1 : ℝ) else 0
  have val : ∀ u y w, q u y ⬝ᵥ g y w = c u y w (Fin.last a) := fun u y w => by
    rw [c1 u y w, dotProduct_sum, Finset.sum_congr rfl fun n _ => by rw [dotProduct_smul, hq u y n, smul_eq_mul]]
    simp
  have nn : ∀ u y w, 0 ≤ q u y ⬝ᵥ g y w := fun u y w => by
    obtain ⟨φ, d1, d2, d3⟩ := hv u
    obtain ⟨n, n0, n1⟩ := (((K y).ls _).2 (d1 (Fin.last a)))
    have e : n ⬝ᵥ g y w = c u y w (Fin.last a) * (n ⬝ᵥ g y (v u (Fin.last a))) := by
      rw [c1 u y w, dotProduct_sum, Finset.sum_eq_single (Fin.last a)]
      · rw [dotProduct_smul, smul_eq_mul]
      · intro i _ hi
        rw [dotProduct_smul, n0 _ (d3 i (Fin.last a) (lt_of_le_of_ne (Fin.le_last i) hi)).2, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have p1 := n1 _ (d2 (Fin.last a))
    have p2 : 0 ≤ n ⬝ᵥ g y w := by
      by_cases h : w ∈ φ (Fin.last a)
      · exact (n0 w h).ge
      · exact (n1 w h).le
    rw [val]; rw [e] at p2
    exact nonneg_of_mul_nonneg_left p2 p1
  refine ⟨fun y => ∑ u, q u y, fun y w => ?_, fun w => ?_⟩
  · rw [sum_dotProduct]
    refine Finset.sum_pos' (fun u _ => nn u y w) ⟨w, Finset.mem_univ _, ?_⟩
    have := hq w y (Fin.last a)
    rw [hu w, ite_eq_left rfl] at this
    rw [this]; exact one_pos
  · have : (fun y => (∑ u, q u y) ⬝ᵥ g y w) = fun y => ∑ u, c u y w (Fin.last a) := funext fun y => by
      rw [sum_dotProduct]; exact Finset.sum_congr rfl fun u _ => val u y w
    rw [this]; exact Reg.sum _ fun u => c2 u w _

end reg

/-! ### Linear bijections -/

/-- A linear bijection takes one independent list to another one. -/
lemma ext_equiv {P : Type} [Fintype P] {n : ℕ} {x w : P → EV n} (hx : LinearIndependent ℝ x) (hw : LinearIndependent ℝ w) : ∃ T : EV n ≃ₗ[ℝ] EV n, ∀ p, T (x p) = w p := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range x))
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range w))
  have r : finrank ℝ C = finrank ℝ C' := by
    have a := Submodule.finrank_add_eq_of_isCompl hC
    have b := Submodule.finrank_add_eq_of_isCompl hC'
    rw [finrank_span_eq_card hx] at a; rw [finrank_span_eq_card hw] at b; omega
  let f := (Basis.span hx).equiv (Basis.span hw) (Equiv.refl P)
  let g := LinearEquiv.ofFinrankEq C C' r
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hC).symm ≪≫ₗ (f.prodCongr g) ≪≫ₗ Submodule.prodEquivOfIsCompl _ _ hC', fun p => ?_⟩
  have e1 : ((Basis.span hx p : Submodule.span ℝ (Set.range x)) : EV n) = x p := congrArg Subtype.val (Basis.span_apply hx p)
  have e2 : ((Basis.span hw p : Submodule.span ℝ (Set.range w)) : EV n) = w p := congrArg Subtype.val (Basis.span_apply hw p)
  have s : (Submodule.prodEquivOfIsCompl _ _ hC).symm (x p) = (Basis.span hx p, 0) := by
    rw [LinearEquiv.symm_apply_eq, Submodule.coe_prodEquivOfIsCompl', e1]; simp
  show Submodule.prodEquivOfIsCompl _ _ hC' (f.prodCongr g ((Submodule.prodEquivOfIsCompl _ _ hC).symm (x p))) = w p
  rw [s, Submodule.coe_prodEquivOfIsCompl']
  show ((f (Basis.span hx p) : Submodule.span ℝ (Set.range w)) : EV n) + ((g 0 : C') : EV n) = w p
  rw [map_zero, Basis.equiv_apply]; simp

/-- A linear bijection keeps face lists. -/
lemma facA_tr {a : ℕ} {V : Type} [Fintype V] {L : Set (Set V)} {g h : V → EV (D + 2)} (T : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (hT : ∀ v, T (g v) = h v) (K : FacA a L h) : FacA a L g := by
  have t1 : ∀ v, 0 < (1 : ℝ) ∧ T (g v) = (1 : ℝ) • h v := fun v => ⟨one_pos, by rw [one_smul, hT]⟩
  have t2 : ∀ v, 0 < (1 : ℝ) ∧ T.symm (h v) = (1 : ℝ) • g v := fun v => ⟨one_pos, by rw [one_smul, ← hT, LinearEquiv.symm_apply_apply]⟩
  have vf : ∀ {g : V → EV (D + 2)} {Z}, Fc g Z → Vf g Z := fun ⟨n, p, q⟩ => PT4.Coo.vf_of_dot p q
  have e : ∀ Z, Fc g Z ↔ Fc h Z := fun Z => ⟨fun q => PT4.Coo.vf_dot' (PT4.Jk.vf_tr (k := fun _ => 1) T.symm.toLinearMap t2 (vf q)), fun q => PT4.Coo.vf_dot' (PT4.Jk.vf_tr (k := fun _ => 1) T.toLinearMap t1 (vf q))⟩
  exact ⟨(PT4.Jk.rank_tr (k := fun _ => 1) T t1).symm.trans K.rk, (e _).2 K.pt, fun v => (e _).2 (K.vt v), fun Z => (e Z).trans (K.ls Z)⟩

/-- Independent lists in independent subspaces are together independent. -/
lemma sigma_li {J : Type} [Fintype J] {a : J → ℕ} {n : ℕ} {w : ∀ j, Fin (a j + 1) → EV n} {W : J → Submodule ℝ (EV n)} (ind : iSupIndep W) (hW : ∀ j k, w j k ∈ W j) (li : ∀ j, LinearIndependent ℝ (w j)) :
    LinearIndependent ℝ fun p : Σ j, Fin (a j + 1) => w p.1 p.2 := by
  classical
  refine Fintype.linearIndependent_iff.2 fun t ht => ?_
  rw [Fintype.sum_sigma] at ht
  have key : ∀ j, ∑ k, t ⟨j, k⟩ • w j k = 0 := fun j => by
    have m1 : ∑ k, t ⟨j, k⟩ • w j k ∈ W j := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hW j k)
    have m2 : ∑ k, t ⟨j, k⟩ • w j k ∈ ⨆ i, ⨆ _ : i ≠ j, W i := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at ht
      rw [eq_neg_of_add_eq_zero_left ht]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      exact Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hW i.1 k)))
    exact Submodule.disjoint_def.1 (ind j) _ m1 m2
  rintro ⟨j, k⟩
  exact Fintype.linearIndependent_iff.1 (li j) (fun k => t ⟨j, k⟩) (key j) k

end PT4.Ind

/-! ### Independent faces: the family in blocks, its forms and its basis -/

namespace PT4.Ind
open PT4.Dm PT4.Dma.C1 PT4.Noc unitInterval
open PT4.Fp (Reg)
open PT4.Mx (CrnX)
open PT4.Jl (CV)
open PT4.Dw (crn_li PosMD mXD ctD pD sgD InXD NMixD mXD_li mXD_sg mXD_cls ct_sg p_sg sg_pos nr_sg)

variable {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {a : J → ℕ}

/-- The matrices of the frames in the basis: constant, with the entries 0, 1, -1. The rows are the names `j ≠ j0`, the vectors of the flags, and the coordinates outside the blocks. -/
noncomputable def K0 (j0 : J) (X : Type) (j : J) (x : {i // i ≠ j0} ⊕ (Σ j, Fin (a j)) ⊕ X) (n : Fin (a j + 1)) : ℝ := by
  classical
  exact Fin.cases (motive := fun _ => ℝ) (match x with
    | .inl i => if j = j0 then -1 else if i.1 = j then 1 else 0
    | .inr _ => 0) (fun l => match x with
    | .inr (.inl p) => if p = ⟨j, l⟩ then 1 else 0
    | _ => 0) n

lemma K0_alg (j0 : J) (X : Type) (j : J) (x) (n : Fin (a j + 1)) : IsAlgebraic ℚ (K0 (a := a) j0 X j x n) := by
  classical
  refine Fin.cases ?_ (fun l => ?_) n
  · rcases x with i | p | x
    · show IsAlgebraic ℚ (if j = j0 then (-1 : ℝ) else if i.1 = j then 1 else 0)
      split_ifs; exacts [isAlgebraic_one.neg, isAlgebraic_one, isAlgebraic_zero]
    · exact isAlgebraic_zero
    · exact isAlgebraic_zero
  · rcases x with i | p | x
    · exact isAlgebraic_zero
    · show IsAlgebraic ℚ (if p = ⟨j, l⟩ then (1 : ℝ) else 0)
      split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]
    · exact isAlgebraic_zero

lemma K0_in [Nontrivial J] (j0 : J) {X : Type} (e : Fin (D + 1) ≃ {i // i ≠ j0} ⊕ (Σ j, Fin (a j)) ⊕ X) : InXD (D := D) (dm := a) fun j => Matrix.of fun k n => K0 (a := a) j0 X j (e k) n := by
  classical
  constructor
  · intro j
    refine Fintype.linearIndependent_iff.2 fun t ht => ?_
    have ev : ∀ x, ∑ n, t n * K0 (a := a) j0 X j x n = 0 := fun x => by
      have := congrFun ht (e.symm x)
      simpa [Finset.sum_apply, Matrix.of_apply] using this
    have s : ∀ l, t (Fin.succ l) = 0 := fun l => by
      have h := ev (.inr (.inl ⟨j, l⟩))
      rw [Fin.sum_univ_succ, Finset.sum_eq_single l] at h
      · simpa [K0] using h
      · intro i _ hi; simp [K0, Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have z : t 0 = 0 := by
      by_cases hj : j = j0
      · obtain ⟨i, hi⟩ := exists_ne j0
        have h := ev (.inl ⟨i, hi⟩)
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by rw [s, zero_mul]] at h
        simpa [K0, hj] using h
      · have h := ev (.inl ⟨j, hj⟩)
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by rw [s, zero_mul]] at h
        simpa [K0, hj] using h
    exact Fin.cases z s
  · intro i j ij t t0 h
    have ev : ∀ x, K0 (a := a) j0 X i x 0 = t * K0 (a := a) j0 X j x 0 := fun x => by
      have := congrFun h (e.symm x)
      simpa [Matrix.of_apply] using this
    by_cases hi : i = j0
    · have hj : j ≠ j0 := fun q => ij (hi.trans q.symm)
      have := ev (.inl ⟨j, hj⟩)
      simp [K0, hi, hj] at this; linarith
    · have := ev (.inl ⟨i, hi⟩)
      by_cases hj : j = j0
      · simp [K0, hi, hj] at this; linarith
      · simp [K0, hi, hj, ij] at this

/-- The basis of `ker σ`. -/
noncomputable def R0 (j0 : J) (X : Set (Fin (D + 2))) (l : J → EV (D + 2)) (g : ∀ j, V j → EV (D + 2)) (v : ∀ j, Fin (a j + 1) → V j) : {i // i ≠ j0} ⊕ (Σ j, Fin (a j)) ⊕ X → EV (D + 2)
  | .inl i => mXD l g v i.1 0
  | .inr (.inl p) => mXD l g v p.1 p.2.succ
  | .inr (.inr x) => Pi.single x.1 1

variable {j0 : J} {l : J → EV (D + 2)} {g : ∀ j, V j → EV (D + 2)} {v : ∀ j, Fin (a j + 1) → V j}

lemma sum_ct (J2 : 2 ≤ Fintype.card J) : ∑ j, mXD l g v j 0 = 0 := by
  have h : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  show ∑ j, (ctD l g j - pD l g) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  unfold pD
  rw [smul_smul, mul_inv_cancel₀ h, one_smul, sub_self]

/-- The frames in the basis. -/
lemma frame_K0 (J2 : 2 ≤ Fintype.card J) {X : Set (Fin (D + 2))} [Fintype X] (e : Fin (D + 1) ≃ {i // i ≠ j0} ⊕ (Σ j, Fin (a j)) ⊕ X) (j : J) (n : Fin (a j + 1)) :
    mXD l g v j n = ∑ k, K0 (a := a) j0 X j (e k) n • R0 j0 X l g v (e k) := by
  classical
  rw [e.sum_comp fun x => K0 (a := a) j0 X j x n • R0 j0 X l g v x, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine Fin.cases ?_ (fun i => ?_) n
  · have z1 : ∑ p : Σ j, Fin (a j), K0 (a := a) j0 X j (.inr (.inl p)) 0 • R0 j0 X l g v (.inr (.inl p)) = 0 := Finset.sum_eq_zero fun p _ => zero_smul _ _
    have z2 : ∑ x : X, K0 (a := a) j0 X j (.inr (.inr x)) 0 • R0 j0 X l g v (.inr (.inr x)) = 0 := Finset.sum_eq_zero fun p _ => zero_smul _ _
    rw [z1, z2, add_zero, add_zero]
    by_cases hj : j = j0
    · subst hj
      have h := sum_ct (l := l) (g := g) (v := v) J2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at h
      rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr (by ext; simp) fun i _ => ?_
      simp [K0, R0]
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp [K0, R0, hj]
      · intro i _ hi
        have : i.1 ≠ j := fun q => hi (Subtype.ext q)
        simp [K0, hj, this]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have z1 : ∑ p : {i // i ≠ j0}, K0 (a := a) j0 X j (.inl p) i.succ • R0 j0 X l g v (.inl p) = 0 := Finset.sum_eq_zero fun p _ => zero_smul _ _
    have z2 : ∑ x : X, K0 (a := a) j0 X j (.inr (.inr x)) i.succ • R0 j0 X l g v (.inr (.inr x)) = 0 := Finset.sum_eq_zero fun p _ => zero_smul _ _
    rw [z1, z2, add_zero, zero_add, Finset.sum_eq_single ⟨j, i⟩]
    · simp [K0, R0]
    · intro p _ hp; simp [K0, hp]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The basis is independent, if the lists are in pairwise disjoint blocks `Y j` of coordinates and `X` is outside the blocks. -/
lemma R0_li (J2 : 2 ≤ Fintype.card J) (P : PosMD g l) {L : ∀ j, Set (Set (V j))} (K : ∀ j, FacA (a j) (L j) (g j)) (C : ∀ j, CrnX (L j) (v j)) {Y : J → Set (Fin (D + 2))} {X : Set (Fin (D + 2))} [Fintype X]
    (dis : ∀ i j x, x ∈ Y i → x ∈ Y j → i = j) (gY : ∀ j u x, x ∉ Y j → g j u x = 0) (hX : ∀ x ∈ X, ∀ j, x ∉ Y j) : LinearIndependent ℝ (R0 j0 X l g v) := by
  classical
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have m0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  -- the part of a vector in the block j
  let pr : J → EV (D + 2) →ₗ[ℝ] EV (D + 2) := fun j => LinearMap.pi fun x => if x ∈ Y j then LinearMap.proj x else 0
  have prv : ∀ j z x, pr j z x = if x ∈ Y j then z x else 0 := fun j z x => by
    show (if x ∈ Y j then (LinearMap.proj x : EV (D + 2) →ₗ[ℝ] ℝ) else 0) z = _
    split_ifs <;> rfl
  have prg : ∀ i j u, pr i (g j u) = if j = i then g j u else 0 := fun i j u => by
    funext x; rw [prv]
    by_cases h : j = i
    · subst h; rw [ite_eq_left rfl]
      split_ifs with q
      · rfl
      · exact (gY j u x q).symm
    · rw [ite_eq_right h]
      split_ifs with q
      · exact gY j u x fun q' => h (dis j i x q' q)
      · rfl
  have prn : ∀ i j u, pr i (nr (sgD l) (g j) u) = if j = i then nr (sgD l) (g j) u else 0 := fun i j u => by
    unfold nr; rw [map_smul, prg]; split_ifs <;> simp
  have prc : ∀ i j, pr i (ctD l g j) = if j = i then ctD l g j else 0 := fun i j => by
    unfold ctD; rw [map_smul, map_sum, Finset.sum_congr rfl fun u _ => prn i j u]; split_ifs <;> simp
  have prp : ∀ i, pr i (pD l g) = (Fintype.card J : ℝ)⁻¹ • ctD l g i := fun i => by
    unfold pD; rw [map_smul, map_sum, Finset.sum_congr rfl fun j _ => prc i j]; simp
  -- all vectors of the lists are 0 at x in X
  have gX : ∀ x ∈ X, ∀ j u, nr (sgD l) (g j) u x = 0 := fun x hx j u => by
    show (_ * g j u x : ℝ) = 0; rw [gY j u x (hX x hx j), mul_zero]
  have cX : ∀ x ∈ X, ∀ j, ctD l g j x = 0 := fun x hx j => by
    show (_ * (∑ u, nr (sgD l) (g j) u) x : ℝ) = 0
    rw [Finset.sum_apply, Finset.sum_eq_zero fun u _ => gX x hx j u, mul_zero]
  have pX : ∀ x ∈ X, pD l g x = 0 := fun x hx => by
    show (_ * (∑ j, ctD l g j) x : ℝ) = 0
    rw [Finset.sum_apply, Finset.sum_eq_zero fun j _ => cX x hx j, mul_zero]
  have MX : ∀ x ∈ X, ∀ j n, mXD l g v j n x = 0 := fun x hx j n => by
    refine Fin.cases ?_ (fun i => ?_) n
    · show ctD l g j x - pD l g x = 0; rw [cX x hx, pX x hx, sub_zero]
    · show nr (sgD l) (g j) _ x - nr (sgD l) (g j) _ x = 0; rw [gX x hx, gX x hx, sub_zero]
  refine Fintype.linearIndependent_iff.2 fun t ht => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at ht
  have t3 : ∀ x : X, t (.inr (.inr x)) = 0 := fun x => by
    have h := congrFun ht x.1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_zero fun i _ => by show _ * mXD l g v i.1 0 x.1 = 0; rw [MX x.1 x.2, mul_zero], Finset.sum_eq_zero fun p _ => by show _ * mXD l g v p.1 p.2.succ x.1 = 0; rw [MX x.1 x.2, mul_zero],
      zero_add, zero_add, Finset.sum_eq_single x] at h
    · simpa [R0] using h
    · intro x' _ hx'
      have : x.1 ≠ x'.1 := fun q => hx' (Subtype.ext q.symm)
      show _ * (Pi.single x'.1 1 : EV (D + 2)) x.1 = 0
      rw [Pi.single_eq_of_ne this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset X)) fun x _ => by rw [t3, zero_smul], add_zero] at ht
  -- the coefficients of c_j - p, with 0 at j0
  let τ : J → ℝ := fun j => if h : j ≠ j0 then t (.inl ⟨j, h⟩) else 0
  have e1 : ∑ i : {i // i ≠ j0}, t (.inl i) • R0 j0 X l g v (.inl i) = ∑ j, τ j • (ctD l g j - pD l g) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j0]
    have : τ j0 = 0 := dite_eq_right (fun q => q rfl)
    rw [this, zero_smul, zero_add]
    refine Finset.sum_congr (by ext; simp) fun i _ => ?_
    have : τ i.1 = t (.inl i) := dite_eq_left i.2
    rw [this]; rfl
  rw [e1, Fintype.sum_sigma] at ht
  have blk : ∀ i, (τ i - (∑ j, τ j) * (Fintype.card J : ℝ)⁻¹) • ctD l g i + ∑ k, t (.inr (.inl ⟨i, k⟩)) • mXD l g v i k.succ = 0 := fun i => by
    have h := congrArg (pr i) ht
    rw [map_add, map_sum, map_sum, map_zero] at h
    rw [← h]; congr 1
    · have q1 : ∀ j, pr i (τ j • (ctD l g j - pD l g)) = τ j • (if j = i then ctD l g j else 0) - τ j • ((Fintype.card J : ℝ)⁻¹ • ctD l g i) := fun j => by rw [map_smul, map_sub, prc, prp, smul_sub]
      rw [Finset.sum_congr rfl fun j _ => q1 j, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, mul_smul]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro j _ hj; rw [ite_eq_right hj, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have q : ∀ j k, pr i (t (.inr (.inl ⟨j, k⟩)) • R0 j0 X l g v (.inr (.inl ⟨j, k⟩))) = if j = i then t (.inr (.inl ⟨j, k⟩)) • mXD l g v j k.succ else 0 := fun j k => by
        rw [map_smul]
        show _ • pr i (nr (sgD l) (g j) _ - nr (sgD l) (g j) _) = _
        rw [map_sub, prn, prn]
        split_ifs
        · rfl
        · rw [sub_zero, smul_zero]
      rw [Finset.sum_eq_single i]
      · rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [q, ite_eq_left rfl]
      · intro j _ hj; rw [map_sum]; exact Finset.sum_eq_zero fun k _ => by rw [q, ite_eq_right hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have τe : ∀ i, τ i = (∑ j, τ j) * (Fintype.card J : ℝ)⁻¹ := fun i => by
    have h := congrArg (fun z => sgD l ⬝ᵥ z) (blk i)
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, dotProduct_zero] at h
    have z : ∑ k, t (.inr (.inl ⟨i, k⟩)) • (sgD l ⬝ᵥ mXD l g v i k.succ) = 0 := Finset.sum_eq_zero fun k _ => by rw [mXD_sg J2 P, smul_zero]
    rw [ct_sg J2 P ne, z, smul_eq_mul, mul_one, add_zero] at h
    linarith
  have T0 : (∑ j, τ j) * (Fintype.card J : ℝ)⁻¹ = 0 := by rw [← τe j0]; exact dite_eq_right (fun q => q rfl)
  have t2 : ∀ i k, t (.inr (.inl ⟨i, k⟩)) = 0 := fun i k => by
    have h := blk i
    rw [τe i, sub_self, zero_smul, zero_add] at h
    exact Fintype.linearIndependent_iff.1 ((mXD_li J2 P (K i) (C i)).comp _ (Fin.succ_injective _)) (fun k => t (.inr (.inl ⟨i, k⟩))) h k
  rintro (i | ⟨i, k⟩ | x)
  · have : τ i.1 = t (.inl i) := dite_eq_left i.2
    rw [← this, τe, T0]
  · exact t2 i k
  · exact t3 x

end PT4.Ind

/-! ### The corollary -/

namespace MarkedFacets.Marked.FacesEveryDimension
open MarkedFacets.Challenge (IsBasic IsRegularOn IsRegularMap)
open MarkedFacets.Marked.EveryDimension (ArePositionForms)
open PT4.Dm PT4.Dma.C1 PT4.Noc PT4.Ind
open PT4.Fp (Reg)
open PT4.Mx (CrnX)
open PT4.Dw (crn_li PosMD mXD sgD NMixD mXD_sg mXD_cls)

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- **Independent faces.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` faces of `d`-polytopes on `S`. If for each `y ∈ S` the linear spans of the lists
`F y j` are independent, then `F` is realized. -/
theorem independent_faces (d : ℕ) (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {a : J → ℕ} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamilyOfFaces d a L F)
    (ind : ∀ y, iSupIndep fun j => Submodule.span ℝ (Set.range (F y j))) : IsRealized d a F := by
  classical
  refine (joint_faces_every_dimension d hd hS ne J2 hF).2 ?_
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = Basic E H := hS'
  subst hS'
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  let j0 : J := Classical.arbitrary J
  have K : ∀ y j, FacA (a j) (L j) (F y j) := fun y j => faceList_iff.1 ((hF.2 y).1 j)
  -- vertex flags, coordinates, positive forms
  choose b hb using fun j => PT4.Dw.crn_exD (K ⟨_, ne.some_mem⟩ j)
  choose c c1 c2 using fun j => coords (g := fun y => F y j) (fun y => K y j) (fun v i => hF.1 j v i) (hb j)
  choose Q Q1 Q2 using fun j => pos_form (g := fun y => F y j) (fun y => K y j) (fun v i => hF.1 j v i)
  -- the blocks
  have wl : ∀ y, LinearIndependent ℝ fun p : Σ j, Fin (a j + 1) => F y p.1 (b p.1 p.2) := fun y =>
    sigma_li (w := fun j n => F y j (b j n)) (ind y) (fun j k => Submodule.subset_span ⟨_, rfl⟩) fun j => crn_li (K y j) (hb j)
  have cP : Fintype.card (Σ j, Fin (a j + 1)) ≤ D + 2 := by
    have := (wl ⟨_, ne.some_mem⟩).fintype_card_le_finrank
    rwa [finrank_fin_fun] at this
  obtain ⟨ι⟩ : Nonempty ((Σ j, Fin (a j + 1)) ↪ Fin (D + 2)) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  let F' : Basic E H → ∀ j, V j → Fin (D + 1 + 1) → ℝ := fun y j u => ∑ n, c j y u n • Pi.single (ι ⟨j, n⟩) 1
  let Y : J → Set (Fin (D + 2)) := fun j => {x | ∃ n, ι ⟨j, n⟩ = x}
  let X : Set (Fin (D + 2)) := {x | x ∉ Set.range ι}
  have dis : ∀ i j x, x ∈ Y i → x ∈ Y j → i = j := by
    rintro i j x ⟨n, rfl⟩ ⟨m, h⟩; exact congrArg Sigma.fst (ι.injective h).symm
  have hX : ∀ x ∈ X, ∀ j, x ∉ Y j := fun x hx j ⟨n, h⟩ => hx ⟨_, h⟩
  have fY : ∀ y j u x, x ∉ Y j → F' y j u x = 0 := fun y j u x hx => by
    show (∑ n, c j y u n • Pi.single (ι ⟨j, n⟩) 1 : EV (D + 2)) x = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun q => hx ⟨n, q.symm⟩), smul_zero]
  have fv : ∀ y j u n, F' y j u (ι ⟨j, n⟩) = c j y u n := fun y j u n => by
    show (∑ n, c j y u n • Pi.single (ι ⟨j, n⟩) 1 : EV (D + 2)) _ = _
    rw [Finset.sum_apply, Finset.sum_eq_single n]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro m _ hm
      have : ι ⟨j, n⟩ ≠ ι ⟨j, m⟩ := fun q => hm (by have := ι.injective q; simpa using this.symm)
      rw [Pi.smul_apply, Pi.single_eq_of_ne this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have fr : ∀ j u x, Reg E H fun y => F' y j u x := fun j u x => by
    have : (fun y => F' y j u x) = fun y => ∑ n, c j y u n * (Pi.single (ι ⟨j, n⟩) 1 : EV (D + 2)) x := funext fun y => by
      show (∑ n, c j y u n • Pi.single (ι ⟨j, n⟩) 1 : EV (D + 2)) x = _
      rw [Finset.sum_apply]; rfl
    rw [this]
    refine Reg.sum _ fun n => (c2 j u n).mul ?_
    by_cases h : x = ι ⟨j, n⟩
    · subst h; simp only [Pi.single_eq_same]; exact PT4.Fa.Reg.one
    · simp only [Pi.single_eq_of_ne h]; exact PT4.Fa.Reg.zero
  -- the linear bijections
  have sg : LinearIndependent ℝ fun p : Σ j, Fin (a j + 1) => (Pi.single (ι p) 1 : EV (D + 2)) := by
    have := (Pi.basisFun ℝ (Fin (D + 2))).linearIndependent.comp ι ι.injective
    convert this using 2 with p
    exact (Pi.basisFun_apply ℝ _ _).symm
  choose T hT using fun y => ext_equiv sg (wl y)
  have TF : ∀ y j u, T y (F' y j u) = F y j u := fun y j u => by
    show T y (∑ n, c j y u n • Pi.single (ι ⟨j, n⟩) 1) = _
    rw [map_sum, c1 j y u]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, hT y ⟨j, n⟩]
  have K' : ∀ y j, FacA (a j) (L j) (F' y j) := fun y j => facA_tr (T y) (TF y j) (K y j)
  -- the forms
  let q : ∀ y : Basic E H, (Σ j, Fin (a j + 1)) → ℝ := fun y p => Q p.1 y ⬝ᵥ F y p.1 (b p.1 p.2)
  let l : J → Basic E H → EV (D + 2) := fun j y => ∑ p, (if p.1 = j then 0 else q y p) • Pi.single (ι p) 1
  have lv : ∀ y j i u, l j y ⬝ᵥ F' y i u = if i = j then 0 else Q i y ⬝ᵥ F y i u := fun y j i u => by
    show (∑ p, (if p.1 = j then 0 else q y p) • Pi.single (ι p) 1) ⬝ᵥ F' y i u = _
    rw [sum_dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · by_cases h : i = j
      · rw [ite_eq_left h]
        exact Finset.sum_eq_zero fun n _ => by rw [ite_eq_left h, zero_smul, zero_dotProduct]
      · rw [ite_eq_right h, c1 i y u, dotProduct_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ite_eq_right h, smul_dotProduct, single_dotProduct, one_mul, fv, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    · intro k _ hk
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [smul_dotProduct, single_dotProduct, one_mul, fY y i u _ (fun h => hk (dis k i _ ⟨n, rfl⟩ h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have P : ∀ y, PosMD (F' y) fun j => l j y := fun y => ⟨fun j u => by rw [lv, ite_eq_left rfl], fun i j ij u => by rw [lv, ite_eq_right (Ne.symm ij)]; exact Q1 j y u⟩
  have lr : ∀ j x, Reg E H fun y => l j y x := fun j x => by
    have : (fun y => l j y x) = fun y => ∑ p, (if p.1 = j then 0 else q y p) * (Pi.single (ι p) 1 : EV (D + 2)) x := funext fun y => by
      show (∑ p, (if p.1 = j then 0 else q y p) • Pi.single (ι p) 1 : EV (D + 2)) x = _
      rw [Finset.sum_apply]; rfl
    rw [this]
    refine Reg.sum _ fun p => Reg.mul ?_ ?_
    · by_cases h : p.1 = j
      · simp only [ite_eq_left h]; exact PT4.Fa.Reg.zero
      · simp only [ite_eq_right h]; exact Q2 p.1 (b p.1 p.2)
    · by_cases h : x = ι p
      · subst h; simp only [Pi.single_eq_same]; exact PT4.Fa.Reg.one
      · simp only [Pi.single_eq_of_ne h]; exact PT4.Fa.Reg.zero
  have lX : ∀ y j, ∀ x ∈ X, l j y x = 0 := fun y j x hx => by
    show (∑ p, (if p.1 = j then 0 else q y p) • Pi.single (ι p) 1 : EV (D + 2)) x = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hx ⟨p, h.symm⟩), smul_zero]
  -- the names of the basis
  have cX : Fintype.card X + Fintype.card (Σ j, Fin (a j + 1)) = D + 2 := by
    have h1 : Fintype.card X = Fintype.card (Fin (D + 2)) - Fintype.card (Set.range ι) := Fintype.card_subtype_compl fun x => x ∈ Set.range ι
    have h2 : Fintype.card (Set.range ι) = Fintype.card (Σ j, Fin (a j + 1)) := Set.card_range_of_injective ι.injective
    rw [h1, h2, Fintype.card_fin]; omega
  have cN : Fintype.card (Fin (D + 1)) = Fintype.card ({i // i ≠ j0} ⊕ (Σ j, Fin (a j)) ⊕ X) := by
    have h1 : Fintype.card {i // i ≠ j0} = Fintype.card J - 1 := by simp
    have h2 : Fintype.card (Σ j, Fin (a j + 1)) = Fintype.card (Σ j, Fin (a j)) + Fintype.card J := by
      simp [Fintype.card_sigma, Finset.sum_add_distrib]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, h1]; omega
  let e := Fintype.equivOfCardEq cN
  have cls : ∀ {f : Basic E H → ℝ}, Reg E H f → f ∈ PT4.Jc.CD (Basic E H) := fun h => PT4.Jc.expl_cd (.reg h)
  refine ⟨ν, inferInstance, Basic E H, Homeomorph.refl _, F', ⟨E, H, rfl⟩, fun i => Reg.coord i, ⟨fr, fun y => ⟨fun j => faceList_iff.2 (K' y j), _, MarkedFacets.Marked.EveryDimension.forms_iff.2 (P y)⟩⟩,
    (contractible_iff ne fun y j => faceList_iff.2 (K' y j)).2 ?_, fun y => ⟨T y, fun _ _ => 1, fun j u => ⟨one_pos, by rw [one_smul]; exact TF y j u⟩⟩⟩
  rw [PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _), PT4.Jf.csG_eq (PT4.Jc.basic_dn _ _)]
  refine ⟨l, b, fun j i => cls (lr j i), P, hb, fun y k => R0 j0 X (fun j => l j y) (F' y) b (e k), fun j _ => Matrix.of fun k n => K0 (a := a) j0 X j (e k) n, fun k i => ?_, fun y => ?_, fun y k => ?_,
    fun y j n => frame_K0 J2 e j n, fun j => Matrix.of fun k n => K0 (a := a) j0 X j (e k) n, fun j _ => Matrix.of fun k n => K0 (a := a) j0 X j (e k) n, fun j x n => ?_, fun _ => K0_in j0 e, fun _ _ => rfl, fun _ _ => rfl⟩
  · have M : ∀ j n i, (fun y => mXD (fun j => l j y) (F' y) b j n i) ∈ PT4.Jc.CD (Basic E H) := fun j n i =>
      mXD_cls (PT4.Jf.cd_cls _) J2 (fun j u i => cls (fr j u i)) (fun j i => cls (lr j i)) P b j n i
    have M0 : ∀ x i, (fun y : Basic E H => R0 j0 X (fun j => l j y) (F' y) b x i) ∈ PT4.Jc.CD (Basic E H) := by
      rintro (p | p | p) i
      · exact M p.1 0 i
      · exact M p.1 p.2.succ i
      show (fun _ : Basic E H => (Pi.single p.1 1 : EV (D + 2)) i) ∈ PT4.Jc.CD (Basic E H)
      by_cases h : i = p.1
      · subst h; simp only [Pi.single_eq_same]; exact cls PT4.Fa.Reg.one
      · simp only [Pi.single_eq_of_ne h]; exact cls PT4.Fa.Reg.zero
    exact M0 (e k) i
  · exact (R0_li J2 (P y) (K' y) hb dis (fY y) hX).comp e e.injective
  · have M0 : ∀ x, sgD (fun j => l j y) ⬝ᵥ R0 j0 X (fun j => l j y) (F' y) b x = 0 := by
      rintro (p | p | p)
      · exact mXD_sg J2 (P y) b p.1 0
      · exact mXD_sg J2 (P y) b p.1 p.2.succ
      · show (∑ j, l j y) ⬝ᵥ (Pi.single p.1 1 : EV (D + 2)) = 0
        rw [dotProduct_single, mul_one, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ => lX y j p.1 p.2
    exact M0 (e k)
  · exact (PT4.Jc.cdt_cls (Basic E H)).con _ (K0_alg j0 X j (e x) n)

end MarkedFacets.Marked.FacesEveryDimension
