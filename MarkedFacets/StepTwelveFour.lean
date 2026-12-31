/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StepTwelve

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12, the case d = 4: corners and vertex flags

Theorems E, F and G (the names in `Challenge.lean`) use corners, and Theorem H uses vertex flags. This file proves that the conditions are the same, for all families of systems, realized or not. The printed words, the hand proof and the fidelity statement of each theorem are in its comment.
No published theorem is a hypothesis, and Theorems E, F, G and H are not used.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `corner_is_vertex_flag`, `corners_iff_vertex_flags`, `pairs_iff_vertex_flags` and their forms for continuous maps are WEAKER than the paragraph on d = 4: each has a part of it.
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MarkedFacets.Marked.StepTwelve

open PT4.Jc (FunCls)
open PT4.Jl (cls_sub cls_one cls_zero)
open PT4.Jk (KCls bc)
open MarkedFacets.Challenge (IsSemialgebraic SemialgebraicFunctions SemialgebraicHomotopies ContinuousFunctions IsTwoFace IsEdge IsCorner cornerFrame IsJointFrameMap IsPairFrameMap MatrixHomotopicToOneConstant)
open MarkedFacets.Marked.EveryDimension

section corners

/-- **A corner is a vertex flag.** Printed (Section 12.1): "For d = 4 a corner (a; b, c', d') is the vertex flag a, b, c', d' for the flag a < ab < A < F_j, so these are the definitions of Section [the frames for d = 4]."
Hand proof. Let Z₁ and Z₂ be the two 2-faces at the edge ab. The sum of a form of Z₁ and a form of Z₂ is a form of Z₁ ∩ Z₂, and this set is {a, b}, because ab is an edge and Z₁, Z₂ are the only 2-faces that contain it. So {a}, {a, b}, Z₁, F_j are faces, and each is a proper part of the next one. If d' were in Z₁, then d' would be b or c'.
Fidelity: the same words, for the definition of a corner in `Challenge.lean`; `A` is `Z₁`. -/
theorem corner_is_vertex_flag {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} (h : IsFacetList 4 L g) {a b c d : A} (k : IsCorner L a b c d) : IsVertexFlag L ![a, b, c, d] := by
  obtain ⟨ab, ac, ad, bc, bd, cd, Z₁, Z₂, h1, h2, ⟨a1, b1, c1⟩, ⟨a2, b2, d2⟩, u, e1, e2⟩ := k
  have hi : ({a, b} : Set A) = Z₁ ∩ Z₂ := by
    ext w
    constructor
    · rintro (rfl | rfl); exacts [⟨a1, a2⟩, ⟨b1, b2⟩]
    · rintro ⟨w1, w2⟩
      exact ab.2 w fun Z hZ ha hb => by rcases u Z hZ ha hb with rfl | rfl <;> assumption
  have hf : ({a, b} : Set A) ∈ L := by
    obtain ⟨p, p1, p2⟩ := (h.faces _).1 h1.1
    obtain ⟨q, q1, q2⟩ := (h.faces _).1 h2.1
    refine (h.faces _).2 ⟨p + q, fun v hv => ?_, fun v hv => ?_⟩
    · rw [hi] at hv; rw [add_dotProduct, p1 v hv.1, q1 v hv.2, add_zero]
    · rw [hi] at hv; rw [add_dotProduct]
      by_cases v1 : v ∈ Z₁
      · rw [p1 v v1, zero_add]; exact q2 v fun v2 => hv ⟨v1, v2⟩
      · by_cases v2 : v ∈ Z₂
        · rw [q1 v v2, add_zero]; exact p2 v v1
        · exact add_pos (p2 v v1) (q2 v v2)
  have hd : d ∉ Z₁ := fun hd => by rcases e1 d ad hd with q | q; exacts [bd q.symm, cd q.symm]
  have hc : c ∉ ({a, b} : Set A) := by rintro (q | q); exacts [ac.1 q.symm, bc q.symm]
  have hb : b ∉ ({a} : Set A) := fun q => ab.1 q.symm
  have s1 : ({a} : Set A) ⊂ {a, b} := ⟨fun x hx => Or.inl hx, fun q => hb (q (Or.inr rfl))⟩
  have s2 : ({a, b} : Set A) ⊂ Z₁ := ⟨by rw [hi]; exact Set.inter_subset_left, fun q => hc (q c1)⟩
  have s3 : Z₁ ⊂ Set.univ := ⟨Set.subset_univ _, fun q => hd (q (Set.mem_univ d))⟩
  have un : Set.univ ∈ L := (h.faces _).2 (by
    obtain ⟨n, n1⟩ : ∃ n : Fin 5 → ℝ, ∀ v, n ⬝ᵥ g v = 0 := ⟨0, fun v => zero_dotProduct _⟩
    exact ⟨n, fun v _ => n1 v, fun v hv => absurd (Set.mem_univ v) hv⟩)
  refine ⟨![{a}, {a, b}, Z₁, Set.univ], fun i => ?_, fun i k ik => ?_, fun i hi => ?_, fun i => ?_, fun i k ik => ?_⟩
  · fin_cases i; exacts [h.vertices a, hf, h1.1, un]
  · fin_cases i <;> fin_cases k <;> first | exact absurd ik (by decide) | exact s1 | exact s1.trans s2 | exact (s1.trans s2).trans s3 | exact s2 | exact s2.trans s3 | exact s3
  · fin_cases i <;> first | exact absurd hi (by decide) | rfl
  · fin_cases i; exacts [rfl, Or.inr rfl, c1, Set.mem_univ d]
  · fin_cases i <;> fin_cases k <;> first | exact absurd ik (by decide) | exact hb | exact hc | exact hd

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {j0 : J}

/-- The frame of a corner is the frame of its vertex flag. -/
theorem corner_frame (l : J → Fin 5 → ℝ) (F : ∀ j, V j → Fin 5 → ℝ) (a b c d : ∀ j, V j) (j : J) : Challenge.frame l F a b c d j = frame (d := 4) l F (fun j => ![a j, b j, c j, d j]) j := by
  funext i; fin_cases i <;> rfl

/-- A system of facets in the words of `Challenge.lean` is a system for d = 4. Hand proof: the conditions are the same one by one. -/
theorem sys_four {F : ∀ j, V j → Fin 5 → ℝ} (h : Challenge.IsSystem L F) : IsSystem 4 L F := ⟨fun j => ⟨(h.1 j).rank, (h.1 j).pointed, (h.1 j).vertices, (h.1 j).faces⟩, h.2⟩

/-- The joint frame map of the corners is a joint frame map of vertex flags. A step. -/
theorem corner_choice {S : Type} [Nonempty S] {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} (sys : ∀ y, Challenge.IsSystem L (F y)) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap C L F j0 A) :
    ∃ l v, IsChoice (d := 4) C L F l v ∧ IsFrameMap (d := 4) F l v j0 A := by
  obtain ⟨l, a, b, c, d, ch, h⟩ := hA
  refine ⟨l, fun j => ![a j, b j, c j, d j], ⟨ch.1, ch.2.1, fun j => corner_is_vertex_flag ((sys_four (sys (Classical.arbitrary S))).1 j) (ch.2.2 j)⟩, fun y j n => ?_⟩
  have := h y j n
  simp only [corner_frame] at this; exact this

/-- The two forms of "homotopic to one constant" are the same. Hand proof: the same homotopy serves; only the order of the conditions differs. -/
theorem null_four {S : Type} {G : Set (I × S → ℝ)} {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} : Challenge.HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G A := by
  constructor
  · rintro ⟨K, H, a, b, c, d, e, f⟩; exact ⟨K, H, a, fun x => ⟨fun j => b j x, c x, d x⟩, e, f⟩
  · rintro ⟨K, H, a, b, e, f⟩; exact ⟨K, H, a, fun j x => (b x).1 j, fun x => (b x).2.1, fun x => (b x).2.2, e, f⟩

/-- Corners and vertex flags, for a class of functions. Hand proof and fidelity: see `corners_iff_vertex_flags`. -/
theorem corners_of_class {S : Type} {G : Set (I × S → ℝ)} (hG : KCls G) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ bc G) (sys : ∀ y, Challenge.IsSystem L (F y)) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (bc G) L F j0 A)
    {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (bc G) L F l v) {A' : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v j0 A') : Challenge.HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G A' := by
  rw [null_four]
  rcases isEmpty_or_nonempty S with h | h
  · exact ⟨fun _ => null_empty hG.cls _, fun _ => null_empty hG.cls _⟩
  · obtain ⟨l', v', c', h'⟩ := corner_choice sys hA
    exact forms_and_flags_of_class 4 le_rfl hG J2 tF (fun y => sys_four (sys y)) c' c h' hA'

/-- **The case d = 4, tame maps** (the condition of Theorems E and G (b)). Printed (Section 12.1): "For d = 4 a corner (a; b, c', d') is the vertex flag a, b, c', d' for the flag a < ab < A < F_j, so these are the definitions of Section [the frames for d = 4]". The statement says it for the maps: the joint frame map of corners is null if and only if the joint frame map of vertex flags is null.
Hand proof. By `corner_is_vertex_flag` each corner is a vertex flag, and the four vectors of the corner are the vectors of this flag. So the joint frame map of the corners is the joint frame map of one choice of vertex flags. By Step 12.a (`choices_do_not_matter`) any two choices of the forms and vertex flags give null maps together; there the change of frames is triangular up to constant signs, by (F1) and (F2).
Fidelity. `S` is any semialgebraic set and `F` any tame family of systems of facets of 4-polytopes, realized or not, regular or not. `A` is a joint frame map for any tame forms and corners in the words of Theorems E and G (`IsJointFrameMap`), `A'` for any other tame forms and any vertex flags in the words of Theorem H. The two forms of "homotopic to one constant" are those of the two statement files. -/
theorem corners_iff_vertex_flags {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y))
    {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (SemialgebraicFunctions S) L F j0 A) {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A' : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v j0 A') :
    Challenge.HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A' := by
  obtain ⟨hG, e⟩ := sa_kcls hS
  rw [← e] at tF hA c
  exact corners_of_class hG J2 tF sys hA c hA'

/-- **The case d = 4, continuous maps** (the condition of Theorems E and G (a)). Printed, hand proof: as for `corners_iff_vertex_flags`. Fidelity: the same statement with continuous forms and continuous homotopies, over any space `S`, compact or not. -/
theorem corners_iff_vertex_flags_continuous {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y))
    {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (ContinuousFunctions S) L F l v) {A' : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v j0 A') :
    Challenge.HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A' := by
  obtain ⟨hG, e⟩ := ct_kcls S
  have e' : bc {f : I × S → ℝ | Continuous f} = ContinuousFunctions S := e
  rw [← e'] at tF hA c
  exact corners_of_class hG J2 tF sys hA c hA'

end corners

/-! ### Two facets: `GL_3(ℝ)` and `W_2` -/

section pairs

variable {D : ℕ}

/-- The matrix `(-1) ⊕ N`. -/
def blk (N : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons (-1) fun _ => 0) fun i => Fin.cons 0 (N i))

/-- An entry of (-1) ⊕ N. Hand proof: the definition. -/
theorem blk00 (N : Matrix (Fin D) (Fin D) ℝ) : blk N 0 0 = -1 := rfl
/-- An entry of (-1) ⊕ N. Hand proof: the definition. -/
theorem blk0s (N : Matrix (Fin D) (Fin D) ℝ) (k : Fin D) : blk N 0 k.succ = 0 := rfl
/-- An entry of (-1) ⊕ N. Hand proof: the definition. -/
theorem blks0 (N : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) : blk N i.succ 0 = 0 := rfl
/-- An entry of (-1) ⊕ N. Hand proof: the definition. -/
theorem blkss (N : Matrix (Fin D) (Fin D) ℝ) (i k : Fin D) : blk N i.succ k.succ = N i k := rfl

/-- det((-1) ⊕ N) = -det N. Hand proof: expand along the first row. -/
theorem blk_det (N : Matrix (Fin D) (Fin D) ℝ) : (blk N).det = -N.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by rw [blk0s, mul_zero, zero_mul], add_zero, blk00]
  have : (blk N).submatrix Fin.succ (Fin.succAbove 0) = N := by ext i k; rw [submatrix_apply, Fin.zero_succAbove]; exact blkss N i k
  rw [this]; simp

/-- the length of the first column -/
noncomputable def rr (Q : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : ℝ := Real.sqrt (Q 0 0 * Q 0 0 + ∑ i : Fin D, Q i.succ 0 * Q i.succ 0)

/-- the coefficient of the first column in the column `k + 1` -/
noncomputable def cf (Q : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (k : Fin D) : ℝ := -((rr Q)⁻¹ * Q 0 k.succ) + (rr Q)⁻¹ * (rr Q - Q 0 0)⁻¹ * ∑ i : Fin D, Q i.succ 0 * Q i.succ k.succ

/-- the last columns, projected along the first column -/
noncomputable def pj (Q : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i k => Q i.succ k.succ - cf Q k * Q i.succ 0

/-- If the first column is not t e_0 with t ≥ 0, then its length is positive and larger than its first entry. Hand proof: the length is ≥ the first entry, with equality only if the other entries are 0 and the first one is ≥ 0. -/
theorem rr_pos {Q : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (h : ¬ ((∀ i : Fin D, Q i.succ 0 = 0) ∧ 0 ≤ Q 0 0)) : 0 < Q 0 0 * Q 0 0 + (∑ i : Fin D, Q i.succ 0 * Q i.succ 0) ∧ 0 < rr Q ∧ 0 < rr Q - Q 0 0 ∧ rr Q * rr Q = Q 0 0 * Q 0 0 + ∑ i : Fin D, Q i.succ 0 * Q i.succ 0 := by
  have s0 : 0 ≤ ∑ i : Fin D, Q i.succ 0 * Q i.succ 0 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have r0 : 0 ≤ rr Q := Real.sqrt_nonneg _
  have rs : rr Q * rr Q = Q 0 0 * Q 0 0 + ∑ i : Fin D, Q i.succ 0 * Q i.succ 0 := Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) s0)
  have d0 : 0 < rr Q - Q 0 0 := by
    by_contra q
    have q' : rr Q ≤ Q 0 0 := by linarith
    refine h ⟨fun i => ?_, r0.trans q'⟩
    have : ∑ i : Fin D, Q i.succ 0 * Q i.succ 0 = 0 := le_antisymm (by nlinarith) s0
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ _))
  have r1 : 0 < rr Q := lt_of_le_of_ne r0 fun q => by
    rw [← q] at d0 rs
    have := mul_self_nonneg (Q 0 0)
    have h0 : Q 0 0 * Q 0 0 = 0 := by linarith
    have := mul_self_eq_zero.1 h0
    linarith
  exact ⟨rs ▸ mul_pos r1 r1, r1, d0, rs⟩

/-- The projected columns are independent. Hand proof: a relation between them with coefficients u_k gives a relation between the columns of Q with the coefficient -Σ c_k u_k at the first column, because the kernel of the projection is the line of this column. -/
theorem pj_det {Q : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hQ : Q.det ≠ 0) (h : ¬ ((∀ i : Fin D, Q i.succ 0 = 0) ∧ 0 ≤ Q 0 0)) : (pj Q).det ≠ 0 := by
  obtain ⟨-, r1, d0, rs⟩ := rr_pos h
  intro z
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
  let c : ℝ := ∑ k, cf Q k * u k
  have e1 : ∀ i : Fin D, ∑ k, Q i.succ k.succ * u k = c * Q i.succ 0 := fun i => by
    have h1 : ∑ k, (Q i.succ k.succ - cf Q k * Q i.succ 0) * u k = 0 := congrFun hu i
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    rw [sub_eq_zero.1 h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : c = -((rr Q)⁻¹ * ∑ k, Q 0 k.succ * u k) + (rr Q)⁻¹ * (rr Q - Q 0 0)⁻¹ * ∑ i : Fin D, Q i.succ 0 * (c * Q i.succ 0) := by
    have : ∑ i : Fin D, Q i.succ 0 * (c * Q i.succ 0) = ∑ k, (∑ i : Fin D, Q i.succ 0 * Q i.succ k.succ) * u k := by
      simp only [← e1, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold cf; ring
  have e3 : ∑ i : Fin D, Q i.succ 0 * (c * Q i.succ 0) = c * ((rr Q - Q 0 0) * (rr Q + Q 0 0)) := by
    rw [show (rr Q - Q 0 0) * (rr Q + Q 0 0) = ∑ i : Fin D, Q i.succ 0 * Q i.succ 0 by linear_combination rs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : ∑ k, Q 0 k.succ * u k = c * Q 0 0 := by
    rw [e3] at e2
    have a := r1.ne'
    have b := d0.ne'
    field_simp at e2
    linear_combination e2
  apply hQ
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-c) u, fun q => u0 (funext fun k => congrFun q k.succ), funext fun i => ?_⟩
  show ∑ k, Q i k * (Fin.cons (-c) u : Fin (D + 1) → ℝ) k = 0
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [e4]; ring
  · rw [e1]; ring

/-- The entries of the projection are in the class of functions. Hand proof: they come from the entries by sums, products, a root of a positive function and inverses of functions without zeros. -/
theorem pj_cls {X : Type} {C : Set (X → ℝ)} (hC : FunCls C) {Q : X → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hQ : ∀ a b, (fun x => Q x a b) ∈ C) (h : ∀ x, ¬ ((∀ i : Fin D, Q x i.succ 0 = 0) ∧ 0 ≤ Q x 0 0)) (i k : Fin D) : (fun x => pj (Q x) i k) ∈ C := by
  have cr : (fun x => rr (Q x)) ∈ C := hC.sqrt _ (hC.add _ (hC.mul _ (hQ 0 0) _ (hQ 0 0)) _ (cls_sum hC _ fun i _ => hC.mul _ (hQ i.succ 0) _ (hQ i.succ 0))) fun x => (rr_pos (h x)).1
  have ci := hC.inv _ cr fun x => (rr_pos (h x)).2.1.ne'
  have cd := hC.inv _ (cls_sub hC cr (hQ 0 0)) fun x => (rr_pos (h x)).2.2.1.ne'
  have cn : ∀ {f : X → ℝ}, f ∈ C → (fun x => -f x) ∈ C := fun {f} hf => by
    have := cls_sub hC (cls_zero hC) hf
    simpa only [zero_sub] using this
  have cc : (fun x => cf (Q x) k) ∈ C := hC.add _ (cn (hC.mul _ ci _ (hQ 0 k.succ))) _ (hC.mul _ (hC.mul _ ci _ cd) _ (cls_sum hC _ fun i _ => hC.mul _ (hQ i.succ 0) _ (hQ i.succ k.succ)))
  exact cls_sub hC (hQ _ _) (hC.mul _ cc _ (hQ _ _))

/-- The projection of (-1) ⊕ N is N. Hand proof: the first column is 0 in the last rows. -/
theorem pj_blk (N : Matrix (Fin D) (Fin D) ℝ) : pj (blk N) = N := by
  ext i k; show blk N i.succ k.succ - _ * blk N i.succ 0 = _; rw [blks0, mul_zero, sub_zero, blkss]

/-- `W_2` and `GL_D(ℝ)`: the list `(1, (-1) ⊕ M)` is null in `W_2` if and only if `M` is null in `GL_D(ℝ)`. A step of `pairs_iff_vertex_flags`. -/
theorem blk_null {S : Type} {G : Set (I × S → ℝ)} (hG : FunCls G) {M : S → Matrix (Fin D) (Fin D) ℝ} {A : Fin 2 → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (a0 : ∀ y, A 0 y = 1) (a1 : ∀ y, A 1 y = blk (M y)) :
    (∃ (K : Matrix (Fin D) (Fin D) ℝ) (H : I × S → Matrix (Fin D) (Fin D) ℝ), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y) ↔ HomotopicToOneConstant 0 G A := by
  constructor
  · rintro ⟨K, H, h1, h2, h3, h4⟩
    refine ⟨![1, blk K], ![fun _ => 1, fun x => blk (H x)], fun j a b => ?_, fun x => ⟨fun j => ?_, rfl, fun i j ij t t0 q => ?_⟩, fun j y => ?_, fun j y => ?_⟩
    · fin_cases j
      · refine hG.con ((1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) a b) ?_
        rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]
      · show (fun x => blk (H x) a b) ∈ G
        refine Fin.cases (Fin.cases ?_ (fun b => ?_) b) (fun a => Fin.cases ?_ (fun b => ?_) b) a
        exacts [hG.con _ isAlgebraic_one.neg, cls_zero hG, cls_zero hG, h1 a b]
    · fin_cases j
      · show (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ).det ≠ 0; rw [det_one]; exact one_ne_zero
      · show (blk (H x)).det ≠ 0; rw [blk_det]; exact neg_ne_zero.2 (h2 x)
    · have q0 := congrFun q 0
      fin_cases i <;> fin_cases j
      · exact ij rfl
      · have : (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) 0 0 = t * -1 := q0
        rw [one_apply_eq] at this; linarith
      · have : (-1 : ℝ) = t * (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) 0 0 := q0
        rw [one_apply_eq] at this; linarith
      · exact ij rfl
    · fin_cases j; exacts [rfl, congrArg blk (h3 y)]
    · fin_cases j; exacts [(a0 y).symm, (congrArg blk (h4 y)).trans (a1 y).symm]
  · rintro ⟨K, H, h1, h2, h3, h4⟩
    have ok : ∀ x, ¬ ((∀ i : Fin D, H 1 x i.succ 0 = 0) ∧ 0 ≤ H 1 x 0 0) := fun x => by
      rintro ⟨z, p⟩
      rcases p.eq_or_lt with p | p
      · refine (h2 x).1 1 (det_eq_zero_of_column_eq_zero 0 fun i => ?_)
        exact Fin.cases p.symm z i
      · refine (h2 x).2.2 1 0 (by decide) _ p (funext fun i => ?_)
        have e : H 0 x = 1 := (h2 x).2.1
        show H 1 x i 0 = H 1 x 0 0 * H 0 x i 0
        rw [e]
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [one_apply_eq, mul_one]
        · rw [z, one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    exact ⟨pj (K 1), fun x => pj (H 1 x), pj_cls hG (h1 1) ok, fun x => pj_det ((h2 x).1 1) (ok x), fun y => congrArg pj (h3 1 y), fun y => (congrArg pj ((h4 1 y).trans (a1 y))).trans (pj_blk _)⟩

variable {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- The joint frame map of two facets is `(1, (-1) ⊕ M)`. A step of `pairs_iff_vertex_flags`. -/
theorem pair_joint {S : Type} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap C L F M) : ∃ A, IsJointFrameMap C L F 0 A ∧ (∀ y, A 0 y = 1) ∧ ∀ y, A 1 y = blk (M y) := by
  obtain ⟨l, a, b, c, d, ch, h⟩ := hM
  refine ⟨![fun _ => 1, fun y => blk (M y)], ⟨l, a, b, c, d, ch, fun y j n => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  fin_cases j
  · show _ = ∑ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) i n • _
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  · show _ = ∑ i, blk (M y) i n • _
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun n => ?_) n
    · rw [Finset.sum_eq_zero fun i _ => by rw [blks0, zero_smul], add_zero, blk00]
      show Challenge.facetMean _ _ 1 - Challenge.centre _ _ = (-1 : ℝ) • (Challenge.facetMean _ _ 0 - Challenge.centre _ _)
      unfold Challenge.centre
      rw [Fin.sum_univ_two, Fintype.card_fin]
      funext t
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
    · rw [blk0s, zero_smul, zero_add]; exact h y n

/-- Two facets, for a class of functions. Hand proof and fidelity: see `pairs_iff_vertex_flags`. -/
theorem pairs_of_class {S : Type} {G : Set (I × S → ℝ)} (hG : KCls G) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ bc G) (sys : ∀ y, Challenge.IsSystem L (F y)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (bc G) L F M)
    {l : Fin 2 → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (bc G) L F l v) {A' : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v 0 A') : MatrixHomotopicToOneConstant G M ↔ HomotopicToOneConstant 0 G A' := by
  obtain ⟨A, h, a0, a1⟩ := pair_joint hM
  exact (blk_null hG.cls a0 a1).trans (null_four.symm.trans (corners_of_class hG (by simp) tF sys h c hA'))

/-- **The case d = 4 with two facets, tame maps** (the condition of Theorem F). Printed (Section 12.6, the proof of Theorem F): "by (8.2) A_2 = (-1) ⊕ M. If a semialgebraic homotopy M^t in GL_3(ℝ) joins M to one constant, then (1,(-1) ⊕ M^t) is a semialgebraic homotopy in W_2 from Ω to one constant. Conversely, let (1,B^t) be a semialgebraic homotopy in W_2 from Ω to one constant. With the map γ of Section 8.2, γ(B^t) is a semialgebraic homotopy in GL_3(ℝ) from M to one constant."
Hand proof. For m = 2 the point p is the middle of c_1 and c_2, so c_2 - p = -(c_1 - p), and the joint frame map is (1, (-1) ⊕ M). A homotopy of M in GL_3 gives the homotopy (1, (-1) ⊕ H) in W_2. Conversely let (1, B) be a homotopy in W_2. The first column h of B is never a multiple t e_0 with t ≥ 0. Project the other columns to the last three coordinates along h, with the linear map z ↦ z' - c(z) h', c(z) = -z_0/|h| + (h'·z')/(|h|(|h| - h_0)). Its kernel is the line of h, so the projected columns are independent, and for h = -e_0 it only drops the coordinate 0. So this is a homotopy in GL_3 from a constant to M. Then use `corners_iff_vertex_flags`.
Fidelity. `M` is the frame map of the pair in the words of Theorem F, for any tame forms and corners; `A'` is the joint frame map in the words of Theorem H, for any other tame forms and any vertex flags, with the first facet `0`. `S` is any semialgebraic set and `F` any tame family of systems of two facets, realized or not. -/
theorem pairs_iff_vertex_flags {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (SemialgebraicFunctions S) L F M)
    {l : Fin 2 → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A' : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v 0 A') :
    MatrixHomotopicToOneConstant (SemialgebraicHomotopies S) M ↔ HomotopicToOneConstant 0 (SemialgebraicHomotopies S) A' := by
  obtain ⟨hG, e⟩ := sa_kcls hS
  rw [← e] at tF hM c
  exact pairs_of_class hG tF sys hM c hA'

/-- **The case d = 4 with two facets, continuous maps** (the condition of the last sentence of Theorem F). Printed, hand proof: as for `pairs_iff_vertex_flags`. Fidelity: the same with continuous forms and homotopies, over any space `S`. -/
theorem pairs_iff_vertex_flags_continuous {S : Type} [TopologicalSpace S] {F : S → ∀ j, V j → Fin 5 → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S) (sys : ∀ y, Challenge.IsSystem L (F y)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : IsPairFrameMap (ContinuousFunctions S) L F M)
    {l : Fin 2 → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (ContinuousFunctions S) L F l v) {A' : Fin 2 → S → Matrix (Fin 4) (Fin 4) ℝ} (hA' : IsFrameMap (d := 4) F l v 0 A') :
    MatrixHomotopicToOneConstant (ContinuousFunctions (I × S)) M ↔ HomotopicToOneConstant 0 (ContinuousFunctions (I × S)) A' := by
  obtain ⟨hG, e⟩ := ct_kcls S
  have e' : bc {f : I × S → ℝ | Continuous f} = ContinuousFunctions S := e
  rw [← e'] at tF hM c
  exact pairs_of_class hG tF sys hM c hA'

end pairs

end MarkedFacets.Marked.StepTwelve
