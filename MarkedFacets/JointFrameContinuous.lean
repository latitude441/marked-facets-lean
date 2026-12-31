/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointEveryDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Sections 1.5 and 12.1: the joint frame map is continuous, in every dimension

PRINTED (Section 12.1): "So Ω = (A_1,…,A_m) is a map into the space W_m of the lists (B_1,…,B_m) of invertible d × d matrices with B_1 = 1 such that for i ≠ j the first column of B_i is not a positive multiple of the first column of B_j. This is the joint frame map." PRINTED (Section 1.5): "So the joint frame map Ω : S → W_m now has lists of invertible d × d matrices as values." A map between spaces is continuous here, and a tame map is continuous and semialgebraic.

HAND PROOF. Call a class of real functions on S good if it has the algebraic constants and is closed under sums, products, the inverse of a function without zeros, and square roots (`FunCls`). The continuous functions are a good class (`cls_continuous`), and so are the continuous semialgebraic functions (`cd_cls`). Finite sums and products stay in a good class (`cls_sum`, `cls_prod`), so determinants (`cls_det`) and the entries of the inverse of an invertible matrix (`cls_inv`, the formula with the adjugate) do.
Coefficients (`cls_coeff`). Let w = Σ_i c_i B_i with independent vectors B_i, all coordinates in the class. The Gram matrix G = (B_i · B_k) is invertible, because G t = 0 gives |Σ t_k B_k|² = 0. From G c = (B_i · w)_i we get c = G⁻¹ (B_i · w)_i, so the c_i are in the class.
Frames (`cls_frame`). The vectors of F_y are scaled to σ = 1, where σ is the sum of the forms; σ has no zero on them, because m ≥ 2. The mean c_j of a facet, the mean p of the c_j, and so the vectors c_j - p and v_i - v_0 of the frame M_j have coordinates in the class.
The frame map (`frame_map_class`). The frame M_1 is independent: if a combination with coefficients t of its vectors is 0 at y, then t can be added to a column of A_1(y), against the uniqueness in `joint_frame_map_exists`. Each vector of M_j is the combination of the vectors of M_1 with the coefficients in one column of A_j. By `cls_coeff` all entries of A_j are in the class.
The theorem: existence, uniqueness and the values in W_m are `joint_frame_map_exists`; the entries are continuous by `frame_map_class` for the class of the continuous functions, and a map into a subspace of a finite product of matrix spaces is continuous if its entries are. For semialgebraic forms take the class of the continuous semialgebraic functions.

FIDELITY. The data are those of `joint_frame_map_exists`: S a non-empty basic semialgebraic set (closed or not, compact or not), F a regular family of m ≥ 2 marked facets of dimension d - 1 ≥ 0 (d is any number ≥ 1; the print of this passage has d ≥ 4, so the theorem covers more), `IsChoice C L F l v` a choice of the forms l_j with coefficients in the class C and of one vertex flag v_j for each facet. The target {B // InW j0 B} is the space W_m with its topology as a subspace; j0 is the facet with the number 1.
The second clause is for each choice of continuous forms, so it does not depend on the choice made in the paper; the third clause gives the semialgebraic entries, as the print uses Ω as a tame map. The first clause says that a semialgebraic choice exists. Clean: only the three standard axioms, no cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `joint_frame_map_continuous` STRONGER than Section 1.5: a semialgebraic choice exists, the map is unique, d is any number ≥ 1 and the reference facet is any facet. WEAKER than Section 12.1: there the family is tame and S is any semialgebraic set; here the family is regular and S is basic. The file `TameFrameMap` has the tame families.
* `frame_map_class` STRONGER than Section 1.5: for each class of functions with the closure properties. WEAKER than Section 12.1 for the same reason.
* That "null-homotopic" does not depend on the choices is not in these theorems.

Reader, against the printed text: `joint_frame_map_continuous` WEAKER: only regular families over basic sets; Section 12.1 has tame families. `tame_joint_frame_map` has the rest. `frame_map_class` WEAKER: only regular families over basic sets. `frame_map_of_class` has the rest.
-/

open Module Matrix

namespace MarkedFacets.Marked.EveryDimension

open MarkedFacets.Challenge (IsBasic IsRegularOn SemialgebraicFunctions)
open PT4.Ari (Basic)
open PT4.Jc (FunCls)

section classes
variable {X : Type} {C : Set (X → ℝ)}

/-- Finite sums stay in the class. A step. -/
theorem cls_sum (h : FunCls C) {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, f i ∈ C) : (fun x => ∑ i ∈ s, f i x) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.con 0 isAlgebraic_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact h.add _ (hf i (Finset.mem_insert_self _ _)) _ (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Finite products stay in the class. A step. -/
theorem cls_prod (h : FunCls C) {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, f i ∈ C) : (fun x => ∏ i ∈ s, f i x) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.con 1 isAlgebraic_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact h.mul _ (hf i (Finset.mem_insert_self _ _)) _ (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The determinant of a matrix with entries in the class is in the class. A step. -/
theorem cls_det (h : FunCls C) {n : ℕ} {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a b, (fun x => M x a b) ∈ C) : (fun x => (M x).det) ∈ C := by
  simp only [Matrix.det_apply']
  exact cls_sum h _ fun τ _ => h.mul _ (h.con _ (isAlgebraic_intCast _)) _ (cls_prod h _ fun i _ => hM _ _)

/-- The inverse of an invertible matrix with entries in the class has entries in the class. A step. -/
theorem cls_inv (h : FunCls C) {n : ℕ} {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a b, (fun x => M x a b) ∈ C) (nz : ∀ x, (M x).det ≠ 0) (a b : Fin n) : (fun x => (M x)⁻¹ a b) ∈ C := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine h.mul _ (h.inv _ (cls_det h hM) nz) _ (cls_det h fun i k => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs with q
  · exact h.con _ (by rw [Pi.single_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  · exact hM i k

/-- **Gram matrices.** If `w = B a` for lists of vectors with coordinates in the class and the columns of `B` are independent, the coefficients `a` are in the class. A step. -/
theorem cls_coeff (h : FunCls C) {n N : ℕ} {B : X → Fin n → Fin N → ℝ} (hB : ∀ i a, (fun x => B x i a) ∈ C) (li : ∀ x, LinearIndependent ℝ (B x)) {w : X → Fin N → ℝ} (hw : ∀ a, (fun x => w x a) ∈ C)
    {c : X → Fin n → ℝ} (e : ∀ x, w x = ∑ i, c x i • B x i) (i : Fin n) : (fun x => c x i) ∈ C := by
  have dot : ∀ {u v : X → Fin N → ℝ}, (∀ a, (fun x => u x a) ∈ C) → (∀ a, (fun x => v x a) ∈ C) → (fun x => u x ⬝ᵥ v x) ∈ C := fun hu hv => cls_sum h _ fun a _ => h.mul _ (hu a) _ (hv a)
  let G : X → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i k => B x i ⬝ᵥ B x k
  have Gi : ∀ x, Function.Injective (G x).mulVec := fun x => by
    refine (injective_iff_map_eq_zero (G x).mulVecLin).2 fun t ht => ?_
    have h1 : ∀ i, B x i ⬝ᵥ ∑ k, t k • B x k = 0 := fun i => by
      have := congrFun ht i
      rw [dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
      simpa [Matrix.mulVec, dotProduct, G, mul_comm] using this
    have h2 : (∑ k, t k • B x k) ⬝ᵥ (∑ k, t k • B x k) = 0 := by
      conv_lhs => rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, h1, smul_zero]
    exact funext fun k => Fintype.linearIndependent_iff.1 (li x) t (dotProduct_self_eq_zero.1 h2) k
  have nz : ∀ x, (G x).det ≠ 0 := fun x => ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 (Gi x))).ne_zero
  have cv : ∀ x, c x = (G x)⁻¹.mulVec fun i => B x i ⬝ᵥ w x := fun x => by
    have : (G x).mulVec (c x) = fun i => B x i ⬝ᵥ w x := funext fun i => by
      rw [e x, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, G, mul_comm]
    rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (nz x)), Matrix.one_mulVec]
  have : (fun x => c x i) = fun x => ∑ k, (G x)⁻¹ i k * (B x k ⬝ᵥ w x) := funext fun x => by
    rw [congrFun (cv x) i]; rfl
  rw [this]
  exact cls_sum h _ fun k _ => h.mul _ (cls_inv h (fun a b => dot (hB a) (hB b)) nz i k) _ (dot (hB k) hw)

/-- The continuous functions are such a class. A step. -/
theorem cls_continuous (X : Type) [TopologicalSpace X] : FunCls {f : X → ℝ | Continuous f} :=
  ⟨fun _ _ => continuous_const, fun _ h _ h' => h.add h', fun _ h _ h' => h.mul h', fun _ h nz => h.inv₀ nz, fun _ h _ => h.sqrt⟩

end classes

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- The frames of the facets have coordinates in the class. A step. -/
theorem cls_frame {d : ℕ} [NeZero d] {C : Set (S → ℝ)} (h : FunCls C) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : ∀ j v a, (fun y => F y j v a) ∈ C) {l : J → S → Fin (d + 1) → ℝ} (hl : ∀ j a, (fun y => l j y a) ∈ C)
    (nz : ∀ y j v, (∑ i, l i y) ⬝ᵥ F y j v ≠ 0) (v : ∀ j, Fin d → V j) (j : J) (i : Fin d) (a : Fin (d + 1)) : (fun y => frame (fun j => l j y) (F y) v j i a) ∈ C := by
  have neg : ∀ {f g : S → ℝ}, f ∈ C → g ∈ C → (fun y => f y - g y) ∈ C := fun {f g} hf hg => by
    have := h.add _ hf _ (h.mul _ (h.con (-1) isAlgebraic_one.neg) _ hg)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have sc : ∀ j v a, (fun y => scale (∑ i, l i y) (F y j v) a) ∈ C := fun j v a => by
    simp only [scale, Pi.smul_apply, smul_eq_mul]
    refine h.mul _ (h.inv _ (cls_sum h _ fun b _ => h.mul _ ?_ _ (hF j v b)) (nz · j v)) _ (hF j v a)
    simp only [Finset.sum_apply]; exact cls_sum h _ fun i _ => hl i b
  have me : ∀ j a, (fun y => facetMean (fun j => l j y) (F y) j a) ∈ C := fun j a => by
    simp only [facetMean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact h.mul _ (h.con _ ((isAlgebraic_natCast _).inv)) _ (cls_sum h _ fun v _ => sc j v a)
  have ce : ∀ a, (fun y => centre (fun j => l j y) (F y) a) ∈ C := fun a => by
    simp only [centre, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact h.mul _ (h.con _ ((isAlgebraic_natCast _).inv)) _ (cls_sum h _ fun j _ => me j a)
  by_cases q : i = 0
  · simp only [frame, q, ite_true, Pi.sub_apply]; exact neg (me j a) (ce a)
  · simp only [frame, q, ite_false, Pi.sub_apply]; exact neg (sc _ _ a) (sc _ _ a)

/-- **The entries of the joint frame map are in the class of the forms and of the vectors.** A step for the two classes below. -/
theorem frame_map_class (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J)
    {C : Set (S → ℝ)} (h : FunCls C) (hC : ∀ j v a, (fun y => F y j v a) ∈ C) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice C L F l v) {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A)
    (j : J) (a b : Fin d) : (fun y => A j y a b) ∈ C := by
  have nz : ∀ y j v, (∑ i, l i y) ⬝ᵥ F y j v ≠ 0 := fun y j v => by
    have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
    obtain ⟨i, hi⟩ := exists_ne j
    rw [sum_dotProduct]
    refine (Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, (c.2.1 y).2 i j hi v⟩).ne'
    by_cases q : k = j
    · subst q; exact ((c.2.1 y).1 k v).ge
    · exact ((c.2.1 y).2 k j q v).le
  have fr := cls_frame h hC c.1 nz v
  -- the frame of the first facet is independent, because the frame map is unique
  have li : ∀ y, LinearIndependent ℝ (frame (fun j => l j y) (F y) v j0) := fun y => by
    obtain ⟨A0, h0, un, -⟩ := (joint_frame_map_exists d hS ne J2 hF j0).2 C l v c
    refine Fintype.linearIndependent_iff.2 fun t ht i => ?_
    have := un (fun j y' => A0 j y' + Matrix.of fun i _ => if y' = y then t i else 0) fun y' j n => by
      rw [h0 y' j n]
      simp only [Matrix.add_apply, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
      by_cases q : y' = y
      · subst q; simp only [ite_true]; rw [ht, add_zero]
      · simp only [q, ite_false, zero_smul, Finset.sum_const_zero, add_zero]
    have := congrFun (congrFun (congrFun (congrFun this j0) y) i) 0
    simpa using this
  exact cls_coeff h (fun i a => fr j0 i a) li (w := fun y => frame (fun j => l j y) (F y) v j b) (fun a => fr j b a) (c := fun y i => A j y i b) (fun y => hA y j b) a

/-- **Sections 1.5 and 12.1, the joint frame map in every dimension, with its continuity.** Source: "So Ω = (A_1,…,A_m) is a map into the space W_m of the lists (B_1,…,B_m) of invertible d × d matrices with B_1 = 1
such that for i ≠ j the first column of B_i is not a positive multiple of the first column of B_j. This is the joint frame map"; "the joint frame map Ω : S → W_m".
Hand proof: existence, uniqueness and values are `joint_frame_map_exists`; the entries are continuous (and semialgebraic for semialgebraic forms) by `frame_map_class`.
Fidelity: for each choice of continuous forms and of vertex flags the one frame map is a continuous map into `W_m`; if the forms are tame, the map is tame, as Section 12.1 uses it. -/
theorem joint_frame_map_continuous (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    (∀ l v, IsChoice {f : S → ℝ | Continuous f} L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j) ∧
    ∀ l v, IsChoice (SemialgebraicFunctions S) L F l v → ∀ A, IsFrameMap F l v j0 A → ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S := by
  have reg : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S := by
    obtain ⟨E, H, hS'⟩ := hS
    have hS' : S = Basic E H := hS'
    subst hS'
    intro j v a
    show _ ∈ PT4.Jf.CsF (Basic E H)
    rw [PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _)]
    exact PT4.Jc.expl_cd (.reg (hF.1 j v a))
  have ex := joint_frame_map_exists d hS ne J2 hF j0
  refine ⟨ex.1, fun l v c => ?_, fun l v c A hA => ?_⟩
  · obtain ⟨A, h1, h2, h3⟩ := ex.2 _ l v c
    refine ⟨fun y => ⟨fun j => A j y, h3 y⟩, ?_, h1, h2⟩
    exact Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => frame_map_class d hS ne J2 hF j0 (cls_continuous _) (fun j v a => (reg j v a).1) c h1 j a b) _
  · obtain ⟨E, H, hS'⟩ := id hS
    have hS' : S = Basic E H := hS'
    subst hS'
    have e : SemialgebraicFunctions (Basic E H) = PT4.Jc.CD (Basic E H) := PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _)
    have cl : FunCls (SemialgebraicFunctions (Basic E H)) := by rw [e]; exact PT4.Jf.cd_cls _
    exact frame_map_class d hS ne J2 hF j0 cl reg c hA

end MarkedFacets.Marked.EveryDimension
