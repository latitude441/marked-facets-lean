/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StepTwelveFour
public import MarkedFacets.CompletedSentences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12, the case d = 4: Theorem H contains Theorems E, F and G

The printed words, the hand proof and the fidelity statement of each theorem are in its comment. `TheoremHFour` is the statement of Theorem H for d = 4. The theorems `contains_E`, `contains_F`, `contains_G_a` and `contains_G_b` deduce the statements of `Challenge.lean` from it, `contains_G_a` without the words "without a model"; the earlier proofs of Theorems E, F and G are not used.
No published theorem is a hypothesis. No second reader has read the statements of this file yet.
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MarkedFacets.Marked.StepTwelve

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf
open PT4.Jk (KCls bc)
open PT4.JqBd (Md WmS isOpen_W)
open MarkedFacets.Challenge (IsSemialgebraic SemialgebraicFunctions SemialgebraicHomotopies ContinuousFunctions IsTwoFace IsCorner IsJointFrameMap IsPairFrameMap MatrixHomotopicToOneConstant IsBasic IsRegularOn)
open MarkedFacets.Marked.EveryDimension

/-- **The flag of a corner.** Printed (Section 12.1): "For d = 4 a corner (a; b, c', d') is the vertex flag a, b, c', d' for the flag a < ab < A < F_j".
Hand proof. The sum of a form of Z₁ and a form of Z₂, the two 2-faces at the edge ab, is a form of Z₁ ∩ Z₂ = {a, b}. So a, ab, Z₁ and F_j are faces, each a proper part of the next one; c' is in Z₁ and not in ab, and d' is not in Z₁, because the only neighbours of a in Z₁ are b and c'.
Fidelity. A is the 2-face `Z`. `L` is the list of the vertex sets of the faces of F_j, so "a < ab < A < F_j" are the four members of `L` with three proper inclusions, and the last three clauses say that a, b, c', d' is a vertex flag for this flag. -/
theorem corner_flag {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} (h : IsFacetList 4 L g) {a b c d : A} (k : IsCorner L a b c d) :
    ∃ Z, IsTwoFace L Z ∧ ({a} : Set A) ∈ L ∧ ({a, b} : Set A) ∈ L ∧ Z ∈ L ∧ Set.univ ∈ L ∧ ({a} : Set A) ⊂ {a, b} ∧ ({a, b} : Set A) ⊂ Z ∧ Z ⊂ Set.univ ∧ b ∉ ({a} : Set A) ∧ (c ∈ Z ∧ c ∉ ({a, b} : Set A)) ∧ d ∉ Z := by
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
  have un : Set.univ ∈ L := (h.faces _).2 (by
    obtain ⟨n, n1⟩ : ∃ n : Fin 5 → ℝ, ∀ v, n ⬝ᵥ g v = 0 := ⟨0, fun v => zero_dotProduct _⟩
    exact ⟨n, fun v _ => n1 v, fun v hv => absurd (Set.mem_univ v) hv⟩)
  exact ⟨Z₁, h1, h.vertices a, hf, h1.1, un, ⟨fun x hx => Or.inl hx, fun q => hb (q (Or.inr rfl))⟩, ⟨by rw [hi]; exact Set.inter_subset_left, fun q => hc (q c1)⟩,
    ⟨Set.subset_univ _, fun q => hd (q (Set.mem_univ d))⟩, hb, ⟨c1, hc⟩, hd⟩

/-! ### Step 8.d for lists of matrices, over a compact set -/

section homotopy

variable {ν J : Type} [Finite ν] [Fintype J] {S : Set (ν → ℝ)} {j0 : J}

/-- The first matrix can be made 1. Let G be a homotopy, from a constant to A, of lists of matrices with determinants that are not 0 and with first columns on different rays, and let A_{j0} = 1. Then A is null in W_m.
Hand proof. Take G_{j0}⁻¹ G_j. The inverse is a linear bijection, so the determinants stay different from 0 and the first columns stay on different rays; at the end the factor is 1. -/
theorem null_of_open {T : Type} {C : Set (I × T → ℝ)} (hC : FunCls C) {A : J → T → Matrix (Fin 4) (Fin 4) ℝ} {G : J → I × T → Matrix (Fin 4) (Fin 4) ℝ} {K : J → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ j a b, (fun x => G j x a b) ∈ C)
    (gW : ∀ x, (∀ j, (G j x).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => G i x a 0) ≠ t • fun a => G j x a 0) (G0 : ∀ j y, G j (0, y) = K j) (G1 : ∀ j y, G j (1, y) = A j y) (h1 : ∀ y, A j0 y = 1) :
    HomotopicToOneConstant j0 C A := by
  refine ⟨fun j => (K j0)⁻¹ * K j, fun j x => (G j0 x)⁻¹ * G j x, fun j a b => ?_, fun x => ⟨fun j => ?_, ?_, fun i j ij t t0 h => ?_⟩, fun j y => ?_, fun j y => ?_⟩
  · simp only [Matrix.mul_apply]
    exact cls_sum hC _ fun i _ => hC.mul _ (EveryDimension.cls_inv hC (hG j0) (fun x => (gW x).1 j0) a i) _ (hG j i b)
  · rw [Matrix.det_mul]; exact mul_ne_zero ((Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 ((gW x).1 j0))).ne_zero) ((gW x).1 j)
  · exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ((gW x).1 j0))
  · refine (gW x).2 i j ij t t0 ?_
    have col : ∀ k, G j0 x *ᵥ (fun a => ((G j0 x)⁻¹ * G k x) a 0) = fun a => G k x a 0 := fun k => by
      have e1 : G j0 x * ((G j0 x)⁻¹ * G k x) = G k x := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 ((gW x).1 j0))
      funext a; exact congrFun (congrFun e1 a) 0
    rw [← col i, ← col j, ← Matrix.mulVec_smul]; exact congrArg _ h
  · simp only [G0]
  · have a1 := h1 y
    simp only [G1, a1, inv_one, one_mul]

/-- **Step 8.d for the space W_m, over a compact set.** Version 2 of the paper does not print this sentence; it takes the case of a compact S from the last sentence of Theorem H.
Hand proof. Without the condition that the first matrix is 1, the lists with determinants that are not 0 and with first columns on different rays form an open set of lists of 16 m numbers. By Step 8.d for a compact set S (polynomial approximation of the homotopy, `PL.M5.sa_homotopy_compact`) there is a semialgebraic homotopy G in this open set from a constant to A. Then G_{j0}⁻¹ G_j is a homotopy in W_m; it ends at A, because A_{j0} = 1.
Fidelity. S is a compact semialgebraic set, and A is any list of semialgebraic maps. The constant can be another one, as in Step 8.d. For S that is not compact, Step 8.d is `MarkedFacets.sa_homotopy`; this case is not here, and Theorems E, F and G do not need it. -/
theorem semialgebraic_homotopy (cS : IsCompact S) (hS : IsSemialgebraic S) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A) : HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A := by
  classical
  obtain ⟨K, N, n1, n2, n3, n4⟩ := h
  have eT : SemialgebraicHomotopies S = CDT S := csG_eq (dn_of hS)
  have eF : SemialgebraicFunctions S = CD S := csF_eq (dn_of hS)
  have kT := PT4.Jk.cdt_kcls S
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let S' : Set (Fin n → ℝ) := {v | (fun i => v (e i)) ∈ S}
  have eS : S' = (fun (y : ν → ℝ) a => y (e.symm a)) '' S := by
    ext v; constructor
    · exact fun h => ⟨_, h, funext fun a => congrArg v (e.apply_symm_apply a)⟩
    · rintro ⟨y, hy, rfl⟩
      show (fun i => y (e.symm (e i))) ∈ S
      simp only [Equiv.symm_apply_apply]; exact hy
  have cS' : IsCompact S' := by rw [eS]; exact cS.image (continuous_pi fun a => continuous_apply _)
  have dS' : Dn fun y => y ∈ S' := (dn_of hS).sub e
  have aS' : SAlg S' := dn_to dS'
  let φ : S' → S := fun v => ⟨fun i => v.1 (e i), v.2⟩
  let ψ : S → S' := fun y => ⟨fun a => y.1 (e.symm a), by
    show (fun i => y.1 (e.symm (e i))) ∈ S
    simp only [Equiv.symm_apply_apply]; exact y.2⟩
  have hφ : ∀ i, (fun v => (φ v).1 i) ∈ CD S' := fun i => ⟨(continuous_apply (e i)).comp continuous_subtype_val, fun w => w (e i), DF.crd _, fun _ => rfl⟩
  have hψ : ∀ a, (fun y => (ψ y).1 a) ∈ CD S := fun a => ⟨(continuous_apply (e.symm a)).comp continuous_subtype_val, fun w => w (e.symm a), DF.crd _, fun _ => rfl⟩
  have cφ : Continuous φ := Continuous.subtype_mk (continuous_pi fun i => (hφ i).1) _
  have φψ : ∀ y, φ (ψ y) = y := fun y => Subtype.ext (funext fun i => congrArg y.1 (e.symm_apply_apply i))
  obtain ⟨k, ⟨q⟩⟩ : ∃ k, Nonempty (Fin k ≃ J × Fin 4 × Fin 4) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  let mt : (Fin k → ℝ) → Md J := fun v j a b => v (q.symm (j, a, b))
  let vc : Md J → Fin k → ℝ := fun m k => m (q k).1 (q k).2.1 (q k).2.2
  have mv : ∀ m, mt (vc m) = m := fun m => by funext j a b; show m (q (q.symm (j, a, b))).1 (q (q.symm (j, a, b))).2.1 (q (q.symm (j, a, b))).2.2 = _; rw [q.apply_symm_apply]
  have cmt : Continuous mt := continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => continuous_apply _
  have oW : IsOpen (mt ⁻¹' WmS J) := (isOpen_W J).preimage cmt
  have vmem : ∀ m, m ∈ WmS J → vc m ∈ mt ⁻¹' WmS J := fun m h => by show mt (vc m) ∈ WmS J; rw [mv]; exact h
  have mem : ∀ x, (fun j a b => N j x a b : Md J) ∈ WmS J := fun x => ⟨(n2 x).1, (n2 x).2.2⟩
  have memA : ∀ y, (fun j a b => A j y a b : Md J) ∈ WmS J := fun y => by have := mem (1, y); simp only [n4] at this; exact this
  obtain ⟨H', c, g1, g2, g3, g4⟩ := PL.M5.sa_homotopy_compact cS' aS' oW (f := fun v => vc fun j a b => A j (φ v) a b) (fun k => by
      rw [csF_eq dS']
      have := hA (q k).1 (q k).2.1 (q k).2.2
      rw [eF] at this
      exact cd_pullD hφ this)
    (fun v => vmem _ (memA (φ v)))
    ⟨fun z => vc fun j a b => N j (σ z.1, φ z.2) a b, vc fun j a b => K j a b, continuous_pi fun k => (n1 (q k).1 (q k).2.1 (q k).2.2).comp ((continuous_symm.comp continuous_fst).prodMk (cφ.comp continuous_snd)),
      fun z => vmem _ (mem (σ z.1, φ z.2)), fun v => by simp only [symm_zero, n4], fun v => by simp only [symm_one, n3]⟩
  let G : J → I × S → Matrix (Fin 4) (Fin 4) ℝ := fun j x => Matrix.of (mt (H' (σ x.1, ψ x.2)) j)
  have hG : ∀ j a b, (fun x => G j x a b) ∈ CDT S := fun j a b => by
    have := g1 (q.symm (j, a, b))
    rw [csG_eq dS'] at this
    exact kT.sy _ (cdt_pullD hψ this)
  have gW : ∀ x, (∀ j, (G j x).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => G i x a 0) ≠ t • fun a => G j x a 0 := fun x => g2 (σ x.1, ψ x.2)
  have G1 : ∀ j y, G j (1, y) = A j y := fun j y => by
    have h1 : mt (H' (σ 1, ψ y)) = fun j a b => A j y a b := by
      rw [symm_one, g3]; refine (mv (fun j a b => A j (φ (ψ y)) a b : Md J)).trans ?_
      simp only [φψ]
    show Matrix.of (mt (H' (σ 1, ψ y)) j) = _; rw [h1]; rfl
  have G0 : ∀ j y, G j (0, y) = Matrix.of (mt c j) := fun j y => by
    show Matrix.of (mt (H' (σ 0, ψ y)) j) = _; rw [symm_zero, g4]
  rw [eT]; exact null_of_open kT.cls hG gW G0 G1 fun y => by rw [← n4]; exact (n2 (1, y)).2.1

/-- A semialgebraic homotopy is a continuous one. Hand proof: a map of the class is continuous by definition. -/
theorem null_continuous {d : ℕ} [NeZero d] {A : J → S → Matrix (Fin d) (Fin d) ℝ} (h : HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A := by
  obtain ⟨K, H, a, b⟩ := h; exact ⟨K, H, fun j i k => (a j i k).1, b⟩

end homotopy

/-! ### Theorem H for d = 4, and what it contains -/

/-- The statement of Theorem H for d = 4, in the words of `joint_every_dimension`. -/
def TheoremHFour : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily 4 L F → ∀ j0 : J,
    (IsRealized 4 F ↔ ∃ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v ∧ IsFrameMap (d := 4) F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
    ((∃ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v ∧ IsFrameMap (d := 4) F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) →
      ∀ l v A, IsChoice (d := 4) (SemialgebraicFunctions S) L F l v → IsFrameMap (d := 4) F l v j0 A → HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A)

/-- Theorem H for d = 4 holds. Hand proof: it is `joint_every_dimension` with d = 4. -/
theorem theorem_H_four : TheoremHFour := fun _ _ _ hS ne _ _ J2 _ _ _ _ hF j0 => joint_every_dimension 4 le_rfl hS ne J2 hF j0

section contains

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {j0 : J}

/-- A basic set is semialgebraic, and a regular family on it is tame. Hand proof: a quotient of polynomials with a denominator that is not 0 is continuous with a semialgebraic graph. -/
theorem regular_tame {d : ℕ} (hS : IsBasic S) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : ∀ j v a, IsRegularOn S fun y => F y j v a) : IsSemialgebraic S ∧ ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S := by
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = PT4.Ari.Basic E H := hS'
  subst hS'
  refine ⟨dn_to (basic_dn E H), fun j v a => ?_⟩
  show _ ∈ CsF (PT4.Ari.Basic E H)
  rw [csF_eq (basic_dn _ _)]
  exact expl_cd (.reg (hF j v a))

/-- Theorem H for one semialgebraic choice. Hand proof: if the family is realized, some choice is null, so each one is; the other direction is the statement itself. -/
theorem realized_iff_choice (T : TheoremHFour) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily 4 L F)
    {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsFrameMap (d := 4) F l v j0 A) :
    IsRealized 4 F ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A := by
  obtain ⟨h1, h2⟩ := T ν S hS ne J J2 V L F hF j0
  exact ⟨fun h => h2 (h1.1 h) l v A c hA, fun h => h1.2 ⟨l, v, A, c, hA, h⟩⟩

/-- The entries of the joint frame map of a tame choice are tame. Hand proof: the matrices are the unique solutions of linear equations with tame coefficients (`tame_joint_frame_map`). -/
theorem frame_map_tame (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily 4 L F)
    {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsFrameMap (d := 4) F l v j0 A) (j : J) (a b : Fin 4) :
    (fun y => A j y a b) ∈ SemialgebraicFunctions S := by
  obtain ⟨sS, tF⟩ := regular_tame hS hF.1
  obtain ⟨B, -, tB, -, u⟩ := (tame_joint_frame_map 4 sS ne J2 tF hF.2 j0).2 l v c
  rw [u A hA]; exact tB j a b

/-- Over a compact set each semialgebraic choice can be tested with continuous homotopies. Hand proof: `semialgebraic_homotopy` and `null_continuous`. -/
theorem realized_iff_continuous (T : TheoremHFour) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily 4 L F)
    {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} (hA : IsFrameMap (d := 4) F l v j0 A) :
    IsRealized 4 F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A :=
  (realized_iff_choice T hS ne J2 hF c hA).trans ⟨null_continuous, semialgebraic_homotopy co (regular_tame hS hF.1).1 (frame_map_tame hS ne J2 hF c hA)⟩

/-- A semialgebraic choice is a continuous one. Hand proof: a map of the class is continuous by definition. -/
theorem choice_continuous {F : S → ∀ j, V j → Fin 5 → ℝ} {l : J → S → Fin 5 → ℝ} {v : ∀ j, Fin 4 → V j} (c : IsChoice (d := 4) (SemialgebraicFunctions S) L F l v) : IsChoice (d := 4) (ContinuousFunctions S) L F l v :=
  ⟨fun j i => (c.1 j i).1, c.2⟩

/-- **Theorem H contains Theorem E.** Printed (Section 12.6, the proof of Theorem E): "Let F be realized. By Theorem H its joint frame map is homotopic to one constant by a semialgebraic homotopy, for each continuous semialgebraic choice of the forms ℓ_j and each choice of the corners. By Step 8.b it is then homotopic to one constant for each choice of continuous forms and of corners."
Hand proof. Let F be realized. By Theorem H the joint frame map A of a semialgebraic choice of forms and vertex flags is null, by a semialgebraic homotopy, which is also continuous. By `corners_iff_vertex_flags_continuous` the joint frame map of each continuous choice of forms and corners is null with A, and by `corners_iff_vertex_flags` the one of a semialgebraic choice of forms and corners, which exists, is null by a semialgebraic homotopy.
Fidelity. The hypothesis is the statement of Theorem H for d = 4, and the conclusion is the full statement of Theorem E in `Challenge.lean`. -/
theorem contains_E (T : TheoremHFour) : Challenge.Theorem_E := by
  intro ν _ S hS ne J _ J2 V _ L F hF R j0
  have hF4 := family_four.2 hF
  obtain ⟨sS, tF⟩ := regular_tame (d := 4) hS hF.1
  obtain ⟨⟨l, v, c⟩, h⟩ := joint_frame_map_exists 4 hS ne J2 hF4 j0
  obtain ⟨A, hA, -⟩ := h _ l v c
  have nA := (realized_iff_choice T hS ne J2 hF4 c hA).1 (realized_four.2 R)
  obtain ⟨B, hB⟩ := Solution.systems_frame_maps.1 ν S hS ne J J2 V L F hF j0
  exact ⟨fun A' hA' => (corners_iff_vertex_flags_continuous J2 (fun j v a => (tF j v a).1) hF.2 hA' (choice_continuous c) hA).2 (null_continuous nA), B, hB, (corners_iff_vertex_flags sS J2 tF hF.2 hB c hA).2 nA⟩

/-- **Theorem H contains Theorem F.** Printed (Section 12.6, the proof of Theorem F): "So Theorem H for d = 4 and m = 2 gives the first statement. If S is compact and some homotopy joins M to one constant, the same formula gives a homotopy from Ω to one constant, and the last sentence of Theorem H applies." Before this the proof shows that Ω = (1, (-1) ⊕ M).
Hand proof. For a semialgebraic choice, the frame map M of the pair is null in GL₃ if and only if the joint frame map of a semialgebraic choice of vertex flags is null in W_2 (`pairs_iff_vertex_flags`), and by Theorem H this says that F is realized. Let S be compact. For a continuous choice, M is null if and only if the same joint frame map is null by a continuous homotopy (`pairs_iff_vertex_flags_continuous`); by Step 8.d (`semialgebraic_homotopy`) this is the condition of Theorem H.
Fidelity. The hypothesis is the statement of Theorem H for d = 4 without its last sentence, and the conclusion is the full statement of Theorem F in `Challenge.lean`. So for a compact S this proof uses Step 8.d where the paper uses the last sentence of Theorem H. -/
theorem contains_F (T : TheoremHFour) : Challenge.Theorem_F := by
  intro ν _ S hS ne V _ L F hF
  have hF4 := family_four.2 hF
  obtain ⟨sS, tF⟩ := regular_tame (d := 4) hS hF.1
  have J2 : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨⟨l, v, c⟩, h⟩ := joint_frame_map_exists 4 hS ne J2 hF4 (0 : Fin 2)
  obtain ⟨A, hA, -⟩ := h _ l v c
  exact ⟨fun M hM => (realized_iff_choice T hS ne J2 hF4 c hA).trans (pairs_iff_vertex_flags sS tF hF.2 hM c hA).symm,
    fun co M hM => (realized_iff_continuous T hS ne co J2 hF4 c hA).trans (pairs_iff_vertex_flags_continuous (fun j v a => (tF j v a).1) hF.2 hM (choice_continuous c) hA).symm⟩

/-- **Theorem H contains Theorem G (a).** Printed (Section 12.6, the proof of Theorem G): "(a) 'Only if' is Theorem E. 'If', without a model, is the last sentence of Theorem H."
Hand proof. Take a semialgebraic choice of forms and vertex flags, with the joint frame map A. By Theorem H and Step 8.d (`semialgebraic_homotopy`), F is realized if and only if A is null by a continuous homotopy, and by `corners_iff_vertex_flags_continuous` this holds if and only if the joint frame map of a given continuous choice of forms and corners is null. If S is contractible, each joint frame map is null (`joint_null_contractible`).
Fidelity. The hypothesis is the statement of Theorem H for d = 4, and the conclusion is the statement of Theorem G (a) in `Challenge.lean` without the words "without a model" (`TheoremGaWithModels` in `SolutionSystems.lean`): "realized" allows a model of S. `TheoremHFour` does not have the last sentence of Theorem H, on a compact S. That sentence gives the words "without a model": it is `compact_every_dimension` in CompactExactEveryDimension.lean, and by `exactly_four` its conclusion for d = 4 is the one of `compact_exact` in CompactExact.lean. -/
theorem contains_G_a (T : TheoremHFour) : Solution.TheoremGaWithModels := by
  intro ν _ S hS ne co J _ J2 V _ L F hF
  have hF4 := family_four.2 hF
  obtain ⟨sS, tF⟩ := regular_tame (d := 4) hS hF.1
  have key : ∀ j0 A', IsJointFrameMap (ContinuousFunctions S) L F j0 A' → (Challenge.IsRealized F ↔ Challenge.HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A') := fun j0 A' hA' => by
    obtain ⟨⟨l, v, c⟩, h⟩ := joint_frame_map_exists 4 hS ne J2 hF4 j0
    obtain ⟨A, hA, -⟩ := h _ l v c
    exact (realized_iff_continuous T hS ne co J2 hF4 c hA).trans (corners_iff_vertex_flags_continuous J2 (fun j v a => (tF j v a).1) hF.2 hA' (choice_continuous c) hA).symm
  refine ⟨key, fun _ => ?_⟩
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨B, l, a, b, c, d, ch, hB⟩ := Solution.systems_frame_maps.1 ν S hS ne J J2 V L F hF j0
  have hB' : IsJointFrameMap (ContinuousFunctions S) L F j0 B := ⟨l, a, b, c, d, ⟨fun j i => (ch.1 j i).1, ch.2⟩, hB⟩
  exact (key j0 B hB').2 (Remarks.joint_null_contractible J2 (continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => (tF j v a).1) hF.2 hB')

/-- A tame function of a semialgebraic homotopy in S is a semialgebraic homotopy. Hand proof: compose the two definable functions. -/
theorem comp_tame (hS : IsSemialgebraic S) {c : I × S → S} (hc : ∀ i, (fun x => (c x).1 i) ∈ SemialgebraicHomotopies S) {f : S → ℝ} (hf : f ∈ SemialgebraicFunctions S) : (fun x => f (c x)) ∈ SemialgebraicHomotopies S := by
  have eT : SemialgebraicHomotopies S = CDT S := csG_eq (dn_of hS)
  have eF : SemialgebraicFunctions S = CD S := csF_eq (dn_of hS)
  rw [eT] at hc ⊢; rw [eF] at hf
  obtain ⟨c0, a, a1, a2⟩ := hf
  choose c1 t t1 t2 using hc
  exact ⟨c0.comp (Continuous.subtype_mk (continuous_pi c1) _), _, a1.comp t1, fun x => (congrArg a (funext fun i => t2 i x)).trans (a2 _)⟩

/-- **A contractible parameter set.** Printed (Section 12.6, the proof of Theorem G (b)): "Now let h : S × [0,1] → S be a semialgebraic homotopy from the identity to a constant map. If the forms are continuous and semialgebraic, (y,t) ↦ Ω(h(y,t)) is a semialgebraic homotopy from Ω to one constant. So each regular family on S is realized. The proof does not use that F is bounded."
Hand proof. Take a semialgebraic choice of forms and vertex flags, with the joint frame map A. If c contracts S to the point y₀, then A(c(t, y)) is a semialgebraic homotopy in W_m from the constant A(y₀) to A. So A is null, and by Theorem H the family is realized.
Fidelity. d = 4, with the statement of Theorem H for d = 4 as the hypothesis. `c` is a continuous map [0,1] × S → S with semialgebraic graph, c(0, y) = y₀ and c(1, y) = y. No condition says that F is bounded. "Realized" is the word of Theorem H (a model of S is allowed). -/
theorem contraction_realized (T : TheoremHFour) (hS : IsBasic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : Challenge.IsRegularFamily L F)
    {c : I × S → S} {y0 : S} (hc : ∀ i, (fun x => (c x).1 i) ∈ SemialgebraicHomotopies S) (c0 : ∀ y, c (0, y) = y0) (c1 : ∀ y, c (1, y) = y) : Challenge.IsRealized F := by
  have ne : S.Nonempty := ⟨y0.1, y0.2⟩
  have hF4 := family_four.2 hF
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨⟨l, v, ch⟩, h⟩ := joint_frame_map_exists 4 hS ne J2 hF4 j0
  obtain ⟨A, hA, -, hW⟩ := h _ l v ch
  refine realized_four.1 ((realized_iff_choice T hS ne J2 hF4 ch hA).2 ⟨fun j => A j y0, fun j x => A j (c x), fun j a b => comp_tame (regular_tame hS hF4.1).1 hc (frame_map_tame hS ne J2 hF4 ch hA j a b), fun x => hW (c x), fun j y => ?_, fun j y => ?_⟩)
  · simp only [c0]
  · simp only [c1]

/-- **Theorem H contains Theorem G (b).** Printed (Section 12.6, the proof of Theorem G): "(b) The equivalence is the one of Theorem H."
Hand proof. If F is realized, some semialgebraic choice of forms and corners is null, by `contains_E`. Conversely let the joint frame map of a semialgebraic choice of corners be null. By `corners_iff_vertex_flags` the one of a semialgebraic choice of vertex flags is null, so F is realized by Theorem H. The last sentence of the theorem is `contraction_realized`.
Fidelity. The hypothesis is the statement of Theorem H for d = 4, and the conclusion is the full statement of Theorem G (b) in `Challenge.lean`. The proof does not use that F is bounded. -/
theorem contains_G_b (T : TheoremHFour) : Challenge.Theorem_G_b := by
  intro ν _ S hS ne J _ J2 V _ L F hF _
  refine ⟨fun j0 => ⟨fun R => (contains_E T ν S hS ne J J2 V L F hF R j0).2, ?_⟩, fun ⟨c, y0, hc, c0, c1⟩ => contraction_realized T hS J2 hF hc c0 c1⟩
  rintro ⟨B, hB, nB⟩
  have hF4 := family_four.2 hF
  obtain ⟨sS, tF⟩ := regular_tame (d := 4) hS hF.1
  obtain ⟨⟨l, v, c⟩, h⟩ := joint_frame_map_exists 4 hS ne J2 hF4 j0
  obtain ⟨A, hA, -⟩ := h _ l v c
  exact realized_four.1 ((realized_iff_choice T hS ne J2 hF4 c hA).2 ((corners_iff_vertex_flags sS J2 tF hF.2 hB c hA).1 nB))

end contains

end MarkedFacets.Marked.StepTwelve
