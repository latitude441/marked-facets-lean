/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StepTwelveMoves

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12: the choices do not matter, the walk, a tame family is enough, and the case d = 4

The printed words, the hand proof and the fidelity statement of each theorem are in its comment. General remarks for all of them:

* "tame" is `SemialgebraicFunctions S` (continuous with a semialgebraic graph over the real algebraic numbers), and a tame homotopy has entries in `SemialgebraicHomotopies S`. "Null" is `HomotopicToOneConstant`: a tame homotopy in `W_m` joins the map to a map with one value.
* The facets are named by a finite set `J` with at least two elements, and `j0` is the facet that the paper calls the first one. The theorems hold for each `j0`.
* No published theorem is a hypothesis.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `walk` SAME, `walk_wide` STRONGER, `tame_family_is_enough` SAME. For Step 12.a `choices_do_not_matter`, `forms_and_vertex_flags_do_not_matter`, `frame_map_transport`, `wide_frame_map_exists`, `vertex_flag_is_wide`, `face_means_are_wide` and `choice_is_wide` are WEAKER, each alone; together they have every printed clause. `facets_are_a_system` is one direction of the sentence of Section 12.1 on facets of a polytope.
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MarkedFacets.Marked.StepTwelve

open PT4.Dm PT4.Dw
open PT4.Dma.C1 (nr)
open PT4.GConv (Vf rk)
open PT4.Au (Fl)
open PT4.Jc (FunCls)
open PT4.Jl (CV)
open PT4.Jk (KCls bc)
open PT4.Noc (FacA)
open MarkedFacets.Challenge (IsSemialgebraic IsBasic SemialgebraicFunctions SemialgebraicHomotopies)
open MarkedFacets.Marked.EveryDimension

/-! ### Definitions -/

section definitions

/-- A complete flag `φ 0 < … < φ (d-1)` of non-empty faces of a `(d-1)`-polytope with the face list `L`; the last face is the polytope itself. -/
structure IsCompleteFlag {d : ℕ} {A : Type} (L : Set (Set A)) (φ : Fin d → Set A) : Prop where
  face : ∀ i, φ i ∈ L
  nonempty : ∀ i, (φ i).Nonempty
  strict : ∀ i k, i < k → φ i ⊂ φ k
  top : ∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ

/-- The weights `w y i` describe a point of the face `φ i` that is not in the face `φ (i-1)`: they are functions of the class `C`, they are `≥ 0` with the sum `1`, they are `0` outside `φ i`, and one vertex outside `φ (i-1)` has a positive weight. -/
structure ArePointWeights {d : ℕ} {S A : Type} [Fintype A] (C : Set (S → ℝ)) (φ : Fin d → Set A) (w : S → Fin d → A → ℝ) : Prop where
  tame : ∀ i v, (fun y => w y i v) ∈ C
  nonneg : ∀ y i v, 0 ≤ w y i v
  sum : ∀ y i, ∑ v, w y i v = 1
  inside : ∀ y i v, v ∉ φ i → w y i v = 0
  outside : ∀ y (i k : Fin d), (i : ℕ) + 1 = k → ∃ v, v ∉ φ i ∧ 0 < w y k v

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- A choice in the wide sense of Step 12.a: forms `l j`, a point `q` with `σ(q) = 1` and `l i (q) > 0` for all `i`, and for each facet a complete flag `φ j` and one point of each face of the flag outside the smaller face, all in the class `C`. -/
structure IsWideChoice {d : ℕ} {S : Type} (C : Set (S → ℝ)) (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (q : S → Fin (d + 1) → ℝ)
    (φ : ∀ j, Fin d → Set (V j)) (w : ∀ j, S → Fin d → V j → ℝ) : Prop where
  forms : ∀ j i, (fun y => l j y i) ∈ C
  position : ∀ y, ArePositionForms (F y) fun j => l j y
  point : ∀ i, (fun y => q y i) ∈ C
  scaled : ∀ y, (∑ j, l j y) ⬝ᵥ q y = 1
  inner : ∀ y j, 0 < l j y ⬝ᵥ q y
  flag : ∀ j, IsCompleteFlag (L j) (φ j)
  weights : ∀ j, ArePointWeights C (φ j) (w j)

/-- The frame `(c_j - q, u_1 - u_0, …, u_(d-1) - u_0)`; `u_i` is the point with the weights `w j i` in the vectors of the facet, scaled to `σ = 1`. -/
noncomputable def wideFrame {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (q : Fin (d + 1) → ℝ) (w : ∀ j, Fin d → V j → ℝ) (j : J) : Fin d → Fin (d + 1) → ℝ :=
  fun i => if i = 0 then facetMean l F j - q else ∑ v, w j i v • scale (∑ i, l i) (F j v) - ∑ v, w j 0 v • scale (∑ i, l i) (F j v)

/-- `A` is the joint frame map of a wide choice: `M_j = M_{j0} A_j`. -/
def IsWideFrameMap {d : ℕ} [NeZero d] {S : Type} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) (l : J → S → Fin (d + 1) → ℝ) (q : S → Fin (d + 1) → ℝ) (w : ∀ j, S → Fin d → V j → ℝ) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ y j n, wideFrame (fun j => l j y) (F y) (q y) (fun j => w j y) j n = ∑ i, A j y i n • wideFrame (fun j => l j y) (F y) (q y) (fun j => w j y) j0 i

open Classical in
/-- The weights of a single vertex `v i` for each `i`. -/
noncomputable def vertexWeights {d : ℕ} {A : Type} (v : Fin d → A) (i : Fin d) (u : A) : ℝ := if u = v i then 1 else 0

open Classical in
/-- The weights of the means `x_{τ_i}` of the faces. -/
noncomputable def meanWeights {d : ℕ} {A : Type} (φ : Fin d → Set A) (i : Fin d) (u : A) : ℝ := if u ∈ φ i then ((φ i).ncard : ℝ)⁻¹ else 0

end definitions

/-! ### Bridge to the steps -/

section bridge

variable {D : ℕ} {J S : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (D + 2) → ℝ} {j0 : J}

/-- A flag, numbered by the ranks, with the empty face. -/
def rkf {A : Type} (φ : Fin (D + 1) → Set A) : ℕ → Set A
  | 0 => ∅
  | n + 1 => if h : n < D + 1 then φ ⟨n, h⟩ else Set.univ

/-- The sets of a flag, numbered by their rank. Hand proof: this is the definition. -/
theorem rkf_s {A : Type} (φ : Fin (D + 1) → Set A) (i : Fin (D + 1)) : rkf φ (i.1 + 1) = φ i := dite_eq_left i.2

/-- Each member of a system is a facet list in the form of the library. Hand proof: `facetList_iff`. -/
theorem facA (sys : ∀ y, IsSystem (D + 1) L (F y)) (y : S) (j : J) : FacA D (L j) (F y j) := facetList_iff.1 ((sys y).1 j)

/-- A complete flag of faces, numbered by rank and continued by the whole set, is a flag in the form of the library. Hand proof: the first set follows the empty face, each later one the set before it, and the last set is the facet. -/
theorem rkf_fl (sys : ∀ y, IsSystem (D + 1) L (F y)) {j : J} {φ : Fin (D + 1) → Set (V j)} (c : IsCompleteFlag (L j) φ) (y : S) : Fl (F y j) (D + 1) (rkf φ) := by
  have K := facA sys
  refine chn (rk_fac K y j) (fun i hi => ?_) fun i hi => ?_
  · cases i with
    | zero =>
      refine ⟨(vf_L K y j _).2 ((sys y).1 j).pointed, ?_⟩
      have : rkf φ (0 + 1) = φ 0 := rkf_s φ 0
      show ∅ ⊂ rkf φ (0 + 1)
      rw [this]; exact (Set.empty_ssubset).2 (c.nonempty 0)
    | succ i =>
      have a := rkf_s φ ⟨i, by omega⟩
      have b := rkf_s φ ⟨i + 1, hi⟩
      simp only at a b
      rw [a, b]
      exact ⟨(vf_L K y j _).2 (c.face _), c.strict _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    by_cases h : i < D + 1
    · exact (rkf_s φ ⟨i, h⟩).trans (c.top _ (by simp only; omega))
    · exact dite_eq_right h

variable {C : Set (S → ℝ)} {l : J → S → Fin (D + 2) → ℝ} {q : S → Fin (D + 2) → ℝ} {φ : ∀ j, Fin (D + 1) → Set (V j)} {w : ∀ j, S → Fin (D + 1) → V j → ℝ}

/-- A wide choice in the words of the paper is a wide choice in the form of `StepTwelveMoves.lean`. Hand proof: the conditions are the same one by one; at the lowest place the sum 1 of the weights gives a positive weight. -/
theorem IsWideChoice.wd (W : IsWideChoice (d := D + 1) C L F l q φ w) : Wd C F (fun j => rkf (φ j)) l q w := by
  refine ⟨W.forms, fun y => forms_iff.1 (W.position y), W.point, W.scaled, W.inner, fun j i v => (W.weights j).tame i v, fun j y i v => (W.weights j).nonneg y i v, fun j y i => (W.weights j).sum y i, fun j y i v h => (W.weights j).inside y i v (by rwa [rkf_s] at h), fun j y i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : V j => (0 : ℝ)) (g := w j y 0) (by rw [(W.weights j).sum y 0]; simp)
    exact ⟨v, fun h => h, hv⟩
  · obtain ⟨v, h1, h2⟩ := (W.weights j).outside y i.castSucc i.succ (by simp)
    refine ⟨v, ?_, h2⟩
    have := rkf_s (φ j) i.castSucc
    rw [show ((i.succ : Fin (D + 1)) : ℕ) = (i.castSucc : Fin (D + 1)).1 + 1 by simp, this]; exact h1

/-- The two forms of the wide frame are equal. Hand proof: compare the first vector and the others. -/
theorem wide_eq (y : S) (j : J) : wideFrame (d := D + 1) (fun j => l j y) (F y) (q y) (fun j => w j y) j = wfr (fun j => l j y) (F y) (q y) (fun j => w j y) j := by
  funext i
  induction i using Fin.cases with
  | zero => exact ite_eq_left rfl
  | succ i => exact ite_eq_right (Fin.succ_ne_zero i)

/-- The two forms of "frame map of a wide choice" are the same. Hand proof: `wide_eq`. -/
theorem wide_fm {A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} : IsWideFrameMap (d := D + 1) F l q w j0 A ↔ FM (fun y => wfr (fun j => l j y) (F y) (q y) fun j => w j y) j0 A := by
  unfold IsWideFrameMap FM; simp only [wide_eq]

/-- Over the empty set each map is null. Hand proof: take the constant 1. -/
theorem null_empty [IsEmpty S] {G : Set (I × S → ℝ)} (hG : FunCls G) (A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : HomotopicToOneConstant j0 G A := by
  refine ⟨fun _ => 1, fun _ _ => 1, fun j a b => hG.con _ ?_, fun x => isEmptyElim x.2, fun j y => isEmptyElim y, fun j y => isEmptyElim y⟩
  rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]

end bridge

/-- The two tame classes fit together. A step. -/
theorem sa_kcls {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) : KCls (SemialgebraicHomotopies S) ∧ bc (SemialgebraicHomotopies S) = SemialgebraicFunctions S := by
  have e : SemialgebraicHomotopies S = PT4.Jc.CDT S := PT4.Jf.csG_eq (PT4.Jc.dn_of hS)
  have e' : SemialgebraicFunctions S = PT4.Jc.CD S := PT4.Jf.csF_eq (PT4.Jc.dn_of hS)
  rw [e, e']; exact ⟨PT4.Jk.cdt_kcls S, PT4.Jk.bc_cdt⟩

/-- The two classes of continuous functions fit together. A step. -/
theorem ct_kcls (S : Type) [TopologicalSpace S] : KCls {f : I × S → ℝ | Continuous f} ∧ bc {f : I × S → ℝ | Continuous f} = {f : S → ℝ | Continuous f} :=
  ⟨PT4.JqE.ct_kcls S, Set.ext fun f => ⟨fun h => (show Continuous fun z : I × S => f z.2 from h).comp (Continuous.prodMk_right (0 : I)), fun h => Continuous.comp h continuous_snd⟩⟩

/-! ### Step 12.a -/

section choices

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {j0 : J}

/-- **Step 12.a for a class of functions.** `S` is any parameter set and `G` any class of functions on `[0,1] × S` that has the algebraic constants and the time, and is closed under sums, products, inverses, square roots and the changes of time in `KCls`.
Hand proof: `wide_indep` in `StepTwelveMoves.lean`; its first comment has the proof. For an empty `S` each map is null. Fidelity: this is the statement behind `choices_do_not_matter` and its continuous version; the paper has the tame class only. -/
theorem choices_of_class (d : ℕ) [NeZero d] (hd : 4 ≤ d) {S : Type} {G : Set (I × S → ℝ)} (hG : KCls G) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ bc G) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {q q' : S → Fin (d + 1) → ℝ} {φ φ' : ∀ j, Fin d → Set (V j)} {w w' : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (bc G) L F l q φ w) (W' : IsWideChoice (bc G) L F l' q' φ' w')
    {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsWideFrameMap F l q w j0 A) (hA' : IsWideFrameMap F l' q' w' j0 A') : HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G A' := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  rcases isEmpty_or_nonempty S with h | h
  · exact ⟨fun _ => null_empty hG.cls _, fun _ => null_empty hG.cls _⟩
  · exact wide_indep (by omega) hG J2 (fun j v a => tF j v a) (facA sys) (fun y j => rkf_fl sys (W.flag j) y) (fun y j => rkf_fl sys (W'.flag j) y) W.wd W'.wd (wide_fm.1 hA) (wide_fm.1 hA')

/-- **Step 12.a, "the choices do not matter, in dimension d".** Printed: "Whether Ω is null does not depend on the choice of tame forms ℓ_j and of the vertex flags. In the definition we may replace p by any tame q with σ(q) = 1 and ℓ_i(q) > 0 for all i, and the vertices v_l by the means x_{τ_l}."
Hand proof. Two choices with the same flags are joined by segments of the forms, of q and of the points in the faces, and all these conditions are convex. For one facet the frames of the means of two neighbour flags are joined by a segment, up to one constant sign, and any two flags are joined by a chain of neighbours; constant signs give a homeomorphism of W_m. The details are in the first comment of `StepTwelveMoves.lean`.
Fidelity. `S` is any semialgebraic set, `F` any tame family of systems with fixed face lists, realized or not. Both choices are wide choices (`IsWideChoice`): any tame forms, any tame `q` as printed, any complete flag of each facet, and any tame points `u_l` of `τ_l` outside `τ_(l-1)`. The vertices of a vertex flag are such points (`vertex_flag_is_wide`), and so are the means (`face_means_are_wide`); the point `p` of the definition is such a `q` (`choice_is_wide`). So the theorem has each printed replacement, alone and together. It says more than the print, because it allows all such points `u_l`; this is the use of (F1) in the paper. The names of the facets and of the first facet are those of the general remarks. The last printed sentence is `frame_map_transport`. -/
theorem choices_do_not_matter (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {q q' : S → Fin (d + 1) → ℝ} {φ φ' : ∀ j, Fin d → Set (V j)} {w w' : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) L F l q φ w) (W' : IsWideChoice (SemialgebraicFunctions S) L F l' q' φ' w')
    {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsWideFrameMap F l q w j0 A) (hA' : IsWideFrameMap F l' q' w' j0 A') : HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A' := by
  obtain ⟨hG, e⟩ := sa_kcls hS
  rw [← e] at tF W W'
  exact choices_of_class d hd hG J2 tF sys W W' hA hA'

/-- **The joint frame map of a wide choice exists.** Printed (Step 12.a, proof): "for each such q in place of p the M_j are bases and the first vectors have different directions".
Hand proof: (3) and (4) of the first comment of `StepTwelveMoves.lean`. Fidelity: for each wide choice there is exactly one joint frame map; its values are in `W_m` and its entries are tame. So `choices_do_not_matter` is not empty. It holds for every `d ≥ 1`. -/
theorem wide_frame_map_exists (d : ℕ) [NeZero d] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l : J → S → Fin (d + 1) → ℝ} {q : S → Fin (d + 1) → ℝ} {φ : ∀ j, Fin d → Set (V j)} {w : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) L F l q φ w) (j0 : J) :
    ∃ A, IsWideFrameMap F l q w j0 A ∧ (∀ A', IsWideFrameMap F l q w j0 A' → A' = A) ∧ (∀ y, InW j0 fun j => A j y) ∧ ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  have fl := fun y j => rkf_fl sys (W.flag j) y
  obtain ⟨A, h1, h2, h3⟩ := W.wd.ex (semialgebraic_cls hS) J2 (fun j v a => tF j v a) fl j0
  exact ⟨A, wide_fm.2 h1, fun A' h' => fm_uniq (fun y => (W.wd.gf J2 fl y).2.1 j0) (wide_fm.1 h') h1, h2, h3⟩

/-- The vertices of a vertex flag are points of the faces of a complete flag outside the smaller faces. Printed (Section 12.1): "with v_0 ∈ τ_0 and v_l ∈ τ_l \ τ_{l-1} for l ≥ 1". Hand proof: unfold the definitions; a weight 1 at `v_l`. Fidelity: one half of the sentence "we may replace … the vertices v_l by the means" speaks of these points; the statement is for each class with the algebraic constants. -/
theorem vertex_flag_is_wide {d : ℕ} {S A : Type} [Fintype A] {C : Set (S → ℝ)} (hC : FunCls C) {L : Set (Set A)} {v : Fin d → A} (h : IsVertexFlag L v) : ∃ φ : Fin d → Set A, IsCompleteFlag L φ ∧ ArePointWeights C φ fun _ => vertexWeights v := by
  classical
  obtain ⟨φ, a, b, c, d', e⟩ := h
  refine ⟨φ, ⟨a, fun i => ⟨_, d' i⟩, b, c⟩, ⟨fun i u => hC.con _ ?_, fun y i u => ?_, fun y i => ?_, fun y i u hu => ?_, fun y i k ik => ⟨v k, e i k ik, ?_⟩⟩⟩
  · unfold vertexWeights; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]
  · unfold vertexWeights; split_ifs; exacts [zero_le_one, le_rfl]
  · simp [vertexWeights]
  · unfold vertexWeights; rw [if_neg]; rintro rfl; exact hu (d' i)
  · simp [vertexWeights]

/-- The means of the faces of a complete flag are such points. Printed (Step 12.a): "and the vertices v_l by the means x_{τ_l}", with "For a face τ let x_τ be the mean of its scaled vertices". Hand proof: the weight of each vertex of `τ_l` is one over the number of the vertices, and `τ_l` has a vertex outside `τ_(l-1)`. Fidelity: the same words, for each complete flag. -/
theorem face_means_are_wide {d : ℕ} {S A : Type} [Fintype A] {C : Set (S → ℝ)} (hC : FunCls C) {L : Set (Set A)} {φ : Fin d → Set A} (h : IsCompleteFlag L φ) : ArePointWeights C φ fun _ => meanWeights φ := by
  classical
  have pos : ∀ i, 0 < (φ i).ncard := fun i => (Set.ncard_pos (Set.toFinite _)).2 (h.nonempty i)
  refine ⟨fun i u => hC.con _ ?_, fun y i u => ?_, fun y i => ?_, fun y i u hu => ?_, fun y i k ik => ?_⟩
  · unfold meanWeights; split_ifs; exacts [(isAlgebraic_natCast _).inv, isAlgebraic_zero]
  · unfold meanWeights; split_ifs; exacts [by positivity, le_rfl]
  · unfold meanWeights
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter fun v => v ∈ φ i).card = (φ i).ncard by rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp]
    exact mul_inv_cancel₀ (by exact_mod_cast (pos i).ne')
  · unfold meanWeights; rw [if_neg hu]
  · obtain ⟨u, h1, h2⟩ := Set.exists_of_ssubset (h.strict i k (Fin.lt_def.2 (by omega)))
    have := pos k
    exact ⟨u, h2, by unfold meanWeights; rw [if_pos h1]; positivity⟩

/-- The frames of a vertex flag, with the centre `p`, are the frames of its vertex weights. A step. -/
theorem frame_vertexWeights {d : ℕ} [NeZero d] (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin d → V j) (j : J) : wideFrame l F (centre l F) (fun j => vertexWeights (v j)) j = frame l F v j := by
  classical
  funext i
  unfold wideFrame frame vertexWeights
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Each choice of the definition is a wide choice.** Printed (Section 12.1): "let c_j be the mean of F_j and p the mean of the c_j"; Step 12.a: "we may replace p by any tame q with σ(q) = 1 and ℓ_i(q) > 0 for all i".
Hand proof: σ = 1 on all scaled vectors, so σ(p) = 1; ℓ_i(c_i) = 0 and ℓ_i(c_j) > 0 for j ≠ i, so ℓ_i(p) > 0 because m ≥ 2. Fidelity: the forms and the vertex flags of the definition of the joint frame map, with `q = p`; the frame maps are the same. For each class with the operations of `FunCls`. -/
theorem choice_is_wide (d : ℕ) [NeZero d] {S : Type} {C : Set (S → ℝ)} (hC : FunCls C) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ C) {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice C L F l v) :
    ∃ φ, IsWideChoice C L F l (fun y => centre (fun j => l j y) (F y)) φ (fun j _ => vertexWeights (v j)) ∧ ∀ j0 A, IsFrameMap F l v j0 A ↔ IsWideFrameMap F l (fun y => centre (fun j => l j y) (F y)) (fun j _ => vertexWeights (v j)) j0 A := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  have P : ∀ y, PosMD (F y) fun j => l j y := fun y => forms_iff.1 (c.2.1 y)
  have ne : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  choose φ h1 h2 using fun j => vertex_flag_is_wide hC (c.2.2 j)
  have cl : ∀ j, CV C (l j) := fun j i => c.1 j i
  have cs : CV C fun y => sgD fun j => l j y := CV.sum hC cl
  have cn : ∀ j v, CV C fun y => nr (sgD fun j => l j y) (F y j) v := fun j v => cv_smul hC (hC.inv _ (CV.dot hC cs fun a => tF j v a) fun y => (sg_pos J2 (P y) j v).ne') fun a => tF j v a
  have cc : ∀ j, CV C fun y => ctD (fun j => l j y) (F y) j := fun j => cv_smul hC (hC.con _ (isAlgebraic_natCast _).inv) (CV.sum hC (cn j))
  have cp : CV C fun y => pD (fun j => l j y) (F y) := cv_smul hC (hC.con _ (isAlgebraic_natCast _).inv) (CV.sum hC cc)
  refine ⟨φ, ⟨c.1, c.2.1, fun i => cp i, fun y => p_sg J2 (P y) ne, fun y j => p_lp J2 (P y) ne j, h1, h2⟩, fun j0 A => ?_⟩
  unfold IsFrameMap IsWideFrameMap; simp only [frame_vertexWeights]

/-- The first sentence of Step 12.a for a class of functions. Hand proof and fidelity: see `forms_and_vertex_flags_do_not_matter`. -/
theorem forms_and_flags_of_class (d : ℕ) [NeZero d] (hd : 4 ≤ d) {S : Type} {G : Set (I × S → ℝ)} (hG : KCls G) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ bc G) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {v v' : ∀ j, Fin d → V j} (c : IsChoice (bc G) L F l v) (c' : IsChoice (bc G) L F l' v') {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) (hA' : IsFrameMap F l' v' j0 A') :
    HomotopicToOneConstant j0 G A ↔ HomotopicToOneConstant j0 G A' := by
  obtain ⟨φ, W, e⟩ := choice_is_wide d hG.toHCls.bc J2 tF c
  obtain ⟨φ', W', e'⟩ := choice_is_wide d hG.toHCls.bc J2 tF c'
  exact choices_of_class d hd hG J2 tF sys W W' ((e j0 A).1 hA) ((e' j0 A').1 hA')

/-- **Step 12.a, first sentence, as printed.** Printed: "Whether Ω is null does not depend on the choice of tame forms ℓ_j and of the vertex flags."
Hand proof: `choices_do_not_matter` for the two wide choices of `choice_is_wide`. Fidelity: the definition of the joint frame map is literally that of Section 12.1 (`frame`, `IsFrameMap`), for a tame family of systems over any semialgebraic `S`, realized or not. Same words. -/
theorem forms_and_vertex_flags_do_not_matter (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) (sys : ∀ y, IsSystem d L (F y))
    {l l' : J → S → Fin (d + 1) → ℝ} {v v' : ∀ j, Fin d → V j} (c : IsChoice (SemialgebraicFunctions S) L F l v) (c' : IsChoice (SemialgebraicFunctions S) L F l' v') {A A' : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) (hA' : IsFrameMap F l' v' j0 A') :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A ↔ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A' := by
  obtain ⟨hG, e⟩ := sa_kcls hS
  rw [← e] at tF c c'
  exact forms_and_flags_of_class d hd hG J2 tF sys c c' hA hA'

/-- A linear bijection keeps the coefficients of a linear combination. Hand proof: linearity and injectivity. -/
theorem tr_comb {n d : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (z : Fin n → ℝ) (X : Fin d → Fin n → ℝ) (a : Fin d → ℝ) : T z = ∑ i, a i • T (X i) ↔ z = ∑ i, a i • X i := by
  constructor
  · intro h; apply T.injective; rw [h, map_sum]; simp only [map_smul]
  · intro h; rw [h, map_sum]; simp only [map_smul]

/-- **Step 12.a, last sentence.** Printed: "The map Ω does not change if tame linear bijections of E and positive factors are applied to the system, and the forms are transported."
Hand proof. Let F'_j(v) = k T(F_j(v)) with k > 0 and ℓ'_j(T z) = ℓ_j(z). Then σ'(T z) = σ(z), the scaled vectors of F' are the images under T of the scaled vectors of F, so are the means and the points with given weights, and M'_j = T M_j. So M_j = M_1 A_j if and only if M'_j = M'_1 A_j.
Fidelity. The first part is for the definition with p and vertex flags, the second for each point q, transported to T q, and all weights. The bijections and the factors may depend on `y` in any way, tame or not; so the statement is stronger than the print. The conclusion is that each `A` is the joint frame map of one side if and only if it is that of the other. -/
theorem frame_map_transport (d : ℕ) [NeZero d] {S : Type} {F F' : S → ∀ j, V j → Fin (d + 1) → ℝ} {l l' : J → S → Fin (d + 1) → ℝ} (T : S → (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) {k : S → ∀ j, V j → ℝ} (hk : ∀ y j v, 0 < k y j v ∧ F' y j v = k y j v • T y (F y j v))
    (hl : ∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) (j0 : J) (A : J → S → Matrix (Fin d) (Fin d) ℝ) :
    (∀ v, IsFrameMap F' l' v j0 A ↔ IsFrameMap F l v j0 A) ∧ ∀ q w, IsWideFrameMap F' l' (fun y => T y (q y)) w j0 A ↔ IsWideFrameMap F l q w j0 A := by
  have sc : ∀ y j v, scale (∑ i, l' i y) (F' y j v) = T y (scale (∑ i, l i y) (F y j v)) := fun y j v => by
    have h := (hk y j v).1.ne'
    unfold scale
    rw [(hk y j v).2, map_smul, dotProduct_smul, smul_eq_mul, smul_smul, sum_dotProduct, sum_dotProduct]
    simp only [hl]
    congr 1
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h, one_mul]
  have fm : ∀ y j, facetMean (fun j => l' j y) (F' y) j = T y (facetMean (fun j => l j y) (F y) j) := fun y j => by
    unfold facetMean; simp only [sc, map_smul, map_sum]
  have ce : ∀ y, centre (fun j => l' j y) (F' y) = T y (centre (fun j => l j y) (F y)) := fun y => by
    unfold centre; simp only [fm, map_smul, map_sum]
  have w1 : ∀ (q : S → Fin (d + 1) → ℝ) (w : ∀ j, S → Fin d → V j → ℝ) y j n, wideFrame (fun j => l' j y) (F' y) (T y (q y)) (fun j => w j y) j n = T y (wideFrame (fun j => l j y) (F y) (q y) (fun j => w j y) j n) := fun q w y j n => by
    unfold wideFrame; split_ifs
    · rw [fm, map_sub]
    · simp only [sc, map_sub, map_sum, map_smul]
  have w2 : ∀ (v : ∀ j, Fin d → V j) y j n, frame (fun j => l' j y) (F' y) v j n = T y (frame (fun j => l j y) (F y) v j n) := fun v y j n => by
    unfold frame; split_ifs
    · rw [fm, ce, map_sub]
    · simp only [sc, map_sub]
  constructor
  · intro v
    refine forall_congr' fun y => forall_congr' fun j => forall_congr' fun n => ?_
    simp only [w2]; exact tr_comb _ _ _ _
  · intro q w
    refine forall_congr' fun y => forall_congr' fun j => forall_congr' fun n => ?_
    simp only [w1]; exact tr_comb _ _ _ _

end choices

/-! ### Step 12.b: the walk -/

section walk

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- The list `x` of vectors of `ℝ^(d+1)` has the vertices of a `d`-polytope with the face list `P`, up to positive factors: it spans `ℝ^(d+1)`; the empty set and each single vector are faces; and `P` is the set of all faces. A face is the zero set of a linear form that is `≥ 0` on `x`. In the paper a `d`-polytope is a cone in `ℝ^(d+1)`, and its vertices are vectors up to positive factors. -/
structure IsPolytopeList (d : ℕ) {U : Type} (P : Set (Set U)) (x : U → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = d + 1
  pointed : ∅ ∈ P
  vertices : ∀ u, {u} ∈ P
  faces : ∀ Z, Z ∈ P ↔ ∃ q : Fin (d + 1) → ℝ, (∀ u ∈ Z, q ⬝ᵥ x u = 0) ∧ ∀ u, u ∉ Z → 0 < q ⬝ᵥ x u

/-- The lists of names `e j` are pairwise disjoint facets of a polytope with the face list `P`: a facet is a maximal proper face. -/
structure AreDisjointFacets {U : Type} (P : Set (Set U)) (e : ∀ j, V j → U) : Prop where
  inj : ∀ j, Function.Injective (e j)
  disjoint : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v'
  face : ∀ j, Set.range (e j) ∈ P
  proper : ∀ j, Set.range (e j) ≠ Set.univ
  maximal : ∀ j, ∀ Z ∈ P, Z ≠ Set.univ → Set.range (e j) ⊆ Z → Z = Set.range (e j)

/-- The face list of the facet `e`, read in the face list of the polytope. -/
def facesOf {U A : Type} (P : Set (Set U)) (e : A → U) : Set (Set A) := {Z | e '' Z ∈ P}

section one

variable {D : ℕ} {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : U → Fin (D + 2) → ℝ} {g : ∀ j, V j → Fin (D + 2) → ℝ}

/-- The vertex sets of faces of a polytope are the sets of its list. Hand proof: both are the zero sets of forms that are ≥ 0 on the vertices. -/
theorem vf_P (hx : IsPolytopeList (D + 1) P x) (Z : Set U) : Vf (E := EV (D + 2)) x Z ↔ Z ∈ P :=
  ⟨fun h => (hx.faces Z).2 (PT4.Coo.vf_dot' h), fun h => by obtain ⟨n, a, b⟩ := (hx.faces Z).1 h; exact PT4.Coo.vf_of_dot a b⟩

/-- A marked facet of a d-polytope spans a space of dimension d (in ℝ^{d+1}). Hand proof: a face that is not the whole polytope is covered by a face with rank one more; the cover of a maximal proper face is the polytope, of rank d + 1. -/
theorem rk_facet (hx : IsPolytopeList (D + 1) P x) (he : AreDisjointFacets P e) (j : J) : rk (E := EV (D + 2)) x (Set.range (e j)) = D + 1 := by
  obtain ⟨H, h1, h2, -, h4⟩ := PT4.GConv.cover ((vf_P hx _).2 (he.face j)) _ Set.univ rfl (PT4.GConv.vf_univ _) (lt_of_le_of_ne (Set.subset_univ _) (he.proper j))
  have h5 : H = Set.univ := by
    by_contra q
    exact h2.ne (he.maximal j H ((vf_P hx _).1 h1) q h2.subset).symm
  have h6 : rk (E := EV (D + 2)) x Set.univ = D + 2 := by unfold rk; rw [Set.image_univ]; exact hx.rank
  rw [h5, h6] at h4; omega

/-- The marked facets are facet lists. A step. -/
theorem facA_P (hx : IsPolytopeList (D + 1) P x) (he : AreDisjointFacets P e) {c : ∀ j, V j → ℝ} (hg : ∀ j v, 0 < c j v ∧ g j v = c j v • x (e j v)) (j : J) : FacA D (facesOf P (e j)) (g j) := by
  have gd : ∀ (n : Fin (D + 2) → ℝ) v, n ⬝ᵥ g j v = c j v * (n ⬝ᵥ x (e j v)) := fun n v => by rw [(hg j v).2, dotProduct_smul, smul_eq_mul]
  have t : ∀ Z, PT4.Dma.C1.Fc (m := D + 2) (g j) Z ↔ Z ∈ facesOf P (e j) := fun Z => by
    constructor
    · rintro ⟨n, a, b⟩
      refine (vf_P hx _).1 (PT4.Jk.face_face ((vf_P hx _).2 (he.face j)) (PT4.Coo.vf_of_dot (n := n) (fun v hv => ?_) fun v hv => ?_))
      · have := a v hv; rw [gd] at this; exact (mul_eq_zero.1 this).resolve_left (hg j v).1.ne'
      · have := b v hv; rw [gd] at this; exact (pos_iff_pos_of_mul_pos this).1 (hg j v).1
    · intro h
      obtain ⟨n, a, b⟩ := (hx.faces _).1 h
      refine ⟨n, fun v hv => ?_, fun v hv => ?_⟩
      · rw [gd, a _ ⟨v, hv, rfl⟩, mul_zero]
      · rw [gd]; refine mul_pos (hg j v).1 (b _ ?_)
        rintro ⟨v', h', q⟩; exact hv (he.inj j q ▸ h')
  refine ⟨?_, (t ∅).2 ?_, fun v => (t {v}).2 ?_, t⟩
  · have : Submodule.span ℝ (Set.range (g j)) = Submodule.span ℝ (x '' Set.range (e j)) := by
      refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le]
      · rintro _ ⟨v, rfl⟩; rw [(hg j v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v, rfl⟩, rfl⟩)
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        have h : x (e j v) = (c j v)⁻¹ • g j v := by rw [(hg j v).2, smul_smul, inv_mul_cancel₀ (hg j v).1.ne', one_smul]
        rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    exact (congrArg (fun W : Submodule ℝ (Fin (D + 2) → ℝ) => finrank ℝ W) this).trans (rk_facet hx he j)
  · show e j '' ∅ ∈ P; rw [Set.image_empty]; exact hx.pointed
  · show e j '' {v} ∈ P; rw [Set.image_singleton]; exact hx.vertices _

/-- The facet forms of the polytope are forms in position for the marked facets. A step. -/
theorem forms_P (hx : IsPolytopeList (D + 1) P x) (he : AreDisjointFacets P e) {c : ∀ j, V j → ℝ} (hg : ∀ j v, 0 < c j v ∧ g j v = c j v • x (e j v)) : ∃ m : J → EV (D + 2), PosMD g m ∧ ∀ j, Fm (D := D) x (Set.range (e j)) (m j) := by
  choose m hm using fun j => fm_ex ((vf_P hx _).2 (he.face j))
  have gd : ∀ (n : EV (D + 2)) j v, n ⬝ᵥ g j v = c j v * (n ⬝ᵥ x (e j v)) := fun n j v => by rw [(hg j v).2, dotProduct_smul, smul_eq_mul]
  refine ⟨m, ⟨fun j v => ?_, fun i j ij v => ?_⟩, hm⟩
  · rw [gd, ((hm j).z _).2 ⟨v, rfl⟩, mul_zero]
  · rw [gd]; refine mul_pos (hg j v).1 (lt_of_le_of_ne ((hm i).nn _) fun q => ?_)
    obtain ⟨v', h'⟩ := ((hm i).z _).1 q.symm
    exact he.disjoint i j ij v' v h'

end one

/-- Marked facets of a polytope are a system. Printed (Section 12.1): "the systems are the lists of vertices of m pairwise disjoint facets of d-polytopes". Hand proof: a form of a face of the facet, plus a large multiple of the form of the facet, is a form of the same face of the polytope; and the facet forms are in position. Fidelity: the direction "facets are a system". -/
theorem facets_are_a_system (d : ℕ) [NeZero d] {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : U → Fin (d + 1) → ℝ} (hx : IsPolytopeList d P x) (he : AreDisjointFacets P e) {g : ∀ j, V j → Fin (d + 1) → ℝ} {c : ∀ j, V j → ℝ} (hg : ∀ j v, 0 < c j v ∧ g j v = c j v • x (e j v)) :
    IsSystem d (fun j => facesOf P (e j)) g := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨m, hm, -⟩ := forms_P hx he hg
  exact ⟨fun j => facetList_iff.2 (facA_P hx he hg j), m, forms_iff.2 hm⟩

/-- **Step 12.b for a class of functions** and a non-empty parameter set. Hand proof and fidelity: see `walk`. -/
theorem walk_of_class (d : ℕ) [NeZero d] (hd : 4 ≤ d) {S : Type} [Nonempty S] {G : Set (I × S → ℝ)} (hG : KCls G) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ bc G)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ bc G) {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v))
    {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (ch : IsChoice (bc G) (fun j => facesOf P (e j)) F l v) {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) : HomotopicToOneConstant j0 G A := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have hB := hG.toHCls.bc
  have K : ∀ y j, FacA D (facesOf P (e j)) (F y j) := fun y j => facA_P (hx y) he (hF y) j
  have Pl : ∀ y, PosMD (F y) fun j => l j y := fun y => forms_iff.1 (ch.2.1 y)
  let y0 : S := Classical.arbitrary S
  have cr : ∀ j, PT4.Mx.CrnX (facesOf P (e j)) (v j) := fun j => by
    have h := (facets_are_a_system (D + 1) (hx y0) he (hF y0)).1 j
    exact (flag_iff h.pointed (univ_mem h)).1 (ch.2.2 j)
  have hl : ∀ y j, Fm (D := D) (x y) (Set.range (e j)) (l j y) := fun y j => by
    obtain ⟨m, m1, m2⟩ := forms_P (hx y) he (hF y)
    obtain ⟨β, b0, hb⟩ := prop J2 (K y) m1 (Pl y) j
    exact ⟨fun u => by rw [hb]; exact mul_nonneg b0.le ((m2 j).nn u), fun u => by rw [hb, mul_eq_zero, or_iff_right b0.ne']; exact (m2 j).z u⟩
  have key := core (D := D) (by omega) J2 hG (x := x) (fun u a => tx u a) (fun y => by unfold rk; rw [Set.image_univ]; exact (hx y).rank) (fun y => (vf_P (hx y) _).2 (hx y).pointed) (fun y y' Z => (vf_P (hx y) Z).trans (vf_P (hx y') Z).symm) (dm := fun _ => D) he.inj he.disjoint
    (fun y j => rk_facet (hx y) he j) (l := l) (fun j a => ch.1 j a) hl (g := F) (c := c) hF (L := fun j => facesOf P (e j)) (fun y j Z => vf_P (hx y) _) cr
  obtain ⟨A', a1, a2⟩ := (nfr_iff hB hG.cls J2 j0 (fun j v a => tF j v a) (fun j a => ch.1 j a) Pl K cr).2 key
  obtain ⟨A0, -, un, -⟩ := (frame_map_of_class (D + 1) J2 hB tF (fun y => facets_are_a_system (D + 1) (hx y) he (hF y)) j0).2 l v ch
  rw [un A hA, ← un A' fun y j n => by simp only [frame_eq]; exact a1 y j n]
  exact null_iff.2 a2

/-- **Step 12.b, the walk.** Printed: "Let X_y, y ∈ S, be a tame family of d-polytopes with one lattice, over any semialgebraic set S, and let F_1, …, F_m, m ≥ 2, be pairwise disjoint facets of the X_y. Then their joint frame map is null."
Hand proof. Scale all vertices to σ = 1. A point x_j of the boundary and a frame β_j stand for the facet F_j; seen from an interior point, different boundary points have different directions. Move the pairs from (c_j, frame of the vertex flag) to the frame of a complete flag of the polytope with a point at the height s_j in its 2-face, then along neighbour flags to one flag ψ; the heights are pairwise different, so the points do not meet. At the end all coordinates in the basis of ψ are constant. This is the library theorem `PT4.Dw.core`, with `walk_all`; it needs that ℓ_j is a facet form of X_y: two forms that are 0 on the facet are multiples of each other, and the factor is positive on another marked facet. The joint frame map is unique, so the map of the library is the given `A`. For an empty `S` each map is null.
Fidelity. `x y` lists the vertex vectors of `X_y` in ℝ^(d+1), tame in `y`, with one face list `P` for all `y`. The vectors of the marked facets are `F y j v`, tame positive multiples of the vertex vectors; the paper has vertices up to positive factors. The conclusion holds for EACH choice of tame forms and of vertex flags, and by `walk_wide` for each wide choice. In the library the points move with all heights at once; the paper moves one point after the other. -/
theorem walk (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v))
    {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (ch : IsChoice (SemialgebraicFunctions S) (fun j => facesOf P (e j)) F l v) {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A := by
  obtain ⟨hG, q⟩ := sa_kcls hS
  rcases isEmpty_or_nonempty S with h | h
  · obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    exact null_empty hG.cls _
  · rw [← q] at tx tF ch
    exact walk_of_class d hd hG J2 tx hx he tF hF ch hA

/-- **Step 12.b for each wide choice.** Printed: the same words, with the sentence of the proof: "By Step 12.a we may use q for p and the frames β(φ_j)". Hand proof: `walk` for one choice, which exists, and `choices_do_not_matter`. Fidelity: as for `walk`, for each tame point `q` and all tame points in the faces of the flags. -/
theorem walk_wide (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S) {c : S → ∀ j, V j → ℝ} (hF : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v))
    {l : J → S → Fin (d + 1) → ℝ} {q : S → Fin (d + 1) → ℝ} {φ : ∀ j, Fin d → Set (V j)} {w : ∀ j, S → Fin d → V j → ℝ} (W : IsWideChoice (SemialgebraicFunctions S) (fun j => facesOf P (e j)) F l q φ w) {j0 : J} {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsWideFrameMap F l q w j0 A) :
    HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A := by
  have sys := fun y => facets_are_a_system d (hx y) he (hF y)
  rcases S.eq_empty_or_nonempty with h0 | ne
  · subst h0
    obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    exact null_empty (sa_kcls hS).1.cls _
  obtain ⟨⟨l', v', c'⟩, h⟩ := tame_joint_frame_map d hS ne J2 tF sys j0
  obtain ⟨A', -, -, a, -⟩ := h l' v' c'
  obtain ⟨φ', W', e'⟩ := choice_is_wide d (semialgebraic_cls hS) J2 tF c'
  exact (choices_do_not_matter d hd hS J2 tF sys W W' hA ((e' j0 _).1 a)).2 (walk d hd hS J2 tx hx he tF hF c' a)

/-- **Step 12.c, "a tame family is enough".** Printed: "Let S be a closed basic set, and let X_y, y ∈ S, be a tame family of d-polytopes with one lattice and with pairwise disjoint facets F_{1,y}, …, F_{m,y}, m ≥ 2, that form a regular family of systems. Then this family of systems is realized."
Hand proof. By `walk` the joint frame map of the regular family is null for one choice of the forms and vertex flags. By the direction "if" of Theorem H (`joint_every_dimension`) the family is realized. The proof of Theorem H in the library does not use this theorem, so there is no circle; its approximation step is `PT4.Dx.ext_model`.
Fidelity. The statement is the printed one: `F` is a regular family of systems with the face lists `L`, and its vectors are positive multiples of the vertex vectors of the marked facets of the tame family `x y`. "Realized" is Definition 1.5 for d-polytopes (`IsRealized`). Two differences: `S` need not be closed, so the theorem is stronger; `S` is not empty, as for every basic set of families in the paper (for an empty `S` no family is realized, because a shape space is not empty). The PROOF is not the printed one: the paper moves the unmarked vertices of `X_y` to regular functions and uses this step for Theorem H; here the step follows from Theorem H. -/
theorem tame_family_is_enough (d : ℕ) [NeZero d] (hd : 4 ≤ d) {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {U : Type} [Fintype U] {P : Set (Set U)} {e : ∀ j, V j → U} {x : S → U → Fin (d + 1) → ℝ} (tx : ∀ u a, (fun y => x y u a) ∈ SemialgebraicFunctions S)
    (hx : ∀ y, IsPolytopeList d P (x y)) (he : AreDisjointFacets P e) {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) {c : S → ∀ j, V j → ℝ} (hc : ∀ y j v, 0 < c y j v ∧ F y j v = c y j v • x y (e j v)) : IsRealized d F := by
  have sys := fun y => facets_are_a_system d (hx y) he (hc y)
  have eL : (fun j => facesOf P (e j)) = L := funext fun j => Set.ext fun Z => ((sys ⟨_, ne.some_mem⟩).1 j).faces Z |>.trans (((hF.2 ⟨_, ne.some_mem⟩).1 j).faces Z).symm
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have reg : IsSemialgebraic S ∧ ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S := by
    obtain ⟨E, H, hS'⟩ := hS
    have hS' : S = PT4.Ari.Basic E H := hS'
    subst hS'
    refine ⟨?_, fun j v a => ?_⟩
    · exact PT4.Jc.dn_to (PT4.Jc.basic_dn E H)
    · show _ ∈ PT4.Jf.CsF (PT4.Ari.Basic E H)
      rw [PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _)]
      exact PT4.Jc.expl_cd (.reg (hF.1 j v a))
  obtain ⟨⟨l, v, ch⟩, h⟩ := joint_frame_map_exists d hS ne J2 hF j0
  obtain ⟨A, hA, -⟩ := h _ l v ch
  exact ((joint_every_dimension d hd hS ne J2 hF j0).1).2 ⟨l, v, A, ch, hA, walk d hd reg.1 J2 tx hx he reg.2 hc (by rw [eL]; exact ch) hA⟩

end walk

end MarkedFacets.Marked.StepTwelve
