/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointFrameContinuous

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12.1: the joint frame map of a tame family, over any semialgebraic set

PRINTED (Section 12.1): "In this section a function on a semialgebraic set is called tame if it is continuous and semialgebraic, with real algebraic coefficients. A vector, a matrix, a linear form or a homotopy is tame if its coordinates are tame functions." "So Ω = (A_1, …, A_m) is a map into the space W_m of the lists (B_1, …, B_m) of invertible d × d matrices with B_1 = 1 such that for i ≠ j the first column of B_i is not a positive multiple of the first column of B_j."

HAND PROOF
(a) A class C of functions on S is given that has the algebraic constants and is closed under sums, products, inverses of functions without zeros, and square roots of positive functions. Take one point y0. The face list of F_j at y0 gives a vertex flag, and the same list holds at each y. The facet forms ℓ_j can be chosen with coefficients in C (library theorem `forms_clsD`).
(b) At one y scale the vectors to σ = 1. The columns of the frame M_j are then differences of scaled vertices and means. The columns of M_1 are independent and all columns of M_j are in ker σ, so M_j = M_1 A_j for exactly one A_j. The list (A_j) is in W_m by the proof of Step 8.a (library theorem `frame_every_dimension`).
(c) The entries of the frames are sums and products of functions of C and of inverses of σ(F_j v) > 0. So they are in C.
(d) The entries of A_j are the coordinates of columns of M_j in the basis M_1. By Cramer's rule with the Gram matrix of M_1, whose determinant is not 0, they are in C.
(e) For a semialgebraic S the tame functions are such a class. Tame functions are continuous, so Ω is continuous.

FIDELITY. `tame_joint_frame_map` is the printed statement for a non-empty semialgebraic S (basic or not, closed or not) and for any tame family of systems with fixed face lists; no regularity is asked. It gives existence of tame forms and flags, and for EACH choice of them: exactly one map Ω, values in W_m, continuity, tame entries. The centres c_j and the point p are the means, as in the definition in the paper. Differences: S is not empty; the reference facet j0 is any facet (the paper has the first one). That the property "null-homotopic" does not depend on the choices is another statement; it is not in this module.
`frame_map_of_class` is the same for each class of functions, `frame_map_continuous_of_continuous` for continuous families over any non-empty space.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `tame_joint_frame_map` STRONGER than Section 12.1: every d ≥ 1 (the paper has d ≥ 4), every non-empty semialgebraic S, and the map is unique for each choice of the forms and flags.
* `frame_map_of_class` STRONGER: for each class of functions with the closure properties and each non-empty set S.
* `frame_map_continuous_of_continuous` STRONGER than the definition of the joint frame map in Section 8.2: every d ≥ 1 and every non-empty topological space S. For d = 4 a corner is a vertex flag, as Section 12.1 says.

Reader, against the printed text: `tame_joint_frame_map` STRONGER: every d ≥ 1, and the map is unique for each choice. `frame_map_of_class` STRONGER: every class of functions with the closure properties. `frame_map_continuous_of_continuous` STRONGER: every non-empty topological space S.
-/

open Module Matrix

namespace MarkedFacets.Marked.EveryDimension

open MarkedFacets.Challenge (IsBasic IsRegularOn IsSemialgebraic SemialgebraicFunctions)
open PT4.Jc (FunCls)

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {S : Type}

/-- **The joint frame map of a family with coordinates in a class of functions.** `S` is any non-empty parameter space and `C` any class of functions on `S` that has the algebraic constants and is closed under sums, products, inverses of functions without zeros and square roots of positive functions.
Hand proof: (a) to (d) of the first comment. Fidelity: the definition of the joint frame map in Section 12.1, for each class. -/
theorem frame_map_of_class (d : ℕ) [NeZero d] [Nonempty S] (J2 : 2 ≤ Fintype.card J) {C : Set (S → ℝ)} (hC : FunCls C) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (cF : ∀ j v a, (fun y => F y j v a) ∈ C) (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice C L F l v) ∧
    ∀ l v, IsChoice C L F l v → ∃ A : J → S → Matrix (Fin d) (Fin d) ℝ, IsFrameMap F l v j0 A ∧ (∀ A', IsFrameMap F l v j0 A' → A' = A) ∧ (∀ y, InW j0 fun j => A j y) ∧ ∀ j a b, (fun y => A j y a b) ∈ C := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  let y0 : S := Classical.arbitrary _
  have K : ∀ y j, PT4.Noc.FacA D (L j) (F y j) := fun y j => facetList_iff.1 ((sys y).1 j)
  have fl : ∀ {v : ∀ j, Fin (D + 1) → V j}, (∀ j, IsVertexFlag (L j) (v j)) ↔ ∀ j, PT4.Mx.CrnX (L j) (v j) := fun {v} => forall_congr' fun j =>
    flag_iff ((sys y0).1 j).pointed (univ_mem ((sys y0).1 j))
  constructor
  · choose v hv using fun j => PT4.Dw.crn_exD (K y0 j)
    obtain ⟨l, l1, l2⟩ := PT4.Dw.forms_clsD hC J2 (fun j a i => cF j a i) K hv fun y => (sys y).2.imp fun _ => forms_iff.1
    exact ⟨l, v, fun j i => l1 j i, fun y => forms_iff.2 (l2 y), fl.2 hv⟩
  · rintro l v c
    obtain ⟨-, P, hv⟩ := id c
    -- the frames at one point
    have key : ∀ y, LinearIndependent ℝ (frame (fun j => l j y) (F y) v j0) ∧ ∃ A : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j n, frame (fun j => l j y) (F y) v j n = ∑ i, A j i n • frame (fun j => l j y) (F y) v j0 i) ∧
        (∀ A' : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j n, frame (fun j => l j y) (F y) v j n = ∑ i, A' j i n • frame (fun j => l j y) (F y) v j0 i) → A' = A) ∧ InW j0 A := fun y => by
      let σ : Fin (D + 2) → ℝ := ∑ i, l i y
      let G : ∀ j, V j → Fin (D + 2) → ℝ := fun j a => scale σ (F y j a)
      let m : J → (Fin (D + 2) → ℝ) →ₗ[ℝ] ℝ := fun j => { toFun := fun x => l j y ⬝ᵥ x, map_add' := dotProduct_add _, map_smul' := fun c x => dotProduct_smul c _ x }
      have sp : ∀ j a, 0 < σ ⬝ᵥ F y j a := fun j a => by
        obtain ⟨i, hi⟩ := exists_ne j
        rw [show σ ⬝ᵥ F y j a = ∑ i, l i y ⬝ᵥ F y j a from sum_dotProduct _ _ _]
        refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, (P y).2 i j hi a⟩
        by_cases h : k = j
        · subst h; exact ((P y).1 k a).ge
        · exact ((P y).2 k j h a).le
      have mG : ∀ i j a, m i (G j a) = (σ ⬝ᵥ F y j a)⁻¹ * (l i y ⬝ᵥ F y j a) := fun i j a => by
        show l i y ⬝ᵥ ((σ ⬝ᵥ F y j a)⁻¹ • F y j a) = _
        rw [dotProduct_smul, smul_eq_mul]
      have li : ∀ j, LinearIndependent ℝ (Fin.cons (G j (v j 0)) fun i => G j (v j (Fin.succ i)) : Fin (D + 1) → Fin (D + 2) → ℝ) := fun j => by
        have h := (PT4.Dw.crn_li (K y j) (fl.1 hv j)).units_smul fun k => Units.mk0 _ (inv_ne_zero (sp j (v j k)).ne')
        convert h using 1
        funext k
        induction k using Fin.cases with
        | zero => rfl
        | succ k => rfl
      obtain ⟨-, -, h⟩ := MarkedFacets.Remarks.frame_every_dimension (F := G) (l := m) (fun j a => by rw [mG, (P y).1, mul_zero]) (fun i j n a => by rw [mG]; exact mul_pos (inv_pos.2 (sp j a)) ((P y).2 i j n a))
        (fun j a => by
          simp only [mG, ← Finset.mul_sum]
          rw [← sum_dotProduct]; exact inv_mul_cancel₀ (sp j a).ne') (fun _ => D) (fun j => v j 0) (fun j i => v j i.succ) li
      obtain ⟨-, A, a1, a2, a3, a4, a5⟩ := h j0 inferInstance (by simp)
      have col : ∀ j, frame (fun j => l j y) (F y) v j = MarkedFacets.Remarks.columns G (fun _ => D) (fun j => v j 0) (fun j i => v j i.succ) j := fun j => by
        funext i
        induction i using Fin.cases with
        | zero => exact ite_eq_left rfl
        | succ i => exact ite_eq_right (Fin.succ_ne_zero i)
      have un : ∀ A' : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j n, frame (fun j => l j y) (F y) v j n = ∑ i, A' j i n • frame (fun j => l j y) (F y) v j0 i) → A' = A := fun A' h' =>
        a2 A' fun j n => by have := h' j n; simp only [col] at this; exact this
      have ex : ∀ j n, frame (fun j => l j y) (F y) v j n = ∑ i, A j i n • frame (fun j => l j y) (F y) v j0 i := fun j n => by simp only [col]; exact a1 j n
      refine ⟨Fintype.linearIndependent_iff.2 fun t ht i => ?_, A, ex, un, fun j => ?_, a4, a5⟩
      · have := un (fun j => A j + Matrix.of fun i _ => t i) fun j n => by
          rw [ex j n]
          simp only [Matrix.add_apply, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
          rw [ht, add_zero]
        have := congrFun (congrFun (congrFun this j0) i) 0
        simpa using this
      · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 (a3 j))).ne_zero
    choose li A h1 h2 h3 using key
    refine ⟨fun j y => A y j, fun y => h1 y, fun A' h' => funext fun j => funext fun y => congrFun (h2 y (fun j => A' j y) (h' y)) j, h3, fun j a b => ?_⟩
    have nz : ∀ y j v, (∑ i, l i y) ⬝ᵥ F y j v ≠ 0 := fun y j v => by
      obtain ⟨i, hi⟩ := exists_ne j
      rw [sum_dotProduct]
      refine (Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, (P y).2 i j hi v⟩).ne'
      by_cases q : k = j
      · subst q; exact ((P y).1 k v).ge
      · exact ((P y).2 k j q v).le
    have me : ∀ {f g : S → ℝ}, f ∈ C → g ∈ C → (fun y => f y - g y) ∈ C := fun {f g} hf hg => by
      have := hC.add _ hf _ (hC.mul _ (hC.con (-1) isAlgebraic_one.neg) _ hg)
      simpa only [neg_one_mul, ← sub_eq_add_neg] using this
    have sc : ∀ j v a, (fun y => scale (∑ i, l i y) (F y j v) a) ∈ C := fun j v a => by
      simp only [scale, Pi.smul_apply, smul_eq_mul]
      refine hC.mul _ (hC.inv _ (cls_sum hC _ fun b _ => hC.mul _ ?_ _ (cF j v b)) (nz · j v)) _ (cF j v a)
      simp only [Finset.sum_apply]; exact cls_sum hC _ fun i _ => c.1 i b
    have mean : ∀ j a, (fun y => facetMean (fun j => l j y) (F y) j a) ∈ C := fun j a => by
      simp only [facetMean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact hC.mul _ (hC.con _ ((isAlgebraic_natCast _).inv)) _ (cls_sum hC _ fun v _ => sc j v a)
    have ce : ∀ a, (fun y => centre (fun j => l j y) (F y) a) ∈ C := fun a => by
      simp only [centre, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact hC.mul _ (hC.con _ ((isAlgebraic_natCast _).inv)) _ (cls_sum hC _ fun j _ => mean j a)
    have fr : ∀ j i a, (fun y => frame (fun j => l j y) (F y) v j i a) ∈ C := fun j i a => by
      by_cases q : i = 0
      · simp only [frame, q, ite_true, Pi.sub_apply]; exact me (mean j a) (ce a)
      · simp only [frame, q, ite_false, Pi.sub_apply]; exact me (sc _ _ a) (sc _ _ a)
    exact cls_coeff hC (fun i a => fr j0 i a) li (w := fun y => frame (fun j => l j y) (F y) v j b) (fun a => fr j b a) (c := fun y i => A y j i b) (fun y => h1 y j b) a

/-- The joint frame map of a continuous family over any non-empty topological space: continuous forms and vertex flags exist, and for each choice of them the one joint frame map is a continuous map into `W_m`. Hand proof: `frame_map_of_class` for the class of the continuous functions. -/
theorem frame_map_continuous_of_continuous (d : ℕ) [NeZero d] [TopologicalSpace S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (cF : Continuous F) (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice {f : S → ℝ | Continuous f} L F l v) ∧
    ∀ l v, IsChoice {f : S → ℝ | Continuous f} L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j := by
  obtain ⟨h1, h2⟩ := frame_map_of_class d J2 (cls_continuous S) (F := F) (fun j v a => (continuous_apply a).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))) sys j0
  refine ⟨h1, fun l v c => ?_⟩
  obtain ⟨A, a1, a2, a3, a4⟩ := h2 l v c
  exact ⟨fun y => ⟨fun j => A j y, a3 y⟩, Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => a4 j a b) _, a1, a2⟩

end

/-- Over a semialgebraic set the continuous functions with a semialgebraic graph are a class. A step. -/
theorem semialgebraic_cls {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsSemialgebraic S) : FunCls (SemialgebraicFunctions S) := by
  have e : SemialgebraicFunctions S = PT4.Jc.CD S := PT4.Jf.csF_eq (PT4.Jc.dn_of hS)
  rw [e]; exact PT4.Jf.cd_cls S

variable {ν J : Type} [Finite ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- **Section 12.1, the joint frame map of a tame family over a semialgebraic set.** Source: "So Ω = (A_1,…,A_m) is a map into the space W_m of the lists (B_1,…,B_m) of invertible d × d matrices with B_1 = 1 such that for i ≠ j the first column of B_i is not a positive multiple of the first column of B_j.
This is the joint frame map", with "A vector, a matrix, a linear form or a homotopy is tame if its coordinates are tame functions".
Hand proof: `frame_map_of_class` for the class of the tame functions (`semialgebraic_cls`).
Fidelity: `S` is any non-empty semialgebraic set, basic or not, closed or not; `F` is any tame family of systems with fixed face lists, regular or not. Tame forms and vertex flags exist; for each choice of them there is exactly one joint frame map; it is a continuous map into `W_m` and its entries are tame. -/
theorem tame_joint_frame_map (d : ℕ) [NeZero d] (hS : IsSemialgebraic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (tF : ∀ j v a, (fun y => F y j v a) ∈ SemialgebraicFunctions S)
    (sys : ∀ y, IsSystem d L (F y)) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    ∀ l v, IsChoice (SemialgebraicFunctions S) L F l v →
      ∃ A : S → {B : J → Matrix (Fin d) (Fin d) ℝ // InW j0 B}, Continuous A ∧ (∀ j a b, (fun y => (A y).1 j a b) ∈ SemialgebraicFunctions S) ∧
        IsFrameMap F l v j0 (fun j y => (A y).1 j) ∧ ∀ A', IsFrameMap F l v j0 A' → A' = fun j y => (A y).1 j := by
  have : Nonempty S := ne.to_subtype
  obtain ⟨h1, h2⟩ := frame_map_of_class d J2 (semialgebraic_cls hS) tF sys j0
  refine ⟨h1, fun l v c => ?_⟩
  obtain ⟨A, a1, a2, a3, a4⟩ := h2 l v c
  exact ⟨fun y => ⟨fun j => A j y, a3 y⟩, Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => (a4 j a b).1) _, a4, a1, a2⟩

end MarkedFacets.Marked.EveryDimension
