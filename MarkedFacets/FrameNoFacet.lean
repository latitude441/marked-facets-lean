/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FrameData

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The joint frame map when no marked face is a facet

NOT PRINTED IN THE PAPER: "Theorem D holds for all d ≥ 4, and a joint frame map can be defined for all d ≥ 4 and, with fewer columns, for marked faces of any dimensions."

HAND PROOF. Scale all vectors to σ = ∑ l_k = 1. In the face j with r_j = dim F_j take r_j + 1 vertices with independent vectors, a vertex a and the ends of r_j edges at a; the face lists are fixed, so the same names serve all y. The columns M_j = (c_j - p, b_1 - a, …) are independent vectors of ker σ, by the argument of Section 8.2, and c_i - p is not a positive multiple of c_j - p. If no face is a facet, no M_j is a basis of ker σ, and further vertices of a facet are not at hand, because the face lattice of the whole polytope is not fixed. So measure the frames in any basis of ker σ. Two bases differ by a matrix g in GL_d(ℝ), which takes the list (B_j) to (g B_j). The class of the list under this action does not depend on the basis; this is Ω(y). It is continuous: near y₀ take a linear map P of E to ℝ^d whose kernel is spanned by a vector e with σ_(y₀)(e) ≠ 0. For y near y₀ also σ_y(e) ≠ 0, so P is a bijection from ker σ_y to ℝ^d, and the matrices of the P(M_j) are continuous in y.

LEAN. `FrameLists d r` is the set of the lists of matrices with d rows and r j + 1 columns, with independent columns and different first directions. For d = 4 and facets it is the space 𝒲_m without the condition B_1 = 1. `FrameClasses d r` is its quotient by GL_d(ℝ), with the quotient topology. `system_frame_map_any` has the setting of Section 8.2: only the lists F_j, with fixed face lists, and the continuous forms l_j; none of the faces has to be a facet and no common face lattice is assumed. It gives the names, the columns and the continuous map Ω, and says that every basis of ker σ_y measures Ω(y). If a face j₀ is a facet, the basis M_(j₀) gives the list (A_j) with A_(j₀) = 1 of the printed definition and of `system_frame_map_exists`.
POINT FOR THE READER. Here the values are classes under GL_d(ℝ), not matrices in one basis; the paper does not print a definition for this case. The forms l_j are data: for a smaller face they are not unique. That Ω is an invariant up to homotopy, or decides which systems are realized, is not claimed by the paper and is not here.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `system_frame_map_any` SAME, with this point: the paper prints no definition for this case, and the values (lists of matrices up to one change of basis) are the reading of this file. That a marked facet gives the printed list with A_1 = 1 is not a theorem here. `inChart_equiv` WEAKER: only the independence of the coordinates. `frame_class_map` WEAKER: the independence and the different directions are hypotheses; `system_frame_map_any` proves them.

Reader, against the printed text: `system_frame_map_any` DIFFERENT: the paper has no such passage.
-/

open Module Matrix Filter Topology
open Matrix Filter Topology
open PT4.GConv (Vf rk)

namespace MarkedFacets.Remarks

section classes
variable {J : Type}

/-- The lists `(B_j)` of real matrices with `d` rows and `r j + 1` columns, each with independent columns, such that for `i ≠ j` the first column of `B_i` is not a positive multiple of the first column of `B_j`. -/
abbrev FrameLists (d : ℕ) (r : J → ℕ) : Type :=
  {B : ∀ j, Matrix (Fin d) (Fin (r j + 1)) ℝ // (∀ j, LinearIndependent ℝ (B j).col) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (B i).col 0 ≠ t • (B j).col 0}

/-- Two lists are equivalent if one invertible matrix `g` takes each `B_j` to `g B_j`: a change of the basis in which the frames are measured. -/
def frameSetoid (d : ℕ) (r : J → ℕ) : Setoid (FrameLists d r) where
  r B B' := ∃ g : GL (Fin d) ℝ, ∀ j, B'.1 j = g.1 * B.1 j
  iseqv :=
    { refl := fun B => ⟨1, fun j => by simp⟩
      symm := fun {B B'} ⟨g, h⟩ => ⟨g⁻¹, fun j => by rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]⟩
      trans := fun {B B' B''} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun j => by rw [h', h, Units.val_mul, Matrix.mul_assoc]⟩ }

/-- The space of the lists of frames up to the choice of one basis, with the quotient topology. -/
abbrev FrameClasses (d : ℕ) (r : J → ℕ) : Type := Quotient (frameSetoid d r)

end classes

section chart
variable {E : Type} [AddCommGroup E] [Module ℝ E] {J : Type} {d : ℕ} {r : J → ℕ} {s : E →ₗ[ℝ] ℝ}

/-- The frames of `ker s`, written in the coordinates `φ`. -/
def inChart (φ : LinearMap.ker s ≃ₗ[ℝ] (Fin d → ℝ)) (N : ∀ j, Fin (r j + 1) → LinearMap.ker s) (li : ∀ j, LinearIndependent ℝ (N j)) (dir : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → N i 0 ≠ t • N j 0) : FrameLists d r :=
  ⟨fun j => Matrix.of fun k i => φ (N j i) k, fun j => (li j).map' φ.toLinearMap φ.ker, fun i j n t ht h => dir i j n t ht (φ.injective (by rw [map_smul]; exact h))⟩

theorem inChart_equiv (φ φ' : LinearMap.ker s ≃ₗ[ℝ] (Fin d → ℝ)) (N : ∀ j, Fin (r j + 1) → LinearMap.ker s) (li : ∀ j, LinearIndependent ℝ (N j)) (dir : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → N i 0 ≠ t • N j 0) :
    (Quotient.mk (frameSetoid d r) (inChart φ N li dir)) = Quotient.mk (frameSetoid d r) (inChart φ' N li dir) := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := φ.symm.trans φ'
  refine Quotient.sound ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, fun j => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · ext k i
    have h : LinearMap.toMatrix' e.toLinearMap *ᵥ φ (N j i) = φ' (N j i) := by
      rw [LinearMap.toMatrix'_mulVec]; simp [e]
    exact (congrFun h k).symm

end chart

section maps
variable {S : Type} [TopologicalSpace S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Type}

/-- Frames in the hyperplanes `ker (s y)` that are continuous in `y` give a continuous map to the classes of the lists of frames; it is measured in any basis of `ker (s y)`. -/
theorem frame_class_map {d : ℕ} (hd : finrank ℝ E = d + 1) {r : J → ℕ} {s : S → E →ₗ[ℝ] ℝ} (sc : ∀ e, Continuous fun y => s y e) (s0 : ∀ y, ∃ e, s y e ≠ 0) {M : S → ∀ j, Fin (r j + 1) → E} (Mc : ∀ j i, Continuous fun y => M y j i)
    (M0 : ∀ y j i, s y (M y j i) = 0) (li : ∀ y j, LinearIndependent ℝ (M y j)) (dir : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → M y i 0 ≠ t • M y j 0) :
    ∃ Ω : S → FrameClasses d r, Continuous Ω ∧
      ∀ y (b : Fin d → E), LinearIndependent ℝ b → (∀ k, s y (b k) = 0) → ∃ A : FrameLists d r, (∀ j i, M y j i = ∑ k, A.1 j k i • b k) ∧ Ω y = Quotient.mk (frameSetoid d r) A := by
  classical
  let N : ∀ y j, Fin (r j + 1) → LinearMap.ker (s y) := fun y j i => ⟨M y j i, M0 y j i⟩
  have Nl : ∀ y j, LinearIndependent ℝ (N y j) := fun y j => LinearIndependent.of_comp (LinearMap.ker (s y)).subtype (li y j)
  have Nd : ∀ y i j, i ≠ j → ∀ t : ℝ, 0 < t → N y i 0 ≠ t • N y j 0 := fun y i j n t ht h => dir y i j n t ht (congrArg Subtype.val h)
  have kd : ∀ y, finrank ℝ (LinearMap.ker (s y)) = d := fun y => by
    obtain ⟨e, he⟩ := s0 y
    have h1 := LinearMap.finrank_range_add_finrank_ker (s y)
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective (f := s y) fun h => he (by rw [h]; rfl)), finrank_top, finrank_self, hd] at h1
    omega
  let φ : ∀ y, LinearMap.ker (s y) ≃ₗ[ℝ] (Fin d → ℝ) := fun y => LinearEquiv.ofFinrankEq _ _ (by rw [kd, finrank_fin_fun])
  refine ⟨fun y => Quotient.mk _ (inChart (φ y) (N y) (Nl y) (Nd y)), continuous_iff_continuousAt.2 fun y0 => ?_, fun y b bl b0 => ?_⟩
  · obtain ⟨e, he⟩ := s0 y0
    let pr : E →ₗ[ℝ] LinearMap.ker (s y0) := LinearMap.codRestrict _ (LinearMap.id - ((s y0 e)⁻¹ • s y0).smulRight e) fun x => by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
      field_simp; ring
    let P : E →ₗ[ℝ] (Fin d → ℝ) := (φ y0).toLinearMap.comp pr
    have Pk : ∀ x, P x = 0 → x = ((s y0 e)⁻¹ * s y0 x) • e := fun x h => by
      have h1 : pr x = 0 := (φ y0).map_eq_zero_iff.1 h
      have h2 := congrArg Subtype.val h1
      exact sub_eq_zero.1 h2
    let U : Set S := {y | s y e ≠ 0}
    have oU : IsOpen U := isOpen_ne_fun (sc e) continuous_const
    have inj : ∀ y : U, Function.Injective (P.comp (LinearMap.ker (s y)).subtype) := fun y => by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 := Pk x.1 hx
      have h2 : s y x.1 = 0 := x.2
      rw [h1, map_smul, smul_eq_mul] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_right y.2
      exact Subtype.ext (by rw [h1, h3, zero_smul]; rfl)
    let ψ : ∀ y : U, LinearMap.ker (s y) ≃ₗ[ℝ] (Fin d → ℝ) := fun y => LinearEquiv.ofInjectiveOfFinrankEq (P.comp (LinearMap.ker (s y)).subtype) (inj y) (by rw [kd, finrank_fin_fun])
    have ψe : ∀ (y : U) x, ψ y x = P x.1 := fun y x => rfl
    have c : Continuous fun y : U => inChart (ψ y) (N y) (Nl y) (Nd y) := by
      refine Continuous.subtype_mk (continuous_pi fun j => continuous_matrix fun k i => ?_) _
      exact (continuous_apply k).comp (P.continuous_of_finiteDimensional.comp ((Mc j i).comp continuous_subtype_val))
    have e1 : U.domRestrict (fun y => (Quotient.mk (frameSetoid d r) (inChart (φ y) (N y) (Nl y) (Nd y)))) = fun y : U => Quotient.mk _ (inChart (ψ y) (N y) (Nl y) (Nd y)) :=
      funext fun y => inChart_equiv _ _ _ _ _
    have c1 : ContinuousOn (fun y => (Quotient.mk (frameSetoid d r) (inChart (φ y) (N y) (Nl y) (Nd y)))) U := continuousOn_iff_continuous_domRestrict.2 (by rw [e1]; exact continuous_quot_mk.comp c)
    exact c1.continuousAt (oU.mem_nhds he)
  · let b' : Fin d → LinearMap.ker (s y) := fun k => ⟨b k, b0 k⟩
    have bl' : LinearIndependent ℝ b' := LinearIndependent.of_comp (LinearMap.ker (s y)).subtype bl
    let B : Basis (Fin d) ℝ (LinearMap.ker (s y)) := basisOfLinearIndependentOfCardEqFinrank' b' bl' (by rw [kd, Fintype.card_fin])
    refine ⟨inChart B.equivFun (N y) (Nl y) (Nd y), fun j i => ?_, inChart_equiv _ _ _ _ _⟩
    have h := congrArg Subtype.val (B.sum_equivFun (N y j i))
    rw [Submodule.coe_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    show B.equivFun (N y j i) k • (B k).1 = _
    rw [show B k = b' k by simp [B]]; rfl

/-- **Systems in which no marked face has to be a facet.** Only the lists `F_j` are given, each with a fixed face list; no polytope with one face lattice contains them. The marked faces have any dimensions `r j`.
There are names `c j` of `r j + 1` vertices, the same for all `y`. The columns `M_j = (c_j - p, b_1 - a, …)`, `r j + 1` for the face `j`, are independent in `ker σ`, `σ = ∑ l`, a space of dimension `d`. Measured in one basis of `ker σ` they are a list of matrices with `d` rows and `r j + 1` columns.
The joint frame map `Ω` takes `y` to this list, up to the choice of the basis. It is continuous, and any basis of `ker σ` gives it. -/
theorem system_frame_map_any [Nonempty S] {d : ℕ} (hd : finrank ℝ E = d + 1) [Fintype J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] {F : S → ∀ j, V j → E} (Fc : ∀ j v, Continuous fun y => F y j v)
    (ext : ∀ y j v, Vf (F y j) {v}) (lat : ∀ j y y' Z, Vf (F y j) Z ↔ Vf (F y' j) Z) {l : S → J → E →ₗ[ℝ] ℝ} (lc : ∀ j e, Continuous fun y => l y j e) (l0 : ∀ y j v, l y j (F y j v) = 0) (l1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (F y j v)) :
    ∃ (r : J → ℕ) (c : ∀ j, Fin (r j + 1) → V j), (∀ y j, rk (F y j) Set.univ = r j + 1) ∧ (∀ y j (i : Fin (r j)), Vf (F y j) {c j 0, c j i.succ}) ∧ (∀ y j, LinearIndependent ℝ fun i => F y j (c j i)) ∧
      ∃ (M : S → ∀ j, Fin (r j + 1) → E) (Ω : S → FrameClasses d r),
        (∀ y, M y = columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ) ∧
        (∀ y j, LinearIndependent ℝ (M y j) ∧ ∀ i, ∑ k, l y k (M y j i) = 0) ∧ Continuous Ω ∧
        ∀ y (b : Fin d → E), LinearIndependent ℝ b → (∀ k, ∑ m, l y m (b k) = 0) →
          ∃ A : FrameLists d r, (∀ j i, M y j i = ∑ k, A.1 j k i • b k) ∧ Ω y = Quotient.mk (frameSetoid d r) A := by
  classical
  let y0 : S := Classical.arbitrary S
  have ln : ∀ y i j v, 0 ≤ l y i (F y j v) := fun y i j v => by by_cases h : i = j; exacts [by subst h; exact (l0 y i v).ge, (l1 y i j h v).le]
  have spos : ∀ y j v, 0 < ∑ k, l y k (F y j v) := fun y j v => by
    obtain ⟨i, hi⟩ := exists_ne j
    exact Finset.sum_pos' (fun k _ => ln y k j v) ⟨i, Finset.mem_univ _, l1 y i j hi v⟩
  have h0 : ∀ y j, Vf (F y j) ∅ := fun y j => ⟨∑ k, l y k, fun _ h => h.elim, fun v _ => by rw [LinearMap.sum_apply]; exact spos y j v⟩
  have oth := fun j => face_names (h0 y0 j) (ext y0 j) (PT4.GConv.vf_univ _) Set.univ_nonempty
  choose r c' b1 be b2' using oth
  let c : ∀ j, Fin (r j + 1) → V j := fun j i => (c' j i).1
  have b2 : ∀ j (z : V j → E), (∀ A, Vf (F y0 j) A → Vf z A) → LinearIndependent ℝ fun i => z (c j i) := b2'
  have li : ∀ y j, LinearIndependent ℝ fun i => F y j (c j i) := fun y j => b2 j _ fun A => (lat j y0 y A).1
  have rke : ∀ y j, rk (F y j) Set.univ = r j + 1 := fun y j => by rw [PT4.Dm.Prm.rk_eqB (lat j y0 y) (h0 y0 j) (PT4.GConv.vf_univ _), b1]
  have cons_eq : ∀ y j, (Fin.cons (unitVec (l y) (F y j (c j 0))) fun i => unitVec (l y) (F y j (c j i.succ)) : Fin (r j + 1) → E) = fun i => unitVec (l y) (F y j (c j i)) := fun y j => by
    funext i; refine Fin.cases rfl (fun i => rfl) i
  have sc : ∀ y j v (f : E →ₗ[ℝ] ℝ), f (unitVec (l y) (F y j v)) = (∑ k, l y k (F y j v))⁻¹ * f (F y j v) := fun y j v f => by simp [unitVec]
  have z0 : ∀ y j v, l y j (unitVec (l y) (F y j v)) = 0 := fun y j v => by rw [sc, l0, mul_zero]
  have z1 : ∀ y i j, i ≠ j → ∀ v, 0 < l y i (unitVec (l y) (F y j v)) := fun y i j nij v => by rw [sc]; exact mul_pos (inv_pos.2 (spos y j v)) (l1 y i j nij v)
  have z2 : ∀ y j v, ∑ k, l y k (unitVec (l y) (F y j v)) = 1 := fun y j v => unitVec_sum (spos y j v)
  have old := fun y => frame_every_dimension (F := fun j v => unitVec (l y) (F y j v)) (l := l y) (z0 y) (z1 y) (z2 y) r (fun j => c j 0) (fun j i => c j i.succ) (fun j => by rw [cons_eq]; exact unitVec_indep (fun i => spos y j _) (li y j))
  have uc : ∀ j v, Continuous fun y => unitVec (l y) (F y j v) := fun j v => unitVec_continuous lc (Fc j v) fun y => spos y j v
  have mc : ∀ j, Continuous fun y => faceMean (fun j v => unitVec (l y) (F y j v)) j := fun j => (continuous_finsetSum _ fun v _ => uc j v).const_smul _
  have pc : Continuous fun y => allMean (fun j v => unitVec (l y) (F y j v)) := (continuous_finsetSum _ fun j _ => mc j).const_smul _
  have cc : ∀ j i, Continuous fun y => columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) (fun j i => c j i.succ) j i := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [columns, Fin.cons_zero]; exact (mc j).sub pc
    · simp only [columns, Fin.cons_succ]; exact (uc j _).sub (uc j _)
  obtain ⟨Ω, o1, o2⟩ := frame_class_map (S := S) hd (r := r) (s := fun y => ∑ k, l y k) (fun e => by simp only [LinearMap.sum_apply]; exact continuous_finsetSum _ fun k _ => lc k e)
    (fun y => by
      obtain ⟨j⟩ : Nonempty J := inferInstance
      obtain ⟨v⟩ : Nonempty (V j) := inferInstance
      exact ⟨F y j v, by rw [LinearMap.sum_apply]; exact (spos y j v).ne'⟩) cc
    (fun y j i => by rw [LinearMap.sum_apply]; exact (old y).1 j i) (fun y j => (old y).2.1 j)
    (fun y i j nij t ht h => directions_differ (z0 y) (z1 y) (z2 y) (fun j => c j 0) nij ht h)
  exact ⟨r, c, rke, fun y j i => (lat j y0 y _).1 (be j i), li, fun y => columns (fun j v => unitVec (l y) (F y j v)) r (fun j => c j 0) fun j i => c j i.succ, Ω, fun y => rfl, fun y j => ⟨(old y).2.1 j, (old y).1 j⟩, o1,
    fun y b bl b0 => o2 y b bl fun k => by rw [LinearMap.sum_apply]; exact b0 k⟩

end maps

end MarkedFacets.Remarks
