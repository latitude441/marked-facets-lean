/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MarkedFacets.StepTwelveContains
import MarkedFacets.CompactExact

/-!
# Hand proof and fidelity statement

=== PRINTED
The last sentences of Theorem H (the theorem on the joint position in every dimension d ≥ 4): "If S is compact, continuous forms ℓ_j and any homotopy to one constant are enough, and then F is realized without a model, that is, with S' = S and θ = id in Definition 1.5."

=== HAND PROOF
Let S be compact and let the joint frame map Ω, made with continuous forms and some vertex flags, be homotopic to one constant.
(1) By Step 12.a, with "continuous" for "tame", the same holds for the map Ω of a semialgebraic choice of the forms. This Ω is continuous and semialgebraic. The lists of invertible matrices with first columns on different rays form an open set (`isOpen_Wn`). By Step 8.d
for a compact set (approximation of the homotopy by polynomials) there is a semialgebraic homotopy in this open set from a constant to Ω, and after multiplication by the inverse of the first matrix it is a homotopy in W_m (`null_of_open_every`, `semialgebraic_homotopy_every`).
(2) S is closed. So by the main step of Section 12 there is over S itself a continuous semialgebraic family X_y of d-polytopes (cones over them) with one table, in which the F_j,y are pairwise disjoint facets, no other facet has vertices of two of them, and on each other facet the vertices off the F_j are
independent modulo the span of the vertices on the F_j (`PT4.De.fanAll`; the last two properties are (*)).
(3) By (*) the vertices of a facet Z of X_y stay in one hyperplane if only the unmarked vertices are moved. The form n_Z = Σ_c det(x_c, x_d) det(x_c, ·), c over the lists of d vertices of Z and x_d a fixed vertex off Z, is 0 on Z and positive at the other vertices, and this stays true for motions of
the unmarked vertices that are smaller than a positive continuous function δ on S (`ext_move_closed`).
(4) S is compact, so δ ≥ δ₀ > 0. By the theorem of Stone and Weierstrass there are polynomials over ℚ that differ from the coordinates of the unmarked vertices by less than δ₀ on S. Replace the coordinates by these polynomials. The marked vertices are the given vectors, which are regular on S; the
forms n_Z are sums of products of determinants, so they are regular too (`nF_reg_every`). So over S itself there is a regular family of d-polytopes with one lattice and with the facets F_j,y (`exact_of_null`).
(5) Theorem D over S gives one d-polytope P, a homeomorphism Θ : M(P) → S, regular in both directions, and in each realization w of P one linear bijection from the marked facets to F_y, y = Θ[w] (`exact_of_family`).
"Only if": by Theorem H the map Ω of a semialgebraic choice is homotopic to one constant by a semialgebraic homotopy. This is a continuous one, and Step 12.a takes it to the given choice.

=== FIDELITY
* `compact_every_dimension`: `IsBasic`, `IsRegularFamily`, `IsRealized` (Definition 1.5, with models), `IsFrameMap`, `HomotopicToOneConstant` are the definitions of Theorem H in JointStatement.lean. The choice of the forms is any continuous one, and the homotopy is any continuous one in W_m. The Lean statement holds for
each such choice, so it contains the printed one, where some choice is taken. Same words otherwise.
* `IsExactlyRealized d F`: Definition 1.5 with S' = S and θ = id. `exactly_four`: for d = 4 it is the definition of CompactExact.lean (the last sentence of Theorem G (a)). `realized_of_exactly`: it is a special case of `IsRealized`.
* `compact_exact_every_dimension`: over a compact S a family is realized if and only if it is realized without a model.
* Differences from the print: the empty set is excluded, as in Theorem H. No cited theorem is a hypothesis.
* `ext_move_closed`, `nF_reg_every`, `null_of_open_every`, `semialgebraic_homotopy_every`, `ray_iff_every`, `isOpen_Wn` repeat proofs of the library for a wider class of functions or for matrices of each size.
* Two limits of the theorem. For d = 3 it is false: the space of classes of a 3-polytope is connected, and a compact basic set need not be connected. Without the condition on the frame map it is false: over the circle a frame can turn once around.
* Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and STRONGER are the result. `compact_every_dimension` STRONGER: it has each continuous choice of the forms and of the flags, each facet as the first one, and also the converse for each choice. `compact_exact_every_dimension` SAME.

=== STATEMENTS
`compact_every_dimension` `compact_exact_every_dimension`
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MarkedFacets.Marked.CompactEveryDimension

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf
open PT4.Ari (Basic)
open MarkedFacets.Challenge (IsPolytope IsFacet Realization ShapeSpace classOf IsBasic IsBiregular IsSemialgebraic SemialgebraicFunctions SemialgebraicHomotopies ContinuousFunctions)
open MarkedFacets.Marked.EveryDimension
open MarkedFacets.Marked.StepTwelve (regular_tame null_continuous sa_kcls ct_kcls forms_and_flags_of_class)

/-! ### The space of the lists of matrices is open, and Step 8.d for it -/

section homotopy

/-- lists of `(D+1) × (D+1)` matrices -/
abbrev Lst (D : ℕ) (J : Type) : Type := J → Fin (D + 1) → Fin (D + 1) → ℝ

/-- invertible matrices, the first columns never on one ray -/
def Wn (D : ℕ) (J : Type) : Set (Lst D J) := {A | (∀ j, (Matrix.of (A j) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => A i a 0) ≠ t • fun a => A j a 0}

/-- Two vectors that are not 0 are on one ray if and only if `(b·b)a = (a·b)b` and `a·b ≥ 0`. Hand proof: if `a = tb`, both hold; conversely `a = ((a·b)/(b·b)) b`, and `a·b` is not 0 because `a` is not 0. -/
theorem ray_iff_every {n : ℕ} {a b : Fin n → ℝ} (a0 : a ≠ 0) (b0 : b ≠ 0) : (∃ t : ℝ, 0 < t ∧ a = t • b) ↔ (b ⬝ᵥ b) • a = (a ⬝ᵥ b) • b ∧ 0 ≤ a ⬝ᵥ b := by
  have bb : 0 < b ⬝ᵥ b := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm fun h => b0 (dotProduct_self_eq_zero.1 h))
  constructor
  · rintro ⟨t, t0, rfl⟩
    rw [smul_dotProduct, smul_eq_mul, smul_smul, mul_comm]
    exact ⟨rfl, by positivity⟩
  · rintro ⟨h1, h2⟩
    have ne : a ⬝ᵥ b ≠ 0 := fun h => by rw [h, zero_smul] at h1; exact (smul_ne_zero bb.ne' a0) h1
    refine ⟨(b ⬝ᵥ b)⁻¹ * (a ⬝ᵥ b), mul_pos (inv_pos.2 bb) (lt_of_le_of_ne h2 ne.symm), ?_⟩
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ bb.ne', one_smul]

/-- The space of these lists is open. Hand proof: the determinants are continuous, and by `ray_iff_every` "on one ray" is a closed condition on columns that are not 0. -/
theorem isOpen_Wn (D : ℕ) (J : Type) [Finite J] : IsOpen (Wn D J) := by
  have col : ∀ {A : Lst D J} {j}, (Matrix.of (A j) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ).det ≠ 0 → (fun a => A j a 0) ≠ 0 := fun h q => h (det_eq_zero_of_column_eq_zero 0 fun a => congrFun q a)
  have e : Wn D J = (⋂ j, {A : Lst D J | (Matrix.of (A j) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ).det ≠ 0}) ∩ ⋂ i, ⋂ j, {A : Lst D J | i ≠ j → ¬ (((fun a => A j a 0) ⬝ᵥ fun a => A j a 0) • (fun a => A i a 0) = ((fun a => A i a 0) ⬝ᵥ fun a => A j a 0) • (fun a => A j a 0) ∧ 0 ≤ (fun a => A i a 0) ⬝ᵥ fun a => A j a 0)} := by
    ext A
    simp only [Wn, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_right fun h => forall₂_congr fun i j => imp_congr_right fun _ => ?_
    rw [← ray_iff_every (col (h i)) (col (h j))]
    push Not; rfl
  rw [e]
  have ce : ∀ (j : J) (a b : Fin (D + 1)), Continuous fun A : Lst D J => A j a b := fun j a b => (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply j))
  have cd : ∀ i j : J, Continuous fun A : Lst D J => (fun a => A i a 0) ⬝ᵥ fun a => A j a 0 := fun i j => continuous_finsetSum _ fun a _ => (ce i a 0).mul (ce j a 0)
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => ?_) (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_ne_fun (Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ce j a b)) continuous_const
  · by_cases ij : i = j
    · simp [ij]
    · simp only [ne_eq, ij, not_false_eq_true, true_implies]
      refine IsClosed.isOpen_compl (s := {A : Lst D J | _ ∧ _}) (self := IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_le continuous_const (cd i j)))
      · exact continuous_pi fun a => (cd j j).mul (ce i a 0)
      · exact continuous_pi fun a => (cd i j).mul (ce j a 0)

variable {D : ℕ} {ν J : Type} [Finite ν] [Fintype J] {S : Set (ν → ℝ)} {j0 : J}

/-- The first matrix can be made 1, for matrices of each size. Hand proof: take `(G j0)⁻¹ * G j`; the determinants stay different from 0 and the first columns stay on different rays, and at the end the factor is 1. -/
theorem null_of_open_every {T : Type} {C : Set (I × T → ℝ)} (hC : FunCls C) {A : J → T → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {G : J → I × T → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} {K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hG : ∀ j a b, (fun x => G j x a b) ∈ C)
    (gW : ∀ x, (∀ j, (G j x).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => G i x a 0) ≠ t • fun a => G j x a 0) (G0 : ∀ j y, G j (0, y) = K j) (G1 : ∀ j y, G j (1, y) = A j y) (h1 : ∀ y, A j0 y = 1) :
    HomotopicToOneConstant j0 C A := by
  refine ⟨fun j => (K j0)⁻¹ * K j, fun j x => (G j0 x)⁻¹ * G j x, fun j a b => ?_, fun x => ⟨fun j => ?_, ?_, fun i j ij t t0 h => ?_⟩, fun j y => ?_, fun j y => ?_⟩
  · simp only [Matrix.mul_apply]
    exact cls_sum hC _ fun i _ => hC.mul _ (MarkedFacets.Marked.EveryDimension.cls_inv hC (hG j0) (fun x => (gW x).1 j0) a i) _ (hG j i b)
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

/-- **Step 8.d for the space W_m, over a compact set, in every dimension.** Words: "By Step 8.d a homotopy to one constant can be taken semialgebraic." Hand proof: part (1) of the header; the lists of matrices without the condition on the first one are an open set, Step 8.d for compact sets applies there, and `null_of_open_every` makes the first matrix 1. Fidelity: `S` is any compact semialgebraic set and `A` any list of semialgebraic maps; the constant can be another one. -/
theorem semialgebraic_homotopy_every (cS : IsCompact S) (hS : IsSemialgebraic S) {A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} (hA : ∀ j a b, (fun y => A j y a b) ∈ SemialgebraicFunctions S)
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
  obtain ⟨k, ⟨q⟩⟩ : ∃ k, Nonempty (Fin k ≃ J × Fin (D + 1) × Fin (D + 1)) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  let mt : (Fin k → ℝ) → Lst D J := fun v j a b => v (q.symm (j, a, b))
  let vc : Lst D J → Fin k → ℝ := fun m k => m (q k).1 (q k).2.1 (q k).2.2
  have mv : ∀ m, mt (vc m) = m := fun m => by funext j a b; show m (q (q.symm (j, a, b))).1 (q (q.symm (j, a, b))).2.1 (q (q.symm (j, a, b))).2.2 = _; rw [q.apply_symm_apply]
  have cmt : Continuous mt := continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => continuous_apply _
  have oW : IsOpen (mt ⁻¹' Wn D J) := (isOpen_Wn D J).preimage cmt
  have vmem : ∀ m, m ∈ Wn D J → vc m ∈ mt ⁻¹' Wn D J := fun m h => by show mt (vc m) ∈ Wn D J; rw [mv]; exact h
  have mem : ∀ x, (fun j a b => N j x a b : Lst D J) ∈ Wn D J := fun x => ⟨(n2 x).1, (n2 x).2.2⟩
  have memA : ∀ y, (fun j a b => A j y a b : Lst D J) ∈ Wn D J := fun y => by have := mem (1, y); simp only [n4] at this; exact this
  obtain ⟨H', c, g1, g2, g3, g4⟩ := PL.M5.sa_homotopy_compact cS' aS' oW (f := fun v => vc fun j a b => A j (φ v) a b) (fun k => by
      rw [csF_eq dS']
      have := hA (q k).1 (q k).2.1 (q k).2.2
      rw [eF] at this
      exact cd_pullD hφ this)
    (fun v => vmem _ (memA (φ v)))
    ⟨fun z => vc fun j a b => N j (σ z.1, φ z.2) a b, vc fun j a b => K j a b, continuous_pi fun k => (n1 (q k).1 (q k).2.1 (q k).2.2).comp ((continuous_symm.comp continuous_fst).prodMk (cφ.comp continuous_snd)),
      fun z => vmem _ (mem (σ z.1, φ z.2)), fun v => by simp only [symm_zero, n4], fun v => by simp only [symm_one, n3]⟩
  let G : J → I × S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun j x => Matrix.of (mt (H' (σ x.1, ψ x.2)) j)
  have hG : ∀ j a b, (fun x => G j x a b) ∈ CDT S := fun j a b => by
    have := g1 (q.symm (j, a, b))
    rw [csG_eq dS'] at this
    exact kT.sy _ (cdt_pullD hψ this)
  have gW : ∀ x, (∀ j, (G j x).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => G i x a 0) ≠ t • fun a => G j x a 0 := fun x => g2 (σ x.1, ψ x.2)
  have G1 : ∀ j y, G j (1, y) = A j y := fun j y => by
    have h1 : mt (H' (σ 1, ψ y)) = fun j a b => A j y a b := by
      rw [symm_one, g3]; refine (mv (fun j a b => A j (φ (ψ y)) a b : Lst D J)).trans ?_
      simp only [φψ]
    show Matrix.of (mt (H' (σ 1, ψ y)) j) = _; rw [h1]; rfl
  have G0 : ∀ j y, G j (0, y) = Matrix.of (mt c j) := fun j y => by
    show Matrix.of (mt (H' (σ 0, ψ y)) j) = _; rw [symm_zero, g4]
  rw [eT]; exact null_of_open_every kT.cls hG gW G0 G1 fun y => by rw [← n4]; exact (n2 (1, y)).2.1

end homotopy

/-! ### The unmarked vertices are moved to polynomials -/

section move

open PT4.Dg PT4.Dw PT4.Dx PT4.Fdm
open PT4.Jc (FunCls)

variable {D : ℕ}

/-- The facet forms of a regular family are regular. Hand proof: they are sums of products of determinants of the vertices. -/
theorem nF_reg_every {s : Type} {E H : Finset (MvPolynomial s ℚ)} (A : Type) [Finite A] (x : Basic E H → A → EV (D + 2)) (xr : ∀ v, CV {f | Reg E H f} fun y => x y v) (Z : Set A) (d : A) :
    CV {f | Reg E H f} fun y => PT4.Dx.nF (x y) Z d := fun a => by
  classical
  have : Fintype (Fin (D + 1) → Z) := Fintype.ofFinite _
  have ar : ∀ (c : Fin (D + 1) → Z) i, Reg E H fun y => (aF fun k => x y (c k)) i := fun c i => by
    show Reg E H (fun y => Matrix.det (fun i' j => (Fin.snoc (fun k => x y (c k)) (Pi.single i 1) : Fin (D + 2) → EV (D + 2)) i' j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ))
    refine PT4.Fa.Reg.det fun i' j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i'
    · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [PT4.Fa.Reg.one, PT4.Fa.Reg.zero]
    · simp only [Fin.snoc_castSucc]; exact xr _ j
  have e : (fun y => PT4.Dx.nF (x y) Z d a) = fun y => ∑ c : Fin (D + 1) → Z, ((aF fun k => x y (c k)) ⬝ᵥ x y d) * (aF fun k => x y (c k)) a := by
    funext y; simp only [PT4.Dx.nF]; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  show Reg E H _
  rw [e]
  exact Reg.sum _ fun c => (PT4.Fa.Reg.dot (ar c) (xr d)).mul (ar c a)

/-- **The unmarked vertices can be moved**, for each class `G` of functions that contains the facet forms of its families. Hand proof: part (3) of the header; it is the proof of the library theorem `PT4.Dx.ext_moveN`, where `G` has to have square roots and algebraic constants. The regular functions on `S` do not have them, but they contain the facet forms. -/
theorem ext_move_closed {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} {V : J → Type} {g : S → ∀ j, V j → EV (D + 2)} (X : ExtF F g) :
    ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (h : W × Fin (D + 2) → S → ℝ) (δ : S → ℝ), (∀ i, h i ∈ F) ∧ δ ∈ F ∧ (∀ y, 0 < δ y) ∧
      ∀ (T : Type) (θ : T → S) (G : Set (T → ℝ)), (∀ (A : Type) [Finite A] (x : T → A → EV (D + 2)), (∀ v, CV G fun t => x t v) → ∀ Z d, CV G fun t => nF (x t) Z d) → (∀ j v, CV G fun t => g (θ t) j v) → ∀ p : W × Fin (D + 2) → T → ℝ, (∀ i, p i ∈ G) → (∀ i t, |p i t - h i (θ t)| ≤ δ (θ t)) →
        ∃ (x' : T → W → EV (D + 2)) (l' : T → Φ → EV (D + 2)), MFam G (fun t => g (θ t)) x' l' Z e := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, Q, St⟩ := X
  have P := Q.fam
  have q1 := Q.ex
  let mk : W → Prop := fun w => ∃ j v, w = e j v
  have low : ∀ y (u : W → EV (D + 2)), (∀ w, mk w → u w = x y w) → ∀ f, ∃ B : Submodule ℝ (EV (D + 2)), (∀ w, Z f w → u w ∈ B) ∧ finrank ℝ B ≤ D + 1 := fun y u hu f => by
    obtain ⟨i, hi⟩ := (P.pol y).nz f
    have k := star_rk (x := x y) hi.ne' (Z f) mk (fun w hw => (P.tab y f w).2 hw) fun b b1 b2 w hw => (St f).2 y b b1 b2 w fun j v h => hw ⟨j, v, h⟩
    refine ⟨Submodule.span ℝ (x y '' {w | Z f w ∧ mk w}) ⊔ Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1), fun w hw => ?_, ?_⟩
    · by_cases q : mk w
      · rw [hu w q]; exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, ⟨hw, q⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨w, hw, q⟩, rfl⟩)
    · have a1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (x y '' {w | Z f w ∧ mk w})) (Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1))
      have a2 := finrank_range_le_card (R := ℝ) fun w : {w // Z f w ∧ ¬ mk w} => u w.1
      have a3 : (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1).finrank ℝ = finrank ℝ (Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1)) := rfl
      omega
  obtain ⟨d, δ, δF, δ0, hδ⟩ := fam_near hF P.pol P.tab P.xr mk low
  refine ⟨W, Φ, inferInstance, inferInstance, Z, e, fun i y => x y i.1 i.2, δ, fun i => P.xr i.1 i.2, δF, δ0, fun T θ G hE gr p pe hp => ?_⟩
  let x' : T → W → EV (D + 2) := fun t w => if mk w then x (θ t) w else fun a => p (w, a) t
  have K := fun t => hδ (θ t) (x' t) (fun w hw => ite_eq_left hw) fun w a => by
    by_cases h : mk w
    · simp only [x', ite_eq_left h, sub_self, abs_zero]; exact (δ0 _).le
    · simp only [x', ite_eq_right h]; exact hp (w, a) t
  have old' : ∀ t j v, x' t (e j v) = g (θ t) j v := fun t j v => by
    have h : mk (e j v) := ⟨j, v, rfl⟩
    simp only [x', ite_eq_left h]; exact q1 (θ t) j v
  have xr' : ∀ w, CV G fun t => x' t w := fun w => by
    by_cases h : mk w
    · obtain ⟨j, v, rfl⟩ := h
      simp only [old']; exact gr j v
    · simp only [x', ite_eq_right h]; exact fun a => pe (w, a)
  exact ⟨x', fun t f => nF (x' t) {w | Z f w} (d f), ⟨fun t => (K t).1, fun t => (K t).2, xr', fun f => hE W x' xr' _ _⟩, old', Q.inj, Q.fac, Q.one⟩

end move

/-! ### The theorem -/

section main

open PT4.Dg PT4.Dw

/-- `F` is realized without a model: Definition 1.5 with `S' = S` and `θ = id`, for `d`-polytopes. -/
def IsExactlyRealized (d : ℕ) {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v

/-- For `d = 4` this is the definition of `CompactExact.lean`. Hand proof: the two texts are the same. -/
theorem exactly_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsExactlyRealized 4 F ↔ MarkedFacets.Marked.IsExactlyRealized F := Iff.rfl

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- A family that is realized without a model is realized. Hand proof: `S` with the identity is a model of `S`; its coordinates are polynomials. -/
theorem realized_of_exactly {d : ℕ} {S : Set (ν → ℝ)} (hS : IsBasic S) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (h : IsExactlyRealized d F) : IsRealized d F := by
  obtain ⟨U, fU, P, e, Θ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨E, H, h⟩ := hS
  have h' : S = Basic E H := h
  subst h'
  refine ⟨U, fU, P, e, ν, inferInstance, Basic E H, Homeomorph.refl _, Θ, h1, h2, h3, h4, ⟨E, H, rfl⟩, fun i => ?_, h5, h6⟩
  have h := PT4.Fp.Reg.poly (E := E) (H := H) (MvPolynomial.X i)
  simp only [PT4.Ari.ev, MvPolynomial.aeval_X] at h
  exact h

/-- **Part (5)**: a regular family of polytopes over `S` with one table and with the given facets gives one polytope with the shape space `S`. Hand proof: Theorem D over `S` (`MFam.real`, the library form with the marked lists); a face of rank `d` is a facet. -/
theorem exact_of_family {D : ℕ} (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) {E H : Finset (MvPolynomial ν ℚ)} (ne : (Basic E H).Nonempty) {L : ∀ j, Set (Set (V j))} {F : Basic E H → ∀ j, V j → EV (D + 2)} (hL : ∀ y j, PT4.Noc.FacA D (L j) (F y j))
    {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : ∀ j, V j → W} (X : MFam (RegC E H) F x l Z e) : IsExactlyRealized (D + 1) F := by
  let y1 : Basic E H := ⟨_, ne.some_mem⟩
  have : ∀ j, Nonempty (V j) := fun j => facA_ne (hL y1 j)
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Σ j, V j) := ⟨⟨Classical.arbitrary J, Classical.arbitrary _⟩⟩
  obtain ⟨U, fU, Q, k, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := X.real hD ne (dm := fun _ => D) hL (X.prop_two (by omega) y1 fun j => Fintype.exists_ne_of_one_lt_card (by omega) j)
  obtain ⟨Θ, t1, -, t3⟩ := r9 y1
  refine ⟨U, fU, Q y1, k, Θ, r2 _, r4, r5, fun j => ?_, t1, t3⟩
  have key : PT4Fin.IsFacet (Q y1) (Set.range (k j)) ↔ PU6.IsFace (Q y1) (Set.range (k j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => PT4Fin.hom (Q y1) (k j v))) = D + 1 := by
    rw [PT4Fin.isFacet_iff _ (r2 y1), ← Set.range_comp]; rfl
  exact key.2 ⟨r6 _ _, r7 _ _⟩

/-- **Parts (2) to (4)**: over a compact set the condition of Theorem H gives a family that is realized without a model. Hand proof: see the header. -/
theorem exact_of_null {D : ℕ} (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) {E H : Finset (MvPolynomial ν ℚ)} (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) {L : ∀ j, Set (Set (V j))} {F : Basic E H → ∀ j, V j → EV (D + 2)}
    (gr : ∀ j v a, Reg E H fun y => F y j v a) (hL : ∀ y j, PT4.Noc.FacA D (L j) (F y j)) (j0 : J) (N : NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L F) : IsExactlyRealized (D + 1) F := by
  have : Nonempty (Basic E H) := ne.to_subtype
  have cS : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 co
  obtain ⟨l, -, -, Y⟩ := PT4.De.fanAll (by omega) ν E H ne co.isClosed J j0 V L F J2 (fun j v a => expl_cd (.reg (gr j v a))) hL N
  obtain ⟨W, Φ, _, _, Z, e, h, δ, h1, h2, h3, h4⟩ := ext_move_closed (cd_cls _) (PT4.Dx.ExtF.of Y)
  obtain ⟨y0, d0⟩ := (show Continuous δ from h2.1).exists_forall_le' (x₀ := Classical.arbitrary _) (by simp [Filter.cocompact_eq_bot])
  choose p hp using fun i => PT4.Jc.poly_near co (h1 i).1 (h3 y0)
  obtain ⟨x', l', X'⟩ := h4 _ id {f | Reg E H f} (fun A _ x => nF_reg_every A x) (fun j v a => gr j v a) _ (fun i => PT4.Fp.Reg.poly (p i)) fun i t => (hp i t).le.trans (d0 t)
  exact exact_of_family hD J2 ne hL X'

variable {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- **Theorem H over a compact set.** Words: "If `S` is compact, continuous forms `ℓ_j` and any homotopy to one constant are enough, and then `F` is realized without a model, that is, with `S' = S` and `θ = id` in Definition 1.5."
Hand proof: see the header, (1) to (5).
Fidelity: `l`, `v` is any choice of continuous forms and vertex flags and `A` its joint frame map. The first part is the equivalence with continuous homotopies in the space `W_m`, the second part gives the realization without a model. The print says "some choice"; Lean has each choice, and a choice exists by `joint_frame_map_exists`. -/
theorem compact_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J)
    {l : J → S → Fin (d + 1) → ℝ} {v : ∀ j, Fin d → V j} (c : IsChoice (ContinuousFunctions S) L F l v) {A : J → S → Matrix (Fin d) (Fin d) ℝ} (hA : IsFrameMap F l v j0 A) :
    (IsRealized d F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A) ∧ (HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A → IsExactlyRealized d F) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have hD : 3 ≤ D := by omega
  obtain ⟨sS, tF⟩ := regular_tame hS hF.1
  obtain ⟨⟨l1, v1, c1⟩, h⟩ := joint_frame_map_exists (D + 1) hS ne J2 hF j0
  obtain ⟨A1, hA1, -⟩ := h _ l1 v1 c1
  have c1' : IsChoice (ContinuousFunctions S) L F l1 v1 := ⟨fun j i => (c1.1 j i).1, c1.2⟩
  have tA : ∀ j a b, (fun y => A1 j y a b) ∈ SemialgebraicFunctions S := fun j a b => by
    obtain ⟨B, -, tB, -, u⟩ := (tame_joint_frame_map (D + 1) sS ne J2 tF hF.2 j0).2 l1 v1 c1
    rw [u A1 hA1]; exact tB j a b
  have ch : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A ↔ HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A1 := by
    obtain ⟨hG, e⟩ := ct_kcls S
    have e' : PT4.Jk.bc {f : I × S → ℝ | Continuous f} = ContinuousFunctions S := e
    have tF' : ∀ j v a, (fun y => F y j v a) ∈ ContinuousFunctions S := fun j v a => (tF j v a).1
    rw [← e'] at tF' c c1'
    exact forms_and_flags_of_class (D + 1) hd hG J2 tF' hF.2 c c1' hA hA1
  have J1 := joint_every_dimension (D + 1) hd hS ne J2 hF j0
  have up : HomotopicToOneConstant j0 (ContinuousFunctions (I × S)) A → HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A1 := fun n => semialgebraic_homotopy_every co sS tA (ch.1 n)
  refine ⟨⟨fun R => ch.2 (null_continuous (J1.2 (J1.1.1 R) l1 v1 A1 c1 hA1)), fun n => J1.1.2 ⟨l1, v1, A1, c1, hA1, up n⟩⟩, fun n => ?_⟩
  have n1 := up n
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = Basic E H := hS'
  subst hS'
  have fl : ∀ j, PT4.Mx.CrnX (L j) (v1 j) := fun j => (flag_iff ((hF.2 ⟨_, ne.some_mem⟩).1 j).pointed (univ_mem ((hF.2 ⟨_, ne.some_mem⟩).1 j))).1 (c1.2.2 j)
  exact exact_of_null hD J2 ne co hF.1 (fun y j => facetList_iff.1 ((hF.2 y).1 j)) j0
    ⟨l1, v1, c1.1, fun y => forms_iff.1 (c1.2.1 y), fl, A1, fun y j n => by have := hA1 y j n; simp only [frame_eq] at this; exact this, null_iff.1 n1⟩

/-- **Over a compact set no model is needed, for every `d ≥ 4`.** Words: "For compact `S` no model is needed for marked facets, by Theorem H." (Section "Open questions and further directions")
Hand proof: if `F` is realized, its joint frame map is homotopic to one constant, and `compact_every_dimension` gives the realization without a model. The other direction is `realized_of_exactly`.
Fidelity: Definition 1.5 on the left, the same with `S' = S` and `θ = id` on the right. -/
theorem compact_exact_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) :
    IsRealized d F ↔ IsExactlyRealized d F := by
  refine ⟨fun R => ?_, realized_of_exactly hS⟩
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨⟨l, v, c⟩, h⟩ := joint_frame_map_exists d hS ne J2 hF j0
  obtain ⟨A, hA, -⟩ := h _ l v c
  have T := compact_every_dimension d hd hS ne co J2 hF j0 ⟨fun j i => (c.1 j i).1, c.2⟩ hA
  exact T.2 (T.1.1 R)

end main

end MarkedFacets.Marked.CompactEveryDimension
