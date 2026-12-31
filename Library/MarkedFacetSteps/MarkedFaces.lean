/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Main
public import Library.FacesAnyDim.Main
public import Library.Polytopes.EveryRegularMapIsAFacetMap
public import Library.MarkedFaces.NumberFields

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
theorem_B. In (ii) the coordinates of S are named by a finite set and are renamed 0..n-1 (`rn`). The last sentence: let (i) hold for d. Take m = 0 and S = {0, 1} in R^1. Then there is a d-polytope P with exactly two classes of realizations. By the theorem `PT4.GConv.k_occurs_iff` this needs d >= 4.

corollary_maps. For the last part let (ii) hold for d. Take S = T = {0, 1} and f the identity. Then the polytope G has exactly two classes of realizations, so its dimension r is at least 4 (`k_occurs_iff`). G is a facet of P, so the rank r + 1 of its vectors is less than the rank d + 1 of the vectors of P. So d >= 5.

Definitions. `BOccurs`: Clause (i) of Theorem B for the dimension d. `BOnly`: Clause (ii) of Theorem B for the dimension d; the marked faces can have common vertices. `rn`: The points of S in the coordinates Fin n. `MapsI`: Part (i) for the dimension d. `MapsII`: Part (ii) for the dimension d.

=== STATEMENTS
* reg_new : a regular function is regular in new regular coordinates
* theorem_B : For d >= 4 the clauses (i) (`BOccurs d`) and (ii) (`BOnly d`) hold; for no d <= 3 does (i) hold for all data. Note: As printed. m, n are natural numbers, S is a subset of R^n. `FaceAs G w e` : e is an injective list of the vertices of a face of w, and an injective linear map takes the vectors (1, G_i) to positive multiples of the vectors (1, w_(e i)), so the face is projectively equivalent to G vertex by vertex. `Real G` : the realizations of G. The theorem also gives the field clause, which the paper prints only for one face.
* corollary_maps : Part (i) (`MapsI d`) holds for each d >= 4, part (ii) (`MapsII d`) holds for each d >= 5, and part (ii) is false for each d <= 4. Note: As printed; the last part is for every natural d <= 4, 0 included. `IsRes G P e res` : in every realization w of P the list e is a face that is projectively equivalent to a realization of G, and res takes the class of w to the class of each such realization. `RegMap f` : the coordinates of f are regular on S.
-/

/-! # Marked facet steps: marked faces

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open MvPolynomial Module

namespace PL4F

export PT4.G (Real)

open PT4.G PT4.GConv PT4.Mp

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (hom IsFacet)

/-! ## Two points -/
def P2 : Set (Fin 1 → ℝ) := {x | x 0 = 0 ∨ x 0 = 1}

theorem p2_basic : Basic P2 := by
  refine ⟨{X 0 * (X 0 - 1)}, ∅, ?_⟩
  ext x
  simp only [P2, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_mul, map_sub, map_one, aeval_X, mul_eq_zero, sub_eq_zero, Finset.notMem_empty, false_imp_iff, implies_true, and_true]

theorem p2_ne : P2.Nonempty := ⟨fun _ => 0, .inl rfl⟩

theorem p2_card : Nat.card P2 = 2 := by
  let f : Bool → P2 := fun b => ⟨fun _ => if b then 1 else 0, by cases b <;> simp [P2]⟩
  have h : Function.Bijective f := by
    constructor
    · intro a b h
      have := congrFun (congrArg Subtype.val h) 0
      cases a <;> cases b <;> simp_all [f]
    · rintro ⟨x, hx | hx⟩
      · exact ⟨false, Subtype.ext (funext fun i => by obtain rfl := Subsingleton.elim i 0; exact hx.symm)⟩
      · exact ⟨true, Subtype.ext (funext fun i => by obtain rfl := Subsingleton.elim i 0; exact hx.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h)]; simp

/-! ## Theorem B -/
/-- clause (i) of Theorem B for the dimension d -/
def BOccurs (d : ℕ) : Prop := ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)), Basic S → S.Nonempty → ∀ F : ∀ j, S → Real (G j), (∀ j i a, Reg (Subtype.val : S → Fin n → ℝ) fun y => (F j y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls P ≃ₜ S), IsPolytope P ∧ N < Fintype.card V ∧ Apart e ∧ Biregular Θ.toEquiv ∧
      ∀ (w : Real P) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)

/-- clause (ii) of Theorem B for the dimension d; the marked faces can have common vertices -/
def BOnly (d : ℕ) : Prop := ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (G j)) →
  ∀ (V : Type) [Finite V] (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P → (∀ j, ∃ G' : Real (G j), FaceAs G'.1 P (e j)) →
    ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (F : ∀ j, S → Real (G j)) (Θ : Cls P ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → Fin n → ℝ) fun y => (F j y).1 i a) ∧ Biregular Θ.toEquiv ∧
      ∀ (w : Real P) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)

/-! ### a basic set in the coordinates 0, .., n - 1 -/
/-- the points of S in the coordinates Fin n -/
def rn {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) (S : Set (ν → ℝ)) : Set (Fin n → ℝ) := {x | (fun i => x (ε i)) ∈ S}

def rnH {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) (S : Set (ν → ℝ)) : S ≃ₜ rn ε S where
  toFun y := ⟨fun k => y.1 (ε.symm k), by simp [rn]⟩
  invFun x := ⟨fun i => x.1 (ε i), x.2⟩
  left_inv y := by ext i; simp
  right_inv x := by ext k; simp
  continuous_toFun := Continuous.subtype_mk (f := fun y : S => fun k => y.1 (ε.symm k)) (continuous_pi fun k => (continuous_apply (ε.symm k)).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (f := fun x : rn ε S => fun i => x.1 (ε i)) (continuous_pi fun i => (continuous_apply (ε i)).comp continuous_subtype_val) _

theorem rnH_symm {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) {S : Set (ν → ℝ)} (x : rn ε S) : ((rnH ε S).symm x).1 = x.1 ∘ ε := rfl

theorem rn_basic {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) {S : Set (ν → ℝ)} (h : Basic S) : Basic (rn ε S) := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  refine ⟨E.image (rename ε), P.image (rename ε), ?_⟩
  ext x
  simp only [rn, Set.mem_ofPred_eq, Finset.forall_mem_image, aeval_rename, Function.comp_def]

/-- a regular function is regular in new regular coordinates -/
theorem reg_new {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) {S : Set (ν → ℝ)} {f : S → ℝ} (h : Reg (Subtype.val : S → ν → ℝ) f) : Reg (Subtype.val : rn ε S → Fin n → ℝ) fun x => f ((rnH ε S).symm x) := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨rename ε p, rename ε q, fun x => ?_⟩
  have := h ((rnH ε S).symm x)
  rw [rnH_symm] at this
  rw [aeval_rename, aeval_rename]
  exact this

theorem bireg_new {ν : Type} {n : ℕ} (ε : ν ≃ Fin n) {S : Set (ν → ℝ)} {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {Θ : Cls v ≃ₜ S} (h : Biregular Θ.toEquiv) : Biregular (Θ.trans (rnH ε S)).toEquiv := by
  obtain ⟨h1, W, h2, h3⟩ := h
  exact ⟨fun k => h1 (ε.symm k), fun x => W ((rnH ε S).symm x), fun x => h2 _, fun x i => reg_new ε (h3 x i)⟩

theorem bOnly (d : ℕ) : BOnly d := by
  intro m I _ r G hG V _ P e hP h
  obtain ⟨ν, _, S, F, Θ, a1, a2, a3, a4, -, a6⟩ := PT4.Dma.faces_only d (Fin m) I r G hG V P e hP h
  have := Fintype.ofFinite ν
  let ε := Fintype.equivFin ν
  refine ⟨_, rn ε S, fun j x => F j ((rnH ε S).symm x), Θ.trans (rnH ε S), rn_basic ε a1, ?_, fun j i a => reg_new ε (a3 j i a), bireg_new ε a4, fun w j => ?_⟩
  · obtain ⟨y, hy⟩ := a2; exact ⟨_, (rnH ε S ⟨y, hy⟩).2⟩
  · have := a6 w j
    show FaceAs (F j ((rnH ε S).symm (rnH ε S (Θ (cl w))))).1 _ _
    rwa [(rnH ε S).symm_apply_apply]

theorem bOccurs {d : ℕ} (hd : 4 ≤ d) : BOccurs d := by
  intro m I _ r G hr hG n S hS hne F hF N
  obtain ⟨V, fV, P, e, Θ, a1, a2, a3, a4, -, a6⟩ := (PT4.DmaT.faces_any_dim.1 d hd).1 (Fin m) I r G hr hG (Fin n) S F hS hne hF N
  exact ⟨V, fV, P, e, Θ, a2, a1, a3, a4, a6⟩

theorem bOccurs_range {d : ℕ} (h : BOccurs d) : 4 ≤ d := by
  obtain ⟨V, fV, P, -, Θ, a, -⟩ := h 0 (fun _ => Empty) (fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) 1 P2 p2_basic p2_ne (fun j => j.elim0) (fun j => j.elim0) 0
  exact (k_occurs_iff d 2 le_rfl).1 ⟨V, fV, P, a, (Nat.card_congr Θ.toEquiv).trans p2_card⟩

/-- In words: for d >= 4 the clauses (i) (`BOccurs d`) and (ii) (`BOnly d`) hold; for no d <= 3 does (i) hold for all data.
HAND PROOF. in (ii) the coordinates of S are named by a finite set and are renamed 0..n-1 (`rn`). The last sentence: let (i) hold for d. Take m = 0 and S = {0, 1} in R^1. Then there is a d-polytope P with exactly two classes of realizations. By the theorem `PT4.GConv.k_occurs_iff` this needs d >= 4.
FIDELITY. As printed. m, n are natural numbers, S is a subset of R^n. `FaceAs G w e` : e is an injective list of the vertices of a face of w, and an injective linear map takes the vectors (1, G_i) to positive multiples of the vectors (1, w_(e i)), so the face is projectively equivalent to G vertex by vertex. `Real G` : the realizations of G. The theorem also gives the field clause, which the paper prints only for one face. -/
theorem theorem_B : (∀ d, 4 ≤ d → BOccurs d ∧ BOnly d) ∧ ∀ d, d ≤ 3 → ¬ BOccurs d :=
  ⟨fun d hd => ⟨bOccurs hd, bOnly d⟩, fun d hd h => by have := bOccurs_range h; omega⟩

/-! ## Corollary 1.2 -/
/-- part (i) for the dimension d -/
def MapsI (d : ℕ) : Prop := ∀ (n : ℕ) (S : Set (Fin n → ℝ)), Basic S → S.Nonempty → ∀ (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (G : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (G j)) →
  ∀ (k : Fin m → ℕ) (T : ∀ j, Set (Fin (k j) → ℝ)) (Ψ : ∀ j, Cls (G j) ≃ₜ T j), (∀ j, Biregular (Ψ j).toEquiv) → ∀ f : ∀ j, S → T j, (∀ j, RegMap (f j)) →
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls P ≃ₜ S) (res : ∀ j, Cls P → Cls (G j)), IsPolytope P ∧ Apart e ∧ Biregular Θ.toEquiv ∧
      ∀ j, IsRes (G j) P (e j) (res j) ∧ ∀ c, Ψ j (res j c) = f j (Θ c)

/-- part (ii) for the dimension d -/
def MapsII (d : ℕ) : Prop := ∀ (n k : ℕ) (S : Set (Fin n → ℝ)) (T : Set (Fin k → ℝ)), Basic S → S.Nonempty → Basic T → T.Nonempty → ∀ f : S → T, RegMap f →
  ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (G : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : Cls P ≃ₜ S) (Ψ : Cls G ≃ₜ T) (res : Cls P → Cls G),
    IsPolytope G ∧ IsPolytope P ∧ IsFacet P (Set.range e) ∧ IsRes G P e res ∧ Biregular Θ.toEquiv ∧ Biregular Ψ.toEquiv ∧ ∀ c, Ψ (res c) = f (Θ c)

theorem mapsII_range {d : ℕ} (h : MapsII d) : 5 ≤ d := by
  obtain ⟨I, V, fI, fV, r, G, P, e, Θ, Ψ, res, h1, h2, h3, h4, -, -, -⟩ := h 1 1 P2 P2 p2_basic p2_ne p2_basic p2_ne id fun k => reg_coord _ k
  have r4 : 4 ≤ r := (k_occurs_iff r 2 le_rfl).1 ⟨I, fI, G, h1, (Nat.card_congr Ψ.toEquiv).trans p2_card⟩
  obtain ⟨⟨G', hG'⟩, -⟩ := h4 (base h2)
  have r1 := rk_marked G'.2.1 hG'
  have r2 := rk_univ h2
  have r3 := face_rk_lt ((isFace_vf P _).1 h3.1) (Set.ssubset_univ_iff.2 h3.2.1)
  have r1' : rk (hom P) (Set.range e) = r + 1 := r1
  omega

theorem mapsII {d : ℕ} (hd : 5 ≤ d) : MapsII d := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  intro n k S T hS hne hT _ f hf
  obtain ⟨I, V, fI, fV, G, P, e, Θ, Ψ, -, -, ⟨a1, a2, a3, a4, a5, res, a6, a7⟩, -⟩ := (PT4.Mp.every_map.2.2.1 D).2 hd (Fin n) (Fin k) S T hS hne hT f hf 0
  exact ⟨I, V, fI, fV, D, G, P, e, Θ, Ψ, res, a1, a2, (PT4.Hd.face_facet_dim a1 a2 a3).2.1, a6, a4.1, a5.1, a7⟩

theorem mapsI {d : ℕ} (hd : 4 ≤ d) : MapsI d := by
  intro n S hS hne m I _ r G hr hG k T Ψ hΨ f hf
  obtain ⟨V, fV, P, e, Θ, res, -, a2, -, a4, a5, a6⟩ := (PT4.Mp.every_map.2.1 d).2 hd (Fin m) I r G hr hG (fun j => Fin (k j)) T Ψ hΨ (Fin n) S f hS hne hf 0
  exact ⟨V, fV, P, e, Θ, res, a2, a4, a5.1, a6⟩

/-- In words: part (i) (`MapsI d`) holds for each d >= 4, part (ii) (`MapsII d`) holds for each d >= 5, and part (ii) is false for each d <= 4.
HAND PROOF. For the last part let (ii) hold for d. Take S = T = {0, 1} and f the identity. Then the polytope G has exactly two classes of realizations, so its dimension r is at least 4 (`k_occurs_iff`). G is a facet of P, so the rank r + 1 of its vectors is less than the rank d + 1 of the vectors of P. So d >= 5.
FIDELITY. As printed; the last part is for every natural d <= 4, 0 included. `IsRes G P e res` : in every realization w of P the list e is a face that is projectively equivalent to a realization of G, and res takes the class of w to the class of each such realization. `RegMap f` : the coordinates of f are regular on S. -/
theorem corollary_maps : (∀ d, 4 ≤ d → MapsI d) ∧ (∀ d, 5 ≤ d → MapsII d) ∧ ∀ d, d ≤ 4 → ¬ MapsII d :=
  ⟨fun _ => mapsI, fun _ => mapsII, fun d hd h => by have := mapsII_range h; omega⟩

end PL4F
