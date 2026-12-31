/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointStatement
public import MarkedFacets.FrameEveryDimension
public import Library.MarkedFacesEveryDim.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Write d = D + 1. The theorem is `PT4.De.theoremA` with `PT4.De.theoremAEvery` (D ≥ 3, `Library/MarkedFacesEveryDim/Main.lean`) in other words. The library speaks of families `Basic E H → lists`, of a family of polytopes Q_y with
the names of one polytope, and of corners. This file compares the notions one by one.

`facetList_iff`, `forms_iff`, `null_iff`. The two sides have the same clauses in another order.

`flag_iff`. The paper has faces φ_0 < ... < φ_(d-1) = the facet, with v_i in φ_i, and v_i not in φ_(i-1). The library has faces ψ_0, ..., ψ_(d-1) with v_i not in ψ_i, and with ψ_i in ψ_k and v_i in ψ_k for i < k.
From φ take ψ_0 = the empty face and ψ_(i+1) = φ_i. From ψ take φ_i = ψ_(i+1) for i + 1 < d and φ_(d-1) = the facet; φ_i is a proper part of φ_k for i < k because v_k is in φ_k and not in φ_i.

`frame_eq`. The first vector is c_j - p on both sides, the others are v_i - v_0.

`transport`. If P and Q have the same faces, then a polytope w has the faces of P if and only if it has the faces of Q. So the sets of the realizations of P and of Q are equal, and so are the shape spaces.

`faces_of`. Let w be a d-polytope with the marked facet e, and let a linear bijection T carry (1, w(e(v))) to a positive multiple of g(v). A linear form that is 0 on the vectors of Z and positive on the other vectors of
the facet, plus a large multiple of the form of the facet, is a form of the face e(Z) of w. Conversely a form of the face e(Z) restricts to the facet. So e(Z) is a face of w if and only if Z is a face of the list g.

`realized_iff`. Let F be realized in the sense of the paper, by P, e, θ : S' → S, Θ' from the shape space of P to S', and one realization W(z) for each z in S'. Put Q_y = W(θ⁻¹(y)). The coordinates of Q_θ(z) = W(z) are
regular on S'. All Q_y have the faces of P, so the marked lists are facets of Q_y, and their faces are given by F_y (`faces_of`). The shape space of Q_y is that of P (`transport`). The class of w goes to y if and only if
w and Q_y are projectively equivalent, vertex by vertex. This is the notion of the library. For the converse take P = Q_y for one y in S.

`joint_frame_map_exists`. A facet list has a vertex flag, and the same flag serves for all y, because the face lists are fixed. A form that is 0 on the facet j is, up to a factor, the solution of a linear system whose coefficients
are regular on S; with the factor chosen by one vertex of another facet it is a semialgebraic function of y. For any choice of forms and flags the d vertices of a flag are linearly independent: a form of the face φ_i is 0 on
v_0, ..., v_i and not on v_(i+1). So `frame_every_dimension` of FrameEveryDimension.lean applies to the vectors scaled to σ = 1: M_(j0) is a basis of ker σ, so M_j = M_(j0) A_j for exactly one matrix A_j, the A_j are invertible, A_(j0) = 1,
and for i ≠ j the first column of A_i is not a positive multiple of the first column of A_j.

`joint_every_dimension`. The first clause is `PT4.De.theoremA` with the equivalences above. If the condition holds for one choice, F is realized, so by the second theorem of the library the condition holds for every choice of the forms and flags; the map A
there is the joint frame map, because this map is unique (`joint_frame_map_exists`).

The proof of the two theorems of the library (the walk of the pairs of a point and a frame for "only if"; slabs, flag simplices and the glueing of fans of facets for "if") is in the first comments of the files of `Library/MarkedFacesEveryDim/`, `Library/MarkedFacetsExact/` and `Library/CutLemma/`.

=== FIDELITY
Printed (Theorem H): "Let $d\ge4$ and $m\ge2$, let $S$ be a non-empty basic set, and let $F$ be a regular family of systems of $m$ facets of $d$-polytopes on $S$. Then $F$ is realized if and only if, for some
continuous semialgebraic choice of the forms $\ell_j$ and some choice of a vertex flag of each facet, its joint frame map $S\to\mathcal W_m$ is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice, it holds for every choice."
Lean: `joint_every_dimension` has the two sentences as its two clauses. The definitions are in Challenge.lean, and `Theorem_H` there has this statement and the one on a compact S. The facets are named by a finite set J with at least two elements, and j0 is the facet that the paper calls the
first one; the theorem holds for each j0. S is a subset of ℝ^ν, ν finite. "Semialgebraic" for a function on S or on [0,1] × S means continuous with a semialgebraic graph over the real algebraic numbers, as in Theorems E, F and G.
`NeZero d` says d ≠ 0 and follows from d ≥ 4; it gives the index 0 in `Fin d`.
`joint_frame_map_exists` says that semialgebraic forms, flags and the map A exist, that A is unique, and that its values are in W_m. So neither clause is empty.
`realized_four`, `family_four`: for d = 4 the notions "realized" and "regular family of systems" are those of `Challenge.lean`. The frame map is not literally the same for d = 4: the paper has a corner (three edges at a vertex) there, and here is a vertex flag.
No cited theorem.
Reader: `joint_every_dimension` SAME. `joint_frame_map_exists` WEAKER: it does not state that the frame map is continuous; the matrices exist, are unique and are in W_m at each point. `realized_four` SAME and `family_four` SAME.

Reader, against the printed text: `joint_frame_map_exists` WEAKER: not that the map is continuous. `joint_frame_map_continuous` and `tame_joint_frame_map` have the rest.
-/

open Module Matrix

namespace MarkedFacets.Marked.EveryDimension

open MarkedFacets.Challenge (IsPolytope IsFace IsFacet IsCombIso IsProjIso Realization ShapeSpace classOf IsBasic IsRegularOn IsRegularMap IsBiregular SemialgebraicFunctions SemialgebraicHomotopies)
open PT4.Ari (Basic)

section compare
variable {J : Type} {V : J → Type} {D : ℕ}

lemma facetList_iff {A : Type} {L : Set (Set A)} {g : A → Fin (D + 2) → ℝ} : IsFacetList (D + 1) L g ↔ PT4.Noc.FacA D L g :=
  ⟨fun h => ⟨h.rank, (h.faces _).1 h.pointed, fun v => (h.faces _).1 (h.vertices v), fun Z => (h.faces Z).symm⟩,
    fun h => ⟨h.rk, (h.ls _).1 h.pt, fun v => (h.ls _).1 (h.vt v), fun Z => (h.ls Z).symm⟩⟩

lemma forms_iff {F : ∀ j, V j → Fin (D + 2) → ℝ} {l : J → Fin (D + 2) → ℝ} : ArePositionForms (d := D + 1) F l ↔ PT4.Dw.PosMD F l := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.z, h.p⟩⟩

/-- A vertex flag in the words of the paper is a corner in the words of the library, which has the empty face and not the whole facet in its chain. -/
lemma flag_iff {A : Type} {L : Set (Set A)} (h0 : ∅ ∈ L) (h1 : Set.univ ∈ L) {v : Fin (D + 1) → A} : IsVertexFlag L v ↔ PT4.Mx.CrnX L v := by
  constructor
  · rintro ⟨φ, a, b, -, c, d⟩
    have mono : ∀ i k : Fin (D + 1), i ≤ k → φ i ⊆ φ k := fun i k h => h.eq_or_lt.elim (fun e => e ▸ subset_rfl) fun h => (b i k h).1
    refine ⟨Fin.cases ∅ fun i => φ i.castSucc, fun i => ?_, fun i => ?_, fun i k h => ?_⟩
    · refine Fin.cases h0 (fun i => ?_) i; exact a _
    · refine Fin.cases (by simp) (fun i => ?_) i; exact d i.castSucc i.succ (by simp)
    · induction k using Fin.cases with
      | zero => exact absurd h (Fin.not_lt_zero i)
      | succ k =>
        have hk : i ≤ k.castSucc := Fin.le_castSucc_iff.2 h
        refine ⟨?_, mono _ _ hk (c i)⟩
        induction i using Fin.cases with
        | zero => exact Set.empty_subset _
        | succ i => exact mono i.castSucc k.castSucc (Fin.castSucc_le_castSucc_iff.2 (Fin.succ_le_castSucc_iff.1 hk).le)
  · rintro ⟨φ, a, b, c⟩
    let ψ : Fin (D + 1) → Set A := fun i => if h : (i : ℕ) + 1 < D + 1 then φ ⟨i + 1, h⟩ else Set.univ
    have sub : ∀ i k : Fin (D + 1), i < k → ψ i ⊆ ψ k := fun i k h => by
      by_cases hk : (k : ℕ) + 1 < D + 1
      · have hi : (i : ℕ) + 1 < D + 1 := by have : (i : ℕ) < k := h; omega
        simp only [ψ, dite_eq_left hk, dite_eq_left hi]
        exact (c _ _ (show (i : ℕ) + 1 < k + 1 by have : (i : ℕ) < k := h; omega)).1
      · simp only [ψ, dite_eq_right hk]; exact Set.subset_univ _
    have mem : ∀ i, v i ∈ ψ i := fun i => by
      by_cases hi : (i : ℕ) + 1 < D + 1
      · simp only [ψ, dite_eq_left hi]; exact (c i _ (show (i : ℕ) < i + 1 by omega)).2
      · simp only [ψ, dite_eq_right hi]; trivial
    have nm : ∀ i k : Fin (D + 1), i < k → v k ∉ ψ i := fun i k h => by
      have h' : (i : ℕ) < k := h
      have hi : (i : ℕ) + 1 < D + 1 := by omega
      simp only [ψ, dite_eq_left hi]
      rcases (Nat.succ_le_of_lt h').eq_or_lt with e | e
      · have : (⟨i + 1, hi⟩ : Fin (D + 1)) = k := Fin.ext e
        rw [this]; exact b k
      · exact fun q => b k ((c ⟨i + 1, hi⟩ k e).1 q)
    refine ⟨ψ, fun i => ?_, fun i k h => ⟨sub i k h, fun q => nm i k h (q (mem k))⟩, fun i h => ?_, mem, fun i k h => nm i k (show (i : ℕ) < k by omega)⟩
    · by_cases hi : (i : ℕ) + 1 < D + 1
      · simp only [ψ, dite_eq_left hi]; exact a _
      · simp only [ψ, dite_eq_right hi]; exact h1
    · simp only [ψ, dite_eq_right (show ¬ (i : ℕ) + 1 < D + 1 by omega)]

lemma univ_mem {d : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin (d + 1) → ℝ} (h : IsFacetList d L g) : Set.univ ∈ L := (h.faces _).2 ⟨0, by simp, fun v hv => absurd trivial hv⟩

lemma frame_eq [Fintype J] [∀ j, Fintype (V j)] [NeZero (D + 1)] (l : J → Fin (D + 2) → ℝ) (F : ∀ j, V j → Fin (D + 2) → ℝ) (v : ∀ j, Fin (D + 1) → V j) (j : J) :
    frame (d := D + 1) l F v j = PT4.Dw.mXD (dm := fun _ => D) l F v j := by
  funext i
  induction i using Fin.cases with
  | zero => exact ite_eq_left rfl
  | succ i => exact ite_eq_right (Fin.succ_ne_zero i)

lemma null_iff [NeZero (D + 1)] {S : Type} {j0 : J} {C : Set (unitInterval × S → ℝ)} {A : J → S → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ} :
    HomotopicToOneConstant j0 C A ↔ PT4.Dw.NullWD j0 C A :=
  ⟨fun ⟨K, H, a, b, c, d⟩ => ⟨K, H, a, fun j x => (b x).1 j, fun x => (b x).2.1, fun x => (b x).2.2, c, d⟩, fun ⟨K, H, a, b, b', b'', c, d⟩ => ⟨K, H, a, fun x => ⟨fun j => b j x, b' x, b'' x⟩, c, d⟩⟩

end compare

/-! ### Realized families -/
section realized

/-- The relation of the shape space on the points with the property `p`. -/
abbrev Rel {U : Type} {d : ℕ} (p : (U → Fin d → ℝ) → Prop) : {w // p w} → {w // p w} → Prop := fun w w' => IsProjIso w.1 w'.1 (Equiv.refl U)

/-- Polytopes with the same faces have the same realizations, so also the same shape space. -/
lemma transport {U ν' : Type} {d : ℕ} {S' : Set (ν' → ℝ)} (M : (U → Fin d → ℝ) → S' → Prop) {P Q : U → Fin d → ℝ} (h : IsCombIso P Q (Equiv.refl U))
    (H : ∃ Θ : ShapeSpace P ≃ₜ S', IsBiregular Θ ∧ ∀ w : Realization P, M w.1 (Θ (classOf w))) : ∃ Θ : ShapeSpace Q ≃ₜ S', IsBiregular Θ ∧ ∀ w : Realization Q, M w.1 (Θ (classOf w)) := by
  have key : ∀ p q : (U → Fin d → ℝ) → Prop, p = q →
      (∃ Θ : Quot (Rel p) ≃ₜ S', ((∀ n, MarkedFacets.Challenge.IsRegular (fun (w : {w // p w}) (a : U × Fin d) => w.1 a.1 a.2) fun w => (Θ (Quot.mk _ w)).1 n) ∧
        ∃ W : S' → {w // p w}, (∀ y, Quot.mk _ (W y) = Θ.symm y) ∧ ∀ a k, IsRegularOn S' fun y => (W y).1 a k) ∧ ∀ w : {w // p w}, M w.1 (Θ (Quot.mk _ w))) →
      (∃ Θ : Quot (Rel q) ≃ₜ S', ((∀ n, MarkedFacets.Challenge.IsRegular (fun (w : {w // q w}) (a : U × Fin d) => w.1 a.1 a.2) fun w => (Θ (Quot.mk _ w)).1 n) ∧
        ∃ W : S' → {w // q w}, (∀ y, Quot.mk _ (W y) = Θ.symm y) ∧ ∀ a k, IsRegularOn S' fun y => (W y).1 a k) ∧ ∀ w : {w // q w}, M w.1 (Θ (Quot.mk _ w))) := by
    rintro p _ rfl h; exact h
  refine key (fun w => IsPolytope w ∧ IsCombIso P w (Equiv.refl U)) (fun w => IsPolytope w ∧ IsCombIso Q w (Equiv.refl U)) ?_ H
  funext w
  exact propext (and_congr_right fun _ => ⟨fun q => PT4.G.comb_trans (PT4.G.comb_symm h) q, fun q => PT4.G.comb_trans h q⟩)

variable {D : ℕ} {J s : Type} {V : J → Type} [∀ j, Fintype (V j)] {E H : Finset (MvPolynomial s ℚ)} {L : ∀ j, Set (Set (V j))}

/-- The faces of a marked facet are given by its vectors. -/
lemma faces_of {U : Type} [Fintype U] {w : U → Fin (D + 1) → ℝ} (hw : IsPolytope w) {A : Type} {L : Set (Set A)} {e : A → U} (inj : Function.Injective e) (hF : IsFacet w (Set.range e))
    {g : A → Fin (D + 2) → ℝ} (hg : IsFacetList (D + 1) L g) (T : (ℝ × (Fin (D + 1) → ℝ)) ≃ₗ[ℝ] (Fin (D + 2) → ℝ)) {k : A → ℝ} (hT : ∀ v, 0 < k v ∧ T (1, w (e v)) = k v • g v) (Z : Set A) :
    IsFace w (e '' Z) ↔ Z ∈ L := by
  have M := PT4.Dw.mkd_facet (J := Unit) (V := fun _ => A) hw (e := fun _ => e) (fun _ => inj) (fun i j h => absurd rfl h) fun _ => hF
  have K := PT4.Dw.facA_of (L := {Z | IsFace w (e '' Z)}) hw inj hF.1 (M.rk ()) (fun _ => Iff.rfl) T hT
  exact (K.ls Z).symm.trans ((facetList_iff.1 hg).ls Z)

omit [∀ j, Fintype (V j)] in
lemma realized_iff (ne : (Basic E H).Nonempty) {F : Basic E H → ∀ j, V j → Fin (D + 2) → ℝ} (hF : ∀ y j, IsFacetList (D + 1) (L j) (F y j)) :
    IsRealized (D + 1) F ↔ PT4.Dw.RealizedMD E H L F := by
  constructor
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, h4, ⟨E', H', h5⟩, h6, ⟨h7, W, h8, h9⟩, h10⟩
    have h5' : S' = Basic E' H' := h5
    subst h5'
    have fac : ∀ w : Realization P, ∀ j, IsFacet w.1 (Set.range (e j)) := fun w j => by
      have c : ∀ Z, IsFace P Z ↔ IsFace w.1 Z := PT4.Dw.comb_iff w.2.2
      exact ⟨(c _).1 (h4 j).1, (h4 j).2.1, fun Z hZ => (h4 j).2.2 Z ((c _).2 hZ)⟩
    have cl : ∀ y w, Θ' (classOf w) = y ↔ IsProjIso (W y).1 w.1 (Equiv.refl U) := fun y w => by
      rw [← Homeomorph.eq_symm_apply, ← h8 y]
      exact eq_comm.trans (PT4.G.cl_eq (v := P))
    refine ⟨U, fU, fun y => (W (θ.symm y)).1, e, s', fs, E', H', θ, h6, fun u k => ?_, fun y => (W _).2.1, fun y y' => PT4.G.comb_trans (PT4.G.comb_symm (W _).2.2) (W _).2.2, h2, h3, fun y j => fac _ j,
      fun y j Z => ?_, fun y0 => ?_⟩
    · simp only [Homeomorph.symm_apply_apply]; exact h9 u k
    · obtain ⟨T, k, hT⟩ := h10 (W (θ.symm y))
      exact faces_of (W _).2.1 (h2 j) (fac _ j) (hF _ j) T (hT j) Z
    · obtain ⟨Θ, t1, t2⟩ := transport (S' := Basic E' H') (fun w z => (∀ y, z = y ↔ IsProjIso (W y).1 w (Equiv.refl U)) ∧ PT4.Dw.JointMD (F (θ z)) w e) (W (θ.symm y0)).2.2
        ⟨Θ', ⟨h7, W, h8, h9⟩, fun w => ⟨fun y => cl y w, h10 w⟩⟩
      refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => (t2 w).2⟩
      refine Iff.trans ?_ ((t2 w).1 (θ.symm y))
      exact (Homeomorph.eq_symm_apply θ).symm
  · rintro ⟨U, fU, Q, e, s', fs, E', H', θ, h1, h2, h3, h4, i1, i2, h5, h6, h7⟩
    obtain ⟨Θ, ⟨Θ', t1, rfl⟩, -, t2⟩ := h7 ⟨_, ne.some_mem⟩
    exact ⟨U, fU, Q ⟨_, ne.some_mem⟩, e, s', fs, _, θ, Θ', h3 _, i1, i2, h5 _, ⟨E', H', rfl⟩, h1, t1, t2⟩

end realized

/-! ### Dimension four -/

/-- For `d = 4` a family is realized in the sense of this file if and only if it is realized in the sense of `Challenge.lean`. -/
theorem realized_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsRealized 4 F ↔ MarkedFacets.Challenge.IsRealized F := Iff.rfl

/-- For `d = 4` a regular family of systems is the same as in `Challenge.lean`. -/
theorem family_four {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsRegularFamily 4 L F ↔ MarkedFacets.Challenge.IsRegularFamily L F :=
  and_congr_right fun _ => forall_congr' fun _ => and_congr (forall_congr' fun _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩) Iff.rfl

/-! ### The theorem -/

variable {ν J : Type} [Fintype ν] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))}

/-- **The joint frame map exists.** Let `d ≥ 1`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of at least two facets of `d`-polytopes on `S`. There are semialgebraic forms and a vertex flag of
each facet; and for each choice of the forms and of the flags there is exactly one joint frame map `A`, and its values are in the space `W_m`. -/
theorem joint_frame_map_exists (d : ℕ) [NeZero d] (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (∃ l v, IsChoice (SemialgebraicFunctions S) L F l v) ∧
    ∀ (C : Set (S → ℝ)) l v, IsChoice C L F l v → ∃ A, IsFrameMap F l v j0 A ∧ (∀ A', IsFrameMap F l v j0 A' → A' = A) ∧ ∀ y, InW j0 fun j => A j y := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = Basic E H := hS'
  subst hS'
  have : Nonempty (Basic E H) := ne.to_subtype
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  let y0 : Basic E H := Classical.arbitrary _
  have K : ∀ y j, PT4.Noc.FacA D (L j) (F y j) := fun y j => facetList_iff.1 ((hF.2 y).1 j)
  have fl : ∀ {v : ∀ j, Fin (D + 1) → V j}, (∀ j, IsVertexFlag (L j) (v j)) ↔ ∀ j, PT4.Mx.CrnX (L j) (v j) := fun {v} => forall_congr' fun j =>
    flag_iff ((hF.2 y0).1 j).pointed (univ_mem ((hF.2 y0).1 j))
  constructor
  · choose v hv using fun j => PT4.Dw.crn_exD (K y0 j)
    obtain ⟨l, l1, l2⟩ := PT4.Dw.forms_clsD (PT4.Jf.cd_cls (Basic E H)) J2 (fun j a i => PT4.Jc.expl_cd (.reg (hF.1 j a i))) K hv fun y => (hF.2 y).2.imp fun _ => forms_iff.1
    refine ⟨l, v, fun j i => ?_, fun y => forms_iff.2 (l2 y), fl.2 hv⟩
    show _ ∈ PT4.Jf.CsF (Basic E H)
    rw [PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _)]; exact l1 j i
  · rintro C l v ⟨-, P, hv⟩
    have key : ∀ y, ∃ A : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j n, frame (fun j => l j y) (F y) v j n = ∑ i, A j i n • frame (fun j => l j y) (F y) v j0 i) ∧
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
      refine ⟨A, fun j n => ?_, fun A' h' => a2 A' fun j n => ?_, fun j => ?_, a4, a5⟩
      · simp only [col]; exact a1 j n
      · have := h' j n; simp only [col] at this; exact this
      · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 (a3 j))).ne_zero
    choose A h1 h2 h3 using key
    exact ⟨fun j y => A y j, fun y => h1 y, fun A' h' => funext fun j => funext fun y => congrFun (h2 y (fun j => A' j y) (h' y)) j, h3⟩

/-- **Joint position in every dimension.** Let `d ≥ 4` and `m ≥ 2`, let `S` be a non-empty basic set, and let `F` be a regular family of systems of `m` facets of `d`-polytopes on `S`. Then `F` is realized if and only if,
for some semialgebraic choice of the forms `l j` and some choice of a vertex flag of each facet, its joint frame map `S → W_m` is homotopic to one constant by a semialgebraic homotopy. If this holds for one choice,
it holds for every choice. -/
theorem joint_every_dimension (d : ℕ) [NeZero d] (hd : 4 ≤ d) (hS : IsBasic S) (ne : S.Nonempty) (J2 : 2 ≤ Fintype.card J) {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFamily d L F) (j0 : J) :
    (IsRealized d F ↔ ∃ l v A, IsChoice (SemialgebraicFunctions S) L F l v ∧ IsFrameMap F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) ∧
    ((∃ l v A, IsChoice (SemialgebraicFunctions S) L F l v ∧ IsFrameMap F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) →
      ∀ l v A, IsChoice (SemialgebraicFunctions S) L F l v → IsFrameMap F l v j0 A → HomotopicToOneConstant j0 (SemialgebraicHomotopies S) A) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have hF0 := hF
  obtain ⟨E, H, hS'⟩ := hS
  have hS' : S = Basic E H := hS'
  subst hS'
  have hD : 3 ≤ D := by omega
  have fl : ∀ {v : ∀ j, Fin (D + 1) → V j}, (∀ j, IsVertexFlag (L j) (v j)) ↔ ∀ j, PT4.Mx.CrnX (L j) (v j) := fun {v} => forall_congr' fun j =>
    flag_iff ((hF.2 ⟨_, ne.some_mem⟩).1 j).pointed (univ_mem ((hF.2 ⟨_, ne.some_mem⟩).1 j))
  have key : IsRealized (D + 1) F ↔ ∃ l v A, IsChoice (SemialgebraicFunctions (Basic E H)) L F l v ∧ IsFrameMap F l v j0 A ∧ HomotopicToOneConstant j0 (SemialgebraicHomotopies (Basic E H)) A := by
    refine (realized_iff ne fun y j => (hF.2 y).1 j).trans ((PT4.De.theoremA hD ν E H ne J j0 V L F J2 hF.1).trans ⟨?_, ?_⟩)
    · rintro ⟨-, l, v, a, b, c, A, r, n⟩
      exact ⟨l, v, A, ⟨a, fun y => forms_iff.2 (b y), fl.2 c⟩, fun y j n => by simp only [frame_eq]; exact r y j n, null_iff.2 n⟩
    · rintro ⟨l, v, A, ⟨a, b, c⟩, r, n⟩
      exact ⟨fun y j => facetList_iff.1 ((hF.2 y).1 j), l, v, a, fun y => forms_iff.1 (b y), fl.1 c, A, fun y j n => by have := r y j n; simp only [frame_eq] at this; exact this, null_iff.1 n⟩
  refine ⟨key, fun h l v A c r => ?_⟩
  obtain ⟨A', r', n⟩ := PT4.De.theoremAEvery hD ν E H ne J j0 V L F J2 hF.1 ((realized_iff ne fun y j => (hF.2 y).1 j).1 (key.2 h)) l v c.1 (fun y => forms_iff.1 (c.2.1 y)) (fl.1 c.2.2)
  obtain ⟨A0, -, u, -⟩ := (joint_frame_map_exists (D + 1) ⟨E, H, rfl⟩ ne J2 hF0 j0).2 _ l v c
  rw [u A r, ← u A' fun y j n => by simp only [frame_eq]; exact r' y j n]
  exact null_iff.2 n

end MarkedFacets.Marked.EveryDimension
