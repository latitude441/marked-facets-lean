/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge
public import MarkedFacets.Solution
public import MarkedFacets.JointFaces
public import MarkedFacets.IndependentFaces
public import MarkedFacets.IndependentSpans
public import MarkedFacets.JointPositionSets
public import Library.SlackRing.EveryDimension

@[expose] public section

/-!
# The statements of `AuditExtra/Challenge.lean`, derived from the theorems of this repository

Hand proof. Each theorem here is deduced from the theorem of `MarkedFacets/` or `Library/` that carries the printed claim. The work is only the comparison of the two sets of definitions, one equivalence for each notion.
For Corollary 1.7 there is one more step: the type of a marked face gives its dimension (`markedFace_rank`).
Fidelity. Each statement is the proposition of `Challenge.lean` with the same name; none was changed for a proof. Theorem K is in `SolutionK.lean`: `MarkedFacets/VertexCounts.lean` cannot be imported together with
`MarkedFacets/Solution.lean` (two library files declare one name).
-/

set_option linter.unusedVariables false

namespace AuditExtra.Solution

open MvPolynomial Module Matrix AuditExtra.Challenge
open MarkedFacets.Challenge (IsPolytope IsFace Realization ShapeSpace classOf PairwiseDisjoint IsBasic IsRegularOn)
open MarkedFacets.Marked

theorem theorem_A : Theorem_A := MarkedFacets.Solution.theorem_A
theorem theorem_B : Theorem_B := MarkedFacets.Solution.theorem_B
theorem theorem_1_1 : Theorem_1_1 := MarkedFacets.Solution.corollary_1_1
theorem theorem_C : Theorem_C := MarkedFacets.Solution.theorem_C
theorem theorem_1_2 : Theorem_1_2 := MarkedFacets.Solution.corollary_1_2
theorem theorem_1_3 : Theorem_1_3 := MarkedFacets.Solution.corollary_1_3
theorem theorem_1_4 : Theorem_1_4 := MarkedFacets.Solution.corollary_1_4
theorem theorem_D : Theorem_D := MarkedFacets.Solution.theorem_D
theorem theorem_E : Theorem_E := MarkedFacets.Solution.theorem_E
theorem theorem_F : Theorem_F := MarkedFacets.Solution.theorem_F
theorem theorem_G_b : Theorem_G_b := MarkedFacets.Solution.theorem_G_b
theorem theorem_H : Theorem_H := MarkedFacets.Solution.theorem_H

/-- Theorem G (a): the first part of `MarkedFacets.Solution.theorem_G_a`. -/
theorem theorem_G_a : Theorem_G_a := fun ν _ S hS ne co J _ J2 V _ L F hF j0 A hA =>
  (MarkedFacets.Solution.theorem_G_a ν S hS ne co J J2 V L F hF).1 j0 A hA

/-! ## Theorem I and Corollary 1.6 -/

section faces
variable {ν J : Type} {V : J → Type}

theorem coneOver_iff {n a : ℕ} {A : Type} {L : Set (Set A)} {g : A → Fin n → ℝ} : IsConeOver a L g ↔ FacesEveryDimension.IsFaceList a L g :=
  ⟨fun h => ⟨h.rank, h.pointed, h.vertices, h.faces⟩, fun h => ⟨h.rank, h.pointed, h.vertices, h.faces⟩⟩

theorem family_iff {d : ℕ} {a : J → ℕ} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} :
    IsRegularFaceFamily d a L F ↔ FacesEveryDimension.IsRegularFamilyOfFaces d a L F :=
  and_congr_right fun _ => forall_congr' fun _ => and_congr_left fun _ => forall_congr' fun _ => coneOver_iff

/-- The dimension clause of the release follows from the linear bijection at `w = P`. -/
theorem realizedByFaces_iff {d : ℕ} {a : J → ℕ} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsRegularFaceFamily d a L F) :
    IsRealizedByFaces d F ↔ FacesEveryDimension.IsRealized d a F := by
  constructor
  · rintro ⟨U, fU, P, e, ν', fν, S', θ, Θ', h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨U, fU, P, e, ν', fν, S', θ, Θ', h1, h2, fun i j ij v v' q => Set.disjoint_left.1 (h3 i j ij) ⟨v, rfl⟩ ⟨v', q.symm⟩, fun j => ⟨h4 j, ?_⟩, h5, h6, h7, h8⟩
    obtain ⟨T, k, hT⟩ := h8 ⟨P, h1, fun Z => by simp⟩
    exact (FacesEveryDimension.rank_eq T (hT j)).trans ((hF.2 _).1 j).rank
  · rintro ⟨U, fU, P, e, ν', fν, S', θ, Θ', h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨U, fU, P, e, ν', fν, S', θ, Θ', h1, h2, fun i j ij => Set.disjoint_left.2 ?_, fun j => (h4 j).1, h5, h6, h7, h8⟩
    rintro _ ⟨v, rfl⟩ ⟨v', q⟩
    exact h3 i j ij v v' q.symm

variable [Fintype J] [∀ j, Fintype (V j)]

theorem faceFrame_eq {d : ℕ} (a : J → ℕ) (l : J → Fin (d + 1) → ℝ) (F : ∀ j, V j → Fin (d + 1) → ℝ) (v : ∀ j, Fin (a j + 1) → V j) (j : J) :
    faceFrame a l F v j = FacesEveryDimension.frame l F v j := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [faceFrame, FacesEveryDimension.frame]
  · simp [faceFrame, FacesEveryDimension.frame, Fin.succ_ne_zero]

theorem contractible_iff {d : ℕ} {a : J → ℕ} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin (d + 1) → ℝ} :
    IsContractible d a L F ↔ FacesEveryDimension.IsContractible d a L F := by
  constructor
  · rintro ⟨l, v, R, B, ⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, K, H, k1, k2, k3, k4⟩
    exact ⟨l, v, R, B, K, H, h1, h2, h3, h4, fun y => (h5 y).1, fun y => (h5 y).2, fun y j n => by rw [← h6, faceFrame_eq], k1, k2, k3, k4⟩
  · rintro ⟨l, v, R, B, K, H, h1, h2, h3, h4, h5, h5', h6, k1, k2, k3, k4⟩
    exact ⟨l, v, R, B, ⟨h1, h2⟩, h3, ⟨h4, fun y => ⟨h5 y, h5' y⟩⟩, fun y j i => by rw [← h6, faceFrame_eq], K, H, k1, k2, k3, k4⟩

end faces

theorem theorem_I : Theorem_I := fun d hd ν _ S hS ne J _ J2 V _ a _ L F hF =>
  (realizedByFaces_iff hF).trans <| (FacesEveryDimension.joint_faces_every_dimension d hd hS ne J2 (family_iff.1 hF)).trans
    ⟨fun ⟨ν', f, S', θ, F', h1, h2, h3, h4, h5⟩ => ⟨ν', f, S', θ, F', h1, h2, family_iff.2 h3, contractible_iff.2 h4, h5⟩,
      fun ⟨ν', f, S', θ, F', h1, h2, h3, h4, h5⟩ => ⟨ν', f, S', θ, F', h1, h2, family_iff.1 h3, contractible_iff.1 h4, h5⟩⟩

theorem theorem_1_6 : Theorem_1_6 := fun d hd ν _ S hS ne J _ J2 V _ a _ L F hF ind =>
  (realizedByFaces_iff hF).2 (FacesEveryDimension.independent_faces d hd hS ne J2 (family_iff.1 hF) ind)

theorem theorem_1_6_spans : Theorem_1_6_spans := fun d hd ν _ S hS ne J _ J2 V _ a ha L F hF ind => by
  obtain ⟨U, fU, P, e, ν', fν, S', θ, Θ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := theorem_1_6 d hd ν S hS ne J J2 V a ha L F hF ind
  exact ⟨U, fU, P, e, ν', fν, S', θ, Θ', ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, FacesEveryDimension.spans_independent ind h8⟩

/-! ## Theorem J -/

section ring
open PT4.SlackRing PT4.GConv

theorem localization_congr {C : Type} [CommRing C] [Algebra ℚ C] {M N : Submonoid C} (h : M = N) :
    ∃ e : Localization M ≃ₐ[ℚ] Localization N, ∀ c, e (algebraMap C _ c) = algebraMap C _ c := by
  subst h
  exact ⟨AlgEquiv.refl, fun _ => rfl⟩

variable {σ : Type} {W : Ideal (MvPolynomial σ ℚ)} {X : Set (σ → ℝ)} {S : Set ((MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ)}

theorem value_hom (q : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ) (p : MvPolynomial σ ℚ) : q (Ideal.Quotient.mk W p) = aeval (fun i => q (Ideal.Quotient.mk W (.X i))) p := by
  have : q.comp (Ideal.Quotient.mkₐ ℚ W) = aeval fun i => q (Ideal.Quotient.mk W (.X i)) := MvPolynomial.algHom_ext fun i => by simp
  exact congrArg (fun g : MvPolynomial σ ℚ →ₐ[ℚ] ℝ => g p) this

/-- The two sets of inverted elements are the same. -/
theorem inverted_eq (h0 : ∀ x ∈ X, ∀ p ∈ W, aeval x p = (0 : ℝ)) (h1 : ∀ q : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ, q ∈ S ↔ (fun i => q (Ideal.Quotient.mk W (.X i))) ∈ X) :
    (nonvanishing X).map (Ideal.Quotient.mk W) = NoZero S := by
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩ q hq
    show q (Ideal.Quotient.mk W p) ≠ 0
    rw [value_hom]; exact hp _ ((h1 q).1 hq)
  · intro ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, fun x hx => ?_, rfl⟩
    have hq : Ideal.Quotient.liftₐ W (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] ℝ) (h0 x hx) ∈ S := (h1 _).2 (by
      convert hx using 1
      funext i
      exact aeval_X x i)
    exact ha _ hq

theorem ring_iso (h0 : ∀ x ∈ X, ∀ p ∈ W, aeval x p = (0 : ℝ)) (h1 : ∀ q : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ, q ∈ S ↔ (fun i => q (Ideal.Quotient.mk W (.X i))) ∈ X) :
    ∃ e : RingAt W X ≃ₐ[ℚ] At S, ∀ (x : σ → ℝ) (hx : x ∈ X) (hI : ∀ p ∈ W, aeval x p = (0 : ℝ)) (q : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ) (hq : q ∈ S),
      (∀ i, q (Ideal.Quotient.mk W (.X i)) = x i) → ∀ r, atPt S q hq (e r) = evalAt W X x hx hI r := by
  obtain ⟨e, he⟩ := localization_congr (inverted_eq h0 h1)
  refine ⟨e, fun x hx hI q hq hv r => ?_⟩
  have : (atPt S q hq).comp (e : RingAt W X →+* At S) = evalAt W X x hx hI := by
    refine IsLocalization.ringHom_ext ((nonvanishing X).map (Ideal.Quotient.mk W)) (RingHom.ext fun a => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have e1 : evalAt W X x hx hI (algebraMap _ (RingAt W X) (Ideal.Quotient.mk W p)) = aeval x p := by
      unfold evalAt
      rw [IsLocalization.lift_eq]; rfl
    show atPt S q hq (e (algebraMap _ _ (Ideal.Quotient.mk W p))) = evalAt W X x hx hI (algebraMap _ (RingAt W X) (Ideal.Quotient.mk W p))
    rw [e1, he, atPt_alg, value_hom, funext hv]
  exact congrArg (fun g : RingAt W X →+* ℝ => g r) this

theorem spanningForest_iff {V : Type} {d : ℕ} {P : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Facet P)} (h : IsSpanningForest P T) : PT4.GConv.SpanForest (W := V ⊕ Fac P) T (graph P) :=
  ⟨h.le, h.acyclic, funext fun x => funext fun y => propext ⟨fun k => k.mono h.le, h.spanning x y⟩⟩

theorem normalizedSlack_eq {V : Type} [Fintype V] {d : ℕ} (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : normalizedSlack P T = (NF (V := V) P T : Set (V × Fac P → ℝ)) := by
  ext m
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, (rank_le_iff _ _).2 fun a b => h4 a b, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h4, fun a b => (rank_le_iff _ _).1 h3 a b⟩

theorem slackIdeal_eq {V : Type} {d : ℕ} (P : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Facet P)) : slackIdeal P T = Ideal.span (slackEqs (V := V) P T) := rfl

end ring

open PT4.SlackRing PT4.GConv in
theorem theorem_J : Theorem_J := by
  intro d hd n I hI N
  obtain ⟨V, fV, P, h1, h2, h3⟩ := theorem_J_shape hd I hI N
  refine ⟨V, fV, P, h2, h1, fun T hT => ?_⟩
  have hT' := spanningForest_iff hT
  obtain ⟨φ, Θ, H, bi⟩ := h3 T hT'
  obtain ⟨Ω, k1, -⟩ := classes_are_matrices h2 hT'
  obtain ⟨eA, hA⟩ := ring_iso (W := slackIdeal P T) (X := normalizedSlack P T) (S := MP (V := V) P T) (fun x hx => slackIdeal_zero hx) (fun q => by
    rw [normalizedSlack_eq]
    exact ⟨fun h => mp_nf h, fun h => h.1.pos⟩)
  obtain ⟨eB, hB⟩ := ring_iso (W := I) (X := realZeros I) (S := Set.univ) (fun x hx => hx) (fun q => ⟨fun _ p hp => by
    rw [← value_hom, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero], fun _ => trivial⟩)
  refine ⟨eA.trans (φ.trans eB.symm), Θ, bi, fun w => ?_⟩
  have hc : IsSlack w.1 (Ω (PT4.G.cl w)).1 := (k1 w _).1 rfl
  have hm : (Ω (PT4.G.cl w)).1 ∈ normalizedSlack P T := by rw [normalizedSlack_eq]; exact (Ω (PT4.G.cl w)).2
  refine ⟨(Ω (PT4.G.cl w)).1, hm, ?_, fun x => ?_⟩
  · obtain ⟨k, a, k0, h⟩ := hc
    refine ⟨k, k0, fun g => ⟨a g (1, 0), fun i => a g (0, Pi.single i 1), fun v => ?_⟩⟩
    refine (h v g).trans (congrArg _ ?_)
    have e : ((1 : ℝ), w.1 v) = (1, 0) + ∑ i, w.1 v i • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
        exact pi_eq_sum_univ' (w.1 v)
    rw [e, map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  · obtain ⟨p, hp, e⟩ := nf_mp (Ω (PT4.G.cl w)).2
    have q0 : ∀ f ∈ I, (aeval (Θ (PT4.G.cl w)).1 : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ) f = 0 := (Θ (PT4.G.cl w)).2
    have a1 := H w (Ω (PT4.G.cl w)) hc p hp (Ideal.Quotient.liftₐ I _ q0) (fun s => (e _).trans (aeval_X _ _)) (fun j => aeval_X _ j) (eA x)
    have a2 := hA _ hm (slackIdeal_zero hm) p hp (fun s => (e _).trans (aeval_X _ _)) x
    have a3 := hB _ (Θ (PT4.G.cl w)).2 (Θ (PT4.G.cl w)).2 (Ideal.Quotient.liftₐ I _ q0) trivial (fun j => aeval_X _ j) (eB.symm (φ (eA x)))
    rw [AlgEquiv.apply_symm_apply] at a3
    exact a3.symm.trans (a1.trans a2)

/-! ## Corollary 1.7 -/

section rank
open PT4.GConv PT4Fin

/-- A list whose faces are faces of another list has at most the rank of the other list. -/
theorem rank_mono {A E E' : Type} [Finite A] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] {x : A → E} {x' : A → E'} (h0 : Vf x ∅)
    (h : ∀ Z, Vf x Z → Vf x' Z) : rk x Set.univ ≤ rk x' Set.univ := by
  obtain ⟨c, c1, c2⟩ := PT4.Au.chain h0 (rk x Set.univ) Set.univ (vf_univ x) rfl
  have key : ∀ i ≤ rk x Set.univ, i ≤ rk x' (c i) := fun i => by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have := face_rk_lt (h _ (c2 i hi).1) (c2 i hi).2.1
      have := ih (by omega)
      omega
  have := key _ le_rfl
  rwa [c1] at this

/-- The type of a marked face gives its dimension. -/
theorem markedFace_rank {A V : Type} [Finite V] {s d : ℕ} {G : A → Fin s → ℝ} {P : V → Fin d → ℝ} {e : A → V} (hG : MarkedFacets.Challenge.IsPolytope G) (h : IsMarkedFace G P e) :
    finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e v)))) = s + 1 := by
  obtain ⟨inj, hF, hL⟩ := h
  have : Finite A := Finite.of_injective e inj
  have t : ∀ Z, Vf (hom G) Z ↔ Vf (fun a => hom P (e a)) Z := fun Z => by
    refine (isFace_vf G Z).symm.trans ((hL Z).trans ((isFace_vf P _).trans ⟨?_, fun k => PT4.Jk.face_face ((isFace_vf P _).1 hF) k⟩))
    rintro ⟨f, f0, f1⟩
    exact ⟨f, fun a ha => f0 _ ⟨a, ha, rfl⟩, fun a ha => f1 _ fun ⟨b, hb, q⟩ => ha (inj q ▸ hb)⟩
  have r := le_antisymm (rank_mono (vf_empty G) fun Z => (t Z).1) (rank_mono ((t ∅).1 (vf_empty G)) fun Z => (t Z).2)
  rw [rk_univ hG] at r
  unfold rk at r
  rw [Set.image_univ] at r
  exact r.symm

end rank

section positions
variable {m : ℕ} {I : Fin m → Type} {r : Fin m → ℕ} {d : ℕ}

theorem marked_iff {G : ∀ j, I j → Fin (r j) → ℝ} (hG : ∀ j, IsPolytope (G j)) {V : Type} [Finite V] {P : V → Fin d → ℝ} {e : ∀ j, I j → V} :
    (IsPolytope P ∧ PairwiseDisjoint e ∧ ∀ j, IsMarkedFace (G j) P (e j)) ↔ JointPositions.HasMarkedFaces G P e := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => (h3 j).1, fun i j ij v v' q => Set.disjoint_left.1 (h2 i j ij) ⟨v, rfl⟩ ⟨v', q.symm⟩, fun j => ⟨(h3 j).2.1, markedFace_rank (hG j) (h3 j)⟩, fun j Y => ((h3 j).2.2 Y).symm⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun i j ij => Set.disjoint_left.2 ?_, fun j => ⟨h2 j, (h4 j).1, fun Z => (h5 j Z).symm⟩⟩
    rintro _ ⟨v, rfl⟩ ⟨v', q⟩
    exact h3 i j ij v v' q.symm

theorem setOfPositions_iff {G : ∀ j, I j → Fin (r j) → ℝ} (hG : ∀ j, IsPolytope (G j)) {Z : Set (∀ j, I j → Fin (d + 1) → ℝ)} : IsSetOfPositions d G Z ↔ JointPositions.IsSetOfPositions G Z :=
  ⟨fun ⟨V, f, P, e, h1, h2, h3, h4⟩ => ⟨V, f, P, e, (marked_iff hG).1 ⟨h1, h2, h3⟩, h4⟩, fun ⟨V, f, P, e, h, h4⟩ =>
    have k := (marked_iff hG).2 h
    ⟨V, f, P, e, k.1, k.2.1, k.2.2, h4⟩⟩

theorem eachIsAPosition_iff {G : ∀ j, I j → Fin (r j) → ℝ} (hG : ∀ j, IsPolytope (G j)) {Z : Set (∀ j, I j → Fin (d + 1) → ℝ)} : EachIsAPosition G Z ↔ JointPositions.EachIsAPosition G Z :=
  forall₂_congr fun _ _ => ⟨fun ⟨V, f, P, e, h1, h2, h3, h4⟩ => ⟨V, f, P, e, (marked_iff hG).1 ⟨h1, h2, h3⟩, h4⟩, fun ⟨V, f, P, e, h, h4⟩ =>
    have k := (marked_iff hG).2 h
    ⟨V, f, P, e, k.1, k.2.1, k.2.2, h4⟩⟩

/-- Polynomials in the coordinates `κ` as polynomials in the coordinates `κ'`. -/
theorem renamed {κ κ' : Type} (ρ : κ → κ') (E : Finset (MvPolynomial κ ℚ)) :
    ∃ E' : Finset (MvPolynomial κ' ℚ), ∀ (y : κ' → ℝ) (M : ℝ → Prop), (∀ p ∈ E', M (aeval y p)) ↔ ∀ p ∈ E, M (aeval (y ∘ ρ) p) := by
  classical
  exact ⟨E.image (rename ρ), fun y M => by simp [aeval_rename]⟩

theorem semialgebraic_iff {Z : Set (∀ j, I j → Fin (d + 1) → ℝ)} : IsRationalSemialgebraic Z ↔ JointPositions.IsRationallySemialgebraic Z := by
  constructor
  · rintro ⟨n, E, Q, h⟩
    choose E' hE using fun s => renamed (fun x : Σ j, I j × Fin (d + 1) => ((⟨x.1, x.2.1⟩, x.2.2) : (Σ j, I j) × Fin (d + 1))) (E s)
    choose Q' hQ using fun s => renamed (fun x : Σ j, I j × Fin (d + 1) => ((⟨x.1, x.2.1⟩, x.2.2) : (Σ j, I j) × Fin (d + 1))) (Q s)
    refine ⟨n, E', Q', Set.ext fun y => ?_⟩
    show (fun j v a => y (⟨j, v⟩, a)) ∈ Z ↔ _
    rw [h]
    exact exists_congr fun s => and_congr (hE s y (· = 0)).symm (hQ s y (0 < ·)).symm
  · rintro ⟨n, E, Q, h⟩
    choose E' hE using fun s => renamed (fun x : (Σ j, I j) × Fin (d + 1) => (⟨x.1.1, x.1.2, x.2⟩ : Σ j, I j × Fin (d + 1))) (E s)
    choose Q' hQ using fun s => renamed (fun x : (Σ j, I j) × Fin (d + 1) => (⟨x.1.1, x.1.2, x.2⟩ : Σ j, I j × Fin (d + 1))) (Q s)
    refine ⟨n, E', Q', Set.ext fun F => ?_⟩
    have k := Set.ext_iff.1 h fun x => F x.1.1 x.1.2 x.2
    refine Iff.trans k (exists_congr fun s => and_congr ?_ ?_)
    · exact (hE s (fun x : Σ j, I j × Fin (d + 1) => F x.1 x.2.1 x.2.2) (· = 0)).symm
    · exact (hQ s (fun x : Σ j, I j × Fin (d + 1) => F x.1 x.2.1 x.2.2) (0 < ·)).symm

end positions

theorem theorem_1_7 : Theorem_1_7 := by
  constructor
  · intro d _ hd m hm I _ r G hr hG Z
    have : ∀ j, Fintype (I j) := fun j => Fintype.ofFinite (I j)
    refine (setOfPositions_iff hG).trans ((JointPositions.sets_of_joint_positions d hd (by simpa using hm) hr hG Z).trans ?_)
    exact and_congr Iff.rfl (and_congr (eachIsAPosition_iff hG).symm (and_congr semialgebraic_iff.symm Iff.rfl))
  · intro G hG
    obtain ⟨σ⟩ : Nonempty (Bool ≃ Fin 2) := ⟨finTwoEquiv.symm⟩
    have s : ∀ b, σ.symm (σ b) = b := σ.symm_apply_apply
    obtain ⟨Z, ⟨⟨F0, z0⟩, z1⟩, z2, ⟨n, E, Q, z3⟩, z4⟩ := JointPositions.orientation_needed (fun b => G (σ b)) fun b => hG _
    have back : ∀ F : Bool → Fin 4 → Fin 5 → ℝ, (fun b => (fun j => F (σ.symm j)) (σ b)) = F := fun F => funext fun b => congrArg F (s b)
    refine ⟨{F | (fun b => F (σ b)) ∈ Z}, ⟨⟨fun j => F0 (σ.symm j), ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · show (fun b => (fun j => F0 (σ.symm j)) (σ b)) ∈ Z
      rw [back]; exact z0
    · rintro F hF F' ⟨T, k, h⟩
      exact z1 _ hF _ ⟨T, fun b => k (σ b), fun b i => h (σ b) i⟩
    · intro F hF
      obtain ⟨U, fU, P, e, ⟨h1, h2, h3, h4, h5⟩, T, k, h⟩ := z2 _ hF
      refine ⟨U, fU, P, fun j => e (σ.symm j), h1, fun i j ij => Set.disjoint_left.2 ?_, fun j => ?_, T, fun j => k (σ.symm j), fun j i => ?_⟩
      · rintro _ ⟨v, rfl⟩ ⟨v', q⟩
        exact h3 _ _ (fun q => ij (σ.symm.injective q)) v v' q.symm
      · obtain ⟨b, rfl⟩ := σ.surjective j
        beta_reduce; rw [s]
        exact ⟨h2 b, (h4 b).1, fun Y => (h5 b Y).symm⟩
      · obtain ⟨b, rfl⟩ := σ.surjective j
        beta_reduce; rw [s]
        exact h b i
    · choose E' hE using fun s => renamed (fun x : (Σ _ : Bool, Fin 4) × Fin (4 + 1) => (⟨σ x.1.1, x.1.2, x.2⟩ : Σ _ : Fin 2, Fin 4 × Fin (4 + 1))) (E s)
      choose Q' hQ using fun s => renamed (fun x : (Σ _ : Bool, Fin 4) × Fin (4 + 1) => (⟨σ x.1.1, x.1.2, x.2⟩ : Σ _ : Fin 2, Fin 4 × Fin (4 + 1))) (Q s)
      refine ⟨n, E', Q', Set.ext fun F => ?_⟩
      have k := Set.ext_iff.1 z3 fun x => F (σ x.1.1) x.1.2 x.2
      refine Iff.trans k (exists_congr fun s => and_congr ?_ ?_)
      · exact (hE s (fun x : Σ _ : Fin 2, Fin 4 × Fin (4 + 1) => F x.1 x.2.1 x.2.2) (· = 0)).symm
      · exact (hQ s (fun x : Σ _ : Fin 2, Fin 4 × Fin (4 + 1) => F x.1 x.2.1 x.2.2) (0 < ·)).symm
    · rintro ⟨U, fU, P, e, h1, h2, h3, h4⟩
      refine z4 ⟨U, fU, P, fun b => e (σ b), ⟨h1, fun b => (h3 (σ b)).1, fun b b' q v v' q' => Set.disjoint_left.1 (h2 (σ b) (σ b') fun k => q (σ.injective k)) ⟨v, rfl⟩ ⟨v', q'.symm⟩,
        fun b => ⟨(h3 (σ b)).2.1, markedFace_rank (hG _) (h3 (σ b))⟩, fun b Y => ((h3 (σ b)).2.2 Y).symm⟩, Set.ext fun F => ?_⟩
      have k := Set.ext_iff.1 h4 fun j => F (σ.symm j)
      have k' : F ∈ Z ↔ (fun j => F (σ.symm j)) ∈ {F : Fin 2 → Fin 4 → Fin (4 + 1) → ℝ | (fun b => F (σ b)) ∈ Z} := by
        show F ∈ Z ↔ (fun b => (fun j => F (σ.symm j)) (σ b)) ∈ Z
        rw [back]
      refine k'.trans (k.trans ⟨?_, ?_⟩)
      · rintro ⟨w, T, q, h⟩
        exact ⟨w, T, fun b => q (σ b), fun b i => by have := h (σ b) i; beta_reduce at this; rw [s] at this; exact this⟩
      · rintro ⟨w, T, q, h⟩
        refine ⟨w, T, fun j => q (σ.symm j), fun j i => ?_⟩
        obtain ⟨b, rfl⟩ := σ.surjective j
        beta_reduce; rw [s]
        exact h b i

end AuditExtra.Solution
