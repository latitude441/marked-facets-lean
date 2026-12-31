/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge
public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The notions of Theorems E, F and G in `Challenge.lean` and in `Library/`

Hand proof. For the systems of facets `Challenge.lean` and the library have different records with the same fields. This file proves that the notions are equivalent, one by one: in each proof the fields of one record are put into the places of the other one. Then it proves Theorem F, Theorem G (a) up to the words "without a model", and the existence of the frame maps, in the form of `Challenge.lean`, from the theorems of the library. `Solution.lean` takes them from here. They are in a file of their own because the files on the examples and on Theorem H use them, and `Solution.lean` imports those files.

Fidelity. The statements `systems_theorem_F` and `systems_frame_maps` are the propositions `Theorem_F` and `FrameMapsExist` of `Challenge.lean`. The statement of `systems_theorem_G_a` is `TheoremGaWithModels`: it is `Theorem_G_a` of `Challenge.lean` without the words "without a model". `Solution.lean` adds them from `CompactExact.lean`. The hand proofs in words are in the first comment of `Solution.lean`.
-/

namespace MarkedFacets.Solution

open MarkedFacets.Challenge PT4.Ari

/-- Two realizations have the same class if and only if they are projectively equivalent, vertex by vertex. -/
theorem systems_classOf_eq {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {w w' : Realization v} : classOf w = classOf w' ↔ IsProjIso w.1 w'.1 (Equiv.refl V) :=
  PT4.G.cl_eq (v := v)

/-! ## The notions of Theorems E, F and G -/
section compare
variable {s J : Type} {V : J → Type} {E H : Finset (MvPolynomial s ℚ)} {L : ∀ j, Set (Set (V j))}

lemma threePolytope_iff {A : Type} {L : Set (Set A)} {g : A → Fin 5 → ℝ} : IsThreePolytope L g ↔ PT4.Jl.Fac3 L g :=
  ⟨fun h => ⟨h.rank, (h.faces _).1 h.pointed, fun v => (h.faces _).1 (h.vertices v), fun Z => (h.faces Z).symm⟩,
    fun h => ⟨h.rk, (h.ls _).1 h.pt, fun v => (h.ls _).1 (h.vt v), fun Z => (h.ls Z).symm⟩⟩

lemma forms_iff {F : ∀ j, V j → Fin 5 → ℝ} {l : J → Fin 5 → ℝ} : ArePositionForms F l ↔ PT4.Mf.PosM F l := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.z, h.p⟩⟩

lemma system_iff {F : ∀ j, V j → Fin 5 → ℝ} : IsSystem L F ↔ PL4J.Sys L F :=
  ⟨fun h => ⟨fun j => threePolytope_iff.1 (h.1 j), h.2.imp fun _ => forms_iff.1⟩, fun h => ⟨fun j => threePolytope_iff.2 (h.fac j), h.frm.imp fun _ => forms_iff.2⟩⟩

lemma family_of {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} (h : IsRegularFamily L F) : PL4J.SysFam E H L F := ⟨h.1, fun y => system_iff.1 (h.2 y)⟩

lemma realized_iff {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} : IsRealized F ↔ PL4J.Realized E H F := by
  constructor
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, h4, ⟨E', H', h5⟩, h6, h7, h8⟩
    have h5' : S' = Basic E' H' := h5
    subst h5'
    exact ⟨U, fU, P, e, s', fs, E', H', θ, Θ', h1, h2, h3, h4, h6, h7, h8⟩
  · rintro ⟨U, fU, P, e, s', fs, E', H', θ, Θ', h1, h2, h3, h4, h6, h7, h8⟩
    exact ⟨U, fU, P, e, s', fs, _, θ, Θ', h1, h2, h3, h4, ⟨E', H', rfl⟩, h6, h7, h8⟩

lemma edge_iff {A : Type} {L : Set (Set A)} {u v : A} : IsEdge L u v ↔ PT4.Jl.Ed (fun (f : PT4.Jl.Ft L) v => v ∈ f.1) u v :=
  ⟨fun h => ⟨h.1.symm, fun w hw => h.2 w fun Z hZ => hw ⟨Z, hZ⟩⟩, fun h => ⟨h.1.symm, fun w hw => h.2 w fun Z => hw Z.1 Z.2⟩⟩

lemma corner_iff {A : Type} {L : Set (Set A)} {a b c d : A} :
    IsCorner L a b c d ↔ ∃ B B', PT4.Jl.Cor (fun (f : PT4.Jl.Ft L) v => v ∈ f.1) a b c d B B' := by
  constructor
  · rintro ⟨e1, e2, e3, n1, n2, n3, Z, Z', hZ, hZ', ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, t, i1, i2⟩
    exact ⟨⟨Z, hZ⟩, ⟨Z', hZ'⟩, edge_iff.1 e1, edge_iff.1 e2, edge_iff.1 e3, n1, n2, n3, a1, a2, a3, b1, b2, b3,
      fun f h h' => (t f.1 f.2 h h').imp Subtype.ext Subtype.ext, fun w hw => i1 w (edge_iff.2 hw), fun w hw => i2 w (edge_iff.2 hw)⟩
  · rintro ⟨B, B', h⟩
    exact ⟨edge_iff.2 h.eb, edge_iff.2 h.ec, edge_iff.2 h.ed, h.bc, h.bd, h.cd, B.1, B'.1, B.2, B'.2, ⟨h.Aa, h.Ab, h.Ac⟩, ⟨h.Ba, h.Bb, h.Bd⟩,
      fun Z hZ p q => (h.two ⟨Z, hZ⟩ p q).imp (congrArg Subtype.val) (congrArg Subtype.val), fun w hw => h.inA w (edge_iff.1 hw), fun w hw => h.inB w (edge_iff.1 hw)⟩

lemma choice_iff {S : Type} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} {l : J → S → Fin 5 → ℝ} {a b c d : ∀ j, V j} :
    IsChoice C L F l a b c d ↔ PL4J.IsChoice C L F l a b c d :=
  ⟨fun h => ⟨h.1, fun y => forms_iff.1 (h.2.1 y), fun j => corner_iff.1 (h.2.2 j)⟩, fun h => ⟨h.1, fun y => forms_iff.2 (h.2.1 y), fun j => corner_iff.2 (h.2.2 j)⟩⟩

lemma frameMap_iff [Fintype J] [∀ j, Fintype (V j)] {S : Type} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ} {j0 : J} {A : J → S → Matrix (Fin 4) (Fin 4) ℝ} :
    IsJointFrameMap C L F j0 A ↔ PL4J.IsFrameMap C L F j0 A :=
  ⟨fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.1 h, r⟩, fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.2 h, r⟩⟩

lemma pairFrameMap_iff {S : Type} {V : Fin 2 → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {C : Set (S → ℝ)} {F : S → ∀ j, V j → Fin 5 → ℝ}
    {M : S → Matrix (Fin 3) (Fin 3) ℝ} : IsPairFrameMap C L F M ↔ PL4J.IsFrame2 C L F M :=
  ⟨fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.1 h, r⟩, fun ⟨l, a, b, c, d, h, r⟩ => ⟨l, a, b, c, d, choice_iff.2 h, r⟩⟩

lemma explicit_of {f : Basic E H → ℝ} (h : IsExplicit (Basic E H) f) : PT4.Jc.Expl E H f := by
  induction h with
  | regular h => exact .reg h
  | constant h => exact .con h
  | add _ _ h h' => exact .add h h'
  | mul _ _ h h' => exact .mul h h'
  | inv _ h0 h => exact .inv h h0
  | sqrt _ h0 h => exact .sqrt h h0

lemma bounded_of {F : Basic E H → ∀ j, V j → Fin 5 → ℝ} (h : IsBounded L F) : PL4J.Bounded E H L F :=
  let ⟨U, k, K, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨U, k, K, h1, fun i n => explicit_of (h2 i n), fun j v => explicit_of (h3 j v), h4, h5, fun x hx => system_iff.1 (h6 x hx), h7⟩

end compare

/-- Theorem F. -/
theorem systems_theorem_F : Theorem_F := by
  rintro ν _ S ⟨E, H, hS⟩ ne V _ L F hF
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, h2⟩ := theorem_two ne (family_of hF)
  exact ⟨fun M hM => realized_iff.trans (h1 M (pairFrameMap_iff.1 hM)), fun co M hM => realized_iff.trans (h2 co M (pairFrameMap_iff.1 hM))⟩

/-- Theorem G (a) of `Challenge.lean` without the words "without a model": "realized" allows a model of `S`. -/
def TheoremGaWithModels : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → IsCompact S → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ), IsRegularFamily L F →
      (∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → (IsRealized F ↔ HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A)) ∧
      (ContractibleSpace S → IsRealized F)

/-- Theorem G (a), where "realized" allows a model of `S`. -/
theorem systems_theorem_G_a : TheoremGaWithModels := by
  rintro ν _ S ⟨E, H, hS⟩ ne co J _ J2 V _ L F hF
  have hS' : S = Basic E H := hS
  subst hS'
  obtain ⟨h1, h2⟩ := theorem_compact ne co J2 (family_of hF)
  exact ⟨fun j0 A hA => realized_iff.trans (h1 j0 A (frameMap_iff.1 hA)), fun h => realized_iff.2 (h2 h)⟩

/-- The frame maps exist. -/
theorem systems_frame_maps : FrameMapsExist := by
  constructor
  · rintro ν _ S ⟨E, H, hS⟩ ne J _ J2 V _ L F hF j0
    have hS' : S = Basic E H := hS
    subst hS'
    obtain ⟨l, a, b, c, d, h⟩ := PL4J.choice_ex ne J2 (family_of hF)
    obtain ⟨A, r, -⟩ := PL4J.frame_ex J2 (family_of hF) j0 ⟨fun j i => (h.1 j i).1, h.2⟩
    exact ⟨A, l, a, b, c, d, choice_iff.2 h, r⟩
  · rintro ν _ S ⟨E, H, hS⟩ ne V _ L F hF
    have hS' : S = Basic E H := hS
    subst hS'
    obtain ⟨M, h⟩ := PL4J.frame2_ex ne (family_of hF)
    exact ⟨M, pairFrameMap_iff.2 h⟩

end MarkedFacets.Solution
