/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.AnyChoice
public import Library.TwoFacetsJoint.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two marked facets, the condition for every choice of forms and corners.
(i) and the existence of M: `frame_ex`, `frm_rel`; M is unique, because the frame of a corner is independent (`frm_li`). (iii): "realized" is `NFr`, the condition for one choice (`facetIffS`, `facetIffC`); one choice is equivalent to every choice.

Notes on the statements. Only definitions and of the modules that it imports are used in the two statements. No hypothesis is added and no cited theorem is used.

=== STATEMENTS
* facetAllS, facetAllC : Two marked facets, the condition for every choice of forms and corners.
* all_frames : One choice, one map, each choice: general classes F, G
-/

/-! # Two facets joint: every choice

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Jf PT4.Ari

/-- one choice, one map, each choice: general classes F, G -/
theorem all_frames {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5} [Nonempty S]
    (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, IsSys (g y) (g' y)) :
    (∃ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'), (∀ i, (fun y => l1 y i) ∈ F) ∧ (∀ i, (fun y => l2 y i) ∈ F) ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') ∧
    (∀ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'), (∀ i, (fun y => l1 y i) ∈ F) → (∀ i, (fun y => l2 y i) ∈ F) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      ∃! M : S → M3, ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) ∧
    (NFr F G L L' g g' ↔ ∀ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : S → M3), (∀ i, (fun y => l1 y i) ∈ F) → (∀ i, (fun y => l2 y i) ∈ F) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      (∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) → NullG G M) := by
  have P' : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2 := fun y => (sysIff V V' L L' _ _ (K y) (K' y)).1 (P y)
  refine ⟨?_, fun l1 l2 a b c d A B a' b' c' d' A' B' r1 r2 ps C C' => ?_, nfr_iff h gr gr' K K' P'⟩
  · obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', -, r1, r2, ps, C, C', -⟩ := frame_ex h.hF gr gr' K K' P'
    exact ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', r1, r2, ps, C, C'⟩
  · obtain ⟨M, -, -, e⟩ := frm_rel h.hF gr gr' K K' r1 r2 ps C C'
    refine ⟨M, e, fun M' e' => ?_⟩
    funext y; ext i j
    have z : ∑ i, (M' y i j - M y i j) • frm (l1 y) (g y) a b c d i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← e, ← e', sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (frm_li (K y) (ps y).a1 C) _ z i)

/-- **THEOREM 1, TWO MARKED FACETS, EVERY S, FOR EVERY CHOICE OF THE FORMS AND CORNERS** -/
theorem facetAllS : ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
    ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
    (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → (∀ y, IsSys (g y) (g' y)) →
    (∃ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'),
      (∀ i, (fun y => l1 y i) ∈ CsF (Basic E H)) ∧ (∀ i, (fun y => l2 y i) ∈ CsF (Basic E H)) ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') ∧
    (∀ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'),
      (∀ i, (fun y => l1 y i) ∈ CsF (Basic E H)) → (∀ i, (fun y => l2 y i) ∈ CsF (Basic E H)) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      ∃! M : Basic E H → M3, ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) ∧
    (RealizedF E H L L' g g' ↔ ∀ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : Basic E H → M3),
      (∀ i, (fun y => l1 y i) ∈ CsF (Basic E H)) → (∀ i, (fun y => l2 y i) ∈ CsF (Basic E H)) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      (∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) → NullG (CsG (Basic E H)) M) := by
  intro s _ E H n V V' _ _ L L' g g' gr gr' K K' P
  have := n.to_subtype
  have hc : HC (CsF (Basic E H)) (CsG (Basic E H)) := by rw [csF_eq (basic_dn E H), csG_eq (basic_dn E H)]; exact hc_cd _
  have cl : ∀ {f : Basic E H → ℝ}, Reg E H f → f ∈ CsF (Basic E H) := fun hf => by rw [csF_eq (basic_dn E H)]; exact expl_cd (.reg hf)
  obtain ⟨a, b, c⟩ := all_frames hc (fun v i => cl (gr v i)) (fun v i => cl (gr' v i)) K K' P
  exact ⟨a, b, (PT4.Jk.facetIffS s E H n V V' L L' g g' gr gr' K K' P).trans c⟩

/-- **THE SAME FOR A COMPACT S, WITH CONTINUOUS HOMOTOPIES** -/
theorem facetAllC : ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) →
    ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
    (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → (∀ y, IsSys (g y) (g' y)) →
    (∃ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'),
      (∀ i, (fun y => l1 y i) ∈ {f : Basic E H → ℝ | Continuous f}) ∧ (∀ i, (fun y => l2 y i) ∈ {f : Basic E H → ℝ | Continuous f}) ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') ∧
    (∀ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L'),
      (∀ i, (fun y => l1 y i) ∈ {f : Basic E H → ℝ | Continuous f}) → (∀ i, (fun y => l2 y i) ∈ {f : Basic E H → ℝ | Continuous f}) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      ∃! M : Basic E H → M3, ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) ∧
    (RealizedF E H L L' g g' ↔ ∀ (l1 l2 : Basic E H → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : Basic E H → M3),
      (∀ i, (fun y => l1 y i) ∈ {f : Basic E H → ℝ | Continuous f}) → (∀ i, (fun y => l2 y i) ∈ {f : Basic E H → ℝ | Continuous f}) → (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) →
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' →
      (∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) → NullG {f : I × Basic E H → ℝ | Continuous f} M) := by
  intro s _ E H n k V V' _ _ L L' g g' gr gr' K K' P
  have := n.to_subtype
  obtain ⟨a, b, c⟩ := all_frames (hc_cont (Basic E H)) (fun v i => expl_cont (.reg (gr v i))) (fun v i => expl_cont (.reg (gr' v i))) K K' P
  exact ⟨a, b, (PT4.Jk.facetIffC s E H n k V V' L L' g g' gr gr' K K' P).trans c⟩

end PT4.Jl
