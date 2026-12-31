/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Pullback
public import Library.FacetsJointCompact.ExtensionReal
public import Library.FacetsJointCompact.AllChoices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
M marked facets, S not compact, a bounded family: the half "if".
W_m is open (`isOpen_W`), so a closed neighbourhood Q' of Q with the radius delta is a compact part of W_m. T = the set of all (x, q_0, .., q_N) with x in K0, q_i in Q', q_0 = the constant, q_N = the frame map of x, (q_i)_(j0) = 1 and all segments [q_i, q_(i+1)] in Q'. T is closed in a compact space. Over T the lists of x are a continuous family, and its frame map q_N is null-homotopic along the segments (`fr_T`). ExtC gives an extension over T.
`chain_of` gives one N and functions w_i(y) with H(w_i, y), H(w_(i+1), y) at the distance at most delta; y -> (normal form of g y, H(w_0, y), .., H(w_N, y)) is a map S -> T with continuous definable coordinates. On a closed model of S `pull_ext` and `ext_back` give an explicit extension, `extReal` a realization, `realModel` goes back to S.

Notes on the statements. The text asks for the normal form (1.1) with sigma = 1 in a compact set; that is one choice of P, R, k. Two differences: (1) the forms l and P, R, k are explicit functions; (2) the homotopy has values in a compact part Q of W_m; the text gets Q from a published retraction (BCR 9.3.7 with 5.2.3). No cited theorem is used here.

=== STATEMENTS
* ExtC : Over each non-empty compact Hausdorff space a continuous family of m facets whose joint frame map is null-homotopic has a continuous extension.
* extC_of : The seven lemmas give ExtC (the end proof of `ifC_of` without its last step).
* BndD : The data of a BOUNDED family with a BOUNDED null-homotopy: K0 is a compact set of pairs (system, forms), each in position and with the face lists L; explicit linear maps P(y) and positive factors take (g y, l y) into K0; the joint frame map A is joined to one constant by a homotopy in the class G with values in ONE compact part Q of W_m.
* IfB : S any non-empty basic set, g regular with the lists L, `BndFr` (BndD with explicit forms and a continuous semialgebraic homotopy): then the family is realized.
* fr_T : Over T the joint frame map is null-homotopic
-/

/-! # Facets joint bounded: chain space

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqBd

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

/-- a continuous family over a compact space with a null-homotopic joint frame map has a continuous extension -/
def ExtC : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g

theorem extC_of (hA : Start) (hB : SmallExt) (hS : Stack) (hF : FanOf) (hM : Move) (hP : Push) (hW : Weld) : ExtC := by
  intro S _ _ _ _ J _ j0 V _ L g J2 gc fac N
  obtain ⟨U, Φ, _, _, p, m, Z, φ, a, c, P, y0, l, C, N4, back⟩ := hA S J j0 V L g J2 gc fac N
  refine ⟨l, back ?_⟩
  obtain ⟨r0, r00, h0⟩ := hB _ J U Φ p m Z φ a c P y0 J2 C N4
  obtain ⟨r1, r10, h1⟩ := hM _ J U Φ p m Z φ a c P y0 C N4
  set r := min (r0 / 2) r1 with hr
  have rp : 0 < r := lt_min (half_pos r00) r10
  obtain ⟨τ, Ψ, G, t0, t1, iso, lin, g1, g2⟩ := h1 r rp (min_le_right _ _)
  have rr : (1 + τ) * r ≤ r0 := by have : r ≤ r0 / 2 := min_le_left _ _
                                   nlinarith
  obtain ⟨⟨m', C'⟩, X⟩ := h0 ((1 + τ) * r) (by positivity) rr
  have fan := hF _ J U Φ _ _ _ _ _ _ J2 C' (hS _ J _ _ _ X)
  have str := hP _ J U Φ _ _ Z Ψ G fan (fun y j => C'.inj y j) (fun y j v => C'.nec y j v) iso lin fun y j => C'.inC y j
  refine hW _ J U Φ p m Z φ a c τ J2 C t0 ?_
  have e1 : (fun (y : S) j v => G y j *ᵥ sm p c P y0 ((1 + τ) * r) y j v) = hc p c (1 + τ) := by
    funext y j v
    rw [sm_hc N4]; unfold hc
    rw [mulVec_add, mulVec_smul, mulVec_sub, g1, g2]
  have e2 : (fun j (y : S) => G y j *ᵥ c j y0) = c := by funext j y; exact g1 y j
  rw [e1, e2] at str
  exact str

/-- lists of m matrices, with the metric of the entries -/
abbrev Md (J : Type) : Type := J → Fin 4 → Fin 4 → ℝ

/-- W_m: invertible matrices, the first columns never on one ray -/
def WmS (J : Type) : Set (Md J) := {A | (∀ j, (of (A j) : M4).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => A i a 0) ≠ t • fun a => A j a 0}

theorem ray_iff {a b : Fin 4 → ℝ} (a0 : a ≠ 0) (b0 : b ≠ 0) : (∃ t : ℝ, 0 < t ∧ a = t • b) ↔ (b ⬝ᵥ b) • a = (a ⬝ᵥ b) • b ∧ 0 ≤ a ⬝ᵥ b := by
  have bb : 0 < b ⬝ᵥ b := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm fun h => b0 (dotProduct_self_eq_zero.1 h))
  constructor
  · rintro ⟨t, t0, rfl⟩
    rw [smul_dotProduct, smul_eq_mul, smul_smul, mul_comm]
    exact ⟨rfl, by positivity⟩
  · rintro ⟨h1, h2⟩
    have ne : a ⬝ᵥ b ≠ 0 := fun h => by rw [h, zero_smul] at h1; exact (smul_ne_zero bb.ne' a0) h1
    refine ⟨(b ⬝ᵥ b)⁻¹ * (a ⬝ᵥ b), mul_pos (inv_pos.2 bb) (lt_of_le_of_ne h2 ne.symm), ?_⟩
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ bb.ne', one_smul]

theorem isOpen_W (J : Type) [Finite J] : IsOpen (WmS J) := by
  have col : ∀ {A : Md J} {j}, (of (A j) : M4).det ≠ 0 → (fun a => A j a 0) ≠ 0 := fun h q => h (det_eq_zero_of_column_eq_zero 0 fun a => congrFun q a)
  have e : WmS J = (⋂ j, {A : Md J | (of (A j) : M4).det ≠ 0}) ∩ ⋂ i, ⋂ j, {A : Md J | i ≠ j → ¬ (((fun a => A j a 0) ⬝ᵥ fun a => A j a 0) • (fun a => A i a 0) = ((fun a => A i a 0) ⬝ᵥ fun a => A j a 0) • (fun a => A j a 0) ∧ 0 ≤ (fun a => A i a 0) ⬝ᵥ fun a => A j a 0)} := by
    ext A
    simp only [WmS, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_right fun h => forall₂_congr fun i j => imp_congr_right fun _ => ?_
    rw [← ray_iff (col (h i)) (col (h j))]
    push Not; rfl
  rw [e]
  have ce : ∀ (j : J) (a b : Fin 4), Continuous fun A : Md J => A j a b := fun j a b => (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply j))
  have cd : ∀ i j : J, Continuous fun A : Md J => (fun a => A i a 0) ⬝ᵥ fun a => A j a 0 := fun i j => continuous_finsetSum _ fun a _ => (ce i a 0).mul (ce j a 0)
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => ?_) (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_ne_fun (Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ce j a b)) continuous_const
  · by_cases ij : i = j
    · simp [ij]
    · simp only [ne_eq, ij, not_false_eq_true, true_implies]
      refine IsClosed.isOpen_compl (s := {A : Md J | _ ∧ _}) (self := IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_le continuous_const (cd i j)))
      · exact continuous_pi fun a => (cd j j).mul (ce i a 0)
      · exact continuous_pi fun a => (cd i j).mul (ce j a 0)

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- THE DATA OF A BOUNDED FAMILY with a bounded null-homotopy of its joint frame map -/
structure BndD {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (j0 : J) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) (l : J → S → EV 5) (a b c d : ∀ j, V j) (B B' : ∀ j, Ft (L j)) (A : J → S → M4)
    (P R : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) (K0 : Set ((∀ j, V j → EV 5) × (J → EV 5))) (κ : J → M4) (Ho : J → I × S → M4) (Q : Set (Md J)) : Prop where
  lF : ∀ j, CV F (l j)
  pos : ∀ y, PosM (g y) fun j => l j y
  cor : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)
  rel : ∀ y j n, mM (fun j => l j y) (g y) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (g y) a b c d j0 i
  pF : ∀ i n, (fun y => P y i n) ∈ F
  rF : ∀ i n, (fun y => R y i n) ∈ F
  rp : ∀ y, R y * P y = 1
  kF : ∀ j v, (fun y => k y j v) ∈ F
  k0 : ∀ y j v, 0 < k y j v
  cK : IsCompact K0
  sK : ∀ x ∈ K0, PosM x.1 x.2 ∧ ∀ j, Fac3 (L j) (x.1 j)
  mK : ∀ y, (fun j v => k y j v • (P y *ᵥ g y j v), fun j => l j y ᵥ* R y) ∈ K0
  hG : ∀ j a b, (fun x => Ho j x a b) ∈ G
  h1 : ∀ x, Ho j0 x = 1
  hs : ∀ j y, Ho j (0, y) = κ j
  he : ∀ j y, Ho j (1, y) = A j y
  cQ : IsCompact Q
  sQ : Q ⊆ WmS J
  mQ : ∀ x, (fun j a b => Ho j x a b) ∈ Q

end

/-- the family is bounded, with explicit forms, and its joint frame map is null-homotopic in a compact part of W_m by a semialgebraic homotopy -/
def BndFr {s : Type} {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (j0 : J) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ l a b c d B B' A P R k K0 κ Ho Q, BndD {f | Expl E H f} (CsG (Basic E H)) j0 L g l a b c d B B' A P R k K0 κ Ho Q

/-- **THEOREM 2(b), k BOUNDED, S any basic set**, with a homotopy in a compact part of W_m -/
def IfB : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → BndFr j0 L g → RealizedM E H L g

section T

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} (K0 : Set ((∀ j, V j → EV 5) × (J → EV 5))) (Q' : Set (Md J)) (N : ℕ) (κ : J → M4) (a b c d : ∀ j, V j) (j0 : J)

/-- the conditions of T -/
structure Cnd (z : K0 × (Fin (N + 1) → Q')) : Prop where
  st : ∀ j a b, (z.2 0).1 j a b = κ j a b
  en : ∀ j n e, mM z.1.1.2 z.1.1.1 a b c d j n e = ∑ i, (z.2 (Fin.last N)).1 j i n * mM z.1.1.2 z.1.1.1 a b c d j0 i e
  on : ∀ i a b, (z.2 i).1 j0 a b = (1 : M4) a b
  sg : ∀ (i : Fin N) (t : I), (1 - (t : ℝ)) • (z.2 i.castSucc).1 + (t : ℝ) • (z.2 i.succ).1 ∈ Q'

/-- T: a system of K0 with a chain of N steps from the constant to its frame map -/
abbrev TT : Type := {z : K0 × (Fin (N + 1) → Q') // Cnd K0 Q' N κ a b c d j0 z}

variable {K0 Q' N κ a b c d j0}

theorem cT (J2 : 2 ≤ Fintype.card J) (cK : IsCompact K0) (cQ : IsCompact Q') (sK : ∀ x ∈ K0, PosM x.1 x.2 ∧ ∀ j, Fac3 (L j) (x.1 j)) : CompactSpace (TT K0 Q' N κ a b c d j0) := by
  have : CompactSpace K0 := isCompact_iff_compactSpace.1 cK
  have : CompactSpace Q' := isCompact_iff_compactSpace.1 cQ
  have : ∀ j, Nonempty (V j) := fun j => ⟨a j⟩
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact (s := {z | Cnd K0 Q' N κ a b c d j0 z}) ?_)
  have e : {z | Cnd K0 Q' N κ a b c d j0 z} = {z | (∀ j a b, (z.2 0).1 j a b = κ j a b) ∧ (∀ j n e, mM z.1.1.2 z.1.1.1 a b c d j n e = ∑ i, (z.2 (Fin.last N)).1 j i n * mM z.1.1.2 z.1.1.1 a b c d j0 i e) ∧ (∀ i a b, (z.2 i).1 j0 a b = (1 : M4) a b) ∧
      ∀ (i : Fin N) (t : I), (1 - (t : ℝ)) • (z.2 i.castSucc).1 + (t : ℝ) • (z.2 i.succ).1 ∈ Q'} := Set.ext fun z => ⟨fun h => ⟨h.st, h.en, h.on, h.sg⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have cq : ∀ i, Continuous fun z : K0 × (Fin (N + 1) → Q') => (z.2 i).1 := fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have ce : ∀ i j a b, Continuous fun z : K0 × (Fin (N + 1) → Q') => (z.2 i).1 j a b := fun i j a b => (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply j).comp (cq i)))
  have cm : ∀ j n e, Continuous fun z : K0 × (Fin (N + 1) → Q') => mM z.1.1.2 z.1.1.1 a b c d j n e := fun j n e => by
    have := cs_mM (S := K0) (g := fun x => x.1.1) (l := fun j x => x.1.2 j) (a := a) (b := b) (c := c) (d := d) J2 (fun x => (sK x.1 x.2).1) (fun j i => (continuous_apply i).comp ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))
      (fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)))) j n e
    exact Continuous.comp (g := fun x : K0 => mM x.1.2 x.1.1 a b c d j n e) this continuous_fst
  rw [e]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (ce _ _ _ _) continuous_const
  · exact isClosed_iInter fun j => isClosed_iInter fun n => isClosed_iInter fun e => isClosed_eq (cm _ _ _) (continuous_finsetSum _ fun i _ => (ce _ _ _ _).mul (cm _ _ _))
  · exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (ce _ _ _ _) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun t => cQ.isClosed.preimage (f := fun z : K0 × (Fin (N + 1) → Q') => (1 - (t : ℝ)) • (z.2 i.castSucc).1 + (t : ℝ) • (z.2 i.succ).1) (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => (continuous_const.mul (ce i.castSucc j a b)).add (continuous_const.mul (ce i.succ j a b)))

/-- over T the joint frame map is null-homotopic -/
theorem fr_T (sQ : Q' ⊆ WmS J) (sK : ∀ x ∈ K0, PosM x.1 x.2 ∧ ∀ j, Fac3 (L j) (x.1 j)) {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    NullFrMN j0 L fun t : TT K0 Q' N κ a b c d j0 => t.1.1.1.1 := by
  let Y : Type := {A : Md J // A ∈ WmS J ∧ ∀ a b, A j0 a b = (1 : M4) a b}
  have cq : ∀ i, Continuous fun t : TT K0 Q' N κ a b c d j0 => (t.1.2 i).1 := fun i => continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  let f : Fin (N + 1) → C(TT K0 Q' N κ a b c d j0, Y) := fun i => ⟨fun t => ⟨(t.1.2 i).1, sQ (t.1.2 i).2, t.2.on i⟩, Continuous.subtype_mk (cq i) _⟩
  have hs : ∀ i : Fin N, (f i.castSucc).Homotopic (f i.succ) := fun i => ⟨{
    toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (x.2.1.2 i.castSucc).1 + (x.1 : ℝ) • (x.2.1.2 i.succ).1, sQ (x.2.2.sg i x.1), fun a b => by
      show (1 - (x.1 : ℝ)) * (x.2.1.2 i.castSucc).1 j0 a b + (x.1 : ℝ) * (x.2.1.2 i.succ).1 j0 a b = _
      rw [x.2.2.on, x.2.2.on]; ring⟩
    continuous_toFun := Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ((cq _).comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul ((cq _).comp continuous_snd))) _
    map_zero_left := fun t => Subtype.ext (by simp [f])
    map_one_left := fun t => Subtype.ext (by simp [f]) }⟩
  have h0 : ∀ i, (f 0).Homotopic (f i) := fun i => by
    induction i using Fin.induction with
    | zero => exact ContinuousMap.Homotopic.refl _
    | succ i ih => exact ih.trans (hs i)
  obtain ⟨F⟩ := h0 (Fin.last N)
  have cF : ∀ j a b, Continuous fun x => (F x).1 j a b := fun j a b => (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply j).comp (continuous_subtype_val.comp F.continuous)))
  refine ⟨fun j t => t.1.1.1.2 j, a, b, c, d, B, B', fun j t => of ((t.1.2 (Fin.last N)).1 j), fun j i => ?_, fun t => (sK _ t.1.1.2).1, C, fun t j n => ?_, κ, fun j x => of ((F x).1 j), fun j a b => cF j a b, fun j x => (F x).2.1.1 j, fun x => ?_, fun x i j ij s s0 => (F x).2.1.2 i j ij s s0, fun j t => ?_, fun j t => ?_⟩
  · exact (continuous_apply i).comp ((continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
  · funext e
    rw [Finset.sum_apply]
    exact t.2.en j n e
  · ext a b; exact (F x).2.2 a b
  · ext a b
    show (F (0, t)).1 j a b = _
    rw [F.apply_zero]; exact t.2.st j a b
  · show of ((F (1, t)).1 j) = _
    rw [F.apply_one]; rfl

/-- the coordinates of T -/
def crT (t : TT K0 Q' N κ a b c d j0) : ((Σ j, V j) × Fin 5) ⊕ (J × Fin 5) ⊕ (Fin (N + 1) × J × Fin 4 × Fin 4) → ℝ :=
  Sum.elim (fun p => t.1.1.1.1 p.1.1 p.1.2 p.2) (Sum.elim (fun p => t.1.1.1.2 p.1 p.2) fun p => (t.1.2 p.1).1 p.2.1 p.2.2.1 p.2.2.2)

theorem crT_c : Continuous (crT (K0 := K0) (Q' := Q') (N := N) (κ := κ) (a := a) (b := b) (c := c) (d := d) (j0 := j0)) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun t : TT K0 Q' N κ a b c d j0 => t.1.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  rcases i with i | i | i
  · exact (continuous_apply i.2).comp ((continuous_apply i.1.2).comp ((continuous_apply i.1.1).comp (continuous_fst.comp h1)))
  · exact (continuous_apply i.2).comp ((continuous_apply i.1).comp (continuous_snd.comp h1))
  · exact (continuous_apply i.2.2.2).comp ((continuous_apply i.2.2.1).comp ((continuous_apply i.2.1).comp (continuous_subtype_val.comp ((continuous_apply i.1).comp (continuous_snd.comp continuous_subtype_val)))))

theorem crT_i : Function.Injective (crT (K0 := K0) (Q' := Q') (N := N) (κ := κ) (a := a) (b := b) (c := c) (d := d) (j0 := j0)) := fun t t' h => by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · funext j v i; exact congrFun h (.inl (⟨j, v⟩, i))
  · funext j i; exact congrFun h (.inr (.inl (j, i)))
  · funext i; refine Subtype.ext ?_; funext j a b; exact congrFun h (.inr (.inr (i, j, a, b)))

end T

end PT4.JqBd
