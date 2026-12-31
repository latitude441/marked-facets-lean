/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The glueing Lemma 6.1, in every dimension.
Let σ_D be the linear form on the new cell D of a function φ >= 0 on the cone of A0 that is 0 on its boundary; `GD` says that φ is the least of the σ_D (`dd`), that σ_D is 0 at an old ray exactly if D has it (`d0`), and that the other new rays are inner points (`inn`). Two new cells meet where σ_D' - σ_D = 0. An old cell A and a new cell D meet in the common face of A and A0: the form of `T.fac'` for (A0, A) is > 0 at the inner points. From A to D take M r + σ_D, r the form for (A, A0), M large. New function: g off A0, and g_A0 - κ φ on A0. At a ray of A0 that is not in A the form g_A0 - g_A is > 0, so it is > 0 at the inner points; so all bends are > 0 for κ > 0 small, and between two new cells the bend is κ (σ_D - σ_D') > 0.

Notes on the statements. This is 6.1 without the body Y: the concave function φ stands for lam - rho. `GlobCvx` is a hypothesis with its name. S is not empty here (the empty case is in `Library/MarkedFacetsExact/LeafOneCell.lean`). No cited theorem.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `tr`: a cone goes into a cone if its rays do.
* `fam_im`: a cell with new names.
* `gl`: at a ray w of the cell B the form of B is the greatest one, and the form of A is equal to it exactly if w is in A.
* `ins_in`: an inner point is in the cone.
* `GD`: the data of a division of the cell A0 into new cells D.
* `glu`: the new cells and the old cells other than A0 are a one-table fan with a strictly convex function.
* `vv`: the vectors of the new fan: the old rays and the new ones
-/

/-! # Marked facets exact: leaf glueing

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.CbL

open PT4.Cb

section gen

variable {n : ℕ}

/-- a cone goes into a cone if its rays do -/
theorem tr {W W' : Type} [Fintype W] [Fintype W'] {v : W → EV n} {v' : W' → EV n} {A : Finset W} {A' : Finset W'} {x : EV n} (h : InS v A x) (k : ∀ w ∈ A, InS v' A' (v w)) : InS v' A' x := by
  obtain ⟨b, b0, bA, rfl⟩ := h
  refine InS.sum _ fun w _ => ?_
  by_cases q : b w = 0
  · rw [q, zero_smul]; exact InS.zero _
  · exact (k w (bA w q)).smul (b0 w)

variable {S : Type} {F : Set (S → ℝ)}

/-- a cell with new names -/
theorem fam_im {N N' : Type} [Fintype N] [Fintype N'] [DecidableEq N] [DecidableEq N'] {v : S → N → EV n} {v' : S → N' → EV n} {B : Finset N} (ν : N → N') (inj : Function.Injective ν) (hv : ∀ y, ∀ b ∈ B, v' y (ν b) = v y b)
    (H : ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → {w // w ∈ B} → Prop), Fam F (fun y (w : {w // w ∈ B}) => v y w.1) m Z) :
    ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → {w // w ∈ B.image ν} → Prop), Fam F (fun y (w : {w // w ∈ B.image ν}) => v' y w.1) m Z := by
  obtain ⟨Φ, _, m, Z, H⟩ := H
  let e : {w // w ∈ B} ≃ {w // w ∈ B.image ν} := Equiv.ofBijective (fun w => ⟨ν w.1, Finset.mem_image_of_mem _ w.2⟩)
    ⟨fun a b h => Subtype.ext (inj (congrArg Subtype.val h)), fun u => by obtain ⟨w, hw, h⟩ := Finset.mem_image.1 u.2; exact ⟨⟨w, hw⟩, Subtype.ext h⟩⟩
  have E : ∀ y (u : {w // w ∈ B.image ν}), v' y u.1 = v y (e.symm u).1 := fun y u => by
    have : u.1 = ν (e.symm u).1 := congrArg Subtype.val (e.apply_symm_apply u).symm
    rw [this]; exact hv y _ (e.symm u).2
  refine ⟨Φ, inferInstance, m, fun f u => Z f (e.symm u), fun y => ?_, fun y f u => ?_, fun u => ?_, H.lr⟩
  · have := pol_reix (H.pol y) e.symm (Equiv.refl Φ)
    have h : (fun u : {w // w ∈ B.image ν} => v' y u.1) = fun u => v y (e.symm u).1 := funext fun u => E y u
    rw [h]; exact this
  · rw [E]; exact H.tab y f _
  · have := H.xr (e.symm u)
    convert this using 2
    exact E _ u

variable {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)}

/-- the form of the own cell is the greatest one at a ray -/
theorem gl (GC : GlobCvx) (T : TFan F v C) {g : S → Finset W → EV n} (P : PLf F v C g) (G : SC v C g) (y : S) {A B : Finset W} (hA : A ∈ C) (hB : B ∈ C) {w : W} (hw : w ∈ B) : g y A ⬝ᵥ v y w ≤ g y B ⬝ᵥ v y w ∧ (g y A ⬝ᵥ v y w = g y B ⬝ᵥ v y w ↔ w ∈ A) := by
  by_cases k : w ∈ A
  · have := P.ag y A hA B hB w k hw
    exact ⟨this.le, fun _ => k, fun _ => this⟩
  · have := GC S F n W v C g T P G y A hA B hB w hw k
    rw [Jp_eq] at this
    exact ⟨by linarith, fun q => by linarith, fun q => absurd q k⟩

/-- an inner point is in the cone -/
theorem ins_in (T : TFan F v C) (y : S) {A : Finset W} (hA : A ∈ C) {p : EV n} (h : Ins (fun w : {w // w ∈ A} => v y w.1) p) : InS (v y) A p := by
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A hA
  refine InS.sub.2 ((H.pol y).comp p fun f => (h (m y f) (fun q => ?_) fun w => (H.pol y).nn f w).le)
  obtain ⟨i, hi⟩ := (H.pol y).nz f
  rw [q, zero_dotProduct] at hi; exact lt_irrefl _ hi

end gen

section glu

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W N : Type} [Fintype W] [DecidableEq W] [Fintype N] [DecidableEq N]

/-- the vectors of the new fan: the old rays and the new ones -/
def vv (v : S → W → EV n) (q : S → N → EV n) (y : S) : W ⊕ N → EV n := Sum.elim (v y) (q y)

/-- the division of the cell A0: `σ y D` is the linear form on the new cell D of the concave function that is 0 on the boundary of A0 -/
structure GD (F : Set (S → ℝ)) (v : S → W → EV n) (A0 : Finset W) (q : S → N → EV n) (𝓓 : Finset (Finset (W ⊕ N))) (σ : S → Finset (W ⊕ N) → EV n) : Prop where
  cell : ∀ D ∈ 𝓓, ∃ (Φ : Type) (_ : Fintype Φ) (m : S → Φ → EV n) (Z : Φ → {w // w ∈ D} → Prop), Fam F (fun y (w : {w // w ∈ D}) => vv v q y w.1) m Z
  dd : ∀ y, ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, ∀ u ∈ D, σ y D ⬝ᵥ vv v q y u ≤ σ y D' ⬝ᵥ vv v q y u ∧ (σ y D ⬝ᵥ vv v q y u = σ y D' ⬝ᵥ vv v q y u ↔ u ∈ D')
  d0 : ∀ y, ∀ D ∈ 𝓓, ∀ a ∈ A0, 0 ≤ σ y D ⬝ᵥ v y a ∧ (σ y D ⬝ᵥ v y a = 0 ↔ Sum.inl a ∈ D)
  inn : ∀ D ∈ 𝓓, ∀ u ∈ D, (∃ a ∈ A0, u = .inl a) ∨ ∃ b, u = .inr b ∧ ∀ y, Ins (fun w : {w // w ∈ A0} => v y w.1) (q y b)
  cov : ∀ y x, InS (v y) A0 x → ∃ D ∈ 𝓓, InS (vv v q y) D x
  sF : ∀ D ∈ 𝓓, CV F fun y => σ y D

/-- LEMMA 6.1, the glueing: the new cells and the old cells other than A0 are a one-table fan with a strictly convex function -/
theorem glu (GC : GlobCvx) (hF : FunCls F) [Nonempty S] {v : S → W → EV n} {C : Finset (Finset W)} {g : S → Finset W → EV n} {A0 : Finset W} (T : TFan F v C) (P : PLf F v C g) (G : SC v C g) (h0 : A0 ∈ C)
    {q : S → N → EV n} {𝓓 : Finset (Finset (W ⊕ N))} {σ : S → Finset (W ⊕ N) → EV n} (H : GD F v A0 q 𝓓 σ) :
    ∃ g' : S → Finset (W ⊕ N) → EV n, TFan F (vv v q) ((C.erase A0).image (image Sum.inl) ∪ 𝓓) ∧ PLf F (vv v q) ((C.erase A0).image (image Sum.inl) ∪ 𝓓) g' ∧ SC (vv v q) ((C.erase A0).image (image Sum.inl) ∪ 𝓓) g' := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  have mC : ∀ {D}, D ∈ (C.erase A0).image (image Sum.inl) ∪ 𝓓 ↔ (∃ A ∈ C, A ≠ A0 ∧ A.image Sum.inl = D) ∨ D ∈ 𝓓 := fun {D} => by
    rw [Finset.mem_union, Finset.mem_image]
    refine or_congr ⟨fun ⟨A, h, e⟩ => ⟨A, (Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1, e⟩, fun ⟨A, h, h', e⟩ => ⟨A, Finset.mem_erase.2 ⟨h', h⟩, e⟩⟩ Iff.rfl
  have ml : ∀ {A : Finset W} {w : W}, (Sum.inl w : W ⊕ N) ∈ A.image Sum.inl ↔ w ∈ A := fun {A w} => by simp
  have mr : ∀ {A : Finset W} {b : N}, (Sum.inr b : W ⊕ N) ∉ A.image Sum.inl := fun {A b} => by simp
  have il : ∀ {D}, D ∈ 𝓓 → ∀ {w : W}, (Sum.inl w : W ⊕ N) ∈ D → w ∈ A0 := fun {D} hD {w} h => by
    rcases H.inn D hD _ h with ⟨a, ha, e⟩ | ⟨b, e, -⟩
    · rw [Sum.inl.inj e]; exact ha
    · exact absurd e (by simp)
  have ir : ∀ {D}, D ∈ 𝓓 → ∀ {b : N}, (Sum.inr b : W ⊕ N) ∈ D → ∀ y, Ins (fun w : {w // w ∈ A0} => v y w.1) (q y b) := fun {D} hD {b} h => by
    rcases H.inn D hD _ h with ⟨a, ha, e⟩ | ⟨b', e, k⟩
    · exact absurd e (by simp)
    · rw [Sum.inr.inj e]; exact k
  -- cones of old and new names
  have toN : ∀ {y A x}, InS (v y) A x → InS (vv v q y) (A.image Sum.inl) x := fun {y A x} h => tr h fun w hw => (InS.ray (v := vv v q y) (ml.2 hw) : InS (vv v q y) _ (vv v q y (.inl w)))
  have ofN : ∀ {y} {A : Finset W} {x}, InS (vv v q y) (A.image Sum.inl) x → InS (v y) A x := fun {y A x} h => tr h fun u hu => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu; exact InS.ray hw
  have up0 : ∀ {D}, D ∈ 𝓓 → ∀ {y x}, InS (vv v q y) D x → InS (v y) A0 x := fun {D} hD {y x} h => tr h fun u hu => by
    rcases u with w | b
    · exact InS.ray (il hD hu)
    · exact ins_in T y h0 (ir hD hu y)
  -- an old cell is not a new one
  have no : ∀ {A}, A ∈ C → A ≠ A0 → A.image Sum.inl ∉ 𝓓 := fun {A} hA ne h => ne (T.sub_eq y0 hA h0 fun w hw => il h (ml.2 hw))
  -- the form of A0 against an old cell, on the new rays
  have q2 : ∀ y {A}, A ∈ C → A ≠ A0 → ∃ r : EV n, (∀ x, InS (v y) A x → InS (v y) A0 x → r ⬝ᵥ x = 0) ∧ ∀ D ∈ 𝓓, ∀ u ∈ D, 0 ≤ r ⬝ᵥ vv v q y u ∧ (r ⬝ᵥ vv v q y u = 0 ↔ u ∈ A.image Sum.inl) := fun y {A} hA ne => by
    obtain ⟨r, r0, hr, -⟩ := T.fac' y h0 hA ne.symm
    refine ⟨r, fun x h h' => ?_, fun D hD u hu => ?_⟩
    · obtain ⟨b, b0, bA, rfl⟩ := T.ftf y A hA A0 h0 x h h'
      rw [dotProduct_sum]; refine Finset.sum_eq_zero fun w _ => ?_
      by_cases k : b w = 0
      · rw [k, zero_smul, dotProduct_zero]
      · have := Finset.mem_inter.1 (bA w k)
        rw [dotProduct_smul, (hr w this.2).2.2 this.1, smul_zero]
    · rcases u with w | b
      · rw [ml]; exact hr w (il hD hu)
      · have := ir hD hu y r r0 fun w => (hr w.1 w.2).1
        exact ⟨this.le, fun z => absurd z this.ne', fun z => absurd z mr⟩
  have T' : TFan F (vv v q) ((C.erase A0).image (image Sum.inl) ∪ 𝓓) := by
    refine ⟨fun D hD => ?_, fun y x => ?_, fun y D hD D' hD' => ?_, fun y D hD D' hD' x h h' => ?_⟩
    · rcases mC.1 hD with ⟨A, hA, -, rfl⟩ | h
      · exact fam_im Sum.inl Sum.inl_injective (fun _ _ _ => rfl) (T.cell A hA)
      · exact H.cell D h
    · obtain ⟨A, hA, h⟩ := T.cov y x
      by_cases k : A = A0
      · subst k; obtain ⟨D, hD, h⟩ := H.cov y x h; exact ⟨D, mC.2 (.inr hD), h⟩
      · exact ⟨_, mC.2 (.inl ⟨A, hA, k, rfl⟩), toN h⟩
    · rcases mC.1 hD with ⟨A, hA, ne, rfl⟩ | hD1 <;> rcases mC.1 hD' with ⟨A', hA', ne', rfl⟩ | hD1'
      · obtain ⟨r, hr⟩ := T.fac y A hA A' hA'
        refine ⟨r, fun u hu => ?_⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
        rw [ml]; exact hr w hw
      · obtain ⟨r, r0, hr, -⟩ := T.fac' y hA h0 ne
        obtain ⟨M, M0, hM⟩ := bigN A (fun w => r ⬝ᵥ v y w) fun w => σ y D' ⬝ᵥ v y w
        refine ⟨M • r + σ y D', fun u hu => ?_⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
        show 0 ≤ (M • r + σ y D') ⬝ᵥ v y w ∧ ((M • r + σ y D') ⬝ᵥ v y w = 0 ↔ _)
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        by_cases k : w ∈ A0
        · rw [(hr w hw).2.2 k, mul_zero, zero_add]; exact H.d0 y D' hD1' w k
        · have := hM w hw (lt_of_le_of_ne (hr w hw).1 fun z => k ((hr w hw).2.1 z.symm))
          exact ⟨this.le, fun z => absurd z this.ne', fun z => absurd (il hD1' z) k⟩
      · obtain ⟨r, -, hr⟩ := q2 y hA' ne'
        exact ⟨r, hr D hD1⟩
      · refine ⟨σ y D' - σ y D, fun u hu => ?_⟩
        have := H.dd y D hD1 D' hD1' u hu
        rw [sub_dotProduct]
        exact ⟨sub_nonneg.2 this.1, by rw [sub_eq_zero, eq_comm]; exact this.2⟩
    · rcases mC.1 hD with ⟨A, hA, ne, rfl⟩ | hD1 <;> rcases mC.1 hD' with ⟨A', hA', ne', rfl⟩ | hD1'
      · have := toN (T.ftf y A hA A' hA' x (ofN h) (ofN h'))
        rwa [Finset.image_inter _ _ Sum.inl_injective] at this
      · obtain ⟨r, r1, hr⟩ := q2 y hA ne
        exact h'.face (fun u hu => (hr D' hD1' u hu).1) (fun u hu z => Finset.mem_inter.2 ⟨(hr D' hD1' u hu).2.1 z, hu⟩) (r1 x (ofN h) (up0 hD1' h'))
      · obtain ⟨r, r1, hr⟩ := q2 y hA' ne'
        exact h.face (fun u hu => (hr D hD1 u hu).1) (fun u hu z => Finset.mem_inter.2 ⟨hu, (hr D hD1 u hu).2.1 z⟩) (r1 x (ofN h') (up0 hD1 h))
      · have a1 : ∀ u ∈ D, 0 ≤ (σ y D' - σ y D) ⬝ᵥ vv v q y u := fun u hu => by rw [sub_dotProduct]; exact sub_nonneg.2 (H.dd y D hD1 D' hD1' u hu).1
        have a2 := h.dot a1
        have a3 := h'.dot (q := σ y D - σ y D') fun u hu => by rw [sub_dotProduct]; exact sub_nonneg.2 (H.dd y D' hD1' D hD1 u hu).1
        rw [sub_dotProduct] at a2 a3
        refine h.face a1 (fun u hu z => Finset.mem_inter.2 ⟨hu, (H.dd y D hD1 D' hD1' u hu).2.1 ?_⟩) (by rw [sub_dotProduct]; linarith)
        rw [sub_dotProduct] at z; linarith
  have xF : ∀ {D}, D ∈ 𝓓 → ∀ {u}, u ∈ D → CV F fun y => vv v q y u := fun {D} hD {u} hu => T'.xF (mC.2 (.inr hD)) hu
  -- the small factor
  obtain ⟨κ1, k1F, k10, k1⟩ := small_F' hF (ι := Finset W × Finset (W ⊕ N) × W) (fun i => i.1 ∈ C ∧ i.2.1 ∈ 𝓓 ∧ i.2.2 ∈ i.1 ∧ i.2.2 ∉ A0) (a := fun i y => (g y i.1 - g y A0) ⬝ᵥ v y i.2.2) (b := fun i y => (σ y i.2.1 ⬝ᵥ v y i.2.2) * 2)
    (fun i hi => (CV.sub hF (P.cv _ hi.1) (P.cv _ h0)).dot hF (T.xF hi.1 hi.2.2.1)) (fun i hi => hF.mul _ ((H.sF _ hi.2.1).dot hF (T.xF hi.1 hi.2.2.1)) _ (cls_nat hF 2))
    fun i hi y => GC S F n W v C g T P G y A0 h0 _ hi.1 _ hi.2.2.1 hi.2.2.2
  have gpos : ∀ y {A}, A ∈ C → A ≠ A0 → ∀ {p : EV n}, Ins (fun w : {w // w ∈ A0} => v y w.1) p → 0 < (g y A0 - g y A) ⬝ᵥ p := fun y {A} hA ne {p} hp => by
    obtain ⟨r, r0, hr, w, hw, pw⟩ := T.fac' y h0 hA ne.symm
    have wn : w ∉ A := fun k => pw.ne' ((hr w hw).2.2 k)
    refine hp _ (fun z => ?_) fun w => ?_
    · have := GC S F n W v C g T P G y A hA A0 h0 w hw wn
      unfold Jp at this; rw [z, zero_dotProduct] at this; exact lt_irrefl _ this
    · rw [sub_dotProduct]; exact sub_nonneg.2 (gl GC T P G y hA h0 w.2).1
  obtain ⟨κ2, k2F, k20, k2⟩ := small_F' hF (ι := Finset W × Finset (W ⊕ N) × N) (fun i => i.1 ∈ C ∧ i.1 ≠ A0 ∧ i.2.1 ∈ 𝓓 ∧ (Sum.inr i.2.2 : W ⊕ N) ∈ i.2.1) (a := fun i y => (g y A0 - g y i.1) ⬝ᵥ q y i.2.2) (b := fun i y => (σ y i.2.1 ⬝ᵥ q y i.2.2) * 2)
    (fun i hi => (CV.sub hF (P.cv _ h0) (P.cv _ hi.1)).dot hF (xF hi.2.2.1 hi.2.2.2)) (fun i hi => hF.mul _ ((H.sF _ hi.2.2.1).dot hF (xF hi.2.2.1 hi.2.2.2)) _ (cls_nat hF 2))
    fun i hi y => gpos y hi.1 hi.2.1 (ir hi.2.2.1 hi.2.2.2 y)
  obtain ⟨κ, kF, k0, hκ⟩ := small_2 hF k1F k2F k10 k20
  have small : ∀ {e e' a b : ℝ}, 0 < e → e ≤ e' → 0 < a → e' * |b * 2| ≤ a → 0 < a + e * b ∧ 0 < a - e * b := fun {e e' a b} he hl ha h => by
    have h1 : e * |b * 2| ≤ a := (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans h
    rw [abs_mul, abs_two] at h1
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le b) he.le
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self b) he.le
    constructor <;> nlinarith
  let g' : S → Finset (W ⊕ N) → EV n := fun y D => if D ∈ 𝓓 then g y A0 - κ y • σ y D else g y (univ.filter fun w => Sum.inl w ∈ D)
  have gn : ∀ y {D}, D ∈ 𝓓 → g' y D = g y A0 - κ y • σ y D := fun y {D} hD => by show (if _ then _ else _) = _; rw [ite_eq_left hD]
  have go : ∀ y {A}, A ∈ C → A ≠ A0 → g' y (A.image Sum.inl) = g y A := fun y {A} hA ne => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (no hA ne)]; congr 1; ext w; simp
  refine ⟨g', T', ⟨fun D hD => ?_, fun y D hD D' hD' u hu hu' => ?_⟩, fun y D D' hW u hu hu' => ?_⟩
  · rcases mC.1 hD with ⟨A, hA, ne, rfl⟩ | h
    · simp only [go _ hA ne]; exact P.cv A hA
    · simp only [gn _ h]; exact CV.sub hF (P.cv _ h0) (CV.smul hF kF (H.sF D h))
  · have on : ∀ {A D}, A ∈ C → A ≠ A0 → D ∈ 𝓓 → ∀ u ∈ A.image Sum.inl, u ∈ D → g' y (A.image Sum.inl) ⬝ᵥ vv v q y u = g' y D ⬝ᵥ vv v q y u := fun {A D} hA ne hD u hu hu' => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      rw [go y hA ne, gn y hD]
      show g y A ⬝ᵥ v y w = (g y A0 - κ y • σ y D) ⬝ᵥ v y w
      rw [sub_dotProduct, smul_dotProduct, (H.d0 y D hD w (il hD hu')).2.2 hu', smul_zero, sub_zero, P.ag y A hA A0 h0 w hw (il hD hu')]
    rcases mC.1 hD with ⟨A, hA, ne, rfl⟩ | hD1 <;> rcases mC.1 hD' with ⟨A', hA', ne', rfl⟩ | hD1'
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      rw [go y hA ne, go y hA' ne']; exact P.ag y A hA A' hA' w hw (ml.1 hu')
    · exact on hA ne hD1' u hu hu'
    · exact (on hA' ne' hD1 u hu' hu).symm
    · rw [gn y hD1, gn y hD1', sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, (H.dd y D hD1 D' hD1' u hu).2.2 hu']
  · rcases mC.1 hW.1 with ⟨A, hA, ne, rfl⟩ | hD1 <;> rcases mC.1 hW.2.1 with ⟨A', hA', ne', rfl⟩ | hD1'
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      have := GC S F n W v C g T P G y A hA A' hA' w hw fun k => hu' (ml.2 k)
      rw [Jp_eq] at this ⊢; rw [go y hA ne, go y hA' ne']; exact this
    · rw [Jp_eq, go y hA ne, gn y hD1', sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases u with a | b
      · have ha := il hD1' hu
        have := GC S F n W v C g T P G y A hA A0 h0 a ha fun k => hu' (ml.2 k)
        rw [Jp_eq] at this
        show 0 < g y A0 ⬝ᵥ v y a - κ y * (σ y D' ⬝ᵥ v y a) - g y A ⬝ᵥ v y a
        rw [(H.d0 y D' hD1' a ha).2.2 hu]; linarith
      · have a1 := gpos y hA ne (ir hD1' hu y)
        have := (small (k0 y) (hκ y).2 a1 (k2 (A, D', b) ⟨hA, ne, hD1', hu⟩ y)).2
        rw [sub_dotProduct] at this
        show 0 < g y A0 ⬝ᵥ q y b - κ y * (σ y D' ⬝ᵥ q y b) - g y A ⬝ᵥ q y b
        linarith
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
      rw [Jp_eq, go y hA' ne', gn y hD1, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      show 0 < g y A' ⬝ᵥ v y w - (g y A0 ⬝ᵥ v y w - κ y * (σ y D ⬝ᵥ v y w))
      by_cases k : w ∈ A0
      · have a1 := H.d0 y D hD1 w k
        have := mul_pos (k0 y) (lt_of_le_of_ne a1.1 fun z => hu' (a1.2.1 z.symm))
        rw [P.ag y A' hA' A0 h0 w hw k]; linarith
      · have a1 := GC S F n W v C g T P G y A0 h0 A' hA' w hw k
        have := (small (k0 y) (hκ y).1 a1 (k1 (A', D, w) ⟨hA', hD1, hw, k⟩ y)).1
        rw [Jp_eq] at this; linarith
    · have a1 := H.dd y D' hD1' D hD1 u hu
      have := mul_pos (k0 y) (sub_pos.2 (lt_of_le_of_ne a1.1 fun z => hu' (a1.2.1 z)))
      rw [Jp_eq, gn y hD1, gn y hD1', sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; linarith

end glu

end PT4.CbL
