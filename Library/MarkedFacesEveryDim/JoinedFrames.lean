/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Lists of frames joined by a homotopy in the class.
Two homotopies one after the other: H(ph0 t) + H'(ph1 t) - H'(0), with ph0 t = min(1, 2t) and ph1 t = max(0, 2t - 1): one of the two is at rest at each time. Coordinates: let rho have sg(rho) = 1; then r, rho is a basis, and the coordinates are the entries of z W^(-1), W the matrix with the rows r, rho; the class is closed under products and inverses. The coordinates of a good list of frames are in the space X: a linear relation between the coordinate columns is one between the vectors, and a positive multiple stays one.

Notes on the statements. No hypothesis on S or on the class beyond `KCls`.

=== STATEMENTS
* `Gf sg M`: the vectors of the frames M_j are in sg = 0, each frame is linearly independent, the first vectors are pairwise not positive multiples.
* `Jnd G sg a b`: two families of lists of frames are joined by a homotopy with entries in the class G that is good at each point and time.
* `Jnd.refl`, `Jnd.symm`, `Jnd.trans`;
* `Jnd.seg`: a segment that is good at all times;
* `Jnd.res`: a part of the vectors of each frame, with the first one.
* `nat_of`: if the partial frames of a family of lists are joined to frames with CONSTANT coordinates in one basis r of sg = 0, the condition (N) holds.
* `snoc_li`: independent vectors in sg = 0 and one vector with sg = 1
-/

/-! # Marked faces every dim: joined frames

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Dw

open PT4.Dm

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_dot cls_sub cls_det cls_adj mem_congr cls_one cls_zero)

open PT4.Jk (KCls HCls bc ph0 ph1 ph_or ph0_0 ph0_1 ph1_0 ph1_1)

variable {S J : Type} {m : ℕ} {dm : J → ℕ} {G : Set (I × S → ℝ)}

/-- a good list of frames in the hyperplane sg = 0 -/
def Gf (sg : EV m) (M : ∀ j, Fin (dm j + 1) → EV m) : Prop :=
  (∀ j n, sg ⬝ᵥ M j n = 0) ∧ (∀ j, LinearIndependent ℝ (M j)) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → M i 0 ≠ t • M j 0

/-- joined by a homotopy in the class, good at each point and time -/
def Jnd (G : Set (I × S → ℝ)) (sg : S → EV m) (a b : S → ∀ j, Fin (dm j + 1) → EV m) : Prop :=
  ∃ H : I × S → ∀ j, Fin (dm j + 1) → EV m, (∀ j n, CV G fun z => H z j n) ∧ (∀ z, Gf (sg z.2) (H z)) ∧ (∀ y, H (0, y) = a y) ∧ ∀ y, H (1, y) = b y

variable {sg : S → EV m} {a b c : S → ∀ j, Fin (dm j + 1) → EV m}

theorem cv_add {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {u w : X → EV m} (h : CV F u) (h' : CV F w) : CV F fun y => u y + w y := fun i => hF.add _ (h i) _ (h' i)

theorem cv_sub {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {u w : X → EV m} (h : CV F u) (h' : CV F w) : CV F fun y => u y - w y := fun i => cls_sub hF (h i) (h' i)

theorem cv_smul {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {r : X → ℝ} {u : X → EV m} (h : r ∈ F) (h' : CV F u) : CV F fun y => r y • u y := fun i => hF.mul _ h _ (h' i)

theorem Jnd.refl (ca : ∀ j n, CV (bc G) fun y => a y j n) (ga : ∀ y, Gf (sg y) (a y)) : Jnd G sg a a :=
  ⟨fun z => a z.2, fun j n i => ca j n i, fun z => ga z.2, fun _ => rfl, fun _ => rfl⟩

theorem Jnd.symm (hG : KCls G) (h : Jnd G sg a b) : Jnd G sg b a := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨fun z => H (unitInterval.symm z.1, z.2), fun j n i => hG.sy _ (h1 j n i), fun z => h2 (unitInterval.symm z.1, z.2), fun y => by simp only [unitInterval.symm_zero, h4], fun y => by simp only [unitInterval.symm_one, h3]⟩

theorem Jnd.trans (hG : KCls G) (h : Jnd G sg a b) (h' : Jnd G sg b c) : Jnd G sg a c := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨H', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun z j n => H (ph0 z.1, z.2) j n + (H' (ph1 z.1, z.2) j n - H' (0, z.2) j n), fun j n => ?_, fun z => ?_, fun y => ?_, fun y => ?_⟩
  · exact cv_add hG.cls (fun i => hG.r0 _ (h1 j n i)) (cv_sub hG.cls (fun i => hG.r1 _ (h1' j n i)) fun i => hG.a0 _ (h1' j n i))
  · rcases ph_or z.1 with q | q
    · have : (fun j n => H (ph0 z.1, z.2) j n + (H' (ph1 z.1, z.2) j n - H' (0, z.2) j n)) = H (ph0 z.1, z.2) := by funext j n; rw [q, sub_self, add_zero]
      beta_reduce; rw [this]; exact h2 (ph0 z.1, z.2)
    · have : (fun j n => H (ph0 z.1, z.2) j n + (H' (ph1 z.1, z.2) j n - H' (0, z.2) j n)) = H' (ph1 z.1, z.2) := by funext j n; rw [q, h4, h3']; abel
      beta_reduce; rw [this]; exact h2' (ph1 z.1, z.2)
  · funext j n; simp only [ph0_0, ph1_0, sub_self, add_zero, h3]
  · funext j n; simp only [ph0_1, ph1_1, h4, h4', h3']; abel

/-- **A SEGMENT** that is good at all times -/
theorem Jnd.seg (hG : KCls G) (ca : ∀ j n, CV (bc G) fun y => a y j n) (cb : ∀ j n, CV (bc G) fun y => b y j n) (h : ∀ y (t : ℝ), 0 ≤ t → t ≤ 1 → Gf (sg y) fun j n => (1 - t) • a y j n + t • b y j n) : Jnd G sg a b := by
  refine ⟨fun z j n => (1 - (z.1 : ℝ)) • a z.2 j n + (z.1 : ℝ) • b z.2 j n, fun j n => ?_, fun z => h z.2 z.1 z.1.2.1 z.1.2.2, fun y => ?_, fun y => ?_⟩
  · exact cv_add hG.cls (cv_smul hG.cls (cls_sub hG.cls (cls_one hG.cls) hG.tm) fun i => ca j n i) (cv_smul hG.cls hG.tm fun i => cb j n i)
  · funext j n; simp
  · funext j n; simp

/-- a part of the vectors of each frame, with the first one -/
theorem Jnd.res {dm' : J → ℕ} {a b : S → ∀ j, Fin (dm' j + 1) → EV m} (ι : ∀ j, Fin (dm j + 1) → Fin (dm' j + 1)) (inj : ∀ j, Function.Injective (ι j)) (i0 : ∀ j, ι j 0 = 0) (h : Jnd G sg a b) : Jnd G sg (fun y j n => a y j (ι j n)) fun y j n => b y j (ι j n) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  refine ⟨fun z j n => H z j (ι j n), fun j n => h1 j _, fun z => ⟨fun j n => (h2 z).1 j _, fun j => ((h2 z).2.1 j).comp _ (inj j), fun i j ij t t0 => ?_⟩, fun y => by simp only [h3], fun y => by simp only [h4]⟩
  simp only [i0]; exact (h2 z).2.2 i j ij t t0

section

variable {D : ℕ} {V : J → Type} [Fintype J] [∀ j, Fintype (V j)]

/-- independent vectors in sg = 0 and one vector with sg = 1 -/
theorem snoc_li {r : Fin (D + 1) → EV (D + 2)} {s ρ : EV (D + 2)} (h : LinearIndependent ℝ r) (h0 : ∀ k, s ⬝ᵥ r k = 0) (h1 : s ⬝ᵥ ρ = 1) : LinearIndependent ℝ (Fin.snoc r ρ : Fin (D + 2) → EV (D + 2)) := by
  refine linearIndependent_finSnoc.2 ⟨h, fun q => ?_⟩
  have key : Submodule.span ℝ (Set.range r) ≤ LinearMap.ker (dotProductBilin ℝ ℝ s) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h0 k
  have : s ⬝ᵥ ρ = 0 := key q
  rw [h1] at this; exact one_ne_zero this

/-- **FROM JOINED FRAMES TO THE CONDITION (N)** -/
theorem nat_of (hG : KCls G) {g : S → ∀ j, V j → EV (D + 2)} {l : J → S → EV (D + 2)} {v : ∀ j, Fin (dm j + 1) → V j} {r : S → Fin (D + 1) → EV (D + 2)} {ρ : S → EV (D + 2)}
    (cr : ∀ k, CV (bc G) fun y => r y k) (hr : ∀ y, LinearIndependent ℝ (r y)) (r0 : ∀ y k, sgD (fun j => l j y) ⬝ᵥ r y k = 0) (cρ : CV (bc G) ρ) (ρ1 : ∀ y, sgD (fun j => l j y) ⬝ᵥ ρ y = 1)
    {b : S → ∀ j, Fin (dm j + 1) → EV (D + 2)} (h : Jnd G (fun y => sgD fun j => l j y) (fun y j => mXD (fun j => l j y) (g y) v j) b) (K : ∀ j, Matrix (Fin (D + 1)) (Fin (dm j + 1)) ℝ) (hK : ∀ y j n, b y j n = ∑ k, K j k n • r y k) : NAtD (bc G) G g l v := by
  have hB := hG.toHCls.bc
  obtain ⟨H, h1, h2, h3, h4⟩ := h.symm hG
  let W : S → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => Matrix.of (Fin.snoc (r y) (ρ y) : Fin (D + 2) → EV (D + 2))
  have W0 : ∀ y, (W y).det ≠ 0 := fun y => isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (snoc_li (hr y) (r0 y) (ρ1 y))))
  have cW : ∀ i j, (fun y => W y i j) ∈ bc G := fun i j => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact mem_congr (cρ j) fun y => by show _ = (Fin.snoc (r y) (ρ y) : Fin (D + 2) → EV (D + 2)) (Fin.last _) j; rw [Fin.snoc_last]
    · exact mem_congr (cr i j) fun y => by show _ = (Fin.snoc (r y) (ρ y) : Fin (D + 2) → EV (D + 2)) i.castSucc j; rw [Fin.snoc_castSucc]
  have cWi : ∀ i j, (fun y => (W y)⁻¹ i j) ∈ bc G := PT4.Cnc.c_inv hB cW W0
  let co : S → EV (D + 2) → Fin (D + 1) → ℝ := fun y z k => (z ᵥ* (W y)⁻¹) k.castSucc
  have sp : ∀ y z, sgD (fun j => l j y) ⬝ᵥ z = 0 → z = ∑ k, co y z k • r y k := fun y z hz => by
    have e : z = (z ᵥ* (W y)⁻¹) ᵥ* W y := by rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (W0 y)), vecMul_one]
    have e' : z = ∑ k, co y z k • r y k + (z ᵥ* (W y)⁻¹) (Fin.last _) • ρ y := by
      refine e.trans ?_
      rw [vecMul_eq_sum, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        show _ • (Fin.snoc (r y) (ρ y) : Fin (D + 2) → EV (D + 2)) k.castSucc = _; rw [Fin.snoc_castSucc]
      · show _ • (Fin.snoc (r y) (ρ y) : Fin (D + 2) → EV (D + 2)) (Fin.last _) = _; rw [Fin.snoc_last]
    have w0 : (z ᵥ* (W y)⁻¹) (Fin.last _) = 0 := by
      have := congrArg (sgD (fun j => l j y) ⬝ᵥ ·) e'
      simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, r0, ρ1, hz, mul_zero, Finset.sum_const_zero, smul_eq_mul, mul_one, zero_add] at this
      exact this.symm
    rw [w0, zero_smul, add_zero] at e'; exact e'
  have un : ∀ y (p q : Fin (D + 1) → ℝ), ∑ k, p k • r y k = ∑ k, q k • r y k → p = q := fun y p q e => by
    have := Fintype.linearIndependent_iff.1 (hr y) (fun k => p k - q k) (by simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self])
    exact funext fun k => sub_eq_zero.1 (this k)
  have cco : ∀ {u : I × S → EV (D + 2)}, CV G u → ∀ k, (fun z => co z.2 (u z) k) ∈ G := fun {u} hu k =>
    cls_dot hG.cls hu fun i => cWi i k.castSucc
  have e1 : ∀ y j n, mXD (fun j => l j y) (g y) v j n = ∑ k, co y (mXD (fun j => l j y) (g y) v j n) k • r y k := fun y j n => sp y _ (by have := (h2 (1, y)).1 j n; rw [h4] at this; exact this)
  refine ⟨r, fun j y k n => co y (mXD (fun j => l j y) (g y) v j n) k, fun k i => cr k i, hr, r0, e1, K, fun j z k n => co z.2 (H z j n) k, fun j k n => cco (h1 j n) k, fun z => ⟨fun j => ?_, fun i j ij t t0 q => ?_⟩, fun j y => ?_, fun j y => ?_⟩
  · refine LinearIndependent.of_comp (Fintype.linearCombination ℝ (r z.2)) ?_
    have : (Fintype.linearCombination ℝ (r z.2) ∘ fun n k => co z.2 (H z j n) k) = H z j := funext fun n => by
      simp only [Function.comp, Fintype.linearCombination_apply]; exact (sp z.2 _ ((h2 z).1 j n)).symm
    rw [this]; exact (h2 z).2.1 j
  · refine (h2 z).2.2 i j ij t t0 ?_
    rw [sp z.2 _ ((h2 z).1 i 0), sp z.2 _ ((h2 z).1 j 0), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]; congr 1; exact congrFun q k
  · ext k n
    refine congrFun (un y (fun k => co y (H (0, y) j n) k) (fun k => K j k n) ?_) k
    rw [← sp y _ ((h2 (0, y)).1 j n), h3, hK]
  · ext k n
    show co y (H (1, y) j n) k = _
    rw [h4]

end

end PT4.Dw
