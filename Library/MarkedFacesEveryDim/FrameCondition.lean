/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.JointWalk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The condition (N) for a family of polytopes with one face lattice.
Scale x to sigma = 1. The centre c_j of the list j is the mean over the face j. The first segment (`fst_gf`), then the walk of the full frames to one flag psi (`walk_all`) restricted to the first dm_j + 1 vectors; the end state has the coordinates e_0 + s_j e_2 and +-e_k in the basis of psi. `nat_of` gives (N).

Notes on the statements. The statement holds for EVERY choice of corners and of such forms l_j, at once for faces of any dimensions 0 <= dm_j <= D (dm_j <= D follows). S is any non-empty set.

=== STATEMENTS
* `core`: x y u, y in S, are vertex vectors in R^(D+2), D >= 3, of a family of polytopes with one face lattice, entries in the class; e_j lists the vertices of the marked face j, m >= 2 faces, pairwise without a common vertex, of the dimensions dm_j; l_j are ANY forms in the class that are >= 0 on all vertices with zero set the face j; g_j(v) is ANY positive multiple of x(e_j v) (the factor need not be in the class). Then the condition (N) holds for g, l and EVERY choice of corners.
* `avg_range`: the mean of a list without repetition is the mean over its range
-/

/-! # Marked faces every dim: frame condition

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk face_rk_lt vf_univ)

open PT4.Au (Fl Adj)

open PT4.Mx (CrnX)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_sub mem_congr cls_one cls_zero)

open PT4.Jk (KCls bc)

/-- the mean of a list without repetition is the mean over its range -/
theorem avg_range {D : ℕ} {U V : Type} [Fintype U] [Fintype V] (x : U → EV (D + 2)) {e : V → U} (inj : Function.Injective e) : ((Fintype.card V : ℝ))⁻¹ • ∑ v, x (e v) = avg x (Set.range e) := by
  classical
  have h1 : (Set.range e).ncard = Fintype.card V := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h2 : ∑ v, x (e v) = ∑ u, if u ∈ Set.range e then x u else 0 := by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun u => u ∈ Set.range e) = Finset.univ.image e by ext u; simp, Finset.sum_image fun a _ b _ h => inj h]
  unfold avg; rw [h1, h2]; congr 1; exact Finset.sum_congr rfl fun u _ => by congr

/-- **THE CORE** -/
theorem core {D : ℕ} (hD : 3 ≤ D) {S U J : Type} [Nonempty S] [Fintype U] [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {G : Set (I × S → ℝ)} (hG : KCls G) {x : S → U → EV (D + 2)} (cx : ∀ u, CV (bc G) fun y => x y u)
    (h5 : ∀ y, rk (x y) Set.univ = D + 2) (h0 : ∀ y, Vf (x y) ∅) (hC : ∀ y y' Z, Vf (x y) Z ↔ Vf (x y') Z) {dm : J → ℕ} {e : ∀ j, V j → U} (inj : ∀ j, Function.Injective (e j)) (dis : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (rF : ∀ y j, rk (x y) (Set.range (e j)) = dm j + 1)
    {l : J → S → EV (D + 2)} (cl : ∀ j, CV (bc G) (l j)) (hl : ∀ y j, Fm (x y) (Set.range (e j)) (l j y)) {g : S → ∀ j, V j → EV (D + 2)} {c : S → ∀ j, V j → ℝ} (hg : ∀ y j v, 0 < c y j v ∧ g y j v = c y j v • x y (e j v))
    {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, Vf (x y) (e j '' Z) ↔ Z ∈ L j) {v : ∀ j, Fin (dm j + 1) → V j} (hv : ∀ j, CrnX (L j) (v j)) : NAtD (bc G) G g l v := by
  classical
  have hB := hG.toHCls.bc
  let y0 : S := Classical.arbitrary S
  have neV : ∀ j, Nonempty (V j) := fun j => ⟨v j 0⟩
  have disS : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)) := fun i j h => Set.disjoint_left.2 (by rintro _ ⟨a, rfl⟩ ⟨b, q⟩; exact dis i j h a b q.symm)
  have vF : ∀ y j, Vf (x y) (Set.range (e j)) := fun y j => PT4.Coo.vf_of_dot (fun u hu => ((hl y j).z u).2 hu) fun u hu => lt_of_le_of_ne ((hl y j).nn u) fun q => hu (((hl y j).z u).1 q.symm)
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have dmD : ∀ j, dm j ≤ D := fun j => by
    obtain ⟨i, hi⟩ := exists_ne j
    have := face_rk_lt (vF y0 j) ((Set.ssubset_iff_of_subset (Set.subset_univ _)).2 ⟨e i (v i 0), trivial, fun ⟨a, q⟩ => dis j i hi.symm _ _ q⟩)
    rw [rF, h5] at this; omega
  let sg : S → EV (D + 2) := fun y => sgD fun j => l j y
  have sp : ∀ y u, 0 < sg y ⬝ᵥ x y u := fun y u => by
    show 0 < sgD _ ⬝ᵥ _
    rw [sgD_dot]
    obtain ⟨j0⟩ : Nonempty J := inferInstance
    by_cases h : u ∈ Set.range (e j0)
    · obtain ⟨i, hi⟩ := exists_ne j0
      exact Finset.sum_pos' (fun j _ => (hl y j).nn u) ⟨i, Finset.mem_univ _, lt_of_le_of_ne ((hl y i).nn u) fun q => Set.disjoint_left.1 (disS i j0 hi) (((hl y i).z u).1 q.symm) h⟩
    · exact Finset.sum_pos' (fun j _ => (hl y j).nn u) ⟨j0, Finset.mem_univ _, lt_of_le_of_ne ((hl y j0).nn u) fun q => h (((hl y j0).z u).1 q.symm)⟩
  -- the family scaled to sigma = 1
  let z : S → U → EV (D + 2) := fun y u => (sg y ⬝ᵥ x y u)⁻¹ • x y u
  have zd : ∀ (n : EV (D + 2)) y u, n ⬝ᵥ z y u = (sg y ⬝ᵥ x y u)⁻¹ * (n ⬝ᵥ x y u) := fun n y u => by simp only [z, dotProduct_smul, smul_eq_mul]
  have zi : ∀ y u, 0 < (sg y ⬝ᵥ x y u)⁻¹ := fun y u => inv_pos.2 (sp y u)
  have csg : CV (bc G) sg := CV.sum hB cl
  have cz : ∀ u, CV (bc G) fun y => z y u := fun u => cv_smul hB (hB.inv _ (CV.dot hB csg (cx u)) fun y => (sp y u).ne') (cx u)
  have zV : ∀ y Z, Vf (z y) Z ↔ Vf (x y) Z := fun y Z => by
    constructor <;> intro h <;> obtain ⟨n, a, b⟩ := PT4.Coo.vf_dot' h
    · refine PT4.Coo.vf_of_dot (n := n) (fun u hu => ?_) fun u hu => ?_
      · have := a u hu; rw [zd] at this; exact (mul_eq_zero.1 this).resolve_left (zi y u).ne'
      · have := b u hu; rw [zd] at this; exact (mul_pos_iff_of_pos_left (zi y u)).1 this
    · refine PT4.Coo.vf_of_dot (n := n) (fun u hu => ?_) fun u hu => ?_
      · rw [zd, a u hu, mul_zero]
      · rw [zd]; exact mul_pos (zi y u) (b u hu)
  have zs : ∀ y Z, Submodule.span ℝ (z y '' Z) = Submodule.span ℝ (x y '' Z) := fun y Z => by
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨u, hu, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    · have : x y u = (sg y ⬝ᵥ x y u) • z y u := by simp only [z, smul_smul]; rw [mul_inv_cancel₀ (sp y u).ne', one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have zr : ∀ y Z, rk (z y) Z = rk (x y) Z := fun y Z => by unfold rk; rw [zs]
  have hlz : ∀ y j, Fm (z y) (Set.range (e j)) (l j y) := fun y j => ⟨fun u => by rw [zd]; exact mul_nonneg (zi y u).le ((hl y j).nn u), fun u => by rw [zd, mul_eq_zero, or_iff_right (zi y u).ne']; exact (hl y j).z u⟩
  have sg1 : ∀ y u, sg y ⬝ᵥ z y u = 1 := fun y u => by rw [zd]; exact inv_mul_cancel₀ (sp y u).ne'
  have nz : ∀ y j a, nr (sg y) (g y j) a = z y (e j a) := fun y j a => by
    have h1 := (hg y j a).1.ne'
    have h2 := (sp y (e j a)).ne'
    simp only [nr, z, (hg y j a).2, dotProduct_smul, smul_eq_mul, smul_smul]; congr 1; field_simp
  -- the list z has the same frames as g
  let g' : S → ∀ j, V j → EV (D + 2) := fun y j a => z y (e j a)
  have nz' : ∀ y j a, nr (sg y) (g' y j) a = z y (e j a) := fun y j a => by simp only [nr, g', sg1, inv_one, one_smul]
  have gg : ∀ y j, mXD (fun j => l j y) (g y) v j = mXD (fun j => l j y) (g' y) v j := fun y j => by
    have h1 : ∀ j, ctD (fun j => l j y) (g y) j = ctD (fun j => l j y) (g' y) j := fun j => by
      unfold ctD; congr 1; exact Finset.sum_congr rfl fun a _ => (nz y j a).trans (nz' y j a).symm
    have h2 : pD (fun j => l j y) (g y) = pD (fun j => l j y) (g' y) := by unfold pD; simp only [h1]
    have h3 : ∀ a, nr (sgD fun j => l j y) (g y j) a = nr (sgD fun j => l j y) (g' y j) a := fun a => (nz y j a).trans (nz' y j a).symm
    unfold mXD; simp only [h1, h2, h3]
  have P : ∀ y, PosMD (g' y) fun j => l j y := fun y => by
    refine ⟨fun j a => ((hlz y j).z _).2 ⟨a, rfl⟩, fun i j ij a => ?_⟩
    exact lt_of_le_of_ne ((hlz y i).nn _) fun q => Set.disjoint_left.1 (disS i j ij) (((hlz y i).z _).1 q.symm) ⟨a, rfl⟩
  have ctz : ∀ y j, ctD (fun j => l j y) (g' y) j = avg (z y) (Set.range (e j)) := fun y j => by
    rw [← avg_range (z y) (inj j)]; unfold ctD; congr 1; exact Finset.sum_congr rfl fun a _ => nz' y j a
  -- the heights
  let s : J → ℝ := fun j => ((((Fintype.equivFin J j).1 + 2 : ℕ) : ℝ))⁻¹
  have sN : ∀ j, (2 : ℝ) ≤ (((Fintype.equivFin J j).1 + 2 : ℕ) : ℝ) := fun j => by exact_mod_cast Nat.le_add_left 2 _
  have W : WS G z sg s := by
    refine ⟨hG, hD, cz, fun y => (zr y _).trans (h5 y), fun y => (zV y _).2 (h0 y), fun y y' Z => (zV y Z).trans ((hC y y' Z).trans (zV y' Z).symm), sg1, fun j => inv_pos.2 (by have := sN j; linarith), fun j => inv_lt_one_of_one_lt₀ (by have := sN j; linarith), fun j => ?_, fun i j ij q => ij ?_⟩
    · exact mem_congr (PT4.Ch.cq hB ((((Fintype.equivFin J j).1 + 2 : ℕ) : ℚ)⁻¹)) fun _ => by simp only [s]; push_cast; rfl
    · have h := inv_injective q
      have h : (Fintype.equivFin J i).1 + 2 = (Fintype.equivFin J j).1 + 2 := by exact_mod_cast h
      exact (Fintype.equivFin J).injective (Fin.ext (by omega))
  -- the flags of the corners
  have hfl : ∀ j, ∃ f : ℕ → Set U, Fl (z y0) (D + 2) f ∧ f (dm j + 1) = Set.range (e j) ∧ ∀ i : Fin (dm j + 1), e j (v j i) ∈ f (i.1 + 1) ∧ e j (v j i) ∉ f i.1 := fun j => by
    obtain ⟨φ, b1, b2, b3⟩ := hv j
    exact flag_extD (W.h5 y0) ((zV y0 _).2 (vF y0 j)) (dmD j) ((zr y0 _).trans (rF y0 j)) (φ := fun i => e j '' φ i) (v := fun i => e j (v j i)) (fun i => (zV y0 _).2 ((hL y0 j _).2 (b1 i))) (fun i => Set.image_subset_range _ _) (fun i => ⟨_, rfl⟩)
      (fun i => fun ⟨a, h1, h2⟩ => b2 i (inj j h2 ▸ h1)) fun i k h => ⟨Set.image_mono (b3 i k h).1, ⟨_, (b3 i k h).2, rfl⟩⟩
  choose f f1 f2 f3 using hfl
  obtain ⟨j0⟩ : Nonempty J := inferInstance
  obtain ⟨κ, k1, k2⟩ := walk_all W (κ := fun _ _ => 1) f1 (fun _ _ => Or.inl rfl) (f1 j0)
  have le : ∀ j, dm j + 1 ≤ D + 1 := fun j => by have := dmD j; omega
  have k3 := k2.res (dm := dm) (fun j => Fin.castLE (le j)) (fun j => Fin.castLE_injective (le j)) fun j => rfl
  -- the first segment
  have seg : Jnd G sg (fun y j => mXD (fun j => l j y) (g y) v j) fun y j n => Ws z s (fun _ _ => 1) f y j (Fin.castLE (le j) n) := by
    refine Jnd.seg hG (fun j n => ?_) (fun j n => st_cls hB cz _ (W.sc j) (fun _ => Or.inl rfl) _) fun y t t0 t1 => ?_
    · simp only [gg]; exact mXD_cls hB J2 (fun j a => cz (e j a)) cl P v j n
    · have key := fst_gf (W.h5 y) hD dmD (hlz y) disS (sg1 y) (p_sg J2 (P y) neV) (fun n hn => by
        rw [p_dot]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_); rw [ctz]; exact avg_nn hn _) (p_lp J2 (P y) neV) (fun j => W.fl (f1 j)) f2 f3 W.s0 W.s1 t0 t1
      have e1 : ∀ j n, mXD (fun j => l j y) (g y) v j n = (Fin.cons (avg (z y) (Set.range (e j)) - pD (fun j => l j y) (g' y)) fun i : Fin (dm j) => z y (e j (v j i.succ)) - z y (e j (v j 0)) : Fin (dm j + 1) → EV (D + 2)) n := fun j n => by
        rw [gg]
        refine Fin.cases ?_ (fun i => ?_) n
        · show ctD _ _ _ - _ = avg _ _ - _; rw [ctz]
        · show nr (sg y) (g' y j) _ - nr (sg y) (g' y j) _ = _ - _; rw [nz', nz']
      simp only [e1]; exact key
  have all := seg.trans hG k3
  -- the end state in the basis of the flag f j0
  have two : 2 < D + 1 := by omega
  have r2 : ∀ y, st (mf (z y) (f j0)) 0 (fun _ => 1) ⟨2, two⟩ = mf (z y) (f j0) 2 - mf (z y) (f j0) 0 := fun y => by
    show (1 : ℝ) • (mf (z y) (f j0) 2 - mf (z y) (f j0) 0) = _; rw [one_smul]
  refine nat_of hG (r := fun y => st (mf (z y) (f j0)) 0 fun _ => 1) (ρ := fun y => avg (z y) Set.univ) (fun k => st_cls hB cz _ (cls_zero hB) (fun _ => Or.inl rfl) k) (fun y => st_li hD (W.h5 y) (W.fl (f1 j0)) (fun _ => one_ne_zero) 0) (fun y k => st_sg (sg1 y) (fl_ne (W.h5 y) (W.fl (f1 j0))) _ _ _) (avg_cls hB cz _) (fun y => avg_one (sg1 y) ⟨e j0 (v j0 0), trivial⟩) all
    (fun j => Matrix.of fun k n => (Fin.cases ((if k = 0 then 1 else 0) + if k = ⟨2, two⟩ then s j else 0) (fun i : Fin (dm j) => if k = (Fin.castLE (dmD j) i).succ then κ j (Fin.castLE (dmD j) i) else 0) n : ℝ)) fun y j n => ?_
  refine Fin.cases ?_ (fun i => ?_) n
  · show (1 - s j) • mf (z y) (f j0) 0 + s j • mf (z y) (f j0) 2 - mf (z y) (f j0) (D + 1) = ∑ k, ((if k = 0 then (1 : ℝ) else 0) + if k = ⟨2, two⟩ then s j else 0) • st (mf (z y) (f j0)) 0 (fun _ => 1) k
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, r2]
    show _ = (1 : ℝ) • ((1 - (0 : ℝ)) • mf (z y) (f j0) 0 + (0 : ℝ) • mf (z y) (f j0) 2 - mf (z y) (f j0) (D + 1)) + _
    module
  · show κ j (Fin.castLE (dmD j) i) • (mf (z y) (f j0) (i.1 + 1) - mf (z y) (f j0) 0) = ∑ k, (if k = (Fin.castLE (dmD j) i).succ then κ j (Fin.castLE (dmD j) i) else 0) • st (mf (z y) (f j0)) 0 (fun _ => 1) k
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    show _ = κ j _ • ((1 : ℝ) • (mf (z y) (f j0) (i.1 + 1) - mf (z y) (f j0) 0)); rw [one_smul]

end PT4.Dw
