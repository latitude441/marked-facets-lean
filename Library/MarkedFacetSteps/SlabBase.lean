/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.PairFamily
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.CornerExists
public import Library.DisjointFacesFree.Onecut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `hat`: The vector (1, p) of a point p of ℝ³. `pt`: The point α p₀ + β p₁ + x of E = ℝ p₀ ⊕ ℝ p₁ ⊕ ℝ³, as a list of five coordinates. `Body`: A BODY over S: a family of 3-polytopes in ℝ³ (`PU6.IsPolytope`: the points span ℝ³ affinely, and no point is in the convex hull of the others) with one face lattice and with vertex coordinates in the class F ("explicit" functions). `IsSlab`: X IS A SLAB FROM D TO D'. As everywhere in the paper a 4-polytope in the space E of dimension 5 is a pointed cone with inner points, given by its extreme rays with names (`PU6.HPoly`). X y is such a cone, with coordinates in the class F and with one face lattice; α, β ≥ 0 on it; the rays with β = 0 are those of p₀ + D(y), with the names i; the rays with α = 0 are those of p₁ + D'(y), with the names i'. `Fc g Z`: Z is the set of the names at which some form is 0 that is ≥ 0 on the list g. `Rel`: D ~ D'. `xx`: The ℝ³ part. `Jl0`: α p₀ + β p₁ + x ↦ (β, α + β, x). `h1`: The form "coordinate 0" of ℝ⁴. `ht`: The height α + β of a ray. `nr`: The ray in the coordinates of the library, scaled to the height 1.

=== STATEMENTS
* Body.list : The face list of a body
* body_of : a family of cones over points of ℝ³ is a body
* IsSlab.slabD : a slab of the paper is a slab of the library
* slab_back : a slab of the library is a slab of the paper
-/

/-! # Marked facet steps: slab base

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PaperM

open PT4.Dm (EV Pol)

open PT4.Jc (FunCls)

open PT4.Jl

/-! ## 1. The definitions of the paper -/
/-- the vector (1, p) of a point p of ℝ³ -/
def hat (p : EV 3) : EV 4 := up 1 p

/-- the point α p₀ + β p₁ + x of E = ℝ p₀ ⊕ ℝ p₁ ⊕ ℝ³, as a list of five coordinates -/
def pt (α β : ℝ) (x : EV 3) : EV 5 := up α (up β x)

/-- A BODY over S: a family of 3-polytopes in ℝ³ (`PU6.IsPolytope`: the points span ℝ³ affinely, and no point is in the convex hull of the others)
with one face lattice and with vertex coordinates in the class F ("explicit" functions) -/
structure Body {S V : Type} (F : Set (S → ℝ)) (D : S → V → EV 3) : Prop where
  poly : ∀ y, PU6.IsPolytope (D y)
  lat : ∀ y z, PU6.IsCombIso (D y) (D z) (Equiv.refl V)
  expl : ∀ v, CV F fun y => D y v

/-- X IS A SLAB FROM D TO D'. As everywhere in the paper a 4-polytope in the space E of dimension 5 is a pointed cone with inner points, given by its
extreme rays with names (`PU6.HPoly`). X y is such a cone, with coordinates in the class F and with one face lattice; α, β ≥ 0 on it; the rays with β = 0 are those of p₀ + D(y), with
the names i; the rays with α = 0 are those of p₁ + D'(y), with the names i'. `Fc g Z`: Z is the set of the names at which some form is 0 that is ≥ 0 on the list g -/
structure IsSlab {S V V' W : Type} (F : Set (S → ℝ)) (D : S → V → EV 3) (D' : S → V' → EV 3) (X : S → W → EV 5) (i : V → W) (i' : V' → W) : Prop where
  cone : ∀ y, PU6.HPoly (X y)
  lat : ∀ y z Z, Fc (X y) Z ↔ Fc (X z) Z
  expl : ∀ w, CV F fun y => X y w
  nn : ∀ y w, 0 ≤ X y w 0 ∧ 0 ≤ X y w 1
  inj : Function.Injective i
  inj' : Function.Injective i'
  end0 : ∀ y w, X y w 1 = 0 ↔ w ∈ Set.range i
  end1 : ∀ y w, X y w 0 = 0 ↔ w ∈ Set.range i'
  ray0 : ∀ y v, ∃ c : ℝ, 0 < c ∧ X y (i v) = c • pt 1 0 (D y v)
  ray1 : ∀ y v, ∃ c : ℝ, 0 < c ∧ X y (i' v) = c • pt 0 1 (D' y v)

/-- D ~ D' -/
def Rel {S V V' : Type} (F : Set (S → ℝ)) (D : S → V → EV 3) (D' : S → V' → EV 3) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (X : S → W → EV 5) (i : V → W) (i' : V' → W), IsSlab F D D' X i i'

/-! ## 2. Linear algebra -/
theorem up_zero' {n : ℕ} (s : ℝ) (v : EV n) : up s v 0 = s := rfl

/-- the ℝ³ part -/
def xx (u : EV 5) : EV 3 := fun i => u i.succ.succ

theorem pt_eta (u : EV 5) : pt (u 0) (u 1) (xx u) = u := by
  funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i

theorem ext5 {u v : EV 5} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : ∀ i, xx u i = xx v i) : u = v := by
  rw [← pt_eta u, ← pt_eta v, h0, h1, funext h2]

@[simp] theorem pt0 (α β : ℝ) (x : EV 3) : pt α β x 0 = α := rfl

@[simp] theorem pt1 (α β : ℝ) (x : EV 3) : pt α β x 1 = β := rfl

@[simp] theorem ptx (α β : ℝ) (x : EV 3) : xx (pt α β x) = x := rfl

@[simp] theorem xx_smul (c : ℝ) (u : EV 5) : xx (c • u) = c • xx u := rfl

@[simp] theorem xx_add (u v : EV 5) : xx (u + v) = xx u + xx v := rfl

/-- α p₀ + β p₁ + x ↦ (β, α + β, x) -/
def Jl0 : EV 5 →ₗ[ℝ] EV 5 where
  toFun u := pt (u 1) (u 0 + u 1) (xx u)
  map_add' u v := ext5 rfl (by simp; ring) fun i => rfl
  map_smul' c u := ext5 rfl (by simp; ring) fun i => rfl

def Jr0 : EV 5 →ₗ[ℝ] EV 5 where
  toFun u := pt (u 1 - u 0) (u 0) (xx u)
  map_add' u v := ext5 (by simp; ring) rfl fun i => rfl
  map_smul' c u := ext5 (by simp; ring) rfl fun i => rfl

def JJ : EV 5 ≃ₗ[ℝ] EV 5 := LinearEquiv.ofLinearMap Jl0 Jr0 (LinearMap.ext fun u => ext5 rfl (by simp [Jl0, Jr0]) fun i => rfl) (LinearMap.ext fun u => ext5 (by simp [Jl0, Jr0]) rfl fun i => rfl)

theorem JJ_symm (u : EV 5) : JJ.symm u = pt (u 1 - u 0) (u 0) (xx u) := rfl

theorem fc_lin {m m' : ℕ} {V : Type} {g : V → EV m} {g' : V → EV m'} (T : EV m →ₗ[ℝ] EV m') {c : V → ℝ} (hc : ∀ v, 0 < c v) (e : ∀ v, g' v = c v • T (g v)) {Z : Set V} (h : Fc g' Z) : Fc g Z := by
  obtain ⟨q, a, b⟩ := h
  have ev : ∀ v, q ⬝ᵥ g' v = c v * ((q ᵥ* LinearMap.toMatrix' T) ⬝ᵥ g v) := fun v => by
    rw [e, dotProduct_smul, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec, smul_eq_mul]
  refine ⟨q ᵥ* LinearMap.toMatrix' T, fun v hv => ?_, fun v hv => ?_⟩
  · have := a v hv; rw [ev] at this; exact (mul_eq_zero.1 this).resolve_left (hc v).ne'
  · have := b v hv; rw [ev] at this; exact pos_of_mul_pos_right this (hc v).le

theorem fc_equiv {m : ℕ} {V : Type} {g g' : V → EV m} (T : EV m ≃ₗ[ℝ] EV m) {c : V → ℝ} (hc : ∀ v, 0 < c v) (e : ∀ v, g' v = c v • T (g v)) (Z : Set V) : Fc g' Z ↔ Fc g Z :=
  ⟨fc_lin T.toLinearMap hc e, fc_lin T.symm.toLinearMap (c := fun v => (c v)⁻¹) (fun v => inv_pos.2 (hc v)) fun v => by
    show _ = (c v)⁻¹ • T.symm (g' v)
    rw [e, map_smul, smul_smul, inv_mul_cancel₀ (hc v).ne', one_smul, T.symm_apply_apply]⟩

theorem hp_scale {m : ℕ} {V : Type} {g : V → EV m} (h : PU6.HPoly g) {c : V → ℝ} (hc : ∀ v, 0 < c v) : PU6.HPoly fun v => c v • g v where
  span := by
    rw [eq_top_iff, ← h.span, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have : g v = (c v)⁻¹ • (c v • g v) := by rw [smul_smul, inv_mul_cancel₀ (hc v).ne', one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  pos := by obtain ⟨l, hl⟩ := h.pos; exact ⟨l, fun v => by rw [map_smul]; exact mul_pos (hc v) (hl v)⟩
  vert v := by
    obtain ⟨H, a, b⟩ := h.vert v
    exact ⟨H, by rw [map_smul, a, smul_zero], fun j hj => by rw [map_smul]; exact mul_pos (hc j) (b j hj)⟩

theorem hp_equiv {m : ℕ} {V : Type} {g g' : V → EV m} (T : EV m ≃ₗ[ℝ] EV m) {c : V → ℝ} (hc : ∀ v, 0 < c v) (e : ∀ v, g' v = c v • T (g v)) (h : PU6.HPoly g) : PU6.HPoly g' := by
  have := hp_scale (PT4.Dm.W.hpoly_map h T) hc
  rwa [← funext e] at this

theorem span_top {m : ℕ} {V : Type} {x : V → EV m} (h : ∀ q : EV m, (∀ v, q ⬝ᵥ x v = 0) → q = 0) : Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra k
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
  have e : ∀ u, (fun i => f (Pi.single i 1)) ⬝ᵥ u = f u := fun u => by
    conv_rhs => rw [← Finset.univ_sum_single u, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (u i) : EV m) = u i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have := h (fun i => f (Pi.single i 1)) fun v => by rw [e]; exact hf (Submodule.subset_span ⟨v, rfl⟩)
  exact f0 (LinearMap.ext fun u => by rw [← e, this, zero_dotProduct]; rfl)

theorem dot_span {m : ℕ} {V : Type} {x : V → EV m} (h : Submodule.span ℝ (Set.range x) = ⊤) {q : EV m} (hq : ∀ v, q ⬝ᵥ x v = 0) : q = 0 := by
  have : ∀ u ∈ Submodule.span ℝ (Set.range x), q ⬝ᵥ u = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u h => obtain ⟨v, rfl⟩ := h; exact hq v
    | zero => exact dotProduct_zero _
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  exact dotProduct_self_eq_zero.1 (this q (by rw [h]; trivial))

/-! ## 3. Bodies and families of cones in ℝ⁴ -/
theorem fc_hat {V : Type} [Fintype V] (w : V → EV 3) (Z : Set V) : Fc (fun v => hat (w v)) Z ↔ PU6.IsFace w Z :=
  Iff.trans ⟨fun ⟨_, a, b⟩ => PT4.Coo.vf_of_dot (D := 2) a b, fun h => PT4.Coo.vf_dot' (D := 2) h⟩ (PT4.Coo.vf_ve (D := 2) w Z)

theorem hp_hat {V : Type} [Fintype V] {w : V → EV 3} (h : PU6.IsPolytope w) : PU6.HPoly fun v => hat (w v) := PT4.Coo.hpoly_ve (D := 2) h

theorem poly_ne {V : Type} {w : V → EV 3} (h : PU6.IsPolytope w) : Nonempty V := by
  by_contra k
  rw [not_nonempty_iff] at k
  have := h.1
  rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
  exact bot_ne_top this

theorem poly_of_hat {V : Type} [Fintype V] {w : V → EV 3} (h : PU6.HPoly fun v => hat (w v)) : PU6.IsPolytope w := by
  refine ⟨PT4Fin.affine_of_span w ?_, PT4Fin.convexIndependent_of_faces w fun j => ?_⟩
  · have := (PT4.Dm.W.hpoly_map h (PT4.Coo.Jd (D := 2)).symm).span
    convert this using 3
    funext i; exact (PT4.Coo.Jd (D := 2)).eq_symm_apply.2 rfl
  · obtain ⟨H, a, b⟩ := h.vert j
    exact (PT4.Coo.vf_ve (D := 2) w {j}).1 ⟨H, fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact a, fun i hi => b i hi⟩

variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-- the face list of a body -/
theorem Body.list (B : Body F D) [Nonempty S] : ∃ L : Set (Set V), ∀ y Z, Fc (fun v => hat (D y v)) Z ↔ Z ∈ L := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  refine ⟨{Z | PU6.IsFace (D y0) Z}, fun y Z => (fc_hat _ _).trans ?_⟩
  have := B.lat y y0 Z; rwa [show (Equiv.refl V) '' Z = Z by simp] at this

theorem CV.hat (hF : FunCls F) {u : S → EV 3} (h : CV F u) : CV F fun y => hat (u y) := CV.up (cls_one hF) h

theorem CV.unhat {u : S → EV 3} (h : CV F fun y => PaperM.hat (u y)) : CV F u := fun a => h a.succ

theorem Body.fam (hF : FunCls F) (B : Body F D) {L : Set (Set V)} [Fintype (Ft L)] (hL : ∀ y Z, Fc (fun v => hat (D y v)) Z ↔ Z ∈ L) : ∃ l, Fam F (fun y v => hat (D y v)) l fun (f : Ft L) v => v ∈ f.1 :=
  fam_of hF (n := 2) (fun v => CV.hat hF (B.expl v)) (fun y => hp_hat (B.poly y)) hL

theorem pol_hp {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] [Nonempty W] {x : W → EV m} {l : Φ → EV m} (P : Pol x l) : PU6.HPoly x where
  span := span_top fun q hq => zero_of P (Classical.arbitrary W) hq
  pos := by obtain ⟨q, h⟩ := P.pos; exact ⟨PT4.Dm.vd q, h⟩
  vert i := by
    refine ⟨PT4.Dm.vd (∑ f, if l f ⬝ᵥ x i = 0 then l f else 0), ?_, fun j hj => ?_⟩
    · show (∑ f, _) ⬝ᵥ x i = 0
      rw [sum_dotProduct]; refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with q
      exacts [q, zero_dotProduct _]
    · show 0 < (∑ f, _) ⬝ᵥ x j
      rw [sum_dotProduct]
      have nn : ∀ f ∈ Finset.univ, 0 ≤ (if l f ⬝ᵥ x i = 0 then l f else 0) ⬝ᵥ x j := fun f _ => by
        split_ifs; exacts [P.nn f j, (zero_dotProduct _).ge]
      refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun q => hj ?_
      have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 q.symm
      obtain ⟨c, hc⟩ := P.kv i (x j) fun f hf => by have := z f (Finset.mem_univ _); rwa [ite_eq_left hf] at this
      exact P.iv i j c hc

theorem fam_lat {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (P : Fam F x l Z) (y z : S) (A : Set W) : Fc (x y) A ↔ Fc (x z) A := by
  have a : ∀ y, Fc (x y) A ↔ ∃ T : Set Φ, A = {v | ∀ f ∈ T, l y f ⬝ᵥ x y v = 0} := fun y => PT4.Noc.fc_tab (P.pol y) A
  rw [a, a]
  simp only [P.tab]

/-- a family of cones over points of ℝ³ is a body -/
theorem body_of [Nonempty V] {Φ : Type} [Fintype Φ] {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F (fun y v => hat (D y v)) l Z) : Body F D where
  poly y := poly_of_hat (pol_hp (P.pol y))
  lat y z A := by
    rw [show (Equiv.refl V) '' A = A by simp, ← fc_hat, ← fc_hat]; exact fam_lat P y z A
  expl v := CV.unhat (P.xr v)

theorem rsy {A B : Type} {f : A → B} {w : B} : w ∈ Set.range f ↔ ∃ v, w = f v := ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩

/-! ## 4. The two forms of a slab -/
/-- the form "coordinate 0" of ℝ⁴ -/
def h1 : EV 4 := up 1 0

theorem h1_hat (p : EV 3) : h1 ⬝ᵥ hat p = 1 := by simp [h1, hat, up_dot]

theorem h1_cv (hF : FunCls F) : CV F fun _ : S => h1 := CV.up (cls_one hF) (CV.zero hF)

/-- the height α + β of a ray -/
def ht (u : EV 5) : ℝ := u 0 + u 1

/-- the ray in the coordinates of the library, scaled to the height 1 -/
noncomputable def nr (u : EV 5) : EV 5 := (ht u)⁻¹ • JJ u

section bridge

variable {W : Type} [Fintype W] {X : S → W → EV 5} {i : V → W} {i' : V' → W}

theorem IsSlab.dj (Q : IsSlab F D D' X i i') [Nonempty S] (v : V) (v' : V') : i v ≠ i' v' := fun e => by
  obtain ⟨y⟩ := ‹Nonempty S›
  obtain ⟨c, c0, hc⟩ := Q.ray0 y v
  have := (Q.end1 y (i v)).2 ⟨v', e.symm⟩
  rw [hc] at this; simp at this; exact c0.ne' this

theorem IsSlab.ht_pos (Q : IsSlab F D D' X i i') (y : S) (w : W) : 0 < ht (X y w) := by
  have : Nonempty S := ⟨y⟩
  obtain ⟨a, b⟩ := Q.nn y w
  refine lt_of_le_of_ne (add_nonneg a b) fun e => ?_
  have a0 : X y w 0 = 0 := by unfold ht at e; linarith
  have b0 : X y w 1 = 0 := by unfold ht at e; linarith
  obtain ⟨v, rfl⟩ := (Q.end0 y w).1 b0
  obtain ⟨v', h⟩ := (Q.end1 y _).1 a0
  exact Q.dj v v' h.symm

theorem nr_ray0 {c : ℝ} (hc : 0 < c) (p : EV 3) : nr (c • pt 1 0 p) = up 0 (hat p) := by
  have e : JJ (c • pt 1 0 p) = c • up 0 (hat p) := by
    rw [map_smul]; congr 1; exact ext5 rfl (by show (1:ℝ) + 0 = 1; ring) fun i => rfl
  have : ht (c • pt 1 0 p) = c := by simp [ht]
  rw [nr, e, this, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem nr_ray1 {c : ℝ} (hc : 0 < c) (p : EV 3) : nr (c • pt 0 1 p) = up 1 (hat p) := by
  have e : JJ (c • pt 0 1 p) = c • up 1 (hat p) := by
    rw [map_smul]; congr 1; exact ext5 rfl (by show (0:ℝ) + 1 = 1; ring) fun i => rfl
  have : ht (c • pt 0 1 p) = c := by simp [ht]
  rw [nr, e, this, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- a slab of the paper is a slab of the library -/
theorem IsSlab.slabD (hF : FunCls F) [Nonempty S] (B : Body F D) (B' : Body F D') (Q : IsSlab F D D' X i i') :
    ∃ (Φ : Type) (_ : Fintype Φ) (l : S → Φ → EV 5) (Z : Φ → W → Prop) (f0 f1 : Φ), SlabD F (fun _ => h1) (fun y v => hat (D y v)) (fun y v => hat (D' y v)) (fun y w => nr (X y w)) l Z i i' f0 f1 := by
  classical
  have y0 : S := Classical.arbitrary S
  let x : S → W → EV 5 := fun y w => nr (X y w)
  have hpos := Q.ht_pos
  have ip : ∀ y w, 0 < (ht (X y w))⁻¹ := fun y w => inv_pos.2 (hpos y w)
  have fcx : ∀ y A, Fc (x y) A ↔ Fc (X y) A := fun y A => fc_equiv JJ (ip y) (fun w => rfl) A
  let L : Set (Set W) := {A | Fc (X y0) A}
  have hL : ∀ y A, Fc (x y) A ↔ A ∈ L := fun y A => (fcx y A).trans (Q.lat y y0 A)
  have xr : ∀ w, CV F fun y => x y w := fun w => by
    have hr : (fun y => (ht (X y w))⁻¹) ∈ F := hF.inv _ (hF.add _ (Q.expl w 0) _ (Q.expl w 1)) fun y => (hpos y w).ne'
    refine CV.smul hF hr ?_
    exact CV.up (Q.expl w 1) (CV.up (hF.add _ (Q.expl w 0) _ (Q.expl w 1)) fun a => Q.expl w a.succ.succ)
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  obtain ⟨l, P⟩ := fam_of hF (n := 3) xr (fun y => hp_equiv JJ (ip y) (fun w => rfl) (Q.cone y)) hL
  have x0 : ∀ y v, x y (i v) = up 0 (hat (D y v)) := fun y v => by obtain ⟨c, c0, hc⟩ := Q.ray0 y v; show nr _ = _; rw [hc, nr_ray0 c0]
  have x1 : ∀ y v, x y (i' v) = up 1 (hat (D' y v)) := fun y v => by obtain ⟨c, c0, hc⟩ := Q.ray1 y v; show nr _ = _; rw [hc, nr_ray1 c0]
  have xc0 : ∀ y w, x y w 0 = (ht (X y w))⁻¹ * X y w 1 := fun y w => rfl
  have xc1 : ∀ y w, x y w 1 = 1 := fun y w => by show (ht (X y w))⁻¹ * ht (X y w) = 1; exact inv_mul_cancel₀ (hpos y w).ne'
  have p0 : ∀ y w, w ∉ Set.range i → 0 < x y w 0 := fun y w hw => by
    rw [xc0]; exact mul_pos (ip y w) (lt_of_le_of_ne (Q.nn y w).2 fun e => hw ((Q.end0 y w).1 e.symm))
  have p1 : ∀ y w, w ∉ Set.range i' → 0 < 1 - x y w 0 := fun y w hw => by
    have h : 0 < X y w 0 := lt_of_le_of_ne (Q.nn y w).1 fun e => hw ((Q.end1 y w).1 e.symm)
    have e : 1 - x y w 0 = (ht (X y w))⁻¹ * X y w 0 := by
      rw [xc0]; have := inv_mul_cancel₀ (hpos y w).ne'
      unfold ht at this ⊢; linear_combination -this
    rw [e]; exact mul_pos (ip y w) h
  have z0 : ∀ y w, w ∈ Set.range i → x y w 0 = 0 := fun y w hw => by rw [xc0, (Q.end0 y w).2 hw, mul_zero]
  have z1 : ∀ y w, w ∈ Set.range i' → x y w 0 = 1 := fun y w ⟨v, hv⟩ => by rw [← hv, x1]; rfl
  obtain ⟨v0⟩ := poly_ne (B.poly y0)
  obtain ⟨v1⟩ := poly_ne (B'.poly y0)
  have sD : ∀ y, Submodule.span ℝ (Set.range fun v => hat (D y v)) = ⊤ := fun y => (hp_hat (B.poly y)).span
  have sD' : ∀ y, Submodule.span ℝ (Set.range fun v => hat (D' y v)) = ⊤ := fun y => (hp_hat (B'.poly y)).span
  have dw : ∀ (q u : EV 5), q ⬝ᵥ u = q 0 * u 0 + (Fin.tail q : EV 4) ⬝ᵥ Fin.tail u := fun q u => by
    conv_lhs => rw [← up_eta q, ← up_eta u, up_dot]
  -- the forms that are 0 on an end
  have k0 : ∀ y (q : EV 5), (∀ v, q ⬝ᵥ x y (i v) = 0) → q = up (q 0) 0 := fun y q hq => by
    have : (Fin.tail q : EV 4) = 0 := dot_span (sD y) fun v => by have := hq v; rw [x0, ← up_eta q, up_dot, mul_zero, zero_add] at this; exact this
    conv_lhs => rw [← up_eta q, this]
  have k1 : ∀ y (q : EV 5), (∀ v, q ⬝ᵥ x y (i' v) = 0) → q = (-q 0) • up (-1) h1 := fun y q hq => by
    have : (Fin.tail q : EV 4) + q 0 • h1 = 0 := dot_span (sD' y) fun v => by
      have := hq v; rw [x1, ← up_eta q, up_dot] at this
      rw [add_dotProduct, smul_dotProduct, h1_hat, smul_eq_mul]; linarith
    rw [up_smul]
    conv_lhs => rw [← up_eta q, eq_neg_of_add_eq_zero_left this]
    rw [neg_smul]; congr 1; ring
  have m0 : Set.range i ∈ L := (hL y0 _).1 ⟨up 1 0, fun w hw => by rw [dw]; show 1 * _ + (0 : EV 4) ⬝ᵥ _ = _; rw [zero_dotProduct, z0 y0 w hw]; ring, fun w hw => by
    rw [dw]; show 0 < 1 * _ + (0 : EV 4) ⬝ᵥ _; rw [zero_dotProduct]; have := p0 y0 w hw; linarith⟩
  have hh : ∀ y w, h1 ⬝ᵥ (Fin.tail (x y w) : EV 4) = 1 := fun y w => by
    rw [show (Fin.tail (x y w) : EV 4) = up (x y w 1) (xx (x y w)) from by funext a; refine Fin.cases rfl (fun b => rfl) a]
    rw [h1, up_dot, xc1, zero_dotProduct]; ring
  have m1 : Set.range i' ∈ L := (hL y0 _).1 ⟨up (-1) h1, fun w hw => by rw [dw]; show (-1) * _ + h1 ⬝ᵥ _ = _; rw [hh, z1 y0 w hw]; ring, fun w hw => by
    rw [dw]; show 0 < (-1) * _ + h1 ⬝ᵥ _; rw [hh]; have := p1 y0 w hw; linarith⟩
  have n0 : i' v1 ∉ Set.range i := fun ⟨v, h⟩ => Q.dj v v1 h
  have n1 : i v0 ∉ Set.range i' := fun ⟨v, h⟩ => Q.dj v0 v h.symm
  have mx0 : ∀ A ∈ L, A ≠ Set.univ → Set.range i ⊆ A → A = Set.range i := fun A hA hu hs => by
    obtain ⟨q, a, b⟩ := (hL y0 A).2 hA
    have e := k0 y0 q fun v => a _ (hs ⟨v, rfl⟩)
    refine Set.Subset.antisymm (fun w hw => ?_) hs
    by_contra k
    have := a w hw
    rw [e, dw] at this
    have t : q 0 * x y0 w 0 + (0 : EV 4) ⬝ᵥ (Fin.tail (x y0 w) : EV 4) = 0 := this
    rw [zero_dotProduct, add_zero] at t
    have q0 := (mul_eq_zero.1 t).resolve_right (p0 y0 w k).ne'
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 hu
    have := b u hu
    rw [e, q0, dw] at this
    have t : 0 < (0 : ℝ) * x y0 u 0 + (0 : EV 4) ⬝ᵥ (Fin.tail (x y0 u) : EV 4) := this
    rw [zero_dotProduct] at t; linarith
  have ev1 : ∀ y w, up (-1) h1 ⬝ᵥ x y w = 1 - x y w 0 := fun y w => by rw [dw]; show (-1) * _ + h1 ⬝ᵥ _ = _; rw [hh]; ring
  have ev0 : ∀ y w, up 1 (0 : EV 4) ⬝ᵥ x y w = x y w 0 := fun y w => by rw [dw]; show 1 * _ + (0 : EV 4) ⬝ᵥ _ = _; rw [zero_dotProduct]; ring
  have mx1 : ∀ A ∈ L, A ≠ Set.univ → Set.range i' ⊆ A → A = Set.range i' := fun A hA hu hs => by
    obtain ⟨q, a, b⟩ := (hL y0 A).2 hA
    have e := k1 y0 q fun v => a _ (hs ⟨v, rfl⟩)
    refine Set.Subset.antisymm (fun w hw => ?_) hs
    by_contra k
    have := a w hw
    rw [e, smul_dotProduct, ev1, smul_eq_mul] at this
    have q0 := (mul_eq_zero.1 this).resolve_right (p1 y0 w k).ne'
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 hu
    have := b u hu
    rw [e, q0, zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this
  let f0 : Ft L := ⟨Set.range i, m0, fun h => n0 (by rw [h]; trivial), mx0⟩
  let f1 : Ft L := ⟨Set.range i', m1, fun h => n1 (by rw [h]; trivial), mx1⟩
  have ne : f0 ≠ f1 := fun h => n1 (by have := congrArg Subtype.val h; simp only [f0, f1] at this; rw [← this]; exact ⟨v0, rfl⟩)
  have e0 : ∀ y, l y f0 = up (l y f0 0) 0 := fun y => k0 y _ fun v => (P.tab y f0 _).2 ⟨v, rfl⟩
  have e1 : ∀ y, l y f1 = (-l y f1 0) • up (-1) h1 := fun y => k1 y _ fun v => (P.tab y f1 _).2 ⟨v, rfl⟩
  have c0 : ∀ y, 0 < l y f0 0 := fun y => by
    have h : 0 < l y f0 ⬝ᵥ x y (i' v1) := lt_of_le_of_ne ((P.pol y).nn _ _) fun e => n0 ((P.tab y f0 _).1 e.symm)
    rw [e0 y, dw] at h
    have t : 0 < l y f0 0 * x y (i' v1) 0 + (0 : EV 4) ⬝ᵥ (Fin.tail (x y (i' v1)) : EV 4) := h
    rwa [zero_dotProduct, z1 y _ ⟨v1, rfl⟩, mul_one, add_zero] at t
  have c1 : ∀ y, 0 < -l y f1 0 := fun y => by
    have h : 0 < l y f1 ⬝ᵥ x y (i v0) := lt_of_le_of_ne ((P.pol y).nn _ _) fun e => n1 ((P.tab y f1 _).1 e.symm)
    rw [e1 y, smul_dotProduct, ev1, z0 y _ ⟨v0, rfl⟩, sub_zero, smul_eq_mul, mul_one] at h; exact h
  let a : S → Ft L → ℝ := fun y f => if f = f0 then (l y f0 0)⁻¹ else if f = f1 then (-l y f1 0)⁻¹ else 1
  have a0 : ∀ y f, 0 < a y f := fun y f => by simp only [a]; split_ifs; exacts [inv_pos.2 (c0 y), inv_pos.2 (c1 y), one_pos]
  have ar : ∀ f, (fun y => a y f) ∈ F := fun f => by
    by_cases q : f = f0
    · simp only [a, ite_eq_left q]; exact hF.inv _ (P.lr f0 0) fun y => (c0 y).ne'
    · by_cases q' : f = f1
      · simp only [a, ite_eq_right q, ite_eq_left q']; exact hF.inv _ (cls_neg hF (P.lr f1 0)) fun y => (c1 y).ne'
      · simp only [a, ite_eq_right q, ite_eq_right q']; exact cls_one hF
  refine ⟨Ft L, inferInstance, fun y f => a y f • l y f, fun f w => w ∈ f.1, f0, f1, ⟨fun y => ?_, fun y f w => ?_, xr, fun f => CV.smul hF (ar f) (P.lr f)⟩, x0, fun y v => ?_, fun y => ?_, fun y => ?_, fun w => rsy, fun w => rsy, ne, fun v ⟨u, h⟩ => Q.dj u v h, Q.inj, Q.inj'⟩
  · have := pol_scale (P.pol y) (k := fun _ => 1) (a := a y) (fun _ => one_pos) (a0 y)
    simpa only [one_smul] using this
  · rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right (a0 y f).ne']; exact P.tab y f w
  · rw [h1_hat]; exact x1 y v
  · show a y f0 • l y f0 = _
    rw [show a y f0 = (l y f0 0)⁻¹ from ite_eq_left rfl, e0 y, up_smul, up_zero', inv_mul_cancel₀ (c0 y).ne', smul_zero]
  · show a y f1 • l y f1 = _
    rw [show a y f1 = (-l y f1 0)⁻¹ from (ite_eq_right ne.symm).trans (ite_eq_left rfl)]
    conv_lhs => rw [e1 y]
    rw [show ((-l y f1 0) • up (-1) h1) 0 = l y f1 0 from by simp [up_zero'], smul_smul, inv_mul_cancel₀ (c1 y).ne', one_smul]

/-- a slab of the library is a slab of the paper -/
theorem slab_back [Nonempty V] (hF : FunCls F) {Φ : Type} [Fintype Φ] {x : S → W → EV 5} {l : S → Φ → EV 5} {Z : Φ → W → Prop} {f0 f1 : Φ}
    (Q : SlabD F (fun _ => h1) (fun y v => hat (D y v)) (fun y v => hat (D' y v)) x l Z i i' f0 f1) : IsSlab F D D' (fun y w => JJ.symm (x y w)) i i' := by
  have : Nonempty W := ⟨i (Classical.arbitrary V)⟩
  have dw : ∀ (q u : EV 5), q ⬝ᵥ u = q 0 * u 0 + (Fin.tail q : EV 4) ⬝ᵥ Fin.tail u := fun q u => by
    conv_lhs => rw [← up_eta q, ← up_eta u, up_dot]
  have e0 : ∀ y w, l y f0 ⬝ᵥ x y w = x y w 0 := fun y w => by rw [Q.l0, dw]; show 1 * _ + (0 : EV 4) ⬝ᵥ _ = _; rw [zero_dotProduct]; ring
  have e1 : ∀ y w, l y f1 ⬝ᵥ x y w = x y w 1 - x y w 0 := fun y w => by
    rw [Q.l1, dw]; show (-1) * _ + h1 ⬝ᵥ _ = _
    rw [show (Fin.tail (x y w) : EV 4) = up (x y w 1) (xx (x y w)) from by funext a; refine Fin.cases rfl (fun b => rfl) a]
    rw [h1, up_dot, zero_dotProduct]; ring
  refine ⟨fun y => hp_equiv JJ.symm (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm) (pol_hp (Q.fam.pol y)), fun y z A => ?_, fun w => ?_, fun y w => ⟨?_, ?_⟩, Q.i0, Q.i1, fun y w => ?_, fun y w => ?_, fun y v => ⟨1, one_pos, ?_⟩, fun y v => ⟨1, one_pos, ?_⟩⟩
  · rw [fc_equiv JJ.symm (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm), fc_equiv JJ.symm (g := x z) (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm)]
    exact fam_lat Q.fam y z A
  · exact CV.up (cls_sub hF (Q.fam.xr w 1) (Q.fam.xr w 0)) (CV.up (Q.fam.xr w 0) fun a => Q.fam.xr w a.succ.succ)
  · show 0 ≤ x y w 1 - x y w 0; rw [← e1]; exact (Q.fam.pol y).nn _ _
  · show 0 ≤ x y w 0; rw [← e0]; exact (Q.fam.pol y).nn _ _
  · show x y w 0 = 0 ↔ _; rw [← e0, Q.fam.tab, Q.z0]; exact ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩
  · show x y w 1 - x y w 0 = 0 ↔ _; rw [← e1, Q.fam.tab, Q.z1]; exact ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩
  · rw [Q.x0, one_smul, JJ_symm]; exact ext5 (by show (1:ℝ) - 0 = 1; ring) rfl fun i => rfl
  · rw [Q.x1, h1_hat, one_smul, JJ_symm]; exact ext5 (by show (1:ℝ) - 1 = 0; ring) rfl fun i => rfl

end bridge

theorem Rel.of (hF : FunCls F) [Nonempty V] (h : Slab F (fun _ => h1) (fun y v => hat (D y v)) fun y v => hat (D' y v)) : Rel F D D' := by
  obtain ⟨W, Φ, _, _, x, l, Z, i, i', f0, f1, Q⟩ := h
  exact ⟨W, inferInstance, _, i, i', slab_back hF Q⟩

end PaperM
