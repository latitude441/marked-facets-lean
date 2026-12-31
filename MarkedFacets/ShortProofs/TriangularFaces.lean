/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Main
public import Library.FacetAllDim.Main
public import Library.FacetsJointCompact.Approximation
public import Library.FacetsJointCompact.ExtensionReal
public import Library.Family.Host
public import Library.MarkedFaces.NumberFields
public import Library.MarkedFacetSteps.AnalysisSteps
public import Library.MarkedFacetSteps.BaseHost
public import Library.MarkedFacetSteps.BasicSquare
public import Library.MarkedFacetSteps.CapLattice
public import Library.MarkedFacetSteps.CarrierPolytope
public import Library.MarkedFacetSteps.CarrierSum
public import Library.MarkedFacetSteps.CompactDeformation
public import Library.MarkedFacetSteps.ConstantPattern
public import Library.MarkedFacetSteps.ConvexRefinement
public import Library.MarkedFacetSteps.CornerStar
public import Library.MarkedFacetSteps.CutShape
public import Library.MarkedFacetSteps.FacetChange
public import Library.MarkedFacetSteps.FacetForms
public import Library.MarkedFacetSteps.FlagFrames
public import Library.MarkedFacetSteps.FrameCaps
public import Library.MarkedFacetSteps.GluedFamily
public import Library.MarkedFacetSteps.GluedLattice
public import Library.MarkedFacetSteps.JointChoices
public import Library.MarkedFacetSteps.JointFacets
public import Library.MarkedFacetSteps.MarkedFaces
public import Library.MarkedFacetSteps.Motions
public import Library.MarkedFacetSteps.NullHomotopic
public import Library.MarkedFacetSteps.OneLattice
public import Library.MarkedFacetSteps.PointsFrames
public import Library.MarkedFacetSteps.Preparation
public import Library.MarkedFacetSteps.Prism
public import Library.MarkedFacetSteps.SaHomotopy
public import Library.MarkedFacetSteps.SecantMaps
public import Library.MarkedFacetSteps.ShapeSets
public import Library.MarkedFacetSteps.SlabCuts
public import Library.MarkedFacetSteps.SlabMatrices
public import Library.MarkedFacetSteps.SlabRules
public import Library.MarkedFacetSteps.SlackFlag
public import Library.MarkedFacetSteps.StarFrame
public import Library.MarkedFacetSteps.StarWindow
public import Library.MarkedFacetSteps.SteepCaps
public import Library.MarkedFacetSteps.StraightFamily
public import Library.MarkedFacetSteps.Triangles
public import Library.MarkedFacetSteps.Truncation
public import Library.MarkedFacetsExact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. It is enough to prove the extension property (*) for systems in which all 2-faces of all facets are triangles.

Normalize by the sum σ of the forms, σ = 1, let c_i be the mean of the body F_i, and D_i = F_i - c_i.

One round. In each body that has a 2-face with more than three vertices, choose one such face A. Take the frustum from D_i to s D_i with s > 1. Over
the face A add the point (s(1 + ε) b_A, 1), where b_A is the mean of the vertices of A and ε > 0 is small. It lies in the top plane, beyond the side
over A, and strictly on the inner side of all other walls, by compactness for one small ε. A segment from the new point to a point of the frustum
enters the frustum at a point of the side over A (`segmentEntry`). So the hull of the frustum and the new point is the frustum with the pyramid over
that side added. The top piece of the pyramid lies in the top plane and merges with the old top. The other walls of the pyramid and the other old
walls stay, with one table for all y (`wallPol`). So the new top T_i is s D_i with the face sA replaced by triangles, one for each edge of A. A body
without such a face gets a plain frustum.

The slab condition (10.1). Every wall of this slab contains a vertex p_0 + x of the bottom, because all vertices lie on the two ends and a wall is not
in the top. Its form φ is 0 there. The body D_i lies in the interior of T_i, so φ(p_1 + x) > 0. So φ(p_1) - φ(p_0) = φ(p_1 + x) - φ(p_0 + x) > 0.

The new system (`roundStep`). By compactness of S, for small ε and s - 1 the bodies K_i = c_i + T_i still satisfy the conditions of a system with the
same forms. Keep the points c_i and p. For the corner of the body i choose a vertex that is not on A; it survives with its three edges, and the three
edge vectors are multiplied by s. So the frame map of the new system differs from the old one by these factors, and they are moved to 1 along a
segment. By Step 8.b the choices do not matter, so the new frame map is homotopic to a constant if the old one is.

Back. If the new system extends to a family of 4-polytopes, then Step 10.a, applied to the slabs, gives an extension of the old system.

Induction (`iterateSteps`). In each round the number of the 2-faces that are not triangles goes down by one in each body that has any. After finitely
many rounds all 2-faces are triangles.

=== STATEMENTS
* tri_short : for a compact non-empty Hausdorff space S, m ≥ 2 systems of 3-dimensional facets g_j with continuous vertices and one face list each,
  whose joint frame map is homotopic to a constant (`NullFrMN`), there are systems k_j with the same properties in which every 2-face has three
  vertices, such that an extension of the k_j gives an extension of the g_j. This is the construction of the paper. Difference: the statement says
  that the frame map of the new system is homotopic to a constant, and not that the two frame maps are homotopic to each other.
* tri_enough_short : if (*) holds for all systems with triangles only, over all compact non-empty Hausdorff spaces, then (*) holds for all systems.
  This is the printed sentence.
No hypothesis is added. Used from the library: Step 8.b, Step 10.a and the coordinates of the chart at the point p. In the proof one round treats one
face in each body at the same time, where the text treats one face of one body.
-/

namespace MarkedFacetsShort.TriangularFaces

open Module Matrix PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq
open PT4.Jp PT4.JqT PT4.Fdm
open PL.M6.Tri
open PT4.Jc (FunCls)
open unitInterval

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

noncomputable section

section Geometry
variable {V Φ : Type} [Fintype V] [Fintype Φ]

/-- Unchanged faces and triangles on the edges of the selected face. -/
abbrev Roof (Z : Φ → V → Prop) (W : Φ → Prop) :=
  {A // ¬ W A} ⊕ {p : Rg Z // W p.1.1}

def cutT (Z : Φ → V → Prop) (W : Φ → Prop) : Roof Z W → V ⊕ Subtype W → Prop :=
  Sum.elim (fun A => Sum.elim (Z A.val) fun _ => False)
    fun p => Sum.elim (fun v => Z p.val.val.1 v ∧ Z p.val.val.2 v) fun C => C.val = p.val.val.1

def cutL (Z : Φ → V → Prop) (W : Φ → Prop) (l w : Φ → EV 4) : Roof Z W → EV 4 :=
  Sum.elim (fun A => l A.val) fun p => kL Z l w p.val

def tips (W : Φ → Prop) (w : Φ → EV 4) (A : Subtype W) := w A.val

variable {x : V → EV 4} {l : Φ → EV 4} {Z : Φ → V → Prop} {w : Φ → EV 4} {φ : EV 4}
/-- The signs of each candidate point against the original facet forms.
Only the selected candidate will occur as a vertex. -/
structure TipSigns (x : V → EV 4) (l : Φ → EV 4) (Z : Φ → V → Prop) (w : Φ → EV 4) (φ : EV 4) : Prop where
  P : Pol x l
  tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v
  h1 : ∀ v, φ ⬝ᵥ x v = 1
  hw : ∀ A, φ ⬝ᵥ w A = 1
  ng : ∀ A, l A ⬝ᵥ w A < 0
  ps : ∀ A C, A ≠ C → 0 < l A ⬝ᵥ w C

variable (H : TipSigns x l Z w φ) (W : Φ → Prop)
variable (single : ∀ A B, W A → W B → A = B)
include H

theorem TipSigns.tz : tb x l = Z := funext fun f => funext fun v => propext (H.tab f v)

theorem oldSlack (p : Rg Z) (v : V) : 0 ≤ kL Z l w p ⬝ᵥ x v ∧
    (kL Z l w p ⬝ᵥ x v = 0 ↔ Z p.1.1 v ∧ Z p.1.2 v) := by
  obtain ⟨⟨A, B⟩, R⟩ := p
  have BA : B ≠ A := R.1
  have a := H.ng A; have b := H.ps B A BA
  rw [kd]
  show 0 ≤ -(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) ∧ (-(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) = 0 ↔ Z A v ∧ Z B v)
  rw [← H.tab, ← H.tab]
  have q1 := mul_nonneg (neg_pos.2 a).le (H.P.nn B v); have q2 := mul_nonneg b.le (H.P.nn A v)
  refine ⟨add_nonneg q1 q2, fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']; ring⟩
  exact ⟨(mul_eq_zero.1 (by linarith : (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) = 0)).resolve_left b.ne', (mul_eq_zero.1 (by linarith : -(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) = 0)).resolve_left (neg_pos.2 a).ne'⟩

theorem tipKernel (A : Φ) (y : EV 4)
    (h : ∀ B, ∀ R : Rdg Z A B, kL Z l w ⟨(A,B),R⟩ ⬝ᵥ y = 0) :
    ∃ r : ℝ, y = r • w A := by
  have a := H.ng A
  set r := (l A ⬝ᵥ y) / (l A ⬝ᵥ w A) with hr
  have e : l A ⬝ᵥ y = r * (l A ⬝ᵥ w A) := by rw [hr, div_mul_cancel₀ _ a.ne]
  have z0 : l A ⬝ᵥ (y - r • w A) = 0 := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, e, sub_self]
  have zB : ∀ B, Rdg (tb x l) A B → l B ⬝ᵥ (y - r • w A) = 0 := fun B R => by
    have k := h B (H.tz ▸ R)
    rw [kd] at k
    have : (l A ⬝ᵥ w A) * (l B ⬝ᵥ (y - r • w A)) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; simp only [e] at k; linear_combination -k
    exact (mul_eq_zero.1 this).resolve_left a.ne
  have p1 := facet_cone H.P A z0 fun B R => (zB B R).ge
  have p2 := facet_cone H.P A (z := -(y - r • w A)) (by rw [dotProduct_neg, z0, neg_zero]) fun B R => by rw [dotProduct_neg, zB B R, neg_zero]
  exact ⟨r, sub_eq_zero.1 (PT4.JqT.all0 H.P fun B => le_antisymm (by have q := p2 B; rw [dotProduct_neg (l B) (y - r • w A)] at q; exact neg_nonneg.1 q) (p1 B))⟩

theorem prismPoint {t : ℝ} {z : EV 4} (h : ∀ A, 0 ≤ l A ⬝ᵥ z) (t0 : 0 ≤ t) (t1 : t ≤ φ ⬝ᵥ z) : ∃ a b : V → ℝ, (∀ v, 0 ≤ a v) ∧ (∀ v, 0 ≤ b v) ∧ up t z = ∑ v, a v • up 0 (x v) + ∑ v, b v • up 1 (x v) := by
  obtain ⟨c, c0, hc⟩ := H.P.comp z h
  have e : φ ⬝ᵥ z = ∑ v, c v := by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, H.h1, smul_eq_mul, mul_one]
  have us : ∀ (s : ℝ) (d : V → ℝ), ∑ v, d v • up s (x v) = up (s * ∑ v, d v) (∑ v, d v • x v) := fun s d => by
    funext i; rw [Finset.sum_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [PT4.Jl.up, Finset.mul_sum, mul_comm]
    · simp [PT4.Jl.up, Finset.sum_apply]
  rcases (t0.trans t1).eq_or_lt with k | k
  · have z0 : ∀ v, c v = 0 := fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => c0 v).1 (by rw [← e, ← k]) v (Finset.mem_univ v)
    have : t = 0 := le_antisymm (by rw [k]; exact t1) t0
    refine ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
    rw [us, us, hc, this]; simp only [z0, Pi.zero_apply]; simp [up_add]
  · set r := t / (φ ⬝ᵥ z) with hr
    have r0 : 0 ≤ r := div_nonneg t0 k.le
    have r1 : r ≤ 1 := (div_le_one k).2 t1
    refine ⟨fun v => (1 - r) * c v, fun v => r * c v, fun v => mul_nonneg (by linarith) (c0 v), fun v => mul_nonneg r0 (c0 v), ?_⟩
    rw [us, us, up_add]
    congr 1
    · rw [zero_mul, zero_add, one_mul, ← Finset.mul_sum, ← e, hr, div_mul_cancel₀ _ k.ne']
    · rw [← Finset.sum_add_distrib, hc]; exact Finset.sum_congr rfl fun v _ => by rw [← add_smul]; congr 1; ring

theorem onPlane (u) : φ ⬝ᵥ PT4.JqT.kX x (tips W w) u = 1 := by
  rcases u with v | A
  exacts [H.h1 v, H.hw A.val]

include single in
theorem values (p u) : 0 ≤ cutL Z W l w p ⬝ᵥ PT4.JqT.kX x (tips W w) u ∧
    (cutL Z W l w p ⬝ᵥ PT4.JqT.kX x (tips W w) u = 0 ↔ cutT Z W p u) := by
  rcases p with A | p <;> rcases u with v | C
  · exact ⟨H.P.nn _ _, H.tab _ _⟩
  · have h := H.ps A.val C.val fun e => A.property (e.symm ▸ C.property)
    exact ⟨h.le, iff_of_false h.ne' id⟩
  · exact oldSlack H p.val v
  · have h := single C.val p.val.val.1 C.property p.property
    have z : kL Z l w p.val ⬝ᵥ w C.val = 0 := by rw [h, kd]; ring
    exact ⟨z.ge, iff_of_true z h⟩

theorem roofPoint (p : Roof Z W) : ∃ v, cutT Z W p (.inl v) := by
  rcases p with A | p
  · obtain ⟨v,h⟩ := fac_vtx (by norm_num) H.P A.val
    exact ⟨v,(H.tab _ _).1 h⟩
  · obtain ⟨a,b,_,h⟩ := edge2 H.P H.tab H.h1 p.val.property
    exact ⟨a,(h a).2 (.inl rfl)⟩

theorem roofNZ (p : Roof Z W) : ∃ v, 0 < cutL Z W l w p ⬝ᵥ x v := by
  rcases p with A | p
  · exact H.P.nz A.val
  · obtain ⟨v, hv⟩ := H.P.nz p.val.val.1
    have h := oldSlack H p.val v
    exact ⟨v, lt_of_le_of_ne h.1 fun k => hv.ne' ((H.tab _ _).2 (h.2.1 k.symm).1)⟩

/-- A segment from the tip first meets the old cone in the selected face. -/
theorem segmentEntry {z : EV 4} (hz : ∀ p, 0 ≤ cutL Z W l w p ⬝ᵥ z) :
    (∀ A, 0 ≤ l A ⬝ᵥ z) ∨ ∃ (A : Subtype W) (r : ℝ) (z' : EV 4), 0 < r ∧
      z = z' + r • tips W w A ∧ (∀ B, 0 ≤ l B ⬝ᵥ z') ∧ l A.val ⬝ᵥ z = r * (l A.val ⬝ᵥ w A.val) := by
  by_cases h : ∀ A, 0 ≤ l A ⬝ᵥ z
  · exact .inl h
  push Not at h
  obtain ⟨A,hA⟩ := h
  have sel : W A := by
    by_contra hn
    exact hA.not_ge (hz (.inl ⟨A,hn⟩))
  have a := H.ng A
  set r := (l A ⬝ᵥ z) / (l A ⬝ᵥ w A) with hr
  have r0 : 0 < r := div_pos_of_neg_of_neg hA a
  have e : l A ⬝ᵥ z = r * (l A ⬝ᵥ w A) := by rw [hr, div_mul_cancel₀ _ a.ne]
  refine .inr ⟨⟨A,sel⟩, r, z - r • w A, r0, (sub_add_cancel _ _).symm, ?_, e⟩
  refine facet_cone H.P A (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, e, sub_self]) fun B R => ?_
  have k : 0 ≤ kL Z l w ⟨(A,B), H.tz ▸ R⟩ ⬝ᵥ z := hz (.inr ⟨⟨(A,B),H.tz ▸ R⟩,sel⟩)
  rw [kd] at k
  have k' : 0 ≤ -(l A ⬝ᵥ w A) * (l B ⬝ᵥ (z - r • w A)) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; simp only [e] at k; nlinarith
  exact nonneg_of_mul_nonneg_right k' (neg_pos.2 a)

variable [Fintype (Subtype W)] [Fintype (Roof Z W)]
include single in
theorem roofPol : Pol (PT4.JqT.kX x (tips W w)) (cutL Z W l w) := by
  classical
  refine ⟨fun p u => (values H W single p u).1, ⟨φ, fun u => by rw [onPlane H W]; exact one_pos⟩,
    fun p => by obtain ⟨v,h⟩ := roofNZ H W p; exact ⟨.inl v,h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro u y hy
    have h : ∀ p, cutT Z W p u → cutL Z W l w p ⬝ᵥ y = 0 := fun p hp => hy p ((values H W single p u).2.2 hp)
    rcases u with v | C
    · refine H.P.kv v y fun A hA => ?_
      by_cases t : W A
      · obtain ⟨B,R,hB⟩ := vtx_rdg H.P A (by norm_num) hA
        rw [H.tz] at R
        have n : ¬ W B := fun s => R.1 (single B A s t)
        have b : l B ⬝ᵥ y = 0 := h (.inl ⟨B,n⟩) ((H.tab _ _).1 hB)
        have k : kL Z l w ⟨(A,B),R⟩ ⬝ᵥ y = 0 :=
          h (.inr ⟨⟨(A,B),R⟩,t⟩) ⟨(H.tab _ _).1 hA,(H.tab _ _).1 hB⟩
        rw [kd] at k
        change -(l A ⬝ᵥ w A) * (l B ⬝ᵥ y) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ y) = 0 at k
        rw [b,mul_zero,zero_add] at k
        exact (mul_eq_zero.1 k).resolve_left (H.ps B A R.1).ne'
      · exact h (.inl ⟨A,t⟩) ((H.tab _ _).1 hA)
    · exact tipKernel H C.val y fun B R =>
        h (.inr ⟨⟨(C.val,B),R⟩,C.property⟩) rfl
  · intro p y hy
    have h : ∀ u, cutT Z W p u → y ⬝ᵥ PT4.JqT.kX x (tips W w) u = 0 := fun u hu => hy u ((values H W single p u).2.2 hu)
    rcases p with A | p
    · exact H.P.kf A.val y fun v hv => h (.inl v) ((H.tab _ _).1 hv)
    · obtain ⟨⟨⟨A,B⟩,R⟩,hA⟩ := p
      obtain ⟨a, b, rfl⟩ := rdg_kf H.P A (g := B) (H.tz.symm ▸ R) (y := y) fun v h1 h2 => h (.inl v) ⟨(H.tab _ _).1 h1, (H.tab _ _).1 h2⟩
      have k : (a • l A + b • l B) ⬝ᵥ w A = 0 := h (.inr ⟨A,hA⟩) rfl
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at k
      have n := (H.ng A).ne
      have e : a = -(b * (l B ⬝ᵥ w A)) / (l A ⬝ᵥ w A) := by rw [eq_div_iff n]; linarith
      refine ⟨-b / (l A ⬝ᵥ w A), ?_⟩
      show _ = (-b / (l A ⬝ᵥ w A)) • ((-(l A ⬝ᵥ w A)) • l B + (l B ⬝ᵥ w A) • l A)
      rw [smul_add, smul_smul, smul_smul, e]
      rw [show -b / (l A ⬝ᵥ w A) * -(l A ⬝ᵥ w A) = b by field_simp, show -(b * (l B ⬝ᵥ w A)) / (l A ⬝ᵥ w A) = -b / (l A ⬝ᵥ w A) * (l B ⬝ᵥ w A) by ring, add_comm]
  · intro u u' c h
    have := congrArg (φ ⬝ᵥ ·) h
    simp only [dotProduct_smul, onPlane H W, smul_eq_mul, mul_one] at this
    rw [← this, one_smul] at h
    rcases u with v | A <;> rcases u' with v' | A'
    · exact congrArg Sum.inl (H.P.iv v v' 1 (by rw [one_smul]; exact h))
    · have a := H.ng A'.val
      rw [show w A'.val = x v from h] at a
      exact (a.not_ge (H.P.nn _ _)).elim
    · have a := H.ng A.val
      rw [← (show x v' = w A.val from h)] at a
      exact (a.not_ge (H.P.nn _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (single _ _ A'.property A.property))
  · intro p q c h
    have c0 : c ≠ 0 := by
      obtain ⟨v,hv⟩ := roofNZ H W q
      intro e
      rw [h,e,zero_smul,zero_dotProduct] at hv
      exact lt_irrefl _ hv
    have z : ∀ u, cutT Z W q u ↔ cutT Z W p u := fun u => by
      rw [← (values H W single q u).2, ← (values H W single p u).2, h, smul_dotProduct, smul_eq_mul,
        mul_eq_zero, or_iff_right c0]
    rcases p with A | p <;> rcases q with B | q
    · exact congrArg Sum.inl (Subtype.ext (H.P.jf A.val B.val c h))
    · exact ((z (.inr ⟨_,q.property⟩)).1 rfl).elim
    · exact ((z (.inr ⟨_,p.property⟩)).2 rfl).elim
    · obtain ⟨⟨⟨A,B⟩,R⟩,ha⟩ := p
      obtain ⟨⟨⟨A',B'⟩,R'⟩,ha'⟩ := q
      have eq : A' = A := single _ _ ha' ha
      subst A'
      have two : B' = A ∨ B' = B := R.2 B' fun v a b =>
        (show Z A v ∧ Z B' v from (z (.inl v)).2 ⟨a,b⟩).2
      rcases two with k | k
      · exact (R'.1 k).elim
      · subst B'; rfl
  · intro z hz
    obtain h | ⟨A, r, z', r0, rfl, h, -⟩ := segmentEntry H W hz
    · obtain ⟨c, c0, rfl⟩ := H.P.comp z h
      exact ⟨Sum.elim c 0, by rintro (v | A); exacts [c0 v, le_rfl], by simp [PT4.JqT.kX]⟩
    · obtain ⟨c, c0, rfl⟩ := H.P.comp z' h
      refine ⟨Sum.elim c (Pi.single A r), ?_, ?_⟩
      · rintro (v | B)
        · exact c0 v
        · show 0 ≤ (Pi.single A r : Subtype W → ℝ) B
          by_cases k : B = A
          · subst k; rw [Pi.single_eq_same]; exact r0.le
          · rw [Pi.single_eq_of_ne k]
      · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PT4.JqT.kX]
        congr 1
        rw [Finset.sum_eq_single A (fun B _ k => by rw [Pi.single_eq_of_ne k, zero_smul]) fun k => (k (Finset.mem_univ _)).elim, Pi.single_eq_same]

/-- In homogeneous frustum coordinates the walls consist of the base of the
pyramid tilted to meet the tip, and one vertical wall per roof face. -/
def wallL (Z : Φ → V → Prop) (W : Φ → Prop) (l w : Φ → EV 4) (φ : EV 4) :
    Bool ⊕ (Subtype W ⊕ Roof Z W) → EV 5 :=
  Sum.elim (fun b => cond b (up (-1) φ) (up 1 0))
    (Sum.elim (fun A => up (-(l A.val ⬝ᵥ w A.val)) (l A.val)) fun p => up 0 (cutL Z W l w p))

def wallT (Z : Φ → V → Prop) (W : Φ → Prop) :
    Bool ⊕ (Subtype W ⊕ Roof Z W) → V ⊕ (V ⊕ Subtype W) → Prop
  | .inl false => Sum.elim (fun _ => True) fun _ => False
  | .inl true => Sum.elim (fun _ => False) fun _ => True
  | .inr (.inl A) => Sum.elim (fun v => Z A.val v) (Sum.elim (fun _ => False) fun C => C = A)
  | .inr (.inr p) => Sum.elim (fun v => cutT Z W p (.inl v)) (cutT Z W p)

include single in
theorem wallVal (f) (u) : 0 ≤ wallL Z W l w φ f ⬝ᵥ sX x (tips W w) u ∧ (wallL Z W l w φ f ⬝ᵥ sX x (tips W w) u = 0 ↔ wallT Z W f u) := by
  rcases f with (_ | _) | A | p
  · show 0 ≤ up 1 0 ⬝ᵥ _ ∧ (up 1 0 ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [PT4.JqT.s0]; simp [wallT]
    · rw [PT4.JqT.s1]; simp [wallT]
  · show 0 ≤ up (-1) φ ⬝ᵥ _ ∧ (up (-1) φ ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [PT4.JqT.s0, H.h1]; simp [wallT]
    · rw [PT4.JqT.s1, onPlane H W]; simp [wallT]
  · show 0 ≤ up (-(l A.val ⬝ᵥ w A.val)) (l A.val) ⬝ᵥ _ ∧ (up (-(l A.val ⬝ᵥ w A.val)) (l A.val) ⬝ᵥ _ = 0 ↔ _)
    have a := H.ng A.val
    rcases u with v | v | C
    · rw [PT4.JqT.s0]; exact ⟨H.P.nn A.val v, H.tab A.val v⟩
    · rw [PT4.JqT.s1]
      have : 0 < -(l A.val ⬝ᵥ w A.val) + l A.val ⬝ᵥ PT4.JqT.kX x (tips W w) (.inl v) := by have b : 0 ≤ l A.val ⬝ᵥ PT4.JqT.kX x (tips W w) (.inl v) := H.P.nn A.val v; linarith
      exact ⟨this.le, iff_of_false this.ne' id⟩
    · rw [PT4.JqT.s1]
      have h : C = A := Subtype.ext (single _ _ C.property A.property)
      subst C
      have z : -(l A.val ⬝ᵥ w A.val) + l A.val ⬝ᵥ PT4.JqT.kX x (tips W w) (.inr A) = 0 := neg_add_cancel _
      exact ⟨z.ge, iff_of_true z rfl⟩
  · show 0 ≤ up 0 (cutL Z W l w p) ⬝ᵥ _ ∧ (up 0 (cutL Z W l w p) ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [PT4.JqT.s0]; exact values H W single p (.inl v)
    · rw [PT4.JqT.s1, zero_add]; exact values H W single p u

include single in
theorem wallPol : Pol (sX x (tips W w)) (wallL Z W l w φ) := by
  classical
  have K := roofPol H W single
  have ed := roofPoint H W
  obtain ⟨v0⟩ : Nonempty V := by
    by_contra k; have := not_nonempty_iff.1 k
    have : (Pi.single 0 1 : EV 4) = 0 := spn0 H.P fun v => (k ⟨v⟩).elim
    have := congrFun this 0; simp at this
  have nz : ∀ f, ∃ u, 0 < wallL Z W l w φ f ⬝ᵥ sX x (tips W w) u := by
    rintro ((_ | _) | A | p)
    · exact ⟨.inr (.inl v0), by show 0 < up 1 0 ⬝ᵥ _; rw [PT4.JqT.s1]; simp⟩
    · exact ⟨.inl v0, by show 0 < up (-1) φ ⬝ᵥ _; rw [PT4.JqT.s0, H.h1]; exact one_pos⟩
    · obtain ⟨v, hv⟩ := H.P.nz A.val; exact ⟨.inl v, by show 0 < up _ (l A.val) ⬝ᵥ _; rw [PT4.JqT.s0]; exact hv⟩
    · obtain ⟨v, hv⟩ := roofNZ H W p; exact ⟨.inl v, by show 0 < up 0 _ ⬝ᵥ _; rw [PT4.JqT.s0]; exact hv⟩
  have fl : ∀ (n : EV 4) (s t : ℝ) (z : EV 4), up s n ⬝ᵥ up t z = s * t + n ⬝ᵥ z := fun n s t z => up_dot s t n z
  refine ⟨fun f u => (wallVal H W single f u).1, ⟨up 0 φ, ?_⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | u)
    · rw [PT4.JqT.s0, H.h1]; exact one_pos
    · rw [PT4.JqT.s1, onPlane H W]; norm_num
  · -- vertices
    intro u y h
    have h' : ∀ f, wallT Z W f u → wallL Z W l w φ f ⬝ᵥ y = 0 := fun f k => h f ((wallVal H W single f u).2.2 k)
    rw [← up_eta y] at h' ⊢
    set t := y 0; set z := Fin.tail y
    rcases u with v | u
    · have t0 : t = 0 := by have : up 1 0 ⬝ᵥ up t z = 0 := h' (.inl false) trivial; rw [fl] at this; simpa using this
      obtain ⟨c, hc⟩ := H.P.kv v z fun A hA => by
        by_cases tA : W A
        · have q : up _ (l A) ⬝ᵥ up t z = 0 := h' (.inr (.inl ⟨A,tA⟩)) ((H.tab _ _).1 hA)
          rw [fl,t0,mul_zero,zero_add] at q
          exact q
        · have q : up 0 (l A) ⬝ᵥ up t z = 0 := h' (.inr (.inr (.inl ⟨A,tA⟩))) ((H.tab _ _).1 hA)
          rw [fl,zero_mul,zero_add] at q
          exact q
      exact ⟨c, by show _ = c • up 0 (x v); rw [up_smul, mul_zero, t0, hc]⟩
    · have t0 : -t + φ ⬝ᵥ z = 0 := by have : up (-1) φ ⬝ᵥ up t z = 0 := h' (.inl true) trivial; rw [fl] at this; linarith
      obtain ⟨c, hc⟩ := K.kv u z fun p hp => by
        have : up 0 (cutL Z W l w p) ⬝ᵥ up t z = 0 := h' (.inr (.inr p)) ((values H W single p u).2.1 hp)
        rw [fl, zero_mul, zero_add] at this; exact this
      have : t = c := by rw [hc, dotProduct_smul, onPlane H W, smul_eq_mul, mul_one] at t0; linarith
      exact ⟨c, by show _ = c • up 1 (PT4.JqT.kX x (tips W w) u); rw [up_smul, mul_one, this, hc]⟩
  · -- forms
    intro f y h
    have h' : ∀ u, wallT Z W f u → y ⬝ᵥ sX x (tips W w) u = 0 := fun u k => h u ((wallVal H W single f u).2.2 k)
    rw [← up_eta y] at h' ⊢
    set s := y 0; set n := Fin.tail y
    rcases f with (_ | _) | A | p
    · have : n = 0 := spn0 H.P fun v => by have := h' (.inl v) trivial; rwa [PT4.JqT.s0] at this
      exact ⟨s, by show _ = s • up 1 0; rw [up_smul, this]; simp⟩
    · have : n + s • φ = 0 := spn0 H.P fun v => by
        have := h' (.inr (.inl v)) trivial; rw [PT4.JqT.s1] at this
        rw [add_dotProduct, smul_dotProduct, H.h1, smul_eq_mul, mul_one, add_comm]; exact this
      exact ⟨-s, by show _ = (-s) • up (-1) φ; rw [up_smul, neg_smul, eq_neg_of_add_eq_zero_left this]; simp⟩
    · obtain ⟨c, hc⟩ := H.P.kf A.val n fun v hv => by have := h' (.inl v) ((H.tab _ _).1 hv); rwa [PT4.JqT.s0] at this
      have e : s + n ⬝ᵥ w A.val = 0 := by have := h' (.inr (.inr A)) rfl; rwa [PT4.JqT.s1] at this
      rw [hc, smul_dotProduct, smul_eq_mul] at e
      exact ⟨c, by show _ = c • up (-(l A.val ⬝ᵥ w A.val)) (l A.val); rw [up_smul, hc]; congr 1; linarith⟩
    · obtain ⟨v, hv⟩ := ed p
      have e1 : n ⬝ᵥ x v = 0 := by have := h' (.inl v) hv; rwa [PT4.JqT.s0] at this
      have e2 : s + n ⬝ᵥ x v = 0 := by have := h' (.inr (.inl v)) hv; rwa [PT4.JqT.s1] at this
      have e3 : s = 0 := by linarith
      obtain ⟨c, hc⟩ := K.kf p n fun u hu => by have := h' (.inr u) ((values H W single p u).2.1 hu); rwa [PT4.JqT.s1, e3, zero_add] at this
      exact ⟨c, by show _ = c • up 0 (cutL Z W l w p); rw [up_smul, mul_zero, e3, hc]⟩
  · -- different vertices
    intro u u' c h
    have ph : ∀ u, up 0 φ ⬝ᵥ sX x (tips W w) u = 1 := by rintro (v | u); exacts [by rw [PT4.JqT.s0, H.h1], by rw [PT4.JqT.s1, onPlane H W, zero_add]]
    have c1 : c = 1 := by have := congrArg (up 0 φ ⬝ᵥ ·) h; simp only [dotProduct_smul, ph, smul_eq_mul, mul_one] at this; exact this.symm
    rw [c1, one_smul] at h
    rcases u with v | u <;> rcases u' with v' | u'
    · exact congrArg _ (H.P.iv v v' 1 (by rw [one_smul]; exact (up_inj (show up 0 (x v') = up 0 (x v) from h)).2))
    · exact absurd (up_inj (show up 1 (PT4.JqT.kX x (tips W w) u') = up 0 (x v) from h)).1 one_ne_zero
    · exact absurd (up_inj (show up 0 (x v') = up 1 (PT4.JqT.kX x (tips W w) u) from h)).1 zero_ne_one
    · exact congrArg _ (K.iv u u' 1 (by rw [one_smul]; exact (up_inj (show up 1 (PT4.JqT.kX x (tips W w) u') = up 1 (PT4.JqT.kX x (tips W w) u) from h)).2))
  · -- different forms
    intro f g c h
    have c0 : c ≠ 0 := fun k => by obtain ⟨u, hu⟩ := nz g; rw [h, k, zero_smul, zero_dotProduct] at hu; exact lt_irrefl _ hu
    have z : ∀ u, wallT Z W g u ↔ wallT Z W f u := fun u => by rw [← (wallVal H W single g u).2, ← (wallVal H W single f u).2, h, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right c0]
    rcases f with (_ | _) | A | p <;> rcases g with (_ | _) | A' | p'
    · rfl
    · exact ((z (.inl v0)).2 trivial).elim
    · exact ((z (.inr (.inr A'))).1 rfl).elim
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inr (.inl v))).1 hv).elim
    · exact ((z (.inl v0)).1 trivial).elim
    · rfl
    · exact ((z (.inr (.inl v0))).2 trivial).elim
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inl v)).1 hv).elim
    · exact ((z (.inr (.inr A))).2 rfl).elim
    · exact ((z (.inr (.inl v0))).1 trivial).elim
    · have : A' = A := (z (.inr (.inr A'))).1 rfl
      rw [this]
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inr (.inl v))).1 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inr (.inl v))).2 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inl v)).2 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inr (.inl v))).2 hv).elim
    · have k : cutL Z W l w p' = c • cutL Z W l w p := (up_inj (show up 0 (cutL Z W l w p') = up (c * 0) (c • cutL Z W l w p) by rw [← up_smul]; exact h)).2
      rw [K.jf p p' c k]
  · -- the forms describe the cone
    intro y hy
    rw [← up_eta y] at hy ⊢
    set t := y 0; set z := Fin.tail y
    have t0 : 0 ≤ t := by have : 0 ≤ up 1 0 ⬝ᵥ up t z := hy (.inl false); rw [fl] at this; simpa using this
    have t1 : t ≤ φ ⬝ᵥ z := by have : 0 ≤ up (-1) φ ⬝ᵥ up t z := hy (.inl true); rw [fl] at this; linarith
    have hA : ∀ A : Subtype W, 0 ≤ -(l A.val ⬝ᵥ w A.val) * t + l A.val ⬝ᵥ z := fun A => by have : 0 ≤ up _ (l A.val) ⬝ᵥ up t z := hy (.inr (.inl A)); rwa [fl] at this
    have hp : ∀ p, 0 ≤ cutL Z W l w p ⬝ᵥ z := fun p => by have : 0 ≤ up 0 _ ⬝ᵥ up t z := hy (.inr (.inr p)); rwa [fl, zero_mul, zero_add] at this
    obtain k | ⟨A, r, z', r0, e, k, q⟩ := segmentEntry H W hp
    · obtain ⟨a, b, a0, b0, hab⟩ := prismPoint H k t0 t1
      refine ⟨Sum.elim a (Sum.elim b 0), by rintro (v | v | A); exacts [a0 v, b0 v, le_rfl], ?_⟩
      rw [hab]; simp [sX, PT4.JqT.kX, Fintype.sum_sum_type]
    · have a := H.ng A.val
      have rt : r ≤ t := by
        have := hA A; rw [q] at this
        by_contra k; push Not at k; nlinarith
      obtain ⟨a', b, a0, b0, hab⟩ := prismPoint H (t := t - r) k (by linarith) (by rw [e, dotProduct_add, dotProduct_smul, tips, H.hw, smul_eq_mul, mul_one] at t1; linarith)
      refine ⟨Sum.elim a' (Sum.elim b (Pi.single A r)), ?_, ?_⟩
      · rintro (v | v | B)
        · exact a0 v
        · exact b0 v
        · show 0 ≤ (Pi.single A r : Subtype W → ℝ) B
          by_cases k : B = A
          · subst k; rw [Pi.single_eq_same]; exact r0.le
          · rw [Pi.single_eq_of_ne k]
      · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sX, PT4.JqT.kX]
        rw [Finset.sum_eq_single A (fun B _ k => by rw [Pi.single_eq_of_ne k, zero_smul]) fun k => (k (Finset.mem_univ _)).elim, Pi.single_eq_same, ← add_assoc, ← hab, up_smul, up_add, e]
        congr 1; ring

end Geometry

theorem frustum {S : Type} [TopologicalSpace S] [CompactSpace S] [nS : Nonempty S]
    {V Φ : Type} [Fintype V] [Fintype Φ]
    {x : S → V → EV 4} {l : S → Φ → EV 4} {Z : Φ → V → Prop} {φ c : S → EV 4}
    (P : Fam (Cn S) x l Z) (hφ : CV (Cn S) φ) (hc : CV (Cn S) c)
    (h1 : ∀ y v, φ y ⬝ᵥ x y v = 1) (hc1 : ∀ y, φ y ⬝ᵥ c y = 1)
    (inn : ∀ y A, 0 < l y A ⬝ᵥ c y) (ε : ℝ) (ε0 : 0 < ε)
    (W : Φ → Prop) [Fintype (Subtype W)] [Fintype (Roof Z W)]
    (single : ∀ A B, W A → W B → A = B) :
    ∃ (k : S → V ⊕ Subtype W → EV 4) (m : S → Roof Z W → EV 4) (d : ℝ),
      Fam (Cn S) k m (cutT Z W) ∧ 1 < d ∧
      (∀ y v, k y (.inl v) = d • x y v - (d-1) • c y) ∧
      (∀ y u, φ y ⬝ᵥ k y u = 1) ∧ SlabM φ x k ∧
      ∀ y u, ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ ∑ v, b v = 1 ∧
        k y u = c y + (1 + ε) • (∑ v, b v • x y v - c y) := by
  classical
  have hF := PT4.Jl.cont_cls S
  have k0 : ∀ r : ℝ, (fun _ : S => r) ∈ Cn S := fun r => continuous_const
  obtain ⟨y0⟩ := id nS
  -- the centres of the facets
  have ex : ∀ A, ∃ q : V → ℝ, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = 1 ∧ ∀ v, q v ≠ 0 ↔ Z A v := fun A => by
    obtain ⟨v0, hv0⟩ := fac_vtx (by norm_num) (P.pol y0) A
    have n0 : 0 < ∑ v, if Z A v then (1 : ℝ) else 0 := Finset.sum_pos' (fun v _ => by split_ifs <;> norm_num) ⟨v0, Finset.mem_univ _, by rw [if_pos ((P.tab _ _ _).1 hv0)]; exact one_pos⟩
    refine ⟨fun v => (∑ v, if Z A v then (1 : ℝ) else 0)⁻¹ * if Z A v then 1 else 0, fun v => mul_nonneg (inv_pos.2 n0).le (by split_ifs <;> norm_num), by rw [← Finset.mul_sum, inv_mul_cancel₀ n0.ne'], fun v => ?_⟩
    by_cases h : Z A v
    · refine iff_of_true ?_ h
      show _ * (if Z A v then (1 : ℝ) else 0) ≠ 0
      rw [if_pos h, mul_one]; exact inv_ne_zero n0.ne'
    · simp [h]
  choose q q0 q1 qz using ex
  let b : S → Φ → EV 4 := fun y A => ∑ v, q A v • x y v
  have br : ∀ A, CV (Cn S) fun y => b y A := fun A => PT4.Jl.CV.sum hF fun v => PT4.Jl.CV.smul hF (k0 _) (P.xr v)
  have bd : ∀ y A n, n ⬝ᵥ b y A = ∑ v, q A v * (n ⬝ᵥ x y v) := fun y A n => by simp only [b]; rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]
  have b1 : ∀ y A, φ y ⬝ᵥ b y A = 1 := fun y A => by rw [bd]; simp only [h1, mul_one, q1]
  have b0 : ∀ y A, l y A ⬝ᵥ b y A = 0 := fun y A => by
    rw [bd]; refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h : Z A v
    · rw [(P.tab y A v).2 h, mul_zero]
    · rw [not_not.1 (mt (qz A v).1 h), zero_mul]
  have bp : ∀ y A C, A ≠ C → 0 < l y A ⬝ᵥ b y C := fun y A C n => by
    obtain ⟨v, hv, hv'⟩ : ∃ v, l y C ⬝ᵥ x y v = 0 ∧ l y A ⬝ᵥ x y v ≠ 0 := by by_contra k; push Not at k; exact n (PT4.Jl.sub_eq (P.pol y) k)
    rw [bd]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (q0 C v) ((P.pol y).nn A v)) ⟨v, Finset.mem_univ v, mul_pos (lt_of_le_of_ne (q0 C v) ((qz C v).2 ((P.tab y C v).1 hv)).symm) (PT4.Jl.pol_pos (P.pol y) hv')⟩
  -- the constants
  obtain ⟨L, L0, hL⟩ := lowb (ι := {p : Φ × Φ // p.1 ≠ p.2}) (fun p y => l y p.1.1 ⬝ᵥ b y p.1.2) (fun p => PT4.Jl.CV.dot hF (P.lr _) (br _)) fun p y => bp y _ _ p.2
  obtain ⟨M, M0, hM⟩ := lowb (ι := Φ) (fun A y => (l y A ⬝ᵥ c y)⁻¹) (fun A => hF.inv _ (PT4.Jl.CV.dot hF (P.lr A) hc) fun y => (inn y A).ne') fun A y => inv_pos.2 (inn y A)
  have hM' : ∀ A y, M * (l y A ⬝ᵥ c y) ≤ 1 := fun A y => by
    have := mul_le_mul_of_nonneg_right (hM A y) (inn y A).le
    rwa [inv_mul_cancel₀ (inn y A).ne'] at this
  set e : ℝ := min (ε / 2) (L * M / 2) with he
  have e0 : 0 < e := lt_min (by linarith) (by positivity)
  have e1 : e < ε := (min_le_left _ _).trans_lt (by linarith)
  have e2 : ∀ A y, e * (l y A ⬝ᵥ c y) ≤ L / 2 := fun A y => by
    have a := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (L * M / 2)) (inn y A).le
    have b := mul_le_mul_of_nonneg_left (hM' A y) (by linarith : 0 ≤ L / 2)
    rw [← he] at a; nlinarith
  let w : S → Φ → EV 4 := fun y A => (1 + e) • b y A - e • c y
  have wr : ∀ A, CV (Cn S) fun y => w y A := fun A => PT4.Jl.CV.sub hF (PT4.Jl.CV.smul hF (k0 _) (br A)) (PT4.Jl.CV.smul hF (k0 _) hc)
  have wd : ∀ y A n, n ⬝ᵥ w y A = (1 + e) * (n ⬝ᵥ b y A) - e * (n ⬝ᵥ c y) := fun y A n => by simp only [w]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have wA : ∀ y A, l y A ⬝ᵥ w y A = -(e * (l y A ⬝ᵥ c y)) := fun y A => by rw [wd, b0]; ring
  have wC : ∀ y A C, A ≠ C → L / 2 < l y A ⬝ᵥ w y C := fun y A C n => by
    rw [wd]; have a := hL ⟨(A, C), n⟩ y; simp only at a; have b := e2 A y; nlinarith [mul_pos e0 (L0.trans_le a)]
  have H : ∀ y, TipSigns (x y) (l y) Z (w y) (φ y) := fun y =>
    ⟨P.pol y, P.tab y, h1 y, fun A => by rw [wd, b1, hc1]; ring,
      fun A => by rw [wA]; exact neg_neg_of_pos (mul_pos e0 (inn y A)),
      fun A C n => (by linarith : (0 : ℝ) < L / 2).trans (wC y A C n)⟩
  set d : ℝ := (1 + ε) / (1 + e) with hd
  have d1 : 1 < d := (one_lt_div (by linarith)).2 (by linarith)
  have d0 : d ≠ 0 := by linarith
  have de : d * (1 + e) = 1 + ε := div_mul_cancel₀ _ (by linarith)
  have LcR : ∀ y (p : Rg Z), 0 < kL Z (l y) (w y) p ⬝ᵥ c y := fun y p => by
    rw [kd]; exact add_pos (mul_pos (neg_pos.2 ((H y).ng _)) (inn y _)) (mul_pos ((H y).ps _ _ p.2.1) (inn y _))
  have LrR : ∀ p : Rg Z, CV (Cn S) fun y => kL Z (l y) (w y) p := fun p =>
    PT4.Jl.CV.add hF (PT4.Jl.CV.smul hF (PT4.Jl.cls_neg hF (PT4.Jl.CV.dot hF (P.lr _) (wr _))) (P.lr _)) (PT4.Jl.CV.smul hF (PT4.Jl.CV.dot hF (P.lr _) (wr _)) (P.lr _))
  have Lc : ∀ y (p : Roof Z W), 0 < cutL Z W (l y) (w y) p ⬝ᵥ c y := by
    rintro y (A | p)
    exacts [inn y A.val, LcR y p.val]
  have Lr : ∀ p : Roof Z W, CV (Cn S) fun y => cutL Z W (l y) (w y) p := by
    rintro (A | p)
    exacts [P.lr A.val, LrR p.val]
  have Xr : ∀ u, CV (Cn S) fun y => PT4.JqT.kX (x y) (tips W (w y)) u := by rintro (v | A); exacts [P.xr v, wr A.val]
  let k : S → V ⊕ Subtype W → EV 4 := fun y u => hE d0 (φ y) (c y) (hc1 y) (PT4.JqT.kX (x y) (tips W (w y)) u)
  have ke : ∀ y u, k y u = d • PT4.JqT.kX (x y) (tips W (w y)) u - (d - 1) • c y := fun y u => by
    show d • PT4.JqT.kX (x y) (tips W (w y)) u - ((d - 1) * (φ y ⬝ᵥ PT4.JqT.kX (x y) (tips W (w y)) u)) • c y = _
    rw [onPlane (H y) W, mul_one]
  have kr : ∀ u, CV (Cn S) fun y => k y u := fun u => by simp only [ke]; exact PT4.Jl.CV.sub hF (PT4.Jl.CV.smul hF (k0 _) (Xr u)) (PT4.Jl.CV.smul hF (k0 _) hc)
  have kp : ∀ y u, φ y ⬝ᵥ k y u = 1 := fun y u => by rw [ke, dotProduct_sub, dotProduct_smul, dotProduct_smul, onPlane (H y) W, hc1, smul_eq_mul, smul_eq_mul]; ring
  -- the slab
  let c' : S → EV 4 := fun y => (-((d - 1) / d)) • c y
  have cr : CV (Cn S) c' := PT4.Jl.CV.smul hF (k0 _) hc
  have tk : ∀ y, d * (d⁻¹ - (0 : EV 4) ⬝ᵥ c' y) = 1 := fun y => by rw [zero_dotProduct, sub_zero, mul_inv_cancel₀ d0]
  have tB : ∀ y (p r : EV 5), Tb d 0 (c' y) p ⬝ᵥ T0 d⁻¹ 0 (c' y) r = p ⬝ᵥ r := fun y => Tb_dot (tk y)
  let κ : V ⊕ (V ⊕ Subtype W) → ℝ := Sum.elim (fun _ => 1) fun _ => d
  let α : Bool ⊕ (Subtype W ⊕ Roof Z W) → ℝ := Sum.elim (fun b => cond b 1 d⁻¹) fun _ => 1
  have κ0 : ∀ u, 0 < κ u := by rintro (u | u); exacts [one_pos, by show 0 < d; linarith]
  have α0 : ∀ f, 0 < α f := by rintro ((_ | _) | f); exacts [by show 0 < d⁻¹; exact inv_pos.2 (by linarith), one_pos, one_pos]
  let X : S → V ⊕ (V ⊕ Subtype W) → EV 5 := fun y u => κ u • T0 d⁻¹ 0 (c' y) (sX (x y) (tips W (w y)) u)
  let Λ : S → Bool ⊕ (Subtype W ⊕ Roof Z W) → EV 5 := fun y f => α f • Tb d 0 (c' y) (wallL Z W (l y) (w y) (φ y) f)
  have sXr : ∀ u, CV (Cn S) fun y => sX (x y) (tips W (w y)) u := by rintro (v | u); exacts [PT4.Jl.CV.up (k0 0) (P.xr v), PT4.Jl.CV.up (k0 1) (Xr u)]
  have sLr : ∀ f, CV (Cn S) fun y => wallL Z W (l y) (w y) (φ y) f := by
    rintro ((_ | _) | A | p)
    exacts [PT4.Jl.CV.up (k0 1) (PT4.Jl.CV.zero hF), PT4.Jl.CV.up (k0 (-1)) hφ, PT4.Jl.CV.up (PT4.Jl.cls_neg hF (PT4.Jl.CV.dot hF (P.lr A.val) (wr A.val))) (P.lr A.val), PT4.Jl.CV.up (k0 0) (Lr p)]
  have fam : Fam (Cn S) X Λ (wallT Z W) := ⟨fun y => pol_scale (pol_lin (wallPol (H y) W single) (Te _ _ _ _ (tk y)) _ (tB y)) κ0 α0, fun y f u => by
      show (α f • _) ⬝ᵥ (κ u • _) = 0 ↔ _
      rw [smul_dotProduct, dotProduct_smul, tB, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero, or_iff_right (α0 f).ne', or_iff_right (κ0 u).ne']
      exact (wallVal (H y) W single f u).2,
    fun u => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.T0 hF (k0 _) (PT4.Jl.CV.zero hF) cr (sXr u)), fun f => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.Tb hF (k0 _) (PT4.Jl.CV.zero hF) cr (sLr f))⟩
  have tb0 : ∀ y s n, Tb d 0 (c' y) (up s n) = up (d * s + (d - 1) * (n ⬝ᵥ c y)) n := fun y s n => by
    rw [Tb_up, smul_zero, sub_zero]; congr 1
    simp only [c']; rw [dotProduct_smul, smul_eq_mul]; field_simp; ring
  refine ⟨k, fun y p => hB d (φ y) (c y) (cutL Z W (l y) (w y) p), d,
    ⟨fun y => pol_lin (roofPol (H y) W single) (hE d0 (φ y) (c y) (hc1 y)) _ (hB_dot d0 (hc1 y)), fun y p u => by rw [hB_dot]; exact (values (H y) W single p u).2, kr, fun p => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.add hF (Lr p) (PT4.Jl.CV.smul hF (hF.mul _ (k0 _) _ (PT4.Jl.CV.dot hF (Lr p) hc)) hφ))⟩, d1, fun y v => ke y (.inl v), kp,
    ⟨V ⊕ (V ⊕ Subtype W), Bool ⊕ (Subtype W ⊕ Roof Z W), inferInstance, inferInstance, X, Λ, wallT Z W, Sum.inl, Sum.inr, .inl false, .inl true, ⟨fam, fun y v => ?_, fun y u => ?_, fun y => ?_, fun y => ?_, ?_, ?_, by simp, fun v h => h, Sum.inl_injective, Sum.inr_injective⟩, fun y f n n' => ?_⟩, fun y u => ?_⟩
  · show (1 : ℝ) • T0 d⁻¹ 0 (c' y) (up 0 (x y v)) = _
    rw [T0_up]; simp
  · show d • T0 d⁻¹ 0 (c' y) (up 1 (PT4.JqT.kX (x y) (tips W (w y)) u)) = _
    rw [T0_up, up_smul, kp, ke]; congr 1
    · rw [zero_dotProduct, mul_one, add_zero, mul_inv_cancel₀ d0]
    · simp only [c']; rw [one_smul, smul_add, smul_smul, show d * -((d - 1) / d) = -(d - 1) by field_simp]; module
  · show d⁻¹ • Tb d 0 (c' y) (up 1 0) = _
    rw [tb0, up_smul, zero_dotProduct, mul_zero, mul_one, add_zero, inv_mul_cancel₀ d0, smul_zero]
  · show (1 : ℝ) • Tb d 0 (c' y) (up (-1) (φ y)) = _
    rw [tb0, one_smul, hc1]; congr 1; ring
  · rintro (v | u)
    · exact iff_of_true trivial ⟨v, rfl⟩
    · exact iff_of_false id (by simp)
  · rintro (v | u)
    · exact iff_of_false id (by simp)
    · exact iff_of_true trivial ⟨u, rfl⟩
  · rcases f with (_ | _) | A | p
    · exact (n rfl).elim
    · exact (n' rfl).elim
    · show 0 < ((1 : ℝ) • Tb d 0 (c' y) (up (-(l y A.val ⬝ᵥ w y A.val)) (l y A.val))) ⬝ᵥ up 1 0
      rw [tb0, one_smul, up_dot, dotProduct_zero, mul_one, add_zero]
      exact add_pos (mul_pos (by linarith) (neg_pos.2 ((H y).ng A.val))) (mul_pos (by linarith) (inn y A.val))
    · show 0 < ((1 : ℝ) • Tb d 0 (c' y) (up 0 (cutL Z W (l y) (w y) p))) ⬝ᵥ up 1 0
      rw [tb0, one_smul, up_dot, dotProduct_zero, mul_one, add_zero, mul_zero, zero_add]
      exact mul_pos (by linarith) (Lc y p)
  · -- the vertices of K are in the hull of D with the factor 1 + ε
    rcases u with v | A
    · obtain ⟨β, β0, hβ⟩ := (P.pol y).comp (c y) fun A => (inn y A).le
      have β1 : ∑ v, β v = 1 := by
        have := hc1 y; rw [hβ, dotProduct_sum] at this
        rw [← this]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, h1, smul_eq_mul, mul_one]
      refine ⟨fun u => (1 + e)⁻¹ * (Pi.single v 1 : V → ℝ) u + e * (1 + e)⁻¹ * β u, fun u => add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) (β0 u)), ?_, ?_⟩
      · by_cases h : u = v
        · subst h; rw [Pi.single_eq_same]; exact zero_le_one
        · rw [Pi.single_eq_of_ne h]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, β1, Finset.sum_pi_single']
        simp only [Finset.mem_univ, ite_true]; field_simp
      · have s : ∑ u, ((1 + e)⁻¹ * (Pi.single v 1 : V → ℝ) u + e * (1 + e)⁻¹ * β u) • x y u = (1 + e)⁻¹ • x y v + (e * (1 + e)⁻¹) • c y := by
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          rw [← hβ, Finset.sum_eq_single v (fun u _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) fun h => (h (Finset.mem_univ v)).elim, Pi.single_eq_same, one_smul]
        rw [s, ke]
        show d • x y v - (d - 1) • c y = _
        have a1 : d = (1 + ε) * (1 + e)⁻¹ := by rw [hd, div_eq_mul_inv]
        have a2 : d - 1 = -(1 + (1 + ε) * (e * (1 + e)⁻¹) - (1 + ε)) := by rw [a1]; field_simp; ring
        rw [a2, a1]; module
    · refine ⟨q A.val, q0 A.val, q1 A.val, ?_⟩
      rw [ke]
      show d • ((1 + e) • b y A.val - e • c y) - (d - 1) • c y = c y + (1 + ε) • (b y A.val - c y)
      have a1 : d * e + (d - 1) = ε := by linarith [de]
      calc _ = (d * (1 + e)) • b y A.val - (d * e + (d - 1)) • c y := by module
        _ = _ := by rw [de, a1]; module


section Tables
variable {V Φ : Type} [Fintype V] [Fintype Φ]
  {x : V → EV 4} {l : Φ → EV 4} {Z : Φ → V → Prop} {φ : EV 4}

/-- Identify the rows of a facet table with the maximal proper faces. -/
theorem rows (P : Pol x l) (T : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v)
    (h : ∀ v, φ ⬝ᵥ x v = 1) {L : Set (Set V)}
    (K : Fac3 L fun v => up 1 (x v)) :
    ∃ e : Φ ≃ Ft L, ∀ f, (e f).1 = {v | Z f v} := by
  classical
  have mem : ∀ F, F ∈ L ↔ ∃ s : Set Φ, F = {v | ∀ A ∈ s, Z A v} := fun F => by
    rw [← K.ls, fc_up h, fc_iff P T]
  have sub : ∀ A B, (∀ v, Z A v → Z B v) → B = A :=
    fun A B q => PT4.Jl.sub_eq P fun v hv => (T _ _).2 (q v ((T _ _).1 hv))
  have mx : ∀ A, ∃ B : Ft L, B.1 = {v | Z A v} := fun A => by
    refine ⟨⟨{v | Z A v}, (mem _).2 ⟨{A}, by ext; simp⟩, ?_, ?_⟩, rfl⟩
    · obtain ⟨v,hv⟩ := P.nz A
      intro e
      exact hv.ne' ((T A v).2 (show v ∈ {v | Z A v} by rw [e]; trivial))
    · intro F hF ne le
      obtain ⟨s,rfl⟩ := (mem _).1 hF
      obtain ⟨B,hB⟩ : s.Nonempty := by
        by_contra n
        exact ne (Set.eq_univ_of_forall fun _ C hc => (n ⟨C,hc⟩).elim)
      have e := sub A B fun v hv => le hv B hB
      subst B
      exact Set.Subset.antisymm (fun v hv => hv A hB) le
  choose f hf using mx
  have hi : Function.Injective f := fun A B eq => sub B A fun v hv => by
    change v ∈ {v | Z A v}
    rw [← hf, eq, hf]
    exact hv
  have hs : Function.Surjective f := fun B => by
    obtain ⟨A,hA⟩ := ft_face P T h (fun F => (K.ls F).symm) B
    exact ⟨A,Subtype.ext ((hf A).trans hA.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

abbrev tabOf (L : Set (Set V)) (f : Ft L) (v : V) := v ∈ f.1
abbrev Bad (L : Set (Set V)) := {f : Ft L // f.1.ncard ≠ 3}

theorem selectFace {L : Set (Set V)} [Fintype (Ft L)]
    {S : Type} [Nonempty S] {F : Set (S → ℝ)} {p : S → V → EV 4}
    {m : S → Ft L → EV 4} (P : Fam F p m (tabOf L)) (v : V) :
    ∃ (W : Ft L → Prop) (a b c d : V) (B B' : Ft L),
      (∀ A C, W A → W C → A = C) ∧ (∀ A, W A → ¬tabOf L A a) ∧
      (Nonempty (Bad L) → ∃ A : Bad L, W A.1) ∧ Cor (tabOf L) a b c d B B' := by
  classical
  let y := Classical.choice (inferInstance : Nonempty S)
  have ex : ∀ a, ∃ (b c d : V) (B B' : Ft L), Cor (tabOf L) a b c d B B' := fun a => by
    obtain ⟨B,hB⟩ := fac_vtx (by norm_num) (Pol.sw (P.pol y)) a
    rw [dotProduct_comm] at hB
    obtain ⟨b,c,d,B',q⟩ := PT4.Jl.cor_ex P ((P.tab y B a).1 hB)
    exact ⟨b,c,d,B,B',q⟩
  by_cases n : Nonempty (Bad L)
  · obtain ⟨A⟩ := n
    obtain ⟨a,ha⟩ := (P.pol y).nz A.1
    obtain ⟨b,c,d,B,B',q⟩ := ex a
    refine ⟨fun f => f = A.1,a,b,c,d,B,B',fun _ _ e e' => e.trans e'.symm,?_,fun _ => ⟨A,rfl⟩,q⟩
    intro f hf
    change f = A.1 at hf
    subst f
    exact fun t => ha.ne' ((P.tab _ _ _).2 t)
  · obtain ⟨b,c,d,B,B',q⟩ := ex v
    exact ⟨fun _ => False,v,b,c,d,B,B',fun _ _ h => h.elim,fun _ h => h.elim,
      fun h => (n h).elim,q⟩

variable {L : Set (Set V)} {W : Ft L → Prop} {L' : Set (Set (V ⊕ Subtype W))}
  (e : Roof (tabOf L) W ≃ Ft L') (he : ∀ f, (e f).1 = {u | cutT (tabOf L) W f u})
include he

theorem survives {a b c d : V} {B B' : Ft L} (C : Cor (tabOf L) a b c d B B')
    (out : ∀ A, W A → ¬tabOf L A a) :
    ∃ F G : Ft L', Cor (tabOf L') (.inl a) (.inl b) (.inl c) (.inl d) F G := by
  let keepRow : ∀ A, tabOf L A a → Ft L' := fun A h =>
    e (.inl ⟨A,fun t => out A t h⟩)
  have on : ∀ A h v, tabOf L' (keepRow A h) (.inl v) ↔ tabOf L A v := fun A h v => by
    unfold tabOf keepRow
    rw [he] <;> rfl
  have off : ∀ A h t, ¬ tabOf L' (keepRow A h) (.inr t) := fun A h t => by
    unfold tabOf keepRow
    rw [he]
    exact id
  have near : ∀ F : Ft L', tabOf L' F (.inl a) → ∃ A h, F = keepRow A h := fun F hf => by
    obtain ⟨p,rfl⟩ := e.surjective F
    unfold tabOf at hf
    rw [he] at hf
    rcases p with A | p
    · exact ⟨A.1,hf,rfl⟩
    · have t : tabOf L p.1.1.1 a ∧ tabOf L p.1.1.2 a := hf
      exact (out _ p.2 t.1).elim
  have edges : ∀ v, Ed (tabOf L') (.inl a) (.inl v) ↔ Ed (tabOf L) a v := fun v => by
    constructor
    · intro E
      refine ⟨fun q => E.1 (congrArg Sum.inl q),fun w hw => ?_⟩
      have r := E.2 (.inl w) fun f h g => by
        obtain ⟨A,t,rfl⟩ := near f h
        exact (on A t w).2 (hw A t ((on A t v).1 g))
      exact r.imp Sum.inl.inj Sum.inl.inj
    · intro E
      refine ⟨fun q => E.1 (Sum.inl.inj q),?_⟩
      rintro (w | t) hw
      · exact (E.2 w fun f h g =>
          (on f h w).1 (hw (keepRow f h) ((on f h a).2 h) ((on f h v).2 g))).imp
          (congrArg Sum.inl) (congrArg Sum.inl)
      · have hv : ∃ f, tabOf L f a ∧ tabOf L f v := by
          by_contra n
          have r : ∀ w, w = a ∨ w = v :=
            fun w => E.2 w fun f h g => (n ⟨f,h,g⟩).elim
          rcases r b with h|h
          · exact C.eb.1 h
          rcases r c with k|k
          · exact C.ec.1 k
          exact C.bc (h.trans k.symm)
        obtain ⟨f,h,g⟩ := hv
        exact (off f h t (hw (keepRow f h) ((on f h a).2 h) ((on f h v).2 g))).elim
  refine ⟨keepRow B C.Aa, keepRow B' C.Ba, (edges b).2 C.eb, (edges c).2 C.ec, (edges d).2 C.ed,
    fun h => C.bc (Sum.inl.inj h), fun h => C.bd (Sum.inl.inj h), fun h => C.cd (Sum.inl.inj h),
    (on B C.Aa _).2 C.Aa,(on B C.Aa _).2 C.Ab,(on B C.Aa _).2 C.Ac,
    (on B' C.Ba _).2 C.Ba,(on B' C.Ba _).2 C.Bb,(on B' C.Ba _).2 C.Bd,?_,?_,?_⟩
  · intro f h g
    obtain ⟨A,t,rfl⟩ := near f h
    rcases C.two A t ((on A t b).1 g) with q|q
    · subst A; exact .inl rfl
    · subst A; exact .inr rfl
  · rintro (v | t) E h
    · exact (C.inA v ((edges v).1 E) ((on B C.Aa v).1 h)).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact (off B C.Aa t h).elim
  · rintro (v | t) E h
    · exact (C.inB v ((edges v).1 E) ((on B' C.Ba v).1 h)).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact (off B' C.Ba t h).elim

theorem fewer [Fintype (Ft L)] {m : Ft L → EV 4}
    (P : Pol x m) (T : ∀ f v, m f ⬝ᵥ x v = 0 ↔ tabOf L f v)
    (h : ∀ v, φ ⬝ᵥ x v = 1) (sel : Nonempty (Bad L) → ∃ A : Bad L, W A.1)
    {n : ℕ} (bound : Nat.card (Bad L) ≤ n+1) : Nat.card (Bad L') ≤ n := by
  classical
  have old : ∀ F : Bad L', ∃ A : Bad L, ¬ W A.1 ∧
      F.1.1 = (Sum.inl : V → V ⊕ Subtype W) '' A.1.1 := fun F => by
    obtain ⟨⟨f,hf⟩,hn⟩ := F
    obtain ⟨p,hp⟩ := e.surjective ⟨f,hf⟩
    have eq := (congrArg (fun U : Ft L' => U.1) hp).symm.trans (he p)
    change f = _ at eq
    change f.ncard ≠ 3 at hn
    rcases p with A | p
    · have im : f = (Sum.inl : V → V ⊕ Subtype W) '' A.1.1 := by
        rw [eq]
        ext u
        rcases u with v | t
        · change v ∈ A.1.1 ↔ _
          refine ⟨fun hv => ⟨v,hv,rfl⟩, ?_⟩
          rintro ⟨w,hw,hwv⟩
          exact Sum.inl.inj hwv ▸ hw
        · change False ↔ _
          refine ⟨False.elim, ?_⟩
          rintro ⟨w,_,hw⟩
          exact Sum.inl_ne_inr hw
      rw [im,Set.ncard_image_of_injective _ Sum.inl_injective] at hn
      exact ⟨⟨A.1,hn⟩,A.2,im⟩
    · exfalso
      apply hn
      rw [eq]
      obtain ⟨a,b,ne,r⟩ := edge2 P T h p.1.2
      let A : Subtype W := ⟨p.1.1.1,p.2⟩
      refine Set.ncard_eq_three.2 ⟨.inl a,.inl b,.inr A,
        fun e => ne (Sum.inl.inj e),by simp,by simp,Set.ext ?_⟩
      rintro (v | t)
      · change (tabOf L p.1.1.1 v ∧ tabOf L p.1.1.2 v) ↔ _
        rw [r v, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (q | q)
          · exact .inl (congrArg Sum.inl q)
          · exact .inr (.inl (congrArg Sum.inl q))
        · rintro (q | q | q)
          · exact .inl (Sum.inl.inj q)
          · exact .inr (Sum.inl.inj q)
          · exact (Sum.inl_ne_inr q).elim
      · change t.1 = A.1 ↔ _
        rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun q => .inr (.inr (congrArg Sum.inr (Subtype.ext q))), ?_⟩
        rintro (q | q | q)
        · exact (Sum.inr_ne_inl q).elim
        · exact (Sum.inr_ne_inl q).elim
        · exact congrArg Subtype.val (Sum.inr.inj q)
  choose f hf eq using old
  have inj : Function.Injective f := fun A B hab =>
    Subtype.ext (Subtype.ext (by rw [eq A,eq B,hab]))
  by_cases q : Nonempty (Bad L)
  · obtain ⟨A,hA⟩ := sel q
    let g : Option (Bad L') → Bad L := fun o => Option.elim o A f
    have gi : Function.Injective g := by
      rintro (_ | u) (_ | v) h
      · rfl
      · exact (hf v ((show A = f v from h) ▸ hA)).elim
      · exact (hf u ((show f u = A from h).symm ▸ hA)).elim
      · exact congrArg some (inj h)
    have k := Nat.card_le_card_of_injective g gi
    letI := Fintype.ofFinite (Bad L')
    rw [Nat.card_eq_fintype_card (α := Option (Bad L')), Fintype.card_option,
      ← Nat.card_eq_fintype_card] at k
    omega
  · haveI : IsEmpty (Bad L') := ⟨fun A => q ⟨f A⟩⟩
    letI := Fintype.ofFinite (Bad L')
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

end Tables

section Frames
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J]
    {j0 : J} {A : J → S → M4}

def rescale (j0 : J) (s : J → ℝ) (A : J → S → M4) (j : J) (y : S) :=
  (ds (s j0))⁻¹ * A j y * ds (s j)

/-- Interpolate the three edge columns along the given contraction.
Right multiplication preserves the first column and left multiplication
is the same change of coordinates for every member. -/
theorem interpolate (N : NullW j0 (Cn (I × S)) A) {s : J → ℝ} (hs : ∀ j, 1 < s j) :
    NullW j0 (Cn (I × S)) (rescale j0 s A) := by
  obtain ⟨K,H,a1,a2,a3,a4,a5,a6⟩ := N
  let r : J → I × S → ℝ := fun j x => 1 + (x.1 : ℝ) * (s j - 1)
  let R : J → I × S → M4 := fun j x => ds (r j x)
  have u0 : ∀ j x, (R j x).det ≠ 0 := fun j x =>
    ds_det (r j x) (by unfold r; exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg x.1.property.1 (sub_nonneg.2 (hs j).le)))
  have uu : ∀ j x, R j x * (R j x)⁻¹ = 1 := fun j x => mul_nonsing_inv _ (u0 j x).isUnit
  have rc : ∀ j i k, Continuous fun x => R j x i k := by
    intro j i k
    have h : Continuous (r j) := by unfold r; fun_prop
    fin_cases i <;> fin_cases k <;> simp [R, ds, diagonal_apply] <;> first | exact h | fun_prop
  have col0 : ∀ (M : M4) j x i, (M * R j x) i 0 = M i 0 := by
    intro M j x i
    rw [show R j x = diagonal ![1,r j x,r j x,r j x] from rfl, mul_diagonal]
    simp
  have r0 : ∀ j y, R j (0,y) = ds 1 := fun j y => by simp [R,r]
  have r1 : ∀ j y, R j (1,y) = ds (s j) := fun j y => by
    apply congrArg ds
    simp [r] <;> ring
  refine ⟨fun j => (ds 1)⁻¹ * K j * ds 1, fun j x => (R j0 x)⁻¹ * H j x * R j x,
    fun j i k => ?_,fun j x => ?_,fun x => ?_,fun x i j ij t t0 q => ?_,fun j y => ?_,fun j y => ?_⟩
  · have hc : Continuous (H j) := continuous_matrix (a1 j)
    exact (((continuous_matrix (inv_ct (rc j0) (u0 j0))).matrix_mul hc).matrix_mul
      (continuous_matrix (rc j))).matrix_elem i k
  · rw [Matrix.det_mul, Matrix.det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (u0 j0 x)) (a2 j x)) (u0 j x)
  · show (R j0 x)⁻¹ * H j0 x * R j0 x = 1
    rw [a3, Matrix.mul_one]; exact nonsing_inv_mul _ (u0 j0 x).isUnit
  · refine a4 x i j ij t t0 ?_
    have q1 : (R j0 x)⁻¹ *ᵥ (fun a => H i x a 0) = (R j0 x)⁻¹ *ᵥ (t • fun a => H j x a 0) := by
      rw [mulVec_smul]
      funext k
      have h := congrFun q k
      change ((R j0 x)⁻¹ * H i x * R i x) k 0 = t * ((R j0 x)⁻¹ * H j x * R j x) k 0 at h
      rw [col0,col0] at h
      exact h
    have := congrArg (R j0 x *ᵥ ·) q1
    simpa only [mulVec_mulVec, uu, one_mulVec] using this
  · simp only [r0,a5]
  · unfold rescale
    simp only [r1,a6]

def embed4 : Matrix (Fin 5) (Fin 4) ℝ := Matrix.of fun i k =>
  (up 0 (Pi.single k 1 : EV 4)) i

theorem chartColumns (M : M4) (s : ℝ) (z : Fin 4 → EV 5)
    (h : ∀ n, z n = up 0 (fun i => M i n * (![1,s,s,s] : EV 4) n)) :
    PL.M5.cm z = embed4 * M * ds s := by
  ext i n
  change z n i = _
  rw [h,ds,mul_diagonal,Matrix.mul_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [embed4,up]
  · rw [Finset.sum_eq_single k]
    · simp [embed4,up]
    · intro b _ hb
      simp [embed4,up,Pi.single_apply,hb,hb.symm]
    · exact fun h => (h (Finset.mem_univ k)).elim

theorem roofColumns {U : Type} (p : U → EV 4) (a b c d : U) (z : EV 4)
    (M : M4) (s : ℝ) (h0 : z = fun i => M i 0)
    (h1 : p b - p a = s • fun i => M i 1)
    (h2 : p c - p a = s • fun i => M i 2)
    (h3 : p d - p a = s • fun i => M i 3) :
    PL.M5.cm (vecCons (up 1 z - up 1 (0 : EV 4))
      (PT4.Jl.frm (up 1 0) (fun u => up 1 (p u)) a b c d)) = embed4 * M * ds s := by
  have nr1 : ∀ u, nr (up 1 0) (fun v => up 1 (p v)) u = up 1 (p u) := fun u => by
    unfold nr; rw [up_dot]; simp
  have sub : ∀ x y : EV 4, up 1 x - up 1 y = up 0 (x - y) := fun x y => by
    funext i
    refine Fin.cases ?_ (fun k => rfl) i
    simp [up]
  apply chartColumns
  intro n
  have scale : ∀ n : Fin 4, (s • fun i => M i n) = (fun i => M i n * s) :=
    fun n => funext fun i => mul_comm s (M i n)
  fin_cases n
  · change up 1 z - up 1 (0 : EV 4) = up 0 (fun i => M i 0 * 1)
    rw [sub, sub_zero, h0]
    simp
  · change nr (up 1 0) (fun v => up 1 (p v)) b - nr (up 1 0) (fun v => up 1 (p v)) a =
      up 0 (fun i => M i 1 * s)
    rw [nr1,nr1,sub,h1,scale]
  · change nr (up 1 0) (fun v => up 1 (p v)) c - nr (up 1 0) (fun v => up 1 (p v)) a =
      up 0 (fun i => M i 2 * s)
    rw [nr1,nr1,sub,h2,scale]
  · change nr (up 1 0) (fun v => up 1 (p v)) d - nr (up 1 0) (fun v => up 1 (p v)) a =
      up 0 (fun i => M i 3 * s)
    rw [nr1,nr1,sub,h3,scale]

theorem scaledOm {U : J → Type} [∀ j, Fintype (U j)] {D : PL.M5.Dat S J U} {g : S → ∀ j, U j → EV 5}
    {s : J → ℝ} (hs : ∀ j, 1 < s j) (ref : ∀ y, A j0 y = 1)
    (h : ∀ y j, PL.M5.cm (D.M g y j) = embed4 * A j y * ds (s j)) :
    PL.M5.IsOm D g j0 (rescale j0 s A) := by
  intro y j
  apply PL.M5.cm_rel.2
  rw [h,h,ref,Matrix.mul_one]
  unfold rescale
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ds (s j0)), mul_nonsing_inv _ (ds_det _ (one_pos.trans (hs j0))).isUnit,
    Matrix.one_mul]

end Frames

/-- Perform one round, with at most one selected polygon in each body. -/
theorem roundStep (n : ℕ) {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gc : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) (bound : ∀ j, Nat.card (Bad (L j)) ≤ n+1) :
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j, Nat.card (Bad (L' j)) ≤ n) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g) := by
  classical
  obtain ⟨l,a₀,b₀,c₀,d₀,B₀,B₁,A₀,lc,P,C₀,Ae₀,N₀⟩ := N
  let y0 := Classical.choice (inferInstance : Nonempty S)
  letI nV : ∀ j, Nonempty (V j) := fun j => ⟨a₀ j⟩
  letI : ∀ j, Fintype (Ft (L j)) := fun j => Fintype.ofFinite _
  have base : ∀ y, (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a₀ b₀ c₀ d₀ j0)).det ≠ 0 :=
    fun y => Bm_det (sg_pM (P y) J2) (sg_mM (P y) J2 j0) (PT4.Jq.mM_li (P y) J2 (fac y) j0 (C₀ j0))
  choose m₀ F₀ using fun j => chart_fam J2 P lc gc base fac j
  choose W a b c d B B' single out sel C using fun j =>
    selectFace (L := L j) (F₀ j) (a₀ j)
  -- Step on choices, before changing the bodies
  obtain ⟨⟨std,om⟩,moveC,_⟩ := PL.M5.choices_continuous J2 j0 gc fac
  have h₀ := std l a₀ b₀ c₀ d₀ lc P fun j => ⟨B₀ j,B₁ j,C₀ j⟩
  have h := std l a b c d lc P fun j => ⟨B j,B' j,C j⟩
  obtain ⟨A,⟨Ae,_,Aw⟩,_⟩ := om _ h
  have NA := (moveC _ _ A₀ A h₀ h Ae₀ Ae).mp N₀
  have hB : ∀ y, (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0)).det ≠ 0 := fun y => Bm_det (sg_pM (P y) J2) (sg_mM (P y) J2 j0) (PT4.Jq.mM_li (P y) J2 (fac y) j0 (C j0))
  let D : S → ∀ j, V j → EV 4 := fun y j v => Dq (fun j => l j y) (g y) a b c d j0 j v
  let φ : J → S → EV 4 := fun j y => fq (fun j => l j y) (g y) a b c d j0 j
  let α : J → S → ℝ := fun j y => aq (fun j => l j y) (g y) j
  let ce : J → S → EV 4 := fun j y => cq (fun j => l j y) (g y) a b c d j0 j
  have φc : ∀ j, CV (Cn S) (φ j) := cs_f J2 P lc gc
  have αc : ∀ j, Continuous (α j) := cs_a J2 P lc gc
  have cc : ∀ j, CV (Cn S) (ce j) := cs_c J2 P lc gc hB
  have Dc : ∀ j v, CV (Cn S) fun y => D y j v := cs_D J2 P lc gc hB
  choose m Fm using fun j => chart_fam J2 P lc gc hB fac j
  have D1 : ∀ y j v, φ j y ⬝ᵥ D y j v = 1 := fun y => q_one (P y) J2 (hB y)
  have Dl : ∀ y i j, i ≠ j → ∀ v, φ i y ⬝ᵥ D y j v < 1 := fun y => q_lt (P y) J2 (hB y)
  have oc : ∀ y j, φ j y ⬝ᵥ ce j y = 1 := fun y => q_oc (P y) J2 (hB y)
  have mn : ∀ y j, ce j y = (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, D y j v := fun y j => cq_mean j
  have cols : ∀ y j, (ce j y = fun i => A j y i 0) ∧
      D y j (b j) - D y j (a j) = (fun i => A j y i 1) ∧
      D y j (c j) - D y j (a j) = (fun i => A j y i 2) ∧
      D y j (d j) - D y j (a j) = (fun i => A j y i 3) :=
    fun y j => PT4.Jq.col (hB y) (j := j) (A := A j y) (Ae y j)
  -- the constants
  obtain ⟨δ, d0, hδ⟩ := lbd (S := S) (ι := {q : J × (Σ j, V j) // q.1 ≠ q.2.1}) (f := fun q y => 1 - φ q.1.1 y ⬝ᵥ D y q.1.2.1 q.1.2.2) (fun q => continuous_const.sub (CV.dot (PT4.Jl.cont_cls _) (φc _) (Dc _ _))) fun q y => sub_pos.2 (Dl y _ _ q.2 _)
  obtain ⟨M, M0, hM⟩ := ubd (S := S) (ι := J × J) (f := fun q y => φ q.1 y ⬝ᵥ ce q.2 y) fun q => CV.dot (PT4.Jl.cont_cls _) (φc _) (cc _)
  have e0 : 0 < δ / (1 + M) := by positivity
  have mi : ∀ y j f, 0 < m j y f ⬝ᵥ ce j y := fun y j f => by
    rw [mn, dotProduct_smul, dotProduct_sum]
    refine mul_pos (by have := Fintype.card_pos (α := V j); positivity) ?_
    obtain ⟨v, hv⟩ := ((Fm j).pol y).nz f
    exact Finset.sum_pos' (fun v _ => ((Fm j).pol y).nn f v) ⟨v, Finset.mem_univ _, hv⟩
  let U : J → Type := fun j => V j ⊕ Subtype (W j)
  letI : ∀ j, Fintype (Subtype (W j)) := fun j => Fintype.ofFinite _
  letI : ∀ j, Fintype (Roof (tabOf (L j)) (W j)) := fun j => Fintype.ofFinite _
  letI : ∀ j, Fintype (U j) := fun j => by unfold U; infer_instance
  choose k mk s Fk s1 old k1 ks kp using fun j =>
    frustum (Z := tabOf (L j)) (Fm j) (φc j) (cc j) (fun y v => D1 y j v)
      (fun y => oc y j) (fun y f => mi y j f) _ e0 (W j) (single j)
  have sep : ∀ y i j, i ≠ j → ∀ u, φ i y ⬝ᵥ k j y u < 1 := by
    intro y i j ij u
    obtain ⟨β, b0, b1, e⟩ := kp j y u
    show φ i y ⬝ᵥ k j y u < 1
    rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_sum, smul_eq_mul]
    have t : ∑ v, φ i y ⬝ᵥ (β v • D y j v) ≤ 1 - δ := by
      calc ∑ v, φ i y ⬝ᵥ (β v • D y j v) ≤ ∑ v, β v * (1 - δ) := Finset.sum_le_sum fun v _ => by
            rw [dotProduct_smul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hδ ⟨(i, ⟨j, v⟩), ij⟩ y]) (b0 v)
        _ = 1 - δ := by rw [← Finset.sum_mul, b1, one_mul]
    have u1 := (abs_le.1 (hM (i, j) y)).1
    have en : δ / (1 + M) * (1 + M) = δ := div_mul_cancel₀ _ (by positivity)
    set ε := δ / (1 + M)
    have q1 := mul_le_mul_of_nonneg_left t (show 0 ≤ 1 + ε by linarith)
    have q2 := mul_le_mul_of_nonneg_left u1 e0.le
    have q3 := mul_pos e0 d0
    simp only at q2
    nlinarith
  let K : S → ∀ j, U j → EV 5 := fun y j u => up 1 (k j y u)
  let L' : ∀ j, Set (Set (U j)) := fun j => {F | Fc (K y0 j) F}
  have kc : ∀ j u, CV (Cn S) fun y => K y j u := fun j u i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_const
    · exact (Fk j).xr u i
  have kf : ∀ y j, Fac3 (L' j) (K y j) := fun y j => by
    have e : L' j = {F | Fc (fun u => up 1 (k j y u)) F} := by
      ext F
      change Fc (fun u => up 1 (k j y0 u)) F ↔ Fc (fun u => up 1 (k j y u)) F
      rw [fc_up (k1 j y0),fc_up (k1 j y),fc_iff ((Fk j).pol y0) ((Fk j).tab y0),
        fc_iff ((Fk j).pol y) ((Fk j).tab y)]
    rw [e]
    exact fac_body ((Fk j).pol y) ((Fk j).tab y) (k1 j y)
  choose e he using fun j => rows ((Fk j).pol y0) ((Fk j).tab y0) (k1 j y0) (kf y0 j)
  have dec : ∀ j, Nat.card (Bad (L' j)) ≤ n := fun j =>
    fewer (e j) (he j) ((Fm j).pol y0) ((Fm j).tab y0) (D1 y0 j) (sel j) (bound j)
  choose G G' CG using fun j => survives (e j) (he j) (C j) (out j)
  have forms : ∀ j, CV (Cn S) (lf φ α j) := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (αc j).mul continuous_const
    · exact (αc j).mul (φc j i).neg
  have pos : ∀ y, PosM (K y) fun j => lf φ α j y := fun y => by
    refine ⟨fun j u => ?_,fun i j ij u => ?_⟩
    · unfold K lf; rw [smul_dotProduct,up_dot,neg_dotProduct,k1]; simp
    · unfold K lf; rw [smul_dotProduct,up_dot,neg_dotProduct,smul_eq_mul]
      exact mul_pos (a_pos (P y) J2 i) (by linarith [sep y i j ij u])
  have nullK : NullFrMN j0 L' K := by
    let D' : PL.M5.Dat S J U :=
      ⟨lf φ α,fun _ => up 1 0,fun j y => up 1 (ce j y),fun _ => up 1 0,
        fun j => Sum.inl (a j), fun j => Sum.inl (b j), fun j => Sum.inl (c j), fun j => Sum.inl (d j)⟩
    have ok : PL.M5.IsCh (Cn S) L' K D' := by
      refine ⟨forms, fun i => continuous_const, fun j => CV.up (F := Cn S) (show (fun _ : S => (1 : ℝ)) ∈ Cn S from continuous_const) (cc j),
        fun i => continuous_const, fun y => ?_,fun j => ⟨G j,G' j,CG j⟩⟩
      change PL.M5.Chs (K y) (fun j => lf φ α j y) (up 1 0) (fun j => up 1 (ce j y)) (up 1 0)
      refine ⟨pos y,fun j v => ?_,fun j => ?_,?_,fun j => ?_,fun i j ij => ?_,fun i => ?_⟩
      · unfold K; rw [up_dot]; simp
      · rw [up_dot]; simp
      · rw [up_dot]; simp
      · unfold lf; rw [smul_dotProduct,up_dot,neg_dotProduct,oc]; simp
      · have inside : φ i y ⬝ᵥ ce j y < 1 := by
          obtain ⟨v⟩ := nV j
          rw [mn,dotProduct_smul,smul_eq_mul,dotProduct_sum]
          rw [inv_mul_lt_iff₀ (by have := Fintype.card_pos (α := V j); positivity)]
          have lt : ∑ v, φ i y ⬝ᵥ D y j v < ∑ _v : V j, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨v,Finset.mem_univ _⟩ fun w _ => Dl y i j ij w
          simpa using lt
        unfold lf; rw [smul_dotProduct,up_dot,neg_dotProduct,smul_eq_mul]
        exact mul_pos (a_pos (P y) J2 i) (by linarith)
      · unfold lf; rw [smul_dotProduct,up_dot,dotProduct_zero,smul_eq_mul]
        exact mul_pos (a_pos (P y) J2 i) (by norm_num)
    have okA : PL.M5.IsOm D' K j0 (rescale j0 s A) := by
      apply scaledOm (D := D') (g := K) (A := A) (j0 := j0) s1 (fun y => (Aw y).1)
      intro y j
      have diff : ∀ v, k j y (.inl v) - k j y (.inl (a j)) = s j • (D y j v - D y j (a j)) :=
        fun v => by rw [old,old,smul_sub]; abel
      obtain ⟨h0,h1,h2,h3⟩ := cols y j
      exact roofColumns (k j y) (.inl (a j)) (.inl (b j)) (.inl (c j)) (.inl (d j))
        (ce j y) (A j y) (s j) h0 (by rw [diff,h1]) (by rw [diff,h2]) (by rw [diff,h3])
    obtain ⟨⟨std',om'⟩,move',_⟩ := PL.M5.choices_continuous J2 j0 kc kf
    have standard := std' (lf φ α) D'.a D'.b D'.c' D'.d forms pos ok.cor
    obtain ⟨A',⟨o',_⟩,_⟩ := om' _ standard
    exact ⟨lf φ α,D'.a,D'.b,D'.c',D'.d,G,G',A',forms,pos,CG,o',
      (move' _ _ _ _ ok standard okA o').mp (interpolate NA s1)⟩
  refine ⟨U,inferInstance,L',K,kc,kf,dec,nullK,?_⟩
  rintro ⟨l',X'⟩
  have X := PL.M6.Tri.ext_forms (g := K) (l := lf φ α) J2 kc forms kf (fun j => ⟨Sum.inl (a j)⟩) pos X'
  refine ⟨l,?_⟩
  · refine chart_back J2 P lc gc hB (growStep S (Cn S) (PT4.Jl.cont_cls _) J J2 V U (lf φ α) (fun y j v => up 1 (D y j v)) (fun y j u => up 1 (k j y u)) X fun j => ?_)
    have sg : (fun y => sgm fun i => lf φ α i y) = fun _ => up 1 0 := by
      funext y
      have h1 : ∑ i, α i y = 1 := q_a1 (P y) J2
      have h2 : ∑ i, α i y • φ i y = 0 := q_az (P y) J2
      unfold sgm lf; simp only [up_smul]
      funext n; refine Fin.cases ?_ (fun n => ?_) n
      · rw [Finset.sum_apply]; show ∑ i, α i y * 1 = 1; simpa using h1
      · rw [Finset.sum_apply]; show ∑ i, (α i y • -φ i y) n = 0
        have := congrFun h2 n; rw [Finset.sum_apply] at this
        simpa [Finset.sum_neg_distrib] using this
    rw [sg]
    exact PT4.JqT.growOf S (V j) (U j) (φ j) (α j) (fun y v => D y j v) (fun y u => k j y u) (φc j) (αc j) (fun y => a_pos (P y) J2 j) (fun y v => D1 y j v) (fun y u => k1 j y u) (ks j)

private theorem iterateSteps {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) (J2 : 2 ≤ Fintype.card J) :
    ∀ (n : ℕ) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5),
    (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → (∀ j, Nat.card (Bad (L j)) ≤ n) →
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j (A : Ft (L' j)), A.1.ncard = 3) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g) := by
  classical
  intro n
  induction n with
  | zero =>
    intro V _ L g gc fac N h
    refine ⟨V,inferInstance,L,g,gc,fac,?_,N,id⟩
    intro j A
    by_contra q
    haveI : Nonempty (Bad (L j)) := ⟨⟨A,q⟩⟩
    exact (Nat.card_pos (α := Bad (L j))).not_ge (h j)
  | succ n ih =>
    intro V _ L g gc fac N h
    obtain ⟨U,iU,L',k,kc,kf,dec,kn,back⟩ := roundStep n j0 J2 gc fac N h
    obtain ⟨Y,iY,L'',r,rc,rf,rt,rn,prev⟩ := @ih U iU L' k kc kf kn dec
    exact ⟨Y,iY,L'',r,rc,rf,rt,rn,fun X => back (prev X)⟩

/-- **Step 10.b.** -/
theorem tri_short {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gc : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U : J → Type) (_ : ∀ j, Fintype (U j)) (L' : ∀ j, Set (Set (U j))) (k : S → ∀ j, U j → EV 5), (∀ j u, CV (Cn S) fun y => k y j u) ∧ (∀ y j, Fac3 (L' j) (k y j)) ∧ (∀ j (A : Ft (L' j)), A.1.ncard = 3) ∧ NullFrMN j0 L' k ∧
      ((∃ l', ExtM (Cn S) l' k) → ∃ l, ExtM (Cn S) l g) := by
  classical
  obtain ⟨n,h⟩ : ∃ n, ∀ j, Nat.card (Bad (L j)) ≤ n :=
    ⟨∑ i, Nat.card (Bad (L i)), fun j => Finset.single_le_sum
      (f := fun i => Nat.card (Bad (L i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)⟩
  exact iterateSteps j0 J2 n V L g gc fac N h

/-- **Step 10.b.** -/
theorem tri_enough_short (H : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → (∀ j (A : Ft (L j)), A.1.ncard = 3) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g) :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
      (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → ∃ l, ExtM (Cn S) l g := by
  intro S _ _ _ _ J _ j0 V _ L g J2 gc fac N
  obtain ⟨U,iU,L',k,kc,kf,kt,kn,back⟩ := tri_short j0 J2 gc fac N
  exact back (@H S _ _ _ _ J _ j0 U iU L' k J2 kc kf kt kn)

end
end MarkedFacetsShort.TriangularFaces
