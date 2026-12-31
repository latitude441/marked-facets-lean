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
Statement. A slab from D to D' is a 4-polytope with the two ends p_0 + D and p_1 + D'; D ~ D' says that there is one, with explicit coordinates and
one lattice over S. (a) If D ~ D', then AD + b ~ sAD' + b' for explicit A in GL_3, s > 0, b, b'. (b) If D ~ D', then D' ~ D. (c) If D ~ K and K ~ D',
then D ~ D', and the union of the two slabs, one after the other, is a slab from D to D' whose facets are those of the two slabs except the common
facet K.

Write points of the 5-dimensional space as α p_0 + β p_1 + x with x in the 3-dimensional space.

(a) Apply the linear bijection that sends x to Ax, p_0 to p_0 + b and p_1 to (p_1 + b')/s. The point p_1 + x' goes to (p_1 + s A x' + b')/s, a
positive multiple of a point of p_1 + (sAD' + b'). So the image is the slab wanted (`transport`).

(b) Exchange p_0 and p_1 (`exchange`).

(c) By (a) we may assume that the mean of the vertices of K is 0. Put the first slab at (p_0, p_1) and the second at (p_1, p_2), where p_0 + p_2 = N
p_1 with a number N that is still free. The two cones have the common facet over p_1 + K, and they lie on its two sides. Write a vertex of the second
slab that is not on K in the coordinates of the first: it is a N p_1 + v, where a > 0 is its coefficient at the far end p_2, and v does not depend on
N. A facet form φ of the first slab other than that of K has there the value a N φ(p_1) + φ(v). Here φ(p_1) > 0, because p_1, the mean of K, is a
relatively interior point of the common facet. So the value is A N + B with A > 0. The same holds with the two slabs exchanged. Take N = 1 + Σ (B/A)²,
the sum over all these tests (`chooseScale`). Then A N + B > 0 for all of them, and N is explicit.

The union is convex and is a polytope (`joinedPol`). The two forms that are left out, those of K in the two slabs, are opposite to each other. So a
point that satisfies all other inequalities satisfies one of the two, and is in one of the slabs. Conversely both slabs satisfy all retained
inequalities, by the choice of N. As the values are strictly positive at the vertices of the other slab, each retained facet keeps exactly its
vertices, and all vertices off K and on K stay. So the lattice does not depend on y. Finally p_1 = (p_0 + p_2)/N, so in the coordinates (p_0, p_2) all
points have non-negative coordinates, and the points where one of them is 0 are exactly those of the ends D and D'.

=== STATEMENTS
* rules_for_slabs_short : for a class F of functions on a non-empty S that is closed as the explicit functions are (`FunCls`), and bodies D, C, D'
  with coordinates in F: (a), (b), (c) as printed, and for (c) the second sentence: for every slab X from D to C and X' from C to D' there are a slab
  X2 from D to D' and for each y two linear bijections T_y, T'_y with which X2 is the union of the two (`IsUnion`), including the statement on the
  facets. This is the statement of the paper, for each such class of functions. No hypothesis is added.
-/

namespace MarkedFacetsShort.SlabRules
open Module Matrix PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls)
open PT4.Jl

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {S V V' K W W' U Φ Ψ : Type} {F : Set (S → ℝ)}
  {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}
  {X : S → W → EV 5} {X' : S → W' → EV 5}
  {i : V → W} {j : K → W} {i' : K → W'} {j' : V' → W'}

private theorem transport {Z : S → W → EV 5} (Q : IsSlab F D C X i j)
    (T : S → EV 5 ≃ₗ[ℝ] EV 5) (e : ∀ y w, Z y w = T y (X y w)) :
    (∀ y, PU6.HPoly (Z y)) ∧ (∀ y z A, Fc (Z y) A ↔ Fc (Z z) A) := by
  have h : ∀ y w, Z y w = (1 : ℝ) • T y (X y w) := by
    intro y w
    rw [one_smul, e]
  exact ⟨fun y => hp_equiv (T y) (fun _ => one_pos) (h y) (Q.cone y),
    fun y z A => (fc_equiv (T y) (fun _ => one_pos) (h y) A).trans
      ((Q.lat y z A).trans (fc_equiv (T z) (fun _ => one_pos) (h z) A).symm)⟩

private theorem exchange (Q : IsSlab F D C X i j) :
    IsSlab F C D (fun y w => swE (X y w)) j i := by
  obtain ⟨p, h⟩ := transport (Z := fun y w => swE (X y w)) Q (fun _ => swE) (fun _ _ => rfl)
  refine ⟨p, h, fun w => CV.up (Q.expl w 1) (CV.up (Q.expl w 0)
    (show CV F (fun y => xx (X y w)) from fun a => Q.expl w a.succ.succ)), fun y w => ⟨(Q.nn y w).2, (Q.nn y w).1⟩,
    Q.inj', Q.inj, Q.end1, Q.end0, ?_, ?_⟩
  · intro y v
    obtain ⟨c, hc, e⟩ := Q.ray1 y v
    exact ⟨c, hc, by rw [e, map_smul]; rfl⟩
  · intro y v
    obtain ⟨c, hc, e⟩ := Q.ray0 y v
    exact ⟨c, hc, by rw [e, map_smul]; rfl⟩

private theorem moveEnds [Fintype W] (hF : FunCls F) (Q : IsSlab F D C X i j)
    {A : S → Matrix (Fin 3) (Fin 3) ℝ} {s : S → ℝ} {b d : S → EV 3}
    (ar : ∀ i j, (fun y => A y i j) ∈ F) (ha : ∀ y, (A y).det ≠ 0)
    (sr : s ∈ F) (hs : ∀ y, 0 < s y) (br : CV F b) (dr : CV F d) :
    Rel F (fun y v => A y *ᵥ D y v + b y) (fun y v => s y • (A y *ᵥ C y v) + d y) := by
  let T := fun y => mvE (ha y) (inv_pos.2 (hs y)).ne' (b y) (d y)
  have hp := transport (Z := fun y w => T y (X y w)) Q T (fun _ _ => rfl)
  refine ⟨W, inferInstance, fun y w => T y (X y w), i, j, hp.1, hp.2, ?_,
    fun y w => ⟨(Q.nn y w).1, mul_nonneg (inv_pos.2 (hs y)).le (Q.nn y w).2⟩,
    Q.inj, Q.inj', ?_, Q.end1, ?_, ?_⟩
  · intro w
    obtain ⟨u,v,x⟩ := cv_cone Q.expl w
    have t := hF.mul _ (hF.inv _ sr (fun y => (hs y).ne')) _ v
    exact CV.up u (CV.up t (CV.add hF
      (CV.add hF (cv_mulVec hF ar x) (CV.smul hF u br)) (CV.smul hF t dr)))
  · intro y w
    change (s y)⁻¹ * X y w 1 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_pos.2 (hs y)).ne', Q.end0]
  · intro y v
    obtain ⟨c,hc,e⟩ := Q.ray0 y v
    refine ⟨c,hc,?_⟩
    rw [e, map_smul]
    apply congrArg (fun u : EV 5 => c • u)
    dsimp only [T]
    rw [mvE_ap]
    exact ext5 rfl (by simp) fun a => by simp
  · intro y v
    obtain ⟨c,hc,e⟩ := Q.ray1 y v
    refine ⟨c * (s y)⁻¹, mul_pos hc (inv_pos.2 (hs y)), ?_⟩
    rw [e, map_smul, mul_smul]
    apply congrArg (fun u : EV 5 => c • u)
    dsimp only [T]
    rw [mvE_ap]
    exact ext5 (by simp) (by simp) fun a => by simp [mul_add, inv_mul_cancel_left₀ (hs y).ne']

private theorem dot5 (p u : EV 5) :
    p ⬝ᵥ u = p 0 * u 0 + (p 1 * u 1 + xx p ⬝ᵥ xx u) := by
  conv_lhs => rw [← pt_eta p, ← pt_eta u]
  simp only [PaperM.pt, PT4.Jl.up_dot]

private theorem swapDot (p u : EV 5) : swE p ⬝ᵥ swE u = p ⬝ᵥ u := by
  rw [dot5, dot5 p u]
  change p 1 * u 1 + (p 0 * u 0 + xx p ⬝ᵥ xx u) = _
  ring

variable [Fintype V] [Fintype V'] [Fintype K] [Fintype W] [Fintype W']
  [Fintype U] [Fintype Φ] [Fintype Ψ]

-- Both inputs are read from the outer end towards the seam.
private structure Slice (F : Set (S → ℝ)) (D : S → V → EV 3) (C : S → K → EV 3)
    (X : S → W → EV 5) (i : V → W) (j : K → W)
    (x : S → W → EV 5) (l : S → Φ → EV 5) (Z : Φ → W → Prop) (f : Φ) : Prop where
  fam : Fam F x l Z
  unitForm : ∀ y, l y f = pt 1 0 0
  seam : ∀ w, Z f w ↔ w ∈ Set.range j
  outer : ∀ y v, x y (i v) = pt 1 0 (D y v)
  inner : ∀ y k, x y (j k) = pt 0 1 (C y k)
  ray : ∀ y w, x y w = (ht (X y w))⁻¹ • X y w
  nn : ∀ y w, 0 ≤ x y w 0 ∧ 0 ≤ x y w 1
  sum : ∀ y w, x y w 0 + x y w 1 = 1
  edge : ∀ y w, x y w 1 = 0 ↔ w ∈ Set.range i

private theorem readSlice [Nonempty S] (hF : FunCls F) (B : Body F D) (BC : Body F C)
    (Q : IsSlab F D C X i j) :
    ∃ (Φ : Type) (_ : Fintype Φ) (x : S → W → EV 5) (l : S → Φ → EV 5)
      (Z : Φ → W → Prop) (f : Φ), Slice F D C X i j x l Z f := by
  obtain ⟨Φ, _, m, Z, f₀, f, R⟩ := Q.slabD hF B BC
  let x := fun y w => JJ.symm (PaperM.nr (X y w))
  let L := fun p : EV 5 => pt (p 1) (p 0 + p 1) (xx p)
  have dual : ∀ p u, L p ⬝ᵥ JJ.symm u = p ⬝ᵥ u := by
    intro p u
    rw [dot5, dot5 p u, JJ_symm]
    simp only [L, pt0, pt1, ptx]
    ring
  have ray : ∀ y w, x y w = (ht (X y w))⁻¹ • X y w := by
    intro y w
    simp only [x, PaperM.nr, map_smul, LinearEquiv.symm_apply_apply]
  have ip := fun y w => inv_pos.mpr (Q.ht_pos y w)
  refine ⟨Φ, inferInstance, x, fun y g => L (m y g), Z, f,
    ⟨fun y => pol_lin (R.fam.pol y) JJ.symm L dual, ?_, ?_, ?_⟩, ?_,
    fun w => (R.z1 w).trans rsy.symm, ?_, ?_, ray, ?_, ?_, ?_⟩
  · intro y g w
    dsimp only [x]
    rw [dual]
    exact R.fam.tab y g w
  · intro w
    obtain ⟨a,b,c⟩ := cv_cone R.fam.xr w
    exact CV.up (cls_sub hF b a) (CV.up a c)
  · intro g
    obtain ⟨a,b,c⟩ := cv_cone R.fam.lr g
    exact CV.up b (CV.up (hF.add _ a _ b) c)
  · intro y
    rw [R.l1]
    change pt 1 (-1 + 1) (0 : EV 3) = _
    rw [neg_add_cancel]
  · intro y v
    dsimp only [x]
    rw [R.x0, JJ_symm]
    change pt (1 - 0) 0 (D y v) = _
    rw [sub_zero]
  · intro y k
    dsimp only [x]
    rw [R.x1, h1_hat, JJ_symm]
    change pt (1 - 1) 1 (C y k) = _
    rw [sub_self]
  · intro y w
    rw [ray]
    exact ⟨mul_nonneg (ip y w).le (Q.nn y w).1, mul_nonneg (ip y w).le (Q.nn y w).2⟩
  · intro y w
    rw [ray, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
    exact inv_mul_cancel₀ (Q.ht_pos y w).ne'
  · intro y w
    rw [ray, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (ip y w).ne', Q.end0]

private def mean (C : K → EV 3) : EV 3 := (Fintype.card K : ℝ)⁻¹ • ∑ k, C k

private theorem cardPos (K : Type) [Fintype K] [Nonempty K] : 0 < (Fintype.card K : ℝ) :=
  by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)

private theorem meanCV [Nonempty K] (hF : FunCls F) (BC : Body F C) :
    CV F (fun y => mean (C y)) := by
  have h : (fun _ : S => (Fintype.card K : ℝ)) ∈ F := by
    simpa using cls_sum hF Finset.univ (fun _ : K => fun _ : S => (1 : ℝ))
      (fun _ _ => cls_one hF)
  exact CV.smul hF (hF.inv _ h (fun _ => (cardPos K).ne')) (CV.sum hF BC.expl)

variable {x : S → W → EV 5} {l : S → Φ → EV 5} {Z : Φ → W → Prop} {f : Φ}
  {x' : S → W' → EV 5} {m : S → Ψ → EV 5} {Z' : Ψ → W' → Prop} {g : Ψ}

private theorem centerPos [Nonempty K] (P : Slice F D C X i j x l Z f)
    (y : S) (r : Φ) (hr : r ≠ f) : 0 < l y r ⬝ᵥ pt 0 1 (mean (C y)) := by
  have h : pt 0 1 (mean (C y)) = (Fintype.card K : ℝ)⁻¹ • ∑ k, x y (j k) := by
    simp only [P.inner]
    refine ext5 ?_ ?_ fun a => ?_
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply, (cardPos K).ne']
    · change mean (C y) a = (Fintype.card K : ℝ)⁻¹ *
        (∑ k, pt 0 1 (C y k)) a.succ.succ
      simp only [mean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rfl
  rw [h, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  refine mul_pos (inv_pos.2 (cardPos K)) (Finset.sum_pos'
    (fun k _ => (P.fam.pol y).nn r (j k)) ?_)
  by_contra hnone
  apply hr
  apply sub_eq (P.fam.pol y)
  intro w hw
  obtain ⟨k,rfl⟩ := (P.seam w).mp ((P.fam.tab y f w).mp hw)
  exact le_antisymm (le_of_not_gt (fun hp => hnone ⟨k, Finset.mem_univ k, hp⟩))
    ((P.fam.pol y).nn _ _)

private theorem farPos (P : Slice F D C X i j x l Z f)
    (y : S) (w : W) (h : ¬ Z f w) : 0 < x y w 0 := by
  have e := pol_pos (P.fam.pol y) (f := f) (v := w) fun q => h ((P.fam.tab y f w).mp q)
  rw [P.unitForm, dot5] at e
  simpa using e

private theorem chooseScale {I : Type} [Fintype I] (hF : FunCls F)
    (A B : I → S → ℝ) (ar : ∀ i, A i ∈ F) (br : ∀ i, B i ∈ F)
    (pos : ∀ i y, 0 < A i y) :
    ∃ N ∈ F, (∀ y : S, 0 < N y) ∧ ∀ i y, 0 < B i y + N y * A i y := by
  let t := fun i y => B i y * (A i y)⁻¹
  have tr : ∀ i, t i ∈ F := fun i =>
    hF.mul _ (br i) _ (hF.inv _ (ar i) fun y => (pos i y).ne')
  let N := fun y => 1 + ∑ i, t i y * t i y
  refine ⟨N, hF.add _ (cls_one hF) _ (cls_sum hF Finset.univ
    (fun i y => t i y * t i y) (fun i _ => hF.mul _ (tr i) _ (tr i))), ?_, ?_⟩
  · intro y
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · intro i y
    have bound : t i y * t i y ≤ ∑ j, t j y * t j y :=
      Finset.single_le_sum (f := fun j => t j y * t j y)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h : 0 < t i y + N y := by
      unfold N
      nlinarith [sq_nonneg (t i y + 1/2)]
    have e : t i y * A i y = B i y := by
      dsimp only [t]
      rw [inv_mul_cancel_right₀ (pos i y).ne']
    have p := mul_pos h (pos i y)
    rwa [add_mul, e] at p

private def slope (c : EV 3) (p u : EV 5) := u 0 * (p ⬝ᵥ pt 0 1 c)
private def offset (p u : EV 5) := p ⬝ᵥ pt (-(u 0)) (u 1) (xx u)

private theorem slopeCV (hF : FunCls F) {c : S → EV 3} {p u : S → EV 5}
    (hc : CV F c) (hp : CV F p) (hu : CV F u) :
    (fun y => slope (c y) (p y) (u y)) ∈ F :=
  hF.mul _ (hu 0) _ (hp.dot hF (CV.up (cls_zero hF) (CV.up (cls_one hF) hc)))

private theorem offsetCV (hF : FunCls F) {p u : S → EV 5} (hp : CV F p) (hu : CV F u) :
    (fun y => offset (p y) (u y)) ∈ F :=
  hp.dot hF (CV.up (cls_neg hF (hu 0)) (CV.up (hu 1)
    (show CV F (fun y => xx (u y)) from fun a => hu a.succ.succ)))

-- Work directly in the final outer coordinates. The middle vector is (1/N,1/N,0).
private def placeLin (q : ℝ) (c : EV 3) : EV 5 →ₗ[ℝ] EV 5 where
  toFun u := pt (u 0 + q * u 1) (q * u 1) (xx u - u 1 • c)
  map_add' u v := ext5 (by simp; ring) (by simp; ring) fun a => by simp; ring
  map_smul' t u := ext5 (by simp; ring) (by simp; ring) fun a => by simp; ring

private def place (N : ℝ) (hn : 0 < N) (c : EV 3) : EV 5 ≃ₗ[ℝ] EV 5 :=
  LinearEquiv.ofInjectiveEndo (placeLin N⁻¹ c) (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h : N⁻¹ * u 1 = 0 := congrFun hu 1
    have a : u 0 + N⁻¹ * u 1 = 0 := congrFun hu 0
    have b := (mul_eq_zero.mp h).resolve_left (inv_pos.mpr hn).ne'
    have r : xx u - u 1 • c = 0 := congrArg xx hu
    rw [h, add_zero] at a
    rw [b, zero_smul, sub_zero] at r
    exact ext5 a b (fun i => congrFun r i))

private theorem place_eq {N : ℝ} (hn : 0 < N) (c : EV 3) (u : EV 5) :
    place N hn c u = pt (u 0 + N⁻¹ * u 1) (N⁻¹ * u 1) (xx u - u 1 • c) := rfl

private def form (N : ℝ) (c : EV 3) (p : EV 5) :=
  pt (p 0) (N * (p 1 + xx p ⬝ᵥ c) - p 0) (xx p)

private theorem ownDot {N : ℝ} (hn : 0 < N) (c : EV 3) (p u : EV 5) :
    form N c p ⬝ᵥ place N hn c u = p ⬝ᵥ u := by
  rw [dot5, dot5 p u, place_eq]
  simp only [form, pt0, pt1, ptx, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination (p 1 + xx p ⬝ᵥ c) * u 1 * (mul_inv_cancel₀ hn.ne')

private theorem crossDot {N : ℝ} (hn : 0 < N) (c : EV 3) (p u : EV 5) :
    form N c p ⬝ᵥ swE (place N hn c u) = offset p u + N * slope c p u := by
  have e : swE (place N hn c u) =
      place N hn c (pt (-(u 0)) (u 1) (xx u) + (N * u 0) • pt 0 1 c) := by
    rw [place_eq, place_eq]
    change pt (N⁻¹ * u 1) (u 0 + N⁻¹ * u 1) (xx u - u 1 • c) = _
    refine ext5 ?_ ?_ fun a => ?_
    · simp only [pt0, pt1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(u 0) * (inv_mul_cancel₀ hn.ne')
    · simp only [pt0, pt1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(u 0) * (inv_mul_cancel₀ hn.ne')
    · simp only [ptx, xx_add, xx_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        pt1, smul_eq_mul]
      ring
  rw [e, ownDot, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]
  rfl

private theorem scaleFor [Nonempty K] (hF : FunCls F) (BC : Body F C)
    (P : Slice F D C X i j x l Z f)
    (R : Slice F D' C (fun y w => swE (X' y w)) j' i' x' m Z' g) :
    ∃ N ∈ F, ∃ hn : ∀ y : S, 0 < N y,
      (∀ y r, r ≠ f → ∀ w, ¬ Z' g w →
        0 < form (N y) (mean (C y)) (l y r) ⬝ᵥ swE (place (N y) (hn y) (mean (C y)) (x' y w))) ∧
      (∀ y r, r ≠ g → ∀ w, ¬ Z f w →
        0 < swE (form (N y) (mean (C y)) (m y r)) ⬝ᵥ place (N y) (hn y) (mean (C y)) (x y w)) := by
  classical
  let I := ({r : Φ // r ≠ f} × {w // ¬ Z' g w}) ⊕ ({r : Ψ // r ≠ g} × {w // ¬ Z f w})
  let p : I → S → EV 5 := Sum.elim (fun t y => l y t.1.1) (fun t y => m y t.1.1)
  let u : I → S → EV 5 := Sum.elim (fun t y => x' y t.2.1) (fun t y => x y t.2.1)
  have hp : ∀ t, CV F (p t) := by
    rintro (t|t)
    · exact P.fam.lr t.1.1
    · exact R.fam.lr t.1.1
  have hu : ∀ t, CV F (u t) := by
    rintro (t|t)
    · exact R.fam.xr t.2.1
    · exact P.fam.xr t.2.1
  obtain ⟨N,hr,hn,tests⟩ := chooseScale (I := I) hF
    (fun t y => slope (mean (C y)) (p t y) (u t y)) (fun t y => offset (p t y) (u t y))
    (fun t => slopeCV hF (meanCV hF BC) (hp t) (hu t))
    (fun t => offsetCV hF (hp t) (hu t)) (by
      rintro (t|t) y
      · exact mul_pos (farPos R y _ t.2.2) (centerPos P y _ t.1.2)
      · exact mul_pos (farPos P y _ t.2.2) (centerPos R y _ t.1.2))
  refine ⟨N,hr,hn,?_,?_⟩
  · intro y r hr w hw
    rw [crossDot]
    exact tests (.inl (⟨r,hr⟩,⟨w,hw⟩)) y
  · intro y r hr w hw
    have flip : ∀ a b, swE a ⬝ᵥ b = a ⬝ᵥ swE b := by
      intro a b
      have e : swE (swE b) = b := pt_eta b
      simpa only [e] using swapDot a (swE b)
    rw [flip, crossDot]
    exact tests (.inr (⟨r,hr⟩,⟨w,hw⟩)) y

-- Identify precisely the two copies of each name on the seam.
private theorem identify (hj : Function.Injective j) (hi : Function.Injective i')
    {u : S → W → EV 5} {v : S → W' → EV 5}
    (e : ∀ y k, u y (j k) = v y (i' k)) :
    ∃ (U : Type) (_ : Fintype U) (Y : S → U → EV 5) (a : W → U) (b : W' → U),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ z, z ∈ Set.range a ∨ z ∈ Set.range b) ∧
      (∀ w w', a w = b w' ↔ ∃ k, w = j k ∧ w' = i' k) ∧
      (∀ y w, Y y (a w) = u y w) ∧ (∀ y w, Y y (b w) = v y w) := by
  classical
  let H := {w // w ∉ Set.range i'}
  let b : W' → W ⊕ H := fun w =>
    if h : ∃ k, i' k = w then .inl (j h.choose) else .inr ⟨w,h⟩
  have onK : ∀ k, b (i' k) = .inl (j k) := by
    intro k
    have h : ∃ r, i' r = i' k := ⟨k,rfl⟩
    dsimp only [b]
    rw [dite_eq_left h, hi h.choose_spec]
  have offK : ∀ w (h : w ∉ Set.range i'), b w = .inr ⟨w,h⟩ := by
    intro w h
    change ¬ ∃ k, i' k = w at h
    dsimp only [b]
    rw [dite_eq_right h]
  have meet : ∀ w w', Sum.inl w = b w' ↔ ∃ k, w = j k ∧ w' = i' k := by
    intro w w'
    constructor
    · intro h
      by_cases q : w' ∈ Set.range i'
      · obtain ⟨k,rfl⟩ := q
        rw [onK] at h
        exact ⟨k,Sum.inl.inj h,rfl⟩
      · rw [offK _ q] at h
        cases h
    · rintro ⟨k,rfl,rfl⟩
      exact (onK k).symm
  refine ⟨W ⊕ H, inferInstance, fun y => Sum.elim (u y) (fun w => v y w.1),
    Sum.inl, b, Sum.inl_injective, ?_, ?_, meet, fun _ _ => rfl, ?_⟩
  · intro w z h
    by_cases q : w ∈ Set.range i'
    · obtain ⟨k,rfl⟩ := q
      rw [onK] at h
      obtain ⟨r,hr,rfl⟩ := (meet _ _).mp h
      rw [hj hr]
    · by_cases t : z ∈ Set.range i'
      · obtain ⟨k,rfl⟩ := t
        rw [offK _ q,onK] at h
        cases h
      · rw [offK _ q,offK _ t] at h
        exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro (w|w)
    · exact .inl ⟨w,rfl⟩
    · exact .inr ⟨w.1,offK w.1 w.2⟩
  · intro y w
    by_cases q : w ∈ Set.range i'
    · obtain ⟨k,rfl⟩ := q
      rw [onK]
      exact e y k
    · rw [offK _ q]
      rfl

section cones
variable {u : W → EV 5} {v : W' → EV 5} {L : Φ → EV 5} {M : Ψ → EV 5}
    {Y : U → EV 5} {a : W → U} {b : W' → U}

-- A change of names preserving every generator preserves cone membership.
private theorem coneAlong (u : W → EV 5) (Y : U → EV 5)
    (a : W → U) (ha : ∀ w, Y (a w) = u w) : cn u ⊆ cn Y := by
  rintro p ⟨c,hc,rfl⟩
  refine Finset.sum_induction _ (· ∈ cn Y) (fun _ _ => cn_add) (cn_zero Y) ?_
  intro w _
  rw [← ha w]
  exact cn_smul (hc w) (cn_gen Y (a w))

private theorem tightCone (P : Pol u L)
    (z : ∀ w, L f ⬝ᵥ u w = 0 ↔ w ∈ Set.range j)
    {p : EV 5} (hp : p ∈ cn u) (h : L f ⬝ᵥ p = 0) : p ∈ cn (fun k => u (j k)) := by
  obtain ⟨c,hc,rfl⟩ := hp
  rw [dotProduct_sum] at h
  have nn : ∀ w ∈ Finset.univ, 0 ≤ L f ⬝ᵥ c w • u w := by
    intro w _
    rw [dotProduct_smul]
    exact mul_nonneg (hc w) (P.nn f w)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nn).mp h
  refine Finset.sum_induction _ (· ∈ cn (fun k => u (j k)))
    (fun _ _ => cn_add) (cn_zero _) fun w _ => ?_
  by_cases h0 : c w = 0
  · rw [h0, zero_smul]
    exact cn_zero _
  have he := hz w (Finset.mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at he
  obtain ⟨k,hk⟩ := (z w).mp ((mul_eq_zero.mp he).resolve_left h0)
  exact cn_smul (hc w) (by rw [← hk]; exact cn_gen (fun k => u (j k)) k)

private theorem retained (P : Pol u L)
    (ha : ∀ w, Y (a w) = u w) (hb : ∀ w, Y (b w) = v w)
    (sur : ∀ z, z ∈ Set.range a ∨ z ∈ Set.range b)
    (shared : ∀ w, M g ⬝ᵥ v w = 0 → ∃ t, a t = b w)
    (s : ∀ r, r ≠ f → ∀ w, M g ⬝ᵥ v w ≠ 0 → 0 < L r ⬝ᵥ v w)
    (r : {r // r ≠ f}) :
    (∀ z, 0 ≤ L r.val ⬝ᵥ Y z) ∧
    {z | L r.val ⬝ᵥ Y z = 0} = a '' {w | L r.val ⬝ᵥ u w = 0} := by
  have alt : ∀ z, z ∈ Set.range a ∨ 0 < L r.val ⬝ᵥ Y z := by
    intro z
    rcases sur z with h | ⟨w,rfl⟩
    · exact .inl h
    · by_cases h : M g ⬝ᵥ v w = 0
      · exact .inl (shared w h)
      · exact .inr (by rw [hb]; exact s _ r.property w h)
  constructor
  · intro z
    rcases alt z with ⟨w,rfl⟩ | h
    · rw [ha]
      exact P.nn _ _
    · exact h.le
  · ext z
    constructor
    · intro h
      obtain ⟨w,rfl⟩ := (alt z).resolve_right (fun q => q.ne' h)
      exact ⟨w,by change L r.val ⬝ᵥ u w = 0; rw [← ha]; exact h,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      change L r.val ⬝ᵥ Y (a w) = 0
      rw [ha]
      exact hw

-- A retained tight form exists on the other side at each shared vertex.
-- The local one-sided vertex lemma applied to y and -y restores the
-- dropped equation in the kernel of the tight forms.
private theorem joinedPol (P : Pol u L) (R : Pol v M)
    (opp : M g = -((1 : ℝ) • L f))
    (z : ∀ w, L f ⬝ᵥ u w = 0 ↔ w ∈ Set.range j)
    (z' : ∀ w, M g ⬝ᵥ v w = 0 ↔ w ∈ Set.range i')
    (ha : ∀ w, Y (a w) = u w) (hb : ∀ w, Y (b w) = v w)
    (sur : ∀ t, t ∈ Set.range a ∨ t ∈ Set.range b)
    (eq : ∀ k, a (j k) = b (i' k))
    (pos : ∃ p : EV 5, ∀ t, 0 < p ⬝ᵥ Y t)
    (s : ∀ r, r ≠ f → ∀ w, M g ⬝ᵥ v w ≠ 0 → 0 < L r ⬝ᵥ v w)
    (s' : ∀ r, r ≠ g → ∀ w, L f ⬝ᵥ u w ≠ 0 → 0 < M r ⬝ᵥ u w)
    [Fintype {r // r ≠ f}] [Fintype {r // r ≠ g}] :
    Pol Y (gl L M f g) ∧ cn Y = cn u ∪ cn v ∧
    cn u ∩ cn v = cn (fun k => u (j k)) ∧
    (∀ r : {r // r ≠ f}, {t | L r.val ⬝ᵥ Y t = 0} = a '' {w | L r.val ⬝ᵥ u w = 0}) ∧
    (∀ r : {r // r ≠ g}, {t | M r.val ⬝ᵥ Y t = 0} = b '' {w | M r.val ⬝ᵥ v w = 0}) := by
  have flip : ∀ p, M g ⬝ᵥ p = -(L f ⬝ᵥ p) := by
    intro p
    rw [opp,one_smul,neg_dotProduct]
  have mid : ∀ k, u (j k) = v (i' k) := fun k => by rw [← ha,eq,hb]
  have ka : ∀ w, L f ⬝ᵥ u w = 0 → ∃ t, b t = a w := by
    intro w h
    obtain ⟨k,rfl⟩ := (z w).mp h
    exact ⟨i' k,(eq k).symm⟩
  have kb : ∀ w, M g ⬝ᵥ v w = 0 → ∃ t, a t = b w := by
    intro w h
    obtain ⟨k,rfl⟩ := (z' w).mp h
    exact ⟨j k,eq k⟩
  have left := retained P ha hb sur kb s
  have right := retained R hb ha (fun t => or_comm.mp (sur t)) ka s'
  have ca := coneAlong u Y a ha
  have cb := coneAlong v Y b hb
  have splitCone : ∀ p, (∀ r, 0 ≤ gl L M f g r ⬝ᵥ p) → p ∈ cn u ∪ cn v := by
    intro p hp
    rcases le_total 0 (L f ⬝ᵥ p) with h|h
    · refine .inl ((cn_mem P p).mpr fun r => ?_)
      by_cases e : r = f
      · rwa [e]
      · exact hp (.inl ⟨r,e⟩)
    · refine .inr ((cn_mem R p).mpr fun r => ?_)
      by_cases e : r = g
      · rw [e,flip]
        exact neg_nonneg.mpr h
      · exact hp (.inr ⟨r,e⟩)
  have nn : ∀ r t, 0 ≤ gl L M f g r ⬝ᵥ Y t := by
    rintro (r|r)
    · exact (left r).1
    · exact (right r).1
  have uni : cn Y = cn u ∪ cn v := by
    refine Set.Subset.antisymm ?_ (Set.union_subset ca cb)
    rintro p ⟨c,hc,hp⟩
    apply splitCone p
    intro r
    rw [hp,dotProduct_sum]
    exact Finset.sum_nonneg fun t _ => by rw [dotProduct_smul]; exact mul_nonneg (hc t) (nn r t)
  have inter : cn u ∩ cn v = cn (fun k => u (j k)) := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter
      (coneAlong (fun k => u (j k)) u j (fun _ => rfl))
      (coneAlong (fun k => u (j k)) v i' (fun k => (mid k).symm)))
    rintro p ⟨hu,hv⟩
    have h := (cn_mem R p).mp hv g
    rw [flip] at h
    exact tightCone P z hu (le_antisymm (neg_nonneg.mp h) ((cn_mem P p).mp hu f))
  refine ⟨⟨nn,pos,?_,?_,?_,?_,?_,fun p hp => (Set.union_subset ca cb) (splitCone p hp)⟩,
    uni,inter,fun r => (left r).2,fun r => (right r).2⟩
  · rintro (r|r)
    · obtain ⟨w,h⟩ := P.nz r.val
      exact ⟨a w,by rw [ha]; exact h⟩
    · obtain ⟨w,h⟩ := R.nz r.val
      exact ⟨b w,by rw [hb]; exact h⟩
  · intro t p hp
    by_cases ht : t ∈ Set.range a
    · obtain ⟨w,rfl⟩ := ht
      rw [ha] at hp ⊢
      have hl : ∀ r, r ≠ f → L r ⬝ᵥ u w = 0 → L r ⬝ᵥ p = 0 :=
        fun r h => hp (.inl ⟨r,h⟩)
      have hr : ∀ r, r ≠ g → M r ⬝ᵥ u w = 0 → M r ⬝ᵥ p = 0 :=
        fun r h => hp (.inr ⟨r,h⟩)
      apply P.kv w p
      intro r h
      by_cases e : r = f
      · subst r
        have k1 : ∀ d, L f ⬝ᵥ u d = 0 → ∃ w' c, 0 < (c : ℝ) ∧
            M g ⬝ᵥ v w' = 0 ∧ u d = c • v w' := by
          intro d hd
          obtain ⟨k,rfl⟩ := (z d).mp hd
          exact ⟨i' k,1,one_pos,(z' _).mpr ⟨k,rfl⟩,by rw [one_smul,mid]⟩
        have k2 : ∀ d, M g ⬝ᵥ v d = 0 → ∃ w' c, 0 < (c : ℝ) ∧
            L f ⬝ᵥ u w' = 0 ∧ v d = c • u w' := by
          intro d hd
          obtain ⟨k,rfl⟩ := (z' d).mp hd
          exact ⟨j k,1,one_pos,(z _).mpr ⟨k,rfl⟩,by rw [one_smul,mid]⟩
        have other : ∃ d, d ≠ g ∧ M d ⬝ᵥ u w = 0 := by
          obtain ⟨k,hk⟩ := (z w).mp h
          obtain ⟨d,hd,hd'⟩ := vtx_rdg R g (by norm_num) ((z' (i' k)).mpr ⟨k,rfl⟩)
          exact ⟨d,hd.1,by rw [← hk,mid]; exact hd'⟩
        have h₁ := gl_kv P R one_pos opp k1 k2 s s' h hl hr other
        have h₂ := gl_kv P R one_pos opp k1 k2 s s' h (y := -p)
          (fun d hd q => by rw [dotProduct_neg,hl d hd q,neg_zero])
          (fun d hd q => by rw [dotProduct_neg,hr d hd q,neg_zero]) other
        rw [dotProduct_neg] at h₂
        linarith
      · exact hl r e h
    · obtain ⟨w,rfl⟩ := (sur t).resolve_left ht
      rw [hb] at hp ⊢
      apply R.kv w p
      intro r h
      exact hp (.inr ⟨r,fun e => ht (kb w (e ▸ h))⟩) h
  · rintro (r|r) p hp
    · refine P.kf r.val p ?_
      intro w hw
      rw [← ha] at hw ⊢
      exact hp (a w) hw
    · refine R.kf r.val p ?_
      intro w hw
      rw [← hb] at hw ⊢
      exact hp (b w) hw
  · obtain ⟨q,hq⟩ := pos
    have cross : ∀ w w' (c : ℝ), Y (b w') = c • Y (a w) → b w' = a w := by
      intro w w' c e
      have hc := hq (b w')
      rw [e,dotProduct_smul,smul_eq_mul] at hc
      have hc' := (mul_pos_iff_of_pos_right (hq (a w))).mp hc
      rw [ha,hb] at e
      have h := R.nn g w'
      rw [flip,e,dotProduct_smul,smul_eq_mul] at h
      have h0 := le_antisymm (neg_nonneg.mp h) (mul_nonneg hc'.le (P.nn f w))
      obtain ⟨k,hk⟩ := (z w).mp ((mul_eq_zero.mp h0).resolve_left hc'.ne')
      rw [← hk,mid] at e
      rw [R.iv (i' k) w' c e,← hk,eq]
    intro t t' c e
    rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩ <;> rcases sur t' with ⟨d,rfl⟩|⟨d,rfl⟩
    · rw [ha,ha] at e
      exact congrArg a (P.iv w d c e)
    · exact cross w d c e
    · have hc : c ≠ 0 := by
        intro h
        have := hq (a d)
        rw [e,h,zero_smul,dotProduct_zero] at this
        exact (lt_irrefl _ this)
      exact (cross d w c⁻¹ (by rw [e,smul_smul,inv_mul_cancel₀ hc,one_smul])).symm
    · rw [hb,hb] at e
      exact congrArg b (R.iv w d c e)
  · have sep : ∀ r : {r // r ≠ f}, ∀ d : {d // d ≠ g}, ∀ c : ℝ,
        M d.val ≠ c • L r.val := by
      intro r d c e
      have hc : c ≠ 0 := by
        intro h
        obtain ⟨w,hw⟩ := R.nz d.val
        rw [e,h,zero_smul,zero_dotProduct] at hw
        exact lt_irrefl _ hw
      apply d.property
      symm
      apply sub_eq R
      intro w hw
      by_contra h
      rw [e,smul_dotProduct,smul_eq_mul] at hw
      exact (mul_ne_zero hc (s _ r.property w h).ne') hw
    rintro (r|r) (d|d) c e
    · exact congrArg Sum.inl (Subtype.ext (P.jf r.val d.val c e))
    · exact (sep r d c e).elim
    · change L d.val = c • M r.val at e
      have hc : c ≠ 0 := by
        intro h
        obtain ⟨w,hw⟩ := P.nz d.val
        rw [e,h,zero_smul,zero_dotProduct] at hw
        exact lt_irrefl _ hw
      exact (sep d r c⁻¹ (by rw [e,smul_smul,inv_mul_cancel₀ hc,one_smul])).elim
    · exact congrArg Sum.inr (Subtype.ext (R.jf r.val d.val c e))

end cones

private theorem oldFacets {u : W → EV 5} {L : Φ → EV 5} {a : W → U}
    {A : W → EV 5} {T : EV 5 ≃ₗ[ℝ] EV 5} {c : W → ℝ}
    (P : Pol u L) (hc : ∀ w, 0 < c w) (e : ∀ w, u w = c w • T (A w))
    (z : ∀ w, L f ⬝ᵥ u w = 0 ↔ w ∈ Set.range j)
    (B : Set U) :
    (∃ r : {r // r ≠ f}, B = a '' {w | L r.val ⬝ᵥ u w = 0}) ↔
      ∃ H, IsFct A H ∧ H ≠ Set.range j ∧ B = a '' H := by
  have eq : {w | L f ⬝ᵥ u w = 0} = Set.range j := Set.ext z
  have facets : ∀ H, IsFct A H ↔ ∃ r, H = {w | L r ⬝ᵥ u w = 0} :=
    fun H => (fct_equiv T hc e H).symm.trans (fct_tab P H)
  constructor
  · rintro ⟨r,h⟩
    refine ⟨{w | L r.val ⬝ᵥ u w = 0},(facets _).mpr ⟨r.val,rfl⟩,?_,h⟩
    intro he
    apply r.property
    apply sub_eq P
    intro w hw
    exact (show w ∈ {w | L r.val ⬝ᵥ u w = 0} from by rw [he]; exact (z w).mp hw)
  · rintro ⟨H,hH,hne,hB⟩
    obtain ⟨r,rfl⟩ := (facets _).mp hH
    exact ⟨⟨r,fun h => hne (by rw [h,eq])⟩,hB⟩

private theorem placeCV (hF : FunCls F) {N : S → ℝ} (hr : N ∈ F) (hn : ∀ y, 0 < N y)
    {c : S → EV 3} (hc : CV F c) {u : S → EV 5} (hu : CV F u) :
    CV F (fun y => place (N y) (hn y) (c y) (u y)) := by
  have b := hF.mul _ (hF.inv _ hr (fun y => (hn y).ne')) _ (hu 1)
  have a : CV F (fun y => xx (u y)) := fun t => hu t.succ.succ
  exact CV.up (hF.add _ (hu 0) _ b) (CV.up b (CV.sub hF a (CV.smul hF (hu 1) hc)))

private theorem outside (P : Slice F D C X i j x l Z f) (y : S) {N : ℝ}
    (hn : 0 < N) (c : EV 3) (w : W) :
    0 < place N hn c (x y w) 0 ∧ 0 ≤ place N hn c (x y w) 1 ∧
    (place N hn c (x y w) 1 = 0 ↔ w ∈ Set.range i) := by
  rw [place_eq, pt0, pt1]
  obtain ⟨h,k⟩ := P.nn y w
  have hp := inv_pos.mpr hn
  refine ⟨?_,mul_nonneg hp.le k,by rw [mul_eq_zero,or_iff_right hp.ne',P.edge]⟩
  rcases k.eq_or_lt with e|e
  · rw [← e,mul_zero,add_zero]
    linarith [P.sum y w]
  · exact add_pos_of_nonneg_of_pos h (mul_pos hp e)

private theorem construct [Nonempty S] (hF : FunCls F) (B : Body F D)
    (BC : Body F C) (B' : Body F D') (Q : IsSlab F D C X i j) (Q' : IsSlab F C D' X' i' j') :
    ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
      IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) := by
  classical
  let y₀ := Classical.arbitrary S
  have : Nonempty K := poly_ne (BC.poly y₀)
  obtain ⟨Φ,_,x,l,Z,f,P⟩ := readSlice hF B BC Q
  obtain ⟨Ψ,_,x',m,Z',g,R⟩ := readSlice hF B' BC (exchange Q')
  obtain ⟨N,hr,hn,test,test'⟩ := scaleFor hF BC P R
  let c := fun y => mean (C y)
  let T := fun y => place (N y) (hn y) (c y)
  let T' := fun y => (swE.trans (T y)).trans swE
  let u := fun y w => T y (x y w)
  let v := fun y w => swE (T y (x' y w))
  let L := fun y r => form (N y) (c y) (l y r)
  let M := fun y r => swE (form (N y) (c y) (m y r))
  have seam : ∀ y k, u y (j k) = v y (i' k) := by
    intro y k
    dsimp only [u,v,T]
    rw [P.inner,R.inner,place_eq,pt0,zero_add]
    rfl
  obtain ⟨U,_,Y,a,b,ia,ib,sur,meet,ha,hb⟩ :=
    identify (u := u) (v := v) Q.inj' Q'.inj seam
  have : Nonempty U := ⟨a (j (Classical.arbitrary K))⟩
  have eq := fun k => (meet (j k) (i' k)).mpr ⟨k,rfl,rfl⟩
  have pol : ∀ y, Pol (u y) (L y) := fun y =>
    pol_lin (P.fam.pol y) (T y) (form (N y) (c y)) (ownDot (hn y) (c y))
  have pol' : ∀ y, Pol (v y) (M y) := fun y =>
    pol_lin (R.fam.pol y) ((T y).trans swE)
      (fun p => swE (form (N y) (c y) p)) (fun p t =>
        (swapDot (form (N y) (c y) p) (T y t)).trans (ownDot (hn y) (c y) p t))
  have tab : ∀ y r w, L y r ⬝ᵥ u y w = 0 ↔ Z r w := by
    intro y r w
    dsimp only [L,u,T]
    rw [ownDot]
    exact P.fam.tab y r w
  have tab' : ∀ y r w, M y r ⬝ᵥ v y w = 0 ↔ Z' r w := by
    intro y r w
    dsimp only [M,v,T]
    rw [swapDot,ownDot]
    exact R.fam.tab y r w
  have z := fun y w => (tab y f w).trans (P.seam w)
  have z' := fun y w => (tab' y g w).trans (R.seam w)
  have opp : ∀ y, M y g = -((1 : ℝ) • L y f) := by
    intro y
    dsimp only [M,L]
    rw [R.unitForm,P.unitForm,one_smul]
    have e : form (N y) (c y) (pt 1 0 0) = pt 1 (-1) 0 := by simp [form]
    rw [e]
    change pt (-1) 1 0 = -pt 1 (-1) 0
    rw [← neg_one_smul ℝ (pt 1 (-1) 0)]
    exact ext5 (by simp) (by simp) fun t => by simp only [xx_smul, ptx, smul_zero]
  have ua : ∀ y w, 0 < u y w 0 ∧ 0 ≤ u y w 1 ∧ (u y w 1 = 0 ↔ w ∈ Set.range i) :=
    fun y => outside P y (hn y) (c y)
  have vb : ∀ y w, 0 < v y w 1 ∧ 0 ≤ v y w 0 ∧ (v y w 0 = 0 ↔ w ∈ Set.range j') :=
    fun y => outside R y (hn y) (c y)
  have pos : ∀ y, ∃ p : EV 5, ∀ t, 0 < p ⬝ᵥ Y y t := by
    intro y
    refine ⟨pt 1 1 0,fun t => ?_⟩
    rw [dot5]
    simp only [pt0,pt1,ptx,zero_dotProduct,one_mul,add_zero]
    rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [ha]
      exact add_pos_of_pos_of_nonneg (ua y w).1 (ua y w).2.1
    · rw [hb]
      exact add_pos_of_nonneg_of_pos (vb y w).2.1 (vb y w).1
  have H := fun y => joinedPol (pol y) (pol' y) (opp y) (z y) (z' y)
    (ha y) (hb y) sur eq (pos y)
    (fun r h w k => test y r h w (fun q => k ((tab' y g w).mpr q)))
    (fun r h w k => test' y r h w (fun q => k ((tab y f w).mpr q)))
  have rows : ∀ y (r : {r // r ≠ f}),
      {t | L y r.val ⬝ᵥ Y y t = 0} = a '' {w | Z r.val w} := by
    intro y r
    rw [(H y).2.2.2.1 r,show {w | L y r.val ⬝ᵥ u y w = 0} = {w | Z r.val w} from
      Set.ext (tab y r.val)]
  have rows' : ∀ y (r : {r // r ≠ g}),
      {t | M y r.val ⬝ᵥ Y y t = 0} = b '' {w | Z' r.val w} := by
    intro y r
    rw [(H y).2.2.2.2 r,show {w | M y r.val ⬝ᵥ v y w = 0} = {w | Z' r.val w} from
      Set.ext (tab' y r.val)]
  have ray : ∀ y w, u y w = (ht (X y w))⁻¹ • T y (X y w) := by
    intro y w
    dsimp only [u]
    rw [P.ray,map_smul]
  have ray' : ∀ y w, v y w = (ht (swE (X' y w)))⁻¹ • T' y (X' y w) := by
    intro y w
    dsimp only [v]
    rw [R.ray,map_smul,map_smul]
    rfl
  have ip := fun y w => inv_pos.mpr (Q.ht_pos y w)
  have ip' := fun y w => inv_pos.mpr ((exchange Q').ht_pos y w)
  refine ⟨U,inferInstance,Y,a,b,T,T',?_,?_⟩
  · refine ⟨fun y => pol_hp (H y).1,?_,?_,?_,ia.comp Q.inj,ib.comp Q'.inj',?_,?_,?_,?_⟩
    · intro y d A
      have fixed : ∀ r t, gl (L y) (M y) f g r ⬝ᵥ Y y t = 0 ↔
          gl (L d) (M d) f g r ⬝ᵥ Y d t = 0 := by
        rintro (r|r) t
        · exact Set.ext_iff.mp ((rows y r).trans (rows d r).symm) t
        · exact Set.ext_iff.mp ((rows' y r).trans (rows' d r).symm) t
      change PT4.Dma.C1.Fc (Y y) A ↔ PT4.Dma.C1.Fc (Y d) A
      rw [PT4.Noc.fc_tab (H y).1,PT4.Noc.fc_tab (H d).1]
      simp only [fixed]
    · intro t
      rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩
      · simp only [ha]
        exact placeCV hF hr hn (meanCV hF BC) (P.fam.xr w)
      · simp only [hb]
        have h := placeCV hF hr hn (meanCV hF BC) (R.fam.xr w)
        exact CV.up (h 1) (CV.up (h 0)
          (show CV F (fun y => xx (T y (x' y w))) from fun t => h t.succ.succ))
    · intro y t
      rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩
      · rw [ha]
        exact ⟨(ua y w).1.le,(ua y w).2.1⟩
      · rw [hb]
        exact ⟨(vb y w).2.1,(vb y w).1.le⟩
    · intro y t
      constructor
      · intro h
        rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩
        · rw [ha] at h
          obtain ⟨r,rfl⟩ := (ua y w).2.2.mp h
          exact ⟨r,rfl⟩
        · rw [hb] at h
          exact ((vb y w).1.ne' h).elim
      · rintro ⟨r,rfl⟩
        rw [ha]
        exact (ua y _).2.2.mpr ⟨r,rfl⟩
    · intro y t
      constructor
      · intro h
        rcases sur t with ⟨w,rfl⟩|⟨w,rfl⟩
        · rw [ha] at h
          exact ((ua y w).1.ne' h).elim
        · rw [hb] at h
          obtain ⟨r,rfl⟩ := (vb y w).2.2.mp h
          exact ⟨r,rfl⟩
      · rintro ⟨r,rfl⟩
        rw [hb]
        exact (vb y _).2.2.mpr ⟨r,rfl⟩
    · intro y r
      refine ⟨1,one_pos,?_⟩
      rw [ha,one_smul]
      simp [u,T,P.outer,place_eq]
    · intro y r
      refine ⟨1,one_pos,?_⟩
      rw [hb,one_smul]
      simp only [v,T,R.outer,place_eq,pt0,pt1,ptx,mul_zero,add_zero,zero_smul,sub_zero]
      rfl
  · intro y
    refine ⟨ia,ib,sur,meet,fun w => ⟨_,ip y w,(ha y w).trans (ray y w)⟩,
      fun w => ⟨_,ip' y w,(hb y w).trans (ray' y w)⟩,?_,?_,?_⟩
    · rw [← cn_equiv (T y) (ip y) (ray y),← cn_equiv (T' y) (ip' y) (ray' y)]
      exact (H y).2.1
    · have mid : cn (fun k => u y (j k)) = T y '' cn (fun k => X y (j k)) :=
        cn_equiv (T y) (fun k => ip y (j k)) (fun k => ray y (j k))
      rw [← cn_equiv (T y) (ip y) (ray y),← cn_equiv (T' y) (ip' y) (ray' y),← mid]
      exact (H y).2.2.1
    · intro A
      rw [fct_tab (H y).1,
        ← oldFacets (a := a) (T := T y) (pol y) (ip y) (ray y) (z y) A,
        ← oldFacets (a := b) (T := T' y) (pol' y) (ip' y) (ray' y) (z' y) A]
      constructor
      · rintro ⟨r|r,h⟩
        · exact .inl ⟨r,h.trans ((H y).2.2.2.1 r)⟩
        · exact .inr ⟨r,h.trans ((H y).2.2.2.2 r)⟩
      · rintro (⟨r,h⟩|⟨r,h⟩)
        · exact ⟨.inl r,h.trans ((H y).2.2.2.1 r).symm⟩
        · exact ⟨.inr r,h.trans ((H y).2.2.2.2 r).symm⟩

end

section
open Module Matrix
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls)
open PT4.Jl
variable {S : Type} {F : Set (S → ℝ)} {V V' K : Type} [Fintype V] [Fintype V'] [Fintype K] {D : S → V → EV 3} {C : S → K → EV 3} {D' : S → V' → EV 3}

/-- **Step 9.a.** -/
theorem rules_for_slabs_short (hF : FunCls F) [Nonempty S] (B : Body F D) (BC : Body F C) (B' : Body F D') :
    (Rel F D D' → ∀ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (s : S → ℝ) (b b' : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) → (∀ y, (A y).det ≠ 0) → s ∈ F → (∀ y, 0 < s y) → CV F b → CV F b' →
      Rel F (fun y v => A y *ᵥ D y v + b y) fun y v => s y • (A y *ᵥ D' y v) + b' y) ∧
    (Rel F D D' → Rel F D' D) ∧
    (Rel F D C → Rel F C D' → Rel F D D') ∧
    ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : S → W → EV 5) (X' : S → W' → EV 5) (i : V → W) (j : K → W) (i' : K → W') (j' : V' → W'), IsSlab F D C X i j → IsSlab F C D' X' i' j' →
      ∃ (W2 : Type) (_ : Fintype W2) (X2 : S → W2 → EV 5) (a : W → W2) (a' : W' → W2) (T T' : S → EV 5 ≃ₗ[ℝ] EV 5),
        IsSlab F D D' X2 (fun v => a (i v)) (fun v => a' (j' v)) ∧ ∀ y, IsUnion (X y) (X' y) (X2 y) j i' a a' (T y) (T' y) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨W,_,X,i,j,Q⟩ A s b b' ar ha sr hs br br'
    exact moveEnds hF Q ar ha sr hs br br'
  · rintro ⟨W,_,X,i,j,Q⟩
    exact ⟨W,inferInstance,_,j,i,exchange Q⟩
  · rintro ⟨W,_,X,i,j,Q⟩ ⟨W',_,X',i',j',Q'⟩
    obtain ⟨U,_,Y,a,b,_,_,H,_⟩ := construct hF B BC B' Q Q'
    exact ⟨U,inferInstance,Y,_,_,H⟩
  · intro W W' _ _ X X' i j i' j' Q Q'
    exact construct hF B BC B' Q Q'

end
end MarkedFacetsShort.SlabRules
