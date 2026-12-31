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
Statement. C_1(y), …, C_m(y) are closed convex cones without a line, continuous in y ∈ S, and L_j(y, q), 0 ≤ q ≤ 1, are continuous invertible linear
maps with L_j(y, 0) = 1, such that for each (y, q) the cones L_j(y, q)C_j(y) meet pairwise in 0 only. Then there are homogeneous homeomorphisms Υ_y of
the space, continuously differentiable outside 0 with invertible derivative, continuous in (y, x) with their derivatives, such that Υ_y = L_j(y, 1)
near C_j(y) without 0.

Suppress y. Write K_j(q) = L_j(q)C_j, and d_K for the distance to K.

The distance. Let π_K(x) be the point of K that is nearest to x. It is unique, and it lies in the ball with centre x and radius |x|. By this bound and
uniqueness it is continuous in all variables. Comparing the nearest points for x and for x' in both directions gives that d_K² is differentiable with
the gradient 2(x - π_K x).

The cutoffs (`separate`). On the unit sphere the images K_j(q) are compact and disjoint for each (y, q). By compactness they have a common distance.
So there is a smooth function χ that is 1 near 0 and has small support, such that the functions χ(d_(K_j(q))(x)²) for different j have disjoint
supports on the sphere.

One small step (`perturb`, `short_times`). For times q, r put u_(rq)(0) = 0, and u_(rq)(x) = Σ_j χ(d_(K_j(q))(x/|x|)²) (L_j(r)L_j(q)^(-1) - 1)x for x
≠ 0. This is homogeneous. It is 0 for r = q. Its derivative in x is continuous in all variables outside x = 0, homogeneous of degree 0, and 0 for r =
q. So by compactness of S, of [0, 1] and of the sphere it is small for |r - q| ≤ h with one h. So u_(rq) is a contraction with the constant 1/2:
integrate along the segment, and split the segment at 0 if it contains 0. So the map x ↦ x + u_(rq)(x) satisfies |x - x'|/2 ≤ |image difference|, it
is injective, and it is onto, because z - u_(rq)(x) as a function of x is a contraction and has a fixed point. So it is a homeomorphism, continuous in
the parameters, and by the lower bound its derivative is invertible outside 0.

Composition (`mesh`, `tube`, `increments`). Take a fixed subdivision 0 = q_0 < … < q_n = 1 with steps at most h, and let Υ be the composition of the
maps for (q_i, q_(i+1)). Near K_j(q_i) the step is the linear map L_j(q_(i+1))L_j(q_i)^(-1). By compactness there is one angular width such that a
point in this neighbourhood of C_j stays in the neighbourhoods for all steps. There the steps multiply to L_j(1)L_j(0)^(-1) = L_j(1). So Υ_y = L_j(y,
1) on this neighbourhood of C_j(y).

=== STATEMENTS
* motions_short : S any compact space, E any Euclidean space of finite dimension, finitely many families of closed convex cones C_j(y) that contain no
  line and have a distance that is continuous in (y, x), continuous linear maps L_j(y, q) that are invertible, with L_j(y, 0) = 1 and with the
  pairwise condition. Then there is Υ with `IsMotion` (homogeneous, continuous in (y, x), differentiable outside 0 with an invertible derivative that
  is continuous in (y, x) there) and one w > 0 such that Υ_y x = L_j(y, 1)x whenever x ≠ 0 and dist(x, C_j(y))² ≤ w|x|². This is the statement of the
  paper, in each dimension, with one width w for all y. No hypothesis is added. Used from the library: the calculus of the squared distance and of the
  cutoff functions.
-/

namespace MarkedFacetsShort.ConeMotions

open Filter Topology Metric Set unitInterval
open PL.M6.Motion

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
variable {J : Type} [Fintype J]

/-- A family of retractions gives continuous distances. The retractions
need not be metric projections. -/
private lemma distances_of_retractions {K : X → Set E} (hk : ∀ a, Cone (K a))
    (R : X → E → E) (rc : Continuous fun z : X × E => R z.1 z.2)
    (rm : ∀ a v, R a v ∈ K a) (rf : ∀ a v, v ∈ K a → R a v = v) :
    DistCont K := by
  let cl : ∀ a, IsClosed (K a) := fun a => (hk a).cl
  let ne : ∀ a, (K a).Nonempty := fun a => ⟨0, (hk a).z⟩
  intro x
  let p : X → E := fun a => pr cl ne a x
  have pm : ∀ a, p a ∈ K a := fun a => pr_mem cl ne a x
  have pd : ∀ a, dist x (p a) = infDist x (K a) := fun a => by
    rw [dist_eq_norm]
    exact (pr_dist cl ne a x).symm
  have bound : ∀ a, p a ∈ closedBall x ‖x‖ := fun a => by
    rw [mem_closedBall, dist_comm, pd]
    simpa only [dist_zero_right] using infDist_le_dist_of_mem (x := x) (hk a).z
  have pc : Continuous p := by
    refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε he => ?_
    -- Exclude all distant candidates beating the transported minimizer.
    let B : Set (X × E) := {z | R z.1 z.2 = z.2 ∧
      dist x z.2 ≤ dist x (R z.1 (p a)) ∧ ε ≤ dist z.2 (p a)}
    have c : Continuous fun z : X × E => R z.1 (p a) :=
      rc.comp (continuous_fst.prodMk (continuous_const (y := p a)))
    have bc : IsClosed B := by
      have cx : Continuous fun z : X × E => dist x z.2 :=
        continuous_const.dist continuous_snd
      have cp : Continuous fun z : X × E => dist z.2 (p a) :=
        continuous_snd.dist continuous_const
      exact (isClosed_eq rc continuous_snd).inter
        ((isClosed_le cx ((continuous_const (y := x)).dist c)).inter
          (isClosed_le (continuous_const (y := ε)) cp))
    have avoid : ∀ v : E, (a, v) ∉ B := by
      intro v hv
      obtain ⟨hfix, hbest, hfar⟩ := hv
      change R a v = v at hfix
      change dist x v ≤ dist x (R a (p a)) at hbest
      change ε ≤ dist v (p a) at hfar
      have vm : v ∈ K a := by
        have mem := rm a v
        rwa [hfix] at mem
      rw [rf a _ (pm a), pd] at hbest
      have eq := le_antisymm hbest (infDist_le_dist_of_mem vm)
      rw [dist_eq_norm] at eq
      have h := pr_near cl (fun b => (hk b).cv) ne a x v vm
      rw [eq, sub_self, mul_zero] at h
      change ‖p a - v‖ ^ 2 ≤ 0 at h
      rw [dist_comm, dist_eq_norm] at hfar
      exact (not_lt_of_ge h) (pow_pos (he.trans_le hfar) 2)
    have ev : ∀ᶠ b in 𝓝 a, ∀ v ∈ closedBall x ‖x‖, (b, v) ∉ B :=
      (isCompact_closedBall x ‖x‖).eventually_forall_of_forall_eventually
        (P := fun b v => (b, v) ∉ B) fun v _ => bc.isOpen_compl.mem_nhds (avoid v)
    filter_upwards [ev] with b hb
    exact lt_of_not_ge fun h => hb (p b) (bound b)
      ⟨rf b _ (pm b), (pd b).le.trans (infDist_le_dist_of_mem (rm b (p a))), h⟩
  have e : (fun a => infDist x (K a)) = fun a => dist x (p a) :=
    funext fun a => (pd a).symm
  rw [e]
  exact continuous_const.dist pc

private lemma image_family {C : X → Set E} (hc : ∀ a, Cone (C a)) (dc : DistCont C)
    {A : X → E →L[ℝ] E} (ac : Continuous A) (au : ∀ a, IsUnit (A a)) :
    (∀ a, Cone (A a '' C a)) ∧ DistCont (fun a => A a '' C a) := by
  have cones : ∀ a, Cone (A a '' C a) := by
    intro a
    refine ⟨?_, ?_, ⟨0, (hc a).z, map_zero _⟩, ?_⟩
    · let B : E →L[ℝ] E := Ring.inverse (A a)
      have e : A a '' C a = B ⁻¹' C a := by
        apply Set.ext
        intro v
        constructor
        · rintro ⟨u, hu, rfl⟩
          change Ring.inverse (A a) (A a u) ∈ C a
          rwa [inv_l (au a)]
        · intro h
          exact ⟨B v, h, inv_r (au a) v⟩
      rw [e]
      exact (hc a).cl.preimage B.continuous
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ s t hs ht hst
      exact ⟨s • u + t • v, (hc a).cv hu hv hs ht hst, by rw [map_add, map_smul, map_smul]⟩
    · rintro t ht _ ⟨u, hu, rfl⟩
      exact ⟨t • u, (hc a).sm t ht u hu, map_smul (A a) t u⟩
  let cl : ∀ a, IsClosed (C a) := fun a => (hc a).cl
  let ne : ∀ a, (C a).Nonempty := fun a => ⟨0, (hc a).z⟩
  refine ⟨cones, distances_of_retractions (K := fun a => A a '' C a) cones
    (fun a v => A a (pr cl ne a (Ring.inverse (A a) v))) ?_ ?_ ?_⟩
  · have ci : Continuous fun z : X × E => Ring.inverse (A z.1) z.2 :=
      ((inv_ct ac au).comp continuous_fst).clm_apply continuous_snd
    exact (ac.comp continuous_fst).clm_apply
      ((pr_cont cl (fun a => (hc a).cv) ne dc).comp (continuous_fst.prodMk ci))
  · intro a v
    exact ⟨_, pr_mem cl ne a (Ring.inverse (A a) v), rfl⟩
  · rintro a _ ⟨u, hu, rfl⟩
    change A a (pr cl ne a (Ring.inverse (A a) (A a u))) = A a u
    rw [inv_l (au a)]
    have h := pr_dist cl ne a u
    rw [infDist_zero_of_mem hu] at h
    rw [← sub_eq_zero.mp (norm_eq_zero.mp h.symm)]

/-- Take a common positive lower bound, allowing empty index or test sets. -/
private lemma gap {ι : Type} [Finite ι] {B : ι → Set X} (hb : ∀ i, IsCompact (B i))
    (f : ι → X → ℝ) (fc : ∀ i, Continuous (f i))
    (hp : ∀ i x, x ∈ B i → 0 < f i x) :
    ∃ d : ℝ, 0 < d ∧ ∀ i x, x ∈ B i → d ≤ f i x := by
  have each : ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ B i, d ≤ f i x :=
    fun i => (hb i).exists_forall_le' (fc i).continuousOn (a := 0) (hp i)
  choose d hd low using each
  by_cases h : Nonempty ι
  · let _ := Fintype.ofFinite ι
    obtain ⟨i, hi⟩ := Finite.exists_min d
    exact ⟨d i, hd i, fun j x hx => (hi j).trans (low j x hx)⟩
  · exact ⟨1, one_pos, fun i => (h ⟨i⟩).elim⟩

private lemma sphere_ne (v : sphere (0 : E) 1) : v.val ≠ 0 := by
  intro hv
  have h := mem_sphere_zero_iff_norm.mp v.property
  rw [hv, norm_zero] at h
  exact zero_ne_one h

private lemma on_sphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  have h := norm_pos_iff.mpr hx
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le,
    inv_mul_cancel₀ h.ne']

/-- The cutoff argument in the normalized direction equals the quotient
used by the squared-distance derivative formula. At zero both are zero. -/
private lemma direction_distance {K : Set E} (hk : Cone K) (x : E) :
    infDist (‖x‖⁻¹ • x) K ^ 2 = ang K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ang, infDist_zero_of_mem hk.z]
  · unfold ang
    rw [hk.dist_smul (inv_pos.mpr (norm_pos_iff.mpr hx)), mul_pow, inv_pow, mul_comm]

private lemma sphere_angles {C : X → Set E} (hc : ∀ a, Cone (C a)) (dc : DistCont C) :
    Continuous fun z : X × sphere (0 : E) 1 => ang (C z.1) z.2.val := by
  obtain ⟨_, _, _, h⟩ := ang_CD hc dc
  exact h.comp_continuous (f := fun z : X × sphere (0 : E) 1 => (z.1, z.2.val))
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun z => sphere_ne z.2)

private lemma separate [CompactSpace X] {K : J → X → Set E}
    (hk : ∀ j a, Cone (K j a)) (dk : ∀ j, DistCont (K j))
    (sep : ∀ a i j, i ≠ j → K i a ∩ K j a = {0}) :
    ∃ w : ℝ, 0 < w ∧ ∀ a i j, i ≠ j → ∀ x : E, x ≠ 0 →
      4 * w ≤ ang (K i a) x + ang (K j a) x := by
  let P := {p : J × J // p.1 ≠ p.2}
  let f : P → X × sphere (0 : E) 1 → ℝ := fun p z =>
    ang (K p.val.1 z.1) z.2.val + ang (K p.val.2 z.1) z.2.val
  have fc : ∀ p, Continuous (f p) := fun p =>
    (sphere_angles (hk p.val.1) (dk p.val.1)).add (sphere_angles (hk p.val.2) (dk p.val.2))
  have fp : ∀ p z, 0 < f p z := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨a, v⟩
    change 0 < ang (K i a) v.val + ang (K j a) v.val
    have ni := ang_nn (K i a) v.val
    have nj := ang_nn (K j a) v.val
    by_contra! h
    have hv : v.val ∈ K i a ∩ K j a :=
      ⟨(ang_zero (hk i a) (sphere_ne v)).mp (by linarith),
       (ang_zero (hk j a) (sphere_ne v)).mp (by linarith)⟩
    rw [sep a i j hij] at hv
    exact sphere_ne v hv
  obtain ⟨d, hd, low⟩ := gap (B := fun _ : P => (Set.univ : Set (X × sphere (0 : E) 1)))
    (fun _ => isCompact_univ) f fc (fun p z _ => fp p z)
  refine ⟨d / 4, by positivity, ?_⟩
  intro a i j hij x hx
  have b : d ≤ ang (K i a) (‖x‖⁻¹ • x) + ang (K j a) (‖x‖⁻¹ • x) :=
    low ⟨(i, j), hij⟩ (a, ⟨_, on_sphere hx⟩) (mem_univ _)
  have t := inv_pos.mpr (norm_pos_iff.mpr hx)
  rw [ang_smul (hk i a) t, ang_smul (hk j a) t] at b
  linarith

/-- A small homogeneous displacement gives a bijection. The same lower
bound controls its inverse and, by differentiation, the inverse derivative. -/
private lemma perturb {u : S → E → E} {D : S → E → E →L[ℝ] E}
    (hom : ∀ y (t : ℝ) x, 0 ≤ t → u y (t • x) = t • u y x)
    (du : ∀ y x, x ≠ 0 → HasFDerivAt (u y) (D y x) x)
    (dc : ContinuousOn (fun z : S × E => D z.1 z.2) {z | z.2 ≠ 0})
    (uc : ContinuousOn (fun z : S × E => u z.1 z.2) {z | z.2 ≠ 0})
    (small : ∀ y x, ‖x‖ = 1 → ‖D y x‖ ≤ 1 / 2) :
    Iso (fun y x => x + u y x) := by
  have bd : ∀ y x, x ≠ 0 → ‖D y x‖ ≤ 1 / 2 := by
    intro y x hx
    rw [← der_ray (hom y) (du y) (inv_pos.mpr (norm_pos_iff.mpr hx)) hx]
    exact small y _ (mem_sphere_zero_iff_norm.mp (on_sphere hx))
  have lip : ∀ y x v, ‖u y x - u y v‖ ≤ 1 / 2 * ‖x - v‖ :=
    fun y => lip_of (by norm_num) (hom y) (du y) (bd y)
  have lower : ∀ y x v, 1 / 2 * ‖x - v‖ ≤ ‖(x + u y x) - (v + u y v)‖ := by
    intro y x v
    have h := norm_sub_le ((x + u y x) - (v + u y v)) (u y x - u y v)
    rw [show (x + u y x) - (v + u y v) - (u y x - u y v) = x - v by abel] at h
    linarith [lip y x v]
  have onto : ∀ y z, ∃ x, x + u y x = z := by
    intro y z
    let T : E → E := fun x => z - u y x
    have ht : ContractingWith (1 / 2) T := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro x v
      unfold T
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      simpa using lip y x v
    let p := ContractingWith.fixedPoint T ht
    have e : z - u y p = p := ht.fixedPoint_isFixedPt
    exact ⟨p, eq_sub_iff_add_eq.mp e.symm⟩
  have cont : Continuous fun z : S × E => u z.1 z.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, x⟩
    by_cases hx : x = 0
    · subst x
      have zero : ∀ a, u a 0 = 0 := fun a => by simpa using hom a 0 0 le_rfl
      show Tendsto (fun z : S × E => u z.1 z.2) (𝓝 (y, 0)) (𝓝 (u y 0))
      rw [zero]
      have c : Continuous fun z : S × E => 1 / 2 * ‖z.2‖ := by fun_prop
      have t : Tendsto (fun z : S × E => 1 / 2 * ‖z.2‖) (𝓝 (y, 0)) (𝓝 0) := by
        simpa using c.tendsto (y, 0)
      refine squeeze_zero_norm (fun z => ?_) t
      simpa only [zero, sub_zero] using lip z.1 z.2 0
    · exact uc.continuousAt ((isOpen_ne.preimage continuous_snd).mem_nhds hx)
  refine ⟨?_, continuous_snd.add cont, ?_, ?_, 1 / 2, by norm_num, lower⟩
  · intro y t x ht
    rw [hom y t x ht, smul_add]
  · intro y
    refine ⟨?_, onto y⟩
    intro x v h
    have b := lower y x v
    change x + u y x = v + u y v at h
    rw [h, sub_self, norm_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · exact ⟨fun y x => ContinuousLinearMap.id ℝ E + D y x,
      fun y x hx => (hasFDerivAt_id x).add (du y x hx), continuousOn_const.add dc⟩

/-- The spatial derivative vanishes on the diagonal. Compactness supplies
one step size for all parameters and all unit directions. -/
private lemma short_times [CompactSpace S] {u : (S × I) × I → E → E}
    (reg : CD u)
    (hom : ∀ a (t : ℝ) x, 0 ≤ t → u a (t • x) = t • u a x)
    (diag : ∀ y q, u ((y, q), q) = fun _ => 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q r : I, |(r : ℝ) - q| < δ →
      Iso (fun y x => x + u ((y, q), r) x) := by
  obtain ⟨D, du, dc, uc⟩ := reg
  let B : Set (((S × I) × I) × sphere (0 : E) 1) :=
    {z | 1 / 2 ≤ ‖D z.1 z.2.val‖}
  have bc : IsCompact B := by
    have c : Continuous fun z : ((S × I) × I) × sphere (0 : E) 1 => D z.1 z.2.val :=
      dc.comp_continuous (f := fun z : ((S × I) × I) × sphere (0 : E) 1 => (z.1, z.2.val))
        (by fun_prop) (fun z => sphere_ne z.2)
    exact (isClosed_le continuous_const c.norm).isCompact
  let f : ((S × I) × I) × sphere (0 : E) 1 → ℝ :=
    fun z => |(z.1.2 : ℝ) - z.1.1.2|
  have fc : Continuous f := by unfold f; fun_prop
  have fp : ∀ z ∈ B, 0 < f z := by
    rintro ⟨⟨⟨y, q⟩, r⟩, v⟩ hv
    refine abs_pos.mpr fun h => ?_
    have eq : r = q := Subtype.ext (sub_eq_zero.mp h)
    subst r
    have d := du ((y, q), q) v.val (sphere_ne v)
    rw [diag y q] at d
    change 1 / 2 ≤ ‖D ((y, q), q) v.val‖ at hv
    rw [d.unique (hasFDerivAt_const _ _), norm_zero] at hv
    norm_num at hv
  obtain ⟨δ, hd, bound⟩ := bc.exists_forall_le' fc.continuousOn (a := 0) fp
  refine ⟨δ, hd, ?_⟩
  intro q r h
  have c : ContinuousOn (fun z : S × E => (((z.1, q), r), z.2)) {z | z.2 ≠ 0} := by
    exact Continuous.continuousOn (by fun_prop)
  refine perturb (u := fun y => u ((y, q), r)) (D := fun y => D ((y, q), r))
    (fun y => hom ((y, q), r)) (fun y => du ((y, q), r))
    (dc.comp (t := {z : ((S × I) × I) × E | z.2 ≠ 0}) c (fun _ hz => hz))
    (uc.comp (t := {z : ((S × I) × I) × E | z.2 ≠ 0}) c (fun _ hz => hz)) ?_
  intro y x hx
  exact le_of_not_gt fun bad =>
    h.not_ge (bound (((y, q), r), ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩) bad.le)

/-- Propagate any invariant along one fixed equally spaced subdivision. -/
private lemma mesh (P : I → Prop) (start : P 0) {δ : ℝ} (hd : 0 < δ)
    (advance : ∀ q r : I, |(r : ℝ) - q| < δ → P q → P r) : P 1 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  have pos : (0 : ℝ) < n + 1 := by positivity
  let q : ℕ → I := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (i / (n + 1))
  have val : ∀ i : ℕ, i ≤ n + 1 → (q i : ℝ) = i / (n + 1) := by
    intro i hi
    have le : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one pos).mpr le⟩)
  have run : ∀ i : ℕ, i ≤ n + 1 → P (q i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have eq : q 0 = 0 := Subtype.ext (by rw [val 0 hi]; simp)
      rwa [eq]
    | succ i ih =>
      intro hi
      have le : i ≤ n + 1 := by omega
      refine advance (q i) (q (i + 1)) ?_ (ih le)
      rw [val _ hi, val _ le]
      have e : ((i + 1 : ℕ) : ℝ) / (n + 1) - i / (n + 1) = 1 / (n + 1) := by
        push_cast
        ring
      rw [e, abs_of_pos (by positivity)]
      exact hn
  have last : q (n + 1) = 1 := Subtype.ext (by rw [val _ le_rfl]; push_cast; exact div_self pos.ne')
  exact last ▸ run (n + 1) le_rfl

private lemma forward_ne {A : E →L[ℝ] E} (hu : IsUnit A) {x : E} (hx : x ≠ 0) :
    A x ≠ 0 := by
  intro h
  apply hx
  rw [← inv_l hu x, h, map_zero]

/-- One tube in the original directions works at every time. -/
private lemma tube [CompactSpace X] {C K : J → X → Set E}
    (hc : ∀ j a, Cone (C j a)) (dc : ∀ j, DistCont (C j))
    (hk : ∀ j a, Cone (K j a)) (dk : ∀ j, DistCont (K j))
    {A : J → X → E →L[ℝ] E} (ac : ∀ j, Continuous (A j)) (au : ∀ j a, IsUnit (A j a))
    (maps : ∀ j a, MapsTo (A j a) (C j a) (K j a)) {w : ℝ} (hw : 0 < w) :
    ∃ b : ℝ, 0 < b ∧ ∀ j a x, x ≠ 0 → ang (C j a) x ≤ b → ang (K j a) (A j a x) ≤ w := by
  let B : J → Set (X × sphere (0 : E) 1) := fun j =>
    {z | w ≤ ang (K j z.1) (A j z.1 z.2.val)}
  have compact : ∀ j, IsCompact (B j) := by
    intro j
    obtain ⟨_, _, _, h⟩ := ang_CD (hk j) (dk j)
    have c : Continuous fun z : X × sphere (0 : E) 1 => ang (K j z.1) (A j z.1 z.2.val) :=
      h.comp_continuous (f := fun z : X × sphere (0 : E) 1 => (z.1, A j z.1 z.2.val))
        (continuous_fst.prodMk (((ac j).comp continuous_fst).clm_apply
          (continuous_subtype_val.comp continuous_snd)))
        (fun z => forward_ne (au j z.1) (sphere_ne z.2))
    exact (isClosed_le continuous_const c).isCompact
  have pos : ∀ j (z : X × sphere (0 : E) 1), z ∈ B j → 0 < ang (C j z.1) z.2.val := by
    intro j z hz
    refine lt_of_le_of_ne (ang_nn _ _) fun e => ?_
    have hv := (ang_zero (hc j z.1) (sphere_ne z.2)).mp e.symm
    have hv' := (ang_zero (hk j z.1) (forward_ne (au j z.1) (sphere_ne z.2))).mpr
      (maps j z.1 hv)
    exact hw.not_ge (le_trans (show w ≤ ang (K j z.1) (A j z.1 z.2.val) from hz) hv'.le)
  obtain ⟨d, hd, low⟩ := gap compact (fun j z => ang (C j z.1) z.2.val)
    (fun j => sphere_angles (hc j) (dc j)) pos
  refine ⟨d / 2, by positivity, ?_⟩
  intro j a x hx h
  have t := inv_pos.mpr (norm_pos_iff.mpr hx)
  by_contra! bad
  let v : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, on_sphere hx⟩
  have m : (a, v) ∈ B j := by
    change w ≤ ang (K j a) (A j a (‖x‖⁻¹ • x))
    rw [map_smul, ang_smul (hk j a) t]
    exact bad.le
  have l : d ≤ ang (C j a) (‖x‖⁻¹ • x) := low j (a, v) m
  rw [ang_smul (hc j a) t] at l
  linarith

/-- Glue the relative linear maps with cutoffs on the image cones. -/
private lemma increments [CompactSpace S] {K : J → S × I → Set E}
    (hk : ∀ j a, Cone (K j a)) (dk : ∀ j, DistCont (K j))
    {L : J → S × I → E →L[ℝ] E} (lc : ∀ j, Continuous (L j)) (lu : ∀ j a, IsUnit (L j a))
    {w : ℝ} (hw : 0 < w)
    (sep : ∀ a i j, i ≠ j → ∀ x : E, x ≠ 0 → 4 * w ≤ ang (K i a) x + ang (K j a) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q r : I, |(r : ℝ) - q| < δ →
      ∃ F : S → E → E, Iso F ∧ ∀ y j x, x ≠ 0 → ang (K j (y, q)) x ≤ w →
        F y x = L j (y, r) (Ring.inverse (L j (y, q)) x) := by
  classical
  let A : J → (S × I) × I → E →L[ℝ] E := fun j a =>
    L j (a.1.1, a.2) * Ring.inverse (L j a.1)
  let χ : J → (S × I) × I → E → ℝ := fun j a x =>
    cut w (infDist (‖x‖⁻¹ • x) (K j a.1) ^ 2)
  have formula : ∀ j a x, χ j a x = cut w (ang (K j a.1) x) :=
    fun j a x => congrArg (cut w) (direction_distance (hk j a.1) x)
  let summand : J → (S × I) × I → E → E := fun j a x => χ j a x • (A j a - 1) x
  let u : (S × I) × I → E → E := fun a x => ∑ j, summand j a x
  have reg : CD u := by
    refine CD.sum Finset.univ (f := summand) ?_
    intro j
    have cr : Continuous fun a : (S × I) × I => (a.1.1, a.2) := by fun_prop
    have ca : Continuous (A j) :=
      ((lc j).comp cr).mul ((inv_ct (lc j) (lu j)).comp continuous_fst)
    have d : DistCont (fun a : (S × I) × I => K j a.1) :=
      fun x => (dk j x).comp continuous_fst
    have cχ : CD (χ j) := by
      have e : χ j = fun a x => cut w (ang (K j a.1) x) :=
        funext fun a => funext (formula j a)
      rw [e]
      exact (ang_CD (C := fun a : (S × I) × I => K j a.1) (fun a => hk j a.1) d).real
        (cut_cd w)
    exact cχ.smulLin (B := fun a => A j a - 1) (ca.sub continuous_const)
  have hom : ∀ a (t : ℝ) x, 0 ≤ t → u a (t • x) = t • u a x := by
    intro a t x ht
    rcases ht.eq_or_lt with h | h
    · subst t
      simp [u, summand]
    · unfold u
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold summand
      rw [formula j a (t • x), formula j a x, ang_smul (hk j a.1) h, map_smul, smul_comm]
  have diag : ∀ y q, u ((y, q), q) = fun _ => 0 := by
    intro y q
    funext x
    refine Finset.sum_eq_zero fun j _ => ?_
    have e : A j ((y, q), q) = 1 := Ring.mul_inverse_cancel _ (lu j (y, q))
    simp [summand, e]
  obtain ⟨δ, hδ, good⟩ := short_times reg hom diag
  refine ⟨δ, hδ, ?_⟩
  intro q r h
  refine ⟨_, good q r h, ?_⟩
  intro y j x hx hj
  let a : (S × I) × I := ((y, q), r)
  have single : u a x = summand j a x := by
    unfold u
    refine Finset.sum_eq_single j ?_ (fun h' => (h' (Finset.mem_univ j)).elim)
    intro i _ hij
    have b := sep (y, q) i j hij x hx
    have e : χ i a x = 0 := (formula i a x).trans
      (cut_zero hw (show 2 * w ≤ ang (K i (y, q)) x by linarith))
    simp only [summand, e, zero_smul]
  have e : χ j a x = 1 := (formula j a x).trans (cut_one hw hj)
  change x + u a x = A j a x
  rw [single]
  simp [summand, e]

/-- **Step 10.e.** -/
theorem motions_short [CompactSpace S] (C : J → S → Set E) (hC : ∀ j y, Cone (C j y)) (nl : ∀ j y, ∀ x ∈ C j y, -x ∈ C j y → x = 0) (dC : ∀ j, DistCont (C j))
    (L : J → S × I → E →L[ℝ] E) (Lc : ∀ j, Continuous (L j)) (Lu : ∀ j z, IsUnit (L j z)) (L0 : ∀ j y, L j (y, 0) = 1)
    (dis : ∀ (y : S) (q : I) i j, i ≠ j → (L i (y, q) '' C i y) ∩ (L j (y, q) '' C j y) = {0}) :
    ∃ Υ : S → E ≃ₜ E, IsMotion Υ ∧ ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → infDist x (C j y) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = L j (y, 1) x := by
  let C₀ : J → S × I → Set E := fun j z => C j z.1
  let K : J → S × I → Set E := fun j z => L j z '' C₀ j z
  have hc : ∀ j z, Cone (C₀ j z) := fun j z => hC j z.1
  have dc : ∀ j, DistCont (C₀ j) := fun j x => (dC j x).comp continuous_fst
  have images : ∀ j, (∀ z, Cone (K j z)) ∧ DistCont (K j) :=
    fun j => image_family (hc j) (dc j) (Lc j) (Lu j)
  have hk : ∀ j z, Cone (K j z) := fun j => (images j).1
  have dk : ∀ j, DistCont (K j) := fun j => (images j).2
  obtain ⟨w, hw, sep⟩ := separate hk dk (fun z => dis z.1 z.2)
  obtain ⟨b, hb, inside⟩ := tube hc dc hk dk Lc Lu
    (fun _ _ x h => ⟨x, h, rfl⟩) hw
  obtain ⟨δ, hd, inc⟩ := increments hk dk Lc Lu hw sep
  let P : I → Prop := fun q => ∃ F : S → E → E, Iso F ∧
    ∀ y j x, x ≠ 0 → ang (C j y) x ≤ b → F y x = L j (y, q) x
  have start : P 0 := by
    refine ⟨fun _ x => x, iso_id, ?_⟩
    intro y j x _ _
    rw [L0]
    rfl
  have finish : P 1 := by
    apply mesh P start hd
    intro q r h hq
    obtain ⟨F, hf, agrees⟩ := hq
    obtain ⟨G, hg, value⟩ := inc q r h
    refine ⟨_, iso_comp hf hg, ?_⟩
    intro y j x hx ha
    rw [agrees y j x hx ha, value y j _ (forward_ne (Lu j (y, q)) hx)
      (inside j (y, q) x hx ha), inv_l (Lu j (y, q))]
  obtain ⟨F, hf, agrees⟩ := finish
  obtain ⟨Υ, hΥ, eq⟩ := hf.motion
  refine ⟨Υ, hΥ, b, hb, ?_⟩
  intro y j x hx h
  refine (eq y x).trans (agrees y j x hx ?_)
  unfold ang
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
  exact h

end
end MarkedFacetsShort.ConeMotions
