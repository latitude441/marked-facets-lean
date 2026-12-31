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
Statement. F_1, …, F_m are pairwise disjoint facets of X_y, m ≥ 2. Their joint frame map is homotopic to one constant through admissible frame maps.

Reduction. By the step on points and frames (Step 8.c) a joint frame map is homotopic to a constant as soon as this holds for (a) the points, that is
the configuration of the first columns, which must keep different directions, and (b) each single frame. Part (b) is Step 8.f for the pairs (F_1,
F_j), after the comparison of the choices by Step 8.b. So only (a) remains.

The centre (`innerPoint`). Normalize by a form σ that is the sum of the ℓ_j, σ = 1. Let c_j be the mean of the vertices of F_j, and p the mean of the
c_j. No facet contains all c_j, so p is an inner point of the polytope P_y.

The frame of a flag (`flagFrame`, `fixed`). Take the flag a < ab < A < F_1 of the corner of F_1, and take p as origin. Use the basis (c_1 - p,
mean(ab) - a, mean(A) - a, c_1 - a). The change from the frame M_1 is 1 ⊕ U with U upper triangular with a positive diagonal. Deform U to 1. The first
vector stays, and different directions stay different. In this basis the vertices a, mean(ab), mean(A), c_1 of the flag simplex have coordinates that
do not depend on y.

The radial homeomorphisms (`cover`, `radial_homeo`). The boundary of P_y has the barycentric subdivision with the means of the faces as vertices: a
point of the cone over a face is reached by subtracting the largest possible multiple of the mean of the face, again and again. So all boundaries are
copies of one abstract complex, by maps that are linear on the simplices. The radial projection from p, in the coordinates above, gives homeomorphisms
h_y from this complex to the sphere S^3. They are continuous in y, they agree with each other on the flag simplex, and h_y(c_1) = e_1.

Alexander's trick (`shrink`, `points`). Fix y_0 ∈ S. Use stereographic coordinates on S^3 without e_1, with the origin inside the image of the flag
simplex. The map g_y = h_y h_(y_0)^(-1) is the identity near 0. Put g_y^t(x) = g_y(tx)/t for 0 < t ≤ 1 and g_y^0(x) = x. This is continuous also at t
= 0, because on a bounded set the map is the identity for all small t. The directions of c_2, …, c_m are g_y applied to the fixed points h_(y_0)(c_j).
They are different from each other and from e_1. Under g_y^t they stay so, because each g_y^t is injective. At t = 0 they do not depend on y. This
contracts the configuration of the first columns to a constant.

=== STATEMENTS
* disjoint_facets_short : S any topological space, X_y a continuous family of cones over 4-polytopes with one table, m ≥ 2 facets that are pairwise
  disjoint, with forms ℓ_j that are 0 on F_j and positive on the others, and any corners. Then the standard choice has exactly one joint frame map,
  and it is homotopic to a constant (`NullW`); and the same holds for the frame map of every other choice. This is the statement of the paper.
  Differences: S is any space; only finitely many points have to be moved, so the contraction may start at one small positive scale for the finite
  configuration, and the last dilation back is left out, because the configuration at that scale does not depend on y. The case of one facet is left
  out, because the frame map is then the constant 1. No hypothesis is added. Used from the library: Steps 8.b, 8.c and 8.f.
-/

namespace MarkedFacetsShort.PointNecessity
noncomputable section
open Module Matrix unitInterval Filter Topology
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk face_rk_lt)
open PL.M5
open scoped Classical

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

abbrev Sphere4 := {v : EV 4 // v ⬝ᵥ v = 1}

def pole : Sphere4 := ⟨e1, by norm_num [e1, dotProduct, Fin.sum_univ_succ]⟩

lemma dotPole (v : EV 4) : e1 ⬝ᵥ v = v 0 := by
  simp [e1, dotProduct, Fin.sum_univ_succ]

def proj (v : EV 4) := (1 - v 0)⁻¹ • (v - e1)
def back (v : EV 4) := e1 + (2 / (v ⬝ᵥ v)) • v

lemma proj_spec (v : Sphere4) (h : v ≠ pole) :
    proj v.1 0 = -1 ∧ back (proj v.1) = v.1 := by
  have n := unit_ne v.2 (fun e => h (Subtype.ext e))
  have q : (v.1 - e1) ⬝ᵥ (v.1 - e1) = 2 * (1 - v.1 0) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, v.2, dotProduct_comm v.1 e1,
        dotPole, dotPole, show e1 0 = 1 from rfl]
    ring
  constructor
  · simp only [proj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, show e1 0 = 1 from rfl]
    field_simp
    ring
  · unfold back proj
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, q, smul_smul]
    have a : 2 / ((1 - v.1 0)⁻¹ * ((1 - v.1 0)⁻¹ * (2 * (1 - v.1 0)))) *
        (1 - v.1 0)⁻¹ = 1 := by field_simp
    rw [a, one_smul]
    abel

lemma back_spec {v : EV 4} (h : v 0 = -1) :
    v ⬝ᵥ v ≠ 0 ∧ back v ⬝ᵥ back v = 1 ∧ back v ≠ e1 ∧ proj (back v) = v := by
  have n : v ⬝ᵥ v ≠ 0 := by
    intro e
    rw [dotProduct_self_eq_zero.1 e] at h
    norm_num at h
  have p : 1 - back v 0 = 2 / (v ⬝ᵥ v) := by
    simp only [back, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, show e1 0 = 1 from rfl]
    ring
  have k : 2 / (v ⬝ᵥ v) ≠ 0 := div_ne_zero (by norm_num) n
  refine ⟨n, ?_, fun e => k (by rw [← p, e, show e1 0 = 1 from rfl, sub_self]), ?_⟩
  · unfold back
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm v e1,
      dotPole, dotPole, h, show e1 0 = 1 from rfl]
    simp only [smul_eq_mul]
    field_simp
    ring
  · unfold proj
    rw [p, show back v - e1 = (2 / (v ⬝ᵥ v)) • v by unfold back; abel,
      smul_smul, inv_mul_cancel₀ k, one_smul]

/-- Pull the shrunk points back to the abstract subdivision. -/
lemma shrink {T J : Type} [TopologicalSpace T] [Fintype J]
    (h : T ≃ₜ Sphere4) (j0 : J) (f : J → T) (fi : Function.Injective f)
    (hp : h (f j0) = pole) {O : Set T} (ho : IsOpen O) {a : T} (ha : a ∈ O)
    (an : h a ≠ pole) :
    ∃ r : J → I → T, (∀ j, Continuous (r j)) ∧ (∀ j, r j 1 = f j) ∧
      (∀ j, j ≠ j0 → r j 0 ∈ O) ∧ (∀ t, r j0 t = f j0) ∧
      ∀ t, Function.Injective fun j => r j t := by
  let b := proj (h a).1
  let u (j : J) (t : ℝ) := b + t • (proj (h (f j)).1 - b)
  have hn : ∀ j, j ≠ j0 → h (f j) ≠ pole :=
    fun j hj e => hj (fi (h.injective (e.trans hp.symm)))
  have ub : ∀ j, j ≠ j0 → ∀ t, u j t 0 = -1 := by
    intro j hj t
    simp [u, b, (proj_spec _ an).1, (proj_spec _ (hn j hj)).1]
  let R (j : J) (t : ℝ) : T := if hj : j = j0 then f j0 else
    h.symm ⟨back (u j t), (back_spec (ub j hj t)).2.1⟩
  have rc : ∀ j, Continuous (R j) := by
    intro j
    by_cases hj : j = j0
    · simpa [R, hj] using (continuous_const : Continuous (fun _ : ℝ => f j0))
    simp only [R, dite_eq_right hj]
    refine h.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have cu : Continuous (u j) := continuous_const.add (continuous_id.smul continuous_const)
    exact continuous_const.add ((continuous_const.div (cu.dotProduct cu)
      (fun t => (back_spec (ub j hj t)).1)).smul cu)
  have re : ∀ j, j ≠ j0 → ∀ t, (h (R j t)).1 = back (u j t) := by
    intro j hj t
    simp [R, hj]
  have r0 : ∀ j, j ≠ j0 → R j 0 = a := by
    intro j hj
    apply h.injective
    apply Subtype.ext
    rw [re j hj, show u j 0 = b by simp [u]]
    exact (proj_spec _ an).2
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, j ≠ j0 → R j t ∈ O := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = j0
    · exact Eventually.of_forall fun _ e => (e hj).elim
    have he : R j 0 ∈ O := by rw [r0 j hj]; exact ha
    have hit : ∀ᶠ t in 𝓝 (0 : ℝ), R j t ∈ O :=
      ((rc j).tendsto 0).eventually (ho.mem_nhds he)
    exact hit.mono fun _ e _ => e
  obtain ⟨δ, ed, pd⟩ := ((ev.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  let s (t : I) := (1 - (t : ℝ)) * δ + (t : ℝ)
  have sp : ∀ t, 0 < s t := by
    intro t
    have d : 0 < δ := pd
    rcases t.2.1.eq_or_lt with e | e
    · unfold s; rw [← e]; simpa using d
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) d.le) e
  have rp : ∀ t, R j0 t = f j0 := fun t => by simp [R]
  have np : ∀ j, j ≠ j0 → ∀ t, R j t ≠ f j0 := by
    intro j hj t e
    have k := re j hj t
    rw [e, hp] at k
    exact (back_spec (ub j hj t)).2.2.1 k.symm
  refine ⟨fun j t => R j (s t), fun j => (rc j).comp (show Continuous s by unfold s; fun_prop),
    ?_, fun j hj => by simpa [s] using ed j hj, fun t => rp _, ?_⟩
  · intro j
    by_cases hj : j = j0
    · subst j; exact rp _
    apply h.injective
    apply Subtype.ext
    rw [re j hj, show u j (s 1) = proj (h (f j)).1 by simp [u, s]]
    exact (proj_spec _ (hn j hj)).2
  · intro t i j e
    change R i (s t) = R j (s t) at e
    by_cases hi : i = j0
    · subst i; rw [rp] at e; exact Eq.symm (Classical.byContradiction fun hj => np j hj _ e.symm)
    by_cases hj : j = j0
    · subst j; rw [rp] at e; exact (np i hi _ e).elim
    have eq := re i hi (s t)
    rw [e, re j hj] at eq
    have q := congrArg proj eq
    rw [(back_spec (ub j hj _)).2.2.2, (back_spec (ub i hi _)).2.2.2] at q
    unfold u at q
    have w := add_left_cancel q
    have z := congrArg (fun x : EV 4 => (s t)⁻¹ • x) w
    simp only [smul_smul, inv_mul_cancel₀ (sp t).ne', one_smul] at z
    have m := congrArg back (sub_left_injective z)
    rw [(proj_spec _ (hn j hj)).2, (proj_spec _ (hn i hi)).2] at m
    exact (fi (h.injective (Subtype.ext m))).symm


section subdivision
variable {U : Type} [Fintype U]

def valid (L : Set (Set U)) (F : Set U) := F ∈ L ∧ F.Nonempty ∧ F ≠ Set.univ

def chains (L : Set (Set U)) : Set (Set U → ℝ) :=
  {w | (∀ F, 0 ≤ w F) ∧ (∀ F, ¬ valid L F → w F = 0) ∧
    (∀ F G, ¬ (F ⊆ G ∨ G ⊆ F) → w F = 0 ∨ w G = 0)}

def bdry (L : Set (Set U)) : Set (Set U → ℝ) :=
  {w | w ∈ chains L ∧ ∑ F, w F = 1}

variable {L : Set (Set U)}

lemma compactB (L : Set (Set U)) : CompactSpace (bdry L) := by
  have c : IsClosed (bdry L) := by
    have e : bdry L =
        ((⋂ F, {w : Set U → ℝ | 0 ≤ w F}) ∩
          ((⋂ F, ⋂ _ : ¬ valid L F, {w : Set U → ℝ | w F = 0}) ∩
            (⋂ F : Set U, ⋂ G : Set U, ⋂ _ : ¬ (F ⊆ G ∨ G ⊆ F),
              {w : Set U → ℝ | w F = 0} ∪ {w : Set U → ℝ | w G = 0}))) ∩
          {w : Set U → ℝ | ∑ F, w F = 1} := by
      ext w
      simp only [bdry, chains, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    rw [e]
    exact (((isClosed_iInter fun F => isClosed_le continuous_const (continuous_apply F)).inter
      ((isClosed_iInter fun F => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply F) continuous_const).inter
        (isClosed_iInter fun F => isClosed_iInter fun G => isClosed_iInter fun _ =>
          (isClosed_eq (continuous_apply F) continuous_const).union
            (isClosed_eq (continuous_apply G) continuous_const)))).inter
              (isClosed_eq (continuous_finsetSum _ fun F _ => continuous_apply F) continuous_const))
  apply isCompact_iff_compactSpace.1
  refine (isCompact_univ_pi fun _ : Set U => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset c ?_
  intro w hw
  exact fun F _ => ⟨hw.1.1 F, (Finset.single_le_sum (f := w)
    (fun G _ => hw.1.1 G) (Finset.mem_univ F)).trans_eq hw.2⟩

def vertex (F : Set U) (h : valid L F) : bdry L :=
  ⟨Pi.single F 1, by
    refine ⟨⟨fun G => ?_, fun G n => ?_, fun G H k => ?_⟩, by simp [Pi.single_apply]⟩
    · by_cases e : G = F <;> simp [e]
    · have e : G ≠ F := by rintro rfl; exact n h
      simp [e]
    · by_cases g : G = F
      · subst G
        have e : H ≠ F := by rintro rfl; exact k (.inl (Set.Subset.refl _))
        right; simp [e]
      · left; simp [g]⟩

lemma supported {w : Set U → ℝ} (h : w ∈ chains L) {F} (e : w F ≠ 0) :
    valid L F := Classical.byContradiction fun n => e (h.2.1 F n)

lemma comparable {w : Set U → ℝ} (h : w ∈ chains L) {F G}
    (e : w F ≠ 0) (d : w G ≠ 0) : F ⊆ G ∨ G ⊆ F :=
  Classical.byContradiction fun n => (h.2.2 F G n).elim e d

lemma biggest {w : Set U → ℝ} (h : w ∈ chains L) (P : Set U → Prop)
    (ne : ∃ F, P F) (sub : ∀ F, P F → w F ≠ 0) :
    ∃ F, P F ∧ ∀ G, P G → G ⊆ F := by
  let s := Finset.univ.filter P
  obtain ⟨F, hf, hm⟩ := Finset.exists_max_image s Set.ncard
    (by obtain ⟨F, p⟩ := ne; exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, p⟩⟩)
  have p := (Finset.mem_filter.1 hf).2
  refine ⟨F, p, fun G g => ?_⟩
  rcases comparable h (sub G g) (sub F p) with a|a
  · exact a
  by_contra e
  exact (Set.ncard_lt_ncard ⟨a, e⟩ (Set.toFinite G)).not_ge
    (hm G (Finset.mem_filter.2 ⟨Finset.mem_univ _, g⟩))

lemma topFace (w : bdry L) :
    ∃ F, valid L F ∧ ∀ G, w.val G ≠ 0 → G ⊆ F := by
  have ne : ∃ F, w.val F ≠ 0 := by
    by_contra! e
    have h := w.property.2
    simp [e] at h
  obtain ⟨F, a, b⟩ := biggest w.property.1 _ ne (fun _ h => h)
  exact ⟨F, supported w.property.1 a, b⟩

def mix (b : Set U → EV 5) (w : Set U → ℝ) := ∑ F, w F • b F

lemma mix_v (b : Set U → EV 5) (F : Set U) (h : valid L F) :
    mix b (vertex F h).val = b F := by
  simp [mix, vertex, Pi.single_apply, ite_smul]

structure Model (L : Set (Set U)) (b : Set U → EV 5) (p ρ : EV 5) : Prop where
  norm : ∀ F, valid L F → ρ ⬝ᵥ b F = 1
  base : ρ ⬝ᵥ p = 1
  cut : ∀ F ∈ L, F ≠ Set.univ → ∃ q : EV 5, 0 < q ⬝ᵥ p ∧
    ∀ G, valid L G → (G ⊆ F → q ⬝ᵥ b G = 0) ∧ (¬ G ⊆ F → 0 < q ⬝ᵥ b G)

variable {b : Set U → EV 5} {p ρ : EV 5}

lemma mix_one (m : Model L b p ρ) (w : bdry L) : ρ ⬝ᵥ mix b w.val = 1 := by
  unfold mix
  rw [dotProduct_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) w.property.2
  intro F _
  by_cases e : w.val F = 0
  · simp [e]
  rw [dotProduct_smul, m.norm F (supported w.property.1 e), smul_eq_mul, mul_one]

lemma supporting (m : Model L b p ρ) (w : bdry L) :
    ∃ q : EV 5, 0 < q ⬝ᵥ p ∧ q ⬝ᵥ mix b w.val = 0 ∧
      ∀ v : bdry L, 0 ≤ q ⬝ᵥ mix b v.val := by
  obtain ⟨F, hf, sub⟩ := topFace w
  obtain ⟨q, qp, qb⟩ := m.cut F hf.1 hf.2.2
  refine ⟨q, qp, ?_, fun v => ?_⟩
  · unfold mix; rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun G _ => ?_
    by_cases e : w.val G = 0
    · simp [e]
    rw [dotProduct_smul, (qb G (supported w.property.1 e)).1 (sub G e), smul_zero]
  · unfold mix; rw [dotProduct_sum]
    refine Finset.sum_nonneg fun G _ => ?_
    by_cases e : v.val G = 0
    · simp [e]
    rw [dotProduct_smul, smul_eq_mul]
    apply mul_nonneg (v.property.1.1 G)
    have a := qb G (supported v.property.1 e)
    by_cases k : G ⊆ F
    · exact (a.1 k).ge
    exact (a.2 k).le

lemma mix_inj (m : Model L b p ρ) {w v : bdry L} (eq : mix b w.val = mix b v.val) :
    w = v := by
  by_contra hn
  have ex : ∀ a c : bdry L, a ≠ c → ∃ F, c.val F < a.val F := by
    intro a c ne
    by_contra! h
    have k : ∃ F, a.val F < c.val F := by
      by_contra! h'
      exact ne (Subtype.ext (funext fun F => le_antisymm (h F) (h' F)))
    obtain ⟨F, hf⟩ := k
    have s : ∑ G, a.val G < ∑ G, c.val G := Finset.sum_lt_sum
      (fun G _ => h G) ⟨F, Finset.mem_univ _, hf⟩
    rw [a.property.2, c.property.2] at s
    exact lt_irrefl _ s
  have side : ∀ a c : bdry L, a ≠ c → ∃ F, c.val F < a.val F ∧
      ∀ G, c.val G < a.val G → G ⊆ F := fun a c ne =>
    biggest a.property.1 _ (ex a c ne) (fun G g => ((c.property.1.1 G).trans_lt g).ne')
  have incl : ∀ (a c : bdry L) F G, mix b a.val = mix b c.val →
      c.val F < a.val F → a.val G < c.val G →
      (∀ H, a.val H < c.val H → H ⊆ G) → F ⊆ G := by
    intro a c F G he hf hg hs
    by_contra ns
    have g := supported c.property.1 ((a.property.1.1 G).trans_lt hg).ne'
    obtain ⟨q, -, qb⟩ := m.cut G g.1 g.2.2
    have e := congrArg (q ⬝ᵥ ·) he
    simp only [mix, dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
    suffices strict : ∑ H, c.val H * (q ⬝ᵥ b H) < ∑ H, a.val H * (q ⬝ᵥ b H) by
      exact strict.ne e.symm
    refine Finset.sum_lt_sum (fun H _ => ?_) ⟨F, Finset.mem_univ _,
      mul_lt_mul_of_pos_right hf
        ((qb F (supported a.property.1 ((c.property.1.1 F).trans_lt hf).ne')).2 ns)⟩
    by_cases k : valid L H
    · by_cases t : H ⊆ G
      · simp [(qb H k).1 t]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt fun z => t (hs H z)) ((qb H k).2 t).le
    simp [a.property.1.2.1 H k, c.property.1.2.1 H k]
  obtain ⟨F, f, f'⟩ := side w v hn
  obtain ⟨G, g, g'⟩ := side v w (Ne.symm hn)
  have fg := Set.Subset.antisymm (incl w v F G eq f g g') (incl v w G F eq.symm g f f')
  subst G
  exact f.not_ge g.le

lemma ray_inj (m : Model L b p ρ) {w v : bdry L} {t : ℝ} (ht : 0 < t)
    (eq : mix b w.val - p = t • (mix b v.val - p)) : w = v := by
  obtain ⟨q, qp, qw, qn⟩ := supporting m w
  obtain ⟨r, rp, rv, rn⟩ := supporting m v
  have a := congrArg (q ⬝ᵥ ·) eq
  have d := congrArg (r ⬝ᵥ ·) eq
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, qw, rv] at a d
  have e : t = 1 := by
    apply le_antisymm
    · by_contra! h; nlinarith [rn w, mul_pos (sub_pos.2 h) rp]
    · by_contra! h; nlinarith [mul_nonneg ht.le (qn v), mul_pos (sub_pos.2 h) qp]
  rw [e, one_smul] at eq
  exact mix_inj m (sub_left_injective eq)


section cover
variable {Φ : Type} [Fintype Φ] {x : U → EV 5} {l : Φ → EV 5}

lemma cone_nn (P : Pol x l) {z q : EV 5} (h : ∀ i, 0 ≤ l i ⬝ᵥ z)
    (hq : ∀ v, 0 ≤ q ⬝ᵥ x v) : 0 ≤ q ⬝ᵥ z := by
  obtain ⟨r, rn, e⟩ := P.comp z h
  rw [e, dotProduct_sum]
  exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (rn v) (hq v)

lemma descend (P : Pol x l) (s : ∀ v, 0 < ρ ⬝ᵥ x v)
    {z a : EV 5} (an : ρ ⬝ᵥ a = 1) (ap : ∀ i, 0 ≤ l i ⬝ᵥ a)
    (hz : ∀ i, l i ⬝ᵥ a = 0 → 0 ≤ l i ⬝ᵥ z) :
    ∃ (t : ℝ) (i : Φ), 0 < l i ⬝ᵥ a ∧ l i ⬝ᵥ (z - t • a) = 0 ∧
      ∀ j, 0 ≤ l j ⬝ᵥ (z - t • a) := by
  let A := Finset.univ.filter fun i => 0 < l i ⬝ᵥ a
  have ne : A.Nonempty := by
    by_contra n
    have bad := cone_nn P (z := -a) (fun i => by
      rw [dotProduct_neg, neg_nonneg]; exact le_of_not_gt fun k =>
        n ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩⟩) (fun v => (s v).le)
    rw [dotProduct_neg, an] at bad
    norm_num at bad
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A (fun j => (l j ⬝ᵥ z) / (l j ⬝ᵥ a)) ne
  have p := (Finset.mem_filter.1 hi).2
  refine ⟨(l i ⬝ᵥ z) / (l i ⬝ᵥ a), i, p, ?_, fun j => ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ p.ne').symm
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases (ap j).eq_or_lt with e | e
    · rw [← e, mul_zero, sub_zero]; exact hz j e.symm
    exact sub_nonneg.2 ((le_div_iff₀ e).1 (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)))

lemma decompose (P : Pol x l) (s : ∀ v, 0 < ρ ⬝ᵥ x v)
    (lat : ∀ F, F ∈ L ↔ Vf x F) :
    ∀ (n : ℕ) (F : Set U), rk x F = n → F ∈ L → F ≠ Set.univ →
    ∀ z : EV 5, (∀ i, 0 ≤ l i ⬝ᵥ z) →
      (∀ q : EV 5, (∀ v ∈ F, q ⬝ᵥ x v = 0) → q ⬝ᵥ z = 0) →
    ∃ w ∈ chains L, (∀ G, w G ≠ 0 → G ⊆ F) ∧ mix (pm ρ x) w = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F en hf pr z zn zz
  by_cases ne : F.Nonempty
  case neg =>
    have q := zz z fun v hv => (ne ⟨v, hv⟩).elim
    exact ⟨0, ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => .inl rfl⟩,
      fun _ h => (h rfl).elim, by simp [mix, dotProduct_self_eq_zero.1 q]⟩
  have bpos : ∀ i, 0 ≤ l i ⬝ᵥ pm ρ x F := by
    intro i
    by_cases k : ∀ v ∈ F, l i ⬝ᵥ x v = 0
    · exact (pm_zero k).ge
    push Not at k
    obtain ⟨v, hv, h⟩ := k
    exact (pm_pos s (P.nn i) ⟨v, hv, lt_of_le_of_ne (P.nn i v) h.symm⟩).le
  obtain ⟨t, i, ip, iz, nn⟩ := descend P s (pm_one s ne) bpos (z := z) (fun j _ => zn j)
  have tn : 0 ≤ t := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at iz
    exact nonneg_of_mul_nonneg_left (by rw [← sub_eq_zero.1 iz]; exact zn i) ip
  let G := F ∩ {v | l i ⬝ᵥ x v = 0}
  have g : Vf x G := PT4.Jk.vf_inter ((lat F).1 hf)
    (fc_vf.2 ⟨l i, fun _ e => e, fun v e => lt_of_le_of_ne (P.nn i v) (fun h => e h.symm)⟩)
  have lt : G ⊂ F := ⟨fun _ hu => hu.1, fun h =>
    ip.ne' (pm_zero fun v hv => (h hv).2)⟩
  let r := z - t • pm ρ x F
  have rz : ∀ q : EV 5, (∀ v ∈ G, q ⬝ᵥ x v = 0) → q ⬝ᵥ r = 0 := by
    intro q hq
    obtain ⟨a, a0, a1⟩ := fc_vf.1 ((lat F).1 hf)
    have az : a ⬝ᵥ r = 0 := by
      unfold r; rw [dotProduct_sub, dotProduct_smul, zz a a0, pm_zero a0, smul_zero, sub_zero]
    obtain ⟨c, cn, ce⟩ := P.comp r nn
    have term : ∀ (k : EV 5), (∀ v, 0 ≤ k ⬝ᵥ x v) → k ⬝ᵥ r = 0 →
        ∀ v, c v ≠ 0 → k ⬝ᵥ x v = 0 := by
      intro k kp kz v cv
      rw [ce, dotProduct_sum] at kz
      simp only [dotProduct_smul, smul_eq_mul] at kz
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => mul_nonneg (cn u) (kp u))).1 kz v (Finset.mem_univ _))).resolve_left cv
    have av := term a (fun v => by by_cases k : v ∈ F; exacts [(a0 v k).ge, (a1 v k).le]) az
    rw [ce, dotProduct_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases cv : c v = 0
    · simp [cv]
    have vv : v ∈ F := Classical.byContradiction fun k => (a1 v k).ne' (av v cv)
    rw [dotProduct_smul, hq v ⟨vv, term _ (P.nn i) iz v cv⟩, smul_zero]
  obtain ⟨w, hw, sub, ew⟩ := ih (rk x G) ((face_rk_lt g lt).trans_eq en) G rfl
    ((lat G).2 g) (fun e => lt.2 (by rw [e]; exact Set.subset_univ _)) r nn rz
  let u : Set U → ℝ := fun H => w H + if H = F then t else 0
  have uu : ∀ H, u H ≠ 0 → H = F ∨ w H ≠ 0 := by
    intro H e
    by_cases k : H = F
    · exact .inl k
    exact .inr (by simpa [u, k] using e)
  have su : ∀ H, u H ≠ 0 → H ⊆ F := by
    intro H e
    rcases uu H e with rfl|h
    · exact Set.Subset.refl _
    exact (sub H h).trans lt.1
  refine ⟨u, ⟨fun H => add_nonneg (hw.1 H) (by split; exacts [tn, le_rfl]),
    fun H n => ?_, fun A B k => ?_⟩, su, ?_⟩
  · by_contra e
    rcases uu H e with rfl|h
    · exact n ⟨hf, ne, pr⟩
    exact n (supported hw h)
  · by_contra! bad
    apply k
    rcases uu A bad.1 with rfl|ha
    · exact .inr (su B bad.2)
    rcases uu B bad.2 with rfl|hb
    · exact .inl (su A bad.1)
    exact comparable hw ha hb
  · unfold mix at ew ⊢
    simp only [u, add_smul, Finset.sum_add_distrib, ew, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, r, sub_add_cancel]

lemma cover (P : Pol x l) (s : ∀ v, 0 < ρ ⬝ᵥ x v)
    (lat : ∀ F, F ∈ L ↔ Vf x F) (m : Model L (pm ρ x) p ρ)
    (pp : ∀ i, 0 < l i ⬝ᵥ p) {z : EV 5} (nz : z ≠ 0) (hz : ρ ⬝ᵥ z = 0) :
    ∃ (w : bdry L) (k : ℝ), 0 < k ∧ z = k • (mix (pm ρ x) w.val - p) := by
  obtain ⟨t, i, -, iz, nn⟩ := descend P s m.base (fun i => (pp i).le) (z := z)
    (fun j h => ((pp j).ne' h).elim)
  let F := {v | l i ⬝ᵥ x v = 0}
  have f : Vf x F := fc_vf.2 ⟨l i, fun _ e => e, fun v e => lt_of_le_of_ne (P.nn i v) (fun h => e h.symm)⟩
  obtain ⟨u, hu⟩ := P.nz i
  have pr : F ≠ Set.univ := fun e => hu.ne' (show u ∈ F by rw [e]; trivial)
  have zero : ∀ q : EV 5, (∀ v ∈ F, q ⬝ᵥ x v = 0) → q ⬝ᵥ (z - t • p) = 0 := by
    intro q h
    obtain ⟨a, rfl⟩ := P.kf i q h
    rw [smul_dotProduct, iz, smul_zero]
  obtain ⟨w, hw, -, ew⟩ := decompose P s lat _ F rfl ((lat _).2 f) pr _ nn zero
  have e : ∑ G, w G = -t := by
    have k := congrArg (ρ ⬝ᵥ ·) ew
    simp only [mix, dotProduct_sum, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hz, m.base, zero_sub, mul_one] at k
    refine Eq.trans (Finset.sum_congr rfl ?_) k
    intro G _
    by_cases h : w G = 0
    · simp [h]
    rw [m.norm G (supported hw h), mul_one]
  have hp : 0 < -t := by
    rw [← e]
    refine Finset.sum_pos' (fun i _ => hw.1 i) ?_
    by_contra! bad
    have wh : ∀ G, w G = 0 := fun G => le_antisymm (bad G (Finset.mem_univ _)) (hw.1 G)
    have t0 : t = 0 := by simpa [wh] using e.symm
    exact nz (by simpa [mix, wh, t0] using ew.symm)
  let v : Set U → ℝ := fun G => (-t)⁻¹ * w G
  have ch : v ∈ chains L := ⟨fun G => mul_nonneg (inv_pos.2 hp).le (hw.1 G),
    fun G k => by simp [v, hw.2.1 G k], fun A B k => by
      rcases hw.2.2 A B k with h|h <;> simp [v, h]⟩
  have one : ∑ G, v G = 1 := by unfold v; rw [← Finset.mul_sum, e, inv_mul_cancel₀ hp.ne']
  refine ⟨⟨v, ch, one⟩, -t, hp, ?_⟩
  change z = (-t) • (mix (pm ρ x) v - p)
  have k : mix (pm ρ x) v = (-t)⁻¹ • mix (pm ρ x) w := by
    simp only [mix, v, Finset.smul_sum, smul_smul]
  rw [k, ew, smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, neg_smul]
  abel

end cover
end subdivision

abbrev Frame := Fin 4 → EV 5

def ev (M : Frame) : EV 4 →ₗ[ℝ] EV 5 where
  toFun v := ∑ i, v i • M i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, smul_smul]

lemma ev_eq (M : Frame) (v : EV 4) : ev M v = ∑ i, v i • M i := rfl

lemma ev_inj {M : Frame} (h : LinearIndependent ℝ M) : Function.Injective (ev M) := by
  intro u v e
  apply sub_eq_zero.1
  exact funext (Fintype.linearIndependent_iff.1 h (u-v)
    (by change ev M (u - v) = 0; rw [map_sub, e, sub_self]))

lemma ev_pole (M : Frame) : ev M e1 = M 0 := by simp [ev_eq, e1, Fin.sum_univ_succ]

def coord (M : Frame) (z : EV 5) : EV 4 :=
  fun i => PT4.JqE.cf M (fun _ => z) i 0

lemma ev_coord {M : Frame} (h : LinearIndependent ℝ M) {ρ : EV 5} (n : ρ ≠ 0)
    (k : ∀ i, ρ ⬝ᵥ M i = 0) {z : EV 5} (e : ρ ⬝ᵥ z = 0) :
    ev M (coord M z) = z :=
  (PT4.JqE.cf_rel (N := fun _ => z) (n := 0) h (PT4.JqE.sp_ker h n k e)).symm

lemma coord_cont {S : Type} [TopologicalSpace S] {M : S → Frame} {z : S → EV 5}
    (h : ∀ y, LinearIndependent ℝ (M y)) (mc : ∀ i, Continuous fun y => M y i)
    (zc : Continuous z) : Continuous fun y => coord (M y) (z y) := by
  have cg := inv_F (cont_cls S) (U := fun y => (Matrix.of fun i k =>
    M y i ⬝ᵥ M y k : M4)) (fun i k => (mc i).dotProduct (mc k))
    (fun y => PT4.JqE.gram_det (h y))
  refine continuous_pi fun i => ?_
  simp only [coord, PT4.JqE.cf, Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finsetSum _ fun j _ => (show Continuous _ from cg i j).mul
    ((mc j).dotProduct zc)

section radial
variable {U : Type} [Fintype U] {L : Set (Set U)} {b : Set U → EV 5}
    {p ρ : EV 5} {M : Frame}

def raw (b : Set U → EV 5) (p : EV 5) (M : Frame) (w : bdry L) :=
  coord M (mix b w.val - p)

lemma radial_spec (m : Model L b p ρ) (h : LinearIndependent ℝ M)
    (k : ∀ i, ρ ⬝ᵥ M i = 0) (w : bdry L) :
    ev M (raw b p M w) = mix b w.val - p ∧ raw b p M w ≠ 0 := by
  have n : ρ ≠ 0 := by
    intro e
    have a := m.base
    rw [e, zero_dotProduct] at a
    exact zero_ne_one a
  have a : ev M (raw b p M w) = mix b w.val - p :=
    ev_coord h n k (z := mix b w.val - p) (by rw [dotProduct_sub, mix_one m, m.base, sub_self])
  refine ⟨a, fun e => ?_⟩
  rw [e, map_zero] at a
  obtain ⟨q, pos, z, -⟩ := supporting m w
  rw [sub_eq_zero.1 a.symm] at z
  exact pos.ne' z

lemma radial_inj (m : Model L b p ρ) (h : LinearIndependent ℝ M)
    (k : ∀ i, ρ ⬝ᵥ M i = 0) {w v : bdry L} {r : ℝ} (r0 : 0 < r)
    (e : raw b p M w = r • raw b p M v) : w = v := by
  apply ray_inj m r0
  rw [← (radial_spec m h k w).1, ← (radial_spec m h k v).1, e, map_smul]

lemma same_un {x y : EV 4} (hx : x ≠ 0) (hy : y ≠ 0) (e : un x = un y) :
    ∃ r : ℝ, 0 < r ∧ x = r • y := by
  refine ⟨_, mul_pos (un_unit hx).2.1 (inv_pos.2 (un_unit hy).2.1), ?_⟩
  conv_lhs => rw [(un_unit hx).2.2, e]
  unfold un; rw [smul_smul]

lemma radial_homeo (m : Model L b p ρ) (h : LinearIndependent ℝ M)
    (k : ∀ i, ρ ⬝ᵥ M i = 0)
    (cov : ∀ z : EV 5, z ≠ 0 → ρ ⬝ᵥ z = 0 →
      ∃ (w : bdry L) (r : ℝ), 0 < r ∧ z = r • (mix b w.val - p)) :
    ∃ H : bdry L ≃ₜ Sphere4, ∀ w, (H w).val = un (raw b p M w) := by
  let : CompactSpace (bdry L) := compactB L
  have hn := fun w => (radial_spec m h k w).2
  let f : bdry L → Sphere4 := fun w => ⟨_, (un_unit (hn w)).1⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (un_cont ?_ hn) _
    exact coord_cont (M := fun _ : bdry L => M) (z := fun w => mix b w.val - p)
      (fun _ => h) (fun _ => continuous_const)
      ((continuous_finsetSum _ fun F _ =>
        ((continuous_apply F).comp continuous_subtype_val).smul
          (show Continuous (fun _ : bdry L => b F) from continuous_const)).sub continuous_const)
  have bij : Function.Bijective f := by
    constructor
    · intro w v e
      obtain ⟨r, r0, re⟩ := same_un (hn w) (hn v) (congrArg Subtype.val e)
      exact radial_inj m h k r0 re
    · intro u
      have z : ev M u.val ≠ 0 := by
        intro e
        have a := u.property
        rw [ev_inj h (e.trans (map_zero _).symm), zero_dotProduct] at a
        exact zero_ne_one a
      obtain ⟨w, r, r0, rw'⟩ := cov _ z (by
        simp only [ev_eq, dotProduct_sum, dotProduct_smul, k, smul_zero, Finset.sum_const_zero])
      have e : raw b p M w = r⁻¹ • u.val := by
        apply ev_inj h
        rw [(radial_spec m h k w).1, map_smul, rw', smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
      exact ⟨w, Subtype.ext (show un (raw b p M w) = u.val by
        rw [e, un_smul u.property (inv_pos.2 r0)])⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) hf, fun _ => rfl⟩

end radial

def flagFrame (p : EV 5) (b : Fin 4 → EV 5) : Frame := vecCons (b 3 - p) (df b)

def fixed (i : Fin 4) : EV 4 :=
  ![(![1,0,0,-1] : EV 4), ![1,1,0,-1], ![1,0,1,-1], e1] i

lemma flag_coords (p : EV 5) (b : Fin 4 → EV 5) (i : Fin 4) :
    ev (flagFrame p b) (fixed i) = b i - p := by
  fin_cases i <;> simp [ev_eq, flagFrame, df, fixed, e1, Fin.sum_univ_succ]

lemma up_inj {P : M3} (p : P.det ≠ 0) : Function.Injective (PL.M5.up P).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
    ((up_det P).trans_ne p).isUnit)

lemma up_pole (P : M3) : PL.M5.up P *ᵥ e1 = e1 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, PL.M5.up, e1, Fin.sum_univ_succ]

lemma change {M N : Frame} {P : M3} (e : N 0 = M 0)
    (q : ∀ j : Fin 3, N j.succ = ∑ i : Fin 3, P i j • M i.succ)
    (v : EV 4) : ev N v = ev M (PL.M5.up P *ᵥ v) := by
  have a : ∀ i, N i = ∑ j, PL.M5.up P j i • M j := by
    intro i
    fin_cases i
    · simp [PL.M5.up, Fin.sum_univ_succ, e]
    · simpa [PL.M5.up, Fin.sum_univ_succ] using q 0
    · simpa [PL.M5.up, Fin.sum_univ_succ] using q 1
    · simpa [PL.M5.up, Fin.sum_univ_succ] using q 2
  simp only [ev_eq, a, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma flag_li {M N : Frame} {P : M3} (li : LinearIndependent ℝ M) (p : P.det ≠ 0)
    (q : ∀ v, ev N v = ev M (PL.M5.up P *ᵥ v)) : LinearIndependent ℝ N := by
  refine Fintype.linearIndependent_iff.2 fun v hv => ?_
  change ev N v = 0 at hv
  rw [q] at hv
  have k : PL.M5.up P *ᵥ v = 0 := ev_inj li (hv.trans (map_zero (ev M)).symm)
  exact fun i => congrFun (up_inj p (k.trans (Matrix.mulVec_zero (PL.M5.up P)).symm)) i

lemma flag_ker {M N : Frame} {P : M3} {ρ : EV 5}
    (k : ∀ i, ρ ⬝ᵥ M i = 0) (q : ∀ v, ev N v = ev M (PL.M5.up P *ᵥ v)) :
    ∀ i, ρ ⬝ᵥ N i = 0 := by
  intro i
  have e : ev N (Pi.single i 1) = N i := by simp [ev_eq, Pi.single_apply, ite_smul]
  rw [← e, q, ev_eq, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [dotProduct_smul, k, smul_zero]


section flag
variable {U : Type} [Fintype U] {L : Set (Set U)}

lemma interiorFlag {x : U → EV 5} (h0 : Vf x ∅) (h5 : rk x Set.univ = 5)
    (lat : ∀ F, F ∈ L ↔ Vf x F) {K : Fin 4 → Set U}
    (kv : ∀ i, valid L (K i)) (ks : StrictMono K) :
    ∃ (O : Set (bdry L)) (a : bdry L), IsOpen O ∧ a ∈ O ∧
      a ≠ vertex _ (kv 3) ∧ ∀ w ∈ O, ∀ F, w.val F ≠ 0 → F ∈ Set.range K := by
  let O : Set (bdry L) := ⋂ i, {w : bdry L | 0 < w.val (K i)}
  let A := Set.range K
  let χ : Set U → ℝ := fun F => if F ∈ A then 1 else 0
  have nn : ∀ F, 0 ≤ χ F := by
    intro F
    unfold χ
    split <;> norm_num
  have p : 0 < ∑ F, χ F := by
    refine Finset.sum_pos' (fun F _ => nn F) ⟨K 0, Finset.mem_univ _, ?_⟩
    have e : K 0 ∈ A := ⟨0, rfl⟩
    simp [χ, e]
  let w : Set U → ℝ := fun F => (∑ G, χ G)⁻¹ * χ F
  have sw : ∀ F, w F ≠ 0 → F ∈ A := by
    intro F h; by_contra n; simp [w, χ, n] at h
  have hw : w ∈ bdry L := by
    refine ⟨⟨fun F => mul_nonneg (inv_pos.2 p).le (nn F),
      fun F n => ?_, fun F G n => ?_⟩, ?_⟩
    · by_contra e
      obtain ⟨i, rfl⟩ := sw F e
      exact n (kv i)
    · by_contra! e
      obtain ⟨i, rfl⟩ := sw F e.1
      obtain ⟨j, rfl⟩ := sw G e.2
      exact n ((le_total i j).imp (fun h => ks.monotone h) (fun h => ks.monotone h))
    · unfold w; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ p.ne'
  have wo : (⟨w, hw⟩ : bdry L) ∈ O := Set.mem_iInter.2 fun i => by
    change 0 < w (K i)
    have e : K i ∈ A := ⟨i, rfl⟩
    simpa [w, χ, e] using inv_pos.2 p
  refine ⟨O, ⟨w, hw⟩, isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply (K i)).comp continuous_subtype_val), wo, ?_, ?_⟩
  · intro e
    rw [e] at wo
    have v : 0 < (vertex _ (kv 3)).val (K 0) := Set.mem_iInter.1 wo 0
    have ne : K 0 ≠ K 3 := fun eq => (by decide : (0 : Fin 4) ≠ 3) (ks.injective eq)
    simp [vertex, ne] at v
  · intro v hv F f
    have vf := supported v.property.1 f
    have bound : ∀ G, valid L G → 0 < rk x G ∧ rk x G < 5 := by
      intro G g
      have a := face_rk_lt h0 (Set.empty_ssubset.2 g.2.1)
      have b := face_rk_lt ((lat _).1 g.1) (Set.ssubset_univ_iff.2 g.2.2)
      omega
    have lt : StrictMono (fun i => rk x (K i)) :=
      fun i j ij => face_rk_lt ((lat _).1 (kv i).1) (ks ij)
    obtain ⟨i, hi⟩ : ∃ i, rk x F = rk x (K i) := by
      have b := bound F vf
      have c := bound _ (kv 0)
      have d := bound _ (kv 3)
      have k1 : rk x (K 0) < rk x (K 1) := lt (by decide : (0 : Fin 4) < 1)
      have k2 : rk x (K 1) < rk x (K 2) := lt (by decide : (1 : Fin 4) < 2)
      have k3 : rk x (K 2) < rk x (K 3) := lt (by decide : (2 : Fin 4) < 3)
      by_contra! n
      have := n 0; have := n 1; have := n 2; have := n 3
      omega
    refine ⟨i, ?_⟩
    have vi : 0 < v.val (K i) := Set.mem_iInter.1 hv i
    rcases comparable v.property.1 f vi.ne' with h|h
    · by_contra n
      exact (face_rk_lt ((lat _).1 vf.1) (lt_of_le_of_ne h (Ne.symm n))).ne hi
    · by_contra n
      exact (face_rk_lt ((lat _).1 (kv i).1) (lt_of_le_of_ne h n)).ne hi.symm

variable {S J : Type} [TopologicalSpace S] [Fintype J]

lemma points (y0 : S) (j0 : J) (f : J → bdry L) (fi : Function.Injective f)
    (b : S → Set U → EV 5) (p ρ : S → EV 5) (M : S → Frame)
    (m : ∀ y, Model L (b y) (p y) (ρ y))
    (li : ∀ y, LinearIndependent ℝ (M y)) (ker : ∀ y i, ρ y ⬝ᵥ M y i = 0)
    (bc : ∀ F, Continuous fun y => b y F) (pc : Continuous p)
    (mc : ∀ i, Continuous fun y => M y i)
    (cov : ∀ z : EV 5, z ≠ 0 → ρ y0 ⬝ᵥ z = 0 →
      ∃ (w : bdry L) (r : ℝ), 0 < r ∧ z = r • (mix (b y0) w.val - p y0))
    (K : Fin 4 → Set U) (eq : ∀ y, M y = flagFrame (p y) (b y ∘ K))
    (O : Set (bdry L)) (a : bdry L) (ho : IsOpen O) (ha : a ∈ O) (ne : a ≠ f j0)
    (supp : ∀ w ∈ O, ∀ F, w.val F ≠ 0 → F ∈ Set.range K)
    (ref : ∀ y, mix (b y) (f j0).val = b y (K 3))
    {P : S → M3} (nul : NullG {g : I × S → ℝ | Continuous g} P) :
    NullPts j0 (fun j y => un (PL.M5.up (P y) *ᵥ raw (b y) (p y) (M y) (f j))) := by
  let R (y : S) (w : bdry L) := raw (b y) (p y) (M y) w
  have spec := fun y => radial_spec (m y) (li y) (ker y)
  have e : ∀ y, R y (f j0) = e1 := by
    intro y
    apply ev_inj (li y)
    unfold R
    rw [(spec y _).1, ref, ev_pole, eq]
    rfl
  have fix : ∀ w ∈ O, ∀ y, R y w = R y0 w := by
    intro w hw
    have ex : ∀ F, ∃ v, ∀ y, w.val F ≠ 0 → ev (M y) v = b y F - p y := by
      intro F
      by_cases n : w.val F = 0
      · exact ⟨0, fun _ h => (h n).elim⟩
      obtain ⟨i, rfl⟩ := supp w hw F n
      exact ⟨fixed i, fun y _ => by rw [eq]; exact flag_coords _ (b y ∘ K) i⟩
    choose v hv using ex
    have val : ∀ y, R y w = ∑ F, w.val F • v F := by
      intro y
      apply ev_inj (li y)
      unfold R
      rw [(spec y _).1, map_sum]
      have a' : ∑ F, w.val F • p y = p y := by
        rw [← Finset.sum_smul, w.property.2, one_smul]
      unfold mix
      conv_lhs => rhs; rw [← a']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases n : w.val F = 0
      · simp [n]
      rw [map_smul, hv F y n, smul_sub]
    exact fun y => (val y).trans (val y0).symm
  obtain ⟨H, hh⟩ := radial_homeo (m y0) (li y0) (ker y0) cov
  have hp : H (f j0) = pole := Subtype.ext ((hh _).trans
    ((congrArg un (e y0)).trans un_e1))
  obtain ⟨r, rc, r1, r0, rp, ri⟩ := shrink H j0 f fi hp ho ha
    (fun h => ne (H.injective (h.trans hp.symm)))
  obtain ⟨Q, A, ac, ad, a0, a1⟩ := nul
  let D (j : J) (z : I × S) := PL.M5.up (A z) *ᵥ R z.2 (r j z.1)
  have nd : ∀ j z, D j z ≠ 0 := fun j z h =>
    (spec z.2 (r j z.1)).2
      (up_inj (ad z) (h.trans (Matrix.mulVec_zero (PL.M5.up (A z))).symm))
  have dif : ∀ i j, i ≠ j → ∀ z, un (D i z) ≠ un (D j z) := by
    intro i j ij z h
    obtain ⟨t, tp, et⟩ := same_un (nd i z) (nd j z) h
    unfold D at et
    rw [← Matrix.mulVec_smul] at et
    exact ij (ri z.1 (radial_inj (m z.2) (li z.2) (ker z.2) tp (up_inj (ad z) et)))
  refine ⟨fun j => un (PL.M5.up Q *ᵥ R y0 (r j 0)), fun j z => un (D j z),
    fun j _ => un_cont ?_ (nd j), fun j hj z => ⟨(un_unit (nd j z)).1, ?_⟩,
    fun i j _ _ => dif i j, fun j hj y => ?_, fun j _ y => ?_⟩
  · have ca : Continuous fun z => PL.M5.up (A z) :=
      continuous_matrix (up_F (cont_cls (I × S)) (P := A) ac)
    refine ca.matrix_mulVec (coord_cont (M := fun z : I × S => M z.2)
      (z := fun z => mix (b z.2) (r j z.1).val - p z.2)
      (fun z => li z.2) (fun i => (mc i).comp continuous_snd) ?_)
    exact (continuous_finsetSum _ fun F _ => ((continuous_apply F).comp
      (continuous_subtype_val.comp ((rc j).comp continuous_fst))).smul
        ((bc F).comp continuous_snd)).sub (pc.comp continuous_snd)
  · have q := dif j j0 hj z
    have d : D j0 z = e1 := by unfold D; rw [rp, e, up_pole]
    rwa [d, un_e1] at q
  · change un (PL.M5.up (A (0,y)) *ᵥ R y (r j 0)) = _
    rw [a0, fix _ (r0 j hj)]
  · change un (PL.M5.up (A (1,y)) *ᵥ R y (r j 1)) = _
    rw [a1, r1]

end flag

section pairs
variable {S : Type} [TopologicalSpace S]

def pairBlock (G : M3) (i : Fin 2) : M4 := if i = 0 then 1 else PL.M5.bl G

lemma pairNul {G : S → M3} (h : NullG {f : I × S → ℝ | Continuous f} G) :
    NullW (0 : Fin 2) {f : I × S → ℝ | Continuous f} (fun i y => pairBlock (G y) i) := by
  obtain ⟨K, H, hc, hd, h0, h1⟩ := h
  refine ⟨pairBlock K, fun i z => pairBlock (H z) i, fun i a b => ?_, fun i z => ?_,
    fun _ => rfl, fun z i j h t ht e => ?_,
    fun i y => congrArg (fun M => pairBlock M i) (h0 y),
    fun i y => congrArg (fun M => pairBlock M i) (h1 y)⟩
  · by_cases e : i = 0
    · simp only [pairBlock, ite_eq_left e]
      exact continuous_const
    simp only [pairBlock, ite_eq_right e]
    exact (bl_cont (G := H) hc).matrix_elem a b
  · by_cases e : i = 0
    · simp [pairBlock, e]
    have d : (PL.M5.bl (H z)).det = -(H z).det := by
      simp [PL.M5.bl, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    simp only [pairBlock, ite_eq_right e, d]
    exact neg_ne_zero.mpr (hd z)
  · have v := congrFun e 0
    fin_cases i <;> fin_cases j <;> simp [pairBlock, PL.M5.bl] at h v <;> linarith

lemma pairOm {W : Fin 2 → Type} [∀ i, Fintype (W i)]
    {g : S → ∀ i, W i → EV 5} {l : Fin 2 → S → EV 5} {a b c d : ∀ i, W i}
    (pos : ∀ y, PosM (g y) (fun i => l i y)) {G : S → M3}
    (rel : ∀ y j, PT4.Jl.frm (l 0 y) (g y 1) (a 1) (b 1) (c 1) (d 1) j =
      ∑ i, G y i j • PT4.Jl.frm (l 1 y) (g y 0) (a 0) (b 0) (c 0) (d 0) i) :
    IsOm (stdD l g a b c d) g 0 (fun i y => pairBlock (G y) i) := by
  intro y i n
  let D := stdD l g a b c d
  fin_cases i
  · change D.M g y 0 n = ∑ i, (1 : M4) i n • D.M g y 0 i
    simp [Matrix.one_apply, ite_smul]
  change D.M g y 1 n = ∑ i, PL.M5.bl (G y) i n • D.M g y 0 i
  have n0 : nr (D.ρ y) (g y 0) = nr (l 1 y) (g y 0) := by
    funext v
    simp [D, stdD, nr, sgm, Fin.sum_univ_two, add_dotProduct, (pos y).z]
  have n1 : nr (D.ρ y) (g y 1) = nr (l 0 y) (g y 1) := by
    funext v
    simp [D, stdD, nr, sgm, Fin.sum_univ_two, add_dotProduct, (pos y).z]
  have e0 : D.M g y 1 0 = -D.M g y 0 0 := by
    change D.c 1 y - D.p y = -(D.c 0 y - D.p y)
    have ep : D.p y = (2 : ℝ)⁻¹ • (D.c 0 y + D.c 1 y) := by
      simp [D, stdD, pM, Fin.sum_univ_two]
    rw [ep]
    module
  have er : ∀ j : Fin 3, D.M g y 1 j.succ = ∑ k : Fin 3, G y k j • D.M g y 0 k.succ := by
    intro j
    change PT4.Jl.frm (D.ρ y) (g y 1) (a 1) (b 1) (c 1) (d 1) j =
      ∑ k, G y k j • PT4.Jl.frm (D.ρ y) (g y 0) (a 0) (b 0) (c 0) (d 0) k
    simpa only [PT4.Jl.frm, n0, n1] using rel y j
  fin_cases n
  · simpa [PL.M5.bl, Fin.sum_univ_succ] using e0
  · simpa [PL.M5.bl, Fin.sum_univ_succ] using er 0
  · simpa [PL.M5.bl, Fin.sum_univ_succ] using er 1
  · simpa [PL.M5.bl, Fin.sum_univ_succ] using er 2

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]
  {g : S → ∀ j, V j → EV 5} {L : ∀ j, Set (Set (V j))}
  {D : Dat S J V} {A : J → S → M4}

lemma comparePair (gc : ∀ j v i, Continuous fun y => g y j v i)
    (K : ∀ y j, Fac3 (L j) (g y j))
    (sd : IsCh {f : S → ℝ | Continuous f} L g D)
    {j0 j : J} (hj : j ≠ j0) (om : IsOm D g j0 A)
    {G : S → M3}
    (rel : ∀ y k, PT4.Jl.frm (D.l j0 y) (g y j) (D.a j) (D.b j) (D.c' j) (D.d j) k =
      ∑ i, G y i k • PT4.Jl.frm (D.l j y) (g y j0) (D.a j0) (D.b j0) (D.c' j0) (D.d j0) i)
    (ng : NullG {f : I × S → ℝ | Continuous f} G) :
    NullG {f : I × S → ℝ | Continuous f} (fun y => gam (A j y)) := by
  let u : Fin 2 → J := ![j0, j]
  have inj : Function.Injective u := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [u, hj, Ne.symm hj]
  let W := fun i => V (u i)
  letI : ∀ i, Fintype (W i) := fun i => ‹∀ j, Fintype (V j)› (u i)
  let g' : S → ∀ i, W i → EV 5 := fun y i => g y (u i)
  let L' := fun i => L (u i)
  let E : Dat S (Fin 2) W := ⟨fun i => D.l (u i), D.ρ, fun i => D.c (u i), D.p,
    fun i => D.a (u i), fun i => D.b (u i), fun i => D.c' (u i), fun i => D.d (u i)⟩
  have ep : ∀ y, PosM (g' y) (fun i => E.l i y) :=
    fun y => ⟨fun i => (sd.ch y).pos.z (u i), fun i k h => (sd.ch y).pos.p (u i) (u k) (fun e => h (inj e))⟩
  have se : IsCh {f : S → ℝ | Continuous f} L' g' E :=
    ⟨fun i => sd.lF (u i), sd.sF, fun i => sd.cF (u i), sd.pF,
      fun y => ⟨ep y, fun i => (sd.ch y).sg (u i), fun i => (sd.ch y).c1 (u i),
        (sd.ch y).p1, fun i => (sd.ch y).cz (u i),
        fun i k h => (sd.ch y).cp (u i) (u k) (fun e => h (inj e)), fun i => (sd.ch y).pp (u i)⟩,
      fun i => sd.cor (u i)⟩
  let A' := fun i => A (u i)
  have oa : IsOm E g' 0 A' := fun y i n => om y (u i) n
  have K' : ∀ y i, Fac3 (L' i) (g' y i) := fun y i => K y (u i)
  have ch := choices_continuous (by simp : 2 ≤ Fintype.card (Fin 2)) 0
    (g := g') (L := L') (fun i => gc (u i)) K'
  have st := ch.1.1 E.l E.a E.b E.c' E.d se.lF ep se.cor
  have op := pairOm (g := g') (l := E.l) (a := E.a) (b := E.b) (c := E.c') (d := E.d)
    (G := G) ep rel
  have nw := (ch.2.1 _ _ _ _ st se op oa).1 (pairNul ng)
  obtain ⟨B, ⟨ob, cb, wb⟩, -⟩ := ch.1.2 E se
  have eq := om_uniq K' se ob oa
  subst B
  exact ((PL.M5.split (B := A') 0 cb (fun y => (wb y).1) (fun i y => (wb y).2.1 i)
    (fun y => (wb y).2.2)).1 nw).2 1 (by decide)

end pairs

section geometry
variable {S U J : Type} [Fintype U] [Fintype J] {V : J → Type}
  [∀ j, Fintype (V j)] [TopologicalSpace S]

lemma sum_image_indicator {W E : Type} [Fintype W] [AddCommMonoid E]
    {e : W → U} (inj : Function.Injective e) (Z : Set W) (f : U → E) :
    (∑ u, if u ∈ e '' Z then f u else 0) = ∑ v, if v ∈ Z then f (e v) else 0 := by
  symm
  refine Fintype.sum_of_injective e inj _ _ (fun u hu => ?_) fun v => ?_
  · exact ite_eq_right (fun h => hu (Set.image_subset_range _ _ h))
  · have eq : e v ∈ e '' Z ↔ v ∈ Z := by
      constructor
      · rintro ⟨u, hu, he⟩
        rwa [← inj he]
      exact fun hv => ⟨v, hv, rfl⟩
    simp only [eq]

lemma mean_image {W : Type} [Fintype W] {e : W → U} (inj : Function.Injective e)
    (ρ : EV 5) (x : U → EV 5) (Z : Set W) :
    pm ρ x (e '' Z) = pm ρ (fun v => x (e v)) Z := by
  unfold pm wt
  rw [sum_image_indicator inj Z (fun _ => (1 : ℝ)), sum_image_indicator inj Z (nr ρ x)]
  rfl

lemma mean_range {W : Type} [Fintype W] {e : W → U} (inj : Function.Injective e)
    (ρ : EV 5) (x : U → EV 5) :
    pm ρ x (Set.range e) =
      (Fintype.card W : ℝ)⁻¹ • ∑ v, nr ρ (fun v => x (e v)) v := by
  rw [← Set.image_univ, mean_image inj]
  simp [pm, wt]

lemma fullPoly {x : S → U → EV 5}
    (X : PL.M5.Fam {f : S → ℝ | Continuous f} x) (y : S) : PU6.HPoly (x y) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    have a := X.sp y
    unfold rk at a
    rw [Set.image_univ] at a
    rw [finrank_fin_fun]
    exact a
  · obtain ⟨q, -, qp⟩ := X.pt y
    exact ⟨q, fun i => qp i (by simp)⟩
  · obtain ⟨q, qz, qp⟩ := X.vt y i
    exact ⟨q, qz i rfl, fun j hj => qp j hj⟩

lemma innerPoint [Nontrivial J] {x : U → EV 5} {e : ∀ j, V j → U}
    (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v')
    (h : ∀ j, Fct x (e j)) (a : ∀ j, V j) (sp : rk x Set.univ = 5)
    {ρ : EV 5} (s : ∀ v, 0 < ρ ⬝ᵥ x v)
    {F : Set U} (hf : Vf x F) (pr : F ≠ Set.univ)
    {q : EV 5} (q0 : ∀ v ∈ F, q ⬝ᵥ x v = 0) (q1 : ∀ v, v ∉ F → 0 < q ⬝ᵥ x v) :
    0 < q ⬝ᵥ ps ρ (fun j v => x (e j v)) := by
  obtain ⟨i, j, ij⟩ := exists_pair_ne J
  have ex : ∃ k v, e k v ∉ F := by
    by_contra! bad
    have sub : Set.range (e i) ⊆ F := by rintro _ ⟨v, rfl⟩; exact bad i v
    have lt : Set.range (e i) ⊂ F := by
      refine ⟨sub, fun z => ?_⟩
      obtain ⟨v, eq⟩ := z (bad j (a j))
      exact hd i j ij v (a j) eq
    have r := face_rk_lt (h i).face lt
    have t := face_rk_lt hf (Set.ssubset_univ_iff.2 pr)
    have := (h i).rk4
    omega
  obtain ⟨k, v, hv⟩ := ex
  have pn : ∀ j (w : V j), 0 ≤ q ⬝ᵥ nr ρ (fun v => x (e j v)) w := by
    intro j w
    rw [nr, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg (inv_pos.2 (s _)).le ?_
    by_cases z : e j w ∈ F
    · exact (q0 _ z).ge
    exact (q1 _ z).le
  haveI : Nonempty (V k) := ⟨v⟩
  unfold ps cs
  rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos))
    (Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩)
  · rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun w _ => pn j w))
  · rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    refine mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos))
      (Finset.sum_pos' (fun w _ => pn k w) ⟨v, Finset.mem_univ _, ?_⟩)
    rw [nr, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 (s _)) (q1 _ hv)

lemma model_of {x : U → EV 5} {L : Set (Set U)} {p ρ : EV 5}
    (lat : ∀ F, F ∈ L ↔ Vf x F) (s : ∀ v, 0 < ρ ⬝ᵥ x v) (p1 : ρ ⬝ᵥ p = 1)
    (inter : ∀ F, Vf x F → F ≠ Set.univ → ∀ q : EV 5,
      (∀ v ∈ F, q ⬝ᵥ x v = 0) → (∀ v, v ∉ F → 0 < q ⬝ᵥ x v) → 0 < q ⬝ᵥ p) :
    Model L (pm ρ x) p ρ := by
  refine ⟨fun F h => pm_one s h.2.1, p1, fun F f pr => ?_⟩
  obtain ⟨q, q0, q1⟩ := fc_vf.1 ((lat _).1 f)
  refine ⟨q, inter F ((lat _).1 f) pr q q0 q1, fun G _ =>
    ⟨fun sub => pm_zero fun v hv => q0 _ (sub hv), fun n => ?_⟩⟩
  obtain ⟨v, hv, hn⟩ := Set.not_subset.1 n
  refine pm_pos s (fun w => ?_) ⟨v, hv, q1 v hn⟩
  by_cases h : w ∈ F
  · exact (q0 w h).ge
  exact (q1 w h).le

lemma imageFlag {W : Type} [Fintype W] {e : W → U} (inj : Function.Injective e)
    {A : Set (Set W)} {Z : ℕ → Set W} (h : FlagL A Z) :
    StrictMono (fun i : Fin 4 => e '' Z (i.val + 1)) := by
  intro i j ij
  have a := h.lt (i.val+1) (j.val+1) (by omega) (by omega)
  refine ⟨Set.image_mono a.1, fun k => a.2 ?_⟩
  intro v hv
  obtain ⟨w, hw, ew⟩ := k ⟨v, hv, rfl⟩
  rwa [← inj ew]

lemma pm_cont {x : S → U → EV 5} {ρ : S → EV 5}
    (X : PL.M5.Fam {f : S → ℝ | Continuous f} x)
    (rc : ∀ i, Continuous fun y => ρ y i) (s : ∀ y v, 0 < ρ y ⬝ᵥ x y v)
    (F : Set U) : Continuous fun y => pm (ρ y) (x y) F := by
  have nc : ∀ v, Continuous fun y => nr (ρ y) (x y) v :=
    fun v => continuous_pi (nr_cv (cont_cls S) X.cF rc s v)
  have hsum : Continuous fun y : S =>
      ∑ v : U, if v ∈ F then nr (ρ y) (x y) v else (0 : EV 5) := by
    refine continuous_finsetSum _ fun v _ => ?_
    by_cases hv : v ∈ F
    · simpa only [ite_eq_left hv] using nc v
    simp only [ite_eq_right hv]
    exact continuous_const
  exact (continuous_const : Continuous fun _ : S => (wt F)⁻¹).smul hsum

end geometry

section
open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.GConv (Vf rk vf_univ face_rk_lt)
open PT4.Jk (HCls KCls bc VF)
open PT4.Jo (M5 Ok colM bs flw Chn)
open PL.M5 (Fam)
variable {S U J : Type} [Fintype U] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [TopologicalSpace S]

theorem disjoint_facets_short {x : S → U → EV 5} (X : Fam {f : S → ℝ | Continuous f} x) (J2 : 2 ≤ Fintype.card J) (j0 : J) {e : ∀ j, V j → U} (ie : ∀ j, Function.Injective (e j)) (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (h : ∀ y j, Fct (x y) (e j))
    {L : ∀ j, Set (Set (V j))} (hL : ∀ y j Z, Z ∈ L j ↔ Vf (x y) (e j '' Z)) {l : J → S → EV 5} (lc : ∀ j, Continuous (l j)) (P : ∀ y, PosM (fun j v => x y (e j v)) fun j => l j y)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    (∃! A : J → S → M4, IsOm (stdD l (fun y j v => x y (e j v)) a b c d) (fun y j v => x y (e j v)) j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A) ∧
    ∀ D A, IsCh {f : S → ℝ | Continuous f} L (fun y j v => x y (e j v)) D → IsOm D (fun y j v => x y (e j v)) j0 A → NullW j0 {f : I × S → ℝ | Continuous f} A := by
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  let g : S → ∀ j, V j → EV 5 := fun y j v => x y (e j v)
  let D := stdD l g a b c d
  have K : ∀ y j, Fac3 (L j) (g y j) :=
    fun y j => fct_fac (ie j) (X.pt y) (X.vt y) (h y j) (hL y j)
  have gc : ∀ j v i, Continuous fun y => g y j v i := fun j v i => X.cF (e j v) i
  have ch := choices_continuous J2 j0 gc K
  have sd : IsCh {f : S → ℝ | Continuous f} L g D :=
    ch.1.1 l a b c d (fun j i => (continuous_apply i).comp (lc j)) P
      (fun j => ⟨B j, B' j, C j⟩)
  obtain ⟨A, ⟨om, ac, aw⟩, -⟩ := ch.1.2 D sd
  suffices ns : NullW j0 {f : I × S → ℝ | Continuous f} A by
    exact ⟨⟨A, ⟨om, ns⟩, fun A' o => om_uniq K sd o.1 om⟩,
      fun D' A' sd' o => (ch.2.1 _ _ _ _ sd sd' om o).1 ns⟩
  apply (PL.M5.split (B := A) j0 ac (fun y => (aw y).1) (fun j y => (aw y).2.1 j)
    (fun y => (aw y).2.2)).2
  constructor
  case right =>
    intro j hj
    have pos : ∀ y, Pos2 (g y j0) (g y j) (l j y) (l j0 y) :=
      fun y => ⟨(P y).p j j0 hj, (P y).z j0, (P y).z j, (P y).p j0 j hj.symm⟩
    obtain ⟨G, ⟨rel, -, -, ng⟩, -⟩ := (PL.M5.two_facets X (ie j0) (ie j)
      (hd j0 j hj.symm) (fun y => h y j0) (fun y => h y j) (fun y => hL y j0)
      (fun y => hL y j) (lc j) (lc j0) pos (C j0) (C j)).2
    exact comparePair gc K sd hj om (G := G) rel ng
  rcases isEmpty_or_nonempty S with emp | ne
  · exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => continuous_const,
      fun _ _ z => emp.elim z.2, fun _ _ _ _ _ z => emp.elim z.2,
      fun _ _ y => emp.elim y, fun _ _ y => emp.elim y⟩
  letI : Nonempty S := ne
  let y0 := Classical.choice ne
  let T : Set (Set U) := {F | Vf (x y0) F}
  have lat : ∀ y F, F ∈ T ↔ Vf (x y) F :=
    fun y F => ⟨X.one y0 y F, X.one y y0 F⟩
  have scale : ∀ y u, 0 < D.ρ y ⬝ᵥ x y u := by
    intro y u
    have sign : ∀ j, (u ∈ Set.range (e j) → l j y ⬝ᵥ x y u = 0) ∧
        (u ∉ Set.range (e j) → 0 < l j y ⬝ᵥ x y u) := by
      intro j
      obtain ⟨i, hi⟩ := exists_ne j
      exact form_sign (K y j) (h y j).face (e' := e i) (l1 := l i y) (l2 := l j y)
        ⟨(P y).p i j hi, (P y).z j, (P y).z i, (P y).p j i hi.symm⟩
        (a i) (hd j i hi.symm) u
    obtain ⟨i, j, ij⟩ := exists_pair_ne J
    obtain ⟨k, hk⟩ : ∃ k, u ∉ Set.range (e k) := by
      by_contra! bad
      obtain ⟨v, ev⟩ := bad i
      obtain ⟨w, ew⟩ := bad j
      exact hd i j ij v w (ev.trans ew.symm)
    change 0 < (∑ j, l j y) ⬝ᵥ x y u
    rw [sum_dotProduct]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ _, (sign k).2 hk⟩
    by_cases q : u ∈ Set.range (e j)
    · exact ((sign j).1 q).ge
    exact ((sign j).2 q).le
  let bF := fun y => pm (D.ρ y) (x y)
  have inter : ∀ y F, Vf (x y) F → F ≠ Set.univ → ∀ q : EV 5,
      (∀ v ∈ F, q ⬝ᵥ x y v = 0) → (∀ v, v ∉ F → 0 < q ⬝ᵥ x y v) → 0 < q ⬝ᵥ D.p y :=
    fun y _ hf pr q q0 q1 => innerPoint hd (h y) a (X.sp y) (scale y) hf pr q0 q1
  have m : ∀ y, Model T (bF y) (D.p y) (D.ρ y) :=
    fun y => model_of (lat y) (scale y) (sd.ch y).p1 (inter y)
  letI : Fintype (Ft T) := Fintype.ofFinite _
  obtain ⟨q, fam⟩ := PT4.Jl.fam_of (cont_cls S) (n := 3) (x := x) (L := T)
    X.cF (fullPoly X) (fun y F => (fc_vf (x := x y) (Z := F)).symm.trans (lat y F).symm)
  have qp : ∀ i, 0 < q y0 i ⬝ᵥ D.p y0 := by
    intro i
    apply inter y0 i.val ((lat y0 _).1 i.property.1) i.property.2.1
    · exact fun v hv => (fam.tab y0 i v).2 hv
    exact fun v hv => lt_of_le_of_ne ((fam.pol y0).nn i v)
      (fun e => hv ((fam.tab y0 i v).1 e.symm))
  have cov := fun (z : EV 5) => cover (fam.pol y0) (scale y0) (lat y0) (m y0) qp (z := z)
  have fv : ∀ j, valid T (Set.range (e j)) := by
    intro j
    refine ⟨(h y0 j).face, ⟨_, a j, rfl⟩, fun r => ?_⟩
    have eq := (h y0 j).rk4
    rw [r, X.sp] at eq
    omega
  let f : J → bdry T := fun j => vertex _ (fv j)
  have fi : Function.Injective f := by
    intro i j he
    by_contra ij
    have r : Set.range (e i) ≠ Set.range (e j) := by
      intro eij
      obtain ⟨v, hv⟩ := (show e i (a i) ∈ Set.range (e j) by
        rw [← eij]; exact ⟨_, rfl⟩)
      exact hd i j ij _ v hv.symm
    have z := congrFun (congrArg (fun v : bdry T => v.val) he) (Set.range (e i))
    simp [f, vertex, r] at z
  let Z := zc (a j0) (b j0) (B j0)
  let F : Fin 4 → Set U := fun i => e j0 '' Z (i.val + 1)
  have flag : FlagL (L j0) Z := ch_flag (K y0 j0) (cor_ch (K y0 j0) (C j0))
  have ks : StrictMono F := imageFlag (ie j0) flag
  have last : F 3 = Set.range (e j0) := by
    change e j0 '' Set.univ = Set.range (e j0)
    rw [Set.image_univ]
  have vf : ∀ i, valid T (F i) := by
    intro i
    obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset
      (flag.lt 0 (i.val+1) (by omega) (by omega))
    refine ⟨(hL y0 j0 (Z (i.val+1))).1 (flag.mem (i.val+1) (by omega)), ⟨_, v, hv, rfl⟩, ?_⟩
    have sub : F i ⊆ Set.range (e j0) := Set.image_subset_range _ _
    intro e'
    rw [e'] at sub
    exact (fv j0).2.2 (Set.Subset.antisymm (Set.subset_univ _) sub)
  have ref : f j0 = vertex _ (vf 3) := by
    apply Subtype.ext
    change (Pi.single (Set.range (e j0)) (1 : ℝ) : Set U → ℝ) = Pi.single (F 3) 1
    rw [last]
  obtain ⟨O, w, ho, hw, wn, supp⟩ := interiorFlag (X.pt y0) (X.sp y0) (lat y0) vf ks
  have bfc : ∀ H, Continuous fun y => bF y H := pm_cont (ρ := D.ρ) X sd.sF scale
  have pcont : Continuous D.p := continuous_pi sd.pF
  have centre : ∀ y j, bF y (Set.range (e j)) = D.c j y :=
    fun y j => mean_range (ie j) (D.ρ y) (x y)
  have means : ∀ y, bF y ∘ F = tup (D.ρ y) (g y j0) Z :=
    fun y => funext fun i => mean_image (ie j0) (D.ρ y) (x y) (Z (i.val+1))
  let M := fun y => flagFrame (D.p y) (bF y ∘ F)
  have mc : ∀ i, Continuous fun y => M y i := by
    intro i
    fin_cases i
    exacts [(bfc (F 3)).sub pcont, (bfc (F 1)).sub (bfc (F 0)),
      (bfc (F 2)).sub (bfc (F 0)), (bfc (F 3)).sub (bfc (F 0))]
  obtain ⟨_, -, R, nr, er⟩ := PT4.Jl.cor_flag (hc_cont S) (g := fun y => g y j0)
    (l := D.ρ) (gc j0) sd.sF (fun y => K y j0) (fun y => (sd.ch y).sg j0) (C j0)
  have chg : ∀ y v, ev (M y) v = ev (D.M g y j0) (PL.M5.up (R y) *ᵥ v) := by
    intro y
    refine MarkedFacetsShort.PointNecessity.change (M := D.M g y j0) (N := M y) (P := R y) ?_ ?_
    · change bF y (F 3) - D.p y = D.c j0 y - D.p y
      rw [last, centre]
    · intro i
      change df (bF y ∘ F) i = _
      rw [means]
      exact er y i
  have li : ∀ y, LinearIndependent ℝ (D.M g y j0) :=
    fun y => mG_li (j := j0) (a := a) (b := b) (c' := c) (d := d) (K y) (sd.ch y) (C j0)
  have ml : ∀ y, LinearIndependent ℝ (M y) :=
    fun y => flag_li (li y) (nullG_det nr.nullG y) (chg y)
  have mk : ∀ y i, D.ρ y ⬝ᵥ M y i = 0 := fun y =>
    flag_ker (mG_ker (sd.ch y) a b c d j0) (chg y)
  have col : ∀ j y, PL.M5.up (R y) *ᵥ raw (bF y) (D.p y) (M y) (f j) = fcol (A j y) := by
    intro j y
    apply ev_inj (li y)
    rw [← chg, (radial_spec (m y) (ml y) (mk y) (f j)).1]
    have z : mix (bF y) (f j).val = D.c j y := (mix_v _ _ (fv j)).trans (centre y j)
    rw [z]
    exact om y j 0
  have n := points y0 j0 f fi bF D.p D.ρ M m ml mk bfc pcont mc
    cov F (fun _ => rfl) O w ho hw
    (fun e => wn (e.trans ref)) supp
    (fun y => by rw [ref, mix_v]) nr.nullG
  simpa only [col] using n

end
end
end MarkedFacetsShort.PointNecessity
