/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CutShape

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A point of T(ϑ) is a vertex if and only if only the vector 0 is orthogonal to all tight rows (`vertex_iff`). If T(ϑ) is simple, the tight rows are independent, so at a vertex there are exactly D of them (`simp_indep`, `card_of`). Simplicity holds for all data near (a, 1) (`simp_near`).
Let I be the tight set of a vertex z_0 of T. The D rows of I are independent, so for near data they have one solution z near z_0, and the other inequalities stay strict at z. So I is the tight set of a vertex (`vertex_stays`).
Let I be another set. If I is tight at a point of T, its rows are independent; if near data have a vertex with the tight set I, then I has D elements, so I is the whole tight set at that point of T, and the point is a vertex of T, a contradiction. If I is not tight at any point of T and contains some a^r, then the points with I tight lie in one compact box for near data, and by compactness there are none.
If I contains no a^r, a vertex with the tight set I is the point 0, but 0 is not in T(ϑ) (`vertex_old`). There are finitely many I, so all this holds in one ball of radius δ around (a, 1). Let κ₀ = min(δ/8, 1/2) and ρ ≤ κ₀. If α^r is tight at z, then (m - ρ) z_s ≤ ⟨α^r, z⟩ = ϑ^r ≤ 1 + 5κ₀.

=== FIDELITY
Printed (after Step 4.d): "There is a number κ₀ ∈ (0,1) such that for ϑ near [1,1+4κ₀]^R the polyhedron T(ϑ) is simple, with the same sets of tight inequalities at its vertices as T; and this stays true for vectors near the a^r. If some a^r is tight at z ∈ T(ϑ), then z_s ≤ β (s=1,…,D), β := (1+5κ₀)/(smallest entry of the a^r). We enlarge β a little, so that this holds also for vectors near the a^r."
Lean: `kappa_zero`. The vectors a^r have the names r in `Fin 3 ⊕ μ`, so there are at least three, as in the library; they have positive entries, all at least m, and T is simple; no other property of Step 4.d is used. With m the smallest entry this is the printed β. `Simp` (library): at each point of T(ϑ) the linear parts of the tight inequalities are independent. A vertex is an extreme point. `tightAt`
names the tight inequalities, z_s ≥ 0 by s and ⟨a^r, z⟩ ≥ ϑ^r by r. "Near" is: each number differs by less than ρ, and each ϑ^r is in (1-ρ, 1+4κ₀+ρ). For the vectors a^r the bound is β, for near vectors any number β' > β. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `kappa_zero` STRONGER than the text after Step 4.d: for any vectors with positive entries, at least three, for which T is simple.

=== STATEMENTS
`row_inl` `row_inr` `mem_cutSet` `mem_tight` `vertex_iff` `simp_indep` `card_of` `row_cont` `rhs_cont` `vertex_stays` `vertex_old` `coord_le` `kappa_zero`
-/

set_option linter.unusedSectionVars false

open Module Matrix Filter Topology PLM3

namespace MarkedFacets.Marked

variable {D : ℕ} {μ : Type} [Fintype μ]

/-- **The polyhedron `T(ϑ)`** of the vectors `α^r`: `z ≥ 0` and `⟨α^r, z⟩ ≥ ϑ^r` for all `r`. -/
def cutSet (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Set (Fin D → ℝ) := {z | (∀ s, 0 ≤ z s) ∧ ∀ r, b r ≤ ∑ s, α r s * z s}

/-- The set of the inequalities that are tight at `z`: `z_s ≥ 0` has the name `inl s`, and `⟨α^r, z⟩ ≥ ϑ^r` has the name `inr r`. -/
def tightAt (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) (z : Fin D → ℝ) : Set (Fin D ⊕ (Fin 3 ⊕ μ)) := {i | Sum.elim (fun s => z s = 0) (fun r => ∑ s, α r s * z s = b r) i}

/-- **The sets of tight inequalities at the vertices of `T(ϑ)`.** A vertex is an extreme point. -/
def vertexSets (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Set (Set (Fin D ⊕ (Fin 3 ⊕ μ))) := {I | ∃ z ∈ (cutSet α b).extremePoints ℝ, tightAt α b z = I}

/-- the rows: the linear parts of all inequalities -/
def row (α : Fin 3 ⊕ μ → Fin D → ℝ) : Fin D ⊕ (Fin 3 ⊕ μ) → Fin D → ℝ := Sum.elim (fun s => Pi.single s 1) α

/-- the right sides -/
def rhs (b : Fin 3 ⊕ μ → ℝ) : Fin D ⊕ (Fin 3 ⊕ μ) → ℝ := Sum.elim (fun _ => 0) b

theorem row_inl (α : Fin 3 ⊕ μ → Fin D → ℝ) (s : Fin D) (z : Fin D → ℝ) : row α (.inl s) ⬝ᵥ z = z s := by simp [row]

theorem row_inr (α : Fin 3 ⊕ μ → Fin D → ℝ) (r) (z : Fin D → ℝ) : row α (.inr r) ⬝ᵥ z = ∑ s, α r s * z s := rfl

theorem mem_cutSet {α : Fin 3 ⊕ μ → Fin D → ℝ} {b : Fin 3 ⊕ μ → ℝ} {z : Fin D → ℝ} : z ∈ cutSet α b ↔ ∀ i, rhs b i ≤ row α i ⬝ᵥ z := by
  constructor
  · rintro ⟨h1, h2⟩ (s | r)
    · rw [row_inl]; exact h1 s
    · exact h2 r
  · intro h
    exact ⟨fun s => by have := h (.inl s); rwa [row_inl] at this, fun r => h (.inr r)⟩

theorem mem_tight {α : Fin 3 ⊕ μ → Fin D → ℝ} {b : Fin 3 ⊕ μ → ℝ} {z : Fin D → ℝ} {i} : i ∈ tightAt α b z ↔ row α i ⬝ᵥ z = rhs b i := by
  rcases i with s | r
  · rw [row_inl]; rfl
  · rfl

/-- a vertex is a point of `T(ϑ)` at which only the vector `0` is orthogonal to all tight rows -/
theorem vertex_iff {α : Fin 3 ⊕ μ → Fin D → ℝ} {b : Fin 3 ⊕ μ → ℝ} {z : Fin D → ℝ} :
    z ∈ (cutSet α b).extremePoints ℝ ↔ z ∈ cutSet α b ∧ ∀ v, (∀ i ∈ tightAt α b z, row α i ⬝ᵥ v = 0) → v = 0 := by
  rw [mem_extremePoints_iff_left]
  refine and_congr_right fun hz => ⟨fun h v hv => ?_, fun h x hx y hy hxy => ?_⟩
  · -- z ± t v are in T for a small t
    have ev : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ cutSet α b := by
      simp only [mem_cutSet]
      refine eventually_all.2 fun i => ?_
      by_cases k : i ∈ tightAt α b z
      · refine Eventually.of_forall fun t => ?_
        rw [dotProduct_add, dotProduct_smul, hv i k, smul_zero, add_zero]; exact mem_cutSet.1 hz i
      · have c : Continuous fun t : ℝ => row α i ⬝ᵥ (z + t • v) := continuous_const.dotProduct (continuous_const.add (continuous_id.smul continuous_const))
        have l : rhs b i < row α i ⬝ᵥ (z + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact lt_of_le_of_ne (mem_cutSet.1 hz i) fun q => k (mem_tight.2 q.symm)
        exact (c.continuousAt.eventually (lt_mem_nhds l)).mono fun t ht => ht.le
    have ev' : ∀ᶠ t : ℝ in 𝓝 0, z + (-t) • v ∈ cutSet α b := by
      have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact this.eventually ev
    obtain ⟨t, ⟨h1, h2⟩, t0⟩ := (((ev.and ev').filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    have := h _ h1 _ h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    have t0 : (0 : ℝ) < t := t0
    have e : t • v = 0 := by simpa using this
    exact (smul_eq_zero.1 e).resolve_left t0.ne'
  · obtain ⟨p, q, p0, q0, pq, e⟩ := hxy
    refine sub_eq_zero.1 (h _ fun i hi => ?_)
    have k1 := mem_cutSet.1 hx i
    have k2 := mem_cutSet.1 hy i
    have k3 := mem_tight.1 hi
    rw [← e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at k3
    rw [dotProduct_sub, mem_tight.1 hi, sub_eq_zero]
    have a1 := mul_le_mul_of_nonneg_left k2 q0.le
    have a2 : p * rhs b i = rhs b i - q * rhs b i := by rw [show p = 1 - q by linarith]; ring
    have : p * (row α i ⬝ᵥ x) ≤ p * rhs b i := by linarith
    exact le_antisymm (le_of_mul_le_mul_left this p0) k1

/-- in a simple `T(ϑ)` the tight rows are independent at each point -/
theorem simp_indep {α : Fin 3 ⊕ μ → Fin D → ℝ} {b : Fin 3 ⊕ μ → ℝ} (h : Simp α b) {z : Fin D → ℝ} (hz : z ∈ cutSet α b) : LinearIndependent ℝ fun i : tightAt α b z => row α i := by
  classical
  have := Fintype.ofFinite (tightAt α b z)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let e : Fin D ⊕ (Fin 3 ⊕ μ) → ℝ := fun i => if k : i ∈ tightAt α b z then c ⟨i, k⟩ else 0
  have e1 : ∀ i (k : i ∈ tightAt α b z), e i = c ⟨i, k⟩ := fun i k => dite_eq_left k
  have s : ∑ i, e i • row α i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ tightAt α b z))) (fun i _ hi => by
      rw [show e i = 0 from dite_eq_right fun k => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩), zero_smul]), Finset.sum_subtype _ (p := (· ∈ tightAt α b z)) (fun i => by simp), ← hc]
    exact Finset.sum_congr rfl fun i _ => by rw [e1 i i.2]
  obtain ⟨h1, h2⟩ := h z hz.1 hz.2 (fun s => e (.inl s)) (fun r => e (.inr r)) (fun s hs => dite_eq_right hs) (fun r hr => dite_eq_right hr) fun j => by
    have := congrFun s j
    rw [Fintype.sum_sum_type] at this
    simpa [row, Finset.sum_apply, Pi.single_apply] using this
  rintro ⟨(i | i), hi⟩
  · rw [← e1 _ hi]; exact h1 i
  · rw [← e1 _ hi]; exact h2 i

/-- the vertex sets of a simple `T(ϑ)`: `D` tight rows -/
theorem card_of {α : Fin 3 ⊕ μ → Fin D → ℝ} {I : Set (Fin D ⊕ (Fin 3 ⊕ μ))} (li : LinearIndependent ℝ fun i : I => row α i) : Nat.card I ≤ D ∧ ((∀ v, (∀ i ∈ I, row α i ⬝ᵥ v = 0) → v = 0) ↔ Nat.card I = D) := by
  classical
  have := Fintype.ofFinite I
  let M : Matrix I (Fin D) ℝ := Matrix.of fun i => row α i
  have hle : Fintype.card I ≤ D := by simpa using li.fintype_card_le_finrank
  rw [Nat.card_eq_fintype_card]
  refine ⟨hle, fun h => le_antisymm hle ?_, fun h v hv => ?_⟩
  · have inj : Function.Injective M.mulVecLin := (injective_iff_map_eq_zero _).2 fun v hv => h v fun i hi => congrFun hv ⟨i, hi⟩
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  · have sp : Submodule.span ℝ (Set.range fun i : I => row α i) = ⊤ := li.span_eq_top_of_card_eq_finrank' (by rw [h]; simp)
    let φ : (Fin D → ℝ) →ₗ[ℝ] ℝ := { toFun := fun w => w ⬝ᵥ v, map_add' := fun x y => add_dotProduct x y v, map_smul' := fun c x => smul_dotProduct c x v }
    have φ0 : φ = 0 := LinearMap.ext_on_range sp fun i => hv i i.2
    exact dotProduct_eq_zero _ fun w => by rw [dotProduct_comm]; exact LinearMap.congr_fun φ0 w

theorem row_cont (i : Fin D ⊕ (Fin 3 ⊕ μ)) : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => row q.1 i := by
  rcases i with s | r
  · exact continuous_const
  · exact (continuous_apply r).comp continuous_fst

theorem rhs_cont (i : Fin D ⊕ (Fin 3 ⊕ μ)) : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => rhs (D := D) q.2 i := by
  rcases i with s | r
  · exact continuous_const
  · exact (continuous_apply r).comp continuous_snd

/-- a vertex stays a vertex, with the same tight inequalities -/
theorem vertex_stays {a : Fin 3 ⊕ μ → Fin D → ℝ} (h : Simp a fun _ => 1) {I} (hI : I ∈ vertexSets a fun _ => 1) : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), I ∈ vertexSets q.1 q.2 := by
  classical
  obtain ⟨z0, hz, rfl⟩ := hI
  obtain ⟨z1, z2⟩ := vertex_iff.1 hz
  set I := tightAt a (fun _ => 1) z0 with hI
  have li := simp_indep h z1
  have cd := (card_of li).2.1 z2
  have := Fintype.ofFinite I
  let e : Fin D ≃ I := (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact cd)).symm
  let M : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) → Matrix (Fin D) (Fin D) ℝ := fun q => Matrix.of fun j => row q.1 (e j)
  let w : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) → Fin D → ℝ := fun q => (M q)⁻¹ *ᵥ fun j => rhs (D := D) q.2 (e j).1
  have cM : Continuous M := continuous_pi fun j => row_cont _
  have d0 : (M (a, fun _ => 1)).det ≠ 0 := by
    have : LinearIndependent ℝ fun j => M (a, fun _ => 1) j := li.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 this)).ne_zero
  have w0 : w (a, fun _ => 1) = z0 := by
    have : M (a, fun _ => 1) *ᵥ z0 = fun j => rhs (D := D) (fun _ => 1) (e j).1 := funext fun j => mem_tight.1 (e j).2
    show (M (a, fun _ => 1))⁻¹ *ᵥ _ = _
    rw [← this, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d0), one_mulVec]
  have cw : ContinuousAt w (a, fun _ => 1) := by
    have ci : ContinuousAt (fun q => (M q)⁻¹) (a, fun _ => 1) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (cM.matrix_det.continuousAt.inv₀ d0).smul cM.matrix_adjugate.continuousAt
    have cv : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => fun j => rhs (D := D) q.2 (e j).1 := continuous_pi fun j => rhs_cont _
    have c2 : Continuous fun x : Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) => x.1 *ᵥ x.2 := continuous_fst.matrix_mulVec continuous_snd
    exact c2.continuousAt.comp (ci.prodMk cv.continuousAt)
  have e1 : ∀ᶠ q in 𝓝 (a, fun _ => 1), (M q).det ≠ 0 := cM.matrix_det.continuousAt.eventually (isOpen_ne.mem_nhds d0)
  have e2 : ∀ᶠ q in 𝓝 (a, fun _ => 1), ∀ i, i ∉ I → rhs q.2 i < row q.1 i ⬝ᵥ w q := eventually_all.2 fun i => by
    by_cases hi : i ∈ I
    · exact Eventually.of_forall fun q k => absurd hi k
    have c1 : ContinuousAt (fun q => row q.1 i ⬝ᵥ w q) (a, fun _ => 1) := by
      have c2 : Continuous fun x : (Fin D → ℝ) × (Fin D → ℝ) => x.1 ⬝ᵥ x.2 := continuous_fst.dotProduct continuous_snd
      exact c2.continuousAt.comp ((row_cont i).continuousAt.prodMk cw)
    have l : rhs (fun _ => 1) i < row a i ⬝ᵥ w (a, fun _ => 1) := by
      rw [w0]; exact lt_of_le_of_ne (mem_cutSet.1 z1 i) fun q => hi (mem_tight.2 q.symm)
    exact ((rhs_cont i).continuousAt.eventually_lt c1 l).mono fun q hq _ => hq
  filter_upwards [e1, e2] with q h1 h2
  have k : ∀ i ∈ I, row q.1 i ⬝ᵥ w q = rhs q.2 i := fun i hi => by
    have : M q *ᵥ w q = fun j => rhs (D := D) q.2 (e j).1 := by
      show M q *ᵥ ((M q)⁻¹ *ᵥ _) = _
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), one_mulVec]
    have := congrFun this (e.symm ⟨i, hi⟩)
    simpa [M, mulVec, Matrix.of_apply] using this
  have t : tightAt q.1 q.2 (w q) = I := Set.ext fun i => by
    rw [mem_tight]
    exact ⟨fun h => by_contra fun hi => (h2 i hi).ne' h, k i⟩
  refine ⟨w q, vertex_iff.2 ⟨mem_cutSet.2 fun i => ?_, fun v hv => ?_⟩, t⟩
  · by_cases hi : i ∈ I
    · exact (k i hi).ge
    · exact (h2 i hi).le
  · rw [t] at hv
    have : M q *ᵥ v = 0 := funext fun j => hv _ (e j).2
    exact Matrix.eq_zero_of_mulVec_eq_zero h1 this

/-- no new vertex appears near `T` -/
theorem vertex_old {a : Fin 3 ⊕ μ → Fin D → ℝ} (pos : ∀ r s, 0 < a r s) (h : Simp a fun _ => 1) {I} (hI : I ∉ vertexSets a fun _ => 1) :
    ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), I ∉ vertexSets q.1 q.2 := by
  classical
  have simp1 := simp_near pos h
  by_cases hr : ∃ r, .inr r ∈ I
  swap
  · -- only coordinates are tight: the point would be 0
    have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => q.2 (.inl 0) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with q h1
    rintro ⟨z, hz, rfl⟩
    obtain ⟨z1, z2⟩ := vertex_iff.1 hz
    push Not at hr
    have : z = 0 := z2 z fun i hi => by
      rcases i with s | r
      · exact mem_tight.1 hi
      · exact absurd hi (hr r)
    have := z1.2 (.inl 0)
    simp only [‹z = 0›, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    linarith
  obtain ⟨r0, hr0⟩ := hr
  obtain ⟨l, l0, hl⟩ : ∃ l : ℝ, 0 < l ∧ ∀ s, l < a r0 s := by
    have : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ s, l < a r0 s := eventually_all.2 fun s => (eventually_lt_nhds (pos r0 s)).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨l, h2, h1⟩
  -- T has no point at which I is tight and I spans
  let C : Set (((Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ)) × (Fin D → ℝ)) := {x | (∀ i, rhs x.1.2 i ≤ row x.1.1 i ⬝ᵥ x.2) ∧ ∀ i ∈ I, row x.1.1 i ⬝ᵥ x.2 = rhs x.1.2 i}
  have cC : IsClosed C := by
    have c1 : ∀ i, Continuous fun x : ((Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ)) × (Fin D → ℝ) => row x.1.1 i ⬝ᵥ x.2 := fun i => ((row_cont i).comp continuous_fst).dotProduct continuous_snd
    have c2 : ∀ i, Continuous fun x : ((Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ)) × (Fin D → ℝ) => rhs (D := D) x.1.2 i := fun i => (rhs_cont i).comp continuous_fst
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (c2 i) (c1 i)).inter (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c1 i) (c2 i))
  by_cases ex : ∃ z, ((a, fun _ => 1), z) ∈ C
  · -- I is independent at T; if I spans near T, it has D elements
    obtain ⟨z, h1, h2⟩ := ex
    have zT : z ∈ cutSet a fun _ => 1 := mem_cutSet.2 h1
    have sub : I ⊆ tightAt a (fun _ => 1) z := fun i hi => mem_tight.2 (h2 i hi)
    have li := simp_indep h zT
    have liI : LinearIndependent ℝ fun i : I => row a i := li.comp (Set.inclusion sub) (Set.inclusion_injective sub)
    filter_upwards [simp1] with q hq
    rintro ⟨w, hw, tw⟩
    obtain ⟨w1, w2⟩ := vertex_iff.1 hw
    have cd := (card_of (simp_indep hq w1)).2.1 w2
    rw [tw] at cd
    have eq : I = tightAt a (fun _ => 1) z := Set.eq_of_subset_of_ncard_le sub (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, cd]; exact (card_of li).1) (Set.toFinite _)
    refine hI ⟨z, vertex_iff.2 ⟨zT, ?_⟩, eq.symm⟩
    rw [← eq]; exact (card_of liI).2.2 cd
  · have K : IsCompact (Set.Icc (fun _ : Fin D => (0 : ℝ)) fun _ => 2 / l) := isCompact_Icc
    have ev : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), ∀ z ∈ Set.Icc (fun _ : Fin D => (0 : ℝ)) fun _ => 2 / l, (q, z) ∉ C :=
      K.eventually_forall_of_forall_eventually fun z _ => cC.isOpen_compl.mem_nhds fun k => ex ⟨z, k⟩
    have e1 : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), ∀ s, l < q.1 r0 s := eventually_all.2 fun s => by
      have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => q.1 r0 s := by fun_prop
      exact (c.continuousAt (x := (a, fun _ => 1))).eventually (lt_mem_nhds (hl s))
    have e2 : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), q.2 r0 < 2 := by
      have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => q.2 r0 := by fun_prop
      exact (c.continuousAt (x := (a, fun _ => 1))).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [ev, e1, e2] with q h1 h2 h3
    rintro ⟨z, hz, tz⟩
    have zT := (vertex_iff.1 hz).1
    refine h1 z ⟨zT.1, fun s => ?_⟩ ⟨mem_cutSet.1 zT, fun i hi => mem_tight.1 (tz ▸ hi)⟩
    show z s ≤ 2 / l
    rw [le_div_iff₀ l0]
    have h4 : ∑ s, q.1 r0 s * z s = q.2 r0 := by rw [← tz] at hr0; exact hr0
    have h5 := Finset.single_le_sum (f := fun s => q.1 r0 s * z s) (fun s _ => mul_nonneg (l0.trans (h2 s)).le (zT.1 s)) (Finset.mem_univ s)
    have h6 := mul_le_mul_of_nonneg_right (h2 s).le (zT.1 s)
    linarith

/-- the bound for the coordinates of a point at which some row is tight -/
theorem coord_le {α : Fin 3 ⊕ μ → Fin D → ℝ} {b : Fin 3 ⊕ μ → ℝ} {m B : ℝ} (m0 : 0 < m) (hm : ∀ r s, m ≤ α r s) (hB : ∀ r, b r ≤ B) {z : Fin D → ℝ} (hz : z ∈ cutSet α b) {r} (hr : ∑ s, α r s * z s = b r) (s : Fin D) : z s ≤ B / m := by
  rw [le_div_iff₀ m0]
  have h5 := Finset.single_le_sum (f := fun s => α r s * z s) (fun s _ => mul_nonneg (m0.le.trans (hm r s)) (hz.1 s)) (Finset.mem_univ s)
  have h6 := mul_le_mul_of_nonneg_right (hm r s) (hz.1 s)
  have := hB r
  linarith

/-- **The number `κ₀` after Step 4.d.** Let the entries of the vectors `a^r` be at least `m > 0`, and let `T = {z ≥ 0, ⟨a^r, z⟩ ≥ 1}` be simple. There is `κ₀` in `(0, 1)` with the following property, with `β = (1 + 5κ₀)/m`. For each `β' > β` there is `ρ > 0` such that for all vectors `α^r` whose
entries differ from those of the `a^r` by less than `ρ`, and for all numbers `ϑ^r` in `(1 - ρ, 1 + 4κ₀ + ρ)`: `T(ϑ)` is simple, the sets of the tight inequalities at its vertices are those of `T`, and if some `α^r` is tight at `z ∈ T(ϑ)`, then all `z_s ≤ β'`. For the vectors `a^r`
themselves all `z_s ≤ β`. -/
theorem kappa_zero {a : Fin 3 ⊕ μ → Fin D → ℝ} {m : ℝ} (m0 : 0 < m) (hm : ∀ r s, m ≤ a r s) (h : Simp a fun _ => 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ β' : ℝ, (1 + 5 * κ) / m < β' → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (α : Fin 3 ⊕ μ → Fin D → ℝ) (ϑ : Fin 3 ⊕ μ → ℝ), (∀ r s, |α r s - a r s| < ρ) → (∀ r, 1 - ρ < ϑ r ∧ ϑ r < 1 + 4 * κ + ρ) →
      Simp α ϑ ∧ vertexSets α ϑ = vertexSets a (fun _ => 1) ∧ (∀ z ∈ cutSet α ϑ, (∃ r, ∑ s, α r s * z s = ϑ r) → ∀ s, z s ≤ β') ∧
      (α = a → ∀ z ∈ cutSet α ϑ, (∃ r, ∑ s, α r s * z s = ϑ r) → ∀ s, z s ≤ (1 + 5 * κ) / m) := by
  classical
  have pos : ∀ r s, 0 < a r s := fun r s => m0.trans_le (hm r s)
  have ev : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), Simp q.1 q.2 ∧ ∀ I, I ∈ vertexSets q.1 q.2 ↔ I ∈ vertexSets a fun _ => 1 := by
    refine (simp_near pos h).and (eventually_all.2 fun I => ?_)
    by_cases hI : I ∈ vertexSets a fun _ => 1
    · exact (vertex_stays h hI).mono fun q hq => ⟨fun _ => hI, fun _ => hq⟩
    · exact (vertex_old pos h hI).mono fun q hq => ⟨fun k => absurd k hq, fun k => absurd k hI⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have near : ∀ (α : Fin 3 ⊕ μ → Fin D → ℝ) (ϑ : Fin 3 ⊕ μ → ℝ), (∀ r s, |α r s - a r s| < δ) → (∀ r, |ϑ r - 1| < δ) → Simp α ϑ ∧ vertexSets α ϑ = vertexSets a fun _ => 1 := fun α ϑ h1 h2 => by
    have := @hδ (α, ϑ) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_pi_lt_iff δ0).2 fun r => (dist_pi_lt_iff δ0).2 fun s => by rw [Real.dist_eq]; exact h1 r s, (dist_pi_lt_iff δ0).2 fun r => by rw [Real.dist_eq]; exact h2 r⟩)
    exact ⟨this.1, Set.ext this.2⟩
  let κ : ℝ := min (δ / 8) (1 / 2)
  have k0 : 0 < κ := lt_min (by linarith) (by norm_num)
  have k1 : κ ≤ δ / 8 := min_le_left _ _
  have k2 : κ ≤ 1 / 2 := min_le_right _ _
  refine ⟨κ, k0, by linarith, fun β' hβ => ?_⟩
  -- the number ρ
  have c : ContinuousAt (fun ρ : ℝ => (1 + 5 * κ) / (m - ρ)) 0 := ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) (by simpa using m0.ne')
  have e1 : ∀ᶠ ρ : ℝ in 𝓝 0, (1 + 5 * κ) / (m - ρ) < β' := c.eventually (gt_mem_nhds (by simpa using hβ))
  obtain ⟨ρ, ⟨⟨r1, r2⟩, r3⟩, r0⟩ := ((((e1.and (gt_mem_nhds m0)).and (gt_mem_nhds k0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have r0 : (0 : ℝ) < ρ := r0
  refine ⟨ρ, r0, fun α ϑ h1 h2 => ?_⟩
  have n := near α ϑ (fun r s => (h1 r s).trans (by linarith)) fun r => abs_lt.2 ⟨by linarith [(h2 r).1], by linarith [(h2 r).2]⟩
  have hB : ∀ r, ϑ r ≤ 1 + 5 * κ := fun r => by linarith [(h2 r).2]
  refine ⟨n.1, n.2, fun z hz ⟨r, hr⟩ s => ?_, fun e z hz ⟨r, hr⟩ s => ?_⟩
  · exact (coord_le (m := m - ρ) (by linarith) (fun r s => by linarith [(abs_lt.1 (h1 r s)).1, hm r s]) hB hz hr s).trans r1.le
  · subst e; exact coord_le m0 hm hB hz hr s

end MarkedFacets.Marked
