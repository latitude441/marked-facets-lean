/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.EdgewiseDivision

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, "Fine subdivisions": polytopes and cones divided by one order

PRINTED (Section 10): "To divide polytopes or cones into simplices by an order of the vertices or rays means to pull the first vertex, and to do the same in the faces that do not contain it. With one order these divisions agree on common faces."

HAND PROOF. Let F be a pointed cone with the first ray m, and x in F. Take the largest t ≥ 0 such that y = x - t P_m is in F; it exists, because the lists of coefficients of x are a compact set. Let G be the set of the rays of F that have a positive coefficient in some expression of y. Then m is not in G, by the choice of t. For each ray v of F that is not in G there is a form that is ≥ 0 on F, 0 at y and positive at v; else -P_v is in the cone over F and -y (Farkas), and then v has a positive coefficient in an expression of y, or F is not pointed. The sum of these forms is 0 exactly at the rays in G. So G is a face without m that contains y, and by induction y is in a simplicial cone of the division of G, and x is in the join of this cone with m (`exists_weights`).
Uniqueness. Let x = tP_m + y = t'P_m + y' with y, y' in faces G, G' without m. If t < t', then the form of G is 0 at y and positive at y = (t'-t)P_m + y'. So t = t' and y = y'. This point is in the face G ∩ G', so both simplicial cones are cones of G ∩ G', and in the division of G ∩ G' the expression is unique by induction (`unique_in_face`). If x is in two cells F and F', it is in the common face F ∩ F', and the same argument applies.
Common faces. If a simplicial cone of the division of F has all its rays in a face H of F, it is in the division of H: this follows by induction along the pulling, with the faces G ∩ H (`Pull.restrict`). Conversely, each cone of the division of H is in that of F (`Pull.extend`).
Polytopes: put them at the height 1 in ℝ × E.

FIDELITY. N is the ordered set of the names, P their positions. `IsFace P F G`: G is the set of the rays of a face of the cone over F, by a form that is ≥ 0 on F and 0 exactly at G. `Pull ℱ F σ` is the printed rule, with ℱ the list of the faces: σ is empty, or, for the first name m of F and a face G of F that does not contain m, σ is a simplex of the division of G, or m together with such a simplex. It uses the order and the list of faces only, no positions. `IsFan P 𝒞`: each cone of the list 𝒞 is pointed, and two of them meet exactly in a common face; `IsComplex P 𝒞` is the same for polytopes (faces by affine functions, convex hulls). For one cone or one polytope the condition on two cells says nothing. No name has to be an extreme ray or a vertex, and no dimension is fixed. `Faces 𝒞` is the list of all faces.
`pulling_cones`: (1) in the division by the order each vector has at most one list of coefficients; (2) the simplicial cones of the division of a cell or face F fill exactly F; (3) their generators are linearly independent; (4) the cones over F with all rays in F' are the cones of the division of F ∩ F', so the divisions of two cells agree on their common face. `pulling_polytopes`: the same for polytopes, in the form of `Division` (file `EdgewiseDivision`), so `Division.complex` and `edgewise_division` apply. "Without new rays" is part of it: the names are the old names.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `pulling_cones` SAME and `pulling_polytopes` SAME, in each dimension.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

section farkas

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the cone over the vectors with the names in `F` -/
def coneOf {N : Type} [Fintype N] (P : N → E) (F : Finset N) : Set E := {x | ∃ a : N → ℝ, (∀ v, 0 ≤ a v) ∧ supp a ⊆ F ∧ x = ∑ v, a v • P v}

theorem supp_out {N : Type} [Fintype N] {a : N → ℝ} {F : Finset N} (s : supp a ⊆ F) {v : N} (h : v ∉ F) : a v = 0 := by by_contra k; exact h (s (mem_supp.2 k))

/-- Farkas, for finitely many vectors. -/
theorem farkas {N : Type} [Fintype N] (F : Finset N) : ∀ (P : N → E) (b : E), b ∉ coneOf P F → ∃ l : E →ₗ[ℝ] ℝ, (∀ v ∈ F, 0 ≤ l (P v)) ∧ l b < 0 := by
  induction F using Finset.induction_on with
  | empty =>
    intro P b hb
    have b0 : b ≠ 0 := fun k => hb ⟨fun _ => 0, fun _ => le_rfl, by rw [supp_empty.2 fun _ => rfl], by simp [k]⟩
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ E, f b ≠ 0 := by
      by_contra q; push Not at q; exact b0 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 q)
    rcases lt_or_gt_of_ne hf with q | q
    · exact ⟨f, fun v hv => absurd hv (notMem_empty v), q⟩
    · exact ⟨-f, fun v hv => absurd hv (notMem_empty v), by simpa using q⟩
  | insert m F mF ih =>
    intro P b hb
    obtain ⟨l, l0, lb⟩ := ih P b fun ⟨a, a0, as, e⟩ => hb ⟨a, a0, as.trans (subset_insert _ _), e⟩
    by_cases lm : 0 ≤ l (P m)
    · exact ⟨l, fun v hv => by rcases mem_insert.1 hv with rfl | hv; exacts [lm, l0 v hv], lb⟩
    push Not at lm
    -- project along P m
    let π : E →ₗ[ℝ] E := l.smulRight (P m) - l (P m) • LinearMap.id
    have πe : ∀ x, π x = l x • P m - l (P m) • x := fun x => rfl
    obtain ⟨l', h0, h1⟩ := ih (fun v => π (P v)) (π b) fun ⟨a, a0, as, e⟩ => by
      refine hb ⟨fun v => a v + if v = m then (-(l (P m)))⁻¹ * (∑ v, a v * l (P v) - l b) else 0, fun v => ?_, fun v hv => ?_, ?_⟩
      · refine add_nonneg (a0 v) ?_
        split_ifs
        · refine mul_nonneg (inv_nonneg.2 (by linarith)) ?_
          have : 0 ≤ ∑ v, a v * l (P v) := Finset.sum_nonneg fun v _ => by
            by_cases hv : v ∈ F
            · exact mul_nonneg (a0 v) (l0 v hv)
            · rw [supp_out as hv, zero_mul]
          linarith
        · exact le_rfl
      · by_cases k : v = m
        · rw [k]; exact mem_insert_self _ _
        · refine mem_insert_of_mem (as (mem_supp.2 fun q => mem_supp.1 hv ?_)); rw [q, ite_eq_right k, add_zero]
      · have e' : (-(l (P m))) • b = (-(l (P m))) • ∑ v, a v • P v + (∑ v, a v * l (P v) - l b) • P m := by
          rw [πe] at e
          have : ∑ v, a v • π (P v) = (∑ v, a v * l (P v)) • P m - l (P m) • ∑ v, a v • P v := by
            simp only [πe, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, Finset.smul_sum]
            congr 1; exact Finset.sum_congr rfl fun v _ => by rw [mul_comm]
          rw [this] at e
          rw [neg_smul, neg_smul, sub_smul]
          have := congrArg (fun z => z - l b • P m) e
          try simp only at this
          rw [sub_sub_cancel_left] at this
          rw [this]; abel
        have n0 : -(l (P m)) ≠ 0 := by linarith
        have : b = ∑ v, a v • P v + ((-(l (P m)))⁻¹ * (∑ v, a v * l (P v) - l b)) • P m := by
          have := congrArg (fun z => (-(l (P m)))⁻¹ • z) e'
          simpa only [smul_add, smul_smul, inv_mul_cancel₀ n0, one_smul] using this
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]
        exact this
    refine ⟨l'.comp π, fun v hv => ?_, h1⟩
    rcases mem_insert.1 hv with rfl | hv
    · show 0 ≤ l' (π (P v)); rw [πe, sub_self, map_zero]
    · exact h0 v hv

end farkas

section faces

variable {N : Type} [Fintype N] [LinearOrder N] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- `G` is the set of the rays of a face of the cone over `F`. -/
def IsFace (P : N → E) (F G : Finset N) : Prop := G ⊆ F ∧ ∃ l : E →ₗ[ℝ] ℝ, ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)

variable {P : N → E}

theorem form_sum (l : E →ₗ[ℝ] ℝ) (a : N → ℝ) : l (∑ v, a v • P v) = ∑ v, a v * l (P v) := by simp

theorem form_nonneg {l : E →ₗ[ℝ] ℝ} {F : Finset N} (h : ∀ v ∈ F, 0 ≤ l (P v)) {a : N → ℝ} (a0 : ∀ v, 0 ≤ a v) (s : supp a ⊆ F) : ∀ v, 0 ≤ a v * l (P v) := fun v => by
  by_cases hv : v ∈ F
  · exact mul_nonneg (a0 v) (h v hv)
  · rw [supp_out s hv, zero_mul]

/-- a point of the cone at which the form of a face is `0` uses only rays of the face -/
theorem in_face {l : E →ₗ[ℝ] ℝ} {F G : Finset N} (h : ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)) {a : N → ℝ} (a0 : ∀ v, 0 ≤ a v) (s : supp a ⊆ F) (z : l (∑ v, a v • P v) = 0) : supp a ⊆ G := fun v hv => by
  rw [form_sum] at z
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => form_nonneg (fun v hv => (h v hv).1) a0 s v).1 z v (mem_univ v)
  exact (h v (s hv)).2.1 ((mul_eq_zero.1 this).resolve_left (mem_supp.1 hv))

theorem form_zero {l : E →ₗ[ℝ] ℝ} {G : Finset N} (h : ∀ v ∈ G, l (P v) = 0) {a : N → ℝ} (s : supp a ⊆ G) : l (∑ v, a v • P v) = 0 := by
  rw [form_sum]; exact Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ G
    · rw [h v hv, mul_zero]
    · rw [supp_out s hv, zero_mul]

theorem IsFace.sub_cell {F F' G : Finset N} (h : IsFace P F G) (s : F' ⊆ F) : IsFace P F' (F' ∩ G) := by
  obtain ⟨-, l, hl⟩ := h
  exact ⟨inter_subset_left, l, fun v hv => ⟨(hl v (s hv)).1, (hl v (s hv)).2.trans ⟨fun k => mem_inter.2 ⟨hv, k⟩, fun k => (mem_inter.1 k).2⟩⟩⟩

theorem IsFace.trans {F G H : Finset N} (h : IsFace P F G) (h' : IsFace P G H) : IsFace P F H := by
  obtain ⟨s, l, hl⟩ := h
  obtain ⟨s', l', hl'⟩ := h'
  set t : ℝ := ∑ v ∈ F, |l' (P v)| / l (P v) + 1
  have t0 : ∀ v ∈ F, 0 ≤ |l' (P v)| / l (P v) := fun v hv => div_nonneg (abs_nonneg _) (hl v hv).1
  have t1 : 0 < t := by have := Finset.sum_nonneg t0; linarith
  refine ⟨s'.trans s, t • l + l', fun v hv => ?_⟩
  have e : (t • l + l') (P v) = t * l (P v) + l' (P v) := rfl
  rw [e]
  by_cases vG : v ∈ G
  · rw [(hl v hv).2.2 vG, mul_zero, zero_add]; exact hl' v vG
  · have p : 0 < l (P v) := lt_of_le_of_ne (hl v hv).1 fun k => vG ((hl v hv).2.1 k.symm)
    have q : |l' (P v)| < t * l (P v) := by
      rw [← div_lt_iff₀ p]; have := Finset.single_le_sum t0 hv; linarith
    have q' := neg_abs_le (l' (P v))
    exact ⟨by linarith, fun k => absurd k (by linarith), fun k => absurd (s' k) vG⟩

/-- **The face that the pulling uses**: from each point of a pointed cone one can go against the ray `m` to a face that does not contain `m`. -/
theorem push_to_face {F : Finset N} (pt : IsFace P F ∅) {m : N} (hm : m ∈ F) {x : E} (hx : x ∈ coneOf P F) :
    ∃ (t : ℝ) (G : Finset N), 0 ≤ t ∧ IsFace P F G ∧ m ∉ G ∧ x - t • P m ∈ coneOf P G := by
  obtain ⟨-, g, hg⟩ := pt
  have gp : ∀ v ∈ F, 0 < g (P v) := fun v hv => lt_of_le_of_ne (hg v hv).1 fun k => notMem_empty v ((hg v hv).2.1 k.symm)
  obtain ⟨a₀, h0, hs, hx⟩ := hx
  -- the expressions of x are a compact set
  let L : (N → ℝ) →ₗ[ℝ] E := ∑ v, (LinearMap.proj v : (N → ℝ) →ₗ[ℝ] ℝ).smulRight (P v)
  have Le : ∀ a, L a = ∑ v, a v • P v := fun a => by simp [L]
  let A : Set (N → ℝ) := {a | (∀ v, 0 ≤ a v) ∧ supp a ⊆ F ∧ x = ∑ v, a v • P v}
  have Acl : IsClosed A := by
    have : A = (⋂ v, {a : N → ℝ | 0 ≤ a v}) ∩ (⋂ v, ⋂ (_ : v ∉ F), {a : N → ℝ | a v = 0}) ∩ (fun a => a - a₀) ⁻¹' (LinearMap.ker L : Set (N → ℝ)) := by
      ext a
      simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, and_assoc]
      refine and_congr_right fun _ => and_congr ⟨fun s v hv => supp_out s hv, fun k v hv => ?_⟩ (by rw [map_sub, Le, Le, ← hx]; exact ⟨fun k => by rw [← k, sub_self], fun k => (sub_eq_zero.1 k).symm⟩)
      by_contra q; exact mem_supp.1 hv (k v q)
    rw [this]
    refine ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const)).inter ?_
    exact (Submodule.closed_of_finiteDimensional (LinearMap.ker L)).preimage (continuous_id.sub continuous_const)
  have Abd : A ⊆ Set.pi Set.univ fun v => Set.Icc 0 (if v ∈ F then g x / g (P v) else 0) := fun a ha v _ => by
    refine ⟨ha.1 v, ?_⟩
    split_ifs with q
    · rw [le_div_iff₀ (gp v q), ha.2.2, form_sum]
      exact Finset.single_le_sum (f := fun v => a v * g (P v)) (fun v _ => form_nonneg (fun v hv => (hg v hv).1) ha.1 ha.2.1 v) (mem_univ v)
    · exact (supp_out ha.2.1 q).le
  have Acp : IsCompact A := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset Acl Abd
  obtain ⟨a, ⟨a0, as, ax⟩, am⟩ := Acp.exists_isMaxOn ⟨a₀, h0, hs, hx⟩ (continuous_apply m).continuousOn
  have am : ∀ b ∈ A, b m ≤ a m := fun b hb => am hb
  -- y = x - a_m P_m, and the rays that occur in y
  let a' : N → ℝ := fun v => if v = m then 0 else a v
  have a0' : ∀ v, 0 ≤ a' v := fun v => by simp only [a']; split_ifs; exacts [le_rfl, a0 v]
  have as' : supp a' ⊆ F := fun v hv => as (mem_supp.2 fun k => mem_supp.1 hv (by simp only [a']; split_ifs; exacts [rfl, k]))
  have ay : x - a m • P m = ∑ v, a' v • P v := by
    have : ∀ v, a' v • P v = a v • P v - if v = m then a m • P m else 0 := fun v => by
      simp only [a']; split_ifs with q
      · rw [q, zero_smul, sub_self]
      · rw [sub_zero]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← ax]; simp
  set y := x - a m • P m with hy
  let G : Finset N := F.filter fun v => ∃ b : N → ℝ, (∀ u, 0 ≤ b u) ∧ supp b ⊆ F ∧ y = ∑ u, b u • P u ∧ 0 < b v
  have mG : m ∉ G := fun k => by
    obtain ⟨-, b, b0, bs, e, bm⟩ := mem_filter.1 k
    have : (fun v => b v + if v = m then a m else 0) ∈ A := by
      refine ⟨fun v => add_nonneg (b0 v) (by split_ifs; exacts [a0 m, le_rfl]), fun v hv => ?_, ?_⟩
      · by_cases q : v = m
        · rw [q]; exact hm
        · exact bs (mem_supp.2 fun k => mem_supp.1 hv (by rw [k, ite_eq_right q, add_zero]))
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]
        rw [← e, hy]; abel
    have := am _ this
    simp only [ite_true] at this; linarith
  have forms : ∀ v ∈ F, ∃ l : E →ₗ[ℝ] ℝ, (∀ u ∈ F, 0 ≤ l (P u)) ∧ l y = 0 ∧ (v ∉ G → 0 < l (P v)) := fun v hv => by
    by_cases vG : v ∈ G
    · exact ⟨0, fun _ _ => le_rfl, rfl, fun k => absurd vG k⟩
    obtain ⟨l, l0, lv⟩ := farkas (N := Option N) (insertNone F) (fun o => o.elim (-y) P) (-(P v)) fun ⟨c, c0, cs, e⟩ => by
      rw [Fintype.sum_option] at e
      simp only [Option.elim_none, Option.elim_some] at e
      have cF : supp (fun u => c (some u)) ⊆ F := fun u hu => some_mem_insertNone.1 (cs (mem_supp.2 (mem_supp (f := fun u => c (some u)) |>.1 hu)))
      have e' : c none • y = ∑ u, (c (some u) + if u = v then 1 else 0) • P u := by
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', mem_univ, ite_true]
        rw [smul_neg] at e
        have := congrArg (fun z => z + c none • y + P v) e
        try simp only at this
        rw [show -P v + c none • y + P v = c none • y by abel, show -(c none • y) + ∑ u, c (some u) • P u + c none • y + P v = ∑ u, c (some u) • P u + P v by abel] at this
        exact this
      have d0 : ∀ u, 0 ≤ c (some u) + if u = v then 1 else 0 := fun u => add_nonneg (c0 _) (by split_ifs <;> norm_num)
      have dF : supp (fun u => c (some u) + if u = v then (1 : ℝ) else 0) ⊆ F := fun u hu => by
        by_cases q : u = v
        · rw [q]; exact hv
        · exact cF (mem_supp.2 fun k => mem_supp.1 hu (by have k' : c (some u) = 0 := k; show c (some u) + (if u = v then (1 : ℝ) else 0) = 0; rw [k', ite_eq_right q, add_zero]))
      rcases (c0 none).lt_or_eq with q | q
      · refine vG (mem_filter.2 ⟨hv, fun u => (c none)⁻¹ * (c (some u) + if u = v then 1 else 0), fun u => mul_nonneg (inv_pos.2 q).le (d0 u), by rw [supp_smul (inv_pos.2 q).ne']; exact dF, ?_, ?_⟩)
        · simp only [mul_smul, ← Finset.smul_sum]; rw [← e', smul_smul, inv_mul_cancel₀ q.ne', one_smul]
        · dsimp only; rw [ite_eq_left rfl]; have := c0 (some v); positivity
      · rw [← q, zero_smul] at e'
        have := congrArg g e'
        rw [map_zero, form_sum] at this
        have k := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => form_nonneg (P := P) (fun u hu => (hg u hu).1) d0 dF u).1 this.symm v (mem_univ v)
        rw [ite_eq_left rfl] at k
        have := c0 (some v); have := gp v hv
        rcases mul_eq_zero.1 k with k | k <;> linarith
    have l1 : ∀ u ∈ F, 0 ≤ l (P u) := fun u hu => l0 (some u) (some_mem_insertNone.2 hu)
    have ly : l y ≤ 0 := by have := l0 none (none_mem_insertNone); simpa using this
    refine ⟨l, l1, le_antisymm ly ?_, fun _ => by simpa using lv⟩
    rw [ay, form_sum]; exact Finset.sum_nonneg fun u _ => form_nonneg l1 a0' as' u
  choose! f f0 fy fv using forms
  refine ⟨a m, G, a0 m, ⟨filter_subset _ _, ∑ v ∈ F, f v, fun u hu => ?_⟩, mG, a', a0', fun v hv => mem_filter.2 ⟨as' hv, a', a0', as', ay, lt_of_le_of_ne (a0' v) (Ne.symm (mem_supp.1 hv))⟩, ay⟩
  have n : ∀ v ∈ F, 0 ≤ f v (P u) := fun v hv => f0 v hv u hu
  rw [LinearMap.sum_apply]
  refine ⟨Finset.sum_nonneg n, fun k => ?_, fun k => ?_⟩
  · by_contra q
    have := (Finset.sum_eq_zero_iff_of_nonneg n).1 k u hu
    exact (fv u hu q).ne' this
  · obtain ⟨-, b, b0, bs, e, bu⟩ := mem_filter.1 k
    refine Finset.sum_eq_zero fun v hv => ?_
    have z := fy v hv
    rw [e, form_sum] at z
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => form_nonneg (f0 v hv) b0 bs w).1 z u (mem_univ u))).resolve_left bu.ne'

/-- a list of cones with all their faces; two of them meet in a common face -/
structure Cells (P : N → E) (ℱ : Set (Finset N)) : Prop where
  pointed : ∀ F ∈ ℱ, IsFace P F ∅
  face : ∀ F ∈ ℱ, ∀ G, IsFace P F G → G ∈ ℱ
  meet : ∀ F ∈ ℱ, ∀ G ∈ ℱ, IsFace P F (F ∩ G) ∧ coneOf P F ∩ coneOf P G ⊆ coneOf P (F ∩ G)

/-- **A list of cones that meet in common faces** (for a fan: its cones of the highest dimension): each is pointed, and two of them meet exactly in a common face. -/
structure IsFan (P : N → E) (𝒞 : Set (Finset N)) : Prop where
  pointed : ∀ C ∈ 𝒞, IsFace P C ∅
  meet : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, IsFace P C (C ∩ D) ∧ coneOf P C ∩ coneOf P D ⊆ coneOf P (C ∩ D)

/-- all faces of the cones of a list -/
def Faces (P : N → E) (𝒞 : Set (Finset N)) : Set (Finset N) := {G | ∃ C ∈ 𝒞, IsFace P C G}

theorem IsFan.cells {𝒞 : Set (Finset N)} (H : IsFan P 𝒞) : Cells P (Faces P 𝒞) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro G ⟨C, hC, h⟩
    have := (H.pointed C hC).sub_cell h.1; rwa [inter_empty] at this
  · rintro G ⟨C, hC, h⟩ K hK; exact ⟨C, hC, h.trans hK⟩
  · rintro G ⟨C, hC, h⟩ K ⟨D, hD, h'⟩
    obtain ⟨m1, m2⟩ := H.meet C hC D hD
    have k1 := m1.sub_cell h.1
    have k2 := h'.sub_cell (F' := G ∩ (C ∩ D)) (inter_subset_right.trans inter_subset_right)
    have e : G ∩ (C ∩ D) ∩ K = G ∩ K := by
      ext v; simp only [mem_inter]
      exact ⟨fun q => ⟨q.1.1, q.2⟩, fun q => ⟨⟨q.1, h.1 q.1, h'.1 q.2⟩, q.2⟩⟩
    rw [e] at k2
    refine ⟨k1.trans k2, ?_⟩
    rintro x ⟨⟨a, a0, as, ax⟩, b, b0, bs, bx⟩
    obtain ⟨c, c0, cs, cx⟩ := m2 ⟨⟨a, a0, as.trans h.1, ax⟩, b, b0, bs.trans h'.1, bx⟩
    obtain ⟨sG, l, hl⟩ := h
    obtain ⟨sK, l', hl'⟩ := h'
    have z : l x = 0 := by rw [ax]; exact form_zero (fun v hv => (hl v (sG hv)).2.2 hv) as
    have z' : l' x = 0 := by rw [bx]; exact form_zero (fun v hv => (hl' v (sK hv)).2.2 hv) bs
    exact ⟨c, c0, subset_inter (in_face hl c0 (cs.trans inter_subset_left) (by rw [← cx]; exact z)) (in_face hl' c0 (cs.trans inter_subset_right) (by rw [← cx]; exact z')), cx⟩

end faces

section pulling

variable {N : Type} [Fintype N] [LinearOrder N]

/-- **The division by an order**: "to pull the first vertex, and to do the same in the faces that do not contain it". `Pull ℱ F σ` says that `σ` is a simplex of the division of the face `F`; `ℱ` is the list of all faces and `m` the first name of `F`. -/
inductive Pull (ℱ : Set (Finset N)) : Finset N → Finset N → Prop
  | nil {F : Finset N} : F ∈ ℱ → Pull ℱ F ∅
  | stay {F G : Finset N} {m : N} {σ : Finset N} : F ∈ ℱ → m ∈ F → (∀ v ∈ F, m ≤ v) → G ⊆ F → m ∉ G → Pull ℱ G σ → Pull ℱ F σ
  | add {F G : Finset N} {m : N} {σ : Finset N} : F ∈ ℱ → m ∈ F → (∀ v ∈ F, m ≤ v) → G ⊆ F → m ∉ G → Pull ℱ G σ → Pull ℱ F (insert m σ)

/-- the simplices of the divisions of all faces -/
def Pulled (ℱ : Set (Finset N)) : Set (Finset N) := {σ | ∃ F, Pull ℱ F σ}

variable {ℱ : Set (Finset N)}

theorem Pull.mem {F σ : Finset N} (h : Pull ℱ F σ) : F ∈ ℱ := by cases h <;> assumption

theorem Pull.sub {F σ : Finset N} (h : Pull ℱ F σ) : σ ⊆ F := by
  induction h with
  | nil _ => exact empty_subset _
  | stay _ _ _ s _ _ ih => exact ih.trans s
  | add _ hm _ s _ _ ih => exact insert_subset hm (ih.trans s)

theorem Pull.down {F σ : Finset N} (h : Pull ℱ F σ) : ∀ τ ⊆ σ, Pull ℱ F τ := by
  induction h with
  | nil hF => intro τ hτ; rw [subset_empty.1 hτ]; exact .nil hF
  | stay hF hm mm s mG _ ih => exact fun τ hτ => .stay hF hm mm s mG (ih τ hτ)
  | @add F G m σ hF hm mm s mG _ ih =>
    intro τ hτ
    by_cases k : m ∈ τ
    · rw [← insert_erase k]
      exact .add hF hm mm s mG (ih _ fun v hv => (mem_insert.1 (hτ (mem_of_mem_erase hv))).resolve_left (ne_of_mem_erase hv))
    · exact .stay hF hm mm s mG (ih _ fun v hv => (mem_insert.1 (hτ hv)).resolve_left fun q => k (q ▸ hv))

/-- the division of a face is part of the division of the cell -/
theorem Pull.extend {G F σ : Finset N} (h : Pull ℱ G σ) (hF : F ∈ ℱ) (s : G ⊆ F) : Pull ℱ F σ := by
  rcases F.eq_empty_or_nonempty with z | z
  · have : G = F := subset_antisymm s (by rw [z]; exact empty_subset _)
    rw [← this]; exact h
  obtain ⟨m, hm, mm⟩ := F.exists_min_image id z
  by_cases k : m ∈ G
  · cases h with
    | nil _ => exact .nil hF
    | @stay _ G' m' _ _ hm' mm' s' mG' h' =>
      have : m' = m := le_antisymm (mm' m k) (mm m' (s hm')); subst this
      exact .stay hF hm mm (s'.trans s) mG' h'
    | @add _ G' m' _ _ hm' mm' s' mG' h' =>
      have : m' = m := le_antisymm (mm' m k) (mm m' (s hm')); subst this
      exact .add hF hm mm (s'.trans s) mG' h'
  · exact .stay hF hm mm s k h

/-- a simplex of the division of a cell with all names in a face is in the division of the face -/
theorem Pull.restrict (hi : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ) {F σ : Finset N} (h : Pull ℱ F σ) : ∀ H ∈ ℱ, H ⊆ F → σ ⊆ H → Pull ℱ H σ := by
  induction h with
  | nil _ => exact fun H hH _ _ => .nil hH
  | @stay F G m σ _ _ _ s _ h ih =>
    exact fun H hH _ k => (ih _ (hi G h.mem H hH) inter_subset_left (subset_inter h.sub k)).extend hH inter_subset_right
  | @add F G m σ _ _ mm s mG h ih =>
    intro H hH sH k
    exact .add hH (k (mem_insert_self _ _)) (fun v hv => mm v (sH hv)) inter_subset_right (fun q => mG (mem_inter.1 q).1) (ih _ (hi G h.mem H hH) inter_subset_left (subset_inter h.sub ((subset_insert _ _).trans k)))

variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : N → E}

theorem Cells.inter (H : Cells P ℱ) {F G : Finset N} (hF : F ∈ ℱ) (hG : G ∈ ℱ) : F ∩ G ∈ ℱ := H.face F hF _ (H.meet F hF G hG).1

theorem Cells.sub_face (H : Cells P ℱ) {F G : Finset N} (hF : F ∈ ℱ) (hG : G ∈ ℱ) (s : G ⊆ F) : IsFace P F G := by
  have := (H.meet F hF G hG).1; rwa [inter_eq_right.2 s] at this

/-- each point of a face has a list of coefficients in the division of the face -/
theorem exists_weights (H : Cells P ℱ) : ∀ n : ℕ, ∀ F ∈ ℱ, F.card = n → ∀ x ∈ coneOf P F, ∃ w : N → ℝ, (∀ v, 0 ≤ w v) ∧ Pull ℱ F (supp w) ∧ x = ∑ v, w v • P v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF card x hx
    rcases F.eq_empty_or_nonempty with z | z
    · obtain ⟨a, a0, as, e⟩ := hx
      have : supp a = ∅ := by rw [z] at as; exact subset_empty.1 as
      exact ⟨a, a0, by rw [this]; exact .nil hF, e⟩
    obtain ⟨m, hm, mm⟩ := F.exists_min_image id z
    obtain ⟨t, G, t0, hG, mG, hy⟩ := push_to_face (H.pointed F hF) hm hx
    have sG : G ⊂ F := ⟨hG.1, fun k => mG (k hm)⟩
    obtain ⟨u, u0, uP, e⟩ := ih G.card (by rw [← card]; exact card_lt_card sG) G (H.face F hF G hG) rfl _ hy
    have um : u m = 0 := supp_out uP.sub mG
    refine ⟨fun v => u v + if v = m then t else 0, fun v => add_nonneg (u0 v) (by split_ifs; exacts [t0, le_rfl]), ?_, ?_⟩
    · rcases t0.lt_or_eq with q | q
      · have : supp (fun v => u v + if v = m then t else 0) = insert m (supp u) := by
          ext v; rw [mem_supp, mem_insert, mem_supp]
          by_cases k : v = m
          · rw [k, um, ite_eq_left rfl, zero_add]; exact ⟨fun _ => .inl rfl, fun _ => q.ne'⟩
          · rw [ite_eq_right k, add_zero]; exact ⟨.inr, fun h => h.resolve_left k⟩
        rw [this]; exact .add hF hm mm hG.1 mG uP
      · have : (fun v => u v + if v = m then t else 0) = u := funext fun v => by rw [← q]; simp
        rw [this]; exact .stay hF hm mm hG.1 mG uP
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [← e]; abel

/-- the part of a simplex without the first name -/
theorem Pull.rest (H : Cells P ℱ) {F σ : Finset N} (h : Pull ℱ F σ) {m : N} (hm : m ∈ F) (mm : ∀ v ∈ F, m ≤ v) : ∃ G ∈ ℱ, G ⊆ F ∧ m ∉ G ∧ Pull ℱ G (σ.erase m) := by
  cases h with
  | nil hF => exact ⟨∅, H.face F hF _ (H.pointed F hF), empty_subset _, notMem_empty _, .nil (H.face F hF _ (H.pointed F hF))⟩
  | @stay _ G m' _ _ hm' mm' s mG h =>
    have : m' = m := le_antisymm (mm' m hm) (mm m' hm'); subst this
    exact ⟨G, h.mem, s, mG, by rw [erase_eq_of_notMem fun k => mG (h.sub k)]; exact h⟩
  | @add _ G m' τ _ hm' mm' s mG h =>
    have : m' = m := le_antisymm (mm' m hm) (mm m' hm'); subst this
    exact ⟨G, h.mem, s, mG, by rw [erase_insert fun k => mG (h.sub k)]; exact h⟩

/-- if a point has expressions with rays of `F` and with rays of `G`, then the first one uses only rays of `F ∩ G` -/
theorem Cells.common (H : Cells P ℱ) {F G : Finset N} (hF : F ∈ ℱ) (hG : G ∈ ℱ) {w w' : N → ℝ} (w0 : ∀ v, 0 ≤ w v) (w0' : ∀ v, 0 ≤ w' v) (s : supp w ⊆ F) (s' : supp w' ⊆ G) (e : ∑ v, w v • P v = ∑ v, w' v • P v) : supp w ⊆ F ∩ G := by
  obtain ⟨⟨-, l, hl⟩, k⟩ := H.meet F hF G hG
  obtain ⟨c, -, cs, cx⟩ := k ⟨⟨w, w0, s, rfl⟩, w', w0', s', e⟩
  exact in_face hl w0 s (by rw [cx]; exact form_zero (fun v hv => (hl v (mem_inter.1 hv).1).2.2 hv) cs)

theorem unique_in_face (H : Cells P ℱ) : ∀ n : ℕ, ∀ F ∈ ℱ, F.card = n → ∀ w w' : N → ℝ, (∀ v, 0 ≤ w v) → (∀ v, 0 ≤ w' v) → Pull ℱ F (supp w) → Pull ℱ F (supp w') → ∑ v, w v • P v = ∑ v, w' v • P v → w = w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF card w w' w0 w0' h h' e
    rcases F.eq_empty_or_nonempty with z | z
    · have k : ∀ {w : N → ℝ}, Pull ℱ F (supp w) → ∀ v, w v = 0 := fun h => supp_empty.1 (by have := h.sub; rw [z] at this; exact subset_empty.1 this)
      funext v; rw [k h, k h']
    obtain ⟨m, hm, mm⟩ := F.exists_min_image id z
    let rest : (N → ℝ) → N → ℝ := fun w v => if v = m then 0 else w v
    have r0 : ∀ {w : N → ℝ}, (∀ v, 0 ≤ w v) → ∀ v, 0 ≤ rest w v := fun h v => by simp only [rest]; split_ifs; exacts [le_rfl, h v]
    have rs : ∀ w, supp (rest w) = (supp w).erase m := fun w => by
      ext v; rw [mem_supp, mem_erase, mem_supp]; simp only [rest]; split_ifs with q
      · exact ⟨fun k => absurd rfl k, fun k => absurd q k.1⟩
      · exact ⟨fun k => ⟨q, k⟩, fun k => k.2⟩
    have re : ∀ w : N → ℝ, ∑ v, w v • P v = w m • P m + ∑ v, rest w v • P v := fun w => by
      have : ∀ v, w v • P v = (if v = m then w m • P m else 0) + rest w v • P v := fun v => by
        simp only [rest]; split_ifs with q
        · rw [q, zero_smul, add_zero]
        · rw [zero_add]
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib]; simp
    obtain ⟨G, hG, sG, mG, p⟩ := h.rest H hm mm
    obtain ⟨G', hG', sG', mG', p'⟩ := h'.rest H hm mm
    rw [← rs] at p p'
    have no_lt : ∀ {w w' : N → ℝ} {G : Finset N}, G ∈ ℱ → G ⊆ F → m ∉ G → (∀ v, 0 ≤ w' v) → supp (rest w) ⊆ G → supp (rest w') ⊆ F → ∑ v, w v • P v = ∑ v, w' v • P v → ¬ w m < w' m := fun {w w' G} hG sG mG w0' s s' e lt => by
      obtain ⟨-, l, hl⟩ := H.sub_face hF hG sG
      rw [re w, re w'] at e
      have := congrArg l e
      rw [map_add, map_add, map_smul, map_smul, form_zero (fun v hv => (hl v (sG hv)).2.2 hv) s, add_zero, smul_eq_mul, smul_eq_mul] at this
      have p1 : 0 < l (P m) := lt_of_le_of_ne (hl m hm).1 fun k => mG ((hl m hm).2.1 k.symm)
      have p2 : 0 ≤ l (∑ v, rest w' v • P v) := by rw [form_sum]; exact Finset.sum_nonneg fun v _ => form_nonneg (fun v hv => (hl v hv).1) (r0 w0') s' v
      nlinarith
    have wm : w m = w' m := le_antisymm (not_lt.1 (no_lt hG' sG' mG' w0 p'.sub (p.sub.trans sG) e.symm)) (not_lt.1 (no_lt hG sG mG w0' p.sub (p'.sub.trans sG') e))
    have e' : ∑ v, rest w v • P v = ∑ v, rest w' v • P v := by rw [re w, re w', wm] at e; exact add_left_cancel e
    have hi := fun F hF G hG => H.inter (F := F) (G := G) hF hG
    have c1 := H.common hG hG' (r0 w0) (r0 w0') p.sub p'.sub e'
    have c2 := H.common hG' hG (r0 w0') (r0 w0) p'.sub p.sub e'.symm
    rw [inter_comm] at c2
    have eq := ih (G ∩ G').card (by rw [← card]; exact card_lt_card ⟨inter_subset_left.trans sG, fun k => mG (mem_inter.1 (k hm)).1⟩) (G ∩ G') (H.inter hG hG') rfl _ _ (r0 w0) (r0 w0')
      (p.restrict hi _ (H.inter hG hG') inter_subset_left c1) (p'.restrict hi _ (H.inter hG hG') inter_subset_right c2) e'
    funext v
    by_cases q : v = m
    · rw [q, wm]
    · have := congrFun eq v; simpa only [rest, ite_eq_right q] using this

theorem unique_all (H : Cells P ℱ) {w w' : N → ℝ} (w0 : ∀ v, 0 ≤ w v) (w0' : ∀ v, 0 ≤ w' v) (h : supp w ∈ Pulled ℱ) (h' : supp w' ∈ Pulled ℱ) (e : ∑ v, w v • P v = ∑ v, w' v • P v) : w = w' := by
  obtain ⟨F, p⟩ := h
  obtain ⟨F', p'⟩ := h'
  have hi := fun F hF G hG => H.inter (F := F) (G := G) hF hG
  have c1 := H.common p.mem p'.mem w0 w0' p.sub p'.sub e
  have c2 := H.common p'.mem p.mem w0' w0 p'.sub p.sub e.symm
  rw [inter_comm] at c2
  exact unique_in_face H _ _ (H.inter p.mem p'.mem) rfl _ _ w0 w0' (p.restrict hi _ (H.inter p.mem p'.mem) inter_subset_left c1) (p'.restrict hi _ (H.inter p.mem p'.mem) inter_subset_right c2) e

/-- the simplices with all names in another face are those of the common face -/
theorem pull_common (hi : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ) {F F' : Finset N} (hF : F ∈ ℱ) (hF' : F' ∈ ℱ) (σ : Finset N) : (Pull ℱ F σ ∧ σ ⊆ F') ↔ Pull ℱ (F ∩ F') σ :=
  ⟨fun h => h.1.restrict hi _ (hi F hF F' hF') inter_subset_left (subset_inter h.1.sub h.2), fun h => ⟨h.extend hF inter_subset_left, h.sub.trans inter_subset_right⟩⟩

/-- **Section 10, cones divided by one order of the rays.** `𝒞` is a list of pointed cones of which any two meet exactly in a common face, for example one cone, or the cones of the highest dimension of a fan. -/
theorem pulling_cones {𝒞 : Set (Finset N)} (H : IsFan P 𝒞) :
    -- each vector has at most one list of coefficients
    (∀ w w' : N → ℝ, (∀ v, 0 ≤ w v) → (∀ v, 0 ≤ w' v) → supp w ∈ Pulled (Faces P 𝒞) → supp w' ∈ Pulled (Faces P 𝒞) → ∑ v, w v • P v = ∑ v, w' v • P v → w = w') ∧
    -- the simplicial cones of the division of a cell or face fill it
    (∀ F ∈ Faces P 𝒞, ∀ x, x ∈ coneOf P F ↔ ∃ w : N → ℝ, (∀ v, 0 ≤ w v) ∧ Pull (Faces P 𝒞) F (supp w) ∧ x = ∑ v, w v • P v) ∧
    -- they are simplicial cones, on old rays, and their faces are in the division
    (∀ F σ, Pull (Faces P 𝒞) F σ → σ ⊆ F ∧ (LinearIndependent ℝ fun v : σ => P v) ∧ ∀ τ ⊆ σ, Pull (Faces P 𝒞) F τ) ∧
    -- the divisions agree on common faces
    (∀ F ∈ Faces P 𝒞, ∀ F' ∈ Faces P 𝒞, ∀ σ, (Pull (Faces P 𝒞) F σ ∧ σ ⊆ F' ↔ Pull (Faces P 𝒞) (F ∩ F') σ) ∧ (Pull (Faces P 𝒞) F' σ ∧ σ ⊆ F ↔ Pull (Faces P 𝒞) (F ∩ F') σ)) := by
  have K := H.cells
  have hi := fun F hF G hG => K.inter (F := F) (G := G) hF hG
  refine ⟨fun w w' w0 w0' h h' e => unique_all K w0 w0' h h' e, fun F hF x => ⟨exists_weights K _ F hF rfl x, fun ⟨w, w0, p, e⟩ => ⟨w, w0, p.sub, e⟩⟩, fun F σ h => ⟨h.sub, ?_, h.down⟩, fun F hF F' hF' σ => ⟨pull_common hi hF hF' σ, by rw [inter_comm]; exact pull_common hi hF' hF σ⟩⟩
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  let G : N → ℝ := fun v => if hv : v ∈ σ then g ⟨v, hv⟩ else 0
  have G1 : ∀ v : σ, G v = g v := fun v => dite_eq_left v.2
  have G0 : ∀ v, v ∉ σ → G v = 0 := fun v hv => dite_eq_right hv
  have Gs : ∑ v, G v • P v = 0 := by
    rw [← Finset.sum_subset (subset_univ σ) fun v _ hv => by rw [G0 v hv, zero_smul], ← Finset.sum_coe_sort σ, ← hg]
    exact Finset.sum_congr rfl fun v _ => by rw [G1]
  let w : N → ℝ := fun v => |G v|
  have ws : ∀ f : N → ℝ, (∀ v, G v = 0 → f v = 0) → supp f ∈ Pulled (Faces P 𝒞) := fun f hf => ⟨F, h.down _ fun v hv => by by_contra k; exact mem_supp.1 hv (hf v (G0 v k))⟩
  have := unique_all K (w := w) (w' := fun v => |G v| + G v) (fun v => abs_nonneg _) (fun v => by linarith [neg_abs_le (G v)]) (ws _ fun v k => by simp only [w]; rw [k, abs_zero]) (ws _ fun v k => by show |G v| + G v = 0; rw [k, abs_zero, add_zero])
    (by simp only [add_smul, Finset.sum_add_distrib]; rw [Gs, add_zero])
  have := congrFun this i
  simp only [w] at this
  rw [← G1]; linarith

/-! ### Polytopes -/

/-- `G` is the set of the vertices of a face of the polytope with the vertices in `F`: an affine function `l - c` is `≥ 0` on `F` and `0` exactly at `G`. -/
def IsPolyFace (P : N → E) (F G : Finset N) : Prop := G ⊆ F ∧ ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ v ∈ F, c ≤ l (P v) ∧ (l (P v) = c ↔ v ∈ G)

/-- **A list of polytopes any two of which meet exactly in a common face.** -/
def IsComplex (P : N → E) (𝒞 : Set (Finset N)) : Prop := ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, IsPolyFace P C (C ∩ D) ∧ convexHull ℝ (P '' C) ∩ convexHull ℝ (P '' D) ⊆ convexHull ℝ (P '' (C ∩ D : Finset N))

/-- all faces of the polytopes of a list -/
def PolyFaces (P : N → E) (𝒞 : Set (Finset N)) : Set (Finset N) := {G | ∃ C ∈ 𝒞, IsPolyFace P C G}

/-- the points at the height 1 -/
def lift (P : N → E) : N → ℝ × E := fun v => (1, P v)

theorem lift_sum (a : N → ℝ) : ∑ v, a v • lift P v = (∑ v, a v, ∑ v, a v • P v) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; simp [lift]
  · rw [Prod.snd_sum]; simp [lift]

theorem face_lift (F G : Finset N) : IsPolyFace P F G ↔ IsFace (lift P) F G := by
  constructor
  · rintro ⟨s, l, c, h⟩
    refine ⟨s, l.comp (LinearMap.snd ℝ ℝ E) - c • LinearMap.fst ℝ ℝ E, fun v hv => ?_⟩
    have e : (l.comp (LinearMap.snd ℝ ℝ E) - c • LinearMap.fst ℝ ℝ E) (lift P v) = l (P v) - c := by simp [lift]
    rw [e, sub_eq_zero]; exact ⟨sub_nonneg.2 (h v hv).1, (h v hv).2⟩
  · rintro ⟨s, l, h⟩
    refine ⟨s, l.comp (LinearMap.inr ℝ ℝ E), -l (1, 0), fun v hv => ?_⟩
    have e : l (lift P v) = l (1, 0) + l.comp (LinearMap.inr ℝ ℝ E) (P v) := by
      rw [LinearMap.comp_apply, ← map_add]; simp [lift]
    have := h v hv
    rw [e] at this
    exact ⟨by linarith [this.1], by rw [← this.2]; constructor <;> intro k <;> linarith⟩

theorem cone_lift {F : Finset N} {x : E} : (1, x) ∈ coneOf (lift P) F ↔ x ∈ convexHull ℝ (P '' F) := by
  rw [hull_part]
  constructor
  · rintro ⟨a, a0, as, e⟩
    rw [lift_sum] at e
    exact ⟨a, a0, (congrArg Prod.fst e).symm, fun i hi => as (mem_supp.2 hi), congrArg Prod.snd e⟩
  · rintro ⟨a, a0, a1, as, e⟩
    exact ⟨a, a0, fun i hi => as i (mem_supp.1 hi), by rw [lift_sum, a1, ← e]⟩

theorem fan_lift {𝒞 : Set (Finset N)} (H : IsComplex P 𝒞) : IsFan (lift P) 𝒞 := by
  refine ⟨fun C _ => (face_lift C ∅).1 ⟨empty_subset _, 0, -1, fun v _ => ⟨by simp, by simp⟩⟩, fun C hC D hD => ⟨(face_lift _ _).1 (H C hC D hD).1, ?_⟩⟩
  rintro ⟨s, x⟩ ⟨hc, hd⟩
  have s0 : 0 ≤ s := by obtain ⟨a, a0, -, e⟩ := hc; rw [lift_sum] at e; rw [show s = ∑ v, a v from congrArg Prod.fst e]; exact Finset.sum_nonneg fun v _ => a0 v
  have sc : ∀ {F : Finset N} {t : ℝ} {z : ℝ × E}, 0 ≤ t → z ∈ coneOf (lift P) F → t • z ∈ coneOf (lift P) F := fun {F t z} t0 ⟨a, a0, as, e⟩ =>
    ⟨fun v => t * a v, fun v => mul_nonneg t0 (a0 v), fun v hv => as (mem_supp.2 (right_ne_zero_of_mul ((mem_supp (f := fun v => t * a v)).1 hv))), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _⟩
  rcases s0.lt_or_eq with q | q
  · have k : s⁻¹ • (s, x) = ((1 : ℝ), s⁻¹ • x) := by rw [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ q.ne']
    have h1 := sc (inv_pos.2 q).le hc; have h2 := sc (inv_pos.2 q).le hd
    rw [k] at h1 h2
    have := sc q.le (cone_lift.2 ((H C hC D hD).2 ⟨cone_lift.1 h1, cone_lift.1 h2⟩))
    rwa [← k, smul_smul, mul_inv_cancel₀ q.ne', one_smul] at this
  · obtain ⟨a, a0, -, e⟩ := hc
    rw [lift_sum] at e
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => a0 v).1 ((congrArg Prod.fst e).symm.trans q.symm)
    have z : ∀ v, a v = 0 := fun v => z v (mem_univ v)
    exact ⟨a, a0, by rw [supp_empty.2 z]; exact empty_subset _, by rw [lift_sum]; exact e⟩

/-- **Section 10, polytopes divided by one order of the vertices.** -/
theorem pulling_polytopes {𝒞 : Set (Finset N)} (H : IsComplex P 𝒞) :
    -- the division by the order is a division of the union of the polytopes into simplices
    Division P (Pulled (PolyFaces P 𝒞)) (⋃ C ∈ 𝒞, convexHull ℝ (P '' C)) ∧
    -- the simplices of the division of one polytope or face are a division of it
    (∀ F ∈ PolyFaces P 𝒞, Division P {σ | Pull (PolyFaces P 𝒞) F σ} (convexHull ℝ (P '' F))) ∧
    -- the divisions agree on common faces
    (∀ F ∈ PolyFaces P 𝒞, ∀ F' ∈ PolyFaces P 𝒞, ∀ σ, (Pull (PolyFaces P 𝒞) F σ ∧ σ ⊆ F' ↔ Pull (PolyFaces P 𝒞) (F ∩ F') σ) ∧ (Pull (PolyFaces P 𝒞) F' σ ∧ σ ⊆ F ↔ Pull (PolyFaces P 𝒞) (F ∩ F') σ)) := by
  have e : PolyFaces P 𝒞 = Faces (lift P) 𝒞 := by ext G; exact exists_congr fun C => and_congr_right fun _ => face_lift C G
  obtain ⟨h1, h2, h3, h4⟩ := pulling_cones (fan_lift H)
  rw [e]
  have inj : ∀ w w', Wt (Pulled (Faces (lift P) 𝒞)) w → Wt (Pulled (Faces (lift P) 𝒞)) w' → ∑ i, w i • P i = ∑ i, w' i • P i → w = w' := fun w w' k k' q =>
    h1 w w' k.nn k'.nn k.tab k'.tab (by rw [lift_sum, lift_sum, k.one, k'.one, q])
  have fill : ∀ F ∈ Faces (lift P) 𝒞, ∀ x, x ∈ convexHull ℝ (P '' F) ↔ ∃ w, Wt {σ | Pull (Faces (lift P) 𝒞) F σ} w ∧ x = ∑ i, w i • P i := fun F hF x => by
    rw [← cone_lift, h2 F hF]
    constructor
    · rintro ⟨w, w0, p, q⟩
      rw [lift_sum] at q
      exact ⟨w, ⟨w0, (congrArg Prod.fst q).symm, p⟩, congrArg Prod.snd q⟩
    · rintro ⟨w, k, q⟩
      exact ⟨w, k.nn, k.tab, by rw [lift_sum, k.one, ← q]⟩
  have self : ∀ C ∈ 𝒞, C ∈ Faces (lift P) 𝒞 := fun C hC => ⟨C, hC, Subset.refl _, 0, fun v hv => ⟨le_rfl, fun _ => hv, fun _ => rfl⟩⟩
  refine ⟨⟨fun A ⟨F, hA⟩ B hB => ⟨F, hA.down B hB⟩, inj, fun x => ?_⟩, fun F hF => ⟨fun A hA B hB => Pull.down hA B hB, fun w w' k k' q => inj w w' ⟨k.nn, k.one, F, k.tab⟩ ⟨k'.nn, k'.one, F, k'.tab⟩ q, fill F hF⟩, h4⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨C, hC, hx⟩
    obtain ⟨w, k, q⟩ := (fill C (self C hC) x).1 hx
    exact ⟨w, ⟨k.nn, k.one, C, k.tab⟩, q⟩
  · rintro ⟨w, ⟨k0, k1, F, k⟩, q⟩
    obtain ⟨C, hC, hF⟩ := id k.mem
    exact ⟨C, hC, (fill C (self C hC) x).2 ⟨w, ⟨k0, k1, k.extend (self C hC) hF.1⟩, q⟩⟩

end pulling

end MarkedFacets.Remarks.Collar
