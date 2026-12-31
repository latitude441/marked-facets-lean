/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.StraightFamily
public import Library.Polytopes.AuxHsccuts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
refine_fan. Let q_x be the vertices of all bodies, and phi_j the form with phi_j = 1 on F_j; phi_j < 1 at the vertices of the other bodies. (1) `base`. For a small eps > 0 let h0 be the maximum of the forms phi_j, phi_j - eps m_jA (m_jA the facet forms of the cone F_j), and +-eps x_k. All these forms are <= 1 at all q_x, and each of them is 1 at vertices of one body only. So h0 = phi_j exactly on the cone F_j, and h0 > 0 outside 0. (2) `bend`. Let s be a cone of Sigma of dimension < 4, and r =/= 0 a form that is 0 on s. For b >= 0 let N(b) be the sum of the b_x over the vertices q_x that are not generators of s. There is delta > 0 with delta N(b) <= sum b_x - h0(sum b_x q_x) for all b >= 0 with sum b_x q_x in the cone of s. Indeed these b, with the coefficients of the point in s, are a cone given by finitely many inequalities; it has finitely many generators (`dd`, the double description), the right side is superadditive, and at a generator the right side is >= 0; if it is 0, then all q_x with b_x > 0 are in one body F_j (by (1)), the point is in the common face of F_j and s, and so N(b) = 0. For 0 < eta < delta, eta < 1, let h1 be the maximum of the finitely many extreme forms t with t(q_x) <= 1 for the generators q_x of s and t(q_x) <= 1 - eta for the other q_x (again `dd`; the set of these t is bounded because the bodies are around 0). On F_j we have M h1 + |r| <= M phi_j for a large M. If z is in s and in no F_j, then h1(z) > h0(z): otherwise Farkas gives b >= 0 with z = sum b_x q_x and sum b_x - eta N(b) <= h0(z), so N(b) = 0 and sum b_x = h0(z), and by (1) z is in one F_j, a contradiction. (3) `refine_fan`. Let g_s = max(M h0, M h1 + |r|) and h = (h0 + sum_s g_s)/(1 + sum_s M_s), the sum over all cones s of dimension < 4. Then h is a maximum of finitely many forms, h >= phi_j, and h = phi_j exactly on F_j. Let D be a domain of linearity (with inner points) of a form t that is none of the phi_j. An inner point z of D is in no F_j: t - phi_j >= 0 near z, with the value 0 at z, gives t = phi_j. It is in no cone s of dimension < 4: on D the function h is linear, so each convex summand is linear there; but near z along the line z + eps r the summand g_s is at least M h1 + |r|, with equality at z, and this is not linear. So the inner part of D, which is connected, is in the disjoint union of the closed cones of dimension 4 without their common faces, hence in one of them, and D is in this cone.

Definitions. `IsMax`: h is the maximum of the forms in T. `Mx`: a convex piecewise linear function: the maximum of finitely many linear forms. `q`: The vertices of all bodies. `Base`: The first function h0: the maximum of forms that are at most 1 at the vertices of the bodies, each of them 1 at vertices of one body only; h0 is phi_j exactly on the cone of the body j.

=== STATEMENTS
* dd : a cone given by finitely many inequalities has finitely many generators
* mid : Convexity at the middle point
* form_zero : a form that is 0 on a body is 0
* rec_zero : a form that is not positive on all bodies is 0
* Base.tight : equality: only vertices of one body
* bend : THE BEND: for a cone s of the fan that contains no body and a form a that is 0 on s: a second convex function h1, larger than h0 on s outside of the bodies, and smaller than phi_j by a multiple of |a| on each body j
* full_max : The forms with a cell of full dimension are enough
* full_eq : a cone of full dimension is not a proper part of a cone of the fan
* refine_fan : One fan has a convex refinement. Note: `Cfg` at y and `IsStraight (p y) v K e` are the hypotheses on Sigma (see `straight`). `IsMax T h` says that h is the maximum of the forms in the finite set T, so h is convex and piecewise linear, and its domains of linearity are the sets {t = h} with t in T; each of them has inner points, so no form of T is superfluous. Differences: the paper takes another h (its h0 is the gauge function of the prepared hull of the bodies); the statement here is about any h, as in the paper. The number of bodies can be 1. No hypothesis is added.
-/

/-! # Marked facet steps: convex refinement

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.dupNamespace false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Refine

open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq

open PL.M6.Straight

section dd

open scoped NNReal

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem sp_smul {G : Set V} {x : V} {r : ℝ} (r0 : 0 ≤ r) (h : x ∈ Submodule.span ℝ≥0 G) : r • x ∈ Submodule.span ℝ≥0 G :=
  Submodule.smul_mem _ (⟨r, r0⟩ : ℝ≥0) h

theorem dd_step (G : Finset V) (a : V →ₗ[ℝ] ℝ) : ∃ G' : Finset V, (∀ g ∈ G', g ∈ Submodule.span ℝ≥0 (G : Set V) ∧ 0 ≤ a g) ∧ ∀ x ∈ Submodule.span ℝ≥0 (G : Set V), 0 ≤ a x → x ∈ Submodule.span ℝ≥0 (G' : Set V) := by
  classical
  refine ⟨G.filter (fun g => 0 ≤ a g) ∪ ((G.filter fun g => 0 < a g) ×ˢ (G.filter fun g => a g < 0)).image fun x => (-a x.2) • x.1 + a x.1 • x.2, fun g hg => ?_, fun x hx x0 => ?_⟩
  · rcases Finset.mem_union.1 hg with h | h
    · rw [Finset.mem_filter] at h; exact ⟨Submodule.subset_span h.1, h.2⟩
    · obtain ⟨⟨u, w⟩, h', rfl⟩ := Finset.mem_image.1 h
      have k1 := Finset.mem_filter.1 (Finset.mem_product.1 h').1
      have k2 := Finset.mem_filter.1 (Finset.mem_product.1 h').2
      refine ⟨Submodule.add_mem _ (sp_smul (by linarith [k2.2]) (Submodule.subset_span k1.1)) (sp_smul k1.2.le (Submodule.subset_span k2.1)), ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]; linarith [mul_comm (a u) (a w)]
  · obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 hx
    set G' := G.filter (fun g => 0 ≤ a g) ∪ ((G.filter fun g => 0 < a g) ×ˢ (G.filter fun g => a g < 0)).image fun x => (-a x.2) • x.1 + a x.1 • x.2 with hG'
    have m1 : ∀ g ∈ G, 0 ≤ a g → g ∈ Submodule.span ℝ≥0 (G' : Set V) := fun g h h' => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, h'⟩)))
    have m2 : ∀ u ∈ G, ∀ w ∈ G, 0 < a u → a w < 0 → (-a w) • u + a u • w ∈ Submodule.span ℝ≥0 (G' : Set V) := fun u hu w hw h h' =>
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(u, w), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hu, h⟩, Finset.mem_filter.2 ⟨hw, h'⟩⟩, rfl⟩)))
    have cs : ∀ g, c g • g = (c g : ℝ) • g := fun g => rfl
    simp only [cs] at x0 ⊢
    set A := G.filter fun g => 0 ≤ a g
    set B := G.filter fun g => ¬ 0 ≤ a g
    have spl : ∀ {M : Type} [AddCommMonoid M] (f : V → M), ∑ g ∈ G, f g = ∑ g ∈ A, f g + ∑ g ∈ B, f g := fun f => (Finset.sum_filter_add_sum_filter_not G _ f).symm
    set P := ∑ g ∈ A, (c g : ℝ) * a g with hP
    set N := ∑ g ∈ B, (c g : ℝ) * (-a g) with hN
    have PN : N ≤ P := by
      rw [map_sum, spl] at x0
      simp only [map_smul, smul_eq_mul] at x0
      rw [← hP] at x0
      have : ∑ g ∈ B, (c g : ℝ) * a g = -N := by rw [hN, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
      rw [this] at x0; linarith
    have Bn : ∀ g ∈ B, g ∈ G ∧ a g < 0 := fun g h => by have := Finset.mem_filter.1 h; exact ⟨this.1, not_le.1 this.2⟩
    have An : ∀ g ∈ A, g ∈ G ∧ 0 ≤ a g := fun g h => Finset.mem_filter.1 h
    have N0 : ∀ g ∈ B, 0 ≤ (c g : ℝ) * (-a g) := fun g h => mul_nonneg (c g).2 (by linarith [(Bn g h).2])
    have N0' : 0 ≤ N := Finset.sum_nonneg N0
    rcases (N0'.trans PN).eq_or_lt with q | q
    · have k := (Finset.sum_eq_zero_iff_of_nonneg N0).1 (le_antisymm (by rw [q]; exact PN) N0')
      rw [spl, Finset.sum_eq_zero (s := B) fun g hg => ?_, add_zero]
      · exact Submodule.sum_mem _ fun g hg => sp_smul (c g).2 (m1 g (An g hg).1 (An g hg).2)
      · rw [(mul_eq_zero.1 (k g hg)).resolve_right (by linarith [(Bn g hg).2]), zero_smul]
    · have key : ∑ g ∈ G, (c g : ℝ) • g = ∑ u ∈ A, ((c u : ℝ) * (1 - N / P)) • u + ∑ u ∈ A, ∑ w ∈ B, ((c u : ℝ) * c w / P) • ((-a w) • u + a u • w) := by
        rw [spl]
        have e1 : ∀ u, ∑ w ∈ B, ((c u : ℝ) * c w / P) • ((-a w) • u + a u • w) = ((c u : ℝ) * (N / P)) • u + ∑ w ∈ B, ((c u : ℝ) * a u * (c w / P)) • w := fun u => by
          simp only [smul_add, smul_smul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_smul]; congr 1
            rw [hN, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
          · exact Finset.sum_congr rfl fun w _ => by congr 1; ring
        rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← add_smul]; congr 1; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_smul, ← Finset.sum_mul, ← hP]; congr 1; field_simp
      rw [key]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun g hg => sp_smul (mul_nonneg (c g).2 (by rw [sub_nonneg, div_le_one q]; exact PN)) (m1 g (An g hg).1 (An g hg).2)) (Submodule.sum_mem _ fun u hu => Submodule.sum_mem _ fun w hw => ?_)
      rcases (An u hu).2.eq_or_lt with r | r
      · rw [← r, zero_smul, add_zero]
        exact sp_smul (div_nonneg (mul_nonneg (c u).2 (c w).2) q.le) (sp_smul (by linarith [(Bn w hw).2]) (m1 u (An u hu).1 (An u hu).2))
      · exact sp_smul (div_nonneg (mul_nonneg (c u).2 (c w).2) q.le) (m2 u (An u hu).1 w (Bn w hw).1 r (Bn w hw).2)

theorem dd_list (G : Finset V) (L : List (V →ₗ[ℝ] ℝ)) : ∃ G' : Finset V, (∀ g ∈ G', ∀ a ∈ L, 0 ≤ a g) ∧ (∀ g ∈ G', g ∈ Submodule.span ℝ≥0 (G : Set V)) ∧ ∀ x ∈ Submodule.span ℝ≥0 (G : Set V), (∀ a ∈ L, 0 ≤ a x) → x ∈ Submodule.span ℝ≥0 (G' : Set V) := by
  induction L with
  | nil => exact ⟨G, fun _ _ _ h => absurd h List.not_mem_nil, fun g h => Submodule.subset_span h, fun x h _ => h⟩
  | cons a L ih =>
    obtain ⟨G1, h1, h2, h3⟩ := ih
    obtain ⟨G2, k1, k2⟩ := dd_step G1 a
    have nn : ∀ x ∈ Submodule.span ℝ≥0 (G1 : Set V), ∀ b ∈ L, 0 ≤ b x := fun x hx b hb => by
      obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 hx
      rw [map_sum]; exact Finset.sum_nonneg fun g hg => by
        rw [show c g • g = (c g : ℝ) • g from rfl, map_smul]; exact mul_nonneg (c g).2 (h1 g hg b hb)
    refine ⟨G2, fun g hg b hb => ?_, fun g hg => Submodule.span_le.2 (fun x hx => h2 x hx) (k1 g hg).1, fun x hx hb => k2 x (h3 x hx fun b h => hb b (List.mem_cons_of_mem _ h)) (hb a List.mem_cons_self)⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (k1 g hg).2
    · exact nn g (k1 g hg).1 b hb

/-- a cone given by finitely many inequalities has finitely many generators -/
theorem dd [FiniteDimensional ℝ V] {κ : Type} [Finite κ] (a : κ → V →ₗ[ℝ] ℝ) : ∃ G : Finset V, (∀ g ∈ G, ∀ k, 0 ≤ a k g) ∧ ∀ x, (∀ k, 0 ≤ a k x) → ∃ c : V → ℝ, (∀ g, 0 ≤ c g) ∧ x = ∑ g ∈ G, c g • g := by
  classical
  have := Fintype.ofFinite κ
  let b := Module.finBasis ℝ V
  let G0 : Finset V := Finset.univ.image b ∪ Finset.univ.image fun i => -b i
  have all : ∀ x : V, x ∈ Submodule.span ℝ≥0 (G0 : Set V) := fun x => by
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases le_total 0 (b.repr x i) with h | h
    · exact sp_smul h (Submodule.subset_span (by simp [G0]))
    · rw [← neg_smul_neg]; exact sp_smul (neg_nonneg.2 h) (Submodule.subset_span (by simp [G0]))
  obtain ⟨G, h1, -, h3⟩ := dd_list G0 (Finset.univ.toList.map a)
  refine ⟨G, fun g hg k => h1 g hg _ (List.mem_map.2 ⟨k, by simp, rfl⟩), fun x hx => ?_⟩
  obtain ⟨c, -, h⟩ := Submodule.mem_span_finset.1 (h3 x (all x) fun f hf => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf; exact hx k)
  exact ⟨fun g => c g, fun g => (c g).2, h.symm⟩

end dd

/-! ### Maxima of finitely many linear forms -/
/-- h is the maximum of the forms in T -/
def IsMax (T : Finset (EV 4)) (h : EV 4 → ℝ) : Prop := ∀ x, (∀ t ∈ T, t ⬝ᵥ x ≤ h x) ∧ ∃ t ∈ T, h x = t ⬝ᵥ x

/-- a convex piecewise linear function: the maximum of finitely many linear forms -/
def Mx (h : EV 4 → ℝ) : Prop := ∃ T, IsMax T h

namespace Mx

variable {h h' : EV 4 → ℝ}

theorem lin (a : EV 4) : Mx fun x => a ⬝ᵥ x := ⟨{a}, fun x => ⟨fun t ht => by rw [Finset.mem_singleton.1 ht], a, Finset.mem_singleton_self _, rfl⟩⟩

theorem add (H : Mx h) (H' : Mx h') : Mx fun x => h x + h' x := by
  classical
  obtain ⟨T, k⟩ := H; obtain ⟨T', k'⟩ := H'
  refine ⟨(T ×ˢ T').image fun z => z.1 + z.2, fun x => ⟨fun t ht => ?_, ?_⟩⟩
  · obtain ⟨⟨a, b⟩, hz, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_product] at hz
    rw [add_dotProduct]; exact add_le_add ((k x).1 _ hz.1) ((k' x).1 _ hz.2)
  · obtain ⟨a, ha, e⟩ := (k x).2; obtain ⟨b, hb, e'⟩ := (k' x).2
    exact ⟨a + b, Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, by show h x + h' x = _; rw [add_dotProduct, e, e']⟩

theorem mul (H : Mx h) {c : ℝ} (c0 : 0 ≤ c) : Mx fun x => c * h x := by
  classical
  obtain ⟨T, k⟩ := H
  refine ⟨T.image fun t => c • t, fun x => ⟨fun t ht => ?_, ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [smul_dotProduct, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((k x).1 a ha) c0
  · obtain ⟨a, ha, e⟩ := (k x).2
    exact ⟨c • a, Finset.mem_image_of_mem _ ha, by show c * h x = _; rw [smul_dotProduct, smul_eq_mul, e]⟩

theorem max (H : Mx h) (H' : Mx h') : Mx fun x => max (h x) (h' x) := by
  classical
  obtain ⟨T, k⟩ := H; obtain ⟨T', k'⟩ := H'
  refine ⟨T ∪ T', fun x => ⟨fun t ht => ?_, ?_⟩⟩
  · rcases Finset.mem_union.1 ht with q | q
    · exact ((k x).1 t q).trans (le_max_left _ _)
    · exact ((k' x).1 t q).trans (le_max_right _ _)
  · obtain ⟨a, ha, e⟩ := (k x).2; obtain ⟨b, hb, e'⟩ := (k' x).2
    rcases le_total (h x) (h' x) with q | q
    · exact ⟨b, Finset.mem_union_right _ hb, by show Max.max (h x) (h' x) = _; rw [max_eq_right q, e']⟩
    · exact ⟨a, Finset.mem_union_left _ ha, by show Max.max (h x) (h' x) = _; rw [max_eq_left q, e]⟩

theorem sum {ι : Type} (I : Finset ι) {h : ι → EV 4 → ℝ} (H : ∀ i ∈ I, Mx (h i)) : Mx fun x => ∑ i ∈ I, h i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using lin 0
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

theorem abs (H : Mx h) (a : EV 4) : Mx fun x => h x + |a ⬝ᵥ x| := by
  have := (H.add (lin a)).max (H.add (lin (-a)))
  refine cast (congrArg Mx (funext fun x => ?_)) this
  rw [neg_dotProduct, max_add_add_left, abs_eq_max_neg]

/-- convexity at the middle point -/
theorem mid (H : Mx h) (x w : EV 4) : 2 * h x ≤ h (x + w) + h (x - w) := by
  obtain ⟨T, k⟩ := H
  obtain ⟨t, ht, e⟩ := (k x).2
  have h1 := (k (x + w)).1 t ht
  have h2 := (k (x - w)).1 t ht
  rw [dotProduct_add] at h1; rw [dotProduct_sub] at h2
  linarith

theorem sub (H : Mx h) {ι : Type} (I : Finset ι) (c : ι → ℝ) (c0 : ∀ i ∈ I, 0 ≤ c i) (x : ι → EV 4) : h (∑ i ∈ I, c i • x i) ≤ ∑ i ∈ I, c i * h (x i) := by
  obtain ⟨T, k⟩ := H
  obtain ⟨t, ht, e⟩ := (k (∑ i ∈ I, c i • x i)).2
  rw [e, dotProduct_sum]
  exact Finset.sum_le_sum fun i hi => by rw [dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((k _).1 t ht) (c0 i hi)

end Mx

section closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type} [Fintype W]

theorem cone_smul {v : W → E} {s : Set W} {x : E} (hx : x ∈ cone v s) {t : ℝ} (t0 : 0 ≤ t) : t • x ∈ cone v s := by
  obtain ⟨c, c0, c1, rfl⟩ := hx
  exact ⟨fun w => t * c w, fun w => mul_nonneg t0 (c0 w), fun w h => by simp [c1 w h], by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => smul_smul _ _ _⟩

theorem cone_closed {v : W → E} {s : Set W} (pt : ∀ x ∈ cone v s, -x ∈ cone v s → x = 0) (ne : ∀ w ∈ s, v w ≠ 0) : IsClosed (cone v s) := by
  classical
  let T : (W → ℝ) → E := fun c => ∑ w, c w • v w
  have Tc : Continuous T := continuous_finsetSum _ fun w _ => (continuous_apply w).smul continuous_const
  have Ts : ∀ (t : ℝ) c, T (t • c) = t • T c := fun t c => by simp only [T, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  have cb : ∀ R : ℝ, IsCompact {c : W → ℝ | (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ ∑ w, c w ≤ R} := fun R => by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : W → ℝ)) (r := |R|)).subset fun c hc => ?_)
    · have h1 : IsClosed {c : W → ℝ | ∀ w, 0 ≤ c w} := by rw [Set.ofPred_forall]; exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
      have h2 : IsClosed {c : W → ℝ | ∀ w, w ∉ s → c w = 0} := by
        rw [Set.ofPred_forall]; refine isClosed_iInter fun w => ?_
        rw [Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_eq (continuous_apply w) continuous_const
      exact h1.inter (h2.inter (isClosed_le (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const))
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro w
      rw [Real.norm_of_nonneg (hc.1 w)]
      exact ((Finset.single_le_sum (fun w _ => hc.1 w) (Finset.mem_univ w)).trans hc.2.2).trans (le_abs_self R)
  have nz : ∀ c : W → ℝ, (∀ w, 0 ≤ c w) → (∀ w, w ∉ s → c w = 0) → T c = 0 → c = 0 := fun c c0 c1 h => by
    funext w0
    by_contra q
    have p : 0 < c w0 := lt_of_le_of_ne (c0 w0) fun r => q r.symm
    have hw : w0 ∈ s := by by_contra r; exact q (c1 w0 r)
    have e : -(c w0 • v w0) = ∑ w, (Function.update c w0 0) w • v w := by
      have := Finset.add_sum_erase Finset.univ (fun w => c w • v w) (Finset.mem_univ w0)
      have e2 : ∑ w, (Function.update c w0 0) w • v w = ∑ w ∈ Finset.univ.erase w0, c w • v w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
        simp only [Function.update_self, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      rw [e2, neg_eq_iff_add_eq_zero, this]; exact h
    have := pt _ (cone_smul (cone_gen hw) p.le) ⟨_, fun w => ?_, fun w h' => ?_, e⟩
    · exact ne w0 hw ((smul_eq_zero.1 this).resolve_left p.ne')
    · by_cases r : w = w0
      · rw [r, Function.update_self]
      · rw [Function.update_of_ne r]; exact c0 w
    · by_cases r : w = w0
      · rw [r, Function.update_self]
      · rw [Function.update_of_ne r]; exact c1 w h'
  obtain ⟨m, m0, hm⟩ := ((cb 1).inter_right (isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) (continuous_const (y := (1 : ℝ))))).exists_forall_le' (f := fun c => ‖T c‖) Tc.norm.continuousOn (a := 0) fun c hc => norm_pos_iff.2 fun q => by
    have h0 := nz c hc.1.1 hc.1.2.1 q
    have h1' : ∑ w, c w = 1 := hc.2
    rw [h0] at h1'; simp at h1'
  have big : ∀ c : W → ℝ, (∀ w, 0 ≤ c w) → (∀ w, w ∉ s → c w = 0) → m * ∑ w, c w ≤ ‖T c‖ := fun c c0 c1 => by
    rcases (Finset.sum_nonneg fun w _ => c0 w : 0 ≤ ∑ w, c w).eq_or_lt with q | q
    · rw [← q, mul_zero]; exact norm_nonneg _
    · have e1 : ∑ w, ((∑ w, c w)⁻¹ • c) w = 1 := by simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, inv_mul_cancel₀ q.ne']
      have := hm ((∑ w, c w)⁻¹ • c) ⟨⟨fun w => mul_nonneg (inv_pos.2 q).le (c0 w), fun w h => by simp [c1 w h], e1.le⟩, e1⟩
      simp only [Ts] at this
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 q).le, ← div_eq_inv_mul, le_div_iff₀ q] at this
      exact this
  refine isClosed_of_closure_subset fun x hx => ?_
  have Q := (cb ((‖x‖ + 1) / m)).image Tc
  have sub : cone v s ∩ Metric.ball x 1 ⊆ T '' {c : W → ℝ | (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ ∑ w, c w ≤ (‖x‖ + 1) / m} := by
    rintro _ ⟨⟨c, c0, c1, rfl⟩, hb⟩
    refine ⟨c, ⟨c0, c1, ?_⟩, rfl⟩
    rw [le_div_iff₀' m0]
    refine (big c c0 c1).trans ?_
    have h1 : ‖T c - x‖ < 1 := by rw [← dist_eq_norm]; exact hb
    have h2 := norm_add_le (T c - x) x
    rw [sub_add_cancel] at h2; linarith
  have hx' : x ∈ closure (cone v s ∩ Metric.ball x 1) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨z, hz, hz'⟩ := hx _ (inter_mem ht (Metric.ball_mem_nhds x one_pos))
    exact ⟨z, hz.1, hz', hz.2⟩
  obtain ⟨c, hc, e⟩ := Q.isClosed.closure_subset_iff.2 sub hx'
  exact ⟨c, hc.1, hc.2.1, e.symm⟩

end closed

section one

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]

variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}

variable (C : Cfg p m Z φ a c) {y : S} {v : W → EV 4} (H : IsStraight (p y) v K e)

include C in
/-- a form that is 0 on a body is 0 -/
theorem form_zero {j : J} {r : EV 4} (rz : ∀ u, r ⬝ᵥ p y j u = 0) : r = 0 := by
  have P := (C.fam j).pol y
  obtain ⟨A⟩ : Nonempty (Φ j) := pol_neF (by norm_num) P
  obtain ⟨k, hk⟩ := P.kf A r fun u _ => rz u
  obtain ⟨u, hu⟩ := P.nz A
  have := rz u
  rw [hk, smul_dotProduct, smul_eq_mul] at this
  rw [hk, (mul_eq_zero.1 this).resolve_right hu.ne', zero_smul]

/-- the vertices of all bodies -/
def q (p : S → ∀ j, U j → EV 4) (y : S) (x : Σ j, U j) : EV 4 := p y x.1 x.2

include C in
/-- a form that is not positive on all bodies is 0 -/
theorem rec_zero [Nonempty J] {t : EV 4} (h : ∀ x, t ⬝ᵥ q p y x ≤ 0) : t = 0 := by
  have h1 : ∀ j, t ⬝ᵥ c j y ≤ 0 := fun j => by
    obtain ⟨b, b0, hb⟩ := C.inC y j
    rw [hb, sum_dot]; exact Finset.sum_nonpos fun u _ => mul_nonpos_of_nonneg_of_nonpos (b0 u) (h ⟨j, u⟩)
  have h2 : ∑ j, t ⬝ᵥ c j y = 0 := by rw [← dotProduct_sum, C.bal, dotProduct_zero]
  obtain ⟨j⟩ := ‹Nonempty J›
  have h3 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h1 j).1 h2 j (Finset.mem_univ j)
  refine form_zero C (y := y) (j := j) fun u0 => ?_
  by_contra r
  have P := (C.fam j).pol y
  have : Nonempty (Φ j) := pol_neF (by norm_num) P
  obtain ⟨A, hA⟩ := zero_fac P (ψ := -t) (fun u => by rw [neg_dotProduct]; exact neg_nonneg.2 (h ⟨j, u⟩)) (v0 := u0) (by rw [neg_dotProduct, neg_pos]; exact lt_of_le_of_ne (h ⟨j, u0⟩) r)
  obtain ⟨b, b0, hb⟩ := C.inC y j
  have k := C.inn y j A
  rw [hb, sum_dot] at h3 k
  have k3 := (Finset.sum_eq_zero_iff_of_nonpos fun u _ => mul_nonpos_of_nonneg_of_nonpos (b0 u) (h ⟨j, u⟩)).1 h3
  rw [Finset.sum_eq_zero fun u hu => ?_] at k
  · exact lt_irrefl _ k
  · rcases mul_eq_zero.1 (k3 u hu) with l | l
    · rw [l, zero_mul]
    · rw [hA u (by rw [neg_dotProduct, show t ⬝ᵥ p y j u = 0 from l, neg_zero]), mul_zero]

/-- the first function h0: the maximum of forms that are at most 1 at the vertices of the bodies, each of them 1 at vertices of one body only; h0 is phi_j exactly on the cone of the body j -/
structure Base (p : S → ∀ j, U j → EV 4) (φ : J → S → EV 4) (y : S) (T : Finset (EV 4)) (h : EV 4 → ℝ) : Prop where
  mx : IsMax T h
  le : ∀ t ∈ T, ∀ x, t ⬝ᵥ q p y x ≤ 1
  one : ∀ t ∈ T, ∃ j, ∀ x, t ⬝ᵥ q p y x = 1 → x.1 = j
  mem : ∀ j, φ j y ∈ T
  cell : ∀ j x, φ j y ⬝ᵥ x = h x → InC (p y j) x
  pos : ∀ x, x ≠ 0 → 0 < h x

include C in
theorem base [Nonempty J] : ∃ T h, Base p φ y T h := by
  classical
  -- one small number
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ i j, i ≠ j → ∀ u A, φ i y ⬝ᵥ p y j u - ε * (m y i A ⬝ᵥ p y j u) < 1) ∧ ∀ (x : Σ j, U j) (k : Fin 4), ε * |q p y x k| < 1 := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j, i ≠ j → ∀ u A, φ i y ⬝ᵥ p y j u - ε * (m y i A ⬝ᵥ p y j u) < 1 := by
      simp only [eventually_all]
      intro i j ij u A
      have : Tendsto (fun ε : ℝ => φ i y ⬝ᵥ p y j u - ε * (m y i A ⬝ᵥ p y j u)) (𝓝 0) (𝓝 (φ i y ⬝ᵥ p y j u - 0 * (m y i A ⬝ᵥ p y j u))) := (by fun_prop : Continuous _).tendsto 0
      exact this.eventually_lt_const (by rw [zero_mul, sub_zero]; exact C.lt y i j ij u)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ (x : Σ j, U j) (k : Fin 4), ε * |q p y x k| < 1 := by
      simp only [eventually_all]
      intro x k
      have : Tendsto (fun ε : ℝ => ε * |q p y x k|) (𝓝 0) (𝓝 (0 * |q p y x k|)) := (by fun_prop : Continuous _).tendsto 0
      exact this.eventually_lt_const (by rw [zero_mul]; exact one_pos)
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h1, h2⟩
  let T : Finset (EV 4) := (Finset.univ.image fun j => φ j y) ∪ (Finset.univ.image fun x : Σ j, Φ j => φ x.1 y - ε • m y x.1 x.2) ∪ Finset.univ.image fun x : Fin 4 × Bool => Pi.single x.1 (if x.2 then ε else -ε)
  have T1 : ∀ j, φ j y ∈ T := fun j => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have T2 : ∀ j A, φ j y - ε • m y j A ∈ T := fun j A => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x : Σ j, Φ j => φ x.1 y - ε • m y x.1 x.2) (Finset.mem_univ ⟨j, A⟩)))
  have T3 : ∀ (k : Fin 4) (b : Bool), Pi.single k (if b then ε else -ε) ∈ T := fun k b => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(k, b), Finset.mem_univ _, rfl⟩)
  have ne : T.Nonempty := ⟨_, T3 0 true⟩
  obtain ⟨j0⟩ := ‹Nonempty J›
  have all : ∀ t ∈ T, (∀ x, t ⬝ᵥ q p y x ≤ 1) ∧ ∃ j, ∀ x, t ⬝ᵥ q p y x = 1 → x.1 = j := fun t ht => by
    rcases Finset.mem_union.1 ht with ht | ht
    · rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
        refine ⟨fun x => ?_, j, fun x hx => ?_⟩
        · by_cases q : j = x.1
          · subst q; exact (C.one y x.1 x.2).le
          · exact (C.lt y j x.1 q x.2).le
        · by_contra q; exact (C.lt y j x.1 (Ne.symm q) x.2).ne hx
      · obtain ⟨⟨j, A⟩, -, rfl⟩ := Finset.mem_image.1 ht
        have ev : ∀ x, (φ j y - ε • m y j A) ⬝ᵥ q p y x = φ j y ⬝ᵥ p y x.1 x.2 - ε * (m y j A ⬝ᵥ p y x.1 x.2) := fun x => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
        refine ⟨fun x => ?_, j, fun x hx => ?_⟩
        · show (φ j y - ε • m y j A) ⬝ᵥ q p y x ≤ 1
          rw [ev]
          by_cases r : j = x.1
          · subst r; rw [C.one]; have := mul_nonneg e0.le (((C.fam x.1).pol y).nn A x.2); linarith
          · exact (he.1 j x.1 r x.2 A).le
        · replace hx : (φ j y - ε • m y j A) ⬝ᵥ q p y x = 1 := hx
          rw [ev] at hx
          by_contra r; exact (he.1 j x.1 (Ne.symm r) x.2 A).ne hx
    · obtain ⟨⟨k, b⟩, -, rfl⟩ := Finset.mem_image.1 ht
      have lt : ∀ x, (Pi.single k (if b then ε else -ε) : EV 4) ⬝ᵥ q p y x < 1 := fun x => by
        rw [single_dotProduct]
        refine lt_of_le_of_lt ?_ (he.2 x k)
        rcases b with _ | _
        · have := neg_abs_le (q p y x k); simp only [Bool.false_eq_true, if_false]; nlinarith
        · have := le_abs_self (q p y x k); simp only [if_true]; nlinarith
      exact ⟨fun x => (lt x).le, j0, fun x hx => absurd hx (lt x).ne⟩
  refine ⟨T, fun x => T.sup' ne fun t => t ⬝ᵥ x, fun x => ⟨fun t ht => Finset.le_sup' (fun t => t ⬝ᵥ x) ht, ?_⟩, fun t ht => (all t ht).1, fun t ht => (all t ht).2, T1, fun j x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_sup' ne fun t => t ⬝ᵥ x
    exact ⟨t, ht, h⟩
  · refine ((C.fam j).pol y).comp x fun A => ?_
    have := Finset.le_sup' (fun t => t ⬝ᵥ x) (T2 j A)
    rw [← hx, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right (by linarith) e0
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by by_contra r; push Not at r; exact hx (funext r)
    rcases lt_or_gt_of_ne hk with r | r
    · refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun t => t ⬝ᵥ x) (T3 k false))
      show 0 < (Pi.single k (if false = true then ε else -ε) : EV 4) ⬝ᵥ x
      rw [single_dotProduct]; simp only [Bool.false_eq_true, if_false]; nlinarith
    · refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun t => t ⬝ᵥ x) (T3 k true))
      show 0 < (Pi.single k (if true = true then ε else -ε) : EV 4) ⬝ᵥ x
      rw [single_dotProduct]; simp only [if_true]; positivity

section

variable {T : Finset (EV 4)} {h : EV 4 → ℝ}

theorem q_dot (t : EV 4) (b : (Σ j, U j) → ℝ) : t ⬝ᵥ ∑ x, b x • q p y x = ∑ x, b x * (t ⬝ᵥ q p y x) := by
  rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]

theorem Base.sum_le (B : Base p φ y T h) {b : (Σ j, U j) → ℝ} (b0 : ∀ x, 0 ≤ b x) : h (∑ x, b x • q p y x) ≤ ∑ x, b x := by
  obtain ⟨t, ht, e⟩ := (B.mx (∑ x, b x • q p y x)).2
  rw [e, q_dot]; exact Finset.sum_le_sum fun x _ => by nlinarith [b0 x, B.le t ht x]

/-- equality: only vertices of one body -/
theorem Base.tight (B : Base p φ y T h) {b : (Σ j, U j) → ℝ} (b0 : ∀ x, 0 ≤ b x) (E : ∑ x, b x ≤ h (∑ x, b x • q p y x)) : ∃ j, (∀ x, b x ≠ 0 → x.1 = j) ∧ InC (p y j) (∑ x, b x • q p y x) := by
  classical
  obtain ⟨t, ht, e⟩ := (B.mx (∑ x, b x • q p y x)).2
  obtain ⟨j, hj⟩ := B.one t ht
  rw [e, q_dot] at E
  have nn : ∀ x, 0 ≤ b x * (1 - t ⬝ᵥ q p y x) := fun x => mul_nonneg (b0 x) (by linarith [B.le t ht x])
  have z : ∑ x, b x * (1 - t ⬝ᵥ q p y x) = 0 := le_antisymm (by simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith) (Finset.sum_nonneg fun x _ => nn x)
  have k := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => nn x).1 z
  have s : ∀ x, b x ≠ 0 → x.1 = j := fun x hx => hj x (by have := (mul_eq_zero.1 (k x (Finset.mem_univ x))).resolve_left hx; linarith)
  refine ⟨j, s, fun u => b ⟨j, u⟩, fun u => b0 _, ?_⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single j (fun i _ ij => Finset.sum_eq_zero fun u _ => ?_) fun r => absurd (Finset.mem_univ j) r
  by_cases r : b ⟨i, u⟩ = 0
  · rw [r, zero_smul]
  · exact absurd (s _ r) ij

include C H in
/-- THE BEND: for a cone s of the fan that contains no body and a form a that is 0 on s: a second convex function h1, larger than h0 on s outside of the bodies, and smaller than phi_j by a multiple of |a| on each body j -/
theorem bend [Nonempty J] (B : Base p φ y T h) {s : Set W} (hs : s ∈ K) (hj : ∀ j, ¬ Set.range (e j) ⊆ s) {r : EV 4} (hr : ∀ w ∈ s, r ⬝ᵥ v w = 0) :
    ∃ (M : ℝ) (h1 : EV 4 → ℝ), 0 < M ∧ Mx h1 ∧ (∀ j x, InC (p y j) x → M * h1 x + |r ⬝ᵥ x| ≤ M * (φ j y ⬝ᵥ x)) ∧ ∀ z ∈ cone v s, (∀ j, ¬ InC (p y j) z) → h z < h1 z := by
  classical
  let P := Σ j, U j
  let g : P → W := fun x => e x.1 x.2
  let N : (P → ℝ) → ℝ := fun b => ∑ x, if g x ∈ s then 0 else b x
  have N0 : ∀ {b : P → ℝ}, (∀ x, 0 ≤ b x) → 0 ≤ N b := fun b0 => Finset.sum_nonneg fun x _ => by split_ifs; exacts [le_rfl, b0 x]
  -- one constant for all sums of vertices that are in the cone s
  obtain ⟨δ, d0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b : P → ℝ, (∀ x, 0 ≤ b x) → ∑ x, b x • q p y x ∈ cone v s → δ * N b ≤ ∑ x, b x - h (∑ x, b x • q p y x) := by
    -- the cone of the pairs (b, d) with sum b q = sum d v, d on s
    let V := (P → ℝ) × (W → ℝ)
    let L : V →ₗ[ℝ] EV 4 := (∑ x, ((LinearMap.proj x).comp (LinearMap.fst ℝ _ _)).smulRight (q p y x)) - ∑ w, ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _)).smulRight (v w)
    have hL : ∀ z : V, L z = ∑ x, z.1 x • q p y x - ∑ w, z.2 w • v w := fun z => by simp [L]; rfl
    let A : (P ⊕ W) ⊕ (Fin 4 × Bool) ⊕ W → V →ₗ[ℝ] ℝ
      | .inl (.inl x) => (LinearMap.proj x).comp (LinearMap.fst ℝ _ _)
      | .inl (.inr w) => (LinearMap.proj w).comp (LinearMap.snd ℝ _ _)
      | .inr (.inl (k, b)) => (if b then (1 : ℝ) else -1) • (LinearMap.proj k).comp L
      | .inr (.inr w) => if w ∈ s then 0 else -(LinearMap.proj w).comp (LinearMap.snd ℝ _ _)
    have A3 : ∀ i b (z : V), A (.inr (.inl (i, b))) z = (if b then (1 : ℝ) else -1) * L z i := fun _ _ _ => rfl
    have A4 : ∀ w (z : V), w ∉ s → A (.inr (.inr w)) z = -(z.2 w) := fun w z hw => by
      show (if w ∈ s then 0 else -(LinearMap.proj w).comp (LinearMap.snd ℝ (P → ℝ) (W → ℝ)) : V →ₗ[ℝ] ℝ) z = _
      rw [if_neg hw]; rfl
    have A5 : ∀ w (z : V), w ∈ s → A (.inr (.inr w)) z = 0 := fun w z hw => by
      show (if w ∈ s then 0 else -(LinearMap.proj w).comp (LinearMap.snd ℝ (P → ℝ) (W → ℝ)) : V →ₗ[ℝ] ℝ) z = _
      rw [if_pos hw]; rfl
    have hA : ∀ z : V, (∀ k, 0 ≤ A k z) ↔ (∀ x, 0 ≤ z.1 x) ∧ (∀ w, 0 ≤ z.2 w) ∧ (∀ w, w ∉ s → z.2 w = 0) ∧ ∑ x, z.1 x • q p y x = ∑ w, z.2 w • v w := fun z => by
      constructor
      · intro k
        have k2 : ∀ w, 0 ≤ z.2 w := fun w => k (.inl (.inr w))
        refine ⟨fun x => k (.inl (.inl x)), k2, fun w hw => ?_, ?_⟩
        · have := k (.inr (.inr w))
          rw [A4 w z hw] at this
          exact le_antisymm (by linarith) (k2 w)
        · rw [← sub_eq_zero, ← hL]
          funext i
          have a1 := k (.inr (.inl (i, true))); have a2 := k (.inr (.inl (i, false)))
          rw [A3] at a1 a2
          simp only [if_true, Bool.false_eq_true, if_false] at a1 a2
          show L z i = 0
          linarith
      · rintro ⟨k1, k2, k3, k4⟩ ((x | w) | ⟨i, b⟩ | w)
        · exact k1 x
        · exact k2 w
        · have : L z = 0 := by rw [hL, k4, sub_self]
          rw [A3, this]; show 0 ≤ _ * (0 : ℝ); rw [mul_zero]
        · by_cases hw : w ∈ s
          · rw [A5 w z hw]
          · rw [A4 w z hw, k3 w hw, neg_zero]
    obtain ⟨G, G1, G2⟩ := dd A
    have each : ∀ z ∈ G, ∃ δ : ℝ, 0 < δ ∧ δ * N z.1 ≤ ∑ x, z.1 x - h (∑ x, z.1 x • q p y x) := fun z hz => by
      obtain ⟨k1, k2, k3, k4⟩ := (hA z).1 (G1 z hz)
      have D0 := B.sum_le k1
      rcases D0.eq_or_lt with E | E
      · -- equality: the vertices are in s
        obtain ⟨j, t1, t2⟩ := B.tight k1 E.ge
        refine ⟨1, one_pos, ?_⟩
        rw [E, sub_self, one_mul]
        refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
        split_ifs with hx
        · rfl
        · by_contra bx
          obtain ⟨r', r0, rz, -, -⟩ := side C H hs (hj j)
          have mem : ∑ x, z.1 x • q p y x ∈ cone v (Set.range (e j)) ∩ cone v s := ⟨(range_cone C H).2 t2, by rw [k4]; exact ⟨_, k2, k3, rfl⟩⟩
          rw [(H.fan.inter _ (H.mem j) _ hs).2] at mem
          obtain ⟨d, d0, d1, hd⟩ := mem
          have x0 : r' ⬝ᵥ ∑ x, z.1 x • q p y x = 0 := by
            rw [hd, dotProduct_sum]
            refine Finset.sum_eq_zero fun w _ => ?_
            by_cases k : w ∈ Set.range (e j) ∩ s
            · obtain ⟨⟨u, rfl⟩, hu⟩ := k
              rw [dotProduct_smul, H.val, (rz u).2 hu, smul_zero]
            · rw [d1 w k, zero_smul, dotProduct_zero]
          rw [q_dot] at x0
          have nn : ∀ x, 0 ≤ z.1 x * (r' ⬝ᵥ q p y x) := fun x => by
            by_cases l : z.1 x = 0
            · rw [l, zero_mul]
            · obtain ⟨i, u⟩ := x
              obtain rfl : i = j := t1 _ l
              exact mul_nonneg (k1 _) (r0 u)
          have l := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => nn x).1 x0 x (Finset.mem_univ x))).resolve_left bx
          obtain ⟨i, u⟩ := x
          obtain rfl : i = j := t1 _ bx
          exact hx ((rz u).1 l)
      · have pn := N0 k1
        refine ⟨(∑ x, z.1 x - h (∑ x, z.1 x • q p y x)) / (N z.1 + 1), div_pos (by linarith) (by linarith), ?_⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    choose! δ' d0' hδ' using each
    obtain ⟨δ, d0, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ G, δ ≤ δ' z := by
      rcases G.eq_empty_or_nonempty with q | ne
      · exact ⟨1, one_pos, by simp [q]⟩
      · obtain ⟨z0, hz0, hm⟩ := G.exists_min_image δ' ne
        exact ⟨δ' z0, d0' z0 hz0, hm⟩
    refine ⟨δ, d0, fun b b0 hb => ?_⟩
    obtain ⟨d, d1, d2, d3⟩ := hb
    obtain ⟨co, c0, hc⟩ := G2 (b, d) ((hA (b, d)).2 ⟨b0, d1, d2, d3⟩)
    have hb : b = ∑ z ∈ G, co z • z.1 := by
      have := congrArg Prod.fst hc
      rwa [Prod.fst_sum] at this
    have hbx : ∀ x, b x = ∑ z ∈ G, co z * z.1 x := fun x => by rw [hb]; simp [Finset.sum_apply]
    have e1 : N b = ∑ z ∈ G, co z * N z.1 := by
      simp only [N, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases k : g x ∈ s
      · simp [k]
      · simp [k, hbx]
    have e2 : ∑ x, b x = ∑ z ∈ G, co z * ∑ x, z.1 x := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => hbx x
    have e3 : ∑ x, b x • q p y x = ∑ z ∈ G, co z • ∑ x, z.1 x • q p y x := by
      simp only [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hbx, Finset.sum_smul]; exact Finset.sum_congr rfl fun z _ => by rw [smul_smul]
    have e4 := Mx.sub ⟨T, B.mx⟩ G co (fun z _ => c0 z) fun z => ∑ x, z.1 x • q p y x
    rw [← e3] at e4
    have e5 : δ * N b ≤ ∑ z ∈ G, (co z * ∑ x, z.1 x - co z * h (∑ x, z.1 x • q p y x)) := by
      rw [e1, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have k1 := hδ' z hz
      have k2 := mul_le_mul_of_nonneg_right (hd z hz) (N0 ((hA z).1 (G1 z hz)).1)
      have := mul_le_mul_of_nonneg_left (k2.trans k1) (c0 z)
      linarith
    rw [Finset.sum_sub_distrib, ← e2] at e5
    linarith
  -- the forms with t(q_x) <= 1 for x in s, and <= 1 - η for the others
  set η := min (δ / 2) (1 / 2) with hη
  have n0 : 0 < η := lt_min (by linarith) (by norm_num)
  have n1 : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have n2 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let β : P → ℝ := fun x => if g x ∈ s then 1 else 1 - η
  have β0 : ∀ x, 0 < β x := fun x => by simp only [β]; split_ifs <;> linarith
  let D : Option P → (EV 4 × ℝ) →ₗ[ℝ] ℝ := fun o => match o with
    | none => LinearMap.snd ℝ _ _
    | some x => β x • LinearMap.snd ℝ _ _ - ((LinearMap.toSpanSingleton ℝ ℝ 1).comp ((∑ k, (LinearMap.proj k : EV 4 →ₗ[ℝ] ℝ).smulRight (q p y x k)).comp (LinearMap.fst ℝ _ _)))
  have hD : ∀ x (z : EV 4 × ℝ), D (some x) z = β x * z.2 - z.1 ⬝ᵥ q p y x := fun x z => by simp [D, dotProduct]
  have hD0 : ∀ z : EV 4 × ℝ, D none z = z.2 := fun z => rfl
  obtain ⟨G, G1, G2⟩ := dd D
  let T1 : Finset (EV 4) := (G.filter fun z => 0 < z.2).image fun z => z.2⁻¹ • z.1
  have T1le : ∀ t ∈ T1, ∀ x, t ⬝ᵥ q p y x ≤ β x := fun t ht x => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_filter] at hz
    have := G1 z hz.1 (some x)
    rw [hD] at this
    rw [smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ hz.2]; linarith
  have G0 : ∀ z ∈ G, ¬ 0 < z.2 → z = 0 := fun z hz k => by
    have z2 : z.2 = 0 := le_antisymm (not_lt.1 k) (by have := G1 z hz none; rwa [hD0] at this)
    refine Prod.ext (rec_zero C (y := y) fun x => ?_) z2
    have := G1 z hz (some x)
    rw [hD, z2, mul_zero] at this; linarith
  -- each form with these bounds is a mean of the forms in T1
  have hull : ∀ t : EV 4, (∀ x, t ⬝ᵥ q p y x ≤ β x) → ∀ z, ∃ t' ∈ T1, t ⬝ᵥ z ≤ t' ⬝ᵥ z := fun t ht z => by
    obtain ⟨co, c0, hc⟩ := G2 (t, 1) fun o => by
      rcases o with _ | x
      · rw [hD0]; exact zero_le_one
      · rw [hD]; have := ht x; show 0 ≤ β x * 1 - t ⬝ᵥ q p y x; linarith
    have h1 : t = ∑ x ∈ G, co x • x.1 := by have := congrArg Prod.fst hc; rwa [Prod.fst_sum] at this
    have h2 : (1 : ℝ) = ∑ x ∈ G, co x * x.2 := by have := congrArg Prod.snd hc; rwa [Prod.snd_sum] at this
    by_contra k; push Not at k
    have le : ∀ x ∈ G, co x * (x.1 ⬝ᵥ z) ≤ co x * x.2 * (t ⬝ᵥ z) := fun x hx => by
      by_cases l : 0 < x.2
      · have := (k _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, l⟩))).le
        rw [smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ l] at this
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (c0 x)
      · rw [G0 x hx l]; simp
    have pos : ∃ x ∈ G, 0 < co x * x.2 := by
      by_contra l; push Not at l
      have := Finset.sum_nonpos l; linarith
    obtain ⟨x, hx, l⟩ := pos
    have l2 : 0 < x.2 := by
      by_contra r; rw [G0 x hx r] at l; simp at l
    have lt : ∑ x ∈ G, co x * (x.1 ⬝ᵥ z) < ∑ x ∈ G, co x * x.2 * (t ⬝ᵥ z) := Finset.sum_lt_sum le ⟨x, hx, by
      have := k _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, l2⟩))
      rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ l2] at this
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left this (pos_of_mul_pos_left l l2.le)⟩
    rw [← Finset.sum_mul, ← h2, one_mul] at lt
    have : t ⬝ᵥ z = ∑ x ∈ G, co x * (x.1 ⬝ᵥ z) := by
      conv_lhs => rw [h1]
      rw [sum_dotProduct]; exact Finset.sum_congr rfl fun x _ => by rw [smul_dotProduct, smul_eq_mul]
    linarith
  have ne : T1.Nonempty := by
    obtain ⟨t', ht', -⟩ := hull 0 (fun x => by rw [zero_dotProduct]; exact (β0 x).le) 0
    exact ⟨t', ht'⟩
  let h1 : EV 4 → ℝ := fun x => T1.sup' ne fun t => t ⬝ᵥ x
  have mx1 : IsMax T1 h1 := fun x => ⟨fun t ht => Finset.le_sup' (fun t => t ⬝ᵥ x) ht, by
    obtain ⟨t, ht, k⟩ := Finset.exists_mem_eq_sup' ne fun t => t ⬝ᵥ x
    exact ⟨t, ht, k⟩⟩
  -- the bound of |r|
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x, |r ⬝ᵥ q p y x| ≤ R := by
    refine ⟨∑ x, |r ⬝ᵥ q p y x| + 1, by positivity, fun x => ?_⟩
    have := Finset.single_le_sum (f := fun x => |r ⬝ᵥ q p y x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  refine ⟨R / η, h1, by positivity, ⟨T1, mx1⟩, fun j x hx => ?_, fun z hz nz => ?_⟩
  · obtain ⟨b, b0, rfl⟩ := hx
    have k1 : h1 (∑ u, b u • p y j u) ≤ ∑ u, b u * β ⟨j, u⟩ := by
      obtain ⟨t, ht, k⟩ := (mx1 (∑ u, b u • p y j u)).2
      rw [k, sum_dot]; exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (T1le t ht ⟨j, u⟩) (b0 u)
    have k2 : |r ⬝ᵥ ∑ u, b u • p y j u| ≤ ∑ u, b u * (R / η * (1 - β ⟨j, u⟩)) := by
      rw [sum_dot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [abs_mul, abs_of_nonneg (b0 u)]
      refine mul_le_mul_of_nonneg_left ?_ (b0 u)
      by_cases k : e j u ∈ s
      · rw [show β ⟨j, u⟩ = 1 from if_pos k, ← H.val, hr _ k]; simp
      · rw [show β ⟨j, u⟩ = 1 - η from if_neg k]
        have := hR ⟨j, u⟩
        rw [sub_sub_cancel, div_mul_cancel₀ _ n0.ne']; exact this
    have k3 : φ j y ⬝ᵥ ∑ u, b u • p y j u = ∑ u, b u := by rw [sum_dot]; exact Finset.sum_congr rfl fun u _ => by rw [C.one, mul_one]
    rw [k3]
    have k4 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ R / η)
    have k5 : ∑ u, b u * (R / η * (1 - β ⟨j, u⟩)) = R / η * ∑ u, b u - R / η * ∑ u, b u * β ⟨j, u⟩ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  · by_contra k; push Not at k
    -- no form with the bounds is larger than h0 at z: Farkas
    have le : ∀ t : EV 4, (∀ x, t ⬝ᵥ q p y x ≤ β x) → t ⬝ᵥ z ≤ h z := fun t ht => by
      obtain ⟨t', ht', l⟩ := hull t ht z
      exact l.trans (((mx1 z).1 t' ht').trans k)
    let ge : Option P → EV 4 × ℝ := fun o => match o with
      | none => (0, 1)
      | some x => (q p y x, β x)
    let en := Fintype.equivFin (Option P)
    obtain ⟨co, c0, hc⟩ := HSCCUTS.farkas _ (fun i => ge (en.symm i)) (z, h z) fun ψ hψ => by
      have hψ : ∀ o, 0 ≤ ψ (ge o) := fun o => by have := hψ (en o); simpa using this
      obtain ⟨t, ht⟩ := form_dot (ψ.comp (LinearMap.inl ℝ (EV 4) ℝ))
      have sp : ∀ (x : EV 4) (r : ℝ), ψ (x, r) = t ⬝ᵥ x + r * ψ (0, 1) := fun x r => by
        rw [← ht, show ((x, r) : EV 4 × ℝ) = (x, 0) + r • (0, 1) by simp, map_add, map_smul, smul_eq_mul]; rfl
      have τ0 : 0 ≤ ψ (0, 1) := hψ none
      have hx : ∀ x, 0 ≤ t ⬝ᵥ q p y x + β x * ψ (0, 1) := fun x => by rw [← sp]; exact hψ (some x)
      rw [sp]
      rcases τ0.eq_or_lt with l | l
      · have : -t = 0 := rec_zero C (y := y) fun x => by have := hx x; rw [← l, mul_zero] at this; rw [neg_dotProduct]; linarith
        rw [neg_eq_zero.1 this, ← l]; simp
      · have := le (-(ψ (0, 1))⁻¹ • t) fun x => by
          rw [smul_dotProduct, smul_eq_mul, neg_mul, neg_le, ← div_eq_inv_mul, le_div_iff₀ l]; linarith [hx x]
        rw [smul_dotProduct, smul_eq_mul, neg_mul, neg_le, ← div_eq_inv_mul, le_div_iff₀ l] at this
        linarith
    have hc' : (z, h z) = ∑ o, co (en o) • ge o := by
      rw [hc, ← en.symm.sum_comp]; simp
    rw [Fintype.sum_option] at hc'
    have z1 : z = ∑ x : P, co (en (some x)) • q p y x := by
      have := congrArg Prod.fst hc'
      rw [Prod.fst_add, Prod.fst_sum] at this
      simpa [ge] using this
    have z2 : h z = co (en none) + ∑ x : P, co (en (some x)) * β x := by
      have := congrArg Prod.snd hc'
      rw [Prod.snd_add, Prod.snd_sum] at this
      simpa [ge] using this
    set b : P → ℝ := fun x => co (en (some x))
    have b0 : ∀ x, 0 ≤ b x := fun x => c0 _
    have k1 := hδ b b0 (by rw [← z1]; exact hz)
    rw [← z1] at k1
    have k2 : ∑ x, b x * β x = ∑ x, b x - η * N b := by
      simp only [N, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [β]; split_ifs <;> ring
    have k3 := N0 b0
    have k4 := c0 (en none)
    have z2 : h z = co (en none) + (∑ x, b x - η * N b) := by rw [← k2]; exact z2
    have k5 : N b = 0 := by nlinarith
    obtain ⟨j, -, t2⟩ := B.tight b0 (by rw [← z1, z2, k5]; linarith)
    exact nz j (by rw [z1]; exact t2)

end

/-! ### The end of the proof -/
theorem cell_closed {T : Finset (EV 4)} {h : EV 4 → ℝ} (mx : IsMax T h) {t : EV 4} (ht : t ∈ T) : {x | t ⬝ᵥ x = h x} = ⋂ t' ∈ T, {x | t' ⬝ᵥ x ≤ t ⬝ᵥ x} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro k t' ht'; rw [k]; exact (mx x).1 t' ht'
  · intro k
    obtain ⟨t', ht', k'⟩ := (mx x).2
    exact le_antisymm ((mx x).1 t ht) (by rw [k']; exact k t' ht')

theorem dot_ct (t : EV 4) : Continuous fun x : EV 4 => t ⬝ᵥ x := by unfold dotProduct; fun_prop

theorem cell_cl {T : Finset (EV 4)} {h : EV 4 → ℝ} (mx : IsMax T h) {t : EV 4} (ht : t ∈ T) : IsClosed {x | t ⬝ᵥ x = h x} := by
  rw [cell_closed mx ht]
  exact isClosed_biInter fun t' _ => isClosed_le (dot_ct t') (dot_ct t)

theorem cell_cvx {T : Finset (EV 4)} {h : EV 4 → ℝ} (mx : IsMax T h) {t : EV 4} (ht : t ∈ T) : Convex ℝ {x | t ⬝ᵥ x = h x} := by
  rw [cell_closed mx ht]
  refine convex_iInter₂ fun t' _ x hx z hz α β a0 b0 _ => ?_
  show t' ⬝ᵥ (α • x + β • z) ≤ t ⬝ᵥ (α • x + β • z)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx a0) (mul_le_mul_of_nonneg_left hz b0)

/-- the forms with a cell of full dimension are enough -/
theorem full_max {T : Finset (EV 4)} {h : EV 4 → ℝ} (mx : IsMax T h) (P : EV 4 → Prop) [DecidablePred P] (hP : ∀ t, P t ↔ (interior {x | t ⬝ᵥ x = h x}).Nonempty) : IsMax (T.filter P) h := by
  classical
  intro x
  refine ⟨fun t ht => (mx x).1 t (Finset.mem_filter.1 ht).1, ?_⟩
  by_contra k; push Not at k
  have emp : ∀ A : Finset (EV 4), A ⊆ T → (∀ t ∈ A, ¬ P t) → interior (⋃ t ∈ A, {x | t ⬝ᵥ x = h x}) = ∅ := fun A => by
    induction A using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a A ha ih =>
      intro sub np
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (cell_cl mx (sub (Finset.mem_insert_self _ _))) (ih (fun t ht => sub (Finset.mem_insert_of_mem ht)) fun t ht => np t (Finset.mem_insert_of_mem ht))]
      by_contra q
      exact np a (Finset.mem_insert_self _ _) ((hP a).2 (Set.nonempty_iff_ne_empty.2 q))
  have e1 := emp (T.filter fun t => ¬ P t) (Finset.filter_subset _ _) fun t ht => (Finset.mem_filter.1 ht).2
  have o : IsOpen (⋂ t ∈ T.filter P, {x | t ⬝ᵥ x = h x}ᶜ) := isOpen_biInter_finset fun t ht => (cell_cl mx (Finset.mem_filter.1 ht).1).isOpen_compl
  have sub : (⋂ t ∈ T.filter P, {x | t ⬝ᵥ x = h x}ᶜ) ⊆ ⋃ t ∈ T.filter (fun t => ¬ P t), {x | t ⬝ᵥ x = h x} := fun z hz => by
    obtain ⟨t, ht, l⟩ := (mx z).2
    simp only [Set.mem_iInter] at hz
    refine Set.mem_biUnion (x := t) (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ht, fun q => hz t (Finset.mem_filter.2 ⟨ht, q⟩) l.symm⟩)) l.symm
  have : x ∈ interior (⋃ t ∈ T.filter (fun t => ¬ P t), {x | t ⬝ᵥ x = h x}) := interior_maximal sub o (by
    simp only [Set.mem_iInter]
    exact fun t ht q => k t ht q.symm)
  rw [e1] at this; exact this

theorem step_in {I : Set (EV 4)} (o : IsOpen I) {z : EV 4} (hz : z ∈ I) (w : EV 4) : ∃ ε : ℝ, 0 < ε ∧ z + ε • w ∈ I ∧ z - ε • w ∈ I := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, z + ε • w ∈ I := (by fun_prop : Continuous fun ε : ℝ => z + ε • w).tendsto 0 |>.eventually (o.mem_nhds (by simpa using hz))
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, z - ε • w ∈ I := (by fun_prop : Continuous fun ε : ℝ => z - ε • w).tendsto 0 |>.eventually (o.mem_nhds (by simpa using hz))
  obtain ⟨ε, h, e0⟩ := (((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨ε, e0, h⟩

/-- a cone of full dimension is not a proper part of a cone of the fan -/
theorem full_eq {v : W → EV 4} (F : IsFan v K) {s s' : Set W} (hs : s ∈ K) (hs' : s' ∈ K) (ss : s' ⊆ s) (sp : Submodule.span ℝ (v '' s') = ⊤) : s' = s := by
  refine Set.Subset.antisymm ss fun w hw => ?_
  obtain ⟨ψ, h1, h2⟩ := (F.faces s hs _).2 ⟨_, hs', ss, rfl⟩
  have z : ψ = 0 := by
    refine LinearMap.ext_on sp ?_
    rintro _ ⟨u, hu, rfl⟩
    have : v u ∈ cone v s' := cone_gen hu
    rw [h2] at this; exact this.2
  have : v w ∈ cone v s' := by rw [h2]; exact ⟨cone_gen hw, by rw [z]; rfl⟩
  exact gen_mem F hs' (F.ray s hs w hw) this

include C H in
/-- ONE FAN HAS A CONVEX REFINEMENT.

SOURCE. In plain words: let Sigma be the fan of a straight family at one y: a complete fan of R^4 in which the cones over the bodies F_1, .., F_m are cones and all other cones
of dimension 4 are simplicial. There is a piecewise linear convex function h on R^4, positive outside 0, equal to 1 at the vertices of all F_j and linear on each cone F_j, such that its domains of linearity are the cones F_j and
cones that each lie in one cone of Sigma.

HAND PROOF. Let q_x be the vertices of all bodies, and phi_j the form with phi_j = 1 on F_j; phi_j < 1 at the vertices of the other bodies.
(1) `base`. For a small eps > 0 let h0 be the maximum of the forms phi_j, phi_j - eps m_jA (m_jA the facet forms of the cone F_j), and +-eps x_k. All these forms are <= 1 at all q_x, and each of them is 1 at vertices of one
body only. So h0 = phi_j exactly on the cone F_j, and h0 > 0 outside 0.
(2) `bend`. Let s be a cone of Sigma of dimension < 4, and r =/= 0 a form that is 0 on s. For b >= 0 let N(b) be the sum of the b_x over the vertices q_x that are not generators of s. There is delta > 0 with
delta N(b) <= sum b_x - h0(sum b_x q_x) for all b >= 0 with sum b_x q_x in the cone of s. Indeed these b, with the coefficients of the point in s, are a cone given by finitely many inequalities; it has finitely many generators
(`dd`, the double description), the right side is superadditive, and at a generator the right side is >= 0; if it is 0, then all q_x with b_x > 0 are in one body F_j (by (1)), the point is in the common face of F_j and s, and so N(b) = 0.
For 0 < eta < delta, eta < 1, let h1 be the maximum of the finitely many extreme forms t with t(q_x) <= 1 for the generators q_x of s and t(q_x) <= 1 - eta for the other q_x (again `dd`; the set of these t is bounded because the bodies
are around 0). On F_j we have M h1 + |r| <= M phi_j for a large M. If z is in s and in no F_j, then h1(z) > h0(z): otherwise Farkas gives b >= 0 with z = sum b_x q_x and sum b_x - eta N(b) <= h0(z), so N(b) = 0 and
sum b_x = h0(z), and by (1) z is in one F_j, a contradiction.
(3) `refine_fan`. Let g_s = max(M h0, M h1 + |r|) and h = (h0 + sum_s g_s)/(1 + sum_s M_s), the sum over all cones s of dimension < 4. Then h is a maximum of finitely many forms, h >= phi_j, and h = phi_j exactly on F_j. Let D be a domain of
linearity (with inner points) of a form t that is none of the phi_j. An inner point z of D is in no F_j: t - phi_j >= 0 near z, with the value 0 at z, gives t = phi_j. It is in no cone s of dimension < 4: on D the function h is
linear, so each convex summand is linear there; but near z along the line z + eps r the summand g_s is at least M h1 + |r|, with equality at z, and this is not linear. So the inner part of D, which is connected, is in the disjoint union of the
closed cones of dimension 4 without their common faces, hence in one of them, and D is in this cone.

FIDELITY. `Cfg` at y and `IsStraight (p y) v K e` are the hypotheses on Sigma (see `straight`). `IsMax T h` says that h is the maximum of the forms in the finite set T, so h is convex and piecewise
linear, and its domains of linearity are the sets {t = h} with t in T; each of them has inner points, so no form of T is superfluous. Differences: the paper takes another h (its h0 is the gauge function of the prepared hull of the bodies);
the statement here is about any h, as in the paper. The number of bodies can be 1. No hypothesis is added. -/
theorem refine_fan [Nonempty J] : ∃ (T : Finset (EV 4)) (h : EV 4 → ℝ), IsMax T h ∧ (∀ x, x ≠ 0 → 0 < h x) ∧ (∀ j u, h (p y j u) = 1) ∧ (∀ t ∈ T, (interior {x | t ⬝ᵥ x = h x}).Nonempty) ∧
    (∀ j, φ j y ∈ T ∧ {x | φ j y ⬝ᵥ x = h x} = cone v (Set.range (e j))) ∧ ∀ t ∈ T, (∀ j, t ≠ φ j y) → ∃ s ∈ K, {x | t ⬝ᵥ x = h x} ⊆ cone v s := by
  classical
  obtain ⟨T0, h0, B⟩ := base C (y := y)
  let N : Finset (Set W) := Finset.univ.filter fun s => s ∈ K ∧ Submodule.span ℝ (v '' s) ≠ ⊤
  have hN : ∀ s, s ∈ N ↔ s ∈ K ∧ Submodule.span ℝ (v '' s) ≠ ⊤ := fun s => by simp [N]
  have each : ∀ s ∈ N, ∃ (r : EV 4) (M : ℝ) (h1 : EV 4 → ℝ), r ≠ 0 ∧ (∀ w ∈ s, r ⬝ᵥ v w = 0) ∧ 0 < M ∧ Mx h1 ∧ (∀ j x, InC (p y j) x → M * h1 x + |r ⬝ᵥ x| ≤ M * (φ j y ⬝ᵥ x)) ∧ ∀ z ∈ cone v s, (∀ j, ¬ InC (p y j) z) → h0 z < h1 z := fun s hs => by
    obtain ⟨sK, sp⟩ := (hN s).1 hs
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 sp)
    obtain ⟨r, hr⟩ := form_dot f
    have r0 : r ≠ 0 := fun q => f0 (LinearMap.ext fun x => by rw [hr, q, zero_dotProduct]; rfl)
    have rz : ∀ w ∈ s, r ⬝ᵥ v w = 0 := fun w hw => by rw [← hr]; exact hf (Submodule.subset_span ⟨w, hw, rfl⟩)
    obtain ⟨M, h1, k⟩ := bend C H B sK (fun j hj => r0 (form_zero C (y := y) (j := j) fun u => by rw [← H.val]; exact rz _ (hj ⟨u, rfl⟩))) rz
    exact ⟨r, M, h1, r0, rz, k⟩
  choose! r M h1 r0 rz M0 mx1 on bd using each
  let g : Set W → EV 4 → ℝ := fun s x => max (M s * h0 x) (M s * h1 s x + |r s ⬝ᵥ x|)
  have gm : ∀ s ∈ N, Mx (g s) := fun s hs => (Mx.mul ⟨T0, B.mx⟩ (M0 s hs).le).max (((mx1 s hs).mul (M0 s hs).le).abs (r s))
  set κ := 1 + ∑ s ∈ N, M s with hκ
  have k0 : 0 < κ := by have := Finset.sum_nonneg fun s hs => (M0 s hs).le; linarith
  let h : EV 4 → ℝ := fun x => κ⁻¹ * (h0 x + ∑ s ∈ N, g s x)
  have hh : ∀ x, κ * h x = h0 x + ∑ s ∈ N, g s x := fun x => mul_inv_cancel_left₀ k0.ne' _
  have hm : Mx h := (Mx.add ⟨T0, B.mx⟩ (Mx.sum N gm)).mul (inv_nonneg.2 k0.le)
  -- h and the forms phi_j
  have f1 : ∀ j x, φ j y ⬝ᵥ x ≤ h0 x := fun j x => (B.mx x).1 _ (B.mem j)
  have f2 : ∀ j x, ∀ s ∈ N, M s * (φ j y ⬝ᵥ x) ≤ g s x := fun j x s hs => (mul_le_mul_of_nonneg_left (f1 j x) (M0 s hs).le).trans (le_max_left _ _)
  have ks : ∀ z : ℝ, κ * z = z + ∑ s ∈ N, M s * z := fun z => by rw [hκ, add_mul, one_mul, Finset.sum_mul]
  have f3 : ∀ j x, φ j y ⬝ᵥ x ≤ h x := fun j x => by
    refine le_of_mul_le_mul_left ?_ k0
    rw [hh, ks]; exact add_le_add (f1 j x) (Finset.sum_le_sum fun s hs => f2 j x s hs)
  have f4 : ∀ j x, InC (p y j) x → φ j y ⬝ᵥ x = h x := fun j x hx => by
    have a0 : h0 x ≤ φ j y ⬝ᵥ x := by
      obtain ⟨t, ht, k⟩ := (B.mx x).2
      obtain ⟨b, b0, rfl⟩ := hx
      rw [k, sum_dot, sum_dot]
      exact Finset.sum_le_sum fun u _ => by rw [C.one]; exact mul_le_mul_of_nonneg_left (B.le t ht ⟨j, u⟩) (b0 u)
    refine le_antisymm (f3 j x) (le_of_mul_le_mul_left ?_ k0)
    rw [hh, ks]
    exact add_le_add a0 (Finset.sum_le_sum fun s hs => max_le (mul_le_mul_of_nonneg_left a0 (M0 s hs).le) (on s hs j x hx))
  have f5 : ∀ j x, φ j y ⬝ᵥ x = h x → InC (p y j) x := fun j x k => by
    refine B.cell j x (le_antisymm (f1 j x) ?_)
    have k1 := hh x
    rw [← k, ks] at k1
    have := Finset.sum_le_sum fun s hs => f2 j x s hs
    linarith
  obtain ⟨T1, mT⟩ := hm
  let T2 : Finset (EV 4) := T1 ∪ Finset.univ.image fun j => φ j y
  have mT2 : IsMax T2 h := fun x => by
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases Finset.mem_union.1 ht with q | q
      · exact (mT x).1 t q
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q; exact f3 j x
    · obtain ⟨t, ht, q⟩ := (mT x).2; exact ⟨t, Finset.mem_union_left _ ht, q⟩
  let P : EV 4 → Prop := fun t => (interior {x | t ⬝ᵥ x = h x}).Nonempty
  have mP := full_max mT2 P fun t => Iff.rfl
  have cellj : ∀ j, {x | φ j y ⬝ᵥ x = h x} = cone v (Set.range (e j)) := fun j => by
    ext x; exact ⟨fun k => (range_cone C H).2 (f5 j x k), fun k => f4 j x ((range_cone C H).1 k)⟩
  refine ⟨T2.filter P, h, mP, fun x hx => ?_, fun j u => ?_, fun t ht => (Finset.mem_filter.1 ht).2, fun j => ⟨Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩, cellj j⟩, fun t ht nt => ?_⟩
  · have a1 := B.pos x hx
    have : 0 ≤ ∑ s ∈ N, g s x := Finset.sum_nonneg fun s hs => (mul_nonneg (M0 s hs).le a1.le).trans (le_max_left _ _)
    exact mul_pos (inv_pos.2 k0) (by linarith)
  · rw [← f4 j (p y j u) ((range_cone C H).1 (by rw [← H.val]; exact cone_gen ⟨u, rfl⟩)), C.one]
  · -- the cone of the body j has inner points
    refine ⟨c j y, mem_interior.2 ⟨⋂ A, {x | 0 < m y j A ⬝ᵥ x}, fun x hx => f4 j x (((C.fam j).pol y).comp x fun A => (Set.mem_iInter.1 hx A).le), isOpen_iInter_of_finite fun A => isOpen_lt continuous_const (dot_ct _), Set.mem_iInter.2 fun A => C.inn y j A⟩⟩
  · obtain ⟨t2, z0, hz0⟩ := Finset.mem_filter.1 ht
    set D := {x | t ⬝ᵥ x = h x} with hD
    have o : IsOpen (interior D) := isOpen_interior
    have iD : ∀ {x}, x ∈ interior D → t ⬝ᵥ x = h x := fun hx => interior_subset hx
    -- no inner point is in a body
    have a1 : ∀ z ∈ interior D, ∀ j, ¬ InC (p y j) z := fun z hz j k => by
      refine nt j (sub_eq_zero.1 ?_)
      have z1 : (t - φ j y) ⬝ᵥ z = 0 := by rw [sub_dotProduct, iD hz, f4 j z k, sub_self]
      obtain ⟨ε, e0, -, i2⟩ := step_in o hz (t - φ j y)
      have l := f3 j (z - ε • (t - φ j y))
      rw [← iD i2] at l
      have l2 : 0 ≤ (t - φ j y) ⬝ᵥ (z - ε • (t - φ j y)) := by rw [sub_dotProduct]; linarith
      rw [dotProduct_sub, z1, dotProduct_smul, smul_eq_mul] at l2
      have sq : 0 ≤ (t - φ j y) ⬝ᵥ (t - φ j y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact dotProduct_self_eq_zero.1 (by nlinarith)
    -- no inner point is in a cone of smaller dimension
    have a2 : ∀ z ∈ interior D, ∀ s ∈ N, z ∉ cone v s := fun z hz s hs k => by
      have hl := bd s hs z k (a1 z hz)
      have z1 : r s ⬝ᵥ z = 0 := by
        obtain ⟨b, -, b1, rfl⟩ := k
        rw [sum_dot]; refine Finset.sum_eq_zero fun w _ => ?_
        by_cases q : w ∈ s
        · rw [rz s hs w q, mul_zero]
        · rw [b1 w q, zero_mul]
      obtain ⟨ε, e0, i1, i2⟩ := step_in o hz (r s)
      set z' := ε • r s with hz'
      have lin : 2 * h z = h (z + z') + h (z - z') := by rw [← iD hz, ← iD i1, ← iD i2, dotProduct_add, dotProduct_sub]; ring
      have m0 := Mx.mid ⟨T0, B.mx⟩ z z'
      have ms : ∀ s ∈ N, 0 ≤ g s (z + z') + g s (z - z') - 2 * g s z := fun s hs => by have := (gm s hs).mid z z'; linarith
      have tot : ∑ s ∈ N, (g s (z + z') + g s (z - z') - 2 * g s z) ≤ 0 := by
        have e1 := hh z; have e2 := hh (z + z'); have e3 := hh (z - z')
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have : 2 * (κ * h z) = κ * h (z + z') + κ * h (z - z') := by rw [← mul_add, ← lin]; ring
        linarith
      have eq0 := (Finset.sum_eq_zero_iff_of_nonneg ms).1 (le_antisymm tot (Finset.sum_nonneg ms)) s hs
      have g1 : g s z = M s * h1 s z := by
        show max _ _ = _
        rw [z1, abs_zero, add_zero]
        exact max_eq_right (mul_le_mul_of_nonneg_left hl.le (M0 s hs).le)
      have rr : 0 < r s ⬝ᵥ z' := by
        rw [hz', dotProduct_smul, smul_eq_mul]
        refine mul_pos e0 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => r0 s hs (dotProduct_self_eq_zero.1 q.symm))
      have g2 : M s * h1 s (z + z') + r s ⬝ᵥ z' ≤ g s (z + z') := by
        refine le_trans ?_ (le_max_right _ _)
        rw [dotProduct_add, z1, zero_add, abs_of_pos rr]
      have g3 : M s * h1 s (z - z') + r s ⬝ᵥ z' ≤ g s (z - z') := by
        refine le_trans ?_ (le_max_right _ _)
        rw [dotProduct_sub, z1, zero_sub, abs_neg, abs_of_pos rr]
      have := mul_le_mul_of_nonneg_left ((mx1 s hs).mid z z') (M0 s hs).le
      linarith
    -- the inner points are in one cone of full dimension
    have cl : ∀ s ∈ K, IsClosed (cone v s) := fun s hs => cone_closed (H.fan.pt s hs) fun w hw => H.fan.ne w (H.fan.ray s hs w hw)
    have cov : ∀ x, ∃ s ∈ K, Submodule.span ℝ (v '' s) = ⊤ ∧ x ∈ cone v s := fun x => by
      obtain ⟨s, hs, hx⟩ := H.fan.cover x
      obtain ⟨s', hs', ss, sp⟩ := H.fan.top s hs
      exact ⟨s', hs', sp, cone_mono ss hx⟩
    obtain ⟨s1, hs1, sp1, hz1⟩ := cov z0
    have cv : Convex ℝ D := cell_cvx mT2 t2
    have sub : interior D ⊆ cone v s1 := by
      by_contra q
      obtain ⟨z2, hz2, nz2⟩ := Set.not_subset.1 q
      let N' : Finset (Set W) := Finset.univ.filter fun s => (s ∈ K ∧ Submodule.span ℝ (v '' s) = ⊤) ∧ s ≠ s1
      have hN' : ∀ s, s ∈ N' ↔ (s ∈ K ∧ Submodule.span ℝ (v '' s) = ⊤) ∧ s ≠ s1 := fun s => by simp [N']
      have clB : IsClosed (⋃ s ∈ N', cone v s) := isClosed_biUnion_finset fun s hs => cl s ((hN' s).1 hs).1.1
      have mB : ∀ x, x ∈ cone v s1 ∨ x ∈ ⋃ s ∈ N', cone v s := fun x => by
        obtain ⟨s, hs, sp, hx⟩ := cov x
        by_cases l : s = s1
        · exact Or.inl (l ▸ hx)
        · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ((hN' s).2 ⟨⟨hs, sp⟩, l⟩)) hx)
      obtain ⟨z3, hz3, hA, hB⟩ := isPreconnected_closed_iff.1 cv.interior.isPreconnected _ _ (cl s1 hs1) clB (fun x _ => mB x) ⟨z0, hz0, hz1⟩ ⟨z2, hz2, (mB z2).resolve_left nz2⟩
      obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 hB
      obtain ⟨⟨sK, sp⟩, ne⟩ := (hN' s).1 hs
      obtain ⟨iK, ie⟩ := H.fan.inter _ hs1 _ sK
      have mem : z3 ∈ cone v (s1 ∩ s) := by rw [← ie]; exact ⟨hA, hx⟩
      refine a2 z3 hz3 _ ((hN _).2 ⟨iK, fun full => ne ?_⟩) mem
      rw [← full_eq H.fan sK iK Set.inter_subset_right full, full_eq H.fan hs1 iK Set.inter_subset_left full]
    refine ⟨s1, hs1, subset_closure.trans ?_⟩
    rw [← cv.closure_interior_eq_closure_of_nonempty_interior ⟨z0, hz0⟩]
    exact (cl s1 hs1).closure_subset_iff.2 sub

end one

end PL.M6.Refine
