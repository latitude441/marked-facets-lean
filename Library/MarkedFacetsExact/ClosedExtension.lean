/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Extension of a continuous semialgebraic function from a closed set.
Let g >= 0 on T, d(x) = dist(x, T). For x not in T let A(x) be the least value of g(t) + dist(x,t)/d(x), t in T; it is attained, because T is closed and the second term tends to infinity. Put F = g on T and F = A - 1 off T.
 (1) F is definable: "w + 1 is the least value" is a sentence with one "for all t" and one "there is t".
 (2) F is continuous at x0 not in T. Above: A(x) <= g(t0) + dist(x,t0)/d(x), t0 the best point for x0. Below: with the best point t for x, A(x0) <= g(t) + (dist(x0,x) + dist(x,t))/d(x0) <= A(x) max(1, d(x)/d(x0)) + dist(x0,x)/d(x0), because g(t) >= 0.
 (3) F is continuous at x0 in T. Let |g - g(x0)| < e on the points of T nearer than D to x0, and let r = dist(x,x0) < D/(g(x0)+2), x not in T. Above: the nearest point p of T has dist(p,x0) <= 2r < D, and F(x) <= g(p). Below: the best point t is nearer than D, and then F(x) >= g(t) because dist(x,t) >= d(x); or dist(x,t) >= D - r > (g(x0)+1) r >= (g(x0)+1) d(x), and then F(x) >= g(x0).
 (4) For f with both signs: f = max(f,0) - max(-f,0).

Notes on the statements. The type of `tie` is the proposition `PT4.Cb.Tie` itself, not changed. T empty and k empty are included. No bound on f is needed. No cited theorem.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `df_dist`, `df_inf`: the distance of two points of R^k (greatest difference of the coordinates) and the distance to a closed definable set are definable.
* `ext_nn`: a definable function g that is continuous and >= 0 on a closed non-empty definable T has a continuous definable extension.
* `tie`: **EXTENSION FROM A CLOSED SET**, [BCR] 2.6.9, proved
-/

/-! # Marked facets exact: closed extension

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Filter Topology PT4.Jc

namespace PT4.Cbs

section dfd

variable {k j : Type} [Fintype k]

/-- the distance of two definable points is definable -/
theorem df_dist {a b : k → (j → ℝ) → ℝ} (ha : ∀ i, DF (a i)) (hb : ∀ i, DF (b i)) : DF fun z => dist (fun i => a i z) (fun i => b i z) := by
  classical
  have key : ∀ s : Finset k, DF fun z => ((s.sup fun i => nndist (a i z) (b i z) : NNReal) : ℝ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using DF.rat (k := j) 0
    | insert i s _ ih =>
      have h := ((ha i).sub (hb i)).abs.max ih
      have e : (fun z => (((insert i s).sup fun i => nndist (a i z) (b i z) : NNReal) : ℝ)) = fun z => max |a i z - b i z| ((s.sup fun i => nndist (a i z) (b i z) : NNReal) : ℝ) := by
        funext z; rw [Finset.sup_insert]; exact (NNReal.coe_max _ _).trans (by rw [coe_nndist, Real.dist_eq])
      rw [e]; exact h
  have h := key Finset.univ
  simpa only [dist_pi_def] using h

variable {T : Set (k → ℝ)}

/-- the distance to a closed definable set is definable -/
theorem df_inf (cl : IsClosed T) (ne : T.Nonempty) (dT : Dn fun x => x ∈ T) : DF fun x => Metric.infDist x T := by
  have d : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => dist (fun i => z (.inl (.inl i))) (fun i => z (.inr i)) := df_dist (fun i => DF.crd _) fun i => DF.crd _
  have m : Dn fun z : (k ⊕ Unit) ⊕ k → ℝ => (fun i => z (.inr i)) ∈ T := dT.sub Sum.inr
  have w : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => z (.inl (.inr ())) := DF.crd _
  refine DF.of ((m.imp (Dn.le w d)).all.and (m.and (Dn.eq w d)).ex) fun x w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  obtain ⟨t', h4, h5⟩ := cl.exists_infDist_eq_dist ne x
  constructor
  · rintro rfl; exact ⟨fun t ht => Metric.infDist_le_dist_of_mem ht, t', h4, h5⟩
  · rintro ⟨h1, t, h2, h3⟩
    exact le_antisymm (by rw [h5]; exact h1 t' h4) (by rw [h3]; exact Metric.infDist_le_dist_of_mem h2)

/-- a function that is continuous and >= 0 on a closed set has an extension -/
theorem ext_nn (cl : IsClosed T) (ne : T.Nonempty) (dT : Dn fun x => x ∈ T) {g : (k → ℝ) → ℝ} (dg : DF g) (cg : ContinuousOn g T) (g0 : ∀ t ∈ T, 0 ≤ g t) :
    ∃ F : (k → ℝ) → ℝ, Continuous F ∧ DF F ∧ ∀ t ∈ T, F t = g t := by
  classical
  set d : (k → ℝ) → ℝ := fun x => Metric.infDist x T with hd
  have dc : Continuous d := Metric.continuous_infDist_pt T
  have d0 : ∀ x, x ∉ T → 0 < d x := fun x hx => (cl.notMem_iff_infDist_pos ne).1 hx
  let φ : (k → ℝ) → (k → ℝ) → ℝ := fun x t => g t + dist x t * (d x)⁻¹
  -- the least value is attained
  have ex : ∀ x, x ∉ T → ∃ t ∈ T, ∀ t' ∈ T, φ x t ≤ φ x t' := fun x hx => by
    obtain ⟨t0, ht0⟩ := ne
    have p := d0 x hx
    set R := φ x t0 * d x with hR
    have c : IsCompact (T ∩ Metric.closedBall x R) := (isCompact_closedBall x R).inter_left cl
    have m0 : t0 ∈ T ∩ Metric.closedBall x R := ⟨ht0, by
      rw [Metric.mem_closedBall, dist_comm, hR]
      show dist x t0 ≤ (g t0 + dist x t0 * (d x)⁻¹) * d x
      rw [add_mul, inv_mul_cancel_right₀ p.ne']
      linarith [mul_nonneg (g0 t0 ht0) p.le]⟩
    have cφ : ContinuousOn (φ x) (T ∩ Metric.closedBall x R) := (cg.mono Set.inter_subset_left).add ((continuous_const.dist continuous_id).mul continuous_const).continuousOn
    obtain ⟨t, ht, hmin⟩ := c.exists_isMinOn ⟨t0, m0⟩ cφ
    refine ⟨t, ht.1, fun t' ht' => ?_⟩
    by_cases q : t' ∈ Metric.closedBall x R
    · exact hmin ⟨ht', q⟩
    · refine (hmin m0).trans ?_
      rw [Metric.mem_closedBall, dist_comm, not_le, hR, ← lt_div_iff₀ p, div_eq_mul_inv] at q
      exact q.le.trans (le_add_of_nonneg_left (g0 t' ht'))
  choose! m m1 m2 using ex
  obtain ⟨F, F1, F2⟩ : ∃ F : (k → ℝ) → ℝ, (∀ x ∈ T, F x = g x) ∧ ∀ x, x ∉ T → F x = φ x (m x) - 1 :=
    ⟨fun x => if x ∈ T then g x else φ x (m x) - 1, fun x hx => ite_eq_left hx, fun x hx => ite_eq_right hx⟩
  refine ⟨F, continuous_iff_continuousAt.2 fun x0 => ?_, ?_, F1⟩
  · by_cases h0 : x0 ∈ T
    · -- a point of T
      rw [Metric.continuousAt_iff]
      intro ε ε0
      obtain ⟨D, D0, hD⟩ := Metric.continuousOn_iff.1 cg x0 h0 ε ε0
      have gp : 0 < g x0 + 2 := by linarith [g0 x0 h0]
      refine ⟨D / (g x0 + 2), div_pos D0 gp, fun x hx => ?_⟩
      rw [lt_div_iff₀ gp] at hx
      have r0 : 0 ≤ dist x x0 := dist_nonneg
      have g00 := g0 x0 h0
      by_cases h : x ∈ T
      · rw [F1 x h, F1 x0 h0]; exact hD x h (by nlinarith)
      · rw [F1 x0 h0, F2 x h, Real.dist_eq, abs_lt]
        have p := d0 x h
        have dr : d x ≤ dist x x0 := Metric.infDist_le_dist_of_mem h0
        constructor
        · -- below
          have t1 := m1 x h
          by_cases q : dist (m x) x0 < D
          · have a := hD _ t1 q
            rw [Real.dist_eq, abs_lt] at a
            have b : 1 ≤ dist x (m x) * (d x)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact Metric.infDist_le_dist_of_mem t1
            show -ε < g (m x) + dist x (m x) * (d x)⁻¹ - 1 - g x0
            linarith [a.1]
          · push Not at q
            have tr := dist_triangle (m x) x x0
            rw [dist_comm (m x) x] at tr
            have b : g x0 + 1 ≤ dist x (m x) * (d x)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ p]
              nlinarith
            show -ε < g (m x) + dist x (m x) * (d x)⁻¹ - 1 - g x0
            linarith [g0 _ t1]
        · -- above
          obtain ⟨p1, hp1, hp2⟩ := cl.exists_infDist_eq_dist ne x
          have hp2 : d x = dist x p1 := hp2
          have tr := dist_triangle p1 x x0
          rw [dist_comm p1 x, ← hp2] at tr
          have a := hD p1 hp1 (by nlinarith)
          rw [Real.dist_eq, abs_lt] at a
          have b := m2 x h p1 hp1
          have e : φ x p1 = g p1 + 1 := by show g p1 + dist x p1 * (d x)⁻¹ = _; rw [← hp2, mul_inv_cancel₀ p.ne']
          linarith [a.2]
    · -- a point outside T
      have p0 := d0 x0 h0
      have ev : ∀ᶠ x in 𝓝 x0, x ∉ T := cl.isOpen_compl.mem_nhds h0
      have main : Tendsto (fun x => φ x (m x)) (𝓝 x0) (𝓝 (φ x0 (m x0))) := by
        have up : Tendsto (fun x => φ x (m x0)) (𝓝 x0) (𝓝 (φ x0 (m x0))) := by
          have c1 : ContinuousAt (fun x => g (m x0) + dist x (m x0) * (d x)⁻¹) x0 := continuousAt_const.add ((continuous_id.dist continuous_const).continuousAt.mul (dc.continuousAt.inv₀ p0.ne'))
          exact c1
        have lo : Tendsto (fun x => (φ x0 (m x0) - dist x0 x * (d x0)⁻¹) / max 1 (d x * (d x0)⁻¹)) (𝓝 x0) (𝓝 (φ x0 (m x0))) := by
          have c1 : ContinuousAt (fun x => (φ x0 (m x0) - dist x0 x * (d x0)⁻¹) / max 1 (d x * (d x0)⁻¹)) x0 := by
            refine ContinuousAt.div (continuousAt_const.sub ((continuous_const.dist continuous_id).continuousAt.mul continuousAt_const)) (continuousAt_const.max (dc.continuousAt.mul continuousAt_const)) ?_
            exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
          have := c1.tendsto
          simpa only [dist_self, zero_mul, sub_zero, mul_inv_cancel₀ p0.ne', max_self, div_one] using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
        · filter_upwards [ev] with x hx
          have p := d0 x hx
          have M1 : (1 : ℝ) ≤ max 1 (d x * (d x0)⁻¹) := le_max_left _ _
          rw [div_le_iff₀ (lt_of_lt_of_le one_pos M1), sub_le_iff_le_add]
          have t1 := m1 x hx
          have a := m2 x0 h0 (m x) t1
          have tr := dist_triangle x0 x (m x)
          have i0 : 0 < (d x0)⁻¹ := inv_pos.2 p0
          have b : dist x (m x) * (d x0)⁻¹ = dist x (m x) * (d x)⁻¹ * (d x * (d x0)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (d x)⁻¹, inv_mul_cancel₀ p.ne', one_mul]
          have c1 : dist x (m x) * (d x)⁻¹ * (d x * (d x0)⁻¹) ≤ dist x (m x) * (d x)⁻¹ * max 1 (d x * (d x0)⁻¹) := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg dist_nonneg (inv_pos.2 p).le)
          have c2 : g (m x) ≤ g (m x) * max 1 (d x * (d x0)⁻¹) := le_mul_of_one_le_right (g0 _ t1) M1
          have c3 : dist x0 (m x) * (d x0)⁻¹ ≤ dist x0 x * (d x0)⁻¹ + dist x (m x) * (d x0)⁻¹ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right tr i0.le
          have a : φ x0 (m x0) ≤ g (m x) + dist x0 (m x) * (d x0)⁻¹ := a
          show _ ≤ (g (m x) + dist x (m x) * (d x)⁻¹) * max 1 (d x * (d x0)⁻¹) + _
          rw [add_mul]
          linarith
        · filter_upwards [ev] with x hx using m2 x hx _ (m1 x0 h0)
      have e : F =ᶠ[𝓝 x0] fun x => φ x (m x) - 1 := by filter_upwards [ev] with x hx using F2 x hx
      refine ContinuousAt.congr ?_ e.symm
      exact main.sub_const 1
  · -- definable
    have wT : Dn fun z : k ⊕ Unit → ℝ => (fun i => z (.inl i)) ∈ T := dT.sub Sum.inl
    have w1 : DF fun z : k ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
    have g1 : DF fun z : k ⊕ Unit → ℝ => g fun i => z (.inl i) := dg.sub' Sum.inl
    have mm : Dn fun z : (k ⊕ Unit) ⊕ k → ℝ => (fun i => z (.inr i)) ∈ T := dT.sub Sum.inr
    have w2 : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => z (.inl (.inr ())) + ((1 : ℚ) : ℝ) := (DF.crd _).add (DF.rat 1)
    have h1 : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => g fun i => z (.inr i) := dg.sub' Sum.inr
    have h2 : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => dist (fun i => z (.inl (.inl i))) (fun i => z (.inr i)) := df_dist (fun i => DF.crd _) fun i => DF.crd _
    have h30 : DF d := df_inf cl ne dT
    have h31 : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => d fun i => z (.inl (.inl i)) := h30.sub' (j := (k ⊕ Unit) ⊕ k) fun i => Sum.inl (Sum.inl i)
    have h3 : DF fun z : (k ⊕ Unit) ⊕ k → ℝ => (d fun i => z (.inl (.inl i)))⁻¹ := h31.inv
    have h4 := h1.add (h2.mul h3)
    have a1 : Dn fun z : k ⊕ Unit → ℝ => ∀ t : k → ℝ, t ∈ T → z (.inr ()) + ((1 : ℚ) : ℝ) ≤ g t + dist (fun i => z (.inl i)) t * (d fun i => z (.inl i))⁻¹ := (mm.imp (Dn.le w2 h4)).all
    have a2 : Dn fun z : k ⊕ Unit → ℝ => ∃ t : k → ℝ, t ∈ T ∧ z (.inr ()) + ((1 : ℚ) : ℝ) = g t + dist (fun i => z (.inl i)) t * (d fun i => z (.inl i))⁻¹ := (mm.and (Dn.eq w2 h4)).ex
    refine DF.of ((wT.and (Dn.eq w1 g1)).or (wT.not.and (a1.and a2))) fun x w => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_one]
    by_cases h : x ∈ T
    · rw [F1 x h]
      exact ⟨fun q => .inl ⟨h, q⟩, fun q => q.elim (fun q => q.2) fun q => absurd h q.1⟩
    · rw [F2 x h]
      constructor
      · rintro rfl
        exact .inr ⟨h, fun t ht => by rw [sub_add_cancel]; exact m2 x h t ht, m x, m1 x h, sub_add_cancel _ _⟩
      · rintro (q | ⟨-, q1, t, q2, q3⟩)
        · exact absurd q.1 h
        · have a := q1 _ (m1 x h)
          have b := m2 x h t q2
          have b : φ x (m x) ≤ g t + dist x t * (d x)⁻¹ := b
          have a : w + 1 ≤ φ x (m x) := a
          linarith

end dfd

/-- **EXTENSION FROM A CLOSED SET**, [BCR] 2.6.9, proved -/
theorem tie : PT4.Cb.Tie := by
  intro k _ T cl dT f hf
  obtain ⟨cf, g, dg, eg⟩ := hf
  rcases T.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ => ((0 : ℚ) : ℝ), ⟨continuous_const, _, DF.rat 0, fun _ => rfl⟩, fun x => x.2.elim⟩
  have cg : ContinuousOn g T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : T.domRestrict g = f := funext fun y => eg y
    rw [e]; exact cf
  have z : DF fun _ : k → ℝ => ((0 : ℚ) : ℝ) := DF.rat 0
  obtain ⟨F1, a1, a2, a3⟩ := ext_nn cl ne dT (dg.max z) (cg.sup continuousOn_const) fun t _ => by rw [Rat.cast_zero]; exact le_max_right _ _
  obtain ⟨F2, b1, b2, b3⟩ := ext_nn cl ne dT ((z.sub dg).max z) ((continuousOn_const.sub cg).sup continuousOn_const) fun t _ => by rw [Rat.cast_zero]; exact le_max_right _ _
  refine ⟨fun y => F1 y.1 - F2 y.1, ⟨(a1.comp continuous_subtype_val).sub (b1.comp continuous_subtype_val), _, a2.sub b2, fun _ => rfl⟩, fun x => ?_⟩
  show F1 x.1 - F2 x.1 = f x
  rw [a3 _ x.2, b3 _ x.2, eg, Rat.cast_zero, zero_sub]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]

end PT4.Cbs
