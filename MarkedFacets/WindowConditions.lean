/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A: all conditions (W1) to (W4) of the window

PRINTED (Appendix A, "The local list"): "For large K, at and near the start values, the following holds.
(W1) q₀, all r_i and all pins are inner points of B₁ in the coordinates (z,Z), and q₀ and all r_i are inner points of A_K. Their coordinates s_j are in (0,1).
(W2) At q₀ and at all r_i all Y are positive. At a pin all Y of the other pins and all other elements of 𝓑 are positive.
(W3) At a rim cell of Y all elements of 𝓑 and all other steep caps are positive.
(W4) If a steep cap of a pin is ≤ 0 at a point with X ≥ x², Z ≥ z² and s ∈ [0,1]^r, then |x-x₀| < 1/n_* and X < H₀² there."

HAND PROOF of (W3) and of the bound for X. (W4) is Step (e) of the steep caps, with the constant H₀ that depends on r and ρ only. (W3), elements of 𝓑: they are near the start element w₀, and such an element is ≤ 0 in the region only where X + Z < 3; at a rim cell Z = R_k², and R_k < -899. (W3), other caps of the same pin: at the start values the intervals of radius √2 about the centres are disjoint, so the value is positive; it does not depend on K and is continuous in the parameters and in the height of the pin, so it is positive near the start values, for finitely many caps and cells. (W3), caps of another pin: a rim cell of the first pin has x strictly between x₀ and x₀ + 1/n_*, and the x₀ of two pins differ by at least 3/n_*. If the cap were ≤ 0 there, (W4) would give |x - x₀'| < 1/n_*, a contradiction.

LEAN. `window_conditions` is the library statement of the window (`st_thin_star`) with one more conclusion, `RimAndBox`. The older conclusion `WinAt` holds (W1), (W2) and the first bound of (W4). The fields of `RimAndBox`: `w3b` and `w3y` are the two halves of (W3), at the rim cells `rimCell` with the column x₀ + ξ/K and the row R_k; the index (j,i) is the cap i of the pin j, and `w3y` is for all other pairs. `w4` has both bounds of (W4). "For large K, at and near the start values" is: for all large K, for all (p, G) near (p₀, G₀) with G zero at q₀. The proofs of `rim_numbers`, `window_pins` and `window_conditions` follow the library proofs of `xi_ex`, `st_thin_pins` and `st_thin_star`, with the new conclusion carried along.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `window_conditions` SAME. It speaks of the parameters that come from p with a correction; for all parameters near the start values take the correction constant.
-/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace MarkedFacets.Remarks

open PaperM
open PT4.Dim (F5 FF)

section caps

variable {r : ℕ}

/-- The rim place of a rim number: the smaller zero `none` is in the first place. -/
def plc : Option (RP r) → RP r
  | none => .inl 0
  | some k => k

/-- The rim numbers at the start values are zeros of the cap in their rim place. -/
theorem zr_zero {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) (i : Fin (r + 2)) (k : Option (RP r)) :
    zr R z0 Z0 s0 (p0 ρ z0 i) k ^ 2 - 2 * (p0 (r := r) ρ z0 i).1 * zr R z0 Z0 s0 (p0 ρ z0 i) k + Dk R z0 Z0 s0 (p0 ρ z0 i) (plc k) = 0 := by
  rcases k with _ | k
  · have := Real.sq_sqrt (show 0 ≤ (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) (.inl 0) by linarith [(bracket h hp i (.inl 0)).1])
    show rm R z0 Z0 s0 _ ^ 2 - 2 * _ * rm R z0 Z0 s0 _ + _ = 0
    unfold rm plc; linear_combination this
  · have := Real.sq_sqrt (show 0 ≤ (p0 (r := r) ρ z0 i).1 ^ 2 - Dk R z0 Z0 s0 (p0 ρ z0 i) k by linarith [(bracket h hp i k).1])
    show rt R z0 Z0 s0 _ k ^ 2 - 2 * _ * rt R z0 Z0 s0 _ k + _ = 0
    unfold rt plc; linear_combination this

/-- The rational rim numbers of one pin, as in the library (`xi_ex`), with one more property: at each rim cell of a cap of the pin all other caps of the pin are positive. -/
theorem rim_numbers {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) (hR : Function.Injective R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∃ ξ : Fin (r + 2) → RP r → ℚ, (∀ i, ∑ k, mu R z0 Z0 s0 k * (ξ i k : ℝ) ≠ 0) ∧ (∀ i, ‖pX R z0 Z0 s0 (fun k => (ξ i k : ℝ)) - p0 ρ z0 i‖ < 1 / 4) ∧
      (∀ i k, 0 < zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k) ∧ (∀ i k i' k', zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i' k : ℝ)) k' → i = i' ∧ k = k') ∧
      (∀ i, (∀ k, rt R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = ξ i k) ∧ rm R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) = 2 * (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)).1 - ξ i (.inl 0)) ∧
      ∀ i k l, l ≠ i → 0 < zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k ^ 2 - 2 * (pX R z0 Z0 s0 fun k => (ξ l k : ℝ)).1 * zr R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k + Dk R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ l k : ℝ)) (plc k) := by
  have g01 := h.d01.ne'
  have g12 := h.d12.ne'
  have g02 := (h.d12.trans h.d01).ne'
  obtain ⟨m0, m2⟩ := mu_pos h hp
  obtain ⟨p1, p2⟩ := zr_start h hR hp
  have cP : ∀ i, Continuous fun P : Fin (r + 2) → SP r => P i := fun i => continuous_apply i
  have E : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), (∀ i, ‖P i - p0 ρ z0 i‖ < 1 / 4) ∧ (∀ i k, 0 < zr R z0 Z0 s0 (P i) k) ∧ (∀ i k i' k', zr R z0 Z0 s0 (P i) k = zr R z0 Z0 s0 (P i') k' → i = i' ∧ k = k') ∧
      ∀ i k l, l ≠ i → 0 < zr R z0 Z0 s0 (P i) k ^ 2 - 2 * (P l).1 * zr R z0 Z0 s0 (P i) k + Dk R z0 Z0 s0 (P l) (plc k) := by
    refine (eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => eventually_all.2 fun k => ?_).and ((eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun i' => eventually_all.2 fun k' => ?_).and (eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l => ?_)))
    · have : Continuous fun P : Fin (r + 2) → SP r => ‖P i - p0 ρ z0 i‖ := ((cP i).sub continuous_const).norm
      exact this.continuousAt.eventually (gt_mem_nhds (by simp))
    · exact ((zr_cont R z0 Z0 s0 k).comp (cP i)).continuousAt.eventually (lt_mem_nhds (p1 i k))
    · by_cases q : i = i' ∧ k = k'
      · exact Eventually.of_forall fun _ _ => q
      · have : Continuous fun P : Fin (r + 2) → SP r => zr R z0 Z0 s0 (P i) k - zr R z0 Z0 s0 (P i') k' := ((zr_cont R z0 Z0 s0 k).comp (cP i)).sub ((zr_cont R z0 Z0 s0 k').comp (cP i'))
        exact (this.continuousAt.eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 fun e => q (p2 i k i' k' e)))).mono fun _ hh e => absurd (sub_eq_zero.2 e) hh
    · by_cases q : l = i
      · exact Eventually.of_forall fun _ h => absurd q h
      · have c : Continuous fun P : Fin (r + 2) → SP r => zr R z0 Z0 s0 (P i) k ^ 2 - 2 * (P l).1 * zr R z0 Z0 s0 (P i) k + Dk R z0 Z0 s0 (P l) (plc k) :=
          ((((zr_cont R z0 Z0 s0 k).comp (cP i)).pow 2).sub ((continuous_const.mul (continuous_fst.comp (cP l))).mul ((zr_cont R z0 Z0 s0 k).comp (cP i)))).add ((Dk_cont R z0 Z0 s0 (plc k)).comp (cP l))
        exact (c.continuousAt.eventually (lt_mem_nhds (steep_a h hp q (plc k) (zr_zero h hp i k)))).mono fun _ h _ => h
  have E' := Filter.eventually_iff.1 E
  rw [nhds_pi, Filter.mem_pi'] at E'
  obtain ⟨S, t, ht, sub⟩ := E'
  have := fun i => steep_c (R := R) g01 g02 g12 m0 m2 (p := p0 ρ z0 i) (fun k => by linarith [(bracket h hp i k).1]) (ht i)
  choose ξ h1 h2 h3 using this
  obtain ⟨e1, e2, e3, e4⟩ : (fun i => pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) ∈ {P : Fin (r + 2) → SP r | (∀ i, ‖P i - p0 ρ z0 i‖ < 1 / 4) ∧ (∀ i k, 0 < zr R z0 Z0 s0 (P i) k) ∧ (∀ i k i' k', zr R z0 Z0 s0 (P i) k = zr R z0 Z0 s0 (P i') k' → i = i' ∧ k = k') ∧ ∀ i k l, l ≠ i → 0 < zr R z0 Z0 s0 (P i) k ^ 2 - 2 * (P l).1 * zr R z0 Z0 s0 (P i) k + Dk R z0 Z0 s0 (P l) (plc k)} := sub fun i _ => h2 i
  have r1 : ∀ i k, rt R z0 Z0 s0 (pX R z0 Z0 s0 fun k => (ξ i k : ℝ)) k = ξ i k := fun i k => pX_rt g01 g02 g12 (h1 i) (h3 i k).le
  refine ⟨ξ, h1, e1, e2, e3, fun i => ⟨r1 i, ?_⟩, e4⟩
  have := r1 i (.inl 0)
  unfold rt at this; unfold rm; linarith

end caps

section win

variable {r : ℕ} {I V J : Type}

/-- The evaluation at the rim cell number `k` of the steep cap `i` of the pin `j`: the column is `x₀ + ξ/K`, the row and the level are those of the rim place. -/
noncomputable def rimCell (D : LD r (V ⊕ I) J) (Z : J → ℝ) (j : J) (i : Fin (r + 2)) (k : Option (RP r)) : FF r →ₗ[ℝ] ℝ := rc D.R D.K (D.x0 j) (plc k) (D.rn j i (Z j) k)

/-- (W3), and the bound of `X` in (W4). -/
structure RimAndBox (D : LD r (V ⊕ I) J) (b : V ⊕ I → FF r) : Prop where
  /-- (W3), first half: at each rim cell all elements of the list `b` are positive. -/
  w3b : ∀ j i k a, 0 < rimCell D (D.ht b) j i k (b a)
  /-- (W3), second half: at each rim cell of one steep cap all other steep caps are positive. -/
  w3y : ∀ j i k j' i', (j', i') ≠ (j, i) → 0 < rimCell D (D.ht b) j i k (D.core (D.ht b) (.inr (.inr (.inr (j', i')))))
  /-- (W4): where a steep cap of a pin is `≤ 0`, in the region `X ≥ x²`, `Z ≥ z²`, `s ∈ [0,1]^r`, both bounds hold. -/
  w4 : ∀ j i (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ l, 0 ≤ s l ∧ s l ≤ 1) → ev x X z Z s (D.core (D.ht b) (.inr (.inr (.inr (j, i))))) ≤ 0 → |x - D.x0 j| < 1 / D.n ∧ X < (D.H0 : ℝ) ^ 2

theorem lev_mem (k : RP r) (l : Fin r) : 0 ≤ lev k l ∧ lev k l ≤ 1 := by
  rcases k with k | j
  · simp [lev]
  · by_cases q : l = j
    · subst q; simp [lev]
    · simp [lev, Pi.single_eq_of_ne q]

/-- The conditions from their sources: the bounds for the pins, the list near `w₀`, and the position of the caps of one pin. -/
theorem rim_box_of (D : LD r (V ⊕ I) J) (hf : D.Fix) {ρ : ℝ} (hR : RimRows ρ D.R) (HE : EP r ρ D.H0) (k1 : 1 ≤ D.K) (k2 : (D.n : ℝ) * D.H0 ≤ D.K) {b : V ⊕ I → FF r} (rim : D.Rim (D.ht b))
    (hx : ∀ j, |D.x0 j| ≤ 2) (hz : ∀ j, |D.z0 j| ≤ 1) (hs0 : ∀ j l, |D.s0 j l| ≤ 1) (hZ : ∀ j, |D.ht b j| ≤ 2) (X : ∀ j i, ‖D.par j i (D.ht b j) - p0 ρ (D.z0 j) i‖ ≤ 1 / 2)
    (cl : ∀ a, (∀ k, |(b a).1 k - (w0 (r := r)).1 k| ≤ 1 / (8 * ((r : ℝ) + 3))) ∧ ∀ j, |(b a).2 j - (w0 (r := r)).2 j| ≤ 1 / (8 * ((r : ℝ) + 3)))
    (own : ∀ j i k l, l ≠ i → 0 < D.rn j i (D.ht b j) k ^ 2 - 2 * (D.par j l (D.ht b j)).1 * D.rn j i (D.ht b j) k + Dk D.R (D.z0 j) (D.ht b j) (D.s0 j) (D.par j l (D.ht b j)) (plc k)) : RimAndBox D b := by
  obtain ⟨b1, b0⟩ := hR.big
  have n0 := hf.n0
  have W4 : ∀ j i (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ l, 0 ≤ s l ∧ s l ≤ 1) → ev x X z Z s (D.core (D.ht b) (.inr (.inr (.inr (j, i))))) ≤ 0 → |x - D.x0 j| < 1 / D.n ∧ X < (D.H0 : ℝ) ^ 2 :=
    fun j i x X' z Z s h1 h2 h3 h => ⟨w4_of (D := D) hf.hn HE k1 k2 j i (hx j) (hz j) (hZ j) (hs0 j) (X j i) x X' z Z s h1 h2 h3 h,
      (HE x X' z Z s h1 h2 h3 D.K (D.x0 j) (D.z0 j) (D.ht b j) (D.s0 j) k1 (hx j) (hz j) (hZ j) (hs0 j) i (D.par j i (D.ht b j)) (X j i) h).1.2.2.1⟩
  refine ⟨fun j i k a => ?_, fun j i k j' i' ne => ?_, W4⟩
  · by_contra q
    have := steep_e_B (r := r) rfl (cl a).1 (cl a).2 (le_refl ((D.x0 j + D.rn j i (D.ht b j) k / D.K) ^ 2)) (le_refl (D.R (plc k) ^ 2)) (lev_mem (plc k)) (not_lt.1 q)
    have u1 := hR.pos (plc k); have u2 := hR.lt (plc k)
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have u3 : 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [mul_nonneg r0 b0.le, mul_nonneg (mul_nonneg r0 r0) b0.le]
    have u4 : D.R (plc k) < -899 := by linarith
    nlinarith [sq_nonneg (D.x0 j + D.rn j i (D.ht b j) k / D.K)]
  · by_cases q : j' = j
    · subst q
      have ne : i' ≠ i := fun e => ne (by rw [e])
      show 0 < rc _ _ _ _ _ (Yc _ _ _ _ _ _)
      rw [rc_Yc hf.hK.ne']; exact own j' i k i' ne
    · by_contra h
      have a := (W4 j' i' _ _ _ _ _ le_rfl le_rfl (lev_mem (plc k)) (not_lt.1 h)).1
      have d := hf.dist j j' (Ne.symm q)
      obtain ⟨t1, t2⟩ := rim.btw j i k
      have : |D.x0 j - D.x0 j'| ≤ |D.x0 j + D.rn j i (D.ht b j) k / D.K - D.x0 j'| + |D.rn j i (D.ht b j) k / D.K| := by
        have := abs_sub (D.x0 j + D.rn j i (D.ht b j) k / D.K - D.x0 j') (D.rn j i (D.ht b j) k / D.K)
        rwa [show D.x0 j + D.rn j i (D.ht b j) k / D.K - D.x0 j' - D.rn j i (D.ht b j) k / D.K = D.x0 j - D.x0 j' by ring] at this
      rw [abs_of_pos t1] at this
      have e : 3 / (D.n : ℝ) = 3 * (1 / D.n) := by ring
      have p : 0 < 1 / (D.n : ℝ) := one_div_pos.2 n0
      rw [e] at d; linarith

variable [Fintype V] [Finite I] [Finite J]

/-- The conditions hold near a point where their sources hold strictly. -/
theorem rim_box_open (D : LD r (V ⊕ I) J) (hf : D.Fix) {ρ : ℝ} (hR : RimRows ρ D.R) (HE : EP r ρ D.H0) (k1 : 1 ≤ D.K) (k2 : (D.n : ℝ) * D.H0 ≤ D.K) {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ} {G : I → FF r}
    (hF : ContinuousAt F fun i => (la i).1) (hs : ∀ i, 0 < D.K0 + (la i).2) (W : WinAt D la (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G))
    (hx : ∀ j, |D.x0 j| ≤ 2) (hz : ∀ j, |D.z0 j| ≤ 1) (hs0 : ∀ j l, |D.s0 j l| ≤ 1) (hZ : ∀ j, |D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j| < 2)
    (X : ∀ j i, ‖D.par j i (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j) - p0 ρ (D.z0 j) i‖ < 1 / 2)
    (cl : ∀ a, (∀ k, |(BB D.ka D.δ D.K0 (F fun i => (la i).1) la G a).1 k - (w0 (r := r)).1 k| < 1 / (8 * ((r : ℝ) + 3))) ∧ ∀ j, |(BB D.ka D.δ D.K0 (F fun i => (la i).1) la G a).2 j - (w0 (r := r)).2 j| < 1 / (8 * ((r : ℝ) + 3)))
    (own : ∀ j i k l, l ≠ i → 0 < D.rn j i (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j) k ^ 2 - 2 * (D.par j l (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j)).1 * D.rn j i (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j) k
      + Dk D.R (D.z0 j) (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j) (D.s0 j) (D.par j l (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G) j)) (plc k)) :
    ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G), RimAndBox D (BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2) := by
  obtain ⟨b, hb⟩ : ∃ b : (I → FV r × ℝ) × (I → FF r) → V ⊕ I → FF r, b = fun x => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 := ⟨_, rfl⟩
  have hb0 : BB D.ka D.δ D.K0 (F fun i => (la i).1) la G = b (la, G) := by rw [hb]
  rw [hb0] at W hZ X cl own
  have ne : ∀ i, D.K0 + (la i).2 ≠ 0 := fun i => (hs i).ne'
  have cb : ContinuousAt b (la, G) := by rw [hb]; exact continuousAt_pi.2 fun a => BB_cont hF ne a
  have cba : ∀ a, ContinuousAt (fun x => b x a) (la, G) := fun a => continuousAt_pi.1 cb a
  have cH : ContinuousAt (fun x => D.ht (b x)) (la, G) := ContinuousAt.comp (g := D.ht) (f := b) (ht_cont D fun j => (W.z4 _).ne') cb
  have cHj : ∀ j, ContinuousAt (fun x => D.ht (b x) j) (la, G) := fun j => continuousAt_pi.1 cH j
  have cpar : ∀ j i, ContinuousAt (fun x => D.par j i (D.ht (b x) j)) (la, G) := fun j i =>
    ContinuousAt.comp (g := fun Z => D.par j i Z) (f := fun x => D.ht (b x) j) (pX_contZ (W.rim.sm j i)) (cHj j)
  have crn : ∀ j i k, ContinuousAt (fun x => D.rn j i (D.ht (b x) j) k) (la, G) := fun j i k => ContinuousAt.comp (g := fun Z : J → ℝ => D.rn j i (Z j) k) (f := fun x => D.ht (b x)) (rn_contZ W.rim j i k) cH
  have cDk : ∀ j l k, ContinuousAt (fun x => Dk D.R (D.z0 j) (D.ht (b x) j) (D.s0 j) (D.par j l (D.ht (b x) j)) k) (la, G) := fun j l k => by
    have : Continuous fun q : ℝ × SP r => Dk D.R (D.z0 j) q.1 (D.s0 j) q.2 k := by unfold Dk Dl; fun_prop
    exact ContinuousAt.comp (g := fun q : ℝ × SP r => Dk D.R (D.z0 j) q.1 (D.s0 j) q.2 k) (f := fun x => (D.ht (b x) j, D.par j l (D.ht (b x) j))) this.continuousAt ((cHj j).prodMk (cpar j l))
  have e9 : ∀ᶠ x in 𝓝 (la, G), ∀ j, |D.ht (b x) j| < 2 := eventually_all.2 fun j => (cHj j).abs.eventually (gt_mem_nhds (hZ j))
  have e10 : ∀ᶠ x in 𝓝 (la, G), ∀ j i, ‖D.par j i (D.ht (b x) j) - p0 ρ (D.z0 j) i‖ < 1 / 2 := eventually_all.2 fun j => eventually_all.2 fun i =>
    ((cpar j i).sub continuousAt_const).norm.eventually (gt_mem_nhds (X j i))
  have e1 : ∀ᶠ x in 𝓝 (la, G), ∀ a k, |(b x a).1 k - (w0 (r := r)).1 k| < 1 / (8 * ((r : ℝ) + 3)) := eventually_all.2 fun a => eventually_all.2 fun k =>
    ((((continuous_apply k).comp continuous_fst).continuousAt.comp (cba a)).sub continuousAt_const).abs.eventually (gt_mem_nhds ((cl a).1 k))
  have e2 : ∀ᶠ x in 𝓝 (la, G), ∀ a k, |(b x a).2 k - (w0 (r := r)).2 k| < 1 / (8 * ((r : ℝ) + 3)) := eventually_all.2 fun a => eventually_all.2 fun k =>
    ((((continuous_apply k).comp continuous_snd).continuousAt.comp (cba a)).sub continuousAt_const).abs.eventually (gt_mem_nhds ((cl a).2 k))
  have e3 : ∀ᶠ x in 𝓝 (la, G), ∀ j i k l, l ≠ i → 0 < D.rn j i (D.ht (b x) j) k ^ 2 - 2 * (D.par j l (D.ht (b x) j)).1 * D.rn j i (D.ht (b x) j) k + Dk D.R (D.z0 j) (D.ht (b x) j) (D.s0 j) (D.par j l (D.ht (b x) j)) (plc k) :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l => by
      by_cases q : l = i
      · exact Eventually.of_forall fun _ h => absurd q h
      · have c := (((crn j i k).pow 2).sub ((continuousAt_const (y := (2 : ℝ))).mul (continuous_fst.continuousAt.comp (cpar j l)) |>.mul (crn j i k))).add (cDk j l (plc k))
        exact (c.eventually (lt_mem_nhds (own j i k l q))).mono fun _ h _ => h
  filter_upwards [e9, e10, e1, e2, e3, cH.eventually (Rim_near hf W.rim)] with x h1 h2 h3 h4 h5 h6
  have hbx : BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 = b x := by rw [hb]
  rw [hbx]
  exact rim_box_of D hf hR HE k1 k2 h6 hx hz hs0 (fun j => (h1 j).le) (fun j i => (h2 j i).le) (fun a => ⟨fun k => (h3 a k).le, fun k => (h4 a k).le⟩) h5

end win

section last

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}

/-- The statement of the library (`st_thin_pins`) with (W3) and the bound of `X` in the conclusion. -/
theorem window_pins [Fintype V] [Finite I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N) {inc : V → I → Prop} {F : (I → FV r) → V → FV r}
    {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p) (hp : ∀ i, 0 < p0 i (B.symm (1, 0, 0)))
    (hF : ∀ᶠ m in 𝓝 (fun i => (lamt B c p0 i).1), StarPoly m (F m) inc) (hFc : ∀ᶠ m in 𝓝 (fun i => (lamt B c p0 i).1), ContinuousAt F m) (h1 : ∀ i, (lamt B c p0 i).1.1 0 ≠ 0) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ inc (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          RimAndBox D (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2)) := by
  obtain ⟨b1, b0⟩ := hR.big
  obtain ⟨la0, hla⟩ : ∃ la0, la0 = lamt B c p0 := ⟨_, rfl⟩
  rw [← hla] at hF hFc h1 ⊢
  obtain ⟨H0, H3, HE⟩ := EP_ex r b0.le
  obtain ⟨ε1, e1, hL⟩ := LL_near r
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε1 (min d (1 / 16)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min e1 (lt_min d0 (by norm_num))
  have x1 : ε ≤ ε1 := by rw [hε]; exact min_le_left _ _
  have x2 : ε ≤ d := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have x3 : ε ≤ 1 / 16 := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the numbers ϰ, δ, K_0, γ
  obtain ⟨ka, k0, h⟩ := rat_small (start_all (s := fun i => (la0 i).2) hF.self_of_nhds h1 ε0)
  obtain ⟨δ, δ0, h⟩ := rat_small h
  obtain ⟨Kc, hK⟩ := eventually_atTop.1 h
  obtain ⟨n1, hn1⟩ := exists_nat_ge (max Kc 1)
  have h := hK (n1 : ℝ) ((le_max_left _ _).trans hn1)
  have K1 : (1 : ℝ) ≤ n1 := (le_max_right _ _).trans hn1
  have kr : (ka : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
  have δr : (δ : ℝ) ≠ 0 := by exact_mod_cast δ0.ne'
  obtain ⟨_, SO0⟩ := h.exists
  have hs : ∀ i, 0 < (n1 : ℝ) + (la0 i).2 := fun i => (SO0.seg i).1
  obtain ⟨γ, γ0, SO, OC⟩ := rat_small (h.and (onecut_near (F := F) (la := la0) kr δr hF hs))
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = G0 (ka : ℝ) δ n1 γ inc (F fun i => (la0 i).1) la0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = BB (ka : ℝ) δ n1 (F fun i => (la0 i).1) la0 G1 := ⟨_, rfl⟩
  have SO : StartOK ε ka δ n1 γ inc (fun i => (la0 i).1) (fun i => (la0 i).2) (F fun i => (la0 i).1) b := by rw [hb, hG1]; exact SO
  -- the pins
  obtain ⟨n, x0, z0, s0, n2, nN, int, LI, P⟩ := pins_all SO hN
  have hZ : ∀ a, |LL (b a.1) (x0 a) (z0 a) (fun l => (s0 a l : ℝ)) - 1| < 1 / 16 := fun a =>
    hL _ _ _ _ (fun k => ((SO.close a.1).1 k).trans_le x1) (fun k => ((SO.close a.1).2 k).trans_le x1) ((P.cl a).1.trans_le x1) ((P.cl a).2.1.trans_le x1) fun l => ((P.cl a).2.2 l).trans_le x1
  have pn : ∀ a, PinNear ρ (z0 a) (LL (b a.1) (x0 a) (z0 a) fun l => (s0 a l : ℝ)) fun l => (s0 a l : ℝ) := fun a =>
    ⟨by rw [← hd]; exact (P.cl a).2.1.le.trans x2, (hZ a).le, fun l => ((P.cl a).2.2 l).le.trans x3⟩
  choose ξ i1 i2 i3 i4 i5 i6 using fun a => rim_numbers hR iR (pn a)
  refine ⟨H0, n, ka, δ, n1, γ, x0, z0, s0, ξ, k0, δ0, ?_, γ0, n2, nN, int, LI, ?_⟩
  · have : (1 : ℚ) ≤ n1 := by exact_mod_cast K1
    linarith
  let D0 : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)) := ⟨ka, δ, n1, 1, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩
  have ern : ∀ j i k, D0.rn j i (D0.ht b j) k = zr R (z0 j) (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) (fun l => (s0 j l : ℝ)) (pX R (z0 j) (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) (fun l => (s0 j l : ℝ)) fun k => (ξ j i k : ℝ)) k := fun j i k => by
    rcases k with _ | k
    · exact ((i5 j i).2).symm
    · exact ((i5 j i).1 k).symm
  have X : XiOK D0 ρ (D0.ht b) := ⟨i1, i2, fun j i k => by rw [ern]; exact i3 j i k, fun j i k i' k' e => i4 j i k i' k' (by rw [ern, ern] at e; exact e)⟩
  have own : ∀ j i k l, l ≠ i → 0 < D0.rn j i (D0.ht b j) k ^ 2 - 2 * (D0.par j l (D0.ht b j)).1 * D0.rn j i (D0.ht b j) k + Dk R (z0 j) (D0.ht b j) (fun l => (s0 j l : ℝ)) (D0.par j l (D0.ht b j)) (plc k) := fun j i k l hl => by
    rw [ern]; exact i6 j i k l hl
  have x4 : ε ≤ 1 / (8 * ((r : ℝ) + 3)) := x2.trans (by
    rw [hd]; have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg r0 b0.le, mul_nonneg (mul_nonneg r0 r0) b0.le]))
  have hla' : (fun i => ((la0 i).1, (la0 i).2)) = la0 := rfl
  filter_upwards [win_start D0 n2 H3 HE x3 SO P hZ X] with K hK D hD
  obtain ⟨hf, k1, k2, W⟩ := hK
  have eD : D = D0.wK K := by rw [hD]; show _ = LD.mk _ _ _ _ _ _ _ _ _ _ _ _; simp [D0]
  subst eD
  refine ⟨hf, ?_⟩
  have cl : ContinuousAt (lamt B c) p0 := lamt_cont B hc.self_of_nhds hp
  have cl2 : ContinuousAt (fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => (lamt B c y.1, y.2)) (p0, G1) :=
    (ContinuousAt.comp (g := lamt B c) (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => y.1) cl continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have cm : ContinuousAt (fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => fun i => (lamt B c y.1 i).1) (p0, G1) :=
    continuousAt_pi.2 fun i => continuous_fst.continuousAt.comp (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => lamt B c y.1 i) (continuousAt_pi.1 (ContinuousAt.comp (g := lamt B c) (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => y.1) cl continuous_fst.continuousAt) i)
  unfold ContinuousAt at cl2 cm
  beta_reduce at cl2 cm
  dsimp only at cl2 cm
  rw [← hla] at cl2 cm
  have hZ2 : ∀ j, |LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)| < 2 := fun j => by have := abs_lt.1 (hZ j); rw [abs_lt]; constructor <;> linarith
  have X2 : ∀ j i, ‖D0.par j i (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) - PaperM.p0 ρ (z0 j) i‖ < 1 / 2 := fun j i => (i2 j i).trans (by norm_num)
  have a1 := cl2.eventually (win_open (D0.wK K) hf HE k1 k2 (la := la0) (G := G1) hFc.self_of_nhds hs (by rw [hb] at W; exact W) (fun j => by
      have := abs_lt.1 (P.cl j).1; show |(x0 j : ℝ)| ≤ 2; linarith) (fun j => (P.cl j).2.1.le.trans (x3.trans (by norm_num)))
    (fun j => by have h := hZ2 j; rw [hb] at h; exact h) fun j i => by have h := X2 j i; rw [hb] at h; exact h)
  have a8 := cl2.eventually (rim_box_open (D0.wK K) hf hR HE k1 k2 (la := la0) (G := G1) hFc.self_of_nhds hs (by rw [hb] at W; exact W) (fun j => by
      have := abs_lt.1 (P.cl j).1; show |(x0 j : ℝ)| ≤ 2; linarith) (fun j => (P.cl j).2.1.le.trans (x3.trans (by norm_num)))
    (fun j l => by have := abs_lt.1 ((P.cl j).2.2 l); show |(s0 j l : ℝ)| ≤ 1; rw [abs_le]; constructor <;> linarith)
    (fun j => by have h := hZ2 j; rw [hb] at h; exact h) (fun j i => by have h := X2 j i; rw [hb] at h; exact h)
    (fun a => by have h := SO.close a; rw [hb] at h; exact ⟨fun k => (h.1 k).trans_le x4, fun k => (h.2 k).trans_le x4⟩) fun j i k l hl => by have h := own j i k l hl; rw [hb] at h; exact h)
  have a2 := cl2.eventually (hG1 ▸ OC)
  have a3 := cm.eventually hF.eventually_nhds
  have a4 := cm.eventually hFc
  have a5 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ∀ i, 0 < (n1 : ℝ) + (lamt B c y.1 i).2 := cl2.eventually (eventually_all.2 fun i =>
    (by fun_prop : Continuous fun x : (I → FV r × ℝ) × (I → FF r) => (n1 : ℝ) + (x.1 i).2).continuousAt.eventually (lt_mem_nhds (hs i)))
  have a6 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ∀ i, 0 < y.1 i (B.symm (1, 0, 0)) := eventually_all.2 fun i =>
    (((ContinuousLinearMap.apply ℝ ℝ (B.symm (1, 0, 0))).continuous.comp ((continuous_apply i).comp continuous_fst)).continuousAt).eventually (lt_mem_nhds (hp i))
  have a7 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ContinuousAt c y.1 := continuous_fst.continuousAt.eventually hc
  rw [show G0 (ka : ℝ) δ ((n1 : ℚ) : ℝ) γ inc (F fun i => (la0 i).1) la0 = G1 by rw [hG1]; push_cast; rfl]
  filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8] with y y1 y2 y3 y4 y5 y6 y7 y8 hG
  refine ⟨y1, y8, fun mat => ?_⟩
  refine st_thin B (D0.wK K) hf kr δr (fun a => ⟨(a, 0), rfl⟩) y7 y6 y3 y4 y5 hG y1 (fun ψ h0 hψ i k hi hk' => ?_) mat
  obtain ⟨l, _, _, _, _, _, l0, e, -⟩ := PaperM.st_points (D0.wK K) (by show 1 ≤ n; omega) (by show 1 ≤ H0; omega) _ h0 fun k => hψ (.inl k)
  exact y2 hG ψ (by rw [e, LinearMap.smul_apply, ev_one]; simpa using l0) (fun ν => hψ (.inr (.inl ν))) i k hi hk'

/-- **(W1) to (W4)**: the statement of Step A.p with all conditions of the window in its conclusion. -/
theorem window_conditions [Fintype V] [Fintype I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N)
    {h0 : E →L[ℝ] ℝ} {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p)
    (S : IsStar (h0 : E →ₗ[ℝ] ℝ) fun i => ((p0 i + c p0 i • h0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (hB : Frame B h0 fun i => p0 i + c p0 i • h0)
    {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (lamt B c p0 i).1) F) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ (onf (fun i => (lamt B c p0 i).1) (F fun i => (lamt B c p0 i).1)) (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          RimAndBox D (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2)) := by
  have hz := hB.hz
  have Sc : StarCoord (fun i => (lamt B c p0 i).1) fun i => (lamt B c p0 i).2 := by
    have := hB.coord S; rw [hz] at this; exact this
  have P := vtx_poly Sc H
  refine window_pins B hR iR hN hc (fun i => ?_) (P.mono fun _ h => h.1) (P.mono fun _ h => h.2) Sc.m1
  have h := hB.inn i
  have e : h0 (B.symm (1, 0, 0)) = 0 := by rw [hB.hB]; simp
  rw [_root_.add_apply, _root_.smul_apply, e, smul_zero, add_zero] at h
  exact h

end last

end MarkedFacets.Remarks
