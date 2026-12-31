/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.NoetherNormalization
public import Library.MarkedFacetSteps.RootFunctions
public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Step 8.d (st:sahom) of the paper: "There are a compact semialgebraic set S₀ ⊂ S and a semialgebraic retraction by deformation of S to S₀". The paper cites Bochnak, Coste and Roy, Real Algebraic Geometry (Springer 1998), Corollary 9.3.7, for it. The proof here is another one. It uses no triangulation and no theorem of that book.

=== HAND PROOF
Claim (`deform`). For each n and each finite family of semialgebraic sets A_j ⊂ ℝⁿ there is a continuous semialgebraic R : ℝ × ℝⁿ → ℝⁿ with R_0 = id, R_t(A_j) ⊂ A_j for all t and j, and R_1(ℝⁿ) bounded. Induction on n; n = 0 is clear.

(1) Preparation. Let F be the product of all polynomials ≠ 0 that occur in the A_j. The substitution x_i ↦ x_i + x_0^(r_i), i ≥ 1, of the normalization theorem of Noether makes the leading coefficient of F in x_0 a constant. It is a polynomial homeomorphism θ of ℝⁿ⁺¹ with a polynomial inverse, and such a map keeps bounded sets bounded. So replace A_j by θ⁻¹(A_j), and at the end R_t by θ R_t θ⁻¹. Write the points as (y, x) with y = x_0. Now F has the factor a constant times a monic polynomial in y. Let Q be y times this monic polynomial. Between two neighbouring zeros of Q(x, ·) no polynomial of the family has a zero, so each A_j is constant there.

(2) Root functions (`nodes` in `RootFunctions.lean`). There are continuous semialgebraic functions g_0 ≤ … ≤ g_N on ℝⁿ such that all zeros of Q(x, ·) are among the g_i(x).

(3) The base. The position of y over x is the list of the signs of y - g_i(x). For each j and each position s let B_(j,s) be the set of the x for which some y with the position s has (y, x) ∈ A_j. By (1) then all y with this position have (y, x) ∈ A_j (`same`). Apply the induction to the finite family of the B_(j,s) and the sets {g_i = g_(i+1)} and {g_i < g_(i+1)}. This gives a deformation r of ℝⁿ.

(4) The fibre. Let x' = r_t(x). By (3) g_i(x) = g_(i+1)(x) if and only if g_i(x') = g_(i+1)(x'). So there is an increasing map G of ℝ that is linear between the g_i(x), takes g_i(x) to g_i(x') for all i, and has slope 1 outside (`G`, `G_strict`, `G_node`); for x' = x it is the identity (`G_id`). Let y' = G(y), let M(x') = 1 + Σ|g_i(x')|, and let y'' = (1 - t) y' + t max(-M(x'), min(M(x'), y')). Put R_t(y, x) = (y'', x').

(5) R is continuous. G is a sum of parts, one for each i: b' - b times (min(y, a') - min(y, a)) / (a' - a), with a = g_i(x), a' = g_(i+1)(x), b = g_i(x'), b' = g_(i+1)(x'). Where a ≠ a' this is continuous. Where a = a' also b = b', the part is 0, and near this place its absolute value is at most |b' - b| (`ph_cont`). R is semialgebraic by its definition. R_0 = id because G is the identity for x' = x.

(6) R_t keeps A_j. G keeps the position, because it increases and takes nodes to nodes. The change from y' to y'' keeps the position over x', because all |g_i(x')| < M(x') (`clamp_pos`). Let (y, x) ∈ A_j and let s be the position of y. Then x ∈ B_(j,s), so x' ∈ B_(j,s), so (y'', x') ∈ A_j by (3).

(7) R_1 is bounded. x' = r_1(x) is in a bounded set, M is bounded on its closure, and |y''| ≤ M(x').

`closed_deformation`. Apply the claim to the family {S}. Let q be a rational number above the bound of R_1, and S₀ = {x ∈ S : |x_i| ≤ q for all i}. S is closed, so S₀ is compact, and R_1(S) ⊂ S₀.

=== FIDELITY
`closed_deformation`: S is a closed set in ℝⁿ that is semialgebraic with real algebraic coefficients (`SAlg`). There are a semialgebraic set S₀ and a map R with `Defo S S₀ R`: S₀ ⊂ S is compact, and R : [0,1] × S → S has continuous semialgebraic coordinates (`CsG S`), R_0 = id and R_1(S) ⊂ S₀.
WEAKER than the cited corollary at one point: it does not say that the points of S₀ stay fixed. Step 8.d does not need it. S empty is included. No hypothesis beyond the statement and no cited theorem.
Second reading of `deform`: the sets A_j are any finite family, they need not be closed, and `Dn` is "semialgebraic with real algebraic coefficients". R is defined for every real t; only 0 ≤ t ≤ 1 is used.
-/

/-! # Marked facet steps: bounded deformation -/

open Filter Topology

set_option linter.unusedSectionVars false

namespace PL.M5.Bd

open PT4.Jc

/-! ## The piecewise linear map that takes one list of nodes to another -/

/-- the part of the map between two nodes -/
noncomputable def ph (a a' b b' y : ℝ) : ℝ := (b' - b) * ((min y a' - min y a) / (a' - a))

/-- the map with the nodes a₀ ≤ … ≤ a_N, their images b₀ ≤ … ≤ b_N, and slope 1 outside -/
noncomputable def G (N : ℕ) (a b : ℕ → ℝ) (y : ℝ) : ℝ := min y (a 0) - a 0 + b 0 + ∑ i ∈ Finset.range N, ph (a i) (a (i + 1)) (b i) (b (i + 1)) y + (y - min y (a N))

variable {N : ℕ} {a b : ℕ → ℝ}

theorem ph_mono {a a' b b' : ℝ} (h : a ≤ a') (h' : b ≤ b') : Monotone (ph a a' b b') := fun y z hz => by
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sub_nonneg.2 h)) (sub_nonneg.2 h')
  rcases le_total y a with q | q
  · rw [min_eq_left q, min_eq_left (q.trans h)]
    have : min z a ≤ min z a' := min_le_min_left z h
    linarith
  · rw [min_eq_right q, min_eq_right (q.trans hz)]
    have := min_le_min_right a' hz; linarith

theorem G_strict (ha : Monotone a) (hb : Monotone b) (e : ∀ i < N, b i = b (i + 1) → a i = a (i + 1)) : StrictMono (G N a b) := fun y z hz => by
  have m1 : min y (a 0) ≤ min z (a 0) := min_le_min_right _ hz.le
  have m2 : ∀ i ∈ Finset.range N, ph (a i) (a (i + 1)) (b i) (b (i + 1)) y ≤ ph (a i) (a (i + 1)) (b i) (b (i + 1)) z := fun i _ => ph_mono (ha (Nat.le_succ i)) (hb (Nat.le_succ i)) hz.le
  have m3 : y - min y (a N) ≤ z - min z (a N) := by
    rcases le_total y (a N) with q | q
    · rw [min_eq_left q]; linarith [min_le_left z (a N)]
    · rw [min_eq_right q, min_eq_right (q.trans hz.le)]; linarith
  have m2' := Finset.sum_le_sum m2
  unfold G
  rcases lt_or_ge y (a 0) with q | q
  · have : min y (a 0) < min z (a 0) := by rw [min_eq_left q.le]; exact lt_min hz q
    linarith
  rcases lt_or_ge y (a N) with q' | q'
  · obtain ⟨i, hi, q1, q2⟩ := seq_between (s := a) q q'
    have : ph (a i) (a (i + 1)) (b i) (b (i + 1)) y < ph (a i) (a (i + 1)) (b i) (b (i + 1)) z := by
      have a0 : a i < a (i + 1) := q1.trans_lt q2
      have b0 : b i < b (i + 1) := (hb (Nat.le_succ i)).lt_of_ne fun h => a0.ne (e i hi h)
      refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ (sub_pos.2 a0)) (sub_pos.2 b0)
      rw [min_eq_right q1, min_eq_right (q1.trans hz.le), min_eq_left q2.le]
      exact sub_lt_sub_right (lt_min hz q2) _
    have := Finset.sum_lt_sum m2 ⟨i, Finset.mem_range.2 hi, this⟩
    linarith
  · have : y - min y (a N) < z - min z (a N) := by rw [min_eq_right q', min_eq_right (q'.trans hz.le)]; linarith
    linarith

theorem G_node (ha : Monotone a) (e : ∀ i < N, a i = a (i + 1) → b i = b (i + 1)) {n : ℕ} (hn : n ≤ N) : G N a b (a n) = b n := by
  have p : ∀ i ∈ Finset.range N, ph (a i) (a (i + 1)) (b i) (b (i + 1)) (a n) = b (min (i + 1) n) - b (min i n) := fun i hi => by
    unfold ph
    rcases le_or_gt n i with q | q
    · rw [min_eq_left (ha q), min_eq_left (ha (q.trans (Nat.le_succ i))), min_eq_right q, min_eq_right (q.trans (Nat.le_succ i)), sub_self, zero_div, mul_zero, sub_self]
    · rw [min_eq_right (ha q.le), min_eq_right (ha (Nat.succ_le_of_lt q)), min_eq_left q.le, min_eq_left (Nat.succ_le_of_lt q)]
      by_cases r : a i = a (i + 1)
      · rw [e i (Finset.mem_range.1 hi) r]; ring
      · rw [div_self (sub_ne_zero.2 (Ne.symm r)), mul_one]
  unfold G
  rw [Finset.sum_congr rfl p, Finset.sum_range_sub (fun i => b (min i n)), min_eq_right (ha (Nat.zero_le n)), min_eq_left (ha hn), min_eq_right hn, Nat.zero_min]
  ring

theorem G_id (y : ℝ) : G N a a y = y := by
  have p : ∀ i ∈ Finset.range N, ph (a i) (a (i + 1)) (a i) (a (i + 1)) y = min y (a (i + 1)) - min y (a i) := fun i _ => by
    unfold ph
    by_cases r : a i = a (i + 1)
    · rw [r]; ring
    · exact mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm r))
  unfold G
  rw [Finset.sum_congr rfl p, Finset.sum_range_sub (fun i => min y (a i))]
  ring

/-- the part between two nodes is continuous in all data, also where the two nodes meet, if their images meet there -/
theorem ph_cont {Z : Type*} [TopologicalSpace Z] {a a' b b' y : Z → ℝ} (ha : Continuous a) (ha' : Continuous a') (hb : Continuous b) (hb' : Continuous b') (hy : Continuous y)
    (h : ∀ z, a z ≤ a' z) (e : ∀ z, a z = a' z → b z = b' z) : Continuous fun z => ph (a z) (a' z) (b z) (b' z) (y z) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  by_cases q : a z0 = a' z0
  · have v : ph (a z0) (a' z0) (b z0) (b' z0) (y z0) = 0 := by unfold ph; rw [e z0 q, sub_self, zero_mul]
    have t : Tendsto (fun z => |b' z - b z|) (𝓝 z0) (𝓝 0) := by
      have h1 : |b' z0 - b z0| = 0 := by rw [e z0 q, sub_self, abs_zero]
      rw [← h1]; exact ((hb'.sub hb).abs).tendsto z0
    show Tendsto _ _ (𝓝 (ph (a z0) (a' z0) (b z0) (b' z0) (y z0))); rw [v]
    refine squeeze_zero_norm (fun z => ?_) t
    unfold ph
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have n0 : 0 ≤ min (y z) (a' z) - min (y z) (a z) := sub_nonneg.2 (min_le_min_left _ (h z))
    have n1 : min (y z) (a' z) - min (y z) (a z) ≤ a' z - a z := by
      rcases le_total (y z) (a z) with q | q
      · rw [min_eq_left q, min_eq_left (q.trans (h z)), sub_self]; exact sub_nonneg.2 (h z)
      · rw [min_eq_right q]; linarith [min_le_right (y z) (a' z)]
    rw [abs_of_nonneg (div_nonneg n0 (sub_nonneg.2 (h z)))]
    exact div_le_one_of_le₀ n1 (sub_nonneg.2 (h z))
  · exact (hb'.sub hb).continuousAt.mul (((hy.min ha').sub (hy.min ha)).continuousAt.div (ha'.sub ha).continuousAt (sub_ne_zero.2 (Ne.symm q)))

/-- pushing into an interval that has the nodes in its interior changes no position -/
theorem clamp_pos {y g M t : ℝ} (hg : |g| < M) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (y < g → (1 - t) * y + t * max (-M) (min M y) < g) ∧ (g < y → g < (1 - t) * y + t * max (-M) (min M y)) ∧ (y = g → (1 - t) * y + t * max (-M) (min M y) = g) := by
  obtain ⟨g1, g2⟩ := abs_lt.1 hg
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : max (-M) (min M y) < g := max_lt g1 ((min_le_right _ _).trans_lt h)
    rcases t0.eq_or_lt with rfl | q <;> nlinarith
  · have : g < max (-M) (min M y) := (lt_min g2 h).trans_le (le_max_right _ _)
    rcases t0.eq_or_lt with rfl | q <;> nlinarith
  · rw [h, min_eq_right g2.le, max_eq_right g1.le]; ring

/-! ## Deformations that keep a finite family of sets -/

/-- a continuous definable deformation of the space that starts at the identity, keeps each set of the family at each time, and ends in a bounded set -/
structure Def {n : ℕ} {J : Type} (A : J → Set (Fin n → ℝ)) (R : ℝ → (Fin n → ℝ) → Fin n → ℝ) : Prop where
  cont : Continuous fun z : ℝ × (Fin n → ℝ) => R z.1 z.2
  df : ∀ i, DF fun z : Fin n ⊕ Unit → ℝ => R (z (.inr ())) (fun a => z (.inl a)) i
  zero : ∀ x, R 0 x = x
  mem : ∀ t x j, x ∈ A j → R t x ∈ A j
  bdd : ∃ M : ℝ, ∀ x i, |R 1 x i| ≤ M

/-- **One more coordinate.** If each set of the family is constant between the zeros of a family of monic polynomials in the first coordinate, then a deformation exists, if deformations exist for each finite family in the other coordinates. -/
theorem step {n : ℕ} (ih : ∀ (J : Type) [Finite J] (A : J → Set (Fin n → ℝ)), (∀ j, Dn fun x => x ∈ A j) → ∃ R, Def A R) {J : Type} [Finite J] {A : J → Set (Fin (n + 1) → ℝ)} (hA : ∀ j, Dn fun x => x ∈ A j)
    {Q : (Fin n → ℝ) → Polynomial ℝ} {N : ℕ} (hQ : Fam Q (N + 1))
    (hc : ∀ j x y z, y ≤ z → (∀ w, y ≤ w → w ≤ z → (Q x).eval w ≠ 0) → ((Fin.cons y x : Fin (n + 1) → ℝ) ∈ A j ↔ (Fin.cons z x : Fin (n + 1) → ℝ) ∈ A j)) : ∃ R, Def A R := by
  obtain ⟨g, g1, g2, g3, g4⟩ := nodes (N + 1) hQ
  -- the position of a point of the fibre
  let P : (Fin n → ℝ) → ℝ → (Fin (N + 1) → Bool) → (Fin (N + 1) → Bool) → Prop := fun x y s s' => ∀ i : Fin (N + 1), (y < g i x ↔ s i = true) ∧ (g i x < y ↔ s' i = true)
  have same : ∀ j x y z, (∀ i ≤ N, (y < g i x ↔ z < g i x) ∧ (g i x < y ↔ g i x < z)) → ((Fin.cons y x : Fin (n + 1) → ℝ) ∈ A j ↔ (Fin.cons z x : Fin (n + 1) → ℝ) ∈ A j) := by
    have main : ∀ j x y z, y ≤ z → (∀ i ≤ N, (y < g i x ↔ z < g i x) ∧ (g i x < y ↔ g i x < z)) → ((Fin.cons y x : Fin (n + 1) → ℝ) ∈ A j ↔ (Fin.cons z x : Fin (n + 1) → ℝ) ∈ A j) := fun j x y z le h => by
      rcases le.eq_or_lt with rfl | lt
      · rfl
      refine hc j x y z le fun w w1 w2 h0 => ?_
      obtain ⟨i, hi, q⟩ := g4 x w h0
      have := h i (Nat.lt_succ_iff.1 hi)
      rw [q] at this
      rcases w1.eq_or_lt with rfl | w1
      · exact lt_irrefl _ (this.2.2 lt)
      · exact (this.1.1 w1).not_ge w2
    intro j x y z h
    rcases le_total y z with q | q
    · exact main j x y z q h
    · exact (main j x z y q fun i hi => ⟨(h i hi).1.symm, (h i hi).2.symm⟩).symm
  -- the family in the other coordinates
  let B : (J × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool)) ⊕ (Fin N ⊕ Fin N) → Set (Fin n → ℝ) := fun u => match u with
    | .inl (j, s, s') => {x | ∃ y : Unit → ℝ, P x (y ()) s s' ∧ (Fin.cons (y ()) x : Fin (n + 1) → ℝ) ∈ A j}
    | .inr (.inl i) => {x | g i x = g (i + 1) x}
    | .inr (.inr i) => {x | g i x < g (i + 1) x}
  have hB : ∀ u, Dn fun x => x ∈ B u := by
    rintro (⟨j, s, s'⟩ | i | i)
    · have w : DF fun z : Fin n ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
      have gi : ∀ i, DF fun z : Fin n ⊕ Unit → ℝ => g i fun a => z (.inl a) := fun i => (g2 i).sub' Sum.inl
      have iff : ∀ {p : (Fin n ⊕ Unit → ℝ) → Prop} (q : Prop), Dn p → Dn fun z => p z ↔ q := fun q h => ((h.imp (Dn.triv q)).and ((Dn.triv q).imp h)).congr fun z => iff_iff_implies_and_implies
      refine Dn.ex (P := fun z : Fin n ⊕ Unit → ℝ => (∀ i : Fin (N + 1), (z (.inr ()) < g i (fun a => z (.inl a)) ↔ s i = true) ∧ (g i (fun a => z (.inl a)) < z (.inr ()) ↔ s' i = true)) ∧ (Fin.cons (z (.inr ())) (fun a => z (.inl a)) : Fin (n + 1) → ℝ) ∈ A j) ?_
      refine (Dn.fin fun i : Fin (N + 1) => (iff _ (Dn.lt w (gi i))).and (iff _ (Dn.lt (gi i) w))).and ?_
      have := Dn.comp (hA j) (f := fun i (z : Fin n ⊕ Unit → ℝ) => (Fin.cons (z (.inr ())) (fun a => z (.inl a)) : Fin (n + 1) → ℝ) i) fun i => by
        refine Fin.cases ?_ (fun a => ?_) i
        · exact w
        · exact DF.crd (k := Fin n ⊕ Unit) (.inl a)
      exact this
    · exact Dn.eq (g2 i) (g2 (i + 1))
    · exact Dn.lt (g2 i) (g2 (i + 1))
  obtain ⟨R, r⟩ := ih _ B hB
  -- the bound for the nodes
  let M : (Fin n → ℝ) → ℝ := fun x => 1 + ∑ i ∈ Finset.range (N + 1), |g i x|
  have Mc : Continuous M := continuous_const.add (continuous_finsetSum _ fun i _ => (g1 i).abs)
  have Md : DF M := by
    have := (DF.rat (k := Fin n) 1).add (DF.sum (Finset.range (N + 1)) fun i => (g2 i).abs)
    rwa [Rat.cast_one] at this
  have Mg : ∀ x, ∀ i ≤ N, |g i x| < M x := fun x i hi => by
    have := Finset.single_le_sum (f := fun i => |g i x|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    show _ < 1 + _; linarith
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have τ0 : ∀ t, 0 ≤ τ t := fun t => le_max_left _ _
  have τ1 : ∀ t, τ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  let Y : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t v => G N (fun i => g i (Fin.tail v)) (fun i => g i (R t (Fin.tail v))) (v 0)
  let T : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun t v => Fin.cons ((1 - τ t) * Y t v + τ t * max (-M (R t (Fin.tail v))) (min (M (R t (Fin.tail v))) (Y t v))) (R t (Fin.tail v))
  have eq1 : ∀ t x, ∀ i < N, g i x = g (i + 1) x → g i (R t x) = g (i + 1) (R t x) := fun t x i hi h => r.mem t x (.inr (.inl ⟨i, hi⟩)) h
  have eq2 : ∀ t x, ∀ i < N, g i (R t x) = g (i + 1) (R t x) → g i x = g (i + 1) x := fun t x i hi h => by
    by_contra q
    have := r.mem t x (.inr (.inr ⟨i, hi⟩)) (lt_of_le_of_ne (g3 x (Nat.le_succ i)) q)
    exact (show g i (R t x) < g (i + 1) (R t x) from this).ne h
  have tc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => Fin.tail z.2 := continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  have Rc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => R z.1 (Fin.tail z.2) := r.cont.comp (continuous_fst.prodMk tc)
  have yc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => z.2 0 := (continuous_apply 0).comp continuous_snd
  have Yc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => Y z.1 z.2 :=
    ((((yc.min ((g1 0).comp tc)).sub ((g1 0).comp tc)).add ((g1 0).comp Rc)).add (continuous_finsetSum _ fun i hi =>
      ph_cont ((g1 i).comp tc) ((g1 (i + 1)).comp tc) ((g1 i).comp Rc) ((g1 (i + 1)).comp Rc) yc (fun z => g3 _ (Nat.le_succ i)) fun z => eq1 _ _ i (Finset.mem_range.1 hi))).add (yc.sub (yc.min ((g1 N).comp tc)))
  have τc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => τ z.1 := continuous_const.max (continuous_const.min continuous_fst)
  refine ⟨T, ⟨?_, ?_, fun v => ?_, fun t v j hv => ?_, ?_⟩⟩
  · refine continuous_pi fun i => Fin.cases ?_ (fun a => ?_) i
    · exact ((continuous_const.sub τc).mul Yc).add (τc.mul ((Mc.comp Rc).neg.max ((Mc.comp Rc).min Yc)))
    · exact (continuous_apply a).comp Rc
  · have y0 : DF fun z : Fin (n + 1) ⊕ Unit → ℝ => z (.inl 0) := DF.crd _
    have t0 : DF fun z : Fin (n + 1) ⊕ Unit → ℝ => τ (z (.inr ())) := by
      have := (DF.rat (k := Fin (n + 1) ⊕ Unit) 0).max ((DF.rat 1).min (DF.crd (Sum.inr ())))
      simpa using this
    have a1 : ∀ i, DF fun z : Fin (n + 1) ⊕ Unit → ℝ => g i (Fin.tail fun a => z (.inl a)) := fun i => (g2 i).sub' (j := Fin (n + 1) ⊕ Unit) fun a : Fin n => Sum.inl a.succ
    have r1 : ∀ i, DF fun z : Fin (n + 1) ⊕ Unit → ℝ => R (z (.inr ())) (Fin.tail fun a => z (.inl a)) i := fun i => (r.df i).sub' (Sum.elim (fun a : Fin n => Sum.inl a.succ) Sum.inr)
    have b1 : ∀ i, DF fun z : Fin (n + 1) ⊕ Unit → ℝ => g i (R (z (.inr ())) (Fin.tail fun a => z (.inl a))) := fun i => DF.comp (g2 i) r1
    have m1 : DF fun z : Fin (n + 1) ⊕ Unit → ℝ => M (R (z (.inr ())) (Fin.tail fun a => z (.inl a))) := DF.comp Md r1
    have Yd : DF fun z : Fin (n + 1) ⊕ Unit → ℝ => Y (z (.inr ())) fun a => z (.inl a) :=
      ((((y0.min (a1 0)).sub (a1 0)).add (b1 0)).add (DF.sum _ fun i => ((b1 (i + 1)).sub (b1 i)).mul (((y0.min (a1 (i + 1))).sub (y0.min (a1 i))).mul ((a1 (i + 1)).sub (a1 i)).inv))).add (y0.sub (y0.min (a1 N)))
    refine fun i => Fin.cases ?_ (fun a => ?_) i
    · have one := DF.rat (k := Fin (n + 1) ⊕ Unit) 1
      have zero := DF.rat (k := Fin (n + 1) ⊕ Unit) 0
      have := ((one.sub t0).mul Yd).add (t0.mul ((zero.sub m1).max (m1.min Yd)))
      simp only [Rat.cast_one, Rat.cast_zero, zero_sub] at this
      exact this
    · exact r1 a
  · have t0 : τ 0 = 0 := by show max 0 (min 1 (0 : ℝ)) = 0; simp
    have : Y 0 v = v 0 := by show G _ _ _ _ = _; simp only [r.zero]; exact G_id _
    show (Fin.cons _ _ : Fin (n + 1) → ℝ) = v
    rw [t0, this, r.zero, sub_zero, one_mul, zero_mul, add_zero]
    exact Fin.cons_self_tail v
  · -- the sets are kept
    set x := Fin.tail v with hx
    have hv : (Fin.cons (v 0) x : Fin (n + 1) → ℝ) ∈ A j := by rw [hx, Fin.cons_self_tail]; exact hv
    classical
    let s : Fin (N + 1) → Bool := fun i => decide (v 0 < g i x)
    let s' : Fin (N + 1) → Bool := fun i => decide (g i x < v 0)
    obtain ⟨y, hy, hy'⟩ := r.mem t x (.inl (j, s, s')) ⟨fun _ => v 0, fun i => ⟨by simp [s], by simp [s']⟩, hv⟩
    refine (same j (R t x) (y ()) _ fun i hi => ?_).1 hy'
    have st := G_strict (N := N) (a := fun i => g i x) (b := fun i => g i (R t x)) (g3 x) (g3 _) (eq2 t x)
    have gn : G N (fun i => g i x) (fun i => g i (R t x)) (g i x) = g i (R t x) := G_node (N := N) (a := fun i => g i x) (b := fun i => g i (R t x)) (g3 x) (eq1 t x) hi
    have c1 : v 0 < g i x ↔ Y t v < g i (R t x) := by rw [← gn]; exact st.lt_iff_lt.symm
    have c2 : g i x < v 0 ↔ g i (R t x) < Y t v := by rw [← gn]; exact st.lt_iff_lt.symm
    obtain ⟨k1, k2, k3⟩ := clamp_pos (y := Y t v) (Mg (R t x) i hi) (τ0 t) (τ1 t)
    obtain ⟨h1, h2⟩ := hy ⟨i, Nat.lt_succ_of_le hi⟩
    have h1 : y () < g i (R t x) ↔ Y t v < g i (R t x) := by rw [← c1]; simpa [s] using h1
    have h2 : g i (R t x) < y () ↔ g i (R t x) < Y t v := by rw [← c2]; simpa [s'] using h2
    rw [h1, h2]
    rcases lt_trichotomy (Y t v) (g i (R t x)) with q | q | q
    · exact ⟨iff_of_true q (k1 q), iff_of_false q.not_gt (k1 q).not_gt⟩
    · exact ⟨iff_of_false q.not_lt (k3 q).not_lt, iff_of_false q.not_gt (k3 q).not_gt⟩
    · exact ⟨iff_of_false q.not_gt (k2 q).not_gt, iff_of_true q (k2 q)⟩
  · obtain ⟨m, hm⟩ := r.bdd
    obtain ⟨m', hm'⟩ := (isCompact_Icc (a := fun _ : Fin n => -m) (b := fun _ => m)).exists_bound_of_continuousOn Mc.continuousOn
    have t1 : τ 1 = 1 := by show max 0 (min 1 (1 : ℝ)) = 1; simp
    refine ⟨max m m', fun v i => Fin.cases ?_ (fun a => ?_) i⟩
    · show |(1 - τ 1) * _ + τ 1 * _| ≤ _
      rw [t1, sub_self, zero_mul, zero_add, one_mul]
      set x := R 1 (Fin.tail v)
      have a : M x ≤ m' := (le_abs_self _).trans (hm' x ⟨fun i => (abs_le.1 (hm _ i)).1, fun i => (abs_le.1 (hm _ i)).2⟩)
      have a0 : 0 ≤ M x := (abs_nonneg _).trans (Mg x 0 (Nat.zero_le _)).le
      refine (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans (a.trans (le_max_right _ _))
    · exact (hm _ a).trans (le_max_left _ _)

/-- a polynomial with real algebraic coefficients is a definable function -/
theorem df_ralg {k : Type} (p : MvPolynomial k Ralg) : DF fun y : k → ℝ => MvPolynomial.aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.algHom_C]
    exact DF.con (mem_algebraicClosure_iff.1 a.2)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (DF.crd i)

theorem ralg_cont {k : Type} (p : MvPolynomial k Ralg) : Continuous fun y : k → ℝ => MvPolynomial.aeval y p := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

/-- the value of a polynomial, with the first coordinate as the variable -/
theorem eval_succ {n : ℕ} (p : MvPolynomial (Fin (n + 1)) Ralg) (w : ℝ) (x : Fin n → ℝ) :
    ((MvPolynomial.finSuccEquiv Ralg n p).map (MvPolynomial.aeval x : MvPolynomial (Fin n) Ralg →ₐ[Ralg] ℝ).toRingHom).eval w = MvPolynomial.aeval (Fin.cons w x : Fin (n + 1) → ℝ) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    have : algebraMap Ralg (Polynomial (MvPolynomial (Fin n) Ralg)) a = Polynomial.C (MvPolynomial.C a) := rfl
    rw [this, Polynomial.map_C, Polynomial.eval_C]
    exact MvPolynomial.aeval_C _ _
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]
    congr 1
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X, Fin.cons_zero]
    · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C, Fin.cons_succ]
      exact MvPolynomial.aeval_X _ _

/-- a continuous function without a zero on an interval keeps its sign -/
theorem sign_const {f : ℝ → ℝ} (hf : Continuous f) {y z : ℝ} (h : y ≤ z) (h0 : ∀ w, y ≤ w → w ≤ z → f w ≠ 0) : 0 < f y ↔ 0 < f z := by
  constructor
  · intro a
    by_contra b
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc' h hf.continuousOn ⟨not_lt.1 b, a.le⟩
    exact h0 w hw.1 hw.2 e
  · intro a
    by_contra b
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc h hf.continuousOn ⟨not_lt.1 b, a.le⟩
    exact h0 w hw.1 hw.2 e

/-- **Bounded deformation.** For each finite family of semialgebraic sets in ℝⁿ there is a continuous semialgebraic deformation of ℝⁿ that starts at the identity, keeps each set of the family at each time, and ends in a bounded set. -/
theorem deform : ∀ (n : ℕ) (J : Type) [Finite J] (A : J → Set (Fin n → ℝ)), (∀ j, Dn fun x => x ∈ A j) → ∃ R, Def A R
  | 0, J, _, A, _ => ⟨fun _ x => x, continuous_snd, fun i => i.elim0, fun _ => rfl, fun _ _ _ h => h, 0, fun _ i => i.elim0⟩
  | n + 1, J, _, A, hA => by
    classical
    have := Fintype.ofFinite J
    choose m P Q hPQ using fun j => dn_to (hA j)
    -- all polynomials, and the product F of those that are not 0
    let L : Finset (MvPolynomial (Fin (n + 1)) Ralg) := Finset.univ.biUnion fun j : J => Finset.univ.biUnion fun i : Fin (m j) => P j i ∪ Q j i
    have LP : ∀ j i p, p ∈ P j i ∨ p ∈ Q j i → p ∈ L := fun j i p h => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union.2 h⟩⟩
    let F : MvPolynomial (Fin (n + 1)) Ralg := ∏ p ∈ L.filter (· ≠ 0), p
    have F0 : F ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (Finset.mem_filter.1 hp).2
    -- the change of the variables
    let T := NoetherNormalization.varChange F
    have hu := NoetherNormalization.varChange_leadingCoeff_isUnit F F0
    let θ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v i => MvPolynomial.aeval v (T (MvPolynomial.X i))
    let θ' : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v i => MvPolynomial.aeval v (T.symm (MvPolynomial.X i))
    have hθ : ∀ v p, MvPolynomial.aeval (θ v) p = (MvPolynomial.aeval v (T p) : ℝ) := fun v p => by
      have : (MvPolynomial.aeval (θ v) : MvPolynomial (Fin (n + 1)) Ralg →ₐ[Ralg] ℝ) = (MvPolynomial.aeval v).comp T.toAlgHom := MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
      rw [this]; rfl
    have hθ' : ∀ v p, MvPolynomial.aeval (θ' v) p = (MvPolynomial.aeval v (T.symm p) : ℝ) := fun v p => by
      have : (MvPolynomial.aeval (θ' v) : MvPolynomial (Fin (n + 1)) Ralg →ₐ[Ralg] ℝ) = (MvPolynomial.aeval v).comp T.symm.toAlgHom := MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
      rw [this]; rfl
    have inv : ∀ v, θ (θ' v) = v := fun v => funext fun i => by
      show MvPolynomial.aeval (θ' v) (T (MvPolynomial.X i)) = _
      rw [hθ', AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
    have cθ : Continuous θ := continuous_pi fun i => ralg_cont _
    have cθ' : Continuous θ' := continuous_pi fun i => ralg_cont _
    -- the monic family
    let q := MvPolynomial.finSuccEquiv Ralg n (T F)
    have hq : (hu.unit⁻¹ • q).Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu
    let q1 : Polynomial (MvPolynomial (Fin n) Ralg) := Polynomial.X * (hu.unit⁻¹ • q)
    have m1 : q1.Monic := Polynomial.monic_X.mul hq
    have d1 : q1.natDegree = (hu.unit⁻¹ • q).natDegree + 1 := by
      show (Polynomial.X * (hu.unit⁻¹ • q)).natDegree = _
      rw [Polynomial.monic_X.natDegree_mul hq, Polynomial.natDegree_X, add_comm]
    let ev : (Fin n → ℝ) → MvPolynomial (Fin n) Ralg →+* ℝ := fun x => (MvPolynomial.aeval x : MvPolynomial (Fin n) Ralg →ₐ[Ralg] ℝ).toRingHom
    have hQ : Fam (fun x => q1.map (ev x)) ((hu.unit⁻¹ • q).natDegree + 1) :=
      ⟨fun x => m1.map _, fun x => by rw [m1.natDegree_map, d1], fun i => by simp only [Polynomial.coeff_map]; exact ralg_cont _, fun i => by simp only [Polynomial.coeff_map]; exact df_ralg _⟩
    have root : ∀ x w, (q1.map (ev x)).eval w ≠ 0 → MvPolynomial.aeval (Fin.cons w x : Fin (n + 1) → ℝ) (T F) ≠ (0 : ℝ) := fun x w h h0 => h (by
      have e := eval_succ (T F) w x
      rw [h0] at e
      show ((Polynomial.X * (hu.unit⁻¹ • q)).map (ev x)).eval w = 0
      rw [Units.smul_def, Polynomial.map_mul, Polynomial.map_smul, Polynomial.eval_mul, Polynomial.eval_smul]
      have e : Polynomial.eval w (q.map (ev x)) = 0 := e
      rw [e, smul_zero, mul_zero])
    -- the family after the change
    have hB : ∀ j, Dn fun v => v ∈ {v | θ v ∈ A j} := fun j => Dn.comp (hA j) (f := fun i v => θ v i) fun i => df_ralg _
    obtain ⟨R, r⟩ := step (fun J _ A h => deform n J A h) (A := fun j => {v | θ v ∈ A j}) hB hQ fun j x y z hyz h0 => by
      have sg : ∀ p ∈ L, (MvPolynomial.aeval (θ (Fin.cons y x)) p = (0 : ℝ) ↔ MvPolynomial.aeval (θ (Fin.cons z x)) p = (0 : ℝ)) ∧ ((0 : ℝ) < MvPolynomial.aeval (θ (Fin.cons y x)) p ↔ (0 : ℝ) < MvPolynomial.aeval (θ (Fin.cons z x)) p) := fun p hp => by
        by_cases p0 : p = 0
        · simp [p0]
        have dv : p ∣ F := Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2 ⟨hp, p0⟩)
        have nz : ∀ w, y ≤ w → w ≤ z → MvPolynomial.aeval (θ (Fin.cons w x)) p ≠ (0 : ℝ) := fun w w1 w2 e => by
          obtain ⟨c, hc⟩ := dv
          refine root x w (h0 w w1 w2) ?_
          rw [← hθ, hc, map_mul, e, zero_mul]
        have cc : Continuous fun w : ℝ => (MvPolynomial.aeval (θ (Fin.cons w x)) p : ℝ) := (ralg_cont p).comp (cθ.comp (continuous_pi fun i => Fin.cases continuous_id (fun a => continuous_const) i))
        exact ⟨iff_of_false (nz y le_rfl hyz) (nz z hyz le_rfl), sign_const cc hyz nz⟩
      show θ _ ∈ A j ↔ θ _ ∈ A j
      rw [hPQ j]
      refine exists_congr fun i => and_congr (forall₂_congr fun p hp => (sg p (LP j i p (Or.inl hp))).1) (forall₂_congr fun p hp => (sg p (LP j i p (Or.inr hp))).2)
    refine ⟨fun t x => θ (R t (θ' x)), cθ.comp (r.cont.comp (continuous_fst.prodMk (cθ'.comp continuous_snd))), fun i => ?_, fun x => by rw [r.zero, inv], fun t x j h => r.mem t (θ' x) j (by show θ (θ' x) ∈ A j; rwa [inv]), ?_⟩
    · have a : ∀ a, DF fun z : Fin (n + 1) ⊕ Unit → ℝ => θ' (fun a => z (.inl a)) a := fun a => (df_ralg _).sub' Sum.inl
      have b : ∀ a, DF fun z : Fin (n + 1) ⊕ Unit → ℝ => R (z (.inr ())) (θ' fun a => z (.inl a)) a := fun a' =>
        DF.comp (r.df a') (f := Sum.elim (fun a (z : Fin (n + 1) ⊕ Unit → ℝ) => θ' (fun a => z (Sum.inl a)) a) fun _ z => z (Sum.inr ())) (by rintro (i | i); exacts [a i, DF.crd _])
      exact DF.comp (df_ralg (T (MvPolynomial.X i))) b
    · obtain ⟨M, hM⟩ := r.bdd
      obtain ⟨M', hM'⟩ := (isCompact_Icc (a := fun _ : Fin (n + 1) => -M) (b := fun _ => M)).exists_bound_of_continuousOn cθ.continuousOn
      exact ⟨M', fun x i => (norm_le_pi_norm _ i).trans (hM' _ ⟨fun i => (abs_le.1 (hM _ i)).1, fun i => (abs_le.1 (hM _ i)).2⟩)⟩

end PL.M5.Bd

namespace PL.M5

open PT4.Jc PT4.Jf unitInterval

/-- S0 is a compact part of S, and R is a continuous semialgebraic deformation of S into S0 inside S (it is not asked that the points of S0 stay fixed) -/
structure Defo {n : ℕ} (S S0 : Set (Fin n → ℝ)) (R : I × S → Fin n → ℝ) : Prop where
  sub : S0 ⊆ S
  cpt : IsCompact S0
  sa : ∀ i, (fun z => R z i) ∈ CsG S
  mem : ∀ z, R z ∈ S
  zero : ∀ y : S, R (0, y) = y
  one : ∀ y : S, R (1, y) ∈ S0

/-- **A closed semialgebraic set has a semialgebraic deformation to a compact part.** For a closed semialgebraic set S there are a compact semialgebraic set S₀ in S and a continuous semialgebraic deformation of S into S₀ inside S.
SOURCE. Step 8.d, where the paper cites Bochnak, Coste and Roy, Real Algebraic Geometry, Corollary 9.3.7 with Proposition 5.2.3. HAND PROOF and FIDELITY: at the head of this file. The points of S₀ need not stay fixed. -/
theorem closed_deformation {n : ℕ} {S : Set (Fin n → ℝ)} (cS : IsClosed S) (hS : SAlg S) : ∃ S0 R, SAlg S0 ∧ Defo S S0 R := by
  obtain ⟨R, r⟩ := Bd.deform n Unit (fun _ => S) fun _ => dn_of hS
  obtain ⟨M, hM⟩ := r.bdd
  obtain ⟨q, hq⟩ := exists_rat_gt M
  let S0 : Set (Fin n → ℝ) := {x | x ∈ S ∧ ∀ i, |x i| ≤ q}
  refine ⟨S0, fun z => R z.1 z.2, dn_to ((dn_of hS).and (Dn.fin fun i => Dn.le (DF.crd i).abs (DF.rat q))), fun x h => h.1, ?_, fun i => ?_, fun z => r.mem _ _ () z.2.2, fun y => r.zero _, fun y => ⟨r.mem _ _ () y.2, fun i => (hM _ i).trans hq.le⟩⟩
  · refine (isCompact_Icc (a := fun _ : Fin n => -(q : ℝ)) (b := fun _ => (q : ℝ))).of_isClosed_subset ?_ fun x h => ⟨fun i => (abs_le.1 (h.2 i)).1, fun i => (abs_le.1 (h.2 i)).2⟩
    have : S0 = S ∩ ⋂ i, {x | |x i| ≤ (q : ℝ)} := by ext x; simp [S0]
    rw [this]
    exact cS.inter (isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const)
  · rw [csG_eq (dn_of hS)]
    exact ⟨(continuous_apply i).comp (r.cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))), _, r.df i, fun z => rfl⟩

end PL.M5
