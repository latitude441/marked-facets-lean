/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowStarB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
pins_all. The vectors of the points of an open set span R^d, because a linear form that is 0 on them is 0 (`pvec_span`). So O_b has d points with independent vectors. Independence is an open condition, so we can move the points to rational ones with different x_0. Let n_* be a large multiple of N and of all denominators.

Definitions. `pvec`: The vector (1, x_0, x_0², z_0, s_0) of a pin.

=== STATEMENTS
* pvec_span : The vectors of the points of an open set span the space
* pins_all : d = r + 4 rational pins in each open set O_b, whose vectors (1,x_0,x_0²,z_0,s_0) are independent; all numbers x_0 are different; n_* is a multiple of a given number N, all n_* x_0 are integers and multiples of N, and the x_0 differ by at least 3/n_*.
-/

/-! # Marked facet steps: window star c

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section pins

variable {r : ℕ} {I V : Type}

/-- the vector (1, x_0, x_0², z_0, s_0) of a pin -/
def pvec (y : ℝ × ℝ × (Fin r → ℝ)) : ℝ × ℝ × ℝ × ℝ × (Fin r → ℝ) := (1, y.1, y.1 ^ 2, y.2.1, y.2.2)

/-- the vectors of the points of an open set span the space -/
theorem pvec_span {U : Set (ℝ × ℝ × (Fin r → ℝ))} {p : ℝ × ℝ × (Fin r → ℝ)} (hU : U ∈ 𝓝 p) : Submodule.span ℝ (pvec '' U) = ⊤ := by
  by_contra q
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
  have z : ∀ y ∈ U, φ (pvec y) = 0 := fun y hy => hφ (Submodule.subset_span ⟨y, hy, rfl⟩)
  obtain ⟨u, u0, hu⟩ := Metric.mem_nhds_iff.1 hU
  -- small steps
  have st : ∀ e : ℝ × ℝ × (Fin r → ℝ), ‖e‖ < u → φ (pvec (p + e)) = 0 := fun e he => z _ (hu (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact he))
  have s0 : φ (pvec p) = 0 := by simpa using st 0 (by simpa using u0)
  have half : |u / 2| < u := by rw [abs_of_pos (by linarith)]; linarith
  -- the last coordinates
  have a1 : ∀ w : ℝ × (Fin r → ℝ), φ (0, 0, 0, w) = 0 := fun w => by
    obtain ⟨τ, τ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ ‖τ • w‖ < u := by
      refine ⟨u / 2 / (‖w‖ + 1), by positivity, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have h := st (0, τ • w) (by rw [Prod.norm_def]; exact max_lt (by simpa using u0) hτ)
    have e : pvec (p + (0, τ • w)) = pvec p + τ • (0, 0, 0, w) := by
      unfold pvec; simp [Prod.ext_iff]
    rw [e, map_add, s0, zero_add, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left τ0.ne'
  -- the first three
  obtain ⟨a, ha⟩ : ∃ a, a = φ (1, 0, 0, 0, 0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = φ (0, 1, 0, 0, 0) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = φ (0, 0, 1, 0, 0) := ⟨_, rfl⟩
  have dec : ∀ (x y z : ℝ) (w : ℝ × (Fin r → ℝ)), φ (x, y, z, w) = x * a + y * b + z * c := fun x y z w => by
    have e : ((x, y, z, w) : ℝ × ℝ × ℝ × ℝ × (Fin r → ℝ)) = x • (1, 0, 0, 0, 0) + y • (0, 1, 0, 0, 0) + z • (0, 0, 1, 0, 0) + (0, 0, 0, w) := by simp [Prod.ext_iff]
    rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, a1, ha, hb, hc]; simp
  have q3 : ∀ t : ℝ, |t| < u → a + (p.1 + t) * b + (p.1 + t) ^ 2 * c = 0 := fun t ht => by
    have h := st (t, 0) (by rw [Prod.norm_def]; exact max_lt ht (by simpa using u0))
    unfold pvec at h; rw [dec] at h
    simpa using h
  have h0 := q3 0 (by simpa using u0)
  have h1 := q3 (u / 2) half
  have h2 := q3 (-(u / 2)) (by rw [abs_neg]; exact half)
  have c0 : c = 0 := by
    have : u ^ 2 * c = 0 := by linear_combination 2 * h1 + 2 * h2 - 4 * h0
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  subst c0
  have b0 : b = 0 := by
    have : u * b = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left u0.ne'
  subst b0
  have a0 : a = 0 := by linarith
  exact φ0 (LinearMap.ext fun ⟨x, y, z, w⟩ => by rw [dec, a0]; simp)

/-- d = r + 4 rational pins in each open set O_b, whose vectors (1,x_0,x_0²,z_0,s_0) are independent; all numbers x_0 are different; n_* is a multiple of a given number N, all n_* x_0 are integers and multiples of N, and the x_0 differ by at least 3/n_*.
HAND PROOF. The vectors of the points of an open set span R^d, because a linear form that is 0 on them is 0 (`pvec_span`). So O_b has d points with independent vectors. Independence is an open condition, so we can move the points to rational ones with different x_0. Let n_* be a large multiple of N and of all denominators. -/
theorem pins_all [Finite V] [Finite I] {ε ka δ K0 γ : ℝ} {inc : V → I → Prop} {m : I → FV r} {s : I → ℝ} {f : V → FV r} {b : V ⊕ I → FF r} (SO : StartOK ε ka δ K0 γ inc m s f b) {N : ℕ} (hN : 0 < N) :
    ∃ (n : ℕ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ), 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      PinsOK ε n Prod.fst (fun a => (x0 a : ℝ)) (fun a => (z0 a : ℝ)) (fun a l => (s0 a l : ℝ)) b := by
  classical
  let O (a : V ⊕ I) : Set (ℝ × ℝ × (Fin r → ℝ)) := {y | |(|y.1|) - 1| < ε ∧ |y.2.1| < ε ∧ (∀ l, |y.2.2 l - 1 / 2| < ε) ∧ (∀ a', a' ≠ a → LL (b a') y.1 y.2.1 y.2.2 < LL (b a) y.1 y.2.1 y.2.2) ∧ y.2.1 ^ 2 + 1 / 2 < LL (b a) y.1 y.2.1 y.2.2}
  have cL := fun a => LL_cont3 (SO.zpos a).ne'
  have oO : ∀ a y, y ∈ O a → O a ∈ 𝓝 y := fun a y ⟨h1, h2, h3, h4, h5⟩ => by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and (eventually_all.2 fun l => ?_) (Filter.Eventually.and (eventually_all.2 fun a' => ?_) ?_)))
    · exact (by fun_prop : Continuous fun y : ℝ × ℝ × (Fin r → ℝ) => |(|y.1|) - 1|).continuousAt.eventually (gt_mem_nhds h1)
    · exact (by fun_prop : Continuous fun y : ℝ × ℝ × (Fin r → ℝ) => |y.2.1|).continuousAt.eventually (gt_mem_nhds h2)
    · exact (by fun_prop : Continuous fun y : ℝ × ℝ × (Fin r → ℝ) => |y.2.2 l - 1 / 2|).continuousAt.eventually (gt_mem_nhds (h3 l))
    · by_cases q : a' = a
      · exact Eventually.of_forall fun _ h => absurd q h
      · exact ((cL a').continuousAt.eventually_lt (cL a).continuousAt (h4 a' q)).mono fun _ h _ => h
    · exact (by fun_prop : Continuous fun y : ℝ × ℝ × (Fin r → ℝ) => y.2.1 ^ 2 + 1 / 2).continuousAt.eventually_lt (cL a).continuousAt h5
  -- d real points with independent vectors
  have A : ∀ a, ∃ g : Fin (r + 4) → ℝ × ℝ × (Fin r → ℝ), (∀ t, g t ∈ O a) ∧ LinearIndependent ℝ fun t => pvec (g t) := fun a => by
    obtain ⟨x, z, t, h1, h2, h3, h4, h5, -⟩ := SO.pin a
    have sp := pvec_span (oO a (x, z, t) ⟨h1, h2, h3, h4, h5⟩)
    obtain ⟨g, g1, -, g3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (pvec '' O a)
    have e : finrank ℝ (Submodule.span ℝ (pvec '' O a)) = r + 4 := by rw [sp, finrank_top]; simp; omega
    choose y y1 y2 using g1
    refine ⟨fun t => y (Fin.cast e.symm t), fun t => y1 _, ?_⟩
    have := g3.comp (Fin.cast e.symm) (Fin.cast_injective _)
    convert this using 1
    funext t; exact y2 _
  choose g g1 g2 using A
  let G0 : (V ⊕ I) × Fin (r + 4) → ℝ × ℝ × (Fin r → ℝ) := fun j => g j.1 j.2
  have cp : Continuous (pvec (r := r)) := by unfold pvec; fun_prop
  have E : ∀ᶠ G : (V ⊕ I) × Fin (r + 4) → ℝ × ℝ × (Fin r → ℝ) in 𝓝 G0, (∀ j, G j ∈ O j.1) ∧ ∀ a, LinearIndependent ℝ fun t => pvec (G (a, t)) := by
    refine (eventually_all.2 fun j => ?_).and (eventually_all.2 fun a => ?_)
    · have c : ContinuousAt (fun G : (V ⊕ I) × Fin (r + 4) → ℝ × ℝ × (Fin r → ℝ) => G j) G0 := (continuous_apply j).continuousAt
      exact c.eventually (oO j.1 _ (g1 j.1 j.2))
    have c : Continuous fun G : (V ⊕ I) × Fin (r + 4) → ℝ × ℝ × (Fin r → ℝ) => fun t => pvec (G (a, t)) := continuous_pi fun t => cp.comp (continuous_apply (a, t))
    exact c.continuousAt.eventually (isOpen_setOf_linearIndependent.mem_nhds (g2 a))
  haveI := Fintype.ofFinite (V ⊕ I)
  obtain ⟨u, u0, hu⟩ := Metric.eventually_nhds_iff.1 E
  -- rational points near them
  have A : ∀ j, ∃ (z : ℚ) (t : Fin r → ℚ), {x : ℚ | dist ((x : ℝ), (z : ℝ), fun l => (t l : ℝ)) (G0 j) < u}.Infinite := fun j => by
    obtain ⟨⟨x, z, t⟩, hx⟩ : ∃ y, y = G0 j := ⟨_, rfl⟩
    obtain ⟨z', a1, a2⟩ := exists_rat_btwn (show z < z + u by linarith)
    choose t' a3 a4 using fun l => exists_rat_btwn (show t l < t l + u by linarith)
    obtain ⟨q1, b1, b2⟩ := exists_rat_btwn (show x < x + u by linarith)
    obtain ⟨q2, b3, b4⟩ := exists_rat_btwn b2
    refine ⟨z', t', (Set.Ioo_infinite (show q1 < q2 by exact_mod_cast b3)).mono fun y hy => ?_⟩
    have y1 : (q1 : ℝ) < y := by exact_mod_cast hy.1
    have y2 : (y : ℝ) < q2 := by exact_mod_cast hy.2
    show dist _ _ < u
    rw [← hx, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ((dist_pi_lt_iff u0).2 fun l => ?_)) <;> rw [Real.dist_eq, abs_lt]
    · constructor <;> dsimp only <;> linarith
    · constructor <;> dsimp only <;> linarith
    · have := a3 l; have := a4 l; constructor <;> dsimp only <;> linarith
  choose z0 s0 hz using A
  obtain ⟨x0, inj, hx⟩ := inj_choice hz
  obtain ⟨hx, LI⟩ := hu ((dist_pi_lt_iff u0).2 hx)
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ a, (x0 a).den := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; exact Finset.prod_pos fun a _ => (x0 a).den_pos
  have E : ∀ᶠ c : ℕ in atTop, ∀ a a', a ≠ a' → 3 / |(x0 a : ℝ) - x0 a'| ≤ c := eventually_all.2 fun a => eventually_all.2 fun a' => by
    by_cases q : a = a'
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).mono fun _ h _ => h
  obtain ⟨c, hc, c2⟩ := (E.and (eventually_ge_atTop 2)).exists
  have NP : 1 ≤ N * P := Nat.mul_pos hN P0
  have n2 : 2 ≤ N * P * c := c2.trans (Nat.le_mul_of_pos_left c NP)
  have int : ∀ a, ∃ k : ℤ, ((N * P * c : ℕ) : ℚ) * x0 a = N * k := fun a => by
    obtain ⟨d, hd⟩ : (x0 a).den ∣ P := by rw [hP]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨d * c * (x0 a).num, ?_⟩
    have := Rat.mul_den_eq_num (x0 a)
    rw [hd]; push_cast; linear_combination (N : ℚ) * d * c * this
  have n0 : (0 : ℝ) < ((N * P * c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N * P * c)
  refine ⟨N * P * c, x0, z0, s0, n2, ⟨P * c, by ring⟩, int, LI, fun a => ⟨(hx a).1, (hx a).2.1, (hx a).2.2.1⟩, fun a => (hx a).2.2.2.1, fun a => (hx a).2.2.2.2, fun a => ?_, fun a a' h => ?_⟩
  · obtain ⟨k, hk⟩ := int a
    refine ⟨N * k, ?_⟩
    rw [eq_div_iff n0.ne', mul_comm]
    exact_mod_cast hk
  · have d0 : 0 < |(x0 a : ℝ) - x0 a'| := abs_pos.2 (sub_ne_zero.2 fun e => h (inj (by exact_mod_cast e)))
    have h1 := hc a a' h
    rw [div_le_iff₀ d0] at h1
    rw [div_le_iff₀ n0]
    have : (c : ℝ) ≤ ((N * P * c : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left c NP
    nlinarith

end pins

end PaperM
