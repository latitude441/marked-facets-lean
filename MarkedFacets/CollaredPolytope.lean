/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FaceFan
public import Library.FacetsJointCompact.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A frustum on each marked facet

A step for part (3) of the proof of (∗) in Section 10. It is not a printed statement of its own.

HAND PROOF
(b) One point y. In ℝ × ℝ⁴ a polytope Q is given (level 1) with the marked facets F_j in the hyperplanes φ_j = 1, the side of Q being φ_j < 1, and with the point o = (1, 0) inside. The body F_j has the inner point c_j and the 2-faces A with the forms μ_A ≥ 0. Put r in (0, 1) and, for a small δ > 0, add the vertices (1 - δ, c_j + r(p_jv - c_j)). They are outside of Q, close to F_j. The new facets are: the old facets that are not marked; for each j the top t - (1 - δ)φ_j; for each 2-face A of F_j the side (1 - r)μ_A(c_j)(t - φ_j) + δμ_A.
Values: at p_jv the top is δ and the side is δμ_A(p_jv). At the new vertex of v the top is 0 and the side is δrμ_A(p_jv). All other values are > 0 for a small δ, because they are > 0 at δ = 0; there are finitely many. So the table is right.
Sum of vertices: let all new forms be ≥ 0 at z = (t, v). If t ≥ φ_j(v) for all j, then z is in the old cone. If t < S = φ_j(v), then S > 0 by the top form. Put θ = (S - t)/(δS), 0 < θ ≤ 1. The side forms say μ_A(v - (1 - r)θS c_j) ≥ 0 for all A, so v - (1 - r)θS c_j = Σ b_u p_ju, b ≥ 0, with Σ b = S·H, H = 1 - (1 - r)θ. Then z = Σ b_u (1 - rθ/H)(1, p_ju) + Σ b_u (θ/H)(new vertex of u), with weights ≥ 0.
Each facet form is fixed up to a factor by its zeros, and each vertex by the facets through it: these are short computations from the same facts for Q and for the F_j.

FIDELITY. `At` (library) has all conditions on Q at one point y. The table `cZ` does not depend on the positions, on r and on δ. This is used in PartThree: the numbers δ are chosen for each y separately, but the fan and its table do not see them.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `collared` DIFFERENT: a step of another construction. The paper glues the frustum to a slab and does not state this. That δ is small enough is a hypothesis of `collared`; the proof of `part_three` finds such a δ.
-/

open Module Matrix Filter Topology

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- the linear form with the coefficients `u` -/
def dotL {n : ℕ} (u : EV n) : EV n →ₗ[ℝ] ℝ where
  toFun z := u ⬝ᵥ z
  map_add' := dotProduct_add _
  map_smul' t z := dotProduct_smul t _ z

theorem dotL_apply {n : ℕ} (u z : EV n) : dotL u z = u ⬝ᵥ z := rfl

theorem form_vec {n : ℕ} (q : EV n →ₗ[ℝ] ℝ) : ∃ u : EV n, q = dotL u := by
  refine ⟨fun i => q (Pi.single i 1), LinearMap.ext fun z => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ q z, dotL_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]

section names

variable {J : Type} {U Φ : J → Type} {W Ψ : Type}

/-- the vertices: the old ones, and `(1 - δ, c_j + r (p_j v - c_j))` for each vertex `v` of the body `j` -/
def cX (p : ∀ j, U j → EV 4) (c : J → EV 4) (x : W → EV 5) (r δ : ℝ) : W ⊕ (Σ j, U j) → EV 5 := Sum.elim x fun u => up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))

/-- the facets: the old unmarked ones, the top of the frustum `j`, the side of the frustum `j` over the 2-face `A` -/
abbrev CF (Φ : J → Type) (f : J → Ψ) : Type := {F : Ψ // ∀ j, F ≠ f j} ⊕ J ⊕ (Σ j, Φ j)

/-- the facet forms -/
def cN (m : ∀ j, Φ j → EV 4) (φ c : J → EV 4) (M : Ψ → EV 5) (f : J → Ψ) (r δ : ℝ) : CF Φ f → EV 5
  | .inl F => M F.1
  | .inr (.inl j) => up 1 (-φ j) + δ • up 0 (φ j)
  | .inr (.inr q) => ((1 - r) * (m q.1 q.2 ⬝ᵥ c q.1)) • up 1 (-φ q.1) + δ • up 0 (m q.1 q.2)

/-- the table: it does not depend on the positions, on `r` and on `δ` -/
def cZ (Z : ∀ j, Φ j → U j → Prop) (T : Ψ → W → Prop) (e : ∀ j, U j → W) (f : J → Ψ) : CF Φ f → W ⊕ (Σ j, U j) → Prop
  | .inl F, .inl w => T F.1 w
  | .inl _, .inr _ => False
  | .inr (.inl _), .inl _ => False
  | .inr (.inl j), .inr u => ∃ v, u = ⟨j, v⟩
  | .inr (.inr q), .inl w => ∃ v, w = e q.1 v ∧ Z q.1 q.2 v
  | .inr (.inr q), .inr u => ∃ v, u = ⟨q.1, v⟩ ∧ Z q.1 q.2 v

end names

section one

variable {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {W Ψ : Type} [Fintype W] [Fintype Ψ]
variable {p : ∀ j, U j → EV 4} {m : ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → EV 4} {c : J → EV 4} {x : W → EV 5} {M : Ψ → EV 5} {T : Ψ → W → Prop} {e : ∀ j, U j → W} {f : J → Ψ}

variable (D : At p m Z φ c x M T e f)

include D

theorem two_v (j : J) (v : U j) : ∃ v', v' ≠ v := by
  obtain ⟨A⟩ := D.neP j
  obtain ⟨b, -, h⟩ := Set.exists_ne_of_one_lt_ncard (by rw [D.tri j A]; norm_num : 1 < {v | Z j A v}.ncard) v
  exact ⟨b, h⟩

theorem on_v (j : J) (A : Φ j) : ∃ v, Z j A v := by
  obtain ⟨b, h⟩ := Set.nonempty_of_ncard_ne_zero (by rw [D.tri j A]; norm_num : {v | Z j A v}.ncard ≠ 0)
  exact ⟨b, h⟩

/-- each vertex of a body is on a 2-face -/
theorem on_face (j : J) (v : U j) : ∃ A, Z j A v := by
  by_contra q; push Not at q
  obtain ⟨v', h⟩ := two_v D j v
  obtain ⟨t, ht⟩ := (D.PB j).kv v (p j v') fun A hA => absurd ((D.tb _ _ _).1 hA) (q A)
  exact h ((D.PB j).iv v v' t ht)

/-- each vertex is on an unmarked facet -/
theorem on_unmarked (w : W) : ∃ F, (∀ j, F ≠ f j) ∧ T F w := by
  by_contra q; push Not at q
  have : ∃ w', w' ≠ w ∧ ∀ F, T F w → T F w' := by
    by_cases h : ∃ j v, w = e j v
    · obtain ⟨j, v, rfl⟩ := h
      obtain ⟨v', h⟩ := two_v D j v
      refine ⟨e j v', fun k => h (D.inj j k), fun F hF => ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, F = f i := by by_contra k; push Not at k; exact q F k hF
      subst hi
      by_cases ij : i = j
      · subst ij; exact (D.on i _).2 ⟨v', rfl⟩
      · exact absurd ((D.on j _).2 ⟨v, rfl⟩) (D.dj i j ij _ hF)
    · push Not at h
      have : Nonempty J := Fintype.card_pos_iff.1 (by have := D.J2; omega)
      obtain ⟨j⟩ := this
      obtain ⟨v⟩ := D.neU j
      refine ⟨e j v, fun k => h j v k.symm, fun F hF => ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, F = f i := by by_contra k; push Not at k; exact q F k hF
      subst hi
      obtain ⟨v, hv⟩ := (D.on i _).1 hF
      exact absurd hv (h i v)
  obtain ⟨w', h1, h2⟩ := this
  obtain ⟨t, ht⟩ := D.P.kv w (x w') fun F hF => (D.tab _ _).2 (h2 F ((D.tab _ _).1 hF))
  exact h1 (D.P.iv w w' t ht)

/-- a form that is not the form of the facet `j` is positive on the new points before they are moved -/
theorem pos_in {F : Ψ} {j : J} (h : F ≠ f j) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (v : U j) : 0 < M F ⬝ᵥ up 1 (c j + r • (p j v - c j)) := by
  have q : up 1 (c j + r • (p j v - c j)) = (1 - r) • up 1 (c j) + r • x (e j v) := by
    rw [D.ex, up_smul, up_smul, up_add]
    have h1 : (1 - r) * 1 + r * 1 = 1 := by ring
    have h2 : c j + r • (p j v - c j) = (1 - r) • c j + r • p j v := by module
    rw [h1, h2]
  rw [q, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := mul_pos (sub_pos.2 r1) (D.c_pos h)
  have := mul_nonneg r0.le (D.P.nn F (e j v)); linarith

variable (hl : ∀ j, ∃ a : ℝ, 0 < a ∧ M (f j) = a • up 1 (-φ j)) {r δ : ℝ} (r0 : 0 < r) (r1 : r < 1)

include hl

theorem lam_nn (j : J) (w : W) : 0 ≤ up 1 (-φ j) ⬝ᵥ x w := by
  obtain ⟨a, a0, h⟩ := hl j
  have := D.P.nn (f j) w
  rw [h, smul_dotProduct, smul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left a0).1 this

theorem lam_pos (j : J) {w : W} (hw : ¬ T (f j) w) : 0 < up 1 (-φ j) ⬝ᵥ x w := by
  refine lt_of_le_of_ne (lam_nn D hl j w) fun q => hw ((D.tab _ _).1 ?_)
  obtain ⟨a, -, h⟩ := hl j
  rw [h, smul_dotProduct, ← q, smul_zero]

/-- the finitely many strict inequalities for a small `δ` -/
structure SmallD (p : ∀ j, U j → EV 4) (m : ∀ j, Φ j → EV 4) (φ c : J → EV 4) (x : W → EV 5) (M : Ψ → EV 5) (T : Ψ → W → Prop) (f : J → Ψ) (r δ : ℝ) : Prop where
  d0 : 0 < δ
  a : ∀ F, (∀ j, F ≠ f j) → ∀ u : Σ j, U j, 0 < M F ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))
  b : ∀ j w, ¬ T (f j) w → 0 < up 1 (-φ j) ⬝ᵥ x w + δ * (up 0 (φ j) ⬝ᵥ x w)
  cc : ∀ j (u : Σ j, U j), u.1 ≠ j → 0 < up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)) + δ * (up 0 (φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)))
  d : ∀ j (A : Φ j) w, ¬ T (f j) w → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ x w) + δ * (up 0 (m j A) ⬝ᵥ x w)
  ee : ∀ j (A : Φ j) (u : Σ j, U j), u.1 ≠ j → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))) + δ * (up 0 (m j A) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)))

include r0 r1

theorem small_ex : ∃ δ, SmallD p m φ c x M T f r δ := by
  have k : ∀ {g : ℝ → ℝ}, Continuous g → 0 < g 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := fun {g} cg h => ((cg.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have ud : ∀ (u : EV 5) (t : ℝ) (v : EV 4), u ⬝ᵥ up t v = u 0 * t + Fin.tail u ⬝ᵥ v := fun u t v => by
    conv_lhs => rw [← up_eta u]
    exact up_dot _ _ _ _
  have lp : ∀ j (u : Σ j, U j), u.1 ≠ j → 0 < up 1 (-φ j) ⬝ᵥ up 1 (c u.1 + r • (p u.1 u.2 - c u.1)) := fun j u h => by
    obtain ⟨a, a0, q⟩ := hl j
    have := pos_in D (F := f j) (j := u.1) (fun k => h (D.f_inj k).symm) r0 r1 u.2
    rw [q, smul_dotProduct, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left a0).1 this
  have mc : ∀ j A, 0 < (1 - r) * (m j A ⬝ᵥ c j) := fun j A => mul_pos (sub_pos.2 r1) (D.inn j A)
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ F, (∀ j, F ≠ f j) → ∀ u : Σ j, U j, 0 < M F ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)) :=
    eventually_all.2 fun F => by
      by_cases hF : ∀ j, F ≠ f j
      · exact (eventually_all.2 fun u => k (by simp only [ud]; fun_prop) (by rw [sub_zero]; exact pos_in D (hF u.1) r0 r1 u.2)).mono fun δ h _ => h
      · exact Eventually.of_forall fun δ h => absurd h hF
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j w, ¬ T (f j) w → 0 < up 1 (-φ j) ⬝ᵥ x w + δ * (up 0 (φ j) ⬝ᵥ x w) :=
    eventually_all.2 fun j => eventually_all.2 fun w => by
      by_cases h : T (f j) w
      · exact Eventually.of_forall fun δ q => absurd h q
      · exact (k (by fun_prop) (by rw [zero_mul, add_zero]; exact lam_pos D hl j h)).mono fun δ q _ => q
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j (u : Σ j, U j), u.1 ≠ j → 0 < up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1)) + δ * (up 0 (φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))) :=
    eventually_all.2 fun j => eventually_all.2 fun u => by
      by_cases h : u.1 = j
      · exact Eventually.of_forall fun δ q => absurd h q
      · exact (k (by simp only [ud]; fun_prop) (by rw [zero_mul, add_zero, sub_zero]; exact lp j u h)).mono fun δ q _ => q
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j (A : Φ j) w, ¬ T (f j) w → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ x w) + δ * (up 0 (m j A) ⬝ᵥ x w) :=
    eventually_all.2 fun j => eventually_all.2 fun A => eventually_all.2 fun w => by
      by_cases h : T (f j) w
      · exact Eventually.of_forall fun δ q => absurd h q
      · exact (k (by fun_prop) (by rw [zero_mul, add_zero]; exact mul_pos (mc j A) (lam_pos D hl j h))).mono fun δ q _ => q
  have e5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j (A : Φ j) (u : Σ j, U j), u.1 ≠ j → 0 < ((1 - r) * (m j A ⬝ᵥ c j)) * (up 1 (-φ j) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))) + δ * (up 0 (m j A) ⬝ᵥ up (1 - δ) (c u.1 + r • (p u.1 u.2 - c u.1))) :=
    eventually_all.2 fun j => eventually_all.2 fun A => eventually_all.2 fun u => by
      by_cases h : u.1 = j
      · exact Eventually.of_forall fun δ q => absurd h q
      · exact (k (by simp only [ud]; fun_prop) (by rw [zero_mul, add_zero, sub_zero]; exact mul_pos (mc j A) (lp j u h))).mono fun δ q _ => q
  obtain ⟨δ, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ((((e1.and e2).and e3).and e4).and e5).and self_mem_nhdsWithin |>.exists
  exact ⟨δ, h6, h1, h2, h3, h4, h5⟩

variable (s : SmallD p m φ c x M T f r δ)

include s

/-- the values of the forms at the vertices -/
theorem values (F : CF Φ f) (i : W ⊕ (Σ j, U j)) : 0 ≤ cN m φ c M f r δ F ⬝ᵥ cX p c x r δ i ∧ (cN m φ c M f r δ F ⬝ᵥ cX p c x r δ i = 0 ↔ cZ Z T e f F i) := by
  have d0 := s.d0
  have P : ∀ {t : ℝ} {q : Prop}, 0 < t → ¬ q → 0 ≤ t ∧ (t = 0 ↔ q) := fun h k => ⟨h.le, iff_of_false h.ne' k⟩
  have lin : ∀ (A B : ℝ) (u v z : EV 5), (A • u + B • v) ⬝ᵥ z = A * (u ⬝ᵥ z) + B * (v ⬝ᵥ z) := fun A B u v z => by rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have old0 : ∀ j v, up 1 (-φ j) ⬝ᵥ x (e j v) = 0 := fun j v => by rw [D.ex, up_dot, neg_dotProduct, D.one]; ring
  have inn : ∀ j v (q : EV 4), q ⬝ᵥ (c j + r • (p j v - c j)) = (1 - r) * (q ⬝ᵥ c j) + r * (q ⬝ᵥ p j v) := fun j v q => by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring
  have new0 : ∀ j v, up 1 (-φ j) ⬝ᵥ up (1 - δ) (c j + r • (p j v - c j)) = -δ := fun j v => by
    rw [up_dot, neg_dotProduct, inn, D.one, D.oc]; ring
  rcases F with ⟨F, hF⟩ | j | ⟨j, A⟩ <;> rcases i with w | ⟨i, v⟩
  · exact ⟨D.P.nn F w, D.tab F w⟩
  · exact P (s.a F hF ⟨i, v⟩) fun h => h
  · show 0 ≤ (up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ x w ∧ ((up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ x w = 0 ↔ False)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    refine P ?_ fun h => h
    by_cases h : T (f j) w
    · obtain ⟨v, rfl⟩ := (D.on j w).1 h
      rw [old0, D.ex, up_dot, D.one]; linarith
    · exact s.b j w h
  · show 0 ≤ (up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i)) ∧ ((up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i)) = 0 ↔ ∃ v', (⟨i, v⟩ : Σ j, U j) = ⟨j, v'⟩)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases h : i = j
    · subst h
      have : up 1 (-φ i) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i)) + δ * (up 0 (φ i) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i))) = 0 := by
        rw [new0, up_dot, inn, D.one, D.oc]; ring
      rw [this]; exact ⟨le_rfl, iff_of_true rfl ⟨v, rfl⟩⟩
    · exact P (s.cc j ⟨i, v⟩ h) fun ⟨v', q⟩ => h (congrArg Sigma.fst q)
  · show 0 ≤ (((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ x w ∧ ((((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ x w = 0 ↔ ∃ v, w = e j v ∧ Z j A v)
    rw [lin]
    by_cases h : T (f j) w
    · obtain ⟨v, rfl⟩ := (D.on j w).1 h
      rw [old0, D.ex, up_dot, mul_zero, zero_mul, zero_add, zero_add]
      refine ⟨mul_nonneg d0.le ((D.PB j).nn A v), ?_⟩
      rw [mul_eq_zero, D.tb]
      constructor
      · rintro (q | q); exacts [absurd q d0.ne', ⟨v, rfl, q⟩]
      · rintro ⟨v', q, h'⟩; rw [D.inj j q]; exact .inr h'
    · exact P (s.d j A w h) fun ⟨v, q, _⟩ => h ((D.on j w).2 ⟨v, q⟩)
  · show 0 ≤ (((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i)) ∧ ((((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i)) = 0 ↔ ∃ v', (⟨i, v⟩ : Σ j, U j) = ⟨j, v'⟩ ∧ Z j A v')
    rw [lin]
    by_cases h : i = j
    · subst h
      have : ((1 - r) * (m i A ⬝ᵥ c i)) * (up 1 (-φ i) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i))) + δ * (up 0 (m i A) ⬝ᵥ up (1 - δ) (c i + r • (p i v - c i))) = δ * r * (m i A ⬝ᵥ p i v) := by
        rw [new0, up_dot, inn]; ring
      rw [this]
      refine ⟨mul_nonneg (by positivity) ((D.PB i).nn A v), ?_⟩
      rw [mul_eq_zero, D.tb]
      constructor
      · rintro (q | q); exacts [absurd q (by positivity), ⟨v, rfl, q⟩]
      · rintro ⟨v', q, h'⟩; cases q; exact .inr h'
    · exact P (s.ee j A ⟨i, v⟩ h) fun ⟨v', q, _⟩ => h (congrArg Sigma.fst q)

/-- a vector on which all forms are `≥ 0` is in the cone of the vertices -/
theorem comp_new (z : EV 5) (hz : ∀ F, 0 ≤ cN m φ c M f r δ F ⬝ᵥ z) : ∃ b : W ⊕ (Σ j, U j) → ℝ, (∀ i, 0 ≤ b i) ∧ z = ∑ i, b i • cX p c x r δ i := by
  have d0 := s.d0
  let X := cX p c x r δ
  -- the cone is closed under sums and positive factors
  let Q : EV 5 → Prop := fun z => ∃ b : W ⊕ (Σ j, U j) → ℝ, (∀ i, 0 ≤ b i) ∧ z = ∑ i, b i • X i
  have Q0 : Q 0 := ⟨0, fun _ => le_rfl, by simp⟩
  have Qa : ∀ {z z'}, Q z → Q z' → Q (z + z') := fun ⟨b, b0, h⟩ ⟨b', b0', h'⟩ => ⟨b + b', fun i => add_nonneg (b0 i) (b0' i), by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rw [h, h']⟩
  have Qg : ∀ {t : ℝ} i, 0 ≤ t → Q (t • X i) := fun {t} i ht => ⟨fun i' => if i' = i then t else 0, fun i' => by dsimp only; split_ifs; exacts [ht, le_rfl], by simp⟩
  have Qs : ∀ {ι : Type} [Fintype ι] (g : ι → EV 5), (∀ i, Q (g i)) → Q (∑ i, g i) := fun {ι} _ g h => by
    refine Finset.sum_induction g Q (fun _ _ => Qa) Q0 fun i _ => h i
  show Q z
  by_cases h : ∀ j, 0 ≤ up 1 (-φ j) ⬝ᵥ z
  · obtain ⟨b, b0, hb⟩ := D.P.comp z fun F => by
      by_cases hF : ∀ j, F ≠ f j
      · exact hz (.inl ⟨F, hF⟩)
      · push Not at hF
        obtain ⟨j, rfl⟩ := hF
        obtain ⟨a, a0, q⟩ := hl j
        rw [q, smul_dotProduct, smul_eq_mul]; exact mul_nonneg a0.le (h j)
    rw [hb]; exact Qs _ fun w => Qg (.inl w) (b0 w)
  · push Not at h
    obtain ⟨j, hj⟩ := h
    set t := z 0 with ht
    set v := Fin.tail z with hv
    have zz : z = up t v := (up_eta z).symm
    have h1 : 0 ≤ (up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ z := hz (.inr (.inl j))
    have h2 : ∀ A, 0 ≤ (((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ z := fun A => hz (.inr (.inr ⟨j, A⟩))
    clear_value t v
    subst zz
    rw [up_dot, neg_dotProduct] at hj
    rw [add_dotProduct, smul_dotProduct, up_dot, up_dot, neg_dotProduct, smul_eq_mul] at h1
    simp only [add_dotProduct, smul_dotProduct, up_dot, neg_dotProduct, smul_eq_mul] at h2
    set S := φ j ⬝ᵥ v with hS
    have S0 : 0 < S := by
      have : 0 < δ * S := by linarith
      exact (mul_pos_iff_of_pos_left d0).1 this
    set θ := (S - t) / (δ * S) with hθ
    have θS : θ * S * δ = S - t := by rw [hθ]; field_simp
    have θ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
    have θ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    set H := 1 - (1 - r) * θ with hH
    have H0 : 0 < H := by nlinarith
    obtain ⟨b, b0, hb⟩ := (D.PB j).comp (v - ((1 - r) * θ * S) • c j) fun A => by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have := h2 A
      have q : δ * (m j A ⬝ᵥ v - (1 - r) * θ * S * (m j A ⬝ᵥ c j)) = (1 - r) * (m j A ⬝ᵥ c j) * (1 * t + -S) + δ * (0 * t + m j A ⬝ᵥ v) := by
        have : δ * ((1 - r) * θ * S * (m j A ⬝ᵥ c j)) = (1 - r) * (m j A ⬝ᵥ c j) * (θ * S * δ) := by ring
        rw [mul_sub, this, θS]; ring
      rw [← q] at this
      exact (mul_nonneg_iff_of_pos_left d0).1 this
    have sb : ∑ u, b u = S * H := by
      have := congrArg (φ j ⬝ᵥ ·) hb
      simp only [dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul, D.one, D.oc, mul_one] at this
      rw [← this, ← hS, hH]; ring
    have γ0 : 0 ≤ 1 - r * θ / H := by
      rw [sub_nonneg, div_le_one H0, hH]; nlinarith
    have key : up t v = ∑ u, ((b u * (1 - r * θ / H)) • X (.inl (e j u)) + (b u * (θ / H)) • X (.inr ⟨j, u⟩)) := by
      have k : ∀ u, (b u * (1 - r * θ / H)) • X (.inl (e j u)) + (b u * (θ / H)) • X (.inr ⟨j, u⟩) = b u • up ((1 - δ * θ) / H) (p j u + ((1 - r) * θ / H) • c j) := fun u => by
        show (b u * (1 - r * θ / H)) • x (e j u) + (b u * (θ / H)) • up (1 - δ) (c j + r • (p j u - c j)) = _
        rw [D.ex, up_smul, up_smul, up_smul, up_add]
        congr 1
        · field_simp; rw [hH]; ring
        · have : (b u * (1 - r * θ / H)) • p j u + (b u * (θ / H)) • (c j + r • (p j u - c j)) = (b u * (1 - r * θ / H) + b u * (θ / H) * r) • p j u + (b u * (θ / H) * (1 - r)) • c j := by module
          rw [this, smul_add, smul_smul]
          congr 2 <;> ring
      have g : ∀ s' : Finset (U j), ∑ u ∈ s', b u • up ((1 - δ * θ) / H) (p j u + ((1 - r) * θ / H) • c j) = up ((∑ u ∈ s', b u) * ((1 - δ * θ) / H)) (∑ u ∈ s', b u • p j u + ((∑ u ∈ s', b u) * ((1 - r) * θ / H)) • c j) := fun s' => by
        induction s' using Finset.induction_on with
        | empty => funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [PT4.Jl.up]
        | insert u s' hu ih =>
          rw [Finset.sum_insert hu, Finset.sum_insert hu, Finset.sum_insert hu, ih, up_smul, up_add]
          congr 1
          · ring
          · module
      simp only [k]
      rw [g, sb, ← hb]
      congr 1
      · have : S * H * ((1 - δ * θ) / H) = S - θ * S * δ := by field_simp
        rw [this, θS]; ring
      · have : S * H * ((1 - r) * θ / H) = (1 - r) * θ * S := by field_simp
        rw [this, sub_add_cancel]
    rw [key]
    exact Qs _ fun u => Qa (Qg _ (mul_nonneg (b0 u) γ0)) (Qg _ (mul_nonneg (b0 u) (by positivity)))

/-- **The polytope with a frustum on each marked facet, seen from the inner point `(1, 0)`.** Hand proof: (b) of the first comment. -/
theorem collared : FaceData (cX p c x r δ) (fun F => dotL (cN m φ c M f r δ F)) (up 1 0) (cZ Z T e f) := by
  have d0 := s.d0
  have : Nonempty J := Fintype.card_pos_iff.1 (by have := D.J2; omega)
  obtain ⟨j0⟩ := this
  refine ⟨fun F i => (values D hl r0 r1 s F i).1, fun F i => (values D hl r0 r1 s F i).2, fun z hz => comp_new D hl r0 r1 s z hz, ?_, ⟨.inr (.inl j0)⟩, ?_, ?_, ?_⟩
  · rintro (⟨F, hF⟩ | j | ⟨j, A⟩)
    · exact D.org F
    · show 0 < (up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ up 1 0
      rw [add_dotProduct, smul_dotProduct, up_dot, up_dot]; simp
    · show 0 < (((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ up 1 0
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, up_dot, up_dot]
      simpa using mul_pos (sub_pos.2 r1) (D.inn j A)
  · rintro (w | ⟨j, v⟩)
    · obtain ⟨F, h1, h2⟩ := on_unmarked D w; exact ⟨.inl ⟨F, h1⟩, h2⟩
    · exact ⟨.inr (.inl j), v, rfl⟩
  · rintro (w | ⟨j, v⟩) (w' | ⟨j', v'⟩) h
    · -- two old vertices
      refine congrArg Sum.inl ?_
      by_cases hw : ∃ j v, w = e j v
      · obtain ⟨j, v, rfl⟩ := hw
        obtain ⟨A0, hA0⟩ := on_face D j v
        obtain ⟨v', rfl, -⟩ := h (.inr (.inr ⟨j, A0⟩)) ⟨v, rfl, hA0⟩
        refine congrArg _ ?_
        obtain ⟨t, ht⟩ := (D.PB j).kv v (p j v') fun A hA => by
          obtain ⟨v'', q, h'⟩ := h (.inr (.inr ⟨j, A⟩)) ⟨v, rfl, (D.tb _ _ _).1 hA⟩
          rw [D.inj j q]; exact (D.tb _ _ _).2 h'
        exact (D.PB j).iv v v' t ht
      · push Not at hw
        obtain ⟨t, ht⟩ := D.P.kv w (x w') fun F hF => by
          have hF := (D.tab _ _).1 hF
          refine (D.tab _ _).2 (h (.inl ⟨F, fun j q => ?_⟩) hF)
          subst q
          obtain ⟨v, hv⟩ := (D.on j w).1 hF
          exact hw j v hv
        exact D.P.iv w w' t ht
    · obtain ⟨F, h1, h2⟩ := on_unmarked D w
      exact (h (.inl ⟨F, h1⟩) h2).elim
    · exact (h (.inr (.inl j)) ⟨v, rfl⟩).elim
    · obtain ⟨v1, q⟩ := h (.inr (.inl j)) ⟨v, rfl⟩
      cases q
      have : v1 = v := by
        obtain ⟨t, ht⟩ := (D.PB j).kv v (p j v1) fun A hA => by
          obtain ⟨v2, q, h'⟩ := h (.inr (.inr ⟨j, A⟩)) ⟨v, rfl, (D.tb _ _ _).1 hA⟩
          cases q; exact (D.tb _ _ _).2 h'
        exact (D.PB j).iv v v1 t ht
      rw [this]
  · intro F q hq
    obtain ⟨u, rfl⟩ := form_vec q
    have uu : u = up (u 0) (Fin.tail u) := (up_eta u).symm
    rcases F with ⟨F, hF⟩ | j | ⟨j, A⟩
    · obtain ⟨t, ht⟩ := D.P.kf F u fun w hw => hq (.inl w) ((D.tab _ _).1 hw)
      exact ⟨t, LinearMap.ext fun z => by
        show u ⬝ᵥ z = t • (M F ⬝ᵥ z)
        rw [ht, smul_dotProduct]⟩
    · set u0 := u 0 with hu0
      set w := Fin.tail u with hw
      clear_value u0 w
      subst uu
      have h1 : ∀ v, (1 - δ) * u0 + (1 - r) * (w ⬝ᵥ c j) + r * (w ⬝ᵥ p j v) = 0 := fun v => by
        have : up u0 w ⬝ᵥ up (1 - δ) (c j + r • (p j v - c j)) = 0 := hq (.inr ⟨j, v⟩) ⟨v, rfl⟩
        rw [up_dot, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul] at this
        rw [← this]; ring
      have G : ((1 - δ) * u0 + (1 - r) * (w ⬝ᵥ c j)) • φ j + r • w = 0 := PT4.JqT.spn0 (D.PB j) fun v => by
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, D.one, smul_eq_mul, smul_eq_mul, mul_one, h1]
      have Gc := congrArg (· ⬝ᵥ c j) G
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, D.oc, zero_dotProduct, mul_one] at Gc
      have wc : w ⬝ᵥ c j = -((1 - δ) * u0) := by linarith
      have w1 : w = (-((1 - δ) * u0)) • φ j := by
        have : r • w = r • ((-((1 - δ) * u0)) • φ j) := by
          rw [wc] at G
          have k : (1 - δ) * u0 + (1 - r) * -((1 - δ) * u0) = r * ((1 - δ) * u0) := by ring
          rw [k] at G
          rw [eq_neg_of_add_eq_zero_right G]; module
        exact smul_right_injective _ r0.ne' this
      refine ⟨u0, LinearMap.ext fun z => ?_⟩
      show up u0 w ⬝ᵥ z = u0 • ((up 1 (-φ j) + δ • up 0 (φ j)) ⬝ᵥ z)
      rw [← smul_dotProduct]
      congr 1
      rw [up_smul, up_add, up_smul, w1]
      congr 1
      · ring
      · module
    · set u0 := u 0 with hu0
      set w := Fin.tail u with hw
      clear_value u0 w
      subst uu
      obtain ⟨k, hk⟩ := (D.PB j).kf A (u0 • φ j + w) fun v hv => by
        have : up u0 w ⬝ᵥ x (e j v) = 0 := hq (.inl (e j v)) ⟨v, rfl, (D.tb _ _ _).1 hv⟩
        rw [D.ex, up_dot] at this
        rw [add_dotProduct, smul_dotProduct, D.one, smul_eq_mul]; exact this
      obtain ⟨v, hv⟩ := on_v D j A
      have w1 : w = k • m j A - u0 • φ j := by rw [← hk]; abel
      have : up u0 w ⬝ᵥ up (1 - δ) (c j + r • (p j v - c j)) = 0 := hq (.inr ⟨j, v⟩) ⟨v, rfl, hv⟩
      rw [up_dot, dotProduct_add, dotProduct_smul, dotProduct_sub, w1] at this
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, D.one, D.oc, (D.tb _ _ _).2 hv] at this
      have u1 : u0 = k / δ * ((1 - r) * (m j A ⬝ᵥ c j)) := by field_simp; linarith
      refine ⟨k / δ, LinearMap.ext fun z => ?_⟩
      show up u0 w ⬝ᵥ z = (k / δ) • ((((1 - r) * (m j A ⬝ᵥ c j)) • up 1 (-φ j) + δ • up 0 (m j A)) ⬝ᵥ z)
      rw [← smul_dotProduct]
      congr 1
      rw [up_smul, up_smul, up_add, up_smul, w1]
      congr 1
      · rw [u1]; ring
      · have kd : k = k / δ * δ := by field_simp
        nth_rewrite 1 [kd]
        rw [u1]; module

end one

end MarkedFacets.Remarks.Collar
