/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.FacetChange

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. X_y is a continuous family of 4-polytopes with one lattice and with disjoint marked facets K_1, …, K_m. For each j, F_j(y) is a body in K_j
with a point c_j, and Q_j is a slab from F_j - c_j to K_j - c_j such that φ(p_1) > φ(p_0) for each facet form φ of Q_j other than those of the two
ends. Then there is a continuous family of 4-polytopes with one lattice that has F_1, …, F_m as disjoint facets.

Work in the 5-dimensional space with a form σ that is 1 on all bodies. Let ℓ_j be the form of the facet K_j, and let q be the sum of the vertex
vectors of X_y, an inner vector, so ℓ_j(q) > 0.

Placing the slabs. For small u > 0 put T(v) = v + u σ(v) q. The body C = T X_y is X_y, pushed inward. Place Q_j by p_0 = c_j, p_1 = T c_j = c_j + uq,
and by the inclusion of the space of the bodies into the common zeros of ℓ_j and σ. So Q_j goes from F_j to T K_j, and C lies on the other side of T
K_j, because T is a bijection that takes K_j to T K_j, and T^(-1) c_j = c_j - u q/(1 + u σ(q)) is on the negative side of ℓ_j.

The vertices of the slab (`inside`). A vertex of Q_j that is not on the end T K_j has a positive multiple z = c_j + x + t u q with 0 ≤ t < 1. The
segment from z to p_1 + x goes in the direction p_1 - p_0, and by the hypothesis each lateral form of Q_j increases strictly on it. So all lateral
forms are positive at p_1 + x, and p_1 + x is relatively interior to the end T K_j. So c_j + x is relatively interior to K_j. Its place does not
depend on u. So as u → 0 the point z goes to c_j + x, and all facet forms of X_y other than ℓ_j are strictly positive there.

The facet forms of the slab (`res`, `fo`). Let φ be a facet form of Q_j other than that of T K_j, and transport it to the placed slab. Its restriction
to the span of K_j does not depend on u, and u φ(q) = φ(p_1) - φ(p_0) > 0, by the hypothesis, or because φ is the form of the other end. So u φ
converges as u → 0 to the form (φ(p_1) - φ(p_0)) ℓ_j/ℓ_j(q). This is a positive multiple of ℓ_j. It is positive at all vertices of X_y off K_j, and at
the limit points c_i + x of the vertices of all other slabs, because the facets K_i and K_j are disjoint.

One small u. So for small u each facet form of C other than the matched ends is positive at the slab vertices off the end, and each form of Q_j other
than that of T K_j is positive at the vertices of C off T K_j and at those of the other slabs. These are finitely many conditions that are continuous
in y, so one continuous function u(y) > 0 serves for all of them.

Gluing. Glue the slabs to C one after the other, as in Step 9.a(c): the union is a polytope, and all facets except the matched ends stay, with their
vertices. So the lattice does not depend on y. The other ends F_j are facets of the result, and they are disjoint.

=== STATEMENTS
* change_short : S any topological space, m systems with forms ℓ_j, points c_j and bases b_j of the common zeros of ℓ_j and σ, all continuous; `Core`
  says that the bodies K_j = c_j + D'_j are disjoint marked facets of a continuous family with one table on which σ is positive; `SlabGrow` is the
  slab Q_j with (10.1). Then the bodies F_j = c_j + D_j are disjoint marked facets of a continuous family of 4-polytopes with one lattice (`ExtM`).
  This is the statement of the paper. Differences: S is any space, and u is a continuous function of y; on a compact S it can be a constant, as in the
  text. Two hypotheses of the paper are not needed: that F_j lies in the relative interior of K_j, and that c_j is an inner point of F_j. No
  hypothesis is added.
-/

open Module Matrix

namespace MarkedFacetsShort.ChangeOfFacets

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open PL.M6.Change
open PT4.Dm PT4.Jc PT4.Jl PT4.Mf PT4.Jp

/-! ### The coordinates of a slab in the space of the polytope -/

/-- the direction part of a vector of the space of a slab -/
def tl (u : EV 5) : EV 3 := fun i => u i.succ.succ

theorem pt_self (u : EV 5) : pt (u 0) (u 1) (tl u) = u := by
  obtain ⟨α, β, x, rfl⟩ := pt_eta u; rfl

theorem dot_c (u : EV 5) : u ⬝ᵥ pt 1 0 0 = u 0 := by
  have := pt_dot (u 0) (u 1) 1 0 (tl u) 0
  rw [pt_self] at this; rw [this]; simp

theorem dot_p (u : EV 5) : u ⬝ᵥ pt 0 1 0 = u 1 := by
  have := pt_dot (u 0) (u 1) 0 1 (tl u) 0
  rw [pt_self] at this; rw [this]; simp

section point

variable {lam σ c q : EV 5} {b : Fin 3 → EV 5}

theorem dd (u : EV 5) (x : EV 3) : u ⬝ᵥ (∑ k, x k • b k) = ∑ k, x k * (u ⬝ᵥ b k) := by
  rw [dotProduct_sum]; exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]

theorem lam_T (cl : lam ⬝ᵥ c = 0) (bl : ∀ k, lam ⬝ᵥ b k = 0) (N : EV 5) (α β : ℝ) (x : EV 3) : lam ⬝ᵥ (Tm c N b *ᵥ pt α β x) = β * (lam ⬝ᵥ N) := by
  simp [Tm_pt, dotProduct_add, dd, cl, bl]

theorem sig_T (cs : σ ⬝ᵥ c = 1) (bs : ∀ k, σ ⬝ᵥ b k = 0) (N : EV 5) (α β : ℝ) (x : EV 3) : σ ⬝ᵥ (Tm c N b *ᵥ pt α β x) = α + β * (1 + σ ⬝ᵥ N) := by
  simp [Tm_pt, dotProduct_add, dd, cs, bs]; ring

/-- the placing map p_0 ↦ c, p_1 ↦ c + N is injective when N is not in the hyperplane of K -/
theorem T_inj (cl : lam ⬝ᵥ c = 0) (cs : σ ⬝ᵥ c = 1) (bl : ∀ k, lam ⬝ᵥ b k = 0) (bs : ∀ k, σ ⬝ᵥ b k = 0) (bi : LinearIndependent ℝ b) {N : EV 5} (h : lam ⬝ᵥ N ≠ 0) (u : EV 5) (e : Tm c N b *ᵥ u = 0) : u = 0 := by
  obtain ⟨α, β, x, rfl⟩ := pt_eta u
  have h1 := lam_T cl bl N α β x
  rw [e, dotProduct_zero] at h1
  obtain rfl : β = 0 := (mul_eq_zero.1 h1.symm).resolve_right h
  have h2 := sig_T cs bs N α 0 x
  rw [e, dotProduct_zero, zero_mul, add_zero] at h2
  rw [← h2] at e ⊢
  simp only [Tm_pt, zero_smul, zero_add] at e
  rw [show x = 0 from funext (Fintype.linearIndependent_iff.1 bi x e)]
  funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i

theorem T_det (cl : lam ⬝ᵥ c = 0) (cs : σ ⬝ᵥ c = 1) (bl : ∀ k, lam ⬝ᵥ b k = 0) (bs : ∀ k, σ ⬝ᵥ b k = 0) (bi : LinearIndependent ℝ b) {N : EV 5} (h : lam ⬝ᵥ N ≠ 0) : IsUnit (Tm c N b).det := by
  refine isUnit_iff_ne_zero.2 fun q => ?_
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 q
  exact v0 (T_inj cl cs bl bs bi h v hv)

/-- with p_1 = c + e q the vertex of the slab is its limit in the hyperplane of K plus a multiple of q -/
theorem T_split (e : ℝ) (u : EV 5) : Tm c (e • q) b *ᵥ u = Tm c 0 b *ᵥ u + (e * u 1) • q := by
  conv_lhs => rw [← pt_self u, Tm_pt]
  conv_rhs => rw [← pt_self u, Tm_pt]
  show _ = _ + (e * u 1) • q
  module

theorem T_zero (u : EV 5) : Tm c 0 b *ᵥ u = Tm c q b *ᵥ pt (u 0 + u 1) 0 (tl u) := by
  conv_lhs => rw [← pt_self u, Tm_pt]
  rw [Tm_pt]; module

theorem T_q : Tm c q b *ᵥ pt (-1) 1 0 = q := by rw [Tm_pt]; simp

/-- THE RESTRICTION TO THE SPAN OF K_j of a facet form of the slab, extended by 0 at q. It does not depend on u -/
noncomputable def res (c q : EV 5) (b : Fin 3 → EV 5) (φ : EV 5) : EV 5 := pt (φ 0) (φ 0) (tl φ) ᵥ* (Tm c q b)⁻¹

theorem res_T (h : IsUnit (Tm c q b).det) (φ : EV 5) (α β : ℝ) (x : EV 3) : res c q b φ ⬝ᵥ (Tm c q b *ᵥ pt α β x) = φ 0 * (α + β) + tl φ ⬝ᵥ x := by
  rw [res, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec, pt_dot]; ring

theorem res_q (h : IsUnit (Tm c q b).det) (φ : EV 5) : res c q b φ ⬝ᵥ q = 0 := by
  have := res_T h φ (-1) 1 0
  rw [T_q] at this; rw [this]; simp

theorem res_zero (h : IsUnit (Tm c q b).det) (φ u : EV 5) : res c q b φ ⬝ᵥ (Tm c 0 b *ᵥ u) = φ 0 * (u 0 + u 1) + tl φ ⬝ᵥ tl u := by
  rw [T_zero (q := q), res_T h, add_zero]

theorem form_ext {T : Matrix (Fin 5) (Fin 5) ℝ} (h : IsUnit T.det) {p p' : EV 5} (e : ∀ u, p ⬝ᵥ (T *ᵥ u) = p' ⬝ᵥ (T *ᵥ u)) : p = p' := by
  refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
  have := e (T⁻¹ *ᵥ (p - p'))
  rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec] at this
  rw [sub_dotProduct, this, sub_self]

/-- the facet form of the placed slab times e·lam(q): the restriction and u φ(q) = φ(p_1) - φ(p_0) -/
noncomputable def fo (lam c q : EV 5) (b : Fin 3 → EV 5) (e : ℝ) (φ : EV 5) : EV 5 := (e * (lam ⬝ᵥ q)) • res c q b φ + (φ 1 - φ 0) • lam

theorem fo_T (cl : lam ⬝ᵥ c = 0) (bl : ∀ k, lam ⬝ᵥ b k = 0) (h : IsUnit (Tm c q b).det) (e : ℝ) (φ u : EV 5) : fo lam c q b e φ ⬝ᵥ (Tm c (e • q) b *ᵥ u) = (e * (lam ⬝ᵥ q)) * (φ ⬝ᵥ u) := by
  have l0 : lam ⬝ᵥ (Tm c 0 b *ᵥ u) = 0 := by
    have := lam_T cl bl 0 (u 0) (u 1) (tl u)
    rwa [pt_self, dotProduct_zero, mul_zero] at this
  have e1 : φ ⬝ᵥ u = φ 0 * u 0 + φ 1 * u 1 + tl φ ⬝ᵥ tl u := by
    conv_lhs => rw [← pt_self φ, ← pt_self u, pt_dot]
  rw [T_split, fo, dotProduct_add, dotProduct_smul, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, res_zero h, res_q h, l0, e1]
  simp only [smul_eq_mul]; ring

/-- the placed slab is a polytope with the forms `fo` -/
theorem placed (cl : lam ⬝ᵥ c = 0) (cs : σ ⬝ᵥ c = 1) (bl : ∀ k, lam ⬝ᵥ b k = 0) (bs : ∀ k, σ ⬝ᵥ b k = 0) (bi : LinearIndependent ℝ b) (h : 0 < lam ⬝ᵥ q) {e : ℝ} (e0 : 0 < e) {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV 5} {m : Φ → EV 5} (P : Pol x m) :
    Pol (fun w => Tm c (e • q) b *ᵥ x w) fun k => fo lam c q b e (m k) := by
  have u0 := T_det cl cs bl bs bi h.ne'
  have ne : lam ⬝ᵥ (e • q) ≠ 0 := by rw [dotProduct_smul, smul_eq_mul]; exact (mul_pos e0 h).ne'
  have u1 := T_det cl cs bl bs bi ne
  have k0 : 0 < e * (lam ⬝ᵥ q) := mul_pos e0 h
  let A : EV 5 ≃ₗ[ℝ] EV 5 := LinearEquiv.ofBijective (Tm c (e • q) b).mulVecLin ⟨(injective_iff_map_eq_zero _).2 fun u hu => T_inj cl cs bl bs bi ne u hu, fun z => ⟨(Tm c (e • q) b)⁻¹ *ᵥ z, by show Tm c (e • q) b *ᵥ ((Tm c (e • q) b)⁻¹ *ᵥ z) = z; rw [mulVec_mulVec, mul_nonsing_inv _ u1, one_mulVec]⟩⟩
  have Q : Pol (fun w => Tm c (e • q) b *ᵥ x w) fun k => (e * (lam ⬝ᵥ q))⁻¹ • fo lam c q b e (m k) := PT4.Jl.pol_lin P A (fun p => (e * (lam ⬝ᵥ q))⁻¹ • fo lam c q b e p) fun p u => by
    show _ ⬝ᵥ (Tm c (e • q) b *ᵥ u) = _
    rw [smul_dotProduct, fo_T cl bl u0, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ k0.ne', one_mul]
  have := PT4.Jl.pol_scale Q (k := fun _ => 1) (a := fun _ => e * (lam ⬝ᵥ q)) (fun _ => one_pos) fun _ => k0
  convert this using 1
  · funext w; exact (one_smul ℝ _).symm
  · funext k; rw [smul_smul, mul_inv_cancel₀ k0.ne', one_smul]

/-- VERTICES GO INTO THE RELATIVE INTERIOR OF K_j. A slab vertex z off the end K_j has a positive multiple of p_0; each lateral form grows from z to p_1 + x; so the limit c + x is a positive combination of all vertices of K_j, and each other facet form of X is positive there -/
theorem inside {W Φ W' Φ' U : Type} [Fintype W] [Fintype Φ] [Fintype W'] [Fintype Φ'] [Fintype U] {x : W → EV 5} {m : Φ → EV 5} {x' : W' → EV 5} {m' : Φ' → EV 5} (P : Pol x m) (P' : Pol x' m') {f : Φ} {f0 f1 : Φ'} {D' : U → EV 3} {e : U → W} {e' : U → W'}
    (hx : ∀ v, x (e v) = c + ∑ k, D' v k • b k) (hf : ∀ w, m f ⬝ᵥ x w = 0 → ∃ v, w = e v) (hx' : ∀ v, x' (e' v) = pt 0 1 (D' v)) (hf' : ∀ w, m' f1 ⬝ᵥ x' w = 0 → ∃ v, w = e' v) (m0 : m' f0 = pt 0 1 0) (m1 : m' f1 = pt 1 0 0)
    (gr : ∀ k, k ≠ f0 → k ≠ f1 → m' k ⬝ᵥ pt 1 0 0 < m' k ⬝ᵥ pt 0 1 0) {w : W'} (hw : m' f1 ⬝ᵥ x' w ≠ 0) {k : Φ} (hk : k ≠ f) : 0 < m k ⬝ᵥ (Tm c 0 b *ᵥ x' w) := by
  classical
  let L : EV 5 → ℝ := fun u => m k ⬝ᵥ (Tm c 0 b *ᵥ u)
  have La : ∀ u v, L (u + v) = L u + L v := fun u v => by simp only [L, mulVec_add, dotProduct_add]
  have Ls : ∀ (a : ℝ) u, L (a • u) = a * L u := fun a u => by simp only [L, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have Lsum : ∀ (ι : Type) (_ : Fintype ι) (g : ι → EV 5), L (∑ i, g i) = ∑ i, L (g i) := fun ι hι g => map_sum (⟨⟨L, La⟩, Ls⟩ : EV 5 →ₗ[ℝ] ℝ) g (@Finset.univ ι hι)
  have LK : ∀ v, L (x' (e' v)) = m k ⬝ᵥ x (e v) := fun v => by show m k ⬝ᵥ _ = _; rw [hx', Tm_pt, hx]; simp
  have aα : 0 < x' w 0 := by
    have := PT4.Jl.pol_pos P' hw
    rw [m1, dotProduct_comm, dot_c] at this; exact this
  have bβ : 0 ≤ x' w 1 := by
    have := P'.nn f0 w
    rw [m0, dotProduct_comm, dot_p] at this; exact this
  -- the point p_1 + x
  let z : EV 5 := pt 0 (x' w 0 + x' w 1) (tl (x' w))
  have Lz : L z = L (x' w) := by
    show m k ⬝ᵥ _ = m k ⬝ᵥ _
    congr 1
    conv_rhs => rw [← pt_self (x' w), Tm_pt]
    rw [Tm_pt]; module
  have zf : ∀ k', m' k' ⬝ᵥ z = m' k' ⬝ᵥ x' w + x' w 0 * (m' k' ⬝ᵥ pt 0 1 0 - m' k' ⬝ᵥ pt 1 0 0) := fun k' => by
    have : z = x' w + x' w 0 • (pt 0 1 0 - pt 1 0 0) := by
      conv_rhs => rw [← pt_self (x' w)]
      funext i; refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · show (0 : ℝ) = x' w 0 + x' w 0 * (0 - 1); ring
      · show x' w 0 + x' w 1 = x' w 1 + x' w 0 * (1 - 0); ring
      · show tl (x' w) i = tl (x' w) i + x' w 0 * (0 - 0); ring
    rw [this, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have z1 : m' f1 ⬝ᵥ z = 0 := by rw [m1, pt_dot]; simp
  have zp : ∀ k', k' ≠ f1 → 0 < m' k' ⬝ᵥ z := fun k' h => by
    rw [zf]
    by_cases h0 : k' = f0
    · rw [h0, m0, pt_dot, pt_dot, dotProduct_comm, dot_p]; simp; linarith
    · have := mul_pos aα (sub_pos.2 (gr k' h0 h)); have := P'.nn k' w; linarith
  -- a small part of the sum of all vertices of the end is taken away
  let s : EV 5 := ∑ v, x' (e' v)
  have s1 : m' f1 ⬝ᵥ s = 0 := by
    rw [dotProduct_sum]; exact Finset.sum_eq_zero fun v _ => by rw [hx', m1, pt_dot]; simp
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ k', 0 ≤ m' k' ⬝ᵥ z - t * (m' k' ⬝ᵥ s) := by
    have : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k', 0 ≤ m' k' ⬝ᵥ z - t * (m' k' ⬝ᵥ s) := by
      refine Filter.eventually_all.2 fun k' => ?_
      by_cases h : k' = f1
      · exact Filter.Eventually.of_forall fun t => by rw [h, z1, s1]; simp
      · have c0 : Filter.Tendsto (fun t : ℝ => m' k' ⬝ᵥ z - t * (m' k' ⬝ᵥ s)) (nhds 0) (nhds (m' k' ⬝ᵥ z - 0 * (m' k' ⬝ᵥ s))) := (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
        rw [zero_mul, sub_zero] at c0
        exact ((c0.eventually (lt_mem_nhds (zp k' h))).filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
    obtain ⟨t, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, h1⟩
  obtain ⟨a, a0, ha⟩ := P'.comp (z - t • s) fun k' => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; exact ht k'
  have az : ∀ i, 0 ≤ a i * L (x' i) := fun i => by
    by_cases h : m' f1 ⬝ᵥ x' i = 0
    · obtain ⟨v, rfl⟩ := hf' i h
      rw [LK]; exact mul_nonneg (a0 _) (P.nn _ _)
    · have E := congrArg (m' f1 ⬝ᵥ ·) ha
      simp only [dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul] at E
      rw [z1, s1, mul_zero, sub_zero] at E
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (a0 i) (P'.nn f1 i)).1 E.symm i (Finset.mem_univ i)
      rw [(mul_eq_zero.1 this).resolve_right h, zero_mul]
  obtain ⟨v0, hv0⟩ : ∃ v, m k ⬝ᵥ x (e v) ≠ 0 := by
    by_contra q; push Not at q
    obtain ⟨r, hr⟩ := P.kf f (m k) fun i hi => by obtain ⟨v, rfl⟩ := hf i hi; exact q v
    exact hk (P.jf f k r hr)
  have sp : 0 < L s := by
    rw [Lsum U _]
    exact Finset.sum_pos' (fun v _ => by rw [LK]; exact P.nn _ _) ⟨v0, Finset.mem_univ _, by rw [LK]; exact PT4.Jl.pol_pos P hv0⟩
  have e1 : L z = t * L s + ∑ i, a i * L (x' i) := by
    have : z = t • s + ∑ i, a i • x' i := by rw [← ha]; abel
    rw [this, La, Ls, Lsum W' _]; exact congrArg _ (Finset.sum_congr rfl fun i _ => Ls _ _)
  show 0 < L (x' w)
  rw [← Lz, e1]
  have := mul_pos t0 sp; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => az i; linarith

end point

/-- **Step 10.a.** -/
theorem change_short {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V U : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] {σ : S → EV 5} {l c : J → S → EV 5} {b : J → S → Fin 3 → EV 5} {D : ∀ j, S → V j → EV 3} {D' : ∀ j, S → U j → EV 3}
    (σr : ∀ a, Continuous fun y => σ y a) (cr : ∀ j a, Continuous fun y => c j y a) (br : ∀ j k a, Continuous fun y => b j y k a) (cl : ∀ j y, l j y ⬝ᵥ c j y = 0) (cs : ∀ j y, σ y ⬝ᵥ c j y = 1) (bl : ∀ j y k, l j y ⬝ᵥ b j y k = 0) (bs : ∀ j y k, σ y ⬝ᵥ b j y k = 0)
    (bi : ∀ j y, LinearIndependent ℝ (b j y)) (X : Core {f : S → ℝ | Continuous f} σ l fun y j v => c j y + ∑ k, D' j y v k • b j y k) (Q : ∀ j, SlabGrow (D j) (D' j)) : ExtM {f : S → ℝ | Continuous f} l fun y j v => c j y + ∑ k, D j y v k • b j y k := by
  have hF := PT4.Jl.cont_cls S
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5, σ0⟩ := X
  classical
  choose Wj Φj iW iΦ xj mj Zj eb et f0 f1 FM x0 x1 mb m1 z0 z1 i0 i1 gr using Q
  let F : Set (S → ℝ) := {f : S → ℝ | Continuous f}
  -- q is the sum of the vertex vectors
  let p : S → EV 5 := fun y => ∑ w, x y w
  have lr : ∀ j, CV F (l j) := fun j => by have := P.lr (f j); simpa only [q2] using this
  have pr : CV F p := CV.sum hF P.xr
  have lp : ∀ y j, 0 < l j y ⬝ᵥ p y := fun y j => by
    rw [dotProduct_sum, ← q2]
    obtain ⟨w, hw⟩ := (P.pol y).nz (f j)
    exact Finset.sum_pos' (fun w _ => (P.pol y).nn _ _) ⟨w, Finset.mem_univ w, hw⟩
  have σp : ∀ y, 0 ≤ σ y ⬝ᵥ p y := fun y => by
    show 0 ≤ σ y ⬝ᵥ ∑ w, x y w
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun w _ => (σ0 y w).le
  by_cases neS : IsEmpty S
  · have all : ∀ h : S → ℝ, h ∈ F := fun h => by have e : h = fun _ => 0 := funext fun y => (neS.false y).elim; rw [e]; exact cls_zero hF
    exact ⟨Σ j, V j, J, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun j w => w.1 = j, fun j v => ⟨j, v⟩, id, ⟨fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun _ _ => all _, fun _ _ => all _⟩,
      fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun j w => ⟨fun h => by obtain ⟨i, v⟩ := w; obtain rfl : i = j := h; exact ⟨v, rfl⟩, fun ⟨v, h⟩ => by rw [h]; rfl⟩,
      fun j a b h => eq_of_heq (Sigma.mk.inj h).2, fun i j n w h h' => n (h.symm.trans h')⟩
  rw [not_isEmpty_iff] at neS
  obtain ⟨y0⟩ := neS
  have fi : Function.Injective f := fun a b h => by
    by_contra n
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) (P.pol y0) (f a)
    have := (P.tab _ _ _).1 hv
    exact q5 a b n _ this (h ▸ this)
  have dj : ∀ j w, Zj j (f0 j) w → ¬ Zj j (f1 j) w := fun j w h h' => by
    obtain ⟨v, rfl⟩ := (z1 j w).1 h'
    have := ((FM j).tab y0 _ _).2 h
    rw [mb, x1, pt_dot] at this; simp at this
  have f01 : ∀ j, f0 j ≠ f1 j := fun j h => by
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) ((FM j).pol y0) (f0 j)
    have := ((FM j).tab _ _ _).1 hv
    exact dj j _ this (h ▸ this)
  -- φ(p_1) - φ(p_0) > 0
  have gp : ∀ j y k, k ≠ f1 j → 0 < mj j y k 1 - mj j y k 0 := fun j y k hk => by
    by_cases h : k = f0 j
    · rw [h, mb]; show (0 : ℝ) < 1 - 0; norm_num
    · have := gr j y k h hk; rw [dot_c, dot_p] at this; linarith
  have uT : ∀ j y, IsUnit (Tm (c j y) (p y) (b j y)).det := fun j y => T_det (cl j y) (cs j y) (bl j y) (bs j y) (bi j y) (lp y j).ne'
  have R : ∀ y j w, ¬ Zj j (f1 j) w → ∀ k, k ≠ f j → 0 < m y k ⬝ᵥ (Tm (c j y) 0 (b j y) *ᵥ xj j y w) := fun y j w hw k hk =>
    inside (P.pol y) ((FM j).pol y) (f := f j) (f0 := f0 j) (f1 := f1 j) (e := e j) (e' := et j) (q1 y j) (fun w h => (q3 j w).1 ((P.tab _ _ _).1 h)) (x1 j y) (fun w h => (z1 j w).1 (((FM j).tab _ _ _).1 h)) (mb j y) (m1 j y) (gr j y) (fun h => hw (((FM j).tab _ _ _).1 h)) hk
  -- continuity of the placing maps
  have Tc : ∀ j {N : S → EV 5}, CV F N → Continuous fun y => Tm (c j y) (N y) (b j y) := fun j N hN => by
    refine continuous_matrix fun i k => ?_
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
    · exact cr j i
    · exact (cr j i).add (hN i)
    · exact br j k i
  have rr : ∀ j k, CV F fun y => res (c j y) (p y) (b j y) (mj j y k) := fun j k => by
    have t := Tc j pr
    have Ic : Continuous fun y => (Tm (c j y) (p y) (b j y))⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (t.matrix_det.inv₀ fun y => (uT j y).ne_zero).smul t.matrix_adjugate
    have h : ∀ i, Continuous fun y => mj j y k i := (FM j).lr k
    have hc : Continuous fun y => pt (mj j y k 0) (mj j y k 0) (tl (mj j y k)) := continuous_pi fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      exacts [h 0, h 0, h i.succ.succ]
    exact fun a => continuous_pi_iff.1 (Continuous.matrix_vecMul hc Ic) a
  -- the vertices at u = 0, and their first order terms
  let zz : S → W ⊕ (Σ j, Wj j) → EV 5 := fun y => Sum.elim (x y) fun w => Tm (c w.1 y) 0 (b w.1 y) *ᵥ xj w.1 y w.2
  let ss : S → W ⊕ (Σ j, Wj j) → ℝ := fun y => Sum.elim (fun w => σ y ⬝ᵥ x y w) fun w => xj w.1 y w.2 1
  let gg : S → (Σ j, Φj j) → ℝ := fun y k => mj k.1 y k.2 1 - mj k.1 y k.2 0
  let rs : S → (Σ j, Φj j) → EV 5 := fun y k => res (c k.1 y) (p y) (b k.1 y) (mj k.1 y k.2)
  let Gd : Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → Prop := Sum.elim (fun k => Sum.elim (fun _ => False) fun w => k ≠ f w.1 ∧ ¬ Zj w.1 (f1 w.1) w.2)
    fun k => Sum.elim (fun w => k.2 ≠ f1 k.1 ∧ ¬ Z (f k.1) w) fun w => w.1 ≠ k.1 ∧ k.2 ≠ f1 k.1 ∧ ¬ Zj w.1 (f1 w.1) w.2
  let av : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => m y k ⬝ᵥ zz y w) (fun k => gg y k * (l k.1 y ⬝ᵥ zz y w)) k
  let bv : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => (σ y ⬝ᵥ p y) * (m y k ⬝ᵥ zz y w) + ss y w * (m y k ⬝ᵥ p y) + (-(m y k ⬝ᵥ p y)) * (σ y ⬝ᵥ zz y w))
    (fun k => (l k.1 y ⬝ᵥ p y) * (rs y k ⬝ᵥ zz y w) + gg y k * (ss y w * (l k.1 y ⬝ᵥ p y))) k
  have zr : ∀ w, CV F fun y => zz y w := by
    rintro (w | w)
    · exact P.xr w
    · exact fun a => continuous_pi_iff.1 ((Tc w.1 (N := fun _ => 0) fun _ => continuous_const).matrix_mulVec (continuous_pi ((FM w.1).xr w.2))) a
  have sr : ∀ w, (fun y => ss y w) ∈ F := by
    rintro (w | w)
    · exact CV.dot hF σr (P.xr w)
    · exact (FM w.1).xr w.2 1
  have gc : ∀ k, (fun y => gg y k) ∈ F := fun k => Continuous.sub ((FM k.1).lr k.2 1) ((FM k.1).lr k.2 0)
  have ar : ∀ k w, (fun y => av y k w) ∈ F := by
    rintro (k | k) w
    · exact (P.lr k).dot hF (zr w)
    · exact hF.mul _ (gc k) _ ((lr k.1).dot hF (zr w))
  have brr : ∀ k w, (fun y => bv y k w) ∈ F := by
    rintro (k | k) w
    · exact hF.add _ (hF.add _ (hF.mul _ (CV.dot hF σr pr) _ ((P.lr k).dot hF (zr w))) _ (hF.mul _ (sr w) _ ((P.lr k).dot hF pr))) _ (hF.mul _ (cls_neg hF ((P.lr k).dot hF pr)) _ (CV.dot hF σr (zr w)))
    · exact hF.add _ (hF.mul _ ((lr k.1).dot hF pr) _ ((rr k.1 k.2).dot hF (zr w))) _ (hF.mul _ (gc k) _ (hF.mul _ (sr w) _ ((lr k.1).dot hF pr)))
  have a0 : ∀ y k w, Gd k w → 0 < av y k w := by
    rintro y (k | k) (w | w) h
    · exact h.elim
    · exact R y w.1 w.2 h.2 k h.1
    · refine mul_pos (gp _ y _ h.1) ?_
      show 0 < l k.1 y ⬝ᵥ x y w
      rw [← q2]; exact PT4.Jl.pol_pos (P.pol y) fun q => h.2 ((P.tab _ _ _).1 q)
    · refine mul_pos (gp _ y _ h.2.1) ?_
      show 0 < l k.1 y ⬝ᵥ _
      rw [← q2]; exact R y w.1 w.2 h.2.2 _ fun q => h.1 (fi q).symm
  -- one continuous small number u
  obtain ⟨M, MF, M0, hM⟩ := big hF (ι := {r : (Φ ⊕ (Σ j, Φj j)) × (W ⊕ (Σ j, Wj j)) // Gd r.1 r.2}) (a := fun y r => bv y r.1.1 r.1.2) (b := fun y r => av y r.1.1 r.1.2) (fun r => brr _ _) (fun r => ar _ _) fun y r => a0 y _ _ r.2
  let ε : S → ℝ := fun y => (M y)⁻¹
  have ε0 : ∀ y, 0 < ε y := fun y => inv_pos.2 (M0 y)
  have εr : ε ∈ F := hF.inv _ MF fun y => (M0 y).ne'
  have cond : ∀ y k w, Gd k w → 0 < av y k w + ε y * bv y k w := fun y k w h => by
    have h1 := mul_pos (ε0 y) (hM y ⟨(k, w), h⟩)
    have h2 : ε y * M y = 1 := inv_mul_cancel₀ (M0 y).ne'
    have h3 : ε y * (bv y k w + M y * av y k w) = av y k w + ε y * bv y k w := by linear_combination (av y k w) * h2
    rw [← h3]; exact h1
  -- C = T X and the placed slabs
  let X' : S → W → EV 5 := fun y w => sh (σ y) (ε y • p y) (x y w)
  let M' : S → Φ → EV 5 := fun y k => sf (σ y) (ε y • p y) (m y k)
  let u : S → ∀ j, Wj j → EV 5 := fun y j w => Tm (c j y) (ε y • p y) (b j y) *ᵥ xj j y w
  let n : S → ∀ j, Φj j → EV 5 := fun y j k => fo (l j y) (c j y) (p y) (b j y) (ε y) (mj j y k)
  have k1 : ∀ y, 0 < 1 + σ y ⬝ᵥ (ε y • p y) := fun y => by
    rw [dotProduct_smul, smul_eq_mul]; have := mul_nonneg (ε0 y).le (σp y); linarith
  have k2 : ∀ y j, 0 < ε y * (l j y ⬝ᵥ p y) := fun y j => mul_pos (ε0 y) (lp y j)
  have PX : ∀ y, Pol (X' y) (M' y) := fun y => pol_sh (P.pol y) (k1 y)
  have PY : ∀ y j, Pol (u y j) (n y j) := fun y j => placed (cl j y) (cs j y) (bl j y) (bs j y) (bi j y) (lp y j) (ε0 y) ((FM j).pol y)
  have eX : ∀ y w, xA (X' y) (u y) w = zz y w + (ε y * ss y w) • p y := by
    rintro y (w | w)
    · show sh _ _ _ = _
      simp only [sh, smul_smul, zz, ss, Sum.elim_inl]; rw [mul_comm]
    · exact T_split _ _
  have key : ∀ y k w, lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w = av y k w + ε y * bv y k w := by
    rintro y (k | k) w
    · rw [eX]
      show sf _ _ _ ⬝ᵥ _ = _
      simp only [sf, av, bv, Sum.elim_inl, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    · rw [eX]
      show fo _ _ _ _ _ _ ⬝ᵥ _ = _
      have r0 := res_q (uT k.1 y) (mj k.1 y k.2)
      simp only [fo, av, bv, gg, rs, Sum.elim_inr, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, r0]; ring
  have pos : ∀ y k w, Gd k w → 0 < lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w := fun y k w h => by rw [key]; exact cond y k w h
  have tX : ∀ y k w, M' y k ⬝ᵥ X' y w = 0 ↔ Z k w := fun y k w => by
    show sf _ _ _ ⬝ᵥ sh _ _ _ = 0 ↔ _
    rw [sh_dot, mul_eq_zero, or_iff_right (k1 y).ne']; exact P.tab y k w
  have tY : ∀ y j k w, n y j k ⬝ᵥ u y j w = 0 ↔ Zj j k w := fun y j k w => by
    show fo _ _ _ _ _ _ ⬝ᵥ (Tm _ _ _ *ᵥ _) = 0 ↔ _
    rw [fo_T (cl j y) (bl j y) (uT j y), mul_eq_zero, or_iff_right (k2 y j).ne']; exact (FM j).tab y k w
  -- the end of the slab at p_1 is T K_j
  have mt : ∀ y j v, X' y (e j v) = u y j (et j v) := fun y j v => by
    show sh _ _ _ = Tm _ _ _ *ᵥ _
    have s1 : σ y ⬝ᵥ (c j y + ∑ k, D' j y v k • b j y k) = 1 := by rw [dotProduct_add, dd, cs]; simp [bs]
    rw [q1, x1, Tm_pt, sh, s1]; module
  have hf : ∀ y j, ∃ r : ℝ, 0 < r ∧ n y j (f1 j) = -(r • M' y (f j)) := fun y j => by
    refine ⟨1, one_pos, ?_⟩
    have r1 : res (c j y) (p y) (b j y) (pt 1 0 0) = σ y - ((σ y ⬝ᵥ p y) / (l j y ⬝ᵥ p y)) • l j y := form_ext (uT j y) fun q => by
      obtain ⟨α, β, z, rfl⟩ := pt_eta q
      rw [res_T (uT j y), sub_dotProduct, smul_dotProduct, lam_T (cl j y) (bl j y), sig_T (cs j y) (bs j y), smul_eq_mul]
      have : tl (pt 1 0 0) = 0 := rfl
      rw [this, zero_dotProduct]
      show (1 : ℝ) * (α + β) + 0 = _
      have := (lp y j).ne'
      field_simp; ring
    show fo _ _ _ _ _ _ = -((1 : ℝ) • sf _ _ _)
    rw [m1, fo, r1, q2]
    show _ + ((0 : ℝ) - 1) • _ = _
    have e1 : (ε y * (l j y ⬝ᵥ p y)) • (σ y - ((σ y ⬝ᵥ p y) / (l j y ⬝ᵥ p y)) • l j y) = (ε y * (l j y ⬝ᵥ p y)) • σ y - (ε y * (σ y ⬝ᵥ p y)) • l j y := by
      rw [smul_sub, smul_smul]; congr 2
      have := (lp y j).ne'
      field_simp
    rw [e1]
    simp only [sf, dotProduct_smul, smul_eq_mul]; module
  -- the names: every vertex and every facet except the matched ends
  let W2 := W ⊕ {w : Σ j, Wj j // ¬ Zj w.1 (f1 w.1) w.2}
  let Φ2 := {k : Φ // ∀ j, k ≠ f j} ⊕ {k : Σ j, Φj j // k.2 ≠ f1 k.1}
  let ix : W2 → W ⊕ (Σ j, Wj j) := Sum.elim Sum.inl fun w => Sum.inr w.1
  let iy : Φ2 → Φ ⊕ (Σ j, Φj j) := Sum.elim (fun k => Sum.inl k.1) fun k => Sum.inr k.1
  let Z2 : Φ2 → W2 → Prop := Sum.elim (fun k => Sum.elim (fun w => Z k.1 w) fun _ => False) fun k => Sum.elim (fun w => ∃ v, w = e k.1.1 v ∧ Zj k.1.1 k.1.2 (et k.1.1 v)) fun w => ∃ w0, w.1 = ⟨k.1.1, w0⟩ ∧ Zj k.1.1 k.1.2 w0
  have PG : ∀ y, Pol (fun w : W2 => xA (X' y) (u y) (ix w)) fun k : Φ2 => lA (M' y) (n y) (iy k) := fun y => by
    let _ : Fintype {w // pV (W := W) (u y) (n y) f1 Finset.univ w} := Fintype.ofFinite _
    let _ : Fintype {k // pF (Φ := Φ) f f1 Finset.univ k} := Fintype.ofFinite _
    have G := multi_glue (f := f) (t := f1) (by norm_num) (PX y) (PY y) fi (hf y) (fun j w hw => ?_) (fun j w' hw => ?_) (fun j k hk w hw => ?_) (fun j k hk w hw => ?_) (fun i j hij k hk w hw => ?_) Finset.univ inferInstance inferInstance
    · refine pol_via G (fun w => match w with | ⟨.inl w, _⟩ => .inl w | ⟨.inr w, h⟩ => .inr ⟨w, fun q => h.2 ((tY y _ _ _).2 q)⟩) ⟨?_, ?_⟩ (fun k => match k with | ⟨.inl k, h⟩ => .inl ⟨k, fun j => h j (Finset.mem_univ j)⟩ | ⟨.inr k, h⟩ => .inr ⟨k, h.2⟩) ⟨?_, ?_⟩ ?_ ?_
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl := Sum.inl.inj q; rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w, trivial⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, fun q => w.2 ((tY y _ _ _).1 q)⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inl.inj q); rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w.1, fun j _ => w.2 j⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, w.2⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ <;> rfl
      · rintro ⟨w | w, h⟩ <;> rfl
    · obtain ⟨v, rfl⟩ := (q3 j w).1 ((tX y _ _).1 hw)
      exact ⟨et j v, (tY y _ _ _).2 ((z1 _ _).2 ⟨v, rfl⟩), mt y j v⟩
    · obtain ⟨v, rfl⟩ := (z1 j w').1 ((tY y _ _ _).1 hw)
      exact ⟨e j v, (tX y _ _).2 ((q3 _ _).2 ⟨v, rfl⟩), (mt y j v).symm⟩
    · exact pos y (.inl k) (.inr ⟨j, w⟩) ⟨hk, fun q => hw ((tY y _ _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inl w) ⟨hk, fun q => hw ((tX y _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inr ⟨i, w⟩) ⟨hij, hk, fun q => hw ((tY y _ _ _).2 q)⟩
  have e2 : ∀ j v, ¬ Zj j (f1 j) (eb j v) := fun j v => dj j _ ((z0 j _).2 ⟨v, rfl⟩)
  have c3 : ∀ j (w : W2), Z2 (.inr ⟨⟨j, f0 j⟩, f01 j⟩) w ↔ ∃ v, w = .inr ⟨⟨j, eb j v⟩, e2 j v⟩ := by
    rintro j (w | w)
    · refine iff_of_false ?_ (by simp)
      rintro ⟨v, -, h⟩
      exact dj j _ h ((z1 j _).2 ⟨v, rfl⟩)
    · constructor
      · rintro ⟨w0, h, h'⟩
        obtain ⟨v, rfl⟩ := (z0 j w0).1 h'
        exact ⟨v, congrArg Sum.inr (Subtype.ext h)⟩
      · rintro ⟨v, h⟩
        exact ⟨eb j v, congrArg Subtype.val (Sum.inr.inj h), (z0 j _).2 ⟨v, rfl⟩⟩
  have pe : CV F fun y => ε y • p y := PT4.Jl.CV.smul hF εr pr
  refine ⟨W2, Φ2, inferInstance, inferInstance, fun y w => xA (X' y) (u y) (ix w), fun y k => lA (M' y) (n y) (iy k), Z2, fun j v => .inr ⟨⟨j, eb j v⟩, e2 j v⟩, fun j => .inr ⟨⟨j, f0 j⟩, f01 j⟩, ⟨PG, ?_, ?_, ?_⟩, ?_, ?_, c3, ?_, ?_⟩
  · rintro y (k | k) (w | w)
    · exact tX y _ _
    · exact iff_of_false (pos y (.inl k.1) (.inr w.1) ⟨k.2 _, w.2⟩).ne' not_false
    · by_cases h : Z (f k.1.1) w
      · obtain ⟨v, rfl⟩ := (q3 _ w).1 h
        show n y k.1.1 k.1.2 ⬝ᵥ X' y _ = 0 ↔ ∃ v', _ ∧ _
        rw [mt, tY]
        exact ⟨fun q => ⟨v, rfl, q⟩, fun ⟨v', a, b⟩ => by rw [q4 _ a]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inl w) ⟨k.2, h⟩).ne' fun ⟨v, a, _⟩ => h ((q3 _ _).2 ⟨v, a⟩)
    · by_cases h : w.1.1 = k.1.1
      · obtain ⟨⟨i, w⟩, h1⟩ := w
        obtain ⟨⟨j, k⟩, h2⟩ := k
        obtain rfl : i = j := h
        show n y i k ⬝ᵥ u y i w = 0 ↔ ∃ w0, (⟨i, w⟩ : Σ j, Wj j) = ⟨i, w0⟩ ∧ _
        rw [tY]
        exact ⟨fun q => ⟨w, rfl, q⟩, fun ⟨w0, a, b⟩ => by rw [eq_of_heq (Sigma.mk.inj a).2]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inr w.1) ⟨h, k.2, w.2⟩).ne' fun ⟨w0, a, _⟩ => h (congrArg Sigma.fst a)
  · rintro (w | w)
    · exact CV.shr hF σr pe (P.xr w)
    · exact fun a => continuous_pi_iff.1 ((Tc w.1.1 pe).matrix_mulVec (continuous_pi ((FM w.1.1).xr w.1.2))) a
  · rintro (k | k)
    · exact CV.sfr hF σr pe (P.lr _)
    · exact fun a => ((Continuous.mul εr (CV.dot hF (lr k.1.1) pr)).mul (rr k.1.1 k.1.2 a)).add ((gc k.1).mul (lr k.1.1 a))
  · intro y j v
    show Tm _ _ _ *ᵥ _ = _
    rw [x0, Tm_pt]; module
  · intro y j
    show fo _ _ _ _ _ _ = _
    have : pt 0 0 0 = 0 := by funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
    have r0 : res (c j y) (p y) (b j y) (pt 0 1 0) = 0 := by
      show pt 0 0 0 ᵥ* _ = 0
      rw [this, zero_vecMul]
    rw [mb, fo, r0]
    show _ + ((1 : ℝ) - 0) • _ = _
    simp
  · intro j a b h
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact i0 j (eq_of_heq (Sigma.mk.inj this).2)
  · intro i j ij w h h'
    obtain ⟨v, rfl⟩ := (c3 i w).1 h
    obtain ⟨v', h2⟩ := (c3 j _).1 h'
    exact ij (congrArg Sigma.fst (congrArg Subtype.val (Sum.inr.inj h2)))

end MarkedFacetsShort.ChangeOfFacets
