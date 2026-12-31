/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.VertexCountsNearStars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition A.3 with the lock (H3) as it is printed

=== SOURCE
Proposition A.3 of the paper with the definition before it, and the conditions (H1), (H2), (H3) of Section 4. (H3), the lock: "let w_a be vectors, one for each name of a vertex, and t_k, k ∈ K, forms on a space of dimension d+1 with t_k(w_a) ≥ 0, and t_k(w_a) = 0 exactly if the vertex a lies on the facet q_k. Then there are a point y ∈ S, a linear bijection Ψ from E to this space, and numbers c_a > 0 such that Ψ takes the vertex vector x_a(y) of R_y to c_a w_a for all a."

=== HAND PROOF
(i) Hosts whose lock has the further clause on subfields (`FServedCard`) are hosts with the printed lock: leave the clause out. So a star that is good with the clause is good without it, and (i) follows from `proposition_A_3_i`, because the closure of the interior grows with the set.
(ii), first claim. Let ε > 0 serve for the star (h, p). Let (h', p') be a star whose coefficients differ from those of (h, p) by less than ε/2. A regular family of stars nearer than ε/2 to (h', p') is nearer than ε to (h, p). So it has hosts with exactly n vertices for every n from some number on. Hence ε/2 serves for (h', p').
(ii), second claim. Let M be the rational matrix that takes the new forms to the old ones, with the positive rational factors b_i. A regular family near the new star goes by M and the b_i to a regular family near the old one, if it is near enough; this uses only that the map is continuous. Take the hosts R_y of that family, and carry them forward by the inverse of M. The number of the vertices and the table of the vertices and facets do not change. (H1) and (H2) are kept, because the inverse of M is rational. (H3): the condition on the vectors w_a and the forms t_k speaks of the table only, so the lock of the hosts R_y gives y, Ψ and c_a; compose Ψ with M.

=== FIDELITY
`HostsCard E H n h p` : the family of stars h_y, p_{i,y} over the basic set has hosts with exactly n vertices. It is `FServedCard` WITHOUT the clause on subfields of ℝ, so the last part is (H3) word by word. The space of w and t is ℝ^m, m = d + 1, the space E of the stars in coordinates; a space of dimension d + 1 is ℝ^m after a choice of a basis. (H1): the vertices x_{y,u}, the facet forms -h_y, p_{i,y}, f_{y,σ} (`Pol`, `fct`), one table Z for all y, and regular vertex vectors up to positive factors. (H2): the third and the fourth clause.
`HostsLarge`: there is n₁ such that the family has hosts with exactly n vertices for every n ≥ n₁. `EveryLargeStar`: a star with hosts with every large number of vertices; ε comes before the basic set and the family, and n₁ after them, as in the print.
`printed_i`: here the dimension of E is r + 5, so d = r + 4 ≥ 4. "Every neighbourhood of p⁰ contains a non-empty open set of lists" is written as: p⁰ lies in the closure of the interior.
`printed_ii_near`: "each star near σ": there is a neighbourhood of (h, p); both h and p are free. `printed_ii_image`: M is any invertible matrix with rational entries (`RQ` is the field of the rational numbers in ℝ), with positive rational factors b_i at the forms p_i.
These three theorems are the whole of Proposition A.3, with no further clause in (H3). No cited theorem and no hypothesis beyond the statement. Theorems of the same names with `proposition_A_3` are the versions with the clause on subfields, which Theorem K uses.
-/

namespace MarkedFacets.VertexCounts.PrintedLock

open Module Matrix Filter Topology PT4.Ari
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Pa (iv iv_mul mul_iv eqm box box1 box_nhds)
open PT4.Fa (Reg.dot Reg.iv RQ reg_rq su_iv)

/-- **Hosts with exactly `n` vertices**, with (H1), (H2) and (H3) as printed: a family of cones over the basic set, each with exactly `n` vertices, with one table `Z` of vertices and facets and regular vertex vectors, up to positive factors. The last clause is the lock (H3): vectors `w` and forms `t` with the incidences of the facets `σ` are the image of the vertex vectors of one host. -/
def HostsCard {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (n : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ (U S : Type) (_ : Fintype U) (_ : Fintype S) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    Fintype.card U = n ∧ (∀ y, Pol (x y) (fct (h y) (p y) (f y))) ∧
    (∀ y g u, fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), ∀ u, 0 < c u ∧ Ψ (x y u) = c u • w u

/-- the family has such hosts for every number `n` from some number on -/
def HostsLarge {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ n1 : ℕ, ∀ n, n1 ≤ n → HostsCard E H n h p

/-- **A star that has hosts with every large number of vertices**: there is one `ε > 0` such that each regular family of stars over a non-empty basic set, with coefficients nearer than `ε`, has hosts with exactly `n` vertices for every `n` from some number on; this number may depend on the family -/
def EveryLargeStar {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → HostsLarge E H h p

/-- hosts whose lock has the clause on subfields are hosts with the printed lock -/
theorem hostsCard_of {m : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {I : Type} [Fintype I] {h : Basic E H → EV m} {p : Basic E H → I → EV m} (D : FServedCard E H n h p) : HostsCard E H n h p := by
  obtain ⟨U, S, i1, i2, x, f, Z, h0, h1, h2, h3, h4, h5, h6⟩ := D
  refine ⟨U, S, i1, i2, x, f, Z, h0, h1, h2, h3, h4, h5, fun w t ht => ?_⟩
  obtain ⟨y, Ψ, c, hc, -⟩ := h6 w t ht
  exact ⟨y, Ψ, fun u => (c u)⁻¹, fun u => ⟨inv_pos.2 (hc u).1, by rw [(hc u).2, smul_smul, inv_mul_cancel₀ (hc u).1.ne', one_smul]⟩⟩

/-- the same for stars -/
theorem everyLargeStar_of {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarLarge h p) : EveryLargeStar h p := by
  obtain ⟨S, ε, e, k⟩ := G
  refine ⟨S, ε, e, fun s _ E H hne hj pj a b c d => ?_⟩
  obtain ⟨n1, hn⟩ := k s E H hne hj pj a b c d
  exact ⟨n1, fun n q => hostsCard_of (hn n q)⟩

/-- a regular linear change and positive factors carry hosts to hosts with the same number of vertices -/
theorem HostsCard.gl {s : Type} {E H : Finset (MvPolynomial s ℚ)} {N m : ℕ} {I : Type} [Fintype I] {h h' : Basic E H → EV m} {p p' : Basic E H → I → EV m} (D : HostsCard E H N h' p')
    {M : Basic E H → Matrix (Fin m) (Fin m) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : HostsCard E H N h p := by
  obtain ⟨U, S, _, _, x, f, Z, hN, h1, h2, h3, h4, hL, h5⟩ := D
  obtain ⟨f', g1, g2, g3⟩ := gl_core h1 h2 h3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  refine ⟨U, S, inferInstance, inferInstance, _, f', Z, hN, g1, g2, g3, h4, fun u => ?_, fun w t ht => ?_⟩
  · obtain ⟨κ, k0, hk⟩ := hL u
    refine ⟨κ, k0, fun i => ?_⟩
    have : ∀ y, κ y * (eqm (Md y)).symm (x y u) i = iv (M y) i ⬝ᵥ fun a => κ y * x y u a := fun y => by
      have : (fun a => κ y * x y u a) = κ y • x y u := rfl
      rw [this, dotProduct_smul, smul_eq_mul]; rfl
    simp only [this]
    exact Reg.dot (Reg.iv Mr Md i) hk
  · obtain ⟨y, Ψ, c, hc⟩ := h5 w t ht
    exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (hc u).2⟩⟩

/-- **Proposition A.3 (i)**, with (H3) as printed. Near each list `p0` as in Theorem 4.2 there is a non-empty open set of lists `p` for which `h0` with the forms `p_i + c_i(p) h0` is a star that has hosts with every large number of vertices. Here `d = r + 4`. -/
theorem printed_i (r : ℕ) (I : Type) [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) (c : (I → EV (r + 5)) → I → ℝ) (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p) (hs : Star h0 fun e => p0 e + c p0 e • h0) :
    p0 ∈ closure (interior {p : I → EV (r + 5) | EveryLargeStar h0 fun e => p e + c p e • h0}) :=
  closure_mono (interior_mono fun _ hp => everyLargeStar_of hp) (proposition_A_3_i r I h0 p0 c hc hs)

/-- **Proposition A.3 (ii), the first claim**, with (H3) as printed. If a star has hosts with every large number of vertices, then so has each star near it; the form `h` and the forms `p` may both change. -/
theorem printed_ii_near {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : EveryLargeStar h p) :
    ∀ᶠ σ in 𝓝 (h, p), Star σ.1 σ.2 → EveryLargeStar σ.1 σ.2 := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have key : ∀ {x y z : ℝ}, |x - y| < ε / 2 → |y - z| < ε / 2 → |x - z| < ε := fun {x y z} a b =>
    ((abs_sub_le x y z).trans_lt (add_lt_add a b)).trans_eq (add_halves ε)
  have near : ∀ f : EV m × (I → EV m) → ℝ, Continuous f → ∀ᶠ σ in 𝓝 (h, p), |f σ - f (h, p)| < ε / 2 := fun f hf => by
    have := hf.continuousAt.eventually (Metric.ball_mem_nhds (f (h, p)) (half_pos ε0))
    simpa [Real.dist_eq] using this
  have e1 : ∀ᶠ σ : EV m × (I → EV m) in 𝓝 (h, p), ∀ a, |σ.1 a - h a| < ε / 2 :=
    eventually_all.2 fun a => near (fun σ => σ.1 a) ((continuous_apply a).comp continuous_fst)
  have e2 : ∀ᶠ σ : EV m × (I → EV m) in 𝓝 (h, p), ∀ e a, |σ.2 e a - p e a| < ε / 2 :=
    eventually_all.2 fun e => eventually_all.2 fun a => near (fun σ => σ.2 e a) ((continuous_apply a).comp ((continuous_apply e).comp continuous_snd))
  filter_upwards [e1, e2] with σ h1 h2 S
  exact ⟨S, ε / 2, half_pos ε0, fun s _ E K hne hj pj ah ap nh np =>
    H s E K hne hj pj ah ap (fun y a => key (nh y a) (h1 a)) fun y e a => key (np y e a) (h2 e a)⟩

/-- **Proposition A.3 (ii), the second claim**, with (H3) as printed. The image of the star under a rational linear bijection, also after its forms are multiplied by positive rational numbers `b e`. The matrix `M` takes the new forms to the old ones. -/
theorem printed_ii_image {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : EveryLargeStar h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0)
    (Ma : ∀ i j, M i j ∈ RQ) {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : EveryLargeStar h' p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have c1 : Continuous fun h : EV m => h ᵥ* M := continuous_pi fun j => show Continuous fun h : EV m => ∑ i, h i * M i j by fun_prop
  have c2 : Continuous fun (p : I → EV m) e => b e • (p e ᵥ* M) := by
    refine continuous_pi fun e => ?_
    exact (c1.comp (continuous_apply e)).const_smul (b e)
  have n1 : {q : EV m | ∀ a, |(q ᵥ* M) a - h a| < ε} ∈ 𝓝 h' := by
    have := box_nhds (ι := Unit) (fun _ => h' ᵥ* M) ε0
    have c3 : Continuous fun (q : EV m) (_ : Unit) => q ᵥ* M := continuous_pi fun _ => c1
    refine (c3.continuousAt.eventually this).mono fun q hq a => ?_
    rw [← hh]; exact hq () a
  have n2 : {q : I → EV m | ∀ e a, |(b e • (q e ᵥ* M)) a - p e a| < ε} ∈ 𝓝 p' := by
    have := box_nhds (fun e => b e • (p' e ᵥ* M)) ε0
    refine (c2.continuousAt.eventually this).mono fun q hq e a => ?_
    rw [← hp]; exact hq e a
  obtain ⟨ε1, e1, B1⟩ := box1 n1
  obtain ⟨ε2, e2, B2⟩ := box n2
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV m), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  obtain ⟨n1, hn⟩ := H s E H' hne (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV m), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact ⟨n1, fun n q => (hn n q).gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]⟩

end MarkedFacets.VertexCounts.PrintedLock
