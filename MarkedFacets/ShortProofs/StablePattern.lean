/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.ConstantPattern

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. x° is a finite list of vectors that spans a space of dimension d + 1 and on which some form is positive. A vertex form of a list is a form
that is non-negative on the list and whose zeros in the list span a hyperplane; the pattern is the list of the zero sets of the vertex forms. Suppose
that for each vertex form of x° with zero set T the vectors of x with names in T have rank at most d. Then for x near x° the lists x and x° have the
same pattern.

Old sets persist. Let T be the zero set of a vertex form of x°, and let B ⊆ T name a basis of the span of the x°_T. For x near x° the vectors x_B are
independent, and by hypothesis they span all x_T. The form det(x_B, ·), with the sign for which it is positive on x° outside T, is continuous in x. So
for x near x° it is positive at all names outside T, and it is 0 on T. So T is a zero set of a vertex form of x. There are finitely many sets T.

No new sets. Suppose that new sets occur for lists arbitrarily near x°. As there are finitely many sets of names, one new set S occurs for a sequence
of lists that converges to x°. For each list of the sequence take a vertex form with the zero set S, scaled to norm 1. A subsequence of these forms
converges. Its limit ψ has norm 1, is non-negative on x° and is 0 on x°_S.

Suppose that the zeros of ψ in x° have rank below d. Then there is a form χ that is 0 on them and is not a multiple of ψ. After a change of sign it is
negative at some vector of x°, because x° spans the space. Take ψ + sχ with s from 0 up to the first value at which one more vector of x° becomes a
zero. This form is non-negative on x°, it is not 0, and its zeros have a larger span. After finitely many such steps the zeros have rank d. So there
is an old set T ⊇ S, the zero set of a vertex form of x°.

By the first part T is also a zero set of a vertex form of x, for x near x°. The vectors x_S span a hyperplane, because S is a zero set for x, and x_T
spans a hyperplane that contains it. So the two hyperplanes are equal, and the two forms are positive multiples of each other. So S = T, and S was not
new.

=== STATEMENTS
* st_pattern : E is any normed space of finite dimension, U a finite set of names, and x0 a list in E that spans E. For all x in a neighbourhood of
  x0: if for each vertex form ψ of x0 the vectors of x with names in the zero set of ψ have rank at most dim E - 1, then x and x0 have the same
  pattern (`SamePat`, the zero sets of the vertex forms are the same sets of names). This is the statement of the paper with d + 1 = dim E. The
  hypothesis that some form is positive on x0 is kept from the paper and is not used. The proof gets the convergent subsequence from the compactness
  of the unit sphere, where the text subdivides a cube.
-/

open Module Filter Topology PaperM

namespace MarkedFacetsShort.StablePattern

variable {U E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section det

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- the form `det(v, ·)` -/
noncomputable def detForm (e : Basis (Option κ) ℝ E) (v : κ → E) : Dual ℝ E := e.det.toMultilinearMap.toLinearMap (fun o => o.elim 0 v) none

omit [FiniteDimensional ℝ E] in
theorem detForm_apply (e : Basis (Option κ) ℝ E) (v : κ → E) (y : E) : detForm e v y = e.det fun o => o.elim y v := by
  show e.det (Function.update _ none y) = _
  congr 1
  funext o
  rcases o with _ | k
  · simp
  · rw [Function.update_of_ne (by simp)]; rfl

theorem detForm_zero (e : Basis (Option κ) ℝ E) (v : κ → E) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range v)) : detForm e v y = 0 := by
  have : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (detForm e v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    show detForm e v (v k) = 0
    rw [detForm_apply]
    exact e.det.map_eq_zero_of_eq _ (i := none) (j := some k) rfl (by simp)
  exact this hy

theorem detForm_ne (e : Basis (Option κ) ℝ E) {v : κ → E} (hv : LinearIndependent ℝ v) : detForm e v ≠ 0 := by
  intro h
  have c : finrank ℝ E = Fintype.card κ + 1 := by rw [finrank_eq_card_basis e, Fintype.card_option]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span ℝ (Set.range v) := by
    by_contra k
    push Not at k
    have : Submodule.span ℝ (Set.range v) = ⊤ := eq_top_iff.2 fun y _ => k y
    have q := finrank_span_eq_card hv
    rw [this, finrank_top] at q; omega
  have li : LinearIndependent ℝ (fun o : Option κ => o.elim y v) := linearIndependent_option.2 ⟨hv, hy⟩
  have sp := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_option, c])
  have := ((e.is_basis_iff_det).1 ⟨li, sp⟩).ne_zero
  apply this
  rw [← detForm_apply, h]; rfl

theorem detForm_cont (e : Basis (Option κ) ℝ E) (a : κ → U) (u : U) : Continuous fun x : U → E => detForm e (x ∘ a) (x u) := by
  simp only [detForm_apply, Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have c : Continuous (e.coord i) := (e.coord i).continuous_of_finiteDimensional
  rcases j with _ | k
  · exact c.comp (continuous_apply u)
  · exact c.comp (continuous_apply (a k))

end det

/-- an old zero set persists: the signed determinant of a basis of it is a vertex form of the near list -/
theorem old_persists [Finite U] {x0 : U → E} {ψ : Dual ℝ E} (h : IsVF x0 ψ) :
    ∀ᶠ x in 𝓝 x0, finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x0 u) = 0})) + 1 ≤ finrank ℝ E → ∃ φ, IsVF x φ ∧ {u | φ (x u) = 0} = {u | ψ (x0 u) = 0} := by
  classical
  set T : Set U := {u | ψ (x0 u) = 0} with hT
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℝ (fun u : T => x0 u)
  have : Finite κ := Finite.of_injective a ia
  have := Fintype.ofFinite κ
  have rg : Set.range (fun u : T => x0 u) = x0 '' T := by ext y; simp
  have cd : Fintype.card κ + 1 = finrank ℝ E := by
    have := h.2.2
    rw [← hT, ← rg, ← sp, finrank_span_eq_card li] at this; exact this
  let e : Basis (Option κ) ℝ E := (finBasis ℝ E).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, cd]))
  let b : κ → U := fun k => a k
  have li0 : LinearIndependent ℝ (x0 ∘ b) := li
  -- at x0 the determinant is a multiple of ψ
  obtain ⟨c, hc⟩ := h.uniq (φ := detForm e (x0 ∘ b)) fun u hu => detForm_zero e _ (by
    have : x0 u ∈ Submodule.span ℝ (Set.range fun u : T => x0 u) := Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
    rw [← sp] at this; exact this)
  have c0 : c ≠ 0 := by rintro rfl; exact detForm_ne e li0 (by rw [hc, zero_smul])
  have e1 : ∀ᶠ x in 𝓝 x0, ∀ u, u ∉ T → 0 < c * detForm e (x ∘ b) (x u) := eventually_all.2 fun u => eventually_imp_distrib_left.2 fun hu => by
    refine (isOpen_lt continuous_const (continuous_const.mul (detForm_cont e b u))).mem_nhds ?_
    show 0 < c * detForm e (x0 ∘ b) (x0 u)
    rw [hc, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 c0) (lt_of_le_of_ne (h.2.1 u) (Ne.symm hu))
  have e2 : ∀ᶠ x in 𝓝 x0, LinearIndependent ℝ (x ∘ b) := by
    have : Continuous fun x : U → E => x ∘ b := by fun_prop
    exact this.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds li0)
  filter_upwards [e1, e2] with x h1 h2 hr
  have sub : Submodule.span ℝ (Set.range (x ∘ b)) ≤ Submodule.span ℝ (x '' T) := Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨b k, (a k).2, rfl⟩)
  have fr := finrank_span_eq_card h2
  have eq : Submodule.span ℝ (Set.range (x ∘ b)) = Submodule.span ℝ (x '' T) := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have z : ∀ u ∈ T, detForm e (x ∘ b) (x u) = 0 := fun u hu => detForm_zero e _ (by rw [eq]; exact Submodule.subset_span ⟨u, hu, rfl⟩)
  have zs : {u | (c • detForm e (x ∘ b)) (x u) = 0} = T := Set.ext fun u => by
    show c * _ = 0 ↔ _
    exact ⟨fun k => by by_contra q; exact (h1 u q).ne' k, fun k => by rw [z u k, mul_zero]⟩
  refine ⟨c • detForm e (x ∘ b), ⟨smul_ne_zero c0 (detForm_ne e h2), fun u => ?_, ?_⟩, zs⟩
  · by_cases q : u ∈ T
    · show 0 ≤ c * _; rw [z u q, mul_zero]
    · exact (h1 u q).le
  · rw [zs, ← eq, fr, cd]

/-- tilting: a non-negative form that is not 0 and kills `S` gives a vertex form whose zero set contains `S` -/
theorem tilt [Finite U] {x0 : U → E} (hs : Submodule.span ℝ (Set.range x0) = ⊤) (S : Set U) (h : ∃ ψ : Dual ℝ E, ψ ≠ 0 ∧ (∀ u, 0 ≤ ψ (x0 u)) ∧ ∀ u ∈ S, ψ (x0 u) = 0) :
    ∃ ψ, IsVF x0 ψ ∧ S ⊆ {u | ψ (x0 u) = 0} := by
  classical
  -- a largest zero set
  let P : Set (Set U) := {Z | ∃ ψ : Dual ℝ E, ψ ≠ 0 ∧ (∀ u, 0 ≤ ψ (x0 u)) ∧ S ⊆ Z ∧ {u | ψ (x0 u) = 0} = Z}
  obtain ⟨Z, ⟨ψ, p0, pn, pS, rfl⟩, mx⟩ : ∃ Z, Maximal (· ∈ P) Z := by
    obtain ⟨ψ, a, b, c⟩ := h
    exact (Set.toFinite P).exists_maximal ⟨_, ψ, a, b, fun u hu => c u hu, rfl⟩
  refine ⟨ψ, IsVF.of_uniq p0 pn fun φ hφ => ?_, pS⟩
  by_contra np
  -- φ, up to sign, is negative somewhere, because the list spans
  obtain ⟨η, hη, nη, u0, hu0⟩ : ∃ η : Dual ℝ E, (∀ u, ψ (x0 u) = 0 → η (x0 u) = 0) ∧ (¬ ∃ c : ℝ, η = c • ψ) ∧ ∃ u, η (x0 u) < 0 := by
    have : ∃ u, φ (x0 u) ≠ 0 := by
      by_contra k
      push Not at k
      exact np ⟨0, by rw [zero_smul]; exact LinearMap.ext_on_range hs fun u => k u⟩
    obtain ⟨u, hu⟩ := this
    rcases lt_or_gt_of_ne hu with q | q
    · exact ⟨φ, hφ, np, u, q⟩
    · refine ⟨-φ, fun u hu => by rw [LinearMap.neg_apply, hφ u hu, neg_zero], ?_, u, by rw [LinearMap.neg_apply]; linarith⟩
      rintro ⟨c, hc⟩
      exact np ⟨-c, by ext y; have := LinearMap.congr_fun hc y; simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢; linarith⟩
  -- increase the multiple of η until another zero appears
  have := Fintype.ofFinite U
  obtain ⟨u1, h1, m1⟩ := (Finset.univ.filter fun u => η (x0 u) < 0).exists_min_image (fun u => ψ (x0 u) / -η (x0 u)) ⟨u0, by simp [hu0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 m1
  have ps1 : 0 < ψ (x0 u1) := lt_of_le_of_ne (pn u1) fun k => by have := hη u1 k.symm; linarith
  set t := ψ (x0 u1) / -η (x0 u1) with ht
  have t0 : 0 < t := div_pos ps1 (by linarith)
  have z1 : (ψ + t • η) (x0 u1) = 0 := by
    show ψ (x0 u1) + t * η (x0 u1) = 0
    have : η (x0 u1) ≠ 0 := h1.ne
    rw [ht]; field_simp; ring
  have new : {u | (ψ + t • η) (x0 u) = 0} ∈ P := by
    refine ⟨ψ + t • η, fun k => nη ⟨-t⁻¹, ?_⟩, fun u => ?_, fun u hu => ?_, rfl⟩
    · ext y
      have : ψ y + t * η y = 0 := LinearMap.congr_fun k y
      show η y = -t⁻¹ * ψ y
      rw [eq_neg_of_add_eq_zero_left this]; field_simp
    · show 0 ≤ ψ (x0 u) + t * η (x0 u)
      rcases lt_or_ge (η (x0 u)) 0 with q | q
      · have := m1 u q
        rw [le_div_iff₀ (by linarith)] at this; linarith
      · have := pn u; positivity
    · have : ψ (x0 u) = 0 := pS hu
      show ψ (x0 u) + t * η (x0 u) = 0
      rw [this, hη u this, mul_zero, add_zero]
  have := mx new fun u (hu : ψ (x0 u) = 0) => show ψ (x0 u) + t * η (x0 u) = 0 by rw [hu, hη u hu, mul_zero, add_zero]
  exact ps1.ne' (this z1)

/-- zero sets of vertex forms of near lists lie in old ones: limits of unit forms -/
theorem new_in_old [Finite U] {x0 : U → E} (hs : Submodule.span ℝ (Set.range x0) = ⊤) (S : Set U) :
    ∀ᶠ x in 𝓝 x0, (∃ φ, IsVF x φ ∧ {u | φ (x u) = 0} = S) → ∃ ψ, IsVF x0 ψ ∧ S ⊆ {u | ψ (x0 u) = 0} := by
  by_contra k
  -- a sequence of lists with the same extra set S
  obtain ⟨xs, lim, hx⟩ := exists_seq_forall_of_frequently (not_eventually.1 k)
  simp only [Classical.not_imp] at hx
  choose φ hφ using fun n => (hx n).1
  -- unit forms
  let f : ℕ → E →L[ℝ] ℝ := fun n => (‖(φ n).toContinuousLinearMap‖)⁻¹ • (φ n).toContinuousLinearMap
  have nz : ∀ n, 0 < ‖(φ n).toContinuousLinearMap‖ := fun n => norm_pos_iff.2 fun q => (hφ n).1.1 (by ext y; exact congrArg (fun g : E →L[ℝ] ℝ => g y) q)
  have f1 : ∀ n, f n ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (nz n).ne']
  obtain ⟨g, hg, r, hr, lg⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).tendsto_subseq f1
  have lx : ∀ u, Tendsto (fun n => f (r n) (xs (r n) u)) atTop (𝓝 (g (x0 u))) := fun u => by
    have a : Tendsto (fun n => xs (r n) u) atTop (𝓝 (x0 u)) := ((continuous_apply u).tendsto x0).comp (lim.comp hr.tendsto_atTop)
    exact (isBoundedBilinearMap_apply.continuous.tendsto (g, x0 u)).comp (lg.prodMk_nhds a)
  have fv : ∀ n u, f n (xs n u) = (‖(φ n).toContinuousLinearMap‖)⁻¹ * φ n (xs n u) := fun n u => rfl
  refine (hx 0).2 (tilt hs S ⟨g.toLinearMap, fun q => ?_, fun u => ?_, fun u hu => ?_⟩)
  · have : g = 0 := by ext y; exact LinearMap.congr_fun q y
    rw [this] at hg; simp at hg
  · exact ge_of_tendsto' (lx u) fun n => by rw [fv]; exact mul_nonneg (inv_pos.2 (nz _)).le ((hφ _).1.2.1 u)
  · refine tendsto_nhds_unique (lx u) ?_
    have : ∀ n, f (r n) (xs (r n) u) = 0 := fun n => by
      have : u ∈ {u | φ (r n) (xs (r n) u) = 0} := by rw [(hφ (r n)).2]; exact hu
      rw [fv, show φ (r n) (xs (r n) u) = 0 from this, mul_zero]
    simp only [this]; exact tendsto_const_nhds

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_pattern [Finite U] (x0 : U → E) (hs : Submodule.span ℝ (Set.range x0) = ⊤) (_hp : ∃ ψ : Dual ℝ E, ∀ u, 0 < ψ (x0 u)) :
    ∀ᶠ x in 𝓝 x0, (∀ ψ, IsVF x0 ψ → finrank ℝ (Submodule.span ℝ (x '' {u | ψ (x0 u) = 0})) + 1 ≤ finrank ℝ E) → SamePat x x0 := by
  have e1 : ∀ᶠ x in 𝓝 x0, ∀ T : Set U, ∀ ψ, IsVF x0 ψ → {u | ψ (x0 u) = 0} = T → finrank ℝ (Submodule.span ℝ (x '' T)) + 1 ≤ finrank ℝ E → ∃ φ, IsVF x φ ∧ {u | φ (x u) = 0} = T :=
    eventually_all.2 fun T => by
      by_cases k : ∃ ψ, IsVF x0 ψ ∧ {u | ψ (x0 u) = 0} = T
      · obtain ⟨ψ, h, rfl⟩ := k
        exact (old_persists h).mono fun x hx _ _ _ => hx
      · exact Eventually.of_forall fun x ψ h1 h2 => (k ⟨ψ, h1, h2⟩).elim
  have e2 : ∀ᶠ x in 𝓝 x0, ∀ S : Set U, (∃ φ, IsVF x φ ∧ {u | φ (x u) = 0} = S) → ∃ ψ, IsVF x0 ψ ∧ S ⊆ {u | ψ (x0 u) = 0} := eventually_all.2 fun S => new_in_old hs S
  filter_upwards [e1, e2] with x h1 h2 hr T
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨ψ, hψ, sub⟩ := h2 _ ⟨φ, hφ, rfl⟩
    obtain ⟨φ', hφ', e⟩ := h1 _ ψ hψ rfl (hr ψ hψ)
    -- both forms have the same hyperplane
    obtain ⟨c, hc⟩ := hφ.uniq (φ := φ') fun u hu => by
      have : u ∈ {u | φ' (x u) = 0} := by rw [e]; exact sub hu
      exact this
    have c0 : c ≠ 0 := by rintro rfl; exact hφ'.1 (by rw [hc, zero_smul])
    refine ⟨ψ, hψ, ?_⟩
    rw [← e, hc]
    ext u
    show c * φ (x u) = 0 ↔ φ (x u) = 0
    rw [mul_eq_zero, or_iff_right c0]
  · rintro ⟨ψ, hψ, rfl⟩
    exact h1 _ ψ hψ rfl (hr ψ hψ)

end MarkedFacetsShort.StablePattern
