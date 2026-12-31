/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.WindowSentences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`star_map`. The map is linear. h(e + h(e)u_0) = h(e) - h(e) = 0, so h ∘ B = -t. If B(c, f, t) = 0, then t = 0 and e + h(e)u_0 = 0; since u_0 is not in E_0, h(e) = 0 and e = 0. So B is injective, and the dimensions are equal.
`star_coordinates`. Take u with h(u) = -1 and all p_i(u) > 0. Let y_i be a point of the facet i of Φ that is on no other facet, z = Σ y_i and c = Σ p_i. There are at least two forms p_i, because their common kernel in ker h is 0. So h(z) = 0 and all p_i(z) > 0. Let L be the space h = c = 0, of dimension r + 3. No p_i is 0 on L: on ker h it would be a multiple of c, but it is 0 at
y_i and c(y_i) > 0, and p_i(z) > 0. So there is a vector g of L at which no p_i is 0. Take coordinates f of L in which g is the first unit vector, and B(c, f, t) = c z/c(z) + f + t u. Then h = -t, p_i(1,0,0) > 0, p_i(0,0,1) = p_i(u) > 0, p_i(g) ≠ 0. On Φ the form c = Σ p_i is ≥ 0, and it is 0 only at the apex, because Φ is pointed.

=== FIDELITY
Printed (Appendix A.5, "Coordinates for stars"): "Choose a vector u_0 ∈ E [...] h⁰(u_0) < 0 and p¹_i(u_0) > 0, and a [...] hyperplane E_0 of E with u_0 ∉ E_0. By the definition of a star some vector satisfies these inequalities, and they are strict, so a rational one does too. For h near h⁰, scaled by h(u_0) = -1, the map e ↦ e + h(e)u_0 takes E_0 to ker h. On E_0 we take [...] linear coordinates (c,f), f ∈ ℝ^{r+3}, such that for h⁰ the cone Φ lies in c > 0 apart from its apex and contains
the point c=1, f=0 in its interior. Let e ∈ E_0 be the point with the coordinates (c,f). Then B_h(c,f,t) = e + h(e)u_0 + tu_0 is a linear bijection [...] h ∘ B_h = -t, p_i ∘ B_h = c + m^i·f + s_i° t, m^i ∈ ℝ^{r+3}, s_i° > 0. After a [...] linear change of f we have m^i_1 ≠ 0 for all i."
Lean: `star_map` is the sentence on B_h for every form h with h(u_0) = -1, with the printed formula; the coordinates of E_0 are an injective linear map ι. `star_coordinates` gives such coordinates for each star; `IsStar` is the definition of a star of the library, for forms on E. "With a suitable positive factor at each p_i" are the numbers a_i. That (1, 0, 0) is an interior point of Φ is a_i > 0.
That u_0, E_0 and the coordinates can be taken rational and serve all stars near the given one is `star_coordinates_near` in StarCoordinatesRational.lean. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `star_map` SAME as the sentence on B_h; that B_h depends regularly on h is read from the formula. `star_coordinates` is a step and was not read.

=== STATEMENTS
`star_map` `star_coordinates`
-/

open Module Matrix Topology PaperM

namespace MarkedFacets.Marked

variable {r : ℕ}

section every
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coordinates `B_h`.** Let `ι` be linear coordinates `(c, f)` of a hyperplane `E₀` of `E`, `u₀` a vector outside of `E₀`, and `h` a form with `h(u₀) = -1`. The map `(c, f, t) ↦ e + h(e) u₀ + t u₀`, `e = ι(c, f)`, is a linear bijection `ℝ × ℝ^{r+3} × ℝ → E`, `h` is `-t` in these coordinates,
and `e ↦ e + h(e) u₀` takes `E₀` to the kernel of `h`. -/
theorem star_map (hE : finrank ℝ E = r + 5) (ι : ℝ × FV r →ₗ[ℝ] E) (hι : Function.Injective ι) (u0 : E) (h : E →L[ℝ] ℝ) (hu : h u0 = -1) (ou : u0 ∉ LinearMap.range ι) :
    ∃ B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] E, (∀ v, B v = ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 + v.2.2 • u0) ∧ (∀ v, h (B v) = -v.2.2) ∧ ∀ e : ℝ × FV r, h (ι e + h (ι e) • u0) = 0 := by
  let L : (ℝ × FV r × ℝ) →ₗ[ℝ] E :=
    { toFun := fun v => ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 + v.2.2 • u0
      map_add' := fun v w => by
        have : ι ((v + w).1, (v + w).2.1) = ι (v.1, v.2.1) + ι (w.1, w.2.1) := by rw [← map_add]; rfl
        rw [this, map_add, add_smul, Prod.snd_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c v => by
        have : ι ((c • v).1, (c • v).2.1) = c • ι (v.1, v.2.1) := by rw [← map_smul]; rfl
        rw [this, map_smul, Prod.smul_snd, Prod.smul_snd, smul_assoc, smul_assoc, ← smul_add, ← smul_add]; rfl }
  have k : ∀ e : ℝ × FV r, h (ι e + h (ι e) • u0) = 0 := fun e => by rw [map_add, map_smul, hu]; simp
  have hL : ∀ v, h (L v) = -v.2.2 := fun v => by
    show h (ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 + v.2.2 • u0) = _
    rw [map_add, k, map_smul, hu]; simp
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have t0 : v.2.2 = 0 := by have := hL v; rw [hv, map_zero] at this; linarith
    have e : ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 = 0 := by
      have : ι (v.1, v.2.1) + h (ι (v.1, v.2.1)) • u0 + v.2.2 • u0 = 0 := hv
      rwa [t0, zero_smul, add_zero] at this
    have c0 : h (ι (v.1, v.2.1)) = 0 := by
      by_contra q
      refine ou ⟨-(h (ι (v.1, v.2.1)))⁻¹ • (v.1, v.2.1), ?_⟩
      rw [map_smul, eq_neg_of_add_eq_zero_left e, smul_neg, neg_smul, neg_neg, smul_smul]
      conv_lhs => rw [show h (-(h (ι (v.1, v.2.1)) • u0)) = h (ι (v.1, v.2.1)) by rw [← eq_neg_of_add_eq_zero_left e]]
      rw [inv_mul_cancel₀ q, one_smul]
    rw [c0, zero_smul, add_zero] at e
    obtain ⟨a, b⟩ := Prod.mk.inj (show (v.1, v.2.1) = ((0 : ℝ), (0 : FV r)) from hι (e.trans (map_zero ι).symm))
    exact Prod.ext a (Prod.ext b t0)
  have fr : finrank ℝ (ℝ × FV r × ℝ) = finrank ℝ E := by rw [hE]; simp; ring
  exact ⟨LinearEquiv.ofBijective L ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr).1 inj⟩, fun _ => rfl, hL, k⟩

variable {I : Type} [Fintype I]

/-- **Coordinates for stars, (A.8).** For each star `(h; p)` in a space of dimension `r + 5` there are linear coordinates `(c, f, t)`, `f ∈ ℝ^{r+3}`, with `h = -t` and `p_i = a_i (c + m^i·f + s_i t)`, `a_i > 0`, `s_i > 0` and `m^i_1 ≠ 0` for all `i`; the cone
`Φ = {h = 0, p ≥ 0}` lies in `c > 0` apart from its apex and has the point `c = 1, f = 0` in its interior. -/
theorem star_coordinates (hE : finrank ℝ E = r + 5) {h : E →L[ℝ] ℝ} {p : I → E →L[ℝ] ℝ} (S : IsStar (h : E →ₗ[ℝ] ℝ) fun i => (p i : E →ₗ[ℝ] ℝ)) :
    ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] E) (a : I → ℝ) (m : I → FV r) (s : I → ℝ), (∀ v, h (B v) = -v.2.2) ∧ (∀ i v, p i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧
      (∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧ ∀ v, B v ≠ 0 → h (B v) = 0 → (∀ i, 0 ≤ p i (B v)) → 0 < v.1 := by
  classical
  obtain ⟨u', hu', pu'⟩ := S.up
  replace hu' : h u' < 0 := hu'
  replace pu' : ∀ i, 0 < p i u' := pu'
  -- the vector u with h(u) = -1
  obtain ⟨u, hu, pu⟩ : ∃ u, h u = -1 ∧ ∀ i, 0 < p i u := by
    have n : 0 < -(h u')⁻¹ := by have := inv_lt_zero.2 hu'; linarith
    refine ⟨(-(h u')⁻¹) • u', ?_, fun i => ?_⟩
    · rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hu'.ne]
    · rw [map_smul]; exact mul_pos n (pu' i)
  -- there are at least two forms
  have two : ∀ i : I, ∃ i', i' ≠ i := fun i => by
    by_contra q
    push Not at q
    have : Subsingleton I := ⟨fun a b => (q a).trans (q b).symm⟩
    have f : finrank ℝ (LinearMap.ker ((h : E →ₗ[ℝ] ℝ).prod (p i : E →ₗ[ℝ] ℝ))) = 0 := by
      rw [show LinearMap.ker ((h : E →ₗ[ℝ] ℝ).prod (p i : E →ₗ[ℝ] ℝ)) = ⊥ from (Submodule.eq_bot_iff _).2 fun y hy => by
        have e : ((h : E →ₗ[ℝ] ℝ) y, (p i : E →ₗ[ℝ] ℝ) y) = (0, 0) := hy
        exact S.pt y (congrArg Prod.fst e) fun j => by rw [Subsingleton.elim j i]; exact congrArg Prod.snd e]
      exact finrank_bot ℝ E
    have a := LinearMap.finrank_range_add_finrank_ker ((h : E →ₗ[ℝ] ℝ).prod (p i : E →ₗ[ℝ] ℝ))
    have b := Submodule.finrank_le (LinearMap.range ((h : E →ₗ[ℝ] ℝ).prod (p i : E →ₗ[ℝ] ℝ)))
    have c : finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  have nI : Nonempty I := by
    by_contra q
    rw [not_nonempty_iff] at q
    have a := LinearMap.finrank_range_add_finrank_ker (h : E →ₗ[ℝ] ℝ)
    rw [show LinearMap.ker (h : E →ₗ[ℝ] ℝ) = ⊥ from (Submodule.eq_bot_iff _).2 fun y hy => S.pt y hy fun j => (q.false j).elim, finrank_bot] at a
    have b := Submodule.finrank_le (LinearMap.range (h : E →ₗ[ℝ] ℝ))
    have c : finrank ℝ ℝ = 1 := finrank_self ℝ
    omega
  choose y y1 y2 y3 using S.fac
  replace y1 : ∀ i, h (y i) = 0 := y1
  replace y2 : ∀ i, p i (y i) = 0 := y2
  replace y3 : ∀ i i', i' ≠ i → 0 < p i' (y i) := y3
  have y4 : ∀ i i', 0 ≤ p i' (y i) := fun i i' => by
    by_cases q : i' = i
    · rw [q, y2]
    · exact (y3 i i' q).le
  -- the form c and the inner point
  let c : E →L[ℝ] ℝ := ∑ i, p i
  have cv : ∀ x, c x = ∑ i, p i x := fun x => by simp [c]
  let z : E := ∑ i, y i
  have hz : h z = 0 := by simp only [z, map_sum, y1, Finset.sum_const_zero]
  have pz : ∀ i, 0 < p i z := fun i => by
    obtain ⟨i', q⟩ := two i
    simp only [z, map_sum]
    exact Finset.sum_pos' (fun j _ => y4 j i) ⟨i', Finset.mem_univ _, y3 i' i q.symm⟩
  have cz : 0 < c z := by rw [cv]; exact Finset.sum_pos (fun i _ => pz i) Finset.univ_nonempty
  -- the space f
  let L : Submodule ℝ E := LinearMap.ker ((h : E →ₗ[ℝ] ℝ).prod (c : E →ₗ[ℝ] ℝ))
  have mL : ∀ {x}, x ∈ L ↔ h x = 0 ∧ c x = 0 := fun {x} => by
    show ((h : E →ₗ[ℝ] ℝ) x, (c : E →ₗ[ℝ] ℝ) x) = (0, 0) ↔ _; rw [Prod.mk.injEq]; rfl
  have fL : finrank ℝ L = finrank ℝ (FV r) := by
    have a := LinearMap.finrank_range_add_finrank_ker ((h : E →ₗ[ℝ] ℝ).prod (c : E →ₗ[ℝ] ℝ))
    have sur : LinearMap.range ((h : E →ₗ[ℝ] ℝ).prod (c : E →ₗ[ℝ] ℝ)) = ⊤ := LinearMap.range_eq_top.2 fun x => by
      refine ⟨-x.1 • u + ((x.2 + x.1 * c u) / c z) • z, Prod.ext ?_ ?_⟩
      · show h _ = x.1; rw [map_add, map_smul, map_smul, hu, hz]; simp
      · show c _ = x.2; rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]; field_simp; ring
    rw [sur, finrank_top, hE] at a
    have b : finrank ℝ (ℝ × ℝ) = 2 := by simp
    have b' : finrank ℝ (FV r) = r + 3 := by simp; ring
    have a' : 2 + finrank ℝ L = r + 5 := by rw [← b]; exact a
    omega
  -- a vector of this space at which no form is 0
  obtain ⟨g, hg⟩ : ∃ g : L, ∀ i, p i g ≠ 0 := by
    refine Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => (p i : E →ₗ[ℝ] ℝ) ∘ₗ L.subtype) fun i => ?_
    by_contra q
    push Not at q
    have c0 : 0 < c (y i) := by
      rw [cv]; obtain ⟨i', q⟩ := two i
      exact Finset.sum_pos' (fun j _ => y4 i j) ⟨i', Finset.mem_univ _, y3 i i' q⟩
    have := q ⟨z - (c z / c (y i)) • y i, mL.2 ⟨by rw [map_sub, map_smul, hz, y1]; simp, by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ c0.ne', sub_self]⟩⟩
    have e : p i (z - (c z / c (y i)) • y i) = 0 := this
    rw [map_sub, map_smul, y2, smul_zero, sub_zero] at e
    exact (pz i).ne' e
  let T0 : L ≃ₗ[ℝ] FV r := LinearEquiv.ofFinrankEq _ _ fL
  have g0 : T0 g ≠ 0 := fun q => by
    obtain ⟨i⟩ := nI
    refine hg i ?_
    rw [(LinearEquiv.map_eq_zero_iff T0).1 q]; exact map_zero (p i)
  have e0 : ((Pi.single 0 1, 0) : FV r) ≠ 0 := fun q => by
    have := congrFun (congrArg Prod.fst q) 0; simp at this
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) e0 g0
  let ι : ℝ × FV r →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ (FV r)).smulRight ((c z)⁻¹ • z) + L.subtype ∘ₗ T0.symm.toLinearMap ∘ₗ A.toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ (FV r)
  have ιv : ∀ v, ι v = v.1 • ((c z)⁻¹ • z) + (T0.symm (A v.2) : E) := fun v => rfl
  have hι : ∀ v, h (ι v) = 0 := fun v => by rw [ιv, map_add, map_smul, map_smul, hz, (mL.1 (T0.symm (A v.2)).2).1]; simp
  have cι : ∀ v, c (ι v) = v.1 := fun v => by rw [ιv, map_add, map_smul, map_smul, (mL.1 (T0.symm (A v.2)).2).2]; simp [cz.ne']
  have iι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun v hv => by
    have v1 : v.1 = 0 := by rw [← cι, hv, map_zero]
    have e := ιv v
    rw [hv, v1, zero_smul, zero_add] at e
    have e' : T0.symm (A v.2) = 0 := Subtype.ext e.symm
    exact Prod.ext v1 (by simpa using e')
  obtain ⟨B, B1, B2, -⟩ := star_map hE ι iι u h hu fun ⟨v, hv⟩ => by have := hι v; rw [hv, hu] at this; norm_num at this
  have B1' : ∀ v, B v = ι (v.1, v.2.1) + v.2.2 • u := fun v => by rw [B1, hι, zero_smul, add_zero]
  have inn : ∀ i, 0 < p i (B (1, 0, 0)) := fun i => by
    rw [B1', ιv]; simp only [map_zero, one_smul, zero_smul, add_zero, ZeroMemClass.coe_zero, map_smul]; exact mul_pos (inv_pos.2 cz) (pz i)
  have F : Frame B.symm h p := by
    refine ⟨fun v => B2 v, inn, fun x x0 h1 h2 => ?_, fun i => ?_, fun i => ?_⟩
    · obtain ⟨v, rfl⟩ := B.surjective x
      rw [LinearEquiv.symm_apply_apply]
      have t0 : v.2.2 = 0 := by have := B2 v; rw [h1] at this; linarith
      have : c (B v) = v.1 := by rw [B1', t0, zero_smul, add_zero, cι]
      rw [← this, cv]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h2 i) fun q => x0 (S.pt _ h1 fun i => ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 q.symm i (Finset.mem_univ i)
    · show 0 < p i (B (0, 0, 1)); rw [B1', show (((0, 0, 1) : ℝ × FV r × ℝ).1, ((0, 0, 1) : ℝ × FV r × ℝ).2.1) = 0 from rfl, map_zero, zero_add, one_smul]; exact pu i
    · show p i (B (0, (Pi.single 0 1, 0), 0)) ≠ 0
      rw [B1', ιv]
      simp only [zero_smul, zero_add, add_zero, hA, LinearEquiv.symm_apply_apply]; exact hg i
  have C := F.coord S
  refine ⟨B, fun i => p i (B (1, 0, 0)), fun i => (par B.symm (p i)).1, fun i => (par B.symm (p i)).2, B2, fun i v => ?_, fun i => ⟨inn i, C.spos i, C.m1 i⟩, fun v v0 h1 h2 => ?_⟩
  · exact (multiple_of_h (B := B.symm) (h := h) (fun v => B2 v) (p i) (inn i) 0).1 v
  · have := F.cpos (B v) v0 h1 h2
    rwa [LinearEquiv.symm_apply_apply] at this

end every

end MarkedFacets.Marked
