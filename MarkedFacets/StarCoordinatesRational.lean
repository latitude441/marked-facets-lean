/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StarCoordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Take the real coordinates of `star_coordinates` for the given star; their columns are the vectors g⁰: the images of the unit vectors of c, f and t. For columns g and a form h let B(h, g) be the printed map, with h scaled by h(u_0) = -1; it is continuous in (h, g) and in the vector where h(u_0) ≠ 0.
The following conditions are open in (h, p, g) and hold at (h⁰, p¹, g⁰): h(u_0) < 0, p_i(u_0) > 0, p_i(B(1,0,0)) > 0, p_i(B(0,e_1,0)) ≠ 0, and, for all v in the unit sphere: B v ≠ 0, and if h(B v) = 0 and p(B v) ≥ 0, then c(v) > 0. The last one is open because the sphere is compact: at each v either c(v) > 0, or h(B v) ≠ 0, or some p_i(B v) < 0.
So they hold for (h, p) in a neighbourhood of (h⁰, p¹) and g in a neighbourhood of g⁰, and this second neighbourhood contains rational columns g, because the rational lists are dense. B is homogeneous, so the condition on the sphere holds for all v ≠ 0. So the coordinates of E_0 are injective and u_0 is not in E_0. The rest is `star_map` and the
computation of `multiple_of_h`.

=== FIDELITY
Printed (Appendix A.5, "Coordinates for stars"): "Choose a vector u_0 ∈ E with rational coordinates, h⁰(u_0) < 0 and p¹_i(u_0) > 0, and a rational hyperplane E_0 of E with u_0 ∉ E_0. By the definition of a star some vector satisfies these inequalities, and they are strict, so a rational one does too. For h near h⁰, scaled by h(u_0) = -1, the map e ↦ e + h(e)u_0 takes E_0 to ker h. On E_0 we take rational linear coordinates (c,f), f ∈ ℝ^{r+3}, such that for h⁰ the cone Φ lies in c > 0
apart from its apex and contains the point c=1, f=0 in its interior. Let e ∈ E_0 be the point with the coordinates (c,f). Then B_h(c,f,t) = e + h(e)u_0 + tu_0 is a linear bijection [...] h ∘ B_h = -t, p_i ∘ B_h = c + m^i·f + s_i° t, m^i ∈ ℝ^{r+3}, s_i° > 0. After a rational linear change of f we have m^i_1 ≠ 0 for all i."
Lean: `star_coordinates_near`; E is ℝ^{r+5} and a rational point has rational coordinates. The columns g are u_0 = g(inl 1), the vector g(inl 0) of c and the vectors of f; all are rational. `Bh` is the printed formula with h divided by -h(u_0). The conclusion holds for all lists of forms (h; p) in one neighbourhood of (h⁰; p¹), also those that are not stars, and the conditions on Φ are
stated for each of them, not only for h⁰. "With a suitable positive factor at each p_i" are the numbers a_i. "Interior" is p_i > 0 for all i at a point of ker h. The numbers a_i, m^i, s_i° are values of p_i ∘ B_h at rational vectors, divided by a_i, so they are given by the formula of `Bh`; that they are regular functions of the coefficients is not a clause.
Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `star_coordinates_near` SAME as the text with (A.8); that λ is a regular function of the coefficients is not a clause, it follows from the formula for p_i ∘ B_h.

=== STATEMENTS
`iot_cont` `pair_zero` `Bh_cont` `Bh_smul` `star_coordinates_near`
-/

open Module Matrix Topology Filter PaperM

namespace MarkedFacets.Marked

variable {r : ℕ}

/-- the space `ℝ^{r+5}` -/
abbrev Sp (r : ℕ) : Type := Fin (r + 5) → ℝ

/-- the names of the columns: `inl 0` for the vector of the coordinate `c`, `inl 1` for `u₀`, and the other names for the vectors of the coordinates `f` -/
abbrev Col (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin r

/-- **The coordinates of `E₀`**: the vector `c g_c + Σ f_k g_k` of a list `g` of vectors. -/
def iot (g : Col r → Sp r) (e : ℝ × FV r) : Sp r := e.1 • g (.inl 0) + ∑ k, e.2.1 k • g (.inr (.inl k)) + ∑ j, e.2.2 j • g (.inr (.inr j))

/-- `iot` as a linear map -/
def iotL (g : Col r → Sp r) : ℝ × FV r →ₗ[ℝ] Sp r where
  toFun := iot g
  map_add' x y := by simp only [iot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by simp only [iot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_assoc, smul_add, Finset.smul_sum, RingHom.id_apply]

/-- **The map `B_h`** for the columns `g`, with `u₀ = g (inl 1)`: `(c, f, t) ↦ e + h'(e) u₀ + t u₀`, where `e` is the vector of `E₀` with the coordinates `(c, f)` and `h' = h/(-h(u₀))` is `h` scaled by `h'(u₀) = -1`. -/
noncomputable def Bh (h : Sp r →L[ℝ] ℝ) (g : Col r → Sp r) (v : ℝ × FV r × ℝ) : Sp r :=
  iot g (v.1, v.2.1) + (h (iot g (v.1, v.2.1)) / -h (g (.inl 1))) • g (.inl 1) + v.2.2 • g (.inl 1)

theorem iot_cont : Continuous fun x : (Col r → Sp r) × (ℝ × FV r) => iot x.1 x.2 := by unfold iot; fun_prop

/-- a pair with the third coordinate `0` added -/
theorem pair_zero {e : ℝ × FV r} (q : (e.1, e.2, (0 : ℝ)) = (0 : ℝ × FV r × ℝ)) : e = 0 := by
  obtain ⟨a, b⟩ := Prod.mk.inj (show (e.1, e.2, (0 : ℝ)) = ((0 : ℝ), (0 : FV r), (0 : ℝ)) from q)
  exact Prod.ext a (Prod.mk.inj b).1

variable {I : Type} [Fintype I]

/-- the data: a form `h`, the forms `p`, the columns `g` -/
abbrev Dt (r : ℕ) (I : Type) : Type := ((Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ)) × (Col r → Sp r)

omit [Fintype I] in
theorem Bh_cont {x : Dt r I} (hx : x.1.1 (x.2 (.inl 1)) ≠ 0) (v : ℝ × FV r × ℝ) : ContinuousAt (fun z : Dt r I × (ℝ × FV r × ℝ) => Bh z.1.1.1 z.1.2 z.2) (x, v) := by
  have c1 : Continuous fun z : Dt r I × (ℝ × FV r × ℝ) => iot z.1.2 (z.2.1, z.2.2.1) :=
    iot_cont.comp ((continuous_snd.comp continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have c2 : Continuous fun z : Dt r I × (ℝ × FV r × ℝ) => z.1.1.1 := continuous_fst.comp (continuous_fst.comp continuous_fst)
  have c3 : Continuous fun z : Dt r I × (ℝ × FV r × ℝ) => z.1.2 (.inl 1) := (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  have c4 : Continuous fun z : Dt r I × (ℝ × FV r × ℝ) => z.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (c1.continuousAt.add (((c2.clm_apply c1).continuousAt.div (c2.clm_apply c3).neg.continuousAt (neg_ne_zero.2 hx)).smul c3.continuousAt)).add (c4.smul c3).continuousAt

theorem Bh_smul (h : Sp r →L[ℝ] ℝ) (g : Col r → Sp r) (k : ℝ) (v : ℝ × FV r × ℝ) : Bh h g (k • v) = k • Bh h g v := by
  have : iot g ((k • v).1, (k • v).2.1) = k • iot g (v.1, v.2.1) := (iotL g).map_smul k (v.1, v.2.1)
  unfold Bh
  rw [this, map_smul, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_div_assoc, smul_assoc, mul_smul, ← smul_add, ← smul_add]

/-- **Coordinates for stars near a given star.** Let `(h⁰; p¹)` be a star in `ℝ^{r+5}`. There are a vector `u₀` with rational coordinates and a rational hyperplane `E₀` with rational linear coordinates `(c, f)`, `f ∈ ℝ^{r+3}` (the columns `g`), such that for all lists of forms `(h; p)` near `(h⁰; p¹)`: `h(u₀) < 0` and `p_i(u₀) > 0`;
`u₀` is not in `E₀`; `B_h` is a linear bijection `ℝ × ℝ^{r+3} × ℝ → ℝ^{r+5}`; with `h` scaled by `h(u₀) = -1`, `h ∘ B_h = -t`; `p_i ∘ B_h = a_i (c + m^i·f + s_i t)` with `a_i > 0`, `s_i > 0` and `m^i_1 ≠ 0`; and the cone `{h = 0, p ≥ 0}` lies in `c > 0` apart from `0` and has the point `c = 1, f = 0` in its interior. -/
theorem star_coordinates_near {h0 : Sp r →L[ℝ] ℝ} {p1 : I → Sp r →L[ℝ] ℝ} (S : IsStar (h0 : Sp r →ₗ[ℝ] ℝ) fun i => (p1 i : Sp r →ₗ[ℝ] ℝ)) :
    ∃ q : Col r → Fin (r + 5) → ℚ, ∃ g : Col r → Sp r, (g = fun c i => (q c i : ℝ)) ∧
      ∀ᶠ x : (Sp r →L[ℝ] ℝ) × (I → Sp r →L[ℝ] ℝ) in 𝓝 (h0, p1), x.1 (g (.inl 1)) < 0 ∧ (∀ i, 0 < x.2 i (g (.inl 1))) ∧ g (.inl 1) ∉ Set.range (iot g) ∧
        ∃ (B : (ℝ × FV r × ℝ) ≃ₗ[ℝ] Sp r) (a : I → ℝ) (m : I → FV r) (s : I → ℝ), (∀ v, B v = Bh x.1 g v) ∧ (∀ v, x.1 (B v) / -x.1 (g (.inl 1)) = -v.2.2) ∧
          (∀ i v, x.2 i (B v) = a i * (v.1 + dt (m i) v.2.1 + s i * v.2.2)) ∧ (∀ i, 0 < a i ∧ 0 < s i ∧ (m i).1 0 ≠ 0) ∧
          (∀ y, y ≠ 0 → x.1 y = 0 → (∀ i, 0 ≤ x.2 i y) → 0 < (B.symm y).1) ∧ x.1 (B (1, 0, 0)) = 0 ∧ ∀ i, 0 < x.2 i (B (1, 0, 0)) := by
  classical
  obtain ⟨B0, a0, m0, s0, b1, b2, b3, b4⟩ := star_coordinates (r := r) (by simp) S
  -- the columns of the real coordinates
  let g0 : Col r → Sp r := Sum.elim ![B0 (1, 0, 0), B0 (0, 0, 1)] (Sum.elim (fun k => B0 (0, (Pi.single k 1, 0), 0)) fun j => B0 (0, (0, Pi.single j 1), 0))
  have i0 : ∀ e : ℝ × FV r, iot g0 e = B0 (e.1, e.2, 0) := fun e => by
    have : ((e.1, e.2, 0) : ℝ × FV r × ℝ) = e.1 • ((1, 0, 0) : ℝ × FV r × ℝ) + ∑ k, e.2.1 k • ((0, (Pi.single k 1, 0), 0) : ℝ × FV r × ℝ) + ∑ j, e.2.2 j • ((0, (0, Pi.single j 1), 0) : ℝ × FV r × ℝ) := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun k => ?_) (funext fun j => ?_)) ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [this, map_add, map_add, map_sum, map_sum, map_smul]; simp only [map_smul]; rfl
  have hu : h0 (g0 (.inl 1)) = -1 := by have := b1 (0, 0, 1); simpa [g0] using this
  have B00 : ∀ v, Bh h0 g0 v = B0 v := fun v => by
    unfold Bh
    rw [i0, b1, neg_zero, zero_div, zero_smul, add_zero, show g0 (.inl 1) = B0 (0, 0, 1) from rfl, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  let x0 : Dt r I := ((h0, p1), g0)
  have hx0 : x0.1.1 (x0.2 (.inl 1)) ≠ 0 := by show h0 (g0 (.inl 1)) ≠ 0; rw [hu]; norm_num
  have cB := fun v => Bh_cont hx0 v
  have cBv : ∀ v, ContinuousAt (fun x : Dt r I => Bh x.1.1 x.2 v) x0 := fun v => (cB v).comp (f := fun x : Dt r I => (x, v)) (by fun_prop)
  have cp : ∀ i, Continuous fun x : Dt r I => x.1.2 i := fun i => (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have cu : Continuous fun x : Dt r I => x.2 (.inl 1) := (continuous_apply _).comp continuous_snd
  -- the open conditions
  have e1 : ∀ᶠ x : Dt r I in 𝓝 x0, x.1.1 (x.2 (.inl 1)) < 0 :=
    ((continuous_fst.comp continuous_fst).clm_apply cu).continuousAt.eventually (gt_mem_nhds (by show h0 (g0 (.inl 1)) < 0; rw [hu]; norm_num))
  have e2 : ∀ᶠ x : Dt r I in 𝓝 x0, ∀ i, 0 < x.1.2 i (x.2 (.inl 1)) := eventually_all.2 fun i =>
    ((cp i).clm_apply cu).continuousAt.eventually (lt_mem_nhds (by
      show 0 < p1 i (B0 (0, 0, 1)); rw [b2]; simpa [dt] using mul_pos (b3 i).1 (b3 i).2.1))
  have e3 : ∀ᶠ x : Dt r I in 𝓝 x0, ∀ i, 0 < x.1.2 i (Bh x.1.1 x.2 (1, 0, 0)) := eventually_all.2 fun i =>
    ((cp i).continuousAt.clm_apply (cBv _)).eventually (lt_mem_nhds (by
      show 0 < p1 i (Bh h0 g0 (1, 0, 0)); rw [B00, b2]; simpa [dt] using (b3 i).1))
  have e4 : ∀ᶠ x : Dt r I in 𝓝 x0, ∀ i, x.1.2 i (Bh x.1.1 x.2 (0, (Pi.single 0 1, 0), 0)) ≠ 0 := eventually_all.2 fun i =>
    ((cp i).continuousAt.clm_apply (cBv _)).eventually (isOpen_ne.mem_nhds (by
      show p1 i (Bh h0 g0 _) ≠ 0; rw [B00, b2, dt_single1]; simpa using ⟨(b3 i).1.ne', (b3 i).2.2⟩))
  have e5 : ∀ᶠ x : Dt r I in 𝓝 x0, ∀ v ∈ Metric.sphere (0 : ℝ × FV r × ℝ) 1, Bh x.1.1 x.2 v ≠ 0 ∧ (x.1.1 (Bh x.1.1 x.2 v) = 0 → (∀ i, 0 ≤ x.1.2 i (Bh x.1.1 x.2 v)) → 0 < v.1) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun v hv => ?_
    have v0 : v ≠ 0 := fun q => by rw [q] at hv; simp at hv
    have n0 : B0 v ≠ 0 := fun q => v0 ((LinearEquiv.map_eq_zero_iff B0).1 q)
    refine ((cB v).eventually (isOpen_ne.mem_nhds (by show Bh h0 g0 v ≠ 0; rw [B00]; exact n0))).and ?_
    by_cases k1 : h0 (B0 v) = 0
    · by_cases k2 : ∀ i, 0 ≤ p1 i (B0 v)
      · have : ∀ᶠ z : Dt r I × (ℝ × FV r × ℝ) in 𝓝 (x0, v), 0 < z.2.1 := (continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (b4 v n0 k1 k2))
        exact this.mono fun z hz _ _ => hz
      · push Not at k2
        obtain ⟨i, hi⟩ := k2
        have : ∀ᶠ z : Dt r I × (ℝ × FV r × ℝ) in 𝓝 (x0, v), z.1.1.2 i (Bh z.1.1.1 z.1.2 z.2) < 0 :=
          (((cp i).comp continuous_fst).continuousAt.clm_apply (cB v)).eventually (gt_mem_nhds (by show p1 i (Bh h0 g0 v) < 0; rw [B00]; exact hi))
        exact this.mono fun z hz _ h => absurd (h i) (not_le.2 hz)
    · have : ∀ᶠ z : Dt r I × (ℝ × FV r × ℝ) in 𝓝 (x0, v), z.1.1.1 (Bh z.1.1.1 z.1.2 z.2) ≠ 0 :=
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousAt.clm_apply (cB v)).eventually (isOpen_ne.mem_nhds (by show h0 (Bh h0 g0 v) ≠ 0; rw [B00]; exact k1))
      exact this.mono fun z hz h => absurd h hz
  -- rational columns
  have ev := ((e1.and e2).and (e3.and e4)).and e5
  rw [show 𝓝 x0 = 𝓝 (h0, p1) ×ˢ 𝓝 g0 from nhds_prod_eq] at ev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ev
  have dr : DenseRange fun q : Col r → Fin (r + 5) → ℚ => fun c i => (q c i : ℝ) := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := dr.exists_mem_open isOpen_interior ⟨g0, mem_interior_iff_mem_nhds.2 hQ⟩
  refine ⟨q, _, rfl, hP.mono fun x hx => ?_⟩
  set g : Col r → Sp r := fun c i => (q c i : ℝ) with hg
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hPQ hx (show Q g from interior_subset hq)
  replace c1 : x.1 (g (.inl 1)) < 0 := c1
  -- the conditions on the sphere hold for all vectors
  have c6 : ∀ v : ℝ × FV r × ℝ, v ≠ 0 → Bh x.1 g v ≠ 0 ∧ (x.1 (Bh x.1 g v) = 0 → (∀ i, 0 ≤ x.2 i (Bh x.1 g v)) → 0 < v.1) := fun v v0 => by
    have n := norm_pos_iff.2 v0
    obtain ⟨d1, d2⟩ := c5 (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    simp only [Bh_smul, map_smul] at d1 d2
    refine ⟨fun k => d1 (by rw [k, smul_zero]), fun k1 k2 => ?_⟩
    have := d2 (by rw [k1, smul_zero]) fun i => mul_nonneg (inv_pos.2 n).le (k2 i)
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this
  have z0 : ∀ e : ℝ × FV r, iot g e + (x.1 (iot g e) / -x.1 (g (.inl 1))) • g (.inl 1) = Bh x.1 g (e.1, e.2, 0) := fun e => by
    unfold Bh; rw [zero_smul, add_zero]
  have inj : Function.Injective (iotL g) := (injective_iff_map_eq_zero _).2 fun e he => by
    by_contra k
    refine (c6 (e.1, e.2, 0) fun q => k (pair_zero q)).1 ?_
    rw [← z0, show iot g e = 0 from he, map_zero, zero_div, zero_smul, add_zero]
  have ou : g (.inl 1) ∉ Set.range (iot g) := fun ⟨e, he⟩ => by
    have e0 : e ≠ 0 := fun k => by
      rw [k, show iot g 0 = 0 from map_zero (iotL g)] at he
      rw [← he, map_zero] at c1; exact lt_irrefl _ c1
    refine (c6 (e.1, e.2, 0) fun q => e0 (pair_zero q)).1 ?_
    rw [← z0, he, div_neg, div_self c1.ne, neg_smul, one_smul, add_neg_cancel]
  let h' : Sp r →L[ℝ] ℝ := (-x.1 (g (.inl 1)))⁻¹ • x.1
  have hv : ∀ y, h' y = x.1 y / -x.1 (g (.inl 1)) := fun y => by show (-x.1 (g (.inl 1)))⁻¹ * x.1 y = _; rw [mul_comm]; rfl
  obtain ⟨B, B1, B2, -⟩ := star_map (by simp) (iotL g) inj (g (.inl 1)) h' (by rw [hv, div_neg, div_self c1.ne]) fun ⟨e, he⟩ => ou ⟨e, he⟩
  have B3 : ∀ v, B v = Bh x.1 g v := fun v => by rw [B1, hv]; rfl
  have in0 : ∀ i, 0 < x.2 i (B (1, 0, 0)) := fun i => by rw [B3]; exact c3 i
  refine ⟨c1, c2, ou, B, fun i => x.2 i (B (1, 0, 0)), fun i => (par B.symm (x.2 i)).1, fun i => (par B.symm (x.2 i)).2, B3, fun v => by rw [← hv]; exact B2 v,
    fun i v => (multiple_of_h (B := B.symm) (h := h') (fun v => B2 v) (x.2 i) (in0 i) 0).1 v, fun i => ⟨in0 i, div_pos ?_ (in0 i), div_ne_zero ?_ (in0 i).ne'⟩, fun y y0 k1 k2 => ?_, ?_, in0⟩
  · have : B (0, 0, 1) = g (.inl 1) := by
      rw [B1, show (((0, 0, 1) : ℝ × FV r × ℝ).1, ((0, 0, 1) : ℝ × FV r × ℝ).2.1) = 0 from rfl, map_zero, map_zero, zero_smul, zero_add, zero_add, one_smul]
    show 0 < x.2 i (B (0, 0, 1)); rw [this]; exact c2 i
  · show x.2 i (B (0, (Pi.single 0 1, 0), 0)) ≠ 0; rw [B3]; exact c4 i
  · obtain ⟨v, rfl⟩ := B.surjective y
    rw [LinearEquiv.symm_apply_apply]
    rw [B3] at k1 k2
    exact (c6 v fun q => y0 (by rw [q, map_zero])).2 k1 k2
  · have := B2 (1, 0, 0)
    rw [hv, div_eq_iff (neg_ne_zero.2 c1.ne)] at this
    simpa using this

end MarkedFacets.Marked
