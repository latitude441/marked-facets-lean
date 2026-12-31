/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SteepCaps
public import Library.MarkedFacetSteps.WindowStarB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) The list B has the elements w_nu, nu a vertex of Phi, and g_i, i a facet of Phi, and each has d pins. So there are d(|N| + |I|) pins (`pin_count`).
(2) `simplex_count`: let Phi have dimension r + 3 and r + 4 facets. No vertex nu is on all facets: else the points nu + 2(nu' - nu) are in Phi for each other vertex nu', and nu' would not be the only minimum of a linear function.
The facets through nu fix the point nu, so there are at least r + 3 of them. So nu is off exactly one facet, and this facet determines nu.
For two facets i' and i there is a vertex on i' and off i. So this is a bijection. For r = 1 there are 5 facets and 5 vertices, so 5 * 10 = 50 pins.
(3) `rim_cells_differ`: at a rim cell of Y_i all other caps of this pin are positive (Step (a) for steep caps, `st_steep_abd`), so rim cells of different caps are different. For one cap the places are different, and in the first
place the two zeros are different, because the root in the formula is positive. There are r + 2 = 3 caps with r + 4 = 5 cells each.

=== FIDELITY
Printed: "The window for $d=5$, $r=1$ and a simplex $\Phi$, at the start values: the steep caps of different pins are $\le0$ only in disjoint strips, and the linking caps only beside the local cells."
Printed: "(a) The point $q_0$, one $r_i$ for each of the five facets of $\Phi$, and the pins (squares; five are drawn near $x=-1$ and five near $x=1$, of the $50$). They have $(z,Z)$ near $(0,1)$, so they are not cells."
Printed: "Dotted: the strips $|x-x_0|<1/n_*$ of four of the $50$ pins. Each thick line shows the three discs of (c), and its circle the $15$ rim cells."
Lean: `window_counts`, first part: Phi is the polytope of a star (`StarPoly` of the library, the structure used for the host) in dimension 4 with the facets I, |I| = 5, and the vertices N; the names of the list B are N and I
together; J is the set of the pins and b(pi) is the element of B to which pi belongs. If each element of B has 5 pins there are 50 pins. Second part: for the rows and pins of
the paper (`RimRows`, `PinNear`), all start values near the given ones, each x_0 and each K other than 0: each of the three caps of a pin has 5 rim cells, together they are 15 different cells with a level, and each is a zero of
exactly one of the three caps. A cell with a level is given by its evaluation on the affine functions.
The number of five pins for each element is the choice "Choose d rational points" of the text and is a hypothesis here. Drawn positions, line styles and the scale of the figure are not statements. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `window_counts` SAME, when each element of B has five pins, as chosen in the
text. `pin_count` STRONGER: the count for all numbers. `simplex_count` STRONGER: for every r. `rim_cells_differ` STRONGER: for every r; not in it are that the rim columns are different and the sign of Step (a) on the steep
caps.
-/

open Module Filter Topology PaperM
open PT4.Dim (F5 FF)

namespace MarkedFacets.Remarks

/-- The number of the pins: each element of the list `ℬ` (the functions `w_ν`, `ν ∈ N`, and `g_i`, `i ∈ I`) has `d` pins. -/
theorem pin_count {N I J : Type} [Fintype N] [Fintype I] [Fintype J] {d : ℕ} (b : J → N ⊕ I) (h : ∀ β, Nat.card {π // b π = β} = d) :
    Fintype.card J = (Fintype.card N + Fintype.card I) * d := by
  classical
  rw [← Fintype.card_sum, Fintype.card_eq_nat_card, Nat.card_congr (Equiv.sigmaFiberEquiv b).symm, Nat.card_sigma, Finset.sum_congr rfl fun β _ => h β, Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {r : ℕ}

theorem dt_line (m f f' : FV r) (t : ℝ) : dt m (f + t • (f' - f)) = dt m f + t * (dt m f' - dt m f) := by
  have : ∑ j, m.2 j * (f.2 j + t * (f'.2 j - f.2 j)) = ∑ j, m.2 j * f.2 j + t * (∑ j, m.2 j * f'.2 j - ∑ j, m.2 j * f.2 j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [this]; ring

/-- The number `dt m g` as a linear function of `g`. -/
noncomputable def dtl (m : FV r) : FV r →ₗ[ℝ] ℝ where
  toFun g := dt m g
  map_add' g g' := by
    simp only [dt, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' t g := by
    simp only [dt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring

/-- A polytope `Φ` of dimension `r + 3` with `r + 4` facets is a simplex: each vertex is off exactly one facet, and this is a bijection from the vertices to the facets. -/
theorem simplex_count {N I : Type} [Fintype N] [Fintype I] {m : I → FV r} {f : N → FV r} {inc : N → I → Prop} (P : StarPoly m f inc) (hI : Fintype.card I = r + 4) :
    Fintype.card N = r + 4 := by
  classical
  -- no vertex is on all facets
  have off : ∀ ν, ∃ i, ¬ inc ν i := fun ν => by
    by_contra q; push Not at q
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨ν', ne, -⟩ := P.two i ν
    obtain ⟨n, hn⟩ := P.vert ν'
    have mem : ∀ i, 0 ≤ 1 + dt (m i) (f ν + (2 : ℝ) • (f ν' - f ν)) := fun i => by
      rw [dt_line]; have := (P.tab i ν).2.2 (q i); have := (P.tab i ν').1; linarith
    obtain ⟨a, a0, a1, a2⟩ := P.gen 1 _ mem
    have e : dt n (f ν + (2 : ℝ) • (f ν' - f ν)) = ∑ x, a x * dt n (f x) := by
      show dtl n _ = ∑ x, a x * dtl n (f x)
      rw [a2, map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
    have lo : dt n (f ν') ≤ ∑ x, a x * dt n (f x) := by
      calc dt n (f ν') = ∑ x, a x * dt n (f ν') := by rw [← Finset.sum_mul, ← a1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          by_cases h : x = ν'
          · rw [h]
          · exact (hn x h).le) (a0 x)
    rw [← e, dt_line] at lo
    linarith [hn ν ne.symm]
  -- at least `r + 3` facets contain a vertex
  have many : ∀ ν, r + 3 ≤ Fintype.card {i // inc ν i} := fun ν => by
    let L : FV r →ₗ[ℝ] ({i // inc ν i} → ℝ) := LinearMap.pi fun i => dtl (m i.1)
    have Li : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      have : f ν + g = f ν := P.uniq ν fun i hi => by
        have h1 : dtl (m i) g = 0 := congrFun hg ⟨i, hi⟩
        have h2 : 1 + dtl (m i) (f ν) = 0 := (P.tab i ν).2.2 hi
        show 1 + dtl (m i) (f ν + g) = 0
        rw [map_add]; linarith
      simpa using this
    have := LinearMap.finrank_le_finrank_of_injective Li
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fintype_fun_eq_card] at this; omega
  have one : ∀ ν i i', ¬ inc ν i → ¬ inc ν i' → i = i' := fun ν i i' h h' => by
    have c := Fintype.card_subtype_compl (fun i => inc ν i)
    have := many ν
    have : Fintype.card {i // ¬ inc ν i} ≤ 1 := by rw [c]; omega
    exact congrArg Subtype.val (Fintype.card_le_one_iff.1 this ⟨i, h⟩ ⟨i', h'⟩)
  choose g hg using off
  rw [← hI]
  refine Fintype.card_of_bijective (f := g) ⟨fun ν ν' e => ?_, fun i => ?_⟩
  · refine P.inj ((P.uniq ν' fun i hi => (P.tab i ν).2.2 ?_))
    by_contra h
    exact hg ν' (e ▸ one ν _ _ (hg ν) h ▸ hi)
  · obtain ⟨i', h⟩ : ∃ i', i' ≠ i := by
      have : 1 < Fintype.card I := by omega
      have := Fintype.one_lt_card_iff_nontrivial.1 this
      exact exists_ne i
    obtain ⟨ν, -, h2⟩ := P.apart i' i h
    exact ⟨ν, one ν _ _ (hg ν) h2⟩

/-- The rim cells of the steep caps of one pin are different, and each is a zero of its own cap only. -/
theorem rim_cells_differ {ρ : ℝ} {R : RP r → ℝ} (h : RimRows ρ R) {z0 Z0 : ℝ} {s0 : Fin r → ℝ} (hp : PinNear ρ z0 Z0 s0) :
    ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
      Function.Injective (fun c : Fin (r + 2) × Option (RP r) => rcell R K x0 z0 Z0 s0 (P c.1) c.2) ∧
      ∀ (c : Fin (r + 2) × Option (RP r)) l, rcell R K x0 z0 Z0 s0 (P c.1) c.2 (Yc K x0 z0 Z0 s0 (P l)) = 0 ↔ l = c.1 := by
  have E1 : ∀ᶠ P : Fin (r + 2) → SP r in 𝓝 (p0 ρ z0), ∀ i, 0 < (P i).1 ^ 2 - Dk R z0 Z0 s0 (P i) (.inl 0) := eventually_all.2 fun i => by
    have cP : Continuous fun P : Fin (r + 2) → SP r => P i := continuous_apply i
    have : Continuous fun P : Fin (r + 2) → SP r => (P i).1 ^ 2 - Dk R z0 Z0 s0 (P i) (.inl 0) := ((continuous_fst.comp cP).pow 2).sub ((Dk_cont R z0 Z0 s0 _).comp cP)
    exact this.continuousAt.eventually (lt_mem_nhds (by linarith [(bracket h hp i (.inl 0)).1]))
  filter_upwards [E1, st_steep_abd h hp] with P e1 st K x0 hK
  obtain ⟨z, p, -, -⟩ := st K x0 hK
  have own : ∀ (c : Fin (r + 2) × Option (RP r)) l, rcell R K x0 z0 Z0 s0 (P c.1) c.2 (Yc K x0 z0 Z0 s0 (P l)) = 0 ↔ l = c.1 := fun c l =>
    ⟨fun q => by by_contra n; exact (p c.1 l n c.2).ne' q, fun q => by rw [q]; exact z _ _⟩
  refine ⟨?_, own⟩
  have g01 := h.d01; have g12 := h.d12
  -- the place and the column are read off from the evaluation
  have pl : ∀ k k' ξ ξ', rc R K x0 k ξ = rc R K x0 k' ξ' → k = k' ∧ ξ = ξ' := fun k k' ξ ξ' q => by
    have q1 := LinearMap.congr_fun q (![0, 1, 0, 0, 0], 0)
    have q2 := LinearMap.congr_fun q (![0, 0, 0, 1, 0], 0)
    have q3 := fun j => LinearMap.congr_fun q (0, Pi.single j 1)
    unfold rc at q1 q2 q3
    simp only [ev_app] at q1 q2 q3
    simp at q1 q2
    simp [Pi.single_apply] at q3
    refine ⟨?_, ?_⟩
    · rcases k with k | j <;> rcases k' with k' | j'
      · fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; simp at q2; linarith)
      · have := q3 j'; simp [lev] at this
      · have := q3 j; simp [lev] at this
      · have := q3 j; by_cases e : j = j'
        · rw [e]
        · simp [lev, e] at this
    · exact (div_left_inj' hK).1 q1
  rintro ⟨i, c⟩ ⟨i', c'⟩ q
  have ii : i = i' := by
    have := (own (i', c') i').2 rfl
    simp only at q this
    rw [← q] at this
    exact ((own (i, c) i').1 this).symm
  subst ii
  have ne : rm R z0 Z0 s0 (P i) ≠ rt R z0 Z0 s0 (P i) (.inl 0) := fun q => by
    have := Real.sqrt_pos.2 (e1 i); unfold rm rt at q; linarith
  simp only at q
  rcases c with _ | k <;> rcases c' with _ | k'
  · rfl
  · obtain ⟨e, e'⟩ := pl _ _ _ _ q; subst e; exact absurd e' ne
  · obtain ⟨e, e'⟩ := pl _ _ _ _ q; subst e; exact absurd e'.symm ne
  · rw [(pl _ _ _ _ q).1]

/-- **The numbers of the window figure, `d = 5`, `r = 1`.** (1) Let `Φ` be the polytope of a star, of dimension four, with five facets `I` and the vertices `N`. The list `ℬ` of all `w_ν` and `g_i` has the names `N ⊕ I`; with `d = 5` pins at each there are `50` pins. (2) Each pin has `r + 2 = 3` steep caps with `d = 5` rim cells each. These are `15` different cells with a level, and each is a zero of exactly one of the three caps. -/
theorem window_counts :
    (∀ (N I J : Type) [Fintype N] [Fintype I] [Fintype J] (m : I → FV 1) (f : N → FV 1) (inc : N → I → Prop), StarPoly m f inc → Fintype.card I = 5 →
      ∀ b : J → N ⊕ I, (∀ β, Nat.card {π // b π = β} = 5) → Fintype.card J = 50) ∧
    ∀ (ρ : ℝ) (R : RP 1 → ℝ) (z0 Z0 : ℝ) (s0 : Fin 1 → ℝ), RimRows ρ R → PinNear ρ z0 Z0 s0 →
      ∀ᶠ P : Fin 3 → SP 1 in 𝓝 (p0 ρ z0), ∀ K x0 : ℝ, K ≠ 0 →
        (∀ i, (Set.range (rcell R K x0 z0 Z0 s0 (P i))).ncard = 5) ∧
        (⋃ i, Set.range (rcell R K x0 z0 Z0 s0 (P i))).ncard = 15 ∧
        ∀ e ∈ ⋃ i, Set.range (rcell R K x0 z0 Z0 s0 (P i)), ∃! l, e (Yc K x0 z0 Z0 s0 (P l)) = 0 := by
  refine ⟨fun N I J _ _ _ m f inc P hI b h => by have := pin_count b h; rw [simplex_count P hI, hI] at this; exact this, fun ρ R z0 Z0 s0 h hp => ?_⟩
  filter_upwards [rim_cells_differ h hp] with P hP K x0 hK
  obtain ⟨inj, own⟩ := hP K x0 hK
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have : Function.Injective (rcell R K x0 z0 Z0 s0 (P i)) := fun c c' q => (Prod.mk.inj (inj (a₁ := (i, c)) (a₂ := (i, c')) q)).2
    rw [← Set.image_univ, Set.ncard_image_of_injective _ this, Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
  · have : (⋃ i, Set.range (rcell R K x0 z0 Z0 s0 (P i))) = Set.range (fun c : Fin 3 × Option (RP 1) => rcell R K x0 z0 Z0 s0 (P c.1) c.2) := by
      ext e; simp only [Set.mem_iUnion, Set.mem_range, Prod.exists]
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
  · intro e he
    simp only [Set.mem_iUnion, Set.mem_range] at he
    obtain ⟨i, c, rfl⟩ := he
    exact ⟨i, (own (i, c) i).2 rfl, fun l hl => (own (i, c) l).1 hl⟩

end MarkedFacets.Remarks
