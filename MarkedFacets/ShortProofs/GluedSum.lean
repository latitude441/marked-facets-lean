/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CarrierSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. X_y and X'_y are carriers over S with tops Π, Π', u is a vertex of Π and u' a vertex of Π'. There is a carrier over S whose vertices are
those of X_y except u and those of X'_y except u', up to one linear bijection for each part; its top is a sum of Π and Π'; the facets without u and
those without u' stay facets, with their shapes.

Normal position (`neighbour_corner`). The vertex u is simple. Send u to 0 and its d neighbours, in a fixed order, to e_1, …, e_d by an affine
bijection, such that the top is x_d = 0. The matrix has the neighbours as columns, so it is regular in y after an inversion. The d facets at u are
then the coordinate facets x_i = 0. Do the same for u'.

Two slices. Take the cones over the two polytopes in the coordinates (x, s), where s is the added coordinate, and cut both by x_1 + … + x_d = 1. In
each cone only the ray of the chosen vertex, x = 0, misses this section. The vertices of the section are the other extreme rays, and they are
normalized by a regular positive factor. Write t = 2 - s in the first slice and t = s - 2 in the second. The coordinate inequalities x_i ≥ 0 give the
simplex Δ of all x ≥ 0 with sum 1, in both. Each other facet form is strictly positive on the ray that is left out. So it bounds t above in the first
slice and below in the second (`bound`). At the neighbour e_i of the vertex we have s = 1, so t = 1 in the first slice and t = -1 in the second. So
over Δ the upper bounds are at least 1 and the lower bounds at most -1.

Intersection (`two_slices`). Intersect the two slices, now both in the coordinates (x, t). As s ≥ 0, the result lies between Δ × [-1, 1] and Δ × [-2,
2]. For t > 0 the lower bounds are not active, so the result is there equal to the first slice, and for t < 0 it is equal to the second (`side`,
`cross`). There is no vertex at t = 0: near such a point the result is a product of a face of Δ with a segment. So the vertices are those of the two
slices, that is all vertices except u and u'. The two coordinate facets with the same number merge into one facet, and all other facets stay with
their vertices. The top x_d = 0 is itself such a merged facet, and in it the same construction gives the sum of Π and Π'.

The carrier. The table does not depend on y and all coordinates are regular, which gives (P1), and (P2) holds without further work. For (P3) the
facets that the condition uses still meet the top, and their forms have undergone one invertible change of coordinates for each side, so their rank
stays.

=== STATEMENTS
* gluing_two_carriers : for d = D + 1 ≥ 4, any non-empty basic set S, two carriers with facets Π, Π' and vertices u ∈ Π, u' ∈ Π': there is a family Y
  with the vertex names of X except u and of X' except u', with top `jn Pi Pi'`; it is a carrier (the list (P1) to (P3)); the top is a facet for each
  y; for each y there are linear bijections T, T' that take the old vertex vectors to positive multiples of the new ones; the facets at u and at u'
  are listed in one order with the top first; and the facets of the sum are exactly the old facets without u, those without u', and the merged ones.
  This is the statement of the paper, with the complete list of facets as an additional part, and S need not be closed. In the formal proof the height
  t has the other sign, and the two cones are cut by the one form Σ x_i at the end. No hypothesis is added.
-/

open Module Matrix PT4.Ari
open PaperM
open PaperM.Car
open PT4.Dm (EV Pol)
open PT4.Fp (Reg)
open PT4.Dma.C1 (Fc ve)
open PT4.Dd (Cor1 eh ez eh_ez xs ls opt_sum)
open PT4.Dma (hS hS_ez fm fm_det fm_reg fm_l fm_c vm_app pol_tr pol_rn)
open PT4.Pa (iv iv_mul mul_iv)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (IsFacet)

set_option linter.unusedSectionVars false

namespace MarkedFacetsShort.GluedSum

section slices

variable {D : ℕ} {V V' K K' : Type} [Fintype V] [Fintype V'] [Fintype K] [Fintype K']
variable {t : ℝ} {x : Option V → EV (D + 2)} {l : Fin (D + 1) ⊕ K → EV (D + 2)} {x' : Option V' → EV (D + 2)} {l' : Fin (D + 1) ⊕ K' → EV (D + 2)}

/-- the neighbours of the chosen vertex go to the vertices `e_i` of the simplex `Δ`, all at one height -/
def Nb (t : ℝ) (x : Option V → EV (D + 2)) (nb : Fin (D + 1) → V) : Prop := ∀ i, ∃ c : ℝ, 0 < c ∧ x (some (nb i)) = c • (eh D i - t • ez D)

theorem split (y : EV (D + 2)) : y = ∑ j, (eh D j ⬝ᵥ y) • eh D j + (ez D ⬝ᵥ y) • ez D := by
  funext a
  rw [Pi.add_apply, Finset.sum_apply]
  refine Fin.lastCases ?_ (fun k => ?_) a
  · rw [Finset.sum_eq_zero fun j _ => by simp [eh, (Fin.castSucc_ne_last j).symm]]; simp [ez]
  · rw [Finset.sum_eq_single k (fun j _ h => by simp [eh, h.symm]) fun h => absurd (Finset.mem_univ k) h]; simp [eh, ez, Fin.castSucc_ne_last]

theorem ez_ez : ez D ⬝ᵥ ez D = 1 := by simp [ez]
theorem ez_eh (j : Fin (D + 1)) : ez D ⬝ᵥ eh D j = 0 := by rw [dotProduct_comm]; exact eh_ez j
theorem hS_eh (j : Fin (D + 1)) : hS D ⬝ᵥ eh D j = 1 := by
  rw [hS, sum_dotProduct, Finset.sum_eq_single j (fun i _ h => by simp [eh, h.symm]) fun h => absurd (Finset.mem_univ j) h]; simp [eh]

theorem hS_nn {y : EV (D + 2)} (hy : ∀ j, 0 ≤ eh D j ⬝ᵥ y) : 0 ≤ hS D ⬝ᵥ y := by rw [hS, sum_dotProduct]; exact Finset.sum_nonneg fun j _ => hy j

/-- a form of a facet without the chosen vertex is at least 1 (in the normalization by its value at the chosen ray) at each `e_i` of the simplex, by evaluation at the neighbours -/
theorem bound (C : Cor1 t x l) (tt : t * t = 1) {nb : Fin (D + 1) → V} (N : Nb t x nb) (k : K) {y : EV (D + 2)} (hy : ∀ j, 0 ≤ eh D j ⬝ᵥ y) :
    0 < l (.inr k) ⬝ᵥ (t • ez D) ∧ (l (.inr k) ⬝ᵥ (t • ez D)) * (hS D ⬝ᵥ y + t * (ez D ⬝ᵥ y)) ≤ l (.inr k) ⬝ᵥ y := by
  have g0 : 0 < l (.inr k) ⬝ᵥ (t • ez D) := by rw [← C.v0]; exact C.k0 k
  refine ⟨g0, ?_⟩
  have ge : ∀ j, l (.inr k) ⬝ᵥ (t • ez D) ≤ l (.inr k) ⬝ᵥ eh D j := fun j => by
    obtain ⟨c, c0, hc⟩ := N j
    have := C.pol.nn (.inr k) (some (nb j))
    rw [hc, dotProduct_smul, smul_eq_mul, dotProduct_sub] at this
    linarith [nonneg_of_mul_nonneg_right this c0]
  have e : l (.inr k) ⬝ᵥ y = ∑ j, (eh D j ⬝ᵥ y) * (l (.inr k) ⬝ᵥ eh D j) + (ez D ⬝ᵥ y) * (l (.inr k) ⬝ᵥ ez D) := by
    conv_lhs => rw [split y]
    rw [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct_smul, smul_eq_mul]
  have e2 : (l (.inr k) ⬝ᵥ (t • ez D)) * (hS D ⬝ᵥ y) ≤ ∑ j, (eh D j ⬝ᵥ y) * (l (.inr k) ⬝ᵥ eh D j) := by
    rw [hS, sum_dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ge j) (hy j)
  have e3 : (l (.inr k) ⬝ᵥ (t • ez D)) * (t * (ez D ⬝ᵥ y)) = (ez D ⬝ᵥ y) * (l (.inr k) ⬝ᵥ ez D) := by
    rw [dotProduct_smul, smul_eq_mul]
    linear_combination (l (.inr k) ⬝ᵥ ez D) * (ez D ⬝ᵥ y) * tt
  rw [mul_add, e3, e]; linarith

theorem hnn (C : Cor1 t x l) (o) (j) : 0 ≤ eh D j ⬝ᵥ x o := by rw [← C.lh]; exact C.pol.nn _ _

/-- the other vertices of a part are on its own side: no vertex at height zero -/
theorem side (C : Cor1 t x l) (tt : t * t = 1) {nb : Fin (D + 1) → V} (N : Nb t x nb) (v : V) : hS D ⬝ᵥ x (some v) + t * (ez D ⬝ᵥ x (some v)) ≤ 0 := by
  obtain ⟨k, hk⟩ := C.exk v
  obtain ⟨g0, h⟩ := bound C tt N k (hnn C (some v))
  rw [hk] at h
  by_contra q; push Not at q
  exact absurd (mul_pos g0 q) (not_lt.2 h)

theorem hpos (C : Cor1 t x l) (v : V) : 0 < hS D ⬝ᵥ x (some v) := C.sumpos v

/-- the bounds of one part hold strictly at the vertices of the other part -/
theorem cross (C : Cor1 t x l) (C' : Cor1 (-t) x' l') (tt : t * t = 1) {nb : Fin (D + 1) → V} (N : Nb t x nb) {nb' : Fin (D + 1) → V'} (N' : Nb (-t) x' nb') (k : K) (w : V') : 0 < l (.inr k) ⬝ᵥ x' (some w) := by
  obtain ⟨g0, h⟩ := bound C tt N k (hnn C' (some w))
  have a := side C' (by linarith) N' w
  have b := hpos C' w
  exact lt_of_lt_of_le (mul_pos g0 (by linarith)) h

/-- the end of the fibre over a point of the simplex on the side of the chosen ray: it is on a facet without the chosen vertex, so it is a combination of the other vertices -/
theorem fibre (C : Cor1 t x l) (v0 : V) {y : EV (D + 2)} (h1 : ∀ j, 0 ≤ eh D j ⬝ᵥ y) (h2 : ∀ k, 0 ≤ l (.inr k) ⬝ᵥ y) :
    ∃ (s : ℝ) (c : V → ℝ), 0 ≤ s ∧ (∀ v, 0 ≤ c v) ∧ y - (s * t) • ez D = ∑ v, c v • x (some v) := by
  classical
  have g0 : ∀ k, 0 < l (.inr k) ⬝ᵥ (t • ez D) := fun k => by rw [← C.v0]; exact C.k0 k
  obtain ⟨k0, -⟩ := C.exk v0
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun k => l (.inr k) ⬝ᵥ y / l (.inr k) ⬝ᵥ (t • ez D)) ⟨k0, Finset.mem_univ _⟩
  set s := l (.inr k) ⬝ᵥ y / l (.inr k) ⬝ᵥ (t • ez D) with hs
  have ev : ∀ q : EV (D + 2), q ⬝ᵥ (y - (s * t) • ez D) = q ⬝ᵥ y - s * (q ⬝ᵥ (t • ez D)) := fun q => by rw [dotProduct_sub, mul_smul, dotProduct_smul, smul_eq_mul]
  have kz : l (.inr k) ⬝ᵥ (y - (s * t) • ez D) = 0 := by rw [ev, hs, div_mul_cancel₀ _ (g0 k).ne', sub_self]
  obtain ⟨c, c0, hc⟩ := C.pol.comp (y - (s * t) • ez D) (by
    rintro (j | m)
    · rw [C.lh, ev, dotProduct_smul, eh_ez, smul_zero, mul_zero, sub_zero]; exact h1 j
    · have := hk m (Finset.mem_univ m)
      rw [le_div_iff₀ (g0 m)] at this
      rw [ev]; linarith)
  refine ⟨s, fun v => c (some v), div_nonneg (h2 k) (g0 k).le, fun v => c0 _, ?_⟩
  have cn : c none = 0 := by
    rw [hc, dotProduct_sum] at kz
    have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 o) (C.pol.nn _ o)).1 kz none (Finset.mem_univ _)
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (C.k0 k).ne'
  rw [hc, opt_sum, cn, zero_smul, zero_add]

/-- THE INTERSECTION OF THE TWO SLICES: its vertices are those of the parts except the two chosen ones, the coordinate facets merge, all other facets stay -/
theorem two_slices (hD : 1 ≤ D) (C : Cor1 1 x l) (C' : Cor1 (-1) x' l') {nb : Fin (D + 1) → V} (N : Nb 1 x nb) {nb' : Fin (D + 1) → V'} (N' : Nb (-1) x' nb') : Pol (xs x x') (ls l l') := by
  have h1 : ∀ k v, 0 < l (.inr k) ⬝ᵥ x' (some v) := cross C C' (by norm_num) N N'
  have h2 : ∀ k v, 0 < l' (.inr k) ⬝ᵥ x (some v) := cross C' (by rw [neg_neg]; exact C) (by norm_num) N' (by rw [neg_neg]; exact N)
  have s1 : ∀ v, ez D ⬝ᵥ x (some v) < 0 := fun v => by linarith [side C (by norm_num) N v, hpos C v]
  have s2 : ∀ v, 0 < ez D ⬝ᵥ x' (some v) := fun v => by linarith [side C' (by norm_num) N' v, hpos C' v]
  refine ⟨?_, ⟨hS D, by rintro (v | v); exacts [hpos C v, hpos C' v]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | k | k) (v | v)
    exacts [hnn C _ j, hnn C' _ j, C.pol.nn _ _, (h1 k v).le, (h2 k v).le, C'.pol.nn _ _]
  · rintro (j | k | k)
    · obtain ⟨c, c0, hc⟩ := N j
      exact ⟨.inl (nb j), by show 0 < eh D j ⬝ᵥ x (some (nb j)); rw [hc, dotProduct_smul, dotProduct_sub, dotProduct_smul, eh_ez]; simpa [eh] using c0⟩
    · exact ⟨.inr (nb' 0), h1 k _⟩
    · exact ⟨.inl (nb 0), h2 k _⟩
  · rintro (v | v) y hy
    · refine C.pol.kv (some v) y ?_
      rintro (j | k) hf
      · rw [C.lh] at hf ⊢; exact hy (.inl j) hf
      · exact hy (.inr (.inl k)) hf
    · refine C'.pol.kv (some v) y ?_
      rintro (j | k) hf
      · rw [C'.lh] at hf ⊢; exact hy (.inl j) hf
      · exact hy (.inr (.inr k)) hf
  · rintro (j | k | k) y hy
    · -- the neighbours of both parts span the merged coordinate facet
      have a1 : ∀ i, i ≠ j → y ⬝ᵥ eh D i - y ⬝ᵥ ez D = 0 := fun i hi => by
        obtain ⟨c, c0, hc⟩ := N i
        have := hy (.inl (nb i)) (by show eh D j ⬝ᵥ x (some (nb i)) = 0; rw [hc, dotProduct_smul, dotProduct_sub, dotProduct_smul, eh_ez]; simp [eh, hi.symm])
        change y ⬝ᵥ x (some (nb i)) = 0 at this
        rw [hc, dotProduct_smul, smul_eq_mul, dotProduct_sub, one_smul] at this
        exact (mul_eq_zero.1 this).resolve_left c0.ne'
      have a2 : ∀ i, i ≠ j → y ⬝ᵥ eh D i + y ⬝ᵥ ez D = 0 := fun i hi => by
        obtain ⟨c, c0, hc⟩ := N' i
        have := hy (.inr (nb' i)) (by show eh D j ⬝ᵥ x' (some (nb' i)) = 0; rw [hc, dotProduct_smul, dotProduct_sub, dotProduct_smul, eh_ez]; simp [eh, hi.symm])
        change y ⬝ᵥ x' (some (nb' i)) = 0 at this
        rw [hc, dotProduct_smul, smul_eq_mul, neg_smul, one_smul, sub_neg_eq_add, dotProduct_add] at this
        exact (mul_eq_zero.1 this).resolve_left c0.ne'
      obtain ⟨i, hi⟩ : ∃ i : Fin (D + 1), i ≠ j := by
        have : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne j
      refine ⟨eh D j ⬝ᵥ y, ?_⟩
      show y = _ • eh D j
      conv_lhs => rw [split y]
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [dotProduct_comm, show y ⬝ᵥ eh D i = 0 by linarith [a1 i hi, a2 i hi], zero_smul]) fun h => absurd (Finset.mem_univ j) h,
        dotProduct_comm (ez D), show y ⬝ᵥ ez D = 0 by linarith [a1 i hi, a2 i hi], zero_smul, add_zero]
    · refine C.pol.kf (.inr k) y ?_
      rintro (_ | v) hu
      · exact absurd hu (C.k0 k).ne'
      · exact hy (.inl v) hu
    · refine C'.pol.kf (.inr k) y ?_
      rintro (_ | v) hu
      · exact absurd hu (C'.k0 k).ne'
      · exact hy (.inr v) hu
  · -- no vertex of one part is a vertex of the other one: the heights have different signs
    have key : ∀ (a b : EV (D + 2)) (c : ℝ), b = c • a → 0 < hS D ⬝ᵥ a → 0 < hS D ⬝ᵥ b → 0 < c := fun a b c h p q => by
      rw [h, dotProduct_smul, smul_eq_mul] at q; exact pos_of_mul_pos_left q p.le
    rintro (v | v) (w | w) c hc
    · rw [Option.some_injective _ (C.pol.iv _ _ c hc)]
    · have hc' : x' (some w) = c • x (some v) := hc
      have q := s2 w; rw [hc', dotProduct_smul, smul_eq_mul] at q
      exact absurd (mul_neg_of_pos_of_neg (key _ _ c hc' (hpos C v) (hpos C' w)) (s1 v)) (not_lt.2 q.le)
    · have hc' : x (some w) = c • x' (some v) := hc
      have q := s1 w; rw [hc', dotProduct_smul, smul_eq_mul] at q
      exact absurd (mul_pos (key _ _ c hc' (hpos C' v) (hpos C w)) (s2 v)) (not_lt.2 q.le)
    · rw [Option.some_injective _ (C'.pol.iv _ _ c hc)]
  · -- a form of one part is not a form of the other one: they vanish at own vertices only
    have J : ∀ i j, ∀ c : ℝ, eh D j = c • eh D i → j = i := fun i j c h => Sum.inl_injective (C.pol.jf (.inl i) (.inl j) c (by rw [C.lh, C.lh]; exact h))
    rintro (i | k | k) (j | m | m) c hc
    · rw [J i j c hc]
    · exact absurd (C.pol.jf (.inl i) (.inr m) c (by rw [C.lh]; exact hc)) (by simp)
    · exact absurd (C'.pol.jf (.inl i) (.inr m) c (by rw [C'.lh]; exact hc)) (by simp)
    · exact absurd (C.pol.jf (.inr k) (.inl j) c (by rw [C.lh]; exact hc)) (by simp)
    · rw [Sum.inr_injective (C.pol.jf (.inr k) (.inr m) c hc)]
    · obtain ⟨v, hv⟩ := C.exkv k
      have hc' : l' (.inr m) = c • l (.inr k) := hc
      have := h2 m v; rw [hc', smul_dotProduct, hv, smul_zero] at this; exact absurd this (lt_irrefl _)
    · exact absurd (C'.pol.jf (.inr k) (.inl j) c (by rw [C'.lh]; exact hc)) (by simp)
    · obtain ⟨v, hv⟩ := C'.exkv k
      have hc' : l (.inr m) = c • l' (.inr k) := hc
      have := h1 m v; rw [hc', smul_dotProduct, hv, smul_zero] at this; exact absurd this (lt_irrefl _)
    · rw [Sum.inr_injective (C'.pol.jf (.inr k) (.inr m) c hc)]
  · -- a point of both slices is between the two ends of its fibre
    intro y hy
    obtain ⟨s, c, s0, c0, hc⟩ := fibre C (nb 0) (y := y) (fun j => hy (.inl j)) fun k => hy (.inr (.inl k))
    obtain ⟨r, d, r0, d0, hd⟩ := fibre C' (nb' 0) (y := y) (fun j => hy (.inl j)) fun k => hy (.inr (.inr k))
    rcases (add_nonneg s0 r0).eq_or_lt with e | p
    · have z : s = 0 := by linarith
      refine ⟨Sum.elim c fun _ => 0, by rintro (v | v); exacts [c0 v, le_rfl], ?_⟩
      rw [Fintype.sum_sum_type]; simpa [xs, z] using hc
    · refine ⟨Sum.elim (fun v => (s + r)⁻¹ * r * c v) fun v => (s + r)⁻¹ * s * d v, by
        rintro (v | v)
        · exact mul_nonneg (mul_nonneg (inv_nonneg.2 p.le) r0) (c0 _)
        · exact mul_nonneg (mul_nonneg (inv_nonneg.2 p.le) s0) (d0 _), ?_⟩
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, xs, mul_smul, ← Finset.smul_sum]
      rw [← hc, ← hd, ← smul_add, eq_inv_smul_iff₀ p.ne']
      module

end slices

section corner

variable {D : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- THE COORDINATES AT A SIMPLE VERTEX: `u` goes to the last axis, its facets to the coordinate forms, the first one is `f0`, and its neighbours, in the order of the facets, to `e_i` at one height. Regular in y. -/
theorem neighbour_corner {W Φ : Type} [Fintype W] [Fintype Φ] [DecidableEq W] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {V0 : Set W} (T : Tab x l Z V0) (y0 : Basic E H)
    {u : W} [Fintype {f // ¬ Z f u}] (hu : u ∈ V0) {f0 : Φ} (hf : Z f0 u) {t : ℚ} (t0 : (t : ℝ) ≠ 0) :
    ∃ (En : Fin (D + 1) ≃ {f // Z f u}) (M : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) (nb : Fin (D + 1) → {v // v ≠ u}), (En 0).1 = f0 ∧ (∀ y, (M y).det ≠ 0) ∧ (∀ a b, Reg E H fun y => M y a b) ∧
      (∀ y, Cor1 (t : ℝ) (fun o : Option {v // v ≠ u} => M y *ᵥ x y (Equiv.optionSubtypeNe u o)) fun f : Fin (D + 1) ⊕ {f // ¬ Z f u} => l y (ix En f) ᵥ* iv (M y)) ∧
      ∀ y, Nb (t : ℝ) (fun o : Option {v // v ≠ u} => M y *ᵥ x y (Equiv.optionSubtypeNe u o)) nb := by
  classical
  have : Finite {f // Z f u} := Finite.of_fintype _
  let E0 : Fin (D + 1) ≃ {f // Z f u} := (Finite.equivFinOfCardEq (T.P1 u hu)).symm
  let En : Fin (D + 1) ≃ {f // Z f u} := (Equiv.swap 0 (E0.symm ⟨f0, hf⟩)).trans E0
  let eF : Fin (D + 1) ⊕ {f // ¬ Z f u} ≃ Φ := Equiv.ofBijective (ix En) ⟨ix_inj En, ix_surj En⟩
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (T.pol y).dc.zx v
    rw [show s y ⬝ᵥ x y v = ∑ f, l y f ⬝ᵥ x y v from sum_dotProduct _ _ _]
    exact Finset.sum_pos' (fun f _ => (T.pol y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((T.pol y).nn f v) hf.symm⟩
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact PT4.Fp.Reg.sum _ fun f => T.lr f a
  let s0 : Basic E H → EV (D + 2) := fun y => ((t : ℝ) * (s y ⬝ᵥ x y u)⁻¹) • s y
  have s00 : ∀ y, s0 y ⬝ᵥ x y u = t := fun y => by rw [smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (sp y _).ne', mul_one]
  have s0r : ∀ a, Reg E H fun y => s0 y a := fun a => ((PT4.Fp.Reg.const t).mul (PT4.Fa.Reg.inv (PT4.Fa.Reg.dot sr (T.xr _)) fun y => (sp y _).ne')).mul (sr a)
  -- the neighbours of u
  have nbx : ∀ i, ∃ v : {v // v ≠ u}, ∀ a, Z (En a).1 v.1 ↔ a ≠ i := fun i => by
    let M0 := fm (fun m => l y0 (En m).1) (s0 y0)
    have Md0 : M0.det ≠ 0 := fm_det (x := x y0 u) (by rw [s00]; exact t0) fun z hz => (T.pol y0).kv _ z fun f hf => by
      have := hz (En.symm ⟨f, (T.tab y0 f _).1 hf⟩); rwa [En.apply_symm_apply] at this
    let z := iv M0 *ᵥ Pi.single i.castSucc 1
    have ez0 : ∀ a, l y0 (En a).1 ⬝ᵥ z = if a = i then 1 else 0 := fun a => by
      rw [← fm_c (fun m => l y0 (En m).1) (s0 y0)]
      show (M0 *ᵥ (iv M0 *ᵥ _)) a.castSucc = _
      rw [Matrix.mulVec_mulVec, mul_iv Md0, Matrix.one_mulVec, Pi.single_apply]; simp
    obtain ⟨m, hm⟩ := PT4.NocE.lift_v (Z := Z) (T.pol y0) (T.tab y0) u (z := z) fun f hf => by
      have := ez0 (En.symm ⟨f, (T.tab y0 f _).1 (by first | exact hf | exact (T.tab y0 f _).2 hf)⟩)
      rw [En.apply_symm_apply] at this; rw [this]; split_ifs; exacts [zero_le_one, le_rfl]
    obtain ⟨c, c0, hc⟩ := (T.pol y0).comp _ hm
    have val : ∀ a, (if a = i then (1 : ℝ) else 0) = ∑ v, c v * l y0 (En a).1 ⬝ᵥ x y0 v := fun a => by
      have := congrArg (l y0 (En a).1 ⬝ᵥ ·) hc
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] at this
      rwa [ez0, (T.tab y0 _ _).2 (En a).2, mul_zero, add_zero] at this
    have nn : ∀ a v, 0 ≤ c v * l y0 (En a).1 ⬝ᵥ x y0 v := fun a v => mul_nonneg (c0 v) ((T.pol y0).nn _ _)
    obtain ⟨v, hv⟩ : ∃ v, c v * l y0 (En i).1 ⬝ᵥ x y0 v ≠ 0 := by
      by_contra k; push Not at k
      have := val i; rw [ite_eq_left rfl, Finset.sum_eq_zero fun v _ => k v] at this; exact one_ne_zero this
    have nz : ¬ Z (En i).1 v := fun q => hv (by rw [(T.tab y0 _ _).2 q, mul_zero])
    refine ⟨⟨v, fun q => nz (q ▸ (En i).2)⟩, fun a => ⟨fun h q => nz (q ▸ h), fun h => ?_⟩⟩
    have := val a; rw [ite_eq_right h] at this
    exact (T.tab y0 _ _).1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => nn a v).1 this.symm v (Finset.mem_univ v))).resolve_left (left_ne_zero_of_mul hv))
  choose nb hnb using nbx
  have cp : ∀ y i, 0 < l y (En i).1 ⬝ᵥ x y (nb i).1 := fun y i => lt_of_le_of_ne ((T.pol y).nn _ _) fun q => (hnb i i).1 ((T.tab y _ _).1 q.symm) rfl
  -- the height that puts the neighbours at one height
  let al : Basic E H → Fin (D + 1) → ℝ := fun y i => -(t : ℝ) - s0 y ⬝ᵥ x y (nb i).1 * (l y (En i).1 ⬝ᵥ x y (nb i).1)⁻¹
  have alr : ∀ i, Reg E H fun y => al y i := fun i => ((PT4.Fp.Reg.neg (PT4.Fp.Reg.const t))).sub ((PT4.Fa.Reg.dot s0r (T.xr _)).mul (PT4.Fa.Reg.inv (PT4.Fa.Reg.dot (T.lr _) (T.xr _)) fun y => (cp y i).ne'))
  let sN : Basic E H → EV (D + 2) := fun y => s0 y + ∑ i, al y i • l y (En i).1
  have sNv : ∀ y z, sN y ⬝ᵥ z = s0 y ⬝ᵥ z + ∑ i, al y i * l y (En i).1 ⬝ᵥ z := fun y z => by
    show (s0 y + ∑ i, al y i • l y (En i).1) ⬝ᵥ z = _
    rw [add_dotProduct, sum_dotProduct]; simp only [smul_dotProduct, smul_eq_mul]
  have sN0 : ∀ y, sN y ⬝ᵥ x y u = t := fun y => by rw [sNv, s00, Finset.sum_eq_zero fun i _ => by rw [(T.tab y _ _).2 (En i).2, mul_zero], add_zero]
  have sNb : ∀ y i, sN y ⬝ᵥ x y (nb i).1 = -(t : ℝ) * l y (En i).1 ⬝ᵥ x y (nb i).1 := fun y i => by
    rw [sNv, Finset.sum_eq_single i (fun a _ ha => by rw [(T.tab y _ _).2 ((hnb i a).2 ha), mul_zero]) fun h => absurd (Finset.mem_univ i) h]
    show _ + (-(t : ℝ) - _ * _) * _ = _
    rw [sub_mul, inv_mul_cancel_right₀ (cp y i).ne']; ring
  have sNr : ∀ a, Reg E H fun y => sN y a := fun a => by
    simp only [sN, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (s0r a).add (PT4.Fp.Reg.sum _ fun i => (alr i).mul (T.lr _ a))
  let M : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => fm (fun m => l y (En m).1) (sN y)
  have Md : ∀ y, (M y).det ≠ 0 := fun y => fm_det (x := x y u) (by rw [sN0]; exact t0) fun z hz => (T.pol y).kv _ z fun f hf => by
    have := hz (En.symm ⟨f, (T.tab y f _).1 hf⟩); rwa [En.apply_symm_apply] at this
  have Mr : ∀ a b, Reg E H fun y => M y a b := fm_reg (fun m a => T.lr _ a) sNr
  refine ⟨En, M, nb, by show (E0 (Equiv.swap 0 (E0.symm ⟨f0, hf⟩) 0)).1 = f0; rw [Equiv.swap_apply_left, E0.apply_symm_apply], Md, Mr, fun y => ⟨pol_rn (pol_tr (T.pol y) (Md y)) (Equiv.optionSubtypeNe u) eF, ?_, fun m => ?_, fun k => ?_⟩, fun y i => ⟨l y (En i).1 ⬝ᵥ x y (nb i).1, cp y i, ?_⟩⟩
  · show M y *ᵥ x y (Equiv.optionSubtypeNe u none) = _
    rw [Equiv.optionSubtypeNe_none]
    funext a
    refine Fin.lastCases ?_ (fun m => ?_) a
    · rw [fm_l, sN0]; simp [ez]
    · rw [fm_c, (T.tab y _ _).2 (En m).2]; simp [ez, Fin.castSucc_ne_last]
  · funext a
    have e : (l y (En m).1 ᵥ* iv (M y)) a = l y (En m).1 ⬝ᵥ (iv (M y) *ᵥ Pi.single a 1) := vm_app _ _ _
    show (l y (En m).1 ᵥ* iv (M y)) a = _
    rw [e, ← fm_c (fun m => l y (En m).1) (sN y), Matrix.mulVec_mulVec, mul_iv (Md y), Matrix.one_mulVec, eh, Pi.single_apply, Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  · show 0 < (l y k.1 ᵥ* iv (M y)) ⬝ᵥ (M y *ᵥ x y (Equiv.optionSubtypeNe u none))
    rw [PT4.Jc.iv_dot' (Md y), Equiv.optionSubtypeNe_none]; exact lt_of_le_of_ne ((T.pol y).nn _ _) fun q => k.2 ((T.tab y _ _).1 q.symm)
  · show M y *ᵥ x y (Equiv.optionSubtypeNe u (some (nb i))) = _
    rw [Equiv.optionSubtypeNe_some]
    funext a
    refine Fin.lastCases ?_ (fun m => ?_) a
    · rw [fm_l, sNb]; simp [ez, eh, (Fin.castSucc_ne_last i).symm]; ring
    · rw [fm_c]
      by_cases q : m = i
      · subst q; simp [ez, eh, Fin.castSucc_ne_last]
      · rw [(T.tab y _ _).2 ((hnb i m).2 q)]; simp [ez, eh, Fin.castSucc_ne_last, q]

end corner

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem gluing_two_carriers {D : ℕ} (hD : 3 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {W W' : Type} [Fintype W] [Fintype W']
    {X : Basic E H → W → Fin (D + 1) → ℝ} {X' : Basic E H → W' → Fin (D + 1) → ℝ} {Pi : Set W} {Pi' : Set W'} (C : Carrier E H X Pi) (C' : Carrier E H X' Pi')
    (hP : ∀ y, IsFacet (X y) Pi) (hP' : ∀ y, IsFacet (X' y) Pi') {u : W} (hu : u ∈ Pi) {u' : W'} (hu' : u' ∈ Pi') :
    ∃ (Y : Basic E H → {v // v ≠ u} ⊕ {v // v ≠ u'} → Fin (D + 1) → ℝ) (P : Fin (D + 1) → Set W) (P' : Fin (D + 1) → Set W'),
      Carrier E H Y (jn Pi Pi') ∧ (∀ y, IsFacet (Y y) (jn Pi Pi')) ∧
      (∀ y, ∃ (T T' : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : {v // v ≠ u} → ℝ) (c' : {v // v ≠ u'} → ℝ), (∀ v, 0 < c v ∧ T (ve (X y v.1)) = c v • ve (Y y (.inl v))) ∧ ∀ v, 0 < c' v ∧ T' (ve (X' y v.1)) = c' v • ve (Y y (.inr v))) ∧
      (Function.Injective P ∧ P 0 = Pi ∧ ∀ y F, IsFacet (X y) F ∧ u ∈ F ↔ ∃ i, F = P i) ∧
      (Function.Injective P' ∧ P' 0 = Pi' ∧ ∀ y F, IsFacet (X' y) F ∧ u' ∈ F ↔ ∃ i, F = P' i) ∧
      ∀ y B, IsFacet (Y y) B ↔ (∃ F, IsFacet (X y) F ∧ u ∉ F ∧ B = Sum.inl '' {v | v.1 ∈ F}) ∨ (∃ F, IsFacet (X' y) F ∧ u' ∉ F ∧ B = Sum.inr '' {v | v.1 ∈ F}) ∨ ∃ i, B = jn (P i) (P' i) := by
  classical
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  obtain ⟨Φ, _, l, Z, T, -⟩ := C.tab y0
  obtain ⟨Φ', _, l', Z', T', -⟩ := C'.tab y0
  obtain ⟨f0, hf0⟩ := facet_zero (T.pol y0) (T.tab y0) (hP y0)
  obtain ⟨f0', hf0'⟩ := facet_zero (T'.pol y0) (T'.tab y0) (hP' y0)
  obtain ⟨En, M, nb, En0, Md, Mr, Co, Nx⟩ := neighbour_corner T y0 hu ((hf0 u).2 hu) (t := 1) (by norm_num)
  obtain ⟨En', M', nb', En0', Md', Mr', Co', Nx'⟩ := neighbour_corner T' y0 hu' ((hf0' u').2 hu') (t := -1) (by norm_num)
  replace Co : ∀ y, Cor1 1 (fun o : Option {v // v ≠ u} => M y *ᵥ ve (X y (Equiv.optionSubtypeNe u o))) fun f : Fin (D + 1) ⊕ {f // ¬ Z f u} => l y (ix En f) ᵥ* iv (M y) := fun y => by have := Co y; rwa [Rat.cast_one] at this
  replace Co' : ∀ y, Cor1 (-1) (fun o : Option {v // v ≠ u'} => M' y *ᵥ ve (X' y (Equiv.optionSubtypeNe u' o))) fun f : Fin (D + 1) ⊕ {f // ¬ Z' f u'} => l' y (ix En' f) ᵥ* iv (M' y) := fun y => by have := Co' y; rwa [Rat.cast_neg, Rat.cast_one] at this
  let xc : Basic E H → Option {v // v ≠ u} → EV (D + 2) := fun y o => M y *ᵥ ve (X y (Equiv.optionSubtypeNe u o))
  let xc' : Basic E H → Option {v // v ≠ u'} → EV (D + 2) := fun y o => M' y *ᵥ ve (X' y (Equiv.optionSubtypeNe u' o))
  let lc : Basic E H → Fin (D + 1) ⊕ {f // ¬ Z f u} → EV (D + 2) := fun y f => l y (ix En f) ᵥ* iv (M y)
  let lc' : Basic E H → Fin (D + 1) ⊕ {f // ¬ Z' f u'} → EV (D + 2) := fun y f => l' y (ix En' f) ᵥ* iv (M' y)
  have xs1 : ∀ y v, xc y (some v) = M y *ᵥ ve (X y v.1) := fun y v => by show M y *ᵥ _ = _; rw [Equiv.optionSubtypeNe_some]
  have xs1' : ∀ y v, xc' y (some v) = M' y *ᵥ ve (X' y v.1) := fun y v => by show M' y *ᵥ _ = _; rw [Equiv.optionSubtypeNe_some]
  have tc : ∀ y e v, lc y e ⬝ᵥ xc y (some v) = 0 ↔ Z (ix En e) v.1 := fun y e v => by rw [xs1]; show (_ ᵥ* _) ⬝ᵥ _ = 0 ↔ _; rw [PT4.Jc.iv_dot' (Md y)]; exact T.tab y _ _
  have tc' : ∀ y e v, lc' y e ⬝ᵥ xc' y (some v) = 0 ↔ Z' (ix En' e) v.1 := fun y e v => by rw [xs1']; show (_ ᵥ* _) ⬝ᵥ _ = 0 ↔ _; rw [PT4.Jc.iv_dot' (Md' y)]; exact T'.tab y _ _
  have xr : ∀ o a, Reg E H fun y => xc y o a := fun o a => PT4.Fa.Reg.dot (fun b => Mr a b) (T.xr _)
  have xr' : ∀ o a, Reg E H fun y => xc' y o a := fun o a => PT4.Fa.Reg.dot (fun b => Mr' a b) (T'.xr _)
  -- the two slices
  have PS : ∀ y, Pol (xs (xc y) (xc' y)) (ls (lc y) (lc' y)) := fun y => two_slices (by omega) (Co y) (Co' y) (nb := nb) (by have := Nx y; rwa [Rat.cast_one] at this) (nb' := nb') (by have := Nx' y; rwa [Rat.cast_neg, Rat.cast_one] at this)
  have q1 : ∀ y k v, 0 < lc y (.inr k) ⬝ᵥ xc' y (some v) := fun y => cross (Co y) (Co' y) (by norm_num) (nb := nb) (by have := Nx y; rwa [Rat.cast_one] at this) (nb' := nb') (by have := Nx' y; rwa [Rat.cast_neg, Rat.cast_one] at this)
  have q2 : ∀ y k v, 0 < lc' y (.inr k) ⬝ᵥ xc y (some v) := fun y => cross (Co' y) (by rw [neg_neg]; exact Co y) (by norm_num) (nb := nb') (by have := Nx' y; rwa [Rat.cast_neg, Rat.cast_one] at this) (nb' := nb) (by rw [neg_neg]; have := Nx y; rwa [Rat.cast_one] at this)
  -- the table of the sum
  let Zs : Fin (D + 1) ⊕ ({f // ¬ Z f u} ⊕ {f // ¬ Z' f u'}) → {v // v ≠ u} ⊕ {v // v ≠ u'} → Prop := sZ (fun e v => Z (ix En e) v.1) fun e v => Z' (ix En' e) v.1
  have ll : ∀ y e, ls (lc y) (lc' y) (Sum.map id Sum.inl e) = lc y e := fun y e => by
    rcases e with j | k
    · exact ((Co y).lh j).symm
    · rfl
  have lr2 : ∀ y e, ls (lc y) (lc' y) (Sum.map id Sum.inr e) = lc' y e := fun y e => by
    rcases e with j | k
    · exact ((Co' y).lh j).symm
    · rfl
  have ts : ∀ y f w, ls (lc y) (lc' y) f ⬝ᵥ xs (xc y) (xc' y) w = 0 ↔ Zs f w := fun y f w => by
    rcases w with v | v
    · rcases f with j | k | k
      · have := tc y (.inl j) v; rw [← ll] at this; exact this
      · exact tc y (.inr k) v
      · exact iff_of_false (q2 y k v).ne' id
    · rcases f with j | k | k
      · have := tc' y (.inl j) v; rw [← lr2] at this; exact this
      · exact iff_of_false (q1 y k v).ne' id
      · exact tc' y (.inr k) v
  -- the slice
  have hp : ∀ y w, 0 < hS D ⬝ᵥ xs (xc y) (xc' y) w := fun y w => by
    rcases w with v | v
    · exact (Co y).sumpos v
    · exact (Co' y).sumpos v
  have xsr : ∀ w a, Reg E H fun y => xs (xc y) (xc' y) w a := fun w a => by
    rcases w with v | v
    · exact xr _ a
    · exact xr' _ a
  let Y : Basic E H → {v // v ≠ u} ⊕ {v // v ≠ u'} → Fin (D + 1) → ℝ := fun y w k => (hS D ⬝ᵥ xs (xc y) (xc' y) w)⁻¹ * xs (xc y) (xc' y) w k.succ
  have NY : ∀ y w, Nm D (xs (xc y) (xc' y) w) = (hS D ⬝ᵥ xs (xc y) (xc' y) w) • ve (Y y w) := fun y w => by
    rw [Nm_app]; funext a
    refine Fin.cases ?_ (fun k => ?_) a
    · exact (mul_one _).symm
    · exact (mul_inv_cancel_left₀ (hp y w).ne' _).symm
  choose l2 P2 d2 using fun y => pol_lin (PS y) (Nm D) (hp y) (NY y)
  have tb2 : ∀ y f w, l2 y f ⬝ᵥ ve (Y y w) = 0 ↔ Zs f w := fun y f w => by
    have := d2 y f (xs (xc y) (xc' y) w)
    rw [NY, dotProduct_smul, smul_eq_mul] at this
    rw [← ts y f w, ← this]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left (hp y w).ne'⟩
  have jz : ∀ j, {w | Zs (.inl j) w} = jn {v | Z (En j).1 v} {v | Z' (En' j).1 v} := fun j => by
    ext w; rcases w with v | v
    · exact ⟨fun h => .inl ⟨v, h, rfl⟩, by rintro (⟨v', h, e⟩ | ⟨v', h, e⟩); exacts [Sum.inl.inj e ▸ h, absurd e Sum.inr_ne_inl]⟩
    · exact ⟨fun h => .inr ⟨v, h, rfl⟩, by rintro (⟨v', h, e⟩ | ⟨v', h, e⟩); exacts [absurd e Sum.inl_ne_inr, Sum.inr.inj e ▸ h]⟩
  have z0 : {v | Z (En 0).1 v} = Pi := by rw [En0]; exact Set.ext hf0
  have z0' : {v | Z' (En' 0).1 v} = Pi' := by rw [En0']; exact Set.ext hf0'
  have j0 : {w | Zs (.inl 0) w} = jn Pi Pi' := by rw [jz, z0, z0']
  obtain ⟨g1, h1, h2⟩ : ∃ g1 ∈ Pi, g1 ≠ u := by
    obtain ⟨g, g', a, b, c, -⟩ := (C.P2 y0).2
    by_cases q : g = u
    · exact ⟨g', b, fun k => c (q.trans k.symm)⟩
    · exact ⟨g, a, q⟩
  have R := carrier_of_tables (Z := Zs) (by omega) (fun w k => (PT4.Fa.Reg.inv (PT4.Fa.Reg.dot hS_reg (xsr w)) fun y => (hp y w).ne').mul (xsr w k.succ)) P2 tb2 (.inl 0) (.inl ⟨g1, h2⟩)
    (by show Z (En 0).1 g1; rw [En0]; exact (hf0 g1).2 h1) (fun w hw => ?_) fun y a ha z hz => ?_
  · obtain ⟨R1, R2⟩ := R
    rw [j0] at R1
    have fX : ∀ y F, IsFacet (X y) F ↔ ∃ f, F = {v | Z f v} := fun y F => ⟨fun h => by obtain ⟨f, hf⟩ := facet_zero (T.pol y) (T.tab y) h; exact ⟨f, Set.ext fun v => (hf v).symm⟩, by rintro ⟨f, rfl⟩; exact zero_facet (T.pol y) (T.tab y) f⟩
    have fX' : ∀ y F, IsFacet (X' y) F ↔ ∃ f, F = {v | Z' f v} := fun y F => ⟨fun h => by obtain ⟨f, hf⟩ := facet_zero (T'.pol y) (T'.tab y) h; exact ⟨f, Set.ext fun v => (hf v).symm⟩, by rintro ⟨f, rfl⟩; exact zero_facet (T'.pol y) (T'.tab y) f⟩
    refine ⟨Y, fun j => {v | Z (En j).1 v}, fun j => {v | Z' (En' j).1 v}, R1, fun y => (R2 y _).2 ⟨.inl 0, j0.symm⟩, fun y => ?_, ⟨fun i j h => ?_, z0, fun y F => ?_⟩, ⟨fun i j h => ?_, z0', fun y F => ?_⟩, fun y B => (R2 y B).trans ?_⟩
    · refine ⟨(PT4.Pa.eqm (Md y)).trans (Nm D), (PT4.Pa.eqm (Md' y)).trans (Nm D), fun v => hS D ⬝ᵥ xs (xc y) (xc' y) (.inl v), fun v => hS D ⬝ᵥ xs (xc y) (xc' y) (.inr v), fun v => ⟨hp y _, ?_⟩, fun v => ⟨hp y _, ?_⟩⟩
      · rw [← NY, LinearEquiv.trans_apply, PT4.Pa.eqm_apply]; exact congrArg (Nm D) (xs1 y v).symm
      · rw [← NY, LinearEquiv.trans_apply, PT4.Pa.eqm_apply]; exact congrArg (Nm D) (xs1' y v).symm
    · exact En.injective (Subtype.ext (zero_inj (T.pol y0) (T.tab y0) fun v => Set.ext_iff.1 h v))
    · constructor
      · rintro ⟨h, k⟩
        obtain ⟨f, rfl⟩ := (fX y F).1 h
        exact ⟨En.symm ⟨f, k⟩, by show _ = {v | Z (En (En.symm ⟨f, k⟩)).1 v}; rw [En.apply_symm_apply]⟩
      · rintro ⟨i, rfl⟩; exact ⟨(fX y _).2 ⟨_, rfl⟩, (En i).2⟩
    · exact En'.injective (Subtype.ext (zero_inj (T'.pol y0) (T'.tab y0) fun v => Set.ext_iff.1 h v))
    · constructor
      · rintro ⟨h, k⟩
        obtain ⟨f, rfl⟩ := (fX' y F).1 h
        exact ⟨En'.symm ⟨f, k⟩, by show _ = {v | Z' (En' (En'.symm ⟨f, k⟩)).1 v}; rw [En'.apply_symm_apply]⟩
      · rintro ⟨i, rfl⟩; exact ⟨(fX' y _).2 ⟨_, rfl⟩, (En' i).2⟩
    · have kl : ∀ k : {f // ¬ Z f u}, {w | Zs (.inr (.inl k)) w} = Sum.inl '' {v | v.1 ∈ {v | Z k.1 v}} := fun k => by
        ext w; rcases w with v | v
        · exact ⟨fun h => ⟨v, h, rfl⟩, by rintro ⟨v', h, e⟩; exact Sum.inl.inj e ▸ h⟩
        · exact ⟨fun h => h.elim, by rintro ⟨v', h, e⟩; exact absurd e Sum.inl_ne_inr⟩
      have kr : ∀ k : {f // ¬ Z' f u'}, {w | Zs (.inr (.inr k)) w} = Sum.inr '' {v | v.1 ∈ {v | Z' k.1 v}} := fun k => by
        ext w; rcases w with v | v
        · exact ⟨fun h => h.elim, by rintro ⟨v', h, e⟩; exact absurd e Sum.inr_ne_inl⟩
        · exact ⟨fun h => ⟨v, h, rfl⟩, by rintro ⟨v', h, e⟩; exact Sum.inr.inj e ▸ h⟩
      constructor
      · rintro ⟨j | k | k, rfl⟩
        · exact .inr (.inr ⟨j, jz j⟩)
        · exact .inl ⟨_, (fX y _).2 ⟨k.1, rfl⟩, k.2, kl k⟩
        · exact .inr (.inl ⟨_, (fX' y _).2 ⟨k.1, rfl⟩, k.2, kr k⟩)
      · rintro (⟨F, h, k, rfl⟩ | ⟨F, h, k, rfl⟩ | ⟨i, rfl⟩)
        · obtain ⟨f, rfl⟩ := (fX y F).1 h
          exact ⟨.inr (.inl ⟨f, k⟩), (kl ⟨f, k⟩).symm⟩
        · obtain ⟨f, rfl⟩ := (fX' y F).1 h
          exact ⟨.inr (.inr ⟨f, k⟩), (kr ⟨f, k⟩).symm⟩
        · exact ⟨.inl i, (jz i).symm⟩
  · rcases w with v | v
    · refine (sZ_cardl v).trans ((ix_card En v.1).trans (T.P1 v.1 ((hf0 _).1 ?_)))
      have : Z (En 0).1 v.1 := hw
      rwa [En0] at this
    · refine (sZ_cardr v).trans ((ix_card En' v.1).trans (T'.P1 v.1 ((hf0' _).1 ?_)))
      have : Z' (En' 0).1 v.1 := hw
      rwa [En0'] at this
  · obtain ⟨z, rfl⟩ := (Nm D).surjective z
    suffices h : ∃ c : ℝ, z = c • xs (xc y) (xc' y) a by
      obtain ⟨c, hc⟩ := h
      exact ⟨c * hS D ⬝ᵥ xs (xc y) (xc' y) a, by rw [hc, map_smul, NY, smul_smul]⟩
    rcases a with v | v
    · have hv : v.1 ∉ Pi := fun k => ha (by show Z (En 0).1 v.1; rw [En0]; exact (hf0 _).2 k)
      obtain ⟨c, hc⟩ := p3_side (by omega) T hf0 En0 (Md y) (Co y) hv (z := z) fun e h1 ⟨g, g1, g2⟩ => by
        have := hz (Sum.map id Sum.inl e) ((sZ_l e v).2 h1) ⟨.inl g, by show Z (En 0).1 g.1; rw [En0]; exact g1, (sZ_l e g).2 g2⟩
        rw [d2, ll] at this; exact this
      exact ⟨c, hc.trans (congrArg (c • ·) (xs1 y v).symm)⟩
    · have hv : v.1 ∉ Pi' := fun k => ha (by show Z' (En' 0).1 v.1; rw [En0']; exact (hf0' _).2 k)
      obtain ⟨c, hc⟩ := p3_side (by omega) T' hf0' En0' (Md' y) (Co' y) hv (z := z) fun e h1 ⟨g, g1, g2⟩ => by
        have := hz (Sum.map id Sum.inr e) ((sZ_r e v).2 h1) ⟨.inr g, by show Z' (En' 0).1 g.1; rw [En0']; exact g1, (sZ_r e g).2 g2⟩
        rw [d2, lr2] at this; exact this
      exact ⟨c, hc.trans (congrArg (c • ·) (xs1' y v).symm)⟩

end MarkedFacetsShort.GluedSum
