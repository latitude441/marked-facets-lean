/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.LeafGlueing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
From a slab to a one-table fan.
Write a vector of R x R^n as (t, z + t o). A form l with l(1, o) > 0 is l(1, o) (t - H_l(z)). So the cone is the set t >= max H_l(z), and its facet l is the graph of H_l over the cell where H_l is the greatest form. The zero pattern of H_l - H_l' at the rays of the facet l is the table, so it is constant; `tfan_of` gives the fan. A ray of a facet is extreme in it, because its zeros give it (`kv`). For the slab let o be the sum of all vectors D_v and D'_u, divided by the sum of the h.D'_u. A facet form that is 0 at (1, o) is 0 on both marked facets, so it would be both of them.

Notes on the statements. One can also take the centre o in the 4-polytope and the gauge as a function on V. Here the coordinate is chosen so that the gauge is 0 on the old body; this differs from it by a linear form. So the vertex over a ray r is r + H(r) o, exactly the old vector on the two marked cells. No cited theorem.

=== STATEMENTS
* `pr o`: the projection of R x R^n to R^n along (1, o).
* `Hf o l`: the linear form of the hyperplane l = 0, read along (1, o).
* `cone_fan`: the facets of a family of cones in R x R^n with one table, projected along an inner vector (1, o), are a one-table fan with a strictly convex function.
* `slab_fan`: for a slab from D to D' this gives a fan with two marked cells without a common ray; the function is 0 on the first one; the rays of the first one are the vectors D, the rays of the second one are D'_u - (h.D'_u) o, with the value h.D'_u.
* `pr_lift`: the point over z at the height t
-/

/-! # Marked facets exact: leaf slab fan

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.CbL

open PT4.Cb

section pr

variable {n : ℕ}

/-- the projection of R x R^n to R^n along (1, o) -/
def pr (o : EV n) : EV (n + 1) →ₗ[ℝ] EV n where
  toFun u := Fin.tail u - u 0 • o
  map_add' u w := by funext i; simp [Fin.tail]; ring
  map_smul' t u := by funext i; simp [Fin.tail]; ring

theorem pr_up (o v : EV n) (s : ℝ) : pr o (up s v) = v - s • o := by show Fin.tail (up s v) - (up s v) 0 • o = _; rw [up_tail, up_zero]

/-- the point over z at the height t -/
theorem pr_lift (o z : EV n) (t : ℝ) : pr o (up t (z + t • o)) = z := by rw [pr_up, add_sub_cancel_right]

theorem lift_pr (o : EV n) (u : EV (n + 1)) : up (u 0) (pr o u + u 0 • o) = u := by
  show up (u 0) (Fin.tail u - u 0 • o + u 0 • o) = u
  rw [sub_add_cancel, up_eta]

/-- the linear form on R^n of the hyperplane l = 0, read along (1, o) -/
noncomputable def Hf (o : EV n) (l : EV (n + 1)) : EV n := (-(l ⬝ᵥ up 1 o)⁻¹) • Fin.tail l

theorem Hf_eq {o : EV n} {l : EV (n + 1)} (h : 0 < l ⬝ᵥ up 1 o) (z : EV n) (t : ℝ) : l ⬝ᵥ up t (z + t • o) = (l ⬝ᵥ up 1 o) * (t - Hf o l ⬝ᵥ z) := by
  have e : l ⬝ᵥ up 1 o = l 0 + Fin.tail l ⬝ᵥ o := by conv_lhs => rw [← up_eta l, up_dot, mul_one]
  have e2 : l ⬝ᵥ up t (z + t • o) = l 0 * t + (Fin.tail l ⬝ᵥ z + t * (Fin.tail l ⬝ᵥ o)) := by conv_lhs => rw [← up_eta l, up_dot, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e3 : (l ⬝ᵥ up 1 o) * (Hf o l ⬝ᵥ z) = -(Fin.tail l ⬝ᵥ z) := by
    unfold Hf; rw [smul_dotProduct, smul_eq_mul, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  rw [mul_sub, e3, e2, e]; ring

theorem Hf_pr {o : EV n} {l : EV (n + 1)} (h : 0 < l ⬝ᵥ up 1 o) (u : EV (n + 1)) : l ⬝ᵥ u = (l ⬝ᵥ up 1 o) * (u 0 - Hf o l ⬝ᵥ pr o u) := by
  conv_lhs => rw [← lift_pr o u]
  exact Hf_eq h _ _

end pr

/-- THE FAN OF A FAMILY OF CONES: the facets of a family of cones in R x R^n with one table, projected along an inner vector (1, o), are a one-table fan with a strictly convex function (the gauge) -/
theorem cone_fan {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) [Nonempty S] {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] [DecidableEq W] {x : S → W → EV (n + 1)} {l : S → Φ → EV (n + 1)} {Z : Φ → W → Prop} (H : Fam F x l Z) [Nonempty Φ]
    {o : S → EV n} (oF : CV F o) (op : ∀ y f, 0 < l y f ⬝ᵥ up 1 (o y)) :
    ∃ (c : Φ → Finset W) (P : S → Finset W → EV n), (∀ f w, w ∈ c f ↔ Z f w) ∧ (∀ y f, P y (c f) = Hf (o y) (l y f)) ∧
      TFan F (fun y w => pr (o y) (x y w)) (univ.image c) ∧ PLf F (fun y w => pr (o y) (x y w)) (univ.image c) P ∧ SC (fun y w => pr (o y) (x y w)) (univ.image c) P := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  let r : S → W → EV n := fun y w => pr (o y) (x y w)
  let c : Φ → Finset W := fun f => univ.filter fun w => Z f w
  have mc : ∀ {f w}, w ∈ c f ↔ Z f w := fun {f w} => by simp [c]
  let h : S → Φ → EV n := fun y f => Hf (o y) (l y f)
  have key : ∀ y f w, l y f ⬝ᵥ x y w = (l y f ⬝ᵥ up 1 (o y)) * (x y w 0 - h y f ⬝ᵥ r y w) := fun y f w => Hf_pr (op y f) _
  have le : ∀ y f w, h y f ⬝ᵥ r y w ≤ x y w 0 := fun y f w => by
    have := (H.pol y).nn f w
    rw [key] at this; exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this (op y f))
  have eq : ∀ y f w, h y f ⬝ᵥ r y w = x y w 0 ↔ Z f w := fun y f w => by
    rw [← H.tab y f w, key, mul_eq_zero, or_iff_right (op y f).ne', sub_eq_zero, eq_comm]
  have sub : ∀ {f f'}, (∀ w, Z f w → Z f' w) → f' = f := fun {f f'} q => sub_eq (H.pol y0) fun w hw => (H.tab y0 _ _).2 (q w ((H.tab y0 _ _).1 hw))
  have hF1 : ∀ f, CV F fun y => h y f := fun f => by
    have a : (fun y => l y f ⬝ᵥ up 1 (o y)) ∈ F := (H.lr f).dot hF (CV.up (cls_one hF) oF)
    exact CV.smul hF (cls_neg hF (hF.inv _ a fun y => (op y f).ne')) (H.lr f).tail
  have rF : ∀ w, CV F fun y => r y w := fun w => CV.sub hF (H.xr w).tail (CV.smul hF (H.xr w 0) oF)
  have lf : ∀ y {k w}, w ∈ c k → x y w = up (h y k ⬝ᵥ r y w) (r y w + (h y k ⬝ᵥ r y w) • o y) := fun y {k w} hw => by
    rw [(eq y k w).2 (mc.1 hw)]; exact (lift_pr (o y) (x y w)).symm
  have co : ∀ y k z, (∀ f, 0 ≤ (h y k - h y f) ⬝ᵥ z) → InS (r y) (c k) z := fun y k z hz => by
    obtain ⟨b, b0, hb⟩ := (H.pol y).comp (up (h y k ⬝ᵥ z) (z + (h y k ⬝ᵥ z) • o y)) fun f => by
      rw [Hf_eq (op y f)]; refine mul_nonneg (op y f).le ?_
      have := hz f; rw [sub_dotProduct] at this; exact this
    have z0 : l y k ⬝ᵥ ∑ w, b w • x y w = 0 := by
      rw [← hb, Hf_eq (op y k)]; show _ * (h y k ⬝ᵥ z - h y k ⬝ᵥ z) = 0; rw [sub_self, mul_zero]
    rw [dotProduct_sum] at z0
    have z1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (b0 w) ((H.pol y).nn k w)).1 z0
    refine ⟨b, b0, fun w hw => ?_, ?_⟩
    · have := z1 w (mem_univ w)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact mc.2 ((H.tab y k w).1 ((mul_eq_zero.1 this).resolve_left hw))
    · have := congrArg (pr (o y)) hb
      rw [pr_lift, map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun w _ => map_smul _ _ _
  have dn : ∀ y k f, ∀ w ∈ c k, 0 ≤ (h y k - h y f) ⬝ᵥ r y w ∧ ((h y k - h y f) ⬝ᵥ r y w = 0 ↔ Z f w) := fun y k f w hw => by
    rw [sub_dotProduct, (eq y k w).2 (mc.1 hw)]
    exact ⟨sub_nonneg.2 (le y f w), by rw [sub_eq_zero, eq_comm]; exact eq y f w⟩
  obtain ⟨s, s1, s2, T, -, -⟩ := tfan_of (F := F) (x := r) c (fun k w _ => rF w) (Φ := fun k => {f // f ≠ k}) (m := fun k y f => h y k - h y f.1) (Z := fun k f w => Z f.1 w)
    (fun k f => CV.sub hF (hF1 k) (hF1 f.1)) (fun y k f w hw => (dn y k f.1 w hw).1) (fun y k f w hw => (dn y k f.1 w hw).2)
    (fun y k => by
      obtain ⟨p, hp⟩ := (H.pol y).pos
      refine ⟨Fin.tail p + (p ⬝ᵥ up 1 (o y)) • h y k, fun w hw => ?_⟩
      have := hp w
      have e : p ⬝ᵥ up 1 (o y) = p 0 + Fin.tail p ⬝ᵥ o y := by conv_lhs => rw [← up_eta p, up_dot, mul_one]
      rw [lf y hw, ← up_eta p, up_dot, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, e]; linarith)
    (fun y k => span_of fun q hq => by
      obtain ⟨t, ht⟩ := (H.pol y).kf k (up (-(q ⬝ᵥ o y)) q) fun w hw => by
        have hw : w ∈ c k := mc.2 ((H.tab y k w).1 hw)
        rw [lf y hw, up_dot, dotProduct_add, dotProduct_smul, smul_eq_mul, hq w hw]; ring
      have e : up (-(q ⬝ᵥ o y)) q ⬝ᵥ up 1 (o y) = 0 := by rw [up_dot]; ring
      rw [ht, smul_dotProduct, smul_eq_mul] at e
      rw [(mul_eq_zero.1 e).resolve_right (op y k).ne', zero_smul] at ht
      have := congrArg Fin.tail ht
      rwa [up_tail] at this)
    (fun k f => by
      by_contra q; push Not at q
      exact f.2 (sub fun w hw => q w (mc.2 hw)))
    (fun y k z hz => co y k z fun f => by
      by_cases q : f = k
      · subst q; rw [sub_self, zero_dotProduct]
      · exact hz ⟨f, q⟩)
    (fun y z => by
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image (univ : Finset Φ) (fun f => h y f ⬝ᵥ z) Finset.univ_nonempty
      exact ⟨k, co y k z fun f => by rw [sub_dotProduct]; exact sub_nonneg.2 (hk f (mem_univ f))⟩)
    (fun y k k' => ⟨h y k - h y k', fun w hw => by rw [mc]; exact dn y k k' w hw, fun z hz hz' => by
      have a1 := hz.dot fun w hw => (dn y k k' w hw).1
      have a2 := hz'.dot fun w hw => (dn y k' k w hw).1
      rw [sub_dotProduct] at a1 a2 ⊢; linarith⟩)
    fun k w hw w' hw' q => by
      obtain ⟨t, -, ht⟩ := q y0
      refine ((H.pol y0).iv w w' t ?_).symm
      have ht : r y0 w' = t • r y0 w := ht
      rw [lf y0 hw', lf y0 hw, up_smul, ht, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]
  have sc : s = c := by
    funext k
    refine Finset.Subset.antisymm (s1 k) fun w hw => (s2 k w hw).2 fun w' hw' q => ?_
    obtain ⟨t, ht⟩ := (H.pol y0).kv w (x y0 w') fun f hf => (H.tab y0 f w').2 (by
      by_cases k' : f = k
      · subst k'; exact mc.1 hw'
      · exact q ⟨f, k'⟩ ((H.tab y0 f w).1 hf))
    exact (H.pol y0).iv w w' t ht
  rw [sc] at T
  have ci : ∀ {f f'}, c f = c f' → f = f' := fun {f f'} q => sub fun w hw => mc.1 (q ▸ mc.2 hw : w ∈ c f)
  let P : S → Finset W → EV n := fun y A => if q : ∃ f, c f = A then h y q.choose else 0
  have hP : ∀ y f, P y (c f) = h y f := fun y f => by
    have q : ∃ f', c f' = c f := ⟨f, rfl⟩
    show (if q : ∃ f', c f' = c f then h y q.choose else 0) = _
    rw [dite_eq_left q, ci q.choose_spec]
  refine ⟨c, P, fun f w => mc, hP, T, ⟨fun A hA => ?_, fun y A hA A' hA' w hw hw' => ?_⟩, fun y A A' hW w hw hw' => ?_⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hA
    simp only [hP]; exact hF1 f
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hA'
    rw [hP, hP]; exact ((eq y f w).2 (mc.1 hw)).trans ((eq y f' w).2 (mc.1 hw')).symm
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hW.1
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hW.2.1
    have a := dn y f' f w hw
    show 0 < (P y (c f') - P y (c f)) ⬝ᵥ r y w
    rw [hP, hP]; exact lt_of_le_of_ne a.1 fun q => hw' (mc.2 (a.2.1 q.symm))

/-- FROM THE SLAB TO THE FAN: the marked cells are `c0` (the old body) and `c1` (the new body); the function is 0 on `c0` -/
theorem slab_fan {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) [Nonempty S] {n : ℕ} {h : S → EV n} (hh : CV F h) {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV n} {D' : S → V' → EV n} (hs : Slab F h D D') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (o : S → EV n) (r : S → W → EV n) (C : Finset (Finset W)) (P : S → Finset W → EV n) (c : Bool → Finset W) (e : V → W) (e' : V' → W) (t : S → ℝ),
      CV F o ∧ (∀ u, CV F fun y => D' y u) ∧ (∀ y u, 0 < h y ⬝ᵥ D' y u) ∧ (∀ y, 0 < t y) ∧ (∀ y, t y = ∑ u, h y ⬝ᵥ D' y u) ∧ (∀ y, t y • o y = ∑ v, D y v + ∑ u, D' y u) ∧
      TFan F r C ∧ PLf F r C P ∧ SC r C P ∧ Mrk C c ∧ (∀ w, w ∈ c false ↔ ∃ v, w = e v) ∧ (∀ w, w ∈ c true ↔ ∃ u, w = e' u) ∧ Function.Injective e ∧ Function.Injective e' ∧
      (∀ y v, r y (e v) = D y v) ∧ (∀ y u, r y (e' u) = D' y u - (h y ⬝ᵥ D' y u) • o y) ∧ (∀ y, P y (c false) = 0) ∧ ∀ y u, P y (c true) ⬝ᵥ r y (e' u) = h y ⬝ᵥ D' y u := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := hs
  have DF : ∀ u, CV F fun y => D' y u := fun u => by
    have := (Q.fam.xr (e' u)).tail
    simpa only [Q.x1, up_tail] using this
  have hp : ∀ y u, 0 < h y ⬝ᵥ D' y u := fun y u => by
    have := pol_pos (Q.fam.pol y) (f := f0) (v := e' u) fun z => Q.dj u ((Q.fam.tab y _ _).1 z)
    rw [Q.l0, Q.x1, up_dot] at this; simpa using this
  have nV : Nonempty V' := by
    by_contra q
    rw [not_nonempty_iff] at q
    obtain ⟨t, ht⟩ := (Q.fam.pol y0).kf f1 (l y0 f0) fun w hw => by
      obtain ⟨u, -⟩ := (Q.z1 w).1 ((Q.fam.tab y0 _ _).1 hw); exact q.elim u
    exact Q.ne ((Q.fam.pol y0).jf f1 f0 t ht)
  let t : S → ℝ := fun y => ∑ u, h y ⬝ᵥ D' y u
  have t0 : ∀ y, 0 < t y := fun y => Finset.sum_pos (fun u _ => hp y u) Finset.univ_nonempty
  have tF : t ∈ F := cls_sum hF _ _ fun u _ => hh.dot hF (DF u)
  have xe : ∀ y v, x y (e v) = up 0 (D y v) := Q.x0
  have DF0 : ∀ v, CV F fun y => D y v := fun v => by
    have := (Q.fam.xr (e v)).tail
    simpa only [Q.x0, up_tail] using this
  let o : S → EV n := fun y => (t y)⁻¹ • (∑ v, D y v + ∑ u, D' y u)
  have oF : CV F o := CV.smul hF (hF.inv _ tF fun y => (t0 y).ne') (CV.add hF (CV.sum hF DF0) (CV.sum hF DF))
  have ot : ∀ y, t y • o y = ∑ v, D y v + ∑ u, D' y u := fun y => by show t y • ((t y)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ (t0 y).ne', one_smul]
  -- (1, o) is an inner vector
  have ps : ∀ y f, t y * (l y f ⬝ᵥ up 1 (o y)) = ∑ v, l y f ⬝ᵥ x y (e v) + ∑ u, l y f ⬝ᵥ x y (e' u) := fun y f => by
    rw [← dotProduct_sum, ← dotProduct_sum, ← dotProduct_add, ← smul_eq_mul, ← dotProduct_smul]
    congr 1
    rw [up_smul, ot, mul_one]
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Q.x0, Q.x1, PT4.Jl.up, Finset.sum_apply, t]
    · simp [Q.x0, Q.x1, PT4.Jl.up, Finset.sum_apply]
  have op : ∀ y f, 0 < l y f ⬝ᵥ up 1 (o y) := fun y f => by
    have n1 : ∀ v, 0 ≤ l y f ⬝ᵥ x y (e v) := fun v => (Q.fam.pol y).nn _ _
    have n2 : ∀ u, 0 ≤ l y f ⬝ᵥ x y (e' u) := fun u => (Q.fam.pol y).nn _ _
    refine pos_of_mul_pos_right (a := t y) ?_ (t0 y).le
    rw [ps]
    refine lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun v _ => n1 v) (Finset.sum_nonneg fun u _ => n2 u)) fun z => ?_
    have z1 : ∑ v, l y f ⬝ᵥ x y (e v) = 0 := by have := Finset.sum_nonneg fun v (_ : v ∈ univ) => n1 v; have := Finset.sum_nonneg fun u (_ : u ∈ univ) => n2 u; linarith
    have z2 : ∑ u, l y f ⬝ᵥ x y (e' u) = 0 := by linarith
    have a1 : f = f0 := sub_eq (Q.fam.pol y) fun w hw => by
      obtain ⟨v, rfl⟩ := (Q.z0 w).1 ((Q.fam.tab y _ _).1 hw); exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => n1 v).1 z1 v (mem_univ v)
    have a2 : f = f1 := sub_eq (Q.fam.pol y) fun w hw => by
      obtain ⟨u, rfl⟩ := (Q.z1 w).1 ((Q.fam.tab y _ _).1 hw); exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => n2 u).1 z2 u (mem_univ u)
    exact Q.ne (a1.symm.trans a2)
  have : Nonempty Φ := ⟨f0⟩
  obtain ⟨c, P, mc, hP, T, PP, G⟩ := cone_fan hF Q.fam oF op
  refine ⟨W, inferInstance, inferInstance, o, fun y w => pr (o y) (x y w), univ.image c, P, fun b => c (if b then f1 else f0), e, e', t, oF, DF, hp, t0, fun y => rfl, ot, T, PP, G, ⟨fun b => Finset.mem_image_of_mem _ (mem_univ _), ?_⟩, ?_, ?_, Q.i0, Q.i1, ?_, ?_, ?_, ?_⟩
  · have dj : Disjoint (c f0) (c f1) := Finset.disjoint_left.2 fun w h0 h1 => by
      obtain ⟨u, rfl⟩ := (Q.z1 w).1 ((mc _ _).1 h1); exact Q.dj u ((mc _ _).1 h0)
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact dj
    · exact dj.symm
    · exact absurd rfl hij
  · intro w; show w ∈ c f0 ↔ _; rw [mc, Q.z0]
  · intro w; show w ∈ c f1 ↔ _; rw [mc, Q.z1]
  · intro y v; show pr (o y) (x y (e v)) = _; rw [Q.x0, pr_up, zero_smul, sub_zero]
  · intro y u; show pr (o y) (x y (e' u)) = _; rw [Q.x1, pr_up]
  · intro y; show P y (c f0) = 0
    rw [hP]; unfold Hf; rw [Q.l0, up_tail, smul_zero]
  · intro y u; show P y (c f1) ⬝ᵥ pr (o y) (x y (e' u)) = _
    have a := Hf_pr (op y f1) (x y (e' u))
    rw [(Q.fam.tab y f1 _).2 ((Q.z1 _).2 ⟨u, rfl⟩)] at a
    have b := (mul_eq_zero.1 a.symm).resolve_left (op y f1).ne'
    rw [Q.x1, up_zero] at b
    rw [hP, Q.x1]; linarith

end PT4.CbL
