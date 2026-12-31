/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.LeafSlabFan
public import Library.MarkedFacetsExact.LeafCuts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

**the leaf lemma for one cell of a fan**, `PT4.Cb.leafF_of: GlobCvx -> CutLemma -> LeafF`.
(1) `slab_fan`: the fan of the slab, with H = 0 on the cell of the old body A0. (2) Let n_E be the facet forms of A0, N so large that N n_E > h at the new vectors x'. Put d_E = N n_E(o) - 1; it is > 0. Cut by l_E = -(N/d_E) n_E. At a ray of A0 the value is 0 or < 0, as the table says; at a new ray it is less than H. (3) Take k > 0 with k d_E < 1 before the cuts, ε = k/2, and H = (f + k g)/(1 + k). It is strictly convex, and it is the old function on the two marked cells. (4) THE ESTIMATE. Let r be a ray of a cell B, not of B0, and s = H(r) > 0. Then g(r) >= 0 (the form of B0 is 0) and f(r) >= l_E(r), so (1 + k) s >= l_E(r), and N n_E(r + s o) >= s (1 - k d_E) > 0. So r + s o is an inner point of A0. (5) For a cell B other than B0: H_B <= 0 on A0, and H_B(r + s o) = s (1 + H_B(o)) at a ray r off B0, so 1 + H_B(o) < 0. So x -> x + H_B(x) o is bijective, and the image of B is the cone over the vectors r + H(r) o. Its form is σ_B = H_B/(1 + H_B(o)). (6) COVER. For x in A0 let t be the least value σ_B(x), B other than B0. Then all forms H_B' are <= t at x - t o, and H_B = t there; so x - t o is in the cell B, and x is in the new cell. (7) `glu`.

Notes on the statements. The type is `LeafF_of`, checked by the last example. `GlobCvx` and `CutLemma` are hypotheses. The slab is a part of the hypothesis `Lf`, so steps a to e of 6.2 are not used. The dimension 4 is not used. S may be empty: then only the names matter. The new cell has names off the old ones (all old cells but A0 stay). No cited theorem, no body Y, no positivity of H.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `ins_of`: a point where all facet forms are > 0 is an inner point.
* `Rk`, `fam_rk`: the maps x -> x + (a.x) o and a family of cones under them.
* `div_gd`: a fan with a function H that is 0 on a cell B0 with the rays of A0, and with r + H(r) o inside the cone of A0 for all other rays, gives a division of A0.
* `leaf_n`: the leaf lemma in each dimension n.
-/

/-! # Marked facets exact: leaf one cell

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.CbL

open PT4.Cb

section tools

variable {n : ℕ}

/-- p is an inner point if all facet forms are positive at p -/
theorem ins_of {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV n} {m : Φ → EV n} (P : Pol x m) {p : EV n} (h : ∀ f, 0 < m f ⬝ᵥ p) : Ins x p := fun μ μ0 hμ => by
  obtain ⟨c, c0, hc⟩ := pol_dual P hμ
  obtain ⟨f, hf⟩ : ∃ f, c f ≠ 0 := by
    by_contra q; push Not at q
    exact μ0 (by rw [hc]; exact Finset.sum_eq_zero fun f _ => by rw [q f, zero_smul])
  rw [hc, sum_dotProduct]
  refine Finset.sum_pos' (fun f _ => ?_) ⟨f, mem_univ f, ?_⟩
  · rw [smul_dotProduct]; exact mul_nonneg (c0 f) (h f).le
  · rw [smul_dotProduct]; exact mul_pos (lt_of_le_of_ne (c0 f) hf.symm) (h f)

/-- the map x -> x + (a.x) o -/
noncomputable def Rk (a o : EV n) (h : 1 + a ⬝ᵥ o ≠ 0) : EV n ≃ₗ[ℝ] EV n where
  toFun x := x + (a ⬝ᵥ x) • o
  invFun x := x - ((1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ x)) • o
  map_add' x z := by rw [dotProduct_add, add_smul]; abel
  map_smul' t x := by rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  left_inv x := by
    have : (1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ (x + (a ⬝ᵥ x) • o)) = a ⬝ᵥ x := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h]; ring
    show x + (a ⬝ᵥ x) • o - ((1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ (x + (a ⬝ᵥ x) • o))) • o = x
    rw [this, add_sub_cancel_right]
  right_inv x := by
    have : a ⬝ᵥ (x - ((1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ x)) • o) = (1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ x) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
    show x - ((1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ x)) • o + (a ⬝ᵥ (x - ((1 + a ⬝ᵥ o)⁻¹ * (a ⬝ᵥ x)) • o)) • o = x
    rw [this, sub_add_cancel]

/-- the image of a family of cones under these maps -/
theorem fam_rk {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV n} {m : S → Φ → EV n} {Z : Φ → V → Prop} (H : Fam F x m Z) {a o : S → EV n} (aF : CV F a) (oF : CV F o) (h : ∀ y, 1 + a y ⬝ᵥ o y ≠ 0) :
    Fam F (fun y w => x y w + (a y ⬝ᵥ x y w) • o y) (fun y f => m y f - ((1 + a y ⬝ᵥ o y)⁻¹ * (m y f ⬝ᵥ o y)) • a y) Z := by
  have E : ∀ y (p q : EV n), (p - ((1 + a y ⬝ᵥ o y)⁻¹ * (p ⬝ᵥ o y)) • a y) ⬝ᵥ (Rk (a y) (o y) (h y)) q = p ⬝ᵥ q := fun y p q => by
    show _ ⬝ᵥ (q + (a y ⬝ᵥ q) • o y) = _
    rw [dotProduct_add, dotProduct_smul, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    have := inv_mul_cancel₀ (h y)
    linear_combination (-(p ⬝ᵥ o y) * (a y ⬝ᵥ q)) * this
  have dF : (fun y => (1 + a y ⬝ᵥ o y)⁻¹) ∈ F := hF.inv _ (hF.add _ (cls_one hF) _ (aF.dot hF oF)) h
  exact ⟨fun y => pol_lin (H.pol y) (Rk (a y) (o y) (h y)) (fun p => p - ((1 + a y ⬝ᵥ o y)⁻¹ * (p ⬝ᵥ o y)) • a y) (E y), fun y f w => by
    have := E y (m y f) (x y w)
    rw [← H.tab y f w, ← this]; rfl, fun w => CV.add hF (H.xr w) (CV.smul hF (aF.dot hF (H.xr w)) oF), fun f => CV.sub hF (H.lr f) (CV.smul hF (hF.mul _ dF _ ((H.lr f).dot hF oF)) aF)⟩

end tools

/-- the last fan: what 6.2, step f, gives before the glueing. `H` is the form of the convex function, 0 on the cell B0 of the old body; `est`: the vertices off the old body are inside the old cone -/
theorem div_gd {S : Type} {F : Set (S → ℝ)} (GC : GlobCvx) (hF : FunCls F) [Nonempty S] {n : ℕ} {W N : Type} [Fintype W] [DecidableEq W] [Fintype N] [DecidableEq N] {v : S → W → EV n} {C : Finset (Finset W)} {A0 : Finset W} (T : TFan F v C) (h0 : A0 ∈ C)
    {r : S → N → EV n} {C1 : Finset (Finset N)} {H : S → Finset N → EV n} (T1 : TFan F r C1) (PH : PLf F r C1 H) (GH : SC r C1 H) {o : S → EV n} (oF : CV F o) {B0 B1 : Finset N} (b0 : B0 ∈ C1) (b1 : B1 ∈ C1) (ne : B1 ≠ B0)
    {k : {w // w ∈ A0} → N} (ik : Function.Injective k) (mk : ∀ w, w ∈ B0 ↔ ∃ a, w = k a) (rk : ∀ y a, r y (k a) = v y a.1) (H0 : ∀ y, H y B0 = 0)
    (est : ∀ y, ∀ B ∈ C1, ∀ w ∈ B, w ∉ B0 → Ins (fun w : {w // w ∈ A0} => v y w.1) (r y w + (H y B ⬝ᵥ r y w) • o y)) :
    ∃ (q : S → N → EV n) (ν : N → W ⊕ N) (𝓓 : Finset (Finset (W ⊕ N))) (σ : S → Finset (W ⊕ N) → EV n), GD F v A0 q 𝓓 σ ∧ B1.image ν ∈ 𝓓 ∧ (∀ w, w ∉ B0 → ν w = .inr w) ∧ ∀ y, ∀ B ∈ C1, ∀ w ∈ B, q y w = r y w + (H y B ⬝ᵥ r y w) • o y := by
  classical
  let s : S → N → ℝ := fun y w => if q : ∃ B ∈ C1, w ∈ B then H y q.choose ⬝ᵥ r y w else 0
  have hs : ∀ y, ∀ B ∈ C1, ∀ w ∈ B, s y w = H y B ⬝ᵥ r y w := fun y B hB w hw => by
    have q : ∃ B ∈ C1, w ∈ B := ⟨B, hB, hw⟩
    show (if q : ∃ B ∈ C1, w ∈ B then H y q.choose ⬝ᵥ r y w else 0) = _
    rw [dite_eq_left q]; exact PH.ag y _ q.choose_spec.1 B hB w q.choose_spec.2 hw
  let q : S → N → EV n := fun y w => r y w + s y w • o y
  let ν : N → W ⊕ N := fun w => if p : ∃ a, w = k a then .inl p.choose.1 else .inr w
  have νa : ∀ a, ν (k a) = .inl a.1 := fun a => by
    have p : ∃ a', k a = k a' := ⟨a, rfl⟩
    show (if p : ∃ a', k a = k a' then Sum.inl p.choose.1 else Sum.inr (k a)) = _
    rw [dite_eq_left p, ← ik p.choose_spec]
  have νr : ∀ w, w ∉ B0 → ν w = .inr w := fun w hw => by
    show (if p : ∃ a, w = k a then Sum.inl p.choose.1 else Sum.inr w) = _
    rw [dite_eq_right fun p => hw ((mk w).2 p)]
  have νi : Function.Injective ν := fun w w' h => by
    by_cases hw : w ∈ B0 <;> by_cases hw' : w' ∈ B0
    · obtain ⟨a, rfl⟩ := (mk w).1 hw
      obtain ⟨a', rfl⟩ := (mk w').1 hw'
      rw [νa, νa] at h; rw [Subtype.ext (Sum.inl.inj h)]
    · obtain ⟨a, rfl⟩ := (mk w).1 hw
      rw [νa, νr w' hw'] at h; exact absurd h (by simp)
    · obtain ⟨a, rfl⟩ := (mk w').1 hw'
      rw [νa, νr w hw] at h; exact absurd h (by simp)
    · rw [νr w hw, νr w' hw'] at h; exact Sum.inr.inj h
  have νq : ∀ y w, vv v q y (ν w) = q y w := fun y w => by
    by_cases hw : w ∈ B0
    · obtain ⟨a, rfl⟩ := (mk w).1 hw
      rw [νa]; show v y a.1 = r y (k a) + s y (k a) • o y
      rw [hs y B0 b0 _ hw, H0, zero_dotProduct, zero_smul, add_zero, rk]
    · rw [νr w hw]; rfl
  have mν : ∀ {B : Finset N} {w}, ν w ∈ B.image ν ↔ w ∈ B := fun {B w} => ⟨fun h => by obtain ⟨w', h', e⟩ := Finset.mem_image.1 h; rwa [← νi e], fun h => Finset.mem_image_of_mem ν h⟩
  -- the forms at the old rays
  have old : ∀ y, ∀ B ∈ C1, ∀ a, H y B ⬝ᵥ v y a.1 ≤ 0 ∧ (H y B ⬝ᵥ v y a.1 = 0 ↔ k a ∈ B) := fun y B hB a => by
    have := gl GC T1 PH GH y hB b0 ((mk (k a)).2 ⟨a, rfl⟩)
    rwa [H0, zero_dotProduct, rk] at this
  have hgt : ∀ y, ∀ B ∈ C1, ∀ w ∈ B, w ∉ B0 → 0 < H y B ⬝ᵥ r y w := fun y B hB w hw hw' => by
    have := gl GC T1 PH GH y b0 hB hw
    rw [H0, zero_dotProduct] at this
    exact lt_of_le_of_ne this.1 fun z => hw' (this.2.1 z)
  -- the denominators
  have dn : ∀ y, ∀ B ∈ C1, B ≠ B0 → 1 + H y B ⬝ᵥ o y < 0 := fun y B hB hne => by
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ B, w ∉ B0 := by by_contra z; push Not at z; exact hne (T1.sub_eq y hB b0 z)
    have p := hgt y B hB w hw hw'
    have := est y B hB w hw hw' (-H y B) (fun z => by rw [neg_eq_zero.1 z, zero_dotProduct] at p; exact lt_irrefl _ p) fun a => by rw [neg_dotProduct]; exact neg_nonneg.2 (old y B hB a).1
    rw [neg_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    by_contra z; push Not at z
    nlinarith [mul_nonneg p.le z]
  let σB : S → Finset N → EV n := fun y B => (1 + H y B ⬝ᵥ o y)⁻¹ • H y B
  let σ : S → Finset (W ⊕ N) → EV n := fun y D => σB y (univ.filter fun w => ν w ∈ D)
  have hσ : ∀ y (B : Finset N), σ y (B.image ν) = σB y B := fun y B => by
    show σB y _ = _; congr 1; ext w; rw [Finset.mem_filter, mν]; simp
  have m𝓓 : ∀ {D}, D ∈ (C1.erase B0).image (image ν) ↔ ∃ B ∈ C1, B ≠ B0 ∧ B.image ν = D := fun {D} => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨A, h, e⟩ => ⟨A, (Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1, e⟩, fun ⟨A, h, h', e⟩ => ⟨A, Finset.mem_erase.2 ⟨h', h⟩, e⟩⟩
  -- the forms at the new rays
  have val : ∀ y, ∀ B ∈ C1, ∀ B' ∈ C1, B' ≠ B0 → ∀ w ∈ B, σB y B' ⬝ᵥ q y w = s y w + (-(1 + H y B' ⬝ᵥ o y)⁻¹) * (s y w - H y B' ⬝ᵥ r y w) := fun y B hB B' hB' hne w hw => by
    have := inv_mul_cancel₀ (dn y B' hB' hne).ne
    show ((1 + H y B' ⬝ᵥ o y)⁻¹ • H y B') ⬝ᵥ (r y w + s y w • o y) = _
    rw [smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination s y w * this
  have ivp : ∀ y, ∀ B ∈ C1, B ≠ B0 → 0 < -(1 + H y B ⬝ᵥ o y)⁻¹ := fun y B hB hne => neg_pos.2 (inv_lt_zero.2 (dn y B hB hne))
  have own : ∀ y, ∀ B ∈ C1, B ≠ B0 → ∀ w ∈ B, σB y B ⬝ᵥ q y w = s y w := fun y B hB hne w hw => by
    rw [val y B hB B hB hne w hw, hs y B hB w hw, sub_self, mul_zero, add_zero]
  refine ⟨q, ν, (C1.erase B0).image (image ν), σ, ⟨fun D hD => ?_, fun y D hD D' hD' u hu => ?_, fun y D hD a ha => ?_, fun D hD u hu => ?_, fun y x hx => ?_, fun D hD => ?_⟩, m𝓓.2 ⟨B1, b1, ne, rfl⟩, νr, fun y B hB w hw => by show r y w + s y w • o y = _; rw [hs y B hB w hw]⟩
  · obtain ⟨B, hB, hne, rfl⟩ := m𝓓.1 hD
    refine fam_im ν νi (v := q) (fun y w _ => νq y w) ?_
    obtain ⟨Φ, _, m, Z, K⟩ := T1.cell B hB
    have K' := fam_rk hF K (PH.cv B hB) oF fun y => (dn y B hB hne).ne
    have E : (fun y (w : {w // w ∈ B}) => q y w.1) = fun y (w : {w // w ∈ B}) => r y w.1 + (H y B ⬝ᵥ r y w.1) • o y := by
      funext y w; show r y w.1 + s y w.1 • o y = _; rw [hs y B hB w.1 w.2]
    rw [E]; exact ⟨Φ, inferInstance, _, Z, K'⟩
  · obtain ⟨B, hB, hne, rfl⟩ := m𝓓.1 hD
    obtain ⟨B', hB', hne', rfl⟩ := m𝓓.1 hD'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    rw [hσ, hσ, νq, mν, own y B hB hne w hw, val y B hB B' hB' hne' w hw]
    have a := gl GC T1 PH GH y hB' hB hw
    rw [← hs y B hB w hw] at a
    have p := ivp y B' hB' hne'
    refine ⟨le_add_of_nonneg_right (mul_nonneg p.le (sub_nonneg.2 a.1)), ?_⟩
    rw [← a.2, left_eq_add, mul_eq_zero, or_iff_right p.ne', sub_eq_zero, eq_comm]
  · obtain ⟨B, hB, hne, rfl⟩ := m𝓓.1 hD
    have z := old y B hB ⟨a, ha⟩
    have p := ivp y B hB hne
    rw [hσ, show (Sum.inl a : W ⊕ N) = ν (k ⟨a, ha⟩) from (νa ⟨a, ha⟩).symm, mν, ← z.2]
    show 0 ≤ ((1 + H y B ⬝ᵥ o y)⁻¹ • H y B) ⬝ᵥ v y a ∧ (((1 + H y B ⬝ᵥ o y)⁻¹ • H y B) ⬝ᵥ v y a = 0 ↔ _)
    rw [smul_dotProduct, smul_eq_mul]
    refine ⟨?_, by rw [mul_eq_zero, or_iff_right (neg_ne_zero.1 p.ne')]⟩
    have := mul_nonneg p.le (neg_nonneg.2 z.1)
    dsimp only at this; linarith
  · obtain ⟨B, hB, hne, rfl⟩ := m𝓓.1 hD
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    by_cases hw' : w ∈ B0
    · obtain ⟨a, rfl⟩ := (mk w).1 hw'
      exact .inl ⟨a.1, a.2, νa a⟩
    · refine .inr ⟨w, νr w hw', fun y => ?_⟩
      show Ins _ (r y w + s y w • o y)
      rw [hs y B hB w hw]; exact est y B hB w hw hw'
  · -- the new cells cover the old cell: go from x along o to the first facet
    have le0 : ∀ B ∈ C1, H y B ⬝ᵥ x ≤ 0 := fun B hB => by
      have := hx.dot (q := -H y B) fun w hw => by rw [neg_dotProduct]; exact neg_nonneg.2 (old y B hB ⟨w, hw⟩).1
      rw [neg_dotProduct] at this; linarith
    obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (C1.erase B0) (fun B => σB y B ⬝ᵥ x) ⟨B1, Finset.mem_erase.2 ⟨ne, b1⟩⟩
    obtain ⟨hne, hB⟩ := Finset.mem_erase.1 hB
    let t : ℝ := σB y B ⬝ᵥ x
    have tv : ∀ B' ∈ C1, B' ≠ B0 → H y B' ⬝ᵥ x = (1 + H y B' ⬝ᵥ o y) * (σB y B' ⬝ᵥ x) := fun B' hB' hne' => by
      show _ = _ * (((1 + H y B' ⬝ᵥ o y)⁻¹ • H y B') ⬝ᵥ x)
      rw [smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (dn y B' hB' hne').ne]
    have t0 : 0 ≤ t := by
      show 0 ≤ ((1 + H y B ⬝ᵥ o y)⁻¹ • H y B) ⬝ᵥ x
      rw [smul_dotProduct, smul_eq_mul]
      have := mul_nonneg (ivp y B hB hne).le (neg_nonneg.2 (le0 B hB)); linarith
    let z : EV n := x - t • o y
    have hz : ∀ B' ∈ C1, H y B' ⬝ᵥ z ≤ t := fun B' hB' => by
      by_cases k' : B' = B0
      · rw [k', H0, zero_dotProduct]; exact t0
      · show H y B' ⬝ᵥ (x - t • o y) ≤ t
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, tv B' hB' k']
        have a1 := hmin B' (Finset.mem_erase.2 ⟨k', hB'⟩)
        have a2 := dn y B' hB' k'
        change t ≤ σB y B' ⬝ᵥ x at a1
        nlinarith
    have hzB : H y B ⬝ᵥ z = t := by
      show H y B ⬝ᵥ (x - t • o y) = t
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, tv B hB hne]
      show (1 + H y B ⬝ᵥ o y) * t - _ = _; ring
    obtain ⟨B', hB', b, b0', bA, eb⟩ := T1.cov y z
    have all : ∀ w, b w ≠ 0 → w ∈ B := by
      have e1 : ∑ w, b w * (H y B' ⬝ᵥ r y w - H y B ⬝ᵥ r y w) ≤ 0 := by
        have a1 := hz B' hB'
        rw [← hzB, eb, dotProduct_sum, dotProduct_sum] at a1
        simp only [dotProduct_smul, smul_eq_mul] at a1
        simp only [mul_sub, Finset.sum_sub_distrib]; linarith
      have nn : ∀ w ∈ (univ : Finset N), 0 ≤ b w * (H y B' ⬝ᵥ r y w - H y B ⬝ᵥ r y w) := fun w _ => by
        by_cases k' : b w = 0
        · rw [k', zero_mul]
        · exact mul_nonneg (b0' w) (sub_nonneg.2 (gl GC T1 PH GH y hB hB' (bA w k')).1)
      intro w hw
      have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm e1 (Finset.sum_nonneg nn)) w (mem_univ w)
      have := (mul_eq_zero.1 this).resolve_left hw
      exact (gl GC T1 PH GH y hB hB' (bA w hw)).2.1 (by linarith)
    have ex : x = ∑ w, b w • q y w := by
      have e2 : ∀ w, b w • q y w = b w • r y w + (b w * (H y B ⬝ᵥ r y w)) • o y := fun w => by
        by_cases k' : b w = 0
        · rw [k']; simp
        · show b w • (r y w + s y w • o y) = _
          rw [hs y B hB w (all w k'), smul_add, smul_smul]
      simp only [e2, Finset.sum_add_distrib, ← Finset.sum_smul]
      have e3 : ∑ w, b w * (H y B ⬝ᵥ r y w) = t := by
        rw [← hzB, eb, dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]
      rw [e3, ← eb]; exact (sub_add_cancel x (t • o y)).symm
    refine ⟨B.image ν, m𝓓.2 ⟨B, hB, hne, rfl⟩, ?_⟩
    rw [ex]; refine InS.sum _ fun w _ => ?_
    by_cases k' : b w = 0
    · rw [k', zero_smul]; exact InS.zero _
    · rw [← νq]; exact (InS.ray (mν.2 (all w k'))).smul (b0' w)
  · obtain ⟨B, hB, hne, rfl⟩ := m𝓓.1 hD
    simp only [hσ]
    exact CV.smul hF (hF.inv _ (hF.add _ (cls_one hF) _ ((PH.cv B hB).dot hF oF)) fun y => (dn y B hB hne).ne) (PH.cv B hB)

/-- THE LEAF LEMMA FOR ONE CELL, in every dimension -/
theorem leaf_n (GC : GlobCvx) (CL : CutLemma) {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n} {C : Finset (Finset W)} {g : S → Finset W → EV n} {A0 : Finset W} {V' : Type} [Fintype V'] {x' : S → V' → EV n}
    (T : TFan F v C) (P : PLf F v C g) (G : SC v C g) (h0 : A0 ∈ C) (L : Lf F (fun y (w : {w // w ∈ A0}) => v y w.1) x') :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W')) (g' : S → Finset W' → EV n) (ι : W → W') (A1 : Finset W'),
      TFan F v' C' ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ Function.Injective ι ∧ (∀ y w, v' y (ι w) = v y w) ∧ (∀ A ∈ C, A ≠ A0 → A.image ι ∈ C') ∧ A1 ∈ C' ∧ (∀ w, ι w ∉ A1) ∧ Lst v' A1 x' := by
  classical
  rcases isEmpty_or_nonempty S with E | E
  · -- no parameter: only the names matter
    have all : ∀ f : S → ℝ, f ∈ F := fun f => by have := cls_zero hF; rwa [Subsingleton.elim f fun _ => 0]
    have mC : ∀ {D}, D ∈ (C.erase A0).image (image Sum.inl) ∪ {(univ : Finset V').image Sum.inr} → (∃ A ∈ C, D = A.image Sum.inl) ∨ D = (univ : Finset V').image Sum.inr := fun {D} h => by
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨A, hA, e⟩ := Finset.mem_image.1 h; exact .inl ⟨A, (Finset.mem_erase.1 hA).2, e.symm⟩
      · exact .inr (Finset.mem_singleton.1 h)
    refine ⟨W ⊕ V', inferInstance, inferInstance, vv v x', (C.erase A0).image (image Sum.inl) ∪ {univ.image Sum.inr}, fun y => isEmptyElim y, Sum.inl, univ.image Sum.inr,
      ⟨fun D _ => ⟨Empty, inferInstance, fun y => isEmptyElim y, fun f => f.elim, fun y => isEmptyElim y, fun y => isEmptyElim y, fun _ _ => all _, fun f => f.elim⟩, fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y⟩,
      ⟨fun _ _ _ => all _, fun y => isEmptyElim y⟩, fun y => isEmptyElim y, Sum.inl_injective, fun y => isEmptyElim y, fun A hA hne => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, hA⟩)), Finset.mem_union_right _ (Finset.mem_singleton_self _), fun w => by simp, Sum.inr, Sum.inr_injective, rfl, fun y => isEmptyElim y⟩
  obtain ⟨y0⟩ := id E
  obtain ⟨⟨h, hh, -, hs⟩, ins⟩ := L
  obtain ⟨N0, _, _, o, r, C0, P0, c, e, e', t, oF, DF, hp, t0, tdef, ot, T0, PP0, G0, M0, c0, c1, ie, ie', re, re', P00, P01⟩ := slab_fan hF hh hs
  obtain ⟨Φ, _, m, Z, HA⟩ := T.cell A0 h0
  have nV : Nonempty V' := by
    by_contra q; rw [not_nonempty_iff] at q
    have := t0 y0; rw [tdef, Finset.univ_eq_empty, Finset.sum_empty] at this; exact lt_irrefl _ this
  have mp : ∀ y E u, 0 < m y E ⬝ᵥ x' y u := fun y E u => ins y u (m y E) (fun q => by
    obtain ⟨i, hi⟩ := (HA.pol y).nz E; rw [q, zero_dotProduct] at hi; exact lt_irrefl _ hi) fun w => (HA.pol y).nn E w
  -- the factor N of the cuts
  obtain ⟨N, NF, Np, hN⟩ := big hF (ι := Φ × V') (a := fun y i => -(h y ⬝ᵥ x' y i.2)) (b := fun y i => m y i.1 ⬝ᵥ x' y i.2) (fun i => cls_neg hF (hh.dot hF (DF i.2))) (fun i => (HA.lr i.1).dot hF (DF i.2)) fun y i => mp y i.1 i.2
  let d : Φ → S → ℝ := fun E y => N y * (m y E ⬝ᵥ o y) - 1
  have dF : ∀ E, d E ∈ F := fun E => cls_sub hF (hF.mul _ NF _ ((HA.lr E).dot hF oF)) (cls_one hF)
  have d0 : ∀ E y, 0 < d E y := fun E y => by
    have e1 : t y * d E y = N y * (∑ w : {w // w ∈ A0}, m y E ⬝ᵥ v y w.1) + ∑ u, (-(h y ⬝ᵥ x' y u) + N y * (m y E ⬝ᵥ x' y u)) := by
      have e2 : t y * (m y E ⬝ᵥ o y) = ∑ w : {w // w ∈ A0}, m y E ⬝ᵥ v y w.1 + ∑ u, m y E ⬝ᵥ x' y u := by
        rw [← smul_eq_mul, ← dotProduct_smul, ot, dotProduct_add, dotProduct_sum, dotProduct_sum]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← tdef, ← Finset.mul_sum]
      show t y * (N y * (m y E ⬝ᵥ o y) - 1) = _
      linear_combination N y * e2
    refine pos_of_mul_pos_right (a := t y) ?_ (t0 y).le
    rw [e1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Np y).le (Finset.sum_nonneg fun w _ => (HA.pol y).nn E w)) (Finset.sum_pos (fun u _ => hN y (E, u)) Finset.univ_nonempty)
  let l : Φ → S → EV n := fun E y => (-(N y * (d E y)⁻¹)) • m y E
  have lF : ∀ E, CV F (l E) := fun E => CV.smul hF (cls_neg hF (hF.mul _ NF _ (hF.inv _ (dF E) fun y => (d0 E y).ne'))) (HA.lr E)
  have np : ∀ E y, 0 < N y * (d E y)⁻¹ := fun E y => mul_pos (Np y) (inv_pos.2 (d0 E y))
  have cl : ∀ E j, ∀ w ∈ c j, (∀ y, l E y ⬝ᵥ r y w = P0 y (c j) ⬝ᵥ r y w) ∨ ∀ y, l E y ⬝ᵥ r y w < P0 y (c j) ⬝ᵥ r y w := fun E j w hw => by
    cases j with
    | false =>
      obtain ⟨a, rfl⟩ := (c0 w).1 hw
      by_cases k : Z E a
      · refine .inl fun y => ?_
        rw [P00, zero_dotProduct, re]; show ((-(N y * (d E y)⁻¹)) • m y E) ⬝ᵥ v y a.1 = 0
        rw [smul_dotProduct, (HA.tab y E a).2 k, smul_zero]
      · refine .inr fun y => ?_
        rw [P00, zero_dotProduct, re]; show ((-(N y * (d E y)⁻¹)) • m y E) ⬝ᵥ v y a.1 < 0
        rw [smul_dotProduct, smul_eq_mul]
        have := mul_pos (np E y) (pol_pos (HA.pol y) (f := E) (v := a) fun z => k ((HA.tab y E a).1 z))
        linarith
    | true =>
      obtain ⟨u, rfl⟩ := (c1 w).1 hw
      refine .inr fun y => ?_
      rw [P01, re']; show ((-(N y * (d E y)⁻¹)) • m y E) ⬝ᵥ (x' y u - (h y ⬝ᵥ x' y u) • o y) < _
      rw [smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have a1 := hN y (E, u)
      have a2 := mul_pos (inv_pos.2 (d0 E y)) a1
      have a3 : (d E y)⁻¹ * (N y * (m y E ⬝ᵥ o y) - 1) = 1 := inv_mul_cancel₀ (d0 E y).ne'
      dsimp only at a2
      have a4 : h y ⬝ᵥ x' y u - -(N y * (d E y)⁻¹) * (m y E ⬝ᵥ x' y u - (h y ⬝ᵥ x' y u) * (m y E ⬝ᵥ o y)) = (d E y)⁻¹ * (-(h y ⬝ᵥ x' y u) + N y * (m y E ⬝ᵥ x' y u)) := by
        linear_combination (-(h y ⬝ᵥ x' y u)) * a3
      linarith
  -- the small factor of the convex function, before the cuts
  obtain ⟨k, kF, k0, hk⟩ := small_F hF (a := fun (_ : Φ) (_ : S) => (1 : ℝ)) (b := fun E y => d E y * 2) (fun _ => cls_one hF) (fun E => hF.mul _ (dF E) _ (cls_nat hF 2)) fun _ _ => one_pos
  have kd : ∀ E y, k y * d E y < 1 := fun E y => by
    have := hk E y
    rw [abs_of_pos (mul_pos (d0 E y) two_pos)] at this; nlinarith
  obtain ⟨N1, _, _, v1, C1, κ, f, g1, T1, M1, K1, -, Pg, Gg, Pf, gm, fm, L1, B1⟩ := cuts CL hF T0 M0 PP0 G0 l lF cl univ (fun y => k y * (2 : ℝ)⁻¹) (hF.mul _ kF _ (hF.inv _ (cls_nat hF 2) fun _ => by norm_num)) fun y => mul_pos (k0 y) (by norm_num)
  let ρ : S → ℝ := fun y => (1 + k y)⁻¹
  have r1 : ∀ y, 0 < 1 + k y := fun y => add_pos one_pos (k0 y)
  have ρF : ρ ∈ F := hF.inv _ (hF.add _ (cls_one hF) _ kF) fun y => (r1 y).ne'
  let H : S → Finset N1 → EV n := fun y B => ρ y • (f y B + k y • g1 y B)
  have PH : PLf F v1 C1 H := (Pf.add hF (Pg.smul hF kF)).smul hF ρF
  have Hv : ∀ y B x, (1 + k y) * (H y B ⬝ᵥ x) = f y B ⬝ᵥ x + k y * (g1 y B ⬝ᵥ x) := fun y B x => by
    show (1 + k y) * (((1 + k y)⁻¹ • (f y B + k y • g1 y B)) ⬝ᵥ x) = _
    rw [smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (r1 y).ne', add_dotProduct, smul_dotProduct, smul_eq_mul]
  have GH : SC v1 C1 H := fun y A A' hW w hw hw' => by
    have a1 := Gg y A A' hW w hw hw'
    have a2 := B1 y A A' hW w hw
    refine pos_of_mul_pos_right (a := 1 + k y) ?_ (r1 y).le
    rw [Jp_eq] at a1 a2 ⊢
    rw [Jp_eq] at a2
    rw [mul_sub, Hv, Hv]
    have := mul_pos (k0 y) a1
    linarith
  have Hm : ∀ y j, H y ((c j).image κ) = P0 y (c j) := fun y j => by
    show (1 + k y)⁻¹ • (f y _ + k y • g1 y _) = _
    rw [fm, gm, show P0 y (c j) + k y • P0 y (c j) = (1 + k y) • P0 y (c j) by rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ (r1 y).ne', one_smul]
  have eF : ∀ a, e a ∈ c false := fun a => (c0 _).2 ⟨a, rfl⟩
  have eT : ∀ u, e' u ∈ c true := fun u => (c1 _).2 ⟨u, rfl⟩
  have κi : ∀ j, ∀ w ∈ c j, ∀ w' ∈ c j, κ w = κ w' → w = w' := fun j w hw w' hw' q => by
    have : r y0 w = (1 : ℝ) • r y0 w' := by rw [one_smul, ← K1 j y0 w hw, ← K1 j y0 w' hw', q]
    exact T0.inj y0 (M0.1 j) (M0.1 j) hw' hw one_pos this
  have dj : Disjoint ((c false).image κ) ((c true).image κ) := M1.2 _ _ (by simp)
  obtain ⟨u0⟩ := id nV
  have ne : (c true).image κ ≠ (c false).image κ := fun q => Finset.disjoint_left.1 dj (q ▸ Finset.mem_image_of_mem κ (eT u0)) (Finset.mem_image_of_mem κ (eT u0))
  have H0 : ∀ y, H y ((c false).image κ) = 0 := fun y => (Hm y false).trans (P00 y)
  -- THE ESTIMATE: the vertices off the old body are inside the old cone
  have est : ∀ y, ∀ B ∈ C1, ∀ w ∈ B, w ∉ (c false).image κ → Ins (fun w : {w // w ∈ A0} => v y w.1) (v1 y w + (H y B ⬝ᵥ v1 y w) • o y) := fun y B hB w hw hw' => by
    refine ins_of (HA.pol y) fun E => ?_
    have a0 := gl GC T1 PH GH y (M1.1 false) hB hw
    rw [H0, zero_dotProduct] at a0
    have sp : 0 < H y B ⬝ᵥ v1 y w := lt_of_le_of_ne a0.1 fun z => hw' (a0.2.1 z)
    have a1 := (gl GC T1 Pg Gg y (M1.1 false) hB hw).1
    rw [gm, P00, zero_dotProduct] at a1
    have a2 := L1 E (mem_univ E) y B hB _ (InS.ray hw)
    change ((-(N y * (d E y)⁻¹)) • m y E) ⬝ᵥ v1 y w ≤ _ at a2
    rw [smul_dotProduct, smul_eq_mul] at a2
    have a3 := Hv y B (v1 y w)
    have a4 := mul_nonneg (k0 y).le a1
    have a5 := mul_le_mul_of_nonneg_left (show -(N y * (d E y)⁻¹) * (m y E ⬝ᵥ v1 y w) ≤ (1 + k y) * (H y B ⬝ᵥ v1 y w) by linarith) (d0 E y).le
    have a6 : d E y * (-(N y * (d E y)⁻¹) * (m y E ⬝ᵥ v1 y w)) = -(N y * (m y E ⬝ᵥ v1 y w)) := by
      have := mul_inv_cancel₀ (d0 E y).ne'
      linear_combination (-(N y * (m y E ⬝ᵥ v1 y w))) * this
    rw [a6] at a5
    have a7 := mul_pos sp (sub_pos.2 (kd E y))
    have a8 : N y * (m y E ⬝ᵥ o y) = d E y + 1 := by show _ = N y * (m y E ⬝ᵥ o y) - 1 + 1; ring
    refine pos_of_mul_pos_right (a := N y) ?_ (Np y).le
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a9 : N y * (m y E ⬝ᵥ v1 y w + (H y B ⬝ᵥ v1 y w) * (m y E ⬝ᵥ o y)) = N y * (m y E ⬝ᵥ v1 y w) + (H y B ⬝ᵥ v1 y w) * (d E y + 1) := by rw [← a8]; ring
    rw [a9]; nlinarith
  obtain ⟨q, ν, 𝓓, σ, gd, inD, νr, hq⟩ := div_gd GC hF T h0 T1 PH GH oF (M1.1 false) (M1.1 true) ne (k := fun a => κ (e a)) (fun a a' q => ie (κi false _ (eF a) _ (eF a') q))
    (fun w => ⟨fun hw => by
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨a, rfl⟩ := (c0 w').1 hw'; exact ⟨a, rfl⟩, fun ⟨a, q⟩ => by rw [q]; exact Finset.mem_image_of_mem κ (eF a)⟩) (fun y a => by rw [K1 false y _ (eF a), re]) H0 est
  obtain ⟨g', T', P', G'⟩ := glu GC hF T P G h0 gd
  have off : ∀ w ∈ (c true).image κ, ν w = .inr w := fun w hw => νr w fun hw' => Finset.disjoint_left.1 dj hw' hw
  refine ⟨W ⊕ N1, inferInstance, inferInstance, vv v q, _, g', Sum.inl, ((c true).image κ).image ν, T', P', G', Sum.inl_injective, fun _ _ => rfl, fun A hA hne => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, hA⟩)), Finset.mem_union_right _ inD, fun w hw => ?_, fun u => .inr (κ (e' u)), fun u u' q => ie' (κi true _ (eT u) _ (eT u') (Sum.inr.inj q)), ?_, fun y u => ?_⟩
  · obtain ⟨w', hw', e1⟩ := Finset.mem_image.1 hw
    rw [off w' hw'] at e1; exact absurd e1 (by simp)
  · ext z; constructor
    · intro hz
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hz
      have := Finset.mem_image_of_mem κ (eT u)
      rw [← off _ this]; exact Finset.mem_image_of_mem ν this
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      rw [off w hw]
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨u, rfl⟩ := (c1 w').1 hw'
      exact Finset.mem_image_of_mem _ (mem_univ u)
  · show q y (κ (e' u)) = _
    rw [hq y _ (M1.1 true) _ (Finset.mem_image_of_mem κ (eT u)), Hm, K1 true y _ (eT u), P01, re', sub_add_cancel]

end PT4.CbL
