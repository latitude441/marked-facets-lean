/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.ListTheorem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma 8.1 of the short paper on realization spaces (st:lock), for each incidence system
-/

open Module PT4.Red PT4.Arith PT4.Cls

namespace RealizationShort

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

/-- the planes, the polygons and the integer points of an incidence system (the proof of `PT4.Cls.first`, with a space `G` of dimension 5 in place of the space of a realization) -/
theorem planes_of_system (L : Layout N1 M1 X C) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (R : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    (hd : finrank ℝ G = 5) (x : Vtx ι N1 M1 X → G) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ G)
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) :
    ∃ (a₀ : ZMod (nn N1 X) → ℝ × ℝ) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧
      ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ y, F t r y = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ y) := by
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side (fun t => x (Sum.inl t)) (fun r => x (Sum.inr (Sum.inl r)))
      (fun c => x (Sum.inr (Sum.inr c))) F (ok N1 M1 X C) (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : Side (fun r => x (Sum.inr (Sum.inl r))) (fun t => x (Sum.inl t))
      (fun c => x (Sum.inr (Sum.inr c))) (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := completion_set (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    R (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      refine ⟨rg a pa (fun t k e => ?_) (fun i => ?_), bE⟩
      · have hk : k ≤ N1 + 100 := by
          rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
          · exact absurd e (hC k _ hX)
          · rw [e] at e'; have : k = k' := by exact_mod_cast e'
            omega
        have e1 := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e1
        rw [← tI t k e (Or.inr ⟨k, hk, rfl⟩), e1]; simp [pt]
      · refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], fun t r o => ?_⟩
        have T0 := cc (Sum.inl i) t r o
        rw [bE] at T0
        have e2 : PT4.Arith.aff ![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2] (a t) + PT4.Arith.aff ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (wv (Sum.inl i)) := by
          simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [e2]; exact T0)
  exact ⟨a₀, Ψ, hR, hΨ⟩

/-- the vectors of the incidence system are positive multiples of the vectors of the list (the proof of `PT4.Cls.finish`) -/
theorem vectors_of_system (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) (x : Vtx ι N1 M1 X → G) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ G) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ))
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i))
    (hΨ : ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ y, F t r y = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ y)) :
    ∀ i, ∃ l : ℝ, 0 < l ∧ Ψ (x i) = l • vec N1 M1 X C i := by
  have hker : ∀ i : Vtx ι N1 M1 X, ∃ l : ℝ, Ψ (x i) = l • vec N1 M1 X C i := by
    intro i
    have z : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r i → TT N1 M1 X t r (Ψ (x i)) = 0 := by
      intro t r o hi
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have e0 := (hF' t r o i).2.2 hi
      rw [hk] at e0
      exact (mul_eq_zero.1 e0).resolve_left kp.ne'
    rcases i with s | j | c
    · exact puKerV L s _ (fun t r o hi => z t r o hi)
    · exact puKerU L j _ (fun t r o hi => z t r o hi)
    · obtain ⟨l, hl⟩ := L.ker c _ (fun t r hr => z t r (L.rim_ok c t r hr) hr)
      exact ⟨l, hl⟩
  choose l hl using hker
  have lpos : ∀ i, 0 < l i := by
    intro i
    have hv := Ex.pos i
    have nn0 : ∀ t r, ok N1 M1 X C t r → 0 ≤ TT N1 M1 X t r (Ψ (x i)) := by
      intro t r o
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have := (hF' t r o i).1
      rw [hk] at this
      exact nonneg_of_mul_nonneg_right this kp
    obtain ⟨t0, r0, o0, n0⟩ : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r i := by
      rcases i with s | j | c
      · obtain ⟨t, o, h1, h2⟩ := L.row 0 s (s + 1)
        exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
      · obtain ⟨r, o, h1, h2⟩ := L.colu 0 j (j + 1)
        exact ⟨0, r, o, fun h => h.elim h1 h2⟩
      · exact L.off c
    have p0 : 0 < TT N1 M1 X t0 r0 (Ψ (x i)) := by
      refine lt_of_le_of_ne (nn0 t0 r0 o0) (fun e => n0 ?_)
      obtain ⟨k, kp, hk⟩ := hΨ t0 r0 o0
      apply ((hF' t0 r0 o0 i).2).1
      rw [hk]
      have e' : T (pt (col N1 X t0.val)) (pt (r0.val : ℝ)) (Ψ (x i)) = 0 := e.symm
      rw [e', mul_zero]
    have hpos : 0 < hgt N1 M1 X C (Ψ (x i)) := by
      unfold hgt
      apply Finset.sum_pos'
      · intro t _
        apply Finset.sum_nonneg
        intro r _
        split_ifs with o
        · exact nn0 t r o
        · exact le_refl 0
      · refine ⟨t0, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro r _
          split_ifs with o
          · exact nn0 t0 r o
          · exact le_refl 0
        · refine ⟨r0, Finset.mem_univ _, ?_⟩
          rw [if_pos o0]
          exact p0
    rw [hl i, puHgtSmul] at hpos
    nlinarith
  exact fun i => ⟨l i, lpos i, hl i⟩

end

section
variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

/-- **Lemma 8.1 (the lock).** Let `X y`, `C y` (`y ∈ Y`) be the columns and the caps of the arithmetic of a family of lists (`PT4.Eng.Input`). An incidence system for the list of `y` is a space `G` of dimension 5 with a vector `x a` for each side or cap `a` and a form `F t r` for each valid cell `(t, r)`,
such that `F t r (x a) ≥ 0`, with equality exactly if `a` is 0 at the cell. Then there are `y' ∈ Y` and a linear bijection `Ψ` of `G` with the space of the functions `x0 + x1 X1 + x2 X2 + x3 Z1 + x4 Z2` such that `Ψ (x a)` is a positive multiple of the function `a` of the list for `y'`, for each `a`, and `F t r` is a positive multiple
of the evaluation at the cell `(t, r)` of the list for `y'`, for each valid cell.
HAND PROOF. (1) `PT4.Red.reduction`: by the caps with four zeros in two columns and one more zero all vectors of the rows are in one space of dimension 3, and all vectors of the columns in another one; the two meet in a line, which has a vector with positive values at all valid cells. This gives two planes with a convex polygon in each. (2) `PT4.Red.Int.integer_points`:
by the caps D, X, D', X', L1, L2, L3 the points of the integer columns and rows are `(k, k²)` after an affine map of each plane. (3) The field `rigid` of the family (for the printed list: `PT4.Gf.planar`, `PT4.Gf.lay_solve`): by the home, copy, sum and square caps the other columns are those of a point `y'`. (4) A vector that is 0 at all valid cells at which a side
or a cap is 0 is a multiple of it, and the factor is positive, because both are positive at some valid cell.
FIDELITY. The printed lemma, with `Ψ⁻¹` in place of the printed map. The list, the valid cells and the zeros have the same names for all `y` (`h.same`), so the incidence system can be given with one `y`. The printed list of Section 7 with `N_1 = 48 n + 96 m + 196 + N` and `M_1 = 20 c + 20` is `PT4.Gf.lay`, and it is such a family with `Y` the solutions of the system: `lemma_lock`. -/
theorem lock (h : PT4.Eng.Input N1 M1 c X C) (y : Y) (hd : finrank ℝ G = 5) (x : VV ι N1 M1 c → G) (F : ZMod (N1 + c + 100 + 1) → ZMod (mm M1) → Dual ℝ G)
    (hF : ∀ t r, okc N1 M1 c (X y) (C y) t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc N1 M1 c (X y) (C y) t r i)) :
    ∃ (y' : Y) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ)), (∀ i, ∃ l : ℝ, 0 < l ∧ Ψ (x i) = l • gv N1 M1 c (X y') (C y') i) ∧
      ∀ t r, okc N1 M1 c (X y') (C y') t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (pt (col N1 (X y') t.val)) (pt (r.val : ℝ)) (Ψ z) := by
  -- the two steps for a list with the common names
  have st1 : ∀ (X : Finset ℝ) (C : ι → Ell) (_ : Sys0 N1 M1 X C) (_ : X.card = c) (R : (ZMod (N1 + c + 100 + 1) → ℝ × ℝ) → Prop)
      (_ : ∀ a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
        (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
          (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
      (_ : ∀ t r, okc N1 M1 c X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc N1 M1 c X C t r i)),
      ∃ (a₀ : ZMod (N1 + c + 100 + 1) → ℝ × ℝ) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧ ∀ t r, okc N1 M1 c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ z) := by
    intro X C hA hc R rg hF
    subst hc
    have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
    have ic : ∀ t r i, Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
      rintro t r (i | j | κ)
      · exact Iff.rfl
      · exact Iff.rfl
      · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
        rw [EE_cap]; exact Iff.rfl
    obtain ⟨a₀, Ψ, h1, h3⟩ := planes_of_system (layout0 hA) (fun k x hx e => (hA.hX x hx).2.2 k (by exact_mod_cast e)) R
      (fun a pa ha hc => rg a pa ha (fun i => by obtain ⟨f, g, k⟩ := hc i; exact ⟨f, g, fun t r hh => k t r ((o t r).1 hh)⟩)) hd x F (fun t r hh i => by rw [← ic]; exact hF t r ((o t r).2 hh) i)
    exact ⟨a₀, Ψ, h1, fun t r hh => h3 t r ((o t r).1 hh)⟩
  have st2 : ∀ (X : Finset ℝ) (C : ι → Ell) (_ : Sys0 N1 M1 X C) (_ : X.card = c) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ))
      (_ : ∀ t r, okc N1 M1 c X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc N1 M1 c X C t r i))
      (_ : ∀ t r, okc N1 M1 c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ z)),
      ∀ i, ∃ l : ℝ, 0 < l ∧ Ψ (x i) = l • gv N1 M1 c X C i := by
    intro X C hA hc Ψ hF h3
    subst hc
    have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
    have ic : ∀ t r i, Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
      rintro t r (i | j | κ)
      · exact Iff.rfl
      · exact Iff.rfl
      · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
        rw [EE_cap]; exact Iff.rfl
    intro i
    rw [gv_vec]
    exact vectors_of_system (layout0 hA) (exist hA) x F Ψ (fun t r hh i => by rw [← ic]; exact hF t r ((o t r).2 hh) i) (fun t r hh => h3 t r ((o t r).2 hh)) i
  obtain ⟨a₀, Ψ, ⟨y', hy'⟩, h3⟩ := st1 (X y) (C y) (h.sys y) (h.card y) (fun a => ∃ y', ∀ t, a t = pt (col N1 (X y') t.val)) (h.rigid y) hF
  have h3' : ∀ t r, okc N1 M1 c (X y') (C y') t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (pt (col N1 (X y') t.val)) (pt (r.val : ℝ)) (Ψ z) := fun t r o => by
    obtain ⟨k, hk, e⟩ := h3 t r ((okc_same (h.same y' y) t r).1 o)
    exact ⟨k, hk, fun z => by rw [e, hy' t]⟩
  exact ⟨y', Ψ, st2 (X y') (C y') (h.sys y') (h.card y') Ψ (fun t r o i => by rw [incc_same (h.same y' y)]; exact hF t r ((okc_same (h.same y' y) t r).1 o) i) h3', h3'⟩

end

/-- **Lemma 8.1 for the printed list.** The list `PT4.Gf.lay` for a system of equations with the names `I`, the sum equations `K` and the square equations `R`, at the point `val y` (the solutions are exactly the `val y`), with the sizes `N_1 = N + 48|I| + 96(|K|+|R|) + 196`. HAND PROOF. `lock` with `PT4.Gf.lay_input`. FIDELITY. See `lock`. -/
theorem lemma_lock {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : PT4.Gf.ES I K R) (N : ℕ) (hE : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y))
    (inj : Function.Injective val) (all : ∀ v, E.Sl v → ∃ y, val y = v) (y : Y) {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (hd : finrank ℝ G = 5) :
    let D := PT4.Gf.lay E N
    let X := fun y => XS D.S (PT4.Gf.fv E (val y))
    let C := fun y => D.C (PT4.Gf.fv E (val y))
    (D.N1 = N + 48 * Fintype.card I + 96 * Fintype.card (K ⊕ R) + 196 ∧ D.M1 = 20 * Fintype.card (PT4.Gf.Qc' I K R ⊕ R) + 20) ∧
    ∀ (x : VV _ D.N1 D.M1 D.S.card → G) (F : ZMod (D.N1 + D.S.card + 100 + 1) → ZMod (mm D.M1) → Dual ℝ G),
      (∀ t r, okc D.N1 D.M1 D.S.card (X y) (C y) t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc D.N1 D.M1 D.S.card (X y) (C y) t r i)) →
      ∃ (y' : Y) (Ψ : G ≃ₗ[ℝ] (Fin 5 → ℝ)), (∀ i, ∃ l : ℝ, 0 < l ∧ Ψ (x i) = l • gv D.N1 D.M1 D.S.card (X y') (C y') i) ∧
        ∀ t r, okc D.N1 D.M1 D.S.card (X y') (C y') t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (pt (col D.N1 (X y') t.val)) (pt (r.val : ℝ)) (Ψ z) := by
  intro D X C
  refine ⟨⟨?_, rfl⟩, fun x F hF => lock (PT4.Gf.lay_input E N hE val hv hn inj all) y hd x F hF⟩
  show N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 = _
  omega

end RealizationShort

