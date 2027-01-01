/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemmas 8.2 and 8.3 of the short paper on realization spaces (st:integers, st:arith), for each incidence system of the printed list

An incidence system for a list of caps on the grid of the columns and rows: a space `G` of dimension 5 with a vector for each side and each cap and a form for each valid cell, such that a form is `≥ 0` at each vector and `= 0` exactly at the vectors of the sides and caps that are 0 at the cell. `T a b w = w_0 + w_1 a_1 + w_2 a_2 + w_3 b_1 + w_4 b_2` is the value at the pair of points `(a, b)` of the function `w` on the product of two planes, and `aff p u v` is the map `(x_1, x_2) ↦ p + x_1 u + x_2 v` of the plane, a bijection if `u, v` are independent.
-/

open Module PT4.Red PT4.Arith PT4.Cls

namespace MarkedFacets.ShortPaper

/-- `a`, `b` are the vertices of two convex polygons, in the order of the columns and rows, and `Φ` identifies `G` with the space of all sums of an affine function on the first plane and one on the second, such that the form of each valid cell is a positive multiple of the evaluation at the vertex pair -/
def TwoPlanes {n m : ℕ} [NeZero n] [NeZero m] {G : Type} [AddCommGroup G] [Module ℝ G] (ok : ZMod n → ZMod m → Prop) (F : ZMod n → ZMod m → Dual ℝ G)
    (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (Φ : G ≃ₗ[ℝ] (Fin 5 → ℝ)) : Prop :=
  Poly a ∧ Poly b ∧ ∀ t r, ok t r → ∃ k : ℝ, 0 < k ∧ ∀ z, F t r z = k * T (a t) (b r) (Φ z)

/-- the affine bijections `aff p u v` and `aff q u' v'` take `pt k` to the vertex of `a` with the name of the integer column `k`, and `pt r` to the vertex of `b` in the row `r` -/
def IntegerFrame {n m : ℕ} [NeZero n] [NeZero m] (xc : ZMod n → ℝ) (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (p u v q u' v' : ℝ × ℝ) : Prop :=
  (u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ u'.1 * v'.2 - u'.2 * v'.1 ≠ 0) ∧
  (∀ t, ∀ k : ℕ, xc t = k → a t = PT4.Red.aff p u v (pt (k : ℝ))) ∧ ∀ r, b r = PT4.Red.aff q u' v' (pt (r.val : ℝ))

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

/-- HAND PROOF. The two planes are the reduction step of the release (`PT4.Red.reduction`). The integer points are `PT4.Red.Int.integer_points` with the caps (4) to (7) of the list, which are in each layout. The caps in the new coordinates: `T (aff p u v x) (aff q u' v' y) w = T x y w'` (`T_aff`). FIDELITY. A help lemma for Lemmas 8.2 and 8.3 with the word layout of the release. -/
theorem planes_core (L : Layout N1 M1 X C) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (hd : finrank ℝ G = 5) (x : Vtx ι N1 M1 X → G) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ G)
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) :
    (∃ a b Φ, TwoPlanes (ok N1 M1 X C) F a b Φ) ∧ ∀ a b Φ, TwoPlanes (ok N1 M1 X C) F a b Φ →
      (∃ p u v q u' v', IntegerFrame (fun t => col N1 X t.val) a b p u v q u' v') ∧
      ∀ p u v q u' v', IntegerFrame (fun t => col N1 X t.val) a b p u v q u' v' → ∃ a' : ZMod (nn N1 X) → ℝ × ℝ, (∀ t, a t = PT4.Red.aff p u v (a' t)) ∧
        Poly a' ∧ (∀ t, ∀ k : ℕ, col N1 X t.val = k → a' t = pt (k : ℝ)) ∧
        ∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a' t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
          (PT4.Arith.aff f (a' t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0) := by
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
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  refine ⟨?_, fun a b Φ ⟨pa, pb, hk⟩ => ?_⟩
  · obtain ⟨a, b, Φ, k, pa, pb, hk, -, -⟩ := reduction hn hm hd hS hS' L.conn
    exact ⟨a, b, Φ, pa, pb, fun t r o => ⟨k t r, hk t r o⟩⟩
  have cc : CapCond (ok N1 M1 X C) (rim N1 M1 X C) a b (fun c => Φ (x (Sum.inr (Sum.inr c)))) := by
    intro c t r o
    obtain ⟨k, k0, e⟩ := hk t r o
    have s := hF' t r o (Sum.inr (Sum.inr c))
    rw [e] at s
    exact ⟨nonneg_of_mul_nonneg_right s.1 k0, by rw [show rim N1 M1 X C c t r ↔ _ from s.2.symm, mul_eq_zero]; simp [k0.ne']⟩
  have cap : ∀ e R, Lay (ok N1 M1 X C) (rim N1 M1 X C) (puIota N1 X) (puIota' M1) e R →
      Int.Cap (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R :=
    fun e R hl => cap_of_lay cc L.off hl
  have capE : ∀ R, (∃ e, Lay (ok N1 M1 X C) (rim N1 M1 X C) (puIota N1 X) (puIota' M1) e R) →
      Int.Cap (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R :=
    fun R ⟨e, hl⟩ => cap e R hl
  constructor
  · obtain ⟨⟨px, py, ux, uy, wx, wy, dA, eA⟩, ⟨qx, qy, ux', uy', wx', wy', dB, eB⟩⟩ := Int.integer_points (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) (by omega) (by omega)
      (nc_of_poly (by omega) pa (fun k l k0 k1 l0 l1 e => by
        have hk := puIotaCol L k0 k1
        have hl := puIotaCol L l0 l1
        rw [e] at hk
        exact_mod_cast hk.symm.trans hl))
      (nc_of_poly (by omega) pb (fun k l k0 k1 l0 l1 e => by
        have hk := puIota'Val (M1 := M1) k0 k1
        have hl := puIota'Val (M1 := M1) l0 l1
        rw [e] at hk
        exact_mod_cast hk.symm.trans hl))
      (fun i h1 h2 => by
        obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
        exact ⟨j, j1, j2, capE _ (puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr)⟩)
      (fun i h1 h2 => by
        obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
        exact ⟨j, j1, j2, capE _ (puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr)⟩)
      (fun j h1 h2 => by
        obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
        exact ⟨i, i1, i2, capE _ (puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr)⟩)
      (fun j h1 h2 => by
        obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
        exact ⟨i, i1, i2, capE _ (puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr)⟩)
      (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (capE _ (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1))
      (capE _ (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2))
      (capE _ (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3))
    refine ⟨(px, py), (ux, uy), (wx, wy), (qx, qy), (ux', uy'), (wx', wy'), ⟨dA, dB⟩, fun t k e => ?_, fun r => ?_⟩
    · have e : col N1 X t.val = k := e
      have hk : k ≤ N1 + 100 := by
        rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
        · exact absurd e (hC k _ hX)
        · rw [e] at e'; have : k = k' := by exact_mod_cast e'
          omega
      have q : puIota N1 X (k : ℤ) = t := by
        have := tI t k e (Or.inr ⟨k, hk, rfl⟩)
        simpa only [puIota, Int.cast_natCast] using this
      have s := eA (k : ℤ) (by positivity) (by omega)
      simp only [q, Int.cast_natCast] at s
      exact Prod.ext (by simp only [PT4.Red.aff, pt]; linarith [s.1]) (by simp only [PT4.Red.aff, pt]; linarith [s.2])
    · have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
      have er : puIota' M1 (r.val : ℤ) = r := by
        show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
        rw [Int.toNat_natCast]
        exact ZMod.natCast_zmod_val r
      have s := eB (r.val : ℤ) (by positivity) r1
      simp only [er, Int.cast_natCast] at s
      exact Prod.ext (by simp only [PT4.Red.aff, pt]; linarith [s.1]) (by simp only [PT4.Red.aff, pt]; linarith [s.2])
  · rintro p u v q u' v' ⟨⟨dA, dB⟩, ha, hb⟩
    choose a' ha' using fun t => aff_surj (p := p) (u := u) (v := v) dA (a t)
    refine ⟨a', fun t => (ha' t).symm, poly_aff (fun t => (ha' t).symm) pa, fun t k e => aff_inj (p := p) (u := u) (v := v) dA ((ha' t).trans (ha t k e)), fun i => ?_⟩
    let w := Gf p u v q u' v' (Φ (x (Sum.inr (Sum.inr (Sum.inl i)))))
    refine ⟨![w 0, w 1, w 2], ![0, w 3, w 4], fun t r o => ?_⟩
    have T0 := cc (Sum.inl i) t r o
    rw [← ha' t, hb r, T_aff] at T0
    have e2 : PT4.Arith.aff ![w 0, w 1, w 2] (a' t) + PT4.Arith.aff ![0, w 3, w 4] (pt (r.val : ℝ)) = T (a' t) (pt (r.val : ℝ)) w := by
      simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [e2]; exact T0

end

section
open PT4.Gf
variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)

/-- **Lemmas 8.2 and 8.3 (the integer points; the point `y'`), for each incidence system of the printed list.** `val y`, `y ∈ Y`, are the solutions of the system, all with the bounds (near). Let `F`, `x` be an incidence system for the list at the point `y`. Then:
1. (the two planes) there are convex polygons `a`, `b` in two planes, with vertices named by the columns and rows, such that the form of each valid cell is a positive multiple of the evaluation at the vertex pair;
2. (Lemma 8.2) for all such polygons there are affine bijections of the two planes that take the vertex `a_k` with the name of the integer column `k` to `pt k = (k, k²)`, for all integer columns, and the vertex `b_r` to `pt r`, for all rows;
3. (Lemma 8.3) for all such polygons and all such bijections there is a point `y' ∈ Y` such that `a` is, after the bijection, the polygon of the columns for `y'`, name by name.
HAND PROOF. 1 is the reduction step. For 2: the caps (4), (5) of the frame give one number `ρ` with `e_(i-1) + e_(i+1) = ρ e_i` for the differences `e_i = a_(i+1) - a_i`, the same for `b`, and the caps (7) give `ρ = 2` for both; so `a_k` is a polynomial of degree 2 in `k` (`PT4.Red.Int.integer_points`). For 3: after the bijections the vertices of the integer columns and of the rows are `pt k`. A chord cap says that two chords are parallel. The home caps put the vertex of the column `P_i + x_i` on the parabola, at a place `P_i + x_i'`, `0 < x_i' < 1`; the copy caps put the copies at the places with the same `x_i'`; the sum and square caps give the equations for `x'` (`PT4.Gf.lay_input`, with `PT4.Gf.planar` and `PT4.Gf.lay_solve`). So `x' = val y'` for some `y'`.
FIDELITY. The printed Lemmas 8.2 and 8.3 with the setting of Section 8.1. The bijections are written from the standard plane to the plane of the polygon (`IntegerFrame`), the inverse direction of the paper. `all` says that `Y` lists all solutions; `val` is injective. `Incc`, `okc`: the incidences and the valid cells of the list with the frame. The names of the columns are the column numbers; the order of the columns is the same for all `y` (`arsign_printed`, `basefacts_printed`). -/
theorem integers_arith_printed (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y))
    (inj : Function.Injective val) (all : ∀ v, E.Sl v → ∃ y, val y = v) (y : Y) {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (hd : finrank ℝ G = 5) :
    let D := lay E N
    let X := fun y => XS D.S (fv E (val y))
    let C := fun y => D.C (fv E (val y))
    ∀ (x : VV _ D.N1 D.M1 D.S.card → G) (F : ZMod (D.N1 + D.S.card + 100 + 1) → ZMod (mm D.M1) → Dual ℝ G),
      (∀ t r, okc D.N1 D.M1 D.S.card (X y) (C y) t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc D.N1 D.M1 D.S.card (X y) (C y) t r i)) →
      (∃ a b Φ, TwoPlanes (okc D.N1 D.M1 D.S.card (X y) (C y)) F a b Φ) ∧
      ∀ a b Φ, TwoPlanes (okc D.N1 D.M1 D.S.card (X y) (C y)) F a b Φ →
        (∃ p u v q u' v', IntegerFrame (fun t => col D.N1 (X y) t.val) a b p u v q u' v') ∧
        ∀ p u v q u' v', IntegerFrame (fun t => col D.N1 (X y) t.val) a b p u v q u' v' → ∃ y' : Y, ∀ t, a t = PT4.Red.aff p u v (pt (col D.N1 (X y') t.val)) := by
  intro D X C x F hF
  have inp := lay_input E N h val hv hn inj all
  have key : ∀ (c : ℕ) (X : Finset ℝ) (C : Qc' I K R ⊕ R → Ell) (_ : Sys0 D.N1 D.M1 X C) (_ : X.card = c) (Rr : (ZMod (D.N1 + c + 100 + 1) → ℝ × ℝ) → Prop)
      (_ : ∀ a : ZMod (D.N1 + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col D.N1 X t.val = k → a t = pt (k : ℝ)) →
        (∀ i, ∃ f g : Fin 3 → ℝ, ∀ t r, okc D.N1 D.M1 c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
          (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col D.N1 X t.val) (r.val : ℝ) = 0)) → Rr a)
      (x : VV (Qc' I K R ⊕ R) D.N1 D.M1 c → G) (F : ZMod (D.N1 + c + 100 + 1) → ZMod (mm D.M1) → Dual ℝ G)
      (_ : ∀ t r, okc D.N1 D.M1 c X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Incc D.N1 D.M1 c X C t r i)),
      (∃ a b Φ, TwoPlanes (okc D.N1 D.M1 c X C) F a b Φ) ∧ ∀ a b Φ, TwoPlanes (okc D.N1 D.M1 c X C) F a b Φ →
        (∃ p u v q u' v', IntegerFrame (fun t => col D.N1 X t.val) a b p u v q u' v') ∧
        ∀ p u v q u' v', IntegerFrame (fun t => col D.N1 X t.val) a b p u v q u' v' → ∃ a', Rr a' ∧ ∀ t, a t = PT4.Red.aff p u v (a' t) := by
    intro c X C hA hc Rr rg x F hF
    subst hc
    have o : ∀ t r, okc D.N1 D.M1 X.card X C t r ↔ ok D.N1 D.M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
    have o' : okc D.N1 D.M1 X.card X C = ok D.N1 D.M1 X C := funext fun t => funext fun r => propext (o t r)
    have ic : ∀ t r i, Incc D.N1 D.M1 X.card X C t r i ↔ Inc D.N1 D.M1 X C t r i := by
      rintro t r (i | j | κ)
      · exact Iff.rfl
      · exact Iff.rfl
      · show (EE D.N1 D.M1 X.card X C κ).F _ _ = 0 ↔ _
        rw [EE_cap]; exact Iff.rfl
    have k := planes_core (layout0 hA) (fun k x hx e => (hA.hX x hx).2.2 k (by exact_mod_cast e)) hd x F (fun t r hh i => by rw [← ic]; exact hF t r ((o t r).2 hh) i)
    rw [o']
    refine ⟨k.1, fun a b Φ hp => ⟨(k.2 a b Φ hp).1, fun p u v q u' v' hi => ?_⟩⟩
    obtain ⟨a', e, pa, ha, hc⟩ := (k.2 a b Φ hp).2 p u v q u' v' hi
    exact ⟨a', rg a' pa ha (fun i => by obtain ⟨f, g, k⟩ := hc i; exact ⟨f, g, fun t r hh => k t r ((o t r).1 hh)⟩), e⟩
  obtain ⟨k1, k2⟩ := key _ (X y) (C y) (inp.sys y) (inp.card y) (fun a => ∃ y', ∀ t, a t = pt (col D.N1 (X y') t.val)) (inp.rigid y) x F hF
  refine ⟨k1, fun a b Φ hp => ⟨(k2 a b Φ hp).1, fun p u v q u' v' hi => ?_⟩⟩
  obtain ⟨a', ⟨y', e'⟩, e⟩ := (k2 a b Φ hp).2 p u v q u' v' hi
  exact ⟨y', fun t => by rw [e t, e' t]⟩

end

end MarkedFacets.ShortPaper
