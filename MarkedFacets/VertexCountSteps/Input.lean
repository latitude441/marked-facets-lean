/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LargeHosts.List
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Source. The proof of Proposition A.3 (i) in Section A.9 of the paper: the systems Σ_k with one repeated sum equation, and the base host for them.

=== HAND PROOF
Let S be a non-empty basic set and x_a the regular functions that give the columns of the window. `inputP` writes S and the x_a as the solutions of a system Σ of sum equations and square equations. Σ always contains the equation 1/12 + 1/12 = 1/6, so it has a sum equation. Write one sum equation k times more. The names and the solutions do not change (`repEq_sl`), so the new system is again an input of the base host (`repEq_input`). The proof of `baseP` uses the input only, not that two equations are different: each equation has its own number, its own block of columns and its own centre rows. So the conclusion of `baseP` holds for each k.
The count. With i names, s sum equations, r square equations and w columns of the window there are 2 i + 3 (s + r) + w columns that are not integers and 3 i + 7 (s + r) + 2 w caps of the arithmetic. One more sum equation adds 3 columns and 7 caps.

=== FIDELITY
`BaseCard` is the conclusion of `baseP` (`Library/LargeHosts/List.lean`) word for word with two more clauses, the numbers of the columns and of the caps. `baseRep` gives it for each k with a + 3 k columns and b + 7 k caps; a and b do not depend on k. The bound L of the sizes N₁, M₁ depends on k. No cited theorem and no hypothesis that `baseP` does not have.
-/

/-! # Exact numbers of vertices: the base host with a repeated equation -/

open PT4.Red hiding val aff
open Module Matrix PT4.Arith PT4.Per PT4.Ari
open PT4.Cls (VV EE gvec Grid Inc1)
open PT4.Dim (Base F5)
open PT4.Fb (Etr th)
open PT4.Fp (Reg)
open PT4.Fm (IsRat)

namespace PT4.Fdm.Big
open PT4.Dm PT4.Dm.W PaperM PT4.Gf PT4.Cls

/-- the system with the sum equation number `k0` written `k` times more -/
def repEq {I K R : Type} (E : ES I K R) (k0 : K) (k : ℕ) : ES I (K ⊕ Fin k) R where
  a := Sum.elim E.a fun _ => E.a k0
  b := Sum.elim E.b fun _ => E.b k0
  c := Sum.elim E.c fun _ => E.c k0
  g := Sum.elim E.g fun _ => E.g k0
  u := E.u
  m := E.m
  w := E.w

/-- a repeated equation does not change the solutions -/
theorem repEq_sl {I K R : Type} {E : ES I K R} {k0 : K} {k : ℕ} {v : I → ℝ} : (repEq E k0 k).Sl v ↔ E.Sl v :=
  ⟨fun h => ⟨h.bd, fun t => h.ln (.inl t), h.sq⟩, fun h => ⟨h.bd, by rintro (t | t); exacts [h.ln t, h.ln k0], h.sq⟩⟩

/-- the system with a repeated equation is again an input of the base host, with the same numbers -/
theorem repEq_input {I K R Wn Y : Type} {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ} (h : HostInput E x vm mw H) (k0 : K) (k : ℕ) : HostInput (repEq E k0 k) x vm mw H where
  ok := ⟨by rintro (t | t); exacts [h.ok.g01 t, h.ok.g01 k0], fun v b l r => h.ok.um v b (fun t => l (.inl t)) r⟩
  sl y := repEq_sl.2 (h.sl y)
  nr := h.nr
  inj := h.inj
  all v hv := h.all v (repEq_sl.1 hv)
  hH := h.hH
  dvd := h.dvd
  bd := h.bd
  ne := h.ne
  ord := h.ord

/-- the number of the columns that are not integers -/
theorem card_columns {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] (E : ES I K R) (_ : Y → I → ℝ) (_ : Wn → I) (_ : Wn → ℤ) (H : ℕ) :
    Fintype.card (Nw (Dw Wn E H 0) Wn) = 2 * Fintype.card I + 3 * (Fintype.card K + Fintype.card R) + Fintype.card Wn := by
  have e : Fintype.card {p // p ∈ (Dw Wn E H 0).S} = Fintype.card (Jc I K R) := by
    rw [Fintype.card_coe]
    show (Finset.univ.image (PT4.Gf.pl : Jc I K R → ℕ)).card = _
    rw [Finset.card_image_of_injective _ PT4.Gf.pl_inj, Finset.card_univ]
  have t : Fintype.card Th = 3 := rfl
  rw [Fintype.card_sum, e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, t]
  ring

/-- the number of the caps of the arithmetic -/
theorem card_caps (I K R Wn : Type) [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] :
    Nat.card ((Qc' I K R ⊕ R) ⊕ Wn × Bool) = 3 * Fintype.card I + 7 * (Fintype.card K + Fintype.card R) + 2 * Fintype.card Wn := by
  have t : Fintype.card Th = 3 := rfl
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, t]
  ring

section
open PaperM PT4.Gf PT4.Cls
open PT4.Topo (Alg EP fv_P ext_P Dat_P)

/-- `inputP` with one more clause: the system has a sum equation. The proof is that of `inputP`; the system `big A` always contains the equation 1/12 + 1/12 = 1/6. -/
theorem inputRep {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) {α : Type} [Fintype α] (x : Basic E0 H0 → α → ℝ) (hr : ∀ a, Reg E0 H0 fun y => x y a) (z : α → ℤ) (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1)
    (hd : ∀ a, 12 ∣ z a) (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (hinj : ∀ y a a', x y a = x y a' → a = a') (H : ℕ) (hH : ∀ a, |z a| + 1 < H) (H0' : 0 < H) :
    ∃ (I K R : Type) (_ : Fintype I) (_ : Fintype K) (_ : Fintype R) (E : ES I K R) (v : Basic E0 H0 → I → ℝ) (vm : α → I), Nonempty K ∧ HostInput E v vm z H ∧ (∀ y a, (z a : ℝ) + v y (vm a) = x y a) ∧ (∀ i, Reg E0 H0 fun y => v y i) ∧
      ∀ y (L : Subfield ℝ), (∀ i, v y i ∈ L) → ∀ i, y.1 i ∈ L := by
  classical
  let f : α → Basic E0 H0 → ℝ := fun a y => x y a - (z a : ℝ)
  have hf : ∀ a, Reg E0 H0 (f a) := fun a => (hr a).sub (by have := Reg.const (E := E0) (H := H0) ((z a : ℤ) : ℚ); simpa only [Rat.cast_intCast] using this)
  obtain ⟨E', H', Γ, hΓ⟩ := PT4.Fp.graph f hf
  have hv : ∀ y a, (Γ y).1 (.inr a) = f a y := fun y a => by rw [hΓ]; rfl
  have f01 : ∀ y a, 0 < f a y ∧ f a y < 1 := fun y a => ⟨sub_pos.2 (hz y a).1, by have := (hz y a).2; show x y a - z a < 1; linarith⟩
  obtain ⟨A, ok, Φ, Pp, ee, -, -, -, c, fp, -, -, hc, hF1⟩ := basic_sys E' H' (Finset.univ.image Sum.inr) (fun i hi Y hY => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨y, hy⟩ := Γ.surjective ⟨Y, hY⟩
    have e1 : Y (.inr j) = f j y := by rw [← hv, hy]
    rw [e1]; exact f01 y j)
  have qv : ∀ y j, (Φ (Γ y)).1 (c (.inr j)) = f j y := fun y j => by
    rw [← hc (Φ (Γ y)) (.inr j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Φ.symm_apply_apply, hv]
  have nm : ∀ j, Reg E0 H0 fun y => (Φ (Γ y)).1 j := fun j => by
    have hA := PT4.Fm.alg_fp E0 H0
    have co : ∀ i, Reg E0 H0 fun y => (Γ y).1 i := by
      rintro (i | j)
      · simp only [hΓ, Sum.elim_inl]; exact Reg.coord i
      · simp only [hΓ, Sum.elim_inr]; exact hf j
    have e1 : (fun y => (Φ (Γ y)).1 j) = fun y => MvPolynomial.aeval (Γ y).1 (Pp j) / Nr (Finset.univ.image Sum.inr) (Γ y).1 ^ ee j := funext fun y => fp (Γ y) j
    have e2 : Reg E0 H0 fun y => Nr (Finset.univ.image Sum.inr) (Γ y).1 := by
      unfold Nr; exact hA.add hA.one (hA.sum _ fun i _ => hA.pow (co i) 2)
    rw [e1]
    exact hA.div (hA.poly co (Pp j)) (hA.pow e2 _) fun y => (pow_pos (Nr_pos _ (Γ y).1) _).ne'
  have ex : ∀ y a, (z a : ℝ) + ext A (Φ (Γ y)).1 (.inl (c (.inr a))) = x y a := fun y a => by
    show (z a : ℝ) + (Φ (Γ y)).1 (c (.inr a)) = _
    rw [qv]; show _ + (_ - _) = _; ring
  refine ⟨In A, Kn A, Fin A.sq.length, inferInstance, inferInstance, inferInstance, big A, fun y => ext A (Φ (Γ y)).1, fun a => .inl (c (.inr a)), ⟨.inr (.inl .a)⟩,
    { ok := big_ok ok, sl := fun y => (ext_sl ok (Φ (Γ y)).2).1, nr := fun y => (ext_sl ok (Φ (Γ y)).2).2, inj := fun y y' e => ?_, all := fun v hv => ?_, hH := H0', dvd := hd, bd := hH, ne := fun y a b e => ?_, ord := fun y y' a b e => ?_ }, ex, fun i => ?_, fun y L hL i => ?_⟩
  · apply Γ.injective; apply Φ.injective; apply Subtype.ext; funext i
    exact congrFun e (.inl i)
  · obtain ⟨u, hu, rfl⟩ := sl_ext hv
    obtain ⟨w, hw⟩ := Φ.surjective ⟨u, hu⟩
    obtain ⟨y, rfl⟩ := Γ.surjective w
    exact ⟨y, by rw [hw]⟩
  · rw [ex, ex] at e; exact hinj y a b e
  · rw [ex, ex] at e ⊢
    by_contra k
    exact absurd (hord y' y b a (not_lt.1 k)) (not_le.2 e)
  · exact ext_P (PT4.Fm.alg_fp E0 H0) nm i
  · have k1 : ∀ j, (Φ (Γ y)).1 j ∈ L := fun j => hL (.inl j)
    have k2 := (hF1 L (Γ y)).2 k1 (.inl i)
    rw [hΓ] at k2; exact k2

end

/-- WHAT `baseP` SAYS, for a list with `a` columns that are not integers and `b` caps of the arithmetic: the conclusion of `baseP` word for word, and the two numbers. -/
def BaseCard {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) {α : Type} [Fintype α] (x : Basic E0 H0 → α → ℝ) (q W0 a b : ℕ) : Prop :=    ∃ (Λ ι : Type) (_ : Fintype Λ) (_ : Finite ι) (pl : Λ → ℕ) (ξ : Basic E0 H0 → Λ → ℝ) (C : Basic E0 H0 → ι → Ell) (k0 b0 L : ℕ),
      Fintype.card Λ = a ∧ Nat.card ι = b ∧ (W0 + 10 < k0 ∧ W0 < b0 ∧ k0 + W0 + 10 ≤ L ∧ b0 + W0 + 2 ≤ L ∧ ∀ a, pl a + 10 ≤ L) ∧ Nonempty Λ ∧ (∀ y i (u z : ℝ), (u < 10 ∨ z ≤ 1) → 0 < (C y i).F u z) ∧ (∀ y i u (z : ℝ), (b0 : ℝ) - W0 ≤ z → 0 < (C y i).F u z) ∧ (∀ a, Reg E0 H0 fun y => ξ y a) ∧ (∀ i j, Reg E0 H0 fun y => (C y i).vec j) ∧
      (∀ y (L : Subfield ℝ), (∀ a, ξ y a ∈ L) → ∀ i, y.1 i ∈ L) ∧
      ∀ N1 M1, L ≤ N1 → L ≤ M1 → PT4.Per.Core N1 M1 pl ξ C ∧
        ∃ ok, MovFam (N1 + Fintype.card Λ + 100 + 1) (mm M1) (fun y t => 1 * col N1 (XF (ξ y)) t + -(k0 : ℝ)) (fun r => (r : ℝ) + -(b0 : ℝ)) (fun y k => Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) k)) ok x q

/-- `baseP` for a given input: the proof of `baseP` after its first step, with the two numbers. -/
theorem baseCard_of {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) (hne : (Basic E0 H0).Nonempty) {α : Type} [Fintype α] [Nonempty α] (x : Basic E0 H0 → α → ℝ) (z : α → ℤ) (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1)
    (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (q : ℕ) (hq : ∀ y a, |x y a| < 2 * q + 3) (W0 : ℕ) {H : ℕ} (hH : H = (2 * q + 3) ^ 2 + 2 * q + 10 + W0)
    {I K R : Type} [Fintype I] [Fintype K] [Fintype R] {E : ES I K R} {v : Basic E0 H0 → I → ℝ} {vm : α → I} (h : HostInput E v vm z H) (hx : ∀ y a, (z a : ℝ) + v y (vm a) = x y a) (rv : ∀ i, Reg E0 H0 fun y => v y i)
    (fld : ∀ y (L : Subfield ℝ), (∀ i, v y i ∈ L) → ∀ i, y.1 i ∈ L) :
    BaseCard E0 H0 x q W0 (2 * Fintype.card I + 3 * (Fintype.card K + Fintype.card R) + Fintype.card α) (3 * Fintype.card I + 7 * (Fintype.card K + Fintype.card R) + 2 * Fintype.card α) := by
  classical
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨rX, rC⟩ := regP h rv 0
  have B := pw_bd h
  have k24 : 24 * H + 3 ≤ kz I K R H := by unfold kz; omega
  have bH : 20 + H ≤ bz I K R α H := by unfold bz; omega
  refine ⟨_, _, inferInstance, inferInstance, plw (Dw α E H 0) (pw I K R z H), colP E v vm z H 0, capP E v vm z H 0, kz I K R H, bz I K R α H, max (2 * (kz I K R H + H) + 10) (bz I K R α H + H + 2),
    card_columns E v vm z H, card_caps I K R α, ⟨by omega, by omega, le_trans (by omega) (le_max_left _ _), le_trans (by omega) (le_max_right _ _), fun b => le_trans ?_ (le_max_left _ _)⟩, ‹Nonempty α›.map .inr, fun y i u z' hz' => cap_edge h y i u z' hz', fun y i u z' hz' => cap_low h y i u z' (by
      have : (W0 : ℝ) ≤ H := by exact_mod_cast (by omega : W0 ≤ H)
      linarith), rX, rC, fun y L hL => fld y L fun i => ?_, fun N1 M1 h1 h2 => ?_⟩
  · rcases place_bd h b with ⟨a, rfl⟩ | k
    · have := B a
      show pw I K R z H a + 10 ≤ _; omega
    · omega
  · have := hL (.inl ⟨hp i, pl_mem E 0 (.inl (i, false))⟩)
    have e : colP E v vm z H 0 y (.inl ⟨hp i, pl_mem E 0 (.inl (i, false))⟩) = (hp i : ℝ) + v y i := by
      show ((hp i : ℕ) : ℝ) + fv E (v y) ((hp i : ℕ) : ℤ) = _; rw [fv_h]
    rw [e] at this
    have k := sub_mem this (natCast_mem L (hp i))
    rwa [add_sub_cancel_left] at k
  · obtain ⟨N, rfl⟩ := np_all (I := I) (K := K) (R := R) (le_trans (le_max_left _ _) h1)
    obtain ⟨T, rfl⟩ := mp_all (I := I) (K := K) (R := R) (Wn := α) (le_trans (le_max_right _ _) h2)
    have Kc : PT4.Per.Core (Np I K R H N) (Mp I K R α H + T) (plw (Dw α E H 0) (pw I K R z H)) (colP E v vm z H 0) (capP E v vm z H 0) := host_coreT h N T
    have eN : Np I K R H N = 2 * (kz I K R H + H) + 10 + N := rfl
    have eM : Mp I K R α H = bz I K R α H + H + 2 := rfl
    have R0 : (2 * q + 3) ^ 2 + 2 ≤ H := by omega
    refine ⟨Kc, mov_of_core Kc ⟨y0, hy0⟩ _ _ q x z hz hord hq (fun a => .inr a) (fun y a => ?_) (fun b => ?_) (by omega) (by omega) (by omega) (by omega) fun y i τ r _ hr' => cap_low h y i _ _ ?_⟩
    · show (pw I K R z H a : ℝ) + v y (vm a) = _
      have : ((pw I K R z H a : ℤ) : ℝ) = ((kz I K R H + z a : ℤ) : ℝ) := by rw [(B a).1]
      push_cast at this; rw [this, add_assoc, hx]
    · rcases place_bd h b with ⟨a, rfl⟩ | k
      · exact Or.inl ⟨a, rfl⟩
      · right; omega
    · have := (abs_le.1 hr').1
      have : (((2 * q + 3) ^ 2 : ℕ) : ℝ) + 1 ≤ H := by exact_mod_cast (by omega : (2 * q + 3) ^ 2 + 1 ≤ H)
      linarith

/-- THE BASE HOSTS WITH A REPEATED EQUATION. As `baseP`, for each number `k` of repetitions: the numbers of the columns that are not integers and of the caps of the arithmetic are `a + 3 k` and `b + 7 k`, with `a` and `b` independent of `k`. -/
theorem baseRep {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) (hne : (Basic E0 H0).Nonempty) {α : Type} [Fintype α] [Nonempty α] (x : Basic E0 H0 → α → ℝ) (hr : ∀ a, Reg E0 H0 fun y => x y a) (z : α → ℤ) (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1)
    (hd : ∀ a, 12 ∣ z a) (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (hinj : ∀ y a a', x y a = x y a' → a = a') (q : ℕ) (hq : ∀ y a, |x y a| < 2 * q + 3) (W0 : ℕ) :
    ∃ a b : ℕ, ∀ k : ℕ, BaseCard E0 H0 x q W0 (a + 3 * k) (b + 7 * k) := by
  classical
  have hne' := hne
  obtain ⟨y0, hy0⟩ := hne
  have zb : ∀ a, |z a| ≤ 2 * q + 4 := fun a => by
    have h1 := hz ⟨y0, hy0⟩ a; have h2 := abs_lt.1 (hq ⟨y0, hy0⟩ a)
    have a1 : -((2 * q + 4 : ℤ) : ℝ) < (z a : ℝ) := by push_cast; linarith
    have a2 : (z a : ℝ) < ((2 * q + 3 : ℤ) : ℝ) := by push_cast; linarith
    have a1 : -(2 * q + 4 : ℤ) < z a := by exact_mod_cast a1
    have a2 : z a < (2 * q + 3 : ℤ) := by exact_mod_cast a2
    rw [abs_le]; omega
  obtain ⟨H, hH⟩ : ∃ H, H = (2 * q + 3) ^ 2 + 2 * q + 10 + W0 := ⟨_, rfl⟩
  obtain ⟨I, K, R, _, _, _, E, v, vm, ⟨k0⟩, h, hx, rv, fld⟩ := inputRep E0 H0 x hr z hz hd hord hinj H (fun a => by have := zb a; rw [hH]; push_cast; nlinarith) (by omega)
  refine ⟨2 * Fintype.card I + 3 * (Fintype.card K + Fintype.card R) + Fintype.card α, 3 * Fintype.card I + 7 * (Fintype.card K + Fintype.card R) + 2 * Fintype.card α, fun k => ?_⟩
  have B := baseCard_of E0 H0 hne' x z hz hord q hq W0 hH (repEq_input h k0 k) hx rv fld
  rw [Fintype.card_sum, Fintype.card_fin] at B
  convert B using 1 <;> ring

end PT4.Fdm.Big
