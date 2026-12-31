/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MovingCone
public import Library.MarkedFacesEveryDim.SameFormsStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The move lemma, every n >= 1, from MoveN, EnlargeN, LeafFN, SlabRnN.
`Good B a z`: the system a with one more cell, a small cone round z(y), is good over R^s. `move`: if forms satisfy (P) on a and the last form is positive and the greatest one at z and at z', then good for z gives good for z': make both cones small (`tt_small`; a smaller cone is a leaf, `tt_ins`), then `step`. `move_fan`: the a_j are cells of a one-table fan with a strictly convex g; z, z' are never 0 and in no cell a_j, and for each y they are in one cell A(y). Let m be the mean of all forms g_A; g_A > m at each point of A that is not 0. Take the weights rho_A = the product of the positive parts of g_A - m and g_A - g_(a_j) at z and at z'; their sum is > 0 for each y. The mean t of the g_A with these weights is > m and > g_(a_j) at z and z', and at most g_(a_j) on a_j. The forms t - m and g_(a_j) - m + k l_j, k > 0 small, satisfy the hypothesis of `move`.

Notes on the statements. `MoveN n` (small cones) and `SlabRnN n` (slabs over R^s) are hypotheses.

=== STATEMENTS
* `Uo`
* `qo`
* `Good`
* `shrink`
* `pp_small`
* `fit`
* `move`
* `move_fan`
-/

/-! # Marked faces every dim: move lemma

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb PT4.Cbf

def Uo (n : ℕ) {J : Type} (U : J → Type) : Option J → Type := fun o => o.elim (Fin n) U

instance {n : ℕ} {J : Type} {U : J → Type} [h : ∀ j, Fintype (U j)] : ∀ o, Fintype (Uo n U o) := fun o => match o with
  | none => (inferInstance : Fintype (Fin n))
  | some i => h i

def qo {n : ℕ} {J : Type} {U : J → Type} (a : ∀ j, U j → EV n) (d : Fin n → EV n) : ∀ o, Uo n U o → EV n := fun o => match o with
  | none => d
  | some i => a i

section

variable {n : ℕ} [NeZero n] {s : Type} [Fintype s] {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]

def Good (B : MoveN n) (a : Rn s → ∀ j, U j → EV n) (z : Rn s → EV n) : Prop := ∃ h ∈ Cu s, (∀ y, 0 < h y) ∧ Gd (Cu s) fun y => qo (a y) (tt B h z y)

theorem shrink (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) {a : Rn s → ∀ j, U j → EV n} {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {h h' : Rn s → ℝ} (hh : h ∈ Cu s) (hh' : h' ∈ Cu s) (h0 : ∀ y, 0 < h' y) (h1 : ∀ y, h' y < h y)
    (G : Gd (Cu s) fun y => qo (a y) (tt B h z y)) : Gd (Cu s) fun y => qo (a y) (tt B h' z y) :=
  leaf_sys LF cu_cls G fun o => match o with
    | none => .inr ⟨⟨z, hz, fun y u => z_tt B hz z0 _ y u, SL s (Fin n) (Fin n) _ _ z (tt_oneT B hz z0 hh fun y => (h0 y).trans (h1 y)) (tt_oneT B hz z0 hh' h0) hz (fun y u => z_tt B hz z0 _ y u) fun y u => z_tt B hz z0 _ y u⟩, fun y u => tt_ins B hz z0 hh h0 h1 y u⟩
    | some i => .inl ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem pp_small (B : MoveN n) {a : Rn s → ∀ j, U j → EV n} {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {lam : Option J → Rn s → EV n} (lc : ∀ o, CV (Cu s) (lam o)) (P : ∀ y i u, 0 < lam (some i) y ⬝ᵥ a y i u ∧ ∀ o, o ≠ some i → lam o y ⬝ᵥ a y i u < lam (some i) y ⬝ᵥ a y i u)
    (Q : ∀ y, 0 < lam none y ⬝ᵥ z y ∧ ∀ i, lam (some i) y ⬝ᵥ z y < lam none y ⬝ᵥ z y) : ∃ e ∈ Cu s, (∀ y, 0 < e y) ∧ ∀ k : Rn s → ℝ, (∀ y, 0 < k y ∧ k y ≤ e y) → ∀ y, Pp (qo (a y) (tt B k z y)) fun o => lam o y := by
  have hF : FunCls (Cu s) := cu_cls
  let p : Option J → Rn s → EV n := fun o y => match o with
    | none => lam none y
    | some i => lam none y - lam (some i) y
  obtain ⟨e, eF, e0, he⟩ := tt_small B hz z0 (p := p) (fun o => match o with
    | none => lc none
    | some i => (lc none).sub hF (lc (some i))) fun o y => match o with
    | none => (Q y).1
    | some i => by show 0 < (_ - _) ⬝ᵥ _; rw [sub_dotProduct]; exact sub_pos.2 ((Q y).2 i)
  exact ⟨e, eF, e0, fun k hk y o => match o with
    | none => fun u => ⟨he k hk none y u, fun o ho => match o with
      | none => absurd rfl ho
      | some i => by have := he k hk (some i) y u; change 0 < (_ - _) ⬝ᵥ _ at this; rw [sub_dotProduct] at this; exact sub_pos.1 this⟩
    | some i => fun u => P y i u⟩

theorem fit (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) {a : Rn s → ∀ j, U j → EV n} {z : Rn s → EV n} (hz : CV (Cu s) z) (z0 : ∀ y, z y ≠ 0) {lam : Option J → Rn s → EV n} (lc : ∀ o, CV (Cu s) (lam o)) (P : ∀ y i u, 0 < lam (some i) y ⬝ᵥ a y i u ∧ ∀ o, o ≠ some i → lam o y ⬝ᵥ a y i u < lam (some i) y ⬝ᵥ a y i u)
    (Q : ∀ y, 0 < lam none y ⬝ᵥ z y ∧ ∀ i, lam (some i) y ⬝ᵥ z y < lam none y ⬝ᵥ z y) (G : Good B a z) : ∃ d : Rn s → ℝ, Gd (Cu s) (fun y => qo (a y) (tt B d z y)) ∧ ∀ y, Pp (qo (a y) (tt B d z y)) fun o => lam o y := by
  have hF : FunCls (Cu s) := cu_cls
  obtain ⟨h, hh, h0, G⟩ := G
  obtain ⟨e, eF, e0, he⟩ := pp_small B hz z0 lc P Q
  have half : (fun y => h y * (2 : ℝ)⁻¹) ∈ Cu s := hF.mul _ hh _ (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (2⁻¹ : ℚ))))
  obtain ⟨d, dF, d0, hd⟩ := small_2 hF eF half e0 fun y => mul_pos (h0 y) (by norm_num)
  exact ⟨d, shrink LF B SL hz z0 hh dF d0 (fun y => by have := (hd y).2; have := h0 y; linarith) G, he d fun y => ⟨d0 y, (hd y).1⟩⟩

theorem move (EN : EnlargeN n) (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) {a : Rn s → ∀ j, U j → EV n} (ao : ∀ j, OneT (Cu s) fun y => a y j) {z z' : Rn s → EV n} (hz : CV (Cu s) z) (hz' : CV (Cu s) z') (z0 : ∀ y, z y ≠ 0) (z0' : ∀ y, z' y ≠ 0)
    {lam : Option J → Rn s → EV n} (lc : ∀ o, CV (Cu s) (lam o)) (P : ∀ y i u, 0 < lam (some i) y ⬝ᵥ a y i u ∧ ∀ o, o ≠ some i → lam o y ⬝ᵥ a y i u < lam (some i) y ⬝ᵥ a y i u)
    (Q : ∀ y, 0 < lam none y ⬝ᵥ z y ∧ ∀ i, lam (some i) y ⬝ᵥ z y < lam none y ⬝ᵥ z y) (Q' : ∀ y, 0 < lam none y ⬝ᵥ z' y ∧ ∀ i, lam (some i) y ⬝ᵥ z' y < lam none y ⬝ᵥ z' y) (G : Good B a z) : Good B a z' := by
  obtain ⟨d, G1, P1⟩ := fit LF B SL hz z0 lc P Q G
  obtain ⟨e, eF, e0, he⟩ := pp_small B hz' z0' lc P Q'
  exact ⟨e, eF, e0, step EN LF SL G1 (fun o => match o with
    | none => tt_oneT B hz' z0' eF e0
    | some i => ao i) lc P1 (he e fun y => ⟨e0 y, le_rfl⟩)⟩

theorem move_fan (EN : EnlargeN n) (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)} {g : Rn s → Finset W → EV n} (T : TFan (Cu s) v C) (Pg : PLf (Cu s) v C g) (Sg : SC v C g) {c : J → Finset W} (M : Mrk C c)
    {a : Rn s → ∀ j, U j → EV n} (L : ∀ j, Lst v (c j) fun y => a y j) {l : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (l j)) (lP : ∀ y, Pp (a y) fun j => l j y)
    {z z' : Rn s → EV n} (hz : CV (Cu s) z) (hz' : CV (Cu s) z') (z0 : ∀ y, z y ≠ 0) (z0' : ∀ y, z' y ≠ 0) (zn : ∀ y j, ¬ InS (v y) (c j) (z y)) (zn' : ∀ y j, ¬ InS (v y) (c j) (z' y))
    (H : ∀ y, ∃ A ∈ C, InS (v y) A (z y) ∧ InS (v y) A (z' y)) (G : Good B a z) : Good B a z' := by
  classical
  have hF : FunCls (Cu s) := cu_cls
  have C0 : C.Nonempty := by obtain ⟨A, hA, -⟩ := H ⟨fun _ => 0, trivial⟩; exact ⟨A, hA⟩
  let m : Rn s → EV n := fun y => wm C (fun _ => 1) (g y)
  have mc : CV (Cu s) m := wm_cv hF (ρ := fun _ _ => 1) (fun _ _ => cls_one hF) Pg.cv fun y => Finset.sum_pos (fun _ _ => one_pos) C0
  have one : ∃ A ∈ C, (0 : ℝ) < (fun _ : Finset W => (1 : ℝ)) A := by obtain ⟨A, hA⟩ := C0; exact ⟨A, hA, one_pos⟩
  have mle : ∀ y, ∀ B ∈ C, ∀ x, InS (v y) B x → m y ⬝ᵥ x ≤ g y B ⬝ᵥ x := fun y B hB x hx => wm_le (fun _ _ => zero_le_one) one fun D hD => le_max T Pg Sg y hB hD hx
  have mlt : ∀ y, ∀ B ∈ C, ∀ x, x ≠ 0 → InS (v y) B x → m y ⬝ᵥ x < g y B ⬝ᵥ x := fun y B hB x x0 hx => by
    obtain ⟨D, hD, hn⟩ := some_out T y x0
    have := lt_max T Pg Sg y hB hD hx hn
    rw [wm_dot, inv_mul_lt_iff₀ (Finset.sum_pos (fun _ _ => one_pos) C0), Finset.sum_mul]
    exact Finset.sum_lt_sum (fun A hA => by rw [one_mul, one_mul]; exact le_max T Pg Sg y hB hA hx) ⟨D, hD, by rw [one_mul, one_mul]; exact this⟩
  let Z : Bool → Rn s → EV n := fun b => if b then z else z'
  have Zc : ∀ b, CV (Cu s) (Z b) := fun b => by cases b; exacts [hz', hz]
  have Z0 : ∀ b y, Z b y ≠ 0 := fun b => by cases b; exacts [z0', z0]
  have Zn : ∀ b y j, ¬ InS (v y) (c j) (Z b y) := fun b => by cases b; exacts [zn', zn]
  let k : Option J × Bool → Rn s → EV n := fun i y => match i.1 with
    | none => m y
    | some j => g y (c j)
  have kc : ∀ i, CV (Cu s) (k i) := fun ⟨o, b⟩ => match o with
    | none => mc
    | some j => Pg.cv _ (M.1 j)
  let ρ : Rn s → Finset W → ℝ := fun y A => ∏ i : Option J × Bool, max (g y A ⬝ᵥ Z i.2 y - k i y ⬝ᵥ Z i.2 y) 0
  have ρc : ∀ A ∈ C, (fun y => ρ y A) ∈ Cu s := fun A hA => cu_prod univ fun i => cu_pp (cls_sub hF ((Pg.cv A hA).dot hF (Zc _)) ((kc i).dot hF (Zc _)))
  have ρ0 : ∀ y, ∀ A ∈ C, 0 ≤ ρ y A := fun y A _ => Finset.prod_nonneg fun i _ => le_max_right _ _
  have ρp : ∀ y A, 0 < ρ y A → ∀ i : Option J × Bool, k i y ⬝ᵥ Z i.2 y < g y A ⬝ᵥ Z i.2 y := fun y A h i => by
    by_contra q
    exact h.ne' (Finset.prod_eq_zero (mem_univ i) (max_eq_right (by linarith [not_lt.1 q])))
  have ρe : ∀ y, ∃ A ∈ C, 0 < ρ y A := fun y => by
    obtain ⟨A, hA, h1, h2⟩ := H y
    have hZ : ∀ b, InS (v y) A (Z b y) := fun b => by cases b; exacts [h2, h1]
    refine ⟨A, hA, Finset.prod_pos fun i _ => lt_max_of_lt_left (sub_pos.2 ?_)⟩
    obtain ⟨o, b⟩ := i
    cases o with
    | none => exact mlt y A hA _ (Z0 b y) (hZ b)
    | some j => exact lt_max T Pg Sg y hA (M.1 j) (hZ b) (Zn b y j)
  let θ : Rn s → EV n := fun y => wm C (ρ y) (g y)
  have θc : CV (Cu s) θ := wm_cv hF ρc Pg.cv fun y => by obtain ⟨A, hA, h⟩ := ρe y; exact Finset.sum_pos' (ρ0 y) ⟨A, hA, h⟩
  have θk : ∀ y (i : Option J × Bool), k i y ⬝ᵥ Z i.2 y < θ y ⬝ᵥ Z i.2 y := fun y i => wm_lt (ρ0 y) (ρe y) fun A _ h => ρp y A h i
  obtain ⟨κ, κF, κ0, hκ⟩ := small_F hF (ι := J × Bool) (a := fun i y => (θ y ⬝ᵥ Z i.2 y - g y (c i.1) ⬝ᵥ Z i.2 y) * 2⁻¹) (b := fun i y => l i.1 y ⬝ᵥ Z i.2 y)
    (fun i => hF.mul _ (cls_sub hF (θc.dot hF (Zc _)) ((Pg.cv _ (M.1 _)).dot hF (Zc _))) _ (hF.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) (2⁻¹ : ℚ))))) (fun i => (lc _).dot hF (Zc _))
    fun i y => mul_pos (sub_pos.2 (θk y (some i.1, i.2))) (by norm_num)
  let lam : Option J → Rn s → EV n := fun o y => match o with
    | none => θ y - m y
    | some j => g y (c j) - m y + κ y • l j y
  have ain : ∀ y j u, ∃ w ∈ c j, a y j u = v y w := fun y j u => by
    obtain ⟨e, e1, e2, e3⟩ := L j
    exact ⟨e u, e2 ▸ Finset.mem_image_of_mem _ (mem_univ _), (e3 y u).symm⟩
  have QQ : ∀ b y, 0 < lam none y ⬝ᵥ Z b y ∧ ∀ i, lam (some i) y ⬝ᵥ Z b y < lam none y ⬝ᵥ Z b y := fun b y => by
    refine ⟨?_, fun i => ?_⟩
    · show 0 < (_ - _) ⬝ᵥ _; rw [sub_dotProduct]; exact sub_pos.2 (θk y (none, b))
    · show (_ - _ + _) ⬝ᵥ _ < (_ - _) ⬝ᵥ _
      rw [add_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have h1 := hκ (i, b) y
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (l i y ⬝ᵥ Z b y)) (κ0 y).le
      have h3 : g y (c i) ⬝ᵥ Z b y < θ y ⬝ᵥ Z b y := θk y (some i, b)
      dsimp only at h1; linarith
  refine move EN LF B SL (fun j => lst_oneT T (M.1 j) (L j)) hz hz' z0 z0' (lam := lam) (fun o => match o with
    | none => θc.sub hF mc
    | some j => ((Pg.cv _ (M.1 j)).sub hF mc).add hF (CV.smul hF κF (lc j))) (fun y i u => ?_) (QQ true) (QQ false) G
  obtain ⟨w, hw, ew⟩ := ain y i u
  have hin : InS (v y) (c i) (a y i u) := ew ▸ InS.ray hw
  have h1 := mle y _ (M.1 i) _ hin
  have h2 := mul_pos (κ0 y) (lP y i u).1
  refine ⟨?_, fun o ho => ?_⟩
  · show 0 < (_ - _ + _) ⬝ᵥ _
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  · match o with
    | none =>
      show (_ - _) ⬝ᵥ _ < (_ - _ + _) ⬝ᵥ _
      rw [add_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have h3 : θ y ⬝ᵥ a y i u ≤ g y (c i) ⬝ᵥ a y i u := wm_le (ρ0 y) (ρe y) fun D hD => le_max T Pg Sg y (M.1 i) hD hin
      linarith
    | some j =>
      show (_ - _ + _) ⬝ᵥ _ < (_ - _ + _) ⬝ᵥ _
      rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have h3 := le_max T Pg Sg y (M.1 i) (M.1 j) hin
      have h4 := mul_lt_mul_of_pos_left ((lP y i u).2 j fun q => ho (congrArg some q)) (κ0 y)
      linarith

end

end PT4.Dg
