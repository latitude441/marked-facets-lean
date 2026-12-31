/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MoveLemma
public import Library.MarkedFacesEveryDim.UniformWeights
public import Library.MarkedFacesEveryDim.Enlarge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

Theorem R (7.2) for every n >= 3: over R^s each system with one table each and (P) is good.
Induction on the number of cells. `start`: in an unmarked cell A0 a small cone round the sum of its rays can be put in (leaf lemma, slab over R^s). `chain`: a is a good system of marked cells with (P), p is never 0 and never in a cell a_j; then a with a small cone round p is good. Take the weights G_w of `HatWN` for p, and b^i_w(y) = G_w(u_i(y) y) with functions u_0 = 0, .., u_m = 1 such that b^i and b^(i+1) differ by at most e/2 with e = 1/(2 N), N the number of rays. z_i = sum b^i_w v_w is not 0 and in no marked cell. At i = 0 the weights are constant in y, with support in one cell A0: `start` and one move. From i to i + 1 go over the weights max(b^i - e, 0): their support is in the supports of b^i and of b^(i+1), so `move_fan` applies two times. At the end z_m and p are in one cell for each y. `opt_step`: the first cells are good by induction; take p = the sum of the rays of the last cell; the forms lam_j show that p is in no other cell; then `step` changes the small cone to the last cell.

Notes on the statements. `RFreeN n` for n >= 3, from `MoveN n` (small cones) and `SlabRnN n` (slabs over R^s, proved for n >= 3). The proof itself uses n >= 2. Over R^s only: over a general S the statement needs the null-homotopy.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `rFreeN`: (7.2) for every n >= 3, from the small cones and the slabs over R^s
-/

/-! # Marked faces every dim: free system

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Dg

open PT4.Cb PT4.Cbf

section

variable {n : ℕ} [NeZero n] {s : Type} [Fintype s] {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)] {W : Type} [Fintype W] [DecidableEq W] {v : Rn s → W → EV n} {C : Finset (Finset W)} {g : Rn s → Finset W → EV n} {c : J → Finset W}

theorem out_of (T : TFan (Cu s) v C) (M : Mrk C c) {A : Finset W} (hA : A ∈ C) {y : Rn s} {b : W → ℝ} (b0 : ∀ w, 0 ≤ b w) (bA : ∀ w, b w ≠ 0 → w ∈ A) {w : W} (hw : b w ≠ 0) (um : ∀ j, w ∉ c j) :
    ∑ w, b w • v y w ≠ 0 ∧ ∀ j, ¬ InS (v y) (c j) (∑ w, b w • v y w) := by
  refine ⟨fun q => ?_, fun j h => um j (T.supp y hA (M.1 j) b0 bA h w hw)⟩
  obtain ⟨l, hl⟩ := T.pos y hA
  have t0 : ∀ w, 0 ≤ l ⬝ᵥ (b w • v y w) := fun w => by
    rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b w = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 w) (hl w (bA w k)).le
  have h := congrArg (fun x => l ⬝ᵥ x) q
  simp only [dotProduct_sum, dotProduct_zero] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => t0 w).1 h w (mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_ne_zero hw (hl w (bA w hw)).ne') this

theorem start (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) (T : TFan (Cu s) v C) (Pg : PLf (Cu s) v C g) (Sg : SC v C g) (M : Mrk C c) {a : Rn s → ∀ j, U j → EV n} (L : ∀ j, Lst v (c j) fun y => a y j) {A0 : Finset W} (hA : A0 ∈ C) (nm : ∀ j, c j ≠ A0)
    (z0 : ∀ y, ∑ w ∈ A0, v y w ≠ 0) : Good B a fun y => ∑ w ∈ A0, v y w := by
  classical
  have hF : FunCls (Cu s) := cu_cls
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell A0 hA
  have e1 : ∀ y, ∑ w ∈ A0, v y w = ∑ w : {w // w ∈ A0}, v y w.1 := fun y => (Finset.sum_coe_sort A0 fun w => v y w).symm
  have zc : CV (Cu s) fun y => ∑ w ∈ A0, v y w := by simp only [e1]; exact CV.sum hF H.xr
  have mz : ∀ f y, 0 < m y f ⬝ᵥ ∑ w ∈ A0, v y w := fun f y => by
    rw [e1, dotProduct_sum]
    obtain ⟨i, hi⟩ := (H.pol y).nz f
    exact Finset.sum_pos' (fun w _ => (H.pol y).nn f w) ⟨i, mem_univ i, hi⟩
  obtain ⟨e, eF, e0, he⟩ := tt_small B zc z0 (p := fun f y => m y f) H.lr mz
  have D : ∀ y u, Ins (fun w : {w // w ∈ A0} => v y w.1) (tt B e (fun y => ∑ w ∈ A0, v y w) y u) := fun y u => ins_forms (H.pol y) fun f => he e (fun y => ⟨e0 y, le_rfl⟩) f y u
  let h : Rn s → EV n := fun y => ∑ f, m y f
  have hc : CV (Cu s) h := CV.sum hF H.lr
  have h1 : ∀ y (w : {w // w ∈ A0}), 0 < h y ⬝ᵥ v y w.1 := fun y w => by
    have P := H.pol y
    show 0 < (∑ f, m y f) ⬝ᵥ _
    rw [sum_dotProduct]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun f _ => P.nn f w) fun q => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => P.nn f w).1 q.symm
    obtain ⟨b, b0, hb⟩ := P.comp (-v y w.1) fun f => by rw [dotProduct_neg, z f (mem_univ f), neg_zero]
    obtain ⟨l, hl⟩ := P.pos
    have k := congrArg (fun x => l ⬝ᵥ x) hb
    simp only [dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul] at k
    have := Finset.sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (b0 i) (hl i).le
    have := hl w; linarith
  have h2 : ∀ y u, 0 < h y ⬝ᵥ tt B e (fun y => ∑ w ∈ A0, v y w) y u := fun y u => D y u _ (fun q => by
    obtain ⟨w, hw⟩ := cell_ne T y hA
    have := h1 y ⟨w, hw⟩; rw [q, zero_dotProduct] at this; exact lt_irrefl _ this) fun w => (h1 y w).le
  have Do := tt_oneT B zc z0 eF e0
  obtain ⟨W', i1, i2, v', C', g', ι, A1, T', P', X', ι1, ι2, ι3, a1, a2, a3⟩ := LF (Rn s) (Cu s) hF W v C g A0 (Fin n) (fun y => tt B e (fun y => ∑ w ∈ A0, v y w) y) T Pg Sg hA
    ⟨⟨h, hc, h1, SL s _ _ _ _ h ⟨Φ, inferInstance, m, Z, H⟩ Do hc h1 h2⟩, D⟩
  have nl : ∀ j, Disjoint ((c j).image ι) A1 := fun j => Finset.disjoint_left.2 fun w hw h => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw; exact a2 u h
  have lift : ∀ i, Lst v' ((c i).image ι) fun y => a y i := fun i => by
    obtain ⟨e, e1, e2, e3⟩ := L i
    exact ⟨ι ∘ e, ι1.comp e1, by rw [← e2, Finset.image_image], fun y u => (ι2 y _).trans (e3 y u)⟩
  exact ⟨e, eF, e0, W', i1, i2, v', C', g', fun o => match o with
    | none => A1
    | some i => (c i).image ι, T', P', X', ⟨fun o => match o with
      | none => a1
      | some i => ι3 _ (M.1 i) (nm i), fun o o' ho => match o, o' with
        | none, none => absurd rfl ho
        | none, some i => (nl i).symm
        | some i, none => nl i
        | some i, some j => (Finset.disjoint_image ι1).2 (M.2 i j fun q => ho (congrArg some q))⟩, fun o => match o with
          | none => a3
          | some i => lift i⟩

def zz (v : Rn s → W → EV n) (γ : W → Rn s → ℝ) (y : Rn s) : EV n := ∑ w, γ w y • v y w

theorem zz_cv (T : TFan (Cu s) v C) {γ : W → Rn s → ℝ} (h : Wts C c γ) : CV (Cu s) (zz v γ) := by
  have hF : FunCls (Cu s) := cu_cls
  refine CV.sum hF fun w => ?_
  by_cases k : ∃ A ∈ C, w ∈ A
  · obtain ⟨A, hA, hw⟩ := k; exact CV.smul hF (h.g1 w) (T.xF hA hw)
  · have : (fun y => γ w y • v y w) = fun _ => 0 := funext fun y => by
      obtain ⟨A, hA, h5⟩ := h.g5 y
      have : γ w y = 0 := by by_contra q; exact k ⟨A, hA, h5 w q⟩
      rw [this, zero_smul]
    rw [this]; exact CV.zero hF

theorem zz_out (T : TFan (Cu s) v C) (M : Mrk C c) {γ : W → Rn s → ℝ} (h : Wts C c γ) (y : Rn s) : zz v γ y ≠ 0 ∧ ∀ j, ¬ InS (v y) (c j) (zz v γ y) := by
  obtain ⟨A, hA, h5⟩ := h.g5 y
  obtain ⟨w, hw⟩ := h.g4 y
  exact out_of T M hA (fun w => h.g2 w y) h5 hw (h.g3 w y hw)

theorem chain (EN : EnlargeN n) (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) (HW : HatWN n) (T : TFan (Cu s) v C) (Pg : PLf (Cu s) v C g) (Sg : SC v C g) (M : Mrk C c) (Q : CSi v C c) {a : Rn s → ∀ j, U j → EV n} (L : ∀ j, Lst v (c j) fun y => a y j)
    {l : J → Rn s → EV n} (lc : ∀ j, CV (Cu s) (l j)) (lP : ∀ y, Pp (a y) fun j => l j y) {p : Rn s → EV n} (pc : CV (Cu s) p) (p0 : ∀ y, p y ≠ 0) (pn : ∀ y j, ¬ InS (v y) (c j) (p y)) : Good B a p := by
  classical
  have hF : FunCls (Cu s) := cu_cls
  obtain ⟨G, G1, G2, G3, G4, G5⟩ := HW s W J v C c p T M Q pc p0 pn
  have MV := fun {z z' : Rn s → EV n} => move_fan (z := z) (z' := z') EN LF B SL T Pg Sg M L lc lP
  have Gne : ∀ y, ∃ w, G w y ≠ 0 := fun y => by
    by_contra q; push Not at q
    have := G3 y; simp only [q, Finset.sum_const_zero] at this; exact zero_ne_one this
  obtain ⟨w0, -⟩ := Gne ⟨fun _ => 0, trivial⟩
  have N0 : (0 : ℚ) < Fintype.card W := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w0⟩
  let η : ℚ := (2 * Fintype.card W)⁻¹
  have η0 : 0 < η := inv_pos.2 (by linarith)
  have ηN : (Fintype.card W : ℝ) * η = 2⁻¹ := by
    have : (Fintype.card W : ℚ) * η = 2⁻¹ := by simp only [η]; field_simp
    have := congrArg (fun q : ℚ => (q : ℝ)) this
    push_cast at this; exact this
  have η0' : (0 : ℝ) < η := by exact_mod_cast η0
  obtain ⟨m, u, u1, u2, u3, u4⟩ := steps G1 (fun w y => by
    rw [abs_of_nonneg (G2 w y), ← G3 y]; exact Finset.single_le_sum (fun w _ => G2 w y) (mem_univ w)) (ε := η / 4) (by linarith)
  let β : ℕ → W → Rn s → ℝ := fun i w y => G w (scl (u i) y)
  let μ : ℕ → W → Rn s → ℝ := fun i w y => max (β i w y - η) 0
  have βW : ∀ i, Wts C c (β i) := fun i => ⟨fun w => cu_scl (u1 i) (G1 w), fun w y => G2 _ _, fun w y => G4 w _, fun y => Gne _, fun y => by
    obtain ⟨A, hA, h⟩ := T.cov (scl (u i) y) (p (scl (u i) y)); exact ⟨A, hA, G5 _ A hA h⟩⟩
  have μβ : ∀ i w y, μ i w y ≠ 0 → (η : ℝ) < β i w y := fun i w y h => by
    by_contra q; exact h (max_eq_right (by linarith [not_lt.1 q]))
  have μW : ∀ i, Wts C c (μ i) := fun i => ⟨fun w => cu_pp (cls_sub hF ((βW i).g1 w) (hF.con _ (isAlgebraic_algebraMap (A := ℝ) η))), fun w y => le_max_right _ _, fun w y h => (βW i).g3 w y (η0'.trans (μβ i w y h)).ne', fun y => by
      by_contra q; push Not at q
      have h1 : ∀ w, β i w y ≤ η := fun w => by have := le_max_left (β i w y - η) 0; have h2 : max (β i w y - η) 0 = 0 := q w; linarith
      have h2 : (1 : ℝ) = ∑ w, β i w y := (G3 _).symm
      have h3 : ∑ w, β i w y ≤ ∑ _w : W, (η : ℝ) := Finset.sum_le_sum fun w _ => h1 w
      rw [Finset.sum_const, card_univ, nsmul_eq_mul, ηN] at h3
      norm_num at h3; linarith, fun y => by
      obtain ⟨A, hA, h⟩ := (βW i).g5 y; exact ⟨A, hA, fun w k => h w (η0'.trans (μβ i w y k)).ne'⟩⟩
  have mv : ∀ {γ γ' : W → Rn s → ℝ}, Wts C c γ → Wts C c γ' → (∀ y, ∃ A ∈ C, ∀ w, (γ w y ≠ 0 → w ∈ A) ∧ (γ' w y ≠ 0 → w ∈ A)) → Good B a (zz v γ) → Good B a (zz v γ') := fun {γ γ'} h h' k =>
    MV (zz_cv T h) (zz_cv T h') (fun y => (zz_out T M h y).1) (fun y => (zz_out T M h' y).1) (fun y => (zz_out T M h y).2) (fun y => (zz_out T M h' y).2) fun y => by
      obtain ⟨A, hA, hk⟩ := k y
      exact ⟨A, hA, ⟨fun w => γ w y, fun w => h.g2 w y, fun w => (hk w).1, rfl⟩, ⟨fun w => γ' w y, fun w => h'.g2 w y, fun w => (hk w).2, rfl⟩⟩
  have s0 : Good B a (zz v (β 0)) := by
    have e0 : ∀ y, scl (u 0) y = ⟨fun _ => 0, trivial⟩ := fun y => Subtype.ext (funext fun i => by show u 0 y * _ = 0; rw [u2, zero_mul])
    obtain ⟨A0, hA0, h0⟩ := T.cov ⟨fun _ => 0, trivial⟩ (p ⟨fun _ => 0, trivial⟩)
    have k0 : ∀ y w, β 0 w y ≠ 0 → w ∈ A0 := fun y w h => G5 _ A0 hA0 h0 w (by have h : G w (scl (u 0) y) ≠ 0 := h; rwa [e0] at h)
    obtain ⟨w1, hw1⟩ := (βW 0).g4 ⟨fun _ => 0, trivial⟩
    have um := (βW 0).g3 w1 _ hw1
    have hw1 := k0 _ w1 hw1
    have ea : ∀ y, ∑ w ∈ A0, v y w = ∑ w, (if w ∈ A0 then (1 : ℝ) else 0) • v y w := fun y => by simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, univ_inter]
    have oa : ∀ y, ∑ w ∈ A0, v y w ≠ 0 ∧ ∀ j, ¬ InS (v y) (c j) (∑ w ∈ A0, v y w) := fun y => by
      rw [ea]; exact out_of T M hA0 (fun w => by split_ifs <;> norm_num) (fun w h => by by_contra q; exact h (ite_eq_right q)) (w := w1) (by rw [ite_eq_left hw1]; exact one_ne_zero) um
    have ca : CV (Cu s) fun y => ∑ w ∈ A0, v y w := fun b => by
      have := cls_sum hF A0 (fun w y => v y w b) fun w hw => T.xF hA0 hw b
      simpa only [Finset.sum_apply] using this
    refine MV ca (zz_cv T (βW 0)) (fun y => (oa y).1) (fun y => (zz_out T M (βW 0) y).1) (fun y => (oa y).2) (fun y => (zz_out T M (βW 0) y).2) (fun y => ⟨A0, hA0, InS.sum _ fun w hw => InS.ray hw, ⟨fun w => β 0 w y, fun w => (βW 0).g2 w y, k0 y, rfl⟩⟩) ?_
    exact start LF B SL T Pg Sg M L hA0 (fun j q => um j (q ▸ hw1)) fun y => (oa y).1
  have sm : ∀ i ≤ m, Good B a (zz v (β i)) := fun i => by
    induction i with
    | zero => exact fun _ => s0
    | succ i ih =>
      intro hi
      refine mv (μW i) (βW (i + 1)) (fun y => ?_) (mv (βW i) (μW i) (fun y => ?_) (ih (Nat.le_of_succ_le hi)))
      · obtain ⟨A, hA, h⟩ := (βW (i + 1)).g5 y
        refine ⟨A, hA, fun w => ⟨fun k => h w fun q => ?_, h w⟩⟩
        have h1 := μβ i w y k
        have h2 := u4 i hi y
        have h3 := Finset.single_le_sum (f := fun e => |G e (scl (u (i + 1)) y) - G e (scl (u i) y)|) (fun e _ => abs_nonneg _) (mem_univ w)
        have h4 := neg_abs_le (G w (scl (u (i + 1)) y) - G w (scl (u i) y))
        have h5 : G w (scl (u (i + 1)) y) = 0 := q
        have h6 : (η : ℝ) < G w (scl (u i) y) := h1
        push_cast at h2
        linarith
      · obtain ⟨A, hA, h⟩ := (βW i).g5 y
        exact ⟨A, hA, fun w => ⟨h w, fun k => h w (η0'.trans (μβ i w y k)).ne'⟩⟩
  have e1 : ∀ y, scl (u m) y = y := fun y => Subtype.ext (funext fun i => by show u m y * _ = _; rw [u3, one_mul])
  refine MV (zz_cv T (βW m)) pc (fun y => (zz_out T M (βW m) y).1) p0 (fun y => (zz_out T M (βW m) y).2) pn (fun y => ?_) (sm m le_rfl)
  obtain ⟨A, hA, h⟩ := T.cov y (p y)
  exact ⟨A, hA, ⟨fun w => β m w y, fun w => (βW m).g2 w y, fun w k => G5 y A hA h w (by have k : G w (scl (u m) y) ≠ 0 := k; rwa [e1] at k), rfl⟩, h⟩

end

theorem opt_step {n : ℕ} [NeZero n] (EN : EnlargeN n) (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) (HW : HatWN n) {s : Type} [Fintype s] {J : Type} [Fintype J] {U : Option J → Type} [∀ j, Fintype (U j)] {q : Rn s → ∀ j, U j → EV n} {lam : Option J → Rn s → EV n}
    (o : ∀ j, OneT (Cu s) fun y => q y j) (lc : ∀ j, CV (Cu s) (lam j)) (P : ∀ y, Pp (q y) fun j => lam j y) (G : Gd (Cu s) fun y (j : J) => q y (some j)) : Gd (Cu s) q := by
  classical
  have hF : FunCls (Cu s) := cu_cls
  obtain ⟨W, _, _, v, C, g, c, T, Pg, Sg, M, L⟩ := G
  obtain ⟨W', _, _, v', C', π, ι, g', T', R', K', Q', P', S', -, -, -⟩ := PT4.Ca.derived (Rn s) (Cu s) hF n W J v C c g (fun _ => 1) T M Pg Sg (cls_one hF) fun _ => one_pos
  have y0 : Rn s := ⟨fun _ => 0, trivial⟩
  have L' : ∀ j, Lst v' ((c j).image ι) fun y => q y (some j) := fun j => by
    obtain ⟨e, e1, e2, e3⟩ := L j
    have me : ∀ u, e u ∈ c j := fun u => e2 ▸ Finset.mem_image_of_mem _ (mem_univ _)
    refine ⟨ι ∘ e, fun a b h => e1 ?_, by rw [← e2, Finset.image_image], fun y u => (K'.1 j y _ (me u)).trans (e3 y u)⟩
    refine T.inj y0 (M.1 j) (M.1 j) (me b) (me a) one_pos ?_
    rw [one_smul, ← K'.1 j y0 _ (me a), ← K'.1 j y0 _ (me b)]; exact congrArg (v' y0) h
  let p : Rn s → EV n := fun y => ∑ u, q y none u
  have pc : CV (Cu s) p := CV.sum hF fun u => oneT_xr (o none) u
  have ne : Nonempty (U none) := by
    obtain ⟨Φ, _, m, Z, H⟩ := o none
    by_contra k; rw [not_nonempty_iff] at k
    obtain ⟨b, -, hb⟩ := (H.pol y0).comp (fun _ => 1) fun f => by obtain ⟨i, -⟩ := (H.pol y0).nz f; exact isEmptyElim i
    have := congrFun hb 0; simp at this
  have Q : ∀ y, 0 < lam none y ⬝ᵥ p y ∧ ∀ i, lam (some i) y ⬝ᵥ p y < lam none y ⬝ᵥ p y := fun y => by
    simp only [p, dotProduct_sum]
    exact ⟨Finset.sum_pos (fun u _ => (P y none u).1) univ_nonempty, fun i => Finset.sum_lt_sum_of_nonempty univ_nonempty fun u _ => (P y none u).2 _ (Option.some_ne_none i)⟩
  have p0 : ∀ y, p y ≠ 0 := fun y k => by have := (Q y).1; rw [k, dotProduct_zero] at this; exact lt_irrefl _ this
  have pn : ∀ y j, ¬ InS (v' y) ((c j).image ι) (p y) := fun y j h => by
    obtain ⟨e, e1, e2, e3⟩ := L' j
    have := h.dot (q := lam (some j) y - lam none y) fun w hw => by
      rw [← e2] at hw; obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
      rw [e3, sub_dotProduct]; exact (sub_pos.2 ((P y (some j) u).2 none (Option.some_ne_none j).symm)).le
    rw [sub_dotProduct] at this; have := (Q y).2 j; linarith
  have Gp : Good B (fun y (j : J) => q y (some j)) p := chain EN LF B SL HW T' P' S' K'.2.1 Q' L' (l := fun j => lam (some j)) (fun j => lc _) (fun y j u => ⟨(P y (some j) u).1, fun i hi => (P y (some j) u).2 _ fun k => hi (Option.some.inj k)⟩) pc p0 pn
  obtain ⟨d, G1, P1⟩ := fit LF B SL pc p0 lc (fun y i u => P y (some i) u) Q Gp
  exact step EN LF SL G1 o lc P1 P

def RJ (n : ℕ) (s : Type) [Fintype s] (J : Type) : Prop := ∀ (U : J → Type) [∀ j, Fintype (U j)] (q : Rn s → ∀ j, U j → EV n) (lam : J → Rn s → EV n),
  (∀ j, OneT (Cu s) fun y => q y j) → (∀ j, CV (Cu s) (lam j)) → (∀ y, Pp (q y) fun j => lam j y) → Gd (Cu s) q

theorem rFree_hat {n : ℕ} [NeZero n] (EN : EnlargeN n) (LF : LeafFN n) (B : MoveN n) (SL : SlabRnN n) (HW : HatWN n) : RFreeN n := by
  intro s _ J _
  refine Fintype.induction_empty_option (P := fun J _ => RJ n s J) (fun α β _ e ih => ?_) ?_ (fun α _ ih => ?_) J
  · intro U _ q lam o lc P
    obtain ⟨W, i1, i2, v, C, g, c, T, Pg, Sg, M, L⟩ := ih (fun a => U (e a)) (fun y a => q y (e a)) (fun a => lam (e a)) (fun a => o _) (fun a => lc _) fun y a u => ⟨(P y (e a) u).1, fun i hi => (P y (e a) u).2 _ fun k => hi (e.injective k)⟩
    refine ⟨W, i1, i2, v, C, g, fun b => c (e.symm b), T, Pg, Sg, ⟨fun b => M.1 _, fun b b' h => M.2 _ _ fun k => h (e.symm.injective k)⟩, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    dsimp only; rw [e.symm_apply_apply]; exact L a
  · intro U _ q lam _ _ _; exact gd_empty cu_cls q
  · intro U _ q lam o lc P
    exact opt_step EN LF B SL HW o lc P (ih (fun a => U (some a)) (fun y a => q y (some a)) (fun a => lam (some a)) (fun a => o _) (fun a => lc _) fun y a u => ⟨(P y (some a) u).1, fun i hi => (P y (some a) u).2 _ fun k => hi (Option.some.inj k)⟩)

/-- (7.2) for every n >= 3, from the small cones and the slabs over R^s -/
theorem rFreeN {n : ℕ} (hn : 3 ≤ n) (B : MoveN n) (SL : SlabRnN n) : RFreeN n :=
  haveI : NeZero n := ⟨by omega⟩
  rFree_hat (enlargeN (by omega)) (leafFN (by omega)) B SL (hatWN n)

end PT4.Dg
