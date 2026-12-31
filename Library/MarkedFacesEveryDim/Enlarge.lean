/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Heights

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Enlargement (5.1), (5.2) for every n >= 2.
One point w (`grow1`): HEIGHTS gives a fan with a strictly convex f > 0 that is lam_j on the cell j; P = {f <= 1}. In the normal fan of P the lam_j are rays with h_P(lam_j) = 1. Refine it to a simplicial fan with a strictly convex g0. Put o = w / (lam_j0 . w), so o . lam_j0 = 1 and o . lam_j < 1 for the others. The cut lemma for h_P and o with a small error e gives a function h between max(h_P, o) and max(h_P, o) + e|x| with h(lam_j) = 1. The normal fan of the new polytope has the cells j enlarged: the forms that are > 0 on the old cell and on w stay > 0, inner points stay inner points, and p + c w is an inner point of the new cell j0 for p an inner point of the old one. Finitely many points w_r (`grow`): induction, with the forms lam_j and lam_j - lam_i in the list of the forms that stay > 0, so (P) is kept; the slabs are joined (2 <= n).

Notes on the statements. `EnlargeN n` for n >= 2. HEIGHTS is the theorem `heightsN`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `grow1`
* `grow`
* `enlarge`
* `enlargeN`
-/

/-! # Marked faces every dim: enlarge

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Cb PT4.Cg

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

theorem grow1 (cut : CutLemma) (hn : 2 ≤ n) (H : HeightsN n) [Nonempty S] (hF : FunCls F) {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)] {q : S → ∀ j, U j → EV n} {lam : J → S → EV n} (j0 : J) (w : S → EV n)
    {M : Type} [Fintype M] (μ : M → S → EV n) {B : Type} [Fintype B] (p pp : B → S → EV n) (γ : B → S → ℝ)
    (gd : Gd F q) (lF : ∀ j, CV F (lam j)) (pq : ∀ y, Pp (q y) fun j => lam j y) (wF : CV F w) (hw : ∀ y, 0 < lam j0 y ⬝ᵥ w y ∧ ∀ i, i ≠ j0 → lam i y ⬝ᵥ w y < lam j0 y ⬝ᵥ w y)
    (μF : ∀ a, CV F (μ a)) (pF : ∀ b, CV F (p b)) (ppF : ∀ b, CV F (pp b)) (γF : ∀ b, γ b ∈ F) (γ0 : ∀ b y, 0 ≤ γ b y) :
    ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV n), Gd F q' ∧ (∀ j, Slab F (lam j) (fun y => q y j) fun y => q' y j) ∧
      (∀ a j, (∀ y u, 0 < μ a y ⬝ᵥ q y j u) → (j = j0 → ∀ y, 0 < μ a y ⬝ᵥ w y) → ∀ y u, 0 < μ a y ⬝ᵥ q' y j u) ∧
      (∀ b j, j ≠ j0 → (∀ y, Ins (q y j) (p b y)) → ∀ y, Ins (q' y j) (p b y)) ∧
      ∀ b, (∀ y, Ins (q y j0) (pp b y)) → ∀ y, Ins (q' y j0) (pp b y + γ b y • w y) := by
  classical
  have ne := ‹Nonempty S›
  obtain ⟨W, _, _, v, C, f, c, T, P, G, K, L, -, fl, po⟩ := H S F hF J U q lam gd lF pq
  have hc : ∀ j, ∃ r, r ∈ c j := fun j => by
    obtain ⟨y0⟩ := ne
    by_contra k; push Not at k
    have := congrFun (T.ext y0 (K.1 j) (q := fun _ => 1) (q' := 0) fun w hw => absurd hw (k w)) ⟨0, by omega⟩
    simp at this
  obtain ⟨T1, P1, G1, d1⟩ := dual hF T P G po ⟨_, c j0, K.1 j0, (hc j0).choose_spec⟩
  let s := PT4.Cg.xx v C f
  have usc : ∀ j, ∀ r ∈ c j, Us C r := fun j r hr => ⟨_, K.1 j, hr⟩
  have hB : ∀ j, ∃ D ∈ dC C, c j ∈ D := fun j => by
    obtain ⟨r, hr⟩ := hc j
    exact ⟨_, mdC.2 ⟨r, usc j r hr, rfl⟩, mst.2 ⟨K.1 j, hr⟩⟩
  have s1 : ∀ y j, ∀ D ∈ dC C, c j ∈ D → s y D ⬝ᵥ lam j y = 1 := fun y j D hD h => by rw [← fl]; exact d1 y D hD _ h
  obtain ⟨W2, _, _, v2, C2, π2, _, g, T2, R2, -, Q2, Pg, Gg, -, -, -⟩ := PT4.Ca.derived S F hF n (Finset W) Empty f (dC C) (fun j => j.elim) s (fun _ => 1) T1 ⟨fun j => j.elim, fun j => j.elim⟩ P1 G1 (cls_one hF) fun _ => one_pos
  have nm2 : ∀ j, ∃ r', Us C2 r' ∧ ∃ t ∈ F, (∀ y, 0 < t y) ∧ ∀ y, v2 y r' = t y • lam j y := fun j => by
    obtain ⟨D, hD, h⟩ := hB j
    have := rname T1 P1 G1 T2 Pg Gg R2 hF hD h
    simpa only [fl] using this
  choose r2 ur2 t2 t2F t20 e2 using nm2
  have in2 : ∀ j, ∀ A ∈ C2, r2 j ∈ A → c j ∈ π2 A := fun j A hA h => by
    obtain ⟨y0⟩ := ne
    obtain ⟨D, hD, h'⟩ := hB j
    refine T1.mem_of y0 hD (R2 A hA).1 h' ?_
    have := ((R2 A hA).2 y0 _ h).smul (inv_pos.2 (t20 j y0)).le
    rwa [e2, smul_smul, inv_mul_cancel₀ (t20 j y0).ne', one_smul, ← fl] at this
  let ω : S → EV n := fun y => (lam j0 y ⬝ᵥ w y)⁻¹ • w y
  have ωF : CV F ω := CV.smul hF (hF.inv _ (CV.dot hF (lF j0) wF) fun y => (hw y).1.ne') wF
  have ω1 : ∀ y, lam j0 y ⬝ᵥ ω y = 1 := fun y => by simp only [ω]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (hw y).1.ne']
  have ω2 : ∀ y j, j ≠ j0 → lam j y ⬝ᵥ ω y < 1 := fun y j h => by
    simp only [ω]; rw [dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ (hw y).1, mul_one]; exact (hw y).2 j h
  let z := zp v C f ω
  have zF : ∀ i, CV F (z i) := by
    rintro (_ | r)
    exacts [ωF, uxF T P po hF r.2]
  have lz1 : ∀ j i, ac C c j0 j i → ∀ y, lam j y ⬝ᵥ z i y = 1 := by
    rintro j (_ | r) h y
    · have h : j = j0 := h
      rw [h]; exact ω1 y
    · rw [← fl]; exact ux1 P po y (K.1 j) h
  have lz2 : ∀ j i, ¬ ac C c j0 j i → ∀ y, lam j y ⬝ᵥ z i y < 1 := by
    rintro j (_ | r) h y
    · exact ω2 y j h
    · rw [← fl]; exact ux_lt T P G po y (K.1 j) r.2 h
  have qv : ∀ j, ∀ r ∈ c j, ∃ u, ∀ y, v y r = q y j u := fun j r hr => by
    obtain ⟨e, -, e2, e3⟩ := L j
    rw [← e2] at hr
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨u, fun y => e3 y u⟩
  let R1 : S → ℝ := fun y => 1 + ∑ A ∈ C, (1 + f y A ⬝ᵥ f y A)
  have R1F : R1 ∈ F := hF.add _ (cls_one hF) _ (cls_sum hF _ _ fun A hA => hF.add _ (cls_one hF) _ (CV.dot hF (P.cv A hA) (P.cv A hA)))
  have R11 : ∀ y, 1 ≤ R1 y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun A _ => by linarith [dot_nn (f y A)])
  obtain ⟨θ1, θ1F, θ10, hθ1⟩ := cls_abs1 hF (hF.mul _ (by simpa using cls_nat hF 2 : (fun _ : S => (2 : ℝ)) ∈ F) _ R1F)
  obtain ⟨θ2, θ2F, θ20, hθ2⟩ := comb hF (ι := M × J) (Θ := fun i y θ => (∀ y u, 0 < μ i.1 y ⬝ᵥ q y i.2 u) → (i.2 = j0 → ∀ y, 0 < μ i.1 y ⬝ᵥ w y) → ∀ u, 1 - θ * len (lam i.2 y) ≤ lam i.2 y ⬝ᵥ u → (∀ x, ∃ i, u ⬝ᵥ x ≤ z i y ⬝ᵥ x + 2 * θ * len x) → 0 < μ i.1 y ⬝ᵥ u) (by
    rintro ⟨a, j⟩
    by_cases k : (∀ y u, 0 < μ a y ⬝ᵥ q y j u) ∧ (j = j0 → ∀ y, 0 < μ a y ⬝ᵥ w y)
    · obtain ⟨θ, h1, h2, h3⟩ := pos_thr hF (act := ac C c j0 j) zF (lF j) (μF a) (lz1 j) (lz2 j) (by
        rintro (_ | r) h y
        · show 0 < μ a y ⬝ᵥ ω y
          simp only [ω]; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (hw y).1) (k.2 h y)
        · obtain ⟨u, hu⟩ := qv j r.1 h
          show 0 < μ a y ⬝ᵥ ux v C f y r.1
          rw [ux, dotProduct_smul, smul_eq_mul, hu]; exact mul_pos (inv_pos.2 (va_pos po y r.2)) (k.1 y u))
      exact ⟨θ, h1, h2, fun y θ a1 a2 _ _ u => h3 y θ u a1 a2⟩
    · exact ⟨_, cls_one hF, fun _ => one_pos, fun y θ _ _ k1 k2 => absurd ⟨k1, k2⟩ k⟩)
  have insq : ∀ j x y, Ins (q y j) x → Ins (fun r : {r // r ∈ c j} => v y r.1) x := fun j x y h m m0 hm => h m m0 fun u => by
    obtain ⟨e, -, e2, e3⟩ := L j
    have : 0 ≤ m ⬝ᵥ v y (e u) := hm ⟨e u, e2 ▸ Finset.mem_image_of_mem _ (mem_univ u)⟩
    rwa [e3] at this
  obtain ⟨θ3, θ3F, θ30, hθ3⟩ := comb hF (ι := B × J) (Θ := fun i y θ => (∀ y, Ins (q y i.2) (p i.1 y)) → ∀ m, m ≠ 0 → (∀ r ∈ c i.2, 0 ≤ (m + (θ * len m) • lam i.2 y) ⬝ᵥ v y r) → 0 < m ⬝ᵥ p i.1 y) (by
    rintro ⟨b, j⟩
    by_cases k : ∀ y, Ins (q y j) (p b y)
    · obtain ⟨Φ, _, l, Z, Q⟩ := T.cell _ (K.1 j)
      obtain ⟨θ, h1, h2, h3⟩ := ins_thr hF Q (lF j) (pF b) (CV.zero hF) (cls_zero hF) (fun _ => le_rfl) fun y => insq j _ y (k y)
      refine ⟨θ, h1, h2, fun y θ a1 a2 _ m m0 hm => ?_⟩
      have := h3 y θ m a1 a2 m0 (fun r => hm r.1 r.2) (by rw [dotProduct_zero])
      rwa [smul_zero, add_zero] at this
    · exact ⟨_, cls_one hF, fun _ => one_pos, fun y θ _ _ k1 => absurd k1 k⟩)
  obtain ⟨θ4, θ4F, θ40, hθ4⟩ := comb hF (ι := B) (Θ := fun b y θ => (∀ y, Ins (q y j0) (pp b y)) → ∀ m, m ≠ 0 → (∀ r ∈ c j0, 0 ≤ (m + (θ * len m) • lam j0 y) ⬝ᵥ v y r) → 0 ≤ (m + (θ * len m) • lam j0 y) ⬝ᵥ w y → 0 < m ⬝ᵥ (pp b y + γ b y • w y)) (by
    intro b
    by_cases k : ∀ y, Ins (q y j0) (pp b y)
    · obtain ⟨Φ, _, l, Z, Q⟩ := T.cell _ (K.1 j0)
      obtain ⟨θ, h1, h2, h3⟩ := ins_thr hF Q (lF j0) (ppF b) wF (γF b) (γ0 b) fun y => insq j0 _ y (k y)
      exact ⟨θ, h1, h2, fun y θ a1 a2 _ m m0 hm hm' => h3 y θ m a1 a2 m0 (fun r => hm r.1 r.2) hm'⟩
    · exact ⟨_, cls_one hF, fun _ => one_pos, fun y θ _ _ k1 => absurd k1 k⟩)
  obtain ⟨θ5, θ5F, θ50, hθ5⟩ := small_2 hF θ1F θ2F θ10 θ20
  obtain ⟨θ6, θ6F, θ60, hθ6⟩ := small_2 hF θ3F θ4F θ30 θ40
  obtain ⟨θ7, θ7F, θ70, hθ7⟩ := small_2 hF θ5F θ6F θ50 θ60
  let Kk : S → ℝ := fun y => 1 + ∑ A ∈ C2, (1 + g y A ⬝ᵥ g y A)
  have KkF : Kk ∈ F := hF.add _ (cls_one hF) _ (cls_sum hF _ _ fun A hA => hF.add _ (cls_one hF) _ (CV.dot hF (Pg.cv A hA) (Pg.cv A hA)))
  have Kk1 : ∀ y, 1 ≤ Kk y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun A _ => by linarith [dot_nn (g y A)])
  have Kkg : ∀ y, ∀ A ∈ C2, 1 + (1 + g y A ⬝ᵥ g y A) ≤ Kk y := fun y A hA => by
    have := Finset.single_le_sum (f := fun A => 1 + g y A ⬝ᵥ g y A) (fun A _ => by linarith [dot_nn (g y A)]) hA
    show _ ≤ 1 + _; linarith
  obtain ⟨cc, ccF, cc0, hcc⟩ := small_2 hF (hF.mul _ θ7F _ (hF.inv _ KkF fun y => by have := Kk1 y; positivity)) (cls_one hF) (fun y => mul_pos (θ70 y) (inv_pos.2 (by have := Kk1 y; linarith))) fun _ => one_pos
  have ccK : ∀ y, cc y * Kk y ≤ θ7 y := fun y => by
    have k : 0 < Kk y := by have := Kk1 y; linarith
    have := mul_le_mul_of_nonneg_right (hcc y).1 k.le
    rwa [inv_mul_cancel_right₀ k.ne'] at this
  have c3 : (fun _ : S => (3 : ℝ)⁻¹) ∈ F := hF.inv _ (by simpa using cls_nat hF 3) fun _ => by norm_num
  let e : S → ℝ := fun y => cc y * 3⁻¹
  have eF : e ∈ F := hF.mul _ ccF _ c3
  have e0 : ∀ y, 0 < e y := fun y => mul_pos (cc0 y) (by norm_num)
  have e13 : ∀ y, e y = cc y * 3⁻¹ := fun _ => rfl
  have ee : ∀ y, e y ≤ cc y := fun y => by have := cc0 y; rw [e13]; linarith
  let f0 : S → Finset W2 → EV n := fun y A => s y (π2 A)
  have Pf0 : PLf F v2 C2 f0 := R2.res T1 P1
  let l0 : S → Finset W2 → EV n := fun y _ => ω y
  have Pl : PLf F v2 C2 l0 := ⟨fun _ _ => ωF, fun _ _ _ _ _ _ _ _ => rfl⟩
  let lm : S → W2 → ℝ := fun y a => (l0 y (ce C2 a) - f0 y (ce C2 a)) ⬝ᵥ v2 y a
  let τ : W2 → Cl := fun a => if a = r2 j0 then .zero else if ∃ j, a = r2 j then .neg else .any
  have V : Vl v2 C2 (fun y A => l0 y A - f0 y A) lm := fun y A hA a ha =>
    (PLf.sub hF Pl Pf0).ag y A hA _ (ce_s ⟨A, hA, ha⟩).1 a ha (ce_s ⟨A, hA, ha⟩).2
  have lv : ∀ y j, lm y (r2 j) = t2 j y * (lam j y ⬝ᵥ ω y - 1) := fun y j => by
    have u := ce_s (ur2 j)
    simp only [lm, l0, f0]
    rw [e2, dotProduct_smul, sub_dotProduct, s1 y j _ (R2 _ u.1).1 (in2 j _ u.1 u.2), smul_eq_mul, dotProduct_comm]
  have τn : ∀ j, τ (r2 j) ≠ .any := fun j => by
    simp only [τ]; split_ifs with h1 h2
    · simp
    · simp
    · exact absurd ⟨j, rfl⟩ h2
  have kl : Kl τ lm := fun a => by
    by_cases h1 : a = r2 j0
    · have : τ a = .zero := ite_eq_left h1
      rw [this]; intro y; rw [h1, lv, ω1, sub_self, mul_zero]
    · by_cases h2 : ∃ j, a = r2 j
      · have : τ a = .neg := (ite_eq_right h1).trans (ite_eq_left h2)
        rw [this]; intro y
        obtain ⟨j, rfl⟩ := h2
        rw [lv]; exact mul_neg_of_pos_of_neg (t20 j y) (by have := ω2 y j (fun q => h1 (by rw [q])); linarith)
      · have : τ a = .any := (ite_eq_right h1).trans (ite_eq_right h2)
        rw [this]; trivial
  obtain ⟨W3, _, _, v3, C3, π3, _, g', h, T3, R3, -, -, Pg', Gg', Ph, -, b1, b2, a1, -, a3, -, b3, b4⟩ := cut S F hF n W2 Empty v2 C2 _ f0 l0 g lm τ e T2 ⟨fun j => j.elim, fun j => j.elim⟩ Q2 Pf0 Pl Pg Gg V kl (fun j => j.elim) eF e0
  let p3 : S → Finset W3 → EV n := fun y A => h y A + cc y • g' y A
  have P3 : PLf F v3 C3 p3 := PLf.add hF Ph (PLf.smul hF ccF Pg')
  have R := R2.trans R3
  have inD : ∀ A ∈ C3, π2 (π3 A) ∈ dC C := fun A hA => (R A hA).1
  have G3 : SC v3 C3 p3 := fun y A A' hW a ha ha' => by
    have e5 : Jp (p3 y) A A' (v3 y a) = Jp (h y) A A' (v3 y a) + cc y * Jp (g' y) A A' (v3 y a) := by
      simp only [Jp_eq, p3, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [e5]
    by_cases k : π3 A = π3 A'
    · exact add_pos_of_nonneg_of_pos (b4 y A A' hW k a ha) (mul_pos (cc0 y) (Gg' y A A' hW a ha ha'))
    · obtain ⟨t, ht, hb⟩ := b3 y A A' hW k
      have h1 := hb a ha
      have h2 := b2 y A A' hW k a ha
      have h3 := R3.pos T2 T3 Pg Gg hW k ha ha'
      have h4 : Jp (l0 y) (π3 A) (π3 A') (v3 y a) = 0 := by rw [Jp_eq, sub_self]
      have h5 : 0 ≤ Jp (f0 y) (π3 A) (π3 A') (v3 y a) := by
        rw [Jp_eq, sub_nonneg]; exact le_max T1 P1 G1 y (inD A' hW.2.1) (inD A hW.1) ((R A' hW.2.1).2 y a ha)
      have h6 := mul_nonneg (show 0 ≤ (1 - t) / 2 by have := (abs_le.1 ht).2; linarith) h5
      have h7 := mul_le_mul_of_nonneg_left h2 (cc0 y).le
      have h8 := mul_pos (cc0 y) h3
      rw [h4, mul_zero, add_zero, e13] at h1
      linarith
  have gu : ∀ y, ∀ A ∈ C3, ∀ x, g' y A ⬝ᵥ x ≤ Kk y * len x := fun y A hA x => by
    obtain ⟨D, hD, k⟩ := T3.cov y x
    have h1 := le_max T3 Pg' Gg' y hD hA k
    have h2 := (abs_le.1 (b1 y D hD x k)).2
    have h3 := (abs_le.1 (dot_len (g y (π3 D)) x)).2
    have h4 := mul_le_mul_of_nonneg_right (Kkg y _ (R3 D hD).1) (len_nn x)
    have h5 := mul_le_mul_of_nonneg_right ((ee y).trans (hcc y).2) (len_nn x)
    linarith
  have gb : ∀ y, ∀ A ∈ C3, ∀ x, |g' y A ⬝ᵥ x| ≤ Kk y * len x := fun y A hA x => abs_le.2 ⟨by
    have := gu y A hA (-x)
    rw [len_neg, dotProduct_neg] at this; linarith, gu y A hA x⟩
  let θ : S → ℝ := fun y => cc y * Kk y
  have θ0 : ∀ y, 0 ≤ θ y := fun y => mul_nonneg (cc0 y).le (by have := Kk1 y; linarith)
  have cθ : ∀ y, cc y ≤ θ y := fun y => le_mul_of_one_le_right (cc0 y).le (Kk1 y)
  have gθ : ∀ y, ∀ A ∈ C3, ∀ x, |cc y * (g' y A ⬝ᵥ x)| ≤ θ y * len x := fun y A hA x => by
    rw [abs_mul, abs_of_pos (cc0 y), mul_assoc]; exact mul_le_mul_of_nonneg_left (gb y A hA x) (cc0 y).le
  have p3d : ∀ y A x, p3 y A ⬝ᵥ x = h y A ⬝ᵥ x + cc y * (g' y A ⬝ᵥ x) := fun y A x => by
    simp only [p3, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hs : ∀ y, ∀ A ∈ C3, ∀ x, InS (v3 y) A x → s y (π2 (π3 A)) ⬝ᵥ x ≤ h y A ⬝ᵥ x := fun y A hA x k => (le_max_left _ _).trans (a1 y A hA x k).1
  have hl : ∀ y, ∀ A ∈ C3, ∀ x, InS (v3 y) A x → ∀ i, z i y ⬝ᵥ x ≤ h y A ⬝ᵥ x := by
    rintro y A hA x k (_ | r)
    · exact (le_max_right _ _).trans (a1 y A hA x k).1
    · refine le_trans ?_ (hs y A hA x k)
      have := le_max T1 P1 G1 y (inD A hA) (mdC.2 ⟨r.1, r.2, rfl⟩) (R.up hA k)
      rwa [xx_st T P G y r.2] at this
  have hu : ∀ y, ∀ A ∈ C3, ∀ x, InS (v3 y) A x → ∃ i, h y A ⬝ᵥ x ≤ z i y ⬝ᵥ x + e y * len x := fun y A hA x k => by
    have k1 := (a1 y A hA x k).2
    rcases le_total (f0 y (π3 A) ⬝ᵥ x) (l0 y (π3 A) ⬝ᵥ x) with q | q
    · rw [max_eq_right q] at k1; exact ⟨none, k1⟩
    · rw [max_eq_left q] at k1
      obtain ⟨r, u, hr⟩ := mdC.1 (inD A hA)
      refine ⟨some ⟨r, u⟩, k1.trans (le_of_eq ?_)⟩
      show s y (π2 (π3 A)) ⬝ᵥ x + _ = ux v C f y r ⬝ᵥ x + _
      rw [← hr, show s y (st C r) = ux v C f y r from xx_st T P G y u]
  have nm3 : ∀ j, ∃ r', Us C3 r' ∧ ∃ t ∈ F, (∀ y, 0 < t y) ∧ ∀ y, v3 y r' = t y • lam j y := fun j => by
    obtain ⟨D, hD, h⟩ := hB j
    have := rname T1 P1 G1 T3 P3 G3 R hF hD h
    simpa only [fl] using this
  choose r3 ur3 t3 t3F t30 e3 using nm3
  have lr : ∀ y j, lam j y = (t3 j y)⁻¹ • v3 y (r3 j) := fun y j => by rw [e3, smul_smul, inv_mul_cancel₀ (t30 j y).ne', one_smul]
  have in3 : ∀ j, ∀ A ∈ C3, r3 j ∈ A → c j ∈ π2 (π3 A) := fun j A hA h => by
    obtain ⟨y0⟩ := ne
    obtain ⟨D, hD, h'⟩ := hB j
    refine T1.mem_of y0 hD (inD A hA) h' ?_
    rw [fl, lr]; exact ((R A hA).2 y0 _ h).smul (inv_pos.2 (t30 j y0)).le
  have ωl : ∀ y j, lam j y ⬝ᵥ ω y ≤ 1 := fun y j => by
    by_cases q : j = j0
    · rw [q, ω1]
    · exact (ω2 y j q).le
  have h1 : ∀ y j, ∀ A ∈ C3, r3 j ∈ A → h y A ⬝ᵥ lam j y = 1 := fun y j A hA hr => by
    have k1 : InS (v3 y) A (v2 y (r2 j)) := by rw [e2, lr]; exact ((InS.ray hr).smul (inv_pos.2 (t30 j y)).le).smul (t20 j y).le
    have k2 : r2 j ∈ π3 A := T2.mem_of y (ce_s (ur2 j)).1 (R3 A hA).1 (ce_s (ur2 j)).2 (R3.up hA k1)
    have k3 := a3 y A hA (r2 j) k2 (τn j) k1
    simp only [f0, l0] at k3
    rw [e2, dotProduct_smul, dotProduct_smul, dotProduct_smul, s1 y j _ (inD A hA) (in3 j A hA hr), smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, dotProduct_comm (ω y), max_eq_left (mul_le_of_le_one_right (t20 j y).le (ωl y j))] at k3
    exact mul_left_cancel₀ (t20 j y).ne' (k3.trans (mul_one _).symm)
  have θ7' : ∀ y, θ y ≤ θ7 y := ccK
  have pl : ∀ y j, ∀ A ∈ C3, r3 j ∈ A → 1 - θ y * len (lam j y) ≤ lam j y ⬝ᵥ p3 y A := fun y j A hA hr => by
    have := (abs_le.1 (gθ y A hA (lam j y))).1
    rw [dotProduct_comm, p3d, h1 y j A hA hr]; linarith
  have k1 : ∀ y, ∀ D ∈ dC C, ∀ x, InS (f y) D x → len x ≤ R1 y * (s y D ⬝ᵥ x) := by
    rintro y D hD x ⟨b, b0, bD, rfl⟩
    refine (len_sum b0 _).trans ?_
    rw [dotProduct_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun A _ => ?_
    by_cases k : b A = 0
    · rw [k, zero_mul, zero_smul, dotProduct_zero, mul_zero]
    · have hA : A ∈ C := by obtain ⟨r, -, rfl⟩ := mdC.1 hD; exact (mst.1 (bD A k)).1
      rw [dotProduct_smul, d1 y D hD A (bD A k), smul_eq_mul, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (b0 A)
      have := Finset.single_le_sum (f := fun A => 1 + f y A ⬝ᵥ f y A) (fun A _ => by linarith [dot_nn (f y A)]) hA
      show _ ≤ 1 + _; linarith
  have po3 : ∀ y, ∀ A ∈ C3, ∀ a ∈ A, 0 < p3 y A ⬝ᵥ v3 y a := fun y A hA a ha => by
    have q1 := k1 y _ (inD A hA) _ ((R A hA).2 y a ha)
    have q2 := len_pos (ray_ne T3 y hA ha)
    have q3 := hs y A hA _ (InS.ray ha)
    have q4 := (abs_le.1 (gθ y A hA (v3 y a))).1
    have q5 := hθ1 y
    have r0 := R11 y
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * R1 y)] at q5
    have q6 : θ y * (2 * R1 y) ≤ 1 := (mul_le_mul_of_nonneg_right ((θ7' y).trans ((hθ7 y).1.trans (hθ5 y).1)) (by linarith)).trans q5
    have q7 := mul_le_mul_of_nonneg_right q6 q2.le
    have q8 : R1 y * (s y (π2 (π3 A)) ⬝ᵥ v3 y a - θ y * len (v3 y a)) ≤ R1 y * (p3 y A ⬝ᵥ v3 y a) := mul_le_mul_of_nonneg_left (by rw [p3d]; linarith) (by linarith)
    exact pos_of_mul_pos_right (show 0 < R1 y * (p3 y A ⬝ᵥ v3 y a) by nlinarith) (by linarith)
  have E1 : ∀ y j m, (∀ A ∈ C3, r3 j ∈ A → 0 ≤ m ⬝ᵥ p3 y A) → ∀ i, ac C c j0 j i → -(θ y * len m) ≤ m ⬝ᵥ z i y := fun y j m hm i hi => by
    obtain ⟨A, hA, hr⟩ := ur3 j
    obtain ⟨N, N0, D, hD, rD, k⟩ := near T3 P3 G3 y hA hr (-m)
    have q1 := hl y D hD _ k i
    rw [e3, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_neg, dotProduct_neg, h1 y j D hD rD, dotProduct_comm (z i y) (lam j y), lz1 j i hi y] at q1
    have q2 := hm D hD rD
    rw [dotProduct_comm, p3d] at q2
    have q3 := (abs_le.1 (gθ y D hD m)).2
    rw [dotProduct_comm m]; linarith
  have cr : ∀ y j m, (∀ i, ac C c j0 j i → -(θ y * len m) ≤ m ⬝ᵥ z i y) → ∀ r ∈ c j, 0 ≤ (m + (θ y * len m) • lam j y) ⬝ᵥ v y r := fun y j m hm r hr => by
    have u := usc j r hr
    have q1 := hm (some ⟨r, u⟩) hr
    have q2 := lz1 j (some ⟨r, u⟩) hr y
    have q1 : -(θ y * len m) ≤ m ⬝ᵥ ux v C f y r := q1
    have q2 : lam j y ⬝ᵥ ux v C f y r = 1 := q2
    rw [v_ux po y u, dotProduct_smul, add_dotProduct, smul_dotProduct, q2, smul_eq_mul, smul_eq_mul]
    exact mul_nonneg (va_pos po y u).le (by linarith)
  obtain ⟨T4, P4, G4, -⟩ := dual hF T3 P3 G3 po3 ⟨_, ur3 j0⟩
  refine ⟨fun j => {A // A ∈ C3 ∧ r3 j ∈ A}, fun j => inferInstance, fun y j A => p3 y A.1, ⟨Finset W3, inferInstance, inferInstance, p3, dC C3, PT4.Cg.xx v3 C3 p3, fun j => st C3 (r3 j), T4, P4, G4,
    ⟨fun j => mdC.2 ⟨_, ur3 j, rfl⟩, fun i j hij => Finset.disjoint_left.2 fun A h h' => ?_⟩, fun j => ⟨Subtype.val, Subtype.val_injective, by ext A; simp [mst], fun _ _ => rfl⟩⟩, fun j => ?_, fun a j k1 k2 y A => ?_, fun b j _ k y m m0 hm => ?_, fun b k y m m0 hm => ?_⟩
  · have a := in3 i A (mst.1 h).1 (mst.1 h).2
    have a' := in3 j A (mst.1 h').1 (mst.1 h').2
    obtain ⟨r, u, hr⟩ := mdC.1 (inD A (mst.1 h).1)
    rw [← hr] at a a'
    exact Finset.disjoint_left.1 (K.2 i j hij) (mst.1 a).2 (mst.1 a').2
  · obtain ⟨D, hD, hj⟩ := hB j
    have u := ce_s (ur3 j)
    have e3' : ∀ y, v3 y (r3 j) = t3 j y • f y (c j) := fun y => by rw [fl, e3]
    have kk : ∀ y, ∀ A ∈ C3, r3 j ∈ A → p3 y A ⬝ᵥ f y (c j) = p3 y (ce C3 (r3 j)) ⬝ᵥ f y (c j) := fun y A hA hr => by
      have := P3.ag y A hA _ u.1 _ hr u.2
      rw [e3', dotProduct_smul, dotProduct_smul] at this
      exact mul_left_cancel₀ (t30 j y).ne' this
    have k0 : ∀ y, 0 < p3 y (ce C3 (r3 j)) ⬝ᵥ f y (c j) := fun y => by
      have := po3 y _ u.1 _ u.2
      rw [e3', dotProduct_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_right this (t30 j y).le
    have sl := slab_rf T1 P1 G1 T3 P3 G3 R hF hD hj (ur3 j) (t30 j) e3' (fun y A hA h => d1 y A hA _ h) (k := fun y => p3 y (ce C3 (r3 j)) ⬝ᵥ f y (c j)) (CV.dot hF (P3.cv _ u.1) (P.cv _ (K.1 j))) k0 kk
    have el : (fun y => f y (c j)) = lam j := funext fun y => fl y j
    rw [el] at sl
    obtain ⟨e, ei, e4, e5⟩ := L j
    have me : ∀ u, e u ∈ c j := fun u => e4 ▸ Finset.mem_image_of_mem _ (mem_univ u)
    let σ : U j ≃ {A // A ∈ dC C ∧ c j ∈ A} := Equiv.ofBijective (fun u => ⟨st C (e u), mdC.2 ⟨_, usc j _ (me u), rfl⟩, mst.2 ⟨K.1 j, me u⟩⟩) ⟨fun u u' h => by
      obtain ⟨y0⟩ := ne
      exact ei (st_inj T P G y0 (usc j _ (me u)) (congrArg Subtype.val h)), fun ⟨A, hA, hA'⟩ => by
      obtain ⟨r, _, rfl⟩ := mdC.1 hA
      have := (mst.1 hA').2
      rw [← e4] at this
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨u, rfl⟩⟩
    exact ((sl.symm hF (lF j)).rel hF σ (k := fun y u => va v C f y (e u)) (fun u => vaF T P hF (usc j _ (me u))) (fun y u => va_pos po y (usc j _ (me u))) fun y u => by
      show q y j u = va v C f y (e u) • PT4.Cg.xx v C f y (st C (e u))
      rw [xx_st T P G y (usc j _ (me u))]; exact (e5 y u).symm.trans (v_ux po y (usc j _ (me u)))).symm hF (lF j)
  · refine hθ2 (a, j) y (θ y) (θ0 y) ((θ7' y).trans ((hθ7 y).1.trans (hθ5 y).2)) k1 k2 (p3 y A.1) (pl y j A.1 A.2.1 A.2.2) fun x => ?_
    obtain ⟨D, hD, k⟩ := T3.cov y x
    obtain ⟨i, hi⟩ := hu y D hD x k
    have q1 := le_max T3 P3 G3 y hD A.2.1 k
    rw [p3d y D] at q1
    have q2 := (abs_le.1 (gθ y D hD x)).2
    have q3 := mul_le_mul_of_nonneg_right ((ee y).trans (cθ y)) (len_nn x)
    exact ⟨i, by linarith⟩
  · exact hθ3 (b, j) y (θ y) (θ0 y) ((θ7' y).trans ((hθ7 y).2.trans (hθ6 y).1)) k m m0 (cr y j m (E1 y j m fun A hA hr => hm ⟨A, hA, hr⟩))
  · have q := E1 y j0 m fun A hA hr => hm ⟨A, hA, hr⟩
    refine hθ4 b y (θ y) (θ0 y) ((θ7' y).trans ((hθ7 y).2.trans (hθ6 y).2)) k m m0 (cr y j0 m q) ?_
    have q1 : -(θ y * len m) ≤ m ⬝ᵥ ω y := q none rfl
    have q2 := (hw y).1
    have q3 : w y = (lam j0 y ⬝ᵥ w y) • ω y := by simp only [ω]; rw [smul_smul, mul_inv_cancel₀ q2.ne', one_smul]
    rw [q3, dotProduct_smul, add_dotProduct, smul_dotProduct, ω1, smul_eq_mul, smul_eq_mul]
    exact mul_nonneg q2.le (by linarith)

theorem grow (cut : CutLemma) (hn : 2 ≤ n) (H : HeightsN n) [Nonempty S] (hF : FunCls F) {J : Type} [Fintype J] {lam : J → S → EV n} (j0 : J) {R : Type} [Fintype R] (w : S → R → EV n)
    {M : Type} [Fintype M] (μ : M → S → EV n) {B : Type} [Fintype B] (p : B → S → EV n) (γ : B → S → R → ℝ)
    (lF : ∀ j, CV F (lam j)) (wF : ∀ r, CV F fun y => w y r) (hw : ∀ y r, 0 < lam j0 y ⬝ᵥ w y r ∧ ∀ i, i ≠ j0 → lam i y ⬝ᵥ w y r < lam j0 y ⬝ᵥ w y r)
    (μF : ∀ a, CV F (μ a)) (pF : ∀ b, CV F (p b)) (γF : ∀ b r, (fun y => γ b y r) ∈ F) (γ0 : ∀ b y r, 0 ≤ γ b y r) (I : Finset R) :
    ∀ (U : J → Type) [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (pp : B → S → EV n), Gd F q → (∀ y, Pp (q y) fun j => lam j y) → (∀ b, CV F (pp b)) →
    ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV n), Gd F q' ∧ (∀ j, Slab F (lam j) (fun y => q y j) fun y => q' y j) ∧
      (∀ a j, (∀ y u, 0 < μ a y ⬝ᵥ q y j u) → (j = j0 → ∀ y r, 0 < μ a y ⬝ᵥ w y r) → ∀ y u, 0 < μ a y ⬝ᵥ q' y j u) ∧
      (∀ b j, j ≠ j0 → (∀ y, Ins (q y j) (p b y)) → ∀ y, Ins (q' y j) (p b y)) ∧
      ∀ b, (∀ y, Ins (q y j0) (pp b y)) → ∀ y, Ins (q' y j0) (pp b y + ∑ r ∈ I, γ b y r • w y r) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro U _ q pp gd pq ppF
    obtain ⟨u0⟩ : Nonempty (U j0) := by
      obtain ⟨W, _, _, v, C, g, c, T, -, -, K, L⟩ := gd
      obtain ⟨y0⟩ := ‹Nonempty S›
      obtain ⟨e, -, e4, -⟩ := L j0
      by_contra k; rw [not_nonempty_iff] at k
      have := congrFun (T.ext y0 (K.1 j0) (q := fun _ => 1) (q' := 0) fun w hw => by
        rw [← e4] at hw; obtain ⟨u, -, -⟩ := Finset.mem_image.1 hw; exact k.elim u) ⟨0, by omega⟩
      simp at this
    have qF : ∀ u, CV F fun y => q y j0 u := fun u => by
      obtain ⟨W, _, _, v, C, g, c, T, -, -, K, L⟩ := gd
      obtain ⟨e, -, e4, e5⟩ := L j0
      have := T.xF (K.1 j0) (e4 ▸ Finset.mem_image_of_mem e (mem_univ u))
      simpa only [e5] using this
    obtain ⟨U', i', q', h1, h2, h3, h4, h5⟩ := grow1 cut hn H hF j0 (fun y => q y j0 u0) μ p pp (fun _ _ => 0) gd lF pq (qF u0) (fun y => pq y j0 u0) μF pF ppF (fun _ => cls_zero hF) fun _ _ => le_rfl
    exact ⟨U', i', q', h1, h2, fun a j k1 _ => h3 a j k1 fun e y => e ▸ k1 y (e ▸ u0), h4, fun b k y => by
      have := h5 b k y
      rwa [zero_smul] at this⟩
  | insert i I hi ih =>
    intro U _ q pp gd pq ppF
    obtain ⟨U1, i1, q1, g1, g2, g3, g4, g5⟩ := grow1 cut hn H hF j0 (fun y => w y i) (M := M ⊕ J ⊕ J × J) (Sum.elim μ (Sum.elim lam fun k y => lam k.1 y - lam k.2 y)) p pp (fun b y => γ b y i) gd lF pq (wF i) (fun y => hw y i)
      (by rintro (a | j | k); exacts [μF a, lF j, CV.sub hF (lF _) (lF _)]) pF ppF (fun b => γF b i) fun b y => γ0 b y i
    have pq1 : ∀ y, Pp (q1 y) fun j => lam j y := fun y j u => ⟨g3 (.inr (.inl j)) j (fun y u => (pq y j u).1) (fun e y => e ▸ (hw y i).1) y u, fun k hk => by
      have := g3 (.inr (.inr (j, k))) j (fun y u => by
        show 0 < (lam j y - lam k y) ⬝ᵥ q y j u
        rw [sub_dotProduct, sub_pos]; exact (pq y j u).2 k hk) (fun e y => by
        show 0 < (lam j y - lam k y) ⬝ᵥ w y i
        rw [sub_dotProduct, sub_pos, e]; exact (hw y i).2 k (e ▸ hk)) y u
      have : 0 < (lam j y - lam k y) ⬝ᵥ q1 y j u := this
      rwa [sub_dotProduct, sub_pos] at this⟩
    obtain ⟨U', i', q', h1, h2, h3, h4, h5⟩ := ih U1 q1 (fun b y => pp b y + γ b y i • w y i) g1 pq1 fun b => CV.add hF (ppF b) (CV.smul hF (γF b i) (wF i))
    refine ⟨U', i', q', h1, fun j => (g2 j).trans hF hn (lF j) (h2 j), fun a j k1 k2 => h3 a j (g3 (.inl a) j k1 fun e y => k2 e y i) k2, fun b j k1 k2 => h4 b j k1 (g4 b j k1 k2), fun b k y => ?_⟩
    have := h5 b (g5 b k) y
    rwa [Finset.sum_insert hi, ← add_assoc]

theorem enlarge (cut : CutLemma) (hn : 2 ≤ n) (H : HeightsN n) : EnlargeN n := by
  classical
  intro S F hF J _ U _ q lam j0 R _ w M _ μ B _ p gd lF pq wF hw μF pF
  rcases isEmpty_or_nonempty S with E | E
  · exact ⟨U, inferInstance, q, gd, fun j => emSlab hF _ _ _, fun _ _ _ _ y => isEmptyElim y, fun _ _ _ _ y => isEmptyElim y, fun _ _ y => isEmptyElim y⟩
  let Q : B → Prop := fun b => ∃ (β : S → U j0 → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧ (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ ∀ y, p b y = ∑ u, β y u • q y j0 u + ∑ r, γ y r • w y r
  have ex : ∀ b, ∃ (β : S → U j0 → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧ (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ (Q b → ∀ y, p b y = ∑ u, β y u • q y j0 u + ∑ r, γ y r • w y r) := fun b => by
    by_cases k : Q b
    · obtain ⟨β, γ, h1, h2, h3, h4, h5⟩ := k
      exact ⟨β, γ, h1, h2, h3, h4, fun _ => h5⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 1, fun _ => cls_one hF, fun _ => cls_one hF, fun _ _ => one_pos, fun _ _ => one_pos, fun h => absurd h k⟩
  choose β γ h1 h2 h3 h4 h5 using ex
  have qF : ∀ u, CV F fun y => q y j0 u := fun u => by
    obtain ⟨W, _, _, v, C, g, c, T, -, -, K, L⟩ := gd
    obtain ⟨e, -, e4, e5⟩ := L j0
    have := T.xF (K.1 j0) (e4 ▸ Finset.mem_image_of_mem e (mem_univ u))
    simpa only [e5] using this
  have sp : ∀ y (m : EV n), (∀ u, m ⬝ᵥ q y j0 u = 0) → m = 0 := fun y m hm => by
    obtain ⟨W, _, _, v, C, g, c, T, -, -, K, L⟩ := gd
    obtain ⟨e, -, e4, e5⟩ := L j0
    refine T.ext y (K.1 j0) fun r hr => ?_
    rw [← e4] at hr
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hr
    rw [zero_dotProduct]; exact (congrArg (m ⬝ᵥ ·) (e5 y u)).trans (hm u)
  obtain ⟨U', i', q', g1, g2, g3, g4, g5⟩ := grow cut hn H hF j0 w μ p γ lF wF hw μF pF h2 (fun b y r => (h4 b y r).le) univ U q (fun b y => ∑ u, β b y u • q y j0 u) gd pq fun b => CV.sum hF fun u => CV.smul hF (h1 b u) (qF u)
  refine ⟨U', i', q', g1, g2, g3, g4, fun b k y => ?_⟩
  rw [h5 b k y]
  exact g5 b (fun y => ins_sum (sp y) (h3 b y)) y

end

theorem enlargeN {n : ℕ} (hn : 2 ≤ n) : EnlargeN n := enlarge cutLemma hn (heightsN hn)

end PT4.Dg
