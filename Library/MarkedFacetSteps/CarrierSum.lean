/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CarrierSumTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
gluing_two_carriers. (1) Take the facet forms as regular functions of y (`Carrier.tab`). The vertex u lies in exactly d = D + 1 facets, and their forms are independent. For X'_y do the same with u' at -e (`corner`). (2) The shear z -> z + n (z_0 + .. + z_D) e fixes the corner and the d coordinate forms. For a large regular function n(y) each other facet form of one part is positive at all vertices of the other part (`PT4.Dma.big`). (3) Then the vertices of both parts except u, u' and the forms (the d coordinates, the other forms of X, the other forms of X') are a double description of one cone (theorem `PT4.Dd.pol_sum`); its table does not depend on y. (4) The constant form z_0 + .. + z_D is positive at all these vertices. Slice with it (`Nm`): this gives points Y_y in R^d, regular in y. (5) The table gives the facets: coordinate j is the facet that joins the j-th facet at u with the j-th facet at u'; each facet of X without u and each facet of X' without u' stays. A vertex of the new top has the same number d of facets as before, and the graph of the vertices of a facet is connected and has an edge. So (P1) and (P2) hold. (6) (P3): let a be a vertex of X_y not in Pi. The forms at a do not change. A facet F through a that meets Pi only at u is a facet at u, F is not Pi, and since d is at least 3, there is another vertex on both F and Pi (`two_facets`). So each facet that was used for a in X_y still meets the new top, and the rank stays d.

Definitions. `Car.jn`: The names in `A` except `u`, and the names in `A'` except `u'`. `Car.sZ`: The table of the sum: the facets at the corners are joined in pairs, the other facets stay.

=== STATEMENTS
* Car.p3_side : (P3) for one part of the sum: a facet that contains the corner and meets the top meets it also in another vertex
-/

/-! # Marked facet steps: carrier sum

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PaperM

open PaperM.Car

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PT4.Dma.C1 (Fc ve)

open PT4.Dd (Cor1 eh ez eh_ez xs ls pol_sum)

open PT4.Dma (hS shE shF shE_app sh_dot big)

open PT4.Pa (iv iv_mul mul_iv)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (IsFacet)

/-- the names in `A` except `u`, and the names in `A'` except `u'` -/
def Car.jn {W W' : Type} {u : W} {u' : W'} (A : Set W) (A' : Set W') : Set ({v // v ≠ u} ⊕ {v // v ≠ u'}) := Sum.inl '' {v | v.1 ∈ A} ∪ Sum.inr '' {v | v.1 ∈ A'}

/-- the table of the sum: the facets at the corners are joined in pairs, the other facets stay -/
def Car.sZ {J K K' V V' : Type} (R : J ⊕ K → V → Prop) (R' : J ⊕ K' → V' → Prop) : J ⊕ (K ⊕ K') → V ⊕ V' → Prop
  | .inl j, .inl v => R (.inl j) v
  | .inl j, .inr v => R' (.inl j) v
  | .inr (.inl k), .inl v => R (.inr k) v
  | .inr (.inl _), .inr _ => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inr k), .inr v => R' (.inr k) v

section

variable {J K K' V V' : Type} {R : J ⊕ K → V → Prop} {R' : J ⊕ K' → V' → Prop}

theorem Car.sZ_l (f : J ⊕ K) (v) : sZ R R' (Sum.map id Sum.inl f) (.inl v) ↔ R f v := by rcases f with m | k <;> exact Iff.rfl

theorem Car.sZ_r (f : J ⊕ K') (v) : sZ R R' (Sum.map id Sum.inr f) (.inr v) ↔ R' f v := by rcases f with m | k <;> exact Iff.rfl

theorem Car.sZ_cardl (v) : Nat.card {f // sZ R R' f (.inl v)} = Nat.card {f // R f v} :=
  (Nat.card_congr (Equiv.ofBijective (fun f : {f // R f v} => (⟨Sum.map id Sum.inl f.1, (sZ_l _ _).2 f.2⟩ : {f // sZ R R' f (.inl v)}))
    ⟨fun a b h => Subtype.ext ((Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩) (congrArg Subtype.val h)), by
      rintro ⟨m | k | k, h⟩
      · exact ⟨⟨.inl m, h⟩, rfl⟩
      · exact ⟨⟨.inr k, h⟩, rfl⟩
      · exact h.elim⟩)).symm

theorem Car.sZ_cardr (v) : Nat.card {f // sZ R R' f (.inr v)} = Nat.card {f // R' f v} :=
  (Nat.card_congr (Equiv.ofBijective (fun f : {f // R' f v} => (⟨Sum.map id Sum.inr f.1, (sZ_r _ _).2 f.2⟩ : {f // sZ R R' f (.inr v)}))
    ⟨fun a b h => Subtype.ext ((Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) (congrArg Subtype.val h)), by
      rintro ⟨m | k | k, h⟩
      · exact ⟨⟨.inl m, h⟩, rfl⟩
      · exact h.elim
      · exact ⟨⟨.inr k, h⟩, rfl⟩⟩)).symm

end

theorem Car.ix_card {D : ℕ} {W Φ : Type} {Z : Φ → W → Prop} {u : W} (En : Fin (D + 1) ≃ {f // Z f u}) (v : W) : Nat.card {e // Z (ix En e) v} = Nat.card {f // Z f v} :=
  Nat.card_congr ((Equiv.ofBijective (ix En) ⟨ix_inj En, ix_surj En⟩).subtypeEquiv fun _ => Iff.rfl)

/-- (P3) for one part of the sum: a facet that contains the corner and meets the top meets it also in another vertex -/
theorem Car.p3_side {D : ℕ} (hD : 2 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} {W Φ : Type} [Fintype W] [Fintype Φ] [DecidableEq W] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {V0 : Set W} (T : Tab x l Z V0)
    {u : W} [Fintype {f // ¬ Z f u}] {f0 : Φ} (hf : ∀ v, Z f0 v ↔ v ∈ V0) {t : ℝ} {En : Fin (D + 1) ≃ {f // Z f u}} (e0 : (En 0).1 = f0) {M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ} (Md : M.det ≠ 0) {y : Basic E H}
    (C : Cor1 t (fun o : Option {v // v ≠ u} => M *ᵥ x y (Equiv.optionSubtypeNe u o)) fun f : Fin (D + 1) ⊕ {f // ¬ Z f u} => l y (ix En f) ᵥ* iv M) {v : W} (hv : v ∉ V0) {z : EV (D + 2)}
    (hz : ∀ e, Z (ix En e) v → (∃ g : {v // v ≠ u}, Z f0 g.1 ∧ Z (ix En e) g.1) → (l y (ix En e) ᵥ* iv M) ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • (M *ᵥ x y v) := by
  obtain ⟨c, hc⟩ := T.P3 y v hv (iv M *ᵥ z) fun f h1 ⟨g, g1, g2⟩ => by
    obtain ⟨e, rfl⟩ := ix_surj En f
    rw [← PT4.Jc.iv_dot]
    refine hz e h1 ?_
    by_cases q : g = u
    · subst q
      rcases e with j | k
      · obtain ⟨v', h2, h3⟩ := two_facets C hD 0 j
        have rd : ∀ m, eh D m ⬝ᵥ (M *ᵥ x y (Equiv.optionSubtypeNe g (some v'))) = 0 → Z (En m).1 v'.1 := fun m h => by
          have h' : (l y (En m).1 ᵥ* iv M) ⬝ᵥ (M *ᵥ x y (Equiv.optionSubtypeNe g (some v'))) = 0 := by
            have := C.lh m
            change l y (En m).1 ᵥ* iv M = eh D m at this
            rw [this]; exact h
          rw [PT4.Jc.iv_dot' Md, T.tab, Equiv.optionSubtypeNe_some] at h'
          exact h'
        exact ⟨v', e0 ▸ rd 0 h2, rd j h3⟩
      · exact absurd g2 k.2
    · exact ⟨⟨g, q⟩, (hf g).2 g1, g2⟩
  refine ⟨c, ?_⟩
  have := congrArg (M *ᵥ ·) hc
  simp only [Matrix.mulVec_mulVec, mul_iv Md, Matrix.one_mulVec, Matrix.mulVec_smul] at this
  exact this

/-- SOURCE. In plain words: let X_y and X'_y be carriers over S with tops Pi and Pi', let u be a vertex of Pi and u' a vertex of Pi'. Then there is a carrier over S whose vertices are those of X_y except u and those of X'_y except u', up to one linear bijection for each of the two parts. Its top is a sum of Pi and Pi'. The facets of X_y without u and the facets of X'_y without u' are facets of the sum, and their shapes do not change.
HAND PROOF. (1) Take the facet forms as regular functions of y (`Carrier.tab`). The vertex u lies in exactly d = D + 1 facets, and their forms are independent. For X'_y do the same with u' at -e (`corner`). (2) The shear z -> z + n (z_0 + .. + z_D) e fixes the corner and the d coordinate forms. For a large regular function n(y) each other facet form of one part is positive at all vertices of the other part (`PT4.Dma.big`). (3) Then the vertices of both parts except u, u' and the forms (the d coordinates, the other forms of X, the other forms of X') are a double description of one cone (theorem `PT4.Dd.pol_sum`); its table does not depend on y. (4) The constant form z_0 + .. + z_D is positive at all these vertices. Slice with it (`Nm`): this gives points Y_y in R^d, regular in y. (5) The table gives the facets: coordinate j is the facet that joins the j-th facet at u with the j-th facet at u'; each facet of X without u and each facet of X' without u' stays. A vertex of the new top has the same number d of facets as before, and the graph of the vertices of a facet is connected and has an edge. So (P1) and (P2) hold. (6) (P3): let a be a vertex of X_y not in Pi. The forms at a do not change. A facet F through a that meets Pi only at u is a facet at u, F is not Pi, and since d is at least 3, there is another vertex on both F and Pi (`two_facets`). So each facet that was used for a in X_y still meets the new top, and the rank stays d.
FIDELITY. d = D + 1 >= 4 as in the paper. `Carrier` is the list (P1)-(P3) of the paper. The tops are facets for each y, and V_0 is this set of names. The names of the sum are the names of X except u together with the names of X' except u' (a disjoint union). The linear bijections are T (for X) and T' (for X'), one for each y, from cone to cone: T(1, X_y(v)) is a positive multiple of (1, Y_y(v)). So each face that is kept has the same shape, and this holds in particular for the facets without u and without u'. The facets are listed completely, in both directions: the facets of X without u; those of X' without u'; and the d joined facets jn (P i) (P' i), where P i are the facets of X at u and P' i those of X' at u', with P 0 = Pi and P' 0 = Pi'. "Its top is a sum of Pi and Pi'" is the statement that the top is the facet jn Pi Pi' and the list: each face of the top is an intersection of the top with facets of this list, so the facets Pi ∩ P i at u are joined with the facets Pi' ∩ P' i at u', and the facets of Pi without u and of Pi' without u' stay. S is any non-empty basic set. No cited theorem and no hypothesis. Uniform in d, S and the carriers. -/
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
  obtain ⟨En, M, En0, Md, Mr, Co⟩ := corner T hu ((hf0 u).2 hu) (t := 1) (by norm_num)
  obtain ⟨En', M', En0', Md', Mr', Co'⟩ := corner T' hu' ((hf0' u').2 hu') (t := -1) (by norm_num)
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
  have lr : ∀ f a, Reg E H fun y => lc y f a := fun f a => PT4.Fa.Reg.dot (T.lr _) fun b => PT4.Fa.Reg.iv Mr Md b a
  have lr' : ∀ f a, Reg E H fun y => lc' y f a := fun f a => PT4.Fa.Reg.dot (T'.lr _) fun b => PT4.Fa.Reg.iv Mr' Md' b a
  -- the shear
  have p1 : ∀ y k, 0 < lc y (.inr k) ⬝ᵥ ez D := fun y k => by have := (Co y).k0 k; rwa [(Co y).v0, one_smul] at this
  have p2 : ∀ y k, 0 < -(lc' y (.inr k) ⬝ᵥ ez D) := fun y k => by have := (Co' y).k0 k; rwa [(Co' y).v0, neg_smul, one_smul, dotProduct_neg] at this
  obtain ⟨n, nr, hn⟩ := big (E := E) (H := H) (ι := ({f // ¬ Z f u} × {v // v ≠ u'}) ⊕ ({f // ¬ Z' f u'} × {v // v ≠ u}))
    (a := Sum.elim (fun p y => lc y (.inr p.1) ⬝ᵥ xc' y (some p.2)) fun p y => lc' y (.inr p.1) ⬝ᵥ xc y (some p.2))
    (b := Sum.elim (fun p y => (hS D ⬝ᵥ xc' y (some p.2)) * (lc y (.inr p.1) ⬝ᵥ ez D)) fun p y => (-(lc' y (.inr p.1) ⬝ᵥ ez D)) * (hS D ⬝ᵥ xc y (some p.2)))
    (by
      rintro (p | p)
      · exact PT4.Fa.Reg.dot (lr _) (xr' _)
      · exact PT4.Fa.Reg.dot (lr' _) (xr _))
    (by
      rintro (p | p)
      · exact (PT4.Fa.Reg.dot hS_reg (xr' _)).mul (PT4.Fa.Reg.dot (lr _) ez_reg)
      · exact (PT4.Fp.Reg.neg (PT4.Fa.Reg.dot (lr' _) ez_reg)).mul (PT4.Fa.Reg.dot hS_reg (xr _)))
    (by
      rintro (p | p) y
      · exact mul_pos ((Co' y).sumpos _) (p1 y _)
      · exact mul_pos (p2 y _) ((Co y).sumpos _))
  let xd : Basic E H → Option {v // v ≠ u'} → EV (D + 2) := fun y o => shE D (n y) (xc' y o)
  let ld : Basic E H → Fin (D + 1) ⊕ {f // ¬ Z' f u'} → EV (D + 2) := fun y f => shF D (n y) (lc' y f)
  have Sd : ∀ y, Cor1 (-1) (xd y) (ld y) := fun y => shear (Co' y) (n y)
  have xdr : ∀ o a, Reg E H fun y => xd y o a := fun o a => (xr' o a).add ((nr.mul (PT4.Fa.Reg.dot hS_reg (xr' o))).mul (ez_reg a))
  have q1 : ∀ y k v, 0 < lc y (.inr k) ⬝ᵥ xd y (some v) := fun y k v => by
    have := hn (.inl (k, v)) y
    simp only [Sum.elim_inl] at this
    show 0 < _ ⬝ᵥ shE D (n y) _
    rw [shE_app, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  have q2 : ∀ y k v, 0 < ld y (.inr k) ⬝ᵥ xc y (some v) := fun y k v => by
    have := hn (.inr (k, v)) y
    simp only [Sum.elim_inr] at this
    show 0 < shF D (n y) _ ⬝ᵥ _
    rw [shF, sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  have PS : ∀ y, Pol (xs (xc y) (xd y)) (ls (lc y) (ld y)) := fun y => pol_sum (by omega) (Co y) (Sd y) (q1 y) (q2 y)
  -- the table of the sum
  let Zs : Fin (D + 1) ⊕ ({f // ¬ Z f u} ⊕ {f // ¬ Z' f u'}) → {v // v ≠ u} ⊕ {v // v ≠ u'} → Prop := sZ (fun e v => Z (ix En e) v.1) fun e v => Z' (ix En' e) v.1
  have ll : ∀ y e, ls (lc y) (ld y) (Sum.map id Sum.inl e) = lc y e := fun y e => by
    rcases e with j | k
    · exact ((Co y).lh j).symm
    · rfl
  have lr2 : ∀ y e, ls (lc y) (ld y) (Sum.map id Sum.inr e) = ld y e := fun y e => by
    rcases e with j | k
    · exact ((Sd y).lh j).symm
    · rfl
  have td : ∀ y e v, ld y e ⬝ᵥ xd y (some v) = 0 ↔ Z' (ix En' e) v.1 := fun y e v => by show shF D (n y) _ ⬝ᵥ shE D (n y) _ = 0 ↔ _; rw [sh_dot]; exact tc' y e v
  have ts : ∀ y f w, ls (lc y) (ld y) f ⬝ᵥ xs (xc y) (xd y) w = 0 ↔ Zs f w := fun y f w => by
    rcases w with v | v
    · rcases f with j | k | k
      · have := tc y (.inl j) v; rw [← ll] at this; exact this
      · exact tc y (.inr k) v
      · exact iff_of_false (q2 y k v).ne' id
    · rcases f with j | k | k
      · have := td y (.inl j) v; rw [← lr2] at this; exact this
      · exact iff_of_false (q1 y k v).ne' id
      · exact td y (.inr k) v
  -- the slice
  have hp : ∀ y w, 0 < hS D ⬝ᵥ xs (xc y) (xd y) w := fun y w => by
    rcases w with v | v
    · exact (Co y).sumpos v
    · exact (Sd y).sumpos v
  have xsr : ∀ w a, Reg E H fun y => xs (xc y) (xd y) w a := fun w a => by
    rcases w with v | v
    · exact xr _ a
    · exact xdr _ a
  let Y : Basic E H → {v // v ≠ u} ⊕ {v // v ≠ u'} → Fin (D + 1) → ℝ := fun y w k => (hS D ⬝ᵥ xs (xc y) (xd y) w)⁻¹ * xs (xc y) (xd y) w k.succ
  have NY : ∀ y w, Nm D (xs (xc y) (xd y) w) = (hS D ⬝ᵥ xs (xc y) (xd y) w) • ve (Y y w) := fun y w => by
    rw [Nm_app]; funext a
    refine Fin.cases ?_ (fun k => ?_) a
    · exact (mul_one _).symm
    · exact (mul_inv_cancel_left₀ (hp y w).ne' _).symm
  choose l2 P2 d2 using fun y => pol_lin (PS y) (Nm D) (hp y) (NY y)
  have tb2 : ∀ y f w, l2 y f ⬝ᵥ ve (Y y w) = 0 ↔ Zs f w := fun y f w => by
    have := d2 y f (xs (xc y) (xd y) w)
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
    · refine ⟨(PT4.Pa.eqm (Md y)).trans (Nm D), ((PT4.Pa.eqm (Md' y)).trans (shE D (n y))).trans (Nm D), fun v => hS D ⬝ᵥ xs (xc y) (xd y) (.inl v), fun v => hS D ⬝ᵥ xs (xc y) (xd y) (.inr v), fun v => ⟨hp y _, ?_⟩, fun v => ⟨hp y _, ?_⟩⟩
      · rw [← NY, LinearEquiv.trans_apply, PT4.Pa.eqm_apply]; exact congrArg (Nm D) (xs1 y v).symm
      · rw [← NY, LinearEquiv.trans_apply, LinearEquiv.trans_apply, PT4.Pa.eqm_apply]; exact congrArg (fun z => Nm D (shE D (n y) z)) (xs1' y v).symm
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
    suffices h : ∃ c : ℝ, z = c • xs (xc y) (xd y) a by
      obtain ⟨c, hc⟩ := h
      exact ⟨c * hS D ⬝ᵥ xs (xc y) (xd y) a, by rw [hc, map_smul, NY, smul_smul]⟩
    rcases a with v | v
    · have hv : v.1 ∉ Pi := fun k => ha (by show Z (En 0).1 v.1; rw [En0]; exact (hf0 _).2 k)
      obtain ⟨c, hc⟩ := p3_side (by omega) T hf0 En0 (Md y) (Co y) hv (z := z) fun e h1 ⟨g, g1, g2⟩ => by
        have := hz (Sum.map id Sum.inl e) ((sZ_l e v).2 h1) ⟨.inl g, by show Z (En 0).1 g.1; rw [En0]; exact g1, (sZ_l e g).2 g2⟩
        rw [d2, ll] at this; exact this
      exact ⟨c, hc.trans (congrArg (c • ·) (xs1 y v).symm)⟩
    · have hv : v.1 ∉ Pi' := fun k => ha (by show Z' (En' 0).1 v.1; rw [En0']; exact (hf0' _).2 k)
      obtain ⟨z, rfl⟩ := (shE D (n y)).surjective z
      obtain ⟨c, hc⟩ := p3_side (by omega) T' hf0' En0' (Md' y) (Co' y) hv (z := z) fun e h1 ⟨g, g1, g2⟩ => by
        have := hz (Sum.map id Sum.inr e) ((sZ_r e v).2 h1) ⟨.inr g, by show Z' (En' 0).1 g.1; rw [En0']; exact g1, (sZ_r e g).2 g2⟩
        rw [d2, lr2] at this
        change shF D (n y) _ ⬝ᵥ shE D (n y) _ = 0 at this
        rw [sh_dot] at this; exact this
      refine ⟨c, ?_⟩
      show shE D (n y) z = c • shE D (n y) (xc' y (some v))
      rw [hc, map_smul, xs1']

end PaperM
