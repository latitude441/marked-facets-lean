/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SlabBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `mv`: The map p₀ ↦ p₀ + b, p₁ ↦ q (p₁ + b'), x ↦ A x. `uZ`: The table of the union. `cn`: The cone of a list. `IsFct`: A is the list of names of a facet: a face, not the whole list, and maximal with this.

=== STATEMENTS
* IsSlab.map : RULE (a) for one slab: the same names
* IsSlab.swap : RULE (b) for one slab: exchange p₀ and p₁
* trans_union : Two slabs one after the other:
-/

/-! # Marked facet steps: slab tools

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PaperM

open PT4.Dm (EV Pol)

open PT4.Jc (FunCls)

open PT4.Jl

variable {S : Type} {F : Set (S → ℝ)} {V V' K : Type} {D : S → V → EV 3} {D' : S → V' → EV 3}

/-! ## 1. Linear maps and the exchange of the ends -/
theorem cv_cone {W : Type} {X : S → W → EV 5} (h : ∀ w, CV F fun y => X y w) (w : W) : (fun y => X y w 0) ∈ F ∧ (fun y => X y w 1) ∈ F ∧ CV F fun y => xx (X y w) := ⟨h w 0, h w 1, fun a => h w a.succ.succ⟩

/-- the map p₀ ↦ p₀ + b, p₁ ↦ q (p₁ + b'), x ↦ A x -/
def mv (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ) (b b' : EV 3) : EV 5 →ₗ[ℝ] EV 5 where
  toFun u := pt (u 0) (q * u 1) (A *ᵥ xx u + u 0 • b + (q * u 1) • b')
  map_add' u v := ext5 rfl (by simp; ring) fun i => by simp [Matrix.mulVec_add]; ring
  map_smul' c u := ext5 rfl (by simp; ring) fun i => by simp [Matrix.mulVec_smul]; ring

theorem mv_inj {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {q : ℝ} (hq : q ≠ 0) (b b' : EV 3) : Function.Injective (mv A q b b') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : u 0 = 0 := congrFun hu 0
  have h1 : q * u 1 = 0 := congrFun hu 1
  have h2 : A *ᵥ xx u + u 0 • b + (q * u 1) • b' = 0 := congrArg xx hu
  rw [h0, h1, zero_smul, zero_smul, add_zero, add_zero] at h2
  have := Matrix.eq_zero_of_mulVec_eq_zero hA h2
  exact ext5 h0 ((mul_eq_zero.1 h1).resolve_left hq) fun i => congrFun this i

noncomputable def mvE {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {q : ℝ} (hq : q ≠ 0) (b b' : EV 3) : EV 5 ≃ₗ[ℝ] EV 5 := LinearEquiv.ofInjectiveEndo _ (mv_inj hA hq b b')

theorem mvE_ap {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {q : ℝ} (hq : q ≠ 0) (b b' : EV 3) (u : EV 5) : mvE hA hq b b' u = pt (u 0) (q * u 1) (A *ᵥ xx u + u 0 • b + (q * u 1) • b') := rfl

theorem cv_mulVec (hF : FunCls F) {A : S → Matrix (Fin 3) (Fin 3) ℝ} (Ar : ∀ i j, (fun y => A y i j) ∈ F) {u : S → EV 3} (h : CV F u) : CV F fun y => A y *ᵥ u y := fun i =>
  CV.dot hF (u := fun y => A y i) (fun j => Ar i j) h

/-- RULE (a) for one slab: the same names -/
theorem IsSlab.map (hF : FunCls F) {W : Type} {X : S → W → EV 5} {i : V → W} {i' : V' → W} (Q : IsSlab F D D' X i i') {A : S → Matrix (Fin 3) (Fin 3) ℝ} (Ar : ∀ i j, (fun y => A y i j) ∈ F) (A0 : ∀ y, (A y).det ≠ 0)
    {s : S → ℝ} (sr : s ∈ F) (s0 : ∀ y, 0 < s y) {b b' : S → EV 3} (br : CV F b) (br' : CV F b') :
    IsSlab F (fun y v => A y *ᵥ D y v + b y) (fun y v => s y • (A y *ᵥ D' y v) + b' y) (fun y w => mvE (A0 y) (inv_pos.2 (s0 y)).ne' (b y) (b' y) (X y w)) i i' := by
  have sr' : (fun y => (s y)⁻¹) ∈ F := hF.inv _ sr fun y => (s0 y).ne'
  have e : ∀ y (z : W → EV 5), (fun w => mvE (A0 y) (inv_pos.2 (s0 y)).ne' (b y) (b' y) (z w)) = fun w => (1 : ℝ) • mvE (A0 y) (inv_pos.2 (s0 y)).ne' (b y) (b' y) (z w) := fun y z => funext fun w => (one_smul _ _).symm
  refine ⟨fun y => hp_equiv _ (fun _ => one_pos) (fun w => (one_smul _ _).symm) (Q.cone y), fun y z Z => ?_, fun w => ?_, fun y w => ⟨(Q.nn y w).1, mul_nonneg (inv_pos.2 (s0 y)).le (Q.nn y w).2⟩, Q.inj, Q.inj', fun y w => ?_, fun y w => Q.end1 y w, fun y v => ?_, fun y v => ?_⟩
  · rw [e y, e z, fc_equiv _ (g := X y) (fun _ => one_pos) (fun w => rfl), fc_equiv _ (g := X z) (fun _ => one_pos) (fun w => rfl)]; exact Q.lat y z Z
  · obtain ⟨h0, h1, h2⟩ := cv_cone Q.expl w
    have h3 := hF.mul _ sr' _ h1
    exact CV.up h0 (CV.up h3 (CV.add hF (CV.add hF (cv_mulVec hF Ar h2) (CV.smul hF h0 br)) (CV.smul hF h3 br')))
  · rw [← Q.end0 y w]; show (s y)⁻¹ * X y w 1 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_pos.2 (s0 y)).ne']
  · obtain ⟨c, c0, hc⟩ := Q.ray0 y v
    refine ⟨c, c0, ?_⟩
    rw [hc, map_smul]; congr 1
    rw [mvE_ap]
    exact ext5 rfl (by simp) fun i => by simp
  · obtain ⟨c, c0, hc⟩ := Q.ray1 y v
    refine ⟨c * (s y)⁻¹, mul_pos c0 (inv_pos.2 (s0 y)), ?_⟩
    rw [hc, map_smul, mul_smul]; congr 1
    rw [mvE_ap]
    refine ext5 (by simp) (by simp) fun i => ?_
    simp [mul_add, inv_mul_cancel_left₀ (s0 y).ne']

def swp : EV 5 →ₗ[ℝ] EV 5 where
  toFun u := pt (u 1) (u 0) (xx u)
  map_add' u v := ext5 rfl rfl fun i => rfl
  map_smul' c u := ext5 rfl rfl fun i => rfl

def swE : EV 5 ≃ₗ[ℝ] EV 5 := LinearEquiv.ofLinearMap swp swp (LinearMap.ext fun u => ext5 rfl rfl fun i => rfl) (LinearMap.ext fun u => ext5 rfl rfl fun i => rfl)

/-- RULE (b) for one slab: exchange p₀ and p₁ -/
theorem IsSlab.swap {W : Type} {X : S → W → EV 5} {i : V → W} {i' : V' → W} (Q : IsSlab F D D' X i i') : IsSlab F D' D (fun y w => swE (X y w)) i' i := by
  refine ⟨fun y => hp_equiv _ (fun _ => one_pos) (fun w => (one_smul _ _).symm) (Q.cone y), fun y z Z => ?_, fun w => ?_, fun y w => ⟨(Q.nn y w).2, (Q.nn y w).1⟩, Q.inj', Q.inj, Q.end1, Q.end0, fun y v => ?_, fun y v => ?_⟩
  · rw [fc_equiv swE (g := X y) (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm), fc_equiv swE (g := X z) (c := fun _ => 1) (fun _ => one_pos) (fun w => (one_smul _ _).symm)]; exact Q.lat y z Z
  · obtain ⟨h0, h1, h2⟩ := cv_cone Q.expl w
    exact CV.up h1 (CV.up h0 h2)
  · obtain ⟨c, c0, hc⟩ := Q.ray1 y v; exact ⟨c, c0, by rw [hc, map_smul]; rfl⟩
  · obtain ⟨c, c0, hc⟩ := Q.ray0 y v; exact ⟨c, c0, by rw [hc, map_smul]; rfl⟩

section union

variable {n : ℕ} {h : S → EV n} {E : S → V → EV n} {C : S → K → EV n} {E' : S → V' → EV n} [Fintype K]

/-- the table of the union -/
def uZ {W Φ W' Φ' : Type} (Z : Φ → W → Prop) (Z' : Φ' → W' → Prop) (e' : K → W) (d : K → W') (f1 : Φ) (g0 : Φ') : {f // f ≠ f1} ⊕ {f // f ≠ g0} → W ⊕ {w // ¬ Z' g0 w} → Prop :=
  fun f w => Sum.elim (fun f => Sum.elim (fun w => Z f.1 w) (fun _ => False) w) (fun f => Sum.elim (fun w => ∃ v, w = e' v ∧ Z' f.1 (d v)) (fun w => Z' f.1 w.1) w) f

/-- two slabs one after the other: -/
theorem trans_union (hF : FunCls F) (hn : 2 ≤ n) (hh : CV F h) {W Φ W' Φ' : Type} [Fintype W] [Fintype Φ] [Fintype W'] [Fintype Φ'] {x : S → W → EV (n + 1)} {l : S → Φ → EV (n + 1)} {Z : Φ → W → Prop} {e : V → W} {e' : K → W} {f0 f1 : Φ}
    {x' : S → W' → EV (n + 1)} {l' : S → Φ' → EV (n + 1)} {Z' : Φ' → W' → Prop} {d : K → W'} {d' : V' → W'} {g0 g1 : Φ'} (Q : SlabD F h E C x l Z e e' f0 f1) (Q' : SlabD F h C E' x' l' Z' d d' g0 g1) [Fintype {f // f ≠ f1}] [Fintype {f // f ≠ g0}] [Fintype {w // ¬ Z' g0 w}] :
    ∃ (x2 : S → W ⊕ {w // ¬ Z' g0 w} → EV (n + 1)) (l2 : S → {f // f ≠ f1} ⊕ {f // f ≠ g0} → EV (n + 1)) (T T' : S → EV (n + 1) ≃ₗ[ℝ] EV (n + 1)),
      SlabD F h E E' x2 l2 (uZ Z Z' e' d f1 g0) (fun v => .inl (e v)) (fun v => .inr ⟨d' v, Q'.dj v⟩) (.inl ⟨f0, Q.ne⟩) (.inr ⟨g1, Q'.ne.symm⟩) ∧
      (∀ y w, x2 y (.inl w) = T y (x y w)) ∧ (∀ y w, x2 y (.inr w) = T' y (x' y w.1)) ∧ (∀ y k, T y (x y (e' k)) = T' y (x' y (d k))) ∧
      (∀ y, ∃ ρ : ℝ, 0 < ρ ∧ (∀ f u, l2 y (.inl f) ⬝ᵥ T y u = ρ * (l y f.1 ⬝ᵥ u)) ∧ ∀ f u, l2 y (.inr f) ⬝ᵥ T' y u = ρ * (l' y f.1 ⬝ᵥ u)) ∧
      ∀ y u u', T y u = T' y u' → l' y g0 ⬝ᵥ u' = -(l y f1 ⬝ᵥ u) := by
  classical
  -- the inner vector of the common facet
  let k : S → EV n := fun y => ∑ v, C y v
  have Cr : ∀ v, CV F fun y => C y v := fun v a => by
    have := Q'.fam.xr (d v) a.succ; simp only [Q'.x0] at this; simpa [up] using this
  have kr : CV F k := CV.sum hF Cr
  have hC : ∀ y v, 0 ≤ h y ⬝ᵥ C y v := fun y v => by
    have := (Q.fam.pol y).nn f0 (e' v); rw [Q.l0, Q.x1, up_dot] at this; simpa using this
  have hk : ∀ y, 0 ≤ h y ⬝ᵥ k y := fun y => by rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => hC y v
  have p1 : ∀ y f, f ≠ f1 → 0 < l y f ⬝ᵥ up (h y ⬝ᵥ k y) (k y) := fun y f hf => by
    have e1 : up (h y ⬝ᵥ k y) (k y) = ∑ v, x y (e' v) := by
      simp only [Q.x1, k]
      rw [dotProduct_sum]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
    rw [e1, dotProduct_sum]
    obtain ⟨w, w1, w2⟩ : ∃ w, l y f1 ⬝ᵥ x y w = 0 ∧ l y f ⬝ᵥ x y w ≠ 0 := by
      by_contra q; push Not at q; exact hf (sub_eq (Q.fam.pol y) q)
    obtain ⟨v, rfl⟩ := (Q.z1 w).1 ((Q.fam.tab y f1 w).1 w1)
    exact Finset.sum_pos' (fun v _ => (Q.fam.pol y).nn f _) ⟨v, Finset.mem_univ v, pol_pos (Q.fam.pol y) w2⟩
  have p2 : ∀ y f, f ≠ g0 → 0 < l' y f ⬝ᵥ up 0 (k y) := fun y f hf => by
    have e1 : up 0 (k y) = ∑ v, x' y (d v) := by
      simp only [Q'.x0, k]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
    rw [e1, dotProduct_sum]
    obtain ⟨w, w1, w2⟩ : ∃ w, l' y g0 ⬝ᵥ x' y w = 0 ∧ l' y f ⬝ᵥ x' y w ≠ 0 := by
      by_contra q; push Not at q; exact hf (sub_eq (Q'.fam.pol y) q)
    obtain ⟨v, rfl⟩ := (Q'.z0 w).1 ((Q'.fam.tab y g0 w).1 w1)
    exact Finset.sum_pos' (fun v _ => (Q'.fam.pol y).nn f _) ⟨v, Finset.mem_univ v, pol_pos (Q'.fam.pol y) w2⟩
  -- the heights over the two ends
  have s1 : ∀ y w, ¬ Z' g0 w → 0 < x' y w 0 := fun y w hw => by
    have := pol_pos (Q'.fam.pol y) (f := g0) (v := w) fun q => hw ((Q'.fam.tab y _ _).1 q)
    rw [Q'.l0, ← up_eta (x' y w), up_dot] at this; simpa using this
  have s2 : ∀ y w, ¬ Z f1 w → 0 < h y ⬝ᵥ Fin.tail (x y w) - x y w 0 := fun y w hw => by
    have := pol_pos (Q.fam.pol y) (f := f1) (v := w) fun q => hw ((Q.fam.tab y _ _).1 q)
    rw [Q.l1, ← up_eta (x y w), up_dot] at this
    linarith
  -- the factor N
  obtain ⟨N, NF, N0, hN⟩ := big hF (ι := {p : Φ × W' // p.1 ≠ f1 ∧ ¬ Z' g0 p.2} ⊕ {p : Φ' × W // p.1 ≠ g0 ∧ ¬ Z f1 p.2})
    (a := fun y => Sum.elim (fun p => l y p.1.1 ⬝ᵥ up (h y ⬝ᵥ Fin.tail (x' y p.1.2) + x' y p.1.2 0) (Fin.tail (x' y p.1.2)))
      fun p => l' y p.1.1 ⬝ᵥ up (x y p.1.2 0 - h y ⬝ᵥ Fin.tail (x y p.1.2)) (Fin.tail (x y p.1.2)))
    (b := fun y => Sum.elim (fun p => x' y p.1.2 0 * (l y p.1.1 ⬝ᵥ up (h y ⬝ᵥ k y) (k y)))
      fun p => (h y ⬝ᵥ Fin.tail (x y p.1.2) - x y p.1.2 0) * (l' y p.1.1 ⬝ᵥ up 0 (k y)))
    (by
      rintro (p | p)
      · exact (Q.fam.lr _).dot hF (CV.up (hF.add _ (hh.dot hF (Q'.fam.xr _).tail) _ (Q'.fam.xr _ 0)) (Q'.fam.xr _).tail)
      · exact (Q'.fam.lr _).dot hF (CV.up (cls_sub hF (Q.fam.xr _ 0) (hh.dot hF (Q.fam.xr _).tail)) (Q.fam.xr _).tail))
    (by
      rintro (p | p)
      · exact hF.mul _ (Q'.fam.xr _ 0) _ ((Q.fam.lr _).dot hF (CV.up (hh.dot hF kr) kr))
      · exact hF.mul _ (cls_sub hF (hh.dot hF (Q.fam.xr _).tail) (Q.fam.xr _ 0)) _ ((Q'.fam.lr _).dot hF (CV.up (cls_zero hF) kr)))
    (by
      rintro y (p | p)
      · exact mul_pos (s1 y _ p.2.2) (p1 y _ p.2.1)
      · exact mul_pos (s2 y _ p.2.2) (p2 y _ p.2.1))
  -- the maps
  let c : S → EV n := fun y => N y • k y
  let r : S → ℝ := fun y => N y * (h y ⬝ᵥ k y) + 1
  have cr : CV F c := CV.smul hF NF kr
  have rr : r ∈ F := hF.add _ (hF.mul _ NF _ (hh.dot hF kr)) _ (cls_one hF)
  have r0 : ∀ y, 0 < r y := fun y => by have := mul_nonneg (N0 y).le (hk y); show 0 < _ + 1; linarith
  have hc : ∀ y, h y ⬝ᵥ c y = r y - 1 := fun y => by simp only [c, r, dotProduct_smul, smul_eq_mul]; ring
  have hL : ∀ y, 1 * (r y - h y ⬝ᵥ c y) = 1 := fun y => by rw [hc]; ring
  let ρ : S → ℝ := fun y => (1 + r y)⁻¹
  have ρ0 : ∀ y, 0 < ρ y := fun y => inv_pos.2 (by linarith [r0 y])
  have ρr : ρ ∈ F := hF.inv _ (hF.add _ (cls_one hF) _ rr) fun y => by linarith [r0 y]
  let t : S → EV n := fun y => (-ρ y) • c y
  have tr : CV F t := CV.smul hF (cls_neg hF ρr) cr
  have hM : ∀ y, (1 + r y) * (ρ y - (0 : EV n) ⬝ᵥ t y) = 1 := fun y => by
    rw [zero_dotProduct, sub_zero]; exact mul_inv_cancel₀ (by linarith [r0 y])
  -- the second slab, moved
  let u' : S → W' → EV (n + 1) := fun y w => T0 (r y) (h y) (c y) (x' y w)
  let m' : S → Φ' → EV (n + 1) := fun y f => Tb 1 (h y) (c y) (l' y f)
  have P' : ∀ y, Pol (u' y) (m' y) := fun y => pol_lin (Q'.fam.pol y) (Te (r y) 1 (h y) (c y) (hL y)) (Tb 1 (h y) (c y)) (Tb_dot (hL y))
  have m0 : ∀ y, m' y g0 = -((1 : ℝ) • l y f1) := fun y => by
    simp only [m', Q'.l0, Q.l1]
    rw [Tb_up, zero_dotProduct, one_smul, ← neg_one_smul ℝ (up (-1) (h y)), up_smul]; simp
  have uK : ∀ y v, u' y (d v) = x y (e' v) := fun y v => by simp only [u', Q'.x0, Q.x1]; rw [T0_up]; simp
  have tb' : ∀ y f w, m' y f ⬝ᵥ u' y w = l' y f ⬝ᵥ x' y w := fun y f w => Tb_dot (hL y) _ _
  have ms : ∀ y f (w : W), m' y f ⬝ᵥ x y w = l' y f ⬝ᵥ up (x y w 0 - h y ⬝ᵥ Fin.tail (x y w)) (Fin.tail (x y w)) + N y * ((h y ⬝ᵥ Fin.tail (x y w) - x y w 0) * (l' y f ⬝ᵥ up 0 (k y))) := fun y f w => by
    have : x y w = Te (r y) 1 (h y) (c y) (hL y) (up (x y w 0 - h y ⬝ᵥ Fin.tail (x y w)) (Fin.tail (x y w)) + (N y * (h y ⬝ᵥ Fin.tail (x y w) - x y w 0)) • up 0 (k y)) := by
      show _ = T0 _ _ _ _
      rw [up_smul, up_add, T0_up]
      conv_lhs => rw [← up_eta (x y w)]
      congr 1
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; simp only [r]; ring
      · simp only [c, smul_smul]; rw [add_assoc, ← add_smul]; ring_nf; simp
    conv_lhs => rw [this]
    rw [Tb_dot, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have G : ∀ y, Pol (gx (x y) (u' y) (m' y) g0) (gl (l y) (m' y) f1 g0) := fun y => by
    refine glue_pol2 (Q.fam.pol y) (P' y) (r := 1) one_pos (m0 y) (fun v hv => ?_) (fun v' hv' => ?_) (fun f hf w hw => ?_) (fun f hf w hw => ?_) (by omega)
    · obtain ⟨a, rfl⟩ := (Q.z1 v).1 ((Q.fam.tab y _ _).1 hv)
      refine ⟨d a, 1, one_pos, ?_, by rw [one_smul, uK]⟩
      rw [tb']; exact (Q'.fam.tab y _ _).2 ((Q'.z0 _).2 ⟨a, rfl⟩)
    · rw [tb'] at hv'
      obtain ⟨a, rfl⟩ := (Q'.z0 v').1 ((Q'.fam.tab y _ _).1 hv')
      exact ⟨e' a, 1, one_pos, (Q.fam.tab y _ _).2 ((Q.z1 _).2 ⟨a, rfl⟩), by rw [one_smul, uK]⟩
    · rw [tb'] at hw
      have := hN y (.inl ⟨(f, w), hf, fun q => hw ((Q'.fam.tab y _ _).2 q)⟩)
      simp only [Sum.elim_inl] at this
      have q : u' y w = up (h y ⬝ᵥ Fin.tail (x' y w) + x' y w 0) (Fin.tail (x' y w)) + (N y * x' y w 0) • up (h y ⬝ᵥ k y) (k y) := by
        simp only [u', T0]
        rw [up_smul, up_add]
        congr 1
        · simp only [r]; ring
        · simp only [c, smul_smul]; rw [mul_comm]
      rw [q, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]; exact this
    · rw [ms]
      have := hN y (.inr ⟨(f, w), hf, fun q => hw ((Q.fam.tab y _ _).2 q)⟩)
      exact this
  -- the names
  let eW : ∀ y, W ⊕ {w // ¬ Z' g0 w} ≃ W ⊕ {w // m' y g0 ⬝ᵥ u' y w ≠ 0} := fun y => Equiv.sumCongr (Equiv.refl W) (Equiv.subtypeEquivRight fun w => by rw [tb']; exact not_congr (Q'.fam.tab y _ _).symm)
  let X : S → W ⊕ {w // ¬ Z' g0 w} → EV (n + 1) := fun y => Sum.elim (x y) fun w => u' y w.1
  let L : S → {f // f ≠ f1} ⊕ {f // f ≠ g0} → EV (n + 1) := fun y => Sum.elim (fun f => l y f.1) fun f => m' y f.1
  have G2 : ∀ y, Pol (X y) (L y) := fun y => by
    have := pol_reix (G y) (eW y) (Equiv.refl _)
    convert this using 1
    · funext w; rcases w with w | w <;> rfl
    · funext w; rcases w with w | w <;> rfl
  have G3 : ∀ y, Pol (fun w => T0 (ρ y) 0 (t y) (X y w)) (fun f => ρ y • Tb (1 + r y) 0 (t y) (L y f)) := fun y => by
    have := pol_scale (pol_lin (G2 y) (Te (ρ y) (1 + r y) 0 (t y) (hM y)) (Tb (1 + r y) 0 (t y)) (Tb_dot (hM y))) (k := fun _ => 1) (a := fun _ => ρ y) (fun _ => one_pos) fun _ => ρ0 y
    convert this using 1
    funext w; rw [one_smul]; rfl
  have G4 : ∀ y f w, (ρ y • Tb (1 + r y) 0 (t y) (L y f)) ⬝ᵥ T0 (ρ y) 0 (t y) (X y w) = ρ y * (L y f ⬝ᵥ X y w) := fun y f w => by
    rw [smul_dotProduct, smul_eq_mul]; congr 1; exact Tb_dot (hM y) _ _
  have dj' : ∀ v, ¬ Z f1 (e v) := fun v q => by
    obtain ⟨u, hu⟩ := (Q.z1 _).1 q
    exact Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)
  have ρi : ∀ y, ρ y * (1 + r y) = 1 := fun y => inv_mul_cancel₀ (by linarith [r0 y])
  let TT : S → EV (n + 1) ≃ₗ[ℝ] EV (n + 1) := fun y => Te (ρ y) (1 + r y) 0 (t y) (hM y)
  let TT' : S → EV (n + 1) ≃ₗ[ℝ] EV (n + 1) := fun y => (Te (r y) 1 (h y) (c y) (hL y)).trans (TT y)
  refine ⟨fun y w => T0 (ρ y) 0 (t y) (X y w), fun y f => ρ y • Tb (1 + r y) 0 (t y) (L y f), TT, TT', ?main, fun y w => rfl, fun y w => rfl, fun y k => ?_, fun y => ⟨ρ y, ρ0 y, fun f u => ?_, fun f u => ?_⟩, fun y u u' q => ?_⟩
  rotate_left
  · show TT y (x y (e' k)) = TT y (u' y (d k)); rw [uK]
  · rw [smul_dotProduct, smul_eq_mul]; congr 1; exact Tb_dot (hM y) _ _
  · rw [smul_dotProduct, smul_eq_mul]; congr 1
    show Tb _ _ _ (m' y f.1) ⬝ᵥ Te (ρ y) (1 + r y) 0 (t y) (hM y) (Te (r y) 1 (h y) (c y) (hL y) u) = _
    rw [Tb_dot]; exact Tb_dot (hL y) _ _
  · have q' : u = Te (r y) 1 (h y) (c y) (hL y) u' := (TT y).injective q
    have : m' y g0 ⬝ᵥ Te (r y) 1 (h y) (c y) (hL y) u' = l' y g0 ⬝ᵥ u' := Tb_dot (hL y) _ _
    rw [← this, m0, q', neg_dotProduct, one_smul]
  refine ⟨⟨G3, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, by simp, fun v q => q, fun a b q => Q.i0 (Sum.inl.inj q), fun a b q => Q'.i1 (congrArg Subtype.val (Sum.inr.inj q))⟩
  · intro y f w
    rw [G4, mul_eq_zero, or_iff_right (ρ0 y).ne']
    rcases f with f | f <;> rcases w with w | w
    · exact Q.fam.tab y _ _
    · refine iff_of_false (ne_of_gt ?_) not_false
      have := hN y (.inl ⟨(f.1, w.1), f.2, w.2⟩)
      simp only [Sum.elim_inl] at this
      have q : u' y w = up (h y ⬝ᵥ Fin.tail (x' y w) + x' y w 0) (Fin.tail (x' y w)) + (N y * x' y w 0) • up (h y ⬝ᵥ k y) (k y) := by
        simp only [u', T0]
        rw [up_smul, up_add]
        congr 1
        · simp only [r]; ring
        · simp only [c, smul_smul]; rw [mul_comm]
      show 0 < l y f.1 ⬝ᵥ u' y w.1
      rw [q, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]; exact this
    · show m' y f.1 ⬝ᵥ x y w = 0 ↔ ∃ v, w = e' v ∧ Z' f.1 (d v)
      by_cases q : Z f1 w
      · obtain ⟨a, rfl⟩ := (Q.z1 w).1 q
        rw [← uK, tb', Q'.fam.tab]
        refine ⟨fun q => ⟨a, rfl, q⟩, ?_⟩
        rintro ⟨b, b1, b2⟩
        have : d a = d b := by
          refine (Q'.fam.pol y).iv (d b) (d a) 1 ?_
          rw [one_smul, Q'.x0, Q'.x0]
          have := congrArg (x y) b1
          rw [Q.x1, Q.x1] at this
          rw [(up_inj this).2]
        rw [this]; exact b2
      · refine iff_of_false (ne_of_gt ?_) fun ⟨a, a1, _⟩ => q ((Q.z1 _).2 ⟨a, a1⟩)
        rw [ms]; exact hN y (.inr ⟨(f.1, w), f.2, q⟩)
    · show m' y f.1 ⬝ᵥ u' y w.1 = 0 ↔ Z' f.1 w.1
      rw [tb']; exact Q'.fam.tab y _ _
  · rintro (w | w)
    · exact CV.T0 hF ρr (CV.zero hF) tr (Q.fam.xr w)
    · exact CV.T0 hF ρr (CV.zero hF) tr (CV.T0 hF rr hh cr (Q'.fam.xr w.1))
  · have q := hF.add _ (cls_one hF) _ rr
    rintro (f | f)
    · exact CV.smul hF ρr (CV.Tb hF q (CV.zero hF) tr (Q.fam.lr f.1))
    · exact CV.smul hF ρr (CV.Tb hF q (CV.zero hF) tr (CV.Tb hF (cls_one hF) hh cr (Q'.fam.lr f.1)))
  · intro y v
    show T0 (ρ y) 0 (t y) (x y (e v)) = _
    rw [Q.x0, T0_up]; simp
  · intro y v
    show T0 (ρ y) 0 (t y) (T0 (r y) (h y) (c y) (x' y (d' v))) = _
    rw [Q'.x1, T0_up, T0_up]
    have a : r y * (h y ⬝ᵥ E' y v) + h y ⬝ᵥ E' y v = (1 + r y) * (h y ⬝ᵥ E' y v) := by ring
    congr 1
    · rw [zero_dotProduct, add_zero, a, ← mul_assoc, ρi, one_mul]
    · rw [a]; simp only [t, smul_smul]
      have : (1 + r y) * (h y ⬝ᵥ E' y v) * -ρ y = -(h y ⬝ᵥ E' y v) := by linear_combination -(h y ⬝ᵥ E' y v) * ρi y
      rw [this, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · intro y
    show ρ y • Tb (1 + r y) 0 (t y) (l y f0) = _
    rw [Q.l0, Tb_up, up_smul]
    congr 1
    · rw [zero_dotProduct, sub_zero, mul_one, ρi]
    · simp
  · intro y
    show ρ y • Tb (1 + r y) 0 (t y) (Tb 1 (h y) (c y) (l' y g1)) = _
    rw [Q'.l1, Tb_up, Tb_up, up_smul]
    have a : 1 * (-1 - h y ⬝ᵥ c y) = -r y := by rw [hc]; ring
    have b : h y - (-r y) • h y = (1 + r y) • h y := sbb _ _
    rw [a, b]
    congr 1
    · simp only [t, smul_dotProduct, dotProduct_smul, smul_eq_mul]; rw [hc]
      have := ρi y
      linear_combination (-(r y) + (1 + r y) * (r y - 1) * ρ y + (r y - 1)) * this
    · rw [smul_zero, sub_zero, smul_smul, ρi, one_smul]
  · rintro (w | w)
    · show Z f0 w ↔ _
      rw [Q.z0]; simp
    · show False ↔ _
      simp
  · rintro (w | w)
    · show (∃ v, w = e' v ∧ Z' g1 (d v)) ↔ _
      refine ⟨fun ⟨v, _, q⟩ => ?_, fun ⟨v, q⟩ => by simp at q⟩
      obtain ⟨u, hu⟩ := (Q'.z1 _).1 q
      exact absurd ((Q'.z0 _).2 ⟨v, rfl⟩) (hu ▸ Q'.dj u)
    · show Z' g1 w.1 ↔ _
      rw [Q'.z1]
      exact ⟨fun ⟨v, q⟩ => ⟨v, congrArg _ (Subtype.ext q)⟩, fun ⟨v, q⟩ => ⟨v, congrArg Subtype.val (Sum.inr.inj q)⟩⟩

end union

/-- the cone of a list -/
def cn {m : ℕ} {W : Type} [Fintype W] (x : W → EV m) : Set (EV m) := {u | ∃ c : W → ℝ, (∀ w, 0 ≤ c w) ∧ u = ∑ w, c w • x w}

/-- A is the list of names of a facet: a face, not the whole list, and maximal with this -/
def IsFct {m : ℕ} {W : Type} (x : W → EV m) (A : Set W) : Prop := Fc x A ∧ A ≠ Set.univ ∧ ∀ B, Fc x B → B ≠ Set.univ → A ⊆ B → B = A

theorem fct_tab {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV m} {l : Φ → EV m} (P : Pol x l) (A : Set W) : IsFct x A ↔ ∃ f, A = {w | l f ⬝ᵥ x w = 0} := by
  have tb : ∀ A, Fc x A ↔ ∃ T : Set Φ, A = {v | ∀ f ∈ T, l f ⬝ᵥ x v = 0} := fun A => PT4.Noc.fc_tab P A
  have one : ∀ f, Fc x {w | l f ⬝ᵥ x w = 0} := fun f => (tb _).2 ⟨{f}, by ext v; simp⟩
  have pr : ∀ f, {w | l f ⬝ᵥ x w = 0} ≠ Set.univ := fun f h => by
    obtain ⟨w, hw⟩ := P.nz f
    exact hw.ne' (show w ∈ {w | l f ⬝ᵥ x w = 0} by rw [h]; trivial)
  have ex : ∀ B, Fc x B → B ≠ Set.univ → ∃ f, B ⊆ {w | l f ⬝ᵥ x w = 0} := fun B hB hu => by
    obtain ⟨T, rfl⟩ := (tb B).1 hB
    have : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact hu (by ext; simp)
    obtain ⟨f, hf⟩ := this
    exact ⟨f, fun w hw => hw f hf⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨f, hf⟩ := ex A h1 h2
    exact ⟨f, (h3 _ (one f) (pr f) hf).symm⟩
  · rintro ⟨f, rfl⟩
    refine ⟨one f, pr f, fun B hB hu hs => ?_⟩
    obtain ⟨g, hg⟩ := ex B hB hu
    obtain ⟨c, hc⟩ := P.kf f (l g) fun i hi => hg (hs hi)
    have := P.jf f g c hc
    subst this
    exact Set.Subset.antisymm hg hs

theorem fct_equiv {m : ℕ} {W : Type} {g g' : W → EV m} (T : EV m ≃ₗ[ℝ] EV m) {c : W → ℝ} (hc : ∀ v, 0 < c v) (e : ∀ v, g' v = c v • T (g v)) (A : Set W) : IsFct g' A ↔ IsFct g A := by
  unfold IsFct; simp only [fc_equiv T hc e]

theorem cn_equiv {m : ℕ} {W : Type} [Fintype W] {g g' : W → EV m} (T : EV m ≃ₗ[ℝ] EV m) {c : W → ℝ} (hc : ∀ v, 0 < c v) (e : ∀ v, g' v = c v • T (g v)) : cn g' = T '' cn g := by
  ext u; constructor
  · rintro ⟨a, a0, rfl⟩
    refine ⟨∑ w, (a w * c w) • g w, ⟨_, fun w => mul_nonneg (a0 w) (hc w).le, rfl⟩, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun w _ => by rw [map_smul, e, smul_smul]
  · rintro ⟨_, ⟨a, a0, rfl⟩, rfl⟩
    refine ⟨fun w => a w * (c w)⁻¹, fun w => mul_nonneg (a0 w) (inv_pos.2 (hc w)).le, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun w _ => by rw [map_smul, e, smul_smul, inv_mul_cancel_right₀ (hc w).ne']

theorem cn_mem {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV m} {l : Φ → EV m} (P : Pol x l) (u : EV m) : u ∈ cn x ↔ ∀ f, 0 ≤ l f ⬝ᵥ u := by
  constructor
  · rintro ⟨c, c0, rfl⟩ f
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun w _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 w) (P.nn f w)
  · intro h; exact P.comp u h

theorem cn_add {m : ℕ} {W : Type} [Fintype W] {x : W → EV m} {u v : EV m} (h : u ∈ cn x) (h' : v ∈ cn x) : u + v ∈ cn x := by
  obtain ⟨c, c0, rfl⟩ := h; obtain ⟨d, d0, rfl⟩ := h'
  exact ⟨fun w => c w + d w, fun w => add_nonneg (c0 w) (d0 w), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => (add_smul _ _ _).symm⟩

theorem cn_smul {m : ℕ} {W : Type} [Fintype W] {x : W → EV m} {u : EV m} {a : ℝ} (ha : 0 ≤ a) (h : u ∈ cn x) : a • u ∈ cn x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨fun w => a * c w, fun w => mul_nonneg ha (c0 w), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => smul_smul _ _ _⟩

theorem cn_gen {m : ℕ} {W : Type} [Fintype W] (x : W → EV m) (w : W) : x w ∈ cn x := by
  classical
  refine ⟨Pi.single w 1, fun i => ?_, ?_⟩
  · by_cases q : i = w
    · subst q; simp
    · simp [q]
  · simp [Pi.single_apply, ite_smul]

theorem cn_zero {m : ℕ} {W : Type} [Fintype W] (x : W → EV m) : (0 : EV m) ∈ cn x := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem cn_le {m m' : ℕ} {W W' : Type} [Fintype W] [Fintype W'] {x : W → EV m} {x' : W' → EV m'} (T : EV m ≃ₗ[ℝ] EV m') (h : ∀ w, T (x w) ∈ cn x') : T '' cn x ⊆ cn x' := by
  classical
  rintro _ ⟨_, ⟨c, c0, rfl⟩, rfl⟩
  rw [map_sum]
  refine Finset.sum_induction _ (· ∈ cn x') (fun _ _ => cn_add) (cn_zero _) fun w _ => ?_
  rw [map_smul]; exact cn_smul (c0 w) (h w)

end PaperM
