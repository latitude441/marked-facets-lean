/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.GluedLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
whole. `prism_table` gives the prisms and their tables, `corner_many` the vectors a^r, `gluing_exists` the rational vectors, κ, ε(y) and the hosts; then `one_lattice` and `every`.

Definitions. `thp`: The form θ_l of the points p, q: ⟨z - p, q - p⟩ / |q - p|² on the vectors z with s(z) = 1.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Marked facet steps: glued family

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PLM3

open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp PT4.Dm.Prm PT4.GConv PT4.Mk

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsCombIso)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv)

open PT4.Du (Eqv)

/-- the form θ_l of the points p, q: ⟨z - p, q - p⟩ / |q - p|² on the vectors z with s(z) = 1 -/
noncomputable def thp {m : ℕ} (s p q : EV m) : EV m := ((q - p) ⬝ᵥ (q - p))⁻¹ • ((q - p) - ((q - p) ⬝ᵥ p) • s)

theorem thp_dot {m : ℕ} (s p q z : EV m) : thp s p q ⬝ᵥ z = ((q - p) ⬝ᵥ (q - p))⁻¹ * ((q - p) ⬝ᵥ z - ((q - p) ⬝ᵥ p) * (s ⬝ᵥ z)) := by
  unfold thp
  generalize q - p = g
  rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

section

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O] {μ : Type} [Fintype μ]

theorem em_reg {U : Basic E0 H0 → Fin D → ℝ} (h : ∀ k, Reg E0 H0 fun y => U y k) {t : ℝ} (ht : Reg E0 H0 fun _ => t) (a) : Reg E0 H0 fun y => (Prm.em (1, U y) t : EV (D + 2)) a := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) a
  · simp only [Prm.em, Fin.cons_zero]; exact Reg.one
  · simp only [Prm.em, Fin.cons_succ, Fin.snoc_last (α := fun _ => ℝ)]; exact ht
  · simp only [Prm.em, Fin.cons_succ, Fin.snoc_castSucc (α := fun _ => ℝ)]; exact h k

/-- SOURCE. The construction of Section 4 for the family F_y, with st:K, st:J and st:ev1 - st:ev3 as conclusions.
HAND PROOF. `prism_table` gives the prisms and their tables, `corner_many` the vectors a^r, `gluing_exists` the rational vectors, κ, ε(y) and the hosts; then `one_lattice` and `every`.
FIDELITY. S = `Basic E0 H0` is closed and not empty; F_y is a regular family of D-polytopes with one face lattice, D = d - 1 ≥ 3; n_g(y) is any regular family of facet forms, the forms (eq:ng) are one; w = u(y): S → [-1, 1]^μ is regular and injective, as for the model of S in the paper, where μ has n + 1 elements; so R = 3 + |μ| = n + 4.
The forms of X_y are `pf (n y) (e y / 2)`: none is the bottom t, `some (.inl τ)` is W_τ, `some (.inr ())` is the top 1 - t. The slope forms are the θ_l of the paper (`thp_val`). ω is an integer > dβ + 1, β > 1/l > 1/(each entry). The conclusion says: X_y is the prism of st:prism; -/
theorem whole (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1))
    (w : Basic E0 H0 → μ → ℝ) (wr : ∀ m, Reg E0 H0 fun y => w y m) (w1 : ∀ y m, |w y m| ≤ 1) (wi : Function.Injective w)
    {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l β : ℝ} (hl : ∀ r i, l < a r i) (β0 : 0 < β) (hβ : 1 < l * β) {ω : ℕ} (hω : ((D : ℝ) + 1) * β + 1 < ω) {ρ : ℝ} (ρ0 : 0 < ρ) (M : ℕ) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U0 : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U0 y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U0 y)) ∧
      ∃ (_ : Fintype (Flags (F y0))) (_ : Fintype (Faces (F y0))) (L : Type) (_ : Fintype L) (_ : Nonempty (Flags (F y0))) (C : Comb D (Flags (F y0)) (Faces (F y0) ⊕ Unit) L O),
      let Hy : Basic E0 H0 → Faces (F y0) ⊕ Unit → EV (D + 2) := fun y nn => pf (n y) (e y / 2) (some nn)
      let phy : Basic E0 H0 → EV (D + 2) := fun y => pf (n y) (e y / 2) none
      let sy : Basic E0 H0 → EV (D + 2) := fun _ => sht D
      let uy : Basic E0 H0 → Flags (F y0) → EV (D + 2) := fun y c => Prm.em (1, U0 y c) 1
      let fy : Basic E0 H0 → O → EV (D + 2) := fun y i => Prm.em (1, F y i) 0
      let ty : Basic E0 H0 → L → EV (D + 2) := fun y l => thp (sht D) (uy y (C.e0 l)) (uy y (C.e1 l))
      ∃ (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (κ' : ℚ) (lam : ℝ) (ε : Basic E0 H0 → ℝ) (U S : Flags (F y0) → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2))
        (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
        (∀ e r i, |(T' e r i : ℝ) - a r i| < ρ) ∧ Small ε ∧ Gluing C (fun e r i => (T' e r i : ℝ)) Hy phy sy uy fy ty ε κ' ω β lam w xh sh Z ∧ (∀ v, M ≤ Fintype.card (U v)) ∧
        (∀ v u, ∃ k : Basic E0 H0 → ℝ, (∀ y, 0 < k y) ∧ ∀ i, Reg E0 H0 fun y => k y * xh v y u i) ∧
        (∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ (∀ v, GoodWith εv (hw D ω) (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) ∧
          ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (w y) ω εv x) ∧
        (∀ y, JAt C (fun e r i => (T' e r i : ℝ)) Hy phy sy fy ty ε κ' ω w xh sh Z y) ∧
        ∀ (wh : O ⊕ (Σ v, U v) → EV (D + 2)) (M' : (Option (Faces (F y0) ⊕ Unit) ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)), (∀ F V, 0 ≤ M' F ⬝ᵥ wh V ∧ (M' F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) → ∃! y, Eqv (XV fy xh y) wh := by
  obtain ⟨e, es, U0, Ur, PR, ⟨iG, L, iL, nG, C, RT⟩, PA⟩ := prism_table (by omega) cl F hF hc hr y0 n nr hn
  letI iF : Fintype (Faces (F y0)) := Fintype.ofFinite _
  refine ⟨e, es, U0, Ur, PA, iG, iF, L, iL, nG, C, ?_⟩
  intro Hy phy sy uy fy ty
  have sr : ∀ a, Reg E0 H0 fun y => sy y a := fun a => by
    show Reg E0 H0 fun _ => (Pi.single 0 1 : EV (D + 2)) a
    simp only [Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have ur : ∀ v a, Reg E0 H0 fun y => uy y v a := fun v a => em_reg (Ur v) Reg.one a
  have fr : ∀ b a, Reg E0 H0 fun y => fy y b a := fun b a => em_reg (hr b) Reg.zero a
  have dn : ∀ y l, (uy y (C.e1 l) - uy y (C.e0 l)) ⬝ᵥ (uy y (C.e1 l) - uy y (C.e0 l)) ≠ 0 := fun y l h => by
    have h := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h)
    refine C.ne l (C.inj _ _ fun m => ((RT y).un _ (C.e1 l)).2.1 ?_)
    show _ ⬝ᵥ uy y (C.e1 l) = 0
    rw [h]; exact ((RT y).un _ (C.e0 l)).2.2 ⟨m, rfl⟩
  have s1 : ∀ y v, sy y ⬝ᵥ uy y v = 1 := fun y v => (RT y).us v
  have t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0 := fun y l => by
    show thp (sy y) _ _ ⬝ᵥ _ = 0
    rw [thp_dot, s1, mul_one, sub_self, mul_zero]
  have t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1 := fun y l => by
    show thp (sy y) _ _ ⬝ᵥ _ = 1
    rw [thp_dot, s1, mul_one, ← dotProduct_sub, inv_mul_cancel₀ (dn y l)]
  have dr : ∀ l i, Reg E0 H0 fun y => (uy y (C.e1 l) - uy y (C.e0 l)) i := fun l i => (ur _ i).sub (ur _ i)
  have tr : ∀ l i, Reg E0 H0 fun y => ty y l i := fun l i =>
    (Reg.inv (Reg.dot (dr l) (dr l)) (dn · l)).mul ((dr l i).sub ((Reg.dot (dr l) (ur _)).mul (sr i)))
  obtain ⟨T', κ', lam, ε, U, S, iU, iS, xh, sh, Z, h1, h2, h3, h4, h5, h6⟩ := gluing_exists (C := C) (Hy := Hy) (phy := phy) (sy := sy) (uy := uy) (fy := fy) (ty := ty) (wy := w) hD cl ⟨y0.1, y0.2⟩ RT (fun nn a => PR (some nn) a) (fun a => PR none a) sr ur fr tr t0 t1 wr w1 wi ha hl β0 hβ hω ρ0 M
  exact ⟨T', κ', lam, ε, U, S, iU, iS, xh, sh, Z, h1, h2, h3, h4, h5, h6, fun y => one_lattice h3 (by omega) y, fun wh M' hM => every h3 (by omega) wh M' hM⟩

end

end PLM3
