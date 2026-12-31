/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.ShapeHost
public import Library.SymmetryExactAnyDim.GoodStar
public import Library.SymmetryExactAnyDim.RigidClause
public import Library.FacesNoSymmetry.GoodTables
public import Library.FacesNoSymmetry.Hosts
public import Library.SymmetryExactAnyDim.EveryDimension
public import Library.TwoPolygonsJointAll.SmallFunctions
public import Library.TwoPolygonsJointAll.Definable
public import Library.GlueBlocksToChambers.AffineCones
public import Library.CutLemma.ConstantTables
public import Library.NamelessSpaces.HostOwn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: large host

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex

open PT4.Dm (EV Pol)

open PT4.Dim (FF Ix pp)

open PT4.Dm PT4.Dm.W

open PT4.Fdm PT4.Fdm.W PT4.Fdm.W.Big

open scoped Classical

section

variable {r : ℕ}

/-- the value at a point of `ℝ² × ℝ² × ℝ^r` -/
noncomputable def pv (q : Pt r) : Dual ℝ (FF r) := pnt q.1.1 q.1.2 q.2

theorem pv_ap (q : Pt r) (w : FF r) : pv q w = w.1 0 + q.1.1.1 * w.1 1 + q.1.1.2 * w.1 2 + q.1.2.1 * w.1 3 + q.1.2.2 * w.1 4 + ∑ j, q.2 j * w.2 j := pnt_all _ _ _ _

theorem pv_comb {ι : Type} [Fintype ι] (c : ι → ℝ) (q : ι → Pt r) (h : ∑ i, c i = 1) (w : FF r) : pv (∑ i, c i • q i) w = ∑ i, c i * pv (q i) w := by
  have e1 : ∀ g : Pt r →ₗ[ℝ] ℝ, g (∑ i, c i • q i) = ∑ i, c i * g (q i) := fun g => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have a1 := e1 ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a2 := e1 ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a3 := e1 ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a4 := e1 ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a5 := fun j => e1 ((LinearMap.proj j).comp (LinearMap.snd ℝ Pl (Fin r → ℝ)))
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply] at a1 a2 a3 a4 a5
  simp only [pv_ap, a1, a2, a3, a4, a5]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin r)), show ∑ i, c i * w.1 0 = w.1 0 by rw [← Finset.sum_mul, h, one_mul]]

theorem pv_inj {q q' : Pt r} {c : ℝ} (h : pv q = c • pv q') : q = q' := by
  have H : ∀ w, pv q w = c * pv q' w := fun w => by rw [h]; rfl
  have c1 : c = 1 := by have := H (Pi.single 0 1, 0); simp only [pv_ap] at this; simpa using this.symm
  subst c1
  have h1 := H (Pi.single 1 1, 0); have h2 := H (Pi.single 2 1, 0); have h3 := H (Pi.single 3 1, 0); have h4 := H (Pi.single 4 1, 0)
  have h5 := fun j => H (0, Pi.single j 1)
  simp only [pv_ap] at h1 h2 h3 h4 h5
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (funext fun j => ?_)
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · have := h5 j; simpa [Pi.single_apply] using this

end

section

variable {r : ℕ} {S KU : Type} [Finite KU] (D : Shape r S KU) (O : D.Ok) (y : S) {N : ℕ} (hN : (srcSh D O y).L + 10 ≤ N)

theorem fn_pv (u : ((srcSh D O y).host N hN).U) (q : Pt r) : ((srcSh D O y).host N hN).fn u q = pv q (D.lst N N y (nmE D O y hN u)) := fn_lst D O y hN u q

theorem Q_conv {ι : Type} [Fintype ι] (c : ι → ℝ) (c0 : ∀ i, 0 ≤ c i) (q : ι → Pt r) (h : ∑ i, c i = 1) (hq : ∀ i, q i ∈ ((srcSh D O y).host N hN).Q) : ∑ i, c i • q i ∈ ((srcSh D O y).host N hN).Q := fun u => by
  rw [fn_pv, pv_comb c q h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (c0 i) (by rw [← fn_pv]; exact hq i u)

/--
SOURCE. "the facets of R are the vertices of Q, and the facet of q contains the vertices of R that are 0 at q"; from Section A.7.
HAND PROOF. A facet form of the cone over the host, moved to the space of the functions on `ℝ^d`, is non-negative on all vectors of the list, so it is a positive multiple of the value at a point `q` (the normal form `nf`), and `q ∈ Q`. If `q` is inside a segment of `Q`, the values at the end points are 0
at all vectors that are 0 at `q`; a functional with this property is a multiple of the facet form, so the end points are `q`. Conversely, the value at a vertex `q` of `Q` is non-negative on the cone, so it is a sum of facet forms with factors `≥ 0`, and `q` is a convex combination of the points of the facets. As `q` is a vertex of `Q`, it is one of them.
FIDELITY. `x a`, `a ∈ ι`, are the vertex vectors of the host, `h φ` its facet forms (`Pol`), `Γ` the linear bijection of the construction, `e1` the names in the list of the shape. `N = N₁ = M₁`. -/
theorem facets_Q {m : ℕ} {ι Φ : Type} [Fintype ι] [Fintype Φ] (Γ : FF r ≃ₗ[ℝ] EV m) (e1 : ι ≃ Ix (D.n N) (PT4.Arith.mm N) (D.Cp N N) r KU) {x : ι → EV m} (hx : ∀ a, x a = Γ (D.lst N N y (e1 a))) {h : Φ → EV m} (P : Pol x h) :
    ∃ e : ι ≃ ((srcSh D O y).host N hN).U, (∀ a, nmE D O y hN (e a) = e1 a) ∧
      (∀ φ, ∃ q ∈ ((srcSh D O y).host N hN).Ex, ∀ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) q = 0) ∧
      ∀ q ∈ ((srcSh D O y).host N hN).Ex, ∃ φ, ∀ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) q = 0 := by
  let en := Equiv.ofBijective _ (nmE_bij D O y hN)
  let e : ι ≃ ((srcSh D O y).host N hN).U := e1.trans en.symm
  have he : ∀ a, nmE D O y hN (e a) = e1 a := fun a => en.apply_symm_apply (e1 a)
  have fx : ∀ a q, ((srcSh D O y).host N hN).fn (e a) q = pv q (D.lst N N y (e1 a)) := fun a q => by rw [fn_pv, he]
  have hL : D.L ≤ N := by have : D.L + 10 ≤ N := hN; omega
  have rep : ∀ ψ : Dual ℝ (FF r), ∃ t : EV m, ∀ w, t ⬝ᵥ Γ w = ψ w := fun ψ => by
    refine ⟨fun i => ψ (Γ.symm (Pi.single i 1)), fun w => ?_⟩
    have e4 : ∀ v : EV m, (fun i => ψ (Γ.symm (Pi.single i 1))) ⬝ᵥ v = ψ (Γ.symm v) := fun v => by
      conv_rhs => rw [← Finset.univ_sum_single v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (v i) : EV m) = v i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [e4, LinearEquiv.symm_apply_apply]
  -- the point of a facet
  have pt : ∀ φ, ∃ (c : ℝ) (q : Pt r), 0 < c ∧ (∀ w, h φ ⬝ᵥ Γ w = c * pv q w) ∧ q ∈ ((srcSh D O y).host N hN).Q := fun φ => by
    let ψ : Dual ℝ (FF r) := (dotProductBilin ℝ ℝ (h φ)).comp Γ.toLinearMap
    have ψv : ∀ w, ψ w = h φ ⬝ᵥ Γ w := fun w => rfl
    have ψx : ∀ i, ψ (D.lst N N y i) = h φ ⬝ᵥ x (e1.symm i) := fun i => by rw [ψv, hx, Equiv.apply_symm_apply]
    obtain ⟨c, p, q, τ, c0, e2, nn, -⟩ := O.points y hL hL (ψ := ψ) (fun k => by
      obtain ⟨i, hi⟩ := P.nz φ
      have := ψx (e1 i)
      rw [k, Equiv.symm_apply_apply] at this; rw [← this] at hi; exact lt_irrefl _ hi) fun i => by rw [ψx]; exact P.nn _ _
    exact ⟨c, ((p, q), τ), c0, fun w => by rw [← ψv, e2]; rfl, fun u => by rw [fn_pv]; exact nn _⟩
  choose c qq c0 hc hQ using pt
  have hz : ∀ φ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) (qq φ) = 0 := fun φ a => by
    rw [hx, hc, fx, mul_eq_zero, or_iff_right (c0 φ).ne']
  refine ⟨e, he, fun φ => ⟨qq φ, ?_, hz φ⟩, fun q hq => ?_⟩
  · refine mem_extremePoints_iff_left.2 ⟨hQ φ, fun q1 h1 q2 h2 hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e3⟩ := hs
    obtain ⟨t, ht⟩ := rep (pv q1)
    obtain ⟨c1, hc1⟩ := P.kf φ t fun i hi => by
      have z := (hz φ i).1 hi
      have co := pv_comb ![a, b] ![q1, q2] (by simp [ab]) (D.lst N N y (e1 i))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at co
      rw [e3, ← fx, z] at co
      have n1 : 0 ≤ pv q1 (D.lst N N y (e1 i)) := by rw [← fx]; exact h1 _
      have n2 : 0 ≤ pv q2 (D.lst N N y (e1 i)) := by rw [← fx]; exact h2 _
      rw [hx, ht]
      nlinarith [mul_nonneg a0.le n1, mul_nonneg b0.le n2]
    refine pv_inj (c := c1 * c φ) (LinearMap.ext fun w => ?_)
    rw [← ht, hc1, smul_dotProduct, hc, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  · obtain ⟨t, ht⟩ := rep (pv q)
    obtain ⟨d, d0, hd⟩ := P.dc.cf t fun i => by rw [hx, ht, ← fx]; exact hq.1 _
    have pq : ∀ w, pv q w = ∑ φ, (d φ * c φ) * pv (qq φ) w := fun w => by
      rw [← ht, hd, sum_dotProduct]; exact Finset.sum_congr rfl fun φ _ => by rw [smul_dotProduct, hc, smul_eq_mul, mul_assoc]
    have s1 : ∑ φ, d φ * c φ = 1 := by
      have := pq (Pi.single 0 1, 0); simp only [pv_ap] at this; simpa using this.symm
    have qe : q = ∑ φ, (d φ * c φ) • qq φ := pv_inj (c := 1) (LinearMap.ext fun w => by rw [one_smul, pv_comb _ _ s1, pq])
    have mem : q ∈ convexHull ℝ (Set.range qq) := by
      rw [qe]; exact (convex_convexHull ℝ _).sum_mem (fun φ _ => mul_nonneg (d0 φ) (c0 φ).le) s1 fun φ _ => subset_convexHull ℝ _ ⟨φ, rfl⟩
    have sub : convexHull ℝ (Set.range qq) ⊆ ((srcSh D O y).host N hN).Q := by
      refine convexHull_min (by rintro _ ⟨φ, rfl⟩; exact hQ φ) fun q1 h1 q2 h2 a b a0 b0 ab => ?_
      have := Q_conv D O y hN ![a, b] (by intro i; fin_cases i; exacts [a0, b0]) ![q1, q2] (by simp [ab]) (by intro i; fin_cases i; exacts [h1, h2])
      simpa [Fin.sum_univ_two] using this
    obtain ⟨φ, rfl⟩ := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset sub ⟨mem, hq⟩)
    exact ⟨φ, hz φ⟩

end

end PL.N2.Ex
