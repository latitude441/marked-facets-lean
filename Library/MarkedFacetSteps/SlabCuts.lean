/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SlabTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
cuts. If Z is empty, D ∩ {λ ≥ 0} = D, and the prism over D is a slab from D to D. Else take the prism over D and one more form that is λ on the end α = 0 and λ + N on the end β = 0, with an explicit N so large that it is positive on that end. It is negative exactly at the copies of the vertices in Z on the end α = 0. The cut of a cone by a form that is not 0 at a vertex has as rays the positive vertices and one ray on each edge with two signs, and its facets are the new one and the old facets that have a positive vertex. So its table is read from the table of the prism and the signs, and it does not depend on y; the new rays λ(v) v' - λ(v') v are explicit. The end α = 0 of the cut is D ∩ {λ ≥ 0}.

to_tetrahedron. Take a vertex a of D, a facet A₀ at a, and three neighbours b₁, b₂, b₃ of a: b₁, b₂ in A₀, and b₁, b₃ in the second facet at the edge a b₁. Cut off all vertices but a and its neighbours by one cut near a, and again near the new vertex on the edge a b₁; the last body is a tetrahedron whose vertices are positive combinations of the vectors of a, b₁, b₂, b₃, and a chain of cuts of tetrahedra joins it to the tetrahedron a, b₁, b₂, b₃. So D ~ conv(a, b₁, b₂, b₃) = A T₀ + b with b = a and A = (b₁ - a, b₂ - a, b₃ - a).

Definitions. `tet`: The vertices 0, e₁, e₂, e₃ of T₀.

=== STATEMENTS
* Body.famx : a body with its list of facets
* rel_refl : The prism: D ~ D
* cuts : **Step "cuts" (st:cut).** Note: F is any class of functions closed as the explicit functions are (`PT4.Jc.FunCls`), S any non-empty set. λ_y(p) = c(y) + a(y)·p with coefficients in F. "D ∩ {λ ≥ 0}" is a body D₁, given by its vertices with names, whose convex hull is the convex hull of D cut with the half-space; the theorem says also that it is a body.
* to_tetrahedron : **Step "to a tetrahedron" (st:corner3).** Note: F is any class of functions closed as the explicit functions are, S any non-empty set. The tetrahedron A T₀ + b has the vertices A t + b in the order of T₀.
-/

/-! # Marked facet steps: slab cuts

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PaperM

open PT4.Dm (EV Pol)

open PT4.Jc (FunCls Expl CDT)

open PT4.Jl

open PT4.Ari (Basic)

open PT4.Jf (M3)

attribute [local instance] Classical.propDecidable

attribute [-instance] PT4.Jc.iW

variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {D : S → V → EV 3} {D' : S → V' → EV 3}

/-! ## 1. Tools -/
theorem hat_h (p : EV 3) : 0 < h1 ⬝ᵥ hat p := by rw [h1_hat]; exact one_pos

/-- a body with its list of facets -/
theorem Body.famx [Nonempty S] (hF : FunCls F) (B : Body F D) : ∃ (Φ : Type) (_ : Fintype Φ) (l : S → Φ → EV 4) (Z : Φ → V → Prop), Fam F (fun y v => hat (D y v)) l Z := by
  obtain ⟨L, hL⟩ := B.list
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  obtain ⟨l, P⟩ := B.fam hF hL
  exact ⟨_, _, l, _, P⟩

theorem hull_iff {W : Type} [Fintype W] (w : W → EV 3) (p : EV 3) : p ∈ convexHull ℝ (Set.range w) ↔ hat p ∈ cn fun v => hat (w v) := by
  have hs : ∀ (a : ℝ) (q : EV 3), a • hat q = up a (a • q) := fun a q => by rw [hat, up_smul, mul_one]
  constructor
  · intro hp
    have cv : Convex ℝ {p : EV 3 | hat p ∈ cn fun v => hat (w v)} := by
      intro p hp q hq a b a0 b0 ab
      have e : hat (a • p + b • q) = a • hat p + b • hat q := by rw [hs, hs, up_add, ab]; rfl
      show hat (a • p + b • q) ∈ cn fun v => hat (w v)
      rw [e]; exact cn_add (cn_smul a0 hp) (cn_smul b0 hq)
    exact convexHull_min (by rintro _ ⟨v, rfl⟩; exact cn_gen (fun v => hat (w v)) v) cv hp
  · rintro ⟨c, c0, hc⟩
    have e : hat p = up (∑ v, c v) (∑ v, c v • w v) := by
      rw [hc]; simp only [hs]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
    obtain ⟨e1, e2⟩ := up_inj e
    rw [e2]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => c0 v) e1.symm fun v _ => subset_convexHull ℝ _ ⟨v, rfl⟩

/-- the prism: D ~ D -/
theorem rel_refl (hF : FunCls F) [Nonempty S] (B : Body F D) : Rel F D D := by
  have : Nonempty V := poly_ne (B.poly (Classical.arbitrary S))
  obtain ⟨Φ, _, l, Z, P⟩ := B.famx hF
  have v0 : V := Classical.arbitrary V
  refine Rel.of hF ⟨_, _, inferInstance, inferInstance, _, _, _, Sum.inl, Sum.inr, .inr false, .inr true, prism_fam hF (by norm_num) P (h1_cv hF) (fun y v => hat_h _), fun y v => rfl, fun y v => rfl, fun y => rfl, fun y => rfl, ?_, ?_, by simp, fun v => (show ¬ pZ Z (.inr false) (.inr v) from fun q => q), Sum.inl_injective, Sum.inr_injective⟩
  · rintro (v | v)
    · exact iff_of_true trivial ⟨v, rfl⟩
    · exact iff_of_false (show ¬ pZ Z (.inr false) (.inr v) from fun q => q) fun ⟨u, h⟩ => by cases h
  · rintro (v | v)
    · exact iff_of_false (show ¬ pZ Z (.inr true) (.inl v) from fun q => q) fun ⟨u, h⟩ => by cases h
    · exact iff_of_true trivial ⟨v, rfl⟩

/-! ## 2. st:cut -/
/-- **Step "cuts" (st:cut).**
SOURCE: In words: let D be a body and λ an explicit affine function on ℝ³ that is not 0
at any vertex of D, such that the set Z of the vertices with λ < 0 does not depend on y and is not the set of all vertices. Then D ~ D ∩ {λ ≥ 0}.
HAND PROOF. If Z is empty, D ∩ {λ ≥ 0} = D, and the prism over D is a slab from D to D. Else take the prism over D and one more form that is λ on the
end α = 0 and λ + N on the end β = 0, with an explicit N so large that it is positive on that end. It is negative exactly at the copies of the
vertices in Z on the end α = 0. The cut of a cone by a form that is not 0 at a vertex has as rays the positive vertices and one ray on each edge with
two signs, and its facets are the new one and the old facets that have a positive vertex. So its table is read from the table of the prism and the signs, and it does not
depend on y; the new rays λ(v) v' - λ(v') v are explicit. The end α = 0 of the cut is D ∩ {λ ≥ 0}.
FIDELITY. F is any class of functions closed as the explicit functions are (`PT4.Jc.FunCls`), S any non-empty set. λ_y(p) = c(y) + a(y)·p with coefficients in F.
"D ∩ {λ ≥ 0}" is a body D₁, given by its vertices with names, whose convex hull is the convex hull of D cut with the half-space; the theorem says also that it is a body. -/
theorem cuts (hF : FunCls F) [Nonempty S] (B : Body F D) {c : S → ℝ} {a : S → EV 3} (cr : c ∈ F) (ar : CV F a) (h0 : ∀ y v, c y + a y ⬝ᵥ D y v ≠ 0)
    (Zs : Set V) (hZ : ∀ y v, c y + a y ⬝ᵥ D y v < 0 ↔ v ∈ Zs) (hn : Zs ≠ Set.univ) :
    ∃ (W : Type) (_ : Fintype W) (D1 : S → W → EV 3), Body F D1 ∧ (∀ y, convexHull ℝ (Set.range (D1 y)) = convexHull ℝ (Set.range (D y)) ∩ {p | 0 ≤ c y + a y ⬝ᵥ p}) ∧ Rel F D D1 := by
  classical
  have hV : Nonempty V := poly_ne (B.poly (Classical.arbitrary S))
  let lam : S → EV 4 := fun y => up (c y) (a y)
  have lr : CV F lam := CV.up cr ar
  have ev : ∀ y p, lam y ⬝ᵥ hat p = c y + a y ⬝ᵥ p := fun y p => by simp only [lam, hat]; rw [up_dot, mul_one]
  have q1 : ∀ y v, v ∉ Zs → 0 < lam y ⬝ᵥ hat (D y v) := fun y v hv => by
    rw [ev]; exact lt_of_le_of_ne (not_lt.1 fun q => hv ((hZ y v).1 q)) (h0 y v).symm
  have q2 : ∀ y v, ¬ v ∉ Zs → lam y ⬝ᵥ hat (D y v) < 0 := fun y v hv => by rw [ev]; exact (hZ y v).2 (not_not.1 hv)
  obtain ⟨Φ, _, l, Z, P⟩ := B.famx hF
  by_cases hE : Zs = ∅
  · refine ⟨V, inferInstance, D, B, fun y => (Set.inter_eq_left.2 fun p hp => ?_).symm, rel_refl hF B⟩
    obtain ⟨t, t0, ht⟩ := (hull_iff _ _).1 hp
    show 0 ≤ c y + a y ⬝ᵥ p
    rw [← ev, ht, dotProduct_sum]
    exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (t0 v) (q1 y v (by rw [hE]; exact fun h => h)).le
  obtain ⟨v1, hv1⟩ : ∃ v, v ∉ Zs := (Set.ne_univ_iff_exists_notMem _).1 hn
  obtain ⟨v2, hv2⟩ := Set.nonempty_iff_ne_empty.2 hE
  obtain ⟨Q, hQ⟩ : ∃ Q : V → Prop, Q = fun v => v ∉ Zs := ⟨_, rfl⟩
  have q1 : ∀ y v, Q v → 0 < lam y ⬝ᵥ hat (D y v) := fun y v h => q1 y v (by rw [hQ] at h; exact h)
  have q2 : ∀ y v, ¬ Q v → lam y ⬝ᵥ hat (D y v) < 0 := fun y v h => q2 y v (by rw [hQ] at h; exact h)
  have hv1 : Q v1 := by rw [hQ]; exact hv1
  have hv2 : ¬ Q v2 := by rw [hQ]; exact not_not.2 hv2
  have K := cut_fam hF P lr (Q := Q) q1 q2 ⟨v1, hv1⟩ ⟨v2, hv2⟩
  have sl := Slab.cut hF (by norm_num) P (h1_cv hF) (fun y v => hat_h _) lr (Q := Q) q1 q2 ⟨v1, hv1⟩ ⟨v2, hv2⟩
  let x : S → CVt Q Z → EV 4 := cX (fun y v => hat (D y v)) lam Q Z
  have xp : ∀ y w, 0 < h1 ⬝ᵥ x y w := by
    rintro y (v | e)
    · exact hat_h _
    · show 0 < h1 ⬝ᵥ eu (fun v => hat (D y v)) (lam y) e.1
      rw [eu, dotProduct_add, dotProduct_smul, dotProduct_smul, h1_hat, h1_hat, smul_eq_mul, smul_eq_mul]
      have := q1 y _ e.2.1; have := q2 y _ e.2.2.1; linarith
  let k : S → CVt Q Z → ℝ := fun y w => (h1 ⬝ᵥ x y w)⁻¹
  have k0 : ∀ y w, 0 < k y w := fun y w => inv_pos.2 (xp y w)
  have kr : ∀ w, (fun y => k y w) ∈ F := fun w => hF.inv _ (CV.dot hF (h1_cv hF) (K.xr w)) fun y => (xp y w).ne'
  let D1 : S → CVt Q Z → EV 3 := fun y w => k y w • (Fin.tail (x y w) : EV 3)
  have hh : ∀ u : EV 4, h1 ⬝ᵥ u = u 0 := fun u => by
    conv_lhs => rw [h1, ← up_eta (n := 3) u, up_dot, zero_dotProduct, one_mul, add_zero]
  have e1 : ∀ y w, hat (D1 y w) = k y w • x y w := fun y w => by
    have : k y w * x y w 0 = 1 := by rw [← hh (x y w)]; exact inv_mul_cancel₀ (xp y w).ne'
    rw [hat, ← this]
    show up (k y w * x y w 0) (k y w • (Fin.tail (x y w) : EV 3)) = _
    rw [← up_smul, up_eta]
  have hW : Nonempty (CVt Q Z) := ⟨.inl ⟨v1, hv1⟩⟩
  have K1 : Fam F (fun y w => hat (D1 y w)) (cL l lam Q Z) (cZ Q Z) := by
    refine ⟨fun y => ?_, fun y f w => ?_, fun w => ?_, K.lr⟩
    · have := pol_scale (K.pol y) (k0 y) (a := fun _ => 1) fun _ => one_pos
      simp only [one_smul] at this
      rw [show (fun w => hat (D1 y w)) = fun w => k y w • x y w from funext (e1 y)]; exact this
    · show _ ⬝ᵥ hat (D1 y w) = 0 ↔ _
      rw [e1, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (k0 y w).ne']; exact K.tab y f w
    · simp only [e1]; exact CV.smul hF (kr w) (K.xr w)
  refine ⟨CVt Q Z, inferInstance, D1, body_of K1, fun y => ?_, Rel.of hF (sl.rel hF (Equiv.refl _) kr k0 e1)⟩
  ext p
  rw [Set.mem_inter_iff, hull_iff, hull_iff, cn_mem (K1.pol y), cn_mem (P.pol y)]
  constructor
  · intro h
    have hp : hat p ∈ cn fun w => hat (D1 y w) := (cn_mem (K1.pol y) _).2 h
    refine ⟨?_, ?_⟩
    · rw [← cn_mem (P.pol y)]
      refine cn_le (LinearEquiv.refl ℝ (EV 4)) (x := fun w => hat (D1 y w)) (fun w => ?_) ⟨_, hp, rfl⟩
      show hat (D1 y w) ∈ _
      rw [e1]; refine cn_smul (k0 y w).le ?_
      rcases w with v | e
      · exact cn_gen (fun v => hat (D y v)) v.1
      · exact cn_add (cn_smul (q1 y _ e.2.1).le (cn_gen (fun v => hat (D y v)) e.1.2)) (cn_smul (neg_nonneg.2 (q2 y _ e.2.2.1).le) (cn_gen (fun v => hat (D y v)) e.1.1))
    · have := h (.inr ()); rw [show cL l lam Q Z y (.inr ()) = lam y from rfl, ev] at this; exact this
  · rintro ⟨h2, h3⟩ (f | u)
    · exact h2 f.1
    · show 0 ≤ lam y ⬝ᵥ hat p; rw [ev]; exact h3

/-! ## 3. st:corner3 -/
/-- the vertices 0, e₁, e₂, e₃ of T₀ -/
def tet : Fin 4 → EV 3 := Fin.cons 0 fun i => Pi.single i 1

/-- **Step "to a tetrahedron" (st:corner3).**
SOURCE: In words: let T₀ be the tetrahedron with the vertices 0, e₁, e₂, e₃. For each body D there are an
explicit A : S → GL₃(ℝ) and an explicit b with D ~ A T₀ + b.
HAND PROOF. Take a vertex a of D, a facet A₀ at a, and three neighbours b₁, b₂, b₃ of a: b₁, b₂ in A₀, and b₁, b₃ in the second facet at the edge a b₁. Cut off all vertices but a and its
neighbours by one cut near a, and again near the new vertex on the edge a b₁; the last body is a tetrahedron whose vertices are positive combinations of the
vectors of a, b₁, b₂, b₃, and a chain of cuts of tetrahedra joins it to the tetrahedron a, b₁, b₂, b₃. So D ~ conv(a, b₁, b₂, b₃) = A T₀ + b with b = a and A = (b₁ - a, b₂ - a, b₃ - a).
FIDELITY. F is any class of functions closed as the explicit functions are, S any non-empty set. The tetrahedron A T₀ + b has the vertices A t + b in the order of T₀. -/
theorem to_tetrahedron (hF : FunCls F) [Nonempty S] (B : Body F D) :
    ∃ (A : S → Matrix (Fin 3) (Fin 3) ℝ) (b : S → EV 3), (∀ i j, (fun y => A y i j) ∈ F) ∧ (∀ y, (A y).det ≠ 0) ∧ CV F b ∧ Rel F D fun y t => A y *ᵥ tet t + b y := by
  have y0 : S := Classical.arbitrary S
  have hV : Nonempty V := poly_ne (B.poly y0)
  obtain ⟨Φ, _, l, Z, P⟩ := B.famx hF
  have a : V := Classical.arbitrary V
  obtain ⟨A0, hA⟩ := fac_ne (Pol.sw (P.pol y0)) (by norm_num) a
  rw [dotProduct_comm] at hA
  obtain ⟨b1, b2, b3, A1, C⟩ := cor_ex P ((P.tab y0 A0 a).1 hA)
  obtain ⟨G, sl⟩ := slab_corner hF (h1_cv hF) P (fun y v => hat_h _) C
  let bb : Fin 3 → V := ![b1, b2, b3]
  let A : S → Matrix (Fin 3) (Fin 3) ℝ := fun y => Matrix.of fun i j => D y (bb j) i - D y a i
  have e : ∀ y t, hat (A y *ᵥ tet t + D y a) = (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) t := fun y t => by
    have h1 : ∀ j : Fin 3, A y *ᵥ Pi.single j 1 + D y a = D y (bb j) := fun j => by
      funext i; simp [A]
    refine Fin.cases ?_ (fun j => ?_) t
    · show hat (A y *ᵥ 0 + D y a) = hat (D y a); rw [mulVec_zero, zero_add]
    · show hat (A y *ᵥ Pi.single j 1 + D y a) = _; rw [h1]; fin_cases j <;> rfl
  refine ⟨A, fun y => D y a, fun i j => cls_sub hF (B.expl _ i) (B.expl _ i), fun y q => ?_, B.expl a, Rel.of hF ?_⟩
  · obtain ⟨z, z0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
    have hz' : ∀ j, z ⬝ᵥ D y (bb j) = z ⬝ᵥ D y a := fun j => by
      have : z ⬝ᵥ (fun i => D y (bb j) i - D y a i) = 0 := congrFun hz j
      rw [← sub_eq_zero, ← dotProduct_sub]; exact this
    have := G.sp y (up (-(z ⬝ᵥ D y a)) z) fun t => by
      refine Fin.cases ?_ (fun j => ?_) t
      · show up _ _ ⬝ᵥ hat (D y a) = 0; rw [hat, up_dot]; ring
      · have : (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) j.succ = hat (D y (bb j)) := by fin_cases j <;> rfl
        show up _ _ ⬝ᵥ (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) j.succ = 0
        rw [this, hat, up_dot, hz']; ring
    have e0 : up (-(z ⬝ᵥ D y a)) z = up 0 0 := this.trans (by funext i; refine Fin.cases rfl (fun j => rfl) i)
    exact z0 (up_inj e0).2
  · have : (fun y t => hat (A y *ᵥ tet t + D y a)) = fun y => (![hat (D y a), hat (D y b1), hat (D y b2), hat (D y b3)] : Fin 4 → EV 4) := funext fun y => funext fun t => e y t
    rw [this]; exact sl

end PaperM
