/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
straight. (1) The star fan. In the cone over F_j put the inner ray c_j and replace this cone by the cones of c_j and one 2-face A of F_j. The new table K' has the cones of K that contain no body, and the cones of c_j and A, with their faces. For each y each point of R^4 is a non-negative combination of the rays of one cone of K' in exactly one way. Existence: the point is in a cone of dimension 4 of the old fan; if this is the cone of F_j, go from the point in the direction -c_j to the boundary (`star_ex`). Uniqueness: two old cones meet in a common face, and their generators are independent, because an old cone of dimension 4 is simplicial and a proper face of the cone of F_j is in a triangle (`good_ind`); an old cone t meets the cone of F_j in a face, and a linear form of this face is positive at c_j, so the coefficients of the point in the star are 0 off t (`un12`); inside one star the coefficients are unique (`star_un`); two different bodies meet in 0 (`cell_le`). (2) A small enlargement. Move the rays p_ju to c_j + (1 + tau)(p_ju - c_j) and keep the other rays. The map that is linear on the cones of K' and moves the rays is the identity plus a map with a Lipschitz constant <= 1/2 for a small tau that is the same for all y, because S is compact. So it is a bijection, and the moved rays are again a complete simplicial fan with the table K' (`fan_move`). (3) The theorem `PT4.JqE.weld` (its proof is the printed one: transport, finitely many points, partition of unity, with a convex function at each point) takes a straight family for the enlarged bodies to an extension for the bodies themselves.

Definitions. `cone`: The cone of the vectors v_w, w in s. `IsFace`: a face of a cone: its points on which a linear form that is non-negative on the cone is 0 (the cone itself is a face). `IsFan`: a COMPLETE FAN with the generators v_w and the table K: K is the list of the sets of generators of the cones of the fan. `IsStraight`: One member of a straight family: a complete fan with the vertices of the bodies p_j among the generators, such that the cone over each body is a cone of the fan and all other cones of dimension 4 are simplicial. `Straight`: a STRAIGHT FAMILY over S: complete fans with one table of cones and with continuous rays. `Ks`: The table of the star fan: the cones that contain no body, and the cones of c_j and a 2-face of the body j.

=== STATEMENTS
* gen_mem : a ray of the fan in a cone of the fan is a generator of this cone
* star_ex : Each point of the cone is in the cone of c and one 2-face
* star_un : The coefficients are unique
* side : a cone of the fan that does not contain the body j: a form of the body j that is 0 at the common generators only
* good_ind : The generators of a cone that does not contain a body are independent
* body_top : a cone of the fan that contains a body is the cone of this body
* cell2 : a cell of the star with the body j
* cell_form : The form of the body j on a cell of the body j
* un11 : uniqueness, two cones without a body
* un12 : a point of a cone without a body and of a cell of the body j: the cell coefficients are on the cone
* star_bij : The star fan is complete and simplicial
* fan_move : a complete simplicial fan stays one after a small change of the rays, for all y in the compact space S at once
* straight : From a straight family to an extension. Note: `Cfg p m Z phi a c` is the structure for the normal form of the paper: sigma = 1, the origin p is the mean of the c_j (`bal`), phi_j = 1 is the hyperplane of F_j and the other bodies are on the side phi_j < 1, the forms ell_j = a_j(1 - phi_j) have the sum 1 (`az`, `a1`), all maps are continuous in y, `Fam` gives one face lattice for each j, `tri` says that the 2-faces are triangles. Here c_j is any continuous inner point of F_j; the paper has the mean of the vertices. `Straight p` is the definition of the paper, with the vertices p_ju as the generators of the rays through them; `IsFan` is the usual definition of a complete fan (pointed cones, faces, intersections, cover, each cone in a cone of dimension 4). `ExtM (Cn S) l g` is the notion of an extension: continuous vectors and forms in R^5 with one table, the F_j are the zero sets of the forms l_j, and they are pairwise disjoint. Differences: S is Hausdorff and not empty (in the paper S is a compact set of R^n; for an empty S nothing is to be proved); the proof uses the enlargement (2), so the polytope is not the one of the printed proof. No other hypothesis is added.
-/

/-! # Marked facet steps: straight family

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari Filter Topology

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.dupNamespace false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Straight

open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Jq

open PT4.Jp (ExtM)

section fans

variable {E : Type} [AddCommGroup E] [Module ℝ E] {W : Type} [Fintype W]

/-- the cone of the vectors v_w, w in s -/
def cone (v : W → E) (s : Set W) : Set E := {x | ∃ c : W → ℝ, (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ s → c w = 0) ∧ x = ∑ w, c w • v w}

/-- a face of a cone: its points on which a linear form that is non-negative on the cone is 0 (the cone itself is a face) -/
def IsFace (F C : Set E) : Prop := ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ φ x) ∧ F = {x ∈ C | φ x = 0}

/-- a COMPLETE FAN with the generators v_w and the table K: K is the list of the sets of generators of the cones of the fan -/
structure IsFan (v : W → E) (K : Set (Set W)) : Prop where
  /-- the cones contain no line -/
  pt : ∀ s ∈ K, ∀ x ∈ cone v s, -x ∈ cone v s → x = 0
  /-- each generator of a cone spans a ray of the fan -/
  ray : ∀ s ∈ K, ∀ w ∈ s, {w} ∈ K
  ne : ∀ w, {w} ∈ K → v w ≠ 0
  /-- the faces of a cone of the fan are the cones of the fan with a part of its generators -/
  faces : ∀ s ∈ K, ∀ F, IsFace F (cone v s) ↔ ∃ s' ∈ K, s' ⊆ s ∧ F = cone v s'
  /-- two cones meet in the common face with the common generators -/
  inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone v s ∩ cone v s' = cone v (s ∩ s')
  /-- the cones cover the space -/
  cover : ∀ x, ∃ s ∈ K, x ∈ cone v s
  /-- each cone is a part of a cone of full dimension -/
  top : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ Submodule.span ℝ (v '' t) = ⊤

variable {v : W → E} {K : Set (Set W)}

theorem cone_gen {s : Set W} {w : W} (hw : w ∈ s) : v w ∈ cone v s := by
  classical
  exact ⟨Pi.single w 1, fun w' => by by_cases h : w' = w <;> simp [Pi.single_apply, h], fun w' h => by
    have : w' ≠ w := fun q => h (q ▸ hw)
    simp [Pi.single_apply, this], by simp [Pi.single_apply]⟩

theorem cone_mono {s s' : Set W} (h : s ⊆ s') : cone v s ⊆ cone v s' := fun x ⟨c, c0, c1, e⟩ => ⟨c, c0, fun w hw => c1 w fun q => hw (h q), e⟩

/-- a ray of the fan in a cone of the fan is a generator of this cone -/
theorem gen_mem (P : IsFan v K) {t : Set W} (ht : t ∈ K) {w : W} (hw : {w} ∈ K) (h : v w ∈ cone v t) : w ∈ t := by
  by_contra q
  have e : ({w} : Set W) ∩ t = ∅ := by ext u; constructor
                                       · rintro ⟨rfl, h'⟩; exact q h'
                                       · exact fun h => h.elim
  have : v w ∈ cone v ({w} : Set W) ∩ cone v t := ⟨cone_gen rfl, h⟩
  rw [(P.inter _ hw _ ht).2, e] at this
  obtain ⟨c, -, c1, h⟩ := this
  exact P.ne w hw (by rw [h]; exact Finset.sum_eq_zero fun u _ => by rw [c1 u (fun q => q), zero_smul])

end fans

section straight

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]

/-- one member of a straight family: a complete fan with the vertices of the bodies p_j among the generators, such that the cone over each body is a cone of the fan and all other cones of dimension 4 are simplicial -/
structure IsStraight {W : Type} [Fintype W] (p : ∀ j, U j → EV 4) (v : W → EV 4) (K : Set (Set W)) (e : ∀ j, U j → W) : Prop where
  fan : IsFan v K
  val : ∀ j u, v (e j u) = p j u
  mem : ∀ j, Set.range (e j) ∈ K
  simp : ∀ s ∈ K, Submodule.span ℝ (v '' s) = ⊤ → (∀ j, s ≠ Set.range (e j)) → LinearIndependent ℝ fun i : s => v i.1

/-- a STRAIGHT FAMILY over S: complete fans with one table of cones and with continuous rays -/
def Straight (p : S → ∀ j, U j → EV 4) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (v : S → W → EV 4) (K : Set (Set W)) (e : ∀ j, U j → W), (∀ w a, Continuous fun y => v y w a) ∧ ∀ y, IsStraight (p y) (v y) K e

section star

variable {V Ψ : Type} [Fintype V] [Fintype Ψ] {x : V → EV 4} {l : Ψ → EV 4} {T : Ψ → V → Prop}

theorem sum_dot (r : EV 4) (b : V → ℝ) : r ⬝ᵥ ∑ v, b v • x v = ∑ v, b v * (r ⬝ᵥ x v) := by
  rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]

theorem tri_zero (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) (tri : ∀ A, {v | T A v}.ncard = 3) (A : Ψ) {b : V → ℝ} (hb : ∀ v, b v ≠ 0 → T A v) (s : ∑ v, b v • x v = 0) : ∀ v, b v = 0 := by
  classical
  have li : LinearIndependent ℝ fun v : {v // l A ⬝ᵥ x v = 0} => x v.1 := by
    refine fac_li P A ?_
    rw [show Nat.card {v // l A ⬝ᵥ x v = 0} = 3 from ?_]
    rw [← tri A]; exact Nat.card_congr (Equiv.subtypeEquivRight fun v => tb A v)
  have : Fintype {v // l A ⬝ᵥ x v = 0} := Fintype.ofFinite _
  have k := Fintype.linearIndependent_iff.1 li (fun v => b v.1) (by
    rw [← s]
    exact Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun v _ hv => by
      have : b v = 0 := by by_contra q; exact hv ⟨⟨v, (tb A v).2 (hb v q)⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
      rw [this, zero_smul]) fun _ _ => rfl)
  intro v
  by_contra q; exact q (k ⟨v, (tb A v).2 (hb v q)⟩)

/-- each point of the cone is in the cone of c and one 2-face -/
theorem star_ex (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) {c : EV 4} (hc : ∀ A, 0 < l A ⬝ᵥ c) {z : EV 4} (hz : InC x z) :
    ∃ (A : Ψ) (s : ℝ) (b : V → ℝ), 0 ≤ s ∧ (∀ v, 0 ≤ b v) ∧ (∀ v, b v ≠ 0 → T A v) ∧ z = s • c + ∑ v, b v • x v := by
  have : Nonempty Ψ := pol_neF (by norm_num) P
  obtain ⟨A, hA⟩ := Finite.exists_min fun A => (l A ⬝ᵥ z) / (l A ⬝ᵥ c)
  set s := (l A ⬝ᵥ z) / (l A ⬝ᵥ c) with hs
  have z0 : ∀ B, 0 ≤ l B ⬝ᵥ z := fun B => by
    obtain ⟨b, b0, rfl⟩ := hz; rw [sum_dot]; exact Finset.sum_nonneg fun v _ => mul_nonneg (b0 v) (P.nn B v)
  obtain ⟨b, b0, e⟩ := P.comp (z - s • c) fun B => by
    have := (le_div_iff₀ (hc B)).1 (hA B)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
  refine ⟨A, s, b, div_nonneg (z0 A) (hc A).le, b0, fun v hv => (tb A v).1 ?_, by rw [← e]; abel⟩
  have h : l A ⬝ᵥ (z - s • c) = 0 := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hs, div_mul_cancel₀ _ (hc A).ne', sub_self]
  rw [e, sum_dot] at h
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (b0 v) (P.nn A v)).1 h v (Finset.mem_univ v))).resolve_left hv

/-- the coefficients are unique -/
theorem star_un (P : Pol x l) (tb : ∀ A v, l A ⬝ᵥ x v = 0 ↔ T A v) (tri : ∀ A, {v | T A v}.ncard = 3) {c : EV 4} (hc : ∀ A, 0 < l A ⬝ᵥ c) {A A' : Ψ} {s s' : ℝ} {b b' : V → ℝ} (b0 : ∀ v, 0 ≤ b v) (b0' : ∀ v, 0 ≤ b' v)
    (h : ∀ v, b v ≠ 0 → T A v) (h' : ∀ v, b' v ≠ 0 → T A' v) (e : s • c + ∑ v, b v • x v = s' • c + ∑ v, b' v • x v) : s = s' ∧ b = b' := by
  have z : ∀ {A : Ψ} {b : V → ℝ}, (∀ v, b v ≠ 0 → T A v) → l A ⬝ᵥ ∑ v, b v • x v = 0 := fun {A b} h => by
    rw [sum_dot]; refine Finset.sum_eq_zero fun v _ => ?_
    by_cases q : b v = 0
    · rw [q, zero_mul]
    · rw [(tb A v).2 (h v q), mul_zero]
  have nn : ∀ (A : Ψ) {b : V → ℝ}, (∀ v, 0 ≤ b v) → 0 ≤ l A ⬝ᵥ ∑ v, b v • x v := fun A b b0 => by
    rw [sum_dot]; exact Finset.sum_nonneg fun v _ => mul_nonneg (b0 v) (P.nn A v)
  have q1 := congrArg (l A ⬝ᵥ ·) e
  have q2 := congrArg (l A' ⬝ᵥ ·) e
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at q1 q2
  rw [z h] at q1; rw [z h'] at q2
  have s1 : s' ≤ s := by have := nn A b0'; nlinarith [hc A]
  have s2 : s ≤ s' := by have := nn A' b0; nlinarith [hc A']
  have es : s = s' := le_antisymm s2 s1
  refine ⟨es, ?_⟩
  rw [es] at e q1
  have e' := add_left_cancel e
  have h2 : ∀ v, b' v ≠ 0 → T A v := fun v hv => (tb A v).1 (by
    have : l A ⬝ᵥ ∑ v, b' v • x v = 0 := by rw [← e']; exact z h
    rw [sum_dot] at this
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (b0' v) (P.nn A v)).1 this v (Finset.mem_univ v))).resolve_left hv)
  funext v
  refine sub_eq_zero.1 (tri_zero P tb tri A (b := fun v => b v - b' v) (fun v hv => ?_) ?_ v)
  · by_cases q : b v = 0
    · exact h2 v fun q' => hv (by rw [q, q', sub_self])
    · exact h v q
  · simp only [sub_smul, Finset.sum_sub_distrib, e', sub_self]

end star

variable {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

variable {W : Type} [Fintype W] {K : Set (Set W)} {e : ∀ j, U j → W}

theorem form_dot (ψ : EV 4 →ₗ[ℝ] ℝ) : ∃ r : EV 4, ∀ x, ψ x = r ⬝ᵥ x := by
  classical
  refine ⟨fun i => ψ (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (x i) : EV 4) = x i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

section one

variable (C : Cfg p m Z φ a c) {y : S} {v : W → EV 4} (H : IsStraight (p y) v K e)

include C H

theorem e_ray (j : J) (u : U j) : {e j u} ∈ K := H.fan.ray _ (H.mem j) _ ⟨u, rfl⟩

/-- a cone of the fan that does not contain the body j: a form of the body j that is 0 at the common generators only -/
theorem side {t : Set W} (ht : t ∈ K) {j : J} (hj : ¬ Set.range (e j) ⊆ t) : ∃ r : EV 4, (∀ u, 0 ≤ r ⬝ᵥ p y j u) ∧ (∀ u, r ⬝ᵥ p y j u = 0 ↔ e j u ∈ t) ∧ 0 < r ⬝ᵥ c j y ∧ ∃ A, ∀ u, e j u ∈ t → Z j A u := by
  obtain ⟨hi, -⟩ := H.fan.inter _ (H.mem j) _ ht
  obtain ⟨ψ, h1, h2⟩ := (H.fan.faces _ (H.mem j) _).2 ⟨_, hi, Set.inter_subset_left, rfl⟩
  obtain ⟨r, hr⟩ := form_dot ψ
  have r0 : ∀ u, 0 ≤ r ⬝ᵥ p y j u := fun u => by rw [← hr, ← H.val]; exact h1 _ (cone_gen ⟨u, rfl⟩)
  have rz : ∀ u, r ⬝ᵥ p y j u = 0 ↔ e j u ∈ t := fun u => by
    rw [← hr, ← H.val]
    have k : v (e j u) ∈ cone v (Set.range (e j) ∩ t) ↔ ψ (v (e j u)) = 0 := by
      rw [h2]; exact ⟨fun h => h.2, fun h => ⟨cone_gen ⟨u, rfl⟩, h⟩⟩
    rw [← k]
    exact ⟨fun h => (gen_mem H.fan hi (e_ray C H j u) h).2, fun h => cone_gen ⟨⟨u, rfl⟩, h⟩⟩
  obtain ⟨w, ⟨u0, rfl⟩, hu0⟩ := Set.not_subset.1 hj
  have P := (C.fam j).pol y
  have : Nonempty (Φ j) := pol_neF (by norm_num) P
  obtain ⟨A, hA⟩ := zero_fac P r0 (v0 := u0) (lt_of_le_of_ne (r0 u0) fun q => hu0 ((rz u0).1 q.symm))
  obtain ⟨b, b0, hb⟩ := C.inC y j
  have cz : r ⬝ᵥ c j y ≠ 0 := fun q => by
    rw [hb, sum_dot] at q
    have k := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (b0 u) (r0 u)).1 q
    have := C.inn y j A
    rw [hb, sum_dot, Finset.sum_eq_zero fun u hu => ?_] at this
    · exact lt_irrefl _ this
    · rcases mul_eq_zero.1 (k u hu) with h | h
      · rw [h, zero_mul]
      · rw [hA u h, mul_zero]
  refine ⟨r, r0, rz, lt_of_le_of_ne ?_ cz.symm, A, fun u hu => ((C.fam j).tab y A u).1 (hA u ((rz u).2 hu))⟩
  rw [hb, sum_dot]; exact Finset.sum_nonneg fun u _ => mul_nonneg (b0 u) (r0 u)

theorem e_inj : Function.Injective fun x : Σ j, U j => e x.1 x.2 := by
  rintro ⟨i, u⟩ ⟨j, w⟩ h
  have h : e i u = e j w := h
  have q : p y i u = p y j w := by rw [← H.val, ← H.val, h]
  by_cases ij : i = j
  · subst ij; rw [C.inj y i q]
  · have := C.lt y i j ij w
    rw [← q, C.one] at this; exact absurd this (lt_irrefl _)

/-- the generators of a cone that does not contain a body are independent -/
theorem good_ind {t : Set W} (ht : t ∈ K) (hj : ∀ j, ¬ Set.range (e j) ⊆ t) {b : W → ℝ} (hb : ∀ w, w ∉ t → b w = 0) (s : ∑ w, b w • v w = 0) : b = 0 := by
  classical
  obtain ⟨t', ht', tt, sp⟩ := H.fan.top t ht
  by_cases q : ∃ j, t' = Set.range (e j)
  · obtain ⟨j, rfl⟩ := q
    obtain ⟨-, -, -, -, A, hA⟩ := side C H ht (hj j)
    have ei : Function.Injective (e j) := fun u w h => by
      have := e_inj C H (a₁ := ⟨j, u⟩) (a₂ := ⟨j, w⟩) h
      simpa using this
    have k := tri_zero ((C.fam j).pol y) ((C.fam j).tab y) (C.tri j) A (b := fun u => b (e j u)) (fun u hu => hA u (by by_contra r; exact hu (hb _ r))) (by
      rw [← s]
      refine Finset.sum_of_injOn (e j) ei.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun u _ => by rw [H.val]
      rw [hb w fun r => ?_, zero_smul]
      obtain ⟨u, rfl⟩ := tt r; exact hw ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩)
    funext w
    by_cases r : w ∈ t
    · obtain ⟨u, rfl⟩ := tt r; exact k u
    · exact hb w r
  · push Not at q
    have li := H.simp t' ht' sp q
    have : Fintype t' := Fintype.ofFinite _
    have k := Fintype.linearIndependent_iff.1 li (fun w => b w.1) (by
      rw [← s]
      exact Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => by
        rw [hb w fun r => hw ⟨⟨w, tt r⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩, zero_smul]) fun _ _ => rfl)
    funext w
    by_cases r : w ∈ t
    · exact k ⟨w, tt r⟩
    · exact hb w r

/-- a cone of the fan that contains a body is the cone of this body -/
theorem body_top {t : Set W} (ht : t ∈ K) {j : J} (hj : Set.range (e j) ⊆ t) : t = Set.range (e j) := by
  refine Set.Subset.antisymm (fun w hw => ?_) hj
  obtain ⟨ψ, h1, h2⟩ := (H.fan.faces t ht _).2 ⟨_, H.mem j, hj, rfl⟩
  have z : ψ = 0 := by
    have P := (C.fam j).pol y
    obtain ⟨r, hr⟩ := form_dot ψ
    have rz : ∀ u, r ⬝ᵥ p y j u = 0 := fun u => by
      have : v (e j u) ∈ cone v (Set.range (e j)) := cone_gen ⟨u, rfl⟩
      rw [h2] at this
      rw [← hr, ← H.val]; exact this.2
    -- r is a multiple of each facet form
    have : Nonempty (Φ j) := pol_neF (by norm_num) P
    obtain ⟨A⟩ := this
    obtain ⟨k, hk⟩ := P.kf A r fun u _ => rz u
    obtain ⟨u, hu⟩ := P.nz A
    have := rz u
    rw [hk, smul_dotProduct, smul_eq_mul] at this
    have k0 := (mul_eq_zero.1 this).resolve_right hu.ne'
    refine LinearMap.ext fun x => ?_
    rw [hr, hk, k0, zero_smul, zero_dotProduct]; rfl
  have : v w ∈ cone v (Set.range (e j)) := by rw [h2]; exact ⟨cone_gen hw, by rw [z]; rfl⟩
  exact gen_mem H.fan (H.mem j) (H.fan.ray t ht w hw) this

end one

/-- the table of the star fan: the cones that contain no body, and the cones of c_j and a 2-face of the body j -/
def Ks (K : Set (Set W)) (e : ∀ j, U j → W) (Z : ∀ j, Φ j → U j → Prop) : Set (Set (J ⊕ W)) :=
  {s | (∃ t ∈ K, (∀ j, ¬ Set.range (e j) ⊆ t) ∧ s ⊆ Sum.inr '' t) ∨ ∃ (j : J) (A : Φ j), s ⊆ insert (.inl j) ((fun u => .inr (e j u)) '' {u | Z j A u})}

section one

variable (C : Cfg p m Z φ a c) {y : S} {v : W → EV 4} (H : IsStraight (p y) v K e)

include C H

theorem range_cone {j : J} {z : EV 4} : z ∈ cone v (Set.range (e j)) ↔ InC (p y j) z := by
  classical
  have ei : Function.Injective (e j) := fun u w h => by
    have := e_inj C H (a₁ := ⟨j, u⟩) (a₂ := ⟨j, w⟩) h
    simpa using this
  constructor
  · rintro ⟨b, b0, b1, rfl⟩
    refine ⟨fun u => b (e j u), fun u => b0 _, ?_⟩
    symm
    refine Finset.sum_of_injOn (e j) ei.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun u _ => by rw [H.val]
    rw [b1 w fun ⟨u, hu⟩ => hw ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), hu⟩, zero_smul]
  · rintro ⟨b, b0, rfl⟩
    refine ⟨fun w => ∑ u, if e j u = w then b u else 0, fun w => Finset.sum_nonneg fun u _ => by split_ifs; exacts [b0 u, le_rfl], fun w hw => Finset.sum_eq_zero fun u _ => if_neg fun q => hw ⟨u, q⟩, ?_⟩
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [ite_smul, H.val]

/-- a cell of the star with the body j -/
theorem cell2 {j : J} {A : Φ j} {b : J ⊕ W → ℝ} (h : {i | b i ≠ 0} ⊆ insert (.inl j) ((fun u => (.inr (e j u) : J ⊕ W)) '' {u | Z j A u})) :
    ∑ i, b i • (Sum.elim (fun j => c j y) v) i = b (.inl j) • c j y + ∑ u, b (.inr (e j u)) • p y j u := by
  classical
  have ei : Function.Injective (e j) := fun u w h => by
    have := e_inj C H (a₁ := ⟨j, u⟩) (a₂ := ⟨j, w⟩) h
    simpa using this
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_eq_single j (fun i _ ij => ?_) fun q => absurd (Finset.mem_univ j) q
    have : b (.inl i) = 0 := by
      by_contra q
      rcases h q with r | ⟨u, -, r⟩
      · exact ij (Sum.inl_injective r)
      · cases r
    rw [this, zero_smul]
  · symm
    refine Finset.sum_of_injOn (e j) ei.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun u _ => by simp [H.val]
    have : b (.inr w) = 0 := by
      by_contra q
      rcases h q with r | ⟨u, -, r⟩
      · cases r
      · exact hw ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), Sum.inr_injective r⟩
    rw [this, zero_smul]

theorem cell1 {t : Set W} {b : J ⊕ W → ℝ} (h : {i | b i ≠ 0} ⊆ Sum.inr '' t) : ∑ i, b i • (Sum.elim (fun j => c j y) v) i = ∑ w, b (.inr w) • v w := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add]; · rfl
  intro i _
  have : b (.inl i) = 0 := by
    by_contra q
    obtain ⟨u, -, r⟩ := h q; cases r
  rw [this, zero_smul]

/-- the form of the body j on a cell of the body j -/
theorem cell_form {j : J} {s : ℝ} {b : U j → ℝ} : φ j y ⬝ᵥ (s • c j y + ∑ u, b u • p y j u) = s + ∑ u, b u := by
  rw [dotProduct_add, dotProduct_smul, C.oc, smul_eq_mul, mul_one, sum_dot]
  congr 1; exact Finset.sum_congr rfl fun u _ => by rw [C.one, mul_one]

theorem c_lt {i j : J} (ij : i ≠ j) : φ i y ⬝ᵥ c j y < 1 := by
  obtain ⟨b, b0, hb⟩ := C.inC y j
  have s1 : ∑ u, b u = 1 := by
    have := C.oc y j
    rw [hb, sum_dot] at this
    rw [← this]; exact Finset.sum_congr rfl fun u _ => by rw [C.one, mul_one]
  have : ∃ u ∈ Finset.univ, 0 < b u := by
    by_contra q; push Not at q
    have := Finset.sum_nonpos q
    linarith
  obtain ⟨u, -, hu⟩ := this
  rw [hb, sum_dot, ← s1]
  exact Finset.sum_lt_sum (fun u _ => by nlinarith [b0 u, C.lt y i j ij u]) ⟨u, Finset.mem_univ _, by nlinarith [C.lt y i j ij u]⟩

theorem cell_le {i j : J} (ij : i ≠ j) {s : ℝ} {b : U j → ℝ} (s0 : 0 ≤ s) (b0 : ∀ u, 0 ≤ b u) (h : s + ∑ u, b u ≤ φ i y ⬝ᵥ (s • c j y + ∑ u, b u • p y j u)) : s = 0 ∧ b = 0 := by
  have h1 := c_lt C H (y := y) ij
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, sum_dot] at h
  have h2 : ∑ u, b u * (φ i y ⬝ᵥ p y j u) ≤ ∑ u, b u := Finset.sum_le_sum fun u _ => by nlinarith [b0 u, C.lt y i j ij u]
  have s1 : s = 0 := by nlinarith
  refine ⟨s1, ?_⟩
  funext u
  have h3 : ∑ u, b u * (1 - φ i y ⬝ᵥ p y j u) = ∑ u, b u - ∑ u, b u * (φ i y ⬝ᵥ p y j u) := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
  have nn : ∀ u, 0 ≤ b u * (1 - φ i y ⬝ᵥ p y j u) := fun u => mul_nonneg (b0 u) (by linarith [C.lt y i j ij u])
  have h4 : ∑ u, b u * (1 - φ i y ⬝ᵥ p y j u) = 0 := le_antisymm (by rw [h3]; rw [s1] at h; linarith) (Finset.sum_nonneg fun u _ => nn u)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => nn u).1 h4 u (Finset.mem_univ u)
  exact (mul_eq_zero.1 this).resolve_right (by linarith [C.lt y i j ij u])

theorem inr_supp {t : Set W} {b : J ⊕ W → ℝ} (h : {i | b i ≠ 0} ⊆ Sum.inr '' t) : (∀ j, b (.inl j) = 0) ∧ ∀ w, w ∉ t → b (.inr w) = 0 := by
  constructor
  · intro j; by_contra q; obtain ⟨u, -, r⟩ := h q; cases r
  · intro w hw; by_contra q; obtain ⟨u, hu, r⟩ := h q; exact hw (Sum.inr_injective r ▸ hu)

/-- uniqueness, two cones without a body -/
theorem un11 {b b' : J ⊕ W → ℝ} (b0 : ∀ i, 0 ≤ b i) (b0' : ∀ i, 0 ≤ b' i) {t t' : Set W} (ht : t ∈ K) (hj : ∀ j, ¬ Set.range (e j) ⊆ t) (ht' : t' ∈ K) (hj' : ∀ j, ¬ Set.range (e j) ⊆ t')
    (h : {i | b i ≠ 0} ⊆ Sum.inr '' t) (h' : {i | b' i ≠ 0} ⊆ Sum.inr '' t') (q : ∑ w, b (.inr w) • v w = ∑ w, b' (.inr w) • v w) : b = b' := by
  obtain ⟨z, s⟩ := inr_supp C H h
  obtain ⟨z', s'⟩ := inr_supp C H h'
  have mem : ∑ w, b (.inr w) • v w ∈ cone v t ∩ cone v t' := ⟨⟨_, fun w => b0 _, s, rfl⟩, by rw [q]; exact ⟨_, fun w => b0' _, s', rfl⟩⟩
  rw [(H.fan.inter _ ht _ ht').2] at mem
  obtain ⟨d, d0, d1, hd⟩ := mem
  have k1 := good_ind C H ht hj (b := fun w => b (.inr w) - d w) (fun w hw => by rw [s w hw, d1 w fun r => hw r.1, sub_self]) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [hd, sub_self])
  have k2 := good_ind C H ht' hj' (b := fun w => b' (.inr w) - d w) (fun w hw => by rw [s' w hw, d1 w fun r => hw r.2, sub_self]) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← q, hd, sub_self])
  funext i
  rcases i with j | w
  · rw [z, z']
  · have e1 := congrFun k1 w; have e2 := congrFun k2 w
    simp only [Pi.zero_apply] at e1 e2; linarith

/-- a point of a cone without a body and of a cell of the body j: the cell coefficients are on the cone -/
theorem un12 {b b' : J ⊕ W → ℝ} (b0 : ∀ i, 0 ≤ b i) (b0' : ∀ i, 0 ≤ b' i) {t : Set W} (ht : t ∈ K) (hj : ∀ j, ¬ Set.range (e j) ⊆ t) {j : J} {A : Φ j}
    (h : {i | b i ≠ 0} ⊆ Sum.inr '' t) (h' : {i | b' i ≠ 0} ⊆ insert (.inl j) ((fun u => (.inr (e j u) : J ⊕ W)) '' {u | Z j A u})) (q : ∑ w, b (.inr w) • v w = b' (.inl j) • c j y + ∑ u, b' (.inr (e j u)) • p y j u) :
    {i | b' i ≠ 0} ⊆ Sum.inr '' t := by
  obtain ⟨z, s⟩ := inr_supp C H h
  obtain ⟨r, r0, rz, rc, -⟩ := side C H ht (hj j)
  have mem : ∑ w, b (.inr w) • v w ∈ cone v (Set.range (e j)) ∩ cone v t := by
    refine ⟨(range_cone C H).2 ?_, ⟨_, fun w => b0 _, s, rfl⟩⟩
    rw [q]
    exact ((C.inC y j).smul (b0' _)).add ⟨_, fun u => b0' _, rfl⟩
  rw [(H.fan.inter _ (H.mem j) _ ht).2] at mem
  obtain ⟨d, d0, d1, hd⟩ := mem
  have x0 : r ⬝ᵥ ∑ w, b (.inr w) • v w = 0 := by
    rw [hd, dotProduct_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases k : w ∈ Set.range (e j) ∩ t
    · obtain ⟨⟨u, rfl⟩, hu⟩ := k
      rw [dotProduct_smul, H.val, (rz u).2 hu, smul_zero]
    · rw [d1 w k, zero_smul, dotProduct_zero]
  rw [q, dotProduct_add, dotProduct_smul, smul_eq_mul, sum_dot] at x0
  have n1 := mul_nonneg (b0' (.inl j)) rc.le
  have n2 : ∀ u, 0 ≤ b' (.inr (e j u)) * (r ⬝ᵥ p y j u) := fun u => mul_nonneg (b0' _) (r0 u)
  have n3 := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => n2 u
  have a1 : b' (.inl j) = 0 := (mul_eq_zero.1 (by linarith : b' (.inl j) * (r ⬝ᵥ c j y) = 0)).resolve_right rc.ne'
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => n2 u).1 (by linarith)
  intro i hi
  rcases h' hi with k | ⟨u, -, k⟩
  · rw [k] at hi; exact absurd a1 hi
  · have k : Sum.inr (e j u) = i := k
    rw [← k] at hi ⊢
    exact ⟨_, (rz u).1 ((mul_eq_zero.1 (a2 u (Finset.mem_univ u))).resolve_left hi), rfl⟩

theorem supp2 {j : J} {A : Φ j} {b : J ⊕ W → ℝ} (h : {i | b i ≠ 0} ⊆ insert (.inl j) ((fun u => (.inr (e j u) : J ⊕ W)) '' {u | Z j A u})) : ∀ u, b (.inr (e j u)) ≠ 0 → Z j A u := fun u hu => by
  rcases h hu with k | ⟨u', hu', k⟩
  · cases k
  · have := e_inj C H (a₁ := ⟨j, u'⟩) (a₂ := ⟨j, u⟩) (Sum.inr_injective k)
    have : u' = u := by simpa using this
    exact this ▸ hu'

/-- the star fan is complete and simplicial -/
theorem star_bij : Function.Bijective fun b : Ck (Ks K e Z) => ∑ i, b.1 i • (Sum.elim (fun j => c j y) v) i := by
  constructor
  · rintro ⟨b, b0, hb⟩ ⟨b', b0', hb'⟩ q
    apply Subtype.ext
    show b = b'
    replace q : ∑ i, b i • (Sum.elim (fun j => c j y) v) i = ∑ i, b' i • (Sum.elim (fun j => c j y) v) i := q
    rcases hb with ⟨t, ht, hj, h⟩ | ⟨j, A, h⟩ <;> rcases hb' with ⟨t', ht', hj', h'⟩ | ⟨j', A', h'⟩
    · rw [cell1 C H h, cell1 C H h'] at q
      exact un11 C H b0 b0' ht hj ht' hj' h h' q
    · rw [cell1 C H h, cell2 C H h'] at q
      have k := un12 C H b0 b0' ht hj h h' q
      rw [← cell2 C H h', cell1 C H k] at q
      exact un11 C H b0 b0' ht hj ht hj h k q
    · rw [cell2 C H h, cell1 C H h'] at q
      have k := un12 C H b0' b0 ht' hj' h' h q.symm
      rw [← cell2 C H h, cell1 C H k] at q
      exact un11 C H b0 b0' ht' hj' ht' hj' k h' q
    · rw [cell2 C H h, cell2 C H h'] at q
      by_cases jj : j = j'
      · subst jj
        obtain ⟨k1, k2⟩ := star_un ((C.fam j).pol y) ((C.fam j).tab y) (C.tri j) (C.inn y j) (fun u => b0 (.inr (e j u))) (fun u => b0' (.inr (e j u))) (supp2 C H h) (supp2 C H h') q
        funext i
        by_cases r : i ∈ insert (.inl j) (Set.range fun u => (.inr (e j u) : J ⊕ W))
        · rcases r with rfl | ⟨u, rfl⟩
          · exact k1
          · exact congrFun k2 u
        · have z : ∀ {b : J ⊕ W → ℝ} {A}, {i | b i ≠ 0} ⊆ insert (.inl j) ((fun u => (.inr (e j u) : J ⊕ W)) '' {u | Z j A u}) → b i = 0 := fun {b A} h => by
            by_contra k
            rcases h k with l | ⟨u, -, l⟩
            · exact r (Or.inl l)
            · exact r (Or.inr ⟨u, l⟩)
          rw [z h, z h']
      · have f1 := congrArg (φ j y ⬝ᵥ ·) q
        have f2 := congrArg (φ j' y ⬝ᵥ ·) q
        simp only [cell_form C H] at f1 f2
        have g1 : b (.inl j) + ∑ u, b (.inr (e j u)) ≤ b' (.inl j') + ∑ u, b' (.inr (e j' u)) := by
          rw [f1]
          by_contra k; push Not at k
          have := cell_le C H jj (b0' _) (fun u => b0' (.inr (e j' u))) k.le
          rw [this.1, show (fun u => b' (.inr (e j' u))) = 0 from this.2] at k
          have z : ∀ u, b' (.inr (e j' u)) = 0 := fun u => congrFun this.2 u
          simp [z] at k
        obtain ⟨z1, z2⟩ := cell_le C H (Ne.symm jj) (b0 _) (fun u => b0 (.inr (e j u))) (by rw [f2]; exact g1)
        have z2 : ∀ u, b (.inr (e j u)) = 0 := fun u => congrFun z2 u
        obtain ⟨z1', z2'⟩ := cell_le C H jj (b0' _) (fun u => b0' (.inr (e j' u))) (by rw [← f1]; simp only [z1, z2, Finset.sum_const_zero, add_zero] at f2 ⊢; simp only [zero_smul, Finset.sum_const_zero, add_zero, dotProduct_zero] at f2; exact f2.symm.le)
        have z2' : ∀ u, b' (.inr (e j' u)) = 0 := fun u => congrFun z2' u
        have k1 : ∀ i, b i = 0 := fun i => by
          by_contra k
          rcases h k with l | ⟨u, -, l⟩
          · rw [l] at k; exact k z1
          · rw [← l] at k; exact k (z2 u)
        have k2 : ∀ i, b' i = 0 := fun i => by
          by_contra k
          rcases h' k with l | ⟨u, -, l⟩
          · rw [l] at k; exact k z1'
          · rw [← l] at k; exact k (z2' u)
        funext i; rw [k1, k2]
  · classical
    intro x
    obtain ⟨t, ht, hx⟩ := H.fan.cover x
    by_cases q : ∃ j, Set.range (e j) ⊆ t
    · obtain ⟨j, hj⟩ := q
      rw [body_top C H ht hj, range_cone C H] at hx
      obtain ⟨A, s, b, s0, b0, hb, rfl⟩ := star_ex ((C.fam j).pol y) ((C.fam j).tab y) (C.inn y j) hx
      have ei : Function.Injective (e j) := fun u w h => by
        have := e_inj C H (a₁ := ⟨j, u⟩) (a₂ := ⟨j, w⟩) h
        simpa using this
      let d : J ⊕ W → ℝ := Sum.elim (fun i => if i = j then s else 0) fun w => ∑ u, if e j u = w then b u else 0
      have dv : ∀ u, d (.inr (e j u)) = b u := fun u => by
        show ∑ u', (if e j u' = e j u then b u' else 0) = b u
        rw [Finset.sum_eq_single u (fun u' _ h => if_neg fun q => h (ei q)) fun h => absurd (Finset.mem_univ u) h, if_pos rfl]
      have sd : {i | d i ≠ 0} ⊆ insert (.inl j) ((fun u => (.inr (e j u) : J ⊕ W)) '' {u | Z j A u}) := by
        rintro (i | w) hi
        · left
          by_contra r
          exact hi (if_neg fun q => r (by rw [q]))
        · right
          obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
          by_cases r : e j u = w
          · rw [if_pos r] at hu; exact ⟨u, hb u hu, by rw [← r]⟩
          · exact absurd (if_neg r) hu
      refine ⟨⟨d, fun i => ?_, Or.inr ⟨j, A, sd⟩⟩, ?_⟩
      · rcases i with i | w
        · show 0 ≤ if i = j then s else 0
          split_ifs; exacts [s0, le_rfl]
        · exact Finset.sum_nonneg fun u _ => by split_ifs; exacts [b0 u, le_rfl]
      · show ∑ i, d i • (Sum.elim (fun j => c j y) v) i = _
        rw [cell2 C H sd]
        simp only [dv]
        rw [show d (.inl j) = s from if_pos rfl]
    · push Not at q
      obtain ⟨b, b0, b1, rfl⟩ := hx
      have sd : {i | (Sum.elim (fun _ : J => (0 : ℝ)) b) i ≠ 0} ⊆ Sum.inr '' t := by
        rintro (i | w) hi
        · exact absurd rfl hi
        · exact ⟨w, by by_contra r; exact hi (b1 w r), rfl⟩
      refine ⟨⟨Sum.elim (fun _ => 0) b, fun i => ?_, Or.inl ⟨t, ht, q, sd⟩⟩, ?_⟩
      · rcases i with i | w; exacts [le_rfl, b0 w]
      · exact cell1 C H sd

end one

/-! ### A small change of the rays -/
/-- a complete simplicial fan stays one after a small change of the rays, for all y in the compact space S at once -/
theorem fan_move [CompactSpace S] {V : Type} [Fintype V] {K : Set (Set V)} (k1 : ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K) {w d : S → V → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) (cd : ∀ i, CV (Cn S) fun y => d y i)
    (bi : ∀ y, Function.Bijective fun a : Ck K => ∑ i, a.1 i • w y i) : ∃ τ : ℝ, 0 < τ ∧ ∀ y, Function.Bijective fun a : Ck K => ∑ i, a.1 i • (w y i + τ • d y i) := by
  classical
  have ind : ∀ s ∈ K, ∀ y v, (∀ i, i ∉ s → v i = 0) → Sh w y v = 0 → v = 0 := fun s hs y v => fan_ind k1 y (bi y).1 hs v
  have h1 : ∀ s : Set V, ∃ μ : ℝ, 0 < μ ∧ (s ∈ K → ∀ y v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖) := fun s => by
    by_cases hs : s ∈ K
    · obtain ⟨μ, m0, h⟩ := sh_low cw (ind s hs); exact ⟨μ, m0, fun _ => h⟩
    · exact ⟨1, one_pos, fun q => absurd q hs⟩
  choose μ' m0' hμ' using h1
  obtain ⟨s0, hs0⟩ := Finite.exists_min μ'
  set μ := μ' s0
  have m0 : 0 < μ := m0' s0
  have hμ : ∀ s ∈ K, ∀ y v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖ := fun s hs y v hv => (mul_le_mul_of_nonneg_right (hs0 s) (norm_nonneg v)).trans (hμ' s hs y v hv)
  -- one bound for d
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y (v : V → ℝ), ‖Sh d y v‖ ≤ M * ‖v‖ := by
    have h : ∀ i, ∃ M : ℝ, ∀ y, ‖d y i‖ ≤ M := fun i => by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y => d y i) (continuous_pi fun a => cd i a).continuousOn
      exact ⟨M, fun y => hM y trivial⟩
    choose M hM using h
    refine ⟨∑ i, M i, fun y v => ?_⟩
    rw [sh_ap, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hM i y) (norm_le_pi_norm v i) (norm_nonneg _) ((norm_nonneg _).trans (hM i y))
  have M0 : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hM' : ∀ y (v : V → ℝ), ‖Sh d y v‖ ≤ max M 1 * ‖v‖ := fun y v => (hM y v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set τ := μ / (2 * max M 1) with ht
  have t0 : 0 < τ := by positivity
  have tM : τ * max M 1 = μ / 2 := by rw [ht]; field_simp
  refine ⟨τ, t0, fun y => ?_⟩
  let ρ := (Equiv.ofBijective _ (bi y)).symm
  have hρ : ∀ x, Sh w y (ρ x).1 = x := fun x => by rw [sh_ap]; exact (Equiv.ofBijective _ (bi y)).apply_symm_apply x
  have hρ' : ∀ s ∈ K, ∀ a ∈ PT4.Jq.Co s, (ρ (Sh w y a)).1 = a := fun s hs a ha => by
    have mK : {i | a i ≠ 0} ∈ K := k1 s hs _ fun i hi => by by_contra q; exact hi (ha.2 i q)
    have : ρ (Sh w y a) = (⟨a, ha.1, mK⟩ : Ck K) := (Equiv.symm_apply_eq _).2 (sh_ap w y a)
    rw [this]
  have hg : ∀ x x', ‖τ • Sh d y (ρ x').1 - τ • Sh d y (ρ x).1‖ ≤ 1 / 2 * ‖x' - x‖ := by
    refine lip_cover (ι := {s // s ∈ K}) (C := fun s => Sh w y '' PT4.Jq.Co s.1) (f := fun x => τ • Sh d y (ρ x).1) (fun s => sh_closed m0 y (hμ s.1 s.2 y)) (fun x => ?_) (by positivity) fun s => ?_
    · exact ⟨⟨_, (ρ x).2.2⟩, (ρ x).1, ⟨(ρ x).2.1, fun i hi => not_not.1 hi⟩, hρ x⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      rw [hρ' s.1 s.2 a ha, hρ' s.1 s.2 a' ha', ← map_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg t0.le]
      have l1 := hμ s.1 s.2 y (a' - a) fun i hi => by rw [Pi.sub_apply, ha.2 i hi, ha'.2 i hi, sub_zero]
      calc _ ≤ τ * (max M 1 * ‖a' - a‖) := mul_le_mul_of_nonneg_left (hM' y _) t0.le
        _ = 1 / 2 * (μ * ‖a' - a‖) := by rw [← mul_assoc, tM]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left l1 (by norm_num)
  have key := bij_pert (E := EV 4) (F := EV 4) (Ψ := id) (n := 1) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) Function.bijective_id (fun x x' => by simp) (g := fun x => τ • Sh d y (ρ x).1) fun x x' => hg x' x
  have := key.comp (Equiv.ofBijective _ (bi y)).bijective
  convert this using 1
  funext a
  have q : ρ (Equiv.ofBijective _ (bi y) a) = a := Equiv.symm_apply_apply _ a
  simp only [Function.comp_apply, id]
  rw [q, sh_ap, Finset.smul_sum]
  simp only [Equiv.ofBijective_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_add, smul_comm]

/-- FROM A STRAIGHT FAMILY TO AN EXTENSION.
SOURCE. In plain words: S is compact; F is a
family of systems of m >= 2 disjoint 3-dimensional bodies F_1(y), .., F_m(y), whose 2-faces are triangles. If there is a straight family over S (complete fans of R^4 with one
table of cones and continuous rays, in which the cones over the F_j(y) are cones and all other cones of dimension 4 are simplicial), then F has an extension: a continuous family
of 4-polytopes with one face lattice that has the F_j(y) as facets.
HAND PROOF. (1) The star fan. In the cone over F_j put the inner ray c_j and replace this cone by the cones of c_j and one 2-face A of F_j. The new table K' has the
cones of K that contain no body, and the cones of c_j and A, with their faces. For each y each point of R^4 is a non-negative combination of the rays of one cone of K' in exactly
one way. Existence: the point is in a cone of dimension 4 of the old fan; if this is the cone of F_j, go from the point in the direction -c_j to the boundary (`star_ex`).
Uniqueness: two old cones meet in a common face, and their generators are independent, because an old cone of dimension 4 is simplicial and a proper face of the cone of
F_j is in a triangle (`good_ind`); an old cone t meets the cone of F_j in a face, and a linear form of this face is positive at c_j, so the coefficients of the point in the star are 0 off t
(`un12`); inside one star the coefficients are unique (`star_un`); two different bodies meet in 0 (`cell_le`).
(2) A small enlargement. Move the rays p_ju to c_j + (1 + tau)(p_ju - c_j) and keep the other rays. The map that is linear on the cones of K' and moves the rays is the identity
plus a map with a Lipschitz constant <= 1/2 for a small tau that is the same for all y, because S is compact. So it is a bijection, and the moved rays are again a complete simplicial fan with the
table K' (`fan_move`).
(3) The theorem `PT4.JqE.weld` (its proof is the printed one: transport, finitely many points, partition of unity, with a convex function at each point) takes a straight family for the enlarged bodies to an
extension for the bodies themselves.
FIDELITY. `Cfg p m Z phi a c` is the structure for the normal form of the paper: sigma = 1, the origin p is the mean of the c_j (`bal`), phi_j = 1 is the hyperplane of F_j and the
other bodies are on the side phi_j < 1, the forms ell_j = a_j(1 - phi_j) have the sum 1 (`az`, `a1`), all maps are continuous in y, `Fam` gives one face lattice for each j, `tri` says that the 2-faces are triangles.
Here c_j is any continuous inner point of F_j; the paper has the mean of the vertices. `Straight p` is the definition of the paper, with the vertices p_ju as the generators of the rays through them; `IsFan` is the usual definition of a
complete fan (pointed cones, faces, intersections, cover, each cone in a cone of dimension 4). `ExtM (Cn S) l g` is the notion of an extension: continuous vectors and forms in R^5 with one table, the F_j are the zero sets of the forms
l_j, and they are pairwise disjoint. Differences: S is Hausdorff and not empty (in the paper S is a compact set of R^n; for an empty S nothing is to be proved); the proof uses the enlargement (2), so the polytope is not
the one of the printed proof. No other hypothesis is added. -/
theorem straight [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (H : Straight p) : ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v) := by
  classical
  obtain ⟨W, _, v, K, e, cv, H⟩ := H
  obtain ⟨y0⟩ := ‹Nonempty S›
  have ei := e_inj C (H y0)
  have k1 : ∀ s ∈ Ks K e Z, ∀ s' ⊆ s, s' ∈ Ks K e Z := by
    rintro s (⟨t, ht, hj, h⟩ | ⟨j, A, h⟩) s' hs
    · exact Or.inl ⟨t, ht, hj, hs.trans h⟩
    · exact Or.inr ⟨j, A, hs.trans h⟩
  let d : S → J ⊕ W → EV 4 := fun y => Sum.elim (fun _ => 0) fun w => if h : ∃ x : Σ j, U j, e x.1 x.2 = w then p y h.choose.1 h.choose.2 - c h.choose.1 y else 0
  have dv : ∀ y j u, d y (.inr (e j u)) = p y j u - c j y := fun y j u => by
    have h : ∃ x : Σ j, U j, e x.1 x.2 = e j u := ⟨⟨j, u⟩, rfl⟩
    have q : h.choose = ⟨j, u⟩ := ei h.choose_spec
    show (if h : ∃ x : Σ j, U j, e x.1 x.2 = e j u then p y h.choose.1 h.choose.2 - c h.choose.1 y else 0) = _
    rw [dif_pos h, q]
  have cd : ∀ i, CV (Cn S) fun y => d y i := by
    rintro (i | w) b
    · exact continuous_const
    · show Continuous fun y => (if h : ∃ x : Σ j, U j, e x.1 x.2 = w then p y h.choose.1 h.choose.2 - c h.choose.1 y else 0 : EV 4) b
      split_ifs with h
      · exact ((C.fam _).xr _ b).sub (C.cc _ b)
      · exact continuous_const
  obtain ⟨τ, t0, bi⟩ := fan_move k1 (w := fun y => Sum.elim (fun j => c j y) (v y)) (d := d) (by
    rintro (i | w) b
    · exact C.cc i b
    · exact cv w b) cd fun y => star_bij C (H y)
  have F : Fan (hc p c (1 + τ)) c Z := by
    refine ⟨J ⊕ W, inferInstance, Ks K e Z, fun y i => Sum.elim (fun j => c j y) (v y) i + τ • d y i, .inl, fun j u => .inr (e j u), k1, ?_, bi, fun y j => ?_, fun y j u => ?_, fun j A => Or.inr ⟨j, A, subset_rfl⟩⟩
    · rintro (i | w) b
      · exact (C.cc i b).add (continuous_const.mul (cd (.inl i) b))
      · exact (cv w b).add (continuous_const.mul (cd (.inr w) b))
    · show c j y + τ • (0 : EV 4) = _
      rw [smul_zero, add_zero]
    · show v y (e j u) + τ • d y (.inr (e j u)) = c j y + (1 + τ) • (p y j u - c j y)
      rw [dv, (H y).val, add_smul, one_smul]; abel
  have : Nonempty S := ⟨y0⟩
  refine PT4.JqE.weld S J U Φ p m Z φ a c τ J2 C t0 (fan_str F (fun y j u w h => ?_) fun y j u h => ?_)
  · have h : c j y + (1 + τ) • (p y j u - c j y) = c j y + (1 + τ) • (p y j w - c j y) := h
    have := smul_right_injective (EV 4) (by positivity : (1 + τ : ℝ) ≠ 0) (add_left_cancel h)
    exact C.inj y j (sub_left_injective this)
  · have h : c j y + (1 + τ) • (p y j u - c j y) = c j y := h
    have := (smul_eq_zero.1 (add_eq_left.1 h)).resolve_left (by positivity)
    exact C.nec y j u (sub_eq_zero.1 this)

end straight

end PL.M6.Straight
