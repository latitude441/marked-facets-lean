/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Valent

/-!
# Each 3-polytope has a triangular facet or a 3-valent vertex; its shape space is connected

=== HAND PROOF
Let `V`, `F`, `E` be the numbers of vertices, facets and edges. The functions on the edges have dimension `E`. The divergence goes to the functions on the vertices, so its kernel has dimension at least `E - V`. By `web_exact` the kernel is in the image of the functions on the facets, and there the constants go to zero; so `E - V ≤ F - 1`.
If each facet has at least four vertices and each vertex is in at least four facets, the number `2E` of the flags (vertex, facet) is at least `4V` and at least `4F`, so `E ≥ V + F`, a contradiction.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type} {u : I → Fin 4 → ℝ}

open Classical in
theorem edge_count [Fintype I] (C : Cone u) (key : I → ℕ) (ki : Function.Injective key) [Nonempty I] :
    Fintype.card {p : I × I // Ed u p.1 p.2 ∧ key p.1 < key p.2} < Fintype.card I + Fintype.card {H // Fc u H} := by
  obtain ⟨v0⟩ := ‹Nonempty I›
  obtain ⟨H0, f0, _⟩ := ex_facet C v0
  let F0 : {H // Fc u H} := ⟨H0, f0⟩
  let E := {p : I × I // Ed u p.1 p.2 ∧ key p.1 < key p.2}
  let ex : (E → ℝ) → I → I → ℝ := fun f i j => if h : Ed u i j ∧ key i < key j then f ⟨(i, j), h⟩ else if h : Ed u j i ∧ key j < key i then - f ⟨(j, i), h⟩ else 0
  let M : (E → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun f i => ∑ j, ex f i j
      map_add' := fun f g => by
        funext i; rw [Pi.add_apply, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [ex]; split_ifs <;> simp; ring
      map_smul' := fun r f => by
        funext i; rw [Pi.smul_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [ex]; split_ifs <;> simp }
  let G : ({H // Fc u H} → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun g e => g ((webOf u F0).L e.1.1 e.1.2) - g ((webOf u F0).L e.1.2 e.1.1)
      map_add' := fun f g => by funext e; simp only [Pi.add_apply]; ring
      map_smul' := fun r f => by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have le : LinearMap.ker M ≤ LinearMap.range G := fun f hf => by
    have hf : ∀ i, ∑ j, ex f i j = 0 := fun i => congrFun (LinearMap.mem_ker.1 hf) i
    obtain ⟨g, hg⟩ := web_exact C (F0 := F0) (ex f) (fun i j => by
        simp only [ex]
        by_cases h1 : Ed u i j ∧ key i < key j
        · have h2 : ¬ (Ed u j i ∧ key j < key i) := fun q => lt_asymm q.2 h1.2
          simp [h1, h2]
        · by_cases h2 : Ed u j i ∧ key j < key i <;> simp [h1, h2])
      (fun i j n => by simp only [ex]; rw [dif_neg fun q => n q.1, dif_neg fun q => n (Ed.symm q.1)]) hf
    refine ⟨g, funext fun e => ?_⟩
    have := hg e.1.1 e.1.2 e.2.1
    simp only [ex] at this
    rw [dif_pos e.2] at this
    exact this
  have r1 := LinearMap.finrank_range_add_finrank_ker M
  have r2 := LinearMap.finrank_range_add_finrank_ker G
  have r3 := Submodule.finrank_mono le
  have r4 := Submodule.finrank_le (LinearMap.range M)
  have r5 : 0 < Module.finrank ℝ (LinearMap.ker G) := by
    have hk : (fun _ => 1 : {H // Fc u H} → ℝ) ∈ LinearMap.ker G := LinearMap.mem_ker.2 (funext fun e => sub_self _)
    have : Nontrivial (LinearMap.ker G) := ⟨⟨⟨_, hk⟩, 0, fun q => by
      have := congrFun (congrArg Subtype.val q) F0
      simp at this⟩⟩
    exact Module.finrank_pos
  rw [Module.finrank_fintype_fun_eq_card] at r1 r2 r4
  change Fintype.card E < _
  omega

theorem small_face [Finite I] [Nonempty I] (C : Cone u) : (∃ H, Fc u H ∧ H.ncard = 3) ∨ ∃ v, {H : {H // Fc u H} | v ∈ H.1}.ncard = 3 := by
  classical
  have := Fintype.ofFinite I
  by_contra n; push Not at n
  obtain ⟨n1, n2⟩ := n
  obtain ⟨v0⟩ := ‹Nonempty I›
  obtain ⟨H0, f0, _⟩ := ex_facet C v0
  let F0 : {H // Fc u H} := ⟨H0, f0⟩
  let key : I → ℕ := fun i => (Fintype.equivFin I i).1
  have ki : Function.Injective key := fun i j h => (Fintype.equivFin I).injective (Fin.ext h)
  have := Nonempty.intro v0
  have ec := edge_count C key ki
  let Dt := {p : I × I // Ed u p.1 p.2}
  -- darts and edges
  have d1 : Fintype.card Dt ≤ Fintype.card ({p : I × I // Ed u p.1 p.2 ∧ key p.1 < key p.2} × Bool) := by
    refine Fintype.card_le_of_injective (fun d => if h : key d.1.1 < key d.1.2 then (⟨d.1, d.2, h⟩, true) else (⟨(d.1.2, d.1.1), Ed.symm d.2, lt_of_le_of_ne (not_lt.1 h) fun q => d.2.1 (ki q).symm⟩, false)) fun d d' h => ?_
    dsimp only at h
    split_ifs at h with a b b
    · exact Subtype.ext (by simpa using h)
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, Subtype.mk.injEq, and_true] at h
      exact Subtype.ext (Prod.ext h.2 h.1)
  rw [Fintype.card_prod, Fintype.card_bool] at d1
  -- flags and darts
  have fl : ∀ (v : I) (H : {H // Fc u H}), v ∈ H.1 → ∃ j, Ed u v j ∧ (webOf u F0).L v j = H := fun v H hv => by
    obtain ⟨⟨j, e, o⟩, _⟩ := out_in C H.2 hv
    exact ⟨j, e, L_eq C e o⟩
  choose nx h1 h2 using fl
  have c1 : Fintype.card (Σ v : I, {H : {H // Fc u H} // v ∈ H.1}) ≤ Fintype.card Dt := by
    refine Fintype.card_le_of_injective (fun z => ⟨(z.1, nx z.1 z.2.1 z.2.2), h1 _ _ _⟩) ?_
    rintro ⟨v, H, hv⟩ ⟨v', H', hv'⟩ h
    have h := congrArg Subtype.val h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    have : H = H' := by rw [← h2 v H hv, ← h2 v H' hv']; exact congrArg _ h
    subst this; rfl
  have c2 : Fintype.card (Σ H : {H // Fc u H}, {v : I // v ∈ H.1}) ≤ Fintype.card Dt := by
    refine Fintype.card_le_of_injective (fun z => ⟨(z.2.1, nx z.2.1 z.1 z.2.2), h1 _ _ _⟩) ?_
    rintro ⟨H, v, hv⟩ ⟨H', v', hv'⟩ h
    have h := congrArg Subtype.val h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    have : H = H' := by rw [← h2 v H hv, ← h2 v H' hv']; exact congrArg _ h
    subst this; rfl
  rw [Fintype.card_sigma] at c1 c2
  have three : ∀ {A : Type} [Finite A] (S : Set A) (a b c : A), a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c → 3 ≤ S.ncard := fun S a b c ha hb hc ab ac bc => by
    rw [← Set.ncard_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]
    exact Set.ncard_le_ncard (by rintro x (rfl | rfl | rfl) <;> assumption) (Set.toFinite S)
  have k1 : ∀ v : I, 4 ≤ Fintype.card {H : {H // Fc u H} // v ∈ H.1} := fun v => by
    obtain ⟨a, b, m, H, H1, H2, K, vH, v1, v2, vK, aH, a1, a2, bH, b1, b2, mH⟩ := quad C v
    have t := three {H : {H // Fc u H} | v ∈ H.1} H H1 H2 vH v1 v2 (fun q => b1 (q ▸ bH)) (fun q => a2 (q ▸ aH)) (fun q => a2 (q ▸ a1))
    have e : Fintype.card {H : {H // Fc u H} // v ∈ H.1} = {H : {H // Fc u H} | v ∈ H.1}.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
    rw [e]; have := n2 v; omega
  have k2 : ∀ H : {H // Fc u H}, 4 ≤ Fintype.card {v : I // v ∈ H.1} := fun H => by
    obtain ⟨_, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := H.2
    have t := three H.1 a b c ha hb hc ab ac bc
    have e : Fintype.card {v : I // v ∈ H.1} = H.1.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
    rw [e]; have := n1 H.1 H.2; omega
  have s1 := (sum_le_sum fun v (_ : v ∈ (univ : Finset I)) => k1 v).trans c1
  have s2 := (sum_le_sum fun H (_ : H ∈ (univ : Finset {H // Fc u H})) => k2 H).trans c2
  rw [sum_const, card_univ, smul_eq_mul] at s1 s2
  omega

/-- **The shape space of each `3`-polytope is connected.** No theorem is cited. -/
theorem shapes_connected [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) : ConnectedSpace (ShapeSpace x) := by
  have C := cone_of P
  have : Nonempty I := by
    by_contra n
    have z := C.span (fun _ => 1) fun k => absurd ⟨k⟩ n
    exact one_ne_zero (congrFun z 0)
  rcases small_face C with ⟨H, f, h⟩ | ⟨v, h⟩
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Set.ncard_eq_three.1 h
    exact triangle_connected x P a b c ab ac bc (facet_of C f)
  · obtain ⟨A, B, E, AB, AE, BE, e⟩ := Set.ncard_eq_three.1 h
    exact valent_connected x P v A B E AB AE BE e

end LiftLemma
