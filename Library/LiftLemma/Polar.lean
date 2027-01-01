/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Shapes

/-!
# Polarity, and the shape space of a 3-polytope with a 3-valent vertex

=== HAND PROOF
(1) Let `Φ` be the facets of a polytope, and let vectors `y i` and forms `β H` have the incidences of its vertices and facets (`Pat`). Four vertices (facets) with triangular incidence are independent, so both lists span, and each `y i` (each `β H`) is exposed.
(2) `dual_facets`: the facets of the cone over the `β H` are the sets of the facets at one vertex. Each of these sets is a facet. Let `h h'` be an edge in the facet of `v`. The facet `h` has two edges at `v`, and the facets across them are two neighbours of `h` in the facet of `v`; there are only two, so `h'` is across an edge
`v j`, and the other facet at the edge `h h'` is that of `j`. All facets are joined across edges.
(3) `valent_connected`: if three facets meet at `v`, the polar has a triangular facet, and its lifted realizations form a connected space. For such a realization `p` the form of the facet of a vertex `i` is a cross product of three vertices of `p`, so it is continuous in `p`; it gives a realization of the first polytope. Each shape comes up,
since the form of a facet is fixed up to a positive factor.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type} {u : I → Fin 4 → ℝ}

section

variable [Finite I] (C : Cone u)

include C

theorem ex_sep {v k : I} (kv : k ≠ v) : ∃ H, Fc u H ∧ v ∈ H ∧ k ∉ H := by
  by_contra n; push Not at n
  obtain ⟨H, f, hv⟩ := ex_facet C v
  obtain ⟨j, j', _, _, jj, e, e'⟩ := two_edges C f hv
  have one : ∀ j, Ed u v j → k = j := fun j e => by
    obtain ⟨H1, H2, f1, f2, i1, _, i2, _, meet, _⟩ := two_facets C e
    exact (meet k (n H1 f1 i1) (n H2 f2 i2)).resolve_left kv
  exact jj ((one j e).symm.trans (one j' e'))

/-- The other facet at an edge. -/
theorem other_facet {H : Set I} (f : Fc u H) {v j : I} (e : Ed u v j) (hv : v ∈ H) (hj : j ∈ H) : ∃ H', Fc u H' ∧ v ∈ H' ∧ j ∈ H' ∧ (∀ k, k ∈ H → k ∈ H' → k = v ∨ k = j) ∧ ∀ K, Fc u K → v ∈ K → j ∈ K → K = H ∨ K = H' := by
  obtain ⟨H1, H2, f1, f2, i1, j1, i2, j2, meet, all⟩ := two_facets C e
  rcases all H f hv hj with r | r
  · exact ⟨H2, f2, i2, j2, r ▸ meet, r ▸ all⟩
  · exact ⟨H1, f1, i1, j1, fun k a b => meet k b (r ▸ a), fun K a b c => (r ▸ all K a b c).symm⟩

theorem quad (v : I) : ∃ a b m : I, ∃ H H1 H2 K : {H // Fc u H}, v ∈ H.1 ∧ v ∈ H1.1 ∧ v ∈ H2.1 ∧ v ∉ K.1 ∧ a ∈ H.1 ∧ a ∈ H1.1 ∧ a ∉ H2.1 ∧ b ∈ H.1 ∧ b ∉ H1.1 ∧ b ∈ H2.1 ∧ m ∉ H.1 := by
  obtain ⟨H, f, hv⟩ := ex_facet C v
  obtain ⟨a, b, ha, hb, ab, ea, eb⟩ := two_edges C f hv
  obtain ⟨H1, f1, v1, a1, m1, _⟩ := other_facet C f ea hv ha
  obtain ⟨H2, f2, v2, b2, m2, _⟩ := other_facet C f eb hv hb
  obtain ⟨m, hm⟩ := f.2.1
  obtain ⟨K, fK, _, vK⟩ := ex_sep C (v := a) (k := v) ea.1
  refine ⟨a, b, m, ⟨H, f⟩, ⟨H1, f1⟩, ⟨H2, f2⟩, ⟨K, fK⟩, hv, v1, v2, vK, ha, a1, fun q => ?_, hb, fun q => ?_, b2, hm⟩
  · rcases m2 a ha q with r | r; exacts [ea.1 r.symm, ab r]
  · rcases m1 b hb q with r | r; exacts [eb.1 r.symm, ab r.symm]

/-- Two edges in a facet at a vertex are all of them. -/
theorem only_two {H : Set I} (f : Fc u H) {v a b x : I} (hv : v ∈ H) (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ H) (ab : a ≠ b) (ea : Ed u v a) (eb : Ed u v b) (ex : Ed u v x) : x = a ∨ x = b := by
  rcases side C f ea hv ha with oa | oa <;> rcases side C f eb hv hb with ob | ob <;> rcases side C f ex hv hx with ox | ox
  · exact Or.inl (or_next f ex.1 ea.1 ox oa)
  · exact absurd (or_next f ea.1 eb.1 oa ob) ab
  · exact Or.inl (or_next f ex.1 ea.1 ox oa)
  · exact Or.inr (or_prev f ex.1 eb.1 ox ob)
  · exact Or.inr (or_next f ex.1 eb.1 ox ob)
  · exact Or.inl (or_prev f ex.1 ea.1 ox oa)
  · exact absurd (or_prev f ea.1 eb.1 oa ob) ab
  · exact Or.inl (or_prev f ex.1 ea.1 ox oa)

end

theorem perp {w : Fin 4 → Fin 4 → ℝ} (li : LinearIndependent ℝ w) {δ : Fin 4 → ℝ} (h : ∀ n, δ ⬝ᵥ w n = 0) : δ = 0 := by
  have hu := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of w)).1 li
  refine Matrix.mulVec_injective_of_isUnit hu ?_
  rw [Matrix.mulVec_zero]
  funext n
  show w n ⬝ᵥ δ = 0
  rw [dotProduct_comm]; exact h n

/-- Vectors and forms with the incidences of the vertices and the facets of `u`. -/
def Pat (u y : I → Fin 4 → ℝ) (β : {H // Fc u H} → Fin 4 → ℝ) : Prop := ∀ H i, 0 ≤ β H ⬝ᵥ y i ∧ (β H ⬝ᵥ y i = 0 ↔ i ∈ H.1)

section

variable [Finite I] (C : Cone u) {y : I → Fin 4 → ℝ} {β : {H // Fc u H} → Fin 4 → ℝ} (P : Pat u y β)

include C P

theorem cone_y {e : Fin 4 → ℝ} (he : ∀ i, e ⬝ᵥ y i = 1) : Cone y := by
  classical
  have := Fintype.ofFinite I
  refine ⟨fun v => ⟨∑ H : {H : {H // Fc u H} // v ∈ H.1}, β H.1, ?_, fun k kv => ?_⟩, fun δ hδ => ?_, e, he⟩
  · rw [sum_dotProduct]; exact sum_eq_zero fun H _ => (P H.1 v).2.2 H.2
  · rw [sum_dotProduct]
    obtain ⟨H, f, hv, hk⟩ := ex_sep C kv
    exact sum_pos' (fun H _ => (P H.1 k).1) ⟨⟨⟨H, f⟩, hv⟩, mem_univ _, lt_of_le_of_ne (P ⟨H, f⟩ k).1 fun q => hk ((P ⟨H, f⟩ k).2.1 q.symm)⟩
  · by_cases ne : Nonempty I
    · obtain ⟨v⟩ := ne
      obtain ⟨a, b, m, H, H1, H2, K, vH, v1, v2, vK, aH, a1, a2, bH, b1, b2, mH⟩ := quad C v
      refine perp (w := ![y v, y a, y b, y m]) ?_ (fun n => by fin_cases n <;> exact hδ _)
      rw [Fintype.linearIndependent_iff]
      intro r hr
      have ev : ∀ G, r 0 * β G ⬝ᵥ y v + r 1 * β G ⬝ᵥ y a + r 2 * β G ⬝ᵥ y b + r 3 * β G ⬝ᵥ y m = 0 := fun G => by
        have := congrArg (fun w => β G ⬝ᵥ w) hr
        simpa only [Fin.sum_univ_four, dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul, Matrix.cons_val] using this
      have e1 := ev H; rw [(P H v).2.2 vH, (P H a).2.2 aH, (P H b).2.2 bH] at e1
      have r3 : r 3 = 0 := (mul_eq_zero.1 (by linarith : r 3 * β H ⬝ᵥ y m = 0)).resolve_right fun q => mH ((P H m).2.1 q)
      have e2 := ev H1; rw [(P H1 v).2.2 v1, (P H1 a).2.2 a1, r3] at e2
      have r2 : r 2 = 0 := (mul_eq_zero.1 (by linarith : r 2 * β H1 ⬝ᵥ y b = 0)).resolve_right fun q => b1 ((P H1 b).2.1 q)
      have e3 := ev H2; rw [(P H2 v).2.2 v2, r2, r3] at e3
      have r1 : r 1 = 0 := (mul_eq_zero.1 (by linarith : r 1 * β H2 ⬝ᵥ y a = 0)).resolve_right fun q => a2 ((P H2 a).2.1 q)
      have e4 := ev K; rw [r1, r2, r3] at e4
      have r0 : r 0 = 0 := (mul_eq_zero.1 (by linarith : r 0 * β K ⬝ᵥ y v = 0)).resolve_right fun q => vK ((P K v).2.1 q)
      intro i; fin_cases i; exacts [r0, r1, r2, r3]
    · exact C.span δ fun k => absurd ⟨k⟩ ne

theorem cone_b [Nonempty I] {e : Fin 4 → ℝ} (he : ∀ H, e ⬝ᵥ β H = 1) : Cone β := by
  classical
  have := Fintype.ofFinite I
  have P' : ∀ i H, 0 ≤ y i ⬝ᵥ β H ∧ (y i ⬝ᵥ β H = 0 ↔ i ∈ H.1) := fun i H => by rw [dotProduct_comm]; exact P H i
  refine ⟨fun H => ⟨∑ i : {i // i ∈ H.1}, y i.1, ?_, fun K hK => ?_⟩, fun δ hδ => ?_, e, he⟩
  · rw [sum_dotProduct]; exact sum_eq_zero fun i _ => (P' i.1 H).2.2 i.2
  · rw [sum_dotProduct]
    obtain ⟨i, hi, n⟩ : ∃ i ∈ H.1, i ∉ K.1 := by
      by_contra n; push Not at n
      obtain ⟨_, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := H.2
      exact hK (Subtype.ext (fc_eq C K.2 H.2 ab ac bc ⟨n a ha, n b hb, n c hc⟩ ⟨ha, hb, hc⟩))
    exact sum_pos' (fun i _ => (P' i.1 K).1) ⟨⟨i, hi⟩, mem_univ _, lt_of_le_of_ne (P' i K).1 fun q => n ((P' i K).2.1 q.symm)⟩
  · obtain ⟨v⟩ := ‹Nonempty I›
    obtain ⟨a, b, m, H, H1, H2, K, vH, v1, v2, vK, aH, a1, a2, bH, b1, b2, mH⟩ := quad C v
    refine perp (w := ![β H, β H1, β H2, β K]) ?_ (fun n => by fin_cases n <;> exact hδ _)
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have ev : ∀ i, r 0 * y i ⬝ᵥ β H + r 1 * y i ⬝ᵥ β H1 + r 2 * y i ⬝ᵥ β H2 + r 3 * y i ⬝ᵥ β K = 0 := fun G => by
      have := congrArg (fun w => y G ⬝ᵥ w) hr
      simpa only [Fin.sum_univ_four, dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul, Matrix.cons_val] using this
    have e1 := ev v; rw [(P' v H).2.2 vH, (P' v H1).2.2 v1, (P' v H2).2.2 v2] at e1
    have r3 : r 3 = 0 := (mul_eq_zero.1 (by linarith : r 3 * y v ⬝ᵥ β K = 0)).resolve_right fun q => vK ((P' v K).2.1 q)
    have e2 := ev b; rw [(P' b H).2.2 bH, (P' b H2).2.2 b2, r3] at e2
    have r1 : r 1 = 0 := (mul_eq_zero.1 (by linarith : r 1 * y b ⬝ᵥ β H1 = 0)).resolve_right fun q => b1 ((P' b H1).2.1 q)
    have e3 := ev a; rw [(P' a H).2.2 aH, r1, r3] at e3
    have r2 : r 2 = 0 := (mul_eq_zero.1 (by linarith : r 2 * y a ⬝ᵥ β H2 = 0)).resolve_right fun q => a2 ((P' a H2).2.1 q)
    have e4 := ev m; rw [r1, r2, r3] at e4
    have r0 : r 0 = 0 := (mul_eq_zero.1 (by linarith : r 0 * y m ⬝ᵥ β H = 0)).resolve_right fun q => mH ((P' m H).2.1 q)
    intro i; fin_cases i; exacts [r0, r1, r2, r3]

theorem star_exp (v : I) : Exp β (y v) {H | v ∈ H.1} :=
  ⟨fun H => by rw [dotProduct_comm]; exact (P H v).1, fun H => by rw [dotProduct_comm]; exact (P H v).2.symm⟩

theorem star_fc (v : I) : Fc β {H | v ∈ H.1} := by
  obtain ⟨a, b, m, H, H1, H2, K, vH, v1, v2, vK, aH, a1, a2, bH, b1, b2, mH⟩ := quad C v
  exact ⟨⟨_, star_exp C P v⟩, ⟨K, vK⟩, H, H1, H2, vH, v1, v2, fun q => b1 (q ▸ bH), fun q => a2 (q ▸ aH), fun q => a2 (q ▸ a1)⟩

theorem dual_facets (D : Cone β) (Z : Set {H // Fc u H}) : Fc β Z ↔ ∃ v, Z = {H | v ∈ H.1} := by
  refine ⟨fun f => ?_, by rintro ⟨v, rfl⟩; exact star_fc C P v⟩
  have : Nonempty I := by
    obtain ⟨_, _, H, _⟩ := f
    obtain ⟨_, _, a, _⟩ := H.2
    exact ⟨a⟩
  obtain ⟨v0⟩ := this
  have key : ∀ K : {Z // Fc β Z}, ReflTransGen (Nb β ⟨_, star_fc C P v0⟩) ⟨_, star_fc C P v0⟩ K → ∃ v, K.1 = {H | v ∈ H.1} := fun K x => by
    induction x with
    | refl => exact ⟨v0, rfl⟩
    | @tail F K _ s ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨h, h', e, e1, e2⟩ := s
      have o1 := L_or D (F0 := ⟨_, star_fc C P v0⟩) e
      have o2 := L_or D (F0 := ⟨_, star_fc C P v0⟩) (Ed.symm e)
      rw [e1, hv] at o1
      rw [e2] at o2
      have vh : v ∈ h.1 := o1.1
      have vh' : v ∈ h'.1 := o1.2.1
      obtain ⟨j, j', hj, hj', jj, ej, ej'⟩ := two_edges C h.2 vh
      have nb : ∀ j, j ∈ h.1 → Ed u v j → ∃ k : {H // Fc u H}, v ∈ k.1 ∧ j ∈ k.1 ∧ (∀ i, i ∈ h.1 → i ∈ k.1 → i = v ∨ i = j) ∧ Ed β h k := fun j hj ej => by
        obtain ⟨H', f', a1, a2, m, all⟩ := other_facet C h.2 ej vh hj
        refine ⟨⟨H', f'⟩, a1, a2, m, fun q => ?_, y v + y j, ?_⟩
        · obtain ⟨l, hl, l1, l2⟩ := ex_third h.2 v j
          rcases m l hl ((Set.ext_iff.1 (congrArg Subtype.val q) l).1 hl) with r | r; exacts [l1 r, l2 r]
        · have : ({h, ⟨H', f'⟩} : Set {H // Fc u H}) = {H | v ∈ H.1} ∩ {H | j ∈ H.1} := by
            ext G; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff]
            exact ⟨fun q => by rcases q with rfl | rfl; exacts [⟨vh, hj⟩, ⟨a1, a2⟩], fun q => (all G.1 G.2 q.1 q.2).imp Subtype.ext Subtype.ext⟩
          rw [this]; exact exp_add (star_exp C P v) (star_exp C P j)
      obtain ⟨k, vk, jk, mk, ek⟩ := nb j hj ej
      obtain ⟨k', vk', jk', mk', ek'⟩ := nb j' hj' ej'
      have kk : k ≠ k' := fun q => by
        rcases mk' j hj (q ▸ jk) with r | r; exacts [ej.1 r.symm, jj r]
      have fin : ∀ j, j ∈ h.1 → j ∈ h'.1 → j ≠ v → ∃ v, K.1 = {H | v ∈ H.1} := fun j a b n => by
        refine ⟨j, ?_⟩
        obtain ⟨A, B, _, _, _, _, _, _, _, all⟩ := two_facets D e
        have q1 := all _ K.2 o2.2.1 o2.1
        have q2 := all _ (star_fc C P v) vh vh'
        have q3 := all _ (star_fc C P j) a b
        have n1 : K.1 ≠ {H | v ∈ H.1} := fun q => by rw [q] at o2; exact or_anti (star_fc C P v) o1 o2
        have n2 : {H : {H // Fc u H} | j ∈ H.1} ≠ {H | v ∈ H.1} := fun q => by
          obtain ⟨H, fH, hv, hj⟩ := ex_sep C n
          have : (⟨H, fH⟩ : {H // Fc u H}) ∈ {H : {H // Fc u H} | j ∈ H.1} := by rw [q]; exact hv
          exact hj this
        rcases q1 with r1 | r1 <;> rcases q2 with r2 | r2 <;> rcases q3 with r3 | r3
        · exact r1.trans r3.symm
        · exact absurd (r1.trans r2.symm) n1
        · exact r1.trans r3.symm
        · exact absurd (r3.trans r2.symm) n2
        · exact absurd (r3.trans r2.symm) n2
        · exact r1.trans r3.symm
        · exact absurd (r1.trans r2.symm) n1
        · exact r1.trans r3.symm
      rcases only_two D (star_fc C P v) (v := h) (a := k) (b := k') (x := h') vh vk vk' vh' kk ek ek' e with r | r
      · exact fin j hj (r ▸ jk) ej.1.symm
      · exact fin j' hj' (r ▸ jk') ej'.1.symm
  exact key ⟨Z, f⟩ (dual_conn D _ _)

end

end LiftLemma
