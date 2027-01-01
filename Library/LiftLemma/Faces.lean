/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Sweep

/-!
# The spherical web of a polytope, and comparison of two polytopes

=== HAND PROOF
(1) `sphere_of`: the web of a polytope with a triangular facet `t`, oriented so that the facet is on the right of `t 0 → t 1 → t 2`, has all properties of `Web.Sphere`.
(2) `same_faces`: if each facet of `u` is a facet of `u'`, both have the same faces. A face of `u` is empty, a vertex, an edge (the meet of two facets), a facet or everything, so it is a face of `u'`. Conversely let `H` be a facet of both and `ij` an edge of `u'` in `H`. The two
edges of `u` in `H` at `i` are edges of `u'`, and `H` has only two there; so `ij` is an edge of `u`, and the two facets of `u'` at `ij` are facets of `u`. The facets of `u'` are joined across edges, so all are facets of `u`.
(3) `orient_agree`: if two polytopes have the same faces and the same orientation at one edge in one facet, they have the same orientation everywhere: it goes over from a facet to the next one at a vertex, and from a vertex to the next one along an edge.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type} {u u' : I → Fin 4 → ℝ}

theorem fc_eq (C : Cone u) {H K : Set I} (h : Fc u H) (k : Fc u K) {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h1 : a ∈ H ∧ b ∈ H ∧ c ∈ H) (k1 : a ∈ K ∧ b ∈ K ∧ c ∈ K) : H = K := by
  obtain ⟨⟨α, hα⟩, hm, _⟩ := h
  obtain ⟨⟨β, hβ⟩, ⟨m, hm'⟩, _⟩ := k
  obtain ⟨r, hr⟩ := mult C hα hm h1.1 h1.2.1 h1.2.2 ab ac bc ((hβ.2 _).1 k1.1) ((hβ.2 _).1 k1.2.1) ((hβ.2 _).1 k1.2.2)
  have r0 : r ≠ 0 := fun q => hm' ((hβ.2 m).2 (by rw [hr, q]; simp))
  refine Set.ext fun x => ?_
  rw [hα.2, hβ.2, hr, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right r0]

/-- The edges of a triangular facet. -/
theorem tri_edges [Finite I] (C : Cone u) {a b c : I} (f : Fc u {a, b, c}) : Ed u a b ∧ Ed u a c := by
  obtain ⟨j, j', hj, hj', jj, e, e'⟩ := two_edges C f (v := a) (by simp)
  have h1 : j = b ∨ j = c := by rcases hj with r | r | r; exacts [absurd r.symm e.1, Or.inl r, Or.inr r]
  have h2 : j' = b ∨ j' = c := by rcases hj' with r | r | r; exacts [absurd r.symm e'.1, Or.inl r, Or.inr r]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  exacts [absurd rfl jj, ⟨e, e'⟩, ⟨e', e⟩, absurd rfl jj]

theorem sphere_of [Fintype I] (C : Cone u) {t : Fin 3 → I} (ti : Function.Injective t) (f : Fc u (Set.range t)) (o : Or u (Set.range t) (t 1) (t 0)) :
    (webOf u ⟨_, f⟩).Sphere ⟨_, f⟩ t := by
  classical
  have rg : ∀ x y z : Fin 3, (∀ d, d = x ∨ d = y ∨ d = z) → Set.range t = {t x, t y, t z} := fun x y z h => by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; rcases h d with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have adj : ∀ d e, d ≠ e → Ed u (t d) (t e) := fun d e h => by
    have h0 := tri_edges C (a := t 0) (b := t 1) (c := t 2) (rg 0 1 2 (by decide) ▸ f)
    have h1 := tri_edges C (a := t 1) (b := t 2) (c := t 0) (rg 1 2 0 (by decide) ▸ f)
    have h2 := tri_edges C (a := t 2) (b := t 0) (c := t 1) (rg 2 0 1 (by decide) ▸ f)
    fin_cases d <;> fin_cases e <;> first | exact absurd rfl h | exact h0.1 | exact h0.2 | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2
  have mem : ∀ d, t d ∈ Set.range t := fun d => ⟨d, rfl⟩
  have o2 : Or u (Set.range t) (t 2) (t 1) := by
    rcases side C f (adj 1 2 (by decide)) (mem _) (mem _) with h | h
    · have := or_next f (adj 1 0 (by decide)).1 (adj 1 2 (by decide)).1 o h; exact absurd (ti this) (by decide)
    · exact h
  have o3 : Or u (Set.range t) (t 0) (t 2) := by
    rcases side C f (adj 2 0 (by decide)) (mem _) (mem _) with h | h
    · have := or_next f (adj 2 1 (by decide)).1 (adj 2 0 (by decide)).1 o2 h; exact absurd (ti this) (by decide)
    · exact h
  have L1 := L_eq C (F0 := ⟨_, f⟩) (adj 1 0 (by decide)) (H := ⟨_, f⟩) o
  have L2 := L_eq C (F0 := ⟨_, f⟩) (adj 2 1 (by decide)) (H := ⟨_, f⟩) o2
  have L3 := L_eq C (F0 := ⟨_, f⟩) (adj 0 2 (by decide)) (H := ⟨_, f⟩) o3
  refine ⟨⟨fun ha hc ac => web_through C ha hc ac, fun ha hc ac hv => web_star C ha hc hv, fun f' fa f0 fs => web_exact C f' fa f0 fs⟩,
    ⟨fun {v H} hv => ?_, fun {i j} e => (at_iff C).2 (L_or C e).2.1, fun {i j} e h => ?_, fun F => dual_conn C _ F, fun v => ?_, ⟨t 0, (at_iff C).2 (mem 0)⟩, fun K hK => ?_⟩,
    fun S hS a b ha hb => three_conn C S hS a b ha hb, ti, adj, fun i j e h => ?_, fun d => ?_, fun v => ?_, fun g i => ?_⟩
  · obtain ⟨_, m, e, o⟩ := out_in C H.2 ((at_iff C).1 hv)
    exact ⟨m, e, L_eq C e o⟩
  · have h1 := L_or C (F0 := ⟨_, f⟩) e
    have h2 := L_or C (F0 := ⟨_, f⟩) (Ed.symm e)
    rw [← h] at h2
    exact or_anti ((webOf u ⟨_, f⟩).L i j).2 h1 h2
  · obtain ⟨H, hH, hv⟩ := ex_facet C v
    exact ⟨⟨H, hH⟩, (at_iff C).2 hv⟩
  · by_contra n; push Not at n
    obtain ⟨_, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := K.2
    have m := fun v hv => (at_iff C).1 (n v ((at_iff C).2 hv))
    exact hK (Subtype.ext (fc_eq C K.2 f ab ac bc ⟨ha, hb, hc⟩ ⟨m a ha, m b hb, m c hc⟩))
  · have oj := L_or C (F0 := ⟨_, f⟩) (Ed.symm e)
    rw [h] at oj
    obtain ⟨⟨d, hd⟩, _, _⟩ := oj
    have oj := L_or C (F0 := ⟨_, f⟩) (Ed.symm e)
    rw [h] at oj
    subst hd
    fin_cases d
    · exact Or.inr (Or.inr ⟨or_next f e.1.symm (adj 0 2 (by decide)).1 oj o3, rfl⟩)
    · exact Or.inl ⟨or_next f e.1.symm (adj 1 0 (by decide)).1 oj o, rfl⟩
    · exact Or.inr (Or.inl ⟨or_next f e.1.symm (adj 2 1 (by decide)).1 oj o2, rfl⟩)
  · fin_cases d; exacts [L1, L2, L3]
  · rw [at_iff C]; exact ⟨fun ⟨d, h⟩ => ⟨d, h.symm⟩, fun ⟨d, h⟩ => ⟨d, h.symm⟩⟩
  · exact web_cancel C g i

/-! ## Faces -/

theorem exp_add {α β : Fin 4 → ℝ} {H K : Set I} (h : Exp u α H) (k : Exp u β K) : Exp u (α + β) (H ∩ K) := by
  refine ⟨fun x => by rw [add_dotProduct]; exact add_nonneg (h.1 x) (k.1 x), fun x => ?_⟩
  have a := h.1 x; have b := k.1 x
  rw [Set.mem_inter_iff, h.2, k.2, add_dotProduct]
  exact ⟨fun q => by rw [q.1, q.2, add_zero], fun q => ⟨by linarith, by linarith⟩⟩

theorem face_kinds {Z : Set I} {α : Fin 4 → ℝ} (h : Exp u α Z) : Z = Set.univ ∨ Z = ∅ ∨ (∃ v, Z = {v}) ∨ (∃ i j, Ed u i j ∧ Z = {i, j}) ∨ Fc u Z := by
  by_cases un : Z = Set.univ
  · exact Or.inl un
  have out : ∃ m, m ∉ Z := by by_contra n; push Not at n; exact un (Set.eq_univ_of_forall n)
  by_cases h0 : Z = ∅
  · exact Or.inr (Or.inl h0)
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 h0
  by_cases h1 : ∀ b ∈ Z, b = a
  · exact Or.inr (Or.inr (Or.inl ⟨a, Set.ext fun x => ⟨fun q => h1 x q, fun q => by rw [Set.mem_singleton_iff.1 q]; exact ha⟩⟩))
  push Not at h1
  obtain ⟨b, hb, ba⟩ := h1
  by_cases h2 : ∀ c ∈ Z, c = a ∨ c = b
  · have e : Z = {a, b} := Set.ext fun x => ⟨fun q => by simpa using h2 x q, fun q => by rcases q with rfl | rfl; exacts [ha, hb]⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ⟨ba.symm, α, e ▸ h⟩, e⟩)))
  · push Not at h2
    obtain ⟨c, hc, ca, cb⟩ := h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨α, h⟩, out, a, b, c, ha, hb, hc, ba.symm, ca.symm, cb.symm⟩)))

theorem exp_vertex (C : Cone u) (v : I) : ∃ α, Exp u α {v} := by
  obtain ⟨τ, t0, tp⟩ := C.vert v
  refine ⟨τ, fun k => ?_, fun k => ⟨fun q => by rw [Set.mem_singleton_iff.1 q, t0], fun q => by by_contra n; exact (tp k n).ne' q⟩⟩
  by_cases q : k = v
  · rw [q, t0]
  · exact (tp k q).le

theorem faces_le [Finite I] (C : Cone u) (C' : Cone u') (h : ∀ H, Fc u H → Fc u' H) {Z : Set I} (hZ : ∃ α, Exp u α Z) : ∃ α, Exp u' α Z := by
  obtain ⟨α, hα⟩ := hZ
  rcases face_kinds hα with rfl | rfl | ⟨v, rfl⟩ | ⟨i, j, e, rfl⟩ | f
  · exact ⟨0, fun k => by simp, fun k => by simp⟩
  · obtain ⟨e, he⟩ := C'.one
    exact ⟨e, fun k => by rw [he]; exact zero_le_one, fun k => by rw [he]; simp⟩
  · exact exp_vertex C' v
  · obtain ⟨H1, H2, f1, f2, i1, j1, i2, j2, meet, _⟩ := two_facets C e
    obtain ⟨α1, h1⟩ := (h H1 f1).1
    obtain ⟨α2, h2⟩ := (h H2 f2).1
    have : H1 ∩ H2 = {i, j} := Set.ext fun x => ⟨fun q => by simpa using meet x q.1 q.2, fun q => by rcases q with rfl | rfl; exacts [⟨i1, i2⟩, ⟨j1, j2⟩]⟩
    exact ⟨_, this ▸ exp_add h1 h2⟩
  · exact (h Z f).1

theorem same_faces [Finite I] (C : Cone u) (C' : Cone u') (h : ∀ H, Fc u H → Fc u' H) (ne : ∃ H, Fc u H) (Z : Set I) : (∃ α, Exp u α Z) ↔ ∃ α, Exp u' α Z := by
  refine ⟨faces_le C C' h, faces_le C' C fun H hH => ?_⟩
  obtain ⟨H0, f0⟩ := ne
  have ed : ∀ i j, Ed u i j → Ed u' i j := fun i j e => ⟨e.1, faces_le C C' h e.2⟩
  have key : ∀ K : {H // Fc u' H}, ReflTransGen (Nb u' ⟨H0, h H0 f0⟩) ⟨H0, h H0 f0⟩ K → Fc u K.1 := fun K x => by
    induction x with
    | refl => exact f0
    | @tail F K _ s ih =>
      obtain ⟨i, j, e, rfl, rfl⟩ := s
      set F := (webOf u' ⟨H0, h H0 f0⟩).L i j
      have of := L_or C' (F0 := ⟨H0, h H0 f0⟩) e
      have ok := L_or C' (F0 := ⟨H0, h H0 f0⟩) (Ed.symm e)
      have e' : Ed u i j := by
        obtain ⟨⟨a, ea, oa⟩, b, eb, ob⟩ := out_in C ih of.1
        have ab : a ≠ b := fun q => or_anti ih oa (q ▸ ob)
        rcases side C' F.2 (ed _ _ ea) oa.1 oa.2.1 with x | x
        · rw [or_next F.2 e.1 ea.1 of x]; exact ea
        · rcases side C' F.2 (ed _ _ eb).symm ob.2.1 ob.1 with y | y
          · rw [or_next F.2 e.1 eb.1.symm of y]; exact eb.symm
          · exact absurd (or_prev F.2 ea.1 eb.1.symm x y) ab
      obtain ⟨H1, H2, f1, f2, i1, j1, i2, j2, meet, all⟩ := two_facets C e'
      obtain ⟨K1, K2, g1, g2, _, _, _, _, _, all'⟩ := two_facets C' e
      have n12 : H1 ≠ H2 := fun q => by
        obtain ⟨l, hl, l1, l2⟩ := ex_third f1 i j
        rcases meet l hl (q ▸ hl) with r | r
        exacts [l1 r, l2 r]
      have a1 := all' H1 (h _ f1) i1 j1
      have a2 := all' H2 (h _ f2) i2 j2
      have a3 := all' _ ((webOf u' ⟨H0, h H0 f0⟩).L j i).2 ok.2.1 ok.1
      rcases a3 with r | r <;> rcases a1 with r1 | r1 <;> rcases a2 with r2 | r2
      · exact absurd (r1.trans r2.symm) n12
      · rw [r, ← r1]; exact f1
      · rw [r, ← r2]; exact f2
      · exact absurd (r1.trans r2.symm) n12
      · exact absurd (r1.trans r2.symm) n12
      · rw [r, ← r2]; exact f2
      · rw [r, ← r1]; exact f1
      · exact absurd (r1.trans r2.symm) n12
  exact key ⟨H, hH⟩ (dual_conn C' _ _)

/-! ## Orientation -/

theorem orient_agree [Finite I] (C : Cone u) (C' : Cone u') (h : ∀ Z, (∃ α, Exp u α Z) ↔ ∃ α, Exp u' α Z) {H0 : Set I} (f0 : Fc u H0) {v0 j0 : I} (e0 : Ed u v0 j0) (o : Or u H0 v0 j0) (o' : Or u' H0 v0 j0) :
    ∀ H, Fc u H → ∀ i j, Ed u i j → Or u H i j → Or u' H i j := by
  have fc : ∀ H, Fc u H → Fc u' H := fun H f => ⟨(h H).1 f.1, f.2⟩
  have ed : ∀ i j, Ed u i j → Ed u' i j := fun i j e => ⟨e.1, (h _).1 e.2⟩
  let A : I → Set I → Prop := fun v H => ∀ j, Ed u v j → Or u H v j → Or u' H v j
  have ofOut : ∀ {H v j}, Fc u H → Ed u v j → Or u H v j → Or u' H v j → A v H := fun {H v j} f e o o' k ek ok => by rw [or_next f ek.1 e.1 ok o]; exact o'
  have ofIn : ∀ {H v m}, Fc u H → Ed u m v → Or u H m v → Or u' H m v → A v H := fun {H v m} f e o o' k ek ok => by
    rcases side C' (fc H f) (ed _ _ ek) ok.1 ok.2.1 with x | x
    · exact x
    · have := or_prev (fc H f) e.1.symm ek.1 o' x
      subst this; exact (or_anti f o ok).elim
  have inOf : ∀ {H v m}, Fc u H → v ∈ H → A v H → Ed u m v → Or u H m v → Or u' H m v := fun {H v m} f hv a e o => by
    rcases side C' (fc H f) (ed _ _ e) o.1 o.2.1 with x | x
    · exact x
    · obtain ⟨⟨k, ek, ok⟩, _⟩ := out_in C f hv
      have := or_next (fc H f) ek.1 e.1.symm (a k ek ok) x
      subst this; exact (or_anti f ok o).elim
  have cross : ∀ {i j H K}, Ed u i j → Fc u H → Fc u K → Or u H i j → Or u' H i j → Or u K j i → Or u' K j i := fun {i j H K} e fH fK oH oH' oK => by
    rcases side C' (fc K fK) (ed _ _ e.symm) oK.1 oK.2.1 with x | x
    · exact x
    · have := (or_pair C' (ed _ _ e)).2 _ _ (fc H fH) (fc K fK) oH' x
      subst this; exact (or_anti fH oH oK).elim
  have atv : ∀ {v H K}, Fc u H → Fc u K → v ∈ H → v ∈ K → A v H → A v K := fun {v H K} fH fK hH hK a => by
    have key : ∀ K : {H // Fc u H}, ReflTransGen (fun F F' => Nb u ⟨H0, f0⟩ F F' ∧ v ∈ F.1 ∧ v ∈ F'.1 ∧ ∃ b, Ed u v b ∧ ((F = (webOf u ⟨H0, f0⟩).L v b ∧ F' = (webOf u ⟨H0, f0⟩).L b v) ∨ (F = (webOf u ⟨H0, f0⟩).L b v ∧ F' = (webOf u ⟨H0, f0⟩).L v b))) ⟨H, fH⟩ K → A v K.1 := fun K x => by
      induction x with
      | refl => exact a
      | tail _ s ih =>
        obtain ⟨_, _, _, b, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := s
        · exact ofIn (Subtype.property _) e.symm (L_or C e.symm) (cross e (Subtype.property _) (Subtype.property _) (L_or C e) (ih b e (L_or C e)) (L_or C e.symm))
        · exact ofOut (Subtype.property _) e (L_or C e) (cross e.symm (Subtype.property _) (Subtype.property _) (L_or C e.symm) (inOf (Subtype.property _) (L_or C e.symm).2.1 ih e.symm (L_or C e.symm)) (L_or C e))
    -- go along the cyclic order
    obtain ⟨⟨j, ej, oj⟩, _⟩ := out_in C fH hH
    obtain ⟨⟨k, ek, ok⟩, _⟩ := out_in C fK hK
    have step : ∀ n : ℕ, A v ((webOf u ⟨H0, f0⟩).L v (((rho C ⟨H0, f0⟩ v) ^ n) ⟨j, ej⟩).1).1 := fun n => by
      induction n with
      | zero => show A v ((webOf u ⟨H0, f0⟩).L v j).1; rw [L_eq C ej (H := ⟨H, fH⟩) oj]; exact a
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set b := ((rho C ⟨H0, f0⟩ v) ^ n) ⟨j, ej⟩
        have e := (rho C ⟨H0, f0⟩ v b).2
        rw [← rho_spec C (F0 := ⟨H0, f0⟩) v b] at ih
        exact ofOut (Subtype.property _) e (L_or C e) (cross e.symm (Subtype.property _) (Subtype.property _) (L_or C e.symm) (inOf (Subtype.property _) (L_or C e.symm).2.1 ih e.symm (L_or C e.symm)) (L_or C e))
    obtain ⟨n, hn⟩ := rho_trans C (F0 := ⟨H0, f0⟩) v ⟨j, ej⟩ ⟨k, ek⟩
    have := step n
    rw [hn, L_eq C ek (H := ⟨K, fK⟩) ok] at this; exact this
  have all : ∀ y, Jn u ∅ v0 y → ∀ K, Fc u K → y ∈ K → A y K := fun y x => by
    induction x with
    | refl => exact fun K f hK => atv f0 f o.1 hK (ofOut f0 e0 o o')
    | @tail x y _ s ih =>
      intro K f hK
      have ox := L_or C (F0 := ⟨H0, f0⟩) s.1
      have fx := ((webOf u ⟨H0, f0⟩).L x y).2
      exact atv fx f ox.2.1 hK (ofIn fx s.1 ox (ih _ fx ox.1 y s.1 ox))
  exact fun H f i j e oi => all i (three_conn C ∅ (by simp) v0 i (by simp) (by simp)) H f oi.1 j e oi

end LiftLemma
