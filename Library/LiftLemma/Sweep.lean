/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Rotation

/-!
# The graph of a 3-polytope is 3-connected, and its boundary complex is exact

=== HAND PROOF
(1) `up`: a vertex whose neighbours do not have a greater value of a form has the greatest value (by `improve`).
(2) `three_conn` (Balinski): let `S` have at most two vertices, and let `γ ≠ 0` be zero on `S` and at `a`. From a vertex outside `S` with `γ ≥ 0` one climbs to a vertex with the greatest value: first to `γ > 0`, then with growing `γ`, and at equal `γ` with falling `τ`, where `τ` exposes one chosen
greatest vertex. So all these are joined outside `S`; the same for `γ ≤ 0`; and `a` is in both parts.
(3) `web_exact`: take a form `λ` with different values at all vertices, and go through the vertices from the top. At `v` the flow lives on the edges that go down. Two such edges are joined by facets at `v` with both edges down (`conn_pos`), and such a facet has `v` as its top. So a combination of these facets
removes the flow at `v` and changes nothing at the vertices above.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type} {u : I → Fin 4 → ℝ}

theorem web_cancel [Fintype I] (C : Cone u) {F0 : {H // Fc u H}} (g : {H // Fc u H} → ℝ) (i : I) :
    ∑ j, (open Classical in if (webOf u F0).Adj i j then g ((webOf u F0).L i j) - g ((webOf u F0).L j i) else 0) = 0 := by
  classical
  have e : ∑ j, (if Ed u i j then g ((webOf u F0).L i j) - g ((webOf u F0).L j i) else 0) = ∑ j : {j // Ed u i j}, (g ((webOf u F0).L i j.1) - g ((webOf u F0).L j.1 i)) := by
    rw [← sum_filter]
    exact sum_subtype _ (by simp) _
  have a : ∑ j : {j // Ed u i j}, g ((webOf u F0).L i j.1) = ∑ j : {j // Ed u i j}, g ((webOf u F0).L j.1 i) := by
    rw [← Equiv.sum_comp (rho C F0 i) fun j => g ((webOf u F0).L j.1 i)]
    exact sum_congr rfl fun j _ => by rw [rho_spec]
  refine Eq.trans ?_ (e.trans ?_)
  · exact sum_congr rfl fun j _ => by congr
  · rw [sum_sub_distrib, a, sub_self]

section

variable [Finite I] (C : Cone u)

include C

/-- Each vertex is in a facet. -/
theorem ex_facet (v : I) : ∃ H, Fc u H ∧ v ∈ H := by
  obtain ⟨τ, t0, tp⟩ := C.vert v
  have hE : Exp u τ {v} := ⟨fun k => by
    by_cases q : k = v
    · rw [q, t0]
    · exact (tp k q).le, fun k => ⟨fun q => by rw [Set.mem_singleton_iff.1 q, t0], fun q => by by_contra n; exact (tp k n).ne' q⟩⟩
  obtain ⟨k0, hk0, _⟩ := exists_other C v v
  obtain ⟨β, b0, b1, b2, _⟩ := ker3 (u v) (u k0) 0
  obtain ⟨c, h1, k, hk, z⟩ := wrap hE (β := β) (fun l hl => by rw [Set.mem_singleton_iff.1 hl, b1]) ⟨k0, hk0⟩
  have hk : k ≠ v := hk
  have zv : (β + c • τ) ⬝ᵥ u v = 0 := by rw [add_dotProduct, smul_dotProduct, b1, t0]; simp
  by_cases two : ∀ l, (β + c • τ) ⬝ᵥ u l = 0 → l = v ∨ l = k
  · have e : Ed u v k := ⟨hk.symm, β + c • τ, h1, fun l => by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun q => by rcases q with rfl | rfl; exacts [zv, z], two l⟩⟩
    obtain ⟨H, _, f, _, hv, _⟩ := two_facets C e
    exact ⟨H, f, hv⟩
  · push Not at two
    obtain ⟨l, zl, l1, l2⟩ := two
    refine ⟨{l | (β + c • τ) ⬝ᵥ u l = 0}, ⟨⟨_, h1, fun _ => Iff.rfl⟩, ?_, v, k, l, zv, z, zl, hk.symm, l1.symm, l2.symm⟩, zv⟩
    by_contra n; push Not at n
    have e := C.span _ n
    have q := n k0
    change (β + c • τ) ⬝ᵥ u k0 = 0 at q
    rw [add_dotProduct, smul_dotProduct, b2, zero_add, smul_eq_mul] at q
    rw [(mul_eq_zero.1 q).resolve_right (tp k0 hk0).ne', zero_smul, add_zero] at e
    exact b0 e

theorem up {v : I} (γ : Fin 4 → ℝ) (h : ∀ j, Ed u v j → γ ⬝ᵥ u j ≤ γ ⬝ᵥ u v) (k : I) : γ ⬝ᵥ u k ≤ γ ⬝ᵥ u v := by
  obtain ⟨τ, t0, tp⟩ := C.vert v
  obtain ⟨e, he⟩ := C.one
  obtain ⟨H, f, hv⟩ := ex_facet C v
  obtain ⟨⟨j0, e0, _⟩, _⟩ := out_in C f hv
  have val : ∀ k, (γ - (γ ⬝ᵥ u v) • e) ⬝ᵥ u k = γ ⬝ᵥ u k - γ ⬝ᵥ u v := fun k => by rw [sub_dotProduct, smul_dotProduct, he, smul_eq_mul, mul_one]
  obtain ⟨j, ej, mx⟩ := Set.exists_max_image {j | Ed u v j} (fun j => (γ - (γ ⬝ᵥ u v) • e) ⬝ᵥ u j / τ ⬝ᵥ u j) (Set.toFinite _) ⟨j0, e0⟩
  by_cases kv : k = v
  · rw [kv]
  rcases improve C t0 tp (γ := γ - (γ ⬝ᵥ u v) • e) (by rw [val, sub_self]) ej with m | ⟨j', s, l⟩
  · have a := m k kv
    have b : (γ - (γ ⬝ᵥ u v) • e) ⬝ᵥ u j / τ ⬝ᵥ u j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [val]; linarith [h j ej]) (tp j ej.1.symm).le
    have c := (div_le_iff₀ (tp k kv)).1 (a.trans b)
    rw [val, zero_mul] at c; linarith
  · exact absurd (mx j' s.2.1) (not_le.2 l)

omit [Finite I] C in
/-- Joined outside `S`. -/
def Jn (u : I → Fin 4 → ℝ) (S : Finset I) : I → I → Prop := ReflTransGen fun x y => Ed u x y ∧ y ∉ S

theorem climb (S : Finset I) {γ : Fin 4 → ℝ} (gS : ∀ x ∈ S, γ ⬝ᵥ u x = 0) {k : I} (hk : 0 < γ ⬝ᵥ u k) : ∃ b, ∀ v, v ∉ S → 0 ≤ γ ⬝ᵥ u v → Jn u S v b := by
  have : Nonempty I := ⟨k⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun k => γ ⬝ᵥ u k
  obtain ⟨τ, t0, tp⟩ := C.vert b
  let R : I → I → Prop := fun y x => γ ⬝ᵥ u x < γ ⬝ᵥ u y ∨ (γ ⬝ᵥ u x = γ ⬝ᵥ u y ∧ τ ⬝ᵥ u y < τ ⬝ᵥ u x)
  have : Std.Irrefl R := ⟨fun x h => by rcases h with h | h; exacts [lt_irrefl _ h, lt_irrefl _ h.2]⟩
  have : IsTrans I R := ⟨fun x y z h h' => by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.trans h)
    · exact Or.inl (h'.1 ▸ h)
    · exact Or.inl (h.1 ▸ h')
    · exact Or.inr ⟨h'.1.trans h.1, h.2.trans h'.2⟩⟩
  have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  have pos : ∀ v, 0 < γ ⬝ᵥ u v → Jn u S v b := fun v => by
    induction v using wf.induction with
    | _ v ih =>
      intro hv
      by_cases vb : v = b
      · rw [vb]; exact .refl
      obtain ⟨j, e, r⟩ : ∃ j, Ed u v j ∧ R j v := by
        by_contra n; push Not at n
        obtain ⟨N, hN⟩ := (Set.toFinite (Set.range fun j => (τ ⬝ᵥ u v - τ ⬝ᵥ u j) / (γ ⬝ᵥ u v - γ ⬝ᵥ u j))).bddAbove
        have val : ∀ k, ((max N 0) • γ - τ) ⬝ᵥ u k = max N 0 * γ ⬝ᵥ u k - τ ⬝ᵥ u k := fun k => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        have := up C ((max N 0) • γ - τ) (v := v) (fun j e => by
          have nj := n j e
          simp only [R, not_or, not_lt, not_and] at nj
          rw [val, val]
          rcases nj.1.eq_or_lt with q | q
          · have := nj.2 q.symm; rw [q]; linarith
          · have q1 := (div_le_iff₀ (sub_pos.2 q)).1 ((hN ⟨j, rfl⟩).trans (le_max_left N 0))
            nlinarith) b
        rw [val, val, t0] at this
        have q1 := mul_le_mul_of_nonneg_left (hb v) (le_max_right N 0)
        have := tp v vb
        linarith
      have hj : 0 < γ ⬝ᵥ u j := by rcases r with r | r; exacts [hv.trans r, r.1 ▸ hv]
      exact ReflTransGen.head ⟨e, fun q => hj.ne' (gS j q)⟩ (ih j r hj)
  refine ⟨b, fun v _ hv => ?_⟩
  rcases hv.eq_or_lt with h0 | h
  · obtain ⟨j, e, hj⟩ : ∃ j, Ed u v j ∧ γ ⬝ᵥ u v < γ ⬝ᵥ u j := by
      by_contra n; push Not at n
      have := up C γ n k; linarith
    rw [← h0] at hj
    exact ReflTransGen.head ⟨e, fun q => hj.ne' (gS j q)⟩ (pos j hj)
  · exact pos v h

theorem three_conn (S : Finset I) (hS : S.card ≤ 2) (a b : I) (ha : a ∉ S) (hb : b ∉ S) : Jn u S a b := by
  classical
  obtain ⟨s1, s2, hs⟩ : ∃ s1 s2, ∀ x ∈ S, x = s1 ∨ x = s2 := by
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
    · exact ⟨a, a, fun x hx => by rw [card_eq_zero.1 h] at hx; simp at hx⟩
    · obtain ⟨s, rfl⟩ := card_eq_one.1 h; exact ⟨s, s, fun x hx => Or.inl (mem_singleton.1 hx)⟩
    · obtain ⟨s, s', _, rfl⟩ := card_eq_two.1 h; exact ⟨s, s', fun x hx => by simpa using hx⟩
  obtain ⟨γ, g0, g1, g2, g3⟩ := ker3 (u s1) (u s2) (u a)
  have gS : ∀ x ∈ S, γ ⬝ᵥ u x = 0 := fun x hx => by rcases hs x hx with rfl | rfl; exacts [g1, g2]
  have sy : ∀ {x y}, x ∉ S → Jn u S x y → Jn u S y x := fun {x y} hx h => by
    have : Jn u S y x ∧ y ∉ S := by
      induction h with
      | refl => exact ⟨.refl, hx⟩
      | tail _ s ih => exact ⟨ReflTransGen.head ⟨s.1.symm, ih.2⟩ ih.1, s.2⟩
    exact this.1
  have pos : (∃ k, 0 < γ ⬝ᵥ u k) → 0 ≤ γ ⬝ᵥ u b → Jn u S a b := fun ⟨k, hk⟩ h => by
    obtain ⟨m, hm⟩ := climb C S gS hk
    exact (hm a ha g3.ge).trans (sy hb (hm b hb h))
  have neg : (∃ k, γ ⬝ᵥ u k < 0) → γ ⬝ᵥ u b ≤ 0 → Jn u S a b := fun ⟨k, hk⟩ h => by
    obtain ⟨m, hm⟩ := climb C S (γ := -γ) (fun x hx => by rw [neg_dotProduct, gS x hx, neg_zero]) (k := k) (by rw [neg_dotProduct]; linarith)
    exact (hm a ha (by rw [neg_dotProduct, g3, neg_zero])).trans (sy hb (hm b hb (by rw [neg_dotProduct]; linarith)))
  obtain ⟨k, hk⟩ : ∃ k, γ ⬝ᵥ u k ≠ 0 := by by_contra n; push Not at n; exact g0 (C.span γ n)
  rcases lt_trichotomy (γ ⬝ᵥ u b) 0 with h | h | h
  · exact neg ⟨b, h⟩ h.le
  · rcases lt_or_gt_of_ne hk with q | q
    exacts [neg ⟨k, q⟩ h.le, pos ⟨k, q⟩ h.ge]
  · exact pos ⟨b, h⟩ h.le

/-! ## The dual graph -/

variable {F0 : {H // Fc u H}}

omit [Finite I] C in
/-- Two facets with a common edge. -/
def Nb (u : I → Fin 4 → ℝ) (F0 : {H // Fc u H}) (F F' : {H // Fc u H}) : Prop := ∃ i j, (webOf u F0).Adj i j ∧ (webOf u F0).L i j = F ∧ (webOf u F0).L j i = F'

theorem dual_at {v : I} {H H' : {H // Fc u H}} (h : v ∈ H.1) (h' : v ∈ H'.1) : ReflTransGen (Nb u F0) H H' := by
  have sy : ∀ F F', Nb u F0 F F' → Nb u F0 F' F := fun F F' ⟨i, j, e, a, b⟩ => ⟨j, i, e.symm, b, a⟩
  have sy' : ∀ {F F'}, ReflTransGen (Nb u F0) F F' → ReflTransGen (Nb u F0) F' F := fun {F F'} x => by
    induction x with
    | refl => exact .refl
    | tail _ s ih => exact ReflTransGen.head (sy _ _ s) ih
  have lf : ∀ {a c K}, (webOf u F0).Left v a c K → ReflTransGen (Nb u F0) ((webOf u F0).L v c) K := fun {a c K} x => by
    unfold Web.Left at x
    induction x with
    | refl => exact .refl
    | tail _ s ih =>
      obtain ⟨b, e, _, _, ⟨r, r'⟩ | ⟨r, r'⟩⟩ := s
      · exact ih.tail ⟨v, b, e, r.symm, r'.symm⟩
      · exact ih.tail ⟨b, v, Ed.symm e, r.symm, r'.symm⟩
  obtain ⟨a, c, _, _, ac, ea, ec⟩ := two_edges C H.2 h
  have key : ∀ K : {H // Fc u H}, v ∈ K.1 → ReflTransGen (Nb u F0) ((webOf u F0).L v c) K := fun K hK => by
    rcases web_star C (F0 := F0) ea ec ((at_iff C).2 hK) with x | x
    · exact lf x
    · exact ((lf (web_through C ea ec ac)).tail ⟨a, v, ea.symm, rfl, rfl⟩).trans (lf x)
  exact (sy' (key H h)).trans (key H' h')

theorem dual_conn (F F' : {H // Fc u H}) : ReflTransGen (Nb u F0) F F' := by
  obtain ⟨_, _, v, _, _, hv, _⟩ := F.2
  obtain ⟨_, _, v', _, _, hv', _⟩ := F'.2
  have key : ∀ y, Jn u ∅ v y → ∀ K : {H // Fc u H}, y ∈ K.1 → ReflTransGen (Nb u F0) F K := fun y h => by
    induction h with
    | refl => exact fun K hK => dual_at C hv hK
    | @tail x y _ s ih => exact fun K hK => (ih _ (L_or C (F0 := F0) s.1).1).trans (dual_at C (L_or C (F0 := F0) s.1).2.1 hK)
  exact key v' (three_conn C ∅ (by simp) v v' (by simp) (by simp)) F' hv'

/-! ## Exactness -/

omit C in
theorem generic_form (D : Finset (Fin 4 → ℝ)) (h : ∀ d ∈ D, d ≠ 0) : ∃ l : Fin 4 → ℝ, ∀ d ∈ D, l ⬝ᵥ d ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert d0 D _ ih =>
    obtain ⟨l, hl⟩ := ih fun d hd => h d (mem_insert_of_mem hd)
    have d00 : d0 ⬝ᵥ d0 ≠ 0 := fun q => h d0 (mem_insert_self _ _) (dotProduct_self_eq_zero.1 q)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert d0 D).image fun d => -(l ⬝ᵥ d) / (d0 ⬝ᵥ d))
    refine ⟨l + t • d0, fun d hd q => ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at q
    by_cases z : d0 ⬝ᵥ d = 0
    · rw [z, mul_zero, add_zero] at q
      rcases mem_insert.1 hd with rfl | hd
      exacts [d00 z, hl d hd q]
    · exact ht (mem_image.2 ⟨d, hd, by rw [div_eq_iff z]; linarith⟩)

/-- A form that is positive on the two edges of a facet at `v` is nonnegative on the facet. -/
theorem facet_side {H : Set I} (f : Fc u H) {v a b : I} (hv : v ∈ H) (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b) (ea : Ed u v a) (eb : Ed u v b) {γ : Fin 4 → ℝ} (g0 : γ ⬝ᵥ u v = 0) (ga : 0 < γ ⬝ᵥ u a) (gb : 0 < γ ⬝ᵥ u b)
    (x : I) (hx : x ∈ H) : 0 ≤ γ ⬝ᵥ u x := by
  obtain ⟨⟨α, hα⟩, hm, _⟩ := f
  obtain ⟨va, p, hp⟩ := ea
  obtain ⟨vb, q, hq⟩ := eb
  have pb : p ⬝ᵥ u b ≠ 0 := fun r => by have := (hp.2 b).2 r; simp [vb.symm, ab.symm] at this
  have qa : q ⬝ᵥ u a ≠ 0 := fun r => by have := (hq.2 a).2 r; simp [va.symm, ab] at this
  have pv := (hp.2 v).1 (by simp); have pa := (hp.2 a).1 (by simp)
  have qv := (hq.2 v).1 (by simp); have qb := (hq.2 b).1 (by simp)
  have val : ∀ k, (γ - (γ ⬝ᵥ u b / p ⬝ᵥ u b) • p - (γ ⬝ᵥ u a / q ⬝ᵥ u a) • q) ⬝ᵥ u k = γ ⬝ᵥ u k - (γ ⬝ᵥ u b / p ⬝ᵥ u b) * p ⬝ᵥ u k - (γ ⬝ᵥ u a / q ⬝ᵥ u a) * q ⬝ᵥ u k := fun k => by
    rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  obtain ⟨c, hc⟩ := mult C hα hm hv ha hb va vb ab (δ := γ - (γ ⬝ᵥ u b / p ⬝ᵥ u b) • p - (γ ⬝ᵥ u a / q ⬝ᵥ u a) • q)
    (by rw [val, g0, pv, qv]; ring) (by rw [val, pa, div_mul_cancel₀ _ qa]; ring) (by rw [val, qb, div_mul_cancel₀ _ pb]; ring)
  have := val x
  rw [hc, smul_dotProduct, (hα.2 x).1 hx, smul_zero] at this
  have t1 := mul_nonneg (div_nonneg gb.le (hp.1 b)) (hp.1 x)
  have t2 := mul_nonneg (div_nonneg ga.le (hq.1 a)) (hq.1 x)
  linarith

end

open Classical in
theorem web_exact [Fintype I] (C : Cone u) {F0 : {H // Fc u H}} (f : I → I → ℝ) (fa : ∀ i j, f j i = - f i j) (f0 : ∀ i j, ¬ Ed u i j → f i j = 0) (fs : ∀ i, ∑ j, f i j = 0) :
    ∃ g : {H // Fc u H} → ℝ, ∀ i j, Ed u i j → g ((webOf u F0).L i j) - g ((webOf u F0).L j i) = f i j := by
  obtain ⟨l, hl⟩ := generic_form ((univ.filter fun p : I × I => p.1 ≠ p.2).image fun p => u p.1 - u p.2) fun d hd => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    intro q
    obtain ⟨τ, t0, tp⟩ := C.vert p.1
    have := tp p.2 (Ne.symm (mem_filter.1 hp).2)
    rw [← sub_eq_zero.1 q, t0] at this; exact lt_irrefl _ this
  have li : ∀ i j, l ⬝ᵥ u i = l ⬝ᵥ u j → i = j := fun i j h => by
    by_contra n
    refine hl _ (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, n⟩, rfl⟩) ?_
    rw [dotProduct_sub, h, sub_self]
  obtain ⟨e, he⟩ := C.one
  have main : ∀ n : ℕ, ∀ T : Finset I, (Tᶜ).card = n → (∀ x ∈ T, ∀ y, l ⬝ᵥ u x < l ⬝ᵥ u y → y ∈ T) → ∀ f : I → I → ℝ, (∀ i j, f j i = - f i j) → (∀ i j, ¬ Ed u i j → f i j = 0) → (∀ i, ∑ j, f i j = 0) →
      (∀ i j, i ∈ T → f i j = 0) → ∃ g : {H // Fc u H} → ℝ, ∀ i j, Ed u i j → g ((webOf u F0).L i j) - g ((webOf u F0).L j i) = f i j := fun n => by
    induction n with
    | zero =>
      intro T hT _ f _ _ _ fT
      have : ∀ i, i ∈ T := fun i => by by_contra q; have := card_eq_zero.1 hT; exact notMem_empty i (this ▸ mem_compl.2 q)
      exact ⟨0, fun i j _ => by rw [fT i j (this i)]; simp⟩
    | succ n ih =>
      intro T hT upT f fa f0 fs fT
      obtain ⟨v, hv, mv⟩ := exists_max_image Tᶜ (fun k => l ⬝ᵥ u k) (card_pos.1 (by omega))
      have vT : v ∉ T := mem_compl.1 hv
      have val : ∀ k, ((l ⬝ᵥ u v) • e - l) ⬝ᵥ u k = l ⬝ᵥ u v - l ⬝ᵥ u k := fun k => by rw [sub_dotProduct, smul_dotProduct, he, smul_eq_mul, mul_one]
      have down : ∀ j, f v j ≠ 0 → Ed u v j ∧ 0 < ((l ⬝ᵥ u v) • e - l) ⬝ᵥ u j := fun j hj => by
        have ev : Ed u v j := by by_contra q; exact hj (f0 v j q)
        have jT : j ∉ T := fun q => hj (by rw [fa j v, fT j v q, neg_zero])
        refine ⟨ev, ?_⟩
        rw [val]
        exact sub_pos.2 (lt_of_le_of_ne (mv j (mem_compl.2 jT)) fun q => ev.1 (li _ _ q).symm)
      -- a function on the facets that removes the flow at `v`
      obtain ⟨g1, h1, h2⟩ : ∃ g1 : {H // Fc u H} → ℝ, (∀ k, Ed u v k → g1 ((webOf u F0).L v k) - g1 ((webOf u F0).L k v) = f v k) ∧ ∀ H, g1 H ≠ 0 → ∀ x ∈ H.1, x ∉ T := by
        by_cases z : ∀ j, f v j = 0
        · exact ⟨0, fun k _ => by rw [z k]; simp, fun H h => absurd rfl h⟩
        push Not at z
        obtain ⟨j0, hj0⟩ := z
        obtain ⟨e0, p0⟩ := down j0 hj0
        have ex : ∀ j, ∃ g : {H // Fc u H} → ℝ, f v j ≠ 0 → (∀ k, Ed u v k → g ((webOf u F0).L v k) - g ((webOf u F0).L k v) = (if k = j then 1 else 0) - if k = j0 then 1 else 0) ∧ ∀ H, g H ≠ 0 → ∀ x ∈ H.1, x ∉ T := fun j => by
          by_cases hj : f v j = 0
          · exact ⟨0, fun h => absurd hj h⟩
          obtain ⟨ej, pj⟩ := down j hj
          have ch := conn_pos C (γ := (l ⬝ᵥ u v) • e - l) (by rw [val, sub_self]) e0 ej p0 pj
          have : ∃ g : {H // Fc u H} → ℝ, (∀ k, Ed u v k → g ((webOf u F0).L v k) - g ((webOf u F0).L k v) = (if k = j then 1 else 0) - if k = j0 then 1 else 0) ∧ ∀ H, g H ≠ 0 → ∀ x ∈ H.1, x ∉ T := by
            clear pj ej hj
            induction ch with
            | refl => exact ⟨0, fun k _ => by simp, fun H h => absurd rfl h⟩
            | @tail a b _ s ih =>
              obtain ⟨g, a1, a2⟩ := ih
              obtain ⟨⟨ea, eb, H, fH, hvH, haH, hbH⟩, pa, pb⟩ := s
              by_cases ab : a = b
              · exact ab ▸ ⟨g, a1, a2⟩
              have sT : ∀ x ∈ H, x ∉ T := fun x hx xT => by
                have := facet_side C fH hvH haH hbH ab ea eb (γ := (l ⬝ᵥ u v) • e - l) (by rw [val, sub_self]) pa pb x hx
                rw [val] at this
                rcases (sub_nonneg.1 this).eq_or_lt with q | q
                · exact vT (li _ _ q ▸ xT)
                · exact vT (upT x xT v q)
              -- the jump of the indicator of `H` at `v`
              have ind : ∀ a b, Ed u v a → Ed u v b → Or u H v a → Or u H b v → ∀ k, Ed u v k →
                  ((if (webOf u F0).L v k = ⟨H, fH⟩ then (1 : ℝ) else 0) - if (webOf u F0).L k v = ⟨H, fH⟩ then 1 else 0) = (if k = a then 1 else 0) - if k = b then 1 else 0 := fun a b ea eb oa ob k ek => by
                have q1 : (webOf u F0).L v k = ⟨H, fH⟩ ↔ k = a := ⟨fun q => or_next fH ek.1 ea.1 (by have := L_or C (F0 := F0) ek; rw [q] at this; exact this) oa, fun q => by rw [q]; exact L_eq C ea (H := ⟨H, fH⟩) oa⟩
                have q2 : (webOf u F0).L k v = ⟨H, fH⟩ ↔ k = b := ⟨fun q => or_prev fH ek.1 eb.1 (by have := L_or C (F0 := F0) ek.symm; rw [q] at this; exact this) ob, fun q => by rw [q]; exact L_eq C eb.symm (H := ⟨H, fH⟩) ob⟩
                simp only [q1, q2]
              have fin : ∀ c : ℝ, (∀ k, Ed u v k → c * ((if (webOf u F0).L v k = ⟨H, fH⟩ then (1 : ℝ) else 0) - if (webOf u F0).L k v = ⟨H, fH⟩ then 1 else 0) = (if k = b then 1 else 0) - if k = a then 1 else 0) →
                  ∃ g : {H // Fc u H} → ℝ, (∀ k, Ed u v k → g ((webOf u F0).L v k) - g ((webOf u F0).L k v) = (if k = b then 1 else 0) - if k = j0 then 1 else 0) ∧ ∀ H, g H ≠ 0 → ∀ x ∈ H.1, x ∉ T := fun c hc => by
                refine ⟨fun K => g K + c * if K = ⟨H, fH⟩ then 1 else 0, fun k ek => ?_, fun K hK x hx => ?_⟩
                · have := a1 k ek; have := hc k ek; dsimp only; linarith
                · by_cases q : K = ⟨H, fH⟩
                  · subst q; exact sT x hx
                  · beta_reduce at hK; rw [if_neg q, mul_zero, add_zero] at hK; exact a2 K hK x hx
              rcases side C fH ea hvH haH with oa | oa <;> rcases side C fH eb hvH hbH with ob | ob
              · exact absurd (or_next fH ea.1 eb.1 oa ob) ab
              · exact fin (-1) fun k ek => by rw [ind a b ea eb oa ob k ek]; ring
              · exact fin 1 fun k ek => by rw [ind b a eb ea ob oa k ek]; ring
              · exact absurd (or_prev fH ea.1 eb.1 oa ob) ab
          obtain ⟨g, hg⟩ := this
          exact ⟨g, fun _ => hg⟩
        choose G hG using ex
        refine ⟨fun H => ∑ j, f v j * G j H, fun k ek => ?_, fun H hH x hx => ?_⟩
        · rw [← sum_sub_distrib]
          have : ∀ j, f v j * G j ((webOf u F0).L v k) - f v j * G j ((webOf u F0).L k v) = (if k = j then f v j else 0) - f v j * if k = j0 then 1 else 0 := fun j => by
            by_cases z : f v j = 0
            · rw [z]; simp
            · rw [← mul_sub, (hG j z).1 k ek, mul_sub, mul_ite, mul_one, mul_zero]
          rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← sum_mul, fs v, zero_mul, sub_zero]; simp
        · obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hH
          exact (hG j (left_ne_zero_of_mul hj)).2 H (right_ne_zero_of_mul hj) x hx
      -- subtract and go on
      obtain ⟨g2, hg2⟩ := ih (insert v T) (by rw [compl_insert, card_erase_of_mem hv]; omega)
        (fun x hx y hy => by
          rcases mem_insert.1 hx with rfl | hx
          · by_contra q
            exact absurd (mv y (mem_compl.2 fun r => q (mem_insert_of_mem r))) (not_le.2 hy)
          · exact mem_insert_of_mem (upT x hx y hy))
        (fun i j => f i j - if Ed u i j then g1 ((webOf u F0).L i j) - g1 ((webOf u F0).L j i) else 0)
        (fun i j => by
          rw [fa i j]
          by_cases q : Ed u i j
          · rw [if_pos q, if_pos q.symm]; ring
          · rw [if_neg q, if_neg fun r => q r.symm]; ring)
        (fun i j q => by rw [f0 i j q, if_neg q, sub_zero])
        (fun i => by
          have := web_cancel C (F0 := F0) g1 i
          rw [sum_sub_distrib, fs i, zero_sub, neg_eq_zero]; exact this)
        (fun i j hi => by
          by_cases q : Ed u i j
          · rw [if_pos q]
            rcases mem_insert.1 hi with rfl | hi
            · rw [h1 j q, sub_self]
            · have z1 : g1 ((webOf u F0).L i j) = 0 := by by_contra r; exact h2 _ r i (L_or C q).1 hi
              have z2 : g1 ((webOf u F0).L j i) = 0 := by by_contra r; exact h2 _ r i (L_or C q.symm).2.1 hi
              rw [z1, z2, fT i j hi]; ring
          · rw [if_neg q, f0 i j q, sub_zero])
      refine ⟨fun H => g1 H + g2 H, fun i j q => ?_⟩
      have := hg2 i j q
      rw [if_pos q] at this
      dsimp only; linarith
  exact main _ ∅ rfl (by simp) f fa f0 fs (by simp)

end LiftLemma
