/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Homeo
public import Library.LiftLemma.Cone

/-!
# The web of a 3-polytope and the cyclic order at a vertex

=== HAND PROOF
(1) Of the two facets on an edge `ij` one is on the left of `i → j` and one on the left of `j → i`; a facet has one outgoing and one incoming edge at each vertex.
(2) `improve`: let `γ` be a form with `γ (v) = 0`, and `r = γ / τ` with the form `τ` that exposes `v`. If `r j` is not less than `r` at the two neighbouring edges, then `r j · τ - γ` is a combination with coefficients `≥ 0` of the forms of the two facets on `vj`; so
`r j` is the greatest value. Two edges with the greatest value are in one facet. So any two edges `j`, `j'` with `γ > 0` are joined by steps in facets, with `γ > 0` all the way (`conn_pos`).
(3) The map `rho`, from the outgoing to the incoming edge of a facet at `v`, is a permutation of the edges at `v`; by (2) it has one cycle (`rho_trans`). This gives the two arcs of `Spherical.through` and `Spherical.star`.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type} {u : I → Fin 4 → ℝ}

theorem rt_mono {r p : I → I → Prop} (h : ∀ a b, r a b → p a b) {a b : I} (x : ReflTransGen r a b) : ReflTransGen p a b := by
  induction x with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (h _ _ s)

theorem rt_symm {r : I → I → Prop} (h : ∀ a b, r a b → r b a) {a b : I} (x : ReflTransGen r a b) : ReflTransGen r b a := by
  induction x with
  | refl => exact .refl
  | tail _ s ih => exact ReflTransGen.head (h _ _ s) ih

theorem ex_third {H : Set I} (h : Fc u H) (i j : I) : ∃ l ∈ H, l ≠ i ∧ l ≠ j := by
  obtain ⟨_, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := h
  by_contra n; push Not at n
  have na := n a ha; have nb := n b hb; have nc := n c hc
  by_cases q : a = i
  · subst q; exact bc ((nb ab.symm).trans (nc ac.symm).symm)
  · by_cases q' : b = i
    · subst q'; exact ac ((na q).trans (nc bc.symm).symm)
    · exact ab ((na q).trans (nb q').symm)

theorem or_next {H : Set I} (h : Fc u H) {v j j' : I} (vj : v ≠ j) (vj' : v ≠ j') (a : Or u H v j) (b : Or u H v j') : j = j' := by
  by_contra n
  obtain ⟨m, hm⟩ := h.2.1
  have p := a.2.2 j' b.2.1 vj'.symm (Ne.symm n) m hm
  have q := b.2.2 j a.2.1 vj.symm n m hm
  rw [(dt_swap v j j' m).2.1] at q; linarith

theorem or_prev {H : Set I} (h : Fc u H) {v j j' : I} (vj : v ≠ j) (vj' : v ≠ j') (a : Or u H j v) (b : Or u H j' v) : j = j' := by
  by_contra n
  obtain ⟨m, hm⟩ := h.2.1
  have p := a.2.2 j' b.1 (Ne.symm n) vj'.symm m hm
  have q := b.2.2 j a.1 n vj.symm m hm
  have e : dt u j' v j m = - dt u j v j' m := by
    rw [(dt_swap v j' j m).1, (dt_swap v j j' m).2.1, (dt_swap j v j' m).1]; ring
  rw [e] at q; linarith

theorem or_anti {H : Set I} (h : Fc u H) {i j : I} (a : Or u H i j) (b : Or u H j i) : False := by
  obtain ⟨m, hm⟩ := h.2.1
  obtain ⟨l, hl, l1, l2⟩ := ex_third h i j
  have p := a.2.2 l hl l1 l2 m hm
  have q := b.2.2 l hl l2 l1 m hm
  rw [(dt_swap i j l m).1] at q; linarith

section

variable [Finite I] (C : Cone u)

include C

theorem or_pair {i j : I} (e : Ed u i j) : (∃ H, Fc u H ∧ Or u H i j) ∧ ∀ H H', Fc u H → Fc u H' → Or u H i j → Or u H' i j → H = H' := by
  obtain ⟨H1, H2, f1, f2, i1, j1, i2, j2, meet, all⟩ := two_facets C e
  obtain ⟨k1, hk1, a1, b1⟩ := ex_third f1 i j
  obtain ⟨k2, hk2, a2, b2⟩ := ex_third f2 i j
  have n1 : k1 ∉ H2 := fun q => by rcases meet _ hk1 q with r | r; exacts [a1 r, b1 r]
  have n2 : k2 ∉ H1 := fun q => by rcases meet _ q hk2 with r | r; exacts [a2 r, b2 r]
  have no : ∀ {i j}, dt u i j k1 k2 > 0 → dt u i j k2 k1 > 0 → False := fun {i j} p q => by rw [(dt_swap i j k1 k2).2.2] at q; linarith
  have no1 : Or u H1 i j → Or u H2 i j → False := fun p q => no (p.2.2 k1 hk1 a1 b1 k2 n2) (q.2.2 k2 hk2 a2 b2 k1 n1)
  have no2 : Or u H1 j i → Or u H2 j i → False := fun p q => no (p.2.2 k1 hk1 b1 a1 k2 n2) (q.2.2 k2 hk2 b2 a2 k1 n1)
  constructor
  · rcases side C f1 e i1 j1 with h | h
    · exact ⟨H1, f1, h⟩
    · rcases side C f2 e i2 j2 with h' | h'
      exacts [⟨H2, f2, h'⟩, (no2 h h').elim]
  · intro H H' f f' o o'
    rcases all H f o.1 o.2.1 with rfl | rfl <;> rcases all H' f' o'.1 o'.2.1 with rfl | rfl
    exacts [rfl, (no1 o o').elim, (no1 o' o).elim, rfl]

/-- The outgoing and the incoming edge of a facet at a vertex. -/
theorem out_in {H : Set I} (f : Fc u H) {v : I} (hv : v ∈ H) : (∃ j, Ed u v j ∧ Or u H v j) ∧ ∃ m, Ed u m v ∧ Or u H m v := by
  obtain ⟨j, j', hj, hj', jj, e, e'⟩ := two_edges C f hv
  rcases side C f e hv hj with o | o <;> rcases side C f e' hv hj' with o' | o'
  · exact absurd (or_next f e.1 e'.1 o o') jj
  · exact ⟨⟨j, e, o⟩, j', e'.symm, o'⟩
  · exact ⟨⟨j', e', o'⟩, j, e.symm, o⟩
  · exact absurd (or_prev f e.1 e'.1 o o') jj

theorem edge_comb {i j : I} (e : Ed u i j) {H1 H2 : Set I} {α1 α2 δ : Fin 4 → ℝ} (h1 : Exp u α1 H1) (h2 : Exp u α2 H2) (i1 : i ∈ H1) (j1 : j ∈ H1) (i2 : i ∈ H2) (j2 : j ∈ H2)
    {k1 k2 : I} (a1 : k1 ∈ H1) (a2 : k2 ∈ H2) (b1 : k1 ∉ H2) (b2 : k2 ∉ H1) (d1 : δ ⬝ᵥ u i = 0) (d2 : δ ⬝ᵥ u j = 0) (e1 : 0 ≤ δ ⬝ᵥ u k1) (e2 : 0 ≤ δ ⬝ᵥ u k2) (k : I) : 0 ≤ δ ⬝ᵥ u k := by
  have p1 : α1 ⬝ᵥ u k2 ≠ 0 := fun q => b2 ((h1.2 _).2 q)
  have p2 : α2 ⬝ᵥ u k1 ≠ 0 := fun q => b1 ((h2.2 _).2 q)
  have comb : δ = (δ ⬝ᵥ u k2 / α1 ⬝ᵥ u k2) • α1 + (δ ⬝ᵥ u k1 / α2 ⬝ᵥ u k1) • α2 := by
    refine sub_eq_zero.1 (rank C h1 i1 j1 a1 b2 e.1 (fun q => b1 (q ▸ i2)) (fun q => b1 (q ▸ j2)) ?_ ?_ ?_ ?_) <;> rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    · rw [(h1.2 i).1 i1, (h2.2 i).1 i2, d1]; ring
    · rw [(h1.2 j).1 j1, (h2.2 j).1 j2, d2]; ring
    · rw [(h1.2 k1).1 a1, div_mul_cancel₀ _ p2]; ring
    · rw [(h2.2 k2).1 a2, div_mul_cancel₀ _ p1]; ring
  rw [comb, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg (div_nonneg e2 (h1.1 _)) (h1.1 _)) (mul_nonneg (div_nonneg e1 (h2.1 _)) (h2.1 _))

omit [Finite I] C in
/-- Two edges at `v` in one facet. -/
def Sh (u : I → Fin 4 → ℝ) (v j j' : I) : Prop := Ed u v j ∧ Ed u v j' ∧ ∃ H, Fc u H ∧ v ∈ H ∧ j ∈ H ∧ j' ∈ H

theorem improve {v : I} {τ γ : Fin 4 → ℝ} (t0 : τ ⬝ᵥ u v = 0) (tp : ∀ k, k ≠ v → 0 < τ ⬝ᵥ u k) (g0 : γ ⬝ᵥ u v = 0) {j : I} (e : Ed u v j) :
    (∀ k, k ≠ v → γ ⬝ᵥ u k / τ ⬝ᵥ u k ≤ γ ⬝ᵥ u j / τ ⬝ᵥ u j) ∨ ∃ j', Sh u v j j' ∧ γ ⬝ᵥ u j / τ ⬝ᵥ u j < γ ⬝ᵥ u j' / τ ⬝ᵥ u j' := by
  by_contra n; push Not at n
  obtain ⟨⟨k, kv, hk⟩, n⟩ := n
  obtain ⟨H1, H2, f1, f2, i1, j1, i2, j2, meet, _⟩ := two_facets C e
  have oth : ∀ H, Fc u H → v ∈ H → ∃ j' ∈ H, j' ≠ j ∧ Ed u v j' := fun H f hv => by
    obtain ⟨a, b, ha, hb, ab, ea, eb⟩ := two_edges C f hv
    by_cases q : a = j
    exacts [⟨b, hb, fun r => ab (q.trans r.symm), eb⟩, ⟨a, ha, q, ea⟩]
  obtain ⟨k1, hk1, a1, b1⟩ := oth H1 f1 i1
  obtain ⟨k2, hk2, a2, b2⟩ := oth H2 f2 i2
  have n1 : k1 ∉ H2 := fun q => by rcases meet _ hk1 q with r | r; exacts [b1.1 r.symm, a1 r]
  have n2 : k2 ∉ H1 := fun q => by rcases meet _ q hk2 with r | r; exacts [b2.1 r.symm, a2 r]
  have c1 := n k1 ⟨e, b1, H1, f1, i1, j1, hk1⟩
  have c2 := n k2 ⟨e, b2, H2, f2, i2, j2, hk2⟩
  obtain ⟨α1, h1⟩ := f1.1
  obtain ⟨α2, h2⟩ := f2.1
  have val : ∀ k, ((γ ⬝ᵥ u j / τ ⬝ᵥ u j) • τ - γ) ⬝ᵥ u k = (γ ⬝ᵥ u j / τ ⬝ᵥ u j) * τ ⬝ᵥ u k - γ ⬝ᵥ u k := fun k => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have := edge_comb C e h1 h2 i1 j1 i2 j2 hk1 hk2 n1 n2 (δ := (γ ⬝ᵥ u j / τ ⬝ᵥ u j) • τ - γ) (by rw [val, t0, g0]; ring) (by rw [val, div_mul_cancel₀ _ (tp j e.1.symm).ne', sub_self])
    (by rw [val]; have := (div_le_iff₀ (tp k1 b1.1.symm)).1 c1; linarith) (by rw [val]; have := (div_le_iff₀ (tp k2 b2.1.symm)).1 c2; linarith) k
  rw [val] at this
  have := (div_le_iff₀ (tp k kv)).2 (by linarith : γ ⬝ᵥ u k ≤ γ ⬝ᵥ u j / τ ⬝ᵥ u j * τ ⬝ᵥ u k)
  linarith

theorem conn_above {v : I} {τ γ : Fin 4 → ℝ} (t0 : τ ⬝ᵥ u v = 0) (tp : ∀ k, k ≠ v → 0 < τ ⬝ᵥ u k) (g0 : γ ⬝ᵥ u v = 0) (np : ∀ c : ℝ, γ ≠ c • τ) (μ : ℝ) {j j' : I} (e : Ed u v j) (e' : Ed u v j')
    (h : μ < γ ⬝ᵥ u j / τ ⬝ᵥ u j) (h' : μ < γ ⬝ᵥ u j' / τ ⬝ᵥ u j') : ReflTransGen (fun a b => Sh u v a b ∧ μ < γ ⬝ᵥ u a / τ ⬝ᵥ u a ∧ μ < γ ⬝ᵥ u b / τ ⬝ᵥ u b) j j' := by
  classical
  have := Fintype.ofFinite I
  set r : I → ℝ := fun k => γ ⬝ᵥ u k / τ ⬝ᵥ u k with hr
  have reach : ∀ n : ℕ, ∀ j, Ed u v j → μ < r j → (univ.filter fun k => r j < r k).card ≤ n →
      ∃ m, Ed u v m ∧ μ < r m ∧ (∀ k, k ≠ v → r k ≤ r m) ∧ ReflTransGen (fun a b => Sh u v a b ∧ μ < r a ∧ μ < r b) j m := fun n => by
    induction n with
    | zero =>
      intro j e h c
      rcases improve C t0 tp g0 e with m | ⟨j', s, l⟩
      · exact ⟨j, e, h, m, .refl⟩
      · have : j' ∈ univ.filter fun k => r j < r k := mem_filter.2 ⟨mem_univ _, l⟩
        rw [card_eq_zero.1 (Nat.le_zero.1 c)] at this; simp at this
    | succ n ih =>
      intro j e h c
      rcases improve C t0 tp g0 e with m | ⟨j', s, l⟩
      · exact ⟨j, e, h, m, .refl⟩
      · have l : r j < r j' := l
        have lt : (univ.filter fun k => r j' < r k).card < (univ.filter fun k => r j < r k).card := by
          refine card_lt_card ⟨fun k hk => mem_filter.2 ⟨mem_univ _, l.trans (mem_filter.1 hk).2⟩, fun q => ?_⟩
          exact absurd (mem_filter.1 (q (mem_filter.2 ⟨mem_univ _, l⟩))).2 (lt_irrefl _)
        obtain ⟨m, h1, h2, h3, h4⟩ := ih j' s.2.1 (h.trans l) (by omega)
        exact ⟨m, h1, h2, h3, ReflTransGen.head ⟨s, h, h.trans l⟩ h4⟩
  obtain ⟨m, a1, a2, a3, a4⟩ := reach _ j e h le_rfl
  obtain ⟨m', b1, b2, b3, b4⟩ := reach _ j' e' h' le_rfl
  have sy : ReflTransGen (fun a b => Sh u v a b ∧ μ < r a ∧ μ < r b) m' j' := by
    refine rt_symm (fun a b q => ?_) b4
    obtain ⟨⟨x, y, H, f, c1, c2, c3⟩, p, p'⟩ := q
    exact ⟨⟨y, x, H, f, c1, c3, c2⟩, p', p⟩
  by_cases mm : m = m'
  · subst mm; exact a4.trans sy
  have eq : r m = r m' := le_antisymm (b3 m a1.1.symm) (a3 m' b1.1.symm)
  have val : ∀ k, (r m • τ - γ) ⬝ᵥ u k = r m * τ ⬝ᵥ u k - γ ⬝ᵥ u k := fun k => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have nn : ∀ k, 0 ≤ (r m • τ - γ) ⬝ᵥ u k := fun k => by
    by_cases q : k = v
    · rw [q, val, t0, g0]; simp
    · rw [val]; have := (div_le_iff₀ (tp k q)).1 (a3 k q); linarith
  have zz : ∀ k, k ≠ v → r k = r m → (r m • τ - γ) ⬝ᵥ u k = 0 := fun k q e => by rw [val, ← e, hr]; simp only; rw [div_mul_cancel₀ _ (tp k q).ne', sub_self]
  have sh : Sh u v m m' := by
    refine ⟨a1, b1, {k | (r m • τ - γ) ⬝ᵥ u k = 0}, ⟨⟨_, nn, fun k => Iff.rfl⟩, ?_, v, m, m', ?_, zz m a1.1.symm rfl, zz m' b1.1.symm eq.symm, a1.1, b1.1, mm⟩, ?_, zz m a1.1.symm rfl, zz m' b1.1.symm eq.symm⟩
    · by_contra q; push Not at q
      exact np (r m) (sub_eq_zero.1 (C.span _ q)).symm
    · show (r m • τ - γ) ⬝ᵥ u v = 0; rw [val, t0, g0]; simp
    · show (r m • τ - γ) ⬝ᵥ u v = 0; rw [val, t0, g0]; simp
  exact (a4.tail ⟨sh, a2, b2⟩).trans sy

theorem conn_all {v j j' : I} (e : Ed u v j) (e' : Ed u v j') : ReflTransGen (Sh u v) j j' := by
  obtain ⟨τ, t0, tp⟩ := C.vert v
  obtain ⟨β, b0, b1, b2, _⟩ := ker3 (u v) (u j) 0
  have np : ∀ c : ℝ, β ≠ c • τ := fun c q => by
    rw [q, smul_dotProduct, smul_eq_mul] at b2
    have := (mul_eq_zero.1 b2).resolve_right (tp j e.1.symm).ne'
    rw [this, zero_smul] at q; exact b0 q
  obtain ⟨μ, h1, h2⟩ : ∃ μ, μ < β ⬝ᵥ u j / τ ⬝ᵥ u j ∧ μ < β ⬝ᵥ u j' / τ ⬝ᵥ u j' := ⟨min (β ⬝ᵥ u j / τ ⬝ᵥ u j) (β ⬝ᵥ u j' / τ ⬝ᵥ u j') - 1, by have := min_le_left (β ⬝ᵥ u j / τ ⬝ᵥ u j) (β ⬝ᵥ u j' / τ ⬝ᵥ u j'); linarith, by have := min_le_right (β ⬝ᵥ u j / τ ⬝ᵥ u j) (β ⬝ᵥ u j' / τ ⬝ᵥ u j'); linarith⟩
  exact rt_mono (fun _ _ q => q.1) (conn_above C t0 tp b1 np μ e e' h1 h2)

/-- Two edges at `v` on the positive side of a form are joined on the positive side. -/
theorem conn_pos {v : I} {γ : Fin 4 → ℝ} (g0 : γ ⬝ᵥ u v = 0) {j j' : I} (e : Ed u v j) (e' : Ed u v j') (h : 0 < γ ⬝ᵥ u j) (h' : 0 < γ ⬝ᵥ u j') :
    ReflTransGen (fun a b => Sh u v a b ∧ 0 < γ ⬝ᵥ u a ∧ 0 < γ ⬝ᵥ u b) j j' := by
  obtain ⟨τ, t0, tp⟩ := C.vert v
  by_cases np : ∀ c : ℝ, γ ≠ c • τ
  · refine rt_mono (fun a b q => ⟨q.1, ?_, ?_⟩) (conn_above C t0 tp g0 np 0 e e' (div_pos h (tp _ e.1.symm)) (div_pos h' (tp _ e'.1.symm)))
    · exact (div_pos_iff_of_pos_right (tp _ q.1.1.1.symm)).1 q.2.1
    · exact (div_pos_iff_of_pos_right (tp _ q.1.2.1.1.symm)).1 q.2.2
  · push Not at np
    obtain ⟨c, rfl⟩ := np
    rw [smul_dotProduct, smul_eq_mul] at h
    have c0 : 0 < c := pos_of_mul_pos_left h (tp _ e.1.symm).le
    refine rt_mono (fun a b q => ⟨q, ?_, ?_⟩) (conn_all C e e') <;> rw [smul_dotProduct, smul_eq_mul]
    exacts [mul_pos c0 (tp _ q.1.1.symm), mul_pos c0 (tp _ q.2.1.1.symm)]

end

/-! ## The web -/

open Classical in
/-- The web of the polytope. `F0` only fills the values at pairs that are not edges. -/
noncomputable def webOf (u : I → Fin 4 → ℝ) (F0 : {H // Fc u H}) : Web I {H // Fc u H} where
  Adj := Ed u
  symm := Ed.symm
  ne h := h.1
  L i j := if h : ∃ H : {H // Fc u H}, Or u H.1 i j then h.choose else F0

section

variable [Finite I] (C : Cone u) {F0 : {H // Fc u H}}

include C

theorem L_or {i j : I} (e : Ed u i j) : Or u ((webOf u F0).L i j).1 i j := by
  classical
  obtain ⟨H, f, o⟩ := (or_pair C e).1
  have h : ∃ H : {H // Fc u H}, Or u H.1 i j := ⟨⟨H, f⟩, o⟩
  show Or u (if h : ∃ H : {H // Fc u H}, Or u H.1 i j then h.choose else F0).1 i j
  rw [dif_pos h]; exact h.choose_spec

theorem L_eq {i j : I} (e : Ed u i j) {H : {H // Fc u H}} (o : Or u H.1 i j) : (webOf u F0).L i j = H :=
  Subtype.ext ((or_pair C e).2 _ _ ((webOf u F0).L i j).2 H.2 (L_or C e) o)

theorem at_iff {v : I} {H : {H // Fc u H}} : (webOf u F0).At v H ↔ v ∈ H.1 := by
  constructor
  · rintro ⟨c, e, rfl⟩; exact (L_or C e).1
  · intro hv
    obtain ⟨⟨j, e, o⟩, _⟩ := out_in C H.2 hv
    exact ⟨j, e, L_eq C e o⟩

theorem L_next_inj {v j j' : I} (e : Ed u v j) (e' : Ed u v j') (h : (webOf u F0).L v j = (webOf u F0).L v j') : j = j' :=
  or_next ((webOf u F0).L v j).2 e.1 e'.1 (L_or C e) (h ▸ L_or C e')

theorem L_prev_inj {v j j' : I} (e : Ed u v j) (e' : Ed u v j') (h : (webOf u F0).L j v = (webOf u F0).L j' v) : j = j' :=
  or_prev ((webOf u F0).L j v).2 e.1 e'.1 (L_or C e.symm) (h ▸ L_or C e'.symm)

theorem rho_ex (v : I) (j : {j // Ed u v j}) : ∃ m : {j // Ed u v j}, (webOf u F0).L m.1 v = (webOf u F0).L v j.1 := by
  obtain ⟨_, m, e, o⟩ := out_in C ((webOf u F0).L v j.1).2 (L_or C j.2).1
  exact ⟨⟨m, e.symm⟩, L_eq C e o⟩

/-- From the outgoing to the incoming edge of a facet. -/
noncomputable def rho (F0 : {H // Fc u H}) (v : I) : Equiv.Perm {j // Ed u v j} :=
  Equiv.ofBijective (fun j => (rho_ex C (F0 := F0) v j).choose) (Finite.injective_iff_bijective.1 fun j j' h => by
    have a := (rho_ex C (F0 := F0) v j).choose_spec
    have b := (rho_ex C (F0 := F0) v j').choose_spec
    have h : (rho_ex C (F0 := F0) v j).choose = (rho_ex C (F0 := F0) v j').choose := h
    rw [h] at a
    exact Subtype.ext (L_next_inj C j.2 j'.2 (a.symm.trans b)))

theorem rho_spec (v : I) (j : {j // Ed u v j}) : (webOf u F0).L (rho C F0 v j).1 v = (webOf u F0).L v j.1 := (rho_ex C (F0 := F0) v j).choose_spec

theorem sh_rho {v : I} {j j' : {j // Ed u v j}} (s : Sh u v j.1 j'.1) : (rho C F0 v).SameCycle j j' := by
  obtain ⟨_, _, H, f, hv, hj, hj'⟩ := s
  by_cases jj : j = j'
  · rw [jj]
  have up : ∀ a b : {j // Ed u v j}, Or u H v a.1 → Or u H b.1 v → rho C F0 v a = b := fun a b oa ob =>
    Subtype.ext (L_prev_inj C (F0 := F0) (rho C F0 v a).2 b.2 (by rw [rho_spec, L_eq C a.2 (H := ⟨H, f⟩) oa, L_eq C b.2.symm (H := ⟨H, f⟩) ob]))
  rcases side C f j.2 hv hj with o | o <;> rcases side C f j'.2 hv hj' with o' | o'
  · exact absurd (Subtype.ext (or_next f j.2.1 j'.2.1 o o')) jj
  · rw [← up j j' o o']; exact (Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl _ _)
  · rw [← up j' j o' o]; exact (Equiv.Perm.sameCycle_apply_left).2 (Equiv.Perm.SameCycle.refl _ _)
  · exact absurd (Subtype.ext (or_prev f j.2.1 j'.2.1 o o')) jj

theorem rho_trans (v : I) (j j' : {j // Ed u v j}) : ∃ n : ℕ, ((rho C F0 v) ^ n) j = j' := by
  have : (rho C F0 v).SameCycle j j' := by
    have key : ∀ k, ReflTransGen (Sh u v) j.1 k → ∃ e : Ed u v k, (rho C F0 v).SameCycle j ⟨k, e⟩ := fun k h => by
      induction h with
      | refl => exact ⟨j.2, Equiv.Perm.SameCycle.refl _ _⟩
      | tail _ s ih =>
        obtain ⟨e, h⟩ := ih
        exact ⟨s.2.1, h.trans (sh_rho C (j := ⟨_, e⟩) (j' := ⟨_, s.2.1⟩) s)⟩
    exact (key _ (conn_all C j.2 j'.2)).2
  obtain ⟨n, _, h⟩ := this.exists_pow_eq'
  exact ⟨n, h⟩

theorem web_through {v a c : I} (ha : Ed u v a) (hc : Ed u v c) (ac : a ≠ c) : (webOf u F0).Left v a c ((webOf u F0).L a v) := by
  have key : ∀ n : ℕ, ((((rho C F0 v) ^ n) ⟨c, hc⟩).1 ≠ a ∧ (webOf u F0).Left v a c ((webOf u F0).L v (((rho C F0 v) ^ n) ⟨c, hc⟩).1)) ∨ (webOf u F0).Left v a c ((webOf u F0).L a v) := fun n => by
    induction n with
    | zero => exact Or.inl ⟨ac.symm, .refl⟩
    | succ n ih =>
      rcases ih with ⟨h1, h2⟩ | h
      · rw [pow_succ', Equiv.Perm.mul_apply]
        set j := ((rho C F0 v) ^ n) ⟨c, hc⟩
        have sp := rho_spec C (F0 := F0) v j
        by_cases qa : (rho C F0 v j).1 = a
        · right; rw [← qa, sp]; rw [← qa] at h2; exact qa ▸ h2
        by_cases qc : (rho C F0 v j).1 = c
        · left; rw [qc]; exact ⟨ac.symm, .refl⟩
        · exact Or.inl ⟨qa, h2.tail ⟨_, (rho C F0 v j).2, qa, qc, Or.inr ⟨sp.symm, rfl⟩⟩⟩
      · exact Or.inr h
  obtain ⟨n, hn⟩ := rho_trans C (F0 := F0) v ⟨c, hc⟩ ⟨a, ha⟩
  rcases key n with ⟨h, _⟩ | h
  · exact absurd (by rw [hn]) h
  · exact h

theorem web_star {v a c : I} {H : {H // Fc u H}} (ha : Ed u v a) (hc : Ed u v c) (hv : (webOf u F0).At v H) : (webOf u F0).Left v a c H ∨ (webOf u F0).Left v c a H := by
  have key : ∀ n : ℕ, (webOf u F0).Left v a c ((webOf u F0).L v (((rho C F0 v) ^ n) ⟨c, hc⟩).1) ∨ (webOf u F0).Left v c a ((webOf u F0).L v (((rho C F0 v) ^ n) ⟨c, hc⟩).1) := fun n => by
    induction n with
    | zero => exact Or.inl .refl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set j := ((rho C F0 v) ^ n) ⟨c, hc⟩
      have sp := rho_spec C (F0 := F0) v j
      by_cases qa : (rho C F0 v j).1 = a
      · right; rw [qa]; exact .refl
      by_cases qc : (rho C F0 v j).1 = c
      · left; rw [qc]; exact .refl
      rcases ih with h | h
      · exact Or.inl (h.tail ⟨_, (rho C F0 v j).2, qa, qc, Or.inr ⟨sp.symm, rfl⟩⟩)
      · exact Or.inr (h.tail ⟨_, (rho C F0 v j).2, qc, qa, Or.inr ⟨sp.symm, rfl⟩⟩)
  obtain ⟨j, e, rfl⟩ := hv
  obtain ⟨n, hn⟩ := rho_trans C (F0 := F0) v ⟨c, hc⟩ ⟨j, e⟩
  have := key n
  rw [hn] at this; exact this

end

end LiftLemma
