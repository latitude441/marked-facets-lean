/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Cutface

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
In every dimension a body is slab-equivalent to a simplex of n of its vertices.
S is any set, F a class of functions S -> R that is closed under +, *, 1/f for f without zero, and holds the constant algebraic numbers (`FunCls F`). A BODY is `Fam F x l Z`: for each y in S the vectors x y w (w in W) are the vertex rays and the forms l y f (f in Phi) the facets of one pointed full-dimensional polyhedral cone in R^n, each ray and each facet listed once, all entries in F, and l y f is 0 at x y w exactly if Z f w; the table Z does not depend on y. `Slab F h D D'`: there is a body in R^(n+1) = R x R^n with one facet {first coordinate 0} that carries the vectors D, a disjoint facet {first coordinate = h} that carries the vectors D', and entries in F. `Good F h T`: T_1, .., T_n are a basis of R^n, positive for h, with entries in F. `On Z T w`: w is on all facets of the set T; so T stands for a FACE.
A TOP is a vertex t with a facet that holds every vertex but t.
 (1) `tops_all`: if n different vertices t_i are tops, with facets g_i, there is no other vertex. The matrix (l_(g_i) . x_(t_j)) is diagonal with entries not 0, so the l_(g_i) are a basis of the dual space; a further vertex w has l_(g_i) . x_w = 0 for all i, so x_w = 0, against h . x_w > 0. Then the body is the simplex of the t_i (`tops_end`).
 (2) `cut1`, one cut. Let t_0, .., t_(k-1) be tops, k < n, and c a vertex that is not one of them. Cut the body near c (`keep1`): the part at c is a body with the vertices c and x_w + mu_w x_c for the neighbours w of c, mu_w > 0 in F; its facets are the facets at c and the cut; and the old body is slab-equivalent to it. c is a top of the new body: the cut holds all other vertices. Each old top t_i is a neighbour of c: let u be a vertex on all facets that hold c and t_i, u not t_i, u not c. Some facet f holds c and not u. f does not hold t_i, so all vertices of f lie on the facet g_i, so f = g_i; but g_i holds u. So t_i gives a vertex of the new body, and g_i (it holds c) shows that it is a top. Now let n vertices of the new body be given, `Good`, with c among them at place k. Each other one is x_(s_i) + mu x_c. So they come from the n old vertices s_i (s_k = c) by adding positive multiples of the one vector x_c; the old vectors are a basis too, and the two simplices are slab-equivalent (`slab_addp`).
 (3) `cuts`: induction on n - k. In the state k all tops are on the face T k, and c is taken on T (k+1), not on T k; so c is not a top. All faces T j, j > k, hold c, and they stay faces with the same names. For j > k there is a vertex u on T (j+1), not on T j; the sum of the forms of T j is 0 at c and positive at u; so an edge from c inside the face T (j+1) goes to a vertex off T j (`edge_in`): the condition holds in the new body. After n cuts all n vertices are tops: (1).
 (4) `cuts0`: without a flag, c is any vertex that is not a top. It exists for k < n, because fewer than n vectors do not span R^n (`few`).

Notes on the statements. The vertices s_i of `flag_ex` are chosen by the proof; ANY choice is allowed in `flag_slab` of `Library/MarkedFacesEveryDim/FlagChange.lean`. No rank of a face is assumed: a strict chain of n + 1 faces has the ranks 0, .., n by itself. Nothing is assumed about S but that it is not empty. In a direct proof one follows rays z_i; this proof follows vertices back through the cuts and is shorter; the statement is the same.

=== STATEMENTS
* `flag_ex`: T 0 >= T 1 >= .. are sets of facets (so the faces grow) and for each j < n a vertex is on the face T (j+1) and not on the face T j. Then there are vertices s_0, .., s_(n-1), s_i on T (i+1) and not on T i, so that (x_(s_i)) is `Good` and the body is slab-equivalent to the simplex of the x_(s_i).
* `simplex_ex`: the same without a flag, for some n vertices.
* `tops_all`: n vertices, each of them the only vertex off one facet: these are all vertices
* `good_inj`: a simplex has n different vectors
* `few`: fewer than n vectors are not all the vertices of a body in R^n
* `tops_end`: all n vertices are tops: the body is a simplex
* `cut1`: ONE CUT at a vertex c that is not a top: c and the old tops are tops of the new body, and each simplex of vertices of the new body that has these tops comes from a simplex of vertices of the old one
* `cuts`: the cuts at the vertices of a flag, one after the other
* `cuts0`: the same without a flag: cut at any vertex that is not yet a top
-/

/-! # Marked faces every dim: flag simplex

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.De

open PT4.Dm PT4.Jc PT4.Jl

open PT4.NocE (On edge_in sepV)

open PT4.Fac (sumT)

attribute [local instance] Classical.propDecidable

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

/-- n vertices, each of them the only vertex off one facet: these are all vertices -/
theorem tops_all {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {h : EV n} (h0 : ∀ v, 0 < h ⬝ᵥ x v)
    {t : Fin n → W} (tp : ∀ i, ∃ g, ∀ w, Z g w ↔ w ≠ t i) (inj : Function.Injective t) : Function.Bijective t := by
  refine ⟨inj, fun w => ?_⟩
  by_contra q; push Not at q
  choose g hg using tp
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => l (g i)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => x (t i)
  have e : A * Bᵀ = diagonal fun i => l (g i) ⬝ᵥ x (t i) := by
    ext i j
    rw [diagonal_apply]
    show l (g i) ⬝ᵥ x (t j) = _
    split_ifs with r
    · rw [r]
    · exact (tb _ _).2 ((hg i _).2 fun z => r (inj z).symm)
  have dA : A.det ≠ 0 := fun z => by
    have := congrArg Matrix.det e
    rw [det_mul, z, zero_mul, det_diagonal] at this
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 this.symm
    exact (hg i _).1 ((tb _ _).1 hi) rfl
  have z0 : x w = 0 := Matrix.eq_zero_of_mulVec_eq_zero dA (funext fun i => (tb _ _).2 ((hg i w).2 fun z => q i z.symm))
  have := h0 w; rw [z0, dotProduct_zero] at this; exact lt_irrefl _ this

/-- a simplex has n different vectors -/
theorem good_inj {h : S → EV n} {T : S → Fin n → EV n} (G : PT4.Jl.Good F h T) (y : S) {i j : Fin n} (e : T y i = T y j) : i = j := by
  by_contra q
  have h1 := G.dual y i i; have h2 := G.dual y i j
  rw [ite_eq_left rfl, e] at h1; rw [ite_eq_right q, h1] at h2; exact one_ne_zero h2

/-- fewer than n vectors are not all the vertices of a body in R^n -/
theorem few {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} (P : Pol x l) {m : ℕ} (hm : m < n) (u : Fin n → W) (hu : ∀ w, ∃ i, i.1 < m ∧ w = u i) : False := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => if i.1 < m then x (u i) else 0
  have d : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨m, hm⟩ fun j => by
    show (if m < m then x (u ⟨m, hm⟩) else 0) j = 0; rw [ite_eq_right (lt_irrefl m)]; rfl
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  refine z0 (zero_of P (u ⟨m, hm⟩) fun w => ?_)
  obtain ⟨i, i1, rfl⟩ := hu w
  have : (if i.1 < m then x (u i) else 0) ⬝ᵥ z = 0 := congrFun hz i
  rwa [ite_eq_left i1, dotProduct_comm] at this

/-- all n vertices are tops: the body is a simplex -/
theorem tops_end (hF : FunCls F) (y0 : S) (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop}
    (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) {t : Fin n → W} (tp : ∀ i, ∃ g, ∀ w, Z g w ↔ w ≠ t i) (inj : Function.Injective t) :
    PT4.Jl.Good F h (fun y i => x y (t i)) ∧ Slab F h x fun y i => x y (t i) := by
  have bj := tops_all (P.tab y0) (h0 y0) tp inj
  have G : PT4.Jl.Good F h fun y i => x y (t i) := ⟨fun i => P.xr _, fun y i => h0 y _, fun y z hz => by
    refine zero_of (P.pol y) (t ⟨0, by omega⟩) fun w => ?_
    obtain ⟨j, rfl⟩ := bj.2 w; exact hz j⟩
  have s : Slab F h (fun y i => x y (t i)) x := (slab_self hF hn hh G).rel hF (Equiv.ofBijective t bj).symm (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun y w => by
    rw [one_smul]; exact congrArg (x y) ((Equiv.ofBijective t bj).apply_symm_apply w).symm
  exact ⟨G, s.symm hF hh⟩

/-- ONE CUT at a vertex c that is not a top: c and the old tops are tops of the new body, and each simplex of vertices of the new body that has these tops comes from a simplex of vertices of the old one -/
theorem cut1 (hF : FunCls F) (y0 : S) (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {k : ℕ} (kn : k < n) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop}
    (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) {t : Fin n → W} (tp : ∀ i, i.1 < k → ∃ g, ∀ w, Z g w ↔ w ≠ t i) (inj : ∀ i j, i.1 < k → j.1 < k → t i = t j → i = j)
    {c : W} (tc : ∀ i, i.1 < k → t i ≠ c) (ne : ∃ w, w ≠ c) :
    ∃ (x' : S → KV Z c → EV n) (l' : S → {f // Z f c} ⊕ Unit → EV n) (t' : Fin n → KV Z c), Fam F x' l' (kZ Z c) ∧ (∀ y o, 0 < h y ⬝ᵥ x' y o) ∧
      (∀ i, i.1 < k → ∃ e : Ed Z c (t i), t' i = some ⟨t i, e⟩) ∧ (∀ i, ¬ i.1 < k → t' i = none) ∧
      (∀ i, i.1 < k + 1 → ∃ g, ∀ w, kZ Z c g w ↔ w ≠ t' i) ∧ (∀ i j, i.1 < k + 1 → j.1 < k + 1 → t' i = t' j → i = j) ∧
      ∀ σ' : Fin n → KV Z c, (∀ i, i.1 < k + 1 → σ' i = t' i) → PT4.Jl.Good F h (fun y i => x' y (σ' i)) → Slab F h x' (fun y i => x' y (σ' i)) →
        (∀ i, i.1 ≠ k → σ' i ≠ none) ∧ PT4.Jl.Good F h (fun y i => x y ((σ' i).elim c fun w => w.1)) ∧ Slab F h x fun y i => x y ((σ' i).elim c fun w => w.1) := by
  let i0 : Fin n := ⟨k, kn⟩
  obtain ⟨μ, μr, μ0, s1, l1, P1⟩ := keep1 hF hn P hh h0 c ne
  have h1 : ∀ y o, 0 < h y ⬝ᵥ kX x Z c μ y o := by
    rintro y (_ | w)
    · exact h0 y c
    · show 0 < h y ⬝ᵥ (x y w.1 + μ y w.1 • x y c)
      rw [dotProduct_add, dotProduct_smul]; exact add_pos (h0 y _) (mul_pos (μ0 y _ w.2.1) (h0 y c))
  have ed : ∀ i : Fin n, i.1 < k → Ed Z c (t i) := fun i hi => ⟨tc i hi, fun u hu => by
    by_cases q : u = t i
    · exact .inr q
    left; by_contra r
    obtain ⟨f, f1, f2⟩ := sepV (P.pol y0) (P.tab y0) r
    obtain ⟨g, hg⟩ := tp i hi
    by_cases r' : Z f (t i)
    · exact f2 (hu f f1 r')
    · have : g = f := sub_eq (P.pol y0) fun w hw => (P.tab y0 g w).2 ((hg w).2 fun e => r' (e ▸ (P.tab y0 f w).1 hw))
      exact f2 (this ▸ (hg u).2 q)⟩
  let t' : Fin n → KV Z c := fun i => if q : i.1 < k then some ⟨t i, ed i q⟩ else none
  have t1 : ∀ i (q : i.1 < k), t' i = some ⟨t i, ed i q⟩ := fun i q => dite_eq_left q
  have t2 : ∀ i : Fin n, ¬ i.1 < k → t' i = none := fun i q => dite_eq_right q
  refine ⟨kX x Z c μ, l1, t', P1, h1, fun i q => ⟨ed i q, t1 i q⟩, t2, fun i hi => ?_, fun i j hi hj q => ?_, fun σ' a1 a3 a4 => ?_⟩
  · by_cases q : i.1 < k
    · rw [t1 i q]
      obtain ⟨g, hg⟩ := tp i q
      refine ⟨.inl ⟨g, (hg c).2 (tc i q).symm⟩, ?_⟩
      rintro (_ | w)
      · exact iff_of_true trivial (by simp)
      · refine (hg w.1).trans (not_congr ⟨fun e => congrArg some (Subtype.ext e), fun e => congrArg Subtype.val (Option.some.inj e)⟩)
    · rw [t2 i q]
      refine ⟨.inr (), ?_⟩
      rintro (_ | w)
      · exact iff_of_false (fun q => q) (not_not.2 rfl)
      · exact iff_of_true trivial (by simp)
  · by_cases r : i.1 < k <;> by_cases r' : j.1 < k
    · rw [t1 i r, t1 j r'] at q
      exact inj i j r r' (congrArg Subtype.val (Option.some.inj q))
    · rw [t1 i r, t2 j r'] at q; exact absurd q (by simp)
    · rw [t2 i r, t1 j r'] at q; exact absurd q (by simp)
    · exact Fin.ext (by omega)
  · let σ : Fin n → W := fun i => (σ' i).elim c fun w => w.1
    have s0 : σ' i0 = none := (a1 i0 (Nat.lt_succ_self k)).trans (t2 i0 (lt_irrefl k))
    have sn : ∀ i, i ≠ i0 → σ' i ≠ none := fun i hi q => hi (good_inj a3 y0 (by simp only [q, s0]))
    have sc : σ i0 = c := by show (σ' i0).elim _ _ = _; rw [s0]; rfl
    have ss : ∀ i, i ≠ i0 → ∃ w : {w // Ed Z c w}, σ' i = some w ∧ σ i = w.1 := fun i hi => by
      rcases hs : σ' i with _ | w
      · exact absurd hs (sn i hi)
      · exact ⟨w, rfl, by show (σ' i).elim _ _ = _; rw [hs]; rfl⟩
    let f : S → Fin n → ℝ := fun y i => if i = i0 then 1 else μ y (σ i)
    have e : (fun y i => kX x Z c μ y (σ' i)) = tadd (fun y i => x y (σ i)) i0 f := by
      funext y i
      by_cases q : i = i0
      · subst q; rw [s0]; show x y c = if i0 = i0 then x y (σ i0) else _; rw [ite_eq_left rfl, sc]
      · obtain ⟨w, w1, w2⟩ := ss i q
        rw [w1]
        show x y w.1 + μ y w.1 • x y c = if i = i0 then _ else x y (σ i) + (if i = i0 then 1 else μ y (σ i)) • x y (σ i0)
        rw [ite_eq_right q, ite_eq_right q, sc, w2]
    have G : PT4.Jl.Good F h fun y i => x y (σ i) := ⟨fun i => P.xr _, fun y i => h0 y _, fun y z hz => a3.sp y z fun i => by
      rw [show kX x Z c μ y (σ' i) = _ from congrFun (congrFun e y) i]
      by_cases q : i = i0
      · rw [tadd, ite_eq_left q]; exact hz i0
      · rw [tadd, ite_eq_right q, dotProduct_add, dotProduct_smul, hz, hz, smul_zero, add_zero]⟩
    have s2 := slab_addp hF hn hh G i0 (f := f) (fun i => by
      by_cases q : i = i0
      · simpa [f, q] using cls_one hF
      · simpa [f, q] using μr (σ i)) fun y i => by
        by_cases q : i = i0
        · simp [f, q]
        · obtain ⟨w, w1, w2⟩ := ss i q
          simp only [f, ite_eq_right q]; exact μ0 y _ (by rw [w2]; exact w.2.1)
    rw [e] at a4
    exact ⟨fun i hi => sn i fun q => hi (congrArg Fin.val q), G, s1.trans hF hn hh (a4.trans hF hn hh (s2.symm hF hh))⟩

/-- the cuts at the vertices of a flag, one after the other -/
theorem cuts (hF : FunCls F) (y0 : S) (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) : ∀ (m k : ℕ), k + m = n → ∀ {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop},
    Fam F x l Z → (∀ y v, 0 < h y ⬝ᵥ x y v) → ∀ T : ℕ → Set Φ, (∀ j, T (j + 1) ⊆ T j) → (∀ j, k ≤ j → j < n → ∃ u, On Z (T (j + 1)) u ∧ ¬ On Z (T j) u) →
    ∀ t : Fin n → W, (∀ i, i.1 < k → On Z (T k) (t i)) → (∀ i, i.1 < k → ∃ g, ∀ w, Z g w ↔ w ≠ t i) → (∀ i j, i.1 < k → j.1 < k → t i = t j → i = j) →
    ∃ σ : Fin n → W, (∀ i, i.1 < k → σ i = t i) ∧ (∀ i, k ≤ i.1 → On Z (T (i.1 + 1)) (σ i) ∧ ¬ On Z (T i.1) (σ i)) ∧ PT4.Jl.Good F h (fun y i => x y (σ i)) ∧ Slab F h x fun y i => x y (σ i) := by
  intro m
  induction m with
  | zero =>
    intro k hk W Φ _ _ x l Z P h0 T an ex t tn tp inj
    have kn : ∀ i : Fin n, i.1 < k := fun i => by have := i.2; omega
    obtain ⟨G, s⟩ := tops_end hF y0 hn hh P h0 (fun i => tp i (kn i)) fun i j q => inj i j (kn i) (kn j) q
    exact ⟨t, fun i _ => rfl, fun i hi => absurd (kn i) (by omega), G, s⟩
  | succ m ih =>
    intro k hk W Φ _ _ x l Z P h0 T an ex t tn tp inj
    have anti : Antitone T := antitone_nat_of_succ_le an
    have kn : k < n := by omega
    obtain ⟨c, c1, c2⟩ := ex k le_rfl kn
    have tc : ∀ i : Fin n, i.1 < k → t i ≠ c := fun i hi q => c2 (q ▸ tn i hi)
    have ne : ∃ w, w ≠ c := by
      by_contra q; push Not at q
      exact few (P.pol y0) (m := 1) (by omega) (fun _ => c) fun w => ⟨⟨0, by omega⟩, Nat.one_pos, q w⟩
    have oc : ∀ j, k + 1 ≤ j → On Z (T j) c := fun j hj f hf => c1 f (anti hj hf)
    obtain ⟨x1, l1, t', P1, h1, t1, t2, tp', inj', back⟩ := cut1 hF y0 hn hh kn P h0 tp inj tc ne
    let T' : ℕ → Set ({f // Z f c} ⊕ Unit) := fun j => {φ | ∃ f : {f // Z f c}, φ = .inl f ∧ f.1 ∈ T j}
    have on0 : ∀ j, On (kZ Z c) (T' j) none := by rintro j φ ⟨f, rfl, -⟩; trivial
    have on1 : ∀ j, k + 1 ≤ j → ∀ w : {w // Ed Z c w}, On (kZ Z c) (T' j) (some w) ↔ On Z (T j) w.1 := fun j hj w =>
      ⟨fun H f hf => H (.inl ⟨f, oc j hj f hf⟩) ⟨_, rfl, hf⟩, by rintro H φ ⟨f, rfl, hf⟩; exact H f.1 hf⟩
    obtain ⟨σ', a1, a2, a3, a4⟩ := ih (k + 1) (by omega) P1 h1 T' (by rintro j φ ⟨f, rfl, hf⟩; exact ⟨f, rfl, an j hf⟩)
      (fun j hj jn => by
        obtain ⟨u, u1, u2⟩ := ex j (by omega) jn
        obtain ⟨a, ha⟩ := sumT (P.pol y0) (P.tab y0) (T j)
        obtain ⟨w, w1, w2, w3⟩ := edge_in (P.pol y0) (P.tab y0) (φ := a) ((ha c).2.2 (oc j hj)) _ (T (j + 1)) le_rfl (oc _ (by omega)) u u1 (lt_of_le_of_ne (ha u).1 fun q => u2 ((ha u).2.1 q.symm))
        refine ⟨some ⟨w, w2.1.symm, w2.2⟩, (on1 _ (by omega) _).2 w1, fun q => w3.ne' ((ha w).2.2 ((on1 _ hj _).1 q))⟩)
      t' (fun i hi => by
        by_cases q : i.1 < k
        · obtain ⟨e, he⟩ := t1 i q
          rw [he]; exact (on1 _ le_rfl _).2 fun f hf => tn i q f (an k hf)
        · rw [t2 i q]; exact on0 _) tp' inj'
    obtain ⟨sn, G, s⟩ := back σ' a1 a3 a4
    refine ⟨_, fun i hi => ?_, fun i hi => ?_, G, s⟩
    · obtain ⟨e, he⟩ := t1 i hi
      rw [a1 i (by omega), he]; rfl
    · by_cases q : i.1 = k
      · rw [a1 i (by omega), t2 i (by omega), q]; exact ⟨c1, c2⟩
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (sn i q)
        have := a2 i (by omega)
        rw [hw, on1 _ (by omega), on1 _ (by omega)] at this
        rw [hw]; exact this

/-- the same without a flag: cut at any vertex that is not yet a top -/
theorem cuts0 (hF : FunCls F) (y0 : S) (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) : ∀ (m k : ℕ), k + m = n → ∀ {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop},
    Fam F x l Z → (∀ y v, 0 < h y ⬝ᵥ x y v) → ∀ t : Fin n → W, (∀ i, i.1 < k → ∃ g, ∀ w, Z g w ↔ w ≠ t i) → (∀ i j, i.1 < k → j.1 < k → t i = t j → i = j) →
    ∃ σ : Fin n → W, PT4.Jl.Good F h (fun y i => x y (σ i)) ∧ Slab F h x fun y i => x y (σ i) := by
  intro m
  suffices H : ∀ (k : ℕ), k + m = n → ∀ {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop},
      Fam F x l Z → (∀ y v, 0 < h y ⬝ᵥ x y v) → ∀ t : Fin n → W, (∀ i, i.1 < k → ∃ g, ∀ w, Z g w ↔ w ≠ t i) → (∀ i j, i.1 < k → j.1 < k → t i = t j → i = j) →
      ∃ σ : Fin n → W, (∀ i, i.1 < k → σ i = t i) ∧ PT4.Jl.Good F h (fun y i => x y (σ i)) ∧ Slab F h x fun y i => x y (σ i) by
    intro k hk W Φ _ _ x l Z P h0 t tp inj
    obtain ⟨σ, -, r⟩ := H k hk P h0 t tp inj
    exact ⟨σ, r⟩
  induction m with
  | zero =>
    intro k hk W Φ _ _ x l Z P h0 t tp inj
    have kn : ∀ i : Fin n, i.1 < k := fun i => by have := i.2; omega
    exact ⟨t, fun i _ => rfl, tops_end hF y0 hn hh P h0 (fun i => tp i (kn i)) fun i j q => inj i j (kn i) (kn j) q⟩
  | succ m ih =>
    intro k hk W Φ _ _ x l Z P h0 t tp inj
    have kn : k < n := by omega
    obtain ⟨c, tc⟩ : ∃ c, ∀ i : Fin n, i.1 < k → t i ≠ c := by
      by_contra q; push Not at q
      exact few (P.pol y0) kn t fun w => by obtain ⟨i, i1, i2⟩ := q w; exact ⟨i, i1, i2.symm⟩
    have ne : ∃ w, w ≠ c := by
      by_contra q; push Not at q
      exact few (P.pol y0) (m := 1) (by omega) (fun _ => c) fun w => ⟨⟨0, by omega⟩, Nat.one_pos, q w⟩
    obtain ⟨x1, l1, t', P1, h1, t1, t2, tp', inj', back⟩ := cut1 hF y0 hn hh kn P h0 tp inj tc ne
    obtain ⟨σ', a1, a3, a4⟩ := ih (k + 1) (by omega) P1 h1 t' tp' inj'
    obtain ⟨sn, G, s⟩ := back σ' a1 a3 a4
    refine ⟨_, fun i hi => ?_, G, s⟩
    obtain ⟨e, he⟩ := t1 i hi
    rw [a1 i (by omega), he]; rfl

/-- a body with a flag of faces: there are vertices v_i in face i+1, not in face i, so that the body is slab-equivalent to the simplex of the v_i -/
theorem flag_ex (hF : FunCls F) [Nonempty S] (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop}
    (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) {T : ℕ → Set Φ} (an : ∀ j, T (j + 1) ⊆ T j) (ex : ∀ j, j < n → ∃ u, On Z (T (j + 1)) u ∧ ¬ On Z (T j) u) :
    ∃ σ : Fin n → W, (∀ i : Fin n, On Z (T (i.1 + 1)) (σ i) ∧ ¬ On Z (T i.1) (σ i)) ∧ PT4.Jl.Good F h (fun y i => x y (σ i)) ∧ Slab F h x fun y i => x y (σ i) := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨u, -⟩ := ex 0 (by omega)
  obtain ⟨σ, -, a, b, c⟩ := cuts hF y0 hn hh n 0 (by omega) P h0 T an (fun j _ => ex j) (fun _ => u) (fun i hi => absurd hi (by omega)) (fun i hi => absurd hi (by omega)) fun i j hi => absurd hi (by omega)
  exact ⟨σ, fun i => a i (by omega), b, c⟩

/-- every body is slab-equivalent to a simplex of n of its vertices -/
theorem simplex_ex (hF : FunCls F) [Nonempty S] (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop}
    (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) : ∃ σ : Fin n → W, PT4.Jl.Good F h (fun y i => x y (σ i)) ∧ Slab F h x fun y i => x y (σ i) := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨u⟩ : Nonempty W := by
    by_contra q
    have := not_nonempty_iff.1 q
    have z : (fun _ => 1 : EV n) = 0 := by
      obtain ⟨c, -, hc⟩ := (P.pol y0).comp (fun _ => 1) fun f => by obtain ⟨v, -⟩ := (P.pol y0).nz f; exact isEmptyElim v
      rw [hc]; exact Finset.sum_of_isEmpty _
    exact one_ne_zero (congrFun z ⟨0, by omega⟩)
  exact cuts0 hF y0 hn hh n 0 (by omega) P h0 (fun _ => u) (fun i hi => absurd hi (by omega)) fun i j hi => absurd hi (by omega)

end PT4.De
