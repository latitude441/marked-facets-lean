/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.AllIdeals
public import Library.SlackRing.TruncatedRing
public import Library.AllDims.Base
public import Library.DimThree.Few

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The ring of a pyramid is the ring of its base

=== SOURCE
The last paragraph of the proof of Theorem J (Section A.10, "Larger dimensions"): for the pyramid P' over a d-polytope P, A_{P'} is isomorphic to A_P and M(P') = M(P).

=== HAND PROOF
Let P' be the pyramid over P with the apex o.
(1) Facets. A set Z of vertices of P' is a face if and only if Z without o is a face of P (`Library/AllDims/Base.lean`). So the facets of P' are the base g₀ = P, which does not contain o, and the pyramids over the facets of P, which contain o.
(2) Forests. In the graph of the pairs (a, g) with a not on g the edge o g₀ is a component, and the rest is the graph of P. So each spanning forest T of P' contains the edge o g₀, and its restriction to P is a spanning forest of P.
(3) Equations. Let A be a commutative ℚ-algebra. A matrix y over A that solves the equations of P' has y(o, g₀) = 1, y(o, g) = 0 for g ≠ g₀ and y(a, g₀) = 0 for a ≠ o. So y is a matrix x for P with one more row and column. If the minors of size d + 3 of y are 0, take one with the new row and column first: its expansion along the new row is a minor of size d + 2 of x, and each minor of x arises. Conversely let the minors of size d + 2 of x be 0. A minor of size d + 2 of y without the row o is a minor of x or has a zero column, so it is 0. A minor of size d + 3 of y with the row o twice is 0. If the row o occurs once, expand along it. If it does not occur, expand along the first row. In both cases all terms are 0.
(4) So C_{P'} and C_P have the same solutions over each A, and the two universal solutions give inverse isomorphisms. A real point of C_P is positive off the incidences if and only if the point of C_{P'} is. So the elements without a zero on M(P') go to the elements without a zero on M(P), and the localizations A_{P'} and A_P are isomorphic, with points going to points.

=== STATEMENTS
`cp_pyr`, `mp_pyr`, **`ap_pyr`**, and the facts of (1), (2), (3).
FIDELITY. `ap_pyr`: for each finite or infinite list v of points, for the pyramid `pyr v` and EACH spanning forest T of its graph, there is an isomorphism of ℚ-algebras AP (pyr v) T ≅ AP v (dF T), dF T the restriction of T to the base, that takes the points of M to the points of M. The definitions `AP`, `CP`, `MP`, `graph`, `SpanForest`, `pyr` are those of the library; nothing is assumed on v. The print has the two ideals of minors equal; here the rings are compared through their solutions over all ℚ-algebras, which says the same.
-/

open Module MvPolynomial PT4.GConv PT4.LocSch
open PU6 (IsPolytope IsFace ProjectivelyUnique)
open PT4.G (pyr)

namespace PT4.SlackRing

/-! ## 1. The facets of a pyramid -/

section facets

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

theorem pyr_face (Z : Set (Option V)) : IsFace (pyr v) Z ↔ IsFace v (some ⁻¹' Z) := PT4.G.faces_pyr (PT4.G.faceAs_pyr v) Z

theorem pre_cone (Z : Set V) : (some ⁻¹' (insert none (some '' Z)) : Set V) = Z := by ext i; simp

theorem range_face : IsFace (pyr v) (Set.range (some : V → Option V)) := (PT4.G.faceAs_pyr v).2.1

/-- the pyramid over a facet is a facet of the pyramid -/
theorem cone_facet {Z : Set V} (h : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet (pyr v) (insert none (some '' Z)) := by
  refine ⟨(pyr_face _).2 (by rw [pre_cone]; exact h.1), fun e => h.2.1 ?_, fun W hW hZ => ?_⟩
  · rw [← pre_cone Z, e]; rfl
  · have hn : none ∈ W := hZ (Set.mem_insert _ _)
    have h1 : Z ⊆ some ⁻¹' W := fun i hi => hZ (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
    rcases h.2.2 _ ((pyr_face W).1 hW) h1 with e | e
    · left; ext (_ | i)
      · simp [hn]
      · have : i ∈ some ⁻¹' W ↔ i ∈ Z := by rw [e]
        simpa using this
    · right; ext (_ | i)
      · simp [hn]
      · have : i ∈ some ⁻¹' W := by rw [e]; trivial
        simpa using this

/-- a facet through the apex is the pyramid over a facet -/
theorem cut_facet {Z : Set (Option V)} (h : PT4Fin.IsFacet (pyr v) Z) (hn : none ∈ Z) : PT4Fin.IsFacet v (some ⁻¹' Z) := by
  refine ⟨(pyr_face Z).1 h.1, fun e => h.2.1 ?_, fun W hW hZ => ?_⟩
  · ext (_ | i)
    · simp [hn]
    · have : i ∈ some ⁻¹' Z := by rw [e]; trivial
      simpa using this
  · have h1 : Z ⊆ insert none (some '' W) := by
      rintro (_ | i) hi
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i, hZ hi, rfl⟩
    rcases h.2.2 _ ((pyr_face _).2 (by rw [pre_cone]; exact hW)) h1 with e | e
    · left; rw [← e, pre_cone]
    · right; rw [← pre_cone W, e]; rfl

/-- a facet without the apex is the base -/
theorem base_only {Z : Set (Option V)} (h : PT4Fin.IsFacet (pyr v) Z) (hn : none ∉ Z) : Z = Set.range some := by
  have h1 : Z ⊆ Set.range (some : V → Option V) := by
    rintro (_ | i) hi
    · exact absurd hi hn
    · exact ⟨i, rfl⟩
  rcases h.2.2 _ range_face h1 with e | e
  · exact e.symm
  · have : (none : Option V) ∈ Set.range (some : V → Option V) := by rw [e]; trivial
    simp at this

variable (v) in
/-- the base as a facet -/
def bf : Fac (pyr v) := ⟨Set.range some, range_face, fun e => by
    have : (none : Option V) ∈ Set.range (some : V → Option V) := by rw [e]; trivial
    simp at this, fun W _ hZ => by
    by_cases hn : none ∈ W
    · right; ext (_ | i)
      · simp [hn]
      · simp [hZ ⟨i, rfl⟩]
    · left; refine Set.Subset.antisymm ?_ hZ
      rintro (_ | i) hi
      · exact absurd hi hn
      · exact ⟨i, rfl⟩⟩

/-- the pyramid over the facet Z -/
def pf (Z : Fac v) : Fac (pyr v) := ⟨_, cone_facet Z.2⟩

/-- the facet of the base below a facet through the apex -/
def dn (Z : Fac (pyr v)) (h : none ∈ Z.1) : Fac v := ⟨_, cut_facet Z.2 h⟩

theorem none_pf (Z : Fac v) : none ∈ (pf Z).1 := Set.mem_insert _ _

theorem none_bf : none ∉ (bf v).1 := by rintro ⟨i, hi⟩; cases hi

theorem some_pf {i : V} {Z : Fac v} : some i ∈ (pf Z).1 ↔ i ∈ Z.1 := by
  show i ∈ some ⁻¹' (insert none (some '' Z.1)) ↔ _
  rw [pre_cone]

theorem dn_pf (Z : Fac v) (h) : dn (pf Z) h = Z := Subtype.ext (pre_cone Z.1)

theorem pf_dn (Z : Fac (pyr v)) (h) : pf (dn Z h) = Z := by
  refine Subtype.ext ?_
  ext (_ | i)
  · simp [h, none_pf]
  · exact some_pf

theorem eq_bf {Z : Fac (pyr v)} (h : none ∉ Z.1) : Z = bf v := Subtype.ext (base_only Z.2 h)

theorem pf_inj : Function.Injective (pf : Fac v → Fac (pyr v)) := fun Z Z' h => by
  rw [← dn_pf Z (none_pf Z), ← dn_pf Z' (none_pf Z')]
  congr 1

end facets

/-! ## 2. The graph and the spanning forests -/

section forest

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- the graph of the base inside the graph of the pyramid -/
def em (v : V → Fin d → ℝ) : V ⊕ Fac v → Option V ⊕ Fac (pyr v) := Sum.map some pf

theorem em_inj : Function.Injective (em v) := Sum.map_injective.2 ⟨Option.some_injective V, pf_inj⟩

theorem em_graph {a b : V ⊕ Fac v} : (graph (pyr v)).Adj (em v a) (em v b) ↔ (graph v).Adj a b := by
  rcases a with i | Z <;> rcases b with j | W
  · simp [graph, em, SimpleGraph.fromRel_adj]
  · show (graph (pyr v)).Adj (.inl (some i)) (.inr (pf W)) ↔ _
    rw [graph_adj, graph_adj, some_pf]
  · show (graph (pyr v)).Adj (.inr (pf Z)) (.inl (some j)) ↔ _
    rw [SimpleGraph.adj_comm, graph_adj, SimpleGraph.adj_comm, graph_adj, some_pf]
  · simp [graph, em, SimpleGraph.fromRel_adj]

/-- a neighbour of a place of the base is a place of the base -/
theorem em_stay {a : V ⊕ Fac v} {y : Option V ⊕ Fac (pyr v)} (h : (graph (pyr v)).Adj (em v a) y) : ∃ b, y = em v b := by
  rcases a with i | Z
  · rcases y with y | W
    · simp [graph, em, SimpleGraph.fromRel_adj] at h
    · have h1 : some i ∉ W.1 := (graph_adj (some i) W).1 h
      have hn : none ∈ W.1 := by
        by_contra hn
        rw [eq_bf hn] at h1
        exact h1 ⟨i, rfl⟩
      exact ⟨.inr (dn W hn), by show _ = Sum.inr (pf _); rw [pf_dn]⟩
  · rcases y with (_ | i) | W
    · exact absurd (none_pf Z) ((graph_adj none (pf Z)).1 h.symm)
    · exact ⟨.inl i, rfl⟩
    · simp [graph, em, SimpleGraph.fromRel_adj] at h

/-- the restriction of a forest of the pyramid to the base -/
def dF (T : SimpleGraph (Option V ⊕ Fac (pyr v))) : SimpleGraph (V ⊕ Fac v) := T.comap (em v)

theorem dF_reach {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : T ≤ graph (pyr v)) {x y : Option V ⊕ Fac (pyr v)} (p : T.Walk x y) :
    ∀ a, x = em v a → ∃ b, y = em v b ∧ (dF T).Reachable a b := by
  induction p with
  | nil => exact fun a h => ⟨a, h, .refl _⟩
  | cons h _ ih =>
    rintro a rfl
    obtain ⟨c, rfl⟩ := em_stay (hT h)
    obtain ⟨b, e, r⟩ := ih c rfl
    exact ⟨b, e, (SimpleGraph.Adj.reachable (G := dF T) h).trans r⟩

/-- the restriction of a spanning forest is a spanning forest -/
theorem dF_span {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) : SpanForest (dF T) (graph v) := by
  have hle : dF T ≤ graph v := fun a b h => em_graph.1 (hT.1 h)
  refine ⟨hle, hT.2.1.comap ⟨em v, fun h => h⟩ em_inj, ?_⟩
  funext a b
  refine propext ⟨fun h => h.mono hle, fun h => ?_⟩
  have h1 : (graph (pyr v)).Reachable (em v a) (em v b) := h.map ⟨em v, fun h => em_graph.2 h⟩
  rw [← hT.2.2] at h1
  obtain ⟨p⟩ := h1
  obtain ⟨c, e, r⟩ := dF_reach hT.1 p a rfl
  rwa [em_inj e]

/-- the edge from the apex to the base is in each spanning forest -/
theorem apex_edge {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) : T.Adj (.inl none) (.inr (bf v)) := by
  have h1 : T.Reachable (.inl none) (.inr (bf v)) := by rw [hT.2.2]; exact ((graph_adj none (bf v)).2 none_bf).reachable
  obtain ⟨p⟩ := h1
  cases p with
  | @cons _ z _ h _ =>
    have h2 := hT.1 h
    rcases z with z | W
    · simp [graph, SimpleGraph.fromRel_adj] at h2
    · rwa [eq_bf ((graph_adj none W).1 h2)] at h

end forest

/-! ## 3. The equations -/

section eqs

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {A : Type} [CommRing A]

/-- the solutions of the equations of the normalized slack matrices -/
def Sl (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) (x : V × Fac v → A) : Prop :=
  (∀ i (Z : Fac v), i ∈ Z.1 → x (i, Z) = 0) ∧ (∀ i Z, T.Adj (.inl i) (.inr Z) → x (i, Z) = 1) ∧
    ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => x (a s, b l)).det = 0

open Classical in
/-- the matrix with one more row and one more column, 0 but for the entry 1 at their common place -/
noncomputable def xt' (x : V × Fac v → A) : Option V × Fac (pyr v) → A
  | (none, Z) => if none ∈ Z.1 then 0 else 1
  | (some i, Z) => if h : none ∈ Z.1 then x (i, dn Z h) else 0

open Classical in
theorem xt_n0 (x : V × Fac v → A) {Z : Fac (pyr v)} (h : none ∈ Z.1) : xt' x (none, Z) = 0 := ite_eq_left h

open Classical in
theorem xt_n1 (x : V × Fac v → A) {Z : Fac (pyr v)} (h : none ∉ Z.1) : xt' x (none, Z) = 1 := ite_eq_right h

open Classical in
theorem xt_s (x : V × Fac v → A) (i : V) {Z : Fac (pyr v)} (h : none ∈ Z.1) : xt' x (some i, Z) = x (i, dn Z h) := dite_eq_left h

open Classical in
theorem xt_s0 (x : V × Fac v → A) (i : V) {Z : Fac (pyr v)} (h : none ∉ Z.1) : xt' x (some i, Z) = 0 := dite_eq_right h

/-- the matrix without the row of the apex and the column of the base -/
def rs (y : Option V × Fac (pyr v) → A) : V × Fac v → A := fun q => y (some q.1, pf q.2)

theorem rs_xt (x : V × Fac v → A) : rs (xt' x) = x := funext fun ⟨i, Z⟩ => by
  show xt' x (some i, pf Z) = _
  rw [xt_s x i (none_pf Z), dn_pf]

theorem xt_map {B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B] (f : F) (x : V × Fac v → A) (q) : f (xt' x q) = xt' (fun q => f (x q)) q := by
  obtain ⟨_ | i, Z⟩ := q <;> by_cases hn : none ∈ Z.1
  · rw [xt_n0 _ hn, xt_n0 _ hn, map_zero]
  · rw [xt_n1 _ hn, xt_n1 _ hn, map_one]
  · rw [xt_s _ _ hn, xt_s _ _ hn]
  · rw [xt_s0 _ _ hn, xt_s0 _ _ hn, map_zero]

theorem mem_bf (i : V) : some i ∈ (bf v).1 := ⟨i, rfl⟩

theorem xt_rs {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) {y : Option V × Fac (pyr v) → A} (h : Sl (pyr v) T y) : xt' (rs y) = y := funext fun q => by
  obtain ⟨_ | i, Z⟩ := q <;> by_cases hn : none ∈ Z.1
  · rw [xt_n0 _ hn, h.1 none Z hn]
  · rw [xt_n1 _ hn, eq_bf hn, h.2.1 none _ (apex_edge hT)]
  · rw [xt_s _ _ hn]; show y (some i, pf (dn Z hn)) = _; rw [pf_dn]
  · rw [xt_s0 _ _ hn, eq_bf hn, h.1 (some i) _ (mem_bf i)]

/-- a minor of size d + 2 without the row of the apex -/
theorem low_minor {x : V × Fac v → A} (h : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => x (a s, b l)).det = 0)
    (a : Fin (d + 1 + 1) → Option V) (b : Fin (d + 1 + 1) → Fac (pyr v)) (ha : ∀ s, a s ≠ none) : (Matrix.of fun s l => xt' x (a s, b l)).det = 0 := by
  choose a' ha' using fun s => Option.ne_none_iff_exists'.1 (ha s)
  by_cases hb : ∀ l, none ∈ (b l).1
  · rw [← h a' fun l => dn (b l) (hb l)]
    congr 1; ext s l
    show xt' x (a s, b l) = x (a' s, _)
    rw [ha']; exact xt_s _ _ (hb l)
  · push Not at hb
    obtain ⟨l, hl⟩ := hb
    refine Matrix.det_eq_zero_of_column_eq_zero l fun s => ?_
    show xt' x (a s, b l) = 0
    rw [ha']; exact xt_s0 _ _ hl

/-- the larger matrix satisfies the larger equations -/
theorem xt_sl {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : T ≤ graph (pyr v)) {x : V × Fac v → A} (h : Sl v (dF T) x) : Sl (pyr v) T (xt' x) := by
  refine ⟨?_, ?_, fun a b => ?_⟩
  · rintro (_ | i) Z hi
    · exact xt_n0 _ hi
    · by_cases hn : none ∈ Z.1
      · rw [xt_s _ _ hn]; exact h.1 i _ hi
      · exact xt_s0 _ _ hn
  · rintro (_ | i) Z hi
    · exact xt_n1 _ ((graph_adj none Z).1 (hT hi))
    · have h1 : some i ∉ Z.1 := (graph_adj (some i) Z).1 (hT hi)
      have hn : none ∈ Z.1 := by
        by_contra hn
        rw [eq_bf hn] at h1; exact h1 (mem_bf i)
      rw [xt_s _ _ hn]
      refine h.2.1 i _ ?_
      show T.Adj (.inl (some i)) (.inr (pf (dn Z hn)))
      rwa [pf_dn]
  · by_cases ha : ∃ s, a s = none
    · obtain ⟨s, hs⟩ := ha
      by_cases h2 : ∃ s', s' ≠ s ∧ a s' = none
      · obtain ⟨s', hne, hs'⟩ := h2
        exact Matrix.det_zero_of_row_eq hne (funext fun l => by show xt' x (a s', b l) = xt' x (a s, b l); rw [hs, hs'])
      · push Not at h2
        rw [Matrix.det_succ_row _ s]
        refine Finset.sum_eq_zero fun l _ => ?_
        have := low_minor h.2.2 (fun k => a (s.succAbove k)) (fun k => b (l.succAbove k)) fun k => h2 _ (Fin.succAbove_ne s k)
        rw [show ((Matrix.of fun s l => xt' x (a s, b l)).submatrix s.succAbove l.succAbove).det = 0 from this, mul_zero]
    · push Not at ha
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := low_minor h.2.2 (fun k => a k.succ) (fun k => b (l.succAbove k)) fun k => ha _
      rw [show ((Matrix.of fun s l => xt' x (a s, b l)).submatrix Fin.succ l.succAbove).det = 0 from this, mul_zero]

/-- the smaller matrix satisfies the smaller equations -/
theorem rs_sl {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) {y : Option V × Fac (pyr v) → A} (h : Sl (pyr v) T y) : Sl v (dF T) (rs y) := by
  refine ⟨fun i Z hi => h.1 _ _ (some_pf.2 hi), fun i Z ht => h.2.1 _ _ ht, fun a b => ?_⟩
  have h1 := h.2.2 (Fin.cons none fun k => some (a k)) (Fin.cons (bf v) fun k => pf (b k))
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at h1
  · have e : (Matrix.of fun s l => y ((Fin.cons none fun k => some (a k) : Fin (d + 1 + 1 + 1) → Option V) s, (Fin.cons (bf v) fun k => pf (b k) : Fin (d + 1 + 1 + 1) → Fac (pyr v)) l)) 0 0 = 1 :=
      h.2.1 none (bf v) (apex_edge hT)
    rw [e, Fin.val_zero, pow_zero, one_mul, one_mul] at h1
    exact h1
  · intro l _
    have e : (Matrix.of fun s l => y ((Fin.cons none fun k => some (a k) : Fin (d + 1 + 1 + 1) → Option V) s, (Fin.cons (bf v) fun k => pf (b k) : Fin (d + 1 + 1 + 1) → Fac (pyr v)) l)) 0 l.succ = 0 :=
      h.1 none (pf (b l)) (none_pf _)
    rw [e, mul_zero, zero_mul]

end eqs

/-! ## 4. The rings -/

section rings

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} {A : Type} [CommRing A] [Algebra ℚ A]

/-- the homomorphism of C_P that a solution gives -/
noncomputable def lf (x : V × Fac v → A) (h : Sl v T x) : CP v T →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ _ (aeval x) fun _ hf => (Ideal.span_le.2 ((slackEqs_iff x).2 h) : Ideal.span (slackEqs v T) ≤ RingHom.ker (aeval x : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] A)) hf

theorem lf_X (x : V × Fac v → A) (h : Sl v T x) (q) : lf x h (mk v T (X q)) = x q := aeval_X x q

theorem hom_ext {f g : CP v T →ₐ[ℚ] A} (h : ∀ q, f (mk v T (X q)) = g (mk v T (X q))) : f = g := by
  have : f.comp (mk v T) = g.comp (mk v T) := MvPolynomial.algHom_ext h
  refine AlgHom.ext fun c => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact DFunLike.congr_fun this p

theorem gen_sl : Sl v T fun q => mk v T (X q) := (slackEqs_iff (T := T) fun q => mk v T (X q)).1 fun f hf => by
  have : (aeval fun q => mk v T (X q)) = mk v T := MvPolynomial.algHom_ext fun q => by simp
  rw [this]; exact mk_zero hf

/-- C OF THE PYRAMID IS C OF THE BASE -/
theorem cp_pyr {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) :
    ∃ α : CP (pyr v) T ≃ₐ[ℚ] CP v (dF T), ∀ q, α (mk (pyr v) T (X q)) = xt' (fun q => mk v (dF T) (X q)) q := by
  let α := lf (T := T) (xt' fun q => mk v (dF T) (X q)) (xt_sl hT.1 gen_sl)
  let β := lf (T := dF T) (rs fun q => mk (pyr v) T (X q)) (rs_sl hT gen_sl)
  have ha : ∀ q, α (mk (pyr v) T (X q)) = xt' (fun q => mk v (dF T) (X q)) q := lf_X _ _
  have hb : ∀ q, β (mk v (dF T) (X q)) = rs (fun q => mk (pyr v) T (X q)) q := lf_X _ _
  refine ⟨AlgEquiv.ofAlgHom α β (hom_ext fun q => ?_) (hom_ext fun q => ?_), ha⟩
  · show α (β _) = _
    rw [hb]; show α (mk _ _ (X _)) = _
    rw [ha]; exact congrFun (rs_xt _) q
  · show β (α _) = _
    rw [ha, xt_map, funext hb]; exact congrFun (xt_rs hT gen_sl) q

/-- the points of the pyramid are the points of the base -/
theorem mp_pyr {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (α : CP (pyr v) T ≃ₐ[ℚ] CP v (dF T)) (ha : ∀ q, α (mk (pyr v) T (X q)) = xt' (fun q => mk v (dF T) (X q)) q)
    (p : CP v (dF T) →ₐ[ℚ] ℝ) : p ∈ MP v (dF T) ↔ p.comp α.toAlgHom ∈ MP (pyr v) T := by
  have e : ∀ q, p.comp α.toAlgHom (mk (pyr v) T (X q)) = xt' (fun q => p (mk v (dF T) (X q))) q := fun q => by
    show p (α _) = _
    rw [ha, xt_map]
  constructor
  · rintro h (_ | i) Z hi
    · rw [e, xt_n1 _ hi]; exact one_pos
    · have hn : none ∈ Z.1 := by
        by_contra hn
        rw [eq_bf hn] at hi; exact hi (mem_bf i)
      rw [e, xt_s _ _ hn]; exact h i _ hi
  · intro h i Z hi
    have h1 := h (some i) (pf Z) fun h => hi (some_pf.1 h)
    rw [e] at h1
    rwa [← congrFun (rs_xt fun q => p (mk v (dF T) (X q))) (i, Z)]

/-- an isomorphism of the rings that keeps the points gives one of the localized rings -/
theorem at_congr {C C' : Type} [CommRing C] [Algebra ℚ C] [CommRing C'] [Algebra ℚ C'] {S : Set (C →ₐ[ℚ] ℝ)} {S' : Set (C' →ₐ[ℚ] ℝ)} (α : C ≃ₐ[ℚ] C')
    (h : ∀ p, p ∈ S' ↔ p.comp α.toAlgHom ∈ S) : ∃ φ : At S ≃ₐ[ℚ] At S', PtIso φ := by
  have h' : ∀ p ∈ S, p.comp α.symm.toAlgHom ∈ S' := fun p hp => (h _).2 (by
    have : (p.comp α.symm.toAlgHom).comp α.toAlgHom = p := AlgHom.ext fun c => congrArg p (α.symm_apply_apply c)
    rwa [this])
  have hM : Submonoid.map (α : C ≃* C') (NoZero S) = NoZero S' := by
    ext c
    constructor
    · rintro ⟨a, ha, rfl⟩ p hp
      exact ha _ ((h p).1 hp)
    · intro hc
      exact ⟨α.symm c, fun p hp => hc _ (h' p hp), α.apply_symm_apply c⟩
  let φ : At S ≃ₐ[ℚ] At S' := IsLocalization.algEquivOfAlgEquiv (At S) (At S') α hM
  have hφ : ∀ a, φ (algebraMap C (At S) a) = algebraMap C' (At S') (α a) := fun a => IsLocalization.algEquivOfAlgEquiv_eq hM a
  have key : ∀ (x' : C' →ₐ[ℚ] ℝ) (hx' : x' ∈ S') (r), atPt S' x' hx' (φ r) = atPt S (x'.comp α.toAlgHom) ((h x').1 hx') r := fun x' hx' r => by
    have : (atPt S' x' hx').comp (φ : At S →+* At S') = atPt S (x'.comp α.toAlgHom) ((h x').1 hx') := IsLocalization.ringHom_ext (NoZero S) (RingHom.ext fun a => by
      show atPt S' x' hx' (φ (algebraMap C (At S) a)) = atPt S (x'.comp α.toAlgHom) ((h x').1 hx') (algebraMap C (At S) a)
      rw [hφ, atPt_alg, atPt_alg]; rfl)
    exact DFunLike.congr_fun this r
  refine ⟨φ, fun x' hx' => ⟨_, _, key x' hx'⟩, fun x hx => ⟨_, h' x hx, fun r => (key _ (h' x hx) r).trans (atPt_congr ?_ _ _ r)⟩⟩
  exact AlgHom.ext fun c => congrArg x (α.symm_apply_apply c)

/-- **A OF THE PYRAMID IS A OF THE BASE**, for each spanning forest T of the pyramid and its restriction to the base; the isomorphism takes points to points -/
theorem ap_pyr {T : SimpleGraph (Option V ⊕ Fac (pyr v))} (hT : SpanForest T (graph (pyr v))) : ∃ φ : AP (pyr v) T ≃ₐ[ℚ] AP v (dF T), PtIso φ := by
  obtain ⟨α, ha⟩ := cp_pyr hT
  exact at_congr α (mp_pyr α ha)

end rings

end PT4.SlackRing
