/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DisjointFacesFree.AllConnected

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
P is an (n-1)-polytope (a cone in R^n), n >= 4. mk j, j in K, are faces of P: q_j >= 0 on P and q_j = 0 exactly on mk j. (bl) No facet of P has vertices of two of the faces mk j. Then any two vertices off all mk j are joined by a path of edges with all vertices off all mk j. A face mk j may be a facet; it may have any dimension. (The `PT4.Noc.pcon` asks that no facet is inside a mk j; a marked facet breaks that.)

The unmarked vertices are connected, marked facets allowed.
WORDS. P is a polytope of dimension n - 1 >= 3. It is given as a cone in R^n: vectors x_w (w in W, the vertices) and forms l_f (f in Phi, the facets), l_f(x_w) >= 0, with 0 exactly if w is on f. An edge vw is a pair of vertices such that only v and w are on all facets that contain v and w. M_j (j in K) are faces of P, given as sets of vertices. For each j there is a form q_j >= 0 on P that is 0 exactly on M_j (the sum of the facet forms of a set T_j of facets that has M_j as its common vertices). The dimension of M_j is free. M_j can be a facet. A vertex is *marked* if it is in some M_j. If not, it is *unmarked*.
**(one)** No facet of P has vertices of two different faces M_i, M_j.
The second half (the unmarked rays of a facet are independent modulo the marked ones) is not used here.

Three facts are used.
(F1) `conn_in`: let T be a set of facets and z a form. The vertices on all facets of T with z > 0 are joined by edges of this kind of vertices.
(F2) `edge_in`: let z(x_v) = 0, v on all facets of T, and let some vertex on all facets of T have z > 0. Then an edge goes from v to such a vertex.
(F3) `ef`: each edge is on two or more facets (n >= 4).
Section 1.
**(1a)** *Let vw be an edge, v in M_j, w not in M_j. Then w is unmarked.* By (F3) a facet f contains v and w. By (one) all marked vertices of f are in M_j.

**(1b)** *Two unmarked vertices on one facet f are joined by edges with unmarked ends.* Let M_j be the marked face that has vertices on f (any j if there is none). The unmarked vertices of f are the vertices of f with q_j > 0. Use (F1) with T = {f}, z = q_j.

**(1c)** *Let bc be an edge with b, c in M_j, and let M_j be not all of P. Then there is a facet f with b, c and with a vertex that is not in M_j.* By (F3) there are two different facets f_1, f_2 through b and c. If both are inside M_j, then q_j is 0 on both. So q_j = c_1 l_(f_1) = c_2 l_(f_2). q_j is not 0, so c_2 is not 0, and l_(f_2) is a multiple of l_(f_1). So f_1 = f_2, false. (`ed_out`)

**(1d)** *Let v be in M_j. The ends w, not in M_j, of all edges vw are joined by edges with unmarked ends.* Take a form h that is < 0 at x_v and > 0 at all other vertices. Cut P with h >= 0. The new polytope P' has one new facet N. Its vertices r_w are on the edges vw of P. A facet of P has two or more vertices, so no facet is lost. q_j(x_v) = 0, so q_j(r_w) is a positive multiple of q_j(x_w). So the r_w with w not in M_j are the vertices of N with q_j > 0. By (F1), for P', T = {N}, z = q_j, they are joined by edges of N. Let r_w r_w' be one of these edges. By (F3) for P' it is on a facet of P' other than N. This is an old facet f, and v, w, w' are on f. By (1a) w and w' are unmarked. By (1b) they are joined. (`ngv`) Section 2.
**Theorem 1.** *Let n >= 4 and (one). Any two unmarked vertices u, u' are joined by a path of edges with unmarked ends.* *Proof.* By (F1) with T empty and a form that is > 0 on P, the graph of P has a path from u to u'. We show for each vertex z of this path: (i) if z is unmarked, u is joined to z by unmarked vertices; (ii) if z is in M_j, u is joined to w for each edge zw with w not in M_j. It is true for z = u. Let bc be a step of the path, and let the claim be true for b.
*c is unmarked.* If b is unmarked, add the step. If b is in M_j, use (ii) for b and the edge bc.
*c is in M_j, b is not in M_j.* By (1a) b is unmarked, so u is joined to b. cb is an edge from c to a vertex that is not in M_j. By (1d) at c, b is joined to each w of (ii). *b and c are in M_j.* M_j is not all of P, because u is not in M_j. Take f from (1c). By (F2) with T = {f}, z = q_j, there are edges bv and cv' with v, v' on f and not in M_j. By (ii) for b, u is joined to v. By (1a) and (1b), v is joined to v'. By (1d) at c, v' is joined to each w of (ii). (`con_any`)

The bound n >= 4 is sharp: a hexagon with two opposite marked edges has (one), and its two unmarked vertices are not joined. (one) is needed: a cube with a pyramid on the left facet and on the right facet, top and bottom marked; the two apexes are not joined.

Notes on the statements. x lists the vertices and l the facet forms of ONE polytope (`Pol x l`: all fields of the definition), Z is its table, `US Z (Mk1 mk)` is the step along an edge with both ends unmarked, ReflTransGen is the path (length 0 is allowed). The marked faces are given by the forms q_j. The statement is for one polytope, so for each polytope of a family. The hypothesis (bl) allows facets with no marked vertex. No field of (*) on independence is used.

=== STATEMENTS
* ngv, con_any : The unmarked vertices are connected, marked facets allowed. WORDS: P is a polytope of dimension n - 1 >= 3. It is given as a cone in R^n: vectors x_w (w in W, the vertices) and forms l_f (f in Phi, the facets), l_f(x_w) >= 0, with 0 exactly if w is on f. An edge vw is a pair of vertices such that only v and w are on all facets that contain v and w. M_j (j in K) are faces of P, given as sets of vertices. For each j there is a form q_j >= 0 on P that is 0 exactly on M_j (the sum of the facet forms of a set T_j of facets that has M_j as its common vertices). The dimension of M_j is free. M_j can be a facet. A vertex is *marked* if it is in some M_j. If not, it is *unmarked*. **(one)** No facet of P has vertices of two different faces M_i, M_j. The second half (the unmarked rays of a facet are independent modulo the marked ones) is not used here. Three facts are used. (F1) `conn_in`: let T be a set of facets and z a form. The vertices on all facets of T with z > 0 are joined by edges of this kind of vertices. (F2) `edge_in`: let z(x_v) = 0, v on all facets of T, and let some vertex on all facets of T have z > 0. Then an edge goes from v to such a vertex. (F3) `ef`: each edge is on two or more facets (n >= 4). Section 1. **(1a)** *Let vw be an edge, v in M_j, w not in M_j. Then w is unmarked.* By (F3) a facet f contains v and w. By (one) all marked vertices of f are in M_j. **(1b)** *Two unmarked vertices on one facet f are joined by edges with unmarked ends.* Let M_j be the marked face that has vertices on f (any j if there is none). The unmarked vertices of f are the vertices of f with q_j > 0. Use (F1) with T = {f}, z = q_j. **(1c)** *Let bc be an edge with b, c in M_j, and let M_j be not all of P. Then there is a facet f with b, c and with a vertex that is not in M_j.* By (F3) there are two different facets f_1, f_2 through b and c. If both are inside M_j, then q_j is 0 on both. So q_j = c_1 l_(f_1) = c_2 l_(f_2). q_j is not 0, so c_2 is not 0, and l_(f_2) is a multiple of l_(f_1). So f_1 = f_2, false. (`ed_out`) **(1d)** *Let v be in M_j. The ends w, not in M_j, of all edges vw are joined by edges with unmarked ends.* Take a form h that is < 0 at x_v and > 0 at all other vertices. Cut P with h >= 0. The new polytope P' has one new facet N. Its vertices r_w are on the edges vw of P. A facet of P has two or more vertices, so no facet is lost. q_j(x_v) = 0, so q_j(r_w) is a positive multiple of q_j(x_w). So the r_w with w not in M_j are the vertices of N with q_j > 0. By (F1), for P', T = {N}, z = q_j, they are joined by edges of N. Let r_w r_w' be one of these edges. By (F3) for P' it is on a facet of P' other than N. This is an old facet f, and v, w, w' are on f. By (1a) w and w' are unmarked. By (1b) they are joined. (`ngv`) Section 2. **Theorem 1.** *Let n >= 4 and (one). Any two unmarked vertices u, u' are joined by a path of edges with unmarked ends.* *Proof.* By (F1) with T empty and a form that is > 0 on P, the graph of P has a path from u to u'. We show for each vertex z of this path: (i) if z is unmarked, u is joined to z by unmarked vertices; (ii) if z is in M_j, u is joined to w for each edge zw with w not in M_j. It is true for z = u. Let bc be a step of the path, and let the claim be true for b. *c is unmarked.* If b is unmarked, add the step. If b is in M_j, use (ii) for b and the edge bc. *c is in M_j, b is not in M_j.* By (1a) b is unmarked, so u is joined to b. cb is an edge from c to a vertex that is not in M_j. By (1d) at c, b is joined to each w of (ii). *b and c are in M_j.* M_j is not all of P, because u is not in M_j. Take f from (1c). By (F2) with T = {f}, z = q_j, there are edges bv and cv' with v, v' on f and not in M_j. By (ii) for b, u is joined to v. By (1a) and (1b), v is joined to v'. By (1d) at c, v' is joined to each w of (ii). (`con_any`) The bound n >= 4 is sharp: a hexagon with two opposite marked edges has (one), and its two unmarked vertices are not joined. (one) is needed: a cube with a pyramid on the left facet and on the right facet, top and bottom marked; the two apexes are not joined. P is an (n-1)-polytope (a cone in R^n), n >= 4. mk j, j in K, are faces of P: q_j >= 0 on P and q_j = 0 exactly on mk j. (bl) No facet of P has vertices of two of the faces mk j. Then any two vertices off all mk j are joined by a path of edges with all vertices off all mk j. A face mk j may be a facet; it may have any dimension. (The `PT4.Noc.pcon` asks that no facet is inside a mk j; a marked facet breaks that.)
* ed_out : Two vertices of an edge inside the face j are on a facet that is not inside the face j
* ed_in : In a facet, an edge goes from a vertex of the face j to a vertex off it, if the facet has one
-/

/-! # Marked faces every dim: unmarked connected

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dg

open PT4.Dm PT4.Jq PT4.Dma.C1

open PT4.Fac (On Ed EW eZ ex cp cm CutAt Sgn cut_pol' e_tab cp_dot conn_in StepIn US sepV edge_in sumT)

open PT4.Noc (Mk1 ef onf1 uq few)

variable {n : ℕ} {W Φ K : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} {mk : K → W → Prop} {q : K → EV n}

/-- a facet has two vertices -/
theorem fac_two (hn : 4 ≤ n) (P : Pol x l) (f : Φ) (v : W) : ∃ w, l f ⬝ᵥ x w = 0 ∧ w ≠ v := by
  by_contra k; push Not at k
  exact few P f (k := 2) (by omega) ![v, v] fun u hu => ⟨0, k u hu⟩

/-- the edges from ONE vertex v of the face j to the vertices off this face: their ends are joined -/
theorem ngv (hn : 4 ≤ n) (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j)
    {j : K} {v w w' : W} (hv : mk j v) (e : Ed Z v w) (hw : ¬ mk j w) (e' : Ed Z v w') (hw' : ¬ mk j w') : Relation.ReflTransGen (US Z (Mk1 mk)) w w' := by
  classical
  obtain ⟨p, hp⟩ := P.pos
  let T : Set Φ := {f | Z f v}
  have hT : ∀ u, On Z T u ↔ u = v := fun u => by
    refine ⟨fun k => ?_, by rintro rfl; exact fun f hf => hf⟩
    by_contra c
    obtain ⟨f, f1, f2⟩ := sepV P tb c
    exact f2 (k f f1)
  obtain ⟨a, ha⟩ := sumT P tb T
  obtain ⟨N, hN⟩ := (Set.finite_range fun u => p ⬝ᵥ x u / (a ⬝ᵥ x u)).bddAbove
  let h : EV n := (|N| + 1) • a - p
  have hd : ∀ u, h ⬝ᵥ x u = (|N| + 1) * (a ⬝ᵥ x u) - p ⬝ᵥ x u := fun u => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : ∀ u, u = v → h ⬝ᵥ x u < 0 := fun u hu => by rw [hd, (ha u).2.2 ((hT u).2 hu), mul_zero, zero_sub]; exact neg_lt_zero.2 (hp u)
  have h2 : ∀ u, u ≠ v → 0 < h ⬝ᵥ x u := fun u hu => by
    have c : 0 < a ⬝ᵥ x u := lt_of_le_of_ne (ha u).1 fun k => hu ((hT u).1 ((ha u).2.1 k.symm))
    have a := hN ⟨u, rfl⟩
    dsimp only at a
    rw [div_le_iff₀ c] at a
    rw [hd]; nlinarith [le_abs_self N]
  have C : CutAt x Z T h (fun u => u = v) (fun _ => False) := by
    refine ⟨⟨fun u => ⟨fun k => ?_, h1 u⟩, fun u => ⟨fun k => ?_, False.elim⟩⟩, fun u => by rw [hT, or_false], ⟨v, rfl⟩, fun f => ?_⟩
    · by_contra c; exact lt_asymm k (h2 u c)
    · by_cases c : u = v; exacts [(h1 u c).ne k, (h2 u c).ne' k]
    · obtain ⟨u, a, b⟩ := fac_two hn P f v; exact ⟨u, (tb _ _).1 a, fun k => b ((hT u).1 k)⟩
  have P' := cut_pol' P tb C
  have tb' := fun f w => (e_tab (Z := Z) P tb C.sg f w).2
  have vl : ∀ r, q j ⬝ᵥ ex x Z h (fun u => u = v) (fun _ => False) (.inr r) = -(h ⬝ᵥ x r.1.1) * (q j ⬝ᵥ x r.1.2) := fun r => by
    show q j ⬝ᵥ cp x h r.1.1 r.1.2 = _
    rw [cp_dot, (q0 j r.1.1).2.2 (by rw [r.2.1]; exact hv), mul_zero, zero_add]
  have ps : ∀ r, ¬ mk j r.1.2 → 0 < q j ⬝ᵥ ex x Z h (fun u => u = v) (fun _ => False) (.inr r) := fun r hr => by
    rw [vl]; exact mul_pos (neg_pos.2 (h1 _ r.2.1)) (lt_of_le_of_ne (q0 j _).1 fun k => hr ((q0 j _).2.1 k.symm))
  have um : ∀ r, 0 < q j ⬝ᵥ ex x Z h (fun u => u = v) (fun _ => False) (.inr r) → ¬ Mk1 mk r.1.2 := fun r hr => by
    refine uq hn P tb bl r.2.2.2 (by rw [r.2.1]; exact hv) fun k => ?_
    rw [vl, (q0 j _).2.2 k, mul_zero] at hr; exact lt_irrefl _ hr
  have key := conn_in P' tb' {none} (q j) (v := .inr ⟨(v, w), rfl, ⟨e.1.symm, id⟩, e⟩) (w := .inr ⟨(v, w'), rfl, ⟨e'.1.symm, id⟩, e'⟩) (by rintro _ rfl; trivial) (by rintro _ rfl; trivial) (ps _ hw) (ps _ hw')
  have up : ∀ u, Relation.ReflTransGen (StepIn (ex x Z h (fun u => u = v) (fun _ => False)) (eZ Z (fun u => u = v) (fun _ => False)) {none} (q j)) (.inr ⟨(v, w), rfl, ⟨e.1.symm, id⟩, e⟩) u → ∀ r, u = .inr r → Relation.ReflTransGen (US Z (Mk1 mk)) w r.1.2 := fun u k => by
    induction k with
    | refl => intro r hr; cases hr; exact .refl
    | @tail b c _ s ih =>
      rintro r rfl
      rcases b with b | r1
      · exact (s.2.1.1 none rfl : False).elim
      · obtain ⟨f, nf, a1, a2⟩ := ef hn P' tb' s.1 none
        rcases f with _ | f
        · exact (nf rfl).elim
        · exact (ih r1 rfl).trans (onf1 P tb q0 bl (f := f) a1.2 a2.2 (um _ s.2.1.2) (um _ s.2.2.2))
  exact up _ key _ rfl

/-- two vertices of an edge inside the face j are on a facet that is not inside the face j -/
theorem ed_out (hn : 4 ≤ n) (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) {j : K} {b c u : W} (e : Ed Z b c) (hu : ¬ mk j u) : ∃ f, Z f b ∧ Z f c ∧ ∃ w, Z f w ∧ ¬ mk j w := by
  by_contra k; push Not at k
  obtain ⟨f0, -⟩ := sepV P tb e.1
  obtain ⟨f1, -, a1, b1⟩ := ef hn P tb e f0
  obtain ⟨f2, ne, a2, b2⟩ := ef hn P tb e f1
  obtain ⟨c1, h1⟩ := P.kf f1 (q j) fun w hw => (q0 j w).2.2 (k f1 a1 b1 w ((tb _ _).1 hw))
  obtain ⟨c2, h2⟩ := P.kf f2 (q j) fun w hw => (q0 j w).2.2 (k f2 a2 b2 w ((tb _ _).1 hw))
  have c20 : c2 ≠ 0 := fun z => hu ((q0 j u).2.1 (by rw [h2, z, zero_smul, zero_dotProduct]))
  exact ne (P.jf f1 f2 (c2⁻¹ * c1) (by rw [mul_smul, ← h1, h2, smul_smul, inv_mul_cancel₀ c20, one_smul]))

/-- in a facet, an edge goes from a vertex of the face j to a vertex off it, if the facet has one -/
theorem ed_in (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) {j : K} {T : Set Φ} {b w : W} (hb : mk j b) (fb : On Z T b) (fw : On Z T w) (hw : ¬ mk j w) : ∃ v, On Z T v ∧ Ed Z b v ∧ ¬ mk j v := by
  obtain ⟨v, a1, a2, a3⟩ := edge_in P tb (φ := q j) ((q0 j b).2.2 hb) _ T le_rfl fb w fw (lt_of_le_of_ne (q0 j w).1 fun k => hw ((q0 j w).2.1 k.symm))
  exact ⟨v, a1, a2, fun k => a3.ne' ((q0 j v).2.2 k)⟩

/-- **THE UNMARKED VERTICES ARE CONNECTED**, marked faces of any dimension, facets too -/
theorem con_any (hn : 4 ≤ n) (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q0 : ∀ j w, 0 ≤ q j ⬝ᵥ x w ∧ (q j ⬝ᵥ x w = 0 ↔ mk j w)) (bl : ∀ f, ∃ j, ∀ k w, Z f w → mk k w → k = j)
    {u u' : W} (hu : ¬ Mk1 mk u) (hu' : ¬ Mk1 mk u') : Relation.ReflTransGen (US Z (Mk1 mk)) u u' := by
  obtain ⟨p, hp⟩ := P.pos
  have key := conn_in P tb ∅ p (v := u) (w := u') (fun f h => h.elim) (fun f h => h.elim) (hp u) (hp u')
  have up : ∀ x', Relation.ReflTransGen (StepIn x Z ∅ p) u x' → (¬ Mk1 mk x' → Relation.ReflTransGen (US Z (Mk1 mk)) u x') ∧ ∀ j, mk j x' → ∀ w, ¬ mk j w → Ed Z x' w → Relation.ReflTransGen (US Z (Mk1 mk)) u w := fun x' k => by
    induction k with
    | refl => exact ⟨fun _ => .refl, fun j hj => (hu ⟨j, hj⟩).elim⟩
    | @tail b c _ s ih =>
      refine ⟨fun hc => ?_, fun j hj w hw e => ?_⟩
      · by_cases hb : Mk1 mk b
        · obtain ⟨j, hj⟩ := hb
          exact ih.2 j hj c (fun k => hc ⟨j, k⟩) s.1
        · exact (ih.1 hb).tail ⟨hb, hc, s.1⟩
      · by_cases hb : mk j b
        · obtain ⟨f, fb, fc, w1, f1, m1⟩ := ed_out hn P tb q0 s.1 (fun k => hu ⟨j, k⟩)
          have on : ∀ {z}, Z f z → On Z {f} z := fun h g hg => by rw [Set.mem_singleton_iff.1 hg]; exact h
          obtain ⟨v, a1, a2, a3⟩ := ed_in P tb q0 hb (on fb) (on f1) m1
          obtain ⟨v', b1, b2, b3⟩ := ed_in P tb q0 hj (on fc) (on f1) m1
          exact ((ih.2 j hb v a3 a2).trans (onf1 P tb q0 bl (a1 f rfl) (b1 f rfl) (uq hn P tb bl a2 hb a3) (uq hn P tb bl b2 hj b3))).trans (ngv hn P tb q0 bl hj b2 b3 e hw)
        · exact (ih.1 (uq hn P tb bl s.1.symm hj hb)).trans (ngv hn P tb q0 bl hj s.1.symm hb e hw)
  exact (up _ key).1 hu'

end PT4.Dg
