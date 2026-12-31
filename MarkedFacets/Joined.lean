/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.BoxAndFamily
public import MarkedFacets.StarFans

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, parts (2) and (3) of the proof of (∗) together: the filling of the boxes replaces the cones in the fans of (2)

The file joins the two files before it. `BoxAndFamily.lean` replaces the cones inside the boxes, for any fans with the properties `BoxFans`. `StarFans.lean` constructs the fans of part (2). Here:
`fans_exist` (the fans of (2) have all properties of `BoxFans`), `fans_replaced` (the replacement of part (3), with no hypothesis about fans), `straight_by_replacement` (the straight family by this route), `replace_fan` (the replacement gives a complete fan) and `fill_needed` (its covering hypothesis cannot be left out).

HAND PROOF.
(a) The two cuts of the boundary of `B` are the same (`cut_eq`). On one square `z_i = ±1` of `B` a linear form on `ℝ³` and a linear form on `ℝ⁴ ∋ (1, z)` have the same restrictions, because the constant 1 is `± z_i` there. So the squares have the same faces in both descriptions, and one order divides them in the same way.
(b) The cones with the ray `c_j` are the cones over the chosen triangles, edges and vertices from the centre (`star_cones`). Let `t` be a cone of the constant fan with the generator `v_c`, `c` the name of the centre, and let `X` be the sum of the generators of `t`. All facet forms of the cone over the box are `r > 0` at `v_c`. So `x = n v_c + X` is in the cone over the box for a large `n`, and thus in the cone `s` from the centre over a set of `CubeT`. So `x` is in the common face `t ∩ s` of `t`. A form that is non-negative on `t` and 0 exactly on this face is 0 at `x`, hence at `X`, hence at each generator of `t`. So `t ⊆ s`.
(c) The cones of the fans over `S` are simplicial (`indep_image`). The map `g` of Step (secant) is injective, and on the cone `t` it is linear, equal to `L`. Let `∑ c_i g(v_i) = 0`. Write `c_i = c_i⁺ - c_i⁻`. The points `∑ c_i⁺ v_i` and `∑ c_i⁻ v_i` of `t` have the same image, so they are equal, and all `c_i` are 0.
(d) The cones over two boxes `B_i(y)`, `B_j(y)` are in the cones over the doubled boxes, and these meet in 0 only by part (1) for `q = 1` (`in_box`).
(e) The cover (`replace_fan`). A point of the space is in a cone `t` of the old complete fan. If `t` has no ray `z_j`, then `t` is still there. If `z_j ∈ t`, then the point is in a cone of the filling `Q_j`, because the filling fills all cones with the ray `z_j`. A list of cones that meet in common faces and cover the space is a complete fan (`Cx.fan`).

FIDELITY. See the comments of the theorems. Only the three standard axioms are used, and no published theorem is assumed. Dimension 4, as in Section 10; `replace_fan` is for each dimension.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `fans_replaced`, `cut_eq`, `star_cones` SAME. `fill_needed` is not a printed statement, and it is true as written. `fans_exist`, `replace_fan`, `straight_by_replacement` WEAKER; the comment of each one names the words that it does not have and the theorems that have them.
-/

open Matrix Filter Topology

namespace MarkedFacets.Remarks.Joined

open scoped Classical
open MarkedFacets.Remarks.Collar
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### The replacement gives a complete fan -/

section replace

variable {N : Type} [Fintype N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : N → E}

/-- **The replacement gives a complete fan.**

PRINTED (part (3)): "so this filling can replace the cones inside B_j(y) in the fans of (2). The resulting fans satisfy the conditions of a straight family …". The fans of (2) are complete, and so are the resulting fans.

HAND PROOF: (e) of the first comment.

FIDELITY. The general form of the printed replacement, for each complete fan `K0`, each dimension and each list of rays `z j`; `sub`, `link`, `ap` are the hypotheses of `replace_cx`. `fill` says that the cones of `Q j` fill the cones with the ray `z j`; the print says "this fills the box B_j(y)". The first conclusion says that the new cones cover the space, the second that they are a complete fan. `replace_cx` has the conclusion without the cover, and there `fill` is not a hypothesis; `fill_needed` shows that the cover is false without it.
WEAKER than the printed passage: the filling `Q j` is given, and the conclusion is a complete fan and not all conditions of a straight family. "This fills the box B_j(y) with the cell F'_j, with its collar, and with simplices" is `box_filling`; `fans_replaced` has the filling and the conditions (continuous generators, one table, the marked cells, simplicial cones). -/
theorem replace_fan {J : Type} {K0 : Set (Set N)} {z : J → N} {Q : J → Set (Set N)} (H0 : PL.M6.Secant.IsFan P K0) (HQ : ∀ j, Cx P (Q j)) (sub : ∀ j, ∀ s ∈ Q j, ∀ x ∈ cone P s, ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone P t)
    (link : ∀ j, ∀ t ∈ K0, z j ∉ t → ∀ t' ∈ K0, z j ∈ t' → t ∩ t' ∈ Q j) (ap : ∀ i j, i ≠ j → ∀ s ∈ Q i, ∀ s' ∈ Q j, s ∩ s' = ∅ ∧ ∀ x, x ∈ cone P s → x ∈ cone P s' → x = 0)
    (fill : ∀ j, ∀ t ∈ K0, z j ∈ t → ∀ x ∈ cone P t, ∃ s ∈ Q j, x ∈ cone P s) :
    (∀ x : E, ∃ s ∈ {t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}, x ∈ cone P s) ∧ PL.M6.Secant.IsFan P ({t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}) := by
  have cov : ∀ x : E, ∃ s ∈ {t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}, x ∈ cone P s := fun x => by
    obtain ⟨t, ht, hx⟩ := H0.cover x
    by_cases k : ∃ j, z j ∈ t
    · obtain ⟨j, hj⟩ := k
      obtain ⟨s, hs, h⟩ := fill j t ht hj x hx
      exact ⟨s, .inr ⟨j, hs⟩, h⟩
    · push Not at k; exact ⟨t, .inl ⟨ht, k⟩, hx⟩
  exact ⟨cov, (replace_cx (cx_of_fan H0) HQ sub link ap).fan cov⟩

/-- **The covering hypothesis `fill` of `replace_fan` cannot be left out**: the hypotheses of `replace_cx` for a complete fan do not give a complete fan. Not a printed statement.

HAND PROOF. The complete fan of the line has the cones 0, `ℝ≥0`, `ℝ≤0`. Let `z` be the ray 1 and let the filling have the cone 0 only. The cones without `z` meet the cone with `z` in 0, so `sub`, `link`, `ap` are true. The new cones are 0 and `ℝ≤0`, and 1 is in none of them.

FIDELITY. It is a remark on the general form, with the smallest dimension. In the paper the filling fills the box. -/
theorem fill_needed : ∃ (P : Bool → ℝ) (K0 : Set (Set Bool)) (z : Unit → Bool) (Q : Unit → Set (Set Bool)), PL.M6.Secant.IsFan P K0 ∧ (∀ j, Cx P (Q j)) ∧ (∀ j, ∀ s ∈ Q j, ∀ x ∈ cone P s, ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone P t) ∧
    (∀ j, ∀ t ∈ K0, z j ∉ t → ∀ t' ∈ K0, z j ∈ t' → t ∩ t' ∈ Q j) ∧ (∀ i j, i ≠ j → ∀ s ∈ Q i, ∀ s' ∈ Q j, s ∩ s' = ∅ ∧ ∀ x, x ∈ cone P s → x ∈ cone P s' → x = 0) ∧
    ¬ ∀ x : ℝ, ∃ s ∈ {t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}, x ∈ cone P s := by
  let P : Bool → ℝ := fun b => if b then 1 else -1
  let K0 : Set (Set Bool) := {s | ¬ (true ∈ s ∧ false ∈ s)}
  have pos : ∀ {s : Set Bool} {x : ℝ}, 0 ≤ x → true ∈ s → x ∈ cone P s := fun {s x} h k =>
    ⟨fun b => if b then x else 0, fun b => by cases b <;> simp [h], fun b hb => by cases b <;> simp_all, by simp [P]⟩
  have neg : ∀ {s : Set Bool} {x : ℝ}, x ≤ 0 → false ∈ s → x ∈ cone P s := fun {s x} h k =>
    ⟨fun b => if b then 0 else -x, fun b => by cases b <;> simp [h], fun b hb => by cases b <;> simp_all, by simp [P]⟩
  have nn : ∀ {s : Set Bool} {x : ℝ}, x ∈ cone P s → false ∉ s → 0 ≤ x := fun {s x} h k =>
    cone_nn (P := P) (l := LinearMap.id) (F := s) (fun b hb => by cases b <;> simp_all [P]) h
  have np : ∀ {s : Set Bool} {x : ℝ}, x ∈ cone P s → true ∉ s → x ≤ 0 := fun {s x} h k => by
    have := cone_nn (P := P) (l := -LinearMap.id) (F := s) (fun b hb => by cases b <;> simp_all [P]) h
    simpa using this
  have li : ∀ s ∈ K0, LinearIndependent ℝ fun b : s => P b := fun s hs => by
    have : Subsingleton s := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
      cases a <;> cases b
      exacts [rfl, (hs ⟨hb, ha⟩).elim, (hs ⟨ha, hb⟩).elim, rfl])⟩
    refine (linearIndependent_subsingleton_index_iff _).2 fun b => ?_
    show (if (b : Bool) then (1 : ℝ) else -1) ≠ 0
    split_ifs <;> norm_num
  have C0 : Cx P K0 := by
    refine ⟨fun s hs => li_face (li s hs) (Set.empty_subset _), fun s hs G hG k => hs ⟨hG.1 k.1, hG.1 k.2⟩, fun s hs b hb k => ?_, fun s hs t ht => ⟨li_face (li s hs) Set.inter_subset_left, fun x a b => ?_⟩⟩
    · have := (Set.mem_singleton_iff.1 k.1).trans (Set.mem_singleton_iff.1 k.2).symm; cases this
    · rcases lt_trichotomy x 0 with h | rfl | h
      · exact neg h.le ⟨by by_contra q; linarith [nn a q], by by_contra q; linarith [nn b q]⟩
      · exact PL.M6.Secant.cone_zero
      · exact pos h.le ⟨by by_contra q; linarith [np a q], by by_contra q; linarith [np b q]⟩
  have K1 : ∀ b : Bool, ({b} : Set Bool) ∈ K0 := fun b k => by
    have := (Set.mem_singleton_iff.1 k.1).trans (Set.mem_singleton_iff.1 k.2).symm; cases this
  refine ⟨P, K0, fun _ => true, fun _ => {∅}, C0.fan fun x => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun i j ij => (ij rfl).elim, fun H => ?_⟩
  · rcases le_total 0 x with h | h
    · exact ⟨{true}, K1 _, pos h rfl⟩
    · exact ⟨{false}, K1 _, neg h rfl⟩
  · rintro _ rfl; exact ⟨subset_rfl, 0, fun v hv => hv.elim⟩
  · rintro _ rfl G hG; exact Set.subset_empty_iff.1 hG.1
  · rintro _ rfl v hv; exact hv.elim
  · rintro _ rfl _ rfl; rw [Set.inter_self]; exact ⟨⟨subset_rfl, 0, fun v hv => hv.elim⟩, fun x a _ => a⟩
  · rintro _ _ rfl x hx; exact ⟨{true}, K1 _, rfl, pos (cone_empty hx).ge rfl⟩
  · intro _ t _ h t' ht' h'
    refine Set.mem_singleton_iff.2 (Set.eq_empty_of_forall_notMem fun b hb => ?_)
    cases b
    · exact ht' ⟨h', hb.2⟩
    · exact h hb.1
  · obtain ⟨s, ⟨-, h⟩ | ⟨_, h⟩, k⟩ := H 1
    · linarith [np k (h ())]
    · rw [Set.mem_singleton_iff.1 h] at k; exact one_ne_zero (cone_empty k)

end replace

/-! ### The two descriptions of the cut boundary of the box -/

section cut

local notation "E4" => MarkedFacets.Remarks.Boxes.E4

theorem Wb_zero (a : Fin 3 → Bool) : Wb a 0 = 1 := by
  show PT4.Jq.bx 1 a 0 = 1
  rw [bx_one]; simp [PT4.Jq.bx]

theorem Wb_succ (a : Fin 3 → Bool) (k : Fin 3) : Wb a k.succ = cubePt a k := by
  show PT4.Jq.bx 1 a k.succ = _
  simp [PT4.Jq.bx, cubePt, sgn]

/-- forget the first coordinate -/
def tl : E4 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x k := x k.succ
  map_add' x y := by funext k; simp
  map_smul' c x := by funext k; simp

/-- the linear section of `tl` that takes the square `z i = ±1` into the hyperplane `x₀ = 1` -/
noncomputable def em (i : Fin 3) (s : Bool) : (Fin 3 → ℝ) →ₗ[ℝ] E4 where
  toFun z := WithLp.toLp 2 (vecCons (sgn s * z i) z)
  map_add' x y := by ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [mul_add]
  map_smul' c x := by ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [mul_left_comm]

theorem tl_Wb (a : Fin 3 → Bool) : tl (Wb a) = cubePt a := funext fun k => Wb_succ a k

theorem em_pt {i : Fin 3} {s : Bool} {a : Fin 3 → Bool} (h : a i = s) : em i s (cubePt a) = Wb a := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Wb_zero]; show sgn s * sgn (a i) = 1; rw [h, sgn_mul]; simp
  · rw [Wb_succ]; rfl

theorem square_sq [LinearOrder CubeV] (i : Fin 3) (s : Bool) : (square i s : Finset (Fin 3 → Bool)) = Collar.sq (i, !s) := by
  refine Finset.ext (α := Fin 3 → Bool) fun a => Iff.trans ?_ mem_sq.symm
  have k : a ∈ (square i s : Finset (Fin 3 → Bool)) ↔ a i = s := (Finset.mem_filter (α := CubeV)).trans (and_iff_right (Finset.mem_univ _))
  refine k.trans ?_
  show a i = s ↔ a i ≠ !s
  cases h : a i <;> cases s <;> simp

variable [ord : LinearOrder CubeV]

theorem faces_eq : (Faces cubePt {Q | ∃ i s, Q = square i s} : Set (Finset (Fin 3 → Bool))) = Faces (E := E4) (N := Fin 3 → Bool) Wb (Set.range Collar.sq) := by
  ext G; constructor
  · rintro ⟨_, ⟨i, s, rfl⟩, h1, l, hl⟩
    refine ⟨Collar.sq (i, !s), ⟨_, rfl⟩, by rw [← square_sq]; exact h1, l ∘ₗ tl, fun a ha => ?_⟩
    rw [← square_sq] at ha
    rw [LinearMap.comp_apply, tl_Wb]; exact hl a ha
  · rintro ⟨_, ⟨⟨i, s⟩, rfl⟩, h1, l, hl⟩
    have e : Collar.sq (i, s) = (square i (!s) : Finset (Fin 3 → Bool)) := by rw [square_sq, Bool.not_not]
    refine ⟨square i (!s), ⟨i, _, rfl⟩, by rw [← e]; exact h1, l ∘ₗ em i (!s), fun a ha => ?_⟩
    have ha' : a i = !s := (Finset.mem_filter.1 ha).2
    rw [LinearMap.comp_apply, em_pt ha']; exact hl a (by rw [e]; exact ha)

/-- **One division of the boundary of the box**: the table `CubeT` of part (2) is the table `Cut` of part (3).

PRINTED (part (3)): "The division of the boundary of B is the one that we take in (2)".

HAND PROOF: (a) of the first comment.

FIDELITY. `CubeT` (from `StarFans.lean`) has the vertices `±1` in `ℝ³`, `Cut` (from `BoxAndFamily.lean`) has them in the hyperplane `x₀ = 1` of `ℝ⁴`. The order of the names of the vertices is arbitrary and is the same on both sides. -/
theorem cut_eq : (CubeT : Set (Finset (Fin 3 → Bool))) = Cut ord := by
  have q : ∀ σ : Finset (Fin 3 → Bool), σ ∈ (CubeT : Set (Finset (Fin 3 → Bool))) ↔ ∃ F, @Pull (Fin 3 → Bool) ord (Faces (E := E4) (N := Fin 3 → Bool) Wb (Set.range Collar.sq)) F σ := fun σ => by
    rw [← faces_eq]; exact Iff.rfl
  refine Set.ext fun σ => (q σ).trans ⟨?_, ?_⟩
  · rintro ⟨F, h⟩
    let _ : LinearOrder (Fin 3 → Bool) := ord
    obtain ⟨_, ⟨f, rfl⟩, k⟩ := h.mem
    exact ⟨f, h.extend ⟨_, ⟨f, rfl⟩, sf_iff.2 (SF.self _)⟩ k.1⟩
  · rintro ⟨f, h⟩; exact ⟨_, h⟩

end cut

/-! ### The properties of the fans of (2) -/

section fans

open MarkedFacets.Remarks.Boxes MarkedFacets.Remarks.Fans

variable [ord : LinearOrder CubeV] {J : Type} [Fintype J]

/-- The cones of the constant fan with the ray of the centre `j` are exactly the cones from the centre over the chosen triangles, their edges and vertices, and the centre alone.

PRINTED (part (2)): "Inside the cone over a box B_j^0. Take the cones over the triangles of its boundary from its centre."

HAND PROOF: (b) of the first comment.

FIDELITY. `FirstFan.inside` says that these are cones of the fan; here also the converse. The constant fan is given by its properties (`FirstFan`); `const_fan` and `fans_exist` say that it exists. No other difference from the print. -/
theorem star_cones {r : ℝ} (r0 : 0 < r) {M : J → Boxes.M4} (dM : ∀ j, (M j).det ≠ 0) {W : Type} [Fintype W] {K : Set (Set W)} {v : W → Boxes.E4} {ctr : J → W} {ver : J → CubeV → W} {mid : J → Fans.Tri → W}
    (F : FirstFan r M K v ctr ver mid) (j : J) (t : Set W) : (t ∈ K ∧ ctr j ∈ t) ↔ ∃ σ ∈ (CubeT : Set (Finset CubeV)), t = insert (ctr j) (ver j '' (σ : Set CubeV)) := by
  constructor
  swap
  · rintro ⟨σ, hσ, rfl⟩; exact ⟨F.inside j σ hσ, Set.mem_insert _ _⟩
  rintro ⟨ht, hc⟩
  set X : Boxes.E4 := ∑ w, (if w ∈ t then (1 : ℝ) else 0) • v w with hX
  have X1 : X ∈ cone v t := ind_cone (P := v) subset_rfl
  have lc : ∀ i s, fct r (M j) i s (v (ctr j)) = r := fun i s => by
    rw [F.v_ctr, fct_apply, (ht_col (dM j)).1, (ht_col (dM j)).2]; simp
  let n : ℝ := ∑ q : Fin 3 × Bool, |fct r (M j) q.1 q.2 X| / r
  have n0 : 0 ≤ n := Finset.sum_nonneg fun q _ => div_nonneg (abs_nonneg _) r0.le
  have x1 : n • v (ctr j) + X ∈ cone v t := Fans.cone_add (Fans.cone_smul (gen_cone hc) n0) X1
  have x2 : n • v (ctr j) + X ∈ BoxCone r (M j) := (cone_fct (dM j) r0 _).2 fun i s => by
    rw [map_add, map_smul, lc, smul_eq_mul]
    have h1 := Finset.single_le_sum (f := fun q : Fin 3 × Bool => |fct r (M j) q.1 q.2 X| / r) (fun q _ => div_nonneg (abs_nonneg _) r0.le) (Finset.mem_univ (i, s))
    have h2 : |fct r (M j) i s X| ≤ n * r := (div_le_iff₀ r0).1 h1
    linarith [neg_abs_le (fct r (M j) i s X)]
  rw [box_cones r0 (dM j) (F.v_ctr j) (F.v_ver j), Set.mem_iUnion₂] at x2
  obtain ⟨Y, hY, x2⟩ := x2
  have hs := F.inside j Y hY
  obtain ⟨i1, i2⟩ := F.fan.inter _ ht _ hs
  have x3 := i2.subset ⟨x1, x2⟩
  have sf := fan_sf F.fan ht i1 Set.inter_subset_left
  obtain ⟨s1, l, hl⟩ := sf
  have z := sf_zero hl s1 x3
  have p1 : 0 ≤ l (v (ctr j)) := (hl _ hc).1
  have p2 : 0 ≤ l X := cone_nn (fun w hw => (hl w hw).1) X1
  rw [map_add, map_smul, smul_eq_mul] at z
  have z2 : l X = 0 := by have := mul_nonneg n0 p1; linarith
  have sub := ind_in hl subset_rfl z2
  refine ⟨Y.filter fun a => ver j a ∈ t, cube_div.down _ hY _ (Finset.filter_subset _ _), Set.ext fun w => ⟨fun hw => ?_, ?_⟩⟩
  · rcases (sub hw).2 with h | ⟨a, ha, rfl⟩
    · exact .inl h
    · exact .inr ⟨a, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 ha, hw⟩), rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact hc
    · exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2

/-- An injective map that is linear on a simplicial cone takes independent generators to independent vectors. -/
theorem indep_image {W : Type} [Fintype W] {v u : W → Boxes.E4} {t : Set W} (li : LinearIndependent ℝ fun i : t => v i) {g : Boxes.E4 → Boxes.E4} (gi : Function.Injective g) {L : Boxes.E4 →ₗ[ℝ] Boxes.E4}
    (hL : ∀ x ∈ cone v t, g x = L x) (hu : ∀ w, g (v w) = u w) : LinearIndependent ℝ fun i : t => u i := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc
  have m1 : ∑ i : t, max (c i) 0 • v i ∈ cone v t := sum_cone (P := v) (nm := fun i : t => (i : W)) (fun i => le_max_right _ _) fun i _ => i.2
  have m2 : ∑ i : t, max (-c i) 0 • v i ∈ cone v t := sum_cone (P := v) (nm := fun i : t => (i : W)) (fun i => le_max_right _ _) fun i _ => i.2
  have d : ∀ i : t, max (c i) 0 - max (-c i) 0 = c i := fun i => max_zero_sub_max_neg_zero_eq_self (c i)
  have e : ∑ i : t, max (c i) 0 • v i - ∑ i : t, max (-c i) 0 • v i = ∑ i : t, c i • v i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, d]
  have z : L (∑ i : t, c i • v i) = 0 := by
    rw [map_sum, ← hc]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hL _ (gen_cone i.2), hu]
  rw [← e, map_sub, sub_eq_zero, ← hL _ m1, ← hL _ m2] at z
  exact li c (by rw [← e, gi z, sub_self])

theorem ver_inj {r : ℝ} (r0 : 0 < r) {M : Boxes.M4} (dM : M.det ≠ 0) {a b : CubeV} (h : boxPt r M (cubePt a) = boxPt r M (cubePt b)) : a = b := by
  rw [boxPt_dir, boxPt_dir] at h
  have h1 := congrArg (sd M) h
  rw [map_add, map_add, map_smul, map_smul, (dir_co dM a).2, (dir_co dM b).2] at h1
  have h2 := smul_right_injective _ r0.ne' (add_left_cancel h1)
  funext k
  have h3 : sgn (a k) = sgn (b k) := congrFun h2 k
  revert h3; cases a k <;> cases b k <;> norm_num [sgn]

theorem box_name {A : Boxes.M4} {c : Fin 4 → ℝ} (c0 : c = fun i => A i 0) (r : ℝ) (s : Fin 3 → Bool) : tE (c + r • (PT4.Jq.bx A s - c)) = boxPt r A (cubePt s) := by
  subst c0
  have e : PT4.Jq.bx A s = A *ᵥ vecCons 1 (cubePt s) := rfl
  rw [e]
  generalize cubePt s = z
  ext i
  simp [tE_apply, boxPt, Boxes.col, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem in_box {W : Type} [Fintype W] {r : ℝ} (r0 : 0 < r) {M : Boxes.M4} (dM : M.det ≠ 0) {u : W → Boxes.E4} {n : CubeV → W} (hn : ∀ a, u (n a) = boxPt r M (cubePt a)) {x : Boxes.E4} (hx : x ∈ cone u (Set.range n)) : x ∈ BoxCone (2 * r) M := by
  have r2 : 0 < 2 * r := by linarith
  refine (cone_fct dM r2 x).2 fun i s => cone_nn ?_ hx
  rintro _ ⟨a, rfl⟩
  rw [hn]
  exact (cone_fct dM r2 _).1 (box_cone r0 (by linarith) M ⟨_, fun k => (sgn_abs (a k)).le, rfl⟩) i s

/-- **The fans of (2) exist, with every property that part (3) uses.**

PRINTED (part (2)): "So Step (secant) gives a family of complete fans with one table, and on the cones over the boxes B_j^0 its map is Υ_y. So these fans contain the cones over the boxes B_j(y) as unions of cones, with the chosen triangles on the boundary, and in (3) we replace the cones inside them."

HAND PROOF: (a) to (d) of the first comment, for the fans of `first_fans`, with the boxes and the homeomorphisms `Υ_y` of `boxes`.

FIDELITY.
1. The only hypothesis is the homotopy of `Ω = (A_j)` to one constant, in the words of `Challenge.lean`; `S` is a compact space that is not empty, and `c_j` is the first column of `A_j` (`c0`).
2. `FirstFan` is the printed constant fan, with the generators `v` and the table `K`. The fan over `y` has the generators `Υ_y(v_w)` and the same table; it is the image of the constant fan by the map `g` of Step (secant), which is `Υ_y` on the cones over the boxes `B_j^0`.
3. `BoxFans` is the list of properties that `new_fans` has as a hypothesis: continuous generators; complete simplicial fans with one table; the names of the centres and of the vertices of the boxes `B_j(y) = c_j + r N_j B`; the cones with the ray `c_j` are the cones over the chosen triangles from the centre; the cones over two boxes meet in 0 only. All of them are proved; no property was false or changed.
4. The order of the names of the vertices of `B` is arbitrary.
5. WEAKER than the text of part (2) in one sentence, "In the cones over the doubled boxes Υ_y is linear": here `g` is linear on each cone and is `Υ_y` on the cones over the boxes. `boxes` has the sentence, and the maps `Υ_y` of this theorem are those of `boxes`. The hyperplanes and the edgewise subdivision of part (2) are in the proof of `const_fan` only. -/
theorem fans_exist {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] {j0 : J} {A : J → S → Boxes.M4} (h : MarkedFacets.Challenge.HomotopicToOneConstant j0 (MarkedFacets.Challenge.ContinuousFunctions (unitInterval × S)) A)
    {c : J → S → Fin 4 → ℝ} (c0 : ∀ j y, c j y = fun i => A j y i 0) :
    ∃ (A0 : J → Boxes.M4) (r : ℝ) (Υ : S → Boxes.E4 ≃ₜ Boxes.E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → Boxes.E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Fans.Tri → W),
        FirstFan r A0 K v ctr ver mid ∧
        (∀ y, ∃ g : Boxes.E4 ≃ₜ Boxes.E4, (∀ s ∈ K, ∃ L : Boxes.E4 →ₗ[ℝ] Boxes.E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧ (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧ ∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
        BoxFans ord c A r (fun y w => Υ y (v w)) K ctr ver := by
  have nJ : Nonempty J := ⟨j0⟩
  obtain ⟨A0, P, r, Υ, -, dP, P0, P1, -, r0, dis, hΥ, near, b1, -⟩ := boxes h
  have y0 := Classical.arbitrary S
  have d0 : ∀ j, (A0 j).det ≠ 0 := fun j => P0 j y0 ▸ dP j _
  have dA : ∀ j y, (A j y).det ≠ 0 := fun j y => P1 j y ▸ dP j _
  obtain ⟨W, iW, K, v, ctr, ver, mid, F, ct, H⟩ := first_fans d0 dA r0 (fun i j ij => by have := dis (0, y0) i j ij; rwa [P0, P0] at this) hΥ near
  refine ⟨A0, r, Υ, d0, r0, hΥ, b1, W, iW, K, v, ctr, ver, mid, F, fun y => ?_, ct, fun y => ?_, fun y t ht => ?_, fun j a b e => ?_, fun y j => ?_, fun y j s => ?_, fun j t => ?_, fun y i j ij x h1 h2 => ?_⟩
  · obtain ⟨g, g1, g2, g3, -, g4, -⟩ := H y; exact ⟨g, g1, g2, g3, g4⟩
  · obtain ⟨g, -, -, -, g3, -⟩ := H y; exact g3
  · obtain ⟨g, g1, g2, -⟩ := H y
    obtain ⟨L, hL⟩ := g1 t ht
    exact indep_image (v := v) (u := fun w => Υ y (v w)) (t := t) (F.indep t ht) (g := fun x => g x) g.injective (L := L) hL g2
  · exact ver_inj r0 (d0 j) ((F.v_ver j a).symm.trans ((congrArg v e).trans (F.v_ver j b)))
  · obtain ⟨g, -, -, -, -, -, g5⟩ := H y
    show Υ y (v (ctr j)) = _
    rw [(g5 j).1, c0]; rfl
  · obtain ⟨g, -, -, -, -, -, g5⟩ := H y
    show Υ y (v (ver j s)) = _
    rw [box_name (c0 j y)]; exact (g5 j).2.1 s
  · rw [← cut_eq]; exact star_cones r0 d0 F j t
  · obtain ⟨g, -, -, -, -, -, g5⟩ := H y
    have k := dis (1, y) i j ij
    rw [P1, P1] at k
    have : x ∈ BoxCone (2 * r) (A i y) ∩ BoxCone (2 * r) (A j y) := ⟨in_box r0 (dA i y) (u := fun w => Υ y (v w)) (g5 i).2.1 h1, in_box r0 (dA j y) (u := fun w => Υ y (v w)) (g5 j).2.1 h2⟩
    rw [k] at this; exact this

end fans

/-! ### The replacement and the straight family, without a hypothesis about fans -/

section joined

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq
open MarkedFacets.Challenge (HomotopicToOneConstant ContinuousFunctions)

variable [ord : LinearOrder CubeV] {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

/-- The end `A` of the homotopy has continuous entries and invertible values. A step: these are the values of the homotopy at the time 1. -/
theorem hom_data [Nonempty S] {j0 : J} {A : J → S → Boxes.M4} (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) : (∀ j i k, Continuous fun y => A j y i k) ∧ ∀ j y, (A j y).det ≠ 0 := by
  obtain ⟨K, H, Hc, Hd, -, -, -, H1⟩ := h
  refine ⟨fun j i k => ?_, fun j y => by rw [← H1]; exact Hd _ _⟩
  have c1 : Continuous fun x => H j x i k := Hc j i k
  have := c1.comp (Continuous.prodMk (continuous_const (y := (1 : unitInterval))) (continuous_id (X := S)))
  refine this.congr fun y => ?_
  show H j (1, y) i k = _; rw [H1]

/-- **Section 10, part (3): the filling replaces the cones inside the boxes in the fans of (2), with no hypothesis about fans.**

PRINTED: "This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices. The division of the boundary of B is the one that we take in (2), so this filling can replace the cones inside B_j(y) in the fans of (2). The resulting fans satisfy the conditions of a straight family for the systems (F'_1, …, F'_m), except that the frusta of the collars still have to be divided into simplices."

HAND PROOF. `fans_exist` gives the fans of (2) for the matrices `A_j = (c_j | N_j)`. `new_fans` replaces the cones inside the boxes. The new fans are complete by (e) of the first comment.

FIDELITY.
1. The hypotheses are the normal form of the paper (`Cfg`: bodies with triangles as 2-faces, their hyperplanes and centres), `A_j = (c_j | N_j)` with the edges at one corner as the columns of `N_j` (`ChartFrame`), and the homotopy of `Ω = (A_j)` to one constant. In the chart of the paper `A_{j0} = 1`, as `HomotopicToOneConstant` says. `S` is compact and not empty.
2. The conclusion gives the fans of (2) explicitly (`FirstFan`, `BoxFans`, generators `Υ_y(v_w)`, table `K`), one constant `s0`, and for each `s ≥ s0` fans with one table `𝒦` and continuous generators `u y`: the old generators keep their places; the old cones without a centre stay; each other cone is in the cone over one box; the new cones cover `ℝ⁴`; and for each `y` the fan is a complete fan of part (3) (`CollarFan`): the cone over `F'_j` is one cone, its collar has one frustum over each 2-face, all other cones of full dimension are simplicial.
3. One difference, from `box_filling`: the collar has the width `1 + ϱ = 2`; the print has `1 + ϱ = 2sN/(s+1)` and uses only that `ϱ` has a positive lower bound.
4. "a large constant s" is each `s ≥ s0`. The inequality (10.1) of the slab is not in the statement; it is in `enlarge_second_end`. That the simplices have no new vertices is in the proof of `box_filling` only. -/
theorem fans_replaced [CompactSpace S] [Nonempty S] (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {j0 : J} {A : J → S → Boxes.M4} (R : ChartFrame p Z c v0 v1 v2 v3 A)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → Boxes.M4) (r : ℝ) (Υ : S → Boxes.E4 ≃ₜ Boxes.E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Boxes.Box r (A0 j) = Boxes.Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → Boxes.E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Fans.Tri → W),
        Fans.FirstFan r A0 K v ctr ver mid ∧ BoxFans ord c A r (fun y w => Υ y (v w)) K ctr ver ∧
        ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (M : Type) (_ : Fintype M) (old : W → M) (e o : ∀ j, U j → M) (𝒦 : Set (Set M)) (u : S → M → Boxes.E4),
          Function.Injective old ∧ (∀ i, Continuous fun y => u y i) ∧ (∀ y w, u y (old w) = Υ y (v w)) ∧ (∀ y j a, u y (e j a) = tE (c j y + (r / s) • (p y j a - c j y))) ∧
          (∀ t ∈ K, (∀ j, ctr j ∉ t) → old '' t ∈ 𝒦) ∧
          (∀ t ∈ 𝒦, (∃ t0 ∈ K, (∀ j, ctr j ∉ t0) ∧ t = old '' t0) ∨ ∃ j, ∀ y, ∀ x ∈ cone (u y) t, x ∈ cone (fun w => Υ y (v w)) (Set.range (ver j))) ∧
          (∀ y x, ∃ t ∈ 𝒦, x ∈ cone (u y) t) ∧
          ∀ y, CollarFan e o (fun j => Collar.Tri (Z j)) 𝒦 (u y) (fun j => tE (c j y)) (fun j => fE (φ j y)) (fun j => tE ∘ₗ colN (A j y)) (fun j a => (r / s) • Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y)))
            (fun j B => (r / s)⁻¹ • triForm (m y j) (Z j) (c j y) (colN (A j y)) B) (fun _ => 1) := by
  obtain ⟨Ac, Ad⟩ := hom_data h
  obtain ⟨A0, r, Υ, d0, r0, hΥ, b1, W, iW, K, v, ctr, ver, mid, F, -, B⟩ := fans_exist h R.c0
  obtain ⟨s0, s00, H⟩ := new_fans C R Ac Ad r0 B
  refine ⟨A0, r, Υ, d0, r0, hΥ, b1, W, iW, K, v, ctr, ver, mid, F, B, s0, s00, fun s hs => ?_⟩
  obtain ⟨M, iM, old, e, o, 𝒦, u, h1, h2, h3, h4, h5, h6, h7⟩ := H s hs
  exact ⟨M, iM, old, e, o, 𝒦, u, h1, h2, h3, h4, h5, h6, fun y => (h7 y).fan.cover, h7⟩

/-- **The end of the proof of (∗) by the printed route, with no hypothesis about fans.**

PRINTED (part (4)): "The result is a straight family for F."

HAND PROOF. `fans_exist` and `straight_of_boxes`: the fans of (2), the filling of the boxes, and the growth of part (4).

FIDELITY. The statement for the bodies `F_j` in the chart of the paper, as in `straight_given`; there the route is another one, here it is the printed route from (1) to (4). `S` is Hausdorff, compact and not empty, and there are at least two bodies.
WEAKER than (∗): the 2-faces are triangles, the bodies are in the normal form `Cfg`, and the conclusion is the straight family and not yet the extension. Section 10 gets the extension from the straight family by Steps 10.b and 10.d. `straight_family_for_F` has the given system and its frame map in place of the normal form, and `Remarks.star` in `CompactFamilies.lean` is (∗) itself. -/
theorem straight_by_replacement [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {j0 : J} {A : J → S → Boxes.M4} (R : ChartFrame p Z c v0 v1 v2 v3 A)
    (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) : PL.M6.Straight.Straight p := by
  obtain ⟨Ac, Ad⟩ := hom_data h
  obtain ⟨A0, r, Υ, d0, r0, hΥ, b1, W, iW, K, v, ctr, ver, mid, F, -, B⟩ := fans_exist h R.c0
  exact straight_of_boxes J2 C R Ac Ad r0 B

end joined

end MarkedFacets.Remarks.Joined
